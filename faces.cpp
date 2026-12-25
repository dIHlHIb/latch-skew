// One-sided, whole-step comparisons. All decisions use integers.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <random>
#include <string>
#include <sys/stat.h>
#include <cerrno>
#include <sys/statvfs.h>
#include <unistd.h>
using namespace std;
using I = int64_t;
using Z = __int128;
using Pair = array<I,2>;
using Four = array<I,4>;
using Six = array<I,6>;
constexpr I V=100000000000LL, MV=V/1000;
constexpr Four bad={380*MV,320*MV,320*MV,380*MV}; // nL,pL,nR,pR, 10^-11 V
constexpr Six leftEnd={0,4,8,2,6,10};
void need(bool ok) { if (!ok) {fputs("check failed\n",stderr); exit(1);} }
void poll() {
    const char *f=getenv("STOP_FILE");
    if(!f) return; // Optional local resource guard
    struct statvfs st;
    struct stat marker;
    need(lstat(f,&marker)<0 && errno==ENOENT && statvfs(".",&st)==0 &&
         Z(st.f_bavail)*st.f_frsize>5260000000LL);
}
struct Design { I L=10, S=10, C=10, W=10; }; // tenths of base values
struct Input {
    Six on{}, off{}; // exact ticks of 1/m ps
    bool jitter=false;
};
struct Result { bool proved=false; I tick=0; Pair d{}; };
Z sq(I x) {return x<=0 ? 0 : Z(x)*x;}
Z channel(I overdrive,I drain) {return sq(overdrive)-sq(overdrive-drain);}
Z drift(int i,I d,I g,Four t) {
    I boost=(i?t[2]:t[1]), restore=(i?t[3]:t[0]);
    return (i?56:42)*channel(g-boost,V-d)-(i?42:56)*channel(V-g-restore,d);
}
// With sign +1 construct upper faces, -1 lower faces.
// At lower joins the comparison may restart at zero by nonnegativity.
Result follow(int sign,Design p,I m,Input a,Four t=bad,I link=413,bool order=false,I wait=0) {
    need(m>0 && m<=10240 && link>0 && link<=413);
    for(I x:t) need(x>=320*MV && x<=380*MV);
    for(int j=0;j<6;j++) need(a.on[j]<a.off[j]);
    I first=*min_element(a.on.begin(),a.on.end());
    I last=*max_element(a.off.begin(),a.off.end());
    I stop=order?28*m:100*m;
    need(first>=0 && last<=stop && (sign==1 || sign==-1));
    if(a.jitter) {
        need(sign<0 && p.C==10 && p.L==10 && link==413 && m%40==0);
        last+=m/20;
    }
    last=max(last,wait);
    need(last<=stop);
    Pair u{};
    const Z unit=Z(24000)*p.L*V*m;
    I k=first;
    while(k<stop) {
        if(k>=last && !order && (sign==1 ? max(u[0],u[1])<=V/5 : min(u[0],u[1])>=4*V/5))
            return {true,k,u};
        I next=k>=last && !order? min(stop,k+m):stop;
        if(k<last) next=min(next,last);
        Pair rates{}, gap{};
        for(int j=0;j<6;j++){
            if(k<a.on[j]) next=min(next,a.on[j]);
            else if(k<a.off[j]){
                next=min(next,a.off[j]);
                rates[j/3]+=(j<3?1:6)*link*p.C;
            }
            if(a.jitter && k>=a.on[j] && k<a.off[j]+m/20) {
                // Max difference in cumulative injection from a 50 fs delay.
                next=min(next,a.off[j]+m/20);
                I den=2000*(j<3?12:2)*20;
                gap[j/3]+=(link*V+den-1)/den;
            }
        }
        const Z in[2]={Z(rates[0])*V*V,Z(rates[1])*V*V};
        for(;k<next;k++){
            Pair v=u;
            bool ok=false;
            // Seed endpoints, then repair offending slopes. Accept only a
            // full pass with both inequalities strict and no changes.
            // Test in units of 1/(24000 L V^2) V/ps.
            for(int it=0;it<12;it++) {
                ok=true;
                for(int i=0;i<2;i++){
                    I d=sign>0?min(u[i],v[i]):max(u[i],v[i]);
                    I g=sign>0?max(u[1-i],v[1-i]):max(I(0),min(u[1-i],v[1-i])-gap[1-i]);
                    Z rhs=120*p.S*drift(i,d,g,t)+in[i];
                    if(it==0 || sign*(unit*(v[i]-u[i])-rhs)<=0) {
                        // Strict round-out with extra slack on later repairs.
                        need(-100*V<rhs/unit && rhs/unit<100*V);
                        I inc=I(rhs/unit)+sign;
                        I pad=(it==0?0:abs(inc-(v[i]-u[i]))/4+1);
                        v[i]=u[i]+inc+sign*pad;
                        if(sign<0) v[i]=min(v[i],V);
                        if(v[i]>V || v[i]<-V) return {};
                        ok=false;
                    }
                }
                if(ok) break;
            }
            if(!ok) return {};
            for(int i=0;i<2;i++) {
                if(sign>0 && v[i]<0) return {};
                u[i]=max(I(0),v[i]);
            }
        }
    }
    return {order || (sign>0?max(u[0],u[1])<=V/5:min(u[0],u[1])>=4*V/5),k,u};
}
Input grouped(I m,I rise,I fall) {
    Input a;
    for(int j=0;j<6;j++){
        a.on[j]=(j<3?rise:fall);
        a.off[j]=a.on[j]+(j<3?12:2)*m;
    }
    return a;
}
Input vertex(Design p,int mask,I m) {
    Input a;
    need(m%5==0);
    for(int j=0;j<6;j++){
        a.on[j]=m*leftEnd[j]+((mask>>j)&1)*12*m*p.W/5;
        a.off[j]=a.on[j]+(j<3?12:2)*m;
    }
    return a;
}
Input sample(Six words,I m) {
    Input a;
    for(int j=0;j<6;j++){
        I part=24*m*words[j], N=I(1)<<32;
        a.on[j]=m*leftEnd[j]+part/N;
        a.off[j]=m*(leftEnd[j]+(j<3?12:2))+(part+N-1)/N;
    }
    return a;
}
void batch(bool mc) {
    mt19937 gen(8706);
    int n=mc?10000:64,counts[9]={};
    I latest=0;
    for(int j=0;j<n;j++){
        if(j%128==0) poll();
        Six w{};
        if(mc){ gen.discard(4); for(I& b:w)b=gen(); }
        for(int r=0;;r++){
            need(r<9);
            I m=5LL<<r;
            Result a=follow(1,{},m,mc?sample(w,m):vertex({},j,m));
            if(a.proved){
                counts[r]++;
                latest=max(latest,a.tick*1280/m);
                break;
            }
        }
    }
    need(latest<=(mc?91648:56320));
    printf("%d timing vectors retained, last by %lld/1280 ps, grid counts",n,(long long)latest);
    for(int c:counts) printf(" %d",c);
    puts("");
}
constexpr I M=1280;
int cover(I lo,I hi,int sign,Four t=bad) {
    poll();
    need(0<=lo && lo<hi && hi<=10*M);
    // Fix the fast launch at 16+hi/M. Every real trajectory translates
    // backwards by a nonnegative amount to its actual fast launch.
    Input a=grouped(M,16*M,16*M+hi);
    for(int j=0;j<3;j++) {
        if(sign>0) a.off[j]+=hi-lo;
        else a.on[j]+=hi-lo;
    }
    // Subdivide wide lower tests early. Wait for the end of the union below.
    if(sign<0 && hi-lo>=M) {
        I mid=(lo+hi)/2;
        return cover(lo,mid,sign,t)+cover(mid,hi,sign,t);
    }
    Result r=follow(sign,{},M,a,t,413,false,28*M+hi-lo);
    if(r.proved && r.tick>=28*M+hi-lo) return 1;
    if(lo+1>=hi) {printf("uncovered %lld %lld\n",(long long)lo,(long long)hi);need(false);}
    I mid=(lo+hi)/2;
    return cover(lo,mid,sign,t)+cover(mid,hi,sign,t);
}
void base() {
    poll();
    {
        const I m=320;
        auto a=grouped(m,16*m-m/40,19*m-m/40);
        a.jitter=true;
        Result b=follow(-1,{},m,a,{379*MV,321*MV,321*MV,379*MV});
        need(b.proved && b.tick<=27528);
        printf("independent upset box inverted by %lld/320 ps\n",(long long)b.tick);
    }
    need(follow(-1,{},M,grouped(M,16*M,19*M),bad,411).proved);
    puts("411 aF adverse point inverted");
    {
        const I m=M;
        Result r=follow(1,{},m,grouped(m,16*m,19*m),bad,413,true);
        I lead=(V-r.d[0]-r.d[1])/(V/1000000000); // round positive lead down to nV
        printf("order m=%lld lower nV=%lld\n",(long long)m,(long long)lead);
        need(r.proved && lead>=36580159);
    }
    batch(false);
    batch(true);
    printf("closed lag covers (hold, flip, hold): %d %d %d leaves\n",cover(0,13*M/8,1),cover(15*M/8,9*M/2,-1),cover(19*M/4,10*M,1));
}
// A separate, explicitly restricted two-start box. Four offsets, two times.
void paired() {
    mt19937 gen(8706);
    constexpr I N=I(1)<<32;
    int hits=0,flips=0;
    I latest=0;
    for(int j=0;j<10000;j++) {
        if(j%128==0) poll();
        Four t,g;
        for(int i=0;i<4;i++) {
            I extra=(i==0 || i==3) ? N-1 : 0;
            Z q=Z(60)*MV*gen();
            t[i]=320*MV+I((q+extra)/N);       // adverse for retention
            g[i]=320*MV+I((q+N-1-extra)/N);   // adverse for inversion
        }
        I slow=11*N+5*I(gen());
        I fast=16*N+5*I(gen());
        if(8*(fast-slow)>=15*N && 2*(fast-slow)<=9*N) hits++;
        for(I m=5;;m*=2) {
            need(m<=10240);
            Input a=grouped(m,m*slow/N,m*fast/N);
            for(int i=0;i<6;i++){
                I q=i<3?slow:fast;
                a.off[i]=(m*q+N-1)/N+(i<3?12:2)*m;
            }
            auto r=follow(1,{},m,a,t);
            if(r.proved) { latest=max(latest,r.tick*10240/m); break; }
            auto b=grouped(m,(m*slow+N-1)/N,(m*fast+N-1)/N);
            for(int i=0;i<6;i++){
                I q=i<3?slow:fast;
                b.off[i]=m*q/N+(i<3?12:2)*m;
            }
            // Shrunk intervals give a lower test. All real ramps end by 28 ps.
            auto f=follow(-1,{},m,b,g,413,false,28*m);
            if(f.proved){
                printf("flips %d by %lld/%lld\n",j+1,(long long)f.tick,(long long)m);
                need(j+1==4728);
                flips++;
                break;
            }
        }
    }
    need(hits==3342 && flips==1);
    printf("two starts: %d matched draws retained by %lld/10240 ps, %d timings inside flip band\n",10000-flips,(long long)latest,hits);
}

void checks(){
    base();
    paired();
    // Sanity controls: a reversed decision cannot certify either point.
    need(!follow(1,{},M,grouped(M,16*M,19*M)).proved);
    need(!follow(-1,{},M,grouped(M,16*M,21*M)).proved);
    for(I a:{8,24}) for(I b:{10,26}){
        int direction=b-a==2?-1:1;
        auto r=follow(direction,{},M,grouped(M,a*M,b*M));
        need(r.proved);
        printf("common starts %lld %lld sign %+d by %lld/1280 ps\n",(long long)a,(long long)b,direction,(long long)r.tick);
    }
    for(int j=0;j<4;j++){
        Four t=bad;
        t[j]=700*MV-t[j];
        printf("other %d cover %d\n",j,cover(0,10*M,1,t));
    }
}

// H means all thresholds hold. F is a proved flip at the adverse vertex.
// I encloses both coordinates strictly between the rails at 100 ps.
char decide(Design p,int mask,int lag) {
    for(I m=5;m<=10240;m*=2){
        Input a;
        if(mask>=0) a=vertex(p,mask,m);
        else {
            I r=lag<=8 ? 51*m/5 : 42*m/5;
            a=grouped(m,r,r+lag*m);
        }
        for(int j=0;j<6;j++)
            need(a.on[j]>=leftEnd[j]*m && a.on[j]<=leftEnd[j]*m+12*p.W*m/5);
        auto upper=follow(1,p,m,a);
        if(upper.proved) return 'H';
        auto lower=follow(-1,p,m,a);
        if(lower.proved) return 'F';
        // A failed construction returns tick zero. Use only complete enclosures.
        if(mask<0 && upper.tick==100*m && lower.tick==100*m &&
           min(lower.d[0],lower.d[1])>V/5 && max(upper.d[0],upper.d[1])<4*V/5)
            return 'I';
    }
    return '?';
}
void grid() {
    for(int l=7;l<=13;l++) for(int s=7;s<=13;s++) for(int c=7;c<=13;c++){
        if(3*413*c>2000*l) continue;
        char cut[12]={};
        for(int j=0;j<=10;j++) cut[j]=decide({l,s,c,7},-1,j);
        for(int w=7;w<=13;w++){
            poll();
            char result='H';
            int witness=-1;
            for(int b=0;b<64;b++){
                char val=decide({l,s,c,w},b,0);
                if(val!='H') {witness=b; result=val;}
                if(val=='F') break;
            }
            printf("%d %d %d %d %c %d %s\n",l,s,c,w,result,witness,cut);
        }
    }
}
int main(int argc,char** argv){
    poll();
    if(argc==1) checks();
    else {
        need(argc==2 && string(argv[1])=="grid");
        grid();
    }
}
