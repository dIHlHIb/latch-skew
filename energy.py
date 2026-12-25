"""Integer upper envelopes for the two currents at fixed total progress."""
import os

def poll():
    if not os.getenv('STOP_FILE'): return
    if os.path.lexists(os.environ['STOP_FILE']):
        raise SystemExit('stopped')
    v = os.statvfs('.')
    if v.f_bavail*v.f_frsize < 5_260_000_000:
        raise SystemExit('disk limit')

N = 10000
H = 10**9

def envelope(thresholds, end):
    # Work on each sum strip [(i-1)/N,i/N]. Use x as the free variable.
    b,a,f,e = [10*t for t in thresholds]
    h,k = N-b,N-e
    for i in range(1,end+1):
        if i%512==0: poll()
        # list of (coefficient, sign, root) for coefficient * [sign*(x-root)]_+^2
        terms = ((42,-1,i-a),(-56,1,i-h),(56,1,f),(-42,-1,k))
        knots = sorted({0,i}|{r for _,_,r in terms if 0<r<i})
        best = -1000*N*N
        for u,v in zip(knots,knots[1:]):
            # Translate to t=x-u in [0,v-u]. The derivative is 2*(A*t+B).
            A=B=C=0
            for c,s,r in terms:
                if s*(u+v-2*r)>0:
                    A+=c
                    B+=c*(u-r)
                    C+=c*(u-r)**2
            w = v-u
            best = max(best,C,C+w*(2*B+w*A))
            if B>0 and B+w*A<0:
                best = max(best,C-B*B//A)
        worst = best+56*max(h-i+1,0)**2+42*max(k-i+1,0)**2
        if i<=min(a,f):
            worst = min(worst,0)
        yield -worst  # units 1/(200*N*N) at base strength and load

def bound(ds, link=4010, load=10, strength=10, weight=42, audit=False, prefix=None):
    # link in tenths of an aF, factors in tenths, weight in hundredths.
    # Multiply rates by 24000*load*N*N.
    slow = 3*link*N*N
    fast = 6*slow
    cost = weight*slow+100*fast
    area = fs = 0
    for i,d in enumerate(ds,1):
        loss = 120*strength*d
        if loss<0 or (i>N//5 and loss==0): return None
        m = H*cost//(100*(slow+fast-loss)) if slow+fast>loss else H*100
        if slow>loss:
            m = min(m,H*weight*slow//(100*(slow-loss)))
        if fast>loss:
            m = min(m,H*fast//(fast-loss))
        if audit:
            for u,v in ((0,0),(slow,0),(0,fast),(slow,fast)):
                if not (m>0 and 100*m*(u+v-loss)<=H*(weight*u+100*v)):
                    raise ValueError('rate comparison')
        area += m
        if prefix is not None: prefix.append(area)
        if i>N//5:
            fs += (200000*load*N+strength*d-1)//(strength*d)
    margin = area*(200000*load) - (100+weight)*3*link*N*H
    return area,margin,fs

adverse = (380,320,320,380)

def require(ok):
    if not ok:
        raise ValueError('failed check')

def certified():
    poll()
    D=list(envelope(adverse,9360))
    val=bound(D,audit=True)
    require(val==(8554343055774,26086111548000000,44651))
    # The same height and weight fail to exclude first contact at 413.
    require(bound(D,4130,audit=True)[1]<0)
    print("401 aF: area / 1e13 =",val[0],"settling fs =",val[2])
    for lo in range(320,380,10):
        # Worst spread inside the four-dimensional cube.
        t=(lo+10,lo,lo,lo+10)
        a,b,c=bound(envelope(t,9750),4130,audit=True)
        require(b>0 and c<56000)
        print('413 aF cube',lo,lo+10,'mV:',a,c)
    # One sufficient test for each grid location. Cache by C and S.
    for S in range(7,14):
        for C in range(7,14):
            poll()
            bounds=[]
            require(bound(D,413*C,10,S,audit=True,prefix=bounds) is not None)
            for L in range(7,14):
                if 3*413*C>2000*L: continue
                last=next((i for i,area in enumerate(bounds,1) if area*200000*L > 142*3*413*C*N*H),None)
                if last is None: continue
                fs=sum((200000*L*N+S*d-1)//(S*d) for d in D[N//5:last])
                for W in range(7,14):
                    if fs+20000+2400*W<=100000:
                        yield L,S,C,W
