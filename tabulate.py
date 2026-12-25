"""Join independently generated voltage tests and all-window bounds."""
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
import sys
from energy import certified, require, poll

levels = range(7,14)
fields = ('safe','vertex','coarse','miss','open')
def counts(rows):
    c = Counter(rows)
    return tuple(c[x] for x in fields)

def normalize(l,s,c,w):
    d = gcd(l,gcd(s,c))
    return (l//d,s//d,c//d)

def classify(safe, vertex, mask, cuts):
    require(len(cuts)==11 and set(cuts)<=set('HFI'))
    require((vertex=='H' and mask==-1) or (vertex=='F' and 0<=mask<64))
    if safe:
        require(vertex=='H' and cuts=='H'*11)
        return 'safe'
    if vertex=='F':
        return 'vertex'
    if cuts[3]=='F':
        coarse=cuts[0]+cuts[5]+cuts[10]
        require(set(coarse)<=set('HF'))
        return 'miss' if coarse=='HHH' else 'coarse'
    require(cuts=='H'*11)
    return 'open'

def main(path):
    safe = set(certified())
    classes, reduced = {}, {}
    intermediate = set()
    header = 'load,strength,link,width,vertex_test,mask,lag_0_to_10,class'
    table=[header]
    for line in Path(path).read_text().splitlines():
        l,s,c,w,vertex,mask,cuts=line.split()
        key=tuple(map(int,(l,s,c,w)))
        require(key not in classes)
        label=classify(key in safe,vertex,int(mask),cuts)
        classes[key]=label
        intermediate.update((key,j) for j,ch in enumerate(cuts) if ch=='I')
        # Check invariance of labels across widths and proportional circuits.
        require(reduced.setdefault(normalize(*key),label)==label)
        table.append(','.join([l,s,c,w,vertex,mask,cuts,label]))
    domain={p for p in product(levels,repeat=4) if 3*413*p[2]<=2000*p[0]}
    require(set(classes)==domain and safe<=domain)
    require(counts(classes.values())==(1064,329,700,63,98))
    require(counts(reduced.values())==(152,47,100,3,14))
    require(intermediate=={((13,7,12,w),7) for w in levels})
    print('Columns:',*fields)
    for r in range(4):
        rows=[v for k,v in classes.items() if max(abs(x-10) for x in k)==r]
        print('max deviation',r*10,'percent:',len(rows),counts(rows))
    print('all designs',len(classes),counts(classes.values()))
    print('unique normalized circuits',len(reduced),counts(reduced.values()))
    print('normalized misses:',sorted(k for k,v in reduced.items() if v=='miss'))
    for axis,name in enumerate(('load','strength','link','width')):
        print(name,'70 to 130 percent:',*(classes[tuple(x if i==axis else 10 for i in range(4))]
                                           for x in levels))
    poll()
    out='\n'.join(table)+'\n'
    require(Path('grid.csv').read_text()==out)
    print('PASS: grid.csv matches every recomputed row')

if __name__=='__main__':
    main(sys.argv[1])
