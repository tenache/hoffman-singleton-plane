"""Does a graph without squares fit as points and lines in PG(2, closure of F_p)?  p=0: complex numbers.
Point of u on line of v for friends u,v; all points different, all lines different."""
import sys, os, subprocess, itertools, concurrent.futures as cf
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fifty_inside import fifty
A50 = [set(a) for a in fifty()]
def sub(keep):
    keep = sorted(keep); new = {v: i for i, v in enumerate(keep)}
    return [{new[w] for w in A50[v] if w in new} for v in keep]
def cut(A):
    """pairs u,v that can never be incident: path u,a,b,v closes a square"""
    n = len(A); N = set()
    for u in range(n):
        for a in A[u]:
            for b in A[a] - {u}:
                for v in A[b] - {a}:
                    if v != u and v not in A[u]: N.add((u, v))
    return N
def forcing(A, seed):
    size = {s: 1 for s in seed}; order = []; used = set()
    while len(size) < len(A):
        best = None
        for v in range(len(A)):
            if v in size: continue
            P = sorted((u for u in A[v] if u in size), key=lambda u: (size[u], u))
            if len(P) >= 2:
                c = (size[P[0]] + size[P[1]], v, P[0], P[1])
                if best is None or c < best: best = c
        if best is None: return None
        c, v, a, b = best; size[v] = c; order.append((v, a, b))
    return order, max(size.values())
def score(A, t):
    f = forcing(A, t)
    if not f: return None
    order = f[0]; size = {x: 1 for x in t}
    used = set()
    for v, a, b in order: size[v] = size[a] + size[b]; used |= {frozenset((v, a)), frozenset((v, b))}
    left = sorted(size[u] + size[v] for u in range(len(A)) for v in A[u] if u < v and frozenset((u, v)) not in used)
    return left[:10], t, order
def seeds(A, N, first=0):
    ok = [v for v in range(len(A)) if (first, v) in N and (v, first) in N]
    return min(x for x in (score(A, (first,) + s) for s in itertools.combinations(ok, 3)) if x)
PRO = '''LIB "elim.lib"; option(redSB); option(noredefine);
proc cross(matrix a, matrix b){ matrix w[1][3]=a[1,2]*b[1,3]-a[1,3]*b[1,2], a[1,3]*b[1,1]-a[1,1]*b[1,3], a[1,1]*b[1,2]-a[1,2]*b[1,1]; return(w);}
proc dot(matrix a, matrix b){return(a[1,1]*b[1,1]+a[1,2]*b[1,2]+a[1,3]*b[1,3]);}
ideal G=0; attrib(G,"isSB",1); int dead=0; ideal NZ; int MAXD=6;
proc red(matrix a){ matrix w[1][3]=reduce(a[1,1],G),reduce(a[1,2],G),reduce(a[1,3],G); return(w);}
proc die(string s){ if(dead==0){ dead=1; "IMPOSSIBLE "+s; } }
proc addnz(poly f){ if(dead){return();} f=reduce(f,G); if(f==0){die("zero"); return();} if(deg(f)<=0 || deg(f)>MAXD){return();}
  ideal F=factorize(f,1); int k; for(k=1;k<=size(F);k++){ if(deg(F[k])>0){ NZ=simplify(NZ+ideal(F[k]),2+4+8);} } }
proc satf(poly f){ addnz(f); }
proc strip(poly f){ if(f==0){return(f);} int k; poly q; for(k=1;k<=size(NZ);k++){ while(f!=0 && deg(f)>=deg(NZ[k]) && reduce(f,std(NZ[k]))==0){f=f/NZ[k];} } return(f);}
proc clean(){ int k; int ch=1; poly h; while(ch && !dead){ ch=0; for(k=1;k<=size(G);k++){ h=strip(G[k]); if(deg(h)<deg(G[k])){ G=std(G+ideal(h)); ch=1; if(reduce(1,G)==0){die("equations"); return();} break; } } } }
proc eq(poly f){ if(dead){return();} f=strip(reduce(f,G)); if(f==0){return();} G=std(G+ideal(f)); if(reduce(1,G)==0){die("equations"); return();} clean(); }
proc fullsat(){ int k; for(k=1;k<=size(NZ);k++){ if(!dead){ def T=sat(G,ideal(NZ[k])); if(typeof(T)=="list"){G=T[1];}else{G=T;} kill T; G=std(G); if(reduce(1,G)==0){die("sat");} } } }
proc satv(matrix a){ if(dead){return();} a=red(a); ideal J=a[1,1],a[1,2],a[1,3]; if(size(J)==0){die("zero vector"); return();} int k; for(k=1;k<=3;k++){ if(a[1,k]!=0 && deg(a[1,k])==0){return();} }
  def T=sat(G,J); if(typeof(T)=="list"){G=T[1];}else{G=T;} kill T; G=std(G); if(reduce(1,G)==0){die("vector");} }
proc norm(matrix w){ if(dead){return(w);} w=red(w); if(w[1,1]==0 && w[1,2]==0 && w[1,3]==0){die("zero vector"); return(w);} poly g=gcd(gcd(w[1,1],w[1,2]),w[1,3]); int k; if(g!=0){ for(k=1;k<=3;k++){w[1,k]=w[1,k]/g;} } return(w);}
'''
def program(A, N, seed, order, case, ch, tail=''):
    V = (['c'] if case == 'A' else []) + [f'{w}{i}' for i in (2, 3) for w in 'xyuw']
    P = ['0,0,1', '1,0,1', 'x2,y2,1', 'x3,y3,1']; L = ['0,0,1', 'c,0,1' if case == 'A' else '0,1,1', 'u2,w2,1', 'u3,w3,1']
    s = f'ring R={ch},({",".join(V)}),dp;\n' + PRO + f'list P,L; int i; for(i=1;i<={len(A)};i++){{P[i]=0;L[i]=0;}}\n'
    if case == 'A': s += 'satf(c);\n'
    done = []
    def place(v):
        t = ''
        for u in sorted(A[v]):
            if u in done: t += f'if(!dead){{eq(dot(P[{u+1}],L[{v+1}])); eq(dot(P[{v+1}],L[{u+1}]));}}\n'
        for u in done:
            for a, b in ((u, v), (v, u)):
                if (a, b) in N: t += f'if(!dead){{satf(dot(P[{a+1}],L[{b+1}]));}}\n'
        done.append(v); return t
    for i, v in enumerate(seed):
        s += f'matrix p{i}[1][3]={P[i]}; P[{v+1}]=p{i}; matrix l{i}[1][3]={L[i]}; L[{v+1}]=l{i};\n' + place(v)
    for v, a, b in order:
        s += f'if(!dead){{P[{v+1}]=norm(cross(L[{a+1}],L[{b+1}]));}} if(!dead){{L[{v+1}]=norm(cross(P[{a+1}],P[{b+1}]));}}\n' + place(v)
    n = len(A)
    s += 'if(!dead){fullsat();}\n'
    s += f'int j; if(!dead){{ for(i=1;i<={n};i++){{ for(j=1;j<i;j++){{ if(!dead){{satv(cross(P[i],P[j]));}} if(!dead){{satv(cross(L[i],L[j]));}} }} }} }}\n'
    s += 'if(!dead){ "FITS dim",dim(G),"mult",mult(G); "GB:"; G; }\n' + tail
    return s
def run(code, t):
    try: return subprocess.run([os.path.expanduser('~/singular/bin/Singular'), '-q'], input=code + '\nquit;\n', capture_output=True, text=True, timeout=t).stdout.strip()
    except subprocess.TimeoutExpired: return 'TIMEOUT'
E_ = min(A50[0])
def petersen():
    """an induced perfect 10 in the 50, by search"""
    for c5 in ([0,1,2,3,4],):
        pass
    # pentagon 0-4 and a pentagram 25-29: in Robertson's numbering of fifty() may differ, so search
    P5 = None
    for a in A50[0]:
        for b in A50[a]-{0}:
            for c in A50[b]-{a}:
                d = A50[c] & A50[0]
                if d and c != 0 and c not in A50[0]:
                    d = next(iter(d))
                    if d != a: P5 = [0,a,b,c,d]; break
            if P5: break
        if P5: break
    # each pentagon with a second disjoint pentagon joined by a matching
    import itertools as it
    out = [[w for w in A50[v]-set(P5)] for v in P5]
    for pick in it.product(*out):
        if len(set(pick)) == 5 and sum(1 for x, y in it.combinations(pick, 2) if y in A50[x]) == 5:
            return set(P5) | set(pick)
PIECES = {
 '36: minus two friends and their friends': set(range(50)) - A50[0] - A50[E_],
 '40: minus a perfect 10': set(range(50)) - petersen(),
 '42: minus a person and their friends': set(range(50)) - A50[0] - {0},
}
if __name__ == '__main__':
    T = int(sys.argv[1]); chars = [int(x) for x in sys.argv[2].split(',')]; want = sys.argv[3:]
    jobs = []
    for name, H in PIECES.items():
        if want and name[:2] not in want: continue
        A = sub(H); N = cut(A); n = len(A)
        ns = n*(n-1) - sum(map(len, A))
        b = seeds(A, N)
        print(name, 'degrees', sorted({len(a) for a in A}), 'strangers forced off:', len(N), 'of', ns, 'seed', b and (b[0], b[1]), flush=True)
        for p in chars:
            for case in 'AB': jobs.append((name[:2], p, case, program(A, N, b[1], b[2], case, p)))
    with cf.ThreadPoolExecutor(20) as ex:
        for (nm, p, case, _), r in zip(jobs, ex.map(lambda j: run(j[3], T), jobs)):
            print(nm, 'char', p, 'case', case, '|', ' '.join(x for x in r.splitlines() if not x.lstrip().startswith('//'))[:400], flush=True)
