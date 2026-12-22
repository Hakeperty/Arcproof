#!/usr/bin/env python3
"""Small programs by chance with products and divisions of two inputs. For each one every input is tried, and then ArcProof is
asked to prove a contract that is true and others that are false. It must never prove a false one, or refuse a true one with
an example. `cargo build --release` first.

  python3 fuzz.py 0 2000      programs number 0 to 1999, with 5 processes
"""
import random,subprocess,sys,pathlib,itertools,re
R=pathlib.Path(__file__).resolve().parents[2]
class Bad(Exception): pass
LO,HI=-128,127
def fit(v):
    if not LO<=v<=HI: raise Bad('fit')
    return v
def gen(rng):
    names=['a','b','c']
    def num(d,ns,con=False):
        if d==0 or rng.random()<.2:
            return ('v',rng.choice(ns)) if rng.random()<.7 else ('n',rng.randint(-4,7))
        op=rng.choice(['+','-','*','*']+([] if con else ['/','%','/','%'])) 
        if con and rng.random()<.25: return (rng.choice('/%'),num(d-1,ns,con),('n',rng.choice([2,3,-2,5])))
        return (op,num(d-1,ns,con),num(d-1,ns,con))
    def bol(d,ns,con=False):
        if d==0 or rng.random()<.4:return (rng.choice(['<','<=','==','!=','>','>=']),num(1,ns,con),num(1,ns,con))
        o=rng.choice(['and','or','not']+(['implies'] if con else []))
        return (o,bol(d-1,ns,con)) if o=='not' else (o,bol(d-1,ns,con),bol(d-1,ns,con))
    body=[]; ns=names[:]; muts=[]
    def stmts(d,ns):
        out=[];ns=ns[:]
        for _ in range(rng.randint(1,3)):
            k=rng.random()
            if k<.35 or d==0 and k<.6:
                n='t%d'%len(cnt); cnt.append(1); e=num(rng.choice([1,1,2]),ns); out.append(('let',n,e)); ns.append(n); mm.append((n,ns))
                loc.append(n)
            elif k<.6 and [m for m in loc if m in ns]:
                out.append(('set',rng.choice([m for m in loc if m in ns]),num(rng.choice([1,1,2]),ns)))
            elif d>0:
                t=stmts(d-1,ns); e=stmts(d-1,ns) if rng.random()<.6 else []
                if rng.random()<.3: t.append(('ret',num(1,ns)))
                out.append(('if',bol(1,ns),t,e))
        return out
    cnt=[];mm=[];loc=[]
    def tops():
        out=stmts(2,ns); ex=ns+[s[1] for s in out if s[0]=='let']
        return out+[('ret',num(1,ex))]
    b=tops()
    r=rng.choice([3,6,9])
    ens=[bol(1,names+['r'],True) for _ in range(rng.randint(1,2))]
    return r,b,ens
def s(e):
    if e[0]=='v':return e[1]
    if e[0]=='n':return str(e[1])
    if e[0]=='not':return f'(not {s(e[1])})'
    return f'({s(e[1])} {e[0]} {s(e[2])})'
def show(b,i=2):
    o=''
    for x in b:
        p=' '*i
        if x[0]=='let':o+=f'{p}let mut {x[1]}: i8 = {s(x[2])};\n'
        elif x[0]=='set':o+=f'{p}{x[1]} = {s(x[2])};\n'
        elif x[0]=='ret':o+=f'{p}return {s(x[1])};\n'
        else:o+=f'{p}if {s(x[1])} {{\n{show(x[2],i+2)}{p}}} else {{\n{show(x[3],i+2)}{p}}}\n'
    return o
def ev(e,env,con=False):
    k=e[0]
    if k=='v':return env[e[1]]
    if k=='n':return e[1]
    if k=='and':return ev(e[1],env,con) and ev(e[2],env,con)
    if k=='or':return ev(e[1],env,con) or ev(e[2],env,con)
    if k=='implies':return (not ev(e[1],env,con)) or ev(e[2],env,con)
    if k=='not':return not ev(e[1],env,con)
    x,y=ev(e[1],env,con),ev(e[2],env,con)
    if k in('<','<=','==','!=','>','>='):return {'<':x<y,'<=':x<=y,'==':x==y,'!=':x!=y,'>':x>y,'>=':x>=y}[k]
    if k=='+':v=x+y
    elif k=='-':v=x-y
    elif k=='*':v=x*y
    else:
        if y==0:raise Bad('zero')
        q=abs(x)//abs(y)*(1 if (x<0)==(y<0) else -1); 
        if not con:fit(q)
        v=q if k=='/' else x-q*y
    return v if con else fit(v)
def go(b,env):
    for x in b:
        if x[0] in('let','set'):env[x[1]]=ev(x[2],env)
        elif x[0]=='ret':return ev(x[1],env)
        else:
            r=go(x[2] if ev(x[1],env) else x[3],env)
            if r is not None:return r
def ask(name,src):
    f=R/'target/tmp/fuzz'/f'{name}.arcp'; f.write_text(src)
    try:o=subprocess.run([R/'target/release/arcproof','check',f],capture_output=True,text=True,timeout=2).stderr
    except subprocess.TimeoutExpired: f.unlink(); return ['late']
    c=re.findall(r': (AP\d+)',o); return c
def one(seed):
    """Works out by trying every input what the program really does, then asks for a true and for a false contract."""
    rng=random.Random(seed); r,b,_=gen(rng)
    head=f'fn f(a: i8, b: i8, c: i8) -> (r: i8)\n  requires -{r} <= a and a <= {r} and -{r} <= b and b <= {r} and 0 <= c and c <= {r}\n'
    body='{\n'+show(b)+'}\n'; seen={}; bad=None
    for a,bb,c in itertools.product(range(-r,r+1),range(-r,r+1),range(0,r+1)):
        try: seen[a,bb,c]=go(b,dict(a=a,b=bb,c=c))
        except Bad as x: bad=str(x); break
    out=[]
    def judge(tag,ens,true):
        c=ask(f'{seed}{tag}',head+ens+body); f=R/'target/tmp/fuzz'/f'{seed}{tag}.arcp'
        if c==['late'] or (c and all(x in('AP0390','AP0392') for x in c)): res='unsettled'
        elif any(x<'AP0300' for x in c): res='invalid'
        elif 'AP0391' in c: res='AP0391'; print('AP0391',seed,flush=True)
        elif not c: res='proven' if true else 'UNSOUND'
        else: res='refused' if not true else 'WRONGLY REFUSED'
        if res.isupper(): print(res,seed,tag,c,flush=True)
        else: f.unlink(missing_ok=True)
        out.append(('true ' if true else 'false ')+res)
    if bad: judge('x','',False); return out
    lo,hi=min(seen.values()),max(seen.values())
    if lo==hi: judge('t',f'  ensures r == {lo}\n',True); return out
    judge('t',f'  ensures {lo} <= r and r <= {hi}\n',True)
    judge('h',f'  ensures {lo} <= r and r <= {hi-1}\n',False)
    # one single value that is not reached there
    k=rng.choice(list(seen)); 
    judge('p',f'  ensures (a == {k[0]} and b == {k[1]} and c == {k[2]}) implies r == {seen[k]}\n',True)
    judge('q',f'  ensures (a == {k[0]} and b == {k[1]} and c == {k[2]}) implies r != {seen[k]}\n',False)
    return out
if __name__=='__main__':
    from collections import Counter
    from concurrent.futures import ProcessPoolExecutor
    (R/'target/tmp/fuzz').mkdir(parents=True,exist_ok=True)
    a,b=int(sys.argv[1]),int(sys.argv[2])
    with ProcessPoolExecutor(5) as p: r=Counter();[(r.update(x),(r.update(n=1) or r['n']%200==0 and print(dict(r),flush=True))) for x in (p.map(one,range(a,b),chunksize=4))]; print('END',dict(r))
