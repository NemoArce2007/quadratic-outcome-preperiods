"""Independent word certificates and recurrence checks. Python 3.10+, no packages."""
from argparse import ArgumentParser
from itertools import chain

A = '00001111222233'
D = '01021213202031'
B = '01021313202231'
C = '04001311222233'
R = '03101021213202'

def rows(k):
    """The k+5 rows in the proof, in their order of play."""
    yield A*k+'03441'
    if k == 1:
        yield '03001411222033'+'01021'
        yield '01321343002011'+'31024'
    else:
        yield '03001411222233'+A*(k-1)+'03041'
        for i in range(2,k):
            yield D*(i-2)+B+C+A*(k-i)+'03041'
        yield D*(k-2)+B+'04001311222033'+'01021'
        if k == 2:
            yield '01321243002011'+'31024313202031'+'01021'
        else:
            yield '01321243002011'+'31024213202031'+D*(k-3)+'01021313202031'+'01021'
    yield '21323203001011'+'21223203001011'*(k-1)+'21223'
    yield '20303101021213'+'20203101021213'*(k-1)+'20203'
    yield '10102121320203'*k+'10102'

def other(k,r):
    """Return the prefix and cycle, for c = 14*k+r > 10 and r != 1."""
    if r == 0:
        return '', A*k+'3344'
    if r == 2:
        return A*k+'004411330044', '11222233000011'*k+'11223333002211440033'
    if r == 3:
        return A*k+'000411132024', '3102021'
    if 4 <= r <= 10:
        return '', A
    if 11 <= r <= 13:
        return '', A*(k+1)+'334'[:r-10]
    raise ValueError(r)

def words(c):
    k,r = divmod(c,14)
    if r != 1:
        return other(k,r)
    rr = list(rows(k))
    if len(rr) != k+5 or any(len(w)!=c+4 for w in rr):
        raise ValueError(('dimensions',c))
    m = (k+3)*(c+4)
    w = ''.join(rr)
    if w[m+3:] != (R*(len(w)//14+1))[:len(w)-m-3]:
        raise ValueError(('tail',c))
    return w[:m+3], R

def expected(c):
    k,r = divmod(c,14)
    if r == 1:
        d = 14*k*k+47*k+10
        return d,d+8,14
    if r == 2:
        return 0,c+10,c+18
    if r == 3:
        return c+5,c+9,7
    return 0,0,14 if 4<=r<=10 else c+4

def direct(c,n):
    """Separate mex and win/loss recursions. No strings or block templates."""
    g = bytearray(n)
    w = bytearray(n)
    moves = (4,6,10,c)
    for i in range(n):
        mask = 0
        wins = False
        for s in moves:
            if i>=s:
                mask |= 1<<g[i-s]
                if not w[i-s]:
                    wins = True
        g[i] = (mask ^ (mask+1)).bit_length()-1
        w[i] = int(wins)
    return g,w

def minima(a,t,p):
    """Assuming p is a period from t, find both minima with a prefix function."""
    word = a[t:t+p]
    pi = [0]*p
    for i in range(1,p):
        j = pi[i-1]
        while j and word[i]!=word[j]:
            j=pi[j-1]
        pi[i]=j+int(word[i]==word[j])
    d = p-pi[-1]
    d = d if p%d==0 else p
    while t and a[t-1]==a[t-1+d]:
        t -= 1
    return t,d

def verify(c):
    u,v = words(c)
    t,p = len(u),len(v)
    # At index t+c, every argument of mex is in the periodic tail.
    n = (c//14+5)*(c+4) if c%14==1 else t+c+p
    g,w = direct(c,n)
    candidate = bytearray(map(int, u+(v*((n-t)//p+1))[:n-t]))
    if g!=candidate:
        i = next(i for i in range(n) if candidate[i]!=g[i])
        raise ValueError(('mex',c,i,candidate[i],g[i]))
    if w!=bytearray(int(x!=0) for x in g):
        raise ValueError(('outcome',c))
    a,b,d = expected(c)
    if minima(w,t,p)!=(a,d) or minima(g,t,p)!=(b,d):
        raise ValueError(('minima',c,minima(w,t,p),minima(g,t,p)))
    return n

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--extra',action='store_true',help='also test every 11 <= c <= 1024 and larger k')
    args = parser.parse_args()
    sets = {
        'row certificate': [14*k+1 for k in range(1,19)],
        'other residues': [14*k+r for k in range(9) for r in range(14)
                           if r!=1 and 14*k+r>10],
    }
    if args.extra:
        sets['cross-check'] = list(chain(range(11,1025), (14*k+1 for k in (100,257,500))))
    for label,cases in sets.items():
        total = sum(verify(c) for c in cases)
        print(f'PASS {label}: {len(cases)} games, {total:,} heaps per recurrence')
    print('c     outcome start    Grundy start     period')
    for k in (1,2,3,4,10,100):
        c = 14*k+1
        a,b,d = expected(c)
        print(f'{c:<6}{a:<17}{b:<17}{d}')

if __name__=='__main__':
    main()
