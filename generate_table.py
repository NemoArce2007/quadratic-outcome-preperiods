"""Generate candidate scans, markers and shortest-period proofs for Theorem 3.
The generator is outside the trusted base. Every certificate is checked by Lean.
"""
from pathlib import Path
from generate import ls, word, balance, append, matches
from verify import A, other

X = '11222233000011'
Y = '11223333002211440033'
F = '5'*14
def rep(b,z=''):
    return ['', (b,'x'), z]

def candidates(r,extra=0):
    base=extra + int(r<=10)
    b=r+14*base
    u,v=other(base,r)
    U=rep(A,u) if u else ['']
    V=rep(X if r==2 else A,v) if r in (0,2,11,12,13) else [v]
    block=(v*2)[:14]
    W=rep(block,(v*5)[:b])
    Z=[(v*7)[b:b+len(v)]]
    if r in (0,2,11,12,13):
        # The first c digits of V leave a constant suffix of length p-c.
        Z=[v[b:],(block,'x'),(v*5)[:b]]
    return b,U,V,W,Z

def propose(i,o):
    # Insert loops into a fixed scan. Displacement through either word is
    # justified by zipEq. The short-move history must return to its starting value.
    old='5'*10
    e=[[''],['']]
    base=[matches(t,{'x':0}) for t in [i,o]]
    left=0
    for j in range(1,len(i),2):
        pos=[len(matches(a[:j],{'x':0})) for a in (i,o)]
        for p in range(left,len(base[0])+1):
            pairs=[]
            for a,start,s in zip([i,o],pos,base):
                u=a[j][0]
                if p<start:
                    m=s[p:start]
                    w=(m+u)[:14]
                    if m+u!=w+m:break
                else:
                    m=s[start:p]
                    w=(u+m)[-14:]
                    if u+m!=m+w:break
                pairs.append(w)
            if len(pairs)==2 and (old+base[1][:p])[-10:]==pairs[1][-10:]:
                for m in range(2):
                    e[m][-1]+=base[m][left:p]
                    e[m]+=[(pairs[m],'x'),'']
                left=p
                break
        else:raise ValueError((i,o,j))
    for m in range(2):
        e[m][-1]+=base[m][left:]
    return e

out=[]
add=out.append
def size(w):
    return ('14*x+' if len(w)>1 else '')+str(len(w[-1]))
def bitify(s):
    return ''.join('0' if c=='0' else '1' for c in s)
def mask(t):
    return [bitify(x) if isinstance(x,str) else (bitify(x[0]),'x') for x in t]
def scan(r):
    extra=int(r in (2,3))
    b,U,V,W,Z=candidates(r,extra)
    f=rep(F,'5'*b)
    i=append(f,append(U,V))
    o=append(U,append(V,W))
    a,d=propose(i,o)
    H='5'*10
    h=H
    C=f'14*x+{b}'
    add(f"""
private theorem run{r} (x : Nat) :
    Seen (grundy ({C})) 0 ({word(U)}) ∧
    Seen (grundy ({C})) ({size(U)}) ({word(V)}) ∧
    Period (grundy ({C})) ({size(U)}) ({size(V)}) := by""")
    pieces=[]
    for j,(source,target) in enumerate(zip(a,d)):
        if j%2:source,target=source[0],target[0]
        if not source: continue
        nxt=(h+target)[-10:]
        add(f'  have t{j} : Pass {ls(h)} {ls(source)}\n      {ls(target)} {ls(nxt)} := by rfl')
        pieces.append(f'(t{j}.loop x)' if j%2 else f't{j}')
        h=nxt
    chain=pieces.pop()
    for v in reversed(pieces):
        chain=f'({v}.cat {chain})'
    add(f"""  have tr := {chain}
  have eqi : blank x {b} ++ (({word(U)}) ++ ({word(V)})) =
      ({word(a)}) := by
    change ({word(f)}) ++ (({word(U)}) ++ ({word(V)})) = _
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact {balance(i,a)}
  have eqo : ({word(U)}) ++ (({word(V)}) ++ ({word(W)})) =
      ({word(d)}) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact {balance(o,d)}
  have shift : ({word(V)}) ++ ({word(W)}) =
      ({word(W)}) ++ ({word(Z)}) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    {'' if len(V)>1 else 'exact '+balance(append(V,W),append(W,Z))}
  have lw : ({word(W)}).length = {C} := by simp
  have lu : ({word(U)} : Word).length = {size(U)} := by simp
  have lv : ({word(V)} : Word).length = {size(V)} := by simp
  rw [← eqi, ← eqo] at tr
  have cert := scanCert (init x {b} (by omega)) tr shift lw
  rw [lu,lv] at cert
  exact cert""")

def small(r):
    b,U,V,W,Z=candidates(r)
    u,v,w,z=(a[-1] for a in (U,V,W,Z))
    z=matches(Z,{'x':0})
    add(f"""
private theorem data{r} (x : Nat) :
    Seen (grundy (14*x+{b})) 0 ({word(U)}) ∧
    Seen (grundy (14*x+{b})) ({size(U)}) ({word(V)}) ∧
    Period (grundy (14*x+{b})) ({size(U)}) ({size(V)}) := by
  cases x with
  | zero =>
    have tr : Pass {ls('5'*10)} (blank 0 {b} ++ ({ls(u)} ++ {ls(v)}))
        ({ls(u)} ++ ({ls(v)} ++ {ls(w)})) {ls((u+v+w)[-10:])} := by rfl
    exact scanCert (init 0 {b} (by decide)) tr (a := {ls(z)}) rfl rfl
  | succ x =>
    have a := run{r} x
    simp only [copies_right, List.append_assoc, List.cons_append, List.nil_append,
      Nat.mul_succ, Nat.add_assoc] at *
    exact a""")

def proof(r):
    b,U,V,W,Z=candidates(r)
    v=V[-1]
    m,j={0:('0'+'1'*11,3),2:('01111110',23),3:('110',0),11:('1'*11,4),
         12:('0'+'1'*11,3),13:('0'+'1'*11,3)}.get(r,('01',3))
    z=V[1][0] if len(V)>1 else v
    var='x' if len(V)>1 else '0'
    n='14*x+22' if r==3 else '0'
    get='data' if r in (2,3) else 'run'
    add(f"""
theorem row{r} (x : Nat) :
    Both (14*x+{b}) ({n}) ({size(U)}) ({size(V)}) := by
  obtain ⟨{'pre' if r in (2,3) else '_'},block,g⟩ := {get}{r} x
  have least := primitive (m := {ls(m)}) (X := {ls(z)}) (Z := {ls(v)}) (j := {j}) {var}
    ⟨{ls(v[len(z):])},rfl⟩ (by decide) (by decide)
    ({'Or.inr (by decide)' if var=='x' else 'Or.inl rfl'}) (by decide) block (p := {size(V)}) (by simp) g""")
    if r not in (2,3):
        add('  exact pureCycle (by omega) g least')
    elif r==2:
        tail=['',(X[8:]+X[:8],'x'),v[8:]]
        shifted=rep(X,v[:-1])
        add(f"""  have decomp : ({word(V)}) = {ls(v[:8])} ++ ({word(tail)}) :=
    {balance(V,append([v[:8]],tail))}
  have ex := block
  rw [decomp] at ex
  have matchBits : bits ({word(U)}) = bits ({word(tail)}) := by
    simp only [bits_cat,bits_copies]
    exact {balance(mask(U),mask(tail))}
  have right : Seen (grundy (14*x+16)) (0+(14*x+34)) ({word(tail)}) := by
    rw [show 0+(14*x+34)=14*x+26+{ls(v[:8])}.length by simp]
    exact (Seen.cat.mp ex).2
  have binary := extendBinary g pre right (by simp) matchBits
  refine finish (by omega) g binary least (.inr ?_) (.inl rfl)
  have l := (Seen.cat.mp (show Seen _ _ (({word(rep(A,U[-1][:-1]))}) ++ [4]) from
      (by simp only [List.append_assoc,List.cons_append,List.nil_append]; exact pre))).2.zero
  have h := (Seen.cat.mp (show Seen _ _ (({word(shifted)}) ++ [3]) from
      (by simp only [List.append_assoc,List.cons_append,List.nil_append]; exact block))).2.zero
  simp at l h
  rw [show 14*x+26-1=14*x+25 by omega,show 14*x+25+(14*x+34)=14*x+26+(14*x+33) by omega,l,h]
  decide""")
    else:
        add(f"""  have l : Seen (grundy (14*x+17)) (14*x+21) [3,2,0,2,4] := by
    have eq : ({word(U)}) = ({word(rep(A,U[-1][:-5]))}) ++ [3,2,0,2,4] := by
      simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [eq] at pre
    simpa using (Seen.cat.mp pre).2
  have h : Seen (grundy (14*x+17)) (14*x+21+7) [0,2,0,2,1] := by
    rw [show 14*x+21+7=14*x+26+[3,1].length by simp]
    exact (Seen.cat.mp (show Seen _ _ ([3,1] ++ [0,2,0,2,1]) from block)).2
  have binary : Period (outcome (14*x+17)) (14*x+22) 7 := by
    have r := h.tail
    rw [show 14*x+21+7+1 = 14*x+21+1+7 by omega] at r
    exact extendBinary g l.tail r (by simp) rfl
  refine finish (by omega) g binary least (.inr ?_) (.inr ?_)
  · rw [show 14*x+26-1=14*x+21+4 by omega,
      show 14*x+21+4+7=14*x+21+7+4 by omega,l 4 (by decide),h 4 (by decide)]
    decide
  · unfold outcome
    rw [show 14*x+22-1=14*x+21 by omega,l.zero,h.zero]
    decide""")

if __name__=='__main__':
    add("""import Windows

/-! Generated by generate_table.py. Constant scans are reduced by the kernel,
    arbitrary powers use induction. Each marker is checked in the binary projection. -/
namespace Delay.Table
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000""")
    for r in [0,*range(2,14)]:
        scan(r)
        if r in (2,3):small(r)
        proof(r)
    add('end Delay.Table')
    Path(__file__).with_name('Classes.lean').write_text('\n'.join(line.rstrip() for line in '\n'.join(out).splitlines())+'\n',encoding='utf-8')
