import sys
# usage: gen.py fam(214|303) m chunks
S='/private/tmp/claude-501/s/201607267627/scratchpad/'
fam,m,nch=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
src=S+('f26.txt' if fam=='214' else 'f91.txt')
ks=sorted(int(l.split()[1]) for l in open(src) if l.split() and int(l.split()[0])==m)
cl=m+4
sz=(len(ks)+nch-1)//nch
for c in range(nch):
    part=ks[c*sz:(c+1)*sz]; L=chr(65+c)
    if fam=='214':
        name=f'WholeClassMergers{m}{L}'; imp='WholeClassMergers'; b='10'
        chk=f'merges {m} k {cl} {cl}'
        q=f'q_of_merges hp ((List.all_eq_true.mp classes_ok) _ hk) t'
        title=f'(2;1,4) parents `B = 10 + 144 k`'
    else:
        name=f'WholeClassMergersRow303D{m}{L}'; imp='WholeClassMergersRow'; b='91'
        chk=f'mergesRow 91 144 {m} k {cl} {cl}'
        q=f'q_of_mergesRow hp (by norm_num) ((List.all_eq_true.mp classes_ok) _ hk) t'
        title=f'row (3;0,3), `B = 91 + 144 k`'
    s=f'''import Collatz.Community.Ledger.{imp}

/-! # Whole-class mergers of the {title} at depth `m = {m}`, part {L} of {nch}

{len(part)} minimal classes `k ≡ k₀ mod 2^{m}` (part {L} of the {len(ks)} at this depth) on which `B` and `9B - 1`
reach the same affine form after {cl} steps each. Checked by `decide +kernel`. -/

namespace CollatzConjecture.{name}
open CollatzConjecture {imp}

def classes : List ℕ := [{", ".join(map(str,part))}]

theorem classes_ok : classes.all (fun k => {chk}) = true := by
  decide +kernel

theorem classes_q {{P : ℕ → Prop}} (hp : ∀ n, P n ↔ P (shortcutStep n)) {{k₀ : ℕ}}
    (hk : k₀ ∈ classes) (t : ℕ) :
    P ({b} + 144 * (k₀ + 2 ^ {m} * t)) ↔ P (9 * ({b} + 144 * (k₀ + 2 ^ {m} * t)) - 1) :=
  {q}

#print axioms classes_q
end CollatzConjecture.{name}
'''
    open(f'out/{name}.lean','w').write(s); print(name,len(part),len(s))
