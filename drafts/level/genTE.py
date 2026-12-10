import json,sys
g=int(sys.argv[1]); out=sys.argv[2]
K=3**(g+2); H=3**g
src=open('TowerJumpLevelThree.lean').read().split('\n')
head='\n'.join(src[:254])
NS='TernaryExactG%d'%g
head=head.replace('namespace CollatzConjecture.TowerJumpLevelThree','namespace CollatzConjecture.'+NS)
# docstring
i=head.index('/-!'); j=head.index('-/')+2
doc=f'''/-!
# The exact-height ternary tower comparison at height {g} is the Collatz conjecture

Anton's comparison (K) reads `P t ↔ P (9 t + 8)` at `t = 3^g w - 1`, that is
`P (3^g w - 1) ↔ P (3^(g+2) w - 1)`. This file proves that its forward half alone,
`P ({H} w - 1) → P ({K} w - 1)` only for positive `w` not divisible by 3 (so `3^{g}` is the exact power
of 3 in `3^{g} w`), together with shortcut invariance and `P 1`, gives `P n` for every positive `n`.
So for `ReachesOne` it is equivalent to the conjecture. The unrestricted version is `TernaryTowerG{g}`.

The proof is a certificate in the style of `TowerJumpLevelThree`. Write `F x = P (x - 1)`. The
shifted indices `x = t + 3` split into arithmetic progressions, and on each one a recorded word of
moves leads to a strictly smaller index at least two. The moves are the two shortcut edges, the free
merge `F x ↔ F (3 x)` at `x ≡ 3 (mod 4)`, and the ternary jump from `{H} u` to `{K} u`, written `p`.
-/'''
head=head[:i]+doc+head[j:]
head=head.replace('/-- The level-3 binary comparison. -/\ndef Binary (P : ℕ → Prop) : Prop := ∀ u : ℕ, 0 < u → P (8*u-1) → P (16*u-1)',
 f'/-- The ternary tower comparison at exact height {g}. -/\ndef Ternary (P : ℕ → Prop) : Prop := ∀ u : ℕ, 0 < u → u % 3 ≠ 0 → P ({H}*u-1) → P ({K}*u-1)')
head=head.replace('(hb : Binary P)','(hb : Ternary P)')
head=head.replace('| .binaryDown => (x.1/2,x.2/2)','| .binaryDown => (x.1/9,x.2/9)')
head=head.replace('let u : Aff := (x.1/16,x.2/16)',f'let u : Aff := (x.1/{K},x.2/{K})')
head=head.replace('aligns 16 u 0 1 x && aligns 8 u 0 1 y',f'decide (u.1 % 3 = 0 ∧ u.2 % 3 ≠ 0) && aligns {K} u 0 1 x && aligns {H} u 0 1 y')
head=head.replace('have eqK : 16*atIndex',f'have eqK : {K}*atIndex').replace('have eqH : 8*atIndex',f'have eqH : {H}*atIndex')
head=head.replace('''    obtain ⟨ab,eH⟩ := Bool.and_eq_true_iff.mp hm
    obtain ⟨positive,eK⟩ := Bool.and_eq_true_iff.mp ab''','''    obtain ⟨ab,eH⟩ := Bool.and_eq_true_iff.mp hm
    obtain ⟨ab2,eK⟩ := Bool.and_eq_true_iff.mp ab
    obtain ⟨positive,m3⟩ := Bool.and_eq_true_iff.mp ab2
    obtain ⟨u0,u2⟩ := of_decide_eq_true m3
    have hu3 : atIndex u t % 3 ≠ 0 := by
      unfold atIndex; rw [Nat.add_mod, Nat.mul_mod, u0]; simpa using u2''')
head=head.replace('exact hb (atIndex u t) (pos u (of_decide_eq_true positive))','exact hb (atIndex u t) (pos u (of_decide_eq_true positive)) hu3')
assert 'Binary' not in head.replace('binaryDown',''), [l for l in head.split('\n') if 'Binary' in l]
tree=json.load(open('tc3tree%d.json'%g))
def term(t):
    if t[0]=='L': return '(Tree.leaf "%s")'%t[1]
    if t[1]==2: return '(Tree.two %s %s)'%(term(t[2]),term(t[3]))
    return '(Tree.three %s %s %s)'%(term(t[2]),term(t[3]),term(t[4]))
body=f'''
set_option Elab.async false

private def cert : Tree :=
  {term(tree)}

omit hp in
private theorem cert_ok : validTree cert 1 3 = true := by decide +kernel

include hb in
private theorem root_sound : Descent P 1 3 := validTree_sound hp hb cert 1 3 cert_ok
'''
k=[i for i,l in enumerate(src) if l.startswith('/-- **Level 3')][0]-1
tail='\n'.join(src[k:])
tail=tail.split('omit hp in\n/-- The Collatz conjecture is equivalent to the forward tower jump')[0]
tail=tail.replace('**Level 3 suffices.** A shortcut-invariant label with `P 1` and the level-3 binary comparison',
 f'**Height {g} suffices.** A shortcut-invariant label with `P 1` and the ternary comparison at height {g}')
tail=tail.replace('theorem label_of_binary','theorem label_of_ternary').replace('label_of_binary reaches','label_of_ternary reaches')
tail=tail.replace('  · intro H u hu _\n','  · intro H u hu _ _\n')
tail=tail.replace('/-- The Collatz conjecture is equivalent to the level-3 binary comparison. -/\ntheorem collatz_iff_binary :\n    (∀ n, 0 < n → ReachesOne n) ↔ Binary ReachesOne',
 f'/-- The Collatz conjecture is equivalent to the exact-height ternary tower comparison at height {g}. -/\ntheorem collatz_iff_ternary :\n    (∀ n, 0 < n → ReachesOne n) ↔ Ternary ReachesOne')
tail+='#print axioms label_of_ternary\n#print axioms collatz_iff_ternary\n\nend CollatzConjecture.'+NS+'\n'
open(out,'w').write(head+'\n'+body+'\n'+tail)
