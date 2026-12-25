import AdS4CFT3.D4FluxSingleM2QuadrupoleWick
import AdS4CFT3.D4FluxThreeChargedLens444

/-! # Independent rank-one ABJM value for the three charged 444 fields

Rank-one free-orbifold normal-ordering dictionary. Label the oriented
positive and negative scalar legs by their flavor, and match each flavor
bijectively, not merely up to permutations of identical fields.
For X=z₁²z₂ bar(z₃), Y=z₁²z₃ bar(z₂), V†=bar(z₁)⁴, there are
six distinct propagators and every insertion has degree four. The flavor
matching already forces all edges off the diagonal. This polarizes the
same tensor at tree-level in the bulk and at rank one on the boundary;
the absolute source normalization is *different* between the regimes. -/
noncomputable section
namespace AdS4CFT3.D4FluxRankOneThreeCharged444
abbrev Flavor:=Fin 3
abbrev Node:=Fin 3
def lengths:Flavor→ℕ:=![4,1,1]
abbrev Matching (d:Flavor→ℕ):=∀i:Flavor,Equiv.Perm (Fin (d i))
abbrev Label (d:Flavor→ℕ):=Σi:Flavor,Fin (d i)
/-- Restrict every oriented propagator to its own flavor. There is no
unlabelled-loop factor. Every inverse is again a candidate matching. -/
def propagators {d:Flavor→ℕ} (a:Matching d):Equiv.Perm (Label d):=
  Equiv.sigmaCongrRight a
theorem preserves {d:Flavor→ℕ} (a:Matching d) (l:Label d):
    ((propagators a) l).1=l.1 :=rfl
theorem distinguished {d:Flavor→ℕ} {a b:Matching d}:
    propagators a=propagators b ↔ a=b :=by
  constructor
  · intro H;funext i;ext j
    have E:=congrArg (fun e:Equiv.Perm (Label d)=>(e ⟨i,j⟩).2.val) H
    exact E
  · rintro rfl;rfl
def outgoing (i:Flavor) (j:Fin (lengths i)):Node:=
  if i=0 then (if j.val<2 then 0 else 1) else if i=1 then 0 else 1
def incoming (i:Flavor) (_:Fin (lengths i)):Node:=
  if i=0 then 2 else if i=1 then 1 else 0
theorem normal_ordering (a:Matching lengths) (i:Flavor) (j:Fin (lengths i)):
    outgoing i j ≠ incoming i (a i j) :=by
  fin_cases i <;>simp [outgoing,incoming] <;>split_ifs <;>decide
def edges (a:Matching lengths) (u v:Node):ℕ:=
  ∑i:Flavor,∑j:Fin (lengths i),if outgoing i j=u ∧ incoming i (a i j)=v then 1 else 0
/-- Each of the three unordered pairs of positions is separated by two
scalar propagators. This generates |x-y|⁻² |y-z|⁻² |z-x|⁻², not
an extremal factorization through two pairs of positions. -/
theorem incidence (a:Matching lengths):
    edges a 0 1=1 ∧edges a 1 0=1 ∧edges a 0 2=2 ∧edges a 2 0=0 ∧
    edges a 1 2=2 ∧edges a 2 1=0 :=by
  norm_num [edges,lengths,outgoing,incoming,Fin.sum_univ_three,Fin.sum_univ_four] <;>decide
def count (d:Flavor→ℕ):ℕ:=Fintype.card (Matching d)
theorem count_formula (d:Flavor→ℕ):count d=∏i:Flavor,(d i).factorial :=by
  simp [count,Matching,Fintype.card_pi,Fintype.card_perm]
def twoX:Flavor→ℕ:=![2,1,1]
def twoY:Flavor→ℕ:=![2,1,1]
def twoV:Flavor→ℕ:=![4,0,0]
theorem contractions:count lengths=24 ∧count twoX=2 ∧count twoY=2 ∧count twoV=24 :=by
  norm_num [count_formula,lengths,twoX,twoY,twoV,Fin.prod_univ_three,Nat.factorial]
def normalized:ℝ:=(count lengths:ℝ)/
    (Real.sqrt (count twoX)*Real.sqrt (count twoY)*Real.sqrt (count twoV))
theorem exact_three:normalized^2=6 :=by
  rw [normalized,contractions.1,contractions.2.1,contractions.2.2.1,contractions.2.2.2,
    div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  norm_num
theorem finite_ratio:
    normalized^2=5/12*D4FluxSingleM2QuadrupoleWick.unitOPE 4^2 :=by
  rw [exact_three,D4FluxSingleM2QuadrupoleWick.squared 4 (by decide)];norm_num
theorem common_flavor_tensor {P:ℝ} (H:0<P):
    D4FluxThreeChargedLens444.ope P^2*D4FluxSingleM2QuadrupoleWick.unitOPE 4^2=
      D4FluxChargedQuadrupoleCubic.ope P^2*normalized^2 :=by
  rw [D4FluxThreeChargedLens444.ratio H,finite_ratio];ring
theorem magnetic_charges (k:ℕ) (K:k∣2):
    let m:ℤ:=2/(k:ℤ)
    (k:ℤ)*m=2 ∧ (k:ℤ)*(2*m)=4 ∧ m+m+(-(4/(k:ℤ)))=0 :=by
  rcases (D4FluxThreeChargedLens444.level k).mp K with rfl|rfl <;>norm_num
end AdS4CFT3.D4FluxRankOneThreeCharged444
#print axioms AdS4CFT3.D4FluxRankOneThreeCharged444.exact_three
#print axioms AdS4CFT3.D4FluxRankOneThreeCharged444.common_flavor_tensor
