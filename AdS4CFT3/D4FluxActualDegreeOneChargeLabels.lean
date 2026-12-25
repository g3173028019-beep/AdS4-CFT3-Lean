import AdS4CFT3.D4FluxActualCurlExtremalFirstCharge
import AdS4CFT3.D4FluxActualNullHodgeDiagonalFormula

/-! # Exact finite degree-zero/degree-one actual null tensor labels

A polynomial exponent of degree zero is zero; one of degree
one is a unique singleton exponent. These facts give genuine
finite equivalences from the actual homogeneous null shell
indices to the exterior label alone (degree zero) and a pair
of one null-coordinate index and an exterior label (degree
one). This makes the low-degree orientation-sensitive rank
regression an exact finite count and integer trace calculation
of the verified actual spaces, not a computation on an
unrelated representation table. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualDegreeOneChargeLabels
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientHodgeStar (S)
open D4FluxActualNullCoframeTransform (weight)
open D4FluxActualNullFormBasisCharge (tensorWeight polynomialWeight exteriorWeight)
open D4FluxActualNullFormGradedShell (ShellLabel)
open D4FluxActualCurlExtremalFirstCharge (singleton_weight singleton_exponent)
open D4FluxActualNullHodgeDiagonalFormula (diagonalInt)
abbrev ConstantLabel (p:ℕ) (q:ℤ):={s:Set.powersetCard Axis p//exteriorWeight s.1=q}
abbrev LinearLabel (p:ℕ) (q:ℤ):={i:Axis×Set.powersetCard Axis p//weight i.1+exteriorWeight i.2.1=q}
def constantLabel (p:ℕ) (q:ℤ) (s:ConstantLabel p q):ShellLabel 0 p q:=
  ⟨(⟨0,by simp⟩,s.1),by simp [tensorWeight,polynomialWeight,s.2]⟩
theorem constant_bijective (p:ℕ) (q:ℤ):Function.Bijective (constantLabel p q):=by
  constructor
  · intro s t E
    exact Subtype.ext (congrArg (fun i:ShellLabel 0 p q=>i.1.2) E)
  · intro i
    have E:i.1.1.1=0:=by rw [←Finsupp.degree_eq_zero_iff];exact i.1.1.2
    have H:=i.2
    change tensorWeight i.1.1.1 i.1.2.1=q at H
    rw [E] at H
    simp [tensorWeight,polynomialWeight] at H
    refine ⟨⟨i.1.2,H⟩,?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext E.symm) rfl
def constantEquiv (p:ℕ) (q:ℤ):ConstantLabel p q≃ShellLabel 0 p q:=
  Equiv.ofBijective _ (constant_bijective p q)
def linearLabel (p:ℕ) (q:ℤ) (i:LinearLabel p q):ShellLabel 1 p q:=
  ⟨(⟨Finsupp.single i.1.1 1,Finsupp.degree_single _ _⟩,i.1.2),by
    rw [tensorWeight,singleton_weight];exact i.2⟩
theorem linear_bijective (p:ℕ) (q:ℤ):Function.Bijective (linearLabel p q):=by
  constructor
  · intro i j E
    have H:Finsupp.single i.1.1 (1:ℕ)=Finsupp.single j.1.1 1:=
      congrArg (fun s:ShellLabel 1 p q=>s.1.1.1) E
    have N:i.1.1=j.1.1:=by
      by_contra K
      have A:=congrArg (fun f:Axis→₀ℕ=>f i.1.1) H
      simp [Finsupp.single_eq_of_ne K] at A
    exact Subtype.ext (Prod.ext N (congrArg (fun s:ShellLabel 1 p q=>s.1.2) E))
  · intro i
    obtain ⟨j,E⟩:=singleton_exponent i.1.1.2
    have H:=i.2
    change tensorWeight i.1.1.1 i.1.2.1=q at H
    rw [E,tensorWeight,singleton_weight] at H
    refine ⟨⟨(j,i.1.2),H⟩,?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext E.symm) rfl
def linearEquiv (p:ℕ) (q:ℤ):LinearLabel p q≃ShellLabel 1 p q:=
  Equiv.ofBijective _ (linear_bijective p q)
theorem constant_card (p:ℕ) (q:ℤ):
    Fintype.card (ShellLabel 0 p q)=Fintype.card (ConstantLabel p q):=
  (Fintype.card_congr (constantEquiv p q)).symm
theorem linear_card (p:ℕ) (q:ℤ):
    Fintype.card (ShellLabel 1 p q)=Fintype.card (LinearLabel p q):=
  (Fintype.card_congr (linearEquiv p q)).symm
theorem linear_trace (q:ℤ):
    (∑i:ShellLabel 1 4 q,diagonalInt i.1.2.1)=
      ∑i:LinearLabel 4 q,diagonalInt i.1.2.1:=by
  symm
  exact Fintype.sum_equiv (linearEquiv 4 q) _ _ (fun _=>rfl)
end D4FluxActualDegreeOneChargeLabels
#print axioms AdS4CFT3.D4FluxActualDegreeOneChargeLabels.linear_bijective
#print axioms AdS4CFT3.D4FluxActualDegreeOneChargeLabels.linear_trace
