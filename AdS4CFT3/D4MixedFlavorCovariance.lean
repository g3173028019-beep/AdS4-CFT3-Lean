import AdS4CFT3.D4VacuumTangentCone

/-! # Flavor changes of the finite-color vacuum equations

Vanishing of all Hermitian three-brackets, unlike the full norm in the
sextic action, is unchanged under arbitrary invertible complex flavor
changes. The first and second polarized raw equations transform with the
same three-index representation. This is needed to reduce a completely
general nonzero brane stack to the occupied-axis tangent cone; we do not
claim a GL(4) symmetry of an off-shell physical action or inner product. -/
noncomputable section
namespace AdS4CFT3.D4MixedFlavorCovariance
open Matrix
open ABJM (ColorMatrix threeBracket normalizedPotential)
open D4VacuumMatterVariation (Field Tensor raw tangent)
open D4VacuumTangentCone (HasVelocity IsVelocity)
abbrev F:=Fin 4
abbrev Flavor:=Matrix F F ℂ
def mix {n:ℕ} (C:Flavor) (Y:Field n):Field n:=fun a=>∑b,C a b • Y b
def indices {n:ℕ} (C:Flavor) (T:Tensor n):Tensor n:=fun b c d=>
  ∑p,∑q,∑r,(C c p*(C d q*star (C b r))) • T r p q
theorem sum1 {n:ℕ} {I:Type*} [Fintype I] (A:I→ColorMatrix n) (B D:ColorMatrix n) :
    threeBracket (∑p,A p) B D=∑p,threeBracket (A p) B D := by
  simp [threeBracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
theorem sum2 {n:ℕ} {I:Type*} [Fintype I] (A:ColorMatrix n) (B:I→ColorMatrix n) (D:ColorMatrix n) :
    threeBracket A (∑p,B p) D=∑p,threeBracket A (B p) D := by
  simp [threeBracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
theorem sum3 {n:ℕ} {I:Type*} [Fintype I] (A B:ColorMatrix n) (D:I→ColorMatrix n) :
    threeBracket A B (∑p,D p)=∑p,threeBracket A B (D p) := by
  simp [threeBracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
theorem mul1 {n:ℕ} (z:ℂ) (A B D:ColorMatrix n) :
    threeBracket (z • A) B D=z • threeBracket A B D := by
  simp only [threeBracket,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
theorem mul2 {n:ℕ} (z:ℂ) (A B D:ColorMatrix n) :
    threeBracket A (z • B) D=z • threeBracket A B D := by
  simp only [threeBracket,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
theorem mul3 {n:ℕ} (z:ℂ) (A B D:ColorMatrix n) :
    threeBracket A B (z • D)=star z • threeBracket A B D := by
  simp only [threeBracket,star_smul,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
theorem mixed {n:ℕ} (C:Flavor) (X Y Z:Field n) (b c d:F) :
    threeBracket (mix C X c) (mix C Y d) (mix C Z b)=
    indices C (fun r p q=>threeBracket (X p) (Y q) (Z r)) b c d := by
  unfold mix indices
  rw [sum1];apply Finset.sum_congr rfl;intro p _
  rw [sum2];apply Finset.sum_congr rfl;intro q _
  rw [sum3];apply Finset.sum_congr rfl;intro r _
  simp only [mul1,mul2,mul3,smul_smul,mul_assoc]
  congr 1;ring
theorem raw_map {n:ℕ} (C:Flavor) (Y:Field n) : raw (mix C Y)=indices C (raw Y) := by
  funext b c d;apply mixed
theorem tangent_map {n:ℕ} (C:Flavor) (Y Z:Field n) : tangent (mix C Y) (mix C Z)=indices C (tangent Y Z) := by
  funext b c d;simp only [tangent,mixed,indices,smul_add,Finset.sum_add_distrib]
theorem indices_zero {n:ℕ} (C:Flavor) : indices C (0:Tensor n)=0 := by funext b c d;simp [indices]
theorem preserves_vacuum {n:ℕ} (C:Flavor) {Y:Field n} (h:normalizedPotential Y=0) : normalizedPotential (mix C Y)=0 := by
  rw [D4VacuumMatterVariation.raw_zero,raw_map,(D4VacuumMatterVariation.raw_zero Y).mp h,indices_zero]
theorem preserves_velocity {n:ℕ} (C:Flavor) {f:ℝ→Field n} {Z:Field n} (h:HasVelocity f Z) :
    HasVelocity (fun t=>mix C (f t)) (mix C Z) := by
  intro a i j
  simp only [mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact HasDerivAt.fun_sum (fun b _=>(h b i j).const_mul (C a b))
theorem preserves_curve {n:ℕ} (C:Flavor) {Y Z:Field n} (h:IsVelocity Y Z) :
    IsVelocity (mix C Y) (mix C Z) := by
  obtain ⟨f,start,vel,h⟩:=h
  exact ⟨fun t=>mix C (f t),congrArg (mix C) start,preserves_velocity C vel,h.mono fun _=>preserves_vacuum C⟩

theorem one {n:ℕ} (Y:Field n) : mix 1 Y=Y := by
  funext a;simp [mix,Matrix.one_apply,ite_smul]
theorem composition {n:ℕ} (B C:Flavor) (Y:Field n) : mix B (mix C Y)=mix (B*C) Y := by
  funext a;simp only [mix,Matrix.mul_apply,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]
theorem vacuum_iff {n:ℕ} {B C:Flavor} (h:B*C=1) (Y:Field n) :
    normalizedPotential (mix C Y)=0 ↔ normalizedPotential Y=0 := by
  refine ⟨?_,preserves_vacuum C⟩;intro v
  simpa only [composition,h,one] using preserves_vacuum B v
theorem curve_iff {n:ℕ} {B C:Flavor} (h:B*C=1) (Y Z:Field n) :
    IsVelocity (mix C Y) (mix C Z) ↔ IsVelocity Y Z := by
  refine ⟨?_,preserves_curve C⟩;intro v
  simpa only [composition,h,one] using preserves_curve B v

end AdS4CFT3.D4MixedFlavorCovariance
#print axioms AdS4CFT3.D4MixedFlavorCovariance.curve_iff
#print axioms AdS4CFT3.D4MixedFlavorCovariance.tangent_map
