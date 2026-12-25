import AdS4CFT3.D4VacuumCSTransgression
import AdS4CFT3.D4VacuumBiunitaryHessian
import AdS4CFT3.D4VacuumEnhancedQuarticAction

/-! # Actual bifundamental VEV kinetic term and real gauge pairing

With Y⁰=vI and all other background flavors zero, D Y is 2vB.
The color trace pairing of anti-Hermitian connections converts
the complex BF density to the negative real Hilbert--Schmidt
pairing with the curvature dual (F₁₂,F₂₀,F₀₁). Everything before
a spacetime integration is stated at a point; the CS divergence
is still present and the metric signature convention is explicit. -/
noncomputable section
namespace AdS4CFT3.D4VacuumHiggsGaugeMetric
open Matrix Complex
open ABJM (ColorMatrix hilbertSchmidtSq)
open D4VacuumCSTransgression (I3 One Jet pair curvature bf)
open D4VacuumBiunitaryHessian (hs_trace)

def hs {n : ℕ} (A B : ColorMatrix n) : ℝ := (star A*B).trace.re
def dot3 {n : ℕ} (A B : One n) : ℝ := ∑ i,hs (A i) (B i)
def len {n : ℕ} (A : One n) : ℝ := ∑ i,hilbertSchmidtSq (A i)
def dual {n : ℕ} (C : One n) (D : Jet n) : One n :=
  ![curvature C D 1 2,curvature C D 2 0,curvature C D 0 1]
def Skew {n : ℕ} (A : One n) := ∀ i,star (A i)= -A i

theorem self {n : ℕ} (A:ColorMatrix n) : hs A A=hilbertSchmidtSq A := by
  unfold hs;rw [Matrix.trace_mul_comm,← hs_trace];rfl

theorem symm {n : ℕ} (A B:ColorMatrix n) : hs A B=hs B A := by
  have s:=Matrix.trace_conjTranspose (star A*B)
  change (star (star A*B)).trace=star (star A*B).trace at s
  rw [star_mul,star_star] at s;unfold hs
  rw [s];rfl

theorem hs_add {n : ℕ} (A B C:ColorMatrix n) : hs A (B+C)=hs A B+hs A C := by simp [hs,mul_add]
theorem hs_sub {n : ℕ} (A B C:ColorMatrix n) : hs A (B-C)=hs A B-hs A C := by simp [hs,mul_sub]
theorem hs_scale {n : ℕ} (r:ℝ) (A B:ColorMatrix n) : hs A (r • B)=r*hs A B := by
  simp [hs,Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul]

theorem self3 {n : ℕ} (A:One n) : dot3 A A=len A := by simp only [dot3,len,self]
theorem symm3 {n : ℕ} (A B:One n) : dot3 A B=dot3 B A := by unfold dot3;apply Finset.sum_congr rfl;intro i _;apply symm
theorem dot3_add {n : ℕ} (A B C:One n) : dot3 A (B+C)=dot3 A B+dot3 A C := by
  simp only [dot3,Pi.add_apply,hs_add,Finset.sum_add_distrib]
theorem dot3_sub {n : ℕ} (A B C:One n) : dot3 A (B-C)=dot3 A B-dot3 A C := by
  simp only [dot3,Pi.sub_apply,hs_sub,Finset.sum_sub_distrib]
theorem dot3_scale {n : ℕ} (r:ℝ) (A B:One n) : dot3 A (r • B)=r*dot3 A B := by
  simp only [dot3,Pi.smul_apply,hs_scale,Finset.mul_sum]
theorem dot3_add_l {n : ℕ} (A B C:One n) : dot3 (A+B) C=dot3 A C+dot3 B C := by
  rw [symm3 _ C,dot3_add,symm3 C A,symm3 C B]
theorem dot3_sub_l {n : ℕ} (A B C:One n) : dot3 (A-B) C=dot3 A C-dot3 B C := by
  rw [symm3 _ C,dot3_sub,symm3 C A,symm3 C B]
theorem dot3_scale_l {n : ℕ} (r:ℝ) (A B:One n) : dot3 (r • A) B=r*dot3 A B := by
  rw [symm3 _ B,dot3_scale,symm3 B A]
theorem norm_nonneg {n : ℕ} (A:One n) : 0≤len A:=Finset.sum_nonneg fun _ _=>ABJM.hilbertSchmidtSq_nonneg _
theorem norm_zero {n : ℕ} (A:One n) : len A=0 ↔ A=0 := by
  constructor
  · intro h;funext i;apply (ABJM.hilbertSchmidtSq_eq_zero_iff _).mp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>ABJM.hilbertSchmidtSq_nonneg (A j))).mp h i (Finset.mem_univ _)
  · rintro rfl;simp [len,D4VacuumEnhancedQuarticAction.hs_zero]

theorem skew_bf {n : ℕ} {B : One n} (s:Skew B) (C:One n) (D:Jet n) :
    (bf B C D).re= -dot3 B (dual C D) := by
  simp only [bf,D4VacuumCSTransgression.cyclic,pair,dot3,Fin.sum_univ_three,hs,s 0,s 1,s 2,neg_mul,
    Matrix.trace_neg,Complex.neg_re,Complex.add_re,show dual C D 0=curvature C D 1 2 from rfl,
    show dual C D 1=curvature C D 2 0 from rfl,show dual C D 2=curvature C D 0 1 from rfl];ring

def kineticVariation {n : ℕ} (v:ℝ) (C B:One n) (i:I3) : ColorMatrix n :=
  (C i+B i)*(v • (1:ColorMatrix n))-(v • (1:ColorMatrix n))*(C i-B i)

theorem kinetic_occupied {n : ℕ} (v:ℝ) (C B:One n) : kineticVariation v C B=(2*v) • B := by
  funext i
  simp only [kineticVariation,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one,Pi.smul_apply,smul_add,smul_sub]
  module

theorem kinetic_energy {n : ℕ} (v:ℝ) (C B:One n) : len (kineticVariation v C B)=4*v^2*len B := by
  rw [kinetic_occupied,← self3,dot3_scale_l,dot3_scale,self3];ring

end AdS4CFT3.D4VacuumHiggsGaugeMetric
#print axioms AdS4CFT3.D4VacuumHiggsGaugeMetric.kinetic_energy
