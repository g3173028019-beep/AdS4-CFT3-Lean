import AdS4CFT3.DiskQESCovariantConeBoundaryJet

/-!
# Resolved contact and nonlocal response of a finite noncircular light-cone cut

For an arbitrary trigonometric inverse radius b, not just a single
quadrupole, the actual graph is b+t² b″/2+t³ P₃b/3+o(t³).
Its true radial current minus b″/t tends to P₃b. Here P₃ has
symbol |k|(|k|²−1); the zero and translation modes drop out.
The embedding on a physical cone requires a positive inverse radius.
The linear integral identities also hold for signed test sources.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.ConeKernel.Spectrum
open AdS4CFT3.DiskQES.Covariant Harmonic Renyi.Disk

def finiteRim (F : Finset ℕ) (c s : ℕ→ℝ) (b φ : ℝ) := b+∑ n ∈ F,wave n (c n) (s n) φ
def contact (F : Finset ℕ) (c s : ℕ→ℝ) (φ : ℝ) := ∑ n ∈ F,(n:ℝ)^2*wave n (c n) (s n) φ
def fractional (F : Finset ℕ) (c s : ℕ→ℝ) (φ : ℝ) := ∑ n ∈ F,(n:ℝ)*((n:ℝ)^2-1)*wave n (c n) (s n) φ

theorem convolution_sum (F : Finset ℕ) {f : ℕ→ℝ→ℝ} (C : ∀n,Continuous (f n))
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    extension (fun y=>∑ n ∈ F,f n y) t φ=∑ n ∈ F,extension (f n) t φ := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact physical_constant T 0 φ
  | @insert n I N H =>
    simp only [Finset.sum_insert N]
    rw [extension_additive (b:=f n) (c:=fun y=>∑ k ∈ I,f k y) (C n) (continuous_finsetSum _ (fun k _=>C k)) T φ,H]

theorem finite_surface (F : Finset ℕ) (c s : ℕ→ℝ) (b φ : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) :
    extension (finiteRim F c s b) t φ=b+∑n∈F,U n t*wave n (c n) (s n) φ := by
  have C (n:ℕ) : Continuous (wave n (c n) (s n)):=wave_cont _ _ _
  unfold finiteRim
  rw [extension_additive (b:=fun _=>b) (c:=fun y=>∑n∈F,wave n (c n) (s n) y) continuous_const
      (continuous_finsetSum _ (fun n _=>C n)) T φ,physical_constant T,convolution_sum F C T]
  simp_rw [physical_wave T]

theorem actual_contact (F : Finset ℕ) (c s : ℕ→ℝ) (b φ : ℝ) :
    deriv (deriv (finiteRim F c s b)) φ= -contact F c s φ := by
  have A : deriv (finiteRim F c s b)=(fun y=>∑n∈F,waveFlux n (c n) (s n) y) :=
    funext fun y=>((HasDerivAt.fun_sum (u:=F) fun n _=>angular_deriv n (c n) (s n) y).const_add b).deriv
  have B (n:ℕ) : HasDerivAt (waveFlux n (c n) (s n)) (-((n:ℝ)^2*wave n (c n) (s n) φ)) φ := by
    apply (angular_deriv n ((n:ℝ)*s n) (-(n:ℝ)*c n) φ).congr_deriv
    unfold waveFlux wave; ring
  rw [A,(HasDerivAt.fun_sum (u:=F) (fun n _=>B n)).deriv,Finset.sum_neg_distrib]; rfl

theorem finite_current (F : Finset ℕ) (c s : ℕ→ℝ) (b φ : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) :
    radialCurrent (extension (finiteRim F c s b)) φ t=∑n∈F,J n t*wave n (c n) (s n) φ := by
  have A:=((HasDerivAt.fun_sum (u:=F) fun n _=>(UD (n:ℝ) T.1.le T.2).mul_const (wave n (c n) (s n) φ)).const_add b)
  have E : (fun x=>extension (finiteRim F c s b) x φ)=ᶠ[𝓝 t] (fun x=>b+∑n∈F,U n x*wave n (c n) (s n) φ) := by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with t T using finite_surface F c s b φ T
  unfold radialCurrent; rw [(A.congr_of_eventuallyEq E).deriv,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n _
  rw [←mul_assoc]; congr 1; change p t*vel n t=J n t
  simpa only [(UD n T.1.le T.2).deriv] using current (n:ℝ) T.1 T.2

theorem full_finite_neumann (F : Finset ℕ) (c s : ℕ→ℝ) (b φ : ℝ) :
    Tendsto (fun t=>radialCurrent (extension (finiteRim F c s b)) φ t-
      deriv (deriv (finiteRim F c s b)) φ/t) (𝓝[>] 0) (𝓝 (fractional F c s φ)) := by
  have H:=tendsto_finsetSum F (fun n _=>(current_finite_symbol (n:ℝ)).mul_const (wave n (c n) (s n) φ))
  apply H.congr'; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
  rw [finite_current F c s b φ T,actual_contact]; unfold contact
  simp_rw [add_mul]; rw [Finset.sum_add_distrib,neg_div,sub_neg_eq_add,Finset.sum_div]; congr 1; apply Finset.sum_congr rfl; intro n _; ring

theorem full_finite_dirichlet (F : Finset ℕ) (c s : ℕ→ℝ) (b φ : ℝ) :
    Tendsto (fun t=>(extension (finiteRim F c s b) t φ-finiteRim F c s b φ-
      t^2*deriv (deriv (finiteRim F c s b)) φ/2)/t^3) (𝓝[>] 0) (𝓝 (fractional F c s φ/3)) := by
  have H:=tendsto_finsetSum F (fun n _=>(regular_cubic (n:ℝ)).mul_const (wave n (c n) (s n) φ))
  have W : (∑n∈F,((n:ℝ)*((n:ℝ)^2-1)/3)*wave n (c n) (s n) φ)=fractional F c s φ/3 := by
    unfold fractional; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro n _; ring
  rw [W] at H
  apply H.congr'; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
  rw [finite_surface F c s b φ T,actual_contact]; unfold finiteRim contact
  rw [show b+(∑n∈F,U n t*wave n (c n) (s n) φ)-(b+∑n∈F,wave n (c n) (s n) φ)=
    ∑n∈F,(U n t*wave n (c n) (s n) φ-wave n (c n) (s n) φ) by rw [Finset.sum_sub_distrib]; ring]
  simp only [mul_neg,neg_div,sub_neg_eq_add,Finset.mul_sum,Finset.sum_div,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro n _; ring

#print axioms full_finite_neumann
#print axioms full_finite_dirichlet
end AdS4CFT3.DiskQES.ConeKernel.Spectrum
