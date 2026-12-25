import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! # Genuine Gaussian overlap of holomorphic coordinate monomials

In the specified free diagonal holomorphic oscillator model the
Bargmann inner product uses the actual Gaussian weight on ℂ.
For every pair of nonnegative occupations, its true Lebesgue
integral is π times the factorial on the diagonal and zero
off the diagonal. Radial integration is evaluated by Gamma;
off-diagonal cancellation follows by the genuine volume
preserving complex-plane rotation whose character is -1.
Integrability is proved from the real radial moment for
every occupation. This is a Gaussian oscillator-model
inner product, not an assumption about the full interacting
ABJM two-point function. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments
open MeasureTheory
open scoped ComplexConjugate
open Complex

def radial (d:ℕ) (z:ℂ):ℝ:=‖z‖^d*Real.exp (-(‖z‖^2))
def kernel (a b:ℕ) (z:ℂ):ℂ:=conj (z^a)*z^b*(Real.exp (-(‖z‖^2)):ℂ)
theorem radial_integral (d:ℕ):
    (∫z:ℂ,radial d z)=Real.pi*Real.Gamma (((d:ℝ)+2)/2):=by
  have E:=Complex.integral_rpow_mul_exp_neg_rpow (p:=2) (q:=(d:ℝ))
    (by norm_num) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  simpa [radial,Real.rpow_natCast,Real.rpow_two,show (2*Real.pi/2:ℝ)=Real.pi by ring] using E
theorem radial_integrable (d:ℕ):Integrable (radial d) volume:=by
  by_contra H
  have E:=radial_integral d
  rw [integral_undef H] at E
  have P:0<Real.pi*Real.Gamma (((d:ℝ)+2)/2):=
    mul_pos Real.pi_pos (Real.Gamma_pos_of_pos (by positivity))
  exact (ne_of_gt P) E.symm
theorem kernel_norm (a b:ℕ) (z:ℂ):‖kernel a b z‖=radial (a+b) z:=by
  rw [kernel,radial,norm_mul,norm_mul,norm_conj,norm_pow,norm_pow,
    ←pow_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
theorem kernel_integrable (a b:ℕ):Integrable (kernel a b) volume:=by
  apply (radial_integrable (a+b)).mono'
  · have C:Continuous (kernel a b):=by unfold kernel;fun_prop
    exact C.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun z=>(kernel_norm a b z).le)
theorem diagonal_pointwise (a:ℕ) (z:ℂ):kernel a a z=(radial (2*a) z:ℂ):=by
  rw [kernel,radial,mul_comm (conj (z^a)) (z^a),Complex.mul_conj',norm_pow]
  push_cast
  rw [←pow_mul,Nat.mul_comm a 2]
theorem diagonal_integral (a:ℕ):
    (∫ z:ℂ,kernel a a z)=(Real.pi:ℂ)*(a.factorial:ℂ):=by
  simp_rw [diagonal_pointwise]
  rw [integral_complex_ofReal,radial_integral]
  rw [show (((2*a:ℕ):ℝ)+2)/2=(a:ℝ)+1 by push_cast;ring,Real.Gamma_nat_eq_factorial]
  push_cast
  rfl
theorem phase_pair (t:Circle) (a b:ℕ):
    conj ((t:ℂ)^a)*(t:ℂ)^b=(t:ℂ)^((b:ℤ)-(a:ℤ)):=by
  rw [mul_comm,map_pow,←Circle.coe_inv_eq_conj,Circle.coe_inv,zpow_sub₀ (Circle.coe_ne_zero _)]
  simp [div_eq_mul_inv]
theorem rotation_kernel (t:Circle) (a b:ℕ) (z:ℂ):
    kernel a b (rotation t z)=(t:ℂ)^((b:ℤ)-(a:ℤ))*kernel a b z:=by
  unfold kernel
  rw [(rotation t).norm_map,rotation_apply,mul_pow,mul_pow,map_mul,←phase_pair]
  ring
theorem negative_character {a b:ℕ} (h:a≠b):
    ∃t:Circle,(t:ℂ)^((b:ℤ)-(a:ℤ))= -1:=by
  let q:ℤ:=(b:ℤ)-(a:ℤ)
  have D:q≠0:=by dsimp [q];omega
  have Q:(q:ℝ)≠0:=Int.cast_ne_zero.mpr D
  have QC:(q:ℂ)≠0:=Int.cast_ne_zero.mpr D
  let t:=Circle.exp (Real.pi/q)
  refine ⟨t,?_⟩
  change (t:ℂ)^q= -1
  rw [Circle.coe_exp,←Complex.exp_mul_intCast]
  have E:((Real.pi/(q:ℝ):ℝ):ℂ)*Complex.I*(q:ℂ)=(Real.pi:ℂ)*Complex.I:=by
    push_cast
    field_simp [QC] <;>ring
  rw [E,Complex.exp_pi_mul_I]
theorem off_diagonal_integral (a b:ℕ) (h:a≠b):(∫ z:ℂ,kernel a b z)=0:=by
  obtain ⟨t,T⟩:=negative_character h
  have E:= (rotation t).measurePreserving.integral_comp
    (rotation t).toHomeomorph.measurableEmbedding (kernel a b)
  change (∫z:ℂ,kernel a b (rotation t z))=∫z:ℂ,kernel a b z at E
  simp_rw [rotation_kernel,T] at E
  rw [integral_const_mul] at E
  linear_combination (-1/2:ℂ)*E
theorem gaussian_monomial_overlap (a b:ℕ):
    (∫ z:ℂ,kernel a b z)=if a=b then (Real.pi:ℂ)*(a.factorial:ℂ) else 0:=by
  by_cases H:a=b
  · subst b;rw [if_pos rfl,diagonal_integral]
  · rw [if_neg H,off_diagonal_integral a b H]
end AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments
#print axioms AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments.gaussian_monomial_overlap
#print axioms AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments.kernel_integrable
