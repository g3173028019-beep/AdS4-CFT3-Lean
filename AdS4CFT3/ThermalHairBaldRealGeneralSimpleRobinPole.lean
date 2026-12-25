import AdS4CFT3.ThermalHairBaldRealGeneralComplexPoleRegion
import AdS4CFT3.ThermalHairBaldRealGeneralStrictDerivative
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The actual real growing Robin root is a simple retarded pole

The true source is nonzero in the open right half-plane. The
physical complex BF ratio is analytic there and restricts to the
real response. Its derivative at a positive real growth exponent
has strictly negative real part by the quantitative radial
comparison. At an existing Robin root the physical drive therefore
has a simple zero, and the mixed susceptibility has a nonzero
simple-pole residue, not just a formal source determinant zero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam : ℝ} {rp : 0<R} {hot : 1<3*R^2}

def ResponseFamily.complexRatio (F : ResponseFamily R lam rp hot) (μ : ℝ) (v : ℂ):ℂ:=
  F.complexResponse μ v/F.source v
def ResponseFamily.susceptibility (F : ResponseFamily R lam rp hot) (μ κ : ℝ) (v : ℂ):ℂ:=
  F.source v/F.robinDrive μ κ v

theorem ResponseFamily.complex_ratio_analytic (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) (μ : ℝ) {v : ℂ} (vp : 0<v.re):
    AnalyticAt ℂ (F.complexRatio μ) v:=by
  obtain ⟨A,B⟩:=F.analytic v vp
  exact (B.fun_add (analyticAt_const.fun_mul A)).div A (F.source_nonzero_open lp warm vp)

theorem ResponseFamily.complex_ratio_real (F : ResponseFamily R lam rp hot) (μ : ℝ) {z : ℝ} (zp : 0≤z):
    F.complexRatio μ (z:ℂ)=(F.ratio μ z:ℂ):=by
  obtain ⟨A,B⟩:=F.real_data zp
  unfold ResponseFamily.complexRatio ResponseFamily.complexResponse ResponseFamily.ratio ResponseFamily.β
  rw [A,B,←Complex.ofReal_mul,←Complex.ofReal_add,←Complex.ofReal_div]
  congr 2 <;> simp [Complex.ofReal_re] <;> ring

theorem ResponseFamily.complex_ratio_derivative_re_neg (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {μ z : ℝ} (mp : 0<μ) (zp : 0<z):
    (deriv (F.complexRatio μ) (z:ℂ)).re<0:=by
  have J:HasDerivAt (F.complexRatio μ) (deriv (F.complexRatio μ) (z:ℂ)) (z:ℂ):=
    (F.complex_ratio_analytic lp warm μ (by simpa : 0<(z:ℂ).re)).differentiableAt.hasDerivAt
  have Q:HasDerivAt (F.ratio μ) (deriv (F.complexRatio μ) (z:ℂ)).re z:=by
    apply J.real_of_complex.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds zp] with t h
    rw [F.complex_ratio_real μ h.le];simp
  exact F.strict_derivative_negative lp warm mp zp Q

theorem ResponseFamily.complex_ratio_derivative_nonzero (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {μ z : ℝ} (mp : 0<μ) (zp : 0<z):
    deriv (F.complexRatio μ) (z:ℂ)≠0:=by
  intro e
  have h:=F.complex_ratio_derivative_re_neg lp warm mp zp
  rw [e] at h
  exact (lt_irrefl 0 h)

theorem ResponseFamily.drive_factor_at (F : ResponseFamily R lam rp hot) (μ κ : ℝ) {v : ℂ}
    (N : F.source v≠0):
    F.robinDrive μ κ v=F.source v*((κ:ℂ)-F.complexRatio μ v):=by
  unfold ResponseFamily.robinDrive ResponseFamily.complexRatio
  field_simp [N] <;> ring

theorem ResponseFamily.susceptibility_factor_at (F : ResponseFamily R lam rp hot) (μ κ : ℝ)
    {v : ℂ} (N : F.source v≠0):F.susceptibility μ κ v=((κ:ℂ)-F.complexRatio μ v)⁻¹:=by
  unfold ResponseFamily.susceptibility
  rw [F.drive_factor_at μ κ N,div_eq_mul_inv,mul_inv_rev]
  have e:F.source v*((κ:ℂ)-F.complexRatio μ v)⁻¹*(F.source v)⁻¹=((κ:ℂ)-F.complexRatio μ v)⁻¹:=by
    rw [mul_comm (F.source v),mul_assoc,mul_inv_cancel₀ N,mul_one]
  simpa [mul_assoc] using e

theorem ResponseFamily.robin_root_simple (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {μ κ z : ℝ} (mp : 0<μ) (zp : 0<z)
    (root : F.ratio μ z=κ):
    F.robinDrive μ κ (z:ℂ)=0 ∧
      HasDerivAt (F.robinDrive μ κ) (-(F.source (z:ℂ)*deriv (F.complexRatio μ) (z:ℂ))) (z:ℂ) ∧
      -(F.source (z:ℂ)*deriv (F.complexRatio μ) (z:ℂ))≠0:=by
  have vp:0<(z:ℂ).re:=by simpa
  have U:=F.source_nonzero_open lp warm vp
  have A:HasDerivAt F.source (deriv F.source (z:ℂ)) (z:ℂ):=(F.analytic (z:ℂ) vp).1.differentiableAt.hasDerivAt
  have B:HasDerivAt (F.complexRatio μ) (deriv (F.complexRatio μ) (z:ℂ)) (z:ℂ):=
    (F.complex_ratio_analytic lp warm μ vp).differentiableAt.hasDerivAt
  have e:F.complexRatio μ (z:ℂ)=(κ:ℂ):=by rw [F.complex_ratio_real μ zp.le,root]
  refine ⟨(F.real_robin_drive_iff lp warm μ κ zp.le).mpr root,?_,
    neg_ne_zero.mpr (mul_ne_zero U (F.complex_ratio_derivative_nonzero lp warm mp zp))⟩
  have j:=A.fun_mul ((hasDerivAt_const (z:ℂ) (κ:ℂ)).fun_sub B)
  have d:HasDerivAt (fun v=>F.source v*((κ:ℂ)-F.complexRatio μ v))
      (-(F.source (z:ℂ)*deriv (F.complexRatio μ) (z:ℂ))) (z:ℂ):=by
    apply j.congr_deriv;rw [e];ring
  apply d.congr_of_eventuallyEq
  filter_upwards [(Complex.continuous_re.continuousAt (x:=(z:ℂ))).eventually
    (Ioi_mem_nhds vp)] with v h
  exact F.drive_factor_at μ κ (F.source_nonzero_open lp warm h)

theorem ResponseFamily.simple_pole_residue (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {μ κ z : ℝ} (mp : 0<μ) (zp : 0<z)
    (root : F.ratio μ z=κ):
    Tendsto (fun v : ℂ=>(v-(z:ℂ))*F.susceptibility μ κ v) (𝓝[≠](z:ℂ))
      (𝓝 (-(deriv (F.complexRatio μ) (z:ℂ)))⁻¹) ∧
      (-(deriv (F.complexRatio μ) (z:ℂ)))⁻¹≠0:=by
  let d:=deriv (F.complexRatio μ) (z:ℂ)
  have dn:d≠0:=F.complex_ratio_derivative_nonzero lp warm mp zp
  have vp:0<(z:ℂ).re:=by simpa
  have B:HasDerivAt (F.complexRatio μ) d (z:ℂ):=
    (F.complex_ratio_analytic lp warm μ vp).differentiableAt.hasDerivAt
  have J:HasDerivAt (fun v=>(κ:ℂ)-F.complexRatio μ v) (-d) (z:ℂ):=by
    simpa using (hasDerivAt_const (z:ℂ) (κ:ℂ)).fun_sub B
  have e:F.complexRatio μ (z:ℂ)=(κ:ℂ):=by rw [F.complex_ratio_real μ zp.le,root]
  have T:=J.tendsto_slope.inv₀ (neg_ne_zero.mpr dn)
  refine ⟨?_,inv_ne_zero (neg_ne_zero.mpr dn)⟩
  apply T.congr'
  have p:∀ᶠ v : ℂ in 𝓝[≠](z:ℂ),0<v.re:=
    ((Complex.continuous_re.continuousAt (x:=(z:ℂ))).eventually (Ioi_mem_nhds vp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [p] with v h
  rw [F.susceptibility_factor_at μ κ (F.source_nonzero_open lp warm h)]
  change ((v-(z:ℂ))⁻¹*((κ:ℂ)-F.complexRatio μ v-((κ:ℂ)-F.complexRatio μ (z:ℂ))))⁻¹=_
  rw [e,sub_self,sub_zero,mul_inv_rev,inv_inv]
  ring

#print axioms ResponseFamily.complex_ratio_derivative_nonzero
#print axioms ResponseFamily.robin_root_simple
#print axioms ResponseFamily.simple_pole_residue
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
