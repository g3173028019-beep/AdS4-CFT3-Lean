import AdS4CFT3.TwistedABJMActualAllPhaseLogLabels
/-! A uniform radial-work envelope at every actual physical matter phase,
including near a divisor wall. For u>0 the small-side normalized letter
has modulus exp(-u). Its logarithmic norm is bounded by 1/(exp(u)-1),
so the radial gap cancels the wall divergence. No angular clearance. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def actualGlobalRadialWorkKernel (u:ℝ):ℝ:=if u=0 then 1 else u/(Real.exp u-1)

theorem global_radial_work_kernel_bounds {u:ℝ}(h:0≤u):
    0≤actualGlobalRadialWorkKernel u ∧ actualGlobalRadialWorkKernel u≤1:=by
  by_cases H:u=0
  · simp [actualGlobalRadialWorkKernel,H]
  · have U:0<u:=lt_of_le_of_ne h (Ne.symm H)
    have E:0<Real.exp u-1:=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr U)
    rw [actualGlobalRadialWorkKernel,if_neg H]
    exact ⟨div_nonneg h E.le,(div_le_iff₀ E).mpr (by linarith [Real.add_one_le_exp u])⟩

theorem global_radial_work_kernel_tail {u:ℝ}(h:1≤u):
    actualGlobalRadialWorkKernel u≤2*u*Real.exp (-u):=by
  have U:0<u:=by linarith
  have E:2≤Real.exp u:=by linarith [Real.add_one_le_exp u]
  have P:0<Real.exp u:=Real.exp_pos _
  rw [actualGlobalRadialWorkKernel,if_neg U.ne',Real.exp_neg]
  apply (div_le_iff₀ (show 0<Real.exp u-1 by linarith)).mpr
  have H:1≤2*(Real.exp u-1)/(Real.exp u):=(le_div_iff₀ P).mpr (by linarith)
  calc
    u≤u*(2*(Real.exp u-1)/Real.exp u):=le_mul_of_one_le_right U.le H
    _=2*u*(Real.exp u)⁻¹*(Real.exp u-1):=by ring

theorem small_side_log_norm_envelope (z:ℂ){s:ℝ}(S:‖z‖=s)(s0:0≤s)(s1:s<1):
    |Real.log ‖1-z‖|≤s/(1-s):=by
  have P:0<1-s:=sub_pos.mpr s1
  have L:1-s≤‖1-z‖:=by simpa only [norm_one,S] using norm_sub_norm_le (1:ℂ) z
  have H:‖1-z‖≤1+s:=by simpa only [norm_one,S] using norm_sub_le (1:ℂ) z
  have Q:0<‖1-z‖:=P.trans_le L
  have A:Real.log (1-s)≤Real.log ‖1-z‖:=Real.log_le_log P L
  have B:Real.log ‖1-z‖≤Real.log (1+s):=Real.log_le_log Q H
  have C:-(s/(1-s))≤Real.log (1-s):=by
    calc
      _=1-(1-s)⁻¹:=by field_simp [P.ne'] <;> ring
      _≤_:=Real.one_sub_inv_le_log_of_pos P
  have D:s≤s/(1-s):=(le_div_iff₀ P).mpr (by nlinarith [sq_nonneg s])
  exact abs_le.mpr ⟨C.trans A,B.trans ((Real.log_one_add_le_self (by linarith : -1<s)).trans D)⟩

theorem small_side_radial_log_norm (z:ℂ){u:ℝ}(U:0<u)(S:‖z‖=Real.exp (-u)):
    |Real.log ‖1-z‖|≤1/(Real.exp u-1):=by
  have s1:Real.exp (-u)<1:=by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr U)
  have H:=small_side_log_norm_envelope z S (Real.exp_pos _).le s1
  calc
    _≤Real.exp (-u)/(1-Real.exp (-u)):=H
    _=_:=by
      have E:0<Real.exp u-1:=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr U)
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos u).ne',E.ne'] <;>ring

theorem reciprocal_normalized_log_norm (z:ℂ)(Z:z≠0)(H:1-z≠0):
    Real.log ‖1-z‖=Real.log ‖z‖+Real.log ‖1-z⁻¹‖:=by
  have E:1-z=(-z)*(1-z⁻¹):=by field_simp [Z] <;>ring
  have B:1-z⁻¹≠0:=by intro h;rw [h,mul_zero] at E;exact H E
  rw [E,norm_mul,norm_neg,Real.log_mul (norm_ne_zero_iff.mpr Z) (norm_ne_zero_iff.mpr B)]

#print axioms small_side_radial_log_norm
#print axioms reciprocal_normalized_log_norm
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
