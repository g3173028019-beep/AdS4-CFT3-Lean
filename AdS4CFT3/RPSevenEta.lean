import AdS4CFT3.RPSevenMellinSum
/-! The true analytic continuation (not just an Abel assignment) of the
signed Dirac series of the two computed RP⁷ polynomial eigenmode towers.
It agrees with the Dirichlet sum for Re s>7, is holomorphic on Re s>−1,
and its value at zero flips with the spin structure. -/
noncomputable section
namespace AdS4CFT3.RPSevenEta
open MeasureTheory Set RPSevenEtaRegularization RPSevenMellinSum

theorem kernel_mellin {s:ℂ} (hs:0<s.re):mellin (fun t:ℝ=>(kernel t:ℂ)) s =
    mellin remd s + (constant:ℂ)*Complex.Gamma s:=by
  have hR:MellinConvergent remd s:=mellinConvergent_of_isBigO_rpow_exp zero_lt_one
    (remd_smooth.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi) top bottom (by linarith)
  have hE:IntegrableOn (fun t:ℝ=>(constant:ℂ)*integrand s 1 t) (Ioi 0):=(integrable hs zero_lt_one).const_mul _
  have hI:(∫ t:ℝ in Ioi 0,(constant:ℂ)*integrand s 1 t)=(constant:ℂ)*Complex.Gamma s:=by
    rw [integral_const_mul,integral_term hs zero_lt_one];simp
  rw [←hI,mellin,mellin,←integral_add hR hE];apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht;simp only [remd,integrand,smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_mul,one_mul];ring

theorem eta_series {s:ℂ} (hs:7<s.re):HasSum (fun n:ℕ=>(coefficient n:ℂ)*(1/(mass n:ℂ))^s) (eta s):=by
  have hs':0<s.re:=by linarith
  have H:=(termwise hs).mul_right (Complex.Gamma s)⁻¹
  have hn:=Complex.Gamma_ne_zero_of_re_pos hs'
  convert H using 1
  · funext n;field_simp
  · rw [kernel_mellin hs'];unfold eta;field_simp;ring

def spectral (alternate:Bool) (R:ℝ) (s:ℂ):ℂ:=(if alternate then -1 else 1)*(R:ℂ)^s*eta s

theorem analytic {R:ℝ} (hR:0<R) (alt:Bool) {s:ℂ} (hs: -1<s.re):DifferentiableAt ℂ (spectral alt R) s:=by
  have hn:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
  exact (((differentiableAt_const _).mul (differentiableAt_id.const_cpow (Or.inl hn))).mul (holomorphic hs))

theorem series_at_radius {R:ℝ} (hR:0<R) (alt:Bool) {s:ℂ} (hs:7<s.re):
    HasSum (fun d:ℕ=>(RPSevenDirac.signed (if alt then 1 else 0) d:ℂ)*((R:ℂ)/(mass d:ℂ))^s)
      (spectral alt R s):=by
  have H:=(eta_series hs).mul_left ((if alt then -1 else 1)*(R:ℂ)^s)
  convert H using 1
  funext d
  rw [show (R:ℂ)/(mass d:ℂ)=(R:ℂ)*(1/(mass d:ℂ)) by ring,Complex.ofReal_mul_cpow hR.le]
  unfold coefficient;cases alt <;> simp only [Bool.false_eq_true,if_false,if_true,RPSevenDirac.alternate,Int.cast_neg,
    Complex.ofReal_intCast] <;> ring
  rfl

theorem spin_eta (R:ℝ) :spectral false R 0=(-1/16:ℂ) ∧ spectral true R 0=(1/16:ℂ):=by
  norm_num [spectral,at_zero]

end AdS4CFT3.RPSevenEta
#print axioms AdS4CFT3.RPSevenEta.series_at_radius
#print axioms AdS4CFT3.RPSevenEta.analytic
#print axioms AdS4CFT3.RPSevenEta.spin_eta
