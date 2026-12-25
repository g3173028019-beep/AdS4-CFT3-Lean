import AdS4CFT3.ThermalHairHorizonTransport

/-!
# Retarded normal-jet memory set by the physical surface gravity

The first radial horizon jet has an integrating factor. Its memory
of the initial jet is exp[−2π T (v−v₀)] on the actual finite-hair
branch; its driven contribution is a causal convolution of the scalar
horizon amplitude with that same exponential. This concerns the local
jet, not a universal late-time decay rate for the full bulk solution.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

variable {R κh Uh : ℝ} {D F U : ℝ→ℝ} {h : QBFArealChart→ℝ}

lemma qChar_retarded_factor_jet (rate t1 t : ℝ) :
    HasDerivAt (fun x=>Real.exp (rate*(x-t1))) (rate*Real.exp (rate*(t-t1))) t := by
  apply (((hasDerivAt_id' t).sub_const t1).const_mul rate).exp.congr_deriv; ring

theorem qChar_first_jet_memory (G : QCharNormalGeometry R κh Uh D F U)
    (Y : QCharacteristicWave R D F U (qBFFamilySlice h) (qBFParamPartial h))
    (C : ∀ t r,R≤r → ContDiffAt ℝ 2 h (t,r)) (t0 t1 : ℝ) :
    qCharTipJet R h t1=Real.exp (κh/2*(t0-t1))*qCharTipJet R h t0+
      qCharTipGain R κh Uh*(∫t in t0..t1,Real.exp (κh/2*(t-t1))*h (t,R)) := by
  let j:=qCharTipJet R h; let g:=qCharTipGain R κh Uh; let rate:=κh/2
  have J (t : ℝ) : HasDerivAt (fun x=>Real.exp (rate*(x-t1))*j x) (g*(Real.exp (rate*(t-t1))*h (t,R))) t := by
    apply ((qChar_retarded_factor_jet rate t1 t).fun_mul (qChar_horizon_transport G Y C t)).congr_deriv
    dsimp only [rate,j,g]; ring
  have c:Continuous (fun t=>h (t,R)):=continuous_iff_continuousAt.mpr
    (fun t=>(qBFparam_slice_jet ((C t R le_rfl).differentiableAt (by norm_num))).continuousAt)
  have expc:Continuous (fun t=>Real.exp (rate*(t-t1))):=by fun_prop
  have e:Continuous (fun t=>g*(Real.exp (rate*(t-t1))*h (t,R))):=(expc.mul c).const_mul g
  have eqn:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>J t) (e.intervalIntegrable (μ:=volume) t0 t1)
  rw [intervalIntegral.integral_const_mul,sub_self,mul_zero,Real.exp_zero,one_mul] at eqn
  change j t1=Real.exp (rate*(t0-t1))*j t0+g*(∫t in t0..t1,Real.exp (rate*(t-t1))*h (t,R))
  linarith only [eqn]

/-- A quiet horizon with zero scalar amplitude retains only its
exponentially redshifted initial normal jet. -/
theorem qChar_quiet_tip (G : QCharNormalGeometry R κh Uh D F U)
    (Y : QCharacteristicWave R D F U (qBFFamilySlice h) (qBFParamPartial h))
    (C : ∀ t r,R≤r → ContDiffAt ℝ 2 h (t,r)) {t0 t1 : ℝ} (quiet : ∀ t∈[[t0,t1]],h (t,R)=0) :
    qCharTipJet R h t1=Real.exp (κh/2*(t0-t1))*qCharTipJet R h t0 := by
  have I:(∫t in t0..t1,Real.exp (κh/2*(t-t1))*h (t,R))=0:=by
    calc
      _ = ∫ _ in t0..t1,(0:ℝ) := by apply intervalIntegral.integral_congr; intro t p; dsimp only; rw [quiet t p,mul_zero]
      _ = _ := by simp
  simpa only [I,mul_zero,add_zero] using qChar_first_jet_memory G Y C t0 t1

def qOrderedTipPotential (g γ a : ℝ):=qHairyUTip g γ (qTR g γ a)
  (Real.exp (-(qSolvedLapse γ (qPVC id (qTY g γ) a) 1))) (qPVC id (qTY g γ) a 1)
  (qVUC id (qTY g γ) a 1*(-2/qTR g γ a))

theorem actual_ordered_surface_gravity (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
      QCharNormalGeometry (qTR g γ a) (4*Real.pi*qMatchedTemperature g γ a) (qOrderedTipPotential g γ a)
        (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a) := by
  filter_upwards [qThermal_path g γ] with a P
  have r:=P.1.radius
  have T:QHairyPhysicalTip (qTR g γ a) _ _ _ _ _ _ :=
    ⟨qWPL_limitH (a:=id) γ (qTY g γ) r,qWPM_black_limitH (a:=id) (c:=qTC g γ) g γ (qTY g γ) r,
      qWPV_value_limitH (a:=id) (qTY g γ) r,qWPV_deriv_limitH (a:=id) (qTY g γ) r⟩
  have W:=qChar_normal_geometry_of_ekg P.2.self_of_nhds T
  rw [←qMatchedTemperature_actual,qHairLocalT,show ∀ x : ℝ,4*Real.pi*(x/(4*Real.pi))=x from
    fun x=>by field_simp [Real.pi_ne_zero] ]
  exact W

theorem actual_ordered_positive_temperature (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,0<qMatchedTemperature g γ a := by
  have L: Tendsto (qFixedTau g γ) (𝓝 0) (𝓝 2):=by
    rw [←qFixedTau_zero g γ]; exact (fixed_thermal_tangent g γ).hasDerivAt.continuousAt.tendsto
  have t: Tendsto (fun a : ℝ=>a^2) (𝓝 0) (𝓝 0):=by simpa only [zero_pow (by decide : (2:ℕ)≠0)] using (show Tendsto (fun a : ℝ=>a) (𝓝 0) (𝓝 0) from tendsto_id).pow 2
  filter_upwards [(L.comp t).eventually (Ioi_mem_nhds (show (0:ℝ)<2 by norm_num))] with a p
  exact div_pos p (mul_pos (by norm_num) Real.pi_pos)

theorem actual_ordered_horizon_jet_response (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, 0<2*Real.pi*qMatchedTemperature g γ a ∧ ∀ {h : QBFArealChart→ℝ},
      QCharacteristicWave (qTR g γ a) (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a)
        (qBFFamilySlice h) (qBFParamPartial h) →
      (∀ t r,qTR g γ a≤r → ContDiffAt ℝ 2 h (t,r)) → ∀ t0 t1 : ℝ,
      qCharTipJet (qTR g γ a) h t1=
        Real.exp ((2*Real.pi*qMatchedTemperature g γ a)*(t0-t1))*qCharTipJet (qTR g γ a) h t0+
        qCharTipGain (qTR g γ a) (4*Real.pi*qMatchedTemperature g γ a) (qOrderedTipPotential g γ a)*
          (∫t in t0..t1,Real.exp ((2*Real.pi*qMatchedTemperature g γ a)*(t-t1))*h (t,qTR g γ a)) := by
  filter_upwards [actual_ordered_surface_gravity g γ,actual_ordered_positive_temperature g γ] with a I pos
  refine ⟨by positivity,?_⟩
  intro h Y H t0 t1
  simpa only [show 4*Real.pi*qMatchedTemperature g γ a/2=2*Real.pi*qMatchedTemperature g γ a by ring] using
    qChar_first_jet_memory I Y H t0 t1

#print axioms actual_ordered_horizon_jet_response
end
end AdS4CFT3.Scalar.Thermal
