import AdS4CFT3.ThermalHairPolarUVCodazziAlgebra
import AdS4CFT3.ThermalHairPolarUVCodazziJets
import AdS4CFT3.ThermalHairPolarUVTerminalCoefficient

/-!
# Finite background enthalpy from a conserved hyperbolic Einstein integral

The derivative of r²(DS)′/(2D)−rS is exactly D, not unity away from
a vacuum. After subtracting r, the terminal primitive converges by the
BF-controlled lapse gradient. Its limit is the canonical mixed stress
anisotropy P₀−T⁰₀=P₀+ε₀ in the same conformal boundary units.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Real Set Filter Hamilton
open scoped Topology

def enthalpyPrimitive (D S : ℝ→ℝ) (r : ℝ) := r^2*qOrbitSlope D S r/2-r*S r-r
def enthalpyValue (D S : ℝ→ℝ) := limUnder atTop (fun r=>(enthalpyPrimitive D S r:ℂ))

theorem enthalpy_jet {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (er : R<r) (P : DifferentiableAt ℝ φ r) (PP : DifferentiableAt ℝ (deriv φ) r) :
    HasDerivAt (enthalpyPrimitive D S) (D r-1) r := by
  have x:=hasDerivAt_id' r;have h:=qOrbit_slope_jet A er P PP
  apply (((((x.fun_pow 2).fun_mul h).div_const 2).fun_sub (x.fun_mul (A.speedSmooth r er).hasDerivAt)).fun_sub x).congr_deriv
  dsimp only [Nat.reduceSub,pow_one,mul_one]
  field_simp [(A.radius.trans er).ne']
  linear_combination (norm:=ring) (-2)*(A.angular r er)

theorem lapse_two_power {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ) :
    Tendsto (fun r : ℝ=>(r:ℂ)^2*((D r:ℂ)-1)) atTop (𝓝 0) := by
  let p:=fun r : ℝ=>(D r:ℂ)-1;let f:=fun r=>((deriv D r:ℝ):ℂ)
  have J (r : ℝ) (e : R<r):HasDerivAt p (f r) r:=(A.lapseSmooth r e).hasDerivAt.ofReal_comp.sub_const 1
  have dz:Tendsto p atTop (𝓝 0):=by
    have d:Tendsto (fun r=>(D r:ℂ)) atTop (𝓝 1):=by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1:ℝ)).comp F.lapse
    simpa only [p,sub_self] using d.sub_const 1
  have fc:Tendsto (fun r : ℝ=>(r:ℂ)^3*f r) atTop (𝓝 0):=by
    simpa only [f,Function.comp_def,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (fast_lapse_gradient A F)
  have T:=terminal_coefficient (δ:=2) (by norm_num) J dz (L:=0)
    (by norm_num [Real.rpow_natCast] at fc ⊢;exact fc)
  simpa [p,Real.rpow_two] using T

theorem enthalpy_limit {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (P : ∀r,R<r → DifferentiableAt ℝ φ r) (PP : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r) :
    Tendsto (fun r=>(enthalpyPrimitive D S r:ℂ)) atTop (𝓝 (enthalpyValue D S)) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)^3*Codazzi.backgroundDifference (timeSlope D S r:ℂ) (radialWeight D S r:ℂ) (r:ℂ))
      atTop (𝓝 (enthalpyValue D S)) := by
  have T:=lapse_two_power A F
  obtain ⟨c,E⟩:=eventually_atTop.mp ((T.norm.eventually (Iio_mem_nhds (by simp : ‖(0:ℂ)‖<1))).and (eventually_gt_atTop R))
  have rc:= (E c le_rfl).2;have cp:=A.radius.trans rc
  have J (r : ℝ) (e : c≤r) : HasDerivAt (fun r=>(enthalpyPrimitive D S r:ℂ)) ((D r:ℂ)-1) r:=by
    simpa only [Complex.ofReal_sub,Complex.ofReal_one] using (enthalpy_jet A (rc.trans_le e) (P _ (rc.trans_le e)) (PP _ (rc.trans_le e))).ofReal_comp
  have H:=terminal_power cp zero_le_one zero_lt_one J (fun r e=>tail_envelope (j:=fun r=>(D r:ℂ)-1) (cp.trans_le e) (E r e).1.le)
  have N:=inverse_root_first A F
  refine ⟨H.1,?_⟩
  apply (show Tendsto (fun r : ℝ=>normMixed D S r*(enthalpyPrimitive D S r:ℂ)+(r:ℂ)*(normMixed D S r-1)) atTop
      (𝓝 (enthalpyValue D S)) by simpa only [enthalpyValue,one_mul,add_zero] using (N.value.mul H.1).add N.rate).congr'
  filter_upwards [eventually_gt_atTop R] with r e
  dsimp [normMixed,enthalpyPrimitive,Codazzi.backgroundDifference,timeSlope];push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne',Complex.ofReal_ne_zero.mpr (A.speed r e).ne',
    Complex.ofReal_ne_zero.mpr (radial_weight_jet A e).1.ne'] <;> ring

#print axioms enthalpy_limit
end AdS4CFT3.Scalar.Thermal.Polar.UV
