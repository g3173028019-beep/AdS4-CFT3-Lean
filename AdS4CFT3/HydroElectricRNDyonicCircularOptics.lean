import AdS4CFT3.HydroElectricRNDyonicOpticalWardLimit
/-!
# Converting the measured longitudinal and Hall optical jets into heat response

This step does not assume differentiability of the optical transfer
matrix on the real axis. It combines the two *punctured* Kubo limits in
the helicity convention σ₊=σxy+iσxx. The W/B² term in the longitudinal
imaginary conductivity is exactly what cancels the thermal 1/ω contact.
-/
noncomputable section
set_option maxHeartbeats 310000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.OpticalWard

def helicity (X Y:ℝ→ℂ) (z:ℝ):ℂ:=Y z+Complex.I*X z
def angleC (n b:ℝ):ℝ:=n/Real.sqrt (chargeWeight n b)
def angleS (n b:ℝ):ℝ:=b/Real.sqrt (chargeWeight n b)
def braneA (n b:ℝ):ℝ:=chargeWeight n b/4

theorem angle_unit {b:ℝ} (bn:b≠0) (n:ℝ):
    (angleC n b)^2+(angleS n b)^2=1 ∧ angleS n b≠0 ∧ 0<braneA n b:=by
  have p:0<chargeWeight n b:=add_pos_of_nonneg_of_pos (sq_nonneg n) (sq_pos_of_ne_zero bn)
  have s:=(Real.sqrt_pos.mpr p).ne'
  refine ⟨?_,div_ne_zero bn s,div_pos p (by norm_num)⟩
  unfold angleC angleS;field_simp [s];rw [Real.sq_sqrt p.le];rfl

theorem helicity_remainder (X Y:ℝ→ℂ) (n b w z:ℝ):
    remainder (helicity X Y) n b w z=(Y z-(n/b:ℝ))/(z:ℂ)^2+
    Complex.I*((X z+Complex.I*(w/b^2:ℝ)*z)/(z:ℂ)^2):=by
  unfold remainder helicity
  linear_combination (norm:=ring) -((w/b^2:ℝ):ℂ)*(z:ℂ)/((z:ℂ)^2)*Complex.I_sq

theorem combine_optics {b:ℝ} (n:ℝ) (X Y:ℝ→ℂ)
    (x:Tendsto (fun z:ℝ=>(X z+Complex.I*(enthalpy n b/b^2:ℝ)*z)/(z:ℂ)^2) (𝓝[≠] 0)
      (𝓝 (((entropyT n b)^2/(b^2*chargeWeight n b):ℝ):ℂ)))
    (y:Tendsto (fun z:ℝ=>(Y z-(n/b:ℝ))/(z:ℂ)^2) (𝓝[≠] 0)
      (𝓝 ((n*(enthalpy n b)^2/(b^3*chargeWeight n b):ℝ):ℂ))):
    Tendsto (remainder (helicity X Y) n b (enthalpy n b)) (𝓝[≠] 0) (𝓝 (electricalJet n b)):=by
  rw [funext (helicity_remainder X Y n b (enthalpy n b))]
  exact y.add (x.const_mul Complex.I)

theorem optical_calibration {b:ℝ} (bn:b≠0) (n:ℝ):
    let c:=angleC n b;let s:=angleS n b
    let drude:=chargeWeight n b/enthalpy n b;let hor:=entropyT n b/enthalpy n b
    c/s=n/b ∧ 1/(s^2*drude)=enthalpy n b/b^2 ∧
    hor^2/(s^2*drude^2)=(entropyT n b)^2/(b^2*chargeWeight n b) ∧
    c/(s^3*drude^2)=n*(enthalpy n b)^2/(b^3*chargeWeight n b):=by
  have p:0<chargeWeight n b:=add_pos_of_nonneg_of_pos (sq_nonneg n) (sq_pos_of_ne_zero bn)
  have w:0<enthalpy n b:=by unfold enthalpy mass;positivity
  have k:=(Real.sqrt_pos.mpr p).ne'
  have e:=Real.sq_sqrt p.le
  dsimp only;unfold angleC angleS
  refine ⟨?_,?_,?_,?_⟩ <;>field_simp [k,p.ne',w.ne',bn] <;>simp only [e] <;>ring

theorem charge_parameter (n b:ℝ):
    3*(1+braneA n b)=enthalpy n b ∧
    3-braneA n b=entropyT n b ∧ 4*braneA n b=chargeWeight n b:=by
  refine ⟨?_,?_,?_⟩ <;>unfold braneA <;>simp [enthalpy,entropyT,mass,entropy,temperature,chargeWeight] <;>field_simp [Real.pi_ne_zero] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.OpticalWard
