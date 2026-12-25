import AdS4CFT3.HydroElectricRNViscousPhysicalOrbit
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exact stationary entropy production at finite chemical bias

In the Landau frame the canonical entropy current is `S=3βpγv−αj`.
Stationary charged diffusion and shear supply two separately nonnegative
contributions. The reduction uses the *charged* Gibbs–Duhem relation,
not the adiabatic assumption that charge-to-entropy ratio stays constant
inside a viscous layer. It does not assume that a coupled charge BVP exists.
-/
noncomputable section
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady

def drift (v : ℝ) := v/Real.sqrt (1-v^2)

theorem drift_deriv {v : ℝ} (vp : 0<v) (vl : v<1) : HasDerivAt drift (restFactor v)⁻¹ v := by
  have pp:0<1-v^2 := by nlinarith [mul_pos (sub_pos.mpr vl) (show 0<1+v by positivity)]
  have ss:0<Real.sqrt (1-v^2) := Real.sqrt_pos_of_pos pp
  have S:=Real.sq_sqrt pp.le
  apply ((hasDerivAt_id' v).fun_div ((((hasDerivAt_id' v).fun_pow 2).const_sub 1).sqrt pp.ne') ss.ne').congr_deriv
  unfold restFactor; simp only [Nat.cast_ofNat,mul_one]; field_simp [pp.ne',ss.ne']
  linear_combination (norm:=ring) (-v^2)*S

theorem pressure_slope {A B v : ℝ} (vn : v≠0) : HasDerivAt (pressureAt A B) (-A/(2*v^2)) v := by
  apply (((((hasDerivAt_const v A).fun_div (hasDerivAt_id' v) vn)).sub_const B).div_const 2).congr_deriv; ring

def entropyFlow (j : ℝ) (β p v α : ℝ→ℝ) (x : ℝ) := 3*β x*p x*drift (v x)-α x*j

def production (β b η κ d : ℝ) := β*b^2/η+κ*d^2

/-- Algebraic entropy balance for local slopes. Here κ=σ T γ²,
`hgd` is the fixed-equation-of-state Gibbs–Duhem relation and
`charge` is the stationary constitutive equation for the charge flux. -/
theorem entropy_balance_algebra {A j β n p b v η κ d db dv dp : ℝ}
    (vp : v≠0) (fp : restFactor v≠0) (en : η≠0)
    (energy : v*(3*p-b)=A*(1-v^2)) (hgd : 3*p*db=n*d-β*dp)
    (press : dp= -A/(2*v^2)*dv) (visc : dv=restFactor v*b/η)
    (charge : n*drift v-j=κ*d) :
    ((3*db*p+3*β*dp)*drift v+3*β*p*((restFactor v)⁻¹*dv)-d*j)=production β b η κ d := by
  have sc:drift v*restFactor v=v*(1-v^2) := by
    unfold drift restFactor at *; have sn:Real.sqrt (1-v^2)≠0 := right_ne_zero_of_mul fp; field_simp [sn]
  have h:2*dp*drift v+3*p*((restFactor v)⁻¹*dv)=b^2/η := by
    rw [press,visc]; field_simp [vp,fp,en]
    linear_combination (norm:=ring) (b*v)*energy - (A*b)*sc
  unfold production; linear_combination (norm:=ring) (drift v)*hgd+β*h+d*charge

/-- Local production for any actual stationary solution of momentum,
energy, and charge, with thermodynamic derivatives in physical x. -/
theorem entropy_derivative {A B j : ℝ} {β p v α : ℝ→ℝ} {x db dv d n η κ : ℝ}
    (vp : 0<v x) (vl : v x<1) (en : η≠0)
    (hb : HasDerivAt β db x) (hv : HasDerivAt v dv x) (ha : HasDerivAt α d x)
    (hp : p=pressureAt A B ∘ v) (energy : energyFlux (p x) (stressAt A B (v x)) (v x)=A)
    (hgd : 3*p x*db=n*d-β x*(-A/(2*(v x)^2)*dv))
    (visc : dv=restFactor (v x)*stressAt A B (v x)/η) (charge : n*drift (v x)-j=κ*d) :
    HasDerivAt (entropyFlow j β p v α) (production (β x) (stressAt A B (v x)) η κ d) x := by
  have dp : HasDerivAt p (-A/(2*(v x)^2)*dv) x := by rw [hp]; exact (pressure_slope vp.ne').comp x hv
  have den:1-(v x)^2≠0 := by nlinarith [mul_pos (sub_pos.mpr vl) (show 0<1+v x by positivity)]
  apply (((((hb.const_mul 3).fun_mul dp).fun_mul ((drift_deriv vp vl).comp x hv))).fun_sub (ha.mul_const j)).congr_deriv
  apply entropy_balance_algebra vp.ne' (restFactor_positive vp vl).ne' en ((div_eq_iff den).mp energy) hgd rfl visc charge

theorem production_positive {β b η κ d : ℝ} (bp : 0<β) (ep : 0<η) (kp : 0≤κ) (bn : b≠0) :
    0<production β b η κ d := add_pos_of_pos_of_nonneg (div_pos (mul_pos bp (sq_pos_of_ne_zero bn)) ep)
      (mul_nonneg kp (sq_nonneg _))

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady
