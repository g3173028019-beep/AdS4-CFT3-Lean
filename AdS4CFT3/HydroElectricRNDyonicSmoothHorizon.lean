import AdS4CFT3.HydroElectricRNDyonicDirichletUniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
/-!
# Smoothness up to the future horizon, including the spatial gauge field

The metric quadrature is smooth on the *closed* physical radial interval.
The apparent division by u in the photon derivative cancels as well:
after inserting the horizon Ohm relation it leaves only the polynomial
divided difference of the lapse and the regular metric primitive.
Thus no derivative at the ingoing tip requires a singular coordinate
field or a formal series.
-/
noncomputable section
set_option maxHeartbeats 390000
open Real Set Filter
open scoped Topology ContDiff
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open Flow Stationary Membrane
namespace SmoothDC

theorem primitive {L:ℝ} (hp:0<L) {g:ℝ→ℂ} (c:ContDiffOn ℝ ∞ g (Icc 0 L)):
    ContDiffOn ℝ ∞ (RegularDC.fromUV L g) (Icc 0 L):=by
  let s:=Icc 0 L
  have u:UniqueDiffOn ℝ s:=uniqueDiffOn_Icc hp
  have d (w:ℝ) (hw:w∈s):HasDerivAt (RegularDC.fromUV L g) (g w) w:=
    RegularDC.fromUV_deriv hp.le c.continuousOn hw
  rw [show (∞:ℕ∞ω)=∞+1 by rfl,contDiffOn_succ_iff_derivWithin u]
  refine ⟨fun w hw=>(d w hw).differentiableAt.differentiableWithinAt,by simp,?_⟩
  exact c.congr (fun w hw=>(d w hw).hasDerivWithinAt.derivWithin (u w hw))

open CompactDC
theorem finitePart_smooth {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v j E Z:ℂ):
    ContDiffOn ℝ ∞ (RegularDC.finitePart h⁻¹ (normalized h n b v j E Z)) (Icc 0 h⁻¹):=by
  have r:ContDiffOn ℝ ∞ (RegularDC.remainder (normalized h n b v j E Z)) (Icc 0 h⁻¹):=
    fun w hw=>(((analytic_source hp hot v j E Z hw).dslope 0).dslope 0).contDiffAt.contDiffWithinAt
  exact contDiffOn_const.add (primitive (inv_pos.mpr hp) r)

theorem metric_smooth_up_to_horizon {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v j E Z:ℂ):
    ContDiffOn ℝ ∞ (EF.metric h n b v j E Z) (Icc 0 h⁻¹):=by
  have e:ContDiffOn ℝ ∞ (ellC h n b) (Icc 0 h⁻¹):=fun w _=>(analytic_ell h n b w).contDiffAt.contDiffWithinAt
  have u:ContDiffOn ℝ ∞ (fun w:ℝ=>(w:ℂ)) (Icc 0 h⁻¹):=Complex.ofRealCLM.contDiff.contDiffOn
  exact (e.neg.mul contDiffOn_const).add ((u.mul e).mul (finitePart_smooth hp hot v j E Z))

def slope (h n b:ℝ) (v j E Z:ℂ) (u:ℝ):ℂ:=
  let a:=ellC h n b u
  let n0:=normalized h n b v j E Z 0
  (-(lorentz n b))*(RegularDC.finitePart h⁻¹ (normalized h n b v j E Z) u+Z/a-
    n0*dslope (ellC h n b) 0 u/a)

theorem slope_smooth {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v j E Z:ℂ):
    ContDiffOn ℝ ∞ (slope h n b v j E Z) (Icc 0 h⁻¹):=by
  have e:ContDiffOn ℝ ∞ (ellC h n b) (Icc 0 h⁻¹):=fun w _=>(analytic_ell h n b w).contDiffAt.contDiffWithinAt
  have s:ContDiffOn ℝ ∞ (dslope (ellC h n b) 0) (Icc 0 h⁻¹):=fun w _=>((analytic_ell h n b w).dslope 0).contDiffAt.contDiffWithinAt
  have ne:∀w∈Icc 0 h⁻¹,ellC h n b w≠0:=fun _ hw=>Complex.ofReal_ne_zero.mpr (ell_pos hp hot hw).ne'
  unfold slope; simp only [div_eq_mul_inv]
  exact contDiffOn_const.mul (((finitePart_smooth hp hot v j E Z).add (contDiffOn_const.mul (e.inv ne))).sub
    ((contDiffOn_const.mul s).mul (e.inv ne)))

theorem exterior_slope {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v E Z:ℂ) {u:ℝ} (hu:u∈Ioc 0 h⁻¹):
    let j:=ohm n b E v
    RegularDC.photonSlope (ellC h n b) (EF.numerator h n b v j E Z) u=slope h n b v j E Z u:=by
  let j:=ohm n b E v;have un:=Complex.ofReal_ne_zero.mpr hu.1.ne'
  have en:=Complex.ofReal_ne_zero.mpr (ell_pos hp hot ⟨hu.1.le,hu.2⟩).ne'
  have kn:=Complex.ofReal_ne_zero.mpr (hot_bound hp hot).2.ne'
  have h0:EF.numerator h n b v j E Z 0=0:=(EF.horizon_ohm hp hot v j E Z).mpr rfl
  have a0:ellC h n b 0=(κ h n b:ℂ):=by rw [ellC,(endpoint_lapse hp n b).1]
  have e0:(ellC h n b u)≠0:=en
  dsimp only;change RegularDC.photonSlope _ (EF.numerator h n b v j E Z) u=slope h n b v j E Z u
  unfold RegularDC.photonSlope slope
  rw [dslope_of_ne _ hu.1.ne',dslope_of_ne _ hu.1.ne']
  simp only [slope_def_module,sub_zero,h0,Complex.real_smul,Complex.ofReal_inv,a0]
  unfold EF.numerator EF.metric RegularDC.metric RegularDC.lapse EF.current
  rw [normalized_tip hp hot];unfold j ohm lorentz rot
  field_simp [un,e0,kn] <;>ring

theorem photon_smooth_up_to_horizon {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v E Z:ℂ):
    let j:=ohm n b E v
    ContDiffOn ℝ ∞ (EF.photon h n b v j E Z) (Icc 0 h⁻¹):=by
  let j:=ohm n b E v
  let F:=RegularDC.photonSlope (ellC h n b) (EF.numerator h n b v j E Z)
  have hg:ContinuousOn F (Icc 0 h⁻¹):=RegularDC.photon_regular
    (fun _ hw=>EF.photon_numerator_regular hp hot v j E Z hw)
    (fun w _=>(analytic_ell h n b w).continuousAt.continuousWithinAt)
    (fun _ hw=>Complex.ofReal_ne_zero.mpr (ell_pos hp hot hw).ne')
  have G:=slope_smooth hp hot v j E Z
  have eq:EqOn F (slope h n b v j E Z) (Icc 0 h⁻¹):=by
    have q:EqOn F (slope h n b v j E Z) (Ioc 0 h⁻¹):=fun w hw=>exterior_slope hp hot v E Z hw
    apply q.of_subset_closure hg G.continuousOn (fun w hw=>⟨hw.1.le,hw.2⟩)
    rw [closure_Ioc (inv_pos.mpr hp).ne]
  exact primitive (inv_pos.mpr hp) (G.congr eq)

end SmoothDC
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
