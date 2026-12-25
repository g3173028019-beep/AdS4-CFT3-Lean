import AdS4CFT3.ThermalHairSchwarzPolarStability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Physical clocks and boundary data in the complete vacuum-family exclusion

Choose the additive constant of the tortoise coordinate at R+1. This
supplies the clock, including its one-sided nonextremal limit, directly
from the explicit metric. The mass parameter in f is twice the conventional
Schwarzschild mass m_BH=(R³−R)/2; it is allowed to be negative. We also
identify explicitly the mass-dependent master Robin condition equivalent
to fixing the boundary metric.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
open Set Filter Complex MeasureTheory
open scoped Topology Interval

def optical (R r : ℝ) :=∫t in (R+1)..r,(f R t)⁻¹

theorem optical_jet {R : ℝ} (rp : 0<R) (hot : 1<3*R^2) (r : ℝ) (e : R<r) :
    HasDerivAt (optical R) (1/f R r) r := by
  have G:=physical_profile (lam:=0) rp hot le_rfl
  have F:ContinuousOn (f R) (Ioi R):=fun t et=>(G.metricJet t et).continuousAt.continuousWithinAt
  have C:ContinuousOn (fun t=>(f R t)⁻¹) (Ioi R):=F.inv₀ (fun t et=>(G.speed t et).ne')
  have K:IntervalIntegrable (fun t=>(f R t)⁻¹) volume (R+1) r:=by
    apply (C.mono ?_).intervalIntegrable
    intro t tt;exact lt_of_lt_of_le (lt_min (lt_add_one R) e) tt.1
  unfold optical;rw [one_div]
  convert intervalIntegral.integral_hasDerivAt_right K
    (C.stronglyMeasurableAtFilter isOpen_Ioi _ e) (C.continuousAt (Ioi_mem_nhds e)) using 1

theorem temperature (R : ℝ) (rp : 0<R) (hot : 1<3*R^2) :
    0<drift R R/(4*Real.pi) ∧ drift R R/(4*Real.pi)=(3*R^2-1)/(4*Real.pi*R) := by
  have f':drift R R=(3*R^2-1)/R:=by unfold drift mass;field_simp [rp.ne'] <;> ring
  rw [f'];constructor
  · exact div_pos (div_pos (sub_pos.mpr hot) rp) (by positivity)
  · ring

theorem physical_mode_exclusion {R lam : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam)
    {γ z h j : ℂ} {M : ℝ→ℂ} {w : ℝ→Cell} {a : ℝ→Advanced} {t : Advanced}
    (zp : 0<z.re) (E : Einstein R (f R) (drift R) M γ lam z w)
    (I : Ingoing R (fun _=>1) (fun r=>(f R r:ℂ)) (fun r=>(drift R r:ℂ)) (fun _=>0) γ lam z w
      (clockFactor (optical R) z) a t)
    (B : MetricTrace z w 0 h j) : ∀r : ℝ,R<r → w r 0=0 ∧ w r 1=0 ∧ w r 2=0 :=
  actual_no_growth rp hot lp (optical_jet rp hot) zp E I B

/-- In the usual Zerilli field U=X/L with tortoise momentum p=fU′,
L Q=p+S U, S=fL′/L.  S does not vanish when the mass is nonzero. -/
theorem raw_robin_cut (r s L dL X p : ℂ) (ln : L≠0) (sn : s≠0) :
    let U:=X/L
    L*(p/L^2)=(s*((p/s*L-X*dL)/L^2))+s*dL/L*U := by
  dsimp;field_simp [ln,sn] <;> ring

theorem deformation_boundary {R lam : ℝ} (lp : 0≤lam) :
    Tendsto (fun r : ℝ=>f R r*(-3*mass R/r^2)/ell R lam r) atTop (𝓝 (-3*mass R/(lam+2))) := by
  have inv:Tendsto (fun r : ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have n:Tendsto (fun r : ℝ=>1-(r⁻¹)^2-mass R*(r⁻¹)^3) atTop (𝓝 1):=by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (inv.pow 2)).sub ((inv.pow 3).const_mul (mass R))
  have j:=(n.const_mul (-3*mass R)).div (chart_boundary R lam) (show lam+2≠0 by linarith)
  apply (show Tendsto (fun r : ℝ=> -3*mass R*(1-(r⁻¹)^2-mass R*(r⁻¹)^3)/ell R lam r)
    atTop (𝓝 (-3*mass R/(lam+2))) by simpa [Pi.div_def] using j).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r e;dsimp [f];field_simp [e.ne'] <;> ring

#print axioms physical_mode_exclusion
#print axioms deformation_boundary
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
