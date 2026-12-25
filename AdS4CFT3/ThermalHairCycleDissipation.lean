import AdS4CFT3.ThermalHairRobinQuench

/-!
# Exact hysteresis work for a recurrent boundary-driven wave

If an evolving field returns to the same exterior null-slice profile,
the closed boundary response loop has a fixed orientation. Its signed
area −∮β dα equals the horizon heat, independent of the constant
real Robin contact term. The result is fully time-domain, with no
assumption that the drive is monochromatic or that a periodic steady
state exists for an arbitrarily prescribed source.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

variable {R μ κ t0 t1 E0 : ℝ} {D F U f : ℝ→ℝ} {H V : ℝ→ℝ→ℝ} {z : QBFTrace}
variable {α β dα dβ d p : ℝ→ℝ}

lemma qChar_recurrent_cutoff (profile : ∀ r,R<r → H t1 r=H t0 r) (cycle : α t1=α t0) :
    qCharSliceEnergy μ κ D F U H α t1=ᶠ[qBFPhysicalExhaustion R]qCharSliceEnergy μ κ D F U H α t0 := by
  filter_upwards [qBF_cutoff_exterior R] with c q
  have eq' (r : ℝ) (a : R<r) : deriv (H t1) r=deriv (H t0) r:=(qSchwExterior_germ a profile).deriv_eq
  have e:(∫r in c.1..c.2,qBFQuadraticDensity D F U (H t1) r)=(∫r in c.1..c.2,qBFQuadraticDensity D F U (H t0) r):=by
    apply intervalIntegral.integral_congr
    intro r k; rw [uIcc_of_le q.2] at k
    have b:=q.1.trans_le k.1
    simp only [qBFQuadraticDensity,profile r b,eq' r b]
  unfold qCharSliceEnergy qBFRadialForm qBFPiconeCounter qBFScaledX
  rw [e,profile c.2 (q.1.trans_le q.2),cycle]

theorem qChar_recurrent_absorption (A : QBFStabilityReference R μ D F U f z) (N : QArealOpticalEnd R D F)
    (Y : QCharEvolution R μ κ t0 t1 D F U H V α β dα dβ d p) (T : t0≤t1)
    (E : Tendsto (qCharSliceEnergy μ κ D F U H α t0) (qBFPhysicalExhaustion R) (𝓝 E0))
    (profile : ∀ r,R<r → H t1 r=H t0 r) (cycle : α t1=α t0) :
    qCharExternalWork κ t0 t1 α β dα=qCharHeatLoss R t0 t1 d := by
  have q:=qChar_renormalized_evolution A N Y.wave Y.slab Y.traces Y.domination T E
  have eq:=tendsto_nhds_unique (E.congr' (qChar_recurrent_cutoff profile cycle).symm) q
  unfold qCharExternalWork qCharHeatLoss; linarith only [eq]

theorem qChar_hysteresis_formula (A : QBFStabilityReference R μ D F U f z) (N : QArealOpticalEnd R D F)
    (Y : QCharEvolution R μ κ t0 t1 D F U H V α β dα dβ d p) (T : t0≤t1)
    (E : Tendsto (qCharSliceEnergy μ κ D F U H α t0) (qBFPhysicalExhaustion R) (𝓝 E0))
    (profile : ∀ r,R<r → H t1 r=H t0 r) (cycle : α t1=α t0) (continuousResponse : Continuous β) :
    -(∫t in t0..t1,β t*dα t)=qCharHeatLoss R t0 t1 d ∧ 0≤ -(∫t in t0..t1,β t*dα t) := by
  have W:=qChar_recurrent_absorption A N Y T E profile cycle
  have ac:Continuous α:=continuous_iff_continuousAt.mpr (fun t=>(Y.traces.source t).continuousAt)
  have b:Continuous (fun t=>β t*dα t):=continuousResponse.mul Y.traces.sourceVelocity
  have w:Continuous (fun t=>κ*α t*dα t):=(ac.const_mul κ).mul Y.traces.sourceVelocity
  have j (t : ℝ) : HasDerivAt (fun x=>κ*(α x)^2/2) (κ*α t*dα t) t:=by
    apply (((Y.traces.source t).fun_pow 2).const_mul κ |>.div_const 2).congr_deriv; ring
  have a:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>j t) (w.intervalIntegrable (μ:=volume) t0 t1)
  rw [cycle,sub_self] at a
  have eq:(fun t=>(κ*α t-β t)*dα t)=(fun t=>κ*α t*dα t-β t*dα t):=by funext t; ring
  unfold qCharExternalWork at W
  rw [eq,intervalIntegral.integral_sub (w.intervalIntegrable _ _) (b.intervalIntegrable _ _),a,zero_sub] at W
  exact ⟨W,by rw [W]; exact qChar_loss_nonnegative T⟩

#print axioms qChar_hysteresis_formula
end
end AdS4CFT3.Scalar.Thermal
