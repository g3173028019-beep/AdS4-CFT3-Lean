import AdS4CFT3.AnnularRTAngularSlices

/-!
# Integrated large-gap exclusion of angular-graph competitors

The finite two-dimensional area is obtained by dominated convergence
on the compact angle circle, after the actual perimeter subtraction.
The cut domains and peak heights may depend on angle; in particular
there is no common waist and no rotational symmetry assumption. The
analytic scope is explicit: chart-by-chart smoothness, a finite
per-angle limit, and an integrable angular ultraviolet envelope.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

theorem measured_modulus_from_anchors {a b d w : ℝ} {c : MeridianCurve} {D : MeridianCuts}
    (UV : D.approaches c a w) (E : PhysicalEnds c D a b d) : 2*w=d-b := by
  have l : Tendsto (fun δ=>E.innerLog (D.leftAngle δ)) (𝓝[>] 0) (𝓝 b) := by
    simpa only [E.innerValue,Function.comp_def] using E.innerVertical.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp UV.2.1).1
  have r : Tendsto (fun δ=>E.outerLog (D.rightAngle δ)) (𝓝[>] 0) (𝓝 d) := by
    simpa only [E.outerValue,Function.comp_def] using E.outerVertical.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp UV.2.2.1).1
  apply tendsto_nhds_unique UV.2.2.2
  apply (r.sub l).congr'; filter_upwards [E.cuts] with δ K
  unfold MeridianCuts.width; rw [K.2.2.1,K.2.2.2]

def angleDomain := Ioc (0:ℝ) (2*π)
def totalPhysicalRen (g : AngleGraph) (D : ℝ→MeridianCuts) (b d δ : ℝ) :=
  (∫θ in 0..2*π,g.cutCost (D θ) θ δ)-(2*π)*(exp b+exp d)/δ

theorem perimeter_exchange (g : AngleGraph) (D : ℝ→MeridianCuts) (b d δ : ℝ)
    (J : IntervalIntegrable (fun θ=>g.cutCost (D θ) θ δ) volume 0 (2*π)) :
    totalPhysicalRen g D b d δ=(∫θ in 0..2*π,g.sliceRen (D θ) b d θ δ) := by
  unfold totalPhysicalRen AngleGraph.sliceRen
  rw [intervalIntegral.integral_sub J intervalIntegrable_const,intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]; ring

theorem regulated_total_tends {g : AngleGraph} {D : ℝ→MeridianCuts} {F B : ℝ→ℝ} {b d : ℝ}
    (raw : ∀ᶠ δ in 𝓝[>] (0:ℝ),IntervalIntegrable (fun θ=>g.cutCost (D θ) θ δ) volume 0 (2*π))
    (meas : ∀ᶠ δ in 𝓝[>] (0:ℝ),AEStronglyMeasurable (fun θ=>g.sliceRen (D θ) b d θ δ) (volume.restrict angleDomain))
    (env : IntegrableOn B angleDomain)
    (bound : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᵐ θ∂volume.restrict angleDomain, |g.sliceRen (D θ) b d θ δ|≤B θ)
    (lim : ∀θ∈angleDomain,Tendsto (g.sliceRen (D θ) b d θ) (𝓝[>] 0) (𝓝 (F θ))) :
    Tendsto (totalPhysicalRen g D b d) (𝓝[>] 0) (𝓝 (∫θ in 0..2*π,F θ)) := by
  let μ := volume.restrict angleDomain
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=fun δ θ=>g.sliceRen (D θ) b d θ δ) (f:=F) B meas
    (bound.mono (fun _ q=>by simpa only [Real.norm_eq_abs] using q)) env
    (by filter_upwards [ae_restrict_mem (μ:=volume) (s:=angleDomain) measurableSet_Ioc] with θ T; exact lim θ T)
  have O : (0:ℝ)≤2*π := by positivity
  rw [intervalIntegral.integral_of_le O]
  apply H.congr'; filter_upwards [raw] with δ R
  rw [perimeter_exchange g D b d δ R,intervalIntegral.integral_of_le O]; rfl

theorem angular_connected_above_disconnected {g : AngleGraph} {D : ℝ→MeridianCuts} {a F : ℝ→ℝ} {w b d : ℝ}
    (large : largeGap≤w) (smooth : ∀θ∈angleDomain,a θ∈Ioo (0:ℝ) 1)
    (UV : ∀θ∈angleDomain,(D θ).approaches (g.fiber θ) (a θ) w)
    (E : ∀θ∈angleDomain,PhysicalEnds (g.fiber θ) (D θ) (a θ) b d)
    (J : ∀θ∈angleDomain,∀ᶠ δ in 𝓝[>] (0:ℝ),IntervalIntegrable (fun s=>g.density s θ) volume ((D θ).left δ) ((D θ).right δ))
    (limit : ∀θ∈angleDomain,Tendsto (g.sliceRen (D θ) b d θ) (𝓝[>] 0) (𝓝 (F θ)))
    (integral : IntervalIntegrable F volume 0 (2*π)) :
    -2 < (∫θ in 0..2*π,F θ)/(2*π) := by
  have hpos : (0:ℝ)<2*π := by positivity
  have bound (θ : ℝ) (S : θ∈Ioo (0:ℝ) (2*π)) : -2<F θ := by
    have G : θ∈angleDomain := Ioo_subset_Ioc_self S
    have H := physical_fiber_barrier (smooth θ G) (UV θ G) (E θ G) (J θ G) (limit θ G)
    linarith only [H,supporting_value_above_caps (smooth θ G) large]
  have P := intervalIntegral.intervalIntegral_pos_of_pos_on (integral.add (intervalIntegrable_const (c:=(2:ℝ))))
    (fun θ I=>show 0<F θ+2 by linarith only [bound θ I]) hpos
  rw [intervalIntegral.integral_add integral intervalIntegrable_const,intervalIntegral.integral_const] at P
  simp only [sub_zero,smul_eq_mul] at P; apply (lt_div_iff₀ hpos).mpr; linarith

#print axioms regulated_total_tends
#print axioms angular_connected_above_disconnected
end AdS4CFT3.AnnularRT
