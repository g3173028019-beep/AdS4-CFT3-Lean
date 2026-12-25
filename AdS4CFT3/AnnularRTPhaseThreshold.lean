import AdS4CFT3.AnnularRTRobustAdvantage
import AdS4CFT3.AnnularRTNonAxisymmetricGap

/-!
# A single variational threshold, without assuming a single catenoid peak

The set of half-moduli with a positive uniform advantage is an initial
open interval. Its upper endpoint is not a postulated numerical critical
modulus but the supremum of precisely specified connected competitors.
Any physical angular graph with a finite strictly lower total area has a
meridional fiber certificate, so it cannot evade this upper threshold.
This last implication does not assert smooth existence at the endpoint.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def criticalModulus := sSup {w:ℝ | robustWin w}

theorem winning_interval :
    π/18<criticalModulus ∧ criticalModulus≤largeGap ∧
    ∀w:ℝ, robustWin w ↔ 0<w ∧ w<criticalModulus := by
  let S := {w:ℝ | robustWin w}
  have P : robustWin (π/18) := small_gaps_win (by positivity) le_rfl
  have ne : S.Nonempty := ⟨π/18,P⟩
  have H : ∀w∈S,w≤largeGap := fun w W=>le_of_not_ge (fun h=>large_gaps_do_not_win h W)
  have bd : BddAbove S := ⟨largeGap,H⟩
  have inside {w : ℝ} (W : robustWin w) : w<criticalModulus := by
    obtain ⟨x,h,X⟩ := wins_extend_right W
    exact h.trans_le (le_csSup bd X)
  refine ⟨inside P,csSup_le ne H,?_⟩
  intro w; constructor
  · intro W; exact ⟨W.1,inside W⟩
  · rintro ⟨w0,W⟩
    obtain ⟨y,Y,h⟩ := exists_lt_of_lt_csSup ne W
    exact wins_downwards w0 h.le Y

theorem threshold_unique {v : ℝ} (p : 0<v) (cut : ∀w:ℝ,robustWin w ↔ 0<w ∧ w<v) : v=criticalModulus := by
  have I := winning_interval
  have c : 0<criticalModulus := (show (0:ℝ)<π/18 by positivity).trans I.1
  by_contra h; rcases lt_or_gt_of_ne h with l|r
  · obtain ⟨x,vx,xc⟩ := exists_between l
    exact (not_lt_of_ge vx.le) ((cut x).mp ((I.2.2 x).mpr ⟨p.trans vx,xc⟩)).2
  · obtain ⟨x,cx,xv⟩ := exists_between r
    exact (not_lt_of_ge cx.le) ((I.2.2 x).mp ((cut x).mpr ⟨c.trans cx,xv⟩)).2

theorem fiber_strict_implies_win {g : AngleGraph} {D : MeridianCuts} {a b d w θ area : ℝ}
    (wp : 0<w) (A : a∈Ioo (0:ℝ) 1) (UV : D.approaches (g.fiber θ) a w) (E : PhysicalEnds (g.fiber θ) D a b d)
    (J : ∀ᶠ δ in 𝓝[>] (0:ℝ),IntervalIntegrable (fun s=>g.density s θ) volume (D.left δ) (D.right δ))
    (F : Tendsto (g.sliceRen D b d θ) (𝓝[>] 0) (𝓝 area)) (strict : area< -2) : robustWin w := by
  obtain ⟨L,R⟩ := physical_angular_counter_agree A UV E
  have X := (F.sub L).sub R
  simp only [sub_zero] at X
  obtain ⟨ε,ep,h⟩ := (finite_strict_iff X).mp strict
  refine ⟨wp,a,A,g.fiber θ,D,UV,ε,ep,?_⟩
  filter_upwards [UV.1,J,h] with δ G jδ e
  obtain ⟨o,p,C,T,_,_,_⟩ := G
  have K : ContinuousOn (g.fiber θ).cost (uIcc (D.left δ) (D.right δ)) := by
    rw [uIcc_of_le (o.trans p)]; exact MeridianCurve.cost_cont C (fun s S=>(T s S).1)
  have H := intervalIntegral.integral_mono_on (μ:=volume) (o.trans p) K.intervalIntegrable jδ
    (fun s S=>true_slice_cost (g:=g) (s:=s) (θ:=θ) ⟨(T s S).1,(T s S).2.trans_lt A.2⟩)
  change g.sliceRen D b d θ δ-(angleCounter a (D.leftAngle δ)-exp b/δ)-(angleCounter a (D.rightAngle δ)-exp d/δ)≤ -2-ε at e
  unfold AngleGraph.sliceRen AngleGraph.cutCost at e; rw [add_div] at e
  unfold MeridianCuts.renormalized MeridianCuts.regulated; linarith

theorem angular_winner_below_threshold {g : AngleGraph} {D : ℝ→MeridianCuts} {a F : ℝ→ℝ} {w b d : ℝ}
    (wp : 0<w) (smooth : ∀θ∈angleDomain,a θ∈Ioo (0:ℝ) 1)
    (UV : ∀θ∈angleDomain,(D θ).approaches (g.fiber θ) (a θ) w)
    (ends : ∀θ∈angleDomain,PhysicalEnds (g.fiber θ) (D θ) (a θ) b d)
    (J : ∀θ∈angleDomain,∀ᶠ δ in 𝓝[>] (0:ℝ),IntervalIntegrable (fun s=>g.density s θ) volume ((D θ).left δ) ((D θ).right δ))
    (limit : ∀θ∈angleDomain,Tendsto (g.sliceRen (D θ) b d θ) (𝓝[>] 0) (𝓝 (F θ)))
    (integral : IntervalIntegrable F volume 0 (2*π)) (strict : (∫θ in 0..2*π,F θ)/(2*π)< -2) :
    w<criticalModulus := by
  have O : (0:ℝ)<2*π := by positivity
  have ex : ∃θ∈angleDomain,F θ< -2 := by
    by_contra! neg
    have almost : ∀ᵐ θ∂volume.restrict (Icc 0 (2*π)),(-2:ℝ)≤F θ := by
      rw [←Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=volume) (a:=0) (b:=2*π))]
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=angleDomain) measurableSet_Ioc] with θ T
      exact neg θ T
    have H := intervalIntegral.integral_mono_ae_restrict O.le (intervalIntegrable_const (c:=(-2:ℝ))) integral almost
    rw [intervalIntegral.integral_const] at H; simp only [sub_zero,smul_eq_mul] at H
    have h := (div_lt_iff₀ O).mp strict; linarith
  obtain ⟨θ,T,e⟩ := ex
  exact ((winning_interval.2.2 w).mp (fiber_strict_implies_win wp (smooth θ T) (UV θ T) (ends θ T) (J θ T) (limit θ T) e)).2

#print axioms winning_interval
#print axioms angular_winner_below_threshold
end AdS4CFT3.AnnularRT
