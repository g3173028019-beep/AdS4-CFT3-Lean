import AdS4CFT3.AnnularRTModulusStretch
import AdS4CFT3.AnnularRTReferenceWitness

/-!
# Interval structure of strict variational advantage

A connected competitor beats the hemispheres robustly if its regulated
deficit remains bounded below by a positive amount as both ends approach
the boundary. For finite actions this is exactly the strict action
comparison. The definition does not presume a minimizer, an Euler-saddle
parameterization or a unique stationary waist. Compression preserves this
property, and quadratic stretching proves it is open to the right.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def robustWin (w : ℝ) : Prop := 0<w ∧ ∃a∈Ioo (0:ℝ) 1, ∃(c : MeridianCurve) (D : MeridianCuts),
  D.approaches c a w ∧ ∃ε>0,∀ᶠ δ in 𝓝[>] (0:ℝ),D.renormalized c a δ≤ -2-ε

theorem finite_strict_iff {f : ℝ→ℝ} {area : ℝ} (F : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 area)) :
    area< -2 ↔ ∃ε>0,∀ᶠ δ in 𝓝[>] (0:ℝ),f δ≤ -2-ε := by
  constructor
  · intro h
    let ε := (-2-area)/2
    have p : 0<ε := by dsimp [ε]; linarith
    exact ⟨ε,p,(F.eventually_lt_const (show area< -2-ε by dsimp [ε]; linarith)).mono (fun _ z=>z.le)⟩
  · rintro ⟨ε,p,E⟩; have H := le_of_tendsto F E; linarith

theorem small_gaps_win {w : ℝ} (p : 0<w) (K : w≤π/18) : robustWin w := by
  obtain ⟨a,A,H,J⟩ := connected_lower_than_two_caps p K
  refine ⟨p,a,A,referenceCurve a,referenceCuts,?_,(finite_strict_iff (reference_ren_limit A)).mp J⟩
  rw [←H]; exact reference_approaches A

theorem wins_downwards {u w : ℝ} (p : 0<u) (uw : u≤w) (wins : robustWin w) : robustWin u := by
  obtain ⟨wp,a,A,c,D,UV,ε,ep,win⟩ := wins
  let k := u/w
  have K : k∈Icc (0:ℝ) 1 := ⟨div_nonneg p.le wp.le,(div_le_one wp).mpr uw⟩
  have val : k*w=u := div_mul_cancel₀ u wp.ne'
  refine ⟨p,a,A,c.stretch k,D,val ▸ stretched_approaches UV k,ε,ep,?_⟩
  filter_upwards [UV.1,win] with δ G W
  exact (compressed_renormalized A G K).trans W

def supportSum (a : ℝ) (c : MeridianCurve) (D : MeridianCuts) (δ : ℝ) :=
  waistCharge a*D.width c δ+endSupport a (D.leftAngle δ)+endSupport a (D.rightAngle δ)

theorem supportSum_tends {a w : ℝ} (A : a∈Ioo (0:ℝ) 1) {c : MeridianCurve} {D : MeridianCuts}
    (U : D.approaches c a w) : Tendsto (supportSum a c D) (𝓝[>] 0) (𝓝 (2*(finiteHalfArea a+waistCharge a*(w-halfWidth a)))) := by
  have Q := ((U.2.2.2.const_mul (waistCharge a)).add ((end_support_limit A).comp U.2.1)).add ((end_support_limit A).comp U.2.2.1)
  rw [show 2*(finiteHalfArea a+waistCharge a*(w-halfWidth a))=waistCharge a*(2*w)+(finiteHalfArea a-waistCharge a*halfWidth a)+(finiteHalfArea a-waistCharge a*halfWidth a) by ring]
  exact Q

theorem large_gaps_do_not_win {w : ℝ} (W : largeGap≤w) : ¬robustWin w := by
  rintro ⟨_,a,A,c,D,UV,ε,ep,win⟩
  have H := supporting_value_above_caps A W
  have h := (supportSum_tends A UV).eventually_const_lt (show -2<2*(finiteHalfArea a+waistCharge a*(w-halfWidth a)) by linarith only [H])
  obtain ⟨δ,g,z,p⟩ := (UV.1.and (win.and h)).exists
  have R := regulated_support A c D g
  unfold supportSum at p; linarith

theorem finite_zero_floor {a w : ℝ} (A : a∈Ioo (0:ℝ) 1) {c : MeridianCurve} {D : MeridianCuts} (U : D.approaches c a w) :
    ∃B:ℝ,∀ᶠ δ in 𝓝[>] (0:ℝ),B≤D.renormalized (c.stretch 0) a δ := by
  have Z := stretched_approaches U 0
  let V := 2*(finiteHalfArea a+waistCharge a*(0*w-halfWidth a))
  have h := (supportSum_tends A Z).eventually_const_lt (show V-1<V by linarith)
  refine ⟨V-1,?_⟩; filter_upwards [Z.1,h] with δ g m
  exact m.le.trans (regulated_support A (c.stretch 0) D g)

theorem wins_extend_right {w : ℝ} (win : robustWin w) : ∃v>w,robustWin v := by
  obtain ⟨wp,a,A,c,D,UV,ε,ep,win⟩ := win
  obtain ⟨B,lower⟩ := finite_zero_floor A UV
  let Y := fun k:ℝ=>k^2*(-2-ε)-(k^2-1)*B
  have Y1 : Y 1< -2-ε/2 := by dsimp [Y]; linarith
  have C : Continuous Y := ((continuous_id.pow 2).mul continuous_const).sub (((continuous_id.pow 2).sub continuous_const).mul continuous_const)
  have near : ∀ᶠ k in 𝓝[>] (1:ℝ),Y k< -2-ε/2 := ((C.continuousAt.eventually_lt_const Y1)).filter_mono nhdsWithin_le_nhds
  have gt : ∀ᶠ k in 𝓝[>] (1:ℝ),1<k := self_mem_nhdsWithin
  obtain ⟨k,K,Yk⟩ := (gt.and near).exists
  have kp : 1<k := K
  have kw : w<k*w := by nlinarith only [mul_lt_mul_of_pos_right kp wp]
  refine ⟨k*w,kw,wp.trans kw,a,A,c.stretch k,D,stretched_approaches UV k,ε/2,half_pos ep,?_⟩
  filter_upwards [UV.1,lower,win] with δ G L W
  have k2 : 0≤k^2-1 := by nlinarith only [kp,sq_nonneg (k-1)]
  apply (stretched_renormalized A G kp.le).trans
  exact (sub_le_sub (mul_le_mul_of_nonneg_left W (sq_nonneg _)) (mul_le_mul_of_nonneg_left L k2)).trans Yk.le

#print axioms wins_extend_right
end AdS4CFT3.AnnularRT
