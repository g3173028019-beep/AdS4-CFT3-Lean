import AdS4CFT3.ThermalHairPolarMellinGeometry
import AdS4CFT3.ThermalHairPolarFrequencyShrink

/-!
# Physical endpoint data, with uniform control on all shorter slabs

A positive simple horizon and the one-sided first-derivative limits
construct the only chart used by the two Mellin inverses. Restriction of
the KG and metric-shift reduction really is restriction of their *true*
potentials, including both 1/r and the D′/D term. This lets a single
choice of interval serve both normalized horizon columns.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {R b t k l : ℝ} {d s : ℝ→ℝ}

theorem HorizonMetric.of_geometric_limits (rp : 0<R) (kp : 0<k) (rb : R<b)
    (speed : ∀r,R<r → 0<s r) (lapse : ∀r,R<r → 0<d r)
    (v : ∀r,R<r → ContinuousAt s r) (w : ∀r,R<r → ContinuousAt (deriv s) r)
    (p : ∀r,R<r → ContinuousAt d r) (q : ∀r,R<r → ContinuousAt (deriv d) r)
    (simple : Tendsto (fun r=>s r/(r-R)) (𝓝[>]R) (𝓝 k))
    (first : Tendsto (deriv s) (𝓝[>]R) (𝓝 k))
    (density : Tendsto (fun r=>deriv d r/d r) (𝓝[>]R) (𝓝 l)) :
    Nonempty (HorizonMetric R b k d s) := by
  have rr:Tendsto (fun r : ℝ=>r-R) (𝓝[>]R) (𝓝 0):=by
    simpa using ((show Tendsto (fun y : ℝ=>y) (𝓝 R) (𝓝 R) from tendsto_id).sub_const R).mono_left nhdsWithin_le_nhds
  have s0:Tendsto s (𝓝[>]R) (𝓝 0):=by
    have e:=simple.mul rr;rw [mul_zero] at e
    apply e.congr';filter_upwards [self_mem_nhdsWithin] with r h
    exact div_mul_cancel₀ _ (sub_pos.mpr (show R<r from h)).ne'
  have oi:Tendsto (fun r=>(r-R)/s r) (𝓝[>]R) (𝓝 k⁻¹):=by simpa [inv_div] using simple.inv₀ kp.ne'
  let f:=closedPath (R:=R) (b:=b) 0 (fun r=>(s r:ℂ))
    (by simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp s0) (fun r e=>Complex.continuous_ofReal.continuousAt.comp (v r e))
  let g:=closedPath (R:=R) (b:=b) (k:ℂ) (fun r=>((deriv s r:ℝ):ℂ))
    ((Complex.continuous_ofReal.tendsto k).comp first) (fun r e=>Complex.continuous_ofReal.continuousAt.comp (w r e))
  let h:=closedPath (R:=R) (b:=b) (l:ℂ) (fun r=>((deriv d r/d r:ℝ):ℂ))
    ((Complex.continuous_ofReal.tendsto l).comp density)
    (fun r e=>Complex.continuous_ofReal.continuousAt.comp ((q r e).div (p r e) (lapse r e).ne'))
  let j:=closedPath (R:=R) (b:=b) (k:ℂ)⁻¹ (fun r=>(((r-R)/s r:ℝ):ℂ))
    (by simpa only [Function.comp_def,Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto (k⁻¹)).comp oi)
    (fun r e=>Complex.continuous_ofReal.continuousAt.comp ((continuousAt_id.sub continuousAt_const).div (v r e) (speed r e).ne'))
  refine ⟨⟨rp,kp,rb,f,g,h,j,?_,?_,?_,?_,?_⟩⟩
  · intro x;rcases x.2.1.eq_or_lt with e|e
    · simp [j,closedPath,closeAtTip,e.symm,kp.ne']
    · have n:(x.val:ℂ)-(R:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr e).ne'
      simp [j,closedPath,closeAtTip,e.ne',(speed _ e).ne',n]
  · simp [f,closedPath,closeAtTip]
  · simp [g,closedPath,closeAtTip]
  · simp [j,closedPath,closeAtTip]
  · intro x e
    simp [f,g,h,j,closedPath,closeAtTip,e.ne',Complex.ofReal_div,(speed _ e).ne']

def HorizonMetric.cut (H : HorizonMetric R b k d s) (rt : R<t) (tb : t≤b) : HorizonMetric R t k d s where
  Rpos:=H.Rpos
  kpos:=H.kpos
  interval:=rt
  speed:=restrictPath tb H.speed
  speedPrime:=restrictPath tb H.speedPrime
  densitySlope:=restrictPath tb H.densitySlope
  normalInverse:=restrictPath tb H.normalInverse
  normalNZ x:=H.normalNZ (restrictPoint tb x)
  speedTip:=H.speedTip
  primeTip:=H.primeTip
  inverseTip:=H.inverseTip
  exterior x e:=H.exterior (restrictPoint tb x) e

theorem HorizonMetric.cut_scales (H : HorizonMetric R b k d s) (rt : R<t) (tb : t≤b) (z : ℂ) :
    ((H.cut rt tb).kg z).scale=restrictPath tb (H.kg z).scale ∧
    ((H.cut rt tb).longitudinal z).scale=restrictPath tb (H.longitudinal z).scale :=
  ⟨rfl,rfl⟩

theorem HorizonMetric.cut_variations (H : HorizonMetric R b k d s) (rt : R<t) (tb : t≤b) (z : ℂ) :
    ((H.cut rt tb).kg z).variation=restrictPath tb (H.kg z).variation ∧
    ((H.cut rt tb).longitudinal z).variation=restrictPath tb (H.longitudinal z).variation := ⟨rfl,rfl⟩

def HorizonMetric.inverseCap (H : HorizonMetric R b k d s) (z : ℂ) :=
  max 1 (max ((2/(H.kg z).index.re)*‖(H.kg z).scale‖)
    ((2/(H.longitudinal z).index.re)*‖(H.longitudinal z).scale‖))

theorem HorizonMetric.uniform_two_inverse (H : HorizonMetric R b k d s) {z : ℂ} (hz : 0≤z.re) :
    ∃ u,∃ ru : R<u,∃ ub : u≤b,∀ t,∀ rt : R<t,∀ tu : t≤u,
      ∃ A B : Op (SlabPath R t),Represents (scalarNormal rt s k) z A ∧ Represents (shiftNormal rt d s k) z B ∧
        ‖A‖≤H.inverseCap z ∧ ‖B‖≤H.inverseCap z := by
  let F : Bool→SlabPath R b:=fun i=>if i then (H.kg z).variation else (H.longitudinal z).variation
  obtain ⟨p,q⟩:=H.indices_admissible hz
  let e:=min ((H.kg z).index.re/2) ((H.longitudinal z).index.re/2)
  have ep:0<e:=lt_min (half_pos p) (half_pos q)
  obtain ⟨u,ru,ub,_,small⟩:=common_small_tip H.interval F (fun i=>by cases i <;> exact SimpleReduction.variation_tip _)
    ep zero_lt_one
  refine ⟨u,ru,ub,?_⟩
  intro t rt tu
  let tb:=tu.trans ub;let G:=H.cut rt tb
  have sK: ‖(G.kg z).variation‖≤(H.kg z).index.re/2:=by
    rw [H.cut_variations rt tb z |>.1]
    exact (restrict_bound tu (restrictPath ub (F true))).trans ((small true).trans (min_le_left ..))
  have sY:‖(G.longitudinal z).variation‖≤(H.longitudinal z).index.re/2:=by
    rw [H.cut_variations rt tb z |>.2]
    exact (restrict_bound tu (restrictPath ub (F false))).trans ((small false).trans (min_le_right ..))
  obtain ⟨ka,kb⟩:=(G.kg z).reference_inverse (show 0<(G.kg z).index.re from p) sK
  obtain ⟨ya,yb⟩:=(G.longitudinal z).reference_inverse (show 0<(G.longitudinal z).index.re from q) sY
  refine ⟨_,_,ka,ya,?_,?_⟩
  · apply kb.trans;apply le_trans _ ((le_max_left ..).trans (le_max_right ..))
    exact mul_le_mul_of_nonneg_left (restrict_bound tb (H.kg z).scale) (div_nonneg (by norm_num) p.le)
  · apply yb.trans;apply le_trans _ ((le_max_right ..).trans (le_max_right ..))
    exact mul_le_mul_of_nonneg_left (restrict_bound tb (H.longitudinal z).scale) (div_nonneg (by norm_num) q.le)

#print axioms HorizonMetric.of_geometric_limits
#print axioms HorizonMetric.uniform_two_inverse
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
