import AdS4CFT3.RenyiRiccatiNeutral
/-! # Arbitrary simple outer Euclidean RN bolts: a uniform Riccati capacity
The cubic s(r)=r²f(r)/(r−H) is positive and extends through a simple outer
bolt with s(H)=H² f′(H). The quantity 2r²/s(r) is globally bounded on
[H,∞) (indeed it decays); this furnishes the moving-slab iteration parameter.
No lower bound uniform over a family of near-extremal holes is claimed. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.RN
open General Filter Real Set
open scoped Topology
structure Bolt(H M Q:ℝ) extends Exterior H M Q:Prop where
  simple:0<fp M Q H
def cubic(H M r:ℝ):=r^3+H*r^2+(H^2-1)*r+(H^3-H-2*M)
def capacity(H M r:ℝ):=2*r^2/cubic H M r
lemma charge_eq {H M Q:ℝ}(b:Bolt H M Q):Q^2=H^4-H^2-2*M*H:=by
  have h:=b.bolt;unfold f at h;field_simp [b.positive.ne'] at h;linarith
lemma factor {H M Q:ℝ}(b:Bolt H M Q){r:ℝ}(hr:0<r):r^2*f M Q r=(r-H)*cubic H M r:=by
  unfold f cubic;rw [charge_eq b];field_simp [hr.ne'] <;> ring
lemma cubic_bolt {H M Q:ℝ}(b:Bolt H M Q):cubic H M H=H^2*fp M Q H:=by
  unfold cubic fp;rw [charge_eq b];field_simp [b.positive.ne'] <;> ring
lemma cubic_pos {H M Q r:ℝ}(b:Bolt H M Q)(hr:H≤r):0<cubic H M r:=by
  rcases eq_or_lt_of_le hr with rfl|gt
  · rw [cubic_bolt b];exact mul_pos (sq_pos_of_pos b.positive) b.simple
  · have h:=factor b (b.positive.trans gt)
    exact pos_of_mul_pos_right (h▸mul_pos (sq_pos_of_pos (b.positive.trans gt)) (b.outside _ gt)) (sub_nonneg.mpr gt.le)
lemma cubicC(H M:ℝ):Continuous (cubic H M):=by unfold cubic;fun_prop
lemma capacityU(H M:ℝ):Tendsto (capacity H M) atTop (𝓝 0):=by
  have i:Tendsto (fun t:ℝ=>1/t) atTop (𝓝 0):=by simpa [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))
  let a:=fun u:ℝ=>2*u/(1+H*u+(H^2-1)*u^2+(H^3-H-2*M)*u^3)
  have c:ContinuousAt a 0:=by unfold a;fun_prop (disch:=norm_num)
  have h:=c.tendsto.comp i
  have z:a 0=0:=by simp [a]
  rw [z] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  change a (1/r)=capacity H M r
  unfold a capacity
  have e:1+H*(1/r)+(H^2-1)*(1/r)^2+(H^3-H-2*M)*(1/r)^3=cubic H M r/r^3:=by unfold cubic;field_simp [rp.ne'] <;> ring
  rw [e];by_cases eq:cubic H M r=0
  · simp [eq]
  · field_simp [rp.ne',eq] <;> ring
theorem bounded {H M Q:ℝ}(b:Bolt H M Q):∃K:ℝ,0<K ∧ ∀r,H≤r→capacity H M r≤K:=by
  obtain ⟨B,hB⟩:=eventually_atTop.mp ((capacityU H M).eventually (Iio_mem_nhds (by norm_num:(0:ℝ)<1)))
  let R:=max H B
  have C:ContinuousOn (capacity H M) (Icc H R):=by
    intro t ht;have c:=cubicC H M;unfold capacity
    exact ((continuousAt_const.mul (continuousAt_id.pow 2)).div c.continuousAt (cubic_pos b ht.1).ne').continuousWithinAt
  obtain ⟨x,_,mx⟩:=isCompact_Icc.exists_isMaxOn ⟨H,⟨le_rfl,le_max_left ..⟩⟩ C
  refine ⟨max 1 (capacity H M x),lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro r hr;by_cases h:r≤R
  · exact (mx ⟨hr,h⟩).trans (le_max_right ..)
  · exact (hB _ ((le_max_right H B).trans (le_of_not_ge h))).le.trans (le_max_left ..)
def K {H M Q:ℝ}(b:Bolt H M Q):=Classical.choose (bounded b)
lemma Kpos {H M Q:ℝ}(b:Bolt H M Q):0<K b:=(Classical.choose_spec (bounded b)).1
def gain {H M Q:ℝ}(b:Bolt H M Q)(r:ℝ):=1/(K b*cubic H M r)
lemma control {H M Q r:ℝ}(b:Bolt H M Q)(hr:H≤r):0≤gain b r ∧ 2*gain b r*r^2≤1:=by
  have k:0<K b:=Kpos b;have p:=cubic_pos b hr
  have h:capacity H M r≤K b:=(Classical.choose_spec (bounded b)).2 r hr
  unfold capacity at h
  have z:2*r^2≤K b*cubic H M r:=(div_le_iff₀ p).mp h
  unfold gain;exact ⟨by positivity,by field_simp [k.ne',p.ne'] <;> nlinarith⟩
end AdS4CFT3.Renyi.Shape.RN
