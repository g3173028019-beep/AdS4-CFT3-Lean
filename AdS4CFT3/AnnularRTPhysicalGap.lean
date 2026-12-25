import AdS4CFT3.AnnularRTLargeGap

/-!
# Common physical cutoff for arbitrary vertical asymptotic ends

The AdS perimeter counterterm uses the physical Poincaré cutoff z=δ,
not the polar angle. If the log radius approaches its circle with zero
linear normal derivative (orthogonal anchoring), no finite part is lost
when converting the two independent end angles to this common height.
No rate relation is imposed on the two angles.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def edgeCounter (a b : ℝ) (F : ℝ→ℝ) (s : ℝ) := exp (b-F s)/(a*sin s)

theorem edge_counter_exact (a b l : ℝ) (F : ℝ→ℝ) :
    exp b/depth (zeta a l) (F l)=edgeCounter a b F l := by
  unfold depth zeta edgeCounter; rw [exp_sub]; ring

theorem vertical_counter_limit {a b : ℝ} (ap : 0<a) {F : ℝ→ℝ} (atRim : F 0=b) (vertical : HasDerivAt F 0 0) :
    Tendsto (fun l=>angleCounter a l-edgeCounter a b F l) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let N := fun s:ℝ=>cos s-exp (b-F s)
  have N0 : N 0=0 := by simp [N,atRim]
  have ND : HasDerivAt N 0 0 := by
    simpa only [sin_zero,neg_zero,mul_zero,sub_zero] using (hasDerivAt_cos (0:ℝ)).fun_sub ((vertical.const_sub b).exp)
  have h : Tendsto (fun s=>N s/s) (𝓝[>] 0) (𝓝 0) := by
    apply (hasDerivAt_iff_tendsto_slope_left_right.mp ND).2.congr
    intro s; rw [slope_def_field,N0,sub_zero,sub_zero]
  have d : Tendsto (fun s:ℝ=>sin s/s) (𝓝[>] 0) (𝓝 1) := by
    have sd : HasDerivAt sin 1 0 := by simpa only [cos_zero] using hasDerivAt_sin (0:ℝ)
    apply (hasDerivAt_iff_tendsto_slope_left_right.mp sd).2.congr
    intro s; rw [slope_def_field,sin_zero,sub_zero,sub_zero]
  have H := h.div (d.const_mul a) (by simpa using ap.ne' : a*1≠0)
  rw [zero_div] at H
  apply H.congr'; filter_upwards [Ioo_mem_nhdsGT pi_pos] with s S
  change (N s/s)/(a*(sin s/s))=cos s/(a*sin s)-exp (b-F s)/(a*sin s)
  unfold N; field_simp [S.1.ne',(sin_pos_of_pos_of_lt_pi S.1 S.2).ne',ap.ne']

structure PhysicalEnds (c : MeridianCurve) (D : MeridianCuts) (a b d : ℝ) where
  innerLog : ℝ→ℝ
  outerLog : ℝ→ℝ
  innerValue : innerLog 0=b
  outerValue : outerLog 0=d
  innerVertical : HasDerivAt innerLog 0 0
  outerVertical : HasDerivAt outerLog 0 0
  cuts : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    depth (c.height (D.left δ)) (c.logScale (D.left δ))=δ ∧
    depth (c.height (D.right δ)) (c.logScale (D.right δ))=δ ∧
    c.logScale (D.left δ)=innerLog (D.leftAngle δ) ∧ c.logScale (D.right δ)=outerLog (D.rightAngle δ)

theorem physical_angular_counter_agree {a b d w : ℝ} (A : a∈Ioo (0:ℝ) 1)
    {c : MeridianCurve} {D : MeridianCuts} (UV : D.approaches c a w) (E : PhysicalEnds c D a b d) :
    Tendsto (fun δ=>angleCounter a (D.leftAngle δ)-exp b/δ) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun δ=>angleCounter a (D.rightAngle δ)-exp d/δ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨good,L,R,_⟩ := UV
  have V := (vertical_counter_limit A.1 E.innerValue E.innerVertical).comp L
  have W := (vertical_counter_limit A.1 E.outerValue E.outerVertical).comp R
  constructor
  · apply V.congr'; filter_upwards [good,E.cuts] with δ G K
    obtain ⟨_,_,_,_,_,e,_⟩ := G; obtain ⟨h,_,j,_⟩ := K
    rw [e,j] at h
    change _ - edgeCounter a b E.innerLog (D.leftAngle δ)=_
    rw [←edge_counter_exact,h]
  · apply W.congr'; filter_upwards [good,E.cuts] with δ G K
    obtain ⟨_,_,_,_,_,_,e⟩ := G; obtain ⟨_,h,_,j⟩ := K
    rw [e,j] at h
    change _ - edgeCounter a d E.outerLog (D.rightAngle δ)=_
    rw [←edge_counter_exact,h]

def physicalRegulated (D : MeridianCuts) (c : MeridianCurve) (b d δ : ℝ) :=
  D.regulated c δ-(exp b+exp d)/δ

theorem actual_perimeter_gap {a b d w area : ℝ} (A : a∈Ioo (0:ℝ) 1) {c : MeridianCurve}
    {D : MeridianCuts} (UV : D.approaches c a w) (E : PhysicalEnds c D a b d)
    (fin : Tendsto (physicalRegulated D c b d) (𝓝[>] 0) (𝓝 area)) (large : largeGap≤w) : -2<area := by
  obtain ⟨J,K⟩ := physical_angular_counter_agree A UV E
  have H := (fin.sub J).sub K
  simp only [sub_zero] at H
  apply disconnected_strictly_lower_at_large_gap A c D UV _ large
  apply H.congr; intro δ
  change physicalRegulated D c b d δ-(angleCounter a (D.leftAngle δ)-exp b/δ)-
    (angleCounter a (D.rightAngle δ)-exp d/δ)=D.renormalized c a δ
  unfold physicalRegulated MeridianCuts.renormalized; ring

#print axioms actual_perimeter_gap
end AdS4CFT3.AnnularRT
