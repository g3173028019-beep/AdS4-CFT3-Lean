import AdS4CFT3.TwistedBins
/-! # A nonuniform finite Bethe row at moving quantile floor(Nt)/N
Every amplitude and separation is evaluated at the two actual particles.
The right endpoint is present; uniform summable control is obtained from
the lower spacing, not assumed of the sum. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Filter Set Finset
open scoped Topology
structure Cloud (X d:ℝ→ℝ)(c K:ℝ):Prop where
  pos:0<c
  curvature:0≤K
  floorSlope:∀t∈Set.Icc 0 1,c≤d t
  regular:∀t∈Set.Icc 0 1,QuantileAt X t (1-t) (d t) c K
  slope:ContinuousOn d (Set.Icc 0 1)
structure PairFields (A:ℕ→ℝ→ℝ→ℝ)(M:ℝ):Prop where
  nonneg:0≤M
  bounded:∀n q u,q∈Set.Icc 0 1→u∈Set.Icc 0 (1-q)→|A n q (q+u)|≤M
  radial:∀n,∃L:ℝ,0≤L ∧ ∀q u,q∈Set.Icc 0 1→u∈Set.Icc 0 (1-q)→|A n q (q+u)-A n q q|≤L*u
  diag:∀n,ContinuousOn (fun q=>A n q q) (Set.Icc 0 1)
def qpMode (X:ℝ→ℝ)(A:ℕ→ℝ→ℝ→ℝ)(N i n:ℕ):ℝ:=
  quantileMode X (fun j y=>A j (origin N i) y) (origin N i) (scaleN N) (scaleN N) (neighbours N i) n
def qpRow (p:ℕ)(X:ℝ→ℝ)(A:ℕ→ℝ→ℝ→ℝ)(N i:ℕ):ℝ:=∑'n:ℕ,qpMode X A N i n/(n:ℝ)^p
theorem origin_valid {N i:ℕ}(hi:i<N):origin N i∈Set.Icc 0 1:=by
  have hN:0<N:=Nat.zero_lt_of_lt hi;have hn:0<(N:ℝ):=by exact_mod_cast hN
  unfold origin;refine ⟨by positivity,(div_le_iff₀ hn).2 ?_⟩;rw [one_mul];exact_mod_cast hi.le
private theorem mesh_rescale (b h:ℝ)(m:ℕ):meshMass 1 (b*h) m=b*meshMass b h m:=by
  unfold meshMass;rw [show -(1:ℝ)*(b*h)= -b*h by ring];ring
theorem varying_mesh {b h:ℕ→ℝ}{m:ℕ→ℕ}{B:ℝ}(hb:Tendsto b atTop (𝓝 B))(hB:0<B)
    (hh:Tendsto h atTop (𝓝[>] 0))(hm:Tendsto (fun N=>h N*(m N:ℝ)) atTop atTop):
    Tendsto (fun N=>meshMass (b N) (h N) (m N)) atTop (𝓝 (1/B)):=by
  have hbp:=hb.eventually (Ioi_mem_nhds hB)
  have hT:Tendsto (fun N=>b N*h N) atTop (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.2;refine ⟨by simpa using hb.mul (tendsto_nhdsWithin_iff.1 hh).1,?_⟩
    filter_upwards [hbp,(tendsto_nhdsWithin_iff.1 hh).2] with N u v;exact mul_pos u v
  have hw:Tendsto (fun N=>b N*h N*(m N:ℝ)) atTop atTop:=by simpa [mul_assoc] using hb.pos_mul_atTop hB hm
  have hz:=(mesh_limit (by norm_num:0<(1:ℝ)) hT hw).div hb hB.ne'
  simp only [div_one] at hz;apply hz.congr'
  filter_upwards [hbp] with N H
  change meshMass 1 (b N*h N) (m N)/b N=_
  rw [mesh_rescale];field_simp [(show 0<b N from H).ne']
private theorem rightWidth {N i:ℕ}(hi:i<N):scaleN N*scaleN N*(neighbours N i:ℝ)≤1-origin N i:=by
  rw [scaled_width (Nat.zero_lt_of_lt hi) hi];exact sub_le_self _ (by positivity)
theorem mode_major {X d:ℝ→ℝ}{c K M:ℝ}{A:ℕ→ℝ→ℝ→ℝ}
    (H:Cloud X d c K)(F:PairFields A M){N i n:ℕ}(hi:i<N)(hn:0<n):
    |qpMode X A N i n|≤M/((n:ℝ)*c):=by
  have hN:0<N:=Nat.zero_lt_of_lt hi
  have h:0<scaleN N:=by unfold scaleN;positivity
  have hnr:0<(n:ℝ):=by exact_mod_cast hn
  apply moving_bounded h hnr H.pos F.nonneg
  · intro j hj;exact F.bounded n _ _ (origin_valid hi) (displ h h hj (rightWidth hi))
  · intro j hj;exact (lowPlace h h hj (rightWidth hi) (H.regular _ (origin_valid hi))).1
theorem quantile_row_mode {X d:ℝ→ℝ}{c K M:ℝ}{A:ℕ→ℝ→ℝ→ℝ}
    (H:Cloud X d c K)(F:PairFields A M){t:ℝ}(ht:t∈Set.Ico 0 1){n:ℕ}(hn:0<n):
    Tendsto (fun N=>qpMode X A N (bin N t) n) atTop (𝓝 (A n t t/((n:ℝ)*d t))):=by
  have hnr:0<(n:ℝ):=by exact_mod_cast hn
  let q:=fun N:ℕ=>origin N (bin N t)
  have hq:Tendsto q atTop (𝓝[Set.Icc 0 1] t):=by
    apply tendsto_nhdsWithin_iff.2;refine ⟨origin_limit ht,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN;exact origin_valid (bin_bounds hN ht).1
  have hts:t∈Set.Icc 0 1:=⟨ht.1,ht.2.le⟩
  have hD:Tendsto (fun N=>(n:ℝ)*d (q N)) atTop (𝓝 ((n:ℝ)*d t)):=
    ((H.slope.continuousWithinAt hts).tendsto.comp hq).const_mul _
  have hA:Tendsto (fun N=>A n (q N) (q N)) atTop (𝓝 (A n t t)):=
    ((F.diag n).continuousWithinAt hts).tendsto.comp hq
  obtain ⟨L,hL,hl⟩:=F.radial n
  let right:=fun N:ℕ=>neighbours N (bin N t)
  let base:=fun N:ℕ=>A n (q N) (q N)*meshMass (n*d (q N)) (scaleN N) (right N)
  have hbase:Tendsto base atTop (𝓝 (A n t t/((n:ℝ)*d t))):=by
    simpa only [base,mul_one_div] using hA.mul (varying_mesh hD (mul_pos hnr (H.pos.trans_le (H.floorSlope _ hts)))
      scaleN_limit (window_limit ht))
  suffices he:Tendsto (fun N=>qpMode X A N (bin N t) n-base N) atTop (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using he.add hbase
  have hc:0<c:=H.pos
  have Cpos:0≤momentMajor 2 ((n:ℝ)*c):=by unfold momentMajor;positivity
  have hz:Tendsto (fun N=>scaleN N*driftMajor n c L M K) atTop (𝓝 0):=by
    simpa using (tendsto_nhdsWithin_iff.1 scaleN_limit).1.mul_const (driftMajor n c L M K)
  apply squeeze_zero_norm' _ hz
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have h:0<scaleN N:=by unfold scaleN;positivity
  have hi:bin N t<N:=(bin_bounds hN ht).1
  have hqr:q N∈Set.Icc 0 1:=origin_valid hi
  have hu:scaleN N*scaleN N*(right N:ℝ)≤1-q N:=rightWidth hi
  have ha0:|A n (q N) (q N)|≤M:=by simpa only [add_zero] using F.bounded n (q N) 0 hqr ⟨le_rfl,sub_nonneg.mpr hqr.2⟩
  rw [Real.norm_eq_abs];apply le_trans (b:=scaleN N*driftMajor n c L |A n (q N) (q N)| K)
  · apply moving_mode_error h h.le hnr H.pos (H.floorSlope _ hqr) hL H.curvature
    · intro j hj;exact (lowPlace h h hj hu (H.regular _ hqr)).1
    · intro j hj;exact (lowPlace h h hj hu (H.regular _ hqr)).2
    · intro j hj;unfold sampled;rw [mul_assoc];exact hl _ _ hqr (displ h h hj hu)
  · have hK:0≤K:=H.curvature;unfold driftMajor;gcongr
#print axioms quantile_row_mode
end AdS4CFT3.Twisted

