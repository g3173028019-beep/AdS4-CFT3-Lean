import AdS4CFT3.RenyiOrdinaryShape
/-! # Exact charged displacement sign and radial susceptibility
For a regular normalized Euclidean RN shape mode on a positive exterior
with H+M≥0, the normalizable departure from the SUSY formula factors into
(M²−Q²) times a strictly positive improper radial integral. This determines
both sides of the BPS crossing, not just the neutral strict inequality. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.General
open Real Filter Set
open scoped Topology
def scaled(M Q:ℝ)(y:ℝ→ℝ)(r:ℝ):=Z M Q y r/(Q^2-M^2)
lemma scaledD {H M Q r:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(ne:Q^2≠M^2)(hr:H<r):
    HasDerivAt (scaled M Q y) (Phi M Q r*y r/(r^2*f M Q r)) r:=by
  apply ((ZD e m hr).div_const (Q^2-M^2)).congr_deriv
  field_simp [sub_ne_zero.mpr ne] <;> ring
lemma scaled_mono {H M Q:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(ne:Q^2≠M^2):
    MonotoneOn (scaled M Q y) (Ioi H):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi H)
  · intro t ht;exact (scaledD e m ne ht).continuousAt.continuousWithinAt
  · intro t ht;rw [interior_Ioi] at ht;exact (scaledD e m ne ht).differentiableAt.differentiableWithinAt
  · intro t ht;rw [interior_Ioi] at ht;rw [(scaledD e m ne ht).deriv]
    exact div_nonneg (mul_nonneg (phiPos ..).le (nonnegative e.positive e.outside m ht))
      (mul_nonneg (sq_nonneg t) (e.outside _ ht).le)
lemma scaled_bolt {H M Q:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(ne:Q^2≠M^2):
    (∀r,H<r→0≤scaled M Q y r) ∧ Tendsto (scaled M Q y) (𝓝[>] H) (𝓝 0):=by
  obtain ⟨u,hu,uz,z⟩:=bolt_sequence e m
  have S:Tendsto (fun n=>scaled M Q y (u n)) atTop (𝓝 0):=by simpa only [scaled,zero_div] using z.div_const (Q^2-M^2)
  have mono:=scaled_mono e m ne
  have l(r:ℝ)(hr:H<r):0≤scaled M Q y r:=by
    apply le_of_tendsto S
    filter_upwards [(uz.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hr)] with j ht using mono (hu j) hr (le_of_lt ht)
  refine ⟨l,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha;filter_upwards [self_mem_nhdsWithin] with t ht using ha.trans_le (l t ht)
  · intro b hb;obtain ⟨i,hi⟩:∃j,scaled M Q y (u j)<b:=(S.eventually (Iio_mem_nhds hb)).exists
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hu i))] with t ht h using (mono ht (hu i) (le_of_lt h)).trans_lt hi
lemma scaled_positive_uv {H M Q d:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(ne:Q^2≠M^2)
    (lim:Tendsto (scaled M Q y) atTop (𝓝 d)):0<d:=by
  obtain ⟨B,hB⟩:=eventually_atTop.mp (m.uv (Ioi_mem_nhds (zero_lt_one:0<(1:ℝ))))
  let R:=max B H
  have hr(t:ℝ)(ht:R<t):H<t:=(le_max_right B H).trans_lt ht
  have mpos(t:ℝ)(ht:R<t):0<y t:=hB t ((le_max_left B H).trans ht.le)
  have inc:StrictMonoOn (scaled M Q y) (Ioi R):=by
    apply strictMonoOn_of_deriv_pos (convex_Ioi R)
    · intro t ht;exact (scaledD e m ne (hr _ ht)).continuousAt.continuousWithinAt
    · intro t ht;rw [interior_Ioi] at ht;rw [(scaledD e m ne (hr _ ht)).deriv]
      exact div_pos (mul_pos (phiPos ..) (mpos _ ht)) (mul_pos (sq_pos_of_pos (e.positive.trans (hr _ ht))) (e.outside _ (hr _ ht)))
  have a:R<R+1:=by linarith
  have b:R+1<R+2:=by linarith
  have lo:0≤scaled M Q y (R+1):=(scaled_bolt e m ne).1 _ (hr _ a)
  have v:=inc a (a.trans b) b
  have hi:scaled M Q y (R+2)≤d:=by
    apply ge_of_tendsto lim
    filter_upwards [eventually_gt_atTop (R+2)] with t ht using (inc (a.trans b) ((a.trans b).trans ht) ht).le
  exact (lo.trans_lt v).trans_le hi
theorem susceptibility {H M Q:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(ne:Q^2≠M^2):
    ∃I:ℝ,0<I ∧ Tendsto (fun r=>primitive M Q y (1/r)) (𝓝[>] H) (𝓝 I) ∧
      UVcoefficient y ((-M+(M^2-Q^2)*I)/3):=by
  obtain ⟨d,id,z,dh⟩:=sum_rule e m
  let I:=d/(Q^2-M^2)
  have l:Tendsto (scaled M Q y) atTop (𝓝 I):=z.div_const _
  have b:=scaled_bolt e m ne
  have p:Tendsto (fun r=>primitive M Q y (1/r)) (𝓝[>] H) (𝓝 I):=by
    have h:=b.2.const_sub I;rw [sub_zero] at h
    apply h.congr';filter_upwards [self_mem_nhdsWithin] with r hr
    unfold scaled;rw [id r hr];dsimp [I];field_simp [sub_ne_zero.mpr ne] <;> ring
  refine ⟨I,scaled_positive_uv e m ne l,p,?_⟩
  have eq: (-M+(M^2-Q^2)*I)/3= -(M+d)/3:=by dsimp [I];field_simp [sub_ne_zero.mpr ne] <;> ring
  rw [eq];exact beta e m dh
lemma equal_beta {H M Q:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(eq:Q^2=M^2):UVcoefficient y (-M/3):=by
  obtain ⟨c,id⟩:=Shape.const_on (H:=H) (F:=Z M Q y) (fun r hr=>by simpa only [eq,sub_self,zero_mul,zero_div] using ZD e m hr)
  obtain ⟨u,hu,_,z⟩:=bolt_sequence e m
  have zero:c=0:=tendsto_nhds_unique (f:=fun j=>Z M Q y (u j)) (tendsto_const_nhds.congr (fun j=>(id _ (hu j)).symm)) z
  obtain ⟨d,_,ld,dh⟩:=sum_rule e m
  have d0:d=0:=tendsto_nhds_unique ld (tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop H] with r hr using ((id r hr).trans zero).symm))
  simpa only [d0,add_zero] using beta e m dh
theorem classification {H M Q q L G:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)
    (hq:0<q)(hL:L≠0)(hG:0<G):
    ∃β:ℝ,UVcoefficient y β ∧
      (FGgeneral q L G M β=12*Twist.weight q L G M/π ↔ M^2=Q^2) ∧
      (FGgeneral q L G M β>12*Twist.weight q L G M/π ↔ M^2>Q^2) ∧
      (FGgeneral q L G M β<12*Twist.weight q L G M/π ↔ M^2<Q^2):=by
  have K:0<18*q*L^2/(8*π*G):=div_pos (mul_pos (mul_pos (by norm_num) hq) (sq_pos_of_ne_zero hL)) (by positivity)
  obtain ⟨β,b,I,pos,form⟩:∃β:ℝ,UVcoefficient y β ∧ ∃I:ℝ,0<I ∧ β+M/3=(M^2-Q^2)*I/3:=by
    by_cases eq:Q^2=M^2
    · exact ⟨_,equal_beta e m eq,1,zero_lt_one,by rw [eq];ring⟩
    · obtain ⟨I,p,_,uv⟩:=susceptibility e m eq;exact ⟨_,uv,I,p,by ring⟩
  have d:=difference (L:=L) hq hG M β;rw [form] at d
  have Δ:FGgeneral q L G M β-12*Twist.weight q L G M/π=(18*q*L^2/(8*π*G)*I/3)*(M^2-Q^2):=by rw [d];ring
  have k:0<18*q*L^2/(8*π*G)*I/3:=by positivity
  refine ⟨β,b,?_,?_,?_⟩
  · rw [←sub_eq_zero,Δ,mul_eq_zero,or_iff_right k.ne',sub_eq_zero]
  · constructor
    · intro l;have v:=sub_pos.mpr l;rw [Δ] at v;exact sub_pos.mp ((mul_pos_iff_of_pos_left k).mp v)
    · intro l;apply sub_pos.mp;rw [Δ];exact mul_pos k (sub_pos.mpr l)
  · constructor
    · intro l;by_contra! bad;have a:=mul_nonneg k.le (sub_nonneg.mpr bad);linarith
    · intro l;apply sub_neg.mp;rw [Δ];exact mul_neg_of_pos_of_neg k (sub_neg.mpr l)
end AdS4CFT3.Renyi.Shape.General
