import AdS4CFT3.TwistedDilog
import AdS4CFT3.TwistedClassicalSum
/-! # Branch-corrected finite Bethe-potential channel, both particle orderings
The off-diagonal imaginary dilogarithms are *not* replaced by the
unit-disk series when their modulus is greater than one. Their actual
radial continuation produces the linear branch term; after its removal
the two ordered finite sums have their verified continuum limit. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Filter Set Finset MeasureTheory
open scoped Topology
def ang (u v:ℝ→ℝ)(δ q r:ℝ):ℝ:=v r-u q+δ
structure WeylWindow (u v:ℝ→ℝ)(δ:ℝ):Prop where
  diag:∀q∈Set.Icc 0 1,ang u v δ q q∈Set.Icc 0 (2*Real.pi)
  off:∀q r,q∈Set.Icc 0 1 → r∈Set.Icc 0 1 → q≠r → ang u v δ q r∈Set.Ioo 0 (2*Real.pi)
def rightLip (f:ℝ→ℝ)(L:ℝ):Prop:=∀q r,q∈Set.Icc 0 1 → r∈Set.Icc 0 (1-q)→|f (q+r)-f q|≤L*r
def twoBody (a b T:ℝ):ℝ:=radial a (-T)+radial b T-(Real.pi-b)*T
theorem clear_branch {a b T:ℝ}(ht:0≤T)(hb:b∈Set.Ioo 0 (2*Real.pi)):
    twoBody a b T=small a (-T)+small b (-T):=by
  unfold twoBody;rw [inside (neg_nonpos.mpr ht),continued_branch hb.1 hb.2 ht];ring
def channel (X u v:ℝ→ℝ)(δ:ℝ)(N:ℕ):ℝ:=(1/((N:ℝ)*Real.sqrt N))*
  ∑i∈range N,∑l∈range (neighbours N i),
    twoBody (ang u v δ (origin N i) (origin N (i+l+1)))
      (ang u v δ (origin N (i+l+1)) (origin N i)) (gap X N i (i+l+1))
private theorem posGap {X d:ℝ→ℝ}{c K:ℝ}(H:Cloud X d c K){N i l:ℕ}(hi:i<N)(hl:l<neighbours N i):
    0<gap X N i (i+l+1):=by
  have hN:=Nat.zero_lt_of_lt hi;have h:0<scaleN N:=by unfold scaleN;positivity
  have hu:scaleN N*scaleN N*(neighbours N i:ℝ)≤1-origin N i:=by rw [scaled_width hN hi];exact sub_le_self _ (by positivity)
  rw [←discrete_separation hN]
  apply lt_of_lt_of_le _ (lowPlace h h hl hu (H.regular _ (origin_valid hi))).1
  apply mul_pos H.pos;unfold sample;positivity
private theorem small_eq (X u v:ℝ→ℝ)(δ:ℝ)(N i j:ℕ):
    small (ang u v δ (origin N i) (origin N j)) (-(gap X N i j))=
      ∑'n:ℕ,microMode 2 X (fermionPhase Real.sin u v δ) N i j n:=by
  apply tsum_congr;intro n;unfold liTerm microMode fermionPhase ang
  rw [mul_neg,neg_mul]
theorem channel_finite {X d u v:ℝ→ℝ}{c K δ:ℝ}(H:Cloud X d c K)(W:WeylWindow u v δ)(N:ℕ):
    channel X u v δ N=microPairs 2 X (fermionPhase Real.sin u v δ) N+
      microPairs 2 X (fermionPhase Real.sin (fun x=> -v x) (fun x=> -u x) δ) N:=by
  unfold channel microPairs;rw [←mul_add,←Finset.sum_add_distrib]
  congr 1;apply Finset.sum_congr rfl;intro i hi;rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro l hl
  have hi':i<N:=mem_range.mp hi
  have hl':l<neighbours N i:=mem_range.mp hl
  have hj:i+l+1<N:=by unfold neighbours at hl';omega
  have hn:0<(N:ℝ):=by exact_mod_cast Nat.zero_lt_of_lt hi'
  have hne:origin N (i+l+1)≠origin N i:=by unfold origin;apply ne_of_gt;apply (div_lt_div_iff_of_pos_right hn).2;exact_mod_cast (show i < i + l + 1 by omega)
  have e:ang u v δ (origin N (i+l+1)) (origin N i)=ang (fun x=> -v x) (fun x=> -u x) δ (origin N i) (origin N (i+l+1)):=by unfold ang;ring
  rw [clear_branch (posGap H hi' hl').le (W.off _ _ (origin_valid hj) (origin_valid hi') hne),e,
    small_eq X u v δ N i (i+l+1),small_eq X (fun x=> -v x) (fun x=> -u x) δ N i (i+l+1)]
private theorem half_limit {X d u v:ℝ→ℝ}{c K L δ:ℝ}(H:Cloud X d c K)(hL:0≤L)
    (hu:ContinuousOn u (Set.Icc 0 1))(hv:ContinuousOn v (Set.Icc 0 1))
    (hvL:rightLip v L)(W:WeylWindow u v δ):
    Tendsto (microPairs 2 X (fermionPhase Real.sin u v δ)) atTop
      (𝓝 ((∫q:ℝ in Set.Ico 0 1,g 1 Real.pi (ang u v δ q q)/d q)/2)):=by
  have hx:=finite_bethe_bernoulli (Δ:=δ) H hL hu hv hvL
    (fun t ht=>W.diag t ⟨ht.1,ht.2.le⟩)
  have F:=phase_fields (Δ:=δ) Real.continuous_sin Real.abs_sin_le_one Real.abs_sin_sub_sin_le hL hu hv hvL
  apply (hx.1.div_const 2).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [micro_eq_empirical H F hN (by decide:0<2)];ring
theorem channel_limit {X d u v:ℝ→ℝ}{c K Lu Lv δ:ℝ}(H:Cloud X d c K)(huL:0≤Lu)(hvL:0≤Lv)
    (hu:ContinuousOn u (Set.Icc 0 1))(hv:ContinuousOn v (Set.Icc 0 1))
    (hlu:rightLip u Lu)(hlv:rightLip v Lv)(W:WeylWindow u v δ):
    Tendsto (channel X u v δ) atTop (𝓝 (∫q:ℝ in Set.Ico 0 1,g 1 Real.pi (ang u v δ q q)/d q)):=by
  have ha:=half_limit H hvL hu hv hlv W
  have hneg:rightLip (fun x=> -u x) Lu:=by
    intro q r hq hr;rw [neg_sub_neg,abs_sub_comm];exact hlu _ _ hq hr
  have W':WeylWindow (fun x=> -v x) (fun x=> -u x) δ:=by
    constructor
    · intro q hq;simpa [ang,sub_eq_add_neg,add_comm,add_assoc,add_left_comm] using W.diag q hq
    · intro q r hq hr hn;simpa [ang,sub_eq_add_neg,add_comm,add_assoc,add_left_comm] using W.off r q hr hq hn.symm
  have hb:=half_limit (u:=fun x=> -v x) (v:=fun x=> -u x) H huL hv.neg hu.neg hneg W'
  have ee (q:ℝ):ang (fun x=> -v x) (fun x=> -u x) δ q q=ang u v δ q q:=by unfold ang;ring
  simp_rw [ee] at hb
  have joined:=ha.add hb;rw [show ∀a:ℝ,a/2+a/2=a by intro _;ring] at joined
  exact joined.congr (fun N=>(channel_finite H W N).symm)
def normalizedAngles (D:Charges)(v:ℝ):Charges:=
  ⟨v-D.a+2*Real.pi,v-D.b+2*Real.pi,v+D.c,v+D.d⟩
theorem long_range_coefficient (D:Charges)(v:ℝ):
    (Real.pi-(normalizedAngles D v).c)+(Real.pi-(normalizedAngles D v).d)-
      (Real.pi-(normalizedAngles D v).a)-(Real.pi-(normalizedAngles D v).b)=4*Real.pi-D.sum:=by
  unfold normalizedAngles Charges.sum;ring
theorem branch_kernel (D:Charges)(v:ℝ):
    g 1 Real.pi (normalizedAngles D v).c+g 1 Real.pi (normalizedAngles D v).d-
      g 1 Real.pi (normalizedAngles D v).a-g 1 Real.pi (normalizedAngles D v).b=bethePoly D v:=by
  unfold normalizedAngles bethePoly g;ring
#print axioms channel_limit
#print axioms branch_kernel
end AdS4CFT3.Twisted.RadialBethe

