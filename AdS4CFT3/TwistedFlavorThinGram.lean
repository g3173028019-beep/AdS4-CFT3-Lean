import AdS4CFT3.TwistedFlavorGramAllocation
import AdS4CFT3.TwistedFlavorJointLaw
/-!
# Sparse angular outliers cannot dominate physical microscopic pairs

An exceptional set containing o(N) colors need not have negligible
two-color weight in an arbitrary cloud. At a true four-flavor root,
discarding every pair that touches it leaves the *good-good* bin-Gram
lower certificate intact, up to its small removed bin masses. Sharpness
of the full variational energy then rules out concentration on that set.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def excise {N M:ℕ} (tag:Fin N→Option (Fin M)) (bad:Finset (Fin N)) (i:Fin N) :=
  if i∈bad then none else tag i

theorem excised_bin {N M:ℕ} (tag:Fin N→Option (Fin M)) (bad:Finset (Fin N)) (j:Fin M) :
    binFiber (excise tag bad) (some j)=binFiber tag (some j) \ bad := by
  ext i;by_cases hi:i∈bad <;>simp [excise,binFiber,hi]

theorem excised_mass_loss {N M:ℕ} (hn:0<N) (tag:Fin N→Option (Fin M)) (bad:Finset (Fin N)) (j:Fin M) :
    binMass tag j-binMass (excise tag bad) j∈Set.Icc 0 ((bad.card:ℝ)/(N:ℝ)) := by
  let J:=binFiber tag (some j)
  have n:0<(N:ℝ):=by exact_mod_cast hn
  have h:#J≤#(J\bad)+#bad:=card_le_card_sdiff_add_card
  have b:#(J\bad)≤#J:=card_le_card sdiff_subset
  unfold binMass;rw [excised_bin,←sub_div]
  change (↑(#J)-↑(#(J\bad)))/(N:ℝ)∈Set.Icc 0 _
  refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast b)) n.le,div_le_div_of_nonneg_right ?_ n.le⟩
  have z:(J.card:ℝ)≤((J\bad).card:ℝ)+(bad.card:ℝ):=by exact_mod_cast h
  linarith

def thinGram {N:ℕ} (w:Point N) (R:ℝ) (bad:Finset (Fin N)) :=
  ∑i,∑j,if i∈bad ∨ j∈bad then gramPair w R i j else 0

theorem finite_sparse_gram {N M:ℕ} (hn:0<N) (w:Point N) (tag:Fin N→Option (Fin M))
    (u:Fin M→ℝ) (bad:Finset (Fin N)) {δ T R:ℝ} (dp:0<δ) (rp:0<R) (rt:R≤T)
    (cell:∀j,∀i∈binFiber tag (some j),position w i∈Set.Icc (u j) (u j+δ)) :
    thinGram w R bad≤fullGram w R-histSquare tag δ T*probeMoment R+
      (M:ℝ)*(2/δ)*((bad.card:ℝ)/(N:ℝ))*probeMoment R := by
  let q:=excise tag bad;let r:=probeMoment R;let e:=δ+T/sqrt N
  let o:ℝ:=(bad.card:ℝ)/(N:ℝ)
  have op:0≤o:=by dsimp [o];positivity
  have rr:0≤r:=by dsimp [r,probeMoment];positivity
  have den:δ≤e:=le_add_of_nonneg_right (div_nonneg (rp.le.trans rt) (sqrt_nonneg _))
  have e0:=dp.trans_le den
  let remain:=fun i j=>if i∈bad ∨ j∈bad then 0 else gramPair w R i j
  have rem0(i j):0≤remain i j:=by unfold remain;split <;>simp [gramPair_nn w rp.le]
  have c'(j:Fin M)(i:Fin N)(hi:i∈binFiber q (some j)):i∈binFiber tag (some j) ∧ i∉bad := by
    change i∈binFiber (excise tag bad) (some j) at hi;rw [excised_bin] at hi;exact mem_sdiff.mp hi
  have one(j:Fin M):binMass q j^2/e*r≤∑i∈binFiber q (some j),∑l∈binFiber q (some j),remain i l:=by
    apply (block_gram_ref hn w q u dp rp rt (fun j i hi=>cell j i (c' j i hi).1) j).trans_eq
    apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro l hl;simp only [remain,(c' j i hi).2,(c' j l hl).2,false_or,ite_false]
  have keep:histSquare q δ T*r≤∑i,∑j,remain i j:=by
    unfold histSquare;rw [sum_mul]
    exact (sum_le_sum (s:=univ) (fun j _=>one j)).trans (drop_cross_bins q remain rem0)
  have split:thinGram w R bad+(∑i,∑j,remain i j)=fullGram w R:=by
    rw [←gramPairs_total];unfold thinGram
    rw [←sum_add_distrib];apply sum_congr rfl;intro i _
    rw [←sum_add_distrib];apply sum_congr rfl;intro j _
    dsimp [remain];split <;>simp
  have row(j:Fin M):binMass tag j^2/e-binMass q j^2/e≤(2/δ)*o:=by
    let x:=binMass tag j;let y:=binMass q j
    have a:=bin_mass_unit hn tag j;have b:=bin_mass_unit hn q j
    have c:=excised_mass_loss hn tag bad j
    have low:0≤x-y:=c.1
    have z:=mul_le_mul c.2 (show x+y≤2 by linarith only [a.2,b.2]) (add_nonneg a.1 b.1) op
    have head:x^2-y^2≤2*o:=by change (x-y)*(x+y)≤o*2 at z;linarith only [z]
    rw [←sub_div]
    apply (div_le_div_of_nonneg_right head e0.le).trans
    exact (div_le_div_of_nonneg_left (by positivity : 0≤2*o) dp den).trans_eq (by ring)
  have h:=sum_le_sum (s:=univ) (fun j _=>row j)
  rw [sum_sub_distrib] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have pr:=mul_le_mul_of_nonneg_right h rr
  change (histSquare tag δ T-histSquare q δ T)*r≤(M:ℝ)*(2/δ*o)*r at pr
  change _≤fullGram w R-histSquare tag δ T*r+(M:ℝ)*(2/δ)*o*r
  linarith only [pr,keep,split]

theorem negligible_pair_outliers {k:ℕ} (hk:0<k) {p:Region} {η R:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (rp:0<R)
    (w:∀N,Point N) (S:∀N,Baryonic.State p (levelTime k hk) η (w N))
    (bad:∀N,Finset (Fin N)) (rare:Tendsto (fun N=>((bad N).card:ℝ)/(N:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N=>thinGram (w N) R (bad N)) atTop (𝓝 0) := by
  let D:=sortedD p η;let K:=gramRate p R;let U:=quantitativeGridCap D k
  have H:=sorted_pos h;have ord:=sorted_order p η
  have k0:=gramRate_pos ha hb R;have kp:0<(k:ℝ):=by exact_mod_cast hk
  have sl:Tendsto (fun M:ℕ=>U/K/(M:ℝ)) atTop (𝓝 0):=tendsto_const_div_atTop_nhds_zero_nat _
  apply Metric.tendsto_nhds.mpr;intro ε ep
  obtain ⟨M,hm,rM,small⟩:=((eventually_gt_atTop (0:ℕ)).and
    (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop R).and (sl.eventually_lt_const (half_pos ep)))).exists
  let δ:=step D k M;have dp:0<δ:=step_pos H ord kp hm
  obtain ⟨C⟩:=tags_exist H ord kp hm
  have m1:1≤(M:ℝ):=by exact_mod_cast hm
  have mp:0<(M:ℝ):=by exact_mod_cast hm
  have lim:= (rare.const_mul ((M:ℝ)*(2/δ))).mul_const (probeMoment R)
  simp only [mul_zero,zero_mul] at lim
  have sn:Tendsto (fun N:ℕ=>sqrt (N:ℝ)) atTop atTop:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),sn.eventually_ge_atTop ((M:ℝ)^5),lim.eventually_lt_const (half_pos ep)] with N hn dom err
  let q:=occTag D k dp (w N)
  have gain:= (true_gram_reference ha hb hk hm hn h (S N) m1 rp rM dp C).2
  have up:=growing_mesh_slack hk hm hn h (S N) dom
  have ex:fullGram (w N) R-histSquare q δ M*probeMoment R≤U/K/(M:ℝ):=by
    rw [le_div_iff₀ mp,le_div_iff₀ k0]
    have a:=mul_le_mul_of_nonneg_left gain mp.le;linarith only [a,up]
  have bounds:=finite_sparse_gram hn (w N) q (base (start D k) δ) (bad N) dp rp rM (fun j i hi=>by
    have c:=idx_inside dp ((mem_filter.mp hi).2);exact ⟨c.1,c.2.le⟩)
  have z:0≤thinGram (w N) R (bad N):=sum_nonneg (fun i _=>sum_nonneg (fun j _=>by split_ifs;exact gramPair_nn _ rp.le _ _;rfl))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg z]
  linarith only [bounds,ex,small,err]
#print axioms negligible_pair_outliers
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
