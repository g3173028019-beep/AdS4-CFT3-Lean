import AdS4CFT3.TwistedGeneralLevelOpen
/-! Near-optimal strict angular competitors, all fixed positive levels. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Finset Filter
open scoped Topology
def levelScale (K:ℕ):ℝ:=(K:ℝ)*Real.pi/4+3*maj/2
def levelSampledAngle {N M:ℕ}(K:ℕ)(hM:0<M)(w:Point N)(i:Fin N):ℝ:=shrink N*binAngle (levelSampleTag K hM w) binBase (levelRadialX K w) i
def levelSamplingGap {N M:ℕ}(K:ℕ)(hM:0<M)(w:Point N):ℝ:=levelValue K w-levelTestValue K w (levelSampledAngle K hM w)
theorem level_first_moment {N K:ℕ}(kp:0<K){w:Point N}(hN:0<N)(S:State (levelTime K kp) w):
    (K:ℝ)*(Real.pi/8)*(∑i,|rpart w i|)≤levelScale K*N*Real.sqrt N:=by
  let r:=rpart w
  let a:=fun i=>if 0≤r i then Real.pi/8 else -(Real.pi/8)
  have ok:allowed a:=by intro i;unfold a;split_ifs <;>constructor <;>linarith [Real.pi_pos]
  have each(i:Fin N):r i*a i=(Real.pi/8)*|r i|:=by
    unfold a;split_ifs with h
    · rw [abs_of_nonneg h];ring
    · rw [abs_of_neg (lt_of_not_ge h)];ring
  have nonneg(i j:Fin N):0≤vpair r a i j:=(potential_bounds _ (allowed_pair ok i j)).1
  have lo:(K:ℝ)*(Real.pi/8)*(∑i,|r i|)≤levelYang K r a:=by
    unfold levelYang;simp_rw [each];rw [←mul_sum];have v:0≤∑i,∑j,vpair r a i j:=sum_nonneg (fun i _=>sum_nonneg (fun j _=>nonneg i j));linarith
  exact lo.trans ((level_saddle_max kp S ok).trans (level_finite_saddle_upper kp hN S))
theorem level_sampledAngle_ok {N M:ℕ}(K:ℕ)(hM:0<M)(w:Point N):allowed (levelSampledAngle K hM w):=by
  intro i;apply abs_lt.mp;rw [levelSampledAngle,abs_mul,abs_of_nonneg (shrink_mem N).1]
  apply (mul_le_mul_of_nonneg_left (binAngle_bound ..) (shrink_mem N).1).trans_lt
  nlinarith [mul_pos (sub_pos.mpr (shrink_mem N).2) Real.pi_pos]
theorem level_binCS_upper {N M K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(hN:0<N)(q:Fin N→Option (Fin M))(c:Fin M→ℝ):levelBinCS K w q c≤2*levelScale K/sqrt (K:ℝ):=by
  let r:=rpart w;let B:=binAngle q c (levelRadialX K w);let u:=levelWidth K N
  have np:0<(N:ℝ):=by exact_mod_cast hN
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  have up:0<u:=by dsimp [u,levelWidth];positivity
  have sk:0<sqrt (K:ℝ):=sqrt_pos.mpr kr
  have su:sqrt (K:ℝ)*u=sqrt (N:ℝ):=by dsimp [u,levelWidth];field_simp [sk.ne']
  have h(i:Fin N):r i*B i≤(Real.pi/4)*|r i|:=by
    apply (le_abs_self _).trans;rw [abs_mul,mul_comm _ (|r i|)];apply mul_le_mul_of_nonneg_left (binAngle_bound ..) (abs_nonneg _)
  have e:=sum_le_sum (s:=univ) (fun i _=>h i);rw [←mul_sum] at e
  have a:(∑i,levelRadialX K w i*B i)=(∑i,r i*B i)/u:=by rw [Finset.sum_div];apply sum_congr rfl;intro i _;change r i/u*B i=r i*B i/u;ring
  change (∑i,levelRadialX K w i*B i)/(N:ℝ)≤_;rw [a,div_div,div_le_iff₀ (mul_pos up np)]
  have m:=level_first_moment kp hN S
  rw [←su] at m
  have z:0≤(∑i,|r i|):=sum_nonneg (fun i _=>abs_nonneg _)
  have eq:(K:ℝ)=sqrt (K:ℝ)^2:=(Real.sq_sqrt kr.le).symm
  apply (mul_le_mul_iff_right₀ sk).mp
  rw [show sqrt (K:ℝ)*(2*levelScale K/sqrt (K:ℝ)*(u*N))=2*levelScale K*(u*N) by field_simp [sk.ne']]
  have m2: (sqrt (K:ℝ))^2*(Real.pi/8)*(∑i,|r i|)≤levelScale K*N*(sqrt (K:ℝ)*u):=by rwa [Real.sq_sqrt kr.le]
  have h2: sqrt (K:ℝ)*(Real.pi/8)*(∑i,|r i|)≤levelScale K*N*u:=by apply (mul_le_mul_iff_left₀ sk).mp;nlinarith [m2]
  nlinarith [mul_le_mul_of_nonneg_right e sk.le]
theorem level_sampling_gap_eventually (K:ℕ)(kp:0<K){M:ℕ}(hM:0<M){ε:ℝ}(ep:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,State (levelTime K kp) w→levelSamplingGap K hM w≤binWidth M*(Real.pi/4)+ε:=by
  let e:=ε/4;have e0:0<e:=by dsimp [e];positivity
  have kt:Tendsto (fun T:ℝ=>(M:ℝ)*(tailErr T/(2*binWidth M))) atTop (𝓝 0):=by simpa using (tailErr_limit.div_const (2*binWidth M)).const_mul (M:ℝ)
  obtain ⟨T,tp,tb⟩:=((eventually_gt_atTop (0:ℝ)).and (kt.eventually_lt_const e0)).exists
  have hsize:Tendsto (fun N:ℕ=>T/levelWidth K N*chartCost M) atTop (𝓝 0):=by
    have l:=(((tendsto_nhdsWithin_iff.1 scaleN_limit).1.const_mul (T*sqrt (K:ℝ))).mul_const (chartCost M))
    simp only [mul_zero,zero_mul] at l
    apply l.congr;intro N;unfold levelWidth scaleN;rw [div_div_eq_mul_div,div_eq_mul_inv]
  have hcut:Tendsto (fun N=>(1-shrink N)*(2*levelScale K/sqrt (K:ℝ))) atTop (𝓝 0):=by simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub shrink_tends_one).mul_const (2*levelScale K/sqrt (K:ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ),hsize.eventually_lt_const e0,hcut.eventually_lt_const e0,level_normalized_upper_eventually K kp e0] with N np sz ct upper
  intro w S;let q:=levelSampleTag K hM w
  have cell(k:Fin M)(i:Fin N)(hi:i∈binFiber q (some k)):levelRadialX K w i∈Set.Icc (binBase k) (binBase k+binWidth M):=chart_inside hM ((mem_filter.mp hi).2)
  have V:=level_open_normalized_cell kp S np q binBase (width_pos hM) tp cell (shrink_mem N).1 (shrink_mem N).2
  change shrink N*levelBinCS K w q binBase+levelBinInteraction K q binBase (binWidth M) T≤levelTestValue K w (levelSampledAngle K hM w) at V
  have F:=level_finite_bins w np hM kp tp
  change _≤levelBinCS K w q binBase+levelBinInteraction K q binBase (binWidth M) T+_+_+_ at F
  have KK:=mul_le_mul_of_nonneg_left (level_binCS_upper kp S np q binBase) (sub_nonneg.mpr (shrink_mem N).2.le)
  unfold levelSamplingGap;have hi:=upper w S
  change T/levelWidth K N*chartCost M<e at sz
  change (M:ℝ)*(tailErr T/(2*binWidth M))<e at tb
  change (1-shrink N)*(2*levelScale K/sqrt (K:ℝ))<e at ct
  dsimp [e] at *;linarith [levelSampledLoss_nonneg K hM w,levelExteriorLoss_nonneg K w]

#print axioms level_sampling_gap_eventually
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
