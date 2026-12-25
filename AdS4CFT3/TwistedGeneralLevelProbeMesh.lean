import AdS4CFT3.TwistedGeneralLevelProbeScale
import AdS4CFT3.TwistedVacuumProbeMesh
/-! Mesoscopic probe error on the true fixed-level saddle. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Real Finset
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
theorem level_probe_mesh_eventually (C:ℕ)(cp:0<C){M:ℕ}(hM:0<M)(g:Fin M→ℝ){R η:ℝ}(rp:0<R)(ep:0<η)(eb:η≤Real.pi/2)
    (gb:∀k,g k∈Set.Icc 0 1)(compact:∀k,0<g k→|b (binBase k)|≤Real.pi/4-η){ε:ℝ}(pe:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,State (levelTime C cp) w→
    |levelPairSample C w (levelSampleTag C hM w) g R-squareSample (levelSampleTag C hM w) g (binWidth M)*probeMoment R|≤meshPenalty R η*binWidth M+ε:=by
  let K:=probeStiff R η;let δ:=binWidth M;let ζ:=K*ε/8
  have kp:0<K:=probeStiff_pos ep eb;have zp:0<ζ:=by dsimp [ζ];positivity
  have dp:0<δ:=width_pos hM
  have km:K/2*(meshPenalty R η*δ)=δ*(Real.pi/4):=by unfold meshPenalty;change K/2*(Real.pi/(2*K)*δ)=_;field_simp [kp.ne'] <;>ring
  have pens:0≤meshPenalty R η*δ:=by unfold meshPenalty;change 0≤Real.pi/(2*K)*δ;positivity
  have mp:0≤probeMoment R:=by unfold probeMoment;positivity
  have kt:Tendsto (fun T:ℝ=>(M:ℝ)*(tailErr T/(2*δ))) atTop (𝓝 0):=by simpa using (tailErr_limit.div_const (2*δ)).const_mul (M:ℝ)
  obtain ⟨T,big,tb⟩:=((eventually_ge_atTop R).and (kt.eventually_lt_const zp)).exists
  have tp:0<T:=rp.trans_le big
  have hscale:Tendsto (fun N:ℕ=>T/levelWidth C N) atTop (𝓝 0):=by
    have l:=(tendsto_nhdsWithin_iff.1 scaleN_limit).1.const_mul (T*sqrt (C:ℝ))
    simp only [mul_zero] at l
    apply l.congr;intro N;unfold levelWidth scaleN;rw [div_div_eq_mul_div,div_eq_mul_inv]
  have hn:Tendsto (fun N:ℕ=>(T/levelWidth C N)*chartCost M) atTop (𝓝 0):=by simpa using hscale.mul_const (chartCost M)
  have hn':Tendsto (fun N:ℕ=>((M:ℝ)*(T/levelWidth C N)/δ^2)*probeMoment R) atTop (𝓝 0):=by simpa using (((hscale.const_mul (M:ℝ)).div_const (δ^2)).mul_const (probeMoment R))
  filter_upwards [eventually_gt_atTop (0:ℕ),hn.eventually_lt_const zp,hn'.eventually_lt_const pe,level_normalized_upper_eventually C cp zp] with N np sm sh upper
  intro w S;let q:=levelSampleTag C hM w
  have h:=level_scale_probe_saddle cp S np hM g rp big ep eb gb compact
  have dual:=level_finite_bins w np hM cp tp
  have sq:=square_shift np q g gb dp (show 0≤T/levelWidth C N by unfold levelWidth;positivity)
  let raw:=levelPairSample C w q g R;let B:=squareSample q g (δ+T/levelWidth C N)*probeMoment R;let A:=squareSample q g δ*probeMoment R
  have H:0≤raw-B ∧ K/2*(raw-B)≤levelValue C w-(levelBinCS C w q binBase+levelBinInteraction C q binBase δ T):=h
  have dif:0≤A-B ∧ A-B≤(M:ℝ)*(T/levelWidth C N)/δ^2*probeMoment R:=by dsimp [A,B];rw [←sub_mul];exact ⟨mul_nonneg sq.1 mp,mul_le_mul_of_nonneg_right sq.2 mp⟩
  change (T/levelWidth C N)*chartCost M<ζ at sm;change (M:ℝ)*(tailErr T/(2*δ))<ζ at tb;change ((M:ℝ)*(T/levelWidth C N)/δ^2)*probeMoment R<ε at sh
  change optimalValue+_+_≤levelBinCS C w q binBase+levelBinInteraction C q binBase δ T+δ*(Real.pi/4)+(T/levelWidth C N)*chartCost M+(M:ℝ)*(tailErr T/(2*δ)) at dual
  change |raw-A|≤meshPenalty R η*δ+ε;rw [abs_le];constructor
  · linarith [H.1,dif.2]
  apply (mul_le_mul_iff_right₀ (show 0<K/2 by positivity)).mp
  have s:=mul_le_mul_of_nonneg_left (show raw-A≤raw-B by linarith [dif.1]) (show 0≤K/2 by positivity)
  have v:=upper w S;dsimp only [ζ] at sm tb v;rw [mul_add,km]
  linarith [s.trans H.2,levelSampledLoss_nonneg C hM w,levelExteriorLoss_nonneg C w,mul_pos kp pe]
def levelPairObservable {N:ℕ}(C:ℕ)(w:Point N)(f:ℝ→ℝ)(R:ℝ):ℝ:=(∑i,∑j,f (levelRadialX C w i)*probe R |rpart w i-rpart w j|)/((N:ℝ)*(C:ℝ)*levelWidth C N)
def levelProbeBound (C:ℕ)(R:ℝ):ℝ:=2*levelScale C/(sqrt (C:ℝ)*probeStiff R (Real.pi/4))
theorem level_all_pair_bound {N C:ℕ}(cp:0<C){w:Point N}(S:State (levelTime C cp) w)(hN:0<N){R:ℝ}(hp:0<R):levelPairObservable C w (fun _=>1) R≤levelProbeBound C R:=by
  let r:=rpart w;let K:=probeStiff R (Real.pi/4);let a:=fun _:Fin N=>(0:ℝ)
  have kp:0<K:=probeStiff_pos (by positivity) (by linarith [Real.pi_pos])
  have ha:angle 0:=by constructor <;>linarith [Real.pi_pos]
  have ok:allowed a:=by intro i;constructor <;> dsimp [a] <;>linarith [Real.pi_pos]
  have el(i j:Fin N):K*probe R |r i-r j|≤vpair r a i j:=by
    change _≤potential (orderedGap (rpart w) i j) (0+0);rw [level_true_gap cp S,zero_add]
    exact probe_dominated hp.le (abs_nonneg _) ha (fun t ht=>probe_floor ht (by positivity : 0<Real.pi/4) (by rw [abs_zero];linarith [Real.pi_pos]))
  have d:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>el i j))
  simp only [←mul_sum] at d
  have y:=(level_saddle_max cp S ok).trans (level_finite_saddle_upper cp hN S)
  change (C:ℝ)*(∑i,r i*(0:ℝ))+(∑i,∑j,vpair r a i j)/2≤levelScale C*N*Real.sqrt N at y
  simp only [mul_zero,sum_const_zero,zero_add] at y
  have np:0<(N:ℝ):=by exact_mod_cast hN
  have sp:0<Real.sqrt N:=Real.sqrt_pos.mpr np
  have cr:0<(C:ℝ):=by exact_mod_cast cp
  have cs:0<sqrt (C:ℝ):=sqrt_pos.mpr cr
  unfold levelPairObservable levelProbeBound levelWidth;simp only [one_mul]
  apply (div_le_div_iff₀ (by positivity) (mul_pos cs kp)).mpr
  have eq:(N:ℝ)*(C:ℝ)*(sqrt N/sqrt (C:ℝ))=(N:ℝ)*sqrt N*sqrt (C:ℝ):=by field_simp [cs.ne'];rw [Real.sq_sqrt cr.le] <;> ring
  rw [eq]
  have b:(∑i:Fin N,∑j:Fin N,probe R |r i-r j|)*K≤2*levelScale C*((N:ℝ)*Real.sqrt N):=by linarith
  have bb:=mul_le_mul_of_nonneg_right b cs.le
  convert bb using 1 <;> field_simp [cs.ne'] <;> ring

#print axioms level_probe_mesh_eventually
#print axioms level_all_pair_bound
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
