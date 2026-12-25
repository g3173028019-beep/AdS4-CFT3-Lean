import AdS4CFT3.TwistedVacuumProbeScale
import AdS4CFT3.TwistedVacuumBulkLaw
/-! # Pair surplus vanishes with the macroscopic mesh
Positivity of the microscopic Gram surplus and sharpness of the exact
saddle bound control both sides at fixed mesh, before letting it shrink. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Real Finset
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
def meshPenalty (R η:ℝ):ℝ:=Real.pi/(2*probeStiff R η)
theorem probe_mesh_eventually {M:ℕ}(hM:0<M)(g:Fin M→ℝ){R η:ℝ}(rp:0<R)(ep:0<η)(eb:η≤Real.pi/2)
    (gb:∀k,g k∈Set.Icc 0 1)(compact:∀k,0<g k→|b (binBase k)|≤Real.pi/4-η){ε:ℝ}(pe:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,State 1 w→
    |pairSample w (sampleTag hM w) g R-squareSample (sampleTag hM w) g (binWidth M)*probeMoment R|≤meshPenalty R η*binWidth M+ε:=by
  let K:=probeStiff R η;let δ:=binWidth M;let ζ:=K*ε/8
  have kp:0<K:=probeStiff_pos ep eb;have zp:0<ζ:=by dsimp [ζ];positivity
  have dp:0<δ:=width_pos hM
  have km:K/2*(meshPenalty R η*δ)=δ*(Real.pi/4):=by unfold meshPenalty;change K/2*(Real.pi/(2*K)*δ)=_;field_simp [kp.ne'] <;>ring
  have pens:0≤meshPenalty R η*δ:=by unfold meshPenalty;change 0≤Real.pi/(2*K)*δ;positivity
  have mp:0≤probeMoment R:=by unfold probeMoment;positivity
  have kt:Tendsto (fun T:ℝ=>(M:ℝ)*(tailErr T/(2*δ))) atTop (𝓝 0):=by simpa using (tailErr_limit.div_const (2*δ)).const_mul (M:ℝ)
  obtain ⟨T,big,tb⟩:=((eventually_ge_atTop R).and (kt.eventually_lt_const zp)).exists
  have tp:0<T:=rp.trans_le big
  have hscale:Tendsto (fun N:ℕ=>T/Real.sqrt N) atTop (𝓝 0):=by simpa [scaleN,div_eq_mul_inv] using (tendsto_nhdsWithin_iff.1 scaleN_limit).1.const_mul T
  have hn:Tendsto (fun N:ℕ=>(T/Real.sqrt N)*chartCost M) atTop (𝓝 0):=by simpa using hscale.mul_const (chartCost M)
  have hn':Tendsto (fun N:ℕ=>((M:ℝ)*(T/Real.sqrt N)/δ^2)*probeMoment R) atTop (𝓝 0):=by simpa using (((hscale.const_mul (M:ℝ)).div_const (δ^2)).mul_const (probeMoment R))
  filter_upwards [eventually_gt_atTop (0:ℕ),hn.eventually_lt_const zp,hn'.eventually_lt_const pe,sharp_upper_eventually zp] with N np sm sh upper
  intro w S;let q:=sampleTag hM w
  have h:=scale_probe_saddle S np hM g rp big ep eb gb compact
  have dual:=sharp_finite_bins w np hM tp
  have sq:=square_shift np q g gb dp (show 0≤T/Real.sqrt N by positivity)
  let raw:=pairSample w q g R;let B:=squareSample q g (δ+T/Real.sqrt N)*probeMoment R;let A:=squareSample q g δ*probeMoment R
  have H:0≤raw-B ∧ K/2*(raw-B)≤vacValue w-(binCS w q binBase+binInteraction q binBase δ T):=h
  have dif:0≤A-B ∧ A-B≤(M:ℝ)*(T/Real.sqrt N)/δ^2*probeMoment R:=by dsimp [A,B];rw [←sub_mul];exact ⟨mul_nonneg sq.1 mp,mul_le_mul_of_nonneg_right sq.2 mp⟩
  change (T/Real.sqrt N)*chartCost M<ζ at sm;change (M:ℝ)*(tailErr T/(2*δ))<ζ at tb;change ((M:ℝ)*(T/Real.sqrt N)/δ^2)*probeMoment R<ε at sh
  change optimalValue+_+_≤binCS w q binBase+binInteraction q binBase δ T+δ*(Real.pi/4)+(T/Real.sqrt N)*chartCost M+(M:ℝ)*(tailErr T/(2*δ)) at dual
  change |raw-A|≤meshPenalty R η*δ+ε;rw [abs_le];constructor
  · linarith [H.1,dif.2]
  apply (mul_le_mul_iff_right₀ (show 0<K/2 by positivity)).mp
  have s:=mul_le_mul_of_nonneg_left (show raw-A≤raw-B by linarith [dif.1]) (show 0≤K/2 by positivity)
  have v:=upper w S;dsimp only [ζ] at sm tb v;rw [mul_add,km]
  linarith [s.trans H.2,sampledLoss_nonneg hM w,exteriorLoss_nonneg w,mul_pos kp pe]
def pairObservable {N:ℕ}(w:Point N)(f:ℝ→ℝ)(R:ℝ):ℝ:=(∑i,∑j,f (radialX w i)*probe R |rpart w i-rpart w j|)/((N:ℝ)*Real.sqrt N)
def probeBound (R:ℝ):ℝ:=2*saddleScale/probeStiff R (Real.pi/4)
theorem probeBound_pos (R:ℝ):0<probeBound R:=div_pos (by positivity [saddleScale_pos]) (probeStiff_pos (by positivity) (by linarith [Real.pi_pos]))
theorem all_pair_bound {N:ℕ}{w:Point N}(S:State 1 w)(hN:0<N){R:ℝ}(hp:0<R):pairObservable w (fun _=>1) R≤probeBound R:=by
  let r:=rpart w;let K:=probeStiff R (Real.pi/4);let a:=fun _:Fin N=>(0:ℝ)
  have kp:0<K:=probeStiff_pos (by positivity) (by linarith [Real.pi_pos])
  have ha:angle 0:=by constructor <;>linarith [Real.pi_pos]
  have ok:allowed a:=by intro i;constructor <;> dsimp [a] <;>linarith [Real.pi_pos]
  have el(i j:Fin N):K*probe R |r i-r j|≤vpair r a i j:=by
    change _≤potential (orderedGap (rpart w) i j) (0+0);rw [true_gap S,zero_add]
    exact probe_dominated hp.le (abs_nonneg _) ha (fun t ht=>probe_floor ht (by positivity : 0<Real.pi/4) (by rw [abs_zero];linarith [Real.pi_pos]))
  have d:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>el i j))
  simp only [←mul_sum] at d
  have y:=(saddle_max S ok).trans (finite_saddle_upper hN S)
  change (∑i,r i*(0:ℝ))+(∑i,∑j,vpair r a i j)/2≤saddleScale*N*Real.sqrt N at y
  simp only [mul_zero,sum_const_zero,zero_add] at y
  have np:0<(N:ℝ):=by exact_mod_cast hN
  have sp:0<Real.sqrt N:=Real.sqrt_pos.mpr np
  unfold pairObservable probeBound;simp only [one_mul]
  apply (div_le_div_iff₀ (mul_pos np sp) kp).mpr
  change (∑i,∑j,probe R |r i-r j|)*K≤2*saddleScale*((N:ℝ)*Real.sqrt N);linarith
#print axioms probe_mesh_eventually
#print axioms all_pair_bound
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

