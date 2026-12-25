import AdS4CFT3.TwistedVacuumAngleSamples
import AdS4CFT3.TwistedVacuumBulkLaw
/-! # Genuine squared angular law on every fixed bulk interval
The sparse-cell threshold goes to zero after the macroscopic mesh; no
local-law assumption on the microscopic gaps enters the derivation. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def lineFit {N:ℕ}(R:ℝ)(w:Point N):ℝ:=fitError R w (fun i=>b (radialX w i))
theorem lineFit_nonneg {N:ℕ}(R:ℝ)(w:Point N):0≤lineFit R w:=by
  unfold lineFit fitError;apply div_nonneg _ (by positivity);apply sum_nonneg;intro i _;split_ifs <;>positivity
theorem bulk_angle_eventually {R ε:ℝ}(r0:0≤R)(rr:R<Λ)(ep:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,State 1 w→lineFit R w<ε:=by
  let η:=lineSlope*(Λ-R)
  let K:=localCurv η/8
  let σ:=ε/(8*poorCellCost)
  have ηp:0<η:=mul_pos lineSlope_pos (sub_pos.mpr rr)
  have ηb:η≤Real.pi/2:=by have H:=mul_le_mul_of_nonneg_left (show Λ-R≤Λ by linarith) lineSlope_pos.le;rw [edge_angle] at H;dsimp [η];linarith [Real.pi_pos]
  have kp:0<K:=div_pos (localCurv_pos ηp ηb) (by norm_num)
  have sp:0<σ:=by dsimp [σ];positivity [poorCellCost_pos]
  have eq:2*(poorCellCost*σ)=ε/4:=by unfold σ;field_simp [poorCellCost_pos.ne'] <;>ring
  let cost:=fun M:ℕ=>2*(binWidth M*(Real.pi/4))/(K*σ)+2*(lineSlope*binWidth M)^2
  have cl:Tendsto cost atTop (𝓝 0):=by
    have h1:=((meshwidth_vanishes.mul_const (Real.pi/4)).const_mul 2).div_const (K*σ)
    have h2:=((meshwidth_vanishes.const_mul lineSlope).pow 2).const_mul 2
    simpa [cost] using h1.add h2
  obtain ⟨M,mp,small,cheap⟩:=((eventually_gt_atTop (0:ℕ)).and ((meshwidth_vanishes.eventually_lt_const (half_pos (sub_pos.mpr rr))).and (cl.eventually_lt_const (show 0<ε/4 by positivity)))).exists
  have lim:=((angleMeshError_lim M).pow 2).const_mul 2
  let z:=ε*(K*σ)/16
  have zp:0<z:=by dsimp [z];positivity
  have ctol:2*(lineSlope*binWidth M)^2<2*(lineSlope*binWidth M)^2+ε/4:=by linarith
  filter_upwards [eventually_gt_atTop (0:ℕ),sampling_gap_eventually mp zp,lim.eventually_lt_const ctol] with N np sg ae
  intro w S;let p:=sampledAngle mp w
  have a:=fit_to_line mp np w rr small.le
  have h:=fit_bound S np (sampledAngle_ok mp w) rr sp ηp ηb (fun i hi=>(sampled_angle_est mp w rr small.le i hi).1)
  change fitError R w p≤poorCellCost*σ+samplingGap mp w/(K*σ) at h
  have v:=div_le_div_of_nonneg_right (sg w S) (mul_pos kp sp).le
  have va:(binWidth M*(Real.pi/4)+z)/(K*σ)=binWidth M*(Real.pi/4)/(K*σ)+ε/16:=by unfold z;field_simp [kp.ne',sp.ne'] <;>ring
  rw [va] at v
  change 2*angleMeshError N M^2<2*(lineSlope*binWidth M)^2+ε/4 at ae
  change 2*(binWidth M*(Real.pi/4))/(K*σ)+2*(lineSlope*binWidth M)^2<ε/4 at cheap
  change lineFit R w≤2*fitError R w p+2*angleMeshError N M^2 at a
  rw [show 2*(binWidth M*(Real.pi/4))/(K*σ)=2*(binWidth M*(Real.pi/4)/(K*σ)) by ring] at cheap
  linarith only [eq,h,v,ae,cheap,a,ep]
theorem bulk_angle_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)){R:ℝ}(r0:0≤R)(rr:R<Λ):
    Tendsto (fun N=>lineFit R (w N)) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds];intro ε ep;filter_upwards [bulk_angle_eventually r0 rr ep] with N h
  simpa [Real.dist_eq,abs_of_nonneg (lineFit_nonneg _ _)] using h (w N) (S N)
#print axioms bulk_angle_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

