import AdS4CFT3.TwistedVacuumLower
import AdS4CFT3.TwistedVacuumValueLimit
import AdS4CFT3.TwistedVacuumTightness
/-! # An actual near-optimal finite angular competitor on every coarse grid
The cutoffs are admissible before taking any limit. Their Chern–Simons
loss is controlled by the exact first-moment estimate on solved roots. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Finset Filter
open scoped Topology
def shrink (N:ℕ):ℝ:=(N:ℝ)/((N:ℝ)+1)
def sampledAngle {N M:ℕ}(hM:0<M)(w:Point N)(i:Fin N):ℝ:=shrink N*binAngle (sampleTag hM w) binBase (radialX w) i
def samplingGap {N M:ℕ}(hM:0<M)(w:Point N):ℝ:=vacValue w-testValue w (sampledAngle hM w)
theorem shrink_mem (N:ℕ):0≤shrink N ∧ shrink N<1:=by
  unfold shrink;constructor;positivity;apply (div_lt_iff₀ (by positivity)).mpr;linarith
theorem shrink_tends_one:Tendsto shrink atTop (𝓝 1):=by
  have hz:Tendsto (fun N:ℕ=>1/((N:ℝ)+1)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have h:= (tendsto_const_nhds (x:=(1:ℝ))).sub hz
  rw [sub_zero] at h;apply h.congr;intro N;unfold shrink;field_simp [show (N:ℝ)+1≠0 by positivity] <;> ring
theorem binAngle_bound {N M:ℕ}(q:Fin N→Option (Fin M))(c:Fin M→ℝ)(x:Fin N→ℝ)(i:Fin N):|binAngle q c x i|≤Real.pi/4:=by unfold binAngle;split <;>exact clipped_bound _
theorem sampledAngle_ok {N M:ℕ}(hM:0<M)(w:Point N):allowed (sampledAngle hM w):=by
  intro i;apply abs_lt.mp;rw [sampledAngle,abs_mul,abs_of_nonneg (shrink_mem N).1]
  apply (mul_le_mul_of_nonneg_left (binAngle_bound ..) (shrink_mem N).1).trans_lt
  nlinarith [mul_pos (sub_pos.mpr (shrink_mem N).2) Real.pi_pos]
theorem binCS_upper {N M:ℕ}{w:Point N}(S:State 1 w)(hN:0<N)(q:Fin N→Option (Fin M))(c:Fin M→ℝ):binCS w q c≤2*saddleScale:=by
  let r:=rpart w;let B:=binAngle q c (radialX w);let u:=Real.sqrt (N:ℝ)
  have np:0<(N:ℝ):=by exact_mod_cast hN
  have up:0<u:=by dsimp [u];positivity
  have h(i:Fin N):r i*B i≤(Real.pi/4)*|r i|:=by
    apply (le_abs_self _).trans;rw [abs_mul,mul_comm _ (|r i|)];apply mul_le_mul_of_nonneg_left (binAngle_bound ..) (abs_nonneg _)
  have e:=sum_le_sum (s:=univ) (fun i _=>h i);rw [←mul_sum] at e
  have a:(∑i,radialX w i*B i)=(∑i,r i*B i)/u:=by rw [Finset.sum_div];apply sum_congr rfl;intro i _;change r i/u*B i=r i*B i/u;ring
  change (∑i,radialX w i*B i)/(N:ℝ)≤_;rw [a,div_div,div_le_iff₀ (mul_pos up np)]
  have m:=vacuum_first_moment hN S;change (Real.pi/8)*(∑i,|r i|)≤saddleScale*N*u at m;linarith
theorem sampling_gap_eventually {M:ℕ}(hM:0<M){ε:ℝ}(ep:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,State 1 w→samplingGap hM w≤binWidth M*(Real.pi/4)+ε:=by
  let e:=ε/4;have e0:0<e:=by dsimp [e];positivity
  have kt:Tendsto (fun T:ℝ=>(M:ℝ)*(tailErr T/(2*binWidth M))) atTop (𝓝 0):=by simpa using (tailErr_limit.div_const (2*binWidth M)).const_mul (M:ℝ)
  obtain ⟨T,tp,tb⟩:=((eventually_gt_atTop (0:ℝ)).and (kt.eventually_lt_const e0)).exists
  have hsize:Tendsto (fun N:ℕ=>T/Real.sqrt N*chartCost M) atTop (𝓝 0):=by simpa [scaleN,div_eq_mul_inv] using (((tendsto_nhdsWithin_iff.1 scaleN_limit).1.const_mul T).mul_const (chartCost M))
  have hcut:Tendsto (fun N=>(1-shrink N)*(2*saddleScale)) atTop (𝓝 0):=by simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub shrink_tends_one).mul_const (2*saddleScale)
  filter_upwards [eventually_gt_atTop (0:ℕ),hsize.eventually_lt_const e0,hcut.eventually_lt_const e0,sharp_upper_eventually e0] with N np sz ct upper
  intro w S;let q:=sampleTag hM w
  have cell(k:Fin M)(i:Fin N)(hi:i∈binFiber q (some k)):radialX w i∈Set.Icc (binBase k) (binBase k+binWidth M):=chart_inside hM ((mem_filter.mp hi).2)
  have V:=open_normalized_cell S np q binBase (width_pos hM) tp cell (shrink_mem N).1 (shrink_mem N).2
  change shrink N*binCS w q binBase+binInteraction q binBase (binWidth M) T≤testValue w (sampledAngle hM w) at V
  have F:=sharp_finite_bins w np hM tp
  change _≤binCS w q binBase+binInteraction q binBase (binWidth M) T+_+_+_ at F
  have K:=mul_le_mul_of_nonneg_left (binCS_upper S np q binBase) (sub_nonneg.mpr (shrink_mem N).2.le)
  unfold samplingGap;have hi:=upper w S
  change T/Real.sqrt N*chartCost M<e at sz
  change (M:ℝ)*(tailErr T/(2*binWidth M))<e at tb
  change (1-shrink N)*(2*saddleScale)<e at ct
  dsimp [e] at *;linarith [sampledLoss_nonneg hM w,exteriorLoss_nonneg w]
#print axioms sampling_gap_eventually
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

