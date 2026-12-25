import AdS4CFT3.TwistedVacuumProbeControl
/-! # Normalized microscopic excess at the exact all-rank chamber saddle
The finite-rank reference is the square of each *empirical* bin mass,
not an assumed continuum density. The cutoff contributes T/√N. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
open AdS4CFT3.TwistedContinuumCertificate
def pairSample {N M:ℕ}(w:Point N)(q:Fin N→Option (Fin M))(g:Fin M→ℝ)(R:ℝ):ℝ:=probeRaw q g (rpart w) R/((N:ℝ)*Real.sqrt N)
def squareSample {N M:ℕ}(q:Fin N→Option (Fin M))(g:Fin M→ℝ)(D:ℝ):ℝ:=∑k:Fin M,g k*(binMass q k^2/D)
theorem scale_probe_saddle {N M:ℕ}{w:Point N}(S:State 1 w)(hN:0<N)(hM:0<M)(g:Fin M→ℝ)
    {T R η:ℝ}(rp:0<R)(big:R≤T)(ep:0<η)(eb:η≤Real.pi/2)
    (gb:∀k,g k∈Set.Icc 0 1)(compact:∀k,0<g k→|b (binBase k)|≤Real.pi/4-η):
    let q:=sampleTag hM w;let δ:=binWidth M
    let diff:=pairSample w q g R-squareSample q g (δ+T/Real.sqrt N)*probeMoment R
    0≤diff ∧ probeStiff R η/2*diff≤vacValue w-(binCS w q binBase+binInteraction q binBase δ T):=by
  let q:=sampleTag hM w;let δ:=binWidth M;let u:=Real.sqrt (N:ℝ)
  let B:=binAngle q binBase (radialX w)
  have dp:0<δ:=width_pos hM
  have np:0<(N:ℝ):=by exact_mod_cast hN
  have up:0<u:=Real.sqrt_pos.mpr np
  have u2:u^2=(N:ℝ):=Real.sq_sqrt np.le
  have tp:0<T:=rp.trans_le big
  have dd:0<δ+T/u:=by positivity
  have wp:0<u*δ+T:=by positivity
  have cell(k)(i:Fin N)(hi:i∈binFiber q (some k)):rpart w i∈Set.Icc (u*binBase k) (u*binBase k+u*δ):=by
    obtain ⟨lo,hi⟩:=chart_inside hM ((mem_filter.mp hi).2)
    change binBase k≤rpart w i/u at lo;change rpart w i/u≤binBase k+δ at hi
    constructor <;> linarith [(le_div_iff₀ up).mp lo,(div_le_iff₀ up).mp hi]
  have CE(k:Fin M):cellRef (binFiber q (some k)) (u*δ) T/((N:ℝ)*u)=binMass q k^2/(δ+T/u):=by
    unfold cellRef binMass;rw [←u2];field_simp [up.ne',wp.ne',dd.ne'] <;>ring
  have RE:probeRef q g (u*δ) T R/((N:ℝ)*u)=squareSample q g (δ+T/u)*probeMoment R:=by
    unfold probeRef squareSample;rw [Finset.sum_div,Finset.sum_mul];apply sum_congr rfl;intro k _
    rw [←CE];ring
  have lo:=raw_probe_ref (rpart w) q (fun k=>u*binBase k) g (mul_nonneg up.le dp.le) rp big (fun k=>(gb k).1) cell
  have lo':=div_le_div_of_nonneg_right lo (mul_nonneg np.le up.le);rw [RE] at lo'
  have high:=closed_probe_bound S q (fun k=>u*binBase k) (fun k=>b (binBase k)) g B (mul_nonneg up.le dp.le) rp big ep eb gb (fun i=>binAngle_bound q binBase (radialX w) i) (fun _=>clipped_bound _) compact cell (fun k i h=>bin_angle_mem q binBase _ k h)
  let A:=∑i,rpart w i*B i
  let Z:=∑k:Fin M,cellRef (binFiber q (some k)) (u*δ) T*(2*m (2*b (binBase k))-tailErr T)
  have hz:Z/2/((N:ℝ)*u)=binInteraction q binBase δ T:=by
    unfold Z binInteraction;rw [div_div,Finset.sum_div];apply sum_congr rfl;intro k _
    change _=binMass q k^2/(δ+T/u)*(m (2*b (binBase k))-tailErr T/2)
    rw [←CE];ring
  have ha:A/((N:ℝ)*u)=binCS w q binBase:=by unfold A binCS;rw [Finset.sum_div,Finset.sum_div];apply sum_congr rfl;intro i _;change _=(rpart w i/u*B i)/(N:ℝ);ring
  have H:=div_le_div_of_nonneg_right high (mul_nonneg np.le up.le)
  change (A+Z/2+probeStiff R η/2*(probeRaw q g (rpart w) R-probeRef q g (u*δ) T R))/((N:ℝ)*u)≤vacValue w at H
  rw [add_div,add_div,ha,hz,mul_div_assoc,sub_div,RE] at H
  change squareSample q g (δ+T/u)*probeMoment R≤pairSample w q g R at lo'
  constructor;exact sub_nonneg.mpr lo'
  change probeStiff R η/2*(pairSample w q g R-squareSample q g (δ+T/u)*probeMoment R)≤vacValue w-_
  change binCS w q binBase+binInteraction q binBase δ T+probeStiff R η/2*(pairSample w q g R-squareSample q g (δ+T/u)*probeMoment R)≤_ at H;linarith
theorem square_shift {N M:ℕ}(np:0<N)(q:Fin N→Option (Fin M))(g:Fin M→ℝ)(gb:∀k,g k∈Set.Icc 0 1){δ t:ℝ}(dp:0<δ)(tp:0≤t):
    0≤squareSample q g δ-squareSample q g (δ+t) ∧ squareSample q g δ-squareSample q g (δ+t)≤(M:ℝ)*t/δ^2:=by
  have dd:0<δ+t:=by linarith
  let Δ:=fun k:Fin M=>g k*(binMass q k^2/δ)-g k*(binMass q k^2/(δ+t))
  have ident(k:Fin M):Δ k=(g k*binMass q k^2*t)/(δ*(δ+t)):=by unfold Δ;field_simp [dp.ne',dd.ne'] <;>ring
  have bd(k:Fin M):Δ k∈Set.Icc 0 (t/δ^2):=by
    rw [ident];constructor
    · exact div_nonneg (mul_nonneg (mul_nonneg (gb k).1 (sq_nonneg _)) tp) (mul_pos dp dd).le
    have v:=bin_mass_unit np q k
    have v2:binMass q k^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr v.2) (show 0≤1+binMass q k by linarith [v.1])]
    have lo:=mul_le_mul_of_nonneg_left v2 (gb k).1
    have b:g k*binMass q k^2≤1:=by linarith [(gb k).2]
    apply (div_le_div_iff₀ (mul_pos dp dd) (sq_pos_of_pos dp)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b tp) (sq_nonneg δ),mul_nonneg (sq_nonneg t) dp.le]
  unfold squareSample;rw [←sum_sub_distrib]
  change 0≤∑k,Δ k ∧ (∑k,Δ k)≤_
  refine ⟨sum_nonneg (fun k _=>(bd k).1),?_⟩
  have H:=sum_le_sum (s:=univ) (fun (k:Fin M) _=>(bd k).2)
  simpa [nsmul_eq_mul,mul_div_assoc] using H
#print axioms scale_probe_saddle
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

