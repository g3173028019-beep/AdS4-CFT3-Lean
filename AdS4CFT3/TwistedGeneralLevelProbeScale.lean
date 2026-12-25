import AdS4CFT3.TwistedGeneralLevelProbeControl
import AdS4CFT3.TwistedVacuumProbeScale
/-! Normalized probe form uses N√(kN), retaining the rescaled reference
density and true microscopic width T√k/√N. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
open AdS4CFT3.TwistedContinuumCertificate
def levelPairSample {N M:ℕ}(K:ℕ)(w:Point N)(q:Fin N→Option (Fin M))(g:Fin M→ℝ)(R:ℝ):ℝ:=
  probeRaw q g (rpart w) R/((N:ℝ)*(K:ℝ)*levelWidth K N)
theorem level_scale_probe_saddle {N M K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(hN:0<N)(hM:0<M)(g:Fin M→ℝ)
    {T R η:ℝ}(rp:0<R)(big:R≤T)(ep:0<η)(eb:η≤Real.pi/2)
    (gb:∀k,g k∈Set.Icc 0 1)(compact:∀k,0<g k→|b (binBase k)|≤Real.pi/4-η):
    let q:=levelSampleTag K hM w;let δ:=binWidth M
    let diff:=levelPairSample K w q g R-squareSample q g (δ+T/levelWidth K N)*probeMoment R
    0≤diff ∧ probeStiff R η/2*diff≤levelValue K w-(levelBinCS K w q binBase+levelBinInteraction K q binBase δ T):=by
  let q:=levelSampleTag K hM w;let δ:=binWidth M;let u:=levelWidth K N
  let B:=binAngle q binBase (levelRadialX K w)
  have dp:0<δ:=width_pos hM
  have np:0<(N:ℝ):=by exact_mod_cast hN
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  have up:0<u:=by dsimp [u,levelWidth];positivity
  have u2:u^2*(K:ℝ)=(N:ℝ):=by dsimp [u,levelWidth];rw [div_pow,Real.sq_sqrt np.le,Real.sq_sqrt kr.le];field_simp
  have tp:0<T:=rp.trans_le big
  have dd:0<δ+T/u:=by positivity
  have wp:0<u*δ+T:=by positivity
  have cell(k)(i:Fin N)(hi:i∈binFiber q (some k)):rpart w i∈Set.Icc (u*binBase k) (u*binBase k+u*δ):=by
    obtain ⟨lo,hi⟩:=chart_inside hM ((mem_filter.mp hi).2)
    change binBase k≤rpart w i/u at lo;change rpart w i/u≤binBase k+δ at hi
    constructor <;> linarith [(le_div_iff₀ up).mp lo,(div_le_iff₀ up).mp hi]
  have CE(k:Fin M):cellRef (binFiber q (some k)) (u*δ) T/((N:ℝ)*(K:ℝ)*u)=binMass q k^2/(δ+T/u):=by
    unfold cellRef binMass;rw [←u2];field_simp [up.ne',kr.ne',wp.ne',dd.ne'] <;>ring
  have RE:probeRef q g (u*δ) T R/((N:ℝ)*(K:ℝ)*u)=squareSample q g (δ+T/u)*probeMoment R:=by
    unfold probeRef squareSample;rw [Finset.sum_div,Finset.sum_mul];apply sum_congr rfl;intro k _
    rw [←CE];ring
  have lo:=raw_probe_ref (rpart w) q (fun k=>u*binBase k) g (mul_nonneg up.le dp.le) rp big (fun k=>(gb k).1) cell
  have lo':=div_le_div_of_nonneg_right lo (show 0≤(N:ℝ)*(K:ℝ)*u by positivity);rw [RE] at lo'
  have high:=level_closed_probe_bound kp S q (fun k=>u*binBase k) (fun k=>b (binBase k)) g B (mul_nonneg up.le dp.le) rp big ep eb gb (fun i=>binAngle_bound q binBase (levelRadialX K w) i) (fun _=>clipped_bound _) compact cell (fun k i h=>bin_angle_mem q binBase _ k h)
  let A:=∑i,rpart w i*B i
  let Z:=∑k:Fin M,cellRef (binFiber q (some k)) (u*δ) T*(2*m (2*b (binBase k))-tailErr T)
  have hz:Z/2/((N:ℝ)*(K:ℝ)*u)=levelBinInteraction K q binBase δ T:=by
    unfold Z levelBinInteraction;rw [div_div,Finset.sum_div];apply sum_congr rfl;intro k _
    change _=binMass q k^2/(δ+T/u)*(m (2*b (binBase k))-tailErr T/2)
    rw [←CE];ring
  have ha:(K:ℝ)*A/((N:ℝ)*(K:ℝ)*u)=levelBinCS K w q binBase:=by unfold A levelBinCS;rw [Finset.mul_sum,Finset.sum_div,Finset.sum_div];apply sum_congr rfl;intro i _;change _=(rpart w i/u*B i)/(N:ℝ);field_simp [kr.ne',up.ne',np.ne']
  have H:=div_le_div_of_nonneg_right high (show 0≤(N:ℝ)*(K:ℝ)*u by positivity)
  change ((K:ℝ)*A+Z/2+probeStiff R η/2*(probeRaw q g (rpart w) R-probeRef q g (u*δ) T R))/((N:ℝ)*(K:ℝ)*u)≤levelValue K w at H
  rw [add_div,add_div,ha,hz,mul_div_assoc,sub_div,RE] at H
  change squareSample q g (δ+T/u)*probeMoment R≤levelPairSample K w q g R at lo'
  constructor;exact sub_nonneg.mpr lo'
  change probeStiff R η/2*(levelPairSample K w q g R-squareSample q g (δ+T/u)*probeMoment R)≤levelValue K w-_
  change levelBinCS K w q binBase+levelBinInteraction K q binBase δ T+probeStiff R η/2*(levelPairSample K w q g R-squareSample q g (δ+T/u)*probeMoment R)≤_ at H;linarith

#print axioms level_scale_probe_saddle
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
