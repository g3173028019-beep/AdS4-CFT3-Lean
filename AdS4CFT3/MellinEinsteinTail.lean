import AdS4CFT3.MellinEinsteinEndpoint
import AdS4CFT3.MellinEinsteinBasel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
/-! # High-spin sign reversal between the two physical one-loop sectors
At k=2 the unsubtracted R|R tower has positive ℓ⁻² asymptotics, whereas
R|R⁴ has a negative coefficient. The low spins move across zero, so this
is not a sign extrapolation of the first measured anomalous dimension. -/
namespace AdS4CFT3.MellinEinsteinTail
open Real Filter Set Finset MellinEinsteinBasel MellinEinsteinNormalization
open scoped Topology
noncomputable section
theorem alt_harm (n:ℕ):alt n=harmonic (2*n)-harmonic n:=by
  induction n with
  | zero=>simp [alt]
  | succ n ih=>
    unfold alt at *;rw [sum_range_succ,ih,show 2*(n+1)=(2*n+1)+1 by omega,harmonic_succ (2*n+1),harmonic_succ (2*n),harmonic_succ n]
    push_cast;field_simp <;>ring
theorem alt_lim:Tendsto (fun n=>(alt n:ℝ)) atTop (𝓝 (log 2)):=by
  have inc (n:ℕ):n≤2*n:=by omega
  have nt:Tendsto (fun n:ℕ=>2*n) atTop atTop:=tendsto_atTop_mono inc tendsto_id
  have h:=((tendsto_harmonic_sub_log.comp nt).sub tendsto_harmonic_sub_log).add_const (log 2)
  simp only [Function.comp_def,sub_self,zero_add] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  rw [alt_harm];push_cast;rw [log_mul (by norm_num) hp];ring
theorem logSlope_eq (n:ℕ):MellinEinsteinGFFT.logSlope n=1/(2*(n:ℚ)+1)+alt (n+4):=by
  unfold MellinEinsteinGFFT.logSlope alt;congr 1
  rw [div_eq_mul_inv,sum_mul];apply sum_congr rfl;intro i _;field_simp <;>ring
theorem bracket:Tendsto (fun j:ℕ=>(MellinEinsteinGFFT.logSlope (j+6):ℝ)+(alt (j+6):ℝ)-7/12)
    atTop (𝓝 (2*log 2-7/12)):=by
  have bj:Tendsto (fun j:ℕ=>1/(2*x j+1)) atTop (𝓝 0):=by
    have e (j:ℕ):1/(2*x j+1)=v j/(2+v j):=by unfold v;field_simp [(xp j).ne'] <;>ring
    simp_rw [e]
    have u:Tendsto (fun j:ℕ=>v j/(2+v j)) atTop (𝓝 (0/(2+0))) := by
      apply Filter.Tendsto.congr' (f₁:=fun j:ℕ=>(v/(fun i:ℕ=>2+v i)) j) (Eventually.of_forall (fun _=>rfl))
      exact v0.div (v0.const_add 2) (by norm_num)
    simpa using u
  have a:=alt_lim.comp (tendsto_add_atTop_nat 10);have b:=alt_lim.comp (tendsto_add_atTop_nat 6)
  simp_rw [logSlope_eq];push_cast
  convert! ((bj.add a).add b).sub_const (7/12) using 1
  congr 1;ring
theorem tree:Tendsto (fun j:ℕ=>x j*(MellinEinsteinTree.g (j+6):ℝ)) atTop (𝓝 (-2048)):=by
  let R (t:ℝ):= -256*(2+3*t)*(2+5*t)*(2+7*t)/((1+t)*(1+2*t)*(1+3*t)*(1+4*t))
  have eq (j:ℕ):x j*(MellinEinsteinTree.g (j+6):ℝ)=R (v j):=by
    unfold R v MellinEinsteinTree.g MellinTwistFourOPE.long₂;push_cast;change x j*(_/_) = _;unfold x;field_simp <;>ring
  have c:ContinuousAt R 0:=by unfold R;fun_prop (disch:=norm_num)
  simp_rw [eq];have h:=c.tendsto.comp v0;convert! h using 1;norm_num [R]
def coef:ℝ:=(8388608*log 2-2883584/3)/π^4
theorem coef_pos:0<coef:=by unfold coef;apply div_pos _ (by positivity);linarith [log_two_gt_d9]
theorem decompose (j:ℕ):let k:=j+6;
    (x j)^2*MellinEinsteinAnomalous.shift k=
    ((64/27)*(MellinLoopRegge.mag k:ℝ)*(MellinLoopTail.weight j*((MellinEinsteinProjection.aa (j+8):ℝ)+(MellinEinsteinProjection.bb (j+8):ℝ)*π^2))+
    (x j*(MellinEinsteinTree.g k:ℝ))*(x j*treeD k)+(x j*(MellinEinsteinTree.g k:ℝ))^2*
      ((MellinEinsteinGFFT.logSlope k:ℝ)+(alt k:ℝ)-7/12))/π^4:=by
  dsimp only;rw [MellinEinsteinAnomalous.all_spins _ (by omega)];unfold MellinEinsteinAnomalous.A MellinEinsteinAnomalous.B MellinEinsteinProjection.factor treeD
  rw [(MellinEinsteinTree.measured _).deriv,MellinLoopRegge.simple];push_cast
  unfold MellinLoopTail.weight x;field_simp [pi_ne_zero] <;>ring
theorem physical:Tendsto (fun j:ℕ=>((j:ℝ)+6)^2*MellinEinsteinAnomalous.shift (j+6)) atTop (𝓝 coef):=by
  have lim:=((((MellinLoopTail.magnitude.const_mul (64/27:ℝ)).mul MellinEinsteinEndpoint.value).add (tree.mul tree_slope)).add ((tree.pow 2).mul bracket)).div_const (π^4)
  convert! lim using 1
  · funext j;exact decompose j
  · unfold coef;ring
theorem eventually_positive:∀ᶠ j:ℕ in atTop,0<MellinEinsteinAnomalous.shift (j+6):=by
  filter_upwards [physical.eventually (lt_mem_nhds coef_pos)] with j hj
  change 0<((j:ℝ)+6)^2*MellinEinsteinAnomalous.shift (j+6) at hj
  exact pos_of_mul_pos_right hj (by positivity)
theorem opposite:∀ᶠ j:ℕ in atTop,MellinLongLoop.shift (j+6)<0 ∧ 0<MellinEinsteinAnomalous.shift (j+6):=by
  filter_upwards [eventually_positive] with j h;exact ⟨MellinLoopAsymptotic.negative _ (by omega),h⟩
/-- The first two physical spins are negative; the next is positive. -/
theorem low_signs:MellinEinsteinAnomalous.shift 2<0 ∧ MellinEinsteinAnomalous.shift 4<0 ∧ 0<MellinEinsteinAnomalous.shift 6:=by
  obtain ⟨a,b,c,d,e,f,_⟩:=MellinEinsteinAnomalous.examples
  rw [MellinEinsteinAnomalous.all_spins 2 (by decide),MellinEinsteinAnomalous.all_spins 4 (by decide),MellinEinsteinAnomalous.all_spins 6 (by decide),a,b,c,d,e,f]
  push_cast
  have up:=sq_lt_sq' (by linarith [pi_pos]:-(3.1416:ℝ)<π) pi_lt_d4
  have down:=sq_lt_sq' (by linarith [pi_pos]:-π<(3.1415:ℝ)) pi_gt_d4
  constructor
  · field_simp [pi_pos];nlinarith
  constructor
  · field_simp [pi_pos];nlinarith
  · field_simp [pi_pos];nlinarith
#print axioms physical
#print axioms opposite
#print axioms low_signs
end
end AdS4CFT3.MellinEinsteinTail
