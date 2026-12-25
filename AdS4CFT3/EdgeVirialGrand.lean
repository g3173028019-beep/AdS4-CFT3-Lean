import AdS4CFT3.EdgeVirialRankLimit
import AdS4CFT3.StripEdgeGrand
import Mathlib.Analysis.Calculus.DSlope
/-! # Resummed first non-Poisson contribution at the strip edge
The rank-varying overlaps have been bounded before taking the limit.
This is for the original localized partition function with fugacity z/T. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Virial
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
lemma loss_series {k:ℕ} (hk:0<k) (a:ℝ) {u:ℝ} (hu:0≤u):
    Tendsto (fun T:ℝ=>∑'n:ℕ,coeffLoss k a u T n) atTop (𝓝 ((u^2/2*(k*length a))*exp u)):=by
  have h:Tendsto (fun T:ℝ=>∑'n:ℕ,coeffLoss k a u T n) atTop
      (𝓝 (∑'n:ℕ,(u^2/2*(k*length a))*Grand.power u n)):=by
    apply tendsto_tsum_of_dominated_convergence (bound:=fun n=>((k*length a+1)*u^2/2)*Grand.power (2*u) n)
    · exact (Real.summable_pow_div_factorial _).mul_left _
    · exact coeff_limit hk a u
    · exact uniform_coeff hk a hu
  simpa only [tsum_mul_left,Grand.series] using h
lemma deficit_series {k:ℕ}(hk:0<k)(m:ℝ){z T:ℝ}(hz:0≤z)(hT:1≤T):
    (∑'n:ℕ,coeffLoss k (LDP.a m) (Grand.intensity k m z) T n)=T*(exp ((Grand.intensity k m z)*U T)-Grand.Xi k m z T):=by
  let u:=Grand.intensity k m z
  let a:=LDP.a m
  let A(n:ℕ):=Grand.power u n*U T^n
  let B(n:ℕ):=Grand.power u n*J k n a T
  let F(n:ℕ):=T*(A n-B n)
  have hAeq(n:ℕ):A n=Grand.power (u*U T) n:=by unfold A Grand.power;rw [mul_pow];ring
  have hA:Summable A:= (Real.summable_pow_div_factorial (u*U T)).congr (fun n=>(hAeq n).symm)
  have hBterm(n:ℕ):B n=Grand.term k n m z T (fun _=>1):=by rw [Grand.chart_term hk n m z hT];simp only [one_mul];rfl
  have hB:Summable B:=(Grand.sum_exists hk m hz hT (fun _ _=>1) (C:=1) (by simp)).congr (fun n=>(hBterm n).symm)
  have hsumA:(∑'n:ℕ,A n)=exp (u*U T):=by simp_rw [hAeq];apply Grand.series
  have hsumB:(∑'n:ℕ,B n)=Grand.Xi k m z T:=by unfold Grand.Xi;simp_rw [hBterm,Grand.one_term hk _ m z hT]
  have hF:Summable F:=(hA.sub hB).mul_left T
  have he(n:ℕ):F n=Grand.power u n*(T*defect k n a T):=by dsimp [F,A,B,defect];ring
  have h0:F 0=0:=by rw [he,zero_defect];ring
  have h1:F 1=0:=by rw [he,one_defect];ring
  have hshift:=hF.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h0,h1,zero_add,add_zero] at hshift
  change (∑'n:ℕ,coeffLoss k a u T n)=T*(exp (u*U T)-Grand.Xi k m z T)
  calc
    _ = ∑'n:ℕ,F (n+2) := tsum_congr (fun n=>(he (n+2)).symm)
    _ = ∑'n:ℕ,F n := hshift
    _ = _ := by unfold F;rw [tsum_mul_left,hA.tsum_sub hB,hsumA,hsumB]
lemma scaled_function (f:ℝ→ℝ) {s:ℝ→ℝ} {a c:ℝ}(hf:DifferentiableAt ℝ f a)
    (hs:Tendsto s atTop (𝓝 a)) (hc:Tendsto (fun T:ℝ=>T*(s T-a)) atTop (𝓝 c)):
    Tendsto (fun T:ℝ=>T*(f (s T)-f a)) atTop (𝓝 (c*deriv f a)):=by
  have hd:ContinuousAt (dslope f a) a:=continuousAt_dslope_same.mpr hf
  have H:=hc.mul (hd.tendsto.comp hs)
  rw [dslope_same] at H
  apply H.congr;intro T
  have he:=sub_smul_dslope f a (s T)
  change T*(s T-a)*dslope f a (s T)=_
  simp only [smul_eq_mul] at he;rw [mul_assoc,he]
lemma ideal_no_linear (u:ℝ):Tendsto (fun T:ℝ=>T*(exp (u*U T)-exp u)) atTop (𝓝 0):=by
  have hs:Tendsto (fun T:ℝ=>u*U T) atTop (𝓝 u):=by simpa only [mul_one] using U_limit.const_mul u
  have hc:Tendsto (fun T:ℝ=>T*(u*U T-u)) atTop (𝓝 0):=by
    have he:=one_no_linear.const_mul u
    rw [mul_zero] at he;apply he.congr;intro T;ring
  simpa only [zero_mul] using scaled_function exp differentiableAt_exp hs hc
theorem partition_correction {k:ℕ} (hk:0<k)(m:ℝ){z:ℝ}(hz:0≤z):
    let u:=Grand.intensity k m z
    Tendsto (fun T:ℝ=>T*(Grand.Xi k m z T-exp u)) atTop (𝓝 (-(u^2/2*(k*length (LDP.a m)))*exp u)):=by
  let u:=Grand.intensity k m z
  have H:=loss_series hk (LDP.a m) (Grand.pos_rate hk m hz)
  have G:Tendsto (fun T:ℝ=>T*(exp (u*U T)-Grand.Xi k m z T)) atTop (𝓝 ((u^2/2*(k*length (LDP.a m)))*exp u)):=by
    apply H.congr';filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT;exact deficit_series hk m hz hT
  have E:=(ideal_no_linear u).sub G
  simp only [zero_sub,neg_mul] at E ⊢
  apply E.congr;intro T;ring
/-- The leading nonideal term in the physical grand pressure (not a fixed-rank estimate). -/
theorem pressure_correction {k:ℕ} (hk:0<k)(m:ℝ){z:ℝ}(hz:0≤z):
    let u:=Grand.intensity k m z
    Tendsto (fun T:ℝ=>T*(log (Grand.Xi k m z T)-u)) atTop (𝓝 (-(u^2/2)*(k*length (LDP.a m)))):=by
  let u:=Grand.intensity k m z
  have H:=scaled_function log (differentiableAt_log (exp_pos u).ne') (Grand.grand_partition hk m hz) (partition_correction hk m hz)
  rw [log_exp,Real.deriv_log] at H
  change Tendsto (fun T:ℝ=>T*(log (Grand.Xi k m z T)-u)) atTop (𝓝 (-(u^2/2*(k*length (LDP.a m)))*exp u*(exp u)⁻¹)) at H
  rw [mul_assoc,mul_inv_cancel₀ (exp_pos u).ne',mul_one] at H
  simpa only [neg_mul] using H
end AdS4CFT3.MassGas.Edge.Virial
