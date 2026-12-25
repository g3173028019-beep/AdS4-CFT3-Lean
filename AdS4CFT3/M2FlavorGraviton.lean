import AdS4CFT3.M2FlavorInsertion
import AdS4CFT3.CenteredStressLimit
/-! # Literal flavor insertion, finite-rank susceptibility, and the graviton
The sign is that of the ordered twisted operator, not a real-probability variance:
even at N=1 the connected square is minus one at zero mass. -/
namespace AdS4CFT3.M2FlavorGraviton
noncomputable section
open Finset Real MeasureTheory Filter MvPolynomial M2GasLoopAlgebra M2GasLoopIBP M2GasLoopIntegral M2FramingWick M2ColorTestAlgebra M2MassiveWick M2FlavorInsertion
open scoped BigOperators Topology
variable {n:ℕ}
def expectation (B:E n):ℝ:=∫x:Cfg n,ev 0 (M2AllRankMomentMap.half x) (val B) ∂MassGas.ensemble 1 n
lemma raw0 (B:E n):raw 0 0 B=(((∫x:Cfg n,QuantumGas.minor 1 x*ev 0 (M2AllRankMomentMap.half x) (val B))/(n.factorial:ℝ):ℝ):ℂ):=by
  have h(x:Cfg n):integrand 0 0 (val B) x=((QuantumGas.minor 1 x*ev 0 (M2AllRankMomentMap.half x) (val B):ℝ):ℂ):=by
    simp [integrand,MassGas.Double.parts (by decide:0<1),MassGas.RealMass.masked,MassGas.RealMass.delta,MassGas.RealMass.corr,QuantumGas.pairSum]
  unfold raw;simp_rw [h,integral_complex_ofReal];push_cast;rfl
lemma zeroZ (n:ℕ):MassGas.Mixed.fredholm 1 n 0 0=((MassGas.mass 1 n/(n.factorial:ℝ):ℝ):ℂ):=by
  rw [←raw_unit 0 0 n,raw0];simp [val_one,MassGas.mass]
theorem literal (B:E n):raw 0 0 B/MassGas.Mixed.fredholm 1 n 0 0=(expectation B:ℂ):=by
  rw [raw0,zeroZ,←Complex.ofReal_div];congr 1
  unfold expectation;rw [MassGas.ensemble_integral (by decide:0<1)];simp only [smul_eq_mul]
  simp_rw [show ∀a b:ℝ,a/MassGas.mass 1 n*b=(a*b)/MassGas.mass 1 n by intros;ring,integral_div]
  have h:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [h,(MassGas.mass_pos (by decide:0<1) n).ne']
lemma val_M (n:ℕ):val (M n)=sumP n:=by
  have h:=heat (1:E n);simpa [val_one] using h
lemma mean_point (z:Cfg n):ev 0 z (val (M n))=0:=by rw [val_M];simpa [sumP,ev,edgeP,shiftedArg,tij,grid] using anti_sum (Tswap z)
lemma heat_sum (n:ℕ):flowU n (sumP n)=∑i:Fin n,∑j:Fin n,(1-edgeP i j^2):=by simp [sumP,edgeP,flow_X]
lemma cell (x:Cfg n)(i j:Fin n):1-(ev 0 (M2AllRankMomentMap.half x) (edgeP i j))^2=
    MassGas.Mirror.h (MassGas.Mirror.scaled 1 x i-MassGas.Mirror.scaled 1 x j):=by
  simp only [ev,edgeP,aeval_X,shiftedArg,add_zero,M2AllRankMomentMap.half_apply,M2OrderedWickProgram.sech_sq,
    MassGas.Mirror.h,MassGas.Mirror.scaled,Nat.cast_one,div_one,M2RankThreeMeasure.S]
  rw [show x i/2-x j/2=(x i-x j)/2 by ring];ring
lemma pair_wt (x:Cfg n):(∑i:Fin n,∑j:Fin n,MassGas.Mirror.h (MassGas.Mirror.scaled 1 x i-MassGas.Mirror.scaled 1 x j))=
    (n:ℝ)+2*MassGas.Mirror.pairObs 1 x:=by
  let g(i j:Fin n):=MassGas.Mirror.h (MassGas.Mirror.scaled 1 x i-MassGas.Mirror.scaled 1 x j)
  have sym(i j:Fin n):g j i=g i j:=by unfold g;rw [←MassGas.Mirror.h_even,neg_sub]
  have diag(i:Fin n):g i i=1:=by simp [g,MassGas.Mirror.h]
  have foldG:QuantumGas.pairSum (fun i j=>g i j+g j i)=2*QuantumGas.pairSum g:=by
    unfold QuantumGas.pairSum;rw [Finset.mul_sum];apply sum_congr rfl;intro i _;rw [Finset.mul_sum]
    apply sum_congr rfl;intro j _;change g i j+g j i=2*g i j;rw [sym i j,two_mul]
  change (∑i:Fin n,∑j:Fin n,g i j)=(n:ℝ)+2*QuantumGas.pairSum g
  rw [pair_fold g,foldG];simp only [diag,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
lemma square_point (x:Cfg n):ev 0 (M2AllRankMomentMap.half x) (val ((M n)^2))= -((n:ℝ)+2*MassGas.Mirror.pairObs 1 x):=by
  rw [pow_two,M2FlavorInsertion.heat,map_sub,map_mul,mean_point,mul_zero,zero_sub,val_M,heat_sum,map_sum];simp only [map_sum,map_sub,map_one,map_pow,cell,pair_wt]
theorem expectation_one (n:ℕ):expectation (M n)=0:=by simp [expectation,mean_point]
theorem expectation_two (n:ℕ):expectation ((M n)^2)= -((n:ℝ)+2*MassGas.Mirror.pairMean 1 n):=by
  letI:=MassGas.probability (by decide:0<1) n
  simp only [expectation,square_point,integral_neg];congr 1
  rw [integral_add (integrable_const _) ((MassGas.Mirror.pair_int (by decide:0<1)).const_mul _),integral_const_mul,integral_const];simp [MassGas.Mirror.pairMean]
def connected (n:ℕ):ℝ:=expectation ((M n)^2)-expectation (M n)^2
theorem hessian (n:ℕ):deriv (deriv (MassGas.free 1 n)) 0= -(π/2)^2*connected n:=by
  rw [MassGas.Centered.hessian_pair (by decide:0<1),connected,expectation_two,expectation_one];ring
theorem signed_limit:Tendsto (fun n=>connected n/MassGas.Tilt.size n) atTop (𝓝 (-4*sqrt 2/(3*π))):=by
  have h:=(MassGas.Centered.hessian_limit (by decide:0<1)).const_mul (-4/π^2)
  have c:(-4/π^2)*MassGas.Tilt.rate 1= -4*sqrt 2/(3*π):=by unfold MassGas.Tilt.rate;norm_num;field_simp [pi_ne_zero] <;>ring
  rw [c] at h;apply h.congr;intro n;rw [hessian];field_simp [pi_ne_zero] <;>ring
theorem graviton_match {R:ℕ→ℝ}{ell:ℝ}(he:0<ell)(hR:∀n,0<n→0<R n)
    (hflux:∀n,0<n→(6/R n)*(R n^7*Gravity.unitLensVolume 1)=(2*π*ell)^6*n):
    Tendsto (fun n=>(-(3/(2*π^2))*connected n-CFT.Stress.central (R n/2) (Gravity.reducedNewton ell (R n) 1))/MassGas.Tilt.size n) atTop (𝓝 0):=by
  let b(n:ℕ):=CFT.Stress.central (R n/2) (Gravity.reducedNewton ell (R n) 1)
  have H:∀ᶠn:ℕ in atTop,b n/MassGas.Tilt.size n=2/π^3*sqrt 2:=by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp:0<(n:ℝ):=by exact_mod_cast hn
    dsimp only [b];rw [CFT.Stress.m2_stress_coefficient (by decide:0<1) (hR n hn) he (hflux n hn)]
    simp [MassGas.Tilt.size,Real.sqrt_sq hp.le,Real.sqrt_mul (sq_nonneg _),pow_succ (n:ℝ) 2,Real.pi_ne_zero]
    field_simp [pi_ne_zero,hp.ne',(sqrt_pos.mpr hp).ne'] <;>ring
  have hb:Tendsto (fun n=>b n/MassGas.Tilt.size n) atTop (𝓝 (2/π^3*sqrt 2)):=tendsto_const_nhds.congr' (H.mono fun _ e=>e.symm)
  have h:=(signed_limit.const_mul (-(3/(2*π^2)))).sub hb
  have c: -(3/(2*π^2))*(-4*sqrt 2/(3*π))-2/π^3*sqrt 2=0:=by field_simp [pi_ne_zero] <;>ring
  rw [c] at h;apply h.congr;intro n;unfold b;ring
#print axioms literal
#print axioms hessian
#print axioms signed_limit
#print axioms graviton_match

end
end AdS4CFT3.M2FlavorGraviton
