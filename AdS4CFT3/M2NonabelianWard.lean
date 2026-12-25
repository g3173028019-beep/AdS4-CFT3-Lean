import AdS4CFT3.M2ColorTestAlgebra
/-! # Nonabelian quantum moment-map Ward from the actual all-rank mirror integral
The root-conjugation identity cancels the angular coth contributions left by
the Cartan derivative. Only the kinematic gauge covariance of the inserted matrix
is assumed; no reduction, traced Ward or equal-time equation of motion is assumed. -/
namespace AdS4CFT3.M2NonabelianWard
noncomputable section
open Finset MeasureTheory Real MvPolynomial M2GasLoopAlgebra M2GasLoopIBP M2GasLoopIntegral M2GasCenterShift M2AllRankMomentMap M2GaugeDiagonal M2FramedKMS M2ColorTestAlgebra
open scoped BigOperators
variable {n:ℕ}
def cot (z:Cfg n)(i j:Fin n):ℝ:=(tij z i j)⁻¹
lemma cot_swap (z:Cfg n)(i j:Fin n):cot z j i= -cot z i j:=by rw [cot,Tswap z i j,inv_neg];rfl
lemma hyper (x:ℝ):tanh x+(sinh x*cosh x)⁻¹=(tanh x)⁻¹:=by
  by_cases h:x=0
  · simp [h]
  · have hs:sinh x≠0:=by simpa using h
    rw [tanh_eq_sinh_div_cosh];field_simp [hs,(cosh_pos _).ne'];linear_combination -(cosh_sq_sub_sinh_sq x)
lemma cot_row (z:Cfg n)(i:Fin n):row (cot z) i=row (tij z) i+row (kij z) i:=by
  simp only [row,←sum_add_distrib];apply sum_congr rfl;intro j _;exact (hyper _).symm
lemma root_coefficient (x:ℝ)(h:x≠0): (1-exp (-(2*x)))*(1+(tanh x)⁻¹)=2:=by
  have ht:tanh x≠0:=by rw [tanh_eq_sinh_div_cosh];exact div_ne_zero (by simpa using h) (cosh_pos x).ne'
  field_simp [ht];linear_combination -(ebal x)
abbrev Test (n:ℕ):=Fin n→Fin n→E n
def f (B:Test n)(z:Cfg n)(i:Fin n):ℝ:=atPoint z (val (B i i))
def lhs (B:Test n)(z:Cfg n)(i j:Fin n):ℝ:=atPoint z (val (mu i j*B j i))
lemma off_value {B:Test n}(h:Cov B)(z:Cfg n)(hz:Function.Injective z)(i j:Fin n)(ne:i≠j):
    lhs B z i j= -(1+cot z i j)*(f B z i-f B z j):=by
  have ho:=congrArg (atPoint z) (root_test h i j)
  simp only [map_sub,map_smul,smul_eq_mul,kms] at ho
  have co:=root_coefficient (z i-z j) (sub_ne_zero.mpr (hz.ne ne))
  have hn:1-exp (-(2*(z i-z j)))≠0:=by intro e;rw [e,zero_mul] at co;norm_num at co
  apply mul_left_cancel₀ hn;unfold lhs f cot tij
  have eq(u v t:ℝ):u*(-v*t)= -(u*v)*t:=by ring
  rw [eq,co];linear_combination ho
lemma off_cancel {B:Test n}(h:Cov B)(z:Cfg n)(hz:Function.Injective z):
    off (lhs B z)= -2*(∑i:Fin n,row (cot z) i*f B z i):=by
  let v:=f B z
  have p(i j:Fin n):(if i=j then 0 else lhs B z i j)= -(v i-v j)-cot z i j*(v i-v j):=by
    by_cases e:i=j
    · subst j;simp
    · rw [if_neg e,off_value h z hz i j e];unfold v;ring
  rw [off,congrArg grid (funext fun i=>funext fun j=>p i j),grid_sub,grid_neg]
  have a:grid (fun i j=>v i-v j)=0:=anti_sum (by intro i j;ring)
  rw [a,←paired_sum (cot_swap z) v];ring
def residual (B:Test n):Pol n:=(∑i:Fin n,∑j:Fin n,val (mu i j*B j i))+(∑i:Fin n,val (B i i))
lemma radial {B:Test n}(h:Cov B)(z:Cfg n)(hz:Function.Injective z):
    atPoint z (residual B)= -(∑i:Fin n,(atPoint z (shift i (val (B i i)))+score z i*f B z i)):=by
  let L:=lhs B z
  let df(i:Fin n):=atPoint z (shift i (val (B i i)))
  have di(i:Fin n):L i i=(t z i-1+2*row (tij z) i)*f B z i-df i:=by dsimp [L,lhs,df,f];rw [M2ColorTestAlgebra.diagonal,map_sub,map_mul,at_diagP]
  have g:grid L=off L+(∑i:Fin n,L i i):=by rw [off_eq];ring
  change atPoint z ((∑i:Fin n,∑j:Fin n,val (mu i j*B j i))+∑i:Fin n,val (B i i))=_
  simp only [map_add,map_sum]
  change grid L+(∑i:Fin n,f B z i)=_
  rw [g,off_cancel h z hz]
  have term(i:Fin n): -2*(row (cot z) i*f B z i)+L i i+f B z i= -(df i+score z i*f B z i):=by rw [di,cot_row];unfold score;ring
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib];simp_rw [term];rw [sum_neg_distrib]
lemma source_div (z:Cfg n)(hz:Function.Injective z)(i:Fin n)(p:Pol n):
    atPoint z (divP i (source n*p))=atPoint z (source n)*(atPoint z (shift i p)+score z i*atPoint z p):=by
  simp only [divP,map_sub,map_mul,Derivation.leibniz,map_add,smul_eq_mul,source_shift,det_shift z hz,at_node,score];simp only [source,map_pow];ring
lemma collision_div (z:Cfg n)(hz:¬Function.Injective z)(i:Fin n)(p:Pol n):
    atPoint z (divP i (source n*p))=0:=by
  have e:=det_collision z hz
  have h:atPoint z (source n)=0:=by simp [source,e]
  simp [divP,Derivation.leibniz,smul_eq_mul,source_shift,e,h]
lemma weighted {B:Test n}(h:Cov B)(z:Cfg n):
    atPoint z (source n*residual B)= -(∑i:Fin n,atPoint z (divP i (source n*val (B i i)))):=by
  by_cases hz:Function.Injective z
  · simp only [map_mul,radial h z hz,source_div z hz,←Finset.mul_sum,mul_neg,f]
  · have h₀:atPoint z (source n)=0:=by simp [source,det_collision z hz]
    simp only [map_mul,h₀,zero_mul,collision_div z hz,sum_const_zero,neg_zero]
lemma project (P:Pol n)(h:(∫z:Cfg n,weight z*atPoint z (source n*P))=0):avgP n P=0:=by
  let F(z:Cfg n):=weight z*atPoint z (source n*P)
  have eq(x:Cfg n):QuantumGas.minor 1 x*atPoint (half x) P=(8*π)⁻¹^n*F ((1/2:ℝ) • x):=by rw [physical_weight];unfold F half;rw [map_mul];ring
  change (∫x:Cfg n,QuantumGas.minor 1 x*atPoint (half x) P)/_=0
  simp_rw [eq];rw [integral_const_mul,Measure.integral_comp_smul volume F,h,smul_zero,mul_zero,zero_div]
def eval (B:E n):ℝ:=avgP n (val B)
/-- Nonabelian contracted left-ideal identity against all kinematically covariant
matrices of arbitrary ordered words, in the true normalized fixed-rank mirror gas. -/
theorem nonabelian {B:Test n}(h:Cov B):
    (∑i:Fin n,∑j:Fin n,eval (mu i j*B j i))= -(∑i:Fin n,eval (B i i)):=by
  have e(i:Fin n):(∫z:Cfg n,weight z*atPoint z (divP i (source n*val (B i i))))=0:=by
    simpa only [divP,map_sub,map_mul,at_node,t] using polynomial_ibp i (source n*val (B i i))
  have integr(i:Fin n):Integrable (fun z:Cfg n=>weight z*atPoint z (divP i (source n*val (B i i)))):=by
    simpa only [point] using weighted_int (quant (divP i (source n*val (B i i))))
  have phys:avgP n (residual B)=0:=by
    apply project
    simp_rw [weighted h,mul_neg,Finset.mul_sum];rw [integral_neg,integral_finsetSum _ fun i _=>integr i];simp [e]
  change (∑i:Fin n,∑j:Fin n,avgP n (val (mu i j*B j i)))=_
  simp only [residual,map_add,map_sum] at phys;unfold eval;linarith
#print axioms weighted
#print axioms nonabelian

end
end AdS4CFT3.M2NonabelianWard
