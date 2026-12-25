import AdS4CFT3.ThermalRobinBend
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-! A convergent real angular Gamma product with uniform second-order
control. It permits evaluation of the spatial response and the Catalan
constant without assuming a polygamma expansion absent from this library. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology BigOperators
noncomputable section

def invSquare (x:ℝ)(j:ℕ):ℝ:=1/(x+j)^2
def angleTerm (x y:ℝ)(j:ℕ):ℝ:=Real.log (1+y^2*invSquare x j)
def angleLog (x y:ℝ):ℝ:=Real.log (‖Complex.Gamma (vertical x 0)‖^2/‖Complex.Gamma (vertical x y)‖^2)
lemma invSquare_nonneg (x:ℝ)(j:ℕ):0 ≤ invSquare x j:=by unfold invSquare;positivity
lemma invSquare_sum (x:ℝ):Summable (invSquare x):=by
  have H:=(Real.summable_one_div_nat_add_rpow x (2:ℝ)).mpr (by norm_num)
  apply H.congr;intro n;simp only[Real.rpow_ofNat,sq_abs];unfold invSquare;rw[add_comm]
lemma angleTerm_nonneg (x y:ℝ)(j:ℕ):0≤angleTerm x y j:=Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (sq_nonneg y) (invSquare_nonneg x j)))
lemma angleTerm_le (x y:ℝ)(j:ℕ):angleTerm x y j≤y^2*invSquare x j:=by
  have P:0≤y^2*invSquare x j:=mul_nonneg (sq_nonneg y) (invSquare_nonneg x j)
  simpa only[angleTerm,add_sub_cancel_left] using Real.log_le_sub_one_of_pos (by linarith:0<1+y^2*invSquare x j)
lemma angleTerm_sum (x y:ℝ):Summable (angleTerm x y):=((invSquare_sum x).mul_left (y^2)).of_nonneg_of_le (angleTerm_nonneg x y) (angleTerm_le x y)
lemma gammaSeq_sq (x y:ℝ){n:ℕ}(N:0<n):
    ‖Complex.GammaSeq (vertical x y) n‖^2=(((n:ℝ)^x)*(n.factorial:ℝ))^2/(∏j∈Finset.range (n+1),((x+j)^2+y^2)):=by
  rw[Complex.GammaSeq,norm_div,div_pow,norm_mul,Complex.norm_natCast_cpow_of_pos N,vertical_re,Complex.norm_natCast,Complex.norm_prod,←Finset.prod_pow]
  congr 1;apply Finset.prod_congr rfl;intro j _;rw[←Complex.ofReal_natCast,vertical_add,vertical_sq]
lemma gammaSeq_vertical_ratio {x:ℝ}(X:0<x)(y:ℝ){n:ℕ}(N:0<n):
    ‖Complex.GammaSeq (vertical x 0) n‖^2/‖Complex.GammaSeq (vertical x y) n‖^2=∏j∈Finset.range (n+1),(1+y^2*invSquare x j):=by
  let a:=(((n:ℝ)^x)*(n.factorial:ℝ))^2
  have A:a≠0:=by unfold a;positivity
  let p:=fun y:ℝ=>∏j∈Finset.range (n+1),((x+j)^2+y^2)
  have P(t:ℝ):p t≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>by positivity)
  rw[gammaSeq_sq x 0 N,gammaSeq_sq x y N]
  change (a/p 0)/(a/p y)=_
  rw[show (a/p 0)/(a/p y)=p y/p 0 by field_simp[A,P]]
  unfold p;rw[←Finset.prod_div_distrib];apply Finset.prod_congr rfl;intro j _
  have V:x+(j:ℝ)≠0:=ne_of_gt (by positivity)
  unfold invSquare;field_simp[V] <;> ring
lemma angleLog_eq_tsum {x:ℝ}(X:0<x)(y:ℝ):angleLog x y=∑' j:ℕ,angleTerm x y j:=by
  have M(t:ℝ):0<‖Complex.Gamma (vertical x t)‖:=norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by rwa[vertical_re]))
  have P:=((Complex.GammaSeq_tendsto_Gamma (vertical x 0)).norm.pow 2).div ((Complex.GammaSeq_tendsto_Gamma (vertical x y)).norm.pow 2) (pow_ne_zero _ (M y).ne')
  have F:=P.log (div_ne_zero (pow_ne_zero _ (M 0).ne') (pow_ne_zero _ (M y).ne'))
  have G: Tendsto (fun n:ℕ=>∑j∈Finset.range (n+1),angleTerm x y j) atTop (𝓝 (∑' j:ℕ,angleTerm x y j)):= (angleTerm_sum x y).tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique _ G
  apply F.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
  change Real.log (‖Complex.GammaSeq (vertical x 0) n‖^2/‖Complex.GammaSeq (vertical x y) n‖^2)=_
  rw[gammaSeq_vertical_ratio X y N,Real.log_prod (fun j _=>ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg y) (invSquare_nonneg x j))))]
  rfl
lemma logDS_one:ContinuousAt (dslope Real.log 1) 1:=continuousAt_dslope_same.mpr (Real.differentiableAt_log one_ne_zero)
lemma logDS_value:dslope Real.log 1 1=1:=by rw[dslope_same,Real.deriv_log,inv_one]
lemma logDS_split (u:ℝ):Real.log (1+u)=u*dslope Real.log 1 (1+u):=by
  have H:=sub_smul_dslope Real.log 1 (1+u);simpa only [add_sub_cancel_left,smul_eq_mul,Real.log_one,sub_zero] using H.symm
lemma angleTerm_limit (x:ℝ)(j:ℕ):Tendsto (fun y:ℝ=>angleTerm x y j/y^2) (𝓝[≠]0) (𝓝 (invSquare x j)):=by
  let a:=invSquare x j
  have C:Continuous (fun y:ℝ=>1+y^2*a):=by fun_prop
  have T:Tendsto (fun y:ℝ=>1+y^2*a) (𝓝[≠]0) (𝓝 1):=by simpa using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have Q:=(logDS_one.tendsto.comp T).const_mul a;rw[logDS_value,mul_one] at Q;apply Q.congr'
  filter_upwards [self_mem_nhdsWithin] with y h;have Y:y≠0:=h
  change a*dslope Real.log 1 (1+y^2*a)=Real.log (1+y^2*a)/y^2
  rw[logDS_split];field_simp[Y]
theorem angleLog_limit {x:ℝ}(X:0<x):Tendsto (fun y:ℝ=>angleLog x y/y^2) (𝓝[≠]0) (𝓝 (∑' j:ℕ,invSquare x j)):=by
  have H:=tendsto_tsum_of_dominated_convergence (f:=fun y j=>angleTerm x y j/y^2) (g:=invSquare x) (invSquare_sum x) (angleTerm_limit x) (by
    filter_upwards [self_mem_nhdsWithin] with y Y;intro j;have T:y≠0:=Y
    rw[Real.norm_eq_abs,abs_of_nonneg (div_nonneg (angleTerm_nonneg x y j) (sq_nonneg y))]
    apply (div_le_iff₀ (sq_pos_of_ne_zero T)).mpr;simpa only[mul_comm] using angleTerm_le x y j)
  apply H.congr;intro y;change (∑' j:ℕ,angleTerm x y j/y^2)=angleLog x y/y^2;rw[tsum_div_const,angleLog_eq_tsum X]

#print axioms angleLog_limit
end
end AdS4CFT3.Scalar.Thermal
