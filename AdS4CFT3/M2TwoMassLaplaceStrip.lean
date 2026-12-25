import AdS4CFT3.M2AllRankIntegratedSourceTower
/-! # Absolute two-sided Laplace strip of the ABJM Cartan charge
For every fixed rank, every positive CS level, and arbitrary j, the
actual determinant minor admits |T|^j exp(t|T|) for every 0≤t<1/2.
The scale 1/2 comes from the original one-body ABJM sech in the
unscaled Cartan coordinates; the pair interaction is bounded by one.
The same bound holds uniformly for every real second mass and every
fixed contact derivative because the corresponding thermal polynomial
has a rank-dependent uniform bound. This yields analytic continuation
in the first source without extending the physical mass path integral. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.M2AllRankOrdered
open MassGas Oscillatory QuantumGas Real MeasureTheory Filter Finset

theorem microscopic_tail_scale (t x:ℝ)(ht:0≤t)(h: t<1/2):
    exp (t*|x|)*boltz x≤2*boltz ((1-2*t)*x):=by
  let a:=|x|/2
  let b:=(1-2*t)*a
  have a0:0≤a:=by dsimp [a];positivity
  have b0:0≤b:=mul_nonneg (by linarith) a0
  have h1:2*cosh (x/2)=exp a+exp (-a):=by
    rw [←cosh_abs (x:=x/2),abs_div,abs_of_pos (by norm_num:(0:ℝ)<2),cosh_eq];ring
  have h2:2*cosh ((1-2*t)*x/2)=exp b+exp (-b):=by
    rw [←cosh_abs (x:=(1-2*t)*x/2),abs_div,abs_mul,abs_of_nonneg (show 0≤1-2*t by linarith),
      abs_of_pos (by norm_num:(0:ℝ)<2),show (1-2*t)*|x|/2=b by dsimp [a,b];ring,cosh_eq];ring
  have v:exp (t*|x|)*exp b=exp a:=by rw [←exp_add];congr 1;dsimp [a,b];ring
  unfold boltz;rw [h1,h2,←div_eq_mul_inv,←div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have small:=mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -b≤b by linarith)) (exp_pos (t*|x|)).le
  rw [mul_add];nlinarith [exp_pos (-a)]

def scaledTail (k:ℕ)(t x:ℝ):ℝ:=2*weight k ((1-2*t)*x)

theorem scaled_body_integrable (k:ℕ){t:ℝ}(h:t<1/2):Integrable (scaledTail k t):=by
  have H:= (integrable_comp_mul_left_iff (weight k) (R:=1-2*t) (by linarith)).2 (weight_integrable k)
  exact H.const_mul 2

theorem many_body_tail_bound {k N:ℕ}(hk:0<k){t:ℝ}(lo:0≤t)(hi:t<1/2)(x:Vec N):
    exp (t*|total x|)*minor k x≤∏i:Fin N,scaledTail k t (x i):=by
  have base:|total x|≤∑i,|x i|:=Finset.abs_sum_le_sum_abs x univ
  have common(z:ℝ):exp (t*|z|)*weight k z≤scaledTail k t z:=by
    have h:=div_le_div_of_nonneg_right (microscopic_tail_scale t z lo hi)
      (show 0≤4*π*(k:ℝ) by positivity)
    convert h using 1 <;>simp only [scaledTail,weight] <;>ring
  calc
    _ ≤exp (t*(∑i,|x i|))*(∏i,weight k (x i)):=
      mul_le_mul_of_nonneg (exp_le_exp.mpr (mul_le_mul_of_nonneg_left base lo)) (minor_bounds hk x).2
        (exp_pos _).le (prod_nonneg (fun i _=>(weight_pos hk _).le))
    _ = ∏i,exp (t*|x i|)*weight k (x i):=by rw [prod_mul_distrib,←Real.exp_sum,mul_sum]
    _ ≤ _:=prod_le_prod₀ (fun i _=>mul_nonneg (exp_pos _).le (weight_pos hk _).le) (fun i _=>common _)

theorem native_strip_integrability {k:ℕ}(hk:0<k)(N:ℕ){t:ℝ}(lo:0≤t)(hi:t<1/2):
    Integrable (fun x:Vec N=>exp (t*|total x|)*minor k x):=by
  have H:Integrable (fun x:Vec N=>∏i,scaledTail k t (x i)):=
    Integrable.fintype_prod (f:=fun (_:Fin N) z=>scaledTail k t z) (fun _=>scaled_body_integrable k hi)
  apply H.mono' ((continuous_exp.comp (continuous_const.mul (@total_cont N).abs)).mul (continuous_minor hk)).aestronglyMeasurable
  apply Filter.Eventually.of_forall;intro x
  change ‖exp (t*|total x|)*minor k x‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (minor_bounds hk x).1)]
  exact many_body_tail_bound hk lo hi x

theorem exponential_with_contact_moments {k:ℕ}(hk:0<k)(N p:ℕ){t:ℝ}(lo:0≤t)(hi:t<1/2):
    Integrable (fun x:Vec N=>|total x|^p*(exp (t*|total x|)*minor k x)):=by
  let δ:ℝ:=(1/2-t)/2
  have pos:0<δ:=by dsimp [δ];linarith
  have endpt:t+δ<1/2:=by dsimp [δ];linarith
  let C:ℝ:=(p.factorial:ℝ)/δ^p
  have Cpos:0<C:=div_pos (by positivity) (pow_pos pos _)
  have absorb(u:ℝ)(hu:0≤u):u^p≤C*exp (δ*u):=by
    have H:=pow_div_factorial_le_exp (δ*u) (mul_nonneg pos.le hu) p
    dsimp [C];rw [mul_pow] at H
    have ap:(p.factorial:ℝ)>0:=by positivity
    have dp:δ^p>0:=pow_pos pos _
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ dp).mpr
    have Hp:δ^p*u^p≤exp (δ*u)*(p.factorial:ℝ):=(div_le_iff₀ ap).mp H
    simpa only [mul_comm] using Hp
  have H:=(native_strip_integrability hk N (add_nonneg lo pos.le) endpt).const_mul C
  have hc:Continuous (fun x:Vec N=>|total x|^p*(exp (t*|total x|)*minor k x)):=
    ((@total_cont N).abs.pow _).mul ((continuous_exp.comp (continuous_const.mul (@total_cont N).abs)).mul (continuous_minor hk))
  apply H.mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall;intro x
  have m:0≤minor k x:=(minor_bounds hk x).1
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (mul_nonneg (exp_pos _).le m))]
  calc
    _ ≤ (C*exp (δ*|total x|))*(exp (t*|total x|)*minor k x):=
      mul_le_mul_of_nonneg_right (absorb _ (abs_nonneg _)) (mul_nonneg (exp_pos _).le m)
    _ = C*(exp ((t+δ)*|total x|)*minor k x):=by rw [add_mul,Real.exp_add];ring

theorem bare_Fourier_charge_moments {k:ℕ}(hk:0<k)(N p:ℕ):
    Integrable (fun x:Vec N=>|total x|^p*minor k x):=by
  simpa only [zero_mul,exp_zero,one_mul] using exponential_with_contact_moments hk N p
    (t:=0) (by norm_num) (by norm_num)

#print axioms many_body_tail_bound
#print axioms native_strip_integrability
#print axioms exponential_with_contact_moments
end AdS4CFT3.M2AllRankOrdered

