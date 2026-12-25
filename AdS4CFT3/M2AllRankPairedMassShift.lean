import AdS4CFT3.M2AllRankPhysicalQuadratic
/-! # The physical mirror mass mask and two-sided color susceptibility
Uniformly displacing one set of the Cauchy hyperbolic weights by 2b
multiplies each ordered link by cosh(u)/cosh(u+b). At b=0 the first
score cancels by reversing the two colors; the Hessian inserts the
*same* sech² link measured by the independent two-slot Wick sewing.
This finite product makes sense and is smooth even at coincident roots. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset Real Oscillatory QuantumGas
open M2FIRankTwo (sech sech_pos hyperbolic_unit tanh_gap_deriv)
variable {N:ℕ}
def massLink (b u:ℝ):ℝ:=cosh u/cosh (u+b)
def mirrorMask (b:ℝ)(x:Vec N):ℝ:=∏p:Fin N×Fin N,massLink b (pairGap x p)
def tanhSum (b:ℝ)(x:Vec N):ℝ:=∑p:Fin N×Fin N,tanh (pairGap x p+b)
def sechSum (b:ℝ)(x:Vec N):ℝ:=∑p:Fin N×Fin N,sech (pairGap x p+b)^2
def maskFirst (b:ℝ)(x:Vec N):ℝ:= -(mirrorMask b x)*tanhSum b x
def maskSecond (b:ℝ)(x:Vec N):ℝ:=mirrorMask b x*(tanhSum b x^2-sechSum b x)

theorem link_positive (b u:ℝ):0<massLink b u:=div_pos (cosh_pos _) (cosh_pos _)

theorem linked_opposites (b u:ℝ):
    massLink b u*massLink b (-u)=cosh u^2/(cosh u^2+sinh b^2):=by
  have h:cosh (u+b)*cosh (u-b)=cosh u^2+sinh b^2:=by
    rw [cosh_add,cosh_sub]
    linear_combination (cosh u)^2*(cosh_sq_sub_sinh_sq b)+(sinh b)^2*(cosh_sq_sub_sinh_sq u)
  unfold massLink;rw [cosh_neg,show -u+b= -(u-b) by ring,cosh_neg,div_mul_div_comm,h,pow_two]

theorem mask_is_bounded (b:ℝ)(x:Vec N):0<mirrorMask b x ∧ mirrorMask b x≤1:=by
  have pos:0<mirrorMask b x:=prod_pos (fun _ _=>link_positive _ _)
  have rev:(∏p:Fin N×Fin N,massLink b (-pairGap x p))=mirrorMask b x:=by
    simp_rw [←reverse_gap x];exact Equiv.prod_comp (Equiv.prodComm (Fin N) (Fin N)) (fun p=>massLink b (pairGap x p))
  have sq:mirrorMask b x^2=∏p:Fin N×Fin N,(massLink b (pairGap x p)*massLink b (-pairGap x p)):=by
    rw [prod_mul_distrib,rev,pow_two];rfl
  have low:mirrorMask b x^2≤1:=by
    rw [sq]
    calc _≤∏_p:Fin N×Fin N,(1:ℝ):=by
           apply Finset.prod_le_prod₀
           · intro p _;exact mul_nonneg (link_positive _ _).le (link_positive _ _).le
           · intro p _;rw [linked_opposites];apply (div_le_one (by positivity)).mpr;linarith [sq_nonneg (sinh b)]
         _=1:=by simp
  exact ⟨pos,by nlinarith⟩

theorem link_hasDeriv (b u:ℝ):HasDerivAt (fun t=>massLink t u) (-massLink b u*tanh (u+b)) b:=by
  have den:=((Real.hasDerivAt_cosh (u+b)).comp b ((hasDerivAt_id b).const_add u))
  apply ((hasDerivAt_const b (cosh u)).div den (cosh_pos _).ne').congr_deriv
  unfold massLink;rw [tanh_eq_sinh_div_cosh];simp;ring

theorem finite_product_score {I:Type*}(S:Finset I)(f g:I→ℝ→ℝ)(b:ℝ)
    (d:∀i∈S,HasDerivAt (f i) (-(f i b)*g i b) b):
    HasDerivAt (fun v=>∏i∈S,f i v) (-(∏i∈S,f i b)*(∑i∈S,g i b)) b:=by
  induction S using Finset.induction_on with
  | empty=>simpa using hasDerivAt_const b (1:ℝ)
  | insert j S e ih=>
    simp_rw [prod_insert e,sum_insert e]
    apply ((d j (mem_insert_self _ _)).mul (ih (fun i h=>d i (mem_insert_of_mem h)))).congr_deriv
    ring

theorem true_mask_first (b:ℝ)(x:Vec N):HasDerivAt (fun v=>mirrorMask v x) (maskFirst b x) b:=
  finite_product_score univ (fun p v=>massLink v (pairGap x p)) (fun p v=>tanh (pairGap x p+v)) b
    (fun p _=>link_hasDeriv b _)

theorem score_hasDeriv (b:ℝ)(x:Vec N):HasDerivAt (fun v=>tanhSum v x) (sechSum b x) b:=by
  apply HasDerivAt.fun_sum;intro p _
  simpa only [Function.comp_def,id_eq,mul_one] using! (tanh_gap_deriv (pairGap x p+b)).comp b ((hasDerivAt_id b).const_add (pairGap x p))

theorem true_mask_second (b:ℝ)(x:Vec N):HasDerivAt (fun v=>maskFirst v x) (maskSecond b x) b:=by
  apply ((true_mask_first b x).neg.mul (score_hasDeriv b x)).congr_deriv
  unfold maskFirst maskSecond;simp only [Pi.neg_apply];ring

theorem zero_mask (x:Vec N):mirrorMask 0 x=1:=by simp [mirrorMask,massLink,(cosh_pos _).ne',div_self]
theorem balanced_first_score (x:Vec N):tanhSum 0 x=0:=by
  have e:=Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) (fun p=>tanh (pairGap x p))
  change (∑p:Fin N×Fin N,tanh (pairGap x p.swap))=∑p:Fin N×Fin N,tanh (pairGap x p) at e
  simp only [reverse_gap,tanh_neg,sum_neg_distrib] at e
  simp only [tanhSum,add_zero];linarith

/-- The mass is b=d/2; changing to d rescales the second derivative by 1/4. -/
theorem genuine_Hessian_equals_Wick (x:Vec N):
    maskFirst 0 x=0 ∧ maskSecond 0 x= -2*quadraticWick x:=by
  rw [maskFirst,maskSecond,zero_mask,balanced_first_score,quadratic_integrand]
  simp only [sechSum,add_zero];ring_nf <;>simp

#print axioms true_mask_second
#print axioms genuine_Hessian_equals_Wick
end AdS4CFT3.M2AllRankOrdered
