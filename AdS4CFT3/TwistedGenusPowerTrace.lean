import AdS4CFT3.TwistedOrbitPhaseBudget
import Mathlib.Algebra.Polynomial.BigOperators
/-! # A finite spectral filter prevents cancellation throughout a block of genera
For the universal flux at g=2m+1 (m≥1), each admissible vacuum contributes
the m-th power of its original genus-three weight; see arXiv:2609.09273,
Eqs. (2.8)-(2.11), on per-vacuum powers before the Bethe sum. We keep the
*entire* orbit sum and construct a polynomial which annihilates all other
weight values. No assertion of a prescribed genus-three phase is made. -/
noncomputable section
namespace AdS4CFT3.TwistedPowerTrace
open Complex Finset Polynomial Filter
open scoped Topology
def trace {A:Type*}[Fintype A](v:A→ℂ)(m:ℕ):ℂ:=∑a,v a^m
private theorem filter_poly {A:Type*}[Fintype A](v:A→ℂ):
    ∃p:Polynomial ℂ,p.natDegree≤Fintype.card A ∧ ∀a,p.eval (v a)=if v a=1 then 1 else 0:=by
  classical
  let U:=univ.filter (fun a=>v a≠1)
  let f:=fun a=>C ((1-v a)⁻¹)*(X-C (v a))
  let p:=∏a∈U,f a
  have deg:p.natDegree≤Fintype.card A:=by
    have e:=Polynomial.natDegree_prod_le U f
    have u(a:A): (f a).natDegree≤1:=by
      exact (Polynomial.natDegree_mul_le ..).trans (by simp [natDegree_X_sub_C])
    exact e.trans ((sum_le_sum (fun a _=>u a)).trans (by simp;exact card_le_univ U))
  refine ⟨p,deg,?_⟩;intro a
  change eval (v a) (∏a∈U,f a)=_;rw [eval_prod]
  by_cases h:v a=1
  · simp only [h,ite_true,eq_self];apply prod_eq_one;intro j hj
    have nz:1-v j≠0:=sub_ne_zero.mpr (Ne.symm (mem_filter.mp hj).2)
    simp [f,nz]
  · rw [if_neg h];exact prod_eq_zero (mem_filter.mpr ⟨mem_univ a,h⟩) (by simp [f])
private theorem shift_identity {A:Type*}[Fintype A](v:A→ℂ)(p:Polynomial ℂ)(m:ℕ):
    (∑j∈range (p.natDegree+1),p.coeff j * trace v (m+j))=∑a,v a^m*p.eval (v a):=by
  unfold trace;simp_rw [Finset.mul_sum];rw [sum_comm];apply sum_congr rfl;intro a _
  rw [Polynomial.eval_eq_sum_range,Finset.mul_sum];apply sum_congr rfl;intro j _;rw [pow_add];ring
theorem block_noncancellation {A:Type*}[Fintype A](w:A→ℂ)(s:A)(ws:w s≠0):
    ∃c:ℝ,0<c ∧ ∀m:ℕ,∃j:ℕ,j≤Fintype.card A ∧ c*‖w s‖^(m+j)≤‖trace w (m+j)‖:=by
  classical
  let v:=fun a=>w a/w s
  have vs:v s=1:=div_self ws
  obtain ⟨p,pd,filter'⟩:=filter_poly v
  let D:=range (p.natDegree+1)
  let B:=∑j∈D,‖p.coeff j‖
  have Bn:0≤B:=sum_nonneg (fun _ _=>norm_nonneg _)
  let C:=1/(1+B)
  have cp:0<C:=by dsimp [C];positivity
  refine ⟨C,cp,?_⟩;intro m
  let U:=univ.filter (fun a=>v a=1)
  have u:0<U.card:=card_pos.mpr ⟨s,mem_filter.mpr ⟨mem_univ s,vs⟩⟩
  have sp:∑a,v a^m*p.eval (v a)=(U.card:ℂ):=by
    have e(a:A):v a^m*p.eval (v a)=if v a=1 then 1 else 0:=by rw [filter' a];by_cases h:v a=1 <;>simp [h]
    simp_rw [e];rw [sum_boole]
  have norm:(1:ℝ)≤‖(∑j∈D,p.coeff j*trace v (m+j))‖:=by
    rw [show (∑j∈D,p.coeff j*trace v (m+j))=(U.card:ℂ) from (shift_identity v p m).trans sp,Complex.norm_natCast];exact_mod_cast u
  obtain ⟨j,jD,mx⟩:=exists_max_image D (fun j=>‖trace v (m+j)‖) (by exact ⟨0,mem_range.mpr (Nat.succ_pos _)⟩)
  have h:B*‖trace v (m+j)‖≥1:=by
    apply norm.trans;apply (norm_sum_le _ _).trans;rw [Finset.sum_mul];apply sum_le_sum;intro l hl
    rw [norm_mul];exact mul_le_mul_of_nonneg_left (mx l hl) (norm_nonneg _)
  have cb:C≤‖trace v (m+j)‖:=by
    apply (div_le_iff₀ (by linarith:0<1+B)).mpr;nlinarith [norm_nonneg (trace v (m+j))]
  have e(n:ℕ):trace v n=trace w n/(w s)^n:=by unfold trace;dsimp only [v];simp_rw [div_pow];rw [Finset.sum_div]
  rw [e,norm_div,norm_pow] at cb
  exact ⟨j,(Nat.lt_succ_iff.mp (mem_range.mp jD)).trans pd,(le_div_iff₀ (pow_pos (norm_pos_iff.mpr ws) _)).mp cb⟩
#print axioms block_noncancellation
end AdS4CFT3.TwistedPowerTrace
