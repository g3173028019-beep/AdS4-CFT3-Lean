import AdS4CFT3.D4FluxRaritaPolynomialFieldJets
import AdS4CFT3.D4FluxRaritaHopfCartesianKernel

/-! # The rank-160 lowest chiral coefficient kernel really produces
nonzero spherical Dirac vector-spinor fields

This uses actual linear MvPolynomial entries, evaluates them on the
real sphere, and recovers every skew coefficient by evaluating at a
coordinate unit normal. A charge-restricted Hopf kernel is injected
into the same fields via the checked Cartesian basis transform.
Thus neither restriction to the sphere nor the lens charge projection
silently loses coefficients. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaLowestPhysicalPolynomial
open D4FluxChiralRaritaTwoFormRank (Pair expand)
open D4FluxEightCliffordChiralRealization (S Ket gamma G)
open D4FluxRaritaActualPolynomialOps
open D4FluxRaritaPolynomialFieldJets (evaluate)
open D4FluxRaritaWeylCliffordAlgebra (D Euler tangency D_apply Euler_apply D_X)
open D4FluxRaritaPolynomialGrades (mono hom hom_sum hom_X)
open D4FluxAmbientSphereCliffordSplit (Axis unit)
open MvPolynomial
def const (c:Bool) (v:S):F:=fun k b=>C (if k=c then v b else 0)
theorem const_add (c:Bool) (u v:S):const c (u+v)=const c u+const c v:=by
  funext k b
  by_cases h:k=c <;>simp [const,h,map_add]
theorem const_neg (c:Bool) (u:S):const c (-u)= -const c u:=by
  funext k b
  by_cases h:k=c <;>simp [const,h,map_neg]
theorem const_zero (c:Bool):const c (0:S)=0:=by funext k b;simp [const]
theorem const_sum (c:Bool) (v:Axis→S):const c (∑i,v i)=∑i,const c (v i):=by
  funext k b
  by_cases h:k=c <;>simp [const,h,Finset.sum_apply,map_sum]
theorem const_deriv (c:Bool) (u:S) (i:Axis):actual.deriv i (const c u)=0:=by
  funext k b;simp [actual,dp_apply,const,pderiv_C]
theorem const_hom (c:Bool) (u:S):hom actual 0 (const c u):=by
  change Euler actual (const c u)=0 • const c u
  simp [Euler_apply,const_deriv]
theorem const_D (c:Bool) (u:S):D actual (const c u)=0:=by
  simp [D_apply,const_deriv]
theorem const_gamma (c:Bool) (u:S) (i:Axis):
    actual.Γ i (const c u)=const (!c) (G (!c) i u):=by
  funext k b
  simp only [actual,gp_apply,const]
  by_cases H:k= !c
  · subst k
    simp only [Bool.not_not,if_pos rfl]
    rw [←map_mul] <;> rfl
  · have K:(!k)≠c:=by intro e;apply H;simpa using congrArg Bool.not e
    simp only [H,K,if_false,map_zero,mul_zero]
def field (c:Bool) (t:Pair→S) (a:Axis):F:=
  ∑b,actual.X b (const c (expand t a b))
theorem field_hom (c:Bool) (t:Pair→S) (a:Axis):hom actual (1:ℂ) (field c t a):=by
  rw [field,show (1:ℂ)=0+1 by norm_num]
  exact hom_sum _ fun b=>hom_X (const_hom c (expand t a b)) b
theorem field_mono (c:Bool) (t:Pair→S)
    (ht:D4FluxChiralRaritaTwoFormRank.contraction (gamma (!c)) t=0) (a:Axis):
    mono actual 1 (field c t a):=by
  constructor
  · exact field_hom c t a
  · have H:(∑i,G (!c) i (expand t a i))=0:=by
      have E:(∑i,G (!c) i (expand t i a))=0:=congrFun ht a
      simp_rw [D4FluxRaritaHopfCartesianKernel.expand_skew t a,map_neg,Finset.sum_neg_distrib,E,neg_zero]
    simp only [field,map_sum,D_X,const_D,map_zero,add_zero,const_gamma,←const_sum,H,const_zero]
theorem field_tangent (c:Bool) (t:Pair→S):tangency actual (field c t)=0:=by
  let z:=tangency actual (field c t)
  have E:z= -z:=by
    calc z=(∑a:Axis,∑b:Axis,actual.X a (actual.X b (const c (expand t a b)))):=by
           simp [z,tangency,field,map_sum]
         _=(∑a:Axis,∑b:Axis,actual.X b (actual.X a (const c (expand t b a)))):=Finset.sum_comm
         _= -z:=by
           simp only [z,tangency,field,map_sum,←Finset.sum_neg_distrib]
           apply Finset.sum_congr rfl;intro a _
           apply Finset.sum_congr rfl;intro b _
           rw [D4FluxRaritaHopfCartesianKernel.expand_skew t b a,const_neg,map_neg,map_neg,actual.XX b a]
  have H:(2:ℂ) • z=0:=by rw [two_smul];exact eq_neg_iff_add_eq_zero.mp E
  exact (smul_eq_zero.mp H).resolve_left (by norm_num)
def axisPoint (j:Axis):Axis→ℂ:=fun i=>if i=j then 1 else 0
theorem axis_unit (j:Axis):unit (axisPoint j):=by
  change (∑i:Axis,(if i=j then (1:ℂ) else 0)^2)=1
  simp [ite_pow,Finset.sum_ite_eq']
theorem axis_real (j:Axis):∀i,(axisPoint j i).im=0:=by intro i;by_cases h:i=j <;>simp [axisPoint,h]
theorem axis_recover (c:Bool) (t:Pair→S) (a j:Axis) (b:Ket):
    evaluate (axisPoint j) (field c t a) c b=expand t a j b:=by
  simp only [field,map_sum,D4FluxRaritaPolynomialFieldJets.evaluate_X,Finset.sum_apply,Pi.smul_apply,
    axisPoint,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Finset.sum_eq_single j]
  · simp only [if_pos rfl]
    change eval (axisPoint j) (C (if c=c then expand t a j b else 0))=_
    simp
  · intro i _ h;simp [h]
  · simp
theorem restriction_injective (c:Bool):
    Function.Injective (fun t:Pair→S=>fun n:{n:Axis→ℂ // unit n ∧∀i,(n i).im=0}=>fun a=>
      evaluate n.1 (field c t a)):=by
  intro t u H
  funext ab b
  let n:{n:Axis→ℂ // unit n ∧∀i,(n i).im=0}:=⟨axisPoint ab.1.2,axis_unit _,axis_real _⟩
  have e:=congrFun (congrFun (congrFun (congrFun H n) ab.1.1) c) b
  change evaluate (axisPoint ab.1.2) (field c t ab.1.1) c b=
    evaluate (axisPoint ab.1.2) (field c u ab.1.1) c b at e
  rw [axis_recover,axis_recover] at e
  simpa [expand,ab.2] using e
theorem actual_kernel_mode (c:Bool) (t:Pair→S)
    (ht:D4FluxChiralRaritaTwoFormRank.contraction (gamma (!c)) t=0):
    (∀a,mono actual 1 (field c t a)) ∧tangency actual (field c t)=0:=
  ⟨field_mono c t ht,field_tangent c t⟩
end AdS4CFT3.D4FluxRaritaLowestPhysicalPolynomial
#print axioms AdS4CFT3.D4FluxRaritaLowestPhysicalPolynomial.restriction_injective
#print axioms AdS4CFT3.D4FluxRaritaLowestPhysicalPolynomial.actual_kernel_mode
