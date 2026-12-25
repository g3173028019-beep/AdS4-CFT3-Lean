import AdS4CFT3.DiskQESLocalScalarCompactPrimitive
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Actual scalar weak derivative has a locally absolutely continuous primitive

This is the one-dimensional regularity bridge for genuine
physical Fourier moments. If integrable f,g satisfy
∫ f η′+gη=0 for every smooth compact interior test η,
then f equals a constant plus the actual integral of g
almost everywhere inside the interval. The proof combines
Mathlib's absolutely continuous FTC, a compact primitive
of each zero-integral test, and the standard already
proved smooth distribution fundamental lemma. No
unproved regularity axiom is introduced.
-/
noncomputable section
open Real Set Filter MeasureTheory Function
open scoped Topology ContDiff Interval
namespace AdS4CFT3.DiskQES.Angular

def ScalarWeakDerivativeOn (a b : ℝ) (f g : ℝ→ℝ) : Prop :=
  IntervalIntegrable f volume a b ∧ IntervalIntegrable g volume a b ∧
  ∀η:ℝ→ℝ,ContDiff ℝ 2 η→HasCompactSupport η→tsupport η⊆Ioo a b→
    (∫t in a..b,f t*deriv η t)+(∫t in a..b,g t*η t)=0

theorem scalar_weak_primitive_absolutelyContinuousOn {a b : ℝ} {f g : ℝ→ℝ}
    (AB : a<b) (W : ScalarWeakDerivativeOn a b f g):
    ∃c:ℝ,∀ᵐ t ∂volume.restrict (Ioo a b),f t=c+∫x in a..t,g x := by
  obtain ⟨IF,IG,E⟩:=W
  let P:=fun t=>∫x in a..t,g x
  have PAC:AbsolutelyContinuousOnInterval P a b:=
    IG.absolutelyContinuousOnInterval_intervalIntegral (c:=a) left_mem_uIcc
  have PC:ContinuousOn P (uIcc a b):=PAC.continuousOn
  have PI:IntervalIntegrable P volume a b:=PC.intervalIntegrable
  let F:=fun t=>f t-P t
  have FI:IntervalIntegrable F volume a b:=IF.sub PI
  have W0:∀η:ℝ→ℝ,ContDiff ℝ 2 η→HasCompactSupport η→tsupport η⊆Ioo a b→
      (∫t in a..b,F t*deriv η t)=0 := by
    intro η C K S
    have C1:ContDiff ℝ 1 η:=C.of_le (by decide)
    have ηAC:AbsolutelyContinuousOnInterval η a b:=C1.contDiffOn.absolutelyContinuousOnInterval
    have A0:η a=0:=notMem_support.mp (fun Y=>(lt_irrefl a) (S (subset_closure Y)).1)
    have B0:η b=0:=notMem_support.mp (fun Y=>(lt_irrefl b) (S (subset_closure Y)).2)
    have L:=PAC.integral_mul_deriv_eq_deriv_mul ηAC
    have Q:(∫x in a..b,deriv P x*η x)=∫x in a..b,g x*η x:=by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [IG.ae_hasDerivAt_integral] with t T X
      have D:=T (uIoc_subset_uIcc X) a left_mem_uIcc
      rw [D.deriv]
    simp only [A0,B0,mul_zero,sub_self,zero_sub,Q] at L
    have Dη:Continuous (deriv η):=(C.deriv' (n:=1)).continuous
    have F0:IntervalIntegrable (fun x=>f x*deriv η x) volume a b:=IF.mul_continuousOn Dη.continuousOn
    have P0:IntervalIntegrable (fun x=>P x*deriv η x) volume a b:=PI.mul_continuousOn Dη.continuousOn
    unfold F
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub F0 P0,L]
    linarith only [E η C K S]
  obtain ⟨β,B,Kβ,Sβ,N⟩:=scalar_interior_normalized_bump AB
  let c:=∫x in a..b,F x*β x
  have W1:∀θ:ℝ→ℝ,ContDiff ℝ ∞ θ→HasCompactSupport θ→tsupport θ⊆Ioo a b→
      (∫x in a..b,F x*θ x)=c*(∫x,θ x) := by
    intro θ T K S
    obtain ⟨η,C,L,R,D⟩:=scalar_interior_zero_mean_test_primitive AB T B K Kβ S Sβ N
    have J:=W0 η C L R
    simp_rw [D,mul_sub] at J
    have Iθ:IntervalIntegrable (fun x=>F x*θ x) volume a b:=FI.mul_continuousOn T.continuous.continuousOn
    have Iβ:IntervalIntegrable (fun x=>F x*β x) volume a b:=FI.mul_continuousOn B.continuous.continuousOn
    have X:IntervalIntegrable (fun x=>F x*((∫y,θ y)*β x)) volume a b:=
      FI.mul_continuousOn (B.continuous.const_mul (∫y,θ y)).continuousOn
    rw [intervalIntegral.integral_sub Iθ X] at J
    have L0:(fun x=>F x*((∫y,θ y)*β x))=fun x=>(∫y,θ y)*(F x*β x):=by funext x;ring
    rw [L0,intervalIntegral.integral_const_mul] at J
    unfold c;linarith only [J]
  have FI0:IntegrableOn F (Ioo a b) volume:=(intervalIntegrable_iff_integrableOn_Ioo_of_le AB.le).mp FI
  have LI:LocallyIntegrableOn (fun x=>F x-c) (Ioo a b) volume:=
    (FI0.sub (integrableOn_const (by simp [Real.volume_Ioo]))).locallyIntegrableOn
  have G:∀ᵐ t ∂volume,t∈Ioo a b→F t-c=0:=by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero LI
    intro θ T K S
    have Zθ:∀t∉Ioo a b,θ t=0:=fun t N=>notMem_support.mp (fun Y=>N (S (subset_closure Y)))
    have E0:(∫t,θ t • (F t-c))=∫t in Ioo a b,θ t • (F t-c):=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun t N=>by rw [Zθ t N,zero_smul])).symm
    rw [E0,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le AB.le]
    simp_rw [smul_eq_mul,mul_sub]
    have Iθ:IntervalIntegrable (fun t=>θ t*F t) volume a b:=FI.continuousOn_mul T.continuous.continuousOn
    have Cθ:IntervalIntegrable (fun t=>θ t*c) volume a b:=(T.continuous.intervalIntegrable a b).mul_const _
    rw [intervalIntegral.integral_sub Iθ Cθ,intervalIntegral.integral_mul_const]
    have J:(∫t in a..b,θ t*F t)=∫t in a..b,F t*θ t:=by simp_rw [mul_comm]
    have V:(∫t in a..b,θ t)=∫t,θ t:=by
      rw [intervalIntegral.integral_of_le AB.le,integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero Zθ
    rw [J,W1 θ T K S,V]
    ring
  refine ⟨c,?_⟩
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [G] with t T U
  have Z:=T U
  unfold F P at Z
  linarith only [Z]

#print axioms scalar_weak_primitive_absolutelyContinuousOn
end AdS4CFT3.DiskQES.Angular
