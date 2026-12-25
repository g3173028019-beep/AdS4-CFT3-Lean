import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Actual compact primitive of a zero-integral smooth test

For the one-dimensional distribution derivative of true
radial Fourier moments, a smooth test of integral zero
has a genuine compactly supported primitive on the same
interior interval. The pointwise derivative and support
are established by ordinary actual integrals. This is the
small classical ingredient for converting tested moment
equations into true locally absolutely continuous
representatives via Mathlib's distribution fundamental lemma.
-/
noncomputable section
open Real Set Filter MeasureTheory Function
open scoped Topology Interval ContDiff
namespace AdS4CFT3.DiskQES.Angular

theorem scalar_compact_zero_integral_primitive {w : ℝ→ℝ} (W : ContDiff ℝ 1 w)
    (I : Integrable w volume) {a r s : ℝ} (A : a<r) (RS : r≤s)
    (K : ∀x∉Icc r s,w x=0) (Z : (∫x,w x)=0):
    let g:=fun t=>∫x in a..t,w x
    ContDiff ℝ 2 g ∧ (∀t,deriv g t=w t) ∧ tsupport g⊆Icc r s ∧ HasCompactSupport g := by
  dsimp only
  let g:=fun t=>∫x in a..t,w x
  have D (t:ℝ):HasDerivAt g (w t) t:=
    intervalIntegral.integral_hasDerivAt_right (I.intervalIntegrable) W.continuous.stronglyMeasurable.stronglyMeasurableAtFilter W.continuous.continuousAt
  have E:deriv g=w:=funext fun t=>(D t).deriv
  have F:ContDiff ℝ 2 g:=by
    change ContDiff ℝ (1+1) g
    rw [contDiff_succ_iff_deriv]
    exact ⟨fun t=>(D t).differentiableAt,by simp,by rwa [E]⟩
  have B:∀t∉Icc r s,g t=0:=by
    intro t T
    by_cases L:t<r
    · have X:∀x∈uIcc a t,w x=0:=by
        intro x Y
        apply K x
        have Q:x≤max a t:=Y.2
        exact fun U=>not_lt_of_ge U.1 (Q.trans_lt (max_lt A L))
      unfold g
      rw [intervalIntegral.integral_congr (g:=fun _=>0) X]
      simp
    · have S:s<t:=by by_contra! Q;exact T ⟨le_of_not_gt L,Q⟩
      unfold g
      rw [intervalIntegral.integral_of_le (A.trans_le RS |>.trans S).le]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioc a t) (fun x X=>K x (fun Y=>X ⟨A.trans_le Y.1,(Y.2.trans_lt S).le⟩))]
      exact Z
  have U:Function.support g⊆Icc r s:=fun t T=>by
    by_contra! X
    exact (notMem_support.mpr (B t X)) T
  have V:tsupport g⊆Icc r s:=closure_minimal U isClosed_Icc
  exact ⟨F,fun t=>(D t).deriv,V,HasCompactSupport.of_support_subset_isCompact isCompact_Icc U⟩

theorem scalar_interior_normalized_bump {a b : ℝ} (AB : a<b):
    ∃β:ℝ→ℝ,ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β⊆Ioo a b ∧
      (∫x,β x)=1 := by
  let t:=(a+b)/2
  have T:t∈Ioo a b:=by dsimp [t];constructor <;>linarith only [AB]
  obtain ⟨v,V,K,C,R,E⟩:=exists_contDiff_tsupport_subset (n:=⊤) (Ioo_mem_nhds T.1 T.2)
  have I:Integrable v volume:=C.continuous.integrable_of_hasCompactSupport K
  have B:0<∫x,v x:=integral_pos_of_integrable_nonneg_ne_zero C.continuous I
    (fun x=>(R (mem_range_self x)).1) (x:=t) (by rw [E];norm_num)
  let β:=fun x=>v x/(∫x,v x)
  have β0:ContDiff ℝ ∞ β:=C.div_const _
  have U:Function.support β⊆Function.support v:=fun x X=>by
    by_contra! Y
    apply X
    unfold β
    rw [notMem_support.mp Y,zero_div]
  have L:tsupport β⊆tsupport v:=closure_mono U
  refine ⟨β,β0,HasCompactSupport.of_support_subset_isCompact K (U.trans subset_closure),L.trans V,?_⟩
  unfold β
  rw [integral_div,div_self B.ne']

theorem scalar_interior_zero_mean_test_primitive {a b : ℝ} (AB : a<b)
    {θ β : ℝ→ℝ} (T : ContDiff ℝ ∞ θ) (B : ContDiff ℝ ∞ β)
    (K : HasCompactSupport θ) (L : HasCompactSupport β)
    (S : tsupport θ⊆Ioo a b) (R : tsupport β⊆Ioo a b) (N : (∫x,β x)=1):
    ∃g:ℝ→ℝ,ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ tsupport g⊆Ioo a b ∧
      (∀t,deriv g t=θ t-(∫x,θ x)*β t) := by
  let w:=fun t=>θ t-(∫x,θ x)*β t
  let Q:=tsupport θ∪tsupport β
  have CQ:IsCompact Q:=K.union L
  have U:Q⊆Ioo a b:=union_subset S R
  have Bn:Q.Nonempty:=by
    have E:β≠0:=by
      intro E;rw [E] at N
      change (∫x:ℝ,(0:ℝ))=1 at N
      simp at N
    obtain ⟨t,T0⟩:=not_forall.mp (show ¬∀t,β t=0 by intro A;apply E;funext t;exact A t)
    exact ⟨t,Or.inr (subset_closure T0)⟩
  obtain ⟨r,R0,R1⟩:=CQ.exists_isLeast Bn
  obtain ⟨s,S0,S1⟩:=CQ.exists_isGreatest Bn
  have RS:r≤s:=R1 S0
  have A:a<r:=(U R0).1
  have D:s<b:=(U S0).2
  have V:∀x∉Icc r s,w x=0:=by
    intro x X
    have Z:x∉Q:=fun Y=>X ⟨R1 Y,S1 Y⟩
    have A0:θ x=0:=notMem_support.mp (fun Y=>Z (Or.inl (subset_closure Y)))
    have B0:β x=0:=notMem_support.mp (fun Y=>Z (Or.inr (subset_closure Y)))
    unfold w;rw [A0,B0,mul_zero,sub_zero]
  have Iθ:Integrable θ volume:=T.continuous.integrable_of_hasCompactSupport K
  have Iβ:Integrable β volume:=B.continuous.integrable_of_hasCompactSupport L
  have I:Integrable w volume:=Iθ.sub (Iβ.const_mul _)
  have T1:ContDiff ℝ 1 θ:=T.of_le (by decide)
  have B1:ContDiff ℝ 1 β:=B.of_le (by decide)
  have W:ContDiff ℝ 1 w:=T1.sub (contDiff_const.mul B1)
  have E:(∫t,w t)=0:=by
    unfold w;rw [integral_sub Iθ (Iβ.const_mul _),integral_const_mul,N,mul_one,sub_self]
  obtain ⟨C0,D0,E0,G0⟩:=scalar_compact_zero_integral_primitive W I A RS V E
  exact ⟨fun t=>∫x in a..t,w x,C0,G0,E0.trans (Icc_subset_Ioo A D),D0⟩

#print axioms scalar_compact_zero_integral_primitive
#print axioms scalar_interior_zero_mean_test_primitive
end AdS4CFT3.DiskQES.Angular
