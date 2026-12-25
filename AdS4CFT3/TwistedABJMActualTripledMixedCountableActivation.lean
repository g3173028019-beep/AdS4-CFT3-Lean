import AdS4CFT3.TwistedABJMActualTripledMixedAnalyticDet
import AdS4CFT3.TwistedABJMActualTripledPairedActiveMixedFamily
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Compactness.Lindelof

/-! # Genuine three-sheet activation outside countably many physical sources

Start from any strict positive paired antipodal base point where
both physical transverse modes are known exactly nonzero at every
rank. Take the affine balanced path to any strict positive target
chemical angles. The unique actual selected Bethe root continues
analytically on this whole real interval, with no branch collisions
or log-label changes. The genuine mixed lifted determinant is
analytic and nonzero at the initial point. Thus its zero set is
discrete for EACH finite rank. The countable union of rank-wise
exceptional sources remains countable: all positive ranks activate
the true original mixed sector simultaneously at every parameter
outside that set. This does not give a uniform determinant modulus
lower bound; arbitrarily small nonzero values can still contribute
to the extensive pressure.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Set
variable {m κ:ℕ}

theorem actual_split_affine_segment_physical(θ ψ:Fin 4→ℝ)
    (P:actualSplitPhysicalAngles θ)(Q:actualSplitPhysicalAngles ψ)(t:ℝ)(T:t∈Set.Icc 0 1):
    actualSplitPhysicalAngles (actualSplitAffineAngles θ (ψ-θ) t):=by
  constructor
  · intro i
    change 0≤t∧t≤1 at T
    have E:actualSplitAffineAngles θ (ψ-θ) t i=(1-t)*θ i+t*ψ i:=by
      unfold actualSplitAffineAngles
      simp only [Pi.sub_apply];ring
    rw [E]
    have U:0≤1-t:=by linarith [T.2]
    constructor
    · have H₁:=mul_nonneg U (P.1 i).1.le
      have H₂:=mul_nonneg T.1 (Q.1 i).1.le
      by_cases T':t=0
      · simp [T',(P.1 i).1]
      · exact add_pos_of_nonneg_of_pos H₁ (mul_pos (lt_of_le_of_ne T.1 (Ne.symm T')) (Q.1 i).1)
    · have H₁:=mul_nonneg U (sub_nonneg.mpr (P.1 i).2.le)
      have H₂:=mul_nonneg T.1 (sub_nonneg.mpr (Q.1 i).2.le)
      by_cases T':t=0
      · simp [T',(P.1 i).2]
      · have K:=mul_pos (lt_of_le_of_ne T.1 (Ne.symm T')) (sub_pos.mpr (Q.1 i).2)
        nlinarith
  · unfold actualSplitAffineAngles
    simp only [Pi.sub_apply,sum_add_distrib,←mul_sum,sum_sub_distrib,P.2,Q.2,sub_self,mul_zero,add_zero]

attribute [local irreducible] originalJacobian originalLogJacobian Matrix.det transverseProduct in
set_option pp.explicit true in
theorem actual_tripled_selected_det_activation_iff(hκ:0<κ)(hm:0<m)(ω:ℂ)(hω:IsPrimitiveRoot ω 3)
    (θ h:Fin 4→ℝ)(t:ℝ)(P:actualSplitPhysicalAngles (actualSplitAffineAngles θ h t)):
    let φ:=actualSplitAffineAngles θ h t
    let w:=actualSplitSelectedLog hκ hm φ
    actualTripledSelectedPathDet hκ hm ω θ h t≠0↔
      actualTripledTransverseDet ω κ φ (actualTripledLogLower w) (actualTripledLogUpper w)≠0:=by
  dsimp only
  let φ:=actualSplitAffineAngles θ h t
  let w:=actualSplitSelectedLog hκ hm φ
  let z:=actualExpCartanLogPoint w
  let x:=actualTripledLogLower w
  let y:=actualTripledLogUpper w
  let Y:=actualPhysicalAngleFugacity (actualTripledMixedAngles φ)
  obtain ⟨S,L,V⟩:=actual_split_selected_log_spec hκ hm φ P
  have E:powered 3 Y=actualPhysicalAngleFugacity φ:=actual_tripled_mixed_powered_fugacities φ
  have X:quotientPoint 3 x=lowerTuple z:=actual_tripled_log_lower_power w
  have Z:quotientPoint 3 y=upperTuple z:=actual_tripled_log_upper_power w
  have R:∀i j,regular (powered 3 Y) ((y j/x i)^3):=by
    intro i j
    rw [div_pow,E,show y j^3=upperTuple z j from congrFun Z j,show x i^3=lowerTuple z i from congrFun X i]
    exact V.1.2.2.1.2.2 i j
  have U:solutions κ 1 (powered 3 Y) (quotientPoint 3 x) (quotientPoint 3 y):=by
    rw [E,X,Z];exact V.1.2.2.2
  have W:solutions (3*κ) 1 Y (spread (d:=3) ω x) (spread (d:=3) ω y):=
    (quotient_bethe_iff hω (by decide) κ 1 Y x y).mpr U
  change (actualTripledLiftedRationalJacobian ω κ φ w).det≠0↔_
  rw [actual_tripled_lifted_rational_jacobian_eq ω hω φ w V]
  have H:=original_ordinary_all_sheets hω (by decide) κ 1 Y x y (fun _=>Complex.exp_ne_zero _) R U
  rw [original_on_solutions W,E,X,Z] at H
  have A:(originalLogJacobian (3*κ:ℕ) Y (spread (d:=3) ω x) (spread (d:=3) ω y)).det=
      (3:ℂ)^(2*m)*actualTripledBaseJacobian κ φ z*actualTripledTransverseDet ω κ φ x y:=by
    let d0:DecidableEq (Fin m):=fun a b=>Classical.propDecidable (a=b)
    let d1:DecidableEq (Fin m):=instDecidableEqFin m
    let ds(d:DecidableEq (Fin m)):DecidableEq (Fin m⊕Fin m):=@instDecidableEqSum _ _ d d
    let dp(d:DecidableEq (Fin m)):DecidableEq ((Fin m×Fin 3)⊕(Fin m×Fin 3)):=
      @instDecidableEqSum _ _ (@instDecidableEqProd _ _ d (instDecidableEqFin 3)) (@instDecidableEqProd _ _ d (instDecidableEqFin 3))
    let F (a:DecidableEq ((Fin m×Fin 3)⊕(Fin m×Fin 3))) (b:DecidableEq (Fin m⊕Fin m)):Prop:=
      @Matrix.det _ a _ ℂ _ (originalLogJacobian (3*κ:ℕ) Y (spread (d:=3) ω x) (spread (d:=3) ω y))=
        (3:ℂ)^(2*m)*(@Matrix.det _ b _ ℂ _ (originalJacobian κ 1 (actualPhysicalAngleFugacity φ) (lowerTuple z) (upperTuple z)))*
          actualTripledTransverseDet ω κ φ x y
    have Q:F (dp d0) (ds d0):=by
      simpa only [F,dp,ds,d0,actualTripledTransverseDet,Y,Fintype.card_fin,Nat.cast_ofNat] using H
    exact (congrArg₂ F (Subsingleton.elim (dp d0) (dp d1)) (Subsingleton.elim (ds d0) (ds d1))).mp Q
  rw [A]
  have d:actualTripledBaseJacobian κ φ z≠0:=actual_tripled_base_det_nonzero φ z V
  constructor
  · intro a b;rw [b,mul_zero] at a;exact a rfl
  · exact fun h=>mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) d) h

theorem actual_analytic_segment_exception_countable (f:ℝ→ℂ)
    (A:AnalyticOnNhd ℝ f (Set.Icc 0 1))(nz:f 0≠0):
    (Set.Icc (0:ℝ) 1∩{t | f t=0}).Countable:=by
  let E:Set ℝ:=Set.Icc (0:ℝ) 1∩{t | f t=0}
  have D:IsDiscrete E:=by
    apply isDiscrete_iff_nhdsNE.mpr
    intro t ht
    rw [Filter.inf_principal_eq_bot]
    rcases (A t ht.1).eventually_eq_zero_or_eventually_ne_zero with Q|Q
    · exfalso
      apply nz
      have J:=A.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc ht.1 Q
      exact J (by simp)
    · filter_upwards [Q] with r hr
      exact fun M=>hr M.2
  exact (HereditarilyLindelofSpace.isLindelof E).countable_of_isDiscrete D

theorem actual_tripled_every_rank_generic_activation(hκ:0<κ)(ω:ℂ)(hω:IsPrimitiveRoot ω 3)
    (a:ℝ)(A:0<a)(B:a<Real.pi)(ψ:Fin 4→ℝ)(Q:actualSplitPhysicalAngles ψ):
    let θ:=actualPairedBaseAngles a
    let h:=ψ-θ
    ∃bad:Set ℝ,bad.Countable∧∀t∈Set.Icc (0:ℝ) 1,
      t∉bad→∀m:ℕ,∀hm:0<m,
        let φ:=actualSplitAffineAngles θ h t
        let w:=actualSplitSelectedLog hκ hm φ
        actualTripledTransverseDet ω κ φ (actualTripledLogLower w) (actualTripledLogUpper w)≠0:=by
  dsimp only
  let θ:=actualPairedBaseAngles a
  let h:=ψ-θ
  have P:actualSplitPhysicalAngles θ:=actual_paired_base_physical a A B
  have Bal:∑i:Fin 4,h i=0:=by
    unfold h
    simp only [Pi.sub_apply,sum_sub_distrib,P.2,Q.2,sub_self]
  let F(n:ℕ):ℝ→ℂ:=actualTripledSelectedPathDet hκ (Nat.succ_pos n) ω θ h
  have Ana(n:ℕ):AnalyticOnNhd ℝ (F n) (Set.Icc 0 1):=by
    intro t T
    exact actual_tripled_selected_path_det_analytic_at hκ (Nat.succ_pos n) ω hω θ h Bal t
      (actual_split_affine_segment_physical θ ψ P Q t T)
  have Nz(n:ℕ):F n 0≠0:=by
    let φ:=actualSplitAffineAngles θ h 0
    have E:φ=θ:=by funext i;simp [φ,actualSplitAffineAngles]
    have P':actualSplitPhysicalAngles φ:=by rw [E];exact P
    apply (actual_tripled_selected_det_activation_iff hκ (Nat.succ_pos n) ω hω θ h 0 P').mpr
    change actualTripledTransverseDet ω κ φ
      (actualTripledLogLower (actualSplitSelectedLog hκ (Nat.succ_pos n) φ))
      (actualTripledLogUpper (actualSplitSelectedLog hκ (Nat.succ_pos n) φ))≠0
    rw [E]
    let w:=actualSplitSelectedLog hκ (Nat.succ_pos n) θ
    obtain ⟨S,L,V⟩:=actual_split_selected_log_spec hκ (Nat.succ_pos n) θ P
    rw [actual_tripled_paired_transverse_exact ω hω a (actualExpCartanLogPoint w) V _ _
      (actual_tripled_log_lower_power w) (actual_tripled_log_upper_power w)]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (actual_tripled_base_det_nonzero θ _ V))
  let bad:=⋃n:ℕ,(Set.Icc (0:ℝ) 1∩{t | F n t=0})
  have cbad:bad.Countable:=Set.countable_iUnion fun n=>actual_analytic_segment_exception_countable (F n) (Ana n) (Nz n)
  refine ⟨bad,cbad,?_⟩
  intro t T H m hm
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
  have Fne:F n t≠0:=fun E=>H (Set.mem_iUnion.mpr ⟨n,T,E⟩)
  exact (actual_tripled_selected_det_activation_iff hκ (Nat.succ_pos n) ω hω θ h t
    (actual_split_affine_segment_physical θ ψ P Q t T)).mp Fne

#print axioms actual_tripled_every_rank_generic_activation
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
