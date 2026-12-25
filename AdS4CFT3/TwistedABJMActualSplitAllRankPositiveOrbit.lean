import AdS4CFT3.TwistedABJMActualSplitAllRankBetheExistence
import AdS4CFT3.TwistedABJMActualSplitNaturalAntiCenterPositive

/-! # A genuine positive original handle at every rank and positive split

The exact all-rank split variational Bethe existence theorem
gives the original active root with triangular contiguous
integer rows. Its actual natural phase chart and the proven
all anti-center-fixed universal sign theorem imply a strictly
positive original genus-three handle. Exact global label
injectivity and physical Weyl-center correspondence establish
one physical Weyl-center orbit of the actual triangular
label class. Thus this is an actual nonempty positive saddle
sector for all balanced positive split angles and positive
N,k at τ=1, not a hypothetical selected sequence.
Other true label classes and mixed/wall cancellations are
not removed by this result.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

theorem actual_angle_fugacity_balance(θ:Fin 4→ℝ)(Bal:∑a:Fin 4,θ a=2*Real.pi):
    balanced (actualPhysicalAngleFugacity θ):=by
  unfold balanced actualPhysicalAngleFugacity
  rw [←Complex.exp_sum,←Finset.mul_sum,←Complex.ofReal_sum,Bal]
  push_cast
  rw [show I*(2*(Real.pi:ℂ))=(2:ℂ)*(Real.pi:ℂ)*I by ring,Complex.exp_two_pi_mul_I]

theorem actual_split_all_rank_positive_triangular_orbit(hk:0<k)(hN:0<N)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi):
    ∃w:CoeffPoint N,actualSplitCartanStrip θ w∧actualSplitIntegerLabel k 0 θ w (actualTriangularPhaseLabels N)∧
      ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w)∧
      (∃p:ℝ,0<p∧handleElement k 1 (actualPhysicalAngleFugacity θ)
        (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))=(p:ℂ))∧
      (∀v:CoeffPoint N,actualSplitCartanStrip θ v→
        actualSplitIntegerLabel k 0 θ v (actualTriangularPhaseLabels N)→v=w):=by
  obtain ⟨x,δ,D,Mean,L,V⟩:=actual_split_all_rank_active_bethe hk hN θ P Bal
  let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
  let n:=actualTriangularPhaseLabels N
  have S:=actual_split_paired_cartan_in_strip k θ x δ D
  refine ⟨w,S,L,V,?_,?_⟩
  · apply actual_split_contiguous_original_handle_positive θ P Bal (actual_angle_fugacity_balance θ Bal)
      hk ⟨0,hN⟩ w S V n L (-(N:ℤ)) (-(N:ℤ)) (Equiv.refl _) Fin.revPerm
    · intro i
      change (i.val:ℤ)-(N:ℤ)=-(N:ℤ)+(i.val:ℤ)
      ring
    · intro j
      change -((Fin.rev j).val:ℤ)-1=-(N:ℤ)+(j.val:ℤ)
      have H:=j.isLt
      simp only [Fin.val_rev]
      omega
  · intro v T M
    exact actual_split_cartan_rows_injective θ P Bal hk 0 T S (funext fun u=>(M u).trans (L u).symm)

#print axioms actual_split_all_rank_positive_triangular_orbit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
