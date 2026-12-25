import AdS4CFT3.TwistedABJMRankOneActualTrigonometricFullIndex
/-! # Exact physical abelian sine sum whenever its k ratio roots are regular

The previous generic principal result used integer independence
and finite-order τ only to show that all k phase roots are
matter regular. The actual localization formula itself requires
neither arithmetic condition. Here label the k distinct unit
relative ratio roots by their explicit angles; assume their
actual matter regularity and use the exact finite cardinal bound
to show these labels exhaust the entire physical ratio fiber.
This permits special physical parameter slices with exact
interference, rather than excluding them by genericity. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

def rankOneAllRegularPhaseLabel {Y:Flavors}{k:ℕ}(hk:0<k)(u:ℝ)
    (R:∀j:Fin k,regular Y (rankOneRelativeAngle (rankOnePhaseRatioAngle k u j)))(j:Fin k):
    ↥(rankOneRegularRatioFinset k (rankOneRelativeAngle u) Y):=
  ⟨rankOneRelativeAngle (rankOnePhaseRatioAngle k u j),
    (rank_one_regular_ratio_mem_iff hk (rank_one_relative_angle_nonzero u) _ _).mpr
      ⟨R j,rank_one_phase_ratio_root k hk u j⟩⟩

theorem rank_one_all_regular_phase_label_injective {Y:Flavors}{k:ℕ}(hk:0<k)(u:ℝ)
    (R:∀j:Fin k,regular Y (rankOneRelativeAngle (rankOnePhaseRatioAngle k u j))):
    Function.Injective (rankOneAllRegularPhaseLabel hk u R):=by
  intro i j E
  exact rank_one_phase_ratio_injective k hk u (congrArg Subtype.val E)

theorem rank_one_all_regular_phase_label_bijective {Y:Flavors}{k:ℕ}(hk:0<k)(u:ℝ)
    (R:∀j:Fin k,regular Y (rankOneRelativeAngle (rankOnePhaseRatioAngle k u j))):
    Function.Bijective (rankOneAllRegularPhaseLabel hk u R):=by
  have Inj:=rank_one_all_regular_phase_label_injective hk u R
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨Inj,?_⟩
  have LO:=Fintype.card_le_of_injective _ Inj
  have HI:(rankOneRegularRatioFinset k (rankOneRelativeAngle u) Y).card≤k:=by
    unfold rankOneRegularRatioFinset
    calc
      _≤(nthRootsFinset k (rankOneRelativeAngle u)⁻¹).card:=card_filter_le _ _
      _=_:=by
        have w:=Complex.isPrimitiveRoot_exp k hk.ne'
        rw [nthRootsFinset_def,Multiset.toFinset_card_of_nodup (w.nthRoots_nodup (inv_ne_zero (rank_one_relative_angle_nonzero u))),
          w.card_nthRoots,if_pos (IsAlgClosed.exists_pow_nat_eq _ hk)]
  rw [Fintype.card_fin,Fintype.card_coe] at LO ⊢
  exact le_antisymm LO HI

def rankOneAllRegularPhaseEquiv {Y:Flavors}{k:ℕ}(hk:0<k)(u:ℝ)
    (R:∀j:Fin k,regular Y (rankOneRelativeAngle (rankOnePhaseRatioAngle k u j))):
    Fin k≃↥(rankOneRegularRatioFinset k (rankOneRelativeAngle u) Y):=
  Equiv.ofBijective _ (rank_one_all_regular_phase_label_bijective hk u R)

theorem principal_rank_one_actual_full_sine_sum_of_regular_phases
    {θ:Angles}(P:principalAngles θ){k:ℕ}(hk:0<k)(u:ℝ)
    (R:∀j:Fin k,regular (phaseFugacity θ) (rankOneRelativeAngle (rankOnePhaseRatioAngle k u j)))
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    originalActiveAllGenusIndex g n Bn 1 k (rankOneRelativeAngle u)
      (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) (principalHalfFugacity θ)=
      (((k:ℝ)*∑j:Fin k,rankOneRealTrigonometricWeight g n k θ (rankOnePhaseRatioAngle k u j):ℝ):ℂ):=by
  rw [rank_one_complete_original_index_ratio_sum hk (rank_one_relative_angle_nonzero u)
    (phaseFugacity_nonzero θ) (phaseFugacity_balanced P)]
  let e:=rankOneAllRegularPhaseEquiv hk u R
  rw [←Equiv.sum_comp e (fun r=>rankOneRatioOrbitalWeight g n k (principalHalfFugacity θ) r.val)]
  change (k:ℂ)*∑j:Fin k,rankOneRatioOrbitalWeight g n k (principalHalfFugacity θ)
      (rankOneRelativeAngle (rankOnePhaseRatioAngle k u j))=_
  simp_rw [rank_one_actual_ratio_weight_trigonometric g n Bn k θ]
  push_cast
  rfl

#print axioms rank_one_all_regular_phase_label_bijective
#print axioms principal_rank_one_actual_full_sine_sum_of_regular_phases
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
