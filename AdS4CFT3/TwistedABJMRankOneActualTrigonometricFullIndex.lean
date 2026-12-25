import AdS4CFT3.TwistedABJMRankOneActualTrigonometricWeight
/-! # Explicit finite real sine-product sum for the physical abelian index

At relative topological fugacity τ=e^(2πiu) of finite order
and integer-independent positive principal chemical angles,
all k relative gauge roots are matter regular. Parameterize
them exactly by t_j=(j-u)/k, j=0,...,k−1, with all center lifts
already counted by the exact prefactor k. The final
physical full index is a finite real signed sine-product
sum at arbitrary genus and balanced integral magnetic flux.
The statement includes the physical τ=1 case; no numerical
root search, saddle selection, implicit phase, or omitted
center multiplicity is involved. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

theorem rank_one_relative_angle_nonzero(t:ℝ):rankOneRelativeAngle t≠0:=Complex.exp_ne_zero _

theorem rank_one_relative_angle_add(s t:ℝ):
    rankOneRelativeAngle (s+t)=rankOneRelativeAngle s*rankOneRelativeAngle t:=by
  unfold rankOneRelativeAngle
  rw [←Complex.exp_add]
  push_cast;congr 1;ring

theorem rank_one_relative_angle_neg(t:ℝ):
    rankOneRelativeAngle (-t)=(rankOneRelativeAngle t)⁻¹:=by
  unfold rankOneRelativeAngle
  rw [←Complex.exp_neg];push_cast;congr 1;ring

theorem rank_one_relative_angle_nat_pow(t:ℝ)(k:ℕ):
    (rankOneRelativeAngle t)^k=rankOneRelativeAngle ((k:ℝ)*t):=by
  unfold rankOneRelativeAngle
  rw [←Complex.exp_nat_mul]
  push_cast;congr 1;ring

theorem rank_one_relative_angle_nat_integer(j:ℕ):rankOneRelativeAngle (j:ℝ)=1:=by
  rw [show (j:ℝ)=(j:ℝ)*(1:ℝ) from (mul_one _).symm,←rank_one_relative_angle_nat_pow]
  have E:rankOneRelativeAngle 1=1:=by
    unfold rankOneRelativeAngle
    push_cast
    rw [mul_one,Complex.exp_two_pi_mul_I]
  rw [E,one_pow]

theorem rank_one_relative_angle_primitive(k:ℕ)(hk:0<k):
    IsPrimitiveRoot (rankOneRelativeAngle (1/(k:ℝ))) k:=by
  have E:rankOneRelativeAngle (1/(k:ℝ))=Complex.exp (2*(Real.pi:ℂ)*I/k):=by
    unfold rankOneRelativeAngle
    push_cast
    congr 1
    ring
  rw [E]
  exact Complex.isPrimitiveRoot_exp k hk.ne'

def rankOnePhaseRatioAngle(k:ℕ)(u:ℝ)(j:Fin k):ℝ:=((j.val:ℝ)-u)/(k:ℝ)

theorem rank_one_phase_ratio_root(k:ℕ)(hk:0<k)(u:ℝ)(j:Fin k):
    rankOneRelativeAngle u*(rankOneRelativeAngle (rankOnePhaseRatioAngle k u j))^k=1:=by
  rw [rank_one_relative_angle_nat_pow]
  have nk:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  have E:(k:ℝ)*rankOnePhaseRatioAngle k u j=(j.val:ℝ)-u:=by
    unfold rankOnePhaseRatioAngle;field_simp [nk]
  rw [E,sub_eq_add_neg,rank_one_relative_angle_add,rank_one_relative_angle_nat_integer,one_mul,
    rank_one_relative_angle_neg,mul_inv_cancel₀ (rank_one_relative_angle_nonzero u)]

theorem rank_one_phase_ratio_as_center_power(k:ℕ)(hk:0<k)(u:ℝ)(j:Fin k):
    rankOneRelativeAngle (rankOnePhaseRatioAngle k u j)=
      rankOneRelativeAngle (-u/(k:ℝ))*(rankOneRelativeAngle (1/(k:ℝ)))^j.val:=by
  rw [rank_one_relative_angle_nat_pow,←rank_one_relative_angle_add]
  congr 1
  unfold rankOnePhaseRatioAngle
  ring

theorem rank_one_phase_ratio_injective(k:ℕ)(hk:0<k)(u:ℝ):
    Function.Injective (fun j:Fin k=>rankOneRelativeAngle (rankOnePhaseRatioAngle k u j)):=by
  intro i j E
  change rankOneRelativeAngle (rankOnePhaseRatioAngle k u i)=rankOneRelativeAngle (rankOnePhaseRatioAngle k u j) at E
  rw [rank_one_phase_ratio_as_center_power k hk u i,rank_one_phase_ratio_as_center_power k hk u j] at E
  exact Fin.ext ((rank_one_relative_angle_primitive k hk).pow_inj i.isLt j.isLt
    (mul_left_cancel₀ (rank_one_relative_angle_nonzero (-u/(k:ℝ))) E))

def rankOnePhysicalPhaseLabel {θ:Angles}(P:principalAngles θ)(I:integerIndependent θ)
    {k m:ℕ}(hk:0<k)(hm:0<m)(u:ℝ)(T:(rankOneRelativeAngle u)^m=1)(j:Fin k):
    ↥(rankOneRegularRatioFinset k (rankOneRelativeAngle u) (phaseFugacity θ)):=
  ⟨rankOneRelativeAngle (rankOnePhaseRatioAngle k u j),
    (rank_one_regular_ratio_mem_iff hk (rank_one_relative_angle_nonzero u) _ _).mpr
      ⟨principal_generic_rank_one_all_ratios_regular P I hk hm T (rank_one_phase_ratio_root k hk u j),
        rank_one_phase_ratio_root k hk u j⟩⟩

theorem rank_one_physical_phase_label_bijective {θ:Angles}(P:principalAngles θ)(I:integerIndependent θ)
    {k m:ℕ}(hk:0<k)(hm:0<m)(u:ℝ)(T:(rankOneRelativeAngle u)^m=1):
    Function.Bijective (rankOnePhysicalPhaseLabel P I hk hm u T):=by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j E
    exact rank_one_phase_ratio_injective k hk u (congrArg Subtype.val E)
  · rw [Fintype.card_fin,Fintype.card_coe,principal_generic_rank_one_ratio_finset P I hk hm T]
    have w:=Complex.isPrimitiveRoot_exp k hk.ne'
    rw [nthRootsFinset_def,Multiset.toFinset_card_of_nodup (w.nthRoots_nodup (inv_ne_zero (rank_one_relative_angle_nonzero u))),
      w.card_nthRoots,if_pos (IsAlgClosed.exists_pow_nat_eq _ hk)]

def rankOnePhysicalPhaseEquiv {θ:Angles}(P:principalAngles θ)(I:integerIndependent θ)
    {k m:ℕ}(hk:0<k)(hm:0<m)(u:ℝ)(T:(rankOneRelativeAngle u)^m=1):
    Fin k≃↥(rankOneRegularRatioFinset k (rankOneRelativeAngle u) (phaseFugacity θ)):=
  Equiv.ofBijective _ (rank_one_physical_phase_label_bijective P I hk hm u T)

theorem principal_generic_rank_one_full_index_explicit_sine_sum
    {θ:Angles}(P:principalAngles θ)(I:integerIndependent θ)
    {k m:ℕ}(hk:0<k)(hm:0<m)(u:ℝ)(T:(rankOneRelativeAngle u)^m=1)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    originalActiveAllGenusIndex g n Bn 1 k (rankOneRelativeAngle u)
      (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) (principalHalfFugacity θ)=
      (((k:ℝ)*∑j:Fin k,rankOneRealTrigonometricWeight g n k θ (rankOnePhaseRatioAngle k u j):ℝ):ℂ):=by
  rw [rank_one_complete_original_index_ratio_sum hk (rank_one_relative_angle_nonzero u)
    (phaseFugacity_nonzero θ) (phaseFugacity_balanced P)]
  let e:=rankOnePhysicalPhaseEquiv P I hk hm u T
  rw [←Equiv.sum_comp e (fun r=>rankOneRatioOrbitalWeight g n k (principalHalfFugacity θ) r.val)]
  change (k:ℂ)*∑j:Fin k,rankOneRatioOrbitalWeight g n k (principalHalfFugacity θ)
      (rankOneRelativeAngle (rankOnePhaseRatioAngle k u j))=_
  simp_rw [rank_one_actual_ratio_weight_trigonometric g n Bn k θ]
  push_cast
  rfl

#print axioms rank_one_physical_phase_label_bijective
#print axioms principal_generic_rank_one_full_index_explicit_sine_sum
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
