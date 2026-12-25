import AdS4CFT3.TwistedABJMRankOneUniversalRootMoments
import AdS4CFT3.TwistedABJMRankOneExactChiralSupportCount
import AdS4CFT3.TwistedABJMHalfTurnPrincipalFlavorParity
/-! # Complete abelian universal index phase cancellation in the physical chamber

At the central positive principal point θ=(1/8,3/8,1/8,3/8),
the two actual lower and upper flavor sums coincide and
square to -2. For every positive odd level k>2 and τ=1,
all relative roots are physically regular: each forbidden
ratio has fourth power -1 whereas any root of r^k=1 has
fourth-power kth power 1. The full genuine active spectrum
therefore has k² distinct Weyl orbits, each with nonzero
universal genus-three weight. Nevertheless the exact
complete signed genus-three index is identically zero.

This is a physical principal chamber rank-one cancellation,
not a consequence of empty support, zero single-orbit
handle, or the even-genus paired-flux parity. It makes no
claim about fixed-genus large-rank cancellation. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def abelianUniversalCancellationAngles:Angles:=![1/8,3/8,1/8,3/8]

theorem abelian_universal_cancellation_principal:
    principalAngles abelianUniversalCancellationAngles:=by
  refine ⟨?_,?_⟩
  · intro a;fin_cases a <;>norm_num [abelianUniversalCancellationAngles]
  · norm_num [abelianUniversalCancellationAngles,Fin.sum_univ_four]

theorem abelian_universal_cancellation_angles_central:
    ∀a,abelianUniversalCancellationAngles a<1/2:=by
  intro a;fin_cases a <;>norm_num [abelianUniversalCancellationAngles]

theorem rank_one_relative_angle_quarter:rankOneRelativeAngle (1/4)=I:=by
  unfold rankOneRelativeAngle
  rw [show ((2*Real.pi*(1/4):ℝ):ℂ)*I=(Real.pi:ℂ)/2*I by push_cast;ring,
    Complex.exp_pi_div_two_mul_I]

theorem rank_one_eighth_phase_square:rankOneRelativeAngle (1/8)^2=I:=by
  rw [rank_one_relative_angle_nat_pow,show ((2:ℕ):ℝ)*(1/8)=1/4 by norm_num,
    rank_one_relative_angle_quarter]

theorem rank_one_three_eighth_phase:
    rankOneRelativeAngle (3/8)=I*rankOneRelativeAngle (1/8):=by
  rw [show (3/8:ℝ)=1/4+1/8 by norm_num,rank_one_relative_angle_add,rank_one_relative_angle_quarter]

theorem abelian_universal_cancellation_flavor_fourth_negative:
    ∀a,(phaseFugacity abelianUniversalCancellationAngles a)^4= -1:=by
  have E:rankOneRelativeAngle (1/8)^4= -1:=by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,rank_one_eighth_phase_square,Complex.I_sq]
  have F:rankOneRelativeAngle (3/8)^4= -1:=by
    rw [rank_one_three_eighth_phase,mul_pow,E,show I^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num,one_mul]
  intro a
  rw [phase_fugacity_eq_relative_angle]
  fin_cases a
  · change rankOneRelativeAngle (1/8)^4= -1;exact E
  · change rankOneRelativeAngle (3/8)^4= -1;exact F
  · change rankOneRelativeAngle (1/8)^4= -1;exact E
  · change rankOneRelativeAngle (3/8)^4= -1;exact F

theorem abelian_universal_cancellation_flavor_product:
    (phaseFugacity abelianUniversalCancellationAngles 0+phaseFugacity abelianUniversalCancellationAngles 1)*
      (phaseFugacity abelianUniversalCancellationAngles 2+phaseFugacity abelianUniversalCancellationAngles 3)= -2:=by
  simp only [phase_fugacity_eq_relative_angle]
  change (rankOneRelativeAngle (1/8)+rankOneRelativeAngle (3/8))*
    (rankOneRelativeAngle (1/8)+rankOneRelativeAngle (3/8))= -2
  rw [rank_one_three_eighth_phase]
  calc
    _=rankOneRelativeAngle (1/8)^2*(1+I)^2:=by ring
    _=I*(1+I)^2:=by rw [rank_one_eighth_phase_square]
    _= -2:=by linear_combination (I+2)*Complex.I_sq

theorem abelian_odd_level_fourth_negative_no_root {z:ℂ}{k:ℕ}(A:z^4= -1)(K:Odd k):z^k≠1:=by
  intro E
  have Q:(z^k)^4=(z^4)^k:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [E,A,one_pow,K.neg_one_pow] at Q
  exact (by norm_num: (1:ℂ)≠ -1) Q

theorem abelian_universal_cancellation_forbidden_nonresonance {k:ℕ}(K:Odd k):
    (1:ℂ)*(phaseFugacity abelianUniversalCancellationAngles 0)^k≠1 ∧
    (1:ℂ)*(phaseFugacity abelianUniversalCancellationAngles 1)^k≠1 ∧
    (1:ℂ)*((phaseFugacity abelianUniversalCancellationAngles 2)⁻¹)^k≠1 ∧
    (1:ℂ)*((phaseFugacity abelianUniversalCancellationAngles 3)⁻¹)^k≠1:=by
  simp only [one_mul]
  refine ⟨abelian_odd_level_fourth_negative_no_root (abelian_universal_cancellation_flavor_fourth_negative 0) K,
    abelian_odd_level_fourth_negative_no_root (abelian_universal_cancellation_flavor_fourth_negative 1) K,?_,?_⟩
  · apply abelian_odd_level_fourth_negative_no_root _ K
    rw [inv_pow,abelian_universal_cancellation_flavor_fourth_negative 2];norm_num
  · apply abelian_odd_level_fourth_negative_no_root _ K
    rw [inv_pow,abelian_universal_cancellation_flavor_fourth_negative 3];norm_num

theorem abelian_universal_cancellation_complete_support {k:ℕ}(hk:0<k)(K:Odd k):
    Nat.card (Quotient (activeWeylSetoid 1 k 1 (phaseFugacity abelianUniversalCancellationAngles)))=k^2:=by
  have ⟨A,B,C,D⟩:=abelian_universal_cancellation_forbidden_nonresonance K
  rw [rank_one_exact_original_support_count hk one_ne_zero (phaseFugacity_nonzero _) (phaseFugacity_balanced abelian_universal_cancellation_principal),
    rank_one_resonance_candidates_empty A B C D,card_empty,Nat.sub_zero,pow_two]

theorem abelian_universal_actual_complete_signed_cancellation {k:ℕ}(hk:2<k):
    originalActiveAllGenusIndex 3 universalThreePhysicalFlux universal_three_physical_flux_balanced 1 k 1
      (phaseFugacity_nonzero abelianUniversalCancellationAngles)
      (phaseFugacity_balanced abelian_universal_cancellation_principal)
      (principalHalfFugacity abelianUniversalCancellationAngles)=0:=by
  rw [rank_one_universal_index_large_level_exact hk one_ne_zero _ _
    (principal_half_fugacity_valid abelian_universal_cancellation_principal),
    abelian_universal_cancellation_flavor_product]
  ring

theorem abelian_universal_actual_cancellation_all_nonzero_orbits {k:ℕ}(hk:2<k)(K:Odd k):
    let θ:=abelianUniversalCancellationAngles
    let ny:=phaseFugacity_nonzero θ
    let B:=phaseFugacity_balanced abelian_universal_cancellation_principal
    let H:=principalHalfFugacity θ
    Nat.card (Quotient (activeWeylSetoid 1 k 1 (phaseFugacity θ)))=k^2 ∧
      originalActiveAllGenusIndex 3 universalThreePhysicalFlux universal_three_physical_flux_balanced 1 k 1 ny B H=0 ∧
      ∀o:Quotient (activeWeylSetoid 1 k 1 (phaseFugacity θ)),
        physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced ny B H o≠0:=by
  dsimp only
  refine ⟨abelian_universal_cancellation_complete_support (by omega) K,
    abelian_universal_actual_complete_signed_cancellation hk,?_⟩
  intro o
  refine Quotient.inductionOn o ?_
  intro z
  exact actual_active_integer_flux_weight_nonzero 3 universalThreePhysicalFlux
    (principal_half_fugacity_valid abelian_universal_cancellation_principal) z.property

#print axioms abelian_universal_cancellation_complete_support
#print axioms abelian_universal_actual_cancellation_all_nonzero_orbits
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
