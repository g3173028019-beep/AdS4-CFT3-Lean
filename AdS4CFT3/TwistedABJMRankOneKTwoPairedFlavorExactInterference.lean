import AdS4CFT3.TwistedABJMRankOneActualRegularRatioSineSum
import AdS4CFT3.TwistedABJMHalfTurnPrincipalFlavorParity
/-! # A genuine complete signed-index cancellation at finite rank

Take N=1,k=2,τ=1, with positive principal angles
θ=(α,β,1/2−α,1/2−β), 0<α,β<1/2. All two relative
ratios r=1,-1 are absolutely matter regular because a,b
are strictly in the upper unit semicircle. The finite
phase sum includes both ratios and exactly two center
lifts per ratio. For paired flux n₂=n₀,n₃=n₁, the sine
products are exchanged in the two relative sectors with
EXACT signed factor (-1)^(g−1). The full physical signed
index equals 2(1+(-1)^(g−1)) times the weight at r=1.
Thus for every even genus the entire original active sum
vanishes although each ordinary orbital weight is nonzero.
This is an actual finite-rank phase-loss example, not a
large-N cancellation claim or a statement on generic
principal couplings. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem half_turn_k_two_all_ratio_phases_regular {α β:ℝ}(A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2):
    ∀j:Fin 2,regular (phaseFugacity (halfTurnPrincipalAngles α β)) (rankOneRelativeAngle (rankOnePhaseRatioAngle 2 0 j)):=by
  rw [half_turn_principal_flavor_eq]
  intro j
  apply half_turn_flavor_real_ratio_regular (rank_one_relative_angle_upper_halfplane A A') (rank_one_relative_angle_upper_halfplane B B')
  fin_cases j
  · have E:rankOnePhaseRatioAngle 2 0 (0:Fin 2)=0:=by norm_num [rankOnePhaseRatioAngle]
    rw [E,rank_one_relative_angle_zero,Complex.one_im]
  · have E:rankOnePhaseRatioAngle 2 0 (1:Fin 2)=1/2:=by norm_num [rankOnePhaseRatioAngle]
    rw [E,rank_one_relative_angle_half,Complex.neg_im,Complex.one_im,neg_zero]

theorem half_turn_principal_sine_shift(α β:ℝ):
    let θ:=halfTurnPrincipalAngles α β
    Real.sin (rankOneChiralSineArgument θ (1/2) 0)= -Real.sin (rankOneChiralSineArgument θ 0 2)∧
    Real.sin (rankOneChiralSineArgument θ (1/2) 1)= -Real.sin (rankOneChiralSineArgument θ 0 3)∧
    Real.sin (rankOneChiralSineArgument θ (1/2) 2)=Real.sin (rankOneChiralSineArgument θ 0 0)∧
    Real.sin (rankOneChiralSineArgument θ (1/2) 3)=Real.sin (rankOneChiralSineArgument θ 0 1):=by
  dsimp only
  norm_num [rankOneChiralSineArgument,halfTurnPrincipalAngles]
  constructor
  · rw [show Real.pi*(α-1/2)=-(Real.pi*(1/2-α)) by ring,Real.sin_neg]
  · constructor
    · rw [show Real.pi*(β-1/2)=-(Real.pi*(1/2-β)) by ring,Real.sin_neg]
    · constructor
      · rw [show Real.pi*(1/2-α+1/2)=Real.pi-Real.pi*α by ring,Real.sin_pi_sub]
      · rw [show Real.pi*(1/2-β+1/2)=Real.pi-Real.pi*β by ring,Real.sin_pi_sub]

theorem half_turn_paired_flux_sine_weight_interference(α β:ℝ)(g:ℕ)(n:Fin 4→ℤ)
    (Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1):
    let θ:=halfTurnPrincipalAngles α β
    rankOneRealTrigonometricWeight g n 2 θ (1/2)=
      (-1:ℝ)^((g:ℤ)-1)*rankOneRealTrigonometricWeight g n 2 θ 0:=by
  dsimp only
  let θ:=halfTurnPrincipalAngles α β
  obtain ⟨A0,A1,A2,A3⟩:=half_turn_principal_sine_shift α β
  rw [Fin.sum_univ_four,E2,E3] at Bn
  have Sum:(g:ℤ)-1+n 0+((g:ℤ)-1+n 1)=(g:ℤ)-1:=by omega
  let e0:ℤ:=(g:ℤ)-1+n 0
  let e1:ℤ:=(g:ℤ)-1+n 1
  let s(i:Fin 4):ℝ:=2*Real.sin (rankOneChiralSineArgument θ 0 i)
  let K:ℝ:=((2:ℝ)^2)^((g:ℤ)-1)*(-1:ℝ)^(1-(g:ℤ))
  unfold rankOneRealTrigonometricWeight
  rw [Fin.prod_univ_four,Fin.prod_univ_four,A0,A1,A2,A3,E2,E3]
  change K*((2*(-Real.sin (rankOneChiralSineArgument θ 0 2)))^e0*
    (2*(-Real.sin (rankOneChiralSineArgument θ 0 3)))^e1*(s 0)^e0*(s 1)^e1)=
      (-1:ℝ)^((g:ℤ)-1)*(K*((s 0)^e0*(s 1)^e1*(s 2)^e0*(s 3)^e1))
  rw [show 2*(-Real.sin (rankOneChiralSineArgument θ 0 2))=(-1)*s 2 by unfold s;ring,
    show 2*(-Real.sin (rankOneChiralSineArgument θ 0 3))=(-1)*s 3 by unfold s;ring,mul_zpow,mul_zpow]
  have F:(-1:ℝ)^e0*(-1:ℝ)^e1=(-1:ℝ)^((g:ℤ)-1):=by
    rw [←zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
    exact congrArg (fun d:ℤ=>(-1:ℝ)^d) Sum
  calc
    _=(((-1:ℝ)^e0)*((-1:ℝ)^e1))*(K*((s 0)^e0*(s 1)^e1*(s 2)^e0*(s 3)^e1)):=by ring
    _=_:=by rw [F]

theorem half_turn_rank_one_k_two_exact_interference {α β:ℝ}(A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1):
    let θ:=halfTurnPrincipalAngles α β
    let P:=half_turn_principal_angles A A' B B'
    originalActiveAllGenusIndex g n Bn 1 2 1 (phaseFugacity_nonzero θ)
      (phaseFugacity_balanced P) (principalHalfFugacity θ)=
      ((2*(1+(-1:ℝ)^((g:ℤ)-1))*rankOneRealTrigonometricWeight g n 2 θ 0:ℝ):ℂ):=by
  dsimp only
  have F:=principal_rank_one_actual_full_sine_sum_of_regular_phases (half_turn_principal_angles A A' B B')
    (by decide:0<2) 0 (half_turn_k_two_all_ratio_phases_regular A A' B B') g n Bn
  rw [rank_one_relative_angle_zero,Fin.sum_univ_two] at F
  have E0:rankOnePhaseRatioAngle 2 0 (0:Fin 2)=0:=by norm_num [rankOnePhaseRatioAngle]
  have E1:rankOnePhaseRatioAngle 2 0 (1:Fin 2)=1/2:=by norm_num [rankOnePhaseRatioAngle]
  rw [E0,E1,half_turn_paired_flux_sine_weight_interference α β g n Bn E2 E3] at F
  rw [F]
  push_cast;ring

theorem half_turn_rank_one_k_two_even_genus_actual_index_zero {α β:ℝ}(A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2)
    (g:ℕ)(Ge:Even g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1):
    let θ:=halfTurnPrincipalAngles α β
    let P:=half_turn_principal_angles A A' B B'
    originalActiveAllGenusIndex g n Bn 1 2 1 (phaseFugacity_nonzero θ)
      (phaseFugacity_balanced P) (principalHalfFugacity θ)=0:=by
  dsimp only
  rw [half_turn_rank_one_k_two_exact_interference A A' B B' g n Bn E2 E3]
  obtain ⟨m,M⟩:=Ge
  have D:(g:ℤ)-1=2*((m:ℤ)-1)+1:=by omega
  rw [D,zpow_add₀ (neg_ne_zero.mpr one_ne_zero),zpow_mul]
  norm_num

#print axioms half_turn_rank_one_k_two_exact_interference
#print axioms half_turn_rank_one_k_two_even_genus_actual_index_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
