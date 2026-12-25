import AdS4CFT3.TwistedABJMHalfTurnPairedInversionAllGenusWeights
import AdS4CFT3.TwistedABJMRankOneEvenLevelPairedFluxCancellation
import AdS4CFT3.TwistedABJMRankOneActualTrigonometricFullIndex
import AdS4CFT3.TwistedABJMActualSignedPressureRemainingConditions
/-! # A genuinely populated physical principal-angle phase-cancellation family

The paired analytic flavor and half-lift data are realized
by positive principal angles (α,β,1/2−α,1/2−β), 0<α,β<1/2.
Thus the exact even-level/even-genus paired-flux cancellation
applies to the standard physical principal localization lift.
At τ=1 the relative root r=1 is always regular. The full
original active spectrum therefore has nonzero absolute budget,
not an empty sum. For every positive even k and even genus,
its exact signed index is zero and the phase deficit equals
the entire positive absolute budget. This supplies an explicit
finite-rank obstruction to inferring phase coherence from
reality, center alignment or support count alone. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def halfTurnPrincipalAngles(α β:ℝ):Angles:=![α,β,1/2-α,1/2-β]

theorem half_turn_principal_angles {α β:ℝ}(A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2):
    principalAngles (halfTurnPrincipalAngles α β):=by
  refine ⟨?_,?_⟩
  · intro i;fin_cases i <;>simp [halfTurnPrincipalAngles] <;>linarith
  · rw [Fin.sum_univ_four]
    simp [halfTurnPrincipalAngles]
    ring

theorem phase_fugacity_eq_relative_angle(θ:Angles)(a:Fin 4):
    phaseFugacity θ a=rankOneRelativeAngle (θ a):=by
  unfold phaseFugacity rankOneRelativeAngle
  push_cast;congr 1;ring

theorem rank_one_relative_angle_zero:rankOneRelativeAngle 0=1:=by simp [rankOneRelativeAngle]

theorem rank_one_relative_angle_half:rankOneRelativeAngle (1/2)=-1:=by
  unfold rankOneRelativeAngle
  rw [show ((2*Real.pi*(1/2):ℝ):ℂ)*I=(Real.pi:ℂ)*I by push_cast;ring,Complex.exp_pi_mul_I]

theorem half_turn_principal_flavor_eq(α β:ℝ):
    phaseFugacity (halfTurnPrincipalAngles α β)=halfTurnFlavor (rankOneRelativeAngle α) (rankOneRelativeAngle β):=by
  have HH:rankOneRelativeAngle (2⁻¹:ℝ)= -1:=by simpa [one_div] using rank_one_relative_angle_half
  funext i
  rw [phase_fugacity_eq_relative_angle]
  fin_cases i <;>simp [halfTurnPrincipalAngles,halfTurnFlavor]
  · rw [sub_eq_add_neg,rank_one_relative_angle_add,rank_one_relative_angle_neg,HH,neg_one_mul]
  · rw [sub_eq_add_neg,rank_one_relative_angle_add,rank_one_relative_angle_neg,HH,neg_one_mul]

theorem rank_one_relative_angle_upper_halfplane {α:ℝ}(A:0<α)(A':α<1/2):
    0<(rankOneRelativeAngle α).im:=by
  unfold rankOneRelativeAngle
  rw [Complex.exp_mul_I]
  rw [←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add,add_zero]
  have hp:0<2*Real.pi:=by positivity
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hp A) (by linarith [mul_lt_mul_of_pos_left A' hp])

theorem half_turn_flavor_real_ratio_regular {a b r:ℂ}(A:0<a.im)(B:0<b.im)(R:r.im=0):
    regular (halfTurnFlavor a b) r:=by
  have ha:a≠0:=by intro E;rw [E,Complex.zero_im] at A;exact (lt_irrefl _ A)
  have hb:b≠0:=by intro E;rw [E,Complex.zero_im] at B;exact (lt_irrefl _ B)
  have N1:r+a≠0:=by intro E;have H:=congrArg Complex.im E;simp [R] at H;linarith
  have N2:r+b≠0:=by intro E;have H:=congrArg Complex.im E;simp [R] at H;linarith
  have D1:r-a≠0:=by intro E;have H:=congrArg Complex.im E;simp [R] at H;linarith
  have D2:r-b≠0:=by intro E;have H:=congrArg Complex.im E;simp [R] at H;linarith
  refine ⟨?_,?_⟩
  · intro E
    have X:=half_turn_flavor_numerator_scale ha hb r
    rw [E,mul_zero] at X
    exact mul_ne_zero N1 N2 X.symm
  · rw [half_turn_flavor_denominator];exact mul_ne_zero D1 D2


def pairedPrincipalSquareRoot(α:ℝ):ℂ:=Complex.exp ((Real.pi:ℂ)*I*(α:ℂ))

theorem paired_principal_square_root_nonzero(α:ℝ):pairedPrincipalSquareRoot α≠0:=Complex.exp_ne_zero _

theorem paired_principal_square_root_square(α:ℝ):
    (pairedPrincipalSquareRoot α)^2=rankOneRelativeAngle α:=by
  unfold pairedPrincipalSquareRoot rankOneRelativeAngle
  rw [←Complex.exp_natCast_mul]
  push_cast;congr 1;ring

theorem paired_principal_half_angle_exchange(α:ℝ):
    pairedPrincipalSquareRoot (1/2-α)=I/pairedPrincipalSquareRoot α:=by
  unfold pairedPrincipalSquareRoot
  have E:(Real.pi:ℂ)*I*((1/2-α:ℝ):ℂ)=(Real.pi:ℂ)/2*I-((Real.pi:ℂ)*I*(α:ℂ)):=by
    push_cast;ring
  rw [E,Complex.exp_sub,Complex.exp_pi_div_two_mul_I]

theorem half_turn_principal_half_fugacity_eq(α β:ℝ):
    principalHalfFugacity (halfTurnPrincipalAngles α β)=
      halfTurnPhysicalHalfLift (pairedPrincipalSquareRoot α) (pairedPrincipalSquareRoot β):=by
  funext i
  change pairedPrincipalSquareRoot (halfTurnPrincipalAngles α β i)=_
  fin_cases i <;>simp [halfTurnPrincipalAngles,halfTurnPhysicalHalfLift]
  · simpa [one_div] using paired_principal_half_angle_exchange α
  · simpa [one_div] using paired_principal_half_angle_exchange β

theorem principal_paired_flux_odd_rank_even_level_even_genus_index_zero
    {α β:ℝ}(A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2)
    {τ:ℂ}(nt:τ≠0){N k:ℕ}(ON:Odd N)(hk:0<k)(Ek:Even k)(g:ℕ)(Eg:Even g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1):
    let θ:=halfTurnPrincipalAngles α β
    let P:=half_turn_principal_angles A A' B B'
    originalActiveAllGenusIndex g n Bn N k τ (phaseFugacity_nonzero θ)
      (phaseFugacity_balanced P) (principalHalfFugacity θ)=0:=by
  dsimp only
  let p:=pairedPrincipalSquareRoot α
  let q:=pairedPrincipalSquareRoot β
  let np:=paired_principal_square_root_nonzero α
  let nq:=paired_principal_square_root_nonzero β
  let θ:=halfTurnPrincipalAngles α β
  let P:=half_turn_principal_angles A A' B B'
  have C:=half_turn_odd_rank_even_level_even_genus_actual_index_zero np nq nt hk Ek ON g Eg n Bn E2 E3
  dsimp only at C
  have Yeq:halfTurnFlavor (p^2) (q^2)=phaseFugacity θ:=by
    calc
      _=halfTurnFlavor (rankOneRelativeAngle α) (rankOneRelativeAngle β):=
        congrArg₂ halfTurnFlavor (paired_principal_square_root_square α) (paired_principal_square_root_square β)
      _=_:=(half_turn_principal_flavor_eq α β).symm
  have H:=half_turn_principal_half_fugacity_eq α β
  rw [←H] at C
  let F : {Y:Flavors // (∀a,Y a≠0)∧balanced Y}→ℂ :=
    fun s=>originalActiveAllGenusIndex g n Bn N k τ s.property.1 s.property.2 (principalHalfFugacity θ)
  have D : (⟨halfTurnFlavor (p^2) (q^2), ⟨half_turn_flavor_nonzero (pow_ne_zero 2 np) (pow_ne_zero 2 nq),
      half_turn_flavor_balanced (pow_ne_zero 2 np) (pow_ne_zero 2 nq)⟩⟩ : {Y:Flavors // (∀a,Y a≠0)∧balanced Y}) =
      ⟨phaseFugacity θ,⟨phaseFugacity_nonzero θ, phaseFugacity_balanced P⟩⟩ := Subtype.ext Yeq
  exact (congrArg F D).symm.trans C

theorem principal_paired_flux_even_level_even_genus_index_zero
    {α β:ℝ}(A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2)
    {τ:ℂ}(nt:τ≠0){k:ℕ}(hk:0<k)(Ek:Even k)(g:ℕ)(Eg:Even g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1):
    let θ:=halfTurnPrincipalAngles α β
    let P:=half_turn_principal_angles A A' B B'
    originalActiveAllGenusIndex g n Bn 1 k τ (phaseFugacity_nonzero θ)
      (phaseFugacity_balanced P) (principalHalfFugacity θ)=0:=
  principal_paired_flux_odd_rank_even_level_even_genus_index_zero A A' B B' nt (by decide:Odd 1) hk Ek g Eg n Bn E2 E3

theorem half_turn_principal_ratio_one_regular {α β:ℝ}(A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2):
    regular (phaseFugacity (halfTurnPrincipalAngles α β)) 1:=by
  rw [half_turn_principal_flavor_eq]
  exact half_turn_flavor_real_ratio_regular (rank_one_relative_angle_upper_halfplane A A')
    (rank_one_relative_angle_upper_halfplane B B') Complex.one_im

theorem half_turn_principal_absolute_budget_positive {α β:ℝ}(A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2)
    {k:ℕ}(hk:0<k)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let θ:=halfTurnPrincipalAngles α β
    let P:=half_turn_principal_angles A A' B B'
    0<actualAllGenusAbsoluteSum g n Bn 1 k 1 (phaseFugacity_nonzero θ)
      (phaseFugacity_balanced P) (principalHalfFugacity θ):=by
  dsimp only
  let θ:=halfTurnPrincipalAngles α β
  let Y:=phaseFugacity θ
  let H:=principalHalfFugacity θ
  let P:=half_turn_principal_angles A A' B B'
  let ny:=phaseFugacity_nonzero θ
  let Bal:=phaseFugacity_balanced P
  have R:regular Y 1:=half_turn_principal_ratio_one_regular A A' B B'
  have mem:(1:ℂ)∈rankOneRegularRatioFinset k 1 Y:=
    (rank_one_regular_ratio_mem_iff hk one_ne_zero _ _).mpr ⟨R,by simp⟩
  let r:↥(rankOneRegularRatioFinset k 1 Y):=⟨1,mem⟩
  have C:(rankOneCenterLiftFinset k Y r.val).card=k:=rank_one_center_fibre_cardinality hk ny R
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (by rw [C];exact hk)
  let label:RankOneActualLabel k 1 Y:=⟨r,⟨x,hx⟩⟩
  let z:=rankOneLabelToActiveRoot hk one_ne_zero ny label
  let o:Quotient (activeWeylSetoid 1 k 1 Y):=Quotient.mk _ z
  have M:0<‖physicalWeylOrbitalWeight g n Bn ny Bal H o‖:=norm_pos_iff.mpr
    (original_active_all_genus_orbital_weight_nonzero ny Bal (principal_half_fugacity_valid P) g n Bn o)
  letI:Fintype (Quotient (activeWeylSetoid 1 k 1 Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum 1 k 1 ny Bal)
  unfold actualAllGenusAbsoluteSum
  exact M.trans_le (single_le_sum (fun q _=>norm_nonneg _) (mem_univ o))

theorem principal_paired_even_level_even_genus_total_phase_deficit {α β:ℝ}(A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2)
    {k:ℕ}(hk:0<k)(Ek:Even k)(g:ℕ)(Eg:Even g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1):
    let θ:=halfTurnPrincipalAngles α β
    let P:=half_turn_principal_angles A A' B B'
    let ny:=phaseFugacity_nonzero θ
    let Bal:=phaseFugacity_balanced P
    actualAllGenusPhaseDeficit g n Bn 1 k 1 ny Bal (principalHalfFugacity θ)=
      actualAllGenusAbsoluteSum g n Bn 1 k 1 ny Bal (principalHalfFugacity θ)∧
      0<actualAllGenusAbsoluteSum g n Bn 1 k 1 ny Bal (principalHalfFugacity θ):=by
  dsimp only
  have E:=actual_all_genus_phase_deficit_identity_re g n Bn 1 k 1
    (phaseFugacity_nonzero (halfTurnPrincipalAngles α β)) (phaseFugacity_balanced (half_turn_principal_angles A A' B B'))
    (principalHalfFugacity (halfTurnPrincipalAngles α β))
  rw [principal_paired_flux_even_level_even_genus_index_zero A A' B B' one_ne_zero hk Ek g Eg n Bn E2 E3,Complex.zero_re] at E
  exact ⟨by linarith,half_turn_principal_absolute_budget_positive A A' B B' hk g n Bn⟩

theorem half_turn_principal_angles_resonant(α β:ℝ):¬integerIndependent (halfTurnPrincipalAngles α β):=by
  intro I
  have E:(2:ℝ)*halfTurnPrincipalAngles α β 0+0*halfTurnPrincipalAngles α β 1+
      2*halfTurnPrincipalAngles α β 2=1:=by simp [halfTurnPrincipalAngles];ring
  have F:=I 2 0 2 1 (by exact_mod_cast E)
  exact (by decide: (2:ℤ)≠0) F.1

theorem principal_paired_odd_rank_total_phase_deficit_of_support
    {α β:ℝ}(A:0<α)(A':α<1/2)(B:0<β)(B':β<1/2)
    {τ:ℂ}(nt:τ≠0){N k:ℕ}(ON:Odd N)(hk:0<k)(Ek:Even k)(g:ℕ)(Eg:Even g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1)
    (o:Quotient (activeWeylSetoid N k τ (phaseFugacity (halfTurnPrincipalAngles α β)))):
    let θ:=halfTurnPrincipalAngles α β
    let P:=half_turn_principal_angles A A' B B'
    let ny:=phaseFugacity_nonzero θ
    let Bal:=phaseFugacity_balanced P
    let H:=principalHalfFugacity θ
    actualAllGenusPhaseDeficit g n Bn N k τ ny Bal H=actualAllGenusAbsoluteSum g n Bn N k τ ny Bal H∧
      0<actualAllGenusAbsoluteSum g n Bn N k τ ny Bal H∧
      actualAllGenusCoherenceRatio g n Bn N k τ ny Bal H=0:=by
  dsimp only
  let θ:=halfTurnPrincipalAngles α β
  let P:=half_turn_principal_angles A A' B B'
  let ny:=phaseFugacity_nonzero θ
  let Bal:=phaseFugacity_balanced P
  let H:=principalHalfFugacity θ
  have E:=actual_all_genus_phase_deficit_identity_re g n Bn N k τ ny Bal H
  rw [principal_paired_flux_odd_rank_even_level_even_genus_index_zero A A' B B' nt ON hk Ek g Eg n Bn E2 E3,Complex.zero_re] at E
  have D:actualAllGenusPhaseDeficit g n Bn N k τ ny Bal H=actualAllGenusAbsoluteSum g n Bn N k τ ny Bal H:=by linarith
  letI:Fintype (Quotient (activeWeylSetoid N k τ (phaseFugacity θ))):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny Bal)
  have M:0<‖physicalWeylOrbitalWeight g n Bn ny Bal H o‖:=norm_pos_iff.mpr
    (original_active_all_genus_orbital_weight_nonzero ny Bal (principal_half_fugacity_valid P) g n Bn o)
  have Pos:0<actualAllGenusAbsoluteSum g n Bn N k τ ny Bal H:=by
    unfold actualAllGenusAbsoluteSum
    exact M.trans_le (single_le_sum (fun q _=>norm_nonneg _) (mem_univ o))
  refine ⟨D,Pos,?_⟩
  unfold actualAllGenusCoherenceRatio
  rw [D,div_self Pos.ne',sub_self,abs_zero]

#print axioms principal_paired_flux_odd_rank_even_level_even_genus_index_zero
#print axioms principal_paired_odd_rank_total_phase_deficit_of_support
#print axioms principal_paired_flux_even_level_even_genus_index_zero
#print axioms half_turn_principal_absolute_budget_positive
#print axioms principal_paired_even_level_even_genus_total_phase_deficit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
