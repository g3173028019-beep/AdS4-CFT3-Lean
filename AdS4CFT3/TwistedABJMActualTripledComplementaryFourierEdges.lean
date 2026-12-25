import AdS4CFT3.TwistedABJMActualTripledAntipodalFourierEdges

/-! # Two distinct complementary pairs: actual per-pair Fourier locks

For independent upper fugacities B₀,B₁, and their antipodal
inverse lower partners, each of the two physical chiral
pairs separately obeys the exact three-sheet Fourier
identity. The common relative holonomy powers factor
out of the two nonzero modes, leaving opposite unit phase
factors B_a² and conjugates when B_a lies on the circle.
This covers a genuinely non-equal complementary split.
It retains every true regular matter pole.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
open Complex Finset
open AdS4CFT3.Twisted.CyclicSector
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal

def splitFugacity(b:Fin 2→ℂ):Flavors:=![-(b 0)⁻¹,-(b 1)⁻¹,b 0,b 1]

def pairModePart (b:Fin 2→ℂ)(r:ℂ)(a:Fin 2)(l:Fin 3):ℂ:=
  pairedMode (b a*r) l/2

def pairSlope (b:Fin 2→ℂ)(r:ℂ)(a:Fin 2):ℂ:=pairModePart b r a 0

def twistPhase(b:Fin 2→ℂ)(a:Fin 2):ℂ:=(b a)^2

theorem split_fugacity_nonzero(b:Fin 2→ℂ)(B:∀a,b a≠0):
    ∀i,splitFugacity b i≠0:=by
  intro i;fin_cases i <;>simp [splitFugacity,B]

theorem split_letter_lower_zero (b:Fin 2→ℂ)(r:ℂ):
    normalizedLetter (splitFugacity b) r 0= -(b 0*r):=by
  simp [normalizedLetter,splitFugacity,div_eq_mul_inv];ring
theorem split_letter_lower_one (b:Fin 2→ℂ)(r:ℂ):
    normalizedLetter (splitFugacity b) r 1= -(b 1*r):=by
  simp [normalizedLetter,splitFugacity,div_eq_mul_inv];ring
theorem split_letter_upper_two (b:Fin 2→ℂ)(r:ℂ):
    normalizedLetter (splitFugacity b) r 2=b 0*r:=rfl
theorem split_letter_upper_three (b:Fin 2→ℂ)(r:ℂ):
    normalizedLetter (splitFugacity b) r 3=b 1*r:=rfl

theorem actual_split_mode {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(b:Fin 2→ℂ)(B:∀a,b a≠0)(r:ℂ)
    (R:regular (powered 3 (splitFugacity b)) (r^3))(l:Fin 3):
    microscopicCharacter ω (splitFugacity b) 3 l.val r=∑a:Fin 2,pairModePart b r a l:=by
  rw [actual_transverse_pole_formula hω (by decide) _ _ R (split_fugacity_nonzero b B) l]
  simp only [orientationDifference,Fin.sum_univ_two,pairModePart,pairedMode]
  rw [split_letter_lower_zero,split_letter_lower_one,split_letter_upper_two,split_letter_upper_three]
  ring

theorem split_pair_safe (b:Fin 2→ℂ)(B:∀a,b a≠0)(r:ℂ)
    (R:regular (powered 3 (splitFugacity b)) (r^3))(a:Fin 2):
    (-(b a*r))^3≠1∧(b a*r)^3≠1:=by
  have H:=protected_letters_safe (d:=3) _ _ R (split_fugacity_nonzero b B)
  fin_cases a
  · have L:=H 0;have U:=H 2
    rw [split_letter_lower_zero] at L
    rw [split_letter_upper_two] at U
    exact ⟨L,U⟩
  · have L:=H 1;have U:=H 3
    rw [split_letter_lower_one] at L
    rw [split_letter_upper_three] at U
    exact ⟨L,U⟩

theorem actual_split_character_zero {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(b:Fin 2→ℂ)(B:∀a,b a≠0)(r:ℂ)
    (R:regular (powered 3 (splitFugacity b)) (r^3)):
    microscopicCharacter ω (splitFugacity b) 3 0 r=∑a:Fin 2,pairSlope b r a:=
  actual_split_mode hω b B r R 0

theorem actual_split_character_one {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(b:Fin 2→ℂ)(B:∀a,b a≠0)(r:ℂ)
    (R:regular (powered 3 (splitFugacity b)) (r^3)):
    microscopicCharacter ω (splitFugacity b) 3 1 r=r^2*∑a:Fin 2,twistPhase b a*pairSlope b r a:=by
  rw [show microscopicCharacter ω (splitFugacity b) 3 1 r=∑a:Fin 2,pairModePart b r a 1 from actual_split_mode hω b B r R 1,mul_sum]
  apply sum_congr rfl
  intro a _
  have H:=split_pair_safe b B r R a
  simp only [pairModePart,pairSlope,twistPhase]
  rw [paired_mode_one _ H.1 H.2]
  ring

theorem actual_split_character_two {ω:ℂ}(hω:IsPrimitiveRoot ω 3)(b:Fin 2→ℂ)(B:∀a,b a≠0)
    (U:∀a,‖b a‖=1)(r:ℂ)(R:regular (powered 3 (splitFugacity b)) (r^3)):
    r^2*microscopicCharacter ω (splitFugacity b) 3 2 r=∑a:Fin 2,conj (twistPhase b a)*pairSlope b r a:=by
  rw [show microscopicCharacter ω (splitFugacity b) 3 2 r=∑a:Fin 2,pairModePart b r a 2 from actual_split_mode hω b B r R 2,mul_sum]
  apply sum_congr rfl
  intro a _
  have H:=split_pair_safe b B r R a
  have G:=paired_mode_two (b a*r) H.1 H.2
  have E:conj (twistPhase b a)*twistPhase b a=1:=by
    rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    simp [twistPhase,norm_pow,U]
  apply mul_left_cancel₀ (pow_ne_zero _ (B a))
  change (b a)^2*(r^2*(pairedMode (b a*r) 2/2))=(b a)^2*(conj (twistPhase b a)*(pairedMode (b a*r) 0/2))
  have F:(b a)^2*conj (twistPhase b a)=1:=by rw [←twistPhase,mul_comm,E]
  calc
    _=(b a*r)^2*pairedMode (b a*r) 2/2:=by ring
    _=pairedMode (b a*r) 0/2:=by rw [G]
    _=_:=by rw [←mul_assoc,F,one_mul]

theorem twistPhase_unit (b:Fin 2→ℂ)(U:∀a,‖b a‖=1)(a:Fin 2):‖twistPhase b a‖=1:=by
  simp [twistPhase,norm_pow,U]

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary.actual_split_character_two
