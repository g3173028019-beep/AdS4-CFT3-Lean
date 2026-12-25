import AdS4CFT3.TwistedABJMCyclicActualTransverseEdges

/-! # Actual three-sheet Fourier edge locking at paired antipodal fugacities

The physical mixed triple lift of a balanced split
(a,a,π-a,π-a) has its two inverse lower fugacities equal
to minus the common upper fugacity. For that actual
specialization the full four-flavor transverse pole formula
has two exact algebraic identities G₁=z²G₀ and z²G₂=G₀,
where z is the physical upper fugacity times the edge
relative holonomy. No large-rank or unit-modulus assumption
on the holonomies is needed. This is not a general split
claim: it depends essentially on antipodal repeated pairs.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal
open Complex Finset
open AdS4CFT3.Twisted.CyclicSector

def pairedFugacity (b:ℂ):Flavors:=![-b⁻¹,-b⁻¹,b,b]

theorem paired_fugacity_nonzero {b:ℂ}(hb:b≠0):∀i,pairedFugacity b i≠0:=by
  intro i;fin_cases i <;>simp [pairedFugacity,hb]

theorem paired_lower_letter {b:ℂ}(hb:b≠0)(r:ℂ)(i:Fin 4)(hi:i.val<2):
    normalizedLetter (pairedFugacity b) r i= -(b*r):=by
  fin_cases i <;>norm_num [normalizedLetter,pairedFugacity,div_eq_mul_inv] at * <;>ring

theorem paired_upper_letter (b r:ℂ)(i:Fin 4)(hi:2 ≤ i.val):
    normalizedLetter (pairedFugacity b) r i=b*r:=by
  fin_cases i <;>norm_num [normalizedLetter,pairedFugacity] at *

def pairedMode (z:ℂ)(l:Fin 3):ℂ:=
  6*((-z)^(3-l.val)/(1-(-z)^3)-z^(3-l.val)/(1-z^3))

theorem paired_actual_mode {ω b r:ℂ}(hω:IsPrimitiveRoot ω 3)(hb:b≠0)
    (R:regular (powered 3 (pairedFugacity b)) (r^3))(l:Fin 3):
    microscopicCharacter ω (pairedFugacity b) 3 l.val r=pairedMode (b*r) l:=by
  rw [actual_transverse_pole_formula hω (by decide) _ _ R (paired_fugacity_nonzero hb) l]
  simp only [orientationDifference,pairedMode]
  rw [paired_lower_letter hb r 0 (by decide),paired_lower_letter hb r 1 (by decide),
    paired_upper_letter b r 2 (by decide),paired_upper_letter b r 3 (by decide)]
  ring

theorem paired_mode_one (z:ℂ)(p:(-z)^3≠1)(q:z^3≠1):
    pairedMode z 1=z^2*pairedMode z 0:=by
  have A:1+z^3≠0:=by
    intro H;apply p
    calc
      (-z)^3= -(z^3):=by ring
      _=1:=by linear_combination -H
  have B:1-z^3≠0:=sub_ne_zero.mpr q.symm
  norm_num [pairedMode]
  field_simp [A,B] <;>ring

theorem paired_mode_two (z:ℂ)(p:(-z)^3≠1)(q:z^3≠1):
    z^2*pairedMode z 2=pairedMode z 0:=by
  have A:1+z^3≠0:=by
    intro H;apply p
    calc
      (-z)^3= -(z^3):=by ring
      _=1:=by linear_combination -H
  have B:1-z^3≠0:=sub_ne_zero.mpr q.symm
  norm_num [pairedMode]
  field_simp [A,B] <;>ring

theorem paired_safe {b r:ℂ}(hb:b≠0)(R:regular (powered 3 (pairedFugacity b)) (r^3)):
    (-(b*r))^3≠1∧(b*r)^3≠1:=by
  have H:=protected_letters_safe (d:=3) _ _ R (paired_fugacity_nonzero hb)
  have A:=H 0
  have B:=H 2
  rw [paired_lower_letter hb r 0 (by decide)] at A
  rw [paired_upper_letter b r 2 (by decide)] at B
  exact ⟨A,B⟩

theorem actual_paired_character_lock {ω b r:ℂ}(hω:IsPrimitiveRoot ω 3)(hb:b≠0)
    (R:regular (powered 3 (pairedFugacity b)) (r^3)):
    microscopicCharacter ω (pairedFugacity b) 3 1 r=(b*r)^2*microscopicCharacter ω (pairedFugacity b) 3 0 r∧
    (b*r)^2*microscopicCharacter ω (pairedFugacity b) 3 2 r=microscopicCharacter ω (pairedFugacity b) 3 0 r:=by
  have P:=paired_safe hb R
  have G0:=paired_actual_mode hω hb R 0
  have G1:=paired_actual_mode hω hb R 1
  have G2:=paired_actual_mode hω hb R 2
  change microscopicCharacter ω (pairedFugacity b) 3 0 r=pairedMode (b*r) 0 at G0
  change microscopicCharacter ω (pairedFugacity b) 3 1 r=pairedMode (b*r) 1 at G1
  change microscopicCharacter ω (pairedFugacity b) 3 2 r=pairedMode (b*r) 2 at G2
  rw [G0,G1,G2]
  exact ⟨paired_mode_one _ P.1 P.2,paired_mode_two _ P.1 P.2⟩

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.actual_paired_character_lock
