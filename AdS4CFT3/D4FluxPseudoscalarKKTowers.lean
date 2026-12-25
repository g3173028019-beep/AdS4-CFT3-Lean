import Mathlib

/-! # Both internal-three-form towers of a Freund–Rubin compactification

For the conventional ABJM orientation, the linearized eleven-dimensional
form equation contributes the term +6 curl to the squared internal curl
operator (unit S⁷ radius). This Chern–Simons coefficient, R=2L, and the
standard coexact three-form spectrum curl=±(p+4), p≥0, are explicit
physics/spectral inputs. The propagating coefficient multiplies the same
orbifold-invariant harmonic; the computation is independent of its SU(4) weight.
We derive both scalar masses, both roots of the mass/dimension equation,
and the precise accidental equalities between different spherical levels.
The separated wave operator is not claimed to be the full nonlinear 11D action.

References: Bär, arXiv:1702.02044, theorem 5.2 (round-sphere curl spectrum);
Liu and Zhao, arXiv:1609.02558, table 1 (physical parity-odd towers). -/
noncomputable section
namespace AdS4CFT3.D4FluxPseudoscalarKKTowers
/-- False is the light, anti-self-dual cone harmonic in the canonical complex orientation. -/
def frequency (p:ℕ) (heavy:Bool):ℝ:=if heavy then (p:ℝ)+4 else -((p:ℝ)+4)
/-- The four-dimensional mass in units of the AdS radius squared. -/
def mass (p:ℕ) (heavy:Bool):ℝ:=if heavy then ((p:ℝ)+4)*(p+10)/4 else ((p:ℝ)+4)*(p-2)/4
def energy (p:ℕ) (heavy:Bool):ℝ:=if heavy then ((p:ℝ)+10)/2 else ((p:ℝ)+4)/2
theorem shifted_curl (p:ℕ) (heavy:Bool):frequency p heavy^2+6*frequency p heavy=4*mass p heavy := by
  cases heavy <;>simp [frequency,mass] <;>ring
section Angular
variable {V:Type*} [AddCommGroup V] [Module ℝ V]
/-- Internal angular right-hand side of the linearized separated equation L² □φ Y. -/
def angular (curl:V→ₗ[ℝ]V):V→ₗ[ℝ]V:=(1/4:ℝ) • (curl.comp curl+(6:ℝ) • curl)
theorem separated (curl:V→ₗ[ℝ]V) (p:ℕ) (heavy:Bool) (Y:V)
    (input:curl Y=frequency p heavy • Y):
    angular curl Y=mass p heavy • Y := by
  change (1/4:ℝ) • (curl (curl Y)+(6:ℝ) • curl Y)=_
  rw [input,map_smul,input];simp only [smul_smul,←add_smul]
  rw [show frequency p heavy*frequency p heavy+6*frequency p heavy=4*mass p heavy by
    simpa [pow_two] using shifted_curl p heavy];congr 1;ring
theorem wave {U:Type*} [AddCommGroup U] [Module ℝ U] (dalembert:U→ₗ[ℝ]U)
    (angularCurl:V→ₗ[ℝ]V) (p:ℕ) (h:Bool) (Y:V) (amp:U) (Y₀:Y≠0)
    (mode:angularCurl Y=frequency p h • Y) (test:V→ₗ[ℝ]ℝ) (normalized:test Y=1)
    (equation:dalembert amp=(test (angular angularCurl Y)) • amp):
    dalembert amp=mass p h • amp := by
  simpa [separated angularCurl p h Y mode,map_smul,normalized] using equation
end Angular
theorem roots (p:ℕ) (h:Bool) (Δ:ℝ):
    Δ*(Δ-3)=mass p h ↔Δ=energy p h ∨ Δ=3-energy p h := by
  have M:energy p h*(energy p h-3)=mass p h:=by cases h <;>simp [energy,mass] <;>ring
  rw [←M]
  have e:(Δ-energy p h)*(Δ-(3-energy p h))=Δ*(Δ-3)-energy p h*(energy p h-3):=by ring
  rw [←sub_eq_zero,←e,mul_eq_zero,sub_eq_zero,sub_eq_zero]
theorem physical (p:ℕ) (h:Bool) (Δ:ℝ) (positive:3/2≤Δ):
    Δ*(Δ-3)=mass p h ↔Δ=energy p h := by
  rw [roots];have E:2≤energy p h:=by cases h <;>simp [energy] <;>linarith [Nat.cast_nonneg (α:=ℝ) p]
  constructor
  · rintro (a|a);exact a;linarith
  · exact Or.inl
theorem no_BF_saturation (p:ℕ) (h:Bool): -9/4< mass p h := by
  have e:= (roots p h (energy p h)).2 (Or.inl rfl)
  have E:2≤energy p h:=by cases h <;>simp [energy] <;>linarith [Nat.cast_nonneg (α:=ℝ) p]
  nlinarith [sq_nonneg (energy p h-2)]
theorem signs (p:ℕ): (mass p false<0 ↔ p<2) ∧ (mass p false=0↔ p=2) ∧ 0< mass p true := by
  have pos:0<(p:ℝ)+4:=by positivity
  simp only [mass,Bool.false_eq_true,ite_false,ite_true]
  constructor
  · rw [div_lt_iff₀ (by norm_num : (0:ℝ)<4),zero_mul,mul_neg_iff];simp only [pos,true_and,not_lt_of_ge pos.le,false_and,or_false,sub_neg]
    exact_mod_cast Iff.rfl
  · constructor
    · rw [div_eq_zero_iff,mul_eq_zero];simp [pos.ne',sub_eq_zero];exact_mod_cast Iff.rfl
    · positivity
theorem cross (p q:ℕ):mass p false=mass q true ↔ p=q+6 := by
  have diff:mass p false-mass q true=((p:ℝ)-q-6)*((p:ℝ)+q+8)/4:=by simp [mass];ring
  have pos:0<(p:ℝ)+q+8:=by positivity
  rw [←sub_eq_zero,diff,div_eq_zero_iff,mul_eq_zero];simp [pos.ne'];constructor
  · intro h;exact_mod_cast (show (p:ℝ)=(q:ℝ)+6 by linarith)
  · intro h;subst p;push_cast;ring
theorem levels (p q:ℕ) (h:Bool):mass p h=mass q h ↔ p=q := by
  have D:mass p h-mass q h=((p:ℝ)-q)*((p:ℝ)+q+(if h then 14 else 2))/4:=by cases h <;>simp [mass] <;>ring
  have pos:0<(p:ℝ)+q+(if h then 14 else 2):=by cases h <;>simp <;>positivity
  rw [←sub_eq_zero,D,div_eq_zero_iff,mul_eq_zero]
  simp [pos.ne',sub_eq_zero]
theorem light_heavy_dimensions (p q:ℕ):energy p false=energy q true ↔ p=q+6 := by
  simp only [energy,Bool.false_eq_true,ite_false,ite_true];constructor
  · intro E;exact_mod_cast (show (p:ℝ)=(q:ℝ)+6 by linarith)
  · rintro rfl;push_cast;ring
theorem massless:mass 2 false=0 ∧ energy 2 false=3 ∧mass 0 false= -2 ∧ energy 0 false=2 ∧mass 0 true=10 ∧energy 0 true=5:=by norm_num [mass,energy]
end AdS4CFT3.D4FluxPseudoscalarKKTowers
#print axioms AdS4CFT3.D4FluxPseudoscalarKKTowers.separated
#print axioms AdS4CFT3.D4FluxPseudoscalarKKTowers.cross
