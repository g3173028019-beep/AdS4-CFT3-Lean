import AdS4CFT3.D4FluxSpinTwoLinearizedEinstein
import AdS4CFT3.ABJM

/-! # From the actual S⁷/ℤₖ wavefunction to the KK graviton field equation

No angular eigenvalue is inserted here: the angular part of the TT
Einstein residual acts on the ambient harmonic representative by the
sum of squares of rotation generators. The quotient mode can have
arbitrary mixtures of allowed bidegrees. The existing lift is injective
and the very same polynomial descends injectively to actual functions
on the lens. Thus a nonzero profile has vanishing full linearized TT
residual iff its external field obeys Pauli–Fierz with the stated mass.
Multiplicity is for polynomial harmonics, not an unstated Sobolev
completeness theorem for all measurable or distributional functions. -/
noncomputable section
namespace AdS4CFT3.D4FluxSpinTwoLensHarmonics
open FreundRubin (I4)
open D4FluxSpinTwoFluxVariation (Tensor trace)
open D4FluxSpinTwoLinearizedEinstein (residual totalBox mass PauliFierz)
open ABJM (AmbientPolynomial totalModes mixedLift)
def angular {k n:ℕ} (p:totalModes k n):AmbientPolynomial:=mixedLift p.val
theorem nonzero {k n:ℕ} (p:totalModes k n) (P:p≠0):angular p≠0 := by
  intro Z;apply P;apply Subtype.ext;apply ABJM.mixedLift_injective
  simpa [angular] using Z
theorem angular_equation {k n:ℕ} (p:totalModes k n):
    ABJM.sphereCasimir (angular p)=((n*(n+6):ℕ):AmbientPolynomial)*angular p := by
  rcases (ABJM.mem_totalModes p.val).mp p.property with ⟨d,t,_⟩
  apply ABJM.sphereCasimir_harmonic_homogeneous
  · rw [angular,ABJM.mixed_laplacian_intertwines,t,map_zero,mul_zero]
  · exact ABJM.mixedLift_total_homogeneous d
/-- The angular derivative acts before substituting any sphere eigenvalue.
Only the rough-Laplacian term in the TT Ricci variation differentiates
the profile in the internal directions; its factor is +1/(2R²). -/
def angularResidual {k n:ℕ} (L:ℝ) (h box₄:Tensor) (p:totalModes k n) (i j:I4):AmbientPolynomial:=
  MvPolynomial.C ((residual (-1/L^2) (3/L) h box₄ i j:ℝ):ℂ)*angular p+
  MvPolynomial.C ((h i j/(2*(2*L)^2):ℝ):ℂ)*ABJM.sphereCasimir (angular p)
theorem factor {k n:ℕ} (L:ℝ) (P:0<L) (h box₄:Tensor) (p:totalModes k n) (i j:I4):
    angularResidual L h box₄ p i j=
      MvPolynomial.C ((residual (-1/L^2) (3/L) h (totalBox (2*L) ((n:ℝ)*(n+6)) h box₄) i j:ℝ):ℂ)*angular p := by
  have B:residual (-1/L^2) (3/L) h (totalBox (2*L) ((n:ℝ)*(n+6)) h box₄) i j=
      residual (-1/L^2) (3/L) h box₄ i j+h i j/(2*(2*L)^2)*((n:ℝ)*(n+6)):=by
    unfold D4FluxSpinTwoLinearizedEinstein.residual D4FluxSpinTwoLinearizedEinstein.ricciVariation totalBox;field_simp [P.ne'];ring
  have en:(n:ℝ)*(n+6)=((n*(n+6):ℕ):ℝ):=by push_cast;rfl
  rw [angularResidual,angular_equation,B,en]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,map_add,map_mul,map_natCast];ring
theorem measured_nonzero {k n:ℕ} (p:totalModes k n):ABJM.totalLensRestriction k n p≠0 ↔p≠0 := by
  rw [ne_eq,ne_eq,←map_zero (ABJM.totalLensRestriction k n),(ABJM.totalLensRestriction_injective k n).eq_iff]
theorem polynomial_equation {k n:ℕ} (L:ℝ) (P:0<L) (p:totalModes k n) (N:ABJM.totalLensRestriction k n p≠0)
    (h box₄:Tensor) (S:∀i j,h i j=h j i) (T:trace h=0):
    (∀i j,angularResidual L h box₄ p i j=0) ↔PauliFierz (-1/L^2) (mass n/L^2) h box₄ := by
  have Z:=nonzero p ((measured_nonzero p).mp N)
  rw [←D4FluxSpinTwoLinearizedEinstein.physical L P n h box₄ S T]
  constructor
  · intro H i j;have B:=H i j;rw [factor L P,mul_eq_zero,or_iff_left Z] at B
    exact_mod_cast MvPolynomial.C_eq_zero.mp B
  · intro H i j;rw [factor L P,H i j];simp
def polarizations (k n:ℕ):ℕ:=(if n=0 then 2 else 5)*Module.finrank ℂ (LinearMap.range (ABJM.totalLensRestriction k n))
theorem two (k:ℕ) [NeZero k]:polarizations k 2=if k=1 ∨k=2 then 175 else 75 := by
  rw [polarizations,ABJM.quadratic_lens_enhancement];by_cases e:k=1 ∨k=2 <;>norm_num [e]
theorem ground (k:ℕ) [NeZero k]:polarizations k 0=2 := by
  rw [polarizations,ABJM.full_lens_polynomial_count];simp [Fin.sum_univ_succ,Nat.choose]
theorem elementary (k:ℕ) [NeZero k]:polarizations k 1=if k=1 then 40 else 0 := by
  have H:(k:ℤ)∣(1:ℤ) ↔k=1:=by exact_mod_cast Nat.dvd_one
  rw [polarizations,ABJM.full_lens_polynomial_count]
  by_cases E:k=1
  · subst k;norm_num [Fin.sum_univ_succ,Nat.choose]
  · have X:=mt H.mp E;norm_num [Fin.sum_univ_succ,Nat.choose,E,X]
end AdS4CFT3.D4FluxSpinTwoLensHarmonics
#print axioms AdS4CFT3.D4FluxSpinTwoLensHarmonics.polynomial_equation
