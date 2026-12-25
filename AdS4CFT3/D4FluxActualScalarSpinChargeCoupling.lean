import AdS4CFT3.D4FluxActualScalarSpinHarmonicCoupling
import AdS4CFT3.D4FluxActualFermionCentralCharacter

/-! # Actual scalar–Fock polarization charge addition in null coordinates

A scalar null-coordinate shell coefficient has its actual
monomial Hopf charge, and a constant spinor polarization
has its actual Fock occupation charge. Multiplication of
the scalar polynomial by that constant polarization
retains the same polynomial exponent and hence adds
exactly the two charges. This is valid for whole charge
sectors and arbitrary cyclic residues, not merely
central parity.

In particular a surviving neutral Killing polarization
couples bosonic and fermionic angular modes at the same
deck residue, while a Killing polarization in an
alternate spin lift contributes its selected spin residue.
The Dirac/normal-slash intertwiner can then be transported
to the same null coefficients by the previous true
Clifford coordinate and charge-preservation theorems.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarSpinChargeCoupling
open D4FluxActualScalarSpinHarmonicCoupling (Spin polarize polarize_apply)
open D4FluxRaritaActualPolynomialOps (P F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open D4FluxActualFermionCentralCharacter (fockWeight character)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

def scalarCharged (q:ℤ) (f:P):Prop:=
  ∀e:Axis→₀ℕ,f.coeff e≠0→polynomialWeight e=q
def spinCharged (r:ℤ) (η:Spin):Prop:=
  ∀c:Bool,∀s:Ket,η c s≠0→fockWeight c s=r
def charged (q:ℤ) (f:F):Prop:=
  ∀c:Bool,∀s:Ket,∀e:Axis→₀ℕ,(f c s).coeff e≠0→character c s e=q

def scalarResidue (k:ℕ) (q:ℤ) (f:P):Prop:=
  ∀e:Axis→₀ℕ,f.coeff e≠0→(k:ℤ)∣polynomialWeight e-q
def spinResidue (k:ℕ) (r:ℤ) (η:Spin):Prop:=
  ∀c:Bool,∀s:Ket,η c s≠0→(k:ℤ)∣fockWeight c s-r
def residue (k:ℕ) (q:ℤ) (f:F):Prop:=
  ∀c:Bool,∀s:Ket,∀e:Axis→₀ℕ,(f c s).coeff e≠0→(k:ℤ)∣character c s e-q

theorem coefficient_polarize (η:Spin) (f:P) (c:Bool) (s:Ket) (e:Axis→₀ℕ):
    (polarize η f c s).coeff e=η c s*f.coeff e:=by
  rw [polarize_apply,coeff_C_mul]

theorem support_pair {η:Spin} {f:P} {c:Bool} {s:Ket} {e:Axis→₀ℕ}
    (E:(polarize η f c s).coeff e≠0):η c s≠0∧f.coeff e≠0:=by
  rw [coefficient_polarize] at E
  exact ⟨fun h=>E (by rw [h,zero_mul]),fun h=>E (by rw [h,mul_zero])⟩

theorem polarization_charge {q r:ℤ} {f:P} {η:Spin}
    (hf:scalarCharged q f) (hη:spinCharged r η):charged (q+r) (polarize η f):=by
  intro c s e E
  obtain ⟨a,b⟩:=support_pair E
  unfold character
  rw [hf e b,hη c s a]

theorem polarization_residue {k:ℕ} {q r:ℤ} {f:P} {η:Spin}
    (hf:scalarResidue k q f) (hη:spinResidue k r η):residue k (q+r) (polarize η f):=by
  intro c s e E
  obtain ⟨a,b⟩:=support_pair E
  have A:=hf e b
  have B:=hη c s a
  have H:=dvd_add A B
  unfold character
  rw [show polynomialWeight e+fockWeight c s-(q+r)=
    (polynomialWeight e-q)+(fockWeight c s-r) by ring]
  exact H

theorem neutral_preserves_residue {k:ℕ} {q:ℤ} {f:P} {η:Spin}
    (hf:scalarResidue k q f) (hη:spinResidue k 0 η):residue k q (polarize η f):=by
  simpa only [add_zero] using polarization_residue hf hη
theorem alternate_lift_residue {j:ℕ} {q:ℤ} {f:P} {η:Spin}
    (hf:scalarResidue (2*j) q f) (hη:spinResidue (2*j) j η):
    residue (2*j) (q+j) (polarize η f):=
  polarization_residue hf hη

theorem fixed_charge_to_residue {k:ℕ} {q:ℤ} {f:F} (h:charged q f):residue k q f:=by
  intro c s e E
  rw [h c s e E,sub_self]
  exact dvd_zero _

end D4FluxActualScalarSpinChargeCoupling
#print axioms AdS4CFT3.D4FluxActualScalarSpinChargeCoupling.polarization_residue
