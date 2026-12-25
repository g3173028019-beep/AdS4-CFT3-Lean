import AdS4CFT3.D4FluxActualScalarSpinHarmonicCoupling
import AdS4CFT3.D4FluxActualOrdinarySphereModes
import AdS4CFT3.D4FluxActualFermionMassLevel

/-! # The scalar–constant-spinor intertwiner on the actual sphere

Apply the exact ambient two-term Fischer split to the
actual ordinary spherical Dirac differential jets. The
upper monogenic degree n+1 coefficient has eigenvalue
−(n+1+7/2), while the differentiated lower degree n
coefficient, normal-multiplied, has +(n+7/2). The physical
scalar-polarized spinor field is exactly the sum of their
evaluated sphere fields; no pointwise identification
with a charge table is needed.

This is the explicit local scalar × constant Killing-frame
spinor angular intertwining relation. The choice of
constant Killing-frame polarization and the original
Freund–Rubin mass operators are the physical input.
It does not establish all coupled gravitino/gauge
supersymmetry transformations of the full eleven-
dimensional interacting action.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarSpinSphereIntertwiner
open D4FluxActualScalarSpinHarmonicCoupling (Spin polarize scalar_spin_harmonic)
open D4FluxActualDiracLaplacianFischer (lower upper upper_mono lower_mono reconstructed)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxRaritaActualPolynomialOps (P actual)
open D4FluxRaritaWeylCliffordAlgebra (slash)
open D4FluxRaritaPolynomialGrades (mono)
open D4FluxActualOrdinarySphereModes (value angularD ordinary_negative ordinary_positive)
open D4FluxRaritaPolynomialFieldJets (evaluate)
open D4FluxAmbientSphereCliffordSplit (X unit)
open D4FluxFreundRubinSpinorMassOperators (angularValue signed canonicalRS traceDirac first_order rsMass chiMass)
set_option backward.isDefEq.respectTransparency false

theorem sphere_pair {n:ℕ} {f:P} (hf:scalarHarmonic (n+1) f) (η:Spin)
    (x:X) (hx:unit x):
    let u:=upper actual (n:ℂ) (polarize η f)
    let v:=lower actual (n:ℂ) (polarize η f)
    value x (polarize η f)=value x u+value x (slash actual v) ∧
      angularD x u= -(((n+1:ℕ):ℂ)+7/2) • value x u ∧
      angularD x (slash actual v)=((n:ℂ)+7/2) • value x (slash actual v):=by
  dsimp only
  have H:=scalar_spin_harmonic hf η
  rw [Nat.cast_succ] at H
  have hN:8+2*(n:ℂ)≠0:=by exact_mod_cast (by omega:8+2*n≠0)
  have U:mono actual ((n+1:ℕ):ℂ) (upper actual (n:ℂ) (polarize η f)):=by
    rw [Nat.cast_succ];exact upper_mono H hN
  have V:=lower_mono H
  refine ⟨?_,ordinary_negative (n+1) x hx _ U,ordinary_positive n x hx _ V⟩
  have E:=congrArg (evaluate x) (reconstructed actual (n:ℂ) (polarize η f))
  rw [map_add] at E
  exact E.symm

theorem physical_spinor_pair {R:ℝ} (hR:R≠0) {n:ℕ} {f:P}
    (hf:scalarHarmonic (n+1) f) (η:Spin) (x:X) (hx:unit x):
    let u:=upper actual (n:ℂ) (polarize η f)
    let v:=slash actual (lower actual (n:ℂ) (polarize η f))
    canonicalRS R (value x u) ((R:ℂ)⁻¹ • angularD x u)=
      (rsMass (n+1) false:ℂ) • value x u ∧
    traceDirac R (value x u) ((R:ℂ)⁻¹ • angularD x u)=
      (chiMass (n+1) false:ℂ) • value x u ∧
    canonicalRS R (value x v) ((R:ℂ)⁻¹ • angularD x v)=
      (rsMass n true:ℂ) • value x v ∧
    traceDirac R (value x v) ((R:ℂ)⁻¹ • angularD x v)=
      (chiMass n true:ℂ) • value x v:=by
  dsimp only
  have E:=sphere_pair hf η x hx
  dsimp only at E
  have A:((R:ℂ)⁻¹ • angularD x (upper actual (n:ℂ) (polarize η f)))=
      angularValue (n+1) R false • value x (upper actual (n:ℂ) (polarize η f)):=by
    rw [E.2.1,smul_smul]
    congr 1
    unfold angularValue signed
    push_cast
    simp [div_eq_mul_inv,mul_comm]
  have B:((R:ℂ)⁻¹ • angularD x (slash actual (lower actual (n:ℂ) (polarize η f))))=
      angularValue n R true • value x (slash actual (lower actual (n:ℂ) (polarize η f))):=by
    rw [E.2.2,smul_smul]
    congr 1
    unfold angularValue signed
    push_cast
    simp [div_eq_mul_inv,mul_comm]
  obtain ⟨a,b⟩:=first_order hR (n+1) false _ _ A
  obtain ⟨c,d⟩:=first_order hR n true _ _ B
  exact ⟨a,b,c,d⟩

end D4FluxActualScalarSpinSphereIntertwiner
#print axioms AdS4CFT3.D4FluxActualScalarSpinSphereIntertwiner.physical_spinor_pair
