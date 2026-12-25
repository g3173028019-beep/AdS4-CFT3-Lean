import AdS4CFT3.D4FluxActualTensorHarmonicLift

/-! # Three nondegenerate divergence-lift eigenvalues

In degree q=n+1≥1 the polynomial operator div(liftTF) has
eigenvalues (n+5)(n+8)/(n+4) on tangent vector harmonics,
3(n+6)(n+8)/[4(n+4)] on gradients of harmonic scalars,
and 2(n+5)(n+7)/(n+4) on harmonic top-radial lifts.
The identities here are substitutions in the actual
Cartesian polynomial divergence computed earlier. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorDivergenceEigen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualScalarHarmonicTop
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorVectorDecomposition
open D4FluxActualTensorHarmonicLift
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open MvPolynomial (X pderiv pderiv_mul)

def tangentRate (n:ℕ):ℂ:=((n:ℂ)+5)*((n:ℂ)+8)/((n:ℂ)+4)
def gradientRate (n:ℕ):ℂ:=3*((n:ℂ)+6)*((n:ℂ)+8)/(4*((n:ℂ)+4))
def radialRate (n:ℕ):ℂ:=2*((n:ℂ)+5)*((n:ℂ)+7)/((n:ℂ)+4)
theorem shift_ne (n c:ℕ) (h:0<c):((n:ℂ)+(c:ℂ))≠0:=by exact_mod_cast (by omega:n+c≠0)
theorem tangentRate_ne (n:ℕ):tangentRate n≠0:=by
  unfold tangentRate
  exact div_ne_zero (mul_ne_zero (shift_ne n 5 (by decide)) (shift_ne n 8 (by decide))) (shift_ne n 4 (by decide))
theorem gradientRate_ne (n:ℕ):gradientRate n≠0:=by
  unfold gradientRate
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (shift_ne n 6 (by decide))) (shift_ne n 8 (by decide)))
    (mul_ne_zero (by norm_num) (shift_ne n 4 (by decide)))
theorem radialRate_ne (n:ℕ):radialRate n≠0:=by
  unfold radialRate
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (shift_ne n 5 (by decide))) (shift_ne n 7 (by decide)))
    (shift_ne n 4 (by decide))
theorem tangent_coeff (n:ℕ):A (n+1)=tangentRate n:=by
  unfold A coeffTop tangentRate
  push_cast
  rw [show (n:ℂ)+1+3=(n:ℂ)+4 by ring]
  field_simp [show (n:ℂ)+4≠0 from shift_ne n 4 (by decide)]
  ring
theorem gradient_coeff (n:ℕ):A (n+1)+C (n+1)*((n:ℂ)+2)=gradientRate n:=by
  unfold A C coeffTop gradientRate
  push_cast
  rw [show (n:ℂ)+1+3=(n:ℂ)+4 by ring]
  field_simp [show (n:ℂ)+4≠0 from shift_ne n 4 (by decide)]
  ring
def radNorm (n:ℕ):ℂ:=((n:ℂ)+6)/(2*((n:ℂ)+3))
theorem radial_coeff (n:ℕ):
    A (n+1)+B (n+1)*radialCoeff n+2*C (n+1)*radNorm n=radialRate n:=by
  rw [radial_div_coefficient]
  unfold A B C radNorm radialRate coeffTop
  push_cast
  rw [show (n:ℂ)+1+3=(n:ℂ)+4 by ring]
  field_simp [show (n:ℂ)+4≠0 from shift_ne n 4 (by decide),
    show (n:ℂ)+3≠0 from shift_ne n 3 (by decide)]
  ring
theorem radial_derivative_coeff (n:ℕ):
    -(A (n+1)*coeffTop n)+C (n+1)*radNorm n+D (n+1)*radialCoeff n=
      -(radialRate n*coeffTop n):=by
  rw [radial_div_coefficient]
  unfold A C D radNorm radialRate coeffTop
  push_cast
  rw [show (n:ℂ)+1+3=(n:ℂ)+4 by ring]
  field_simp [show (n:ℂ)+4≠0 from shift_ne n 4 (by decide),
    show (n:ℂ)+3≠0 from shift_ne n 3 (by decide)]
  ring

theorem tangent_eigen {n:ℕ} {t:VecField} (ht:vH (n+1) t) (hd:vD t=0) (hx:vN t=0):
    (fun j=>divergence (liftTF (n+1) t) j)=tangentRate n • t:=by
  funext j
  simp only [lift_div ht,hd,hx,map_zero,mul_zero,smul_zero,add_zero,tangent_coeff,Pi.smul_apply]
theorem gradient_eigen {n:ℕ} {f:P} (hf:scalarHarmonic (n+2) f):
    (fun j=>divergence (liftTF (n+1) (grad f)) j)=gradientRate n • grad f:=by
  funext j
  simp only [lift_div (grad_top_h hf),div_grad,hf.2,normal_grad,hf.1,partial_smul,map_zero,
    mul_zero,smul_zero,add_zero]
  change A (n+1) • pderiv j f+C (n+1) • (((n+2:ℕ):ℂ) • pderiv j f)=_
  rw [smul_smul,←add_smul,Nat.cast_add,Nat.cast_ofNat,gradient_coeff]
  rfl
theorem radial_eigen {n:ℕ} {f:P} (hf:scalarHarmonic n f):
    (fun j=>divergence (liftTF (n+1) (radial n f)) j)=radialRate n • radial n f:=by
  funext j
  rw [lift_div (radial_h hf),radial_div_exact hf,radial_normal_exact hf]
  change A (n+1) • top n j f+B (n+1) • (X j*(radialCoeff n • f))+
    C (n+1) • pderiv j (radNorm n • (r2*f))+
    D (n+1) • (r2*pderiv j (radialCoeff n • f))=radialRate n • top n j f
  simp only [top,partial_smul,pderiv_mul,r2_partial,smul_mul_assoc,mul_smul_comm,
    smul_sub,smul_smul,smul_add]
  calc
    _=(A (n+1)+B (n+1)*radialCoeff n+2*C (n+1)*radNorm n) • (X j*f)+
        (-(A (n+1)*coeffTop n)+C (n+1)*radNorm n+D (n+1)*radialCoeff n) •
          (r2*pderiv j f):=by module
    _=_:=by rw [radial_coeff,radial_derivative_coeff,neg_smul];abel
end AdS4CFT3.D4FluxActualTensorDivergenceEigen
#print axioms AdS4CFT3.D4FluxActualTensorDivergenceEigen.radial_eigen
