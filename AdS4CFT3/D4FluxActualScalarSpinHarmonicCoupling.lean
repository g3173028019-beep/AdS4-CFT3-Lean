import AdS4CFT3.D4FluxActualDiracLaplacianFischer
import AdS4CFT3.D4FluxActualTensorPolynomialTT
import AdS4CFT3.D4FluxRaritaActualEulerHomogeneity

/-! # Actual scalar harmonic times constant Fock polarization

Use the exact same Cartesian polynomial coefficient
ring as the previously proved scalar Haar angular tower.
Multiply a true scalar harmonic by a constant spin
polarization. The new Clifford-square theorem proves
that the result is an actual homogeneous harmonic
spinor. Apply the genuine two-term Fischer splitting:
the Dirac gradient lies in degree ℓ−1 monogenic
spinors, while subtracting the corresponding normal
partner leaves degree ℓ monogenic spinors.

This is a genuine linear local angular scalar/spinor
coupling, with the usual constant-spinor/Killing-spinor
identification as physical input. It is not an assumed
multiplet representation or the full bulk SUSY variation.
Individual spinor polarizations can annihilate some
scalar harmonics under the Dirac gradient; no false
injectivity assertion about that single map is made.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarSpinHarmonicCoupling
open D4FluxRaritaActualPolynomialOps (P F actual dp gp dp_apply gp_apply)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler actual_euler)
open D4FluxRaritaWeylCliffordAlgebra (Axis D slash Euler D_apply slash_apply)
open D4FluxRaritaPolynomialGrades (mono hom)
open D4FluxActualTensorPolynomialTT (scalarHarmonic scalarLap scalarLap_apply)
open D4FluxActualDiracLaplacianFischer (lap harmonic lower upper dirac_square lower_mono upper_mono reconstructed exact_fischer)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

abbrev Spin:=Bool→Ket→ℂ
def polarize (η:Spin):P→ₗ[ℂ] F where
  toFun f c s:=C (η c s)*f
  map_add' f g:=by funext c s;simp [mul_add]
  map_smul' a f:=by funext c s;simp [MvPolynomial.smul_eq_C_mul];ring

theorem polarize_apply (η:Spin) (f:P) (c:Bool) (s:Ket):
    polarize η f c s=C (η c s)*f:=rfl
theorem euler_constant_mul (a:ℂ) (f:P):
    scalarEuler (C a*f)=C a*scalarEuler f:=by
  unfold scalarEuler
  simp only [pderiv_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem lap_constant_mul (a:ℂ) (f:P):
    scalarLap (C a*f)=C a*scalarLap f:=by
  simp only [scalarLap_apply,pderiv_C_mul,Finset.mul_sum]
theorem component_lap (f:F) (c:Bool) (s:Ket):
    lap actual f c s=scalarLap (f c s):=by
  rw [scalarLap_apply]
  unfold lap
  simp only [Finset.sum_apply,D4FluxRaritaActualPolynomialOps.actual,dp_apply]

theorem scalar_spin_harmonic {n:ℕ} {f:P} (hf:scalarHarmonic n f) (η:Spin):
    harmonic actual (n:ℂ) (polarize η f):=by
  refine ⟨?_,?_⟩
  · unfold hom
    funext c s
    rw [actual_euler,polarize_apply,euler_constant_mul,hf.1]
    change C (η c s)*((n:ℂ) • f)=(n:ℂ) • (C (η c s)*f)
    rw [mul_smul_comm]
  · funext c s
    rw [component_lap,polarize_apply,lap_constant_mul,hf.2,mul_zero]
    rfl
theorem dirac_gradient {n:ℕ} {f:P} (hf:scalarHarmonic (n+1) f) (η:Spin):
    mono actual (n:ℂ) (D actual (polarize η f)):=by
  have H:=scalar_spin_harmonic hf η
  refine ⟨?_,by rw [dirac_square];exact H.2⟩
  have E:=D4FluxRaritaPolynomialGrades.hom_D H.1
  rw [show ((n+1:ℕ):ℂ)-1=(n:ℂ) by push_cast;ring] at E
  exact E

def supported (b:Bool) (f:F):Prop:=∀c,c≠b→∀s,f c s=0

theorem constant_chiral (b:Bool) (η:Spin) (f:P)
    (H:∀c,c≠b→∀s,η c s=0):supported b (polarize η f):=by
  intro c hc s
  rw [polarize_apply,H c hc s,map_zero,zero_mul]
theorem D_chiral {b:Bool} {f:F} (H:supported b f):supported (!b) (D actual f):=by
  intro c hc s
  have E:(!c)≠b:=by cases b <;>cases c <;>simp_all
  simp only [D_apply,Finset.sum_apply,D4FluxRaritaActualPolynomialOps.actual,gp_apply,dp_apply,
    H (!c) E, map_zero,mul_zero,Finset.sum_const_zero]
theorem slash_chiral {b:Bool} {f:F} (H:supported b f):supported (!b) (slash actual f):=by
  intro c hc s
  have E:(!c)≠b:=by cases b <;>cases c <;>simp_all
  simp only [slash_apply,Finset.sum_apply,D4FluxRaritaActualPolynomialOps.actual,gp_apply,
    D4FluxRaritaActualPolynomialOps.x_apply,H (!c) E,mul_zero,Finset.sum_const_zero]

theorem lower_chiral {b:Bool} (n:ℕ) {f:F} (H:supported b f):
    supported (!b) (lower actual (n:ℂ) f):=by
  intro c hc s
  change (8+2*(n:ℂ))⁻¹ • D actual f c s=0
  rw [D_chiral H c hc,smul_zero]
theorem upper_chiral {b:Bool} (n:ℕ) {f:F} (H:supported b f):
    supported b (upper actual (n:ℂ) f):=by
  have E:=slash_chiral (lower_chiral n H)
  rw [Bool.not_not] at E
  intro c hc s
  change f c s-slash actual (lower actual (n:ℂ) f) c s=0
  rw [H c hc s,E c hc s,sub_self]

theorem two_ordinary_families {n:ℕ} {f:P} (hf:scalarHarmonic (n+1) f) (η:Spin):
    ∃!uv:F×F,mono actual ((n:ℂ)+1) uv.1∧mono actual (n:ℂ) uv.2∧
      uv.1+slash actual uv.2=polarize η f:=by
  have H:=scalar_spin_harmonic hf η
  rw [Nat.cast_succ] at H
  apply exact_fischer H
  exact_mod_cast (by omega:8+2*n≠0)

theorem two_ordinary_chiral {n:ℕ} {f:P} (hf:scalarHarmonic (n+1) f) (η:Spin)
    (b:Bool) (hb:∀c,c≠b→∀s,η c s=0):
    mono actual ((n:ℂ)+1) (upper actual (n:ℂ) (polarize η f))∧
    supported b (upper actual (n:ℂ) (polarize η f))∧
    mono actual (n:ℂ) (lower actual (n:ℂ) (polarize η f))∧
    supported (!b) (lower actual (n:ℂ) (polarize η f))∧
    upper actual (n:ℂ) (polarize η f)+slash actual (lower actual (n:ℂ) (polarize η f))=polarize η f:=by
  have H:=scalar_spin_harmonic hf η
  rw [Nat.cast_succ] at H
  have E:=constant_chiral b η f hb
  have NZ:8+2*(n:ℂ)≠0:=by exact_mod_cast (by omega:8+2*n≠0)
  exact ⟨upper_mono H NZ,upper_chiral n E,lower_mono H,lower_chiral n E,reconstructed _ _ _⟩

end D4FluxActualScalarSpinHarmonicCoupling
#print axioms AdS4CFT3.D4FluxActualScalarSpinHarmonicCoupling.two_ordinary_chiral
