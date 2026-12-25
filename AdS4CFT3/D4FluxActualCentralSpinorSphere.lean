import AdS4CFT3.D4FluxActualScalarSpinNormIntertwiner
import AdS4CFT3.D4FluxActualFermionCentralCharacter

/-! # Genuine antipodal central spin / vector-spinor character on the sphere

At k=2 the actual Hopf deck rotation is the real antipode.
The actual Fock spin lift is the phase of occupation weight
and hence its value at angle π is exactly the chirality
parity. A vector-spinor ambient index contributes one
further minus sign. The genuine homogeneous polynomial
evaluation at the antipode contributes (−1)^p.

Combine these actual geometric and Fock factors to obtain
the pointwise physical central character on every
homogeneous fixed-Weyl sphere field. The statement also
applies to a normal-transformed positive branch by
its degree-p+1 normal-slash polynomial. This is the
actual lift on fields, in contrast with the earlier
finite null coefficient parity alone.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCentralSpinorSphere
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaActualEulerHomogeneity (actual_hom_iff)
open D4FluxRaritaPolynomialGrades (hom hom_slash)
open D4FluxRaritaWeylCliffordAlgebra (slash Axis)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualFermionCentralCharacter (chiralityBit fockWeight occupation_parity)
open D4FluxActualRealScalarSpinGradientNorm (Field)
open D4FluxActualFormCircleCharacter (phase angle phase_add_charge phase_zero_charge deck_phase_iff)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

def antipode (n:Sphere):Sphere:=⟨fun i=> -n.1 i,by
  change (∑i:Axis,(-n.1 i)^2)=1
  have H:(∑i:Axis,n.1 i^2)=1:=n.2
  simpa [neg_sq] using H⟩
theorem antipode_complex (n:Sphere):complexify (antipode n).1=(-1:ℂ) • complexify n.1:=by
  funext i
  change ((-n.1 i:ℝ):ℂ)=(-1:ℂ)*(n.1 i:ℂ)
  simp

theorem phase_one_central:phase 1 (angle 2)= -1:=by
  have E:angle 2=Real.pi:=by unfold angle;norm_num
  rw [E]
  unfold phase
  change Complex.exp (Complex.I*(1:ℂ)*(Real.pi:ℂ))= -1
  rw [mul_one,mul_comm,Complex.exp_pi_mul_I]
theorem phase_degree_central (p:ℕ):phase (p:ℤ) (angle 2)=(-1:ℂ)^p:=by
  induction p with
  | zero=>simp [phase_zero_charge]
  | succ p IH=>rw [Nat.cast_succ,phase_add_charge,IH,phase_one_central,pow_succ]

theorem homogeneous_antipode {p:ℕ} {f:P} (h:f.IsHomogeneous p) (n:Sphere):
    evalPoly f (antipode n)=phase (p:ℤ) (angle 2)*evalPoly f n:=by
  rw [eval_apply,eval_apply,antipode_complex,h.eval_smul,phase_degree_central] <;>rfl

theorem actual_spin_lift_central (b:Bool) (s:Ket):
    phase (fockWeight b s) (angle 2)=phase (chiralityBit b) (angle 2):=
  (deck_phase_iff (by decide:0<2) _ _).mpr (occupation_parity b s)

def centralField (b slot:Bool) (w:Field) (n:Sphere) (s:Ket):ℂ:=
  phase (fockWeight b s) (angle 2)*phase (chiralityBit slot) (angle 2)*w s (antipode n)

theorem exact_homogeneous_field_central {p:ℕ} {f:F} (h:hom actual (p:ℂ) f)
    (b slot:Bool) (n:Sphere) (s:Ket):
    centralField b slot (evaluated b f) n s=
      phase ((p:ℤ)+chiralityBit b+chiralityBit slot) (angle 2)*evaluated b f s n:=by
  have H:=(actual_hom_iff _ _).mp h b s
  unfold centralField evaluated
  rw [actual_spin_lift_central,homogeneous_antipode H,phase_add_charge,phase_add_charge]
  ring

theorem normal_branch_central {p:ℕ} {f:F} (h:hom actual (p:ℂ) f)
    (b slot:Bool) (n:Sphere) (s:Ket):
    centralField b slot (evaluated b (slash actual f)) n s=
      phase (((p+1:ℕ):ℤ)+chiralityBit b+chiralityBit slot) (angle 2)*
        evaluated b (slash actual f) s n:=by
  have H:hom actual ((p+1:ℕ):ℂ) (slash actual f):=by
    rw [Nat.cast_succ]
    exact hom_slash h
  exact exact_homogeneous_field_central H b slot n s

end D4FluxActualCentralSpinorSphere
#print axioms AdS4CFT3.D4FluxActualCentralSpinorSphere.exact_homogeneous_field_central
