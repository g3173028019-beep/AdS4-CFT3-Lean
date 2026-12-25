import AdS4CFT3.ThermalHairPolarIngoingSchur
import AdS4CFT3.ThermalHairPolarFluxConservation

/-!
# The actual CP48 constraint hyperplane and the canonical flux stencil

This bridge uses the archived names rather than defining another
equilibrium or another spectral equation. The compact slope divides by
Z but the symplectic formula itself does not. The archived point has
positive Z, and the two elimination orders agree on its physical plane.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Hamilton

theorem archived_transverse (r d s Z p b γ lam z : ℂ) (w : Cell) :
    transverseSlope r d s Z p b γ lam z w=hamiltonLoad r d s p b γ lam z w/Z := by
  dsimp [transverseSlope,hamiltonLoad];ring

theorem archived_mixed_row {r s Z : ℂ} (rn : r≠0) (sn : s≠0) (en : Z≠0)
    (d p b γ lam z : ℂ) (w : Cell) :
    contracted (covector r d s Z p b γ lam z) w=
      Z*r^2*s*(lam*d*w 1/(2*r^2)+z*(w 0/r-2*transverseSlope r d s Z p b γ lam z w+(Z/s-2/r)*w 2-2*γ*p*w 3)) := by
  dsimp [contracted,covector,row0,row1,row2,row3,row4,transverseSlope]
  field_simp [rn,sn,en] <;> ring

theorem archived_physical_stencil {r s Z z : ℂ} (rn : r≠0) (sn : s≠0) (en : Z≠0) (zn : z≠0)
    (d p b mass γ lam : ℂ) (w : Cell) (K : contracted (covector r d s Z p b γ lam z) w=0) :
    vectorField r d s Z p b mass γ lam z w=velocity r d s Z p b mass γ lam z w ∧
    diagonal r d s Z p b γ lam z w=0 := by
  rw [archived_mixed_row rn sn en] at K
  have h:=(mul_eq_zero.mp K).resolve_left (mul_ne_zero (mul_ne_zero en (pow_ne_zero _ rn)) sn)
  have eq:transverseSlope r d s Z p b γ lam z w=offSlope r d s Z p γ lam z w:=
    (offSlope_iff rn sn zn d Z p γ lam w _).mp h
  constructor
  · dsimp only [vectorField,velocity];rw [eq]
    funext i;fin_cases i <;> dsimp [pack] <;> field_simp [sn] <;> ring
  · unfold diagonal;rw [←eq,archived_transverse];field_simp [en]

theorem archived_trajectory {R : ℝ} {d s Z p b mass : ℝ→ℂ} {γ lam z : ℂ}
    (G : Background R d s Z p b) (zn : z≠0) (Zp : ∀r,R<r → Z r≠0) {w : ℝ→Cell}
    (V : ∀r,R<r → HasDerivAt w (vectorField r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z (w r)) r)
    (K : ∀r,R<r → contracted (covector r (d r) (s r) (Z r) (p r) (b r) γ lam z) (w r)=0) :
    OnShell R d s Z p b mass γ lam z w := by
  have eq (r : ℝ) (e : R<r):=archived_physical_stencil (Complex.ofReal_ne_zero.mpr (G.radius.trans e).ne')
    (G.positiveSpeed r e) (Zp r e) zn (d r) (p r) (b r) (mass r) γ lam (w r) (K r e)
  constructor
  · intro r e i
    rw [←(eq r e).1]
    exact (hasDerivAt_pi.mp (V r e)) i
  · exact fun r e=>(eq r e).2

#print axioms archived_trajectory
end AdS4CFT3.Scalar.Thermal.Polar.Flux
