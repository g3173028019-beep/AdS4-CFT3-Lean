import AdS4CFT3.BulkDiskMaxwellMagneticBoundary
import AdS4CFT3.BulkDiskMaxwellABJMCurrent

/-!
# Alternate current normalization in the magnetic AdS₄ disk

Take the conventional unit-period connection with J_top=*dA/(2π).
At θ=0 its normalized disk response is 8π⁴R⁴/(15g₄²)|J_top|².
This is the electric formula in the S-dual coupling
g_S²=(2π)²/g₄². In the separated I_ij/|x|⁴ normalization,
C_J C_JS=1/π⁶. The boundary operator and boundary condition are
changed together, not just a contact term or a rescaling of J.
-/
noncomputable section
open Real
namespace AdS4CFT3.BulkDiskModular.Maxwell.Magnetic
open D4FluxHopfCurrentNormalization

def topFlux (ρ Jx Jy : ℝ) : Mode := ⟨2*π*ρ,2*π*Jx,2*π*Jy⟩
def dualCoupling (g2 : ℝ) := (2*π)^2/g2

theorem measured_topological_current (ρ Jx Jy : ℝ) : let j:=topFlux ρ Jx Jy
    strength j 1 2/(2*π)=ρ ∧ strength j 2 0/(2*π)=Jx ∧ strength j 0 1/(2*π)=Jy ∧
    ∀i:Fin 4,strength j 3 i=0 := by
  dsimp only
  obtain ⟨A,B,C,D⟩:=quantization_data (topFlux ρ Jx Jy)
  rw [A,B,C]; dsimp [topFlux]; refine ⟨?_,?_,?_,D⟩ <;> field_simp [pi_ne_zero]

theorem magnetic_disk {L R g2 : ℝ} (LP : 0<L) (rp : 0<R) (g : 0<g2) (ρ Jx Jy : ℝ) :
    modularEnergy L g2 R (topFlux ρ Jx Jy)=8*π^4*R^4/(15*g2)*(ρ^2+Jx^2+Jy^2) := by
  rw [equal_bulk LP rp,integrated_energy LP g rp]; unfold response topFlux energySquare; dsimp
  field_simp [g.ne'] <;> ring

theorem S_disk_dictionary {L R g2 : ℝ} (LP : 0<L) (rp : 0<R) (g : 0<g2) (ρ Jx Jy : ℝ) :
    modularEnergy L g2 R (topFlux ρ Jx Jy)=
      boostEnergy L (dualCoupling g2) R (currentMode (dualCoupling g2) ρ Jx Jy) := by
  have P : 0<dualCoupling g2:=by unfold dualCoupling; positivity
  rw [magnetic_disk LP rp g,normalized_current_energy LP P rp]; unfold dualCoupling; ring

theorem CJ_reciprocity {g2 : ℝ} (g : 0<g2) : CJ (1/g2)*CJ (1/dualCoupling g2)=1/π^6 := by
  unfold CJ dualCoupling; field_simp [pi_ne_zero,g.ne'] <;> ring

theorem distinct_boundary_conditions (ρ Jx Jy : ℝ) :
    (strength (topFlux ρ Jx Jy) 1 2=0 ∧ strength (topFlux ρ Jx Jy) 2 0=0 ∧ strength (topFlux ρ Jx Jy) 0 1=0)
      ↔ ρ=0 ∧ Jx=0 ∧ Jy=0 := by simp [strength,form,frame,topFlux,pi_ne_zero]

#print axioms measured_topological_current
#print axioms S_disk_dictionary
#print axioms CJ_reciprocity
end AdS4CFT3.BulkDiskModular.Maxwell.Magnetic
