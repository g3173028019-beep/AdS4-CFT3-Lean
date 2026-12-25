import AdS4CFT3.BulkDiskMaxwellMode
import AdS4CFT3.BulkDiskScalarModularEnergy

/-!
# Integrated Maxwell boost energy of a boundary disk

The physical future unit normal, the actual AdS Killing boost, and
the proper volume element cancel all conformal factors in four bulk
dimensions. The full wedge integral is 2π²R⁴/(15g₄²) times the
Euclidean squared norm of the three normalizable Maxwell amplitudes.
Lorentz covariance is a joint transformation of the region and state:
for disk timelike unit u the scalar is 2(u·j)²+j², not just j².
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell

def density (L g2 R : ℝ) (j : Mode) (z ρ : ℝ) :=
  sliceVolume L z ρ*tensor L g2 j (v4 0 ρ 0 z) (futureNormal L z) (boost R (v4 0 ρ 0 z))
def boostEnergy (L g2 R : ℝ) (j : Mode) := 2*π*∫z in (0:ℝ)..R,∫ρ in (0:ℝ)..crossRadius R z,density L g2 R j z ρ
def response (g2 R : ℝ) (j : Mode) := 2*π^2/(15*g2)*R^4*energySquare j

theorem density_conformal {L z : ℝ} (lp : 0<L) (Z : 0<z) (g2 R : ℝ) (j : Mode) (ρ : ℝ) :
    density L g2 R j z ρ=(π*energySquare j/(2*g2*R))*(ρ*(R^2-z^2-ρ^2)) := by
  unfold density futureNormal; rw [center_time,time_tensor lp Z]; unfold sliceVolume
  simp only [zero_pow (by decide : (2:ℕ)≠0),sub_zero]
  by_cases g:g2=0
  · simp [g]
  by_cases r:R=0
  · simp [r]
  field_simp [lp.ne',Z.ne',g,r] <;> ring

theorem flat_ball_moment {R : ℝ} (r : 0<R) :
    (∫z in (0:ℝ)..R,(R^2-z^2)^2)=8*R^5/15 := by
  have H:=eval_moment (p:=(0:ℝ)) r (by norm_num)
  norm_num [wedgeMoment,Real.rpow_ofNat] at H ⊢; exact H

theorem integrated_energy {L g2 R : ℝ} (lp : 0<L) (g : 0<g2) (r : 0<R) (j : Mode) :
    boostEnergy L g2 R j=response g2 R j := by
  let C:=π*energySquare j/(2*g2*R)
  have V : (∫z in (0:ℝ)..R,∫ρ in (0:ℝ)..crossRadius R z,density L g2 R j z ρ)=
      C/4*(∫z in (0:ℝ)..R,(R^2-z^2)^2) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo; intro z Z; rw [uIoo_of_le r.le] at Z
    have K : 0≤R^2-z^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr Z.2.le) (show 0≤R+z by linarith only [r,Z.1])]
    calc _ = ∫ρ in (0:ℝ)..crossRadius R z,C*(ρ*(R^2-z^2-ρ^2)) :=
           intervalIntegral.integral_congr (fun ρ _=>density_conformal lp Z.1 g2 R j ρ)
         _ = _ := by rw [intervalIntegral.integral_const_mul,transverse_integral K]; ring
  unfold boostEnergy response; rw [V,flat_ball_moment r]; unfold C
  field_simp [r.ne',g.ne'] <;> ring

def currentMode (g2 ρ Jx Jy : ℝ) : Mode := ⟨g2*ρ,g2*Jx,g2*Jy⟩
def boostMode (j : Mode) (η : ℝ) : Mode :=
  ⟨cosh η*j.e-sinh η*j.jx,cosh η*j.jx-sinh η*j.e,j.jy⟩

theorem normalized_current_energy {L g2 R : ℝ} (lp : 0<L) (g : 0<g2) (r : 0<R) (ρ Jx Jy : ℝ) :
    boostEnergy L g2 R (currentMode g2 ρ Jx Jy)=2*π^2*g2*R^4/15*(ρ^2+Jx^2+Jy^2) := by
  rw [integrated_energy lp g r]; unfold response energySquare currentMode; dsimp only
  field_simp [g.ne'] <;> ring

theorem boost_invariant_norm (j : Mode) (η : ℝ) : fluxSquare (boostMode j η)=fluxSquare j := by
  have c:=cosh_sq_sub_sinh_sq η
  unfold fluxSquare boostMode; dsimp only
  linear_combination (norm:=ring_nf) (j.jx^2-j.e^2)*c

theorem observer_readout (j : Mode) (η : ℝ) :
    energySquare (boostMode j η)=2*(cosh η*j.e-sinh η*j.jx)^2+fluxSquare j := by
  rw [invariant_ball_readout,boost_invariant_norm]; rfl

theorem moving_density_disk {L g2 R : ℝ} (lp : 0<L) (g : 0<g2) (r : 0<R) (ρ η : ℝ) :
    boostEnergy L g2 R (boostMode (currentMode g2 ρ 0 0) η)=
      (2*π^2*g2*R^4/15)*ρ^2*cosh (2*η) := by
  rw [integrated_energy lp g r,cosh_two_mul]; unfold response energySquare boostMode currentMode
  dsimp; field_simp [g.ne'] <;> ring

theorem nonnegative_response {g2 R : ℝ} (g : 0<g2) (j : Mode) : 0≤response g2 R j := by
  have e:=positive_density j; unfold response; positivity

#print axioms integrated_energy
#print axioms normalized_current_energy
#print axioms moving_density_disk
end AdS4CFT3.BulkDiskModular.Maxwell
