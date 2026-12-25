import AdS4CFT3.BulkDiskMaxwellFourierMode

/-!
# Physical Fourier-mode stress and a phase-complementary pair

Contract the actual Maxwell stress with both time normals, retaining
the tangential electric field. The sum of squared amplitudes of the
two quadrature modes is independent of transverse position and is
a² cosh(2kz). This is a sum of two energies (or phase average), not
the energy of a coherent superposition with discarded cross terms.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell.Fourier

def fieldNorm (L : ℝ) (a k θ : ℝ) (X : Vec) :=
  ((X 3)^2/L^2)^2*∑i:Fin 4,∑j:Fin 4,sign i*sign j*strength a k θ X i j^2
def stress (L g2 a k θ : ℝ) (X U V : Vec) := 1/g2*
  ((X 3)^2/L^2*mink (fun i=>field a k θ X U (frame i)) (fun i=>field a k θ X V (frame i))-
    metric L X U V/4*fieldNorm L a k θ X)

theorem actual_norm (L a k θ : ℝ) (X : Vec) :
    fieldNorm L a k θ X= -2*((X 3)^2/L^2)^2*localSq a k θ (X 1) (X 3) := by
  simp [fieldNorm,Fin.sum_univ_four,sign,strength,field,electric,frame,localSq]; ring

theorem stress_time {L z : ℝ} (LP : 0<L) (Z : 0<z) (g2 a k θ x y u v : ℝ) :
    stress L g2 a k θ (v4 0 x y z) (v4 u 0 0 0) (v4 v 0 0 0)=
      z^2/(2*g2*L^2)*u*v*localSq a k θ x z := by
  unfold stress; rw [actual_norm]; unfold metric mink field electric frame v4 localSq
  simp; by_cases G:g2=0
  · simp [G]
  · field_simp [LP.ne',Z.ne',G] <;> ring

def localDensity (L g2 R a k θ x₀ y₀ z ρ φ : ℝ) :=
  let X:=v4 0 (x₀+ρ*cos φ) (y₀+ρ*sin φ) z
  sliceVolume L z ρ*stress L g2 a k θ X (futureNormal L z) (boost R (v4 0 ρ 0 z))
def diskEnergy (L g2 R a k θ x₀ y₀ : ℝ) :=
  ∫z in (0:ℝ)..R,∫ρ in (0:ℝ)..crossRadius R z,∫φ in (0:ℝ)..2*π,localDensity L g2 R a k θ x₀ y₀ z ρ φ
def pairKernel (L g2 R a k θ x₀ y₀ z ρ φ : ℝ) :=
  localDensity L g2 R a k θ x₀ y₀ z ρ φ+
  localDensity L g2 R a k (θ+π/2) x₀ y₀ z ρ φ
def pairEnergy (L g2 R a k θ x₀ y₀ : ℝ) :=
  ∫z in (0:ℝ)..R,∫ρ in (0:ℝ)..crossRadius R z,∫φ in (0:ℝ)..2*π,pairKernel L g2 R a k θ x₀ y₀ z ρ φ

theorem actual_density {L z g2 R : ℝ} (LP : 0<L) (Z : 0<z) (g : 0<g2) (rp : 0<R)
    (a k θ x₀ y₀ ρ φ : ℝ) :
    localDensity L g2 R a k θ x₀ y₀ z ρ φ=(π/(2*g2*R)*(ρ*(R^2-z^2-ρ^2)))*
      localSq a k θ (x₀+ρ*cos φ) z := by
  unfold localDensity futureNormal; dsimp only; rw [center_time,stress_time LP Z]; unfold sliceVolume
  simp only [zero_pow (by decide : (2:ℕ)≠0),sub_zero]; field_simp [LP.ne',Z.ne',g.ne',rp.ne'] <;> ring

theorem pair_density {L z g2 R : ℝ} (LP : 0<L) (Z : 0<z) (g : 0<g2) (rp : 0<R)
    (a k θ x₀ y₀ ρ φ : ℝ) :
    pairKernel L g2 R a k θ x₀ y₀ z ρ φ=π/(2*g2*R)*(ρ*(R^2-z^2-ρ^2))*a^2*cosh (2*k*z) := by
  unfold pairKernel; rw [actual_density LP Z g rp,actual_density LP Z g rp,←mul_add,paired_square]; ring

theorem pair_integral {L g2 R : ℝ} (LP : 0<L) (g : 0<g2) (rp : 0<R) (a k θ x y : ℝ) :
    pairEnergy L g2 R a k θ x y=(π^2*a^2/(4*g2*R))*
      ∫z in (0:ℝ)..R,(R^2-z^2)^2*cosh (2*k*z) := by
  let C:=π^2*a^2/(g2*R)
  unfold pairEnergy; rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr_uIoo
  intro z Z; rw [uIoo_of_le rp.le] at Z
  have P : 0≤R^2-z^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr Z.2.le) (show 0≤R+z by linarith only [rp,Z.1])]
  calc _=∫ρ in (0:ℝ)..crossRadius R z,(C*cosh (2*k*z))*(ρ*(R^2-z^2-ρ^2)) := by
         apply intervalIntegral.integral_congr; intro ρ _
         simp_rw [pair_density LP Z.1 g rp a k θ x y ρ]; rw [intervalIntegral.integral_const]
         simp only [sub_zero,smul_eq_mul]; unfold C; ring
       _=_ := by rw [intervalIntegral.integral_const_mul,transverse_integral P]; unfold C; ring

#print axioms stress_time
#print axioms pair_integral
end AdS4CFT3.BulkDiskModular.Maxwell.Fourier
