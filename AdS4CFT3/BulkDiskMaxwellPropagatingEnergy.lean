import AdS4CFT3.BulkDiskMaxwellPropagatingMode
import AdS4CFT3.BulkDiskMaxwellPairedEnergy

/-!
# Lorentzian finite-momentum disk response

The pair of propagating transverse waves has radial energy profile
1+2k²[sin(pz)/p]². Its finite disk response is bounded uniformly
in p by the null-dispersion endpoint because |sin u|≤|u|.
The exact time component of the Maxwell stress is used. It does not
impose time-symmetric gravity data for a single traveling wave,
whose nonzero tangential Poynting momentum would violate that premise.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell.Propagating
open Fourier (diskIntegral diskIntegral_congr)

def normF (L a ω k p θ : ℝ) (X : Vec) :=
  ((X 3)^2/L^2)^2*∑i:Fin 4,∑j:Fin 4,sign i*sign j*strength a ω k p θ X i j^2
def stress (L g2 a ω k p θ : ℝ) (X U V : Vec) :=
  (1/g2)*((X 3)^2/L^2*mink (fun i=>field a ω k p θ X U (frame i))
    (fun i=>field a ω k p θ X V (frame i))-metric L X U V/4*normF L a ω k p θ X)
def density (L g2 R a ω k p θ t x y z ρ φ : ℝ) :=
  let X:=v4 t (x+ρ*cos φ) (y+ρ*sin φ) z
  sliceVolume L z ρ*stress L g2 a ω k p θ X (futureNormal L z) (boost R (v4 0 ρ 0 z))
def pairEnergy (L g2 R a ω k p θ t x y : ℝ) :=
  diskIntegral R (fun z ρ φ=>density L g2 R a ω k p θ t x y z ρ φ+
    density L g2 R a ω k p (θ+π/2) t x y z ρ φ)
def moment (R k p : ℝ) := ∫z in (0:ℝ)..R,(R^2-z^2)^2*(1+2*k^2*(radial p z)^2)

theorem true_norm (L a ω k p θ : ℝ) (X : Vec) :
    normF L a ω k p θ X=2*((X 3)^2/L^2)^2*
      (-(dt a ω k p θ X)^2+(dx a ω k p θ X)^2+(dz a ω k p θ X)^2) := by
  simp [normF,Fin.sum_univ_four,sign,strength,field,gradient,frame]; ring

theorem time_stress {L z : ℝ} (LP : 0<L) (Z : 0<z) (g2 a ω k p θ t x y u v : ℝ) :
    stress L g2 a ω k p θ (v4 t x y z) (v4 u 0 0 0) (v4 v 0 0 0)=
      z^2/(2*g2*L^2)*u*v*localSq a ω k p θ (v4 t x y z) := by
  unfold stress; rw [true_norm]; unfold metric mink field gradient frame v4 localSq
  simp; by_cases G:g2=0
  · simp [G]
  · field_simp [LP.ne',Z.ne',G] <;> ring

theorem geometric_density {L z g2 R : ℝ} (LP : 0<L) (Z : 0<z) (g : 0<g2) (rp : 0<R)
    (a ω k p θ t x y ρ φ : ℝ) :
    density L g2 R a ω k p θ t x y z ρ φ=(π/(2*g2*R)*(ρ*(R^2-z^2-ρ^2)))*
      localSq a ω k p θ (v4 t (x+ρ*cos φ) (y+ρ*sin φ) z) := by
  unfold density futureNormal; dsimp only; rw [center_time,time_stress LP Z]; unfold sliceVolume
  simp only [zero_pow (by decide : (2:ℕ)≠0),sub_zero]; field_simp [LP.ne',Z.ne',g.ne',rp.ne'] <;> ring

theorem physical_pair {L g2 R ω k p : ℝ} (LP : 0<L) (g : 0<g2) (rp : 0<R)
    (D : p^2=ω^2-k^2) (a θ t x y : ℝ) :
    pairEnergy L g2 R a ω k p θ t x y=π^2*a^2/(4*g2*R)*moment R k p := by
  let C:=π^2*a^2/(g2*R)
  unfold pairEnergy moment diskIntegral; rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_uIoo; intro z Z; rw [uIoo_of_le rp.le] at Z
  have P : 0≤R^2-z^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr Z.2.le) (show 0≤R+z by linarith only [rp,Z.1])]
  calc _=∫ρ in (0:ℝ)..crossRadius R z,(C*(1+2*k^2*(radial p z)^2))*(ρ*(R^2-z^2-ρ^2)) := by
          apply intervalIntegral.integral_congr; intro ρ _
          have h (φ : ℝ) : density L g2 R a ω k p θ t x y z ρ φ+
              density L g2 R a ω k p (θ+π/2) t x y z ρ φ=
              π/(2*g2*R)*(ρ*(R^2-z^2-ρ^2))*a^2*(1+2*k^2*(radial p z)^2) := by
            rw [geometric_density LP Z.1 g rp,geometric_density LP Z.1 g rp,←mul_add,pair_sum D]; simp [v4]; ring
          simp_rw [h]; rw [intervalIntegral.integral_const]; simp only [sub_zero,smul_eq_mul]; unfold C; ring
       _=_ := by rw [intervalIntegral.integral_const_mul,transverse_integral P]; unfold C; ring

theorem radial_bound (p z : ℝ) : |radial p z|≤|z| := by
  by_cases P:p=0
  · simp [radial,P]
  · unfold radial; rw [if_neg P,abs_div]
    apply (div_le_iff₀ (abs_pos.mpr P)).mpr
    simpa [abs_mul,mul_comm] using (abs_sin_le_abs (x:=p*z))

theorem radial_cont (p : ℝ) : Continuous (radial p) := by
  change Continuous (fun z:ℝ=>if p=0 then z else sin (p*z)/p)
  by_cases P:p=0
  · simp only [P,if_true]; exact continuous_id
  · simp only [P,if_false]; fun_prop

theorem null_upper_bound {R : ℝ} (rp : 0<R) (k p : ℝ) : moment R k p≤moment R k 0 := by
  unfold moment
  have C (p:ℝ) : Continuous (fun z=>(R^2-z^2)^2*(1+2*k^2*(radial p z)^2)) := by
    have D:=radial_cont p; fun_prop
  apply intervalIntegral.integral_mono_on rp.le ((C p).intervalIntegrable 0 R) ((C 0).intervalIntegrable 0 R)
  intro z Z
  have H:=sq_le_sq.mpr (radial_bound p z)
  have E : radial 0 z=z := by simp [radial]
  rw [E]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left H (show 0≤2*k^2 by positivity))) (sq_nonneg _)

theorem no_spatial_momentum {R : ℝ} (rp : 0<R) (p : ℝ) : moment R 0 p=8*R^5/15 := by
  simpa [moment] using flat_ball_moment rp

#print axioms physical_pair
#print axioms null_upper_bound
end AdS4CFT3.BulkDiskModular.Maxwell.Propagating
