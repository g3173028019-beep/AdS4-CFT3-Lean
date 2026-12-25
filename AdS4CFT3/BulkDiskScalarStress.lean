import AdS4CFT3.BulkDiskModularBoost
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A concrete one-loop input: a coherent Klein–Gordon displacement

Choose local time-even homogeneous normalizable data φ(z)=A z^Δ in
the ball wedge, with the canonically normalized minimally coupled
scalar action and m²L²=Δ(Δ−3). This radial mode solves the bulk
Klein–Gordon equation. The stress contracted with the *actual*
geometric modular boost and the slice normal is computed before
integrating its proper volume. No global Poincaré state with this
power law all the way to z=∞ is presumed: smooth data away from
the chosen ball do not enter this local energy integral.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.BulkDiskModular

def mode (d A z : ℝ) := A*z^d
def modeSlope (d A z : ℝ) := A*d*z^(d-1)
def modeCurvature (d A z : ℝ) := A*d*(d-1)*z^(d-2)
def massSquared (L d : ℝ) := d*(d-3)/L^2
def pairing (P U : Vec) := P 0*U 0+P 1*U 1+P 2*U 2+P 3*U 3
def dualNorm (L : ℝ) (X P : Vec) := (X 3)^2/L^2*mink P P
def scalarStress (L m2 ψ : ℝ) (X P U V : Vec) :=
  pairing P U*pairing P V-metric L X U V/2*(dualNorm L X P+m2*ψ^2)
def sliceVolume (L z ρ : ℝ) := L^3*ρ/z^3
def stressDensity (L R d A z ρ : ℝ) :=
  let X:=v4 0 ρ 0 z
  sliceVolume L z ρ*scalarStress L (massSquared L d) (mode d A z) X
    (v4 0 0 0 (modeSlope d A z)) (futureNormal L z) (boost R X)
def weight (L R d A z ρ : ℝ) :=
  π*L^2*A^2*d*(2*d-3)/(2*R)*ρ*z^(2*d-4)*(R^2-z^2-ρ^2)

theorem mode_d {z : ℝ} (Z : 0<z) (d A : ℝ) : HasDerivAt (mode d A) (modeSlope d A z) z := by
  apply ((Real.hasDerivAt_rpow_const (p:=d) (Or.inl Z.ne')).const_mul A).congr_deriv
  unfold modeSlope; ring

theorem slope_d {z : ℝ} (Z : 0<z) (d A : ℝ) : HasDerivAt (modeSlope d A) (modeCurvature d A z) z := by
  apply ((Real.hasDerivAt_rpow_const (p:=d-1) (Or.inl Z.ne')).const_mul (A*d)).congr_deriv
  unfold modeCurvature; rw [show d-1-1=d-2 by ring]; ring

theorem mode_KG {z L : ℝ} (Z : 0<z) (lp : 0<L) (d A : ℝ) :
    z^2*deriv (deriv (mode d A)) z-2*z*deriv (mode d A) z-
      L^2*massSquared L d*mode d A z=0 := by
  have E : deriv (mode d A) =ᶠ[nhds z] modeSlope d A := by
    filter_upwards [Ioi_mem_nhds Z] with x X; exact (mode_d X d A).deriv
  rw [E.deriv_eq,(slope_d Z d A).deriv,(mode_d Z d A).deriv]
  unfold modeCurvature modeSlope massSquared mode
  rw [rpow_sub Z d 2,rpow_sub Z d 1,Real.rpow_two,Real.rpow_one]
  field_simp [Z.ne',lp.ne']; ring

theorem normal_stress {z L : ℝ} (Z : 0<z) (lp : 0<L) (R d A ρ : ℝ) :
    stressDensity L R d A z ρ=weight L R d A z ρ := by
  have T : z^(2*d-4)=(z^d)^2/z^4 := by
    rw [rpow_sub Z,show 2*d=d*2 by ring,rpow_mul Z.le,Real.rpow_two]
    norm_num
  unfold stressDensity sliceVolume scalarStress massSquared mode modeSlope metric dualNorm futureNormal mink pairing weight
  dsimp only []; rw [center_time,T,rpow_sub Z d 1,Real.rpow_one]
  unfold v4; dsimp
  field_simp [Z.ne',lp.ne'] <;> ring

theorem spatial_jacobian {L z ρ : ℝ} (lp : 0<L) (Z : 0<z) (P : 0≤ρ) :
    sqrt ((L^2/z^2)*(L^2/z^2)*(L^2*ρ^2/z^2))=sliceVolume L z ρ := by
  have E : (L^2/z^2)*(L^2/z^2)*(L^2*ρ^2/z^2)=(sliceVolume L z ρ)^2 := by unfold sliceVolume; ring
  have V : 0≤sliceVolume L z ρ := by unfold sliceVolume; positivity
  rw [E,sqrt_sq V]

theorem boost_energy_nonnegative {L R d A z ρ : ℝ} (lp : 0<L) (rp : 0<R) (D : 3/2<d)
    (Z : 0<z) (P : 0≤ρ) (inside : z^2+ρ^2≤R^2) : 0≤stressDensity L R d A z ρ := by
  rw [normal_stress Z lp]; unfold weight
  have H : 0<2*d-3 := by linarith
  have b : 0<d := by linarith
  have a : 0≤R^2-z^2-ρ^2 := by linarith only [inside]
  positivity

#print axioms mode_KG
#print axioms normal_stress
end AdS4CFT3.BulkDiskModular
