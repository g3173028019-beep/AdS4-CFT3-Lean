import AdS4CFT3.HydroSpectralGlobalRNKernel

/-!
# Global incoming Volterra inverse throughout the closed half plane

For arbitrary continuous radial potential and weight, every continuous
forcing has one and only one incoming Volterra solution when Re s≥0 and
the horizon is subextremal. A similarity transform changes the norm, not
the original equation. There is no small-frequency, small-momentum or
small-potential condition in the resulting existence theorem.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real Complex Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Hor.RN
open Hor.RN.JointGreen (mult)

abbrev End := X→L[ℂ]X

def green {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D W : X) : End :=
  (Kernel.op ha hs D).comp (mult W)

def weighted {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D W : X) (l : ℝ) : End :=
  (mult (ew l)).comp ((green ha hs D W).comp (mult (ew (-l))))

theorem weighted_apply {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re)
    (D W : X) (l : ℝ) (Y : X) :
    weighted ha hs D W l Y=scale l (green ha hs D W (scale (-l) Y)) := rfl

theorem operator_bound {a l : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re)
    (D W : X) (lp : 0<l) :
    ‖weighted ha hs D W l‖≤(Kernel.cost a D*‖W‖)/l := by
  have C := mul_nonneg (Kernel.cost_non ha D) (norm_nonneg W)
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg C lp.le)
  intro Y
  apply (ContinuousMap.norm_le _ (mul_nonneg (div_nonneg C lp.le) (norm_nonneg Y))).mpr
  intro u
  change ‖((Real.exp (l*(u:ℝ)):ℝ):ℂ)*Kernel.V a s D (W*scale (-l) Y) (u:ℝ)‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have bn := exponential_green ha hs D W Y lp u.property
  have eq : Real.exp (l*(u:ℝ))*Real.exp (-l*(u:ℝ))=1 := by
    rw [←Real.exp_add,show l*(u:ℝ)+ -l*(u:ℝ)=0 by ring,Real.exp_zero]
  apply (mul_le_mul_of_nonneg_left bn (Real.exp_pos _).le).trans_eq
  linear_combination (norm:=ring) (Kernel.cost a D*‖W‖*‖Y‖/l)*eq

def gain (a : ℝ) (D W : X) := 1+2*Kernel.cost a D*‖W‖

theorem gain_pos {a : ℝ} (ha : a<3) (D W : X) : 0<gain a D W := by
  unfold gain; nlinarith only [mul_nonneg (Kernel.cost_non ha D) (norm_nonneg W)]

theorem half_bound {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D W : X) :
    ‖weighted ha hs D W (gain a D W)‖<1/2 := by
  apply (operator_bound ha hs D W (gain_pos ha D W)).trans_lt
  apply (div_lt_iff₀ (gain_pos ha D W)).mpr
  unfold gain; linarith

theorem conjugated_unit {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D W : X) :
    IsUnit (1-weighted ha hs D W (gain a D W)) :=
  isUnit_one_sub_of_norm_lt_one (R:=End) ((half_bound ha hs D W).trans (by norm_num))

/-- The inverse constructed in the **original** sup norm; the gain is
merely an internal coordinate for evaluating the Neumann inverse. -/
def inverse {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D W : X) : End :=
  let l:=gain a D W
  (mult (ew (-l))).comp ((Ring.inverse (1-weighted ha hs D W l)).comp (mult (ew l)))

theorem scale_sub (l : ℝ) (Y Z : X) : scale l (Y-Z)=scale l Y-scale l Z := mul_sub _ _ _

theorem scale_cancel' (l : ℝ) (Y : X) : scale l (scale (-l) Y)=Y := by
  simpa only [neg_neg] using scale_cancel (-l) Y

theorem conjugacy {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D W : X) (l : ℝ) (Y : X) :
    scale l ((1-green ha hs D W) Y) = (1-weighted ha hs D W l) (scale l Y) := by
  change scale l (Y-green ha hs D W Y) =
    scale l Y-scale l (green ha hs D W (scale (-l) (scale l Y)))
  rw [scale_sub,scale_cancel]

theorem initial_inverse {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D W : X) (H : X) :
    (1-green ha hs D W) (inverse ha hs D W H)=H := by
  let l:=gain a D W
  let L:=1-weighted ha hs D W l
  have eq : L (Ring.inverse L (scale l H))=scale l H := by
    change (L*Ring.inverse L) (scale l H)=_
    rw [Ring.mul_inverse_cancel _ (conjugated_unit ha hs D W)]; rfl
  have h := conjugacy ha hs D W l (inverse ha hs D W H)
  change scale l ((1-green ha hs D W) (inverse ha hs D W H))=
    L (scale l (scale (-l) (Ring.inverse L (scale l H)))) at h
  rw [scale_cancel',eq] at h
  simpa only [scale_cancel] using congrArg (scale (-l)) h

theorem reverse_inverse {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D W : X) (Y : X) :
    inverse ha hs D W ((1-green ha hs D W) Y)=Y := by
  let l:=gain a D W
  let L:=1-weighted ha hs D W l
  change scale (-l) (Ring.inverse L (scale l ((1-green ha hs D W) Y)))=Y
  rw [conjugacy]
  change scale (-l) ((Ring.inverse L*L) (scale l Y))=Y
  rw [Ring.inverse_mul_cancel _ (conjugated_unit ha hs D W)]
  exact scale_cancel _ _

private theorem unit_of_actions (L M : End)
    (x : ∀ Y : X, L (M Y)=Y) (y : ∀ Y : X, M (L Y)=Y) : IsUnit L := by
  have u : L*M=1 := ContinuousLinearMap.ext (fun t=> x t)
  have v : M*L=1 := ContinuousLinearMap.ext (fun t=> y t)
  exact ⟨⟨L,M,u,v⟩,rfl⟩

theorem original_unit {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D W : X) :
    IsUnit (1-green ha hs D W) :=
  unit_of_actions (1-green ha hs D W) (inverse ha hs D W)
    (initial_inverse ha hs D W) (reverse_inverse ha hs D W)

/-- A unique continuous field on the entire radial interval, for arbitrary
source H. This is a global Volterra BVP theorem, not the assertion that
the polar boundary Robin matrix is invertible at every complex frequency. -/
theorem solves_for_all {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re)
    (D W H : X) : ∃! Y : X, Y=H+green ha hs D W Y := by
  let G:=green ha hs D W
  let Y:=inverse ha hs D W H
  have e := initial_inverse ha hs D W H
  change Y-G Y=H at e
  refine ⟨Y,(sub_eq_iff_eq_add.mp e),?_⟩
  intro Z eq
  have z : (1-G) Z=H := sub_eq_iff_eq_add.mpr eq
  change Z=inverse ha hs D W H
  rw [←z]; exact (reverse_inverse ha hs D W Z).symm

/-- Fixed point and the original project's locally normalized inverse
agree wherever the small-potential resolvent was already defined. -/
theorem matches_local {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D W : X)
    (small : Kernel.small a D W) : inverse ha hs D W 1=Kernel.H a s D W := by
  have e := Kernel.fixed_form ha hs D W small
  have z : (1-green ha hs D W) (Kernel.H a s D W)=1 := by
    change Kernel.H a s D W-Kernel.op ha hs D (W*Kernel.H a s D W)=1
    rw [←e]; abel
  rw [←z]; exact reverse_inverse ha hs D W _

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
