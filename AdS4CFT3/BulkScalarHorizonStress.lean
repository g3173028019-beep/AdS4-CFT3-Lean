import AdS4CFT3.BulkScalarAffineHorizon
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Positive null modular-energy flux, with the affine field derivative

On either component of the disk's null boundary the trace and mass
parts of the Klein–Gordon stress disappear. With the affinely
normalized generator and actual physical area per solid angle, the
canonical flux is 2π|λ| (dΦ/dλ)² dλ dA. This is independent of the
sign of the mass and requires no pointwise timelike energy condition.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.ScalarModularHorizon
open BulkDiskModular ScalarModularCurrent

theorem basis_decomposition (v : Vec) : v=v 0 • basis 0+v 1 • basis 1+v 2 • basis 2+v 3 • basis 3 := by
  ext i; fin_cases i <;> simp [basis]

theorem direction_is_pairing (φ : Vec→ℝ) (X v : Vec) :
    fderiv ℝ φ X v=pairing (grad φ X) v := by
  calc _=fderiv ℝ φ X (v 0 • basis 0+v 1 • basis 1+v 2 • basis 2+v 3 • basis 3) :=
         congrArg (fderiv ℝ φ X) (basis_decomposition v)
       _=_ := by simp [map_add,map_smul,grad,pairing]; ring

def fieldAlong (φ : Vec→ℝ) (R s : ℝ) (n : Angle) (l : ℝ) := φ (event R s n (clock R s l))
def fluxDensity (φ : Vec→ℝ) (L M R s : ℝ) (n : Angle) (l : ℝ) :=
  let t:=clock R s l
  let X:=event R s n t
  L^2/(X 3)^2*(radius R s t)^2*scalarStress L (M/L^2) (φ X) X (grad φ X) (generator R s n t) (boost R X)
def solidArea (L : ℝ) (n : Angle) := L^2/(n 2)^2

theorem actual_affine_derivative {φ : Vec→ℝ} (C : ContDiff ℝ 1 φ) (R s : ℝ) (n : Angle)
    {l : ℝ} (B : 1+s*R*l≠0) :
    HasDerivAt (fieldAlong φ R s n) (pairing (grad φ (event R s n (clock R s l)))
      (generator R s n (clock R s l))) l := by
  rw [←direction_is_pairing]
  exact (C.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt l (clocked_event_jet R s n B)

theorem null_contraction (L m f : ℝ) (X p k : Vec) (c : ℝ) (K : mink k k=0) :
    scalarStress L m f X p k (c • k)=c*(pairing p k)^2 := by
  have P : pairing p (c • k)=c*pairing p k := by simp [pairing]; ring
  have H : mink k (c • k)=c*mink k k := by simp [mink]; ring
  unfold scalarStress metric; rw [H,K,P]; ring

theorem null_flux_formula {φ : Vec→ℝ} (C : ContDiff ℝ 1 φ) (L M R s : ℝ) (n : Angle)
    {l : ℝ} (rp : 0<R) (B : 1+s*R*l≠0) (u : 0<radius R s (clock R s l))
    (sg : s=1 ∨ s=-1) (N : isUnit n) (Z : 0<n 2) :
    fluxDensity φ L M R s n l=2*π*(s*l)*solidArea L n*(deriv (fieldAlong φ R s n) l)^2 := by
  have A:=horizon_area L R s n (clock R s l) u Z
  unfold fluxDensity; dsimp only []
  rw [A,boost_affine R s n _ rp u sg N,inverse_affine rp B,
    null_contraction _ _ _ _ _ _ _ (null_generator R s n _ sg N),
    (actual_affine_derivative C R s n B).deriv]
  unfold solidArea; ring

theorem mass_independent {φ : Vec→ℝ} (C : ContDiff ℝ 1 φ) (L M₁ M₂ R s : ℝ) (n : Angle)
    {l : ℝ} (rp : 0<R) (B : 1+s*R*l≠0) (u : 0<radius R s (clock R s l))
    (sg : s=1 ∨ s=-1) (N : isUnit n) (Z : 0<n 2) :
    fluxDensity φ L M₁ R s n l=fluxDensity φ L M₂ R s n l := by
  rw [null_flux_formula C L M₁ R s n rp B u sg N Z,null_flux_formula C L M₂ R s n rp B u sg N Z]

theorem generator_cut {R s l : ℝ} (rp : 0<R) (branch : 0≤s*l) : 0<1+s*R*l ∧ 0<radius R s (clock R s l) := by
  have pos : 0<1+s*R*l := by linarith only [mul_nonneg rp.le branch,zero_lt_one (α:=ℝ)]
  have rad : radius R s (clock R s l)=R/(1+s*R*l) := by
    unfold radius clock; generalize H : 1+s*R*l=q at pos ⊢
    field_simp [pos.ne'] <;> simp only [←H] <;> ring
  exact ⟨pos,rad ▸ div_pos rp pos⟩

theorem positive_flux_iff {φ : Vec→ℝ} (C : ContDiff ℝ 1 φ) (L M R s : ℝ) (n : Angle)
    {l : ℝ} (lp : 0<L) (rp : 0<R) (branch : 0<s*l)
    (sg : s=1 ∨ s=-1) (N : isUnit n) (Z : 0<n 2) :
    0<fluxDensity φ L M R s n l ↔ deriv (fieldAlong φ R s n) l≠0 := by
  have G:=generator_cut rp branch.le
  rw [null_flux_formula C L M R s n rp G.1.ne' G.2 sg N Z]
  have A : 0<2*π*(s*l)*solidArea L n := by unfold solidArea; positivity
  rw [mul_pos_iff_of_pos_left A,sq_pos_iff]

theorem integrated_flux {φ : Vec→ℝ} (C : ContDiff ℝ 1 φ) (L M R s : ℝ) (n : Angle)
    {a b : ℝ} (rp : 0<R) (ab : a≤b) (branch : ∀l∈Icc a b,0≤s*l)
    (sg : s=1 ∨ s=-1) (N : isUnit n) (Z : 0<n 2) :
    (∫l in a..b,fluxDensity φ L M R s n l)=
      2*π*solidArea L n*∫l in a..b,(s*l)*(deriv (fieldAlong φ R s n) l)^2 := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro l hl; rw [uIcc_of_le ab] at hl
  have G:=generator_cut rp (branch l hl)
  rw [null_flux_formula C L M R s n rp G.1.ne' G.2 sg N Z]; ring

theorem integrated_flux_nonnegative {φ : Vec→ℝ} (C : ContDiff ℝ 1 φ) (L M R s : ℝ) (n : Angle)
    {a b : ℝ} (rp : 0<R) (ab : a≤b) (branch : ∀l∈Icc a b,0≤s*l)
    (sg : s=1 ∨ s=-1) (N : isUnit n) (Z : 0<n 2) :
    0≤∫l in a..b,fluxDensity φ L M R s n l := by
  rw [integrated_flux C L M R s n rp ab branch sg N Z]
  apply mul_nonneg (by unfold solidArea; positivity)
  exact intervalIntegral.integral_nonneg ab (fun l h=>mul_nonneg (branch l h) (sq_nonneg _))

#print axioms null_flux_formula
#print axioms integrated_flux_nonnegative
end AdS4CFT3.ScalarModularHorizon
