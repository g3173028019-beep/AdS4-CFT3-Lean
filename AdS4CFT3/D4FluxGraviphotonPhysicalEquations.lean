import AdS4CFT3.D4FluxGraviphotonMixedMass
import Mathlib.LinearAlgebra.Prod

/-! # From the undiagonalized vector field equations to both physical towers

Use the same four-dimensional Maxwell differential operator on both
canonically normalized vectors; it can carry arbitrary spacetime,
Lorentz and degeneracy indices. Because the rotation is independent
of spacetime, the *coupled differential residual*, not just its 2×2
mass determinant, vanishes iff both separated Proca residuals vanish.
The n=0 residual cleanly splits into one Maxwell operator and one massive
vector. In the pure massless direction the supergravity three/six-form
contributes 3/4 of the canonical kinetic norm. Ignoring the form vector
would misnormalize a Killing-vector source by a factor four in its
kinetic coefficient. Absolute Newton/compactification-volume factors
and full interacting current correlators are not inferred. -/
noncomputable section
namespace AdS4CFT3.D4FluxGraviphotonPhysicalEquations
open D4FluxGraviphotonMixedMass
variable {S:Type*}
abbrev Fields (S:Type*):=S→ℝ
def lightField (n:ℕ) (B C:Fields S):Fields S:=lowRoot n • B-highRoot n • C
def heavyField (n:ℕ) (B C:Fields S):Fields S:=highRoot n • B+lowRoot n • C
theorem read_light (n:ℕ) (B C:Fields S) (p:S):lightField n B C p=light n (B p) (C p):=rfl
theorem read_heavy (n:ℕ) (B C:Fields S) (p:S):heavyField n B C p=heavy n (B p) (C p):=rfl
/-- Real linearity of the Maxwell operator includes differentiation and
all background curvature, not pointwise scalar multiplication only. -/
theorem light_closure (D:Fields S→ₗ[ℝ]Fields S) (n:ℕ) (B C:Fields S):
    D (lightField n B C)=lightField n (D B) (D C):=by simp [lightField]
theorem heavy_closure (D:Fields S→ₗ[ℝ]Fields S) (n:ℕ) (B C:Fields S):
    D (heavyField n B C)=heavyField n (D B) (D C):=by simp [heavyField]
def residual₁ (D:Fields S→ₗ[ℝ]Fields S) (n:ℕ) (B C:Fields S):Fields S:=
  fun p=>D B p-first n (B p) (C p)
def residual₂ (D:Fields S→ₗ[ℝ]Fields S) (n:ℕ) (B C:Fields S):Fields S:=
  fun p=>D C p-second n (B p) (C p)
def Proca (D:Fields S→ₗ[ℝ]Fields S) (M:ℝ) (A:Fields S):Prop:=∀p,D A p=M*A p
theorem project_light (D:Fields S→ₗ[ℝ]Fields S) (n:ℕ) (B C:Fields S) (p:S):
    lightField n (residual₁ D n B C) (residual₂ D n B C) p=
      D (lightField n B C) p-low n*lightField n B C p := by
  rw [light_closure,read_light,read_light,read_light,←light_mass n (B p) (C p)]
  unfold residual₁ residual₂ light;ring
theorem project_heavy (D:Fields S→ₗ[ℝ]Fields S) (n:ℕ) (B C:Fields S) (p:S):
    heavyField n (residual₁ D n B C) (residual₂ D n B C) p=
      D (heavyField n B C) p-high n*heavyField n B C p := by
  rw [heavy_closure,read_heavy,read_heavy,read_heavy,←heavy_mass n (B p) (C p)]
  unfold residual₁ residual₂ heavy;ring
theorem physical (D:Fields S→ₗ[ℝ]Fields S) (n:ℕ) (B C:Fields S):
    (residual₁ D n B C=0 ∧residual₂ D n B C=0) ↔
    Proca D (low n) (lightField n B C) ∧Proca D (high n) (heavyField n B C) := by
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro p;apply sub_eq_zero.mp
      rw [←project_light,a,b];simp [lightField]
    · intro p;apply sub_eq_zero.mp
      rw [←project_heavy,a,b];simp [heavyField]
  · rintro ⟨a,b⟩
    have z (p:S):residual₁ D n B C p=0 ∧residual₂ D n B C p=0:=by
      apply (complete n _ _).mp
      change lightField n _ _ p=0 ∧heavyField n _ _ p=0
      rw [project_light,project_heavy,a p,b p];simp
    exact ⟨funext (fun p=>(z p).1),funext (fun p=>(z p).2)⟩
theorem massless (D:Fields S→ₗ[ℝ]Fields S) (B C:Fields S):
    (residual₁ D 0 B C=0 ∧residual₂ D 0 B C=0) ↔
    D (lightField 0 B C)=0 ∧Proca D 48 (heavyField 0 B C) := by
  rw [physical]
  have e:Proca D (low 0) (lightField 0 B C) ↔D (lightField 0 B C)=0:=by
    simp [Proca,low,funext_iff]
  rw [e];norm_num [high]
theorem zero_mode_direction (B C:ℝ):heavy 0 B C=0 ↔C= -Real.sqrt 3*B := by
  have a:lowRoot 0=Real.sqrt 2:=by norm_num [lowRoot]
  have b:highRoot 0=Real.sqrt 2*Real.sqrt 3:=by
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤2)];norm_num [highRoot]
  have k:Real.sqrt 2≠0:=by positivity
  rw [heavy,a,b]
  constructor
  · intro e
    have h:Real.sqrt 2*(C+Real.sqrt 3*B)=0:=by linear_combination e
    have g:=(mul_eq_zero.mp h).resolve_left k;linarith
  · intro h;rw [h];ring
theorem flux_kinetic (B C:ℝ) (L:heavy 0 B C=0):
    C^2=3*B^2 ∧ B^2+C^2=4*B^2 := by
  rw [(zero_mode_direction B C).mp L];have h: (Real.sqrt 3)^2=(3:ℝ):=Real.sq_sqrt (by norm_num)
  constructor <;>simp only [mul_pow,neg_sq,h] <;>ring
/-- Process an actual spacetime source lying entirely in the Killing
gauge direction. The same fixed proportionality holds for all linear
field strengths of B,C, not just for the potentials themselves. -/
theorem all_strengths (D:Fields S→ₗ[ℝ]Fields S) (B C:Fields S) (L:heavyField 0 B C=0) (p:S):
    (D C p)^2=3*(D B p)^2 ∧(D B p)^2+(D C p)^2=4*(D B p)^2 := by
  apply flux_kinetic
  change heavyField 0 (D B) (D C) p=0
  rw [←heavy_closure,L,map_zero];rfl
end AdS4CFT3.D4FluxGraviphotonPhysicalEquations
#print axioms AdS4CFT3.D4FluxGraviphotonPhysicalEquations.physical
#print axioms AdS4CFT3.D4FluxGraviphotonPhysicalEquations.all_strengths
