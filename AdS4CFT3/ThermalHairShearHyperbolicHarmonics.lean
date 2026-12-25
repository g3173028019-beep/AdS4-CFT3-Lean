import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# The angular potential on the compact hyperbolic horizon

In the horocyclic chart used by the original areal Einstein theorem
the metric, after dividing out the radial warp, is dy²+L² dx², L=exp y.
Here the covector rough Laplacian, the divergence of twice its symmetric
gradient and the Hodge Laplacian are calculated as actual tensor operations
on a second jet. The two different curvature offsets must not be confused:
for a co-closed Hodge eigenform of eigenvalue lam the vector gravitational
mass is lam+2, not lam, lam+1, or a freely tunable planar momentum.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.HorizonVector

abbrev Pair := ℝ × ℝ
structure Jet where
  v : Pair
  y : Pair
  x : Pair
  yy : Pair
  yx : Pair
  xx : Pair

/-- Covariant y and x derivatives of the lower-index one-form; the only
nonzero Christoffels are Γʸₓₓ=−L², Γˣᵧₓ=Γˣₓᵧ=1. -/
def covY (v d : Pair) : Pair := (d.1,d.2-v.2)
def covX (L : ℝ) (v d : Pair) : Pair := (d.1-v.2,d.2+L^2*v.1)

def divergence (L : ℝ) (u : Jet) : ℝ :=
  (covY u.v u.y).1 + (covX L u.v u.x).2/L^2

/-- Ordinary gradient of div V. The derivative of L⁻² in the y direction
must be included; mixed coordinate derivatives commute on a smooth form. -/
def gradDiv (L : ℝ) (u : Jet) : Pair :=
  (u.yy.1+u.y.1+(u.yx.2-2*u.x.2)/L^2,u.yx.1+u.x.1+u.xx.2/L^2)

/-- ∇ⁱ∇ᵢV, including the extra Γ term from differentiating the *derivative*
index. Dropping this term would change the curvature eigenvalue shift. -/
def connectionLaplace (L : ℝ) (u : Jet) : Pair :=
  let vy := covY u.v u.y
  let vx := covX L u.v u.x
  let wyp := (u.yy.1,u.yy.2-u.y.2)
  let wxp := (u.xx.1-u.x.2,u.xx.2+L^2*u.x.1)
  let ay := covY vy wyp
  let ax := covX L vx wxp
  (ay.1+(ax.1+L^2*vy.1)/L^2,ay.2+(ax.2+L^2*vy.2)/L^2)

structure Sym2 where
  yy : ℝ
  yx : ℝ
  xx : ℝ

/-- Sᵢⱼ = ∇ᵢVⱼ + ∇ⱼVᵢ. -/
def strain (L : ℝ) (u : Jet) : Sym2 :=
  let vy := covY u.v u.y
  let vx := covX L u.v u.x
  ⟨2*vy.1,vy.2+vx.1,2*vx.2⟩

def strainY (L : ℝ) (u : Jet) : Sym2 :=
  ⟨2*u.yy.1,u.yy.2+u.yx.1-2*u.y.2,2*(u.yx.2+L^2*(2*u.v.1+u.y.1))⟩
def strainX (L : ℝ) (u : Jet) : Sym2 :=
  ⟨2*u.yx.1,u.yx.2+u.xx.1-2*u.x.2,2*(u.xx.2+L^2*u.x.1)⟩

/-- Covariant divergence of a symmetric (0,2) tensor. -/
def divSym (L : ℝ) (v dy dx : Sym2) : Pair :=
  (dy.yy+(dx.yx+L^2*v.yy-v.xx)/L^2,
   dy.yx-v.yx+(dx.xx+2*L^2*v.yx)/L^2)

def divStrain (L : ℝ) (u : Jet) : Pair := divSym L (strain L u) (strainY L u) (strainX L u)

/-- dV = C dy∧dx and dC as an ordinary differential. -/
def exterior (u : Jet) := u.y.2-u.x.1
def gradExterior (u : Jet) : Pair := (u.yy.2-u.yx.1,u.yx.2-u.xx.1)

/-- δ(C dy∧dx)=-⋆d(C/L). -/
def deltaTwo (L c : ℝ) (dc : Pair) : Pair := (dc.2/L^2,c-dc.1)

/-- Δ_H V = δdV+dδV, with δV=−div V. -/
def hodgeLaplace (L : ℝ) (u : Jet) : Pair :=
  let a := deltaTwo L (exterior u) (gradExterior u)
  let b := gradDiv L u
  (a.1-b.1,a.2-b.2)

def mulPair (c : ℝ) (v : Pair) : Pair := (c*v.1,c*v.2)

theorem divergence_formula {L : ℝ} (h : L≠0) (u : Jet) :
    divergence L u=u.y.1+u.v.1+u.x.2/L^2 := by
  unfold divergence covX covY
  dsimp; field_simp; ring

theorem rough_formula {L : ℝ} (h : L≠0) (u : Jet) :
    connectionLaplace L u =
      (u.yy.1+u.y.1+(u.xx.1-2*u.x.2)/L^2-u.v.1,
       u.yy.2-u.y.2+u.xx.2/L^2+2*u.x.1-u.v.2) := by
  apply Prod.ext <;> simp [connectionLaplace,covY,covX] <;> field_simp <;> ring

/-- Ricci commutator for the *actual sign* K=−1. -/
theorem strain_commutator {L : ℝ} (h : L≠0) (u : Jet) :
    divStrain L u =
      ((connectionLaplace L u).1+(gradDiv L u).1-u.v.1,
       (connectionLaplace L u).2+(gradDiv L u).2-u.v.2) := by
  rw [rough_formula h]
  apply Prod.ext <;>
    simp [divStrain,divSym,strain,strainX,strainY,covY,covX,gradDiv] <;> field_simp <;> ring

/-- Weitzenböck formula Δ_H=∇*∇−1, proved in the horocyclic chart,
rather than assuming the curvature offset in the spectral parameter. -/
theorem weitzenbock {L : ℝ} (h : L≠0) (u : Jet) :
    hodgeLaplace L u =
      (-(connectionLaplace L u).1-u.v.1,-(connectionLaplace L u).2-u.v.2) := by
  rw [rough_formula h]
  apply Prod.ext <;> simp [hodgeLaplace,deltaTwo,exterior,gradExterior,gradDiv] <;>
    field_simp <;> ring

theorem rough_eigenvalue {L lam : ℝ} (h : L≠0) (u : Jet)
    (e : hodgeLaplace L u=mulPair lam u.v) :
    connectionLaplace L u=mulPair (-(lam+1)) u.v := by
  rw [weitzenbock h] at e
  have ey:=congrArg Prod.fst e
  have ex:=congrArg Prod.snd e
  apply Prod.ext <;> simp only [mulPair,Prod.fst,Prod.snd] at * <;> linarith

theorem axial_mass_of_rough {L k2 : ℝ} (h : L≠0) (u : Jet)
    (c : gradDiv L u=(0,0)) (e : connectionLaplace L u=mulPair (-k2) u.v) :
    divStrain L u=mulPair (-(k2+1)) u.v := by
  rw [strain_commutator h,e,c]
  apply Prod.ext <;> simp [mulPair] <;> ring

theorem axial_mass_of_hodge {L lam : ℝ} (h : L≠0) (u : Jet)
    (c : gradDiv L u=(0,0)) (e : hodgeLaplace L u=mulPair lam u.v) :
    divStrain L u=mulPair (-(lam+2)) u.v := by
  simpa [show lam+1+1=lam+2 by ring] using axial_mass_of_rough h u c (rough_eigenvalue h u e)

theorem harmonic_has_mass_two {L : ℝ} (h : L≠0) (u : Jet)
    (c : gradDiv L u=(0,0)) (e : hodgeLaplace L u=(0,0)) :
    divStrain L u=mulPair (-2) u.v := by
  apply (by simpa using axial_mass_of_hodge (lam:=0) h u c (by simpa [mulPair] using e))

/-- Curvature prevents a nonzero co-closed lam≥0 angular mode from having
vanishing strain divergence (including all cohomology modes lam=0). -/
theorem not_exceptional {L lam : ℝ} (h : L≠0) (p : 0≤lam) (u : Jet)
    (c : gradDiv L u=(0,0)) (e : hodgeLaplace L u=mulPair lam u.v)
    (nz : u.v≠(0,0)) : divStrain L u≠(0,0) := by
  rw [axial_mass_of_hodge h u c e]
  rintro eq
  have m:-(lam+2)≠0:=by linarith
  have ey:=congrArg Prod.fst eq
  have ex:=congrArg Prod.snd eq
  apply nz
  exact Prod.ext ((mul_eq_zero.mp ey).resolve_left m) ((mul_eq_zero.mp ex).resolve_left m)

#print axioms axial_mass_of_hodge
end AdS4CFT3.Scalar.Thermal.HorizonVector
