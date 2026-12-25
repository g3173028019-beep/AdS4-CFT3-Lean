import AdS4CFT3.HydroElectricRNSecondOrderKubo
/-!
# Which second-order conformal shear structures exist in 2+1 dimensions?

A two-dimensional spatial symmetric trace-free matrix squares to a scalar,
and so does an antisymmetric matrix. More importantly for stress-source
Kubo measurements, the curvature combination R^{⟨ij⟩}−uₐu_b R^{a⟨ij⟩b}
vanishes identically in *three* spacetime dimensions. Therefore a κ response
cannot masquerade as shear relaxation in this homogeneous measurement.
These reductions use the actual index dimensions, not a four-dimensional
constitutive basis copied without reduction.
-/
noncomputable section
open Real Matrix
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Basis
abbrev S:=Fin 2
abbrev B:=Fin 3

def st (a b:ℝ):Matrix S S ℝ := !![a,b;b,-a]
def rot (v:ℝ):Matrix S S ℝ := !![0,v;-v,0]
def tf (M:Matrix S S ℝ) (i j:S):ℝ :=
  (M i j+M j i)/2-(if i=j then (M 0 0+M 1 1)/2 else 0)

theorem any_shear (M:Matrix S S ℝ) (sym:M 1 0=M 0 1) (tr:M 0 0+M 1 1=0) :
    M=st (M 0 0) (M 0 1) := by
  ext i j;fin_cases i <;>fin_cases j <;> simp [st] <;>linarith only [sym,tr]

theorem squared_shear (a b:ℝ) (i j:S):tf (st a b*st a b) i j=0 := by
  fin_cases i <;>fin_cases j <;>norm_num [tf,st,Matrix.mul_apply,Fin.sum_univ_two] <;>ring

theorem squared_vorticity (v:ℝ) (i j:S):tf (rot v*rot v) i j=0 := by
  fin_cases i <;>fin_cases j <;>norm_num [tf,rot,Matrix.mul_apply,Fin.sum_univ_two] <;>ring

theorem mixed_shear (a b v:ℝ) (i j:S):tf (st a b*rot v) i j=st (-b*v) (a*v) i j := by
  fin_cases i <;>fin_cases j <;>norm_num [tf,st,rot,Matrix.mul_apply,Fin.sum_univ_two] <;>ring

/-- The curvature identity below only needs antisymmetry of the first and
last pair; no field equations or constant-curvature hypothesis enter. -/
structure Curvature where
  R:B→B→B→B→ℝ
  left : ∀a b c d,R a b c d= - R b a c d
  right : ∀a b c d,R a b c d= - R a b d c

theorem repeated_left (C:Curvature) (i j k:B):C.R i i j k=0:=by linarith only [C.left i i j k]
theorem repeated_right (C:Curvature) (i j k:B):C.R i j k k=0:=by linarith only [C.right i j k k]

def ricci (C:Curvature) (i j:B) := -C.R 0 i 0 j+C.R 1 i 1 j+C.R 2 i 2 j

def tidalCombination (C:Curvature) (i j:S) :=
  ricci C i.succ j.succ+C.R 0 i.succ 0 j.succ

theorem transverse_ricci (C:Curvature) (i j:S) :
    tidalCombination C i j=(if i=j then C.R 1 2 1 2 else 0) := by
  have swap:C.R 2 1 2 1=C.R 1 2 1 2:=by linarith only [C.left 2 1 2 1,C.right 1 2 2 1]
  fin_cases i <;>fin_cases j <;>norm_num [tidalCombination,ricci,swap,repeated_left,repeated_right] <;>ring

theorem no_independent_kappa (C:Curvature) (i j:S) : tf (tidalCombination C) i j=0 := by
  unfold tf;simp only [transverse_ricci];by_cases h:i=j
  · subst j;simp
  · simp [h,Ne.symm h]

/-- In this channel only the independent στ and sym(σω) pieces survive.
A homogeneous shear source at rest has zero vorticity and hence sees τ
alone, irrespective of the coefficients of the other candidate structures. -/
theorem homogeneous_projection (κ c₁ c₂ c₃ a b:ℝ) (C:Curvature) (i j:S):
    κ*tf (tidalCombination C) i j+c₁*tf (st a b*st a b) i j+
      c₂*tf (st a b*rot 0) i j+c₃*tf (rot 0*rot 0) i j=0 := by
  rw [no_independent_kappa,squared_shear,squared_vorticity,mixed_shear];fin_cases i <;>fin_cases j <;>simp [st]

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Basis
