import AdS4CFT3.SphereInvariance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Plane rotations on arbitrary real Euclidean coordinate spaces, as genuine
linear isometric equivalences preserving the angular measure. -/
noncomputable section
namespace AdS4CFT3.EuclideanRotations
open SphereInvariance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev V (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

def row (i j : ι) (c s : ℝ) (x : ι → ℝ) (a : ι) : ℝ :=
  if i=j then x a else if a=i then c*x i-s*x j else if a=j then s*x i+c*x j else x a

theorem row_inverse (i j : ι) (c s : ℝ) (h : c^2+s^2=1) (x : ι → ℝ) (a : ι) :
    row i j c (-s) (row i j c s x) a = x a := by
  by_cases he : i=j
  · simp [row,he]
  · by_cases hi : a=i
    · subst a;simp [row,he,Ne.symm he];linear_combination (x i)*h
    · by_cases hj : a=j
      · subst a;simp [row,he,Ne.symm he];linear_combination (x j)*h
      · simp [row,he,hi,hj]

theorem row_sq (i j : ι) (c s : ℝ) (h : c^2+s^2=1) (x : ι → ℝ) :
    ∑ a, (row i j c s x a)^2 = ∑ a, x a^2 := by
  by_cases he : i=j
  · simp [row,he]
  · let u := (c*x i-s*x j)^2-x i^2
    let v := (s*x i+c*x j)^2-x j^2
    have ha (a : ι) : row i j c s x a^2 = x a^2 + (if a=i then u else 0) + (if a=j then v else 0) := by
      by_cases hi : a=i
      · subst a;simp [row,u,v,he]
      · by_cases hj : a=j
        · subst a;simp [row,u,v,he,Ne.symm he]
        · simp [row,he,hi,hj]
    simp only [ha,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    dsimp [u,v];linear_combination (x i^2+x j^2)*h

def plane (i j : ι) (t : ℝ) : V ι ≃ₗᵢ[ℝ] V ι where
  toLinearEquiv := {
    toFun := fun x => WithLp.toLp 2 (row i j (Real.cos t) (Real.sin t) x)
    invFun := fun x => WithLp.toLp 2 (row i j (Real.cos t) (-Real.sin t) x)
    left_inv := fun x => PiLp.ext (row_inverse i j _ _ (Real.cos_sq_add_sin_sq t) x)
    right_inv := fun x => PiLp.ext (fun a => by
      have h := row_inverse i j (Real.cos t) (-Real.sin t) (by simp) x a
      simpa only [neg_neg] using h)
    map_add' := by
      intro x y;apply PiLp.ext;intro a
      change row i j _ _ (x+y) a = row i j _ _ x a + row i j _ _ y a
      simp only [row];split_ifs <;> simp <;> ring
    map_smul' := by
      intro r x;apply PiLp.ext;intro a
      change row i j _ _ (r • x) a = r * row i j _ _ x a
      simp only [row];split_ifs <;> simp <;> ring }
  norm_map' := by
    intro x; apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    exact row_sq i j _ _ (Real.cos_sq_add_sin_sq t) x

@[simp] theorem plane_apply (i j : ι) (t : ℝ) (x : V ι) (a : ι) :
    plane i j t x a = row i j (Real.cos t) (Real.sin t) x a := rfl

@[simp] theorem plane_zero (i j : ι) (x : V ι) : plane i j 0 x=x := by
  apply PiLp.ext;intro a;rw [plane_apply]
  by_cases hi : a=i <;> by_cases hj : a=j <;> by_cases he : i=j <;> simp_all [row]

end AdS4CFT3.EuclideanRotations
