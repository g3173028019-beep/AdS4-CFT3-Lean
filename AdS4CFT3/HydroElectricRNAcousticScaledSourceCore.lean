import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Exact negative Robin determinant identity on the
physical acoustic scaling K=ε², s=ε(ell+εd). -/
noncomputable section
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

lemma acoustic_scaled_source_algebra {ε p a g ell d b:ℂ} (E:ε≠0)
    (B:b=(-p/(8*a))*ε^2):
    (b*g-ε^2/2-(ε*(ell+d*ε))^2)/ε^2=
      -(p/(8*a))*g-1/2-(ell+d*ε)^2:=by
  rw [B]
  field_simp [E] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
