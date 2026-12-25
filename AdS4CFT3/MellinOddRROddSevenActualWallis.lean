import AdS4CFT3.MellinOddRROddSevenWeight
import Mathlib.Analysis.Real.Pi.Wallis
/-!
# Mathlib Wallis boundary for the current actual RR radial weight

The exact finite Wallis product is connected directly to
the current half-rising-factorial and factorial coordinates.
This proves the previously explicit Wallis input without
rebuilding any old Einstein source closure.
-/
namespace AdS4CFT3.MellinOddRROddSevenActualWallis
open Real Filter
open scoped Topology
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRROddAnalyticInputs (WallisInput)
noncomputable section

theorem product (n:ℕ):Wallis.W n*(poch (1/2) n:ℝ)^2*(2*(n:ℝ)+1)=(n.factorial:ℝ)^2:=by
  induction n with
  | zero=>simp [poch,Wallis.W]
  | succ n ih=>
    rw [Wallis.W_succ,poch,Nat.factorial_succ]
    push_cast
    have F:((2:ℝ)*n+1)≠0:=by positivity
    have G:((2:ℝ)*n+3)≠0:=by positivity
    field_simp [F,G]
    linear_combination (norm:=ring) (2*(n:ℝ)+1)*(2*(n:ℝ)+3)*ih

theorem finite (n:ℕ):
    (n:ℝ)*(poch (1/2) n:ℝ)^2/(n.factorial:ℝ)^2=
      ((n:ℝ)/(n+1/2))/(2*Wallis.W n):=by
  have H:=product n
  have W:Wallis.W n≠0:=(Wallis.W_pos n).ne'
  field_simp [W,show (n:ℝ)+1/2≠0 by positivity] <;> ring_nf at H ⊢
  linear_combination (n:ℝ)*H

theorem actual :WallisInput:=by
  unfold WallisInput
  simp only [finite]
  have H:=(MellinOddRROddSevenWeight.pos_ratio (1/2) (by norm_num)).div
    ((tendsto_const_nhds (x:=(2:ℝ))).mul Wallis.tendsto_W_nhds_pi_div_two)
      (by positivity:2*(π/2)≠0)
  convert H using 1
  rw [show 2*(π/2)=π by ring]

#print axioms actual
end
end AdS4CFT3.MellinOddRROddSevenActualWallis
