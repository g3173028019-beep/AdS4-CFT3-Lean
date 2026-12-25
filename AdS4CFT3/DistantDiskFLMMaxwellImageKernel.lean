import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Free gauge-field image correlator in the conformally flat AdS₄ half-space

Maxwell in four bulk dimensions is conformally invariant. Take the
ordinary Feynman-gauge image propagator with relative (electric
Dirichlet) boundary conditions: A_i odd, A_z even under the reflection
z↦−z. The flat Green normalization g₄²/(4π²) is the standard free
QFT input. We derive the gauge-invariant normal-field two-point
function by differentiating the actual potential correlator.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DistantDiskFLM.MaxwellImage

abbrev V:=Fin 3→ℝ
def δ (i j : Fin 3) : ℝ := if i=j then 1 else 0
def normSq (r : V) := ∑i:Fin 3,(r i)^2
def den (S z a σ : ℝ) := S+(z-σ*a)^2
def green (S z a σ : ℝ) := 1/den S z a σ
def oddImage (S z a : ℝ) := green S z a 1-green S z a (-1)
def evenImage (S z a : ℝ) := green S z a 1+green S z a (-1)
def radialD (S z a σ : ℝ) := -2*(z-σ*a)/(den S z a σ)^2
def radialMixed (S z a σ : ℝ) := 2*σ/(den S z a σ)^2-
  8*σ*(z-σ*a)^2/(den S z a σ)^3

theorem positive_den {S : ℝ} (P : 0<S) (z a σ : ℝ) : 0<den S z a σ := by unfold den; positivity

theorem radial_derivative {S : ℝ} (P : 0<S) (z a σ : ℝ) :
    HasDerivAt (fun z=>green S z a σ) (radialD S z a σ) z := by
  have H:=(((hasDerivAt_id' z).sub_const (σ*a)).fun_pow 2).const_add S
  unfold green; simp_rw [one_div]
  apply (H.inv (positive_den P z a σ).ne').congr_deriv
  unfold radialD den; field_simp [(positive_den P z a σ).ne'] <;> ring

theorem mixed_derivative {S : ℝ} (P : 0<S) (z a σ : ℝ) :
    HasDerivAt (fun a=>radialD S z a σ) (radialMixed S z a σ) a := by
  have I:=((hasDerivAt_id' a).const_mul σ).const_sub z
  have H:=(I.fun_pow 2).const_add S
  apply (((I.const_mul (-2)).fun_div (H.fun_pow 2) (pow_ne_zero _ (positive_den P z a σ).ne'))).congr_deriv
  unfold radialMixed den; field_simp [(positive_den P z a σ).ne'] <;> ring

theorem actual_radial_mixed {S : ℝ} (P : 0<S) (z a σ : ℝ) :
    deriv (fun a=>deriv (fun z=>green S z a σ) z) a=radialMixed S z a σ := by
  have E : (fun a=>deriv (fun z=>green S z a σ) z)=(fun a=>radialD S z a σ) := by
    funext a; exact (radial_derivative P z a σ).deriv
  rw [E,(mixed_derivative P z a σ).deriv]

theorem actual_odd_mixed {S : ℝ} (P : 0<S) (z a : ℝ) :
    deriv (fun a=>deriv (fun z=>oddImage S z a) z) a=
      radialMixed S z a 1-radialMixed S z a (-1) := by
  have H : (fun a=>deriv (fun z=>oddImage S z a) z)=fun a=>radialD S z a 1-radialD S z a (-1) := by
    funext a
    exact ((radial_derivative P z a 1).fun_sub (radial_derivative P z a (-1))).deriv
  rw [H,((mixed_derivative P z a 1).fun_sub (mixed_derivative P z a (-1))).deriv]

theorem odd_bc (S a : ℝ) : oddImage S 0 a=0 := by unfold oddImage green den; ring_nf

theorem even_bc {S : ℝ} (P : 0<S) (a : ℝ) :
    deriv (fun z=>evenImage S z a) 0=0 := by
  have H:=((radial_derivative P 0 a 1).fun_add (radial_derivative P 0 a (-1))).deriv
  change deriv (fun z=>evenImage S z a) 0=_ at H
  rw [H]; unfold radialD den; ring_nf

#print axioms actual_odd_mixed
#print axioms even_bc
end AdS4CFT3.DistantDiskFLM.MaxwellImage
