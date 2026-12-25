import AdS4CFT3.DiskQESAngularInfiniteMixedJetContinuity
import AdS4CFT3.DiskQESAngularInfiniteCurrentDerivatives

/-!
# True physical cubic geometric current of the infinite response

Set κ=t²Q with Q=(p h_t²+w h_φ²)/2. The positive cubic
source current in the order-ε³ Jacobi problem is κ times
the linear current. Here its divergence is computed from
the actual infinite graph and all true interior jets, not
from a formal third-order Fourier convolution. It is the
strong source for the weak cubic correction.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
variable {ι : Type*}

theorem jacobi_angular_weight_d {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt angularWeight (-(2*t-4*t^3)/(t^2*(1-t^2))^2) t := by
  have D:=hasDerivAt_id' t
  have P:HasDerivAt (fun x:ℝ=>x^2*(1-x^2)) (2*t-4*t^3) t:=by
    apply ((D.fun_pow 2).fun_mul ((D.fun_pow 2).const_sub 1)).congr_deriv
    ring
  have N:t^2*(1-t^2)≠0:=(mul_pos (sq_pos_of_pos T.1) (Renyi.Disk.gap T.1.le T.2)).ne'
  unfold angularWeight ang
  apply ((hasDerivAt_const t (1:ℝ)).fun_div P N).congr_deriv
  simp

def infiniteCubicMultiplier (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  t^2*quadratic t (infiniteModeR n α j t φ) (infiniteModeA n α j t φ)

def infiniteCubicMultiplierR (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  let r:=infiniteModeR n α j t φ
  let a:=infiniteModeA n α j t φ
  let rr:=infiniteModeRR n α j t φ
  let ra:=infiniteModeRA n α j t φ
  2*t*quadratic t r a+
    t^2*((-2/t^3)*r^2+radialWeight t*(2*r*rr)+
      (-(2*t-4*t^3)/(t^2*(1-t^2))^2)*a^2+angularWeight t*(2*a*ra))/2

def infiniteCubicMultiplierA (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  t^2*(radialWeight t*infiniteModeR n α j t φ*infiniteModeRA n α j t φ+
    angularWeight t*infiniteModeA n α j t φ*infiniteModeAA n α j t φ)

theorem infinite_cubic_multiplier_eq {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    infiniteCubicMultiplier n α j t φ=cubicWeakMultiplier (infiniteClosedGraph n α j) (t,φ) := by
  unfold infiniteCubicMultiplier cubicWeakMultiplier fullQuad measuredGraphR measuredGraphA
  rw [infinite_closed_radial_eq n α j T φ,infinite_closed_angular_eq n α j T φ,
    infinite_radial_graph_eq H α T φ,infinite_angular_graph_eq H α T φ]

theorem infinite_cubic_multiplier_radial_derivative {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    HasDerivAt (fun x=>infiniteCubicMultiplier n α j x φ) (infiniteCubicMultiplierR n α j t φ) t := by
  have D:=positive_infinite_jet_identities H α T φ
  have P : HasDerivAt radialWeight (-2/t^3) t:=jacobi_radial_weight_d T
  have W:=jacobi_angular_weight_d T
  have A:HasDerivAt (fun x=>radialWeight x*(infiniteModeR n α j x φ)^2)
    ((-2/t^3)*(infiniteModeR n α j t φ)^2+radialWeight t*(2*infiniteModeR n α j t φ*infiniteModeRR n α j t φ)) t:=by
    apply (P.fun_mul (D.radialRadial.fun_pow 2)).congr_deriv
    ring
  have B:HasDerivAt (fun x=>angularWeight x*(infiniteModeA n α j x φ)^2)
    ((-(2*t-4*t^3)/(t^2*(1-t^2))^2)*(infiniteModeA n α j t φ)^2+
      angularWeight t*(2*infiniteModeA n α j t φ*infiniteModeRA n α j t φ)) t:=by
    apply (W.fun_mul (D.angularRadial.fun_pow 2)).congr_deriv
    ring
  apply (((hasDerivAt_id' t).fun_pow 2).fun_mul ((A.fun_add B).div_const 2)).congr_deriv
  unfold infiniteCubicMultiplierR quadratic
  ring

theorem infinite_cubic_multiplier_angular_derivative {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    HasDerivAt (infiniteCubicMultiplier n α j t) (infiniteCubicMultiplierA n α j t φ) φ := by
  have D:=positive_infinite_jet_identities H α T φ
  apply (((((D.radialAngular.fun_pow 2).const_mul (radialWeight t)).fun_add
    ((D.angularAngular.fun_pow 2).const_mul (angularWeight t))).div_const 2).const_mul (t^2)).congr_deriv
  unfold infiniteCubicMultiplierA
  ring

def infiniteCubicSourceR (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  infiniteCubicMultiplierR n α j t φ*linearRadial (infiniteClosedGraph n α j) t φ+
    infiniteCubicMultiplier n α j t φ*infiniteJacobiRadialD n α j t φ

def infiniteCubicSourceA (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  infiniteCubicMultiplierA n α j t φ*linearAngular (infiniteClosedGraph n α j) t φ+
    infiniteCubicMultiplier n α j t φ*infiniteJacobiAngularD n α j t φ

theorem actual_infinite_cubic_radial_current_derivative {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    HasDerivAt (fun x=>cubicWeakMultiplier (infiniteClosedGraph n α j) (x,φ)*linearRadial (infiniteClosedGraph n α j) x φ)
      (infiniteCubicSourceR n α j t φ) t := by
  apply ((infinite_cubic_multiplier_radial_derivative H α T φ).fun_mul (infinite_closed_current_radial_derivative H α T φ)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  rw [infinite_cubic_multiplier_eq H α X φ]

theorem actual_infinite_cubic_angular_current_derivative {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    HasDerivAt (fun θ=>cubicWeakMultiplier (infiniteClosedGraph n α j) (t,θ)*linearAngular (infiniteClosedGraph n α j) t θ)
      (infiniteCubicSourceA n α j t φ) φ := by
  apply ((infinite_cubic_multiplier_angular_derivative H α T φ).fun_mul (infinite_closed_current_angular_derivative H α T φ)).congr_of_eventuallyEq
  exact Eventually.of_forall fun θ=>by
    change cubicWeakMultiplier (infiniteClosedGraph n α j) (t,θ)*linearAngular (infiniteClosedGraph n α j) t θ=
      infiniteCubicMultiplier n α j t θ*linearAngular (infiniteClosedGraph n α j) t θ
    rw [infinite_cubic_multiplier_eq H α T θ]

#print axioms actual_infinite_cubic_radial_current_derivative
#print axioms actual_infinite_cubic_angular_current_derivative
end AdS4CFT3.DiskQES.Angular
