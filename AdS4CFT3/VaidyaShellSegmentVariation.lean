import AdS4CFT3.VaidyaShellRefraction
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Corner variations of the actual split null-shell action

Each side is a regular spacelike solution of the two single-region
Euler–Lagrange equations. Vary its embedding by an affine test field
φ(v)(δρ,δz), keeping the other endpoint fixed. The actual tangent jets
vary by φ'(δρ,δz). The integrated derivative of the nonlinear area is
the endpoint canonical momentum; stationarity of a pair of such tests
therefore supplies, rather than presupposes, the physical corner law.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.VaidyaShell

structure Segment (m a b : ℝ) where
  r : ℝ→ℝ
  z : ℝ→ℝ
  u : ℝ→ℝ
  w : ℝ→ℝ
  order : a≤b
  r_jet : ∀v∈Icc a b,HasDerivAt r (u v) v
  z_jet : ∀v∈Icc a b,HasDerivAt z (w v) v
  z_pos : ∀v∈Icc a b,0<z v
  spacelike : ∀v∈Icc a b,0<q m (z v) (u v) (w v)
  radial_EL : ∀v∈Icc a b,HasDerivAt (fun s=>pRad m (r s) (z s) (u s) (w s)) (forceRad m (z v) (u v) (w v)) v
  depth_EL : ∀v∈Icc a b,HasDerivAt (fun s=>pDepth m (r s) (z s) (u s) (w s)) (forceDepth m (r v) (z v) (u v) (w v)) v

def basis (α β v : ℝ) := α*v+β
def testCoord (f : ℝ→ℝ) (α β δ η v : ℝ) := f v+η*(basis α β v*δ)
def testVel (f : ℝ→ℝ) (α δ η v : ℝ) := f v+η*(α*δ)

theorem true_test_velocity {f : ℝ→ℝ} {v k : ℝ} (F : HasDerivAt f k v) (α β δ η : ℝ) :
    HasDerivAt (fun s=>testCoord f α β δ η s) (k+η*(α*δ)) v := by
  apply (F.fun_add (((((hasDerivAt_id' v).const_mul α).add_const β).mul_const δ).const_mul η)).congr_deriv; ring

namespace Segment
variable {m a b : ℝ}

def movedDensity (S : Segment m a b) (α β ξ ζ η v : ℝ) :=
  lag m (testCoord S.r α β ξ η v) (testCoord S.z α β ζ η v)
    (testVel S.u α ξ η v) (testVel S.w α ζ η v)
def movedArea (S : Segment m a b) (α β ξ ζ η : ℝ) := ∫v in a..b,S.movedDensity α β ξ ζ η v
def rate (S : Segment m a b) (α β ξ ζ v : ℝ) :=
  (forceRad m (S.z v) (S.u v) (S.w v)*ξ+forceDepth m (S.r v) (S.z v) (S.u v) (S.w v)*ζ)*basis α β v+
  (pRad m (S.r v) (S.z v) (S.u v) (S.w v)*ξ+pDepth m (S.r v) (S.z v) (S.u v) (S.w v)*ζ)*α
def current (S : Segment m a b) (α β ξ ζ v : ℝ) :=
  (pRad m (S.r v) (S.z v) (S.u v) (S.w v)*ξ+pDepth m (S.r v) (S.z v) (S.u v) (S.w v)*ζ)*basis α β v

theorem original_tangents_persist (S : Segment m a b) (α β ξ ζ η : ℝ) {v : ℝ} (V : v∈Icc a b) :
    HasDerivAt (testCoord S.r α β ξ η) (testVel S.u α ξ η v) v ∧
      HasDerivAt (testCoord S.z α β ζ η) (testVel S.w α ζ η v) v :=
  ⟨true_test_velocity (S.r_jet v V) _ _ _ _,true_test_velocity (S.z_jet v V) _ _ _ _⟩

theorem local_density_rate (S : Segment m a b) (α β ξ ζ : ℝ) {v : ℝ} (V : v∈Icc a b) :
    HasDerivAt (fun η=>S.movedDensity α β ξ ζ η v) (S.rate α β ξ ζ v) 0 := by
  have J (x h : ℝ) : HasDerivAt (fun e:ℝ=>x+e*h) h 0 := by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const h).const_add x
  have Z : S.z v+0*(basis α β v*ζ)≠0 := by simpa using (S.z_pos v V).ne'
  have Q : 0<q m (S.z v+0*(basis α β v*ζ)) (S.u v+0*(α*ξ)) (S.w v+0*(α*ζ)) := by simpa using S.spacelike v V
  apply (action_differential (hasDerivAt_const (0:ℝ) m) (J (S.r v) _) (J (S.z v) _) (J (S.u v) _) (J (S.w v) _) Z Q).congr_deriv
  simp only [zero_mul,add_zero,mul_zero]; unfold rate; ring

theorem current_derivative (S : Segment m a b) (α β ξ ζ : ℝ) {v : ℝ} (V : v∈Icc a b) :
    HasDerivAt (S.current α β ξ ζ) (S.rate α β ξ ζ v) v := by
  apply ((((S.radial_EL v V).mul_const ξ).fun_add ((S.depth_EL v V).mul_const ζ)).fun_mul (((hasDerivAt_id' v).const_mul α).add_const β)).congr_deriv
  unfold rate basis; ring

/-- Local domination of the test family on a regular compact branch;
this record does not assume an integral derivative or a corner
matching condition. -/
structure AdmissibleTest (S : Segment m a b) (α β ξ ζ : ℝ) where
  neighborhood : Set ℝ
  openAt : neighborhood∈𝓝 (0:ℝ)
  bound : ℝ→ℝ
  measurable : ∀ᶠ η in 𝓝 (0:ℝ),AEStronglyMeasurable (S.movedDensity α β ξ ζ η) (volume.restrict (Ioc a b))
  base : IntegrableOn (S.movedDensity α β ξ ζ 0) (Ioc a b)
  rate_meas : AEStronglyMeasurable (S.rate α β ξ ζ) (volume.restrict (Ioc a b))
  lip : ∀ᵐ v ∂volume.restrict (Ioc a b),LipschitzOnWith (nnabs (bound v)) (fun η=>S.movedDensity α β ξ ζ η v) neighborhood
  bound_int : IntegrableOn bound (Ioc a b)

theorem endpoint_action_derivative (S : Segment m a b) {α β ξ ζ : ℝ} (H : S.AdmissibleTest α β ξ ζ) :
    HasDerivAt (S.movedArea α β ξ ζ) (S.current α β ξ ζ b-S.current α β ξ ζ a) 0 := by
  have D := hasDerivAt_integral_of_dominated_loc_of_lip H.openAt H.measurable H.base H.rate_meas H.lip H.bound_int (by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with v V
    exact S.local_density_rate α β ξ ζ ⟨V.1.le,V.2⟩)
  have I := (intervalIntegrable_iff_integrableOn_Ioc_of_le S.order).mpr D.1
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v V=>by
    rw [uIcc_of_le S.order] at V; exact S.current_derivative α β ξ ζ V) I
  unfold movedArea; simp_rw [intervalIntegral.integral_of_le S.order] at E ⊢
  exact D.2.congr_deriv E

end Segment
#print axioms Segment.endpoint_action_derivative
end AdS4CFT3.VaidyaShell
