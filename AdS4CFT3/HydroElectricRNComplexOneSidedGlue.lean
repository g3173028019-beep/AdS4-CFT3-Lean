import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.Complex.Basic
/-!
# Actual C¹ gluing at a finite nonsingular matching radius
A left derivative at r and a right solution whose derivative
converges to the same value at r glue to an actual two-sided
derivative. No derivative at the endpoint of the finite
Cauchy transfer is silently assumed. This applies componentwise
to field and slope, so the glued physical radial equation
holds at the joining point as well as either open interval.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def joinRadial (r:ℝ) (L R:ℝ→ℂ) (x:ℝ):ℂ:=if x≤r then L x else R x

lemma joinRadial_eq_left {r:ℝ} {L R:ℝ→ℂ} {x:ℝ} (X:x≤r):
    joinRadial r L R x=L x:=if_pos X

lemma joinRadial_eq_right {r:ℝ} {L R:ℝ→ℂ} {x:ℝ} (X:r<x):
    joinRadial r L R x=R x:=if_neg (not_le.mpr X)

theorem joinRadial_deriv_at_left {r x:ℝ} {L R:ℝ→ℂ} {d:ℂ} (X:x<r)
    (D:HasDerivAt L d x):HasDerivAt (joinRadial r L R) d x:=by
  apply D.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds X] with t T
  exact joinRadial_eq_left T.le

theorem joinRadial_deriv_at_right {r x:ℝ} {L R:ℝ→ℂ} {d:ℂ} (X:r<x)
    (D:HasDerivAt R d x):HasDerivAt (joinRadial r L R) d x:=by
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds X] with t T
  exact joinRadial_eq_right T

theorem joinRadial_deriv_at_match {r b:ℝ} (rb:r<b) {L R G:ℝ→ℂ} {d:ℂ}
    (LD:HasDerivAt L d r) (RC:ContinuousAt R r) (GC:ContinuousAt G r)
    (E:L r=R r) (J:G r=d) (RD:∀x∈Ioo r b,HasDerivAt R (G x) x):
    HasDerivAt (joinRadial r L R) d r:=by
  have dif:DifferentiableOn ℝ R (Ioo r b):=fun x X=>(RD x X).differentiableAt.differentiableWithinAt
  have T:Tendsto (fun x=>deriv R x) (𝓝[>](r:ℝ)) (𝓝 d):=by
    have H:deriv R=ᶠ[𝓝[>]r] G:=by
      filter_upwards [Ioo_mem_nhdsGT rb] with x X
      exact (RD x X).deriv
    rw [←J]
    exact (GC.tendsto.mono_left nhdsWithin_le_nhds).congr' H.symm
  have Q:=hasDerivWithinAt_Ici_of_tendsto_deriv dif RC.continuousWithinAt
    (Ioo_mem_nhdsGT rb) T
  have A:HasDerivWithinAt (joinRadial r L R) d (Iic r) r:=
    LD.hasDerivWithinAt.congr_of_mem (fun x X=>joinRadial_eq_left X) self_mem_Iic
  have B:HasDerivWithinAt (joinRadial r L R) d (Ici r) r:=by
    apply Q.congr_of_mem _ self_mem_Ici
    intro x X
    by_cases E':x=r
    · rw [E',joinRadial_eq_left le_rfl,E]
    · exact joinRadial_eq_right (lt_of_le_of_ne X (Ne.symm E'))
  have C:=A.union B
  simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using C

theorem joinRadial_continuousOn {a r b:ℝ} {L R:ℝ→ℂ}
    (LC:ContinuousOn L (Icc a r)) (RC:ContinuousOn R (Icc r b)) (E:L r=R r):
    ContinuousOn (joinRadial r L R) (Icc a b):=by
  change ContinuousOn ((Iic r).piecewise L R) (Icc a b)
  apply ContinuousOn.piecewise
  · intro x X
    have P:x=r:=by simpa [frontier_Iic] using X.2
    rw [P,E]
  · rw [closure_Iic]
    exact LC.mono (fun x X=>⟨X.1.1,X.2⟩)
  · rw [compl_Iic,closure_Ioi]
    exact RC.mono (fun x X=>⟨X.2,X.1.2⟩)

end AdS4CFT3.Planar.Hydro.FiniteKStability
