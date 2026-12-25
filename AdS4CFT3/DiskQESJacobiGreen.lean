import AdS4CFT3.DiskQESArea
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Inverse hemisphere Jacobi operator for a bulk entropy shape source

Let j(t) be the first shape derivative of renormalized bulk entropy
per boundary angle in the unperturbed disk. The QES prescription
does not fix j without a bulk state. In units λ=4G/L² the leading
shape is u₀+λ h: the disk Jacobi equation is (p h')'=j with
fixed conformal boundary and a regular center. We solve it for
arbitrary continuous radial j, including both singular endpoints.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES
open AnnularRT

def tailSource (j : ℝ→ℝ) (t : ℝ) := ∫s in t..1,j s
def tailMean (j : ℝ→ℝ) (t : ℝ) := ∫s in (0:ℝ)..1,j (t+(1-t)*s)
def regularKernel (t : ℝ) := (max 0 t)^2/(1+max 0 t)
def slope (j : ℝ→ℝ) (t : ℝ) := -regularKernel t*tailMean j t
def displacement (j : ℝ→ℝ) (t : ℝ) := ∫s in (0:ℝ)..t,slope j s

theorem mean_tail (j : ℝ→ℝ) (t : ℝ) : (1-t)*tailMean j t=tailSource j t := by
  have M:=intervalIntegral.smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=1) j (1-t) t
  simpa [tailSource,tailMean,smul_eq_mul] using M

theorem tail_d {j : ℝ→ℝ} (J : Continuous j) (t : ℝ) :
    HasDerivAt (tailSource j) (-j t) t :=
  intervalIntegral.integral_hasDerivAt_left (J.intervalIntegrable _ _)
    J.aestronglyMeasurable.stronglyMeasurableAtFilter J.continuousAt

theorem mean_regular {j : ℝ→ℝ} (J : Continuous j) : Continuous (tailMean j) := by
  have P : Continuous (fun x:ℝ×ℝ=>j (x.1+(1-x.1)*x.2)) := by fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) P 0 1

theorem kernel_regular : Continuous regularKernel := by
  unfold regularKernel; fun_prop (disch:=first | positivity | intro t; have H:=le_max_left (0:ℝ) t; linarith)

theorem slope_regular {j : ℝ→ℝ} (J : Continuous j) : Continuous (slope j) :=
  kernel_regular.neg.mul (mean_regular J)

theorem displacement_d {j : ℝ→ℝ} (J : Continuous j) (t : ℝ) :
    HasDerivAt (displacement j) (slope j t) t :=
  intervalIntegral.integral_hasDerivAt_right ((slope_regular J).intervalIntegrable _ _)
    (slope_regular J).aestronglyMeasurable.stronglyMeasurableAtFilter (slope_regular J).continuousAt

theorem displacement_regular {j : ℝ→ℝ} (J : Continuous j) : Continuous (displacement j) :=
  continuous_iff_continuousAt.mpr (fun t=>(displacement_d J t).continuousAt)

theorem anchored (j : ℝ→ℝ) : displacement j 0=0 := by simp [displacement]

theorem slopes_at_ends (j : ℝ→ℝ) : slope j 0=0 ∧ slope j 1= -j 1/2 := by
  constructor <;> simp [slope,regularKernel,tailMean] <;> ring

theorem radial_current {t : ℝ} (T : 0<t) (j : ℝ→ℝ) :
    radialWeight t*slope j t= -tailSource j t := by
  rw [←mean_tail]; unfold radialWeight slope regularKernel ang
  rw [max_eq_right T.le]; field_simp [T.ne',(by linarith : 1+t≠0)]; ring

theorem sourced_equation {j : ℝ→ℝ} (J : Continuous j) {t : ℝ} (T : 0<t) :
    HasDerivAt (fun x=>radialWeight x*deriv (displacement j) x) (j t) t := by
  have H : HasDerivAt (fun x=> -tailSource j x) (j t) t := by simpa only [zero_sub,neg_neg] using (tail_d J t).const_sub 0
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds T] with x X; rw [(displacement_d J x).deriv,radial_current X]

/-- Regular nonrotating Jacobi solutions. Finite continuous center slope forces
the natural center current to vanish, without imposing a second Dirichlet value. -/
structure RadialSolution (j h g : ℝ→ℝ) : Prop where
  profile : ContinuousOn h (Icc 0 1)
  slopeCont : ContinuousOn g (Icc 0 1)
  deriv : ∀t∈Ioo (0:ℝ) 1, HasDerivAt h (g t) t
  equation : ∀t∈Ioo (0:ℝ) 1, HasDerivAt (fun x=>radialWeight x*g x) (j t) t
  boundary : h 0=0

theorem actual_solution {j : ℝ→ℝ} (J : Continuous j) :
    RadialSolution j (displacement j) (slope j) where
  profile := (displacement_regular J).continuousOn
  slopeCont := (slope_regular J).continuousOn
  deriv := fun t _=>displacement_d J t
  equation := by
    intro t T; have H:=sourced_equation J T.1
    simpa only [(displacement_d J _).deriv] using H
  boundary := anchored j

theorem regular_solution_current {j h g : ℝ→ℝ} (J : Continuous j) (H : RadialSolution j h g)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) : radialWeight t*g t= -tailSource j t := by
  have C : ContinuousOn (fun x=>radialWeight x*g x) (Icc t 1) := by
    intro x X
    have xp : 0<x := T.1.trans_le X.1
    have P : ContinuousAt radialWeight x := by unfold radialWeight ang; fun_prop (disch:=positivity)
    exact P.continuousWithinAt.mul ((H.slopeCont x ⟨xp.le,X.2⟩).mono (Icc_subset_Icc_left T.1.le))
  have F := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.2.le C
      (fun x X=>H.equation x ⟨T.1.trans X.1,X.2⟩) (J.intervalIntegrable _ _)
  simp [radialWeight,ang] at F
  unfold tailSource radialWeight ang; linarith only [F]

theorem unique_slope {j h g : ℝ→ℝ} (J : Continuous j) (H : RadialSolution j h g)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) : g t=slope j t := by
  have F:=regular_solution_current J H T; rw [←radial_current T.1 j] at F
  exact (mul_right_inj' (div_pos (ang_pos T) (sq_pos_of_pos T.1)).ne').mp F

theorem unique_anchored {j h g : ℝ→ℝ} (J : Continuous j) (H : RadialSolution j h g)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) : h t=displacement j t := by
  have F := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.1
    (H.profile.mono (Icc_subset_Icc_right T.2))
    (fun x X=>(H.deriv x ⟨X.1,X.2.trans_le T.2⟩).congr_deriv (unique_slope J H ⟨X.1,X.2.trans_le T.2⟩))
    ((slope_regular J).intervalIntegrable _ _)
  rw [H.boundary,sub_zero] at F; exact F.symm

#print axioms actual_solution
#print axioms unique_anchored
end AdS4CFT3.DiskQES
