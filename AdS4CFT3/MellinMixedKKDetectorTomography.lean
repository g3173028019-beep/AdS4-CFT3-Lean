import AdS4CFT3.MellinMixedKKOpticalPositivity
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Topology.Order.ProjIcc
/-!
# Reconstruct angular detector averages from finitely many inward jets

Let c_j be the normalized inward edge coefficients of the cut. At resolution N,
the positive, unit-sum weights choose(N,k) Δ₋^(N−k)c_k are obtainable from
c_0,...,c_N only. Placing these weights at k/N converges weakly to the exact
continuous optical charge law: every continuous detector has the right limit.
This proves how an infinite set of inward boundary data determines an
interior observable; no convergence of the CFT data is built into the theorem.
-/
namespace AdS4CFT3.MellinMixedKKDetectorTomography
open Finset Set Real Filter MeasureTheory
open scoped unitInterval Interval Topology
open MellinMixedKKInwardJets (jet)
open MellinMixedKKOpticalMoments
open MellinMixedKKOpticalPositivity
noncomputable section

/-- Clamping outside [0,1] extends the angular coordinate as a continuous
unit-interval-valued function. No clamp occurs at the physical integration points. -/
def angle (t:ℝ):I:=Set.projIcc 0 1 zero_le_one (coord t)
theorem angle_cont:Continuous angle:=continuous_projIcc.comp coord_cont
theorem angle_on {t:ℝ} (ht:t∈Set.Icc (0:ℝ) 1) : (angle t:ℝ)=coord t := by
  obtain ⟨lo,hi⟩:=range_coord ht
  unfold angle;rw [Set.projIcc_of_mem _ (show coord t∈I from ⟨by linarith,hi⟩)]

/-- True 11D angular expectation in the optical variable u=(1+t²)/2. -/
def physical (F:C(I,ℝ)):ℝ:=∫t in (0:ℝ)..1,F (angle t)

theorem physical_lipschitz : LipschitzWith 1 physical := by
  apply LipschitzWith.of_dist_le_mul;intro f g
  unfold physical
  have ints (F:C(I,ℝ)) : IntervalIntegrable (fun t=>F (angle t)) volume 0 1 :=
    (F.continuous.comp angle_cont).intervalIntegrable ..
  rw [Real.dist_eq,←intervalIntegral.integral_sub (ints f) (ints g)]
  have B:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (f:=fun t=>f (angle t)-g (angle t)) (C:=dist f g)
    (fun t ht=>by simpa only [Real.dist_eq,Real.norm_eq_abs] using
      (ContinuousMap.dist_apply_le_dist (f:=f) (g:=g) (angle t)))
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one,NNReal.coe_one,one_mul] using B

/-- Finite resolution detector weights. k outside 0,...,N has weight
zero by the ordinary binomial convention. -/
def mass (c:ℕ→ℝ) (N k:ℕ) : ℝ := N.choose k * upper c (N-k) k

theorem mass_optical (N k:ℕ) :
    mass jet N k=∫t in (0:ℝ)..1,bernstein N k (angle t) := by
  unfold mass;rw [upper_integral,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro t ht
  change (N.choose k:ℝ)*density (N-k) 0 k t=bernstein N k (angle t)
  rw [bernstein_apply,angle_on (by rwa [Set.uIcc_of_le zero_le_one] at ht)]
  unfold density;simp;ring

theorem mass_positive {N k:ℕ} (hk:k≤N) : 0<mass jet N k := by
  unfold mass;apply mul_pos
  · exact_mod_cast Nat.choose_pos hk
  · exact strictly_positive (N-k) 0 k

theorem mass_one (N:ℕ) : ∑k:Fin (N+1),mass jet N k=1 := by
  simp only [mass_optical]
  rw [←intervalIntegral.integral_finsetSum]
  · simp [bernstein.probability]
  · intro k hk
    exact (((bernstein N k).continuous.comp angle_cont).intervalIntegrable ..)

/-- Uses exactly the first N+1 edge coefficients of c and N+1
values of the detector. -/
def observe (c:ℕ→ℝ) (N:ℕ) (F:C(I,ℝ)) : ℝ :=
  ∑k:Fin (N+1),mass c N k*F (bernstein.z k)

theorem optical_approx (N:ℕ) (F:C(I,ℝ)) :
    observe jet N F=physical (bernsteinApproximation N F) := by
  unfold observe physical
  simp only [mass_optical,bernsteinApproximation.apply,smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl;intro k hk
    exact (intervalIntegral.integral_mul_const (F (bernstein.z k)) _).symm
  · intro k hk
    exact ((((bernstein N k).continuous.comp angle_cont).mul continuous_const).intervalIntegrable ..)

/-- Weak convergence for every continuous detector by exact positive
quadrature. It is a prediction for the angular law, not an assumption
about the magnitude of unproved finite-twist residuals. -/
theorem tomography (F:C(I,ℝ)) :
    Tendsto (fun N=>observe jet N F) atTop (𝓝 (physical F)) := by
  simpa only [optical_approx,Function.comp_def] using
    (physical_lipschitz.continuous.continuousAt (x:=F)).tendsto.comp (bernsteinApproximation_uniform F)

/-- Detector response depends only on the given finite jet window. -/
theorem difference_cutoff {c d:ℕ→ℝ} (r k:ℕ)
    (h:∀j,j≤k+r→c j=d j) : upper c r k=upper d r k := by
  induction r generalizing k with
  | zero =>exact h k (by omega)
  | succ r ih =>
    rw [upper,upper,ih k (fun j hj=>h j (by omega)),ih (k+1) (fun j hj=>h j (by omega))]

theorem finite_input {c d:ℕ→ℝ} (N:ℕ) (h:∀j,j≤N→c j=d j) (F:C(I,ℝ)) :
    observe c N F=observe d N F := by
  unfold observe mass
  apply sum_congr rfl;intro k hk
  rw [difference_cutoff (N-k) k (fun j hj=>h j (by have :=k.isLt;omega))]

/-- If a candidate law gives identical jet data, no continuous detector
can distinguish its reconstructed angular expectations from the true law. -/
theorem detector_unique {L:C(I,ℝ)→ℝ}
    (H:∀F,Tendsto (fun N=>observe jet N F) atTop (𝓝 (L F))) : L=physical := by
  funext F;exact tendsto_nhds_unique (H F) (tomography F)

#print axioms tomography
#print axioms finite_input
end
end AdS4CFT3.MellinMixedKKDetectorTomography
