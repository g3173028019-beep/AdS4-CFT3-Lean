import AdS4CFT3.DiskQESAngularWeakFourierHeightMoments
import AdS4CFT3.DiskQESAngularCompactPhaseTrial

/-!
# Actual weak radial derivative of every height Fourier moment

For the reconstructed periodic finite-energy height and
its actual unweighted radial derivative, an arbitrary
compact smooth radial test multiplied by a genuine cosine
phase gives the ordinary one-dimensional tested radial
derivative of the angular height moment. Both measured
products are integrable on the true chart, and the compact
test cutoff is literally redundant on its support.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def compactCosineTest (η : ℝ→ℝ) (n : ℕ) (α : ℝ) (x : ℝ×ℝ) :=
  η x.1*cos ((n:ℝ)*x.2+α)

theorem compact_cosine_radial_weak_test {η : ℝ→ℝ} (E : ContDiff ℝ 2 η)
    {a b r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1) (A : r<a) (B : b<s)
    (K : ∀t∉Icc a b,η t=0) (n : ℕ) (α : ℝ):
    PhysicalRadialWeakTest r s (compactCosineTest η n α) (compactCosineTest (deriv η) n α) := by
  have C:Continuous (compactCosineTest η n α):=by
    unfold compactCosineTest
    have D:=E.continuous
    fun_prop
  have D:Continuous (compactCosineTest (deriv η) n α):=by
    unfold compactCosineTest
    have L:Continuous (deriv η):=(E.deriv' (n:=1)).continuous
    fun_prop
  apply standard_radial_weak_test R RS S C D
  · intro φ;unfold compactCosineTest
    rw [K r (fun X=>not_lt_of_ge X.1 A),zero_mul]
  · intro φ;unfold compactCosineTest
    rw [K s (fun X=>not_lt_of_ge X.2 B),zero_mul]
  · intro φ t X
    change HasDerivAt (fun y=>η y*cos ((n:ℝ)*φ+α)) (deriv η t*cos ((n:ℝ)*φ+α)) t
    exact ((E.differentiable (by norm_num) t).hasDerivAt.mul_const _)

theorem compact_cosine_radial_test_cutoff_exact {η : ℝ→ℝ} {a b r s : ℝ}
    (A : r<a) (B : b<s) (K : ∀t∉Icc a b,η t=0) (n : ℕ) (α : ℝ):
    radialCompactTest r s (compactCosineTest η n α)=compactCosineTest η n α := by
  funext x
  unfold radialCompactTest
  by_cases T:x.1∈Ioo r s
  · rw [Set.indicator_of_mem T] <;>rfl
  · rw [Set.indicator_of_notMem T]
    have U:x.1∉Icc a b:=fun X=>T ⟨A.trans_le X.1,X.2.trans_lt B⟩
    unfold compactCosineTest;rw [K x.1 U,zero_mul]

theorem compact_cosine_radial_derivative_cutoff_exact {η : ℝ→ℝ} {a b r s : ℝ}
    (A : r<a) (B : b<s) (K : ∀t∉Icc a b,η t=0) (n : ℕ) (α : ℝ):
    radialCompactTest r s (compactCosineTest (deriv η) n α)=compactCosineTest (deriv η) n α :=
  compact_cosine_radial_test_cutoff_exact A B (fun t T=>compact_trial_deriv_outside K T) n α

theorem actual_height_radial_moment_test {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) {η : ℝ→ℝ} (E : ContDiff ℝ 2 η)
    {a b r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1) (A : r<a) (B : b<s) (K : ∀t∉Icc a b,η t=0)
    (n : ℕ) (α : ℝ):
    let z:=physicalClosureHeight H U
    (∫t in Ioo (0:ℝ) 1,weakPointwiseCosMoment z n α t*deriv η t+
      weakPointwiseCosMoment (weakUnweightedR u) n α t*η t)=0 := by
  dsimp only
  let z:=physicalClosureHeight H U
  have T:=compact_cosine_radial_weak_test E R RS S A B K n α
  have W:=reconstructed_height_unweighted_radial_distribution H U T
  have X:=compact_cosine_radial_test_cutoff_exact A B K n α
  have Y:=compact_cosine_radial_derivative_cutoff_exact A B K n α
  rw [X,Y] at W
  have I:Integrable (fun x=>z x*compactCosineTest (deriv η) n α x) diskMeasure:=by
    have Z:=T.height_test;rw [Y] at Z
    exact (Lp.memLp z).integrable_mul Z
  have J0:Integrable (fun x=>u 0 x*radialWeightedCompactTest r s (compactCosineTest η n α) x) diskMeasure:=
    (Lp.memLp (u 0)).integrable_mul T.gradient_test
  have V:(fun x=>u 0 x*radialWeightedCompactTest r s (compactCosineTest η n α) x)=fun x=>weakUnweightedR u x*compactCosineTest η n α x:=by
    have Z:(fun x=>u 0 x*radialWeightedCompactTest r s (compactCosineTest η n α) x)=fun x=>
        weakUnweightedR u x*radialCompactTest r s (compactCosineTest η n α) x:=by
      funext x
      unfold radialWeightedCompactTest radialCompactTest weakUnweightedR
      by_cases Q:x.1∈Ioo r s <;>simp [Set.indicator,Q] <;>ring
    rwa [X] at Z
  rw [V] at J0
  unfold diskMeasure at I J0 W
  rw [integral_prod _ I,integral_prod _ J0,←integral_add I.integral_prod_left J0.integral_prod_left] at W
  have L:(fun t=>(∫φ in Ioc (0:ℝ) (2*π),z (t,φ)*compactCosineTest (deriv η) n α (t,φ))+
      (∫φ in Ioc (0:ℝ) (2*π),weakUnweightedR u (t,φ)*compactCosineTest η n α (t,φ)))=
    fun t=>weakPointwiseCosMoment z n α t*deriv η t+weakPointwiseCosMoment (weakUnweightedR u) n α t*η t:=by
    funext t
    unfold weakPointwiseCosMoment
    rw [←integral_mul_const,←integral_mul_const]
    congr 1
    · apply integral_congr_ae
      exact ae_of_all _ fun φ=>by change z (t,φ)*(deriv η t*cos ((n:ℝ)*φ+α))=z (t,φ)*cos ((n:ℝ)*φ+α)*deriv η t;ring
    · apply integral_congr_ae
      exact ae_of_all _ fun φ=>by change weakUnweightedR u (t,φ)*(η t*cos ((n:ℝ)*φ+α))=weakUnweightedR u (t,φ)*cos ((n:ℝ)*φ+α)*η t;ring
  change (∫t in Ioo (0:ℝ) 1,((∫φ in Ioc (0:ℝ) (2*π),z (t,φ)*compactCosineTest (deriv η) n α (t,φ))+
    (∫φ in Ioc (0:ℝ) (2*π),weakUnweightedR u (t,φ)*compactCosineTest η n α (t,φ))))=0 at W
  rwa [L] at W

#print axioms actual_height_radial_moment_test
end AdS4CFT3.DiskQES.Angular
