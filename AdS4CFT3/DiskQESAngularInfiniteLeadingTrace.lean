import AdS4CFT3.DiskQESAngularModeUniformUVEstimate
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries

/-!
# Infinite real Fourier Jacobi response with true uniform UV trace

A uniformly bounded family of compact-interior Fourier
source coefficients with a common rim support gap has
actual responses bounded by const·t³/n². Thus every
positive-frequency summable inverse-square family, with
independent phases, converges uniformly on the complete
closed disk chart. Its actual summed height has a uniform
physical cubic UV trace, is continuous on the chart, and
can include infinitely many modes without summing arbitrary
mode-dependent Green constants. This is an actual linear
response convergence theorem; convergence of the physical
derivative and nonlinear Euler sources is established
separately with the appropriate stronger source hypotheses.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
variable {ι : Type*}

def infinitePhysicalChart : Set (ℝ×ℝ) := Icc 0 1 ×ˢ univ

def positiveFourierMode (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (i : ι) (x : ℝ×ℝ) :=
  positiveLeadingResponse (n i) (j i) x.1*cos ((n i:ℝ)*x.2+α i)

def positiveInfiniteLeading (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (x : ℝ×ℝ) :=
  ∑'i,positiveFourierMode n α j i x

structure UniformInteriorFourierData (n : ι→ℕ) (j : ι→ℝ→ℝ) (a C : ℝ) : Prop where
  positive : ∀i,0<n i
  source : ∀i,InteriorSource (j i)
  gap : 0<a
  amplitude_nonneg : 0≤C
  bounded : ∀i,∀t∈Icc (0:ℝ) 1,|j i t|≤C
  rim_gap : ∀i,∀t∈Ioo (0:ℝ) a,j i t=0
  summable_weights : Summable (fun i=>1/(n i:ℝ)^2)

def infiniteFourierEnvelope (n : ι→ℕ) (a C : ℝ) (i : ι) := C/(a*(n i:ℝ)^2)

theorem infinite_fourier_envelope_summable {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C):
    Summable (infiniteFourierEnvelope n a C) := by
  have E:infiniteFourierEnvelope n a C=(fun i=>(C/a)*(1/(n i:ℝ)^2)):=by
    funext i;unfold infiniteFourierEnvelope;ring
  rw [E];exact H.summable_weights.mul_left (C/a)

theorem positive_fourier_mode_pointwise_bound {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ι→ℝ) (i : ι) {x : ℝ×ℝ}
    (X : x∈infinitePhysicalChart):
    ‖positiveFourierMode n α j i x‖≤ infiniteFourierEnvelope n a C i*x.1^3 := by
  have A:=actual_positive_mode_uniform_cubic_decay (H.positive i) (H.source i) H.gap H.amplitude_nonneg
    (H.bounded i) (H.rim_gap i) x.1 X.1
  unfold positiveFourierMode infiniteFourierEnvelope
  rw [Real.norm_eq_abs,abs_mul]
  exact ((mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)).trans A

theorem positive_fourier_mode_uniform_bound {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ι→ℝ) (i : ι) {x : ℝ×ℝ}
    (X : x∈infinitePhysicalChart):
    ‖positiveFourierMode n α j i x‖≤ infiniteFourierEnvelope n a C i := by
  have V:0≤ infiniteFourierEnvelope n a C i:=by
    unfold infiniteFourierEnvelope;exact div_nonneg H.amplitude_nonneg (mul_nonneg H.gap.le (sq_nonneg _))
  exact (positive_fourier_mode_pointwise_bound H α i X).trans
    ((mul_le_mul_of_nonneg_left (pow_le_one₀ X.1.1 X.1.2 : x.1^3≤1) V).trans_eq (mul_one _))

theorem positive_fourier_response_uniform_convergence {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ι→ℝ):
    TendstoUniformlyOn (fun s:Finset ι=>fun x=>∑i∈s,positiveFourierMode n α j i x)
      (positiveInfiniteLeading n α j) atTop infinitePhysicalChart :=
  tendstoUniformlyOn_tsum (infinite_fourier_envelope_summable H)
    (fun i x X=>positive_fourier_mode_uniform_bound H α i X)

theorem positive_fourier_response_continuous {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ι→ℝ):
    ContinuousOn (positiveInfiniteLeading n α j) infinitePhysicalChart := by
  unfold positiveInfiniteLeading
  apply continuousOn_tsum _ (infinite_fourier_envelope_summable H)
    (fun i x X=>positive_fourier_mode_uniform_bound H α i X)
  intro i
  have A:ContinuousOn (positiveLeadingResponse (n i) (j i)) (Icc (0:ℝ) 1):=
    (actual_positive_leading_mode (H.positive i) (H.source i)).physical.heightCont
  have B:ContinuousOn (fun x:ℝ×ℝ=>positiveLeadingResponse (n i) (j i) x.1) infinitePhysicalChart:=
    A.comp continuous_fst.continuousOn (fun x X=>X.1)
  have D:Continuous (fun x:ℝ×ℝ=>cos ((n i:ℝ)*x.2+α i)):=by fun_prop
  exact B.mul D.continuousOn

theorem positive_fourier_response_uniform_cubic_trace {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ι→ℝ):
    ∃D≥0,∀x∈infinitePhysicalChart,|positiveInfiniteLeading n α j x|≤D*x.1^3 := by
  let v:=infiniteFourierEnvelope n a C
  have VS:=infinite_fourier_envelope_summable H
  have VN:∀i,0≤v i:=fun i=>div_nonneg H.amplitude_nonneg (mul_nonneg H.gap.le (sq_nonneg _))
  refine ⟨∑'i,v i,tsum_nonneg VN,?_⟩
  intro x X
  have B:Summable (fun i=>‖positiveFourierMode n α j i x‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun i=>positive_fourier_mode_uniform_bound H α i X) VS
  unfold positiveInfiniteLeading
  rw [←Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm B).trans
  have D:=B.tsum_le_tsum (fun i=>positive_fourier_mode_pointwise_bound H α i X) (VS.mul_right (x.1^3))
  simpa only [tsum_mul_right] using D

theorem successor_frequency_weights_summable : Summable (fun n:ℕ=>1/((n+1:ℕ):ℝ)^2) := by
  have H:Summable (fun n:ℕ=>1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by decide)
  exact (summable_nat_add_iff 1).mpr H

#print axioms positive_fourier_response_uniform_convergence
#print axioms positive_fourier_response_uniform_cubic_trace
#print axioms successor_frequency_weights_summable
end AdS4CFT3.DiskQES.Angular
