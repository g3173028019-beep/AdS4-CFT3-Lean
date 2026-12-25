import AdS4CFT3.DiskQESAngularPositiveLeadingMode
import AdS4CFT3.DiskQESAngularModalWeakCancellation
import AdS4CFT3.DiskQESDipoleWeakStationarity

/-!
# Actual positive incoming-mode weak cancellation including the dipole

Full-circle angular orthogonality does not discriminate between
the ordinary and exceptional Green normalizations. For equal
positive modes the actual measured two-dimensional cross energy
projects to the corresponding radial weak pairing, including
the exceptional physical dipole. The matched radial Green
identity uses the actual endpoint currents and finite test trace;
unmatched modes cancel without any endpoint approximation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic Renyi.Disk

def modeWeakPair (n : ℕ) (u v : ℝ→ℝ) (t : ℝ) :=
  radialWeight t*deriv u t*deriv v t+(n:ℝ)^2*angularWeight t*u t*v t

theorem mode_weak_pair_integrable {n : ℕ} (N : 0<n) (u v : ℝ→ℝ)
    (I : Integrable (modalMeasuredCross n n u v) diskMeasure):
    IntervalIntegrable (modeWeakPair n u v) volume 0 1 := by
  unfold diskMeasure at I
  have H:=I.integral_prod_left.const_mul (π⁻¹)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  apply H.congr
  apply ae_of_all;intro t
  change π⁻¹*(∫φ in Ioc (0:ℝ) (2*π),modalMeasuredCross n n u v (t,φ))=modeWeakPair n u v t
  rw [modalMeasuredCross_inner N u v t,if_pos rfl]
  unfold modeWeakPair
  field_simp [Real.pi_ne_zero]

theorem mode_weak_pair_projection {n : ℕ} (N : 0<n) (u v : ℝ→ℝ)
    (I : Integrable (modalMeasuredCross n n u v) diskMeasure):
    (∫x,modalMeasuredCross n n u v x ∂diskMeasure)=
      π*(∫t in (0:ℝ)..1,modeWeakPair n u v t) := by
  unfold diskMeasure at *
  rw [integral_prod _ I,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t T
  change (∫φ in Ioc (0:ℝ) (2*π),modalMeasuredCross n n u v (t,φ))=π*modeWeakPair n u v t
  rw [modalMeasuredCross_inner N u v t,if_pos rfl]
  rfl

theorem physical_modal_cross_integrable {n m : ℕ} {j f u v : ℝ→ℝ}
    (L : MixedPhysicalModeResponse n j u) (S : MixedPhysicalModeResponse m f v):
    Integrable (modalMeasuredCross n m u v) diskMeasure := by
  obtain ⟨A,B⟩:=physical_mode_measured_jets L
  obtain ⟨C,D⟩:=physical_mode_measured_jets S
  exact full_cross_integrable A.aemeasurable B.aemeasurable C.aemeasurable D.aemeasurable L.finiteEnergy S.finiteEnergy

theorem positive_mode_radial_weak {n : ℕ} (N : 0<n) {j f v : ℝ→ℝ}
    (J : InteriorSource j) (S : MixedPhysicalModeResponse n f v)
    (I : IntervalIntegrable (modeWeakPair n (positiveLeadingResponse n j) v) volume 0 1):
    (∫t in (0:ℝ)..1,modeWeakPair n (positiveLeadingResponse n j) v t)+
      (∫t in (0:ℝ)..1,j t*v t)=0 := by
  have Q:IntervalIntegrable (fun t=>j t*v t) volume 0 1:=
    (J.continuous.continuousOn.mul S.heightCont).intervalIntegrable_of_Icc zero_le_one
  have V:∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ v t:=fun t T=>(S.equation.jets t T).1
  have UV:=physical_mode_height_rim S
  have IR:=endpoint_closed_axis_limit S.heightCont
  by_cases E:n=1
  · subst n
    have A:modeWeakPair 1 (positiveLeadingResponse 1 j) v=Dipole.responsePair j v:=by
      funext t;unfold modeWeakPair positiveLeadingResponse Dipole.responsePair
      simp
    rw [A] at I ⊢
    exact Dipole.dipole_weak_response_source (Dipole.compact_dipole_endpoints J) V UV IR I Q
  · have P:1<(n:ℝ):=by exact_mod_cast (show 1<n by omega)
    have A:modeWeakPair n (positiveLeadingResponse n j) v=responsePair n j v:=by
      funext t;unfold modeWeakPair positiveLeadingResponse responsePair
      rw [if_neg E,(weights_agree t).1,(weights_agree t).2]
    rw [A] at I ⊢
    exact weak_response_source P J V UV IR I Q

theorem positive_modal_pair_weak_cancellation {n m : ℕ} (N : 0<n) {j f v : ℝ→ℝ}
    (J : InteriorSource j) (S : MixedPhysicalModeResponse m f v):
    (∫x,modalMeasuredCross n m (positiveLeadingResponse n j) v x ∂diskMeasure)+
      (∫x,modalSourcePair n m j v x ∂diskMeasure)=0 := by
  have I:=physical_modal_cross_integrable (actual_positive_leading_mode N J).physical S
  have C:=incoming_modal_source_pair_integrable n m J S
  by_cases E:n=m
  · subst m
    have R:=mode_weak_pair_integrable N _ v I
    rw [mode_weak_pair_projection N _ v I,modal_source_matched N j v C,←mul_add,
      positive_mode_radial_weak N J S R,mul_zero]
  · rw [modal_cross_zero_unmatched N E _ v I,modal_source_zero_unmatched N E j v C,zero_add]

#print axioms positive_mode_radial_weak
#print axioms positive_modal_pair_weak_cancellation
end AdS4CFT3.DiskQES.Angular
