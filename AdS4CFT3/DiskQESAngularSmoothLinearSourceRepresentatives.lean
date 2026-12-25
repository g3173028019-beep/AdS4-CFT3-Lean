import AdS4CFT3.DiskQESAngularSmoothCompactLinearFields

/-!
# True compact representatives of the linear Jacobi source and Gram work
The linearized source and leading nonlinear correction of
a smooth compact physical profile admit jointly continuous,
compact-interior actual representatives on the disk.
The identification uses the genuine derivatives of the
compact zero extension, which agrees locally with the
physical unextended fields everywhere on the open chart.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def smoothCompactLinearSourceRepresentative (ψ : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  compactChartPartialR (smoothCompactLinearRadialField ψ) x+
    compactChartPartialA (smoothCompactLinearAngularField ψ) x

def smoothCompactGramWorkRepresentative (ψ : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  smoothCompactLinearRadialField ψ x*compactChartPartialR (smoothCompactGramField ψ) x+
    smoothCompactLinearAngularField ψ x*compactChartPartialA (smoothCompactGramField ψ) x

theorem smooth_compact_linear_fields_actual {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    smoothCompactLinearRadialField ψ x=linearRadial (compactChartGraph ψ) x.1 x.2 ∧
      smoothCompactLinearAngularField ψ x=linearAngular (compactChartGraph ψ) x.1 x.2 ∧
      smoothCompactGramField ψ x=graphNorm (compactChartGraph ψ) x.1 x.2 := by
  unfold smoothCompactLinearRadialField smoothCompactLinearAngularField smoothCompactGramField
    compactPhysicalInteriorExtension linearRadial linearAngular graphNorm
  simp only [if_pos X,←compact_chart_radial_eq C,←compact_chart_angular_eq C]
  exact ⟨True.intro,True.intro,True.intro⟩

theorem smooth_compact_source_representatives_actual {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0)
    {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    smoothCompactLinearSourceRepresentative ψ x=smoothCompactLinearJacobiForce ψ x ∧
      smoothCompactGramWorkRepresentative ψ x=smoothCompactGramDerivativeWork ψ x := by
  obtain ⟨R,T,G⟩:=smooth_compact_linear_fields_contDiff C A B S
  have ER:(fun s=>smoothCompactLinearRadialField ψ (s,x.2))=ᶠ[𝓝 x.1]
      fun s=>linearRadial (compactChartGraph ψ) s x.2:=by
    filter_upwards [Ioo_mem_nhds X.1 X.2] with s Y
    exact (smooth_compact_linear_fields_actual C (x:=(s,x.2)) Y).1
  have EA:(fun φ=>smoothCompactLinearAngularField ψ (x.1,φ))=linearAngular (compactChartGraph ψ) x.1:=
    funext fun φ=>(smooth_compact_linear_fields_actual C (x:=(x.1,φ)) X).2.1
  have EK:(fun s=>smoothCompactGramField ψ (s,x.2))=ᶠ[𝓝 x.1]
      fun s=>graphNorm (compactChartGraph ψ) s x.2:=by
    filter_upwards [Ioo_mem_nhds X.1 X.2] with s Y
    exact (smooth_compact_linear_fields_actual C (x:=(s,x.2)) Y).2.2
  have EL:(fun φ=>smoothCompactGramField ψ (x.1,φ))=graphNorm (compactChartGraph ψ) x.1:=
    funext fun φ=>(smooth_compact_linear_fields_actual C (x:=(x.1,φ)) X).2.2
  obtain ⟨J,K,H⟩:=smooth_compact_linear_fields_actual C X
  unfold smoothCompactLinearSourceRepresentative smoothCompactGramWorkRepresentative
    smoothCompactLinearJacobiForce smoothCompactGramDerivativeWork
  rw [←actual_chart_radial_partial_of_c1 R,←actual_chart_angular_partial_of_c1 T,
    ←actual_chart_radial_partial_of_c1 G,←actual_chart_angular_partial_of_c1 G,ER.deriv_eq,EA,
    EK.deriv_eq,EL,J,K]
  exact ⟨rfl,rfl⟩

theorem smooth_compact_source_representatives_continuous {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    Continuous (smoothCompactLinearSourceRepresentative ψ) ∧
      Continuous (smoothCompactGramWorkRepresentative ψ) := by
  obtain ⟨R,T,G⟩:=smooth_compact_linear_fields_contDiff C A B S
  exact ⟨(actual_chart_partial_continuous_of_c1 R).1.add (actual_chart_partial_continuous_of_c1 T).2,
    (R.continuous.mul (actual_chart_partial_continuous_of_c1 G).1).add
      (T.continuous.mul (actual_chart_partial_continuous_of_c1 G).2)⟩

theorem smooth_compact_source_representatives_support {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0)
    {x : ℝ×ℝ} (X : x.1∉Icc a b):
    smoothCompactLinearSourceRepresentative ψ x=0 ∧ smoothCompactGramWorkRepresentative ψ x=0 := by
  obtain ⟨R,T,_⟩:=smooth_compact_linear_fields_contDiff C A B S
  obtain ⟨J,K,_⟩:=smooth_compact_linear_fields_support C S X
  have ER:(fun s=>smoothCompactLinearRadialField ψ (s,x.2))=ᶠ[𝓝 x.1] fun _=>0:=by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds X] with s Y
    exact (smooth_compact_linear_fields_support C S (x:=(s,x.2)) Y).1
  have EA:(fun φ=>smoothCompactLinearAngularField ψ (x.1,φ))=fun _=>0:=
    funext fun φ=>(smooth_compact_linear_fields_support C S (x:=(x.1,φ)) X).2.1
  unfold smoothCompactLinearSourceRepresentative smoothCompactGramWorkRepresentative
  rw [←actual_chart_radial_partial_of_c1 R,←actual_chart_angular_partial_of_c1 T,ER.deriv_eq,EA,deriv_const,deriv_const,J,K]
  exact ⟨by ring,by ring⟩

#print axioms smooth_compact_source_representatives_actual
#print axioms smooth_compact_source_representatives_support
end AdS4CFT3.DiskQES.Angular
