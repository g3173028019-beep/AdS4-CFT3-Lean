import AdS4CFT3.DiskQESAngularInfiniteJetContinuity

/-!
# Actual continuous first and angular second derivatives on compact strips

The smooth summable source estimate yields uniformly
summable true derivative series on compact radial strips.
The regular radial first derivative and physical height are
continuous, so their Fourier products are jointly
continuous. This proves the remaining continuity of the
literal summed first and angular second jets needed for
compact-chart Green integration by parts.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
variable {ι : Type*}

theorem actual_infinite_first_angular_jets_continuous_on_strip {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {b c d : ℝ}
    (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1):
    ContinuousOn (fun x:ℝ×ℝ=>infiniteModeR n α j x.1 x.2) (Icc b c ×ˢ univ) ∧
    ContinuousOn (fun x:ℝ×ℝ=>infiniteModeA n α j x.1 x.2) (Icc b c ×ˢ univ) ∧
    ContinuousOn (fun x:ℝ×ℝ=>infiniteModeAA n α j x.1 x.2) (Icc b c ×ˢ univ) := by
  let E:=fun i=>M i*interiorJetEnvelope b c d a
  have ES:Summable E:=H.amplitude_summable.mul_right _
  let u:=fun i=>positiveLeadingResponse (n i) (j i)
  have R (i:ι):ContinuousOn (fun x:ℝ×ℝ=>deriv (u i) x.1) (Icc b c ×ˢ univ):=by
    have J:=H.uniform.source i
    have S:=(actual_positive_leading_mode (H.uniform.positive i) J).physical.equation.jets
    have A:ContinuousOn (deriv (u i)) (Icc b c):=fun t T=>(S t ⟨B.trans_le T.1,T.2.trans_lt (CD.trans D)⟩).2.continuousAt.continuousWithinAt
    exact A.comp continuous_fst.continuousOn (fun x X=>X.1)
  have U (i:ι):ContinuousOn (fun x:ℝ×ℝ=>u i x.1) (Icc b c ×ˢ univ):=by
    have S:=(actual_positive_leading_mode (H.uniform.positive i) (H.uniform.source i)).physical.heightCont
    exact S.comp continuous_fst.continuousOn (fun x X=>⟨B.le.trans X.1.1,X.1.2.trans (CD.trans D).le⟩)
  have V (i:ι):Continuous (fun x:ℝ×ℝ=>cos ((n i:ℝ)*x.2+α i)):=by fun_prop
  have W (i:ι):Continuous (fun x:ℝ×ℝ=>sin ((n i:ℝ)*x.2+α i)):=by fun_prop
  have K (i:ι) (x:ℝ×ℝ) (X:x∈Icc b c ×ˢ univ):
      ‖realModeR (n i) (α i) (u i) x.1 x.2‖≤E i ∧
      ‖realModeA (n i) (α i) (u i) x.1 x.2‖≤E i ∧
      ‖realModeAA (n i) (α i) (u i) x.1 x.2‖≤E i := by
    have A:=positive_mode_all_interior_jets_bound (H.uniform.positive i) (α i) (H.uniform.source i)
      H.uniform.gap (H.amplitude_nonneg i) B BC CD D (H.amplitude_bound i) (H.uniform.rim_gap i) X.1 x.2
    exact ⟨A.2.1,A.2.2.1,A.2.2.2.2.2⟩
  constructor
  · unfold infiniteModeR
    exact continuousOn_tsum (fun i=>(R i).mul (V i).continuousOn) ES (fun i x X=>(K i x X).1)
  constructor
  · unfold infiniteModeA
    exact continuousOn_tsum (fun i=>((U i).const_mul (-(n i:ℝ))).mul (W i).continuousOn) ES (fun i x X=>(K i x X).2.1)
  · unfold infiniteModeAA
    exact continuousOn_tsum (fun i=>((U i).const_mul (-(n i:ℝ)^2)).mul (V i).continuousOn) ES (fun i x X=>(K i x X).2.2)

#print axioms actual_infinite_first_angular_jets_continuous_on_strip
end AdS4CFT3.DiskQES.Angular
