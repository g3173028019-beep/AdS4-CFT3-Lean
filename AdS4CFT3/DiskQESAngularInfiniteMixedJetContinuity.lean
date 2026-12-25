import AdS4CFT3.DiskQESAngularInfiniteFirstJetContinuity

/-!
# Actual mixed derivative of the infinite leading physical graph

The mixed radial/angle second derivative of each genuine
phase is explicit. Its summable compact-strip bound proves
joint continuity of the literal infinite mixed derivative.
Together with the earlier two pure second derivatives this
supplies all local continuous second jets, needed for the
actual nonlinear cubic current and its strong divergence.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
variable {ι : Type*}

theorem actual_infinite_mixed_jet_continuous_on_strip {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {b c d : ℝ}
    (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1):
    ContinuousOn (fun x:ℝ×ℝ=>infiniteModeRA n α j x.1 x.2) (Icc b c ×ˢ univ) := by
  let E:=fun i=>M i*interiorJetEnvelope b c d a
  have ES:Summable E:=H.amplitude_summable.mul_right _
  let u:=fun i=>positiveLeadingResponse (n i) (j i)
  have R (i:ι):ContinuousOn (fun x:ℝ×ℝ=>deriv (u i) x.1) (Icc b c ×ˢ univ):=by
    have S:=(actual_positive_leading_mode (H.uniform.positive i) (H.uniform.source i)).physical.equation.jets
    have A:ContinuousOn (deriv (u i)) (Icc b c):=fun t T=>(S t ⟨B.trans_le T.1,T.2.trans_lt (CD.trans D)⟩).2.continuousAt.continuousWithinAt
    exact A.comp continuous_fst.continuousOn (fun x X=>X.1)
  have W (i:ι):Continuous (fun x:ℝ×ℝ=>sin ((n i:ℝ)*x.2+α i)):=by fun_prop
  have K (i:ι) (x:ℝ×ℝ) (X:x∈Icc b c ×ˢ univ):
      ‖realModeRA (n i) (α i) (u i) x.1 x.2‖≤E i :=
    (positive_mode_all_interior_jets_bound (H.uniform.positive i) (α i) (H.uniform.source i)
      H.uniform.gap (H.amplitude_nonneg i) B BC CD D (H.amplitude_bound i) (H.uniform.rim_gap i) X.1 x.2).2.2.2.2.1
  unfold infiniteModeRA
  exact continuousOn_tsum (fun i=>((R i).const_mul (-(n i:ℝ))).mul (W i).continuousOn) ES K

#print axioms actual_infinite_mixed_jet_continuous_on_strip
end AdS4CFT3.DiskQES.Angular
