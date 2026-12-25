import AdS4CFT3.DiskQESAngularWeightedSourceCore
import AdS4CFT3.DiskQESNonradialTwoModeJets

/-!
# Physical Green convolution and actual C² regularity for split weighted sources

The locally sourced weighted response is exactly the normalized
Green integral for every interior observation point, with no
need for support separated from the boundary or axis. The
positive metric Jacobi weight then implies actual twice
differentiable radial response in the interior. Full endpoint
work and finite energy require further weighted estimates.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem weighted_green_convolution {n : ℝ} {j : ℝ→ℝ} (S : SplitWeightedSource n j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    IntervalIntegrable (fun x=>green n t x*j x) volume 0 1 ∧
      (∫x in (0:ℝ)..1,green n t x*j x)=response n j t := by
  let F:=fun x=>green n t x*j x
  let A:=fun x=> -U n t*(anchorMode n x*j x)
  let B:=fun x=> -anchorMode n t*(U n x*j x)
  have I:=S.rimIntegral t T
  have J:=S.axisIntegral t T
  have E (x:ℝ) (X:x≤t):F x=A x:=by unfold F A;rw [below n X];ring
  have G (x:ℝ) (X:t≤x):F x=B x:=by unfold F B;rw [above n X];ring
  have Aint:IntervalIntegrable A volume 0 t:=I.const_mul _
  have Bint:IntervalIntegrable B volume t 1:=J.const_mul _
  have L:IntervalIntegrable F volume 0 t:=Aint.congr_uIoo (fun x X=>by
    rw [uIoo_of_le T.1.le] at X;exact (E x X.2.le).symm)
  have R:IntervalIntegrable F volume t 1:=Bint.congr_uIoo (fun x X=>by
    rw [uIoo_of_le T.2.le] at X;exact (G x X.1.le).symm)
  refine ⟨L.trans R,?_⟩
  change (∫x in (0:ℝ)..1,F x)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals L R,
    intervalIntegral.integral_congr_Ioo_of_le T.1.le (g:=A) (fun x X=>E x X.2.le),
    intervalIntegral.integral_congr_Ioo_of_le T.2.le (g:=B) (fun x X=>G x X.1.le)]
  unfold A B response fromRim toAxis
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul];ring

theorem weighted_response_radial_C2 {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : SplitWeightedSource n j):
    radialC2 (response n j) := by
  intro t T
  refine ⟨(weighted_response_deriv S T).differentiableAt,?_⟩
  have C : DifferentiableAt ℝ p t:=by unfold p;fun_prop (disch:=exact pow_ne_zero _ T.1.ne')
  have P : p t≠0:=(div_pos (gap T.1.le T.2) (sq_pos_of_pos T.1)).ne'
  have D:=((actual_weighted_response_equation N S T).differentiableAt.div C P)
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  have Y : p x≠0:=(div_pos (gap X.1.le X.2) (sq_pos_of_pos X.1)).ne'
  change deriv (response n j) x=(p x*deriv (response n j) x)/p x
  field_simp [Y]

theorem weighted_correction_jets {n : ℝ} (N : 1<n) {j k : ℝ→ℝ}
    (J : SplitWeightedSource n j) (K : SplitWeightedSource (3*n) k):
    InteriorGraphJets (cubicCorrection n j k) := by
  have N3:1<3*n:=by linarith only [N]
  have E:cubicCorrection n j k=twoMode n (3*n) (fun t=> -response n j t) (fun t=> -response (3*n) k t):=by
    funext t φ;unfold cubicCorrection singleMode twoMode;ring
  rw [E]
  exact two_mode_jets (radial_C2_neg (weighted_response_radial_C2 N J)) (radial_C2_neg (weighted_response_radial_C2 N3 K))

#print axioms weighted_green_convolution
#print axioms weighted_correction_jets
end AdS4CFT3.DiskQES.Angular
