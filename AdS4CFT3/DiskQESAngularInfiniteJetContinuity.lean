import AdS4CFT3.DiskQESAngularInfiniteJacobiEquation
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Joint continuity of the actual infinite spatial second derivative series

The genuine individual Jacobi radial second derivative is
continuous on the interior: solve the true Jacobi current
identity for u″ using the positive radial weight and the
continuous source. Each physical Fourier jet is consequently
continuous jointly in radius and angle on every compact
interior radial strip. The already proved summable uniform
jet envelopes give joint continuity of the actual full
first/second derivative series. This is useful for genuine
integrated Green identities on truncated physical charts,
not a new formal assumption of smoothness of a sum.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT
variable {ι : Type*}

theorem actual_mode_second_derivative_formula {n : ℕ} {j u : ℝ→ℝ} (S : MixedModeResponse n j u)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):deriv (deriv u) t=
      ((n:ℝ)^2*angularWeight t*u t+j t+2/t^3*deriv u t)/radialWeight t := by
  have E:=((jacobi_radial_weight_d T).fun_mul (S.jets t T).2.hasDerivAt).unique (S.equation t T)
  change -2/t^3*deriv u t+radialWeight t*deriv (deriv u) t=(n:ℝ)^2*angularWeight t*u t+j t at E
  have P:radialWeight t≠0:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).ne'
  apply (eq_div_iff P).mpr
  rw [mul_comm]
  linear_combination E

theorem actual_mode_second_derivative_continuous {n : ℕ} {j u : ℝ→ℝ} (S : MixedModeResponse n j u)
    (J : Continuous j) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):ContinuousAt (deriv (deriv u)) t := by
  have P:ContinuousAt radialWeight t:=(jacobi_radial_weight_d T).continuousAt
  have W:ContinuousAt angularWeight t:=by
    unfold angularWeight ang;fun_prop (disch:=first | exact (mul_pos (sq_pos_of_pos T.1) (Renyi.Disk.gap T.1.le T.2)).ne' | positivity)
  have U:ContinuousAt u t:=(S.jets t T).1.continuousAt
  have R:ContinuousAt (deriv u) t:=(S.jets t T).2.continuousAt
  have V:ContinuousAt (fun x:ℝ=>2/x^3) t:=by fun_prop (disch:=exact pow_ne_zero _ T.1.ne')
  have C:ContinuousAt (fun x=>((n:ℝ)^2*angularWeight x*u x+j x+2/x^3*deriv u x)/radialWeight x) t:=
    ((((W.const_mul _).mul U).add J.continuousAt).add (V.mul R)).div P (div_pos (ang_pos T) (sq_pos_of_pos T.1)).ne'
  apply C.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  exact actual_mode_second_derivative_formula S X

theorem actual_infinite_second_radial_continuous_on_strip {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {b c d : ℝ}
    (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1):
    ContinuousOn (fun x:ℝ×ℝ=>infiniteModeRR n α j x.1 x.2) (Icc b c ×ˢ univ) := by
  let E:=fun i=>M i*interiorJetEnvelope b c d a
  have ES:Summable E:=H.amplitude_summable.mul_right _
  unfold infiniteModeRR
  have Bound:∀i (x:ℝ×ℝ),x∈Icc b c ×ˢ (univ:Set ℝ)→
      ‖realModeRR (n i) (α i) (positiveLeadingResponse (n i) (j i)) x.1 x.2‖≤E i:=fun i x X=>
    (positive_mode_all_interior_jets_bound (H.uniform.positive i) (α i) (H.uniform.source i)
      H.uniform.gap (H.amplitude_nonneg i) B BC CD D (H.amplitude_bound i) (H.uniform.rim_gap i) X.1 x.2).2.2.2.1
  apply continuousOn_tsum _ ES Bound
  intro i
  have J:=H.uniform.source i
  have S:=(actual_positive_leading_mode (H.uniform.positive i) J).physical.equation
  have C0:ContinuousOn (fun t=>deriv (deriv (positiveLeadingResponse (n i) (j i))) t) (Icc b c):=fun t T=>
      (actual_mode_second_derivative_continuous S J.continuous ⟨B.trans_le T.1,T.2.trans_lt (CD.trans D)⟩).continuousWithinAt
  have C1:ContinuousOn (fun x:ℝ×ℝ=>deriv (deriv (positiveLeadingResponse (n i) (j i))) x.1) (Icc b c ×ˢ univ):=
      C0.comp continuous_fst.continuousOn (fun x X=>X.1)
  have C2:Continuous (fun x:ℝ×ℝ=>cos ((n i:ℝ)*x.2+α i)):=by fun_prop
  exact C1.mul C2.continuousOn

#print axioms actual_mode_second_derivative_continuous
#print axioms actual_infinite_second_radial_continuous_on_strip
end AdS4CFT3.DiskQES.Angular
