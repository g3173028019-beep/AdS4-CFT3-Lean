import AdS4CFT3.DistantDiskFLMDiracBesselSolution
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Unique horizon-regular radial spinor for every real mass

The actual decaying Bessel pair is strictly positive/negative in
its respective components. If any other solution decays in both
components, the conserved Wronskian vanishes at infinity and hence
everywhere. A quotient derivative is then identically zero on the
entire positive radial domain. This proves one-dimensionality of
the horizon-regular solution sector without dividing by a
possibly vanishing competitor or using a finite-radius proxy.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel
open DiracRadial

theorem regular_wronskian_zero {p m : ℝ} (P : 0<p) {Y : Pair} (H : Solution p m Y)
    (F : Tendsto Y.f atTop (𝓝 0)) (G : Tendsto Y.g atTop (𝓝 0)) :
    ∀z>0,wronskian Y (spinor p m) z=0 := by
  obtain ⟨a,A⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun z (Z:z∈Ioi (0:ℝ))=>(wronskian_d H (physical_spinor_solution P m) Z).differentiableAt.differentiableWithinAt)
    (fun z (Z:z∈Ioi (0:ℝ))=>(wronskian_d H (physical_spinor_solution P m) Z).deriv)
  obtain ⟨V,W⟩:=regular_IR P m
  have T : Tendsto (wronskian Y (spinor p m)) atTop (𝓝 0) := by
    unfold wronskian
    simpa only [mul_zero,sub_zero] using ((F.mul W).sub (G.mul V))
  have S : Tendsto (wronskian Y (spinor p m)) atTop (𝓝 a) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z Z; exact (A z Z).symm
  have E:=tendsto_nhds_unique S T
  exact fun z Z=>(A z Z).trans E

theorem unique_regular {p m : ℝ} (P : 0<p) {Y : Pair} (H : Solution p m Y)
    (F : Tendsto Y.f atTop (𝓝 0)) (G : Tendsto Y.g atTop (𝓝 0)) :
    ∃a:ℝ,∀z>0,Y.f z=a*(spinor p m).f z ∧ Y.g z=a*(spinor p m).g z := by
  let K:=spinor p m
  have W:=regular_wronskian_zero P H F G
  have C (z : ℝ) (Z : 0<z) : HasDerivAt (fun z=>Y.f z/K.f z) 0 z := by
    have D:=(H z Z).1
    have E:=(physical_spinor_solution P m z Z).1
    have K0:K.f z≠0:=(spinor_sign P Z m).1.ne'
    apply (D.fun_div E K0).congr_deriv
    have Q:=W z Z; unfold wronskian at Q
    have K1 : (spinor p m).f z≠0:=K0
    field_simp [K1,Z.ne']
    linear_combination (norm:=ring_nf) -(p*z)*Q
  obtain ⟨a,A⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun z (Z:z∈Ioi (0:ℝ))=>(C z Z).differentiableAt.differentiableWithinAt)
    (fun z (Z:z∈Ioi (0:ℝ))=>(C z Z).deriv)
  refine ⟨a,fun z Z=>?_⟩
  have K0:K.f z≠0:=(spinor_sign P Z m).1.ne'
  have P1 : Y.f z=a*K.f z:=(div_eq_iff K0).mp (A z Z)
  have R:=W z Z; unfold wronskian at R
  change Y.f z*K.g z-Y.g z*K.f z=0 at R
  rw [P1] at R
  have J : (Y.g z-a*K.g z)*K.f z=0 := by linear_combination (norm:=ring_nf) -R
  exact ⟨P1,sub_eq_zero.mp ((mul_eq_zero.mp J).resolve_right K0)⟩

#print axioms regular_wronskian_zero
#print axioms unique_regular
end AdS4CFT3.DistantDiskFLM.DiracBessel
