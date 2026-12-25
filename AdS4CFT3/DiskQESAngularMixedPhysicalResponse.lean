import AdS4CFT3.DiskQESAngularFiniteResponseEquation
import AdS4CFT3.DiskQESRadialMixedResponsePhysical
import AdS4CFT3.DiskQESDipoleMeasuredEnergy

/-!
# Proper physical response contracts for all finite mixed output modes

The actual output inverse is selected by its nonnegative integer
angular frequency, not by a singular common Wronskian. For a
measurable output force with its appropriate endpoint contract,
the true response has actual C² equation, closed-chart continuous
height, globally measurable height, uniform cubic UV trace and
finite full physical disk quadratic energy. The zero channel
uses the natural-center radial inverse, and the exceptional
dipole uses its actual finite axis energy rather than the
ordinary n>1 zero-density limit.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

structure MixedPhysicalModeResponse (q : ℕ) (f u : ℝ→ℝ) : Prop where
  equation : MixedModeResponse q f u
  heightCont : ContinuousOn u (Icc 0 1)
  heightMeasured : Measurable u
  uvCubic : ∃C≥0,∀t∈Icc (0:ℝ) 1,|u t|≤C*t^3
  finiteEnergy : Integrable (fullQuad (harmonicJetR q (deriv u)) (harmonicJetA q u)) diskMeasure

theorem mixed_physical_mode_response_exists {q : ℕ} {f : ℝ→ℝ} (S : MixedOutputEndpoint (q:ℝ) f)
    (F : Measurable f):
    ∃u:ℝ→ℝ,MixedPhysicalModeResponse q f u := by
  by_cases Z:q=0
  · subst q
    obtain ⟨g,G,H⟩:=S.radial (by norm_num)
    have A:MixedModeResponse 0 f (displacement g):=by
      refine ⟨radial_displacement_C2 G,?_⟩
      intro t T;norm_num;rw [←H t T];exact sourced_equation G T.1
    refine ⟨displacement g,⟨A,(displacement_regular G).continuousOn,
      (displacement_regular G).measurable,radial_mixed_uniform_cubic G,?_⟩⟩
    simpa only [Nat.cast_zero,radialMixedR,radialMixedA] using radial_mixed_measured_energy G
  by_cases E:q=1
  · subst q
    have W:=S.dipole (by norm_num)
    have A:MixedModeResponse 1 f (Dipole.response f):=by
      refine ⟨Dipole.dipole_radial_C2 (Dipole.endpoint_dipole_split W),?_⟩
      intro t T;norm_num
      exact Dipole.actual_weighted_dipole_equation (Dipole.endpoint_dipole_split W) T
    refine ⟨Dipole.response f,⟨A,Dipole.dipole_weighted_response_closed_cont W,
      (Dipole.measurable_dipole_response F).1,Dipole.dipole_weighted_uniform_cubic_bound W,?_⟩⟩
    simpa only [Nat.cast_one,Dipole.leadingRadial,Dipole.leadingAngular] using (Dipole.dipole_measured_quad_quartic W F).1
  have Q:1<q:=by omega
  have R:1<(q:ℝ):=by exact_mod_cast Q
  have W:=S.ordinary R
  have A:MixedModeResponse q f (response q f):=by
    refine ⟨weighted_response_radial_C2 R (endpoint_source_is_split W),?_⟩
    intro t T
    change HasDerivAt (fun x=>Renyi.Disk.p x*deriv (response q f) x)
      ((q:ℝ)^2*Renyi.Disk.w t*response q f t+f t) t
    exact actual_weighted_response_equation R (endpoint_source_is_split W) T
  exact ⟨response q f,⟨A,weighted_response_closed_cont R W,measurable_weighted_response q F,
    weighted_uniform_cubic_bound R W,weighted_quad_integrable R W F⟩⟩

theorem mixed_physical_neg {q : ℕ} {f u : ℝ→ℝ} (S : MixedPhysicalModeResponse q f u):
    MixedPhysicalModeResponse q (fun x=> -f x) (fun x=> -u x) := by
  refine ⟨finite_response_neg S.equation,S.heightCont.neg,S.heightMeasured.neg,?_,?_⟩
  · obtain ⟨C,C0,H⟩:=S.uvCubic
    exact ⟨C,C0,fun t T=>by simpa using H t T⟩
  · apply S.finiteEnergy.congr
    apply ae_of_all;intro x
    unfold fullQuad quadratic harmonicJetR harmonicJetA waveFlux wave
    rw [show deriv (fun t=> -u t) x.1= -deriv u x.1 from deriv.neg]
    ring

#print axioms mixed_physical_mode_response_exists
#print axioms mixed_physical_neg
end AdS4CFT3.DiskQES.Angular
