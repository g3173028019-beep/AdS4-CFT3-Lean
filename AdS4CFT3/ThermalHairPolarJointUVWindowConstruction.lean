import AdS4CFT3.ThermalHairPolarJointActualUVTerminalSources
import AdS4CFT3.ThermalHairPolarUVJointFrequencyEnvelope

/-! # Construct a single true joint UV cutoff and initial amplitude bound

A joint coefficient tail on parameter×radius is stronger
than a separate fixed-background radiation window. Its
product-filter form gives one cutoff for every nearby
physical background and frequency. Choosing that cutoff
above 2M and using joint finite-radius continuity provides
the exact common WindowFlow data, not assumed uniform
bounds on solutions at infinity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real UniformBoundary
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {b:X}

theorem joint_UV_tail_to_common_window {a M:ℝ} (m:0≤M)
    (q:X→ℝ→Geo) (γ lam z:X→ℂ) (y:X→ℝ→Cell)
    (tail:∀ᶠ w:X×ℝ in 𝓝 b ×ˢ atTop,∀v:Cell,
      ‖residual (q w.1 w.2) (γ w.1) (lam w.1) (z w.1) v‖≤(M/w.2)*‖v‖)
    (rad:∀ᶠ x in 𝓝 b,∀r>a,HasDerivAt (y x)
      ((r:ℂ)⁻¹ • (damp (y x r)+jointUVResidual q γ lam z y x r)) r)
    (finite:∀r>a,ContinuousAt (fun x=>y x r) b):
    ∃c L:ℝ,a<c∧JointActualWindowFlow (b:=b) c M L q γ lam z y:=by
  obtain ⟨U,UN,V,VN,H⟩:=Filter.mem_prod_iff.mp tail
  obtain ⟨e,E⟩:=eventually_atTop.mp VN
  let c:=max (max (max a e) 1) (2*M)+1
  have maxlt:max (max (max a e) 1) (2*M)<c:=lt_add_one _
  have AC:a<c:=(le_max_left a e |>.trans (le_max_left _ 1) |>.trans (le_max_left _ _)).trans_lt maxlt
  have EC:e<c:=(le_max_right a e |>.trans (le_max_left _ 1) |>.trans (le_max_left _ _)).trans_lt maxlt
  have C1:1<c:=(le_max_right (max a e) 1 |>.trans (le_max_left _ _)).trans_lt maxlt
  have C2:2*M<c:=(le_max_right _ _).trans_lt maxlt
  let L:=‖y b c‖+1
  have B:∀ᶠ x in 𝓝 b,‖y x c‖≤L:=((finite c AC).norm.eventually (Iio_mem_nhds (lt_add_one _))).mono (fun _ h=>h.le)
  refine ⟨c,L,AC,⟨C1,m,(div_le_iff₀ (zero_lt_one.trans C1)).mpr (by linarith),B,?_,?_⟩⟩
  · filter_upwards [UN] with x hx
    intro r hr v
    exact H (show (x,r)∈U×ˢV from ⟨hx,E r (EC.le.trans hr)⟩) v
  · exact rad.mono fun _ R r hr=>R r (AC.trans_le hr)

theorem joint_UV_sources_from_common_coefficient_tail {a M:ℝ} (m:0≤M)
    (q:X→ℝ→Geo) (γ lam z:X→ℂ) (y:X→ℝ→Cell)
    (tail:∀ᶠ w:X×ℝ in 𝓝 b ×ˢ atTop,∀v:Cell,
      ‖residual (q w.1 w.2) (γ w.1) (lam w.1) (z w.1) v‖≤(M/w.2)*‖v‖)
    (rad:∀ᶠ x in 𝓝 b,∀r>a,HasDerivAt (y x)
      ((r:ℂ)⁻¹ • (damp (y x r)+jointUVResidual q γ lam z y x r)) r)
    (finite:∀r>a,ContinuousAt (fun x=>y x r) b) (κ:X→ℂ) (K:ContinuousAt κ b):
    ContinuousAt (jointTerminal (jointAngularTrace y)) b∧
    ContinuousAt (jointTerminal (jointBFSlopeTrace y)) b∧
    ContinuousAt (jointTerminal (jointBFValueTrace y)) b∧
    ContinuousAt (fun x=>κ x*jointTerminal (jointBFSlopeTrace y) x-jointTerminal (jointBFValueTrace y) x) b:=by
  obtain ⟨c,L,ac,F⟩:=joint_UV_tail_to_common_window m q γ lam z y tail rad finite
  let Fin:=fun r (hr:c≤r)=>finite r (ac.trans_le hr)
  exact ⟨joint_actual_UV_metric_source_continuity F Fin,joint_actual_UV_slope_source_continuity F Fin,
    joint_actual_UV_value_source_continuity F Fin,joint_actual_UV_Robin_source_continuity F Fin κ K⟩

/-- A true moving-distance tail translates into an absolute radial tail on
one common physical exterior. Only continuity of the horizon radius at the
reference parameter is needed to control the shift. -/
theorem moving_to_absolute_UV_tail (R:X→ℝ) (Rc:ContinuousAt R b) {P:X×ℝ→Prop}
    (E:∀ᶠ w:X×ℝ in 𝓝 b ×ˢ atTop,P (w.1,R w.1+w.2)):
    ∀ᶠ w:X×ℝ in 𝓝 b ×ˢ atTop,P w:=by
  obtain ⟨U,UN,V,VN,H⟩:=Filter.mem_prod_iff.mp E
  obtain ⟨e,Ee⟩:=eventually_atTop.mp VN
  have S:∀ᶠ x in 𝓝 b,R x<R b+1:=Rc.tendsto.eventually (Iio_mem_nhds (lt_add_one _))
  have L:∀ᶠ w:X×ℝ in 𝓝 b ×ˢ atTop,w.1∈U∧R w.1<R b+1∧e+R b+1≤w.2:=by
    exact (tendsto_fst.eventually UN).and ((tendsto_fst.eventually S).and (tendsto_snd.eventually (eventually_ge_atTop _)))
  filter_upwards [L] with w hw
  have h:e≤w.2-R w.1:=by linarith [hw.2.1,hw.2.2]
  have K:=H (show (w.1,w.2-R w.1)∈U×ˢV from ⟨hw.1,Ee _ h⟩)
  change P (w.1,R w.1+(w.2-R w.1)) at K
  rw [show R w.1+(w.2-R w.1)=w.2 by ring] at K
  exact K

#print axioms joint_UV_sources_from_common_coefficient_tail
#print axioms moving_to_absolute_UV_tail
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
