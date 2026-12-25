import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialSecondJet
/-! Genuine weak differentiated bound and actual axial second horizon limit. -/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

structure AxialLowBounds (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ):Prop where
  y:RadialBound Y
  q:RadialBound (axialQ K c s Y)
  v:RadialBound (load 3 K c)
  v1:RadialBound (axialVD c)
  p1:RadialBound extPD
  p2:RadialBound extPDD
  p3:RadialBound extPDDD
  p4:RadialBound extPDDDD

lemma axial_lower_bounds {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    AxialLowBounds K c s Y:=by
  obtain ⟨B,B0,Bb⟩:=axial_coeff_bounds A
  exact ⟨⟨B,B0,fun x X=>(Bb x X).1⟩,axial_Q_bounded S s0 A,
    ⟨B,B0,fun x X=>(Bb x X).2.1⟩,⟨B,B0,fun x X=>(Bb x X).2.2⟩,
    ⟨12,by norm_num,fun x X=>(extP_norm_bounds X).2.2.trans (by linarith [X.2.le])⟩,
    ⟨60,by norm_num,fun _ X=>ext_PDD_bound X⟩,
    ⟨96,by norm_num,fun _ X=>ext_pDDD_bound X⟩,
    ⟨72,by norm_num,fun x _=>by norm_num [extPDDDD]⟩⟩

lemma axial_Z_weak2 {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,x^2*‖axialZ K c s Y x‖≤C:=by
  have B:=axial_lower_bounds S s0 A
  have C:RadialBound (fun _=>2*s):=⟨‖2*s‖,norm_nonneg _,fun _ _=>le_rfl⟩
  obtain ⟨M,M0,MB⟩:=(B.v.mul B.y).sub ((B.p1.add C).mul B.q)
  refine ⟨M,M0,?_⟩
  intro x X
  have E:extP x*axialZ K c s Y x=axialF K c Y x-(extPD x+2*s)*axialQ K c s Y x:=by
    linear_combination axial_Z_equation K c s Y X
  calc
    _≤‖extP x‖*‖axialZ K c s Y x‖:=mul_le_mul_of_nonneg_right (extP_norm_bounds X).1 (norm_nonneg _)
    _=‖axialF K c Y x-(extPD x+2*s)*axialQ K c s Y x‖:=by rw [←norm_mul,E]
    _≤_:=MB x X

lemma axial_second_control {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    ForcedControl 2 s (axialZ K c s Y) (axialW K c s Y) (axialZF K c s Y)
      (axialZFD K c s Y) (axialZFDD K c s Y):=by
  have B:=axial_lower_bounds S s0 A
  have C:=B.v.sub B.p2
  have z:RadialBound (fun _ :ℝ=>(0:ℂ)):=⟨0,le_rfl,fun _ _=>by simp⟩
  refine ⟨axial_second_jet S s0 A,?_,axial_Z_weak2 S s0 A,?_,?_⟩
  · exact (B.v1.mul B.y).add (C.mul B.q)
  · exact ((B.y.scale 24).add (((B.v1.scale 2).sub B.p3).mul B.q)).affine C _
  · obtain ⟨M,M0,Mb⟩:=z.affine2 ((B.v1.scale 3).sub (B.p3.scale 2)) C
      (axialZ K c s Y) (axialW K c s Y)
    refine ⟨M,M0,fun x X=>?_⟩
    simpa only [zero_add,axialZFDD] using Mb x X

def axialSecondValue (K c:ℝ) (s H:ℂ):ℂ:=
  (axialVD c 0*H+(load 3 K c 0-extPDD 0)*(load 3 K c 0*H/(2*s)))/(2*s)
theorem axial_second_limit {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (axialZ K c s Y) (𝓝[>](0:ℝ)) (𝓝 (axialSecondValue K c s H)):=by
  have Y0:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 H):=by
    rw [←A.horizon];exact A.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have Q:=axial_horizon_slope_limit S s0 A
  have V:=(axial_VD K c 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have V1:=(axial_VDD c 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have P2:=(ext_pDDD 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  exact forced_extremal_limit (by norm_num:2≤2) S s0 (axial_second_control S s0 A)
    ((V1.mul Y0).add ((V.sub P2).mul Q))

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
