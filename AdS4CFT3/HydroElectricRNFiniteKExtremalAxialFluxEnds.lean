import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialUV
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalWaveEnds
/-!
# Actual axial endpoint fluxes for the double-zero extremal horizon

At a homogeneous Dirichlet source the real boundary quotient
has an actual derivative limit. At the horizon the incoming
weighted momentum tends to zero; positive-real Laplace part
attenuates the physical Schwarzschild phase, while real
frequency uses the conserved oscillatory Wronskian.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

def axialPre (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  -axialJ K c s Y (1-u)-s*Y (1-u)

lemma axial_Y_ir {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (fun u=>Y (1-u)) (𝓝[<](1:ℝ)) (𝓝 H):=by
  have t:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 (Y 0)):=
    A.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [A.horizon] at t
  exact t.comp distance_tip

lemma axial_Pre_ir {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (S:0≤s.re)
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (axialPre K c s Y) (𝓝[<](1:ℝ)) (𝓝 (-s*H)):=by
  have W:=(axial_J_tip S A).comp distance_tip
  have P:=axial_Y_ir A
  change Tendsto (fun u=>-axialJ K c s Y (1-u)-s*Y (1-u)) _ _
  simpa only [Function.comp_apply,neg_zero,zero_sub,neg_mul] using W.neg.sub (P.const_mul s)

lemma axial_quotient_uv {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y) (src:Y 1=0):
    Tendsto (fun u=>((u⁻¹:ℝ):ℂ)*Y (1-u)) (𝓝[>](0:ℝ)) (𝓝 (-axialJ K c s Y 1)):=by
  have E:=axial_actual_boundary_derivative S s0 A
  have T:= (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0:ℝ)∉Ioi 0)).mp
    (E.mono Ioi_subset_Ici_self)
  apply T.congr'
  filter_upwards [] with u
  simp [slope,src,Complex.real_smul]

lemma axial_uv_shift {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y) (src:Y 1=0):
    Tendsto (fun u=>axialSchP K c s Y u-(d 3 u:ℂ)*extSchY s Y u) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have F:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).ofReal_comp.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have P0:=axial_J_uv S A
  have Y0:=axial_Y_uv A
  rw [src] at Y0
  have D:=axial_quotient_uv S s0 A src
  have E:=P0.neg.sub (Y0.const_mul s)
  have T: Tendsto (fun u=>phase 3 s u*(-axialJ K c s Y (1-u)-s*Y (1-u)
      -(f 3 u:ℂ)*((u⁻¹:ℝ):ℂ)*Y (1-u))) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have W: Tendsto (fun u=>-axialJ K c s Y (1-u)-s*Y (1-u)-(f 3 u:ℂ)*(((u⁻¹:ℝ):ℂ)*Y (1-u))) 
      (𝓝[>](0:ℝ)) (𝓝 0):=by
      simpa only [mul_zero,sub_zero,one_mul,sub_self] using E.sub (F.mul D)
    simpa only [one_mul,mul_zero,mul_assoc] using (ext_phase_boundary s).mul W
  apply T.congr'
  filter_upwards [] with u
  unfold axialSchP extSchY d
  push_cast
  ring

theorem axial_uv_fluxes {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y) (src:Y 1=0):
    Tendsto (flux 3 s (extSchY s Y) (axialSchP K c s Y)) (𝓝[>](0:ℝ)) (𝓝 0) ∧
    Tendsto (fun u=>cross (extSchY s Y u) (axialSchP K c s Y u)) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨Y0,P⟩:=axial_actual_uv_values S A
  rw [src] at Y0 P
  have D:=axial_uv_shift S s0 A src
  constructor
  · change Tendsto (fun u=>dot (s*extSchY s Y u) (axialSchP K c s Y u-(d 3 u:ℂ)*extSchY s Y u)) _ _
    simpa [dot] using dot_limit (Y0.const_mul s) D
  · simpa [cross] using cross_limit Y0 P

lemma axial_shift_ir {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (fun u=>axialPre K c s Y u-(d 3 u:ℂ)*Y (1-u)) (𝓝[<](1:ℝ)) (𝓝 (-s*H)):=by
  have dC:ContinuousAt (d 3) 1:=(dD (by norm_num: (1:ℝ)≠0)).continuousAt
  have d0:d 3 1=0:=by simp [d,f]
  have F:Tendsto (fun u:ℝ=>(d 3 u:ℂ)) (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa only [d0,Complex.ofReal_zero,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (dC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1)))
  simpa only [zero_mul,sub_zero] using (axial_Pre_ir S A).sub (F.mul (axial_Y_ir A))

theorem axial_ir_growing {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:0<s.re) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (flux 3 s (extSchY s Y) (axialSchP K c s Y)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have E:=ext_phase_decay S
  have y:Tendsto (extSchY s Y) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun u=>phase 3 s u*Y (1-u)) _ _
    simpa only [zero_mul] using E.mul (axial_Y_ir A)
  have p:Tendsto (fun u=>axialSchP K c s Y u-(d 3 u:ℂ)*extSchY s Y u) (𝓝[<](1:ℝ)) (𝓝 0):=by
    have T:=E.mul (axial_shift_ir S.le A)
    simp only [zero_mul] at T
    apply T.congr'
    filter_upwards [] with u
    unfold axialSchP axialPre extSchY
    ring
  change Tendsto (fun u=>dot (s*extSchY s Y u) (axialSchP K c s Y u-(d 3 u:ℂ)*extSchY s Y u)) _ _
  simpa [dot] using dot_limit (y.const_mul s) p

theorem axial_ir_axis {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (S:s.re=0) (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    Tendsto (fun u=>cross (extSchY s Y u) (axialSchP K c s Y u))
      (𝓝[<](1:ℝ)) (𝓝 (-s.im*normSq H)):=by
  have E:∀u:ℝ,cross (extSchY s Y u) (axialSchP K c s Y u)=
      cross (Y (1-u)) (axialPre K c s Y u):=by
    intro u
    have C:cross (extSchY s Y u) (axialSchP K c s Y u)=
      normSq (phase 3 s u)*cross (Y (1-u)) (axialPre K c s Y u):=by
      simp [extSchY,axialSchP,axialPre,cross,normSq_apply,Complex.mul_re,Complex.mul_im]
      ring
    rw [C,phase_real_axis 3 S,one_mul]
  rw [show (fun u=>cross (extSchY s Y u) (axialSchP K c s Y u))=
    fun u=>cross (Y (1-u)) (axialPre K c s Y u) from funext E]
  convert cross_limit (axial_Y_ir A) (axial_Pre_ir (le_of_eq S.symm) A) using 1
  simp [cross,normSq_apply,Complex.mul_re,Complex.mul_im,S]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
