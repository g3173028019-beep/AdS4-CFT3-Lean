import AdS4CFT3.ThermalHairBaldPolarFundamentalHorizon
import AdS4CFT3.ThermalHairPolarSourceWork

/-!
# Explicit source-free damped longitudinal metric responses of the massless saddle

For every scalar harmonic λ>0, z²+z+λ=0 yields an exact ingoing
Regge–Wheeler-gauge perturbation with zero boundary metric, nonzero
subleading stress, and no KG perturbation. The hyperbolic graviton
potential also appears in Birmingham–Mokhtari (hep-th/0609028, §§3–4),
but their eq. (36) uses *Dirichlet on the master*. Here holding the
boundary metric fixed gives the Neumann master condition, and the
fundamental damping instead has z=−1/2±sqrt(1/4−λ). The result constructs
this pair; it does not claim that these are the only damped overtones.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
open Set Filter Complex
open scoped Topology

theorem ratio_boundary : Tendsto (fun r : ℝ=>(r:ℂ)^2/f r) atTop (𝓝 1) := by
  have A:Tendsto (fun r : ℝ=>1-((r:ℂ)⁻¹)^2) atTop (𝓝 (1:ℂ)):=by
    simpa using (tendsto_const_nhds (x:=(1:ℂ))).sub (inverse_radius.pow 2)
  apply (show Tendsto (fun r : ℝ=>(1-((r:ℂ)⁻¹)^2)⁻¹) atTop (𝓝 1) by simpa using A.inv₀ one_ne_zero).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r er
  have n:=nonzero_radius er;have m:=speed_nonzero er
  have e:1-((r:ℂ)⁻¹)^2=f r/(r:ℂ)^2:=by dsimp [f];field_simp [n] <;> ring
  rw [e,inv_div]

theorem fundamental_trace (z : ℂ) :
    MetricTrace z (metric z (amplitude z)) 0 (-2*q z) (-4*q z) := by
  let A:=amplitude z
  have hA:Tendsto A atTop (𝓝 1):=amplitude_infinity z
  have B:Tendsto (fun r : ℝ=>A r*((r:ℂ)^2/f r)) atTop (𝓝 1):=by simpa using hA.mul ratio_boundary
  have W:Tendsto (fun r : ℝ=>1+((r:ℂ)⁻¹)^2) atTop (𝓝 (1:ℂ)):=by
    simpa using (inverse_radius.pow 2).const_add 1
  constructor
  · apply (show Tendsto (fun r : ℝ=>q z*(A r*(r:ℂ)⁻¹)) atTop (𝓝 0) by
      simpa using (hA.mul inverse_radius).const_mul (q z)).congr'
    filter_upwards with r;dsimp [metric,frame,pack,A];ring
  · apply (show Tendsto (fun r : ℝ=>-2*q z*((A r*((r:ℂ)^2/f r))*(1+((r:ℂ)⁻¹)^2))) atTop (𝓝 (-2*q z)) by
      simpa using (B.mul W).const_mul (-2*q z)).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r e
    dsimp [metric,frame,pack,A];field_simp [nonzero_radius e,speed_nonzero e] <;> ring
  · apply (show Tendsto (fun r : ℝ=>-4*q z*((A r*((r:ℂ)^2/f r))*(r:ℂ)⁻¹)) atTop (𝓝 (2*z*0)) by
      simpa using (B.mul inverse_radius).const_mul (-4*q z)).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r e
    dsimp [metric,frame,pack,A];field_simp [nonzero_radius e,speed_nonzero e] <;> ring
  · apply (show Tendsto (fun r=>A r*q z) atTop (𝓝 (-(-2*q z)/2)) by
      convert hA.mul_const (q z) using 1 <;> ring).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r e
    dsimp [metric,frame,pack,A];field_simp [nonzero_radius e] <;> ring
  · apply (show Tendsto (fun r : ℝ=>-4*q z*(A r*((r:ℂ)^2/f r))) atTop (𝓝 (-4*q z)) by
      simpa using B.const_mul (-4*q z)).congr'
    filter_upwards with r;dsimp [metric,frame,pack,A];ring

theorem fundamental_subleading_stress {z : ℂ} (zn : z≠0) (np : z+2≠0) :
    let h:= -2*q z;let j:= -4*q z
    boundaryMaster z h j=1 ∧ -(j+z*h)/2=z ∧
    metricPressure (branch z) z h j= -(1+branch z/2)*q z-z^2 := by
  dsimp [boundaryMaster,metricPressure,q,branch];constructor
  · field_simp [zn,np] <;> ring
  · constructor <;> field_simp [zn,np] <;> ring

theorem root_conditions {z : ℂ} {lam : ℝ} (lp : 0<lam) (root : z^2+z+(lam:ℂ)=0) :
    branch z=(lam:ℂ) ∧ z≠0 ∧ z+2≠0 ∧ z.re<0 := by
  have a:branch z=(lam:ℂ):=by unfold branch;linear_combination (norm:=ring) -root
  have re:=congrArg Complex.re root
  have im:=congrArg Complex.im root
  simp only [pow_two,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.zero_re,
    Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.zero_im,add_zero] at re im
  refine ⟨a,?_,?_,?_⟩
  · intro e;subst z;simp at re;linarith
  · intro e;have ez:z= -2:=by linear_combination e
    rw [ez] at re;norm_num at re;linarith
  · by_cases i:z.im=0
    · rw [i] at re;nlinarith [sq_nonneg z.re]
    · have h:(2*z.re+1)*z.im=0:=by linear_combination (norm:=ring) im
      have v:=(mul_eq_zero.mp h).resolve_right i;linarith

/-- The input λ is any actual compact scalar-Laplacian eigenvalue (the
angular harmonic is suppressed after separation); all radial quantities
in the conclusion are given, not parameterized boundary data. -/
theorem physical_fundamental {z : ℂ} {lam : ℝ} (lp : 0<lam) (root : z^2+z+(lam:ℂ)=0)
    (γ : ℂ) (M : ℝ→ℂ) :
    let w:=metric z (amplitude z);let t:=incomingFrame z 1
    z.re<0 ∧ Einstein M γ lam z w ∧
    Ingoing 1 (fun _=>1) speed (fun r=>2*(r:ℂ)) (fun _=>0) γ lam z w (phase z) (incomingFrame z) t ∧
    t.size≠0 ∧ MetricTrace z w 0 (-2*q z) (-4*q z) ∧
    Tendsto (wave z w) atTop (𝓝 1) ∧ -((-4*q z)+z*(-2*q z))/2=z := by
  obtain ⟨eq,zn,np,neg⟩:=root_conditions lp root
  have H:=fundamental_einstein zn np (fun r e=>amplitude_jet z e) γ M
  have J:=actual_ingoing z γ zn np
  have B:=fundamental_trace z
  have uv:=(boundary_inputs B zn (lam:ℂ)).1
  have str:=fundamental_subleading_stress zn np
  rw [eq] at H J
  exact ⟨neg,H,J,size_at_horizon zn np,B,by simpa only [str.1] using uv,str.2.1⟩

#print axioms physical_fundamental
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
