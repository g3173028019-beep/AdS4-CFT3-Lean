import AdS4CFT3.AnnularRTFiniteAction
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The physical Poincaré-area counterterm and independent conformal ends

For either orientation, a boundary circle of radius r contributes the
counterterm r/z at physical depth z (per 2πL²). It differs from the
angular cotangent counterterm by o(1). Arbitrary independently vanishing
cut parameters are permitted, and for a *common physical* z=δ the two
divergences combine to (r_inner+r_outer)/δ. Thus the finite action
computed in the angular coordinate is the physical renormalized area.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def physicalCounter (a σ s : ℝ) := exp (-σ*profile a 0 s)/(a*sin s)

theorem zero_profile {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    profile a 0 0=0 ∧ HasDerivAt (profile a 0) 0 0 := by
  refine ⟨(boundary_scale_and_waist a 0).1,?_⟩
  simpa only [waistSpeed,sin_zero,zero_pow (by decide : 2≠0),mul_zero,zero_div] using profile_d A 0 0

theorem boundary_counter_difference {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (σ : ℝ) :
    Tendsto (fun s=>angleCounter a s-physicalCounter a σ s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let W := profile a 0
  let f := fun s:ℝ=>cos s-exp (-σ*W s)
  obtain ⟨w0,wd⟩ := zero_profile A
  have fd : HasDerivAt f 0 0 := by
    have h := (hasDerivAt_cos (0:ℝ)).fun_sub ((wd.const_mul (-σ)).exp)
    simpa only [sin_zero,neg_zero,mul_zero,sub_zero] using h
  have f0 : f 0=0 := by simp [f,W,w0]
  have F : Tendsto (fun s=>f s/s) (𝓝[>] 0) (𝓝 0) := by
    apply (hasDerivAt_iff_tendsto_slope_left_right.mp fd).2.congr
    intro s; rw [slope_def_field,f0,sub_zero,sub_zero]
  have D : Tendsto (fun s:ℝ=>sin s/s) (𝓝[>] 0) (𝓝 1) := by
    have sd : HasDerivAt sin 1 0 := by simpa only [cos_zero] using hasDerivAt_sin (0:ℝ)
    apply (hasDerivAt_iff_tendsto_slope_left_right.mp sd).2.congr
    intro s; rw [slope_def_field,sin_zero,sub_zero,sub_zero]
  have H := F.div (D.const_mul a) (by simpa using A.1.ne' : a*1≠0)
  rw [zero_div] at H; apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with s S
  change (f s/s)/(a*(sin s/s))=cos s/(a*sin s)-exp (-σ*W s)/(a*sin s)
  unfold f; field_simp [S.1.ne',(sin_pos_of_pos_of_lt_pi S.1 S.2).ne',A.1.ne']

theorem physical_half_limit {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (σ : ℝ) :
    Tendsto (fun s=>branchIntegral a s-physicalCounter a σ s) (𝓝[>] (0:ℝ)) (𝓝 (finiteHalfArea a)) := by
  have H := (finite_half_limit A).add (boundary_counter_difference A σ)
  rw [add_zero] at H
  exact H.congr (fun _=>by ring)

theorem inner_physical_counter {a s : ℝ} (u : ℝ) :
    surfaceRadius a u 0/surfaceDepth a u s=physicalCounter a 1 s := by
  have z := (boundary_scale_and_waist a u).1
  simp only [surfaceRadius,rho,zeta,sin_zero,mul_zero,ang,zero_pow (by decide : 2≠0),sub_zero,sqrt_one,mul_one,z]
  change exp u/(exp (u+∫t in (0:ℝ)..s,waistSpeed a t)*(a*sin s))=_
  simp only [physicalCounter,profile,zero_add,neg_one_mul,exp_neg,exp_add]
  field_simp [(exp_pos u).ne',(exp_pos _).ne']

theorem outer_physical_counter {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ) :
    surfaceRadius a u π/surfaceDepth a u (π-s)=physicalCounter a (-1) s := by
  have E := profile_reflection a u A s
  rw [(boundary_scale_and_waist a u).2] at E
  have b : profile a u (π-s)=u+2*halfWidth a-profile a 0 s := by unfold profile at E ⊢; linarith
  rw [(both_boundary_radii A u).2.1,surfaceDepth,depth,b,zeta,sin_pi_sub]
  simp only [physicalCounter,neg_neg,one_mul,exp_sub,exp_add]
  field_simp [(exp_pos u).ne',(exp_pos _).ne']

theorem physical_area_two_cutoffs {α : Type*} {l : Filter α} {L H : α→ℝ} {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ)
    (left : Tendsto L l (𝓝[>] 0)) (right : Tendsto H l (𝓝[>] 0)) :
    Tendsto (fun n=>(∫s in L n..π-H n,actualDensity a u s)-surfaceRadius a u 0/surfaceDepth a u (L n)-
      surfaceRadius a u π/surfaceDepth a u (π-H n)) l (𝓝 (connectedArea a)) := by
  have C := ((physical_half_limit A 1).comp left).add ((physical_half_limit A (-1)).comp right)
  rw [←two_mul,←connectedArea] at C
  apply C.congr'
  filter_upwards [left.eventually (Ioo_mem_nhdsGT (show (0:ℝ)<π/2 by positivity)),
    right.eventually (Ioo_mem_nhdsGT (show (0:ℝ)<π/2 by positivity))] with n ln hn
  change (branchIntegral a (L n)-physicalCounter a 1 (L n))+(branchIntegral a (H n)-physicalCounter a (-1) (H n))=_
  rw [physical_integral_halves A (Ioo_subset_Ioc_self ln) (Ioo_subset_Ioc_self hn),inner_physical_counter,outer_physical_counter A]
  ring

theorem common_physical_area_limit {α : Type*} {l : Filter α} {L H δ : α→ℝ} {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ)
    (left : Tendsto L l (𝓝[>] 0)) (right : Tendsto H l (𝓝[>] 0))
    (cut : ∀ᶠ n in l,surfaceDepth a u (L n)=δ n ∧ surfaceDepth a u (π-H n)=δ n) :
    Tendsto (fun n=>(∫s in L n..π-H n,actualDensity a u s)-(surfaceRadius a u 0+surfaceRadius a u π)/δ n)
      l (𝓝 (connectedArea a)) := by
  apply (physical_area_two_cutoffs A u left right).congr'
  filter_upwards [cut] with n h
  change (∫s in L n..π-H n,actualDensity a u s)-surfaceRadius a u 0/surfaceDepth a u (L n)-surfaceRadius a u π/surfaceDepth a u (π-H n)=_
  rw [h.1,h.2]; ring

#print axioms common_physical_area_limit
end AdS4CFT3.AnnularRT
