import AdS4CFT3.HydroSpectralGlobalRNAnalytic
import AdS4CFT3.HydroSpectralRectangleCauchy
import Mathlib.Analysis.Calculus.DSlope

/-!
# A regular contour for the *unsubtracted* static response

Subtracting χ(0)/(1+s) in a temporary contour integrand removes its
boundary pole, without subtracting any contact term from the observable
χ. The subtracted comparison function has exactly known spectral mass.
This avoids a principal-value convention or a contour indentation at
zero frequency. The temporary function is assigned its proper analytic
limit there, not a value manufactured by totalized division.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Rectangle

def comparison (f : ℂ → ℂ) (z : ℂ) := f z-f 0/(1+z)
def quotient (g : ℂ → ℂ) (b z : ℂ) := if z=0 then b else g z/z

theorem comparison_zero (f : ℂ → ℂ) : comparison f 0=0 := by simp [comparison]

theorem comparison_analytic {f : ℂ → ℂ} (h : holomorphicTrace f) :
    holomorphicTrace (comparison f) := by
  intro s hs
  obtain ⟨g,A,e⟩:=h s hs
  have n : 1+s≠0 := by
    intro z; have r:=congrArg Complex.re z
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at r
    change 0≤s.re at hs; linarith
  refine ⟨fun z=>g z-f 0/(1+z),A.fun_sub (analyticAt_const.fun_div (analyticAt_const.fun_add analyticAt_id) n),?_⟩
  filter_upwards [e] with z zz; unfold comparison; rw [zz]

/-- Removability from an actual local complex chart. The derivative
used as a representative at zero is from the chart, not the derivative
of an arbitrary extension by zero into the left half-plane. -/
theorem removable_boundary_zero {g : ℂ → ℂ} (h : holomorphicTrace g) (gz : g 0=0) :
    ∃ b:ℂ, holomorphicTrace (quotient g b) := by
  have h0 : (0:ℂ)∈half := by change 0≤(0:ℂ).re; simp
  obtain ⟨G,A,e⟩:=h 0 h0
  have z0 : G 0=0 := (e.eq_of_nhdsWithin h0).symm.trans gz
  refine ⟨deriv G 0,?_⟩
  intro s hs
  by_cases z:s=0
  · subst s; refine ⟨dslope G 0,analyticAt_dslope.mpr A,?_⟩
    filter_upwards [e] with w H
    by_cases t:w=0
    · simp [t,quotient,dslope_same]
    · rw [quotient,ite_eq_right t,dslope_of_ne _ t,slope_def_field,z0,sub_zero,sub_zero,H]
  · obtain ⟨L,T,p⟩:=h s hs
    refine ⟨fun w=>L w/w,T.fun_div analyticAt_id z,?_⟩
    filter_upwards [p,(eventually_ne_nhds z).filter_mono nhdsWithin_le_nhds] with w W side
    rw [quotient,ite_eq_right side,W]

theorem laplace_separation {s : ℂ} (hs : 0≤s.re) : ‖s‖≤‖1+s‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,zero_add]
  nlinarith only [hs]

theorem quadratic_comparison {f : ℂ → ℂ} {C R : ℝ}
    (h : ∀s∈half, R≤‖s‖ → ‖f s‖≤C/‖s‖) (b : ℂ) :
    QuadraticTail (quotient (comparison f) b) (C+‖f 0‖) (max 1 R) := by
  intro z zc rb
  have r : 1≤‖z‖ := (le_max_left 1 R).trans rb
  have p : 0<‖z‖ := by linarith
  have nz:=norm_pos_iff.mp p
  have cmp:‖f 0‖/‖1+z‖≤‖f 0‖/‖z‖ := div_le_div_of_nonneg_left (norm_nonneg _) p (laplace_separation zc)
  rw [quotient,ite_eq_right nz,comparison,norm_div]
  calc ‖f z-f 0/(1+z)‖/‖z‖ ≤ (‖f z‖+‖f 0/(1+z)‖)/‖z‖ :=
          div_le_div_of_nonneg_right (norm_sub_le ..) p.le
       _ ≤ (C/‖z‖+‖f 0‖/‖z‖)/‖z‖ := by
          rw [norm_div]; exact div_le_div_of_nonneg_right (add_le_add (h z zc ((le_max_right 1 R).trans rb)) cmp) p.le
       _ = _ := by ring

theorem causal_contour {f : ℂ → ℂ} (hol : holomorphicTrace f) {C R : ℝ} (cn : 0≤C)
    (h : ∀s∈half, R≤‖s‖ → ‖f s‖≤C/‖s‖) :
    ∃ b:ℂ, Integrable (fun y:ℝ=>quotient (comparison f) b (point 0 y)) ∧
      (∫y:ℝ,quotient (comparison f) b (point 0 y))=0 := by
  obtain ⟨b,k⟩:=removable_boundary_zero (comparison_analytic hol) (comparison_zero f)
  exact ⟨b,Rectangle.vanishing (add_nonneg cn (norm_nonneg _)) (quadratic_comparison h b) (trace_differentiable k)⟩

theorem comparison_axis {ω : ℝ} (wn : ω≠0) (A : ℝ) (w : ℂ) :
    ((w-(A:ℂ)/(1+point 0 ω))/(point 0 ω)).re=w.im/ω+A*(1+ω^2)⁻¹ := by
  have pos : 1+ω^2≠0 := (by positivity : 0<1+ω^2).ne'
  rw [Complex.div_re]
  simp only [Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.div_im,point_re,point_im,
    Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,
    add_zero,zero_add,zero_mul,mul_zero,mul_one,one_mul,sub_zero,zero_sub]
  rw [←sq]; field_simp [wn,pos]; ring

/-- Abstract form with the real-time reflection convention. Its inputs are
local holomorphic extension all along the physical half-plane, a uniform
O(1/|s|) bound and the boundary measurements. No dispersion equality,
spectral integrability, positivity or microscopic KMS state is an input. -/
theorem zero_frequency_integral {f : ℂ → ℂ} {χ : ℝ → ℂ} {A C R : ℝ}
    (hol : holomorphicTrace f) (cn : 0≤C) (h : ∀s∈half, R≤‖s‖ → ‖f s‖≤C/‖s‖)
    (zero : f 0=(A:ℂ)) (axis : ∀ω:ℝ, (f (point 0 ω)).im= -(χ ω).im) :
    Integrable (fun ω:ℝ=>(χ ω).im/ω) ∧ (∫ω:ℝ, (χ ω).im/ω)=Real.pi*A := by
  obtain ⟨b,integ,vanish⟩:=causal_contour hol cn h
  let K:=fun y:ℝ=>A*(1+y^2)⁻¹
  let Z:=fun y:ℝ=>quotient (comparison f) b (point 0 y)
  have ik : Integrable K := integrable_inv_one_add_sq.const_mul A
  have ir : Integrable (fun y:ℝ=>(Z y).re) := integ.re
  have iz : (∫y:ℝ,(Z y).re)=0 := by
    rw [show (∫y:ℝ,(Z y).re)=(∫y:ℝ,Z y).re from integral_re integ,vanish,Complex.zero_re]
  have ev : (fun y:ℝ=>K y-(Z y).re)=ᵐ[volume] (fun y:ℝ=>(χ y).im/y) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with y yn
    have p : point 0 y≠0 := by intro z; exact yn (by simpa only [point_im,Complex.zero_im] using congrArg Complex.im z)
    change K y-(quotient (comparison f) b (point 0 y)).re=_
    rw [quotient,ite_eq_right p,comparison,zero,comparison_axis yn,axis]
    unfold K; ring
  refine ⟨(ik.sub ir).congr ev,?_⟩
  rw [←integral_congr_ae ev,integral_sub ik ir,iz,sub_zero]
  unfold K; rw [integral_const_mul,integral_univ_inv_one_add_sq,mul_comm]

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
