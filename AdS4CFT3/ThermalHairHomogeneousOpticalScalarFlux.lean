import AdS4CFT3.ThermalHairHomogeneousActualCompactPotential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The genuine homogeneous scalar radial imaginary current

After the true areal Einstein constraints eliminate the metric,
the actual homogeneous optical master has a real potential and
positive speed S. Its conserved real-frequency Klein–Gordon current
is Im(conj psi * eta); at nonreal growing z its derivative is
Im(z²) |psi|² / S. This is the one-channel physical spectral law,
not the lambda>0 coupled-chart flux. Equal zero endpoint currents
exclude all off-axis growing solutions, independently of any
sign-changing effective potential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

structure RealOpticalMasterRows (R:ℝ) (z:ℂ) (s U:ℝ→ℝ) (ψ η:ℝ→ℂ):Prop where
  field : ∀r>R,HasDerivAt ψ (η r/(s r:ℂ)) r
  normal : ∀r>R,HasDerivAt η ((z^2+(U r:ℂ))/(s r:ℂ)*ψ r) r

def homogeneousCurrent (ψ η:ℝ→ℂ) (r:ℝ):ℝ:=(conj (ψ r)*η r).im

theorem actual_homogeneous_real_optical_rows {P:PhysicalWeylProblem}
    (B:WeylBackground P) {z:ℂ} {ψ η:ℝ→ℂ}
    (H:OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s)
      (realLift P.p) (realLift P.M) ψ η):
    RealOpticalMasterRows P.R z P.s (actualHomogeneousPotential P) ψ η:=by
  refine ⟨H.field,?_⟩
  intro r hr
  simpa only [actual_homogeneous_potential_readout B hr,realLift] using H.normal r hr

theorem scalar_optical_current_jet {R:ℝ} {z:ℂ} {s U:ℝ→ℝ} {ψ η:ℝ→ℂ}
    (H:RealOpticalMasterRows R z s U ψ η) {r:ℝ} (hr:R<r) (sn:s r≠0):
    HasDerivAt (homogeneousCurrent ψ η) ((z^2).im/(s r)*Complex.normSq (ψ r)) r:=by
  have J:=((H.field r hr).star).fun_mul (H.normal r hr)
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r J).congr_deriv
  simp [Complex.star_def,Complex.add_im,Complex.mul_im,Complex.mul_re,
    Complex.div_im,Complex.div_re,Complex.normSq_apply,Complex.sq_norm]
  field_simp [sn] <;> ring

theorem homogeneous_offaxis_zero_current_exclusion
    {R:ℝ} {z:ℂ} {s U:ℝ→ℝ} {ψ η:ℝ→ℂ}
    (H:RealOpticalMasterRows R z s U ψ η) (sp:∀r>R,0<s r)
    (nonreal:(z^2).im≠0)
    (ir:Tendsto (homogeneousCurrent ψ η) (𝓝[>]R) (𝓝 0))
    (uv:Tendsto (homogeneousCurrent ψ η) atTop (𝓝 0)):
    ∀r>R,ψ r=0∧η r=0:=by
  let F:=fun r=>((z^2).im)*homogeneousCurrent ψ η r
  have J(r:ℝ)(hr:R<r):HasDerivAt F ((z^2).im^2/(s r)*Complex.normSq (ψ r)) r:=by
    convert (scalar_optical_current_jet H hr (sp r hr).ne').const_mul ((z^2).im) using 1 <;> ring
  have Fir:Tendsto F (𝓝[>]R) (𝓝 0):=by simpa [F] using ir.const_mul ((z^2).im)
  have Fuv:Tendsto F atTop (𝓝 0):=by simpa [F] using uv.const_mul ((z^2).im)
  have mono:MonotoneOn F (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
      (fun r hr=>(J r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioi] at hr
      exact (J r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [(J r hr).deriv]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (sp r hr).le) (Complex.normSq_nonneg _)
  have Fzero(r:ℝ)(hr:R<r):F r=0:=by
    apply le_antisymm
    · apply ge_of_tendsto Fuv
      filter_upwards [eventually_gt_atTop r] with t rt
      exact mono hr (hr.trans rt) rt.le
    · apply le_of_tendsto Fir
      filter_upwards [Ioo_mem_nhdsGT hr] with t ht
      exact mono ht.1 hr ht.2.le
  have vanish(r:ℝ)(hr:R<r):ψ r=0:=by
    have D:HasDerivAt F 0 r:=(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with t ht;exact Fzero t ht)
    have e:= (J r hr).unique D
    have ne: (z^2).im^2/(s r)≠0:=div_ne_zero (pow_ne_zero 2 nonreal) (sp r hr).ne'
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ne)
  intro r hr
  have D:HasDerivAt ψ 0 r:=(hasDerivAt_const r (0:ℂ)).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hr] with t ht;exact vanish t ht)
  have h:η r/(s r:ℂ)=0:=(H.field r hr).unique D
  exact ⟨vanish r hr,(div_eq_zero_iff.mp h).resolve_right (Complex.ofReal_ne_zero.mpr (sp r hr).ne')⟩

theorem homogeneous_imaginary_axis_current_conserved {R:ℝ} {z:ℂ} {s U:ℝ→ℝ} {ψ η:ℝ→ℂ}
    (H:RealOpticalMasterRows R z s U ψ η)
    (sp:∀r>R,s r≠0) (iz:z.re=0):
    ∀a>R,∀b>R,homogeneousCurrent ψ η a=homogeneousCurrent ψ η b:=by
  have zd:(z^2).im=0:=by rw [pow_two,Complex.mul_im,iz,zero_mul,mul_zero,add_zero]
  have D(r:ℝ)(hr:R<r):HasDerivAt (homogeneousCurrent ψ η) 0 r:=by
    simpa only [zd,zero_div,zero_mul] using scalar_optical_current_jet H hr (sp r hr)
  have C:ContinuousOn (homogeneousCurrent ψ η) (Ioi R):=
    fun r hr=>(D r hr).continuousAt.continuousWithinAt
  have diff:∀r∈interior (Ioi R),DifferentiableWithinAt ℝ (homogeneousCurrent ψ η) (interior (Ioi R)) r:=by
    intro r hr
    rw [interior_Ioi] at hr ⊢
    exact (D r hr).differentiableAt.differentiableWithinAt
  have dz:∀r∈interior (Ioi R),deriv (homogeneousCurrent ψ η) r=0:=by
    intro r hr;rw [interior_Ioi] at hr;exact (D r hr).deriv
  have mono:MonotoneOn (homogeneousCurrent ψ η) (Ioi R):=
    monotoneOn_of_deriv_nonneg (convex_Ioi R) C diff (fun r hr=>(dz r hr).ge)
  have anti:AntitoneOn (homogeneousCurrent ψ η) (Ioi R):=
    antitoneOn_of_deriv_nonpos (convex_Ioi R) C diff (fun r hr=>(dz r hr).le)
  intro a ha b hb
  rcases le_total a b with h|h
  · exact le_antisymm (mono ha hb h) (anti ha hb h)
  · exact le_antisymm (anti hb ha h) (mono hb ha h)

#print axioms actual_homogeneous_real_optical_rows
#print axioms homogeneous_offaxis_zero_current_exclusion
#print axioms homogeneous_imaginary_axis_current_conserved
end AdS4CFT3.Scalar.Thermal.Homogeneous
