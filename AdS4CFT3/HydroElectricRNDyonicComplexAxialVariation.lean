import AdS4CFT3.HydroElectricRNDyonicAxialVariation
import Mathlib.Analysis.Complex.RealDeriv
/-! ## The charged spectral derivative need not be assumed real

The physical RN radial ODE has real coefficients on the colliding
spectral slice. An arbitrary complex ingoing normalization of the first
variation drops out of the UV impedance; reality follows rather than
being postulated.
-/
noncomputable section
open Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.SeedMoment

structure ComplexVariation (a:Data) where
  ψ : ℝ→ℂ
  momentum : ℝ→ℂ
  cψ : ContinuousOn ψ (Set.Icc (0:ℝ) 1)
  cπ : ContinuousOn momentum (Set.Icc (0:ℝ) 1)
  ode : ∀u∈Set.Ioo (0:ℝ) 1, ∃z:ℂ, HasDerivAt ψ (momentum u) u ∧ HasDerivAt momentum z u ∧
    f u • z+(fp u-χ) • momentum u-potential u • ψ u= (-u*a.φ u) • (1:ℂ)

def ComplexVariation.project {a:Data} (r:ComplexVariation a) (L:ℂ→L[ℝ]ℝ) (one:L 1=1):
    Variation a where
  ψ:=fun u=>L (r.ψ u)
  momentum:=fun u=>L (r.momentum u)
  cψ:=L.continuous.comp_continuousOn r.cψ
  cπ:=L.continuous.comp_continuousOn r.cπ
  ode:=by
    intro u hu;obtain ⟨z,d,e,h⟩:=r.ode u hu
    refine ⟨L z,L.hasFDerivAt.comp_hasDerivAt _ d,L.hasFDerivAt.comp_hasDerivAt _ e,?_⟩
    have eq:=congrArg L h
    simpa only [map_sub,map_add,map_smul,smul_eq_mul,one,mul_one] using eq

theorem ComplexVariation.boundary {a:Data} (r:ComplexVariation a):
    (r.momentum 0-(ratio 0:ℂ)*r.ψ 0)/(a.φ 0:ℂ)=(a.moment:ℂ):=by
  let L:=Complex.reCLM+Complex.imCLM
  have l:L 1=1:=by simp [L]
  have re:=(r.project Complex.reCLM (by simp)).boundary_moment
  have ri:=(r.project L l).boundary_moment
  change ((r.momentum 0).re-ratio 0*(r.ψ 0).re)/a.φ 0=a.moment at re
  change ((r.momentum 0).re+(r.momentum 0).im-ratio 0*((r.ψ 0).re+(r.ψ 0).im))/a.φ 0=a.moment at ri
  have nz: a.φ 0≠0:=(a.pos 0 (by norm_num)).ne'
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr nz)]
  rw [div_eq_iff nz] at re ri;apply Complex.ext
  · simpa only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,
      Complex.ofReal_im,zero_mul,mul_zero,sub_zero] using re
  · simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_mul,add_zero,zero_add]
    linear_combination (norm:=ring) ri-re

/-- Differentiate the complete ingoing eigenchannel equation in its
spectral parameter t, keeping the physical k² derivative zero at t=0.
This produces the inhomogeneity −uφ used by both Wronskians. -/
theorem differentiate_eigenchannel {Y P Z:ℂ→ℂ} {y p z:ℂ}
    (dy:HasDerivAt Y y 0) (dp:HasDerivAt P p 0) (dz:HasDerivAt Z z 0)
    (u:ℝ) (equation:∀ᶠt in 𝓝 (0:ℂ),
      (f u:ℂ)*Z t+((fp u-χ:ℝ):ℂ)*P t-
      ((-χ:ℂ)+(5/12:ℂ)*t^2-((χ:ℂ)+t)*(u:ℂ)+4*(alpha:ℂ)*(u:ℂ)^2)*Y t=0):
    (f u:ℂ)*z+((fp u-χ:ℝ):ℂ)*p-(potential u:ℂ)*y= -(u:ℂ)*Y 0:=by
  let V:=fun t:ℂ=>(-χ:ℂ)+(5/12:ℂ)*t^2-((χ:ℂ)+t)*(u:ℂ)+4*(alpha:ℂ)*(u:ℂ)^2
  have dV:HasDerivAt V (-(u:ℂ)) 0:=by
    apply (((((hasDerivAt_const (0:ℂ) (-χ:ℂ)).fun_add ((hasDerivAt_pow 2 (0:ℂ)).const_mul (5/12:ℂ))).fun_sub
      (((hasDerivAt_id' (0:ℂ)).const_add (χ:ℂ)).mul_const (u:ℂ))).add_const
      (4*(alpha:ℂ)*(u:ℂ)^2))).congr_deriv
    ring
  have at0:V 0=(potential u:ℂ):=by unfold V potential;push_cast;ring
  have e:=(((dz.const_mul (f u:ℂ)).fun_add (dp.const_mul ((fp u-χ:ℝ):ℂ))).fun_sub (dV.fun_mul dy))
  have c:HasDerivAt (fun t:ℂ=>(f u:ℂ)*Z t+((fp u-χ:ℝ):ℂ)*P t-V t*Y t) 0 0:=
    (hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq equation
  have h:=e.unique c;rw [at0] at h;linear_combination (norm:=ring) h

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.SeedMoment
