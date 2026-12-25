import AdS4CFT3.HydroElectricRNDyonicRNSeedProfile
/-!
# A horizon-regular Wronskian for the true first axial variation

The derivatives of a spectral eigenfield with respect to c obey the
inhomogeneous axial equation Lψ=−uφ (k² and s fixed to first order on
the two-sheet chart at the collision). Multiplication by the normalized
ingoing seed gives a regular Wronskian and fixes the induced UV slope
uniquely. No eigenfield normalization or horizon derivative is prescribed.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.SeedMoment

def fp (u:ℝ):ℝ:=(1-u)*gp u-g u
def potential (u:ℝ):ℝ:= -χ-χ*u+4*alpha*u^2
def aweight (u:ℝ):ℝ:=(1-u)^2*g u
def aweightPrime (u:ℝ):ℝ:=-2*(1-u)*g u+(1-u)^2*gp u
lemma weightD (u:ℝ):HasDerivAt aweight (aweightPrime u) u:=by
  apply ((((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u)).fun_pow 2).fun_mul (gD u)).congr_deriv
  unfold aweightPrime;ring

/-- Purely radial adjoint identities; both follow from the *actual*
RN coefficients at a=3/5, not an integrability condition on ψ. -/
theorem adjoint {u:ℝ} (ux:u∈Icc (0:ℝ) 1):
    aweightPrime u-aweight u*ratio u=(1-u)*(fp u-χ) ∧
    aweightPrime u*ratio u+aweight u*ratioPrime u=(1-u)*potential u:=by
  have nz:g u≠0:=(positive ux).1.ne'
  unfold aweightPrime aweight ratio ratioPrime fp potential
  constructor <;> field_simp [nz] <;> simp only [h,g,gp,hp,χ,alpha] <;> ring

def flux (ψ momentum:ℝ→ℝ) (u:ℝ):ℝ:=aweight u*(momentum u-ratio u*ψ u)

/-- momentum is only required continuous up to the future horizon. This rules
out a singular independent solution without silently imposing momentum(1)=0. -/
structure Variation (a:Data) where
  ψ : ℝ→ℝ
  momentum : ℝ→ℝ
  cψ : ContinuousOn ψ (Icc (0:ℝ) 1)
  cπ : ContinuousOn momentum (Icc (0:ℝ) 1)
  ode : ∀u∈Ioo (0:ℝ) 1, ∃z:ℝ, HasDerivAt ψ (momentum u) u ∧ HasDerivAt momentum z u ∧
    f u*z+(fp u-χ)*momentum u-potential u*ψ u= -u*a.φ u

theorem Variation.fluxD {a:Data} (s:Variation a) {u:ℝ} (hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (flux s.ψ s.momentum) (-u*(1-u)*a.φ u) u:=by
  obtain ⟨z,sp,pp,eq⟩:=s.ode u hu
  have ux:u∈Icc (0:ℝ) 1:=⟨hu.1.le,hu.2.le⟩
  apply ((weightD u).fun_mul (pp.fun_sub ((ratioD ux).fun_mul sp))).congr_deriv
  have w:aweight u=(1-u)*f u:=by unfold aweight f;ring
  obtain ⟨h1,h2⟩:=adjoint ux
  linear_combination (norm:=ring) (1-u)*eq+s.momentum u*h1-s.ψ u*h2+z*w

theorem Variation.boundary_moment {a:Data} (s:Variation a):
    (s.momentum 0-ratio 0*s.ψ 0)/a.φ 0=a.moment:=by
  have cf:ContinuousOn (flux s.ψ s.momentum) (Icc (0:ℝ) 1):=by
    have w:Continuous (fun u:ℝ=>aweight u):=by unfold aweight g;fun_prop
    have b:ContinuousOn ratio (Icc (0:ℝ) 1):=fun u ux=>(ratio_cont ux).continuousWithinAt
    exact w.continuousOn.mul (s.cπ.sub (b.mul s.cψ))
  have J:ContinuousOn (fun u:ℝ=> -u*(1-u)*a.φ u) (Icc (0:ℝ) 1):=
    ((continuousOn_id.neg.mul (continuousOn_const.sub continuousOn_id)).mul a.continuous)
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cf
    (fun u hu=>(s.fluxD hu)) (J.intervalIntegrable_of_Icc zero_le_one)
  have E0:flux s.ψ s.momentum 0=s.momentum 0-ratio 0*s.ψ 0:=by simp [flux,aweight,g]
  have E1:flux s.ψ s.momentum 1=0:=by simp [flux,aweight]
  rw [E0,E1,zero_sub] at eq
  have sign:(fun u:ℝ=> -u*(1-u)*a.φ u)=fun u=> -(u*(1-u)*a.φ u):=by funext u;ring
  rw [sign,intervalIntegral.integral_neg] at eq
  have p:=neg_injective eq
  unfold Data.moment
  rw [intervalIntegral.integral_div];rw [p]

/-- The derivative of the UV ratio momentum/φ with respect to c is the positive
moment. The sign is independent of any central normalization variation. -/
theorem Variation.lab_slope {a:Data} (s:Variation a):
    (ratio 0-χ*(s.momentum 0*a.φ 0-(ratio 0*a.φ 0)*s.ψ 0)/a.φ 0^2-χ/2)=a.electricSlope:=by
  have nz: a.φ 0≠0:=(a.pos 0 (by norm_num)).ne'
  have r:ratio 0=7/5:=by norm_num [ratio,h,g]
  have n:=s.boundary_moment
  unfold Data.electricSlope;rw [←n,r];field_simp [nz] <;> ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.SeedMoment
