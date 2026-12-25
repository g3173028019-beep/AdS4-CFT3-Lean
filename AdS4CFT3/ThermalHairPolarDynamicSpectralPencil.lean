import AdS4CFT3.ThermalHairPolarDynamicSpectralWeight
import AdS4CFT3.ThermalHairPolarDynamicMomentumJets

/-!
# Actual two-field master spectral pencil, at nonzero frequency

Use the frequency-adjusted normal P̃ and the Darboux momenta of its
algebraic zero-frequency frame (no singular z=0 physical lift).
The entire radial matrix dependence is affine in z², with zero
configuration part and strictly positive symmetric lower-left weight.
The physical on-shell curve connector follows by differentiating this
same frequency-adjusted frame.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

def reducedRHS (d s Z p b mass:ℝ→ℂ) (γ lam z:ℂ) (r:ℝ) (u:Quad):PhaseCell:=
  let w:=reducedPhysical r (d r) (s r) (Z r) (p r) (b r) γ lam z u
  let x:=gravVelocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z w
  let y:=scalarVelocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z w
  let c:=velocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z w 2
  let n:=reducedNormalVelocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z u
  phasePack x y
    (deriv (coeffA d s Z p b γ lam) r*u.area+coeffA d s Z p b γ lam r*c+
     deriv (coeffB d s Z p b γ lam 0) r*u.scalar+coeffB d s Z p b γ lam 0 r*y+
     deriv (coeffC d s Z p γ lam) r*u.normal+coeffC d s Z p γ lam r*n)
    (deriv (coeffK d s Z p γ lam) r*u.normal+coeffK d s Z p γ lam r*n-
      (deriv (coeffD d s Z p b γ lam) r*u.area+coeffD d s Z p b γ lam r*c))

theorem reduced_rhs_spectral_difference {d s Z p b mass:ℝ→ℂ} {γ lam z t:ℂ} {r:ℝ}
    (rn:r≠0) (sn:s r≠0) (zn:z≠0) (tt:t≠0)
    (Tn:total r (d r) (s r) (Z r) (p r) γ lam≠0) (en:ell r (d r) (s r) (Z r) lam≠0) (u:Quad):
    let A:=reducedRHS d s Z p b mass γ lam z r u
    let B:=reducedRHS d s Z p b mass γ lam t r u
    A 0=B 0 ∧ A 1=B 1 ∧
    A 2-B 2=(z^2-t^2)*(weight11 r (d r) (s r) (Z r) (p r) γ lam*u.grav+
      weight12 r (d r) (s r) (Z r) (p r) γ lam*u.scalar) ∧
    A 3-B 3=(z^2-t^2)*(weight12 r (d r) (s r) (Z r) (p r) γ lam*u.grav+
      weight22 r (s r) γ*u.scalar):=by
  have r0:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rn
  have x:=reduced_grav_velocity_independent (d:=d r) (Z:=Z r) (p:=p r) (b:=b r) (M:=mass r)
    (γ:=γ) (lam:=lam) r0 sn zn u
  have xt:=reduced_grav_velocity_independent (d:=d r) (Z:=Z r) (p:=p r) (b:=b r) (M:=mass r)
    (γ:=γ) (lam:=lam) r0 sn tt u
  have X:=x.trans xt.symm
  have Y:=reduced_scalar_velocity_independent (d:=d r) (Z:=Z r) (p:=p r) (b:=b r) (M:=mass r)
    (γ:=γ) (lam:=lam) r0 sn zn tt Tn en u
  have C:=reduced_area_velocity_difference (d:=d r) (Z:=Z r) (p:=p r) (b:=b r) (M:=mass r)
    (γ:=γ) (lam:=lam) r0 sn zn tt Tn en u
  have N:=reduced_normal_velocity_difference (M:=mass r) (b:=b r) r0 sn zn tt Tn en u
  obtain ⟨a,c,e,k⟩:=spectral_weight_entries (b:=b r) r0 sn Tn en
  dsimp only
  refine ⟨X,Y,?_,?_⟩
  · simp only [reducedRHS,phasePack_two]
    -- Preserve the reduced velocity terms as atoms in the frequency comparison.
    dsimp only [coeffA,coeffB,coeffC]
    linear_combination (formA r (d r) (s r) (Z r) (p r) (b r) γ lam)*C+
      formB r (d r) (s r) (Z r) (p r) (b r) γ lam 0*Y+
      formC r (d r) (s r) (Z r) (p r) γ lam*N+
      (z^2-t^2)*(u.grav*a+u.scalar*c)
  · simp only [reducedRHS,phasePack_three,coeffK,coeffD]
    linear_combination formK r (d r) (s r) (Z r) (p r) γ lam*N-
      formD r (d r) (s r) (Z r) (p r) (b r) γ lam*C+
      (z^2-t^2)*(u.grav*e+u.scalar*k)

#print axioms reduced_rhs_spectral_difference
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
