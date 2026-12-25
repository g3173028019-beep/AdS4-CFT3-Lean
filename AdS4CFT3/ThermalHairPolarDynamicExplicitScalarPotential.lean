import AdS4CFT3.ThermalHairPolarDynamicExplicitCoordinateDrift

/-!
# Exact scalar-configuration column of the frequency-independent potential

The remaining lower-right potential entry is now expressed entirely
through the real background and its five Darboux frame derivatives.
The scalar configuration column of the zero-frequency inverse has
C=−Kform B(0)/Δ, P̃=−Dform B(0)/Δ. Its normal velocity contains
the exact z² spectral coefficient plus an explicit z-independent
physical KG/lapse force. This completes the rational/frame-derivative
formula needed for the coupled S-deformed comparison.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

def scalarColumnQuad (r d s Z p b γ lam:ℂ):Quad:=
  decode r d s Z p b γ lam 0 (phasePack 0 1 0 0)

def scalarAreaBase (r d s Z p b γ lam:ℂ) (u:Quad):ℂ:=
  lapseRead r d s Z p b γ lam 0 u/(2*r)+
    (lam*d/(2*r*s)+Z/(2*s)-1/r-γ*r*p^2)*u.area-γ*p*u.scalar

def scalarNormalBase (r d s Z p b M γ lam:ℂ) (u:Quad):ℂ:=
  (d*(lam+r^2*M)+4*γ*r^2*s*p^2)*(u.scalar+r*p*u.area)-
    r^2*(p*Z-d*b)*lapseRead r d s Z p b γ lam 0 u

theorem scalar_column_area_exact {r d s Z p b M γ lam z:ℂ}
    (rn:r≠0) (sn:s≠0) (zn:z≠0) (Tn:total r d s Z p γ lam≠0)
    (en:ell r d s Z lam≠0) (u:Quad) (x:u.grav=0):
    velocity r d s Z p b M γ lam z (reducedPhysical r d s Z p b γ lam z u) 2=
      scalarAreaBase r d s Z p b γ lam u:=by
  change offSlope r d s Z p γ lam z (reducedPhysical r d s Z p b γ lam z u)=_
  have h:reducedPhysical r d s Z p b γ lam z u 0=lapseRead r d s Z p b γ lam z
    (liftQuadFrequency r d s Z p lam z u):=rfl
  have j:reducedPhysical r d s Z p b γ lam z u 1=2*z*(r*u.area-u.grav)/s:=rfl
  have a:reducedPhysical r d s Z p b γ lam z u 2=u.area:=rfl
  have v:reducedPhysical r d s Z p b γ lam z u 3=u.scalar+r*p*u.area:=rfl
  rw [offSlope,h,j,a,v,reduced_lapse_exact sn Tn en,x,mul_zero,add_zero,sub_zero]
  dsimp [scalarAreaBase]
  field_simp [rn,sn,zn] <;> ring

theorem scalar_column_normal_exact {r d s Z p b M γ lam z:ℂ}
    (rn:r≠0) (sn:s≠0) (zn:z≠0) (Tn:total r d s Z p γ lam≠0)
    (en:ell r d s Z lam≠0) (u:Quad) (x:u.grav=0):
    reducedNormalVelocity r d s Z p b M γ lam z u=
      scalarNormalBase r d s Z p b M γ lam u+z^2*freqNormalW r d s Z p γ lam*u.scalar:=by
  unfold reducedNormalVelocity
  rw [reduced_grav_velocity_independent rn sn zn]
  have h:reducedPhysical r d s Z p b γ lam z u 0=lapseRead r d s Z p b γ lam z
    (liftQuadFrequency r d s Z p lam z u):=rfl
  have v:reducedPhysical r d s Z p b γ lam z u 3=u.scalar+r*p*u.area:=rfl
  dsimp only [velocity,pack]
  rw [h,v,reduced_lapse_exact sn Tn en,x]
  dsimp [scalarNormalBase,normalFreqShift,freqNormalW]
  field_simp [rn,sn,en]
  dsimp [total];ring

def scalarPotentialBase (d s Z p b M:ℝ→ℂ) (γ lam:ℂ) (r:ℝ):ℂ:=
  let u:=scalarColumnQuad r (d r) (s r) (Z r) (p r) (b r) γ lam
  deriv (coeffK d s Z p γ lam) r*u.normal+
    coeffK d s Z p γ lam r*scalarNormalBase r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam u-
    (deriv (coeffD d s Z p b γ lam) r*u.area+
      coeffD d s Z p b γ lam r*scalarAreaBase r (d r) (s r) (Z r) (p r) (b r) γ lam u)

theorem exact_scalar_reference_potential {d s Z p b M:ℝ→ℂ} {γ lam z:ℂ} {r:ℝ}
    (rn:r≠0) (sn:s r≠0) (zn:z≠0)
    (Tn:total r (d r) (s r) (Z r) (p r) γ lam≠0) (en:ell r (d r) (s r) (Z r) lam≠0):
    reducedRHS d s Z p b M γ lam z r (scalarColumnQuad r (d r) (s r) (Z r) (p r) (b r) γ lam) 3=
      scalarPotentialBase d s Z p b M γ lam r+z^2*weight22 r (s r) γ:=by
  let u:=scalarColumnQuad r (d r) (s r) (Z r) (p r) (b r) γ lam
  have x:u.grav=0:=rfl
  have y:u.scalar=1:=rfl
  have A:=scalar_column_area_exact (b:=b r) (M:=M r) (Complex.ofReal_ne_zero.mpr rn) sn zn Tn en u x
  have N:=scalar_column_normal_exact (b:=b r) (M:=M r) (Complex.ofReal_ne_zero.mpr rn) sn zn Tn en u x
  have H:coeffK d s Z p γ lam r*freqNormalW r (d r) (s r) (Z r) (p r) γ lam=weight22 r (s r) γ:=by
    dsimp [coeffK,formK,freqNormalW,weight22];field_simp [sn,Tn,en] <;> ring
  change reducedRHS d s Z p b M γ lam z r u 3=_
  simp only [reducedRHS,phasePack_three]
  rw [A,N,y]
  change _=deriv (coeffK d s Z p γ lam) r*u.normal+
    coeffK d s Z p γ lam r*scalarNormalBase r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam u-
    (deriv (coeffD d s Z p b γ lam) r*u.area+
      coeffD d s Z p b γ lam r*scalarAreaBase r (d r) (s r) (Z r) (p r) (b r) γ lam u)+z^2*weight22 r (s r) γ
  linear_combination z^2*H

#print axioms exact_scalar_reference_potential
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
