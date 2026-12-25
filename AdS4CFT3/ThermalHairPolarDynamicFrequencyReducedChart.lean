import AdS4CFT3.ThermalHairPolarDynamicFrequencyShift
import AdS4CFT3.ThermalHairPolarDynamicConstraintTangent
import AdS4CFT3.ThermalHairPolarDynamicCanonicalInverse

/-!
# Frequency-reduced true geometric chart

The symmetric spectral shift has a simple geometric meaning. It leaves
the area coefficient C unchanged, while subtracting
2 p r³ z² X/L from the original radial scalar momentum P. The metric
lapse H changes by 4r z² X/(s L). These relations make the exact
physical equations polynomial in z² and expose the underlying
two-coordinate spectral pencil. z=0 in a purely algebraic frame
coefficient never invokes the singular original stationary chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

def normalFreqShift (r d s Z p lam:ℂ):ℂ:=2*p*r^3/ell r d s Z lam

def liftQuadFrequency (r d s Z p lam z:ℂ) (u:Quad):Quad:=
  ⟨u.grav,u.scalar,u.area,u.normal+z^2*normalFreqShift r d s Z p lam*u.grav⟩

def freqAdjustedPhase (r d s Z p γ lam z:ℂ) (u:PhaseCell):PhaseCell:=
  phasePack (u 0) (u 1)
    (u 2+z^2*(freqDiagonal r d s Z p γ lam*u 0-freqCross r d s Z p γ lam*u 1))
    (u 3-z^2*freqCross r d s Z p γ lam*u 0)

@[simp] theorem phasePack_zero (a b c d:ℂ):phasePack a b c d 0=a:=rfl
@[simp] theorem phasePack_one (a b c d:ℂ):phasePack a b c d 1=b:=rfl
@[simp] theorem phasePack_two (a b c d:ℂ):phasePack a b c d 2=c:=rfl
@[simp] theorem phasePack_three (a b c d:ℂ):phasePack a b c d 3=d:=rfl

theorem reduced_chart_momentum_exact {r d s Z p b γ lam z:ℂ}
    (Tn:total r d s Z p γ lam≠0) (en:ell r d s Z lam≠0) (u:Quad):
    freqAdjustedPhase r d s Z p γ lam z
      (encode r d s Z p b γ lam z (liftQuadFrequency r d s Z p lam z u))=
      encode r d s Z p b γ lam 0 u:=by
  have h:gravMomentum r d s Z p b γ lam z (liftQuadFrequency r d s Z p lam z u)+
      z^2*(freqDiagonal r d s Z p γ lam*u.grav-freqCross r d s Z p γ lam*u.scalar)=
      gravMomentum r d s Z p b γ lam 0 u:=by
    dsimp [gravMomentum,liftQuadFrequency,normalFreqShift,freqDiagonal,freqCross,formB,formC]
    field_simp [Tn,en] <;> ring
  have j:scalarMomentum r d s Z p b γ lam (liftQuadFrequency r d s Z p lam z u)-
      z^2*freqCross r d s Z p γ lam*u.grav=scalarMomentum r d s Z p b γ lam u:=by
    dsimp [scalarMomentum,liftQuadFrequency,normalFreqShift,freqCross,formK]
    field_simp [Tn,en] <;> ring
  unfold freqAdjustedPhase encode
  simp only [phasePack_zero,phasePack_one,phasePack_two,phasePack_three]
  have x:(liftQuadFrequency r d s Z p lam z u).grav=u.grav:=rfl
  have y:(liftQuadFrequency r d s Z p lam z u).scalar=u.scalar:=rfl
  rw [x,y,h,j]

theorem reduced_lapse_exact {r d s Z p b γ lam z:ℂ}
    (sn:s≠0) (Tn:total r d s Z p γ lam≠0) (en:ell r d s Z lam≠0) (u:Quad):
    lapseRead r d s Z p b γ lam z (liftQuadFrequency r d s Z p lam z u)=
      lapseRead r d s Z p b γ lam 0 u+z^2*4*r/(s*ell r d s Z lam)*u.grav:=by
  dsimp [lapseRead,liftQuadFrequency,normalFreqShift,hx,hp]
  field_simp [sn,Tn,en]
  dsimp [total];ring

def reducedPhysical (r d s Z p b γ lam z:ℂ) (u:Quad):Cell:=
  restore r d s Z p b γ lam z (liftQuadFrequency r d s Z p lam z u)

theorem reduced_read_inverse {r d s Z p b γ lam z:ℂ} (sn:s≠0) (zn:z≠0) (u:Quad):
    read r s p z (reducedPhysical r d s Z p b γ lam z u)=liftQuadFrequency r d s Z p lam z u:=
  read_restore sn zn r d Z p b γ lam _

theorem reduced_grav_velocity_independent {r d s Z p b M γ lam z:ℂ}
    (rn:r≠0) (sn:s≠0) (zn:z≠0) (u:Quad):
    gravVelocity r d s Z p b M γ lam z (reducedPhysical r d s Z p b γ lam z u)=
      ell r d s Z lam*u.area/(2*s)-
      (lam*d+2*γ*r^2*p^2*s)*u.grav/(2*r*s)-γ*r*p*u.scalar:=by
  rw [grav_velocity_exact rn sn zn,reduced_read_inverse sn zn]
  rfl

theorem reduced_area_velocity_difference {r d s Z p b M γ lam z t:ℂ}
    (rn:r≠0) (sn:s≠0) (zn:z≠0) (tt:t≠0)
    (Tn:total r d s Z p γ lam≠0) (en:ell r d s Z lam≠0) (u:Quad):
    velocity r d s Z p b M γ lam z (reducedPhysical r d s Z p b γ lam z u) 2-
      velocity r d s Z p b M γ lam t (reducedPhysical r d s Z p b γ lam t u) 2=
      (z^2-t^2)*2/(s*ell r d s Z lam)*u.grav:=by
  change offSlope r d s Z p γ lam z (reducedPhysical r d s Z p b γ lam z u)-
    offSlope r d s Z p γ lam t (reducedPhysical r d s Z p b γ lam t u)=_
  dsimp [offSlope,reducedPhysical,restore,pack,liftQuadFrequency]
  have hz:=reduced_lapse_exact (b:=b) (z:=z) sn Tn en u
  have ht:=reduced_lapse_exact (b:=b) (z:=t) sn Tn en u
  dsimp only [liftQuadFrequency] at hz ht
  rw [hz,ht]
  field_simp [rn,sn,zn,tt,en] <;> ring

theorem reduced_scalar_velocity_independent {r d s Z p b M γ lam z t:ℂ}
    (rn:r≠0) (sn:s≠0) (zn:z≠0) (tt:t≠0)
    (Tn:total r d s Z p γ lam≠0) (en:ell r d s Z lam≠0) (u:Quad):
    scalarVelocity r d s Z p b M γ lam z (reducedPhysical r d s Z p b γ lam z u)=
      scalarVelocity r d s Z p b M γ lam t (reducedPhysical r d s Z p b γ lam t u):=by
  have A:=reduced_area_velocity_difference (M:=M) (b:=b) rn sn zn tt Tn en u
  unfold scalarVelocity
  have pz:(velocity r d s Z p b M γ lam z (reducedPhysical r d s Z p b γ lam z u)) 3=
      (u.normal+z^2*normalFreqShift r d s Z p lam*u.grav)/(r^2*s):=rfl
  have pt:(velocity r d s Z p b M γ lam t (reducedPhysical r d s Z p b γ lam t u)) 3=
      (u.normal+t^2*normalFreqShift r d s Z p lam*u.grav)/(r^2*s):=rfl
  have cz:reducedPhysical r d s Z p b γ lam z u 2=u.area:=rfl
  have ct:reducedPhysical r d s Z p b γ lam t u 2=u.area:=rfl
  rw [pz,pt,cz,ct]
  unfold normalFreqShift
  linear_combination (norm:=field_simp [rn,sn,en] <;> ring) -r*p*A

def ellJet (r d s Z p γ lam:ℂ):ℂ:=
  Z+r*redshiftJet r d s p γ-2*speedJet r s Z p γ+lam*lapseJet r d p γ

def normalShiftJet (r d s Z p b γ lam:ℂ):ℂ:=
  (2*scalarGradientJet r d s Z p b γ*r^3+6*p*r^2)/ell r d s Z lam-
    2*p*r^3*ellJet r d s Z p γ lam/(ell r d s Z lam)^2

theorem ellJet_simplification {r d s Z p γ lam:ℂ} (rn:r≠0):
    ellJet r d s Z p γ lam=-(ell r d s Z lam-d*(lam+2))/r+lam*lapseJet r d p γ:=by
  dsimp [ellJet,ell,redshiftJet,speedJet,lapseJet]
  field_simp [rn] <;> ring

def reducedNormalVelocity (r d s Z p b M γ lam z:ℂ) (u:Quad):ℂ:=
  velocity r d s Z p b M γ lam z (reducedPhysical r d s Z p b γ lam z u) 4-
    z^2*(normalShiftJet r d s Z p b γ lam*u.grav+
      normalFreqShift r d s Z p lam*gravVelocity r d s Z p b M γ lam z
        (reducedPhysical r d s Z p b γ lam z u))

def freqNormalX (r d s Z p b γ lam:ℂ):ℂ:=
  -4*r^3*(p*Z-d*b)/(s*ell r d s Z lam)-
    normalShiftJet r d s Z p b γ lam+
    normalFreqShift r d s Z p lam*(lam*d+2*γ*r^2*p^2*s)/(2*r*s)

def freqNormalW (r d s Z p γ lam:ℂ):ℂ:=r^2*total r d s Z p γ lam/(s*ell r d s Z lam)

theorem reduced_normal_velocity_difference {r d s Z p b M γ lam z t:ℂ}
    (rn:r≠0) (sn:s≠0) (zn:z≠0) (tt:t≠0)
    (Tn:total r d s Z p γ lam≠0) (en:ell r d s Z lam≠0) (u:Quad):
    reducedNormalVelocity r d s Z p b M γ lam z u-reducedNormalVelocity r d s Z p b M γ lam t u=
      (z^2-t^2)*(freqNormalX r d s Z p b γ lam*u.grav+
        freqNormalW r d s Z p γ lam*u.scalar):=by
  unfold reducedNormalVelocity
  rw [reduced_grav_velocity_independent rn sn zn,reduced_grav_velocity_independent rn sn tt]
  dsimp [velocity,pack,reducedPhysical,restore,liftQuadFrequency]
  have hz:=reduced_lapse_exact (b:=b) (z:=z) sn Tn en u
  have ht:=reduced_lapse_exact (b:=b) (z:=t) sn Tn en u
  dsimp only [liftQuadFrequency] at hz ht
  rw [hz,ht]
  dsimp [freqNormalX,freqNormalW,normalFreqShift]
  field_simp [rn,sn,en]
  dsimp [total];ring

#print axioms reduced_chart_momentum_exact
#print axioms reduced_scalar_velocity_independent
#print axioms reduced_normal_velocity_difference
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
