import AdS4CFT3.ThermalHairPolarDynamicSpectralPencil

/-!
# Explicit frequency-independent gravitational column

The z² spectral coefficient is already K⁻¹/s². For the remaining
finite-hair potential, the pure geometric configuration column
has C=P̃=W=0, so all background frame-derivative terms disappear.
This yields a closed rational V11 and V21, and the exact D11,D21
drift. In particular A−rp B(0)=d²λ(λ+2)/T, a substantial cancellation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

def gravAreaBase (r d s Z p γ lam:ℂ):ℂ:=
  lam*d*(2*s-lam*d-2*γ*r^2*p^2*s)/(2*r^2*s*total r d s Z p γ lam)

def gravNormalBase (r d s Z p b γ lam:ℂ):ℂ:=
  -r^2*(p*Z-d*b)*Z*d*lam/(s*total r d s Z p γ lam)

def gravPotentialBase (r d s Z p b γ lam:ℂ):ℂ:=
  d^2*lam*(lam+2)/total r d s Z p γ lam*gravAreaBase r d s Z p γ lam+
    formC r d s Z p γ lam*gravNormalBase r d s Z p b γ lam

def mixedPotentialBase (r d s Z p b γ lam:ℂ):ℂ:=
  formK r d s Z p γ lam*gravNormalBase r d s Z p b γ lam-
    formD r d s Z p b γ lam*gravAreaBase r d s Z p γ lam

theorem grav_form_cancellation (r d s Z p b γ lam:ℂ):
    formA r d s Z p b γ lam-r*p*formB r d s Z p b γ lam 0=
      d^2*lam*(lam+2)/total r d s Z p γ lam:=by
  dsimp [formA,formB]
  ring

theorem grav_column_area_exact {r d s Z p b M γ lam z:ℂ}
    (rn:r≠0) (sn:s≠0) (zn:z≠0) (Tn:total r d s Z p γ lam≠0)
    (en:ell r d s Z lam≠0) (X:ℂ):
    velocity r d s Z p b M γ lam z
      (reducedPhysical r d s Z p b γ lam z ⟨X,0,0,0⟩) 2=
      (gravAreaBase r d s Z p γ lam+z^2*2/(s*ell r d s Z lam))*X:=by
  let u:Quad:=⟨X,0,0,0⟩
  change offSlope r d s Z p γ lam z (reducedPhysical r d s Z p b γ lam z u)=_
  have h:reducedPhysical r d s Z p b γ lam z u 0=lapseRead r d s Z p b γ lam z
    (liftQuadFrequency r d s Z p lam z u):=rfl
  have j:reducedPhysical r d s Z p b γ lam z u 1=2*z*(r*u.area-u.grav)/s:=rfl
  have a:reducedPhysical r d s Z p b γ lam z u 2=u.area:=rfl
  have v:reducedPhysical r d s Z p b γ lam z u 3=u.scalar+r*p*u.area:=rfl
  rw [offSlope,h,j,a,v,reduced_lapse_exact sn Tn en]
  dsimp [u,lapseRead,hx,hc,hv,hp,gravAreaBase]
  field_simp [rn,sn,zn,Tn,en]
  dsimp [total,ell];ring

theorem grav_column_scalar_exact {r d s Z p b M γ lam z:ℂ}
    (rn:r≠0) (sn:s≠0) (zn:z≠0) (Tn:total r d s Z p γ lam≠0)
    (en:ell r d s Z lam≠0) (X:ℂ):
    scalarVelocity r d s Z p b M γ lam z (reducedPhysical r d s Z p b γ lam z ⟨X,0,0,0⟩)=
      -r*p*gravAreaBase r d s Z p γ lam*X:=by
  have E:=grav_column_area_exact (b:=b) (M:=M) rn sn zn Tn en X
  unfold scalarVelocity
  rw [E]
  have c:reducedPhysical r d s Z p b γ lam z ⟨X,0,0,0⟩ 2=0:=rfl
  have n:velocity r d s Z p b M γ lam z (reducedPhysical r d s Z p b γ lam z ⟨X,0,0,0⟩) 3=
      z^2*normalFreqShift r d s Z p lam*X/(r^2*s):=by
    dsimp [reducedPhysical,restore,liftQuadFrequency,velocity,pack];ring
  rw [c,n,mul_zero,sub_zero]
  unfold normalFreqShift
  field_simp [rn,sn,en] <;> ring

theorem grav_column_normal_exact {r d s Z p b M γ lam z:ℂ}
    (rn:r≠0) (sn:s≠0) (zn:z≠0) (Tn:total r d s Z p γ lam≠0)
    (en:ell r d s Z lam≠0) (X:ℂ):
    reducedNormalVelocity r d s Z p b M γ lam z ⟨X,0,0,0⟩=
      (gravNormalBase r d s Z p b γ lam+z^2*freqNormalX r d s Z p b γ lam)*X:=by
  unfold reducedNormalVelocity
  rw [reduced_grav_velocity_independent rn sn zn]
  let u:Quad:=⟨X,0,0,0⟩
  have h:reducedPhysical r d s Z p b γ lam z u 0=lapseRead r d s Z p b γ lam z
    (liftQuadFrequency r d s Z p lam z u):=rfl
  have v:reducedPhysical r d s Z p b γ lam z u 3=u.scalar+r*p*u.area:=rfl
  change velocity r d s Z p b M γ lam z (reducedPhysical r d s Z p b γ lam z u) 4-z^2*(_)=_
  dsimp only [velocity,pack]
  rw [h,v,reduced_lapse_exact sn Tn en]
  dsimp only [u,lapseRead]
  simp only [mul_zero,zero_mul,add_zero,zero_add,sub_zero,hx,zero_pow (by norm_num:2≠0)]
  dsimp [gravNormalBase,freqNormalX]
  field_simp [rn,sn,Tn,en] <;> ring

theorem explicit_grav_potential_column {d s Z p b mass:ℝ→ℂ} {γ lam z:ℂ} {r:ℝ}
    (rn:r≠0) (sn:s r≠0) (zn:z≠0)
    (Tn:total r (d r) (s r) (Z r) (p r) γ lam≠0) (en:ell r (d r) (s r) (Z r) lam≠0) (X:ℂ):
    let A:=reducedRHS d s Z p b mass γ lam z r ⟨X,0,0,0⟩
    A 2=(gravPotentialBase r (d r) (s r) (Z r) (p r) (b r) γ lam+
      z^2*weight11 r (d r) (s r) (Z r) (p r) γ lam)*X ∧
    A 3=(mixedPotentialBase r (d r) (s r) (Z r) (p r) (b r) γ lam+
      z^2*weight12 r (d r) (s r) (Z r) (p r) γ lam)*X:=by
  have r0:=Complex.ofReal_ne_zero.mpr rn
  have C:=grav_column_area_exact (b:=b r) (M:=mass r) r0 sn zn Tn en X
  have W:=grav_column_scalar_exact (b:=b r) (M:=mass r) r0 sn zn Tn en X
  have N:=grav_column_normal_exact (b:=b r) (M:=mass r) r0 sn zn Tn en X
  obtain ⟨a,c,e,k⟩:=spectral_weight_entries (b:=b r) r0 sn Tn en
  have j:=grav_form_cancellation r (d r) (s r) (Z r) (p r) (b r) γ lam
  dsimp only
  constructor
  · simp only [reducedRHS,phasePack_two, coeffA,coeffB,coeffC,mul_zero,zero_add,add_zero]
    rw [C,W,N]
    dsimp [gravPotentialBase]
    linear_combination (z^2*X)*a+(gravAreaBase r (d r) (s r) (Z r) (p r) γ lam*X)*j
  · simp only [reducedRHS,phasePack_three,coeffD,coeffK,mul_zero,zero_add,add_zero]
    rw [C,N]
    dsimp [mixedPotentialBase]
    linear_combination (z^2*X)*e

#print axioms grav_form_cancellation
#print axioms explicit_grav_potential_column
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
