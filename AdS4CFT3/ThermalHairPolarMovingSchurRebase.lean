import AdS4CFT3.ThermalHairPolarMovingCanonicalSlab

/-! # Exact translation of the original algebraic Schur rows

The moving-distance canonical chart preserves every
physical algebraic operation on the original continuous
path space. In particular the inverse of the original
Schur determinant is not replaced by an unrelated
pointwise reciprocal: its ring-unit equation is
transported exactly. The true physical force columns
therefore commute with the translation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {R a:ℝ}

theorem movingSlab_pullback_smul (z:ℂ) (f:SlabPath R (R+a)):
    movingSlabPullback R a (z • f)=z • movingSlabPullback R a f:=by ext t;rfl

def movingSlabPullbackRingHom (R a:ℝ):SlabPath R (R+a)→+*SlabPath 0 a where
  toFun:=movingSlabPullback R a
  map_zero':=by ext t;rfl
  map_one':=by ext t;rfl
  map_mul':=movingSlab_pullback_mul
  map_add':=movingSlab_pullback_add

def movingSlabPushforwardRingHom (R a:ℝ):SlabPath 0 a→+*SlabPath R (R+a) where
  toFun:=movingSlabPushforward R a
  map_zero':=by ext t;rfl
  map_one':=by ext t;rfl
  map_mul':=by intro p q;ext t;rfl
  map_add':=by intro p q;ext t;rfl

theorem movingSlab_pullback_isUnit_iff (f:SlabPath R (R+a)):
    IsUnit (movingSlabPullback R a f)↔IsUnit f:=by
  constructor
  · intro h
    have k:=h.map (movingSlabPushforwardRingHom R a)
    change IsUnit (movingSlabPushforward R a (movingSlabPullback R a f)) at k
    rwa [movingSlabPushforward_pullback] at k
  · intro h
    exact h.map (movingSlabPullbackRingHom R a)

theorem movingSlab_pullback_inverse (f:SlabPath R (R+a)) (F:IsUnit f):
    movingSlabPullback R a (Ring.inverse f)=Ring.inverse (movingSlabPullback R a f):=by
  let P:=movingSlabPullbackRingHom R a
  have J:IsUnit (P f):=F.map P
  change P (Ring.inverse f)=Ring.inverse (P f)
  have H:P f*P (Ring.inverse f)=1:=by rw [←map_mul,Ring.mul_inverse_cancel _ F,map_one]
  calc P (Ring.inverse f)=Ring.inverse (P f)*(P f*P (Ring.inverse f)):=by
          rw [←mul_assoc,Ring.inverse_mul_cancel _ J,one_mul]
       _=Ring.inverse (P f):=by rw [H,mul_one]

theorem movingSlab_pullback_schur (H:SlabChart R (R+a)) (γ lam z:ℂ):
    movingSlabPullback R a (schur H.toChart γ lam z)=schur (rebaseMatterChart R a H).toChart γ lam z:=by
  unfold schur hGap gCoef half
  simp only [rebaseMatterChart,movingSlab_pullback_add,movingSlab_pullback_sub,movingSlab_pullback_mul,
    movingSlab_pullback_pow,movingSlab_pullback_smul,movingSlab_pullback_lift]
  rfl

theorem movingSlab_schur_unit_iff (H:SlabChart R (R+a)) (γ lam z:ℂ):
    IsUnit (schur (rebaseMatterChart R a H).toChart γ lam z)↔IsUnit (schur H.toChart γ lam z):=by
  rw [←movingSlab_pullback_schur,movingSlab_pullback_isUnit_iff]

theorem movingSlab_pullback_metricForce (H:SlabChart R (R+a)) (γ lam z:ℂ) (C v Y:SlabPath R (R+a)):
    movingSlabPullback R a (metricForce H.toChart γ lam z C v Y)=
      metricForce (rebaseMatterChart R a H).toChart γ lam z (movingSlabPullback R a C)
        (movingSlabPullback R a v) (movingSlabPullback R a Y):=by
  unfold metricForce half
  simp only [rebaseMatterChart,movingSlab_pullback_add,movingSlab_pullback_sub,movingSlab_pullback_mul,
    movingSlab_pullback_pow,movingSlab_pullback_smul,movingSlab_pullback_lift]
  rfl

theorem movingSlab_pullback_areaForce (H:SlabChart R (R+a)) (γ lam z:ℂ) (C v Y u:SlabPath R (R+a)):
    movingSlabPullback R a (areaForce H.toChart γ lam z C v Y u)=
      areaForce (rebaseMatterChart R a H).toChart γ lam z (movingSlabPullback R a C)
        (movingSlabPullback R a v) (movingSlabPullback R a Y) (movingSlabPullback R a u):=by
  unfold areaForce half
  simp only [rebaseMatterChart,movingSlab_pullback_add,movingSlab_pullback_sub,movingSlab_pullback_mul,
    movingSlab_pullback_pow,movingSlab_pullback_smul,movingSlab_pullback_lift]
  rfl

theorem movingSlab_pullback_metricSlot (H:SlabChart R (R+a)) (γ lam z:ℂ) (n:IsUnit (schur H.toChart γ lam z))
    (C v Y u:SlabPath R (R+a)):
    movingSlabPullback R a (metricSlot H.toChart γ lam z C v Y u)=
      metricSlot (rebaseMatterChart R a H).toChart γ lam z (movingSlabPullback R a C)
        (movingSlabPullback R a v) (movingSlabPullback R a Y) (movingSlabPullback R a u):=by
  unfold metricSlot
  simp only [rebaseMatterChart,movingSlab_pullback_add,movingSlab_pullback_sub,movingSlab_pullback_mul,
    movingSlab_pullback_lift,movingSlab_pullback_inverse _ n,movingSlab_pullback_schur,
    movingSlab_pullback_metricForce,movingSlab_pullback_areaForce]
  rfl

theorem movingSlab_pullback_areaSlot (H:SlabChart R (R+a)) (γ lam z:ℂ) (n:IsUnit (schur H.toChart γ lam z))
    (C v Y u:SlabPath R (R+a)):
    movingSlabPullback R a (areaSlot H.toChart γ lam z C v Y u)=
      areaSlot (rebaseMatterChart R a H).toChart γ lam z (movingSlabPullback R a C)
        (movingSlabPullback R a v) (movingSlabPullback R a Y) (movingSlabPullback R a u):=by
  unfold areaSlot gCoef hGap half
  simp only [rebaseMatterChart,movingSlab_pullback_add,movingSlab_pullback_sub,movingSlab_pullback_mul,
    movingSlab_pullback_pow,movingSlab_pullback_smul,movingSlab_pullback_lift,movingSlab_pullback_inverse _ n,
    movingSlab_pullback_schur,movingSlab_pullback_metricForce,movingSlab_pullback_areaForce]

theorem movingSlab_pullback_effectiveMass (H:SlabChart R (R+a)) (γ lam z:ℂ):
    movingSlabPullback R a (effectiveMass H γ lam z)=effectiveMass (rebaseMatterChart R a H) γ lam z:=by
  unfold effectiveMass
  simp only [rebaseMatterChart,movingSlab_pullback_add,movingSlab_pullback_sub,movingSlab_pullback_mul,
    movingSlab_pullback_pow,movingSlab_pullback_lift]
  rfl

theorem movingSlab_pullback_physicalLoads (H:SlabChart R (R+a)) (γ lam z:ℂ) (n:IsUnit (schur H.toChart γ lam z))
    (q:Four (Domain R (R+a))) (i:Fin 3):
    movingSlabPullback R a (physicalLoads H γ lam z q i)=
      physicalLoads (rebaseMatterChart R a H) γ lam z (fun j=>movingSlabPullback R a (q j)) i:=by
  let J:=rebaseMatterChart R a H
  let q0:=fun j=>movingSlabPullback R a (q j)
  fin_cases i
  · exact movingSlab_pullback_areaSlot H γ lam z n _ _ _ _
  · change movingSlabPullback R a (effectiveMass H γ lam z*q 1-H.metricMix*metricSlot H.toChart γ lam z (q 0) (q 1) (q 2) (q 3))=
      effectiveMass J γ lam z*q0 1-J.metricMix*metricSlot J.toChart γ lam z (q0 0) (q0 1) (q0 2) (q0 3)
    simp only [movingSlab_pullback_sub,movingSlab_pullback_mul,movingSlab_pullback_effectiveMass,movingSlab_pullback_metricSlot _ _ _ _ n]
    rfl
  · change movingSlabPullback R a (-2*areaSlot H.toChart γ lam z (q 0) (q 1) (q 2) (q 3)-4*lift γ*H.profile*q 1)=
      -2*areaSlot J.toChart γ lam z (q0 0) (q0 1) (q0 2) (q0 3)-4*lift γ*J.profile*q0 1
    simp only [movingSlab_pullback_sub,movingSlab_pullback_mul,movingSlab_pullback_areaSlot _ _ _ _ n,movingSlab_pullback_lift]
    rfl

#print axioms movingSlab_pullback_physicalLoads
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
