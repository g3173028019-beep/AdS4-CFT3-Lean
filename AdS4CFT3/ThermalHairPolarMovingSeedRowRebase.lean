import AdS4CFT3.ThermalHairPolarMovingSchurRebase
import AdS4CFT3.ThermalHairPolarMovingSlabIntegralRebase

/-! # Exact translation of the true three normalized incoming seed rows

The original SeedODE on the absolute moving slab supplies
the literal three regular normal rows and both prescribed
advanced horizon constants. The original physical Schur
slots and integral primitive commute with translation,
and true KG/shift normal inverses are conjugated exactly.
Hence the transported seed satisfies the same genuine
moving-distance coupled update, without imposing an
extra approximate horizon equation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex
open scoped Topology

variable {R a:ℝ}

def movingSeedNormals (R a:ℝ) (P:Seed R (R+a)):Three (Domain 0 a):=
  fun i=>movingSlabPullback R a (seedNormals P i)

theorem movingSlab_rebaseOperator_apply (U:Op (SlabPath R (R+a))) (f:SlabPath R (R+a)):
    rebaseSlabOperator R a U (movingSlabPullback R a f)=movingSlabPullback R a (U f):=by
  change movingSlabPullback R a (U (movingSlabPushforward R a (movingSlabPullback R a f)))=_
  rw [movingSlabPushforward_pullback]

theorem movingSlab_rebase_normalOp (U Y:Op (SlabPath R (R+a))) (z:ℂ) (i:Fin 3) (f:SlabPath R (R+a)):
    movingSlabPullback R a (normalOp (fun _=>U) (fun _=>Y) z i f)=
      normalOp (fun _=>rebaseSlabOperator R a U) (fun _=>rebaseSlabOperator R a Y) z i (movingSlabPullback R a f):=by
  fin_cases i
  · rfl
  · exact (movingSlab_rebaseOperator_apply U f).symm
  · exact (movingSlab_rebaseOperator_apply Y f).symm

theorem movingSlab_rebase_chartFields (ap:0≤a) (C V:ℂ) (q:Three (Domain R (R+a))) (j:Fin 4):
    movingSlabPullback R a (chartFields (integralOp (show R≤R+a by linarith)) C V q j)=
      chartFields (integralOp ap) C V (fun i=>movingSlabPullback R a (q i)) j:=by
  fin_cases j
  · change movingSlabPullback R a (lift C+integralOp _ (q 0))=lift C+integralOp ap (movingSlabPullback R a (q 0))
    rw [movingSlab_pullback_add,movingSlab_pullback_lift,movingSlab_primitive_rebase R a ap]
  · change movingSlabPullback R a (lift V+integralOp _ (q 1))=lift V+integralOp ap (movingSlabPullback R a (q 1))
    rw [movingSlab_pullback_add,movingSlab_pullback_lift,movingSlab_primitive_rebase R a ap]
  · rfl
  · rfl

theorem actual_moving_seed_normal_update (ap:0<a) {k:ℝ} {d s:ℝ→ℝ} {γ lam z C V:ℂ}
    {H:SlabChart R (R+a)} {P:Seed R (R+a)}
    {rb:R<R+a} (ODE:SeedODE rb H d s k γ lam z C V P)
    {U Y:Op (SlabPath R (R+a))}
    (u:Represents (scalarNormal rb s k) z U) (y:Represents (shiftNormal rb d s k) z Y)
    (n:IsUnit (schur H.toChart γ lam z)) (i:Fin 3):
    movingSeedNormals R a P i=normalOp (fun _=>rebaseSlabOperator R a U) (fun _=>rebaseSlabOperator R a Y) z i
      (physicalLoads (rebaseMatterChart R a H) γ lam z (chartFields (integralOp ap.le) C V (movingSeedNormals R a P)) i):=by
  have E:=congrArg (movingSlabPullback R a) (ODE.normal_update u y n i)
  rw [movingSlab_rebase_normalOp,movingSlab_pullback_physicalLoads _ _ _ _ n] at E
  have J:(fun j=>movingSlabPullback R a (chartFields (integralOp rb.le) C V (seedNormals P) j))=
      chartFields (integralOp ap.le) C V (movingSeedNormals R a P):=by
    funext j;exact movingSlab_rebase_chartFields ap.le C V (seedNormals P) j
  rw [J] at E
  exact E

#print axioms actual_moving_seed_normal_update
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
