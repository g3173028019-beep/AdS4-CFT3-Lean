import AdS4CFT3.TwistedABJMActualRelativeDeterminantLocalCharge
import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectorLocalCard
import Mathlib.Topology.LocallyConstant.Basic
/-! # Physical determinant-label holonomy along regular parameter paths

The exact normalized determinant charge is constant throughout
a connected family of genuine continuous regular Bethe roots.
If a closed parameter loop changes the continuous choice of
kth root a of τ by a phase c with c^k=1, the label expressed in
the original normalization at the other endpoint is c^(-N)D.
Consequently any complete regular continuation around a closed
loop gives a permutation of the actual endpoint spectrum which
permutes the sector populations by this relative phase. No
existence of a global regular continuation or avoidance of
physical singularities is assumed. This gives a concrete
necessary condition for such loops, not a generic no-singularity
theorem. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}

theorem actual_root_det_charge_global_constant {I:Type*}[TopologicalSpace I][PreconnectedSpace I]
    {Yt:I→Flavors}{τt αt:I→ℂ}{zt:I→CoeffPoint N}(hk:0<k)
    (AC:Continuous αt)(ZC:Continuous zt)(A:∀t:I,(αt t)^k=τt t)
    (R:∀t:I,configurationRegular (Yt t) (lowerTuple (zt t)) (upperTuple (zt t))∧
      solutions k (τt t) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t)))(x y:I):
    actualRootNormalizedDet (αt y) (zt y)=actualRootNormalizedDet (αt x) (zt x):=by
  let D:I→ℂ:=fun t=>actualRootNormalizedDet (αt t) (zt t)
  have C:IsLocallyConstant D:=(IsLocallyConstant.iff_eventually_eq D).mpr (fun t=>
    actual_root_normalized_det_branch_constant hk AC.continuousAt ZC.continuousAt (R t).1
      (.of_forall A) (.of_forall R))
  exact C.apply_eq_of_preconnectedSpace y x

theorem actual_root_det_charge_endpoint_transport {I:Type*}[TopologicalSpace I][PreconnectedSpace I]
    {Yt:I→Flavors}{τt αt:I→ℂ}{zt:I→CoeffPoint N}(hk:0<k)
    (AC:Continuous αt)(ZC:Continuous zt)(A:∀t:I,(αt t)^k=τt t)
    (R:∀t:I,configurationRegular (Yt t) (lowerTuple (zt t)) (upperTuple (zt t))∧
      solutions k (τt t) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t)))(x y:I)
    {c:ℂ}(nc:c≠0)(E:αt y=c*αt x):
    actualRootNormalizedDet (αt x) (zt y)=(c^N)⁻¹*actualRootNormalizedDet (αt x) (zt x):=by
  have H:=actual_root_det_charge_global_constant hk AC ZC A R x y
  rw [E] at H
  unfold actualRootNormalizedDet at H ⊢
  rw [mul_pow,mul_assoc] at H
  apply mul_left_cancel₀ (pow_ne_zero N nc)
  calc
    _=αt x^N*actualRelativeCartanDet (zt x):=by simpa only [mul_assoc] using H
    _=_:=by symm;rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero N nc),one_mul]

theorem actual_det_sector_card_closed_loop_transport
    {I J:Type*}[TopologicalSpace I][PreconnectedSpace I]
    {τt αt:I→ℂ}{Y:Flavors}{τ:ℂ}(hk:0<k)
    (zt:J→I→CoeffPoint N)(AC:Continuous αt)(ZC:∀i:J,Continuous (zt i))
    (AQ:∀t:I,(αt t)^k=τt t)
    (R:∀(i:J)(t:I),configurationRegular Y (lowerTuple (zt i t)) (upperTuple (zt i t))∧
      solutions k (τt t) Y (lowerTuple (zt i t)) (upperTuple (zt i t)))
    (x y:I){a c:ℂ}(E0:αt x=a)(E1:αt y=c*a)(nc:c≠0)
    (V0:∀i:J,ActiveOriginalVacuum k τ Y (zt i x))(V1:∀i:J,ActiveOriginalVacuum k τ Y (zt i y))
    (B0:Function.Bijective (fun i:J=>Quotient.mk (activeWeylSetoid N k τ Y)
      (⟨zt i x,V0 i⟩:ActiveOriginalPoint N k τ Y)))
    (B1:Function.Bijective (fun i:J=>Quotient.mk (activeWeylSetoid N k τ Y)
      (⟨zt i y,V1 i⟩:ActiveOriginalPoint N k τ Y)))(ρ:ℂ):
    Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ)=
      Nat.card (ActualRelativeDeterminantSector N k τ Y a ((c^N)⁻¹*ρ)):=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let e₀:J≃X:=Equiv.ofBijective _ B0
  let e₁:J≃X:=Equiv.ofBijective _ B1
  let e:X≃X:=e₀.symm.trans e₁
  have E(i:J):actualNormalizedRelativeDet a (e₁ i)=(c^N)⁻¹*actualNormalizedRelativeDet a (e₀ i):=by
    have H:=actual_root_det_charge_endpoint_transport (Yt:=fun _=>Y) hk AC (ZC i) AQ (R i) x y nc (E1.trans (congrArg (c*·) E0.symm))
    rw [E0] at H
    exact H
  have F(o:X):actualNormalizedRelativeDet a (e o)=(c^N)⁻¹*actualNormalizedRelativeDet a o:=by
    obtain ⟨i,rfl⟩:=e₀.surjective o
    change actualNormalizedRelativeDet a (e₁ (e₀.symm (e₀ i)))=_
    rw [e₀.symm_apply_apply,E i]
  let ec:ActualRelativeDeterminantSector N k τ Y a ρ≃
      ActualRelativeDeterminantSector N k τ Y a ((c^N)⁻¹*ρ):=
    e.subtypeEquiv (fun o=>by
      change actualNormalizedRelativeDet a o=ρ↔actualNormalizedRelativeDet a (e o)=(c^N)⁻¹*ρ
      rw [F o]
      exact ⟨congrArg (fun z:ℂ=>(c^N)⁻¹*z),mul_left_cancel₀ (inv_ne_zero (pow_ne_zero N nc))⟩)
  exact Nat.card_congr ec

#print axioms actual_root_det_charge_global_constant
#print axioms actual_det_sector_card_closed_loop_transport
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
