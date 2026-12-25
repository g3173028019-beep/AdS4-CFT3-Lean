import AdS4CFT3.TwistedABJMActualRelativeDeterminantWilsonGrade
import Mathlib.RingTheory.Polynomial.Vieta
/-! # Signed actual Wilson trace coordinates distinguish every active orbit

The first N upper positive and first N lower negative winding traces
recover the two actual unordered spectra. This uses Newton identities
on the original roots and the inverse lower roots, whose nonzeroness
is part of physical regularity. The resulting trace coordinates are
injective on the actual original active Weyl quotient, not merely on
a finite auxiliary polynomial solution set. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

theorem signed_winding_elementary_reconstruct {x y:Fin N→ℂ}
    (E:∀i:Fin N,cartanPositivePowerTrace x (i.val+1)=cartanPositivePowerTrace y (i.val+1))
    {p:ℕ}(pN:p≤N):cartanExteriorValue x p=cartanExteriorValue y p:=by
  obtain ⟨P,_,V⟩:=signed_winding_newton_grade (N:=N) (fun i:Fin N=>(i.val:ℤ)+1)
    id 1 (by intro i;simp) p pN
  let v:Fin N→ℂ:=fun i=>cartanPositivePowerTrace x (i.val+1)
  exact (V x v (fun i=>rfl)).symm.trans (V y v E)

theorem cartanExterior_eq_multiset (x:Fin N→ℂ)(p:ℕ):
    cartanExteriorValue x p=((univ:Finset (Fin N)).val.map x).esymm p:=by
  exact MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin N) ℂ p x

theorem signed_winding_characteristic_reconstruct {x y:Fin N→ℂ}
    (E:∀i:Fin N,cartanPositivePowerTrace x (i.val+1)=cartanPositivePowerTrace y (i.val+1)):
    characteristic x=characteristic y:=by
  let S:Finset (Fin N):=univ
  have H(x:Fin N→ℂ):characteristic x=
      ∑j∈range (N+1),(-1:Polynomial ℂ)^j*(Polynomial.C (cartanExteriorValue x j)*Polynomial.X^(N-j)):=by
    have F:=Multiset.prod_X_sub_X_eq_sum_esymm (S.val.map x)
    simp only [Multiset.map_map,Multiset.card_map,show S.val.card=N by simp [S]] at F
    unfold characteristic
    simpa only [S,Function.comp_def,Finset.prod_map_val,cartanExterior_eq_multiset] using F
  rw [H x,H y]
  apply sum_congr rfl
  intro j hj
  rw [signed_winding_elementary_reconstruct E (by have h:=mem_range.mp hj;omega)]

theorem actual_signed_winding_coordinates_separate:
    Function.Injective (actualRelativeDetWilsonCoordinates (N:=N) (k:=k) (τ:=τ) (Y:=Y)):=by
  intro o q E
  revert E
  induction o using Quotient.inductionOn with
  | _ z=>
    induction q using Quotient.inductionOn with
    | _ w=>
      intro E
      have A:∀i:Fin N,
          cartanPositivePowerTrace (fun j=>(lowerTuple z.val j)⁻¹) (i.val+1)=
            cartanPositivePowerTrace (fun j=>(lowerTuple w.val j)⁻¹) (i.val+1):=by
        intro i
        have h:=congrFun E (Sum.inl i)
        change actualRootLowerWilson (-((i.val:ℤ)+1)) z.val=
          actualRootLowerWilson (-((i.val:ℤ)+1)) w.val at h
        unfold actualRootLowerWilson at h
        unfold cartanPositivePowerTrace
        simp only [zpow_neg,←Int.natCast_succ,zpow_natCast,inv_pow] at h
        simpa only [inv_pow] using h
      have B:∀i:Fin N,
          cartanPositivePowerTrace (upperTuple z.val) (i.val+1)=
            cartanPositivePowerTrace (upperTuple w.val) (i.val+1):=by
        intro i
        have h:=congrFun E (Sum.inr i)
        change actualRootUpperWilson ((i.val:ℤ)+1) z.val=
          actualRootUpperWilson ((i.val:ℤ)+1) w.val at h
        unfold actualRootUpperWilson at h
        simpa only [cartanPositivePowerTrace,←Int.natCast_succ,zpow_natCast] using h
      have L:=signed_winding_characteristic_reconstruct A
      have U:=signed_winding_characteristic_reconstruct B
      have Z:=z.property.1
      have LI:Function.Injective (fun j:Fin N=>(lowerTuple z.val j)⁻¹):=
        fun i j E=>Z.1 (inv_injective E)
      obtain ⟨ex,Ex⟩:=same_characteristic_yields_permutation LI L
      obtain ⟨ey,Ey⟩:=same_characteristic_yields_permutation Z.2.1 U
      apply Quotient.sound
      apply (activeWeylSetoid_is_original_permutation z w).mpr
      refine ⟨ex,ey,?_,Ey⟩
      funext i
      exact inv_injective (congrFun Ex i)

#print axioms signed_winding_characteristic_reconstruct
#print axioms actual_signed_winding_coordinates_separate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
