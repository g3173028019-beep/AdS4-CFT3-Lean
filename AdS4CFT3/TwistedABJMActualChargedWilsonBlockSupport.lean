import AdS4CFT3.TwistedABJMActualChargedWilsonPairing
/-! # Exact stabilizer criterion for a true charged Wilson observable on a block

At any original active Weyl orbit, a charge-q equivariant insertion
can be nonzero exactly when its level-k center character is trivial
on the actual stabilizer of that orbit. When this holds a function
supported precisely on that true center block, with value 1 at its
chosen representative, is well-defined by the character. The
physical signed winding projection realizes it by actual Wilson
polynomials. This distinguishes exact selection from degeneracy
of a particular signed index and handles nonfree center actions.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualCenterChargeCompatible(q:ℤ)(o:ActualTraceOrbit N k τ Y):Prop:=
  ∀b:rootsOfUnity k ℂ,b•o=o→(b.val:ℂ)^q=1

theorem actual_center_charge_same_value_on_mapping(q:ℤ)(o:ActualTraceOrbit N k τ Y)
    (C:actualCenterChargeCompatible q o)
    (b c:rootsOfUnity k ℂ)(E:b•o=c•o):
    (b.val:ℂ)^q=(c.val:ℂ)^q:=by
  have B:(b⁻¹*c)•o=o:=by rw [mul_smul,←E,←mul_smul,inv_mul_cancel,one_smul]
  have S:=C (b⁻¹*c) B
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,Units.val_mul,Units.val_inv_eq_inv_val] at S
  rw [mul_zpow,inv_zpow] at S
  have nz:((b.val:ℂ)^q)≠0:=zpow_ne_zero _ (Units.ne_zero b.val)
  have H:=congrArg (fun z:ℂ=>(b.val:ℂ)^q*z) S
  rw [←mul_assoc,mul_inv_cancel₀ nz,one_mul,mul_one] at H
  exact H.symm

def actualChargeBlockObservable(q:ℤ)(o p:ActualTraceOrbit N k τ Y):ℂ:=
  if S:p∈MulAction.orbit (rootsOfUnity k ℂ) o then (S.choose.val:ℂ)^q else 0

theorem actual_charge_block_observable_mem(q:ℤ)(o p:ActualTraceOrbit N k τ Y)
    (C:actualCenterChargeCompatible q o)(b:rootsOfUnity k ℂ)(E:b•o=p):
    actualChargeBlockObservable q o p=(b.val:ℂ)^q:=by
  have S:p∈MulAction.orbit (rootsOfUnity k ℂ) o:=⟨b,E⟩
  unfold actualChargeBlockObservable
  rw [dif_pos S]
  exact actual_center_charge_same_value_on_mapping q o C S.choose b (S.choose_spec.trans E.symm)

theorem actual_charge_block_observable_at_representative(q:ℤ)(o:ActualTraceOrbit N k τ Y)
    (C:actualCenterChargeCompatible q o):
    actualChargeBlockObservable q o o=1:=by
  rw [actual_charge_block_observable_mem q o o C 1 (one_smul _ _)]
  simp

theorem actual_charge_block_observable_has_charge(q:ℤ)(o:ActualTraceOrbit N k τ Y)
    (C:actualCenterChargeCompatible q o):
    actualCenterObservableHasCharge q (actualChargeBlockObservable q o):=by
  intro b p
  by_cases S:p∈MulAction.orbit (rootsOfUnity k ℂ) o
  · obtain ⟨c,E⟩:=S
    dsimp only at E
    have F:(b*c)•o=b•p:=by rw [mul_smul,E]
    rw [actual_charge_block_observable_mem q o (b•p) C (b*c) F,
      actual_charge_block_observable_mem q o p C c E]
    change ((b.val:ℂ)*(c.val:ℂ))^q=(b.val:ℂ)^q*(c.val:ℂ)^q
    exact mul_zpow _ _ _
  · have T:b•p∉MulAction.orbit (rootsOfUnity k ℂ) o:=by
      rintro ⟨c,E⟩
      apply S
      dsimp only at E
      refine ⟨b⁻¹*c,?_⟩
      change (b⁻¹*c)•o=p
      rw [mul_smul,E,←mul_smul,inv_mul_cancel,one_smul]
    rw [actualChargeBlockObservable,dif_neg T,actualChargeBlockObservable,dif_neg S,mul_zero]

theorem actual_charged_wilson_block_support_iff(hk:0<k)
    (ny:∀b,Y b≠0)(B:balanced Y)(q:ℤ)(o:ActualTraceOrbit N k τ Y):
    (∃P:ActualSignedTracePolynomial N,
      (∀d,P.coeff d≠0→(k:ℤ)∣signedWindingMonomialCharge d-q)∧
      actualSignedTraceEvaluation P o=1)↔actualCenterChargeCompatible q o:=by
  constructor
  · rintro ⟨P,D,V⟩ b S
    have E:=actual_signed_trace_polynomial_has_declared_charge (N:=N) (k:=k) (τ:=τ) (Y:=Y) q P D b o
    rw [S,V,mul_one] at E
    exact E.symm
  · intro C
    obtain ⟨P,D,E⟩:=actual_charged_winding_polynomial_onto hk ny B q
      (actualChargeBlockObservable q o) (actual_charge_block_observable_has_charge q o C)
    exact ⟨P,D,(congrFun E o).trans (actual_charge_block_observable_at_representative q o C)⟩

theorem actual_charged_wilson_block_supported_projector(hk:0<k)
    (ny:∀b,Y b≠0)(B:balanced Y)(q:ℤ)(o:ActualTraceOrbit N k τ Y)
    (C:actualCenterChargeCompatible q o):
    ∃P:ActualSignedTracePolynomial N,
      (∀d,P.coeff d≠0→(k:ℤ)∣signedWindingMonomialCharge d-q)∧
      actualSignedTraceEvaluation P o=1∧
      (∀p:ActualTraceOrbit N k τ Y,p∉MulAction.orbit (rootsOfUnity k ℂ) o→
        actualSignedTraceEvaluation P p=0)∧
      ∀b:rootsOfUnity k ℂ,actualSignedTraceEvaluation P (b•o)=(b.val:ℂ)^q:=by
  obtain ⟨P,D,E⟩:=actual_charged_winding_polynomial_onto hk ny B q
      (actualChargeBlockObservable q o) (actual_charge_block_observable_has_charge q o C)
  refine ⟨P,D,(congrFun E o).trans (actual_charge_block_observable_at_representative q o C),?_,?_⟩
  · intro p S
    rw [congrFun E p,actualChargeBlockObservable,dif_neg S]
  · intro b
    rw [congrFun E (b•o)]
    exact actual_charge_block_observable_mem q o (b•o) C b rfl

#print axioms actual_charged_wilson_block_support_iff
#print axioms actual_charged_wilson_block_supported_projector
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
