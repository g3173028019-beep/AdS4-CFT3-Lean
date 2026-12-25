import AdS4CFT3.D4FluxActualGeneralReferenceCovariants

/-! # Reference-independent equal-flux covariant on actual diagonalizable vacua

The common-reference chart covers every simultaneous diagonal orbit
with all rows nonzero. A balanced positive-weight polynomial vanishes
on any zero row; hence the same physical covariant has a canonical
value there as well. Choose an invertible reference if available,
evaluate the actual ratio trace expression, and put zero on the
excluded stratum. On the genuine diagonalizable vacuum orbit this
definition is independent of all choices and recovers the original
Cartan polynomial times its exact relative gauge character under
arbitrary invertible color actions. This establishes a full vacuum
chart dictionary, without asserting polynomial extension away from
the vacuum or a nonperturbative quantum cohomology equivalence. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualVacuumReferencePatching
open Matrix MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorPhysicalSelection (Slot)
open D4FluxActualMultiflavorBlockSemiInvariant (Mat Letters diagonalLetters colorAction)
open D4FluxActualReferenceRatioTrace (UnitMat)
open D4FluxActualCommonFlavorReference (pencil gauge_orbit_reference_iff)
open D4FluxActualNonDiagonalChartTraceLift (TraceExpr cartanExpr cartan_surjective)
open D4FluxActualMultiflavorResidualRing (WeylInvariant)
open D4FluxActualBalancedBlockChartCovariants (Balanced balanced_scale)
open D4FluxActualGeneralReferenceCovariants (generalCovariant reference_independent_value)
def HasReference {n:ℕ} (A:Letters n):Prop:=∃t:Fin 4→ℂ,IsUnit (pencil t A)
def chosenReference {n:ℕ} (A:Letters n) (H:HasReference A):UnitMat n:=
  (Classical.choose_spec H).unit
theorem chosenReference_eq {n:ℕ} (A:Letters n) (H:HasReference A):
    (chosenReference A H).val=pencil (Classical.choose H) A:=(Classical.choose_spec H).unit_spec
noncomputable instance {n:ℕ} (A:Letters n):Decidable (HasReference A):=Classical.propDecidable _
def patched {n:ℕ} (p:ℕ) (Q:TraceExpr n) (A:Letters n):ℂ:=
  if H:HasReference A then generalCovariant p Q A (chosenReference A H) else 0
theorem balanced_zero_row {n p:ℕ} {F:Polys n} (H:Balanced p F) (hp:0<p)
    (z:Fin n→Fin 4→ℂ) (i:Fin n) (Z:∀a:Fin 4,z i a=0):
    eval (fun ia:Slot n=>z ia.1 ia.2) F=0:=by
  classical
  let g:Fin n→ℂ:=fun j=>if j=i then 0 else 1
  have E:(fun ia:Slot n=>g ia.1*z ia.1 ia.2)=(fun ia=>z ia.1 ia.2):=by
    funext ia
    by_cases Q:ia.1=i <;>simp [g,Q,Z]
  have L:=balanced_scale H g (fun ia:Slot n=>z ia.1 ia.2)
  have G:(∏j:Fin n,g j^p)=0:=by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [g,Nat.ne_of_gt hp]
  rw [E,G,zero_mul] at L
  exact L
theorem patched_cartan_orbit {n p:ℕ} (F:Polys n) (Q:TraceExpr n)
    (H:Balanced p F) (E:cartanExpr Q=F) (hp:0<p)
    (z:Fin n→Fin 4→ℂ) (U W:UnitMat n):
    patched p Q (colorAction U.val W.val (diagonalLetters z))=
      U.val.det^p*W.val.det^p*eval (fun ia:Slot n=>z ia.1 ia.2) F:=by
  classical
  let A:=colorAction U.val W.val (diagonalLetters z)
  change patched p Q A=_
  by_cases h:HasReference A
  · rw [patched,dif_pos h]
    exact reference_independent_value F Q H E U W z (Classical.choose h)
      (chosenReference A h) (chosenReference_eq A h)
  · rw [patched,dif_neg h]
    have G:¬∀i:Fin n,∃a:Fin 4,z i a≠0:=
      fun e=>h ((gauge_orbit_reference_iff U W z).mpr e)
    push_neg at G
    obtain ⟨i,I⟩:=G
    rw [balanced_zero_row H hp z i I,mul_zero]
def DiagonalizableVacuum {n:ℕ} (A:Letters n):Prop:=
  ∃(U W:UnitMat n) (z:Fin n→Fin 4→ℂ),A=colorAction U.val W.val (diagonalLetters z)
theorem gauge_vacuum {n:ℕ} {A:Letters n} (h:DiagonalizableVacuum A) (U W:UnitMat n):
    DiagonalizableVacuum (colorAction U.val W.val A):=by
  obtain ⟨U₀,W₀,z,rfl⟩:=h
  refine ⟨U*U₀,W₀*W,z,?_⟩
  funext a
  change U.val*(U₀.val*diagonalLetters z a*W₀.val)*W.val=
    (U.val*U₀.val)*diagonalLetters z a*(W₀.val*W.val)
  simp [Matrix.mul_assoc]
theorem true_vacuum_covariance {n p:ℕ} (F:Polys n) (Q:TraceExpr n)
    (H:Balanced p F) (E:cartanExpr Q=F) (hp:0<p)
    (A:Letters n) (h:DiagonalizableVacuum A) (U W:UnitMat n):
    patched p Q (colorAction U.val W.val A)=U.val.det^p*W.val.det^p*patched p Q A:=by
  obtain ⟨U₀,W₀,z,rfl⟩:=h
  have G:colorAction U.val W.val (colorAction U₀.val W₀.val (diagonalLetters z))=
      colorAction (U*U₀).val (W₀*W).val (diagonalLetters z):=by
    funext a
    change U.val*(U₀.val*diagonalLetters z a*W₀.val)*W.val=
      (U.val*U₀.val)*diagonalLetters z a*(W₀.val*W.val)
    simp [Matrix.mul_assoc]
  rw [G,patched_cartan_orbit F Q H E hp z (U*U₀) (W₀*W),
    patched_cartan_orbit F Q H E hp z U₀ W₀]
  change (U.val*U₀.val).det^p*(W₀.val*W.val).det^p*_=
    U.val.det^p*W.val.det^p*(U₀.val.det^p*W₀.val.det^p*_)
  rw [det_mul,det_mul,mul_pow,mul_pow]
  ring
theorem complete_patched_dictionary {n p:ℕ} (F:Polys n) (H:Balanced p F)
    (W:WeylInvariant F) (hp:0<p):
    ∃Q:TraceExpr n,
      (∀z:Fin n→Fin 4→ℂ,patched p Q (diagonalLetters z)=eval (fun ia:Slot n=>z ia.1 ia.2) F) ∧
      (∀A:Letters n,DiagonalizableVacuum A→∀U W:UnitMat n,
        patched p Q (colorAction U.val W.val A)=U.val.det^p*W.val.det^p*patched p Q A):=by
  obtain ⟨Q,E⟩:=cartan_surjective F W
  refine ⟨Q,?_,true_vacuum_covariance F Q H E hp⟩
  intro z
  have G:colorAction (1:Mat n) 1 (diagonalLetters z)=diagonalLetters z:=by
    funext a;simp [colorAction]
  have L:=patched_cartan_orbit F Q H E hp z (1:UnitMat n) (1:UnitMat n)
  change patched p Q (colorAction (1:Mat n) 1 (diagonalLetters z))=_
    at L
  rw [G] at L
  simpa using L
end AdS4CFT3.D4FluxActualVacuumReferencePatching
#print axioms AdS4CFT3.D4FluxActualVacuumReferencePatching.true_vacuum_covariance
#print axioms AdS4CFT3.D4FluxActualVacuumReferencePatching.complete_patched_dictionary
