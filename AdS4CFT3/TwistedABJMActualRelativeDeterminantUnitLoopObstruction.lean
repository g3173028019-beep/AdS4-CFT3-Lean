import AdS4CFT3.TwistedABJMActualRelativeDeterminantMonodromy
import AdS4CFT3.TwistedABJMActualRelativeDeterminantPrincipalSource
/-! # Necessary population equality for a complete regular unit-holonomy loop

For a fixed physical chemical torus point, follow relative τ
once around its unit phase circle. Matching normalization a
winds by a primitive kth root c. On complete continuous
regular branches returning to the same original active
Weyl spectrum, the sector populations must be invariant
under label multiplication c^(-N). If gcd(N,k)=1 this is
a transitive permutation of all k labels, so their counts
must be equal. Unequal actual populations therefore obstruct
a globally regular full continuation around that loop.
This is a necessary condition under explicit complete-loop
hypotheses, not a claim that such loops always exist.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Set
variable {N k:ℕ}{τ a:ℂ}{Y:Flavors}

theorem actual_det_sector_populations_equal_of_primitive_permutation(hk:0<k){ξ:ℂ}
    (P:IsPrimitiveRoot ξ k)
    (T:∀ρ:ℂ,Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ)=
      Nat.card (ActualRelativeDeterminantSector N k τ Y a (ξ*ρ)))
    {ρ σ:ℂ}(R:ρ^k=1)(S:σ^k=1):
    Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ)=
      Nat.card (ActualRelativeDeterminantSector N k τ Y a σ):=by
  let pop : ℂ → ℕ := fun r=>Nat.card (ActualRelativeDeterminantSector N k τ Y a r)
  have nr:ρ≠0:=by intro E;rw [E,zero_pow hk.ne'] at R;exact zero_ne_one R
  letI:NeZero k:=⟨hk.ne'⟩
  obtain ⟨m,_,E⟩:=P.eq_pow_of_pow_eq_one (ξ:=σ/ρ) (by rw [div_pow,S,R,div_one])
  have H(j:ℕ):pop ρ=pop (ξ^j*ρ):=by
    induction j with
    | zero=>rw [pow_zero,one_mul]
    | succ j ih=>
      rw [pow_succ',mul_assoc]
      exact ih.trans (T _)
  have Q:ξ^m*ρ=σ:=by rw [E,div_mul_cancel₀ _ nr]
  exact (H m).trans (congrArg pop Q)

theorem relative_unit_phase_one_div_primitive {k:ℕ}(hk:0<k):
    IsPrimitiveRoot (relativeUnitPhase (1/(k:ℝ))) k:=by
  have E:relativeUnitPhase (1/(k:ℝ))=Complex.exp (2*(Real.pi:ℂ)*I/k):=by
    unfold relativeUnitPhase
    congr 1
    push_cast
    ring
  rw [E]
  exact Complex.isPrimitiveRoot_exp k hk.ne'

abbrev RelativeDetUnitLoopInterval:=Set.Icc (0:ℝ) 1

def relativeDetLoopStart:RelativeDetUnitLoopInterval:=⟨0,by norm_num⟩
def relativeDetLoopEnd:RelativeDetUnitLoopInterval:=⟨1,by norm_num⟩

theorem actual_det_sector_unit_loop_coprime_equal
    {J:Type*}(hk:0<k)(Coprime:Nat.Coprime N k)(A:a^k=τ)
    (zt:J→RelativeDetUnitLoopInterval→CoeffPoint N)(ZC:∀i:J,Continuous (zt i))
    (R:∀(i:J)(t:RelativeDetUnitLoopInterval),
      configurationRegular Y (lowerTuple (zt i t)) (upperTuple (zt i t))∧
      solutions k (τ*relativeUnitPhase t.val) Y (lowerTuple (zt i t)) (upperTuple (zt i t)))
    (V0:∀i:J,ActiveOriginalVacuum k τ Y (zt i relativeDetLoopStart))
    (V1:∀i:J,ActiveOriginalVacuum k τ Y (zt i relativeDetLoopEnd))
    (B0:Function.Bijective (fun i:J=>Quotient.mk (activeWeylSetoid N k τ Y)
      (⟨zt i relativeDetLoopStart,V0 i⟩:ActiveOriginalPoint N k τ Y)))
    (B1:Function.Bijective (fun i:J=>Quotient.mk (activeWeylSetoid N k τ Y)
      (⟨zt i relativeDetLoopEnd,V1 i⟩:ActiveOriginalPoint N k τ Y)))
    {ρ σ:ℂ}(Rρ:ρ^k=1)(Sσ:σ^k=1):
    Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ)=
      Nat.card (ActualRelativeDeterminantSector N k τ Y a σ):=by
  letI:PreconnectedSpace RelativeDetUnitLoopInterval:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let c:=relativeUnitPhase (1/(k:ℝ))
  let αt(t:RelativeDetUnitLoopInterval):ℂ:=a*relativeUnitPhase (t.val*(1/(k:ℝ)))
  let τt(t:RelativeDetUnitLoopInterval):ℂ:=τ*relativeUnitPhase t.val
  have AC:Continuous αt:=by unfold αt relativeUnitPhase;fun_prop
  have AQ(t:RelativeDetUnitLoopInterval):(αt t)^k=τt t:=by
    simpa only [one_mul] using relative_principal_joint_normalization_valid hk A 1 t.val
  have E0:αt relativeDetLoopStart=a:=by simp [αt,relativeDetLoopStart,relativeUnitPhase]
  have E1:αt relativeDetLoopEnd=c*a:=by simp [αt,relativeDetLoopEnd,c,mul_comm]
  have P:IsPrimitiveRoot c k:=relative_unit_phase_one_div_primitive hk
  have T(ρ:ℂ):Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ)=
      Nat.card (ActualRelativeDeterminantSector N k τ Y a ((c^N)⁻¹*ρ)):=
    actual_det_sector_card_closed_loop_transport (τt:=τt) (αt:=αt) hk zt AC ZC AQ R
      relativeDetLoopStart relativeDetLoopEnd E0 E1 (P.ne_zero hk.ne') V0 V1 B0 B1 ρ
  exact actual_det_sector_populations_equal_of_primitive_permutation hk (P.pow_of_coprime N Coprime).inv T Rρ Sσ

#print axioms actual_det_sector_populations_equal_of_primitive_permutation
#print axioms actual_det_sector_unit_loop_coprime_equal
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
