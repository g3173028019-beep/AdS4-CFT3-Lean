import AdS4CFT3.D4FluxActualOrbitStabilizerFiberFactor

/-! # Closed exact factorial norms of all actual finite-rank orbit operators

For each allowed row type r let m_r be its multiplicity in the
actual unordered brane assignment, and let f_r=∏_a r_a!.
The proved true Gaussian orbit norm is therefore
    N! / (∏_r m_r!) × ∏_r f_r^{m_r}.
Division is exact by the genuine orbit-stabilizer bijection.
This counts arbitrary coincident branes and empty rows with
their correct repetition factors. Together with the checked
normalized multiplication theorem it gives a fully explicit
finite-N oscillator-model normalization formula. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannOrbitClosedFactorials
open D4FluxActualResidualHomogeneousOrbitLabels (Assignment RowAlphabet Label label actualExponent)
open D4FluxActualResidualHilbertSpace (representative representative_label)
open D4FluxActualCartesianBargmannMonomials (factorialNorm)
open D4FluxActualBargmannOrbitBasisNorm (fiber orbitNorm)
open D4FluxActualOrbitStabilizerFiberFactor (RowFiber row_count exact_orbit_count_mul)
local instance (k D:ℕ):DecidableEq (RowAlphabet k D):=Classical.decEq _
variable {N k D:ℕ} [NeZero k]
def rowFact (r:RowAlphabet k D):ℕ:=∏a:Fin 4,(r.val a).factorial
def repeatFactor (s:Label N k D):ℕ:=∏r:RowAlphabet k D,(Multiset.count r s.val.val).factorial
def coordinateFactor (s:Label N k D):ℕ:=∏r:RowAlphabet k D,(rowFact r)^(Multiset.count r s.val.val)
theorem factorial_assignment (t:Assignment N k D):
    factorialNorm (actualExponent t)=coordinateFactor (label t):=by
  classical
  have A:factorialNorm (actualExponent t)=∏i:Fin N,rowFact (t.val i):=by
    rw [factorialNorm,Fintype.prod_prod_type]
    rfl
  rw [A,coordinateFactor]
  calc
    _=∏r:(Σr:RowAlphabet k D,RowFiber t r),rowFact (t.val ((Equiv.sigmaFiberEquiv t.val) r)):=
      (Equiv.prod_comp (Equiv.sigmaFiberEquiv t.val) (fun i=>rowFact (t.val i))).symm
    _=_:=by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro r _
      have E(i:RowFiber t r):t.val ((Equiv.sigmaFiberEquiv t.val) ⟨r,i⟩)=r:=i.property
      simp_rw [E,Finset.prod_const,Finset.card_univ,row_count]
theorem repeatFactor_pos (s:Label N k D):0<repeatFactor s:=
  Finset.prod_pos (fun _ _=>Nat.factorial_pos _)
theorem true_orbit_stabilizer_factor (s:Label N k D):
    (fiber s).card*repeatFactor s=N.factorial:=exact_orbit_count_mul s
theorem true_orbit_card (s:Label N k D):
    (fiber s).card=N.factorial/repeatFactor s:=by
  rw [←true_orbit_stabilizer_factor s,Nat.mul_div_cancel _ (repeatFactor_pos s)]
theorem actual_closed_norm (s:Label N k D):
    orbitNorm s=(N.factorial/repeatFactor s)*coordinateFactor s:=by
  rw [orbitNorm,true_orbit_card,factorial_assignment,representative_label]
theorem exact_division_certificate (s:Label N k D):
    repeatFactor s∣N.factorial:=⟨(fiber s).card,by rw [←true_orbit_stabilizer_factor s,mul_comm]⟩
end AdS4CFT3.D4FluxActualBargmannOrbitClosedFactorials
#print axioms AdS4CFT3.D4FluxActualBargmannOrbitClosedFactorials.actual_closed_norm
