import AdS4CFT3.D4FluxActualCartanOrbitalOccupations

/-! # Exact number of actual degree-n four-charge null monomials

At the independent orbital weight q, a monomial is uniquely
specified by four common pair occupations. If n=|q|₁+2r,
their total is exactly r, giving choose(r+3,3). Otherwise
the actual exponent shell is empty. The count is from an
explicit exponent equivalence, rather than an evaluation of
a formal character series.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanScalarShellCount
open D4FluxActualNullScalarCartanProjection (orbitWeight)
open D4FluxActualCartanOrbitalOccupations (Ex PairCounts writePairs minimumPairs write_charge read_write write_read absWeight true_pair_degree true_degree_charge)
open D4FluxActualScalarNullBidegreeCount (ExDegree4 count4)
open D4FluxActualFormHomogeneousShellRank (ExDegree)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

abbrev TorusLabel (n:ℕ) (q:Fin 4→ℤ):= {e:ExDegree n//orbitWeight e.val=q}
instance (n:ℕ) (q:Fin 4→ℤ):Fintype (TorusLabel n q):=Fintype.ofFinite _

theorem pair_degree_of_label (q:Fin 4→ℤ) (r:ℕ) (x:TorusLabel (absWeight q+2*r) q):
    (minimumPairs x.val.val).degree=r:=by
  have E:=true_degree_charge x.val.val
  rw [x.val.2,x.2] at E
  omega

def shell_pair_equiv (q:Fin 4→ℤ) (r:ℕ):
    TorusLabel (absWeight q+2*r) q≃ExDegree4 r where
  toFun x:=⟨minimumPairs x.val.val,pair_degree_of_label q r x⟩
  invFun p:=⟨⟨writePairs q p.val,by rw [true_pair_degree,p.2]⟩,write_charge q p.val⟩
  left_inv x:=by
    apply Subtype.ext
    apply Subtype.ext
    change writePairs q (minimumPairs x.val.val)=x.val.val
    calc
      _=writePairs (orbitWeight x.val.val) (minimumPairs x.val.val):=
        congrArg (fun w=>writePairs w (minimumPairs x.val.val)) x.2.symm
      _=x.val.val:=write_read _
  right_inv p:=Subtype.ext (read_write q p.val)

theorem true_paired_shell_count (q:Fin 4→ℤ) (r:ℕ):
    Fintype.card (TorusLabel (absWeight q+2*r) q)=(r+3).choose 3:=by
  rw [Fintype.card_congr (shell_pair_equiv q r),count4]

def admissible (n:ℕ) (q:Fin 4→ℤ):Prop:=absWeight q≤n∧(n-absWeight q)%2=0
instance (n:ℕ) (q:Fin 4→ℤ):Decidable (admissible n q):=inferInstanceAs (Decidable (absWeight q≤n∧(n-absWeight q)%2=0))

theorem degree_admissible (n:ℕ) (q:Fin 4→ℤ) (x:TorusLabel n q):admissible n q:=by
  have E:=true_degree_charge x.val.val
  rw [x.val.2,x.2] at E
  unfold admissible
  omega

theorem inadmissible_empty (n:ℕ) (q:Fin 4→ℤ) (H:¬admissible n q):
    Fintype.card (TorusLabel n q)=0:=by
  letI:IsEmpty (TorusLabel n q):=⟨fun x=>H (degree_admissible n q x)⟩
  exact Fintype.card_eq_zero

theorem true_orbital_shell_count (n:ℕ) (q:Fin 4→ℤ):
    Fintype.card (TorusLabel n q)=
      if admissible n q then ((n-absWeight q)/2+3).choose 3 else 0:=by
  split_ifs with H
  · have E:n=absWeight q+2*((n-absWeight q)/2):=by unfold admissible at H;omega
    conv_lhs=>rw [E]
    exact true_paired_shell_count q ((n-absWeight q)/2)
  · exact inadmissible_empty n q H

end D4FluxActualCartanScalarShellCount
#print axioms AdS4CFT3.D4FluxActualCartanScalarShellCount.true_orbital_shell_count
