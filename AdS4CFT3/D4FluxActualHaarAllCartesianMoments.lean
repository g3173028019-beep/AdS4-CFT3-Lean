import AdS4CFT3.D4FluxActualHaarMonomialRecurrence

/-! # Closed all-degree Cartesian moments of the actual round S⁷ Haar measure

Odd powers in any one real Cartesian coordinate integrate to zero.
For even exponents 2α the exact moment is the product of odd rising
factorials of each α_i, divided by 8·10···(2|α|+6), times the
genuine sphere area. Both statements follow by induction from the
actual projected Green recurrence, not from assuming a Gaussian or
uniform Dirichlet distribution. This determines every scalar
angular polynomial product integral in the physical sphere measure. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarAllCartesianMoments
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualHaarMonomialRecurrence (moment moment_zero normalized_recurrence)
abbrev Ex:=Axis→₀ℕ
theorem positive_entry {e:Ex} (h:e≠0):∃i:Axis,e i≠0:=by
  by_contra! Z;apply h;ext i;exact Z i
theorem odd_moment_zero (e:Ex) (i:Axis) (H:e i%2=1):moment e=0:=by
  generalize D:e.degree=n
  induction n using Nat.strong_induction_on generalizing e with
  | ind n IH=>
    have ne:e i≠0:=by omega
    let d:=e-Finsupp.single i 1
    have E:d+Finsupp.single i 1=e:=Finsupp.sub_add_single_one_cancel ne
    have F:d i=e i-1:=by simp [d,Finsupp.tsub_apply]
    rw [←E,normalized_recurrence]
    by_cases Z:d i=0
    · simp [Z]
    · let u:=d-Finsupp.single i 1
      have U:u+Finsupp.single i 1=d:=Finsupp.sub_add_single_one_cancel Z
      have A:=congrArg Finsupp.degree E
      have B:=congrArg Finsupp.degree U
      rw [map_add,Finsupp.degree_single,D] at A
      rw [map_add,Finsupp.degree_single] at B
      have K:u.degree<n:=by omega
      have V:u i=d i-1:=by simp [u,Finsupp.tsub_apply]
      have O:u i%2=1:=by omega
      rw [IH u.degree K u O rfl,mul_zero]
def doubled (e:Ex):Ex:=e+e
def evenMoment (e:Ex):ℂ:=moment (doubled e)
theorem even_moment_zero:evenMoment 0=area:=by simpa [evenMoment,doubled] using moment_zero
theorem even_recurrence (e:Ex) (i:Axis):
    evenMoment (e+Finsupp.single i 1)=
      (2*(e i:ℂ)+1)/(2*(e.degree:ℂ)+8)*evenMoment e:=by
  have E:=normalized_recurrence (doubled e+Finsupp.single i 1) i
  have A:(doubled e+Finsupp.single i 1)+Finsupp.single i 1=doubled (e+Finsupp.single i 1):=by unfold doubled;abel
  have B:(doubled e+Finsupp.single i 1)-Finsupp.single i 1=doubled e:=add_tsub_cancel_right _ _
  rw [A,B] at E
  simp only [doubled,Finsupp.add_apply,Finsupp.single_eq_same,map_add,Finsupp.degree_single,
    Nat.cast_add,Nat.cast_one] at E
  unfold evenMoment doubled
  rw [E]
  ring_nf
def oddFactor (n:ℕ):ℂ:=∏j∈Finset.range n,(2*(j:ℂ)+1)
def denominator (n:ℕ):ℂ:=∏j∈Finset.range n,(2*(j:ℂ)+8)
def numerator (e:Ex):ℂ:=∏i:Axis,oddFactor (e i)
theorem oddFactor_succ (n:ℕ):oddFactor (n+1)=(2*(n:ℂ)+1)*oddFactor n:=by
  rw [oddFactor,Finset.prod_range_succ,←oddFactor,mul_comm]
theorem denominator_succ (n:ℕ):denominator (n+1)=denominator n*(2*(n:ℂ)+8):=by
  rw [denominator,Finset.prod_range_succ,←denominator]
theorem denominator_nonzero (n:ℕ):denominator n≠0:=by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact_mod_cast (show 2*j+8≠0 by omega)
theorem numerator_step (e:Ex) (i:Axis):
    numerator (e+Finsupp.single i 1)=(2*(e i:ℂ)+1)*numerator e:=by
  classical
  unfold numerator
  have E(j:Axis):oddFactor ((e+Finsupp.single i 1:Ex) j)=
      (if j=i then 2*(e i:ℂ)+1 else 1)*oddFactor (e j):=by
    by_cases H:j=i
    · subst j;simp [Finsupp.add_apply,oddFactor_succ]
    · simp [Finsupp.add_apply,Finsupp.single_apply,Ne.symm H,H]
  simp_rw [E,Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq']
  simp
theorem exact_even_moment (e:Ex):
    evenMoment e=area*numerator e/denominator e.degree:=by
  generalize D:e.degree=n
  induction n using Nat.strong_induction_on generalizing e with
  | ind n IH=>
    by_cases Z:e=0
    · subst e
      have Z:n=0:=by simpa using D.symm
      subst n
      simp [even_moment_zero,numerator,oddFactor,denominator]
    · obtain ⟨i,hi⟩:=positive_entry Z
      let d:=e-Finsupp.single i 1
      have E:d+Finsupp.single i 1=e:=Finsupp.sub_add_single_one_cancel hi
      have K:=congrArg Finsupp.degree E
      rw [map_add,Finsupp.degree_single,D] at K
      have L:d.degree<n:=by omega
      rw [←E,even_recurrence,IH d.degree L d rfl,numerator_step,←K,denominator_succ]
      have N:=denominator_nonzero d.degree
      have M:(2*(d.degree:ℂ)+8)≠0:=by exact_mod_cast (show 2*d.degree+8≠0 by omega)
      field_simp [N,M] <;> ring
theorem exact_even_cartesian (e:Ex):
    moment (e+e)=area*(∏i:Axis,∏j∈Finset.range (e i),(2*(j:ℂ)+1))/
      (∏j∈Finset.range e.degree,(2*(j:ℂ)+8)):=exact_even_moment e
end AdS4CFT3.D4FluxActualHaarAllCartesianMoments
#print axioms AdS4CFT3.D4FluxActualHaarAllCartesianMoments.odd_moment_zero
#print axioms AdS4CFT3.D4FluxActualHaarAllCartesianMoments.exact_even_cartesian
