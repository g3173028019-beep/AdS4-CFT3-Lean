import AdS4CFT3.TwistedABJMCyclicEqualRankReduction
/-! # Every exactly rank-equals-level fully center-fixed Bethe sector
For U(d) × U(d) at level d, the entire simultaneous μ_d-fixed Weyl
locus reduces to two singletons at level one. The two *original* rows
fix both their ratio τ⁻¹ and their absolute values. Hence there is
one unordered vacuum exactly off the indicated divisors, not a sum of
d² choices of scalar d-th roots. Its transverse Jacobian can still
vanish. No assertion about non-fixed vacua or which sector dominates. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex

def oneLowerRoot (τ:ℂ)(Y:Flavors):ℂ:=(matter Y τ⁻¹)⁻¹
def oneUpperRoot (τ:ℂ)(Y:Flavors):ℂ:=τ⁻¹*oneLowerRoot τ Y
def admissibleUnit (τ:ℂ)(Y:Flavors):Prop:=τ≠0∧matter Y τ⁻¹≠0∧regular Y τ⁻¹

theorem singleton_Bethe_coordinates (τ:ℂ)(Y:Flavors){x y:ℂ}
    (X:x*matter Y (y/x)=1)(T:τ*(y*matter Y (y/x))=1):
    τ≠0 ∧ y/x=τ⁻¹ ∧ matter Y τ⁻¹≠0 ∧ x=oneLowerRoot τ Y ∧ y=oneUpperRoot τ Y:=by
  let M:=matter Y (y/x)
  change x*M=1 at X;change τ*(y*M)=1 at T
  have on:τ≠0:=fun hz=>by rw [hz,zero_mul] at T;exact zero_ne_one T
  have xn:x≠0:=fun hz=>by rw [hz,zero_mul] at X;exact zero_ne_one X
  have mn:M≠0:=fun hz=>by rw [hz,mul_zero] at X;exact zero_ne_one X
  have lock:τ*y=x:=by apply (mul_left_inj' mn).mp;simpa only [mul_assoc,T,X]
  have rat:y/x=τ⁻¹:=by field_simp [on,xn];linear_combination lock
  have M0:M=matter Y τ⁻¹:=congrArg (matter Y) rat
  have nz:matter Y τ⁻¹≠0:=M0 ▸ mn
  have point:x=oneLowerRoot τ Y:=by
    unfold oneLowerRoot;rw [←M0];field_simp [mn];first | exact X | simpa only [mul_comm] using X
  refine ⟨on,rat,nz,point,?_⟩
  unfold oneUpperRoot;rw [←point];field_simp [on];linear_combination lock

theorem unlabelled_level_one_classification {τ:ℂ}{Y:Flavors}(P:EqualReduced 1 1 τ Y):
    admissibleUnit τ Y ∧ P.val.val=({oneLowerRoot τ Y},{oneUpperRoot τ Y}):=by
  rcases P with ⟨⟨⟨U,V⟩,⟨tor,rows,reg⟩⟩,rank⟩
  obtain ⟨x,rfl⟩:=Finset.card_eq_one.mp rank.1
  obtain ⟨y,rfl⟩:=Finset.card_eq_one.mp rank.2
  have X:=rows.1 x (mem_singleton_self _)
  have T:=rows.2 y (mem_singleton_self _)
  simp only [prod_singleton,pow_one] at X T
  obtain ⟨on,rat,nz,left,right⟩:=singleton_Bethe_coordinates τ Y X T
  have rr:=reg x (mem_singleton_self _) y (mem_singleton_self _)
  rw [rat] at rr
  exact ⟨⟨on,nz,rr⟩,by change (({x}:Finset ℂ),({y}:Finset ℂ))=(_,_);rw [left,right]⟩

def actualOneVacuum (τ:ℂ)(Y:Flavors)(a:admissibleUnit τ Y):EqualReduced 1 1 τ Y:=by
  let x:=oneLowerRoot τ Y
  let y:=oneUpperRoot τ Y
  have xn:x≠0:=inv_ne_zero a.2.1
  have yn:y≠0:=mul_ne_zero (inv_ne_zero a.1) xn
  have ratio:y/x=τ⁻¹:=by change (τ⁻¹*x)/x=τ⁻¹;exact mul_div_cancel_right₀ _ xn
  have X:x*matter Y (y/x)=1:=by rw [ratio];exact inv_mul_cancel₀ a.2.1
  have T:τ*(y*matter Y (y/x))=1:=by
    change τ*((τ⁻¹*x)*matter Y (y/x))=1
    calc _=τ*τ⁻¹*(x*matter Y (y/x)):=by ring
         _=1:=by rw [X,mul_inv_cancel₀ a.1,mul_one]
  refine ⟨⟨({x},{y}),⟨?_,?_,?_⟩⟩,?_⟩
  · simpa only [noZero,mem_singleton,forall_eq] using And.intro xn yn
  · simpa only [setRows,mem_singleton,forall_eq,pow_one,prod_singleton] using And.intro X T
  · simpa only [setRegular,mem_singleton,forall_eq,ratio] using a.2.2
  · exact ⟨card_singleton _,card_singleton _⟩

theorem at_most_one_unit (τ:ℂ)(Y:Flavors):Subsingleton (EqualReduced 1 1 τ Y):=by
  refine ⟨fun P Q=>Subtype.ext (Subtype.ext ?_)⟩
  exact (unlabelled_level_one_classification P).2.trans (unlabelled_level_one_classification Q).2.symm

theorem unique_reduced_iff (τ:ℂ)(Y:Flavors):Nonempty (EqualReduced 1 1 τ Y)↔admissibleUnit τ Y:=by
  constructor
  · rintro ⟨P⟩;exact (unlabelled_level_one_classification P).1
  · intro a;exact ⟨actualOneVacuum τ Y a⟩

def fullCenterEquiv {d:ℕ}{ω:ℂ}(h:IsPrimitiveRoot ω d)(hd:0<d)(τ:ℂ)(Y:Flavors):
    EqualFixed d ω d τ Y≃EqualReduced 1 1 τ (powered d Y):=by
  simpa only [Nat.one_mul,Nat.mul_one] using equal_rank_vacuum_equivalence h hd 1 1 τ Y

theorem actual_all_fixed_count {d:ℕ}{ω:ℂ}(h:IsPrimitiveRoot ω d)(hd:0<d)(τ:ℂ)(Y:Flavors):
    Subsingleton (EqualFixed d ω d τ Y) ∧
      (Nonempty (EqualFixed d ω d τ Y)↔admissibleUnit τ (powered d Y)):=by
  let e:=fullCenterEquiv h hd τ Y
  exact ⟨⟨fun P Q=>e.injective ((at_most_one_unit τ (powered d Y)).allEq _ _)⟩,
    ⟨fun ⟨P⟩=>(unlabelled_level_one_classification (e P)).1,
      fun a=>⟨e.symm (actualOneVacuum τ (powered d Y) a)⟩⟩⟩

/-- No diagonal tori on a quotient wall; this result concerns regular
spectra and must not be interpreted as the absence of wall residues. -/
theorem wall_has_no_fixed_vacuum {d:ℕ}{ω:ℂ}(h:IsPrimitiveRoot ω d)(hd:0<d)(τ:ℂ)(Y:Flavors)
    (wall:¬admissibleUnit τ (powered d Y)):IsEmpty (EqualFixed d ω d τ Y):=
  ⟨fun P=>wall ((actual_all_fixed_count h hd τ Y).2.mp ⟨P⟩)⟩

#print axioms unlabelled_level_one_classification
#print axioms actual_all_fixed_count
end AdS4CFT3.Twisted.CyclicSector
