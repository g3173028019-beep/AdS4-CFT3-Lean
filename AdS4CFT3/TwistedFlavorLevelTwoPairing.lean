import AdS4CFT3.TwistedFlavorLevelTwoEntireIndex
import AdS4CFT3.TwistedFlavorDoubleCoverSectorReality
/-! # The two free center pairs of the complete five-orbit spectrum
The order-two center acts after physical sign sorting. It fixes the
exceptional vacuum, leaves the d branch intact, and interchanges the
two x signs. Thus the four larger weights are two actual free center
multiplets, not four arbitrary choices of square-root conventions. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
open Complex Finset Set Abelian Physical DoubleCover
open AdS4CFT3.Twisted.FaedoSphere

def flipCode (p:Option (Bool×Bool)):Option (Bool×Bool):=p.map (fun q=>(q.1,!q.2))
theorem flip_signed (b:Bool)(x:ℂ):signedSquare (!b) x= -signedSquare b x:=by cases b <;>simp [signedSquare]
theorem flip_coordinates (p:Bool×Bool):
    let c:=freeCode p
    let f:=freeCode (p.1,!p.2)
    f.a= -c.A ∧ f.A= -c.a ∧ f.b= -c.B ∧ f.B= -c.b:=by
  intro c f
  have d:f.d=c.d:=rfl
  have e:f.e=c.e:=rfl
  have x:f.x= -c.x:=flip_signed _ _
  have t:f.t= -c.t:=by rw [Free.t,Free.t,x,d,e];ring
  exact ⟨by unfold Free.a Free.A;rw [x,d];ring,by unfold Free.A Free.a;rw [x,d];ring,
    by unfold Free.b Free.B;rw [t,e];ring,by unfold Free.B Free.b;rw [t,e];ring⟩

theorem flip_sorted (i:Option (Bool×Bool)):
    let s:=orderedCode i;let u:=orderedCode (flipCode i)
    u.a= -s.A ∧ u.A= -s.a ∧ u.b= -s.B ∧ u.B= -s.b:=by
  cases i with
  | none=>norm_num [flipCode,orderedCode,fixedSorted]
  | some p=>exact flip_coordinates p

private theorem reverse_rotated (a A b B:ℂ):
    supportOrbit (dilate (-1) (pack a A b B))=supportOrbit (pack (-A) (-a) (-B) (-b)):=by
  let s:Equiv.Perm (Fin 2):=Equiv.swap 0 1
  have E:act (s,s) (dilate (-1) (pack a A b B))=pack (-A) (-a) (-B) (-b):=by
    funext u;cases u with
    | inl i=>fin_cases i <;>simp [act,wCoord,s,dilate,pack,low,high]
    | inr j=>fin_cases j <;>simp [act,wCoord,s,dilate,pack,low,high]
  rw [←E,support_act]

theorem action_on_physical_labels (p:Option (Bool×Bool)):
    centerAt (minusCenter 1) (completeLabel p)=completeLabel (flipCode p):=by
  let s:=orderedCode p
  let t:=orderedCode (flipCode p)
  obtain ⟨a,A,b,B⟩:=flip_sorted p
  change t.a= -s.A at a;change t.A= -s.a at A;change t.b= -s.B at b;change t.B= -s.b at B
  apply Subtype.ext
  change (centerAt (minusCenter 1) (sortedOrbit s)).val=(sortedOrbit t).val
  rw [center_orbit_rep (minusCenter 1) (sorted_orbit_shape s),minus_center_value,reverse_rotated]
  change supportOrbit (pack (-s.A) (-s.a) (-s.B) (-s.b))=supportOrbit (pack t.a t.A t.b t.B)
  rw [a,A,b,B]

theorem only_fixed_physical_label (p:Option (Bool×Bool)):
    centerAt (minusCenter 1) (completeLabel p)=completeLabel p ↔ p=none:=by
  rw [action_on_physical_labels,completeLabel.injective.eq_iff]
  cases p with
  | none=>simp [flipCode]
  | some p=>rcases p with ⟨i,b⟩;cases b <;>simp [flipCode]

/-- The actual fixed sector contributes just 1/65 of the complete
uninserted index at this finite rank and charge. -/
theorem stronger_free_center_contribution :
    65*fixedSectorSum (m:=1) (τ:=1) (by decide:0<1) (phase_nz equal_phase)=
      signedTotal 2 2 1 equalFlavors (by decide) (phase_nz equal_phase) ∧
    complementHalfSum (m:=1) (τ:=1) (by decide:0<1) (phase_nz equal_phase)=73728:=by
  constructor
  · rw [complete_signed_index,equal_level_two_index];norm_num
  · have e:=complete_index_decomposition (m:=1) (τ:=1) (by decide:0<1) (phase_nz equal_phase)
    rw [←exact_fixed_sector_sum,equal_level_two_index] at e
    change signedTotal 2 2 1 equalFlavors _ _=2304+2*_ at e
    rw [complete_signed_index] at e;linear_combination -e/2

#print axioms only_fixed_physical_label
#print axioms stronger_free_center_contribution
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
