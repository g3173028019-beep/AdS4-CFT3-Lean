import AdS4CFT3.TwistedFlavorLevelTwoFiniteCodes
import AdS4CFT3.TwistedFlavorLevelTwoGaugeLabels
import AdS4CFT3.TwistedFlavorLevelTwoWeights
/-! # The complete five-vacuum physical N=k=2 equal-ABJM index
The classification is bijective on original nonzero-handle Weyl
orbits. Four nonfixed vacua have sixteen times the handle of the
center-fixed orbit. All five original weights are positive here, so
the uninserted signed sum agrees with its absolute budget; this is
a finite-rank result in this particular chamber. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
open Complex Finset Set Abelian Physical DoubleCover
open AdS4CFT3.Twisted.FaedoSphere

def sortedOrbit (s:Sorted):Orbit 2 2 1 equalFlavors:=
  mk (pack s.a s.A s.b s.B) (original_rows_of_oriented s.valid) (by
    rcases oriented_weight s.valid with h|h <;>rw [h.2.2] <;>norm_num)
theorem sorted_orbit_shape (s:Sorted):(sortedOrbit s).val=supportOrbit (pack s.a s.A s.b s.B):=rfl
theorem sorted_orbit_weight (s:Sorted):weight (sortedOrbit s)=fourHandle 2 1 equalFlavors (pack s.a s.A s.b s.B):=
  weight_mk _ _ _

theorem sorted_orbits_bijective :Function.Bijective sortedOrbit:=by
  constructor
  · intro p q e
    obtain ⟨a,A,b,B⟩:=sorted_labels_unique p.valid q.valid (congrArg Subtype.val e)
    exact Sorted.ext a A b B
  · intro o
    obtain ⟨a,A,b,B,s,shape⟩:=every_orbit_has_sorted_labels o
    exact ⟨⟨a,A,b,B,s⟩,Subtype.ext shape.symm⟩

def completeLabel :Option (Bool×Bool)≃Orbit 2 2 1 equalFlavors:=
  (Equiv.ofBijective orderedCode ordered_codes_bijective).trans (Equiv.ofBijective sortedOrbit sorted_orbits_bijective)
theorem exactly_five_orbits :Nat.card (Orbit 2 2 1 equalFlavors)=5:=by
  rw [←Nat.card_congr completeLabel,Nat.card_eq_fintype_card];decide

theorem single_fixed_weight :weight (completeLabel none)=2304:=by
  change weight (sortedOrbit fixedSorted)=2304;rw [sorted_orbit_weight]
  rcases oriented_weight fixedSorted.valid with f|f
  · exact f.2.2
  · have e:=f.1;norm_num [fixedSorted,discriminant] at e

theorem four_free_weights (p:Bool×Bool):weight (completeLabel (some p))=36864:=by
  let c:=freeCode p
  change weight (sortedOrbit (freeSorted c))=36864
  rw [sorted_orbit_weight]
  have d:discriminant c.a c.A c.b c.B= -8:=by
    obtain ⟨_,_,D,E,_,_⟩:=free_coordinates c
    unfold discriminant;rw [D,E,(spectral_pair c).2.2];norm_num
  rcases oriented_weight (freeSorted c).valid with f|f
  · have h:discriminant c.a c.A c.b c.B=4:=f.1
    rw [d] at h;norm_num at h
  · exact f.2.2

theorem complete_signed_index :signedTotal 2 2 1 equalFlavors (by decide) (phase_nz equal_phase)=149760:=by
  letI:Fintype (Orbit 2 2 1 equalFlavors):=@Fintype.ofFinite _ (finite_support (by decide:0<2) (phase_nz equal_phase))
  simp only [signedTotal,withInsertion,zpow_one,one_mul]
  rw [←Equiv.sum_comp completeLabel weight,Fintype.sum_option,single_fixed_weight]
  simp only [four_free_weights,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul];norm_num

theorem all_weights_positive (q:Orbit 2 2 1 equalFlavors):∃a:ℝ,0<a ∧ weight q=(a:ℂ):=by
  obtain ⟨label,rfl⟩:=completeLabel.surjective q
  cases label with
  | none=>exact ⟨2304,by norm_num,by rw [single_fixed_weight];norm_num⟩
  | some p=>exact ⟨36864,by norm_num,by rw [four_free_weights];norm_num⟩

theorem full_absolute_index :(normBudget 2 2 1 equalFlavors (by decide) (phase_nz equal_phase):ℝ)=149760:=by
  letI:Fintype (Orbit 2 2 1 equalFlavors):=@Fintype.ofFinite _ (finite_support (by decide:0<2) (phase_nz equal_phase))
  have s:=congrArg Complex.re complete_signed_index
  simp only [signedTotal,withInsertion,zpow_one,one_mul,Complex.re_sum] at s
  unfold normBudget
  rw [NNReal.coe_sum]
  calc _=∑o:Orbit 2 2 1 equalFlavors,(weight o).re:=by
         apply sum_congr rfl;intro q _;obtain ⟨a,p,e⟩:=all_weights_positive q
         change ‖weight q‖=_;rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,Complex.ofReal_re]
       _=149760:=by simpa using s

#print axioms exactly_five_orbits
#print axioms complete_signed_index
#print axioms full_absolute_index
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
