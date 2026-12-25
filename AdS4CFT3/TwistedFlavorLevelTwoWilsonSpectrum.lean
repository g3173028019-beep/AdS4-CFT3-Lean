import AdS4CFT3.TwistedFlavorLevelTwoEntireIndex
/-! # The original two-node Wilson algebra on all five physical Bethe vacua
The generator is the actual unshifted lower fundamental Wilson trace.
There is a quartic free branch and one zero eigenvalue. The upper
fundamental Wilson is a specific cubic in the lower one, not an
independent generator. All coefficients retain the relative node
orientation of the archive. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
open Complex Finset Set Abelian Physical DoubleCover
open AdS4CFT3.Twisted.FaedoSphere

abbrev EqualOrbit:=Orbit 2 2 1 equalFlavors
def W (o:EqualOrbit):ℂ:=lowerWilson 1 (rep o)
def V (o:EqualOrbit):ℂ:=upperWilson 1 (rep o)

theorem original_wilsons (s:Sorted):W (sortedOrbit s)=s.a+s.A ∧ V (sortedOrbit s)=s.b+s.B:=by
  have mem:=support_self (rep (sortedOrbit s))
  rw [←(rep_spec (sortedOrbit s)).2.2,sorted_orbit_shape] at mem
  obtain ⟨g,e⟩:=mem
  constructor
  · unfold W;rw [←e,lower_weyl];simp [lowerWilson,Fin.sum_univ_two,pack,low]
  · unfold V;rw [←e,upper_weyl];simp [upperWilson,Fin.sum_univ_two,pack,high]

theorem fixed_node_traces :W (completeLabel none)=0 ∧ V (completeLabel none)=0:=by
  change W (sortedOrbit fixedSorted)=0 ∧ V (sortedOrbit fixedSorted)=0
  simpa only [fixedSorted,add_neg_cancel] using original_wilsons fixedSorted
theorem free_node_traces (p:Bool×Bool):W (completeLabel (some p))=(freeCode p).x ∧
    V (completeLabel (some p))=(freeCode p).t:=by
  let c:=freeCode p;have s:=original_wilsons (freeSorted c);have z:=free_coordinates c
  exact ⟨s.1.trans z.2.2.2.2.1,s.2.trans z.2.2.2.2.2⟩

theorem spectral_wilson_quartic (c:Free):c.x^4+12*c.x^2+48=0:=by
  have h:(c.x^2)^2+12*c.x^2+48=0:=by
    rw [c.gap];linear_combination (c.d^2-2*c.d+4)*c.quad
  linear_combination h

theorem upper_from_lower_free (c:Free):c.t=I*(c.x^3+4*c.x)/4:=by
  have de:= (spectral_pair c).1
  have en:c.e≠0:=(right_ne_zero_of_mul (by rw [de];norm_num: c.d*c.e≠0))
  unfold Free.t;apply (div_eq_iff en).mpr
  linear_combination (norm:=ring_nf) -(I*c.x*c.e/4)*c.gap-(I*c.x*c.d/4)*de

theorem actual_two_node_ring_relation (o:EqualOrbit):
    W o*((W o)^4+12*(W o)^2+48)=0 ∧ V o=I*((W o)^3+4*W o)/4:=by
  obtain ⟨t,rfl⟩:=completeLabel.surjective o;cases t with
  | none=>rw [fixed_node_traces.1,fixed_node_traces.2];norm_num
  | some p=>rw [(free_node_traces p).1,(free_node_traces p).2,spectral_wilson_quartic]
            exact ⟨mul_zero _,upper_from_lower_free _⟩

theorem actual_wilson_separates :Function.Injective W:=by
  intro p q eq
  obtain ⟨u,rfl⟩:=completeLabel.surjective p;obtain ⟨v,rfl⟩:=completeLabel.surjective q
  cases u with
  | none=>cases v with
          | none=>rfl
          | some j=>rw [fixed_node_traces.1,(free_node_traces j).1] at eq;exact False.elim ((spectral_complement _).2.2.1 eq.symm)
  | some i=>cases v with
            | none=>rw [(free_node_traces i).1,fixed_node_traces.1] at eq;exact False.elim ((spectral_complement _).2.2.1 eq)
            | some j=>
              rw [(free_node_traces i).1,(free_node_traces j).1] at eq
              have moment(c:Free):c.x^2+2*c.d+8=0:=by linear_combination c.gap+c.quad
              have d:(freeCode i).d=(freeCode j).d:=by
                have a:=moment (freeCode i);rw [eq] at a
                linear_combination (a-moment (freeCode j))/2
              rw [free_codes_bijective.1 (free_ext d eq)]

/-- The actual genus-three gluing weight is itself a protected Wilson
polynomial, distinguishing the exceptional component from its four
free neighbors. -/
theorem handle_wilson_polynomial (o:EqualOrbit):
    weight o=36864-720*((W o)^4+12*(W o)^2+48):=by
  obtain ⟨t,rfl⟩:=completeLabel.surjective o;cases t with
  | none=>rw [single_fixed_weight,fixed_node_traces.1];norm_num
  | some p=>rw [four_free_weights,(free_node_traces p).1,spectral_wilson_quartic];ring

#print axioms actual_two_node_ring_relation
#print axioms actual_wilson_separates
#print axioms handle_wilson_polynomial
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
