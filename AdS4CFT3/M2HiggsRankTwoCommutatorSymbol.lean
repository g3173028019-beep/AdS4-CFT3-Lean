import AdS4CFT3.M2HiggsRankTwoContactExpansion
/-! # Every first quantum commutator recovers the true Higgs Poisson bracket
The ordered commutator expands in terms of exactly one less word
length; evaluation of the same contact list in the commuting brane
algebra gives precisely the classical physical bracket. Applies even
when the single surviving leading polynomial cancels to zero. -/
noncomputable section
namespace AdS4CFT3.M2HiggsRankTwoPBW
open MesonShiftTrace M2HiggsMixedTrace M2HiggsRankTwo

theorem bracket_product_left {S:Type*}[Ring S](x y z:S):comm (x*y) z=x*comm y z+comm x z*y:=by
  unfold comm;noncomm_ring
theorem bracket_product_right {S:Type*}[Ring S](x y z:S):comm x (y*z)=comm x y*z+y*comm x z:=by
  unfold comm;noncomm_ring

def quantumRealization (l:ℝ):ContactRealization Ops where
  g:=generator l
  act:=comm
  unit_left:=by intro A;simp [comm]
  unit_right:=by intro A;simp [comm]
  left:=bracket_product_left
  right:=bracket_product_right
  contact:=quantum_letter_contact l

def physicalClassicalRealization:ContactRealization (Functions 2) where
  g:=classicalLetter
  act:=poisson
  unit_left:=by intro P;change braneBracket (-2) 0 (MvPolynomial.C (1:ℂ)) P=0;exact flow_constant_left _ _ _ _
  unit_right:=by intro P;change braneBracket (-2) 0 P (MvPolynomial.C (1:ℂ))=0;exact flow_constant _ _ _ _
  left:=by intro P Q T;rw [poisson,flow_mul_left];ring
  right:=by intro P Q T;rw [poisson,flow_mul];ring
  contact:=classical_letter_contact

theorem rows_in_filtration (l:ℝ)(k:ℕ)(T:List ContactRow)(bound:∀t∈T,t.2.length≤k):
    interpretRows (generator l) T∈filtered l k:=by
  induction T with
  | nil=>exact (filtered l k).zero_mem
  | cons t T ih=>
    apply (filtered l k).add_mem
    · have obj:interpretWord (generator l) t.2∈filtered l k:=Submodule.subset_span ⟨t.2,bound t (by simp),rfl⟩
      exact (filtered l k).toAddSubgroup.zsmul_mem obj t.1
    · exact ih (fun x h=>bound x (List.mem_cons_of_mem _ h))

theorem homogeneous_row_symbols (l:ℝ)(k:ℕ)(T:List ContactRow)(len:∀t∈T,t.2.length=k):
    realPrincipal k (interpretRows (generator l) T)=interpretRows classicalLetter T:=by
  induction T with
  | nil=>exact map_zero _
  | cons t T ih=>
    change realPrincipal k (t.1 • opWord l t.2+interpretRows (generator l) T)=
      t.1 • clWord t.2+interpretRows classicalLetter T
    have e:=len t (by simp)
    rw [map_add,map_zsmul,word_symbol_at_bound l _ _ e.le,if_pos e,ih (fun u h=>len u (List.mem_cons_of_mem _ h))]

theorem commutator_word_bound (l:ℝ)(u v:List Letter):
    comm (opWord l u) (opWord l v)∈filtered l (u.length+v.length-1):=by
  have e:interpretRows (generator l) (cuts u v)=comm (opWord l u) (opWord l v):=
    eval_word_cuts (quantumRealization l) u v
  rw [←e];apply rows_in_filtration
  intro t mem;have eq:=exactly_one_order_lower u v mem;omega

theorem physical_word_commutator_symbol (l:ℝ)(u v:List Letter):
    realPrincipal (u.length+v.length-1) (comm (opWord l u) (opWord l v))=
      poisson (clWord u) (clWord v):=by
  have e:interpretRows (generator l) (cuts u v)=comm (opWord l u) (opWord l v):=
    eval_word_cuts (quantumRealization l) u v
  rw [←e,homogeneous_row_symbols l _ (cuts u v) (by
    intro t mem;have eq:=exactly_one_order_lower u v mem;omega)]
  exact eval_word_cuts physicalClassicalRealization u v

/-- The family can now be restricted to the originally selected
microscopic c=−1/2 without changing any polynomial contact test. -/
theorem critical_ordered_commutator (u v:List Letter):
    realPrincipal (u.length+v.length-1)
      (comm (u.map (quantumLetter (-1/2))).prod (v.map (quantumLetter (-1/2))).prod)=poisson (clWord u) (clWord v):=by
  rw [original_quantum_letter]
  exact physical_word_commutator_symbol _ u v

#print axioms commutator_word_bound
#print axioms critical_ordered_commutator
end AdS4CFT3.M2HiggsRankTwoPBW

