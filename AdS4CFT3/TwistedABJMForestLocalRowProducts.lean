import AdS4CFT3.TwistedABJMForestIncidenceProducts
/-! # Exact grouping of forest all-pair boundary products into local path rows
The two original gauge-node products are treated separately. The
general incidence compression retains every off-component factor
as 1 only on the proven reciprocal boundary. A primary path row
has at most the left and right adjacent edge; every secondary
row has both. Both endpoint omissions are exact finite products. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Complex

namespace Shape
variable {C:Type*}[Fintype C](S:Shape C)

private theorem product_over_designated_component {T:C→Type*}[∀c,Fintype (T c)]
    (f:(Σ c:C,T c)→ℂ)(c:C) :
    (∏e:(Σ c:C,T c),if e.1=c then f e else 1)=∏j:T c,f ⟨c,j⟩:=by
  classical
  rw [Fintype.prod_sigma]
  have E(d:C):(∏j:T d,if d=c then f ⟨d,j⟩ else 1)=
      if d=c then ∏j:T d,f ⟨d,j⟩ else 1:=by
    by_cases H:d=c <;>simp [H]
  simp_rw [E]
  rw [prod_ite_eq_of_mem' _ c _ (mem_univ c)]

/-- A row test depends only on the component fiber carrying that
row. Different components supply no incident factor. -/
theorem lower_product_component(f:S.EdgeVertices→ℂ)(i:S.LowerVertices):
    (∏e:S.EdgeVertices,if S.edgeLower e=i then f e else 1)=
      ∏j:Fin (S.halfLength i.1)⊕Fin (S.halfLength i.1),
        if S.edgeLower ⟨i.1,j⟩=i then f ⟨i.1,j⟩ else 1:=by
  let g(e:S.EdgeVertices):ℂ:=if S.edgeLower e=i then f e else 1
  have E(e:S.EdgeVertices):g e=if e.1=i.1 then g e else 1:=by
    by_cases H:e.1=i.1
    · simp [H]
    · have Z:S.edgeLower e≠i:=by
        intro E;apply H
        have F:=congrArg Sigma.fst E
        simpa only [S.edge_lower_component] using F
      simp [g,H,Z]
  change (∏e:S.EdgeVertices,g e)=_
  rw [show (∏e:S.EdgeVertices,g e)=∏e:S.EdgeVertices,if e.1=i.1 then g e else 1 from prod_congr rfl (fun e _=>E e)]
  exact product_over_designated_component g i.1

theorem upper_product_component(f:S.EdgeVertices→ℂ)(i:S.UpperVertices):
    (∏e:S.EdgeVertices,if S.edgeUpper e=i then f e else 1)=
      ∏j:Fin (S.halfLength i.1)⊕Fin (S.halfLength i.1),
        if S.edgeUpper ⟨i.1,j⟩=i then f ⟨i.1,j⟩ else 1:=by
  let g(e:S.EdgeVertices):ℂ:=if S.edgeUpper e=i then f e else 1
  have E(e:S.EdgeVertices):g e=if e.1=i.1 then g e else 1:=by
    by_cases H:e.1=i.1
    · simp [H]
    · have Z:S.edgeUpper e≠i:=by
        intro E;apply H
        have F:=congrArg Sigma.fst E
        simpa only [S.edge_upper_component] using F
      simp [g,H,Z]
  change (∏e:S.EdgeVertices,g e)=_
  rw [show (∏e:S.EdgeVertices,g e)=∏e:S.EdgeVertices,if e.1=i.1 then g e else 1 from prod_congr rfl (fun e _=>E e)]
  exact product_over_designated_component g i.1

theorem leftPrimary_injective(c:C)(H:S.excess c=.left):Function.Injective (S.leftPrimary c H):=by
  intro i j E
  exact Fin.ext (congrArg (fun z:S.LowerVertices=>z.2.val) E)
theorem leftSecondary_injective(c:C)(H:S.excess c=.left):Function.Injective (S.leftSecondary c H):=by
  intro i j E
  exact Fin.ext (congrArg (fun z:S.UpperVertices=>z.2.val) E)
theorem rightPrimary_injective(c:C)(H:S.excess c=.right):Function.Injective (S.rightPrimary c H):=by
  intro i j E
  exact Fin.ext (congrArg (fun z:S.UpperVertices=>z.2.val) E)
theorem rightSecondary_injective(c:C)(H:S.excess c=.right):Function.Injective (S.rightSecondary c H):=by
  intro i j E
  exact Fin.ext (congrArg (fun z:S.LowerVertices=>z.2.val) E)

/-- Left-edge factor at a primary vertex, with endpoint m absent. -/
def primaryLeftExtended {m:ℕ}(f:Fin m→ℂ)(i:Fin (m+1)):ℂ:=
  Fin.lastCases 1 f i
/-- Right-edge factor at a primary vertex, with endpoint 0 absent. -/
def primaryRightExtended {m:ℕ}(f:Fin m→ℂ)(i:Fin (m+1)):ℂ:=
  Fin.cases 1 f i

theorem primary_left_product {m:ℕ}(f:Fin m→ℂ)(i:Fin (m+1)):
    (∏j:Fin m,if j.castSucc=i then f j else 1)=primaryLeftExtended f i:=by
  refine Fin.lastCases ?_ (fun q=>?_) i
  · have Z(j:Fin m):j.castSucc≠Fin.last m:=by
      intro E;have H:=congrArg Fin.val E;have Q:=j.isLt;simp at H;omega
    simp [primaryLeftExtended,Z]
  · simp only [primaryLeftExtended,Fin.lastCases_castSucc,Fin.castSucc_inj]
    exact prod_ite_eq_of_mem' (univ:Finset (Fin m)) q f (mem_univ q)

theorem primary_right_product {m:ℕ}(f:Fin m→ℂ)(i:Fin (m+1)):
    (∏j:Fin m,if j.succ=i then f j else 1)=primaryRightExtended f i:=by
  refine Fin.cases ?_ (fun q=>?_) i
  · have Z(j:Fin m):j.succ≠0:=Fin.succ_ne_zero _
    simp [primaryRightExtended,Z]
  · simp only [primaryRightExtended,Fin.cases_succ,Fin.succ_inj]
    exact prod_ite_eq_of_mem' (univ:Finset (Fin m)) q f (mem_univ q)

theorem left_primary_incidence_product(c:C)(E:S.excess c=.left)
    (f:S.EdgeVertices→ℂ)(i:Fin (S.halfLength c+1)):
    (∏e:S.EdgeVertices,if S.edgeLower e=S.leftPrimary c E i then f e else 1)=
      primaryLeftExtended (fun j=>f ⟨c,Sum.inl j⟩) i*
      primaryRightExtended (fun j=>f ⟨c,Sum.inr j⟩) i:=by
  rw [S.lower_product_component]
  change (∏e:Fin (S.halfLength c)⊕Fin (S.halfLength c),if S.edgeLower ⟨c,e⟩=S.leftPrimary c E i then f ⟨c,e⟩ else 1)=_
  simp only [Fintype.prod_sum_type,S.edgeLowerA_of_left c E,S.edgeLowerB_of_left c E,
    (S.leftPrimary_injective c E).eq_iff]
  rw [primary_left_product,primary_right_product]

theorem left_secondary_incidence_product(c:C)(E:S.excess c=.left)
    (f:S.EdgeVertices→ℂ)(j:Fin (S.halfLength c)):
    (∏e:S.EdgeVertices,if S.edgeUpper e=S.leftSecondary c E j then f e else 1)=
      f ⟨c,Sum.inl j⟩*f ⟨c,Sum.inr j⟩:=by
  rw [S.upper_product_component]
  change (∏e:Fin (S.halfLength c)⊕Fin (S.halfLength c),if S.edgeUpper ⟨c,e⟩=S.leftSecondary c E j then f ⟨c,e⟩ else 1)=_
  simp only [Fintype.prod_sum_type,S.edgeUpperA_of_left c E,S.edgeUpperB_of_left c E,
    (S.leftSecondary_injective c E).eq_iff]
  simp

theorem right_primary_incidence_product(c:C)(E:S.excess c=.right)
    (f:S.EdgeVertices→ℂ)(i:Fin (S.halfLength c+1)):
    (∏e:S.EdgeVertices,if S.edgeUpper e=S.rightPrimary c E i then f e else 1)=
      primaryLeftExtended (fun j=>f ⟨c,Sum.inl j⟩) i*
      primaryRightExtended (fun j=>f ⟨c,Sum.inr j⟩) i:=by
  rw [S.upper_product_component]
  change (∏e:Fin (S.halfLength c)⊕Fin (S.halfLength c),if S.edgeUpper ⟨c,e⟩=S.rightPrimary c E i then f ⟨c,e⟩ else 1)=_
  simp only [Fintype.prod_sum_type,S.edgeUpperB_of_right c E,S.edgeUpperA_of_right c E,
    (S.rightPrimary_injective c E).eq_iff]
  rw [primary_left_product,primary_right_product]

theorem right_secondary_incidence_product(c:C)(E:S.excess c=.right)
    (f:S.EdgeVertices→ℂ)(j:Fin (S.halfLength c)):
    (∏e:S.EdgeVertices,if S.edgeLower e=S.rightSecondary c E j then f e else 1)=
      f ⟨c,Sum.inl j⟩*f ⟨c,Sum.inr j⟩:=by
  rw [S.lower_product_component]
  change (∏e:Fin (S.halfLength c)⊕Fin (S.halfLength c),if S.edgeLower ⟨c,e⟩=S.rightSecondary c E j then f ⟨c,e⟩ else 1)=_
  simp only [Fintype.prod_sum_type,S.edgeLowerB_of_right c E,S.edgeLowerA_of_right c E,
    (S.rightSecondary_injective c E).eq_iff]
  simp

#print axioms left_primary_incidence_product
#print axioms right_secondary_incidence_product
end Shape
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

