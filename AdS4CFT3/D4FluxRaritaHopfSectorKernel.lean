import AdS4CFT3.D4FluxRaritaNullContraction

/-! # The true lowest RS kernel in each charge subspace

The actual Clifford coefficient is zero unless the spin weight changes
by the vector weight. Hence the Clifford trace commutes with every
Hopf-weight mask, including an exact integer charge and an arbitrary
deck character. Its full right inverse gives surjectivity on each
weight subspace by projecting an arbitrary preimage. Thus charge
multiplicities are the dimension differences of the actual restricted
domain and codomain, not a selection of the unrefined rank 160. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfSectorKernel
open D4FluxChiralRaritaTwoFormRank (Axis Pair expand)
open D4FluxEightCliffordChiralRealization (Ket S flip)
open D4FluxRaritaHopfNullClifford
open D4FluxRaritaNullContraction (C)

def sourceWeight (c:Bool) (x:Pair×Ket):ℤ:=
  vectorWeight x.1.1.1+vectorWeight x.1.1.2+spinWeight (!c) x.2
def targetWeight (c:Bool) (x:Axis×Ket):ℤ:=vectorWeight x.1+spinWeight c x.2
variable (P:ℤ→Prop) [DecidablePred P]
def maskT (c:Bool) (t:Pair→S):Pair→S:=
  fun ab b=>if P (sourceWeight c (ab,b)) then t ab b else 0
def maskV (c:Bool) (v:Axis→S):Axis→S:=
  fun a b=>if P (targetWeight c (a,b)) then v a b else 0
theorem masked_expand (c:Bool) (t:Pair→S) (i j:Axis) (b:Ket):
    expand (maskT P c t) i j b=
      if P (vectorWeight i+vectorWeight j+spinWeight (!c) b) then expand t i j b else 0:=by
  rcases lt_trichotomy i j with H|rfl|H
  · by_cases h:P (vectorWeight i+vectorWeight j+spinWeight (!c) b) <;>
      simp [expand,maskT,sourceWeight,H,h]
  · simp [expand]
  · simp only [expand,not_lt_of_ge (le_of_lt H),H,dite_false,dite_true,Pi.neg_apply,
      maskT,sourceWeight,add_comm (vectorWeight j) (vectorWeight i)]
    split <;>simp_all
theorem weight_link (c:Bool) (i j:Axis) (b:Ket) (H:active c i b=true):
    vectorWeight i+vectorWeight j+spinWeight (!c) (flip i b)=targetWeight c (j,b):=by
  unfold targetWeight
  rw [weight_step c i b H]
  ring
theorem C_mask (c:Bool) (t:Pair→S):
    C c (maskT P c t)=maskV P c (C c t):=by
  funext a b
  change (∑i,K c i (expand (maskT P c t) i a)) b=
    if P (targetWeight c (a,b)) then (∑i,K c i (expand t i a)) b else 0
  simp only [Finset.sum_apply]
  rw [show (if P (targetWeight c (a,b)) then ∑i:Axis,K c i (expand t i a) b else 0)=
      ∑i:Axis,if P (targetWeight c (a,b)) then K c i (expand t i a) b else 0 by
      by_cases J:P (targetWeight c (a,b)) <;>simp [J]]
  apply Finset.sum_congr rfl
  intro i _
  change (coefficient c i b:ℂ)*expand (maskT P c t) i a (flip i b)=
    if P (targetWeight c (a,b)) then (coefficient c i b:ℂ)*expand t i a (flip i b) else 0
  rw [masked_expand]
  cases H:active c i b
  · simp [coefficient_zero H]
  · rw [weight_link c i a b H]
    split <;>simp_all

abbrev Input (c:Bool):= {x:Pair×Ket // P (sourceWeight c x)}
abbrev Output (c:Bool):= {x:Axis×Ket // P (targetWeight c x)}
def extendT (c:Bool) (t:Input P c→ℂ):Pair→S:=
  fun ab b=>if h:P (sourceWeight c (ab,b)) then t ⟨(ab,b),h⟩ else 0
def extendV (c:Bool) (v:Output P c→ℂ):Axis→S:=
  fun a b=>if h:P (targetWeight c (a,b)) then v ⟨(a,b),h⟩ else 0
def restrictT (c:Bool) (t:Pair→S):Input P c→ℂ:=fun x=>t x.1.1 x.1.2
theorem extend_restrictT (c:Bool) (t:Pair→S):extendT P c (restrictT P c t)=maskT P c t:=by
  funext ab b
  by_cases h:P (sourceWeight c (ab,b)) <;> simp [extendT,restrictT,maskT,h]
def extendMap (c:Bool):(Input P c→ℂ)→ₗ[ℂ] (Pair→S) where
  toFun:=extendT P c
  map_add' t u:=by
    funext ab b
    by_cases h:P (sourceWeight c (ab,b)) <;> simp [extendT,h]
  map_smul' r t:=by
    funext ab b
    by_cases h:P (sourceWeight c (ab,b)) <;> simp [extendT,h,smul_eq_mul]
def restrictMap (c:Bool):(Axis→S)→ₗ[ℂ] (Output P c→ℂ) where
  toFun v x:=v x.1.1 x.1.2
  map_add' v w:=by rfl
  map_smul' r v:=by rfl
def reduced (c:Bool):(Input P c→ℂ)→ₗ[ℂ] (Output P c→ℂ):=
  (restrictMap P c).comp ((C c).comp (extendMap P c))
theorem reduced_surj (c:Bool):Function.Surjective (reduced P c):=by
  intro v
  rcases D4FluxRaritaNullContraction.surj c (extendV P c v) with ⟨t,H⟩
  refine ⟨restrictT P c t,?_⟩
  funext x
  change C c (extendT P c (restrictT P c t)) x.1.1 x.1.2=v x
  rw [extend_restrictT,C_mask,H]
  simp [maskV,extendV,x.2]
theorem rank_difference (c:Bool):
    Module.finrank ℂ (LinearMap.ker (reduced P c))+
      Fintype.card (Output P c)=Fintype.card (Input P c):=by
  have R:LinearMap.range (reduced P c)=⊤:=LinearMap.range_eq_top.mpr (reduced_surj P c)
  have H:=LinearMap.finrank_range_add_finrank_ker (reduced P c)
  rw [R,finrank_top] at H
  simpa [Module.finrank_pi,add_comm] using H
theorem rank_exact (c:Bool):
    Module.finrank ℂ (LinearMap.ker (reduced P c))=
      Fintype.card (Input P c)-Fintype.card (Output P c):=by
  have H:=rank_difference P c
  omega
end AdS4CFT3.D4FluxRaritaHopfSectorKernel
#print axioms AdS4CFT3.D4FluxRaritaHopfSectorKernel.rank_exact
