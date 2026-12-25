import AdS4CFT3.EdgeBirthdayReference
/-! # Only linearly many links can share an endpoint of a fixed link -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Birthday
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter Edge.Virial
open scoped Topology
def touches {n:ℕ}(e d:Link n):Prop:=d.1=e.1 ∨ d.2=e.1 ∨ d.1=e.2 ∨ d.2=e.2
instance {n:ℕ}(e d:Link n):Decidable (touches e d):=by unfold touches;infer_instance
def near {n:ℕ}(e:Link n)(s:Finset (Link n)):=s.filter (touches e)
def far {n:ℕ}(e:Link n)(s:Finset (Link n)):=s.filter fun d=>¬touches e d
def incident {n:ℕ}(i:Fin n):Finset (Link n):=(Finset.univ.image fun j=>(i,j)) ∪ (Finset.univ.image fun j=>(j,i))
lemma incident_card {n:ℕ}(i:Fin n):(incident i).card≤2*n:=by
  unfold incident;apply (Finset.card_union_le _ _).trans
  have h1:(Finset.univ.image (fun j:Fin n=>(i,j))).card≤n:=by simpa using (Finset.card_image_le (s:=Finset.univ) (f:=fun j:Fin n=>(i,j)))
  have h2:(Finset.univ.image (fun j:Fin n=>(j,i))).card≤n:=by simpa using (Finset.card_image_le (s:=Finset.univ) (f:=fun j:Fin n=>(j,i)))
  omega
lemma near_card {n:ℕ}(e:Link n)(s:Finset (Link n)):(near e s).card≤4*n:=by
  have hh:near e s⊆incident e.1 ∪ incident e.2:=by
    intro d hd;obtain ⟨u,v⟩:=d
    have ht:touches e (u,v):=(Finset.mem_filter.mp hd).2
    rcases ht with h|h|h|h <;> dsimp only at h <;> subst_vars <;> simp [incident]
  have h:=(Finset.card_le_card hh).trans (Finset.card_union_le _ _)
  have h1:=incident_card e.1;have h2:=incident_card e.2;omega
def K {n:ℕ}(k a T:ℝ)(s:Finset (Link n))(x:Vec n):=∏e∈s,(1-val k a T e x)
lemma K_bounds {n:ℕ}(k a T:ℝ)(s:Finset (Link n))(x:Vec n):0≤K k a T s x ∧ K k a T s x≤1:=by
  refine ⟨Finset.prod_nonneg (fun e _=>sub_nonneg.mpr (edge_range k a T e.1 e.2 x).2),?_⟩
  apply Finset.prod_le_one₀;exact fun e _=>sub_nonneg.mpr (edge_range k a T e.1 e.2 x).2
  exact fun e _=>sub_le_self _ (edge_range k a T e.1 e.2 x).1
lemma K_cont {n:ℕ}(k a T:ℝ)(s:Finset (Link n)):Continuous (K k a T s):=by
  unfold K;exact continuous_finsetProd _ (fun e _=>continuous_const.sub (edge_cont ..))
lemma K_int {n:ℕ}(k a:ℝ){T:ℝ}(hT:1≤T)(s:Finset (Link n)):Integrable (K k a T s) (law n T):=by
  letI:=probability n hT;apply (integrable_const (μ:=law n T) (1:ℝ)).mono' (K_cont ..).aestronglyMeasurable
  exact .of_forall fun x=>by rw [Real.norm_of_nonneg (K_bounds ..).1];exact (K_bounds ..).2
lemma K_far {n:ℕ}(k a T:ℝ)(e:Link n)(s:Finset (Link n)): Avoid e.1 e.2 (K k a T (far e s)):=by
  intro x y hxy;apply Finset.prod_congr rfl;intro d hd
  have ht:¬touches e d:=(Finset.mem_filter.mp hd).2
  have h1:=hxy d.1 (fun h=>ht (.inl h)) (fun h=>ht (.inr (.inr (.inl h))))
  have h2:=hxy d.2 (fun h=>ht (.inr (.inl h))) (fun h=>ht (.inr (.inr (.inr h))))
  unfold val edgeF;rw [h1,h2]
lemma difference {n:ℕ}(k a T:ℝ)(e:Link n)(s:Finset (Link n))(x:Vec n):
    0≤K k a T (far e s) x-K k a T s x ∧ K k a T (far e s) x-K k a T s x≤∑d∈near e s,val k a T d x:=by
  have h:K k a T s x=K k a T (far e s) x*K k a T (near e s) x:=(Finset.prod_filter_not_mul_prod_filter s (touches e) (fun d=>1-val k a T d x)).symm
  have hn:=union_bound (near e s) (fun d=>val k a T d x) (fun d _=>edge_range ..)
  have he:K k a T (far e s) x-K k a T s x=K k a T (far e s) x*(1-K k a T (near e s) x):=by rw [h];ring
  rw [he];refine ⟨mul_nonneg (K_bounds ..).1 hn.1,?_⟩
  exact (mul_le_of_le_one_left hn.1 (K_bounds ..).2).trans hn.2
end AdS4CFT3.MassGas.Edge.Birthday
