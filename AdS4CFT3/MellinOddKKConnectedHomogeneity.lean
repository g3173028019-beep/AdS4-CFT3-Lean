import AdS4CFT3.MellinOddKKConnectedMomentCircuit
/-! # Radial degree and source locality of the connected 22pp invariant
Every block of a cumulant monomial carries its own radial order, and
their sum is exactly the order of the target. Thus multiplying each
raw moment by a charge raised to its own order scales the connected
readout exactly. No unmeasured higher primary appears in it.
-/
namespace AdS4CFT3.MellinOddKKConnectedHomogeneity
open MellinOddKKConnectedMomentCircuit (Term monomial expression terms conn small six exact_degrees)
def homogeneous (q:ℕ) (ts:List Term) : Prop := ∀v∈ts,v.2.sum=q
theorem grades : ∀q:Fin 7,homogeneous q (terms q) := by
  intro q;fin_cases q <;> norm_num [homogeneous,terms]
theorem monomial_scaled (x:ℝ) (m:ℕ→ℝ) (r:List ℕ) :
    monomial (fun i=>x^i*m i) r = x^r.sum*monomial m r := by
  induction r with
  | nil=>simp [monomial]
  | cons i r h=>simp only [monomial,List.sum_cons,pow_add,h];ring
theorem terms_scaled {q:ℕ} (x:ℝ) (m:ℕ→ℝ) (ts:List Term) (H:homogeneous q ts) :
    expression (fun i=>x^i*m i) ts=x^q*expression m ts := by
  induction ts with
  | nil=>simp [expression]
  | cons v ts ih=>
    rcases v with ⟨c,r⟩
    have deg:r.sum=q:=H ⟨c,r⟩ (by simp)
    have tail:=ih (fun u hu=>H u (List.mem_cons_of_mem _ hu))
    simp only [expression,monomial_scaled,deg,tail];ring
theorem scaling {q:ℕ} (d:q≤6) (x:ℝ) (m:ℕ→ℝ) :
    conn q (fun i=>x^i*m i)=x^q*conn q m :=
  terms_scaled x m _ (grades ⟨q,by omega⟩)
theorem monomial_congr {m v:ℕ→ℝ} (r:List ℕ) (H:∀i∈r,m i=v i) :
    monomial m r=monomial v r := by
  induction r with
  | nil=>rfl
  | cons i r ih=>
    rw [monomial,monomial,H i (by simp),ih (fun i h=>H i (List.mem_cons_of_mem _ h))]
theorem expr_congr {q:ℕ} {m v:ℕ→ℝ} (H:∀i,i≤q→m i=v i)
    (ts:List Term) (b:six q ts) : expression m ts=expression v ts := by
  induction ts with
  | nil=>rfl
  | cons u ts ih=>
    rcases u with ⟨c,r⟩
    simp only [expression]
    rw [monomial_congr r (fun i h=>H i (b (c,r) (by simp) i h)),
      ih (fun u h=>b u (List.mem_cons_of_mem _ h))]
theorem locality {q:ℕ} (d:q≤6) {m v:ℕ→ℝ} (H:∀i,i≤q→m i=v i) : conn q m=conn q v :=
  expr_congr H _ (exact_degrees ⟨q,by omega⟩)
end AdS4CFT3.MellinOddKKConnectedHomogeneity
