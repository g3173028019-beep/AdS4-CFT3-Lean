import AdS4CFT3.M2AllRankProtectedAdjacentContact
/-!
# Exact contact sum for the original ordered localized trace networks

For arbitrary finite closed matrix traces, the complete adjacent
station exchange is the sum over nonempty marked cross-contractions.
Cut marks retain the original color constraints; their weights are
the constant symplectic contacts. Unmarked contractions are the true
ordered kernels in the exchanged network. Neither planar nor
large-N reduction is made.
-/
noncomputable section
open scoped Classical
open Finset MeasureTheory
open AdS4CFT3.M2FIRankTwo.Ordered
namespace AdS4CFT3.M2AllRankOrdered
variable {N r n:ℕ}

def markedGraph (x:Fin N→ℝ) (S:TraceNetwork r n) (y:Fin r→Spinor)
    (A B:Fin r) (m:Sewing n) (u:Coloring N n) (D:Finset (Fin n)):ℂ:=
  (∏i∈D,crossContact y A B (S.site i) (S.site (m.val i)))*
    ∏i∈leaders m\D,
      kernel x (exchangeSpinors A B y)
        (Equiv.swap A B (S.site i)) (Equiv.swap A B (S.site (m.val i)))
        (u i) (u (S.loop i))

lemma marked_empty (x:Fin N→ℝ) (S:TraceNetwork r n) (y:Fin r→Spinor)
    (A B:Fin r) (m:Sewing n) (u:Coloring N n):
    markedGraph x S y A B m u ∅=
      topologicalGraph x (exchangeNetwork A B S) (exchangeSpinors A B y) m u:=by
  simp [markedGraph,topologicalGraph,exchangeNetwork]

lemma marked_noncross_zero (x:Fin N→ℝ) (S:TraceNetwork r n) (y:Fin r→Spinor)
    (A B:Fin r) (m:Sewing n) (u:Coloring N n) (D:Finset (Fin n))
    (i:Fin n) (hi:i∈D)
    (H:¬((S.site i=A ∧ S.site (m.val i)=B) ∨
      (S.site i=B ∧ S.site (m.val i)=A))):
    markedGraph x S y A B m u D=0:=by
  have Z:crossContact y A B (S.site i) (S.site (m.val i))=0:=by
    simp [crossContact,H]
  unfold markedGraph
  rw [prod_eq_zero hi Z,zero_mul]

theorem actual_marked_graph_expansion (x:Fin N→ℝ) (S:TraceNetwork r n)
    (y:Fin r→Spinor) (A B:Fin r) (adj:B.val=A.val+1)
    (m:Sewing n) (u:Coloring N n):
    topologicalGraph x S y m u=
      ∑D∈(leaders m).powerset,markedGraph x S y A B m u D:=by
  unfold topologicalGraph
  simp_rw [actual_adjacent_kernel_contact x y A B _ _ adj]
  simp_rw [add_comm (kernel x _ _ _ _ _) (crossContact _ _ _ _ _)]
  exact Finset.prod_add _ _ _

def graphContactSum (x:Fin N→ℝ) (S:TraceNetwork r n) (y:Fin r→Spinor)
    (A B:Fin r) (m:Sewing n) (u:Coloring N n):ℂ:=
  ∑D∈(leaders m).powerset.erase ∅,markedGraph x S y A B m u D

theorem actual_graph_exchange (x:Fin N→ℝ) (S:TraceNetwork r n)
    (y:Fin r→Spinor) (A B:Fin r) (adj:B.val=A.val+1)
    (m:Sewing n) (u:Coloring N n):
    topologicalGraph x S y m u=
      topologicalGraph x (exchangeNetwork A B S) (exchangeSpinors A B y) m u+
        graphContactSum x S y A B m u:=by
  rw [actual_marked_graph_expansion x S y A B adj]
  unfold graphContactSum
  rw [←marked_empty]
  symm
  rw [add_comm]
  exact sum_erase_add _ _ (empty_mem_powerset _)

def actualContactSum (x:Fin N→ℝ) (S:TraceNetwork r n) (y:Fin r→Spinor)
    (A B:Fin r):ℂ:=
  ∑m:Sewing n,∑u:Coloring N n,if validColors S m u then
      graphContactSum x S y A B m u else 0

theorem actual_closed_network_exchange (x:Fin N→ℝ) (S:TraceNetwork r n)
    (y:Fin r→Spinor) (A B:Fin r) (adj:B.val=A.val+1):
    fullOrdered x S y=
      fullOrdered x (exchangeNetwork A B S) (exchangeSpinors A B y)+
        actualContactSum x S y A B:=by
  unfold fullOrdered actualContactSum
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro u _
  change (if validColors S m u then _ else 0)=
      (if validColors S m u then _ else 0)+(if validColors S m u then _ else 0)
  by_cases H:validColors S m u
  · simp only [H,ite_true]
    exact actual_graph_exchange x S y A B adj m u
  · simp only [H,ite_false,add_zero]

theorem marked_graph_tame (S:TraceNetwork r n) (y:Fin r→Spinor)
    (A B:Fin r) (m:Sewing n) (u:Coloring N n) (D:Finset (Fin n)):
    Tame (fun x=>markedGraph x S y A B m u D):=by
  apply Tame.mul (tame_const _)
  apply tame_prod
  intro i _
  exact kernel_bounded _ _ _ _ _

theorem actual_contact_sum_tame (S:TraceNetwork r n) (y:Fin r→Spinor)
    (A B:Fin r):Tame (fun x:Fin N→ℝ=>actualContactSum x S y A B):=by
  unfold actualContactSum
  apply tame_sum
  intro m _
  apply tame_sum
  intro u _
  by_cases H:validColors S m u
  · simp only [H,ite_true,graphContactSum]
    apply tame_sum
    intro D _
    exact marked_graph_tame S y A B m u D
  · simp only [H,ite_false]
    exact tame_const _

lemma actual_normalized_contact_add (ζ:ℝ) (F G:(Fin N→ℝ)→ℂ)
    (f:Tame (N:=N) F) (g:Tame G):
    normalized ζ (fun x=>F x+G x)=normalized ζ F+normalized ζ G:=by
  simp only [normalized,unnormalized,mul_add,integral_add (absolute_convergence ζ f)
    (absolute_convergence ζ g),add_div]

/-- The correction is integrated against the original physical Fermi
minor with the same real FI source and normalization, at arbitrary
finite rank. This identity does not require positivity of a
general nonextremal inserted observable. -/
theorem actual_localized_adjacent_exchange (ζ:ℝ) (S:TraceNetwork r n)
    (y:Fin r→Spinor) (A B:Fin r) (adj:B.val=A.val+1)
    (φ ψ:Fin r→ℝ):
    normalized ζ (fun x:Fin N→ℝ=>fullCharged x φ S y)-
      normalized ζ (fun x:Fin N→ℝ=>fullCharged x ψ
        (exchangeNetwork A B S) (exchangeSpinors A B y))=
        normalized ζ (fun x:Fin N→ℝ=>actualContactSum x S y A B):=by
  simp_rw [all_closed_transport_drops]
  rw [show (fun x:Fin N→ℝ=>fullOrdered x S y)=
      (fun x=>fullOrdered x (exchangeNetwork A B S) (exchangeSpinors A B y)+
        actualContactSum x S y A B) from funext (fun x=>actual_closed_network_exchange x S y A B adj)]
  rw [actual_normalized_contact_add ζ _ _ (wick_probe_tame _ _) (actual_contact_sum_tame _ _ _ _)]
  ring

end AdS4CFT3.M2AllRankOrdered
