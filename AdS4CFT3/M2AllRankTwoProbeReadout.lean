import AdS4CFT3.M2AllRankLocalizedOrdered
/-! # Rank-two specialization of the *fully charged*, all-rank graph sum
This compares the two different combinatorial implementations: one
filters allowed Fin N colorings, the other represents each color with a
Bool and inserts the Kronecker deltas inside the perfect matching. At
N=2 one recovers the integrated FI polynomial with all angles, complex
spinors and matrix trace cycles preserved. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset M2FIRankTwo.Ordered
open M2FIRankTwoColorFlow (Word oriented)
open Oscillatory

def bitColor:Bool≃Fin 2 where
  toFun b:=if b then 1 else 0
  invFun i:=decide (i=1)
  left_inv b:=by cases b <;>decide
  right_inv i:=by fin_cases i <;>decide

def indexColor (n:ℕ):Word n≃Coloring 2 n:=Equiv.piCongrRight fun _=>bitColor

theorem index_orientation (x:Vec 2)(a b:Bool):
    forward x (bitColor a) (bitColor b)=oriented (Real.tanh (M2FIRankTwo.gap x)) a b:=by
  cases a <;>cases b <;>simp [forward,bitColor,oriented,M2FIRankTwo.gap,show (x 1-x 0)/2= -((x 0-x 1)/2) by ring] <;>ring

theorem index_kernel {r:ℕ}(x:Vec 2)(y:Fin r→Spinor)(s t:Fin r)(a b:Bool):
    kernel x y s t (bitColor a) (bitColor b)=covariance y s t a b (Real.tanh (M2FIRankTwo.gap x)):=by
  unfold kernel covariance;split_ifs <;>simp [index_orientation]

theorem checking_leaders_suffices {r n:ℕ}(S:TraceNetwork r n)(m:Sewing n)(u:Word n):
    validColors S m (indexColor n u) ↔ ∀i∈leaders m,compatible S u i (m.val i):=by
  have e(i:Fin n):((indexColor n u i=indexColor n u (S.loop (m.val i)))∧
      (indexColor n u (S.loop i)=indexColor n u (m.val i))) ↔ compatible S u i (m.val i):=by
    change ((bitColor (u i)=bitColor (u (S.loop (m.val i))))∧
      bitColor (u (S.loop i))=bitColor (u (m.val i))) ↔ _
    simp [compatible]
  constructor
  · intro h i _;exact (e i).mp (h i)
  · intro h i;apply (e i).mpr
    rcases (exactly_one_end m i).2 with l|l
    · exact h i l
    · obtain ⟨a,b⟩:=h (m.val i) l
      rw [m.property.1 i] at a b
      exact ⟨b.symm,a.symm⟩

theorem constrained_graph_equals_deltas {r n:ℕ}(S:TraceNetwork r n)(y:Fin r→Spinor)(m:Sewing n)
    (u:Word n)(x:Vec 2):
    (if validColors S m (indexColor n u) then topologicalGraph x S y m (indexColor n u) else 0)=
      ∏i∈leaders m,orderedContact S y u i (m.val i) (Real.tanh (M2FIRankTwo.gap x)):=by
  by_cases h:validColors S m (indexColor n u)
  · rw [if_pos h,topologicalGraph];apply prod_congr rfl;intro i hi
    rw [orderedContact,if_pos ((checking_leaders_suffices S m u).mp h i hi)]
    exact index_kernel x y _ _ _ _
  · rw [if_neg h];symm
    have fails:=not_forall.mp (fun q=>h ((checking_leaders_suffices S m u).mpr q))
    obtain ⟨i,e⟩:=fails
    obtain ⟨hi,excluded⟩:=Classical.not_imp.mp e
    exact prod_eq_zero hi (by simp [orderedContact,excluded])

theorem all_colorings_specialize {r n:ℕ}(S:TraceNetwork r n)(y:Fin r→Spinor)(x:Vec 2):
    fullOrdered x S y=fixedWick S y (Real.tanh (M2FIRankTwo.gap x)):=by
  unfold fullOrdered fixedWick;apply sum_congr rfl;intro m _
  rw [←Equiv.sum_comp (indexColor n)
    (fun v:Coloring 2 n=>if validColors S m v then topologicalGraph x S y m v else 0)]
  exact sum_congr rfl (fun u _=>constrained_graph_equals_deltas S y m u x)

theorem true_charged_two_color_readout {r n:ℕ}(S:TraceNetwork r n)(y:Fin r→Spinor)(φ:Fin r→ℝ)(ζ:ℝ):
    normalized ζ (fun x:Vec 2=>fullCharged x φ S y)=gapReadout ζ (fullKernel S y):=by
  simp only [all_closed_transport_drops,all_colorings_specialize]
  exact all_ordered_closed_sources S y ζ

#print axioms all_colorings_specialize
#print axioms true_charged_two_color_readout
end AdS4CFT3.M2AllRankOrdered
