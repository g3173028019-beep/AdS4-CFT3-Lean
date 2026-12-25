import AdS4CFT3.LensDiracSpectrum
import AdS4CFT3.SignedResolvent
/-! No residual or continuous spectrum is concealed by the computed
smooth towers. Their two-sided Dirac resolvent is compact, and their
geometric graph pairs are an actual graph-norm core. -/
noncomputable section
namespace AdS4CFT3.LensDiracResolvent
open LensSpinorBlocks LensDiracBasis LensDiracSpectrum LensSpinorL2 SpinorEigenDensity HilbertResolvent
open scoped LinearPMap
variable (k:ℕ) [NeZero k] (t:ℤ)

def finiteLevels (N:ℕ):Finset (Index k t):=((Finset.range N)×ˢ(Finset.univ:Finset Bool)).sigma (fun l=>Finset.univ)
theorem mem_finite (N:ℕ) (i:Index k t):i∈finiteLevels k t N↔i.1.1<N:=by simp [finiteLevels]

theorem abs_frequency {R:ℝ} (hr:0<R) (l:Label):|frequency R l|=((l.1:ℝ)+7/2)/R:=by
  rcases l with ⟨d,b⟩;cases b <;> simp only [frequency,Bool.false_eq_true,if_false,if_true,abs_div,abs_neg,abs_of_pos hr,
    abs_of_pos (show 0<(d:ℝ)+7/2 by positivity)]

theorem escapes {R:ℝ} (hr:0<R):Escapes (fun i:Index k t=>|frequency R i.1|):=by
  intro a;obtain ⟨N,hN⟩:=exists_nat_gt (a*R);refine ⟨finiteLevels k t N,?_⟩;intro i hi
  have hn:N ≤ i.1.1:=le_of_not_gt (mt (mem_finite k t N i).mpr hi)
  have hn':(N:ℝ) ≤ i.1.1:=by exact_mod_cast hn
  change a ≤ |frequency R i.1|;rw [abs_frequency hr,le_div_iff₀ hr];linarith

def Allowed (R:ℝ) (z:ℂ):Prop:=∃l:Label,0<count k t l ∧ z=(frequency R l:ℂ)
theorem not_allowed (R:ℝ) (z:ℂ):¬Allowed k t R z↔∀i:Index k t,(frequency R i.1:ℂ)≠z:=by
  constructor
  · intro h i eq;exact h ⟨i.1,Nat.zero_lt_of_lt i.2.isLt,eq.symm⟩
  · rintro h ⟨l,hl,eq⟩;exact h ⟨l,⟨0,hl⟩⟩ eq.symm

theorem full_spectrum {R:ℝ} (hr:0<R) (z:ℂ):¬Regular (op k t R) z↔Allowed k t R z:=by
  have h:Regular (op k t R) z↔¬Allowed k t R z:=(SignedResolvent.regular_iff _ _ _ (escapes k t hr)).trans (not_allowed k t R z).symm
  exact (not_congr h).trans not_not

theorem compact_resolvent {R:ℝ} (hr:0<R) (z:ℂ) (hn:¬Allowed k t R z):
    ∃T:E k t→L[ℂ]E k t,Resolves (op k t R) z T∧IsCompactOperator T:=
  SignedResolvent.compact _ _ _ (escapes k t hr) ((not_allowed k t R z).mp hn)

def smoothPairs (R:ℝ):Submodule ℂ (E k t×E k t):=Submodule.span ℂ {p|∃(l:Label) (F:Modes k t l.1 l.2),p=(place k t l F,(frequency R l:ℂ) • place k t l F)}
theorem graph_core (R:ℝ):(op k t R).graph=(smoothPairs k t R).topologicalClosure:=by
  apply le_antisymm
  · rw [basis_graph];apply Submodule.topologicalClosure_mono;apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩;change (basis k t i,(frequency R i.1:ℂ) • basis k t i)∈smoothPairs k t R
    rw [basis_at];obtain ⟨F,e⟩:unit k t i∈block k t i.1:=(orthobasis k t i.1 i.2).property
    exact Submodule.subset_span ⟨i.1,F,by rw [e]⟩
  · apply (smoothPairs k t R).topologicalClosure_minimal
    · apply Submodule.span_le.mpr;rintro _ ⟨l,F,rfl⟩;exact contains k t R l ⟨F,rfl⟩
    · rw [basis_graph];exact Submodule.isClosed_topologicalClosure _

end AdS4CFT3.LensDiracResolvent
#print axioms AdS4CFT3.LensDiracResolvent.full_spectrum
#print axioms AdS4CFT3.LensDiracResolvent.compact_resolvent
#print axioms AdS4CFT3.LensDiracResolvent.graph_core
