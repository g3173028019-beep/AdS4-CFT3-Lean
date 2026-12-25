import AdS4CFT3.CP2FormBasis
/-! Exact Hodge spectrum of the CP² (1,0) sector, with no finite
continuous or residual spectrum and compact off-spectrum inverse.
All labels have strictly positive multiplicity and the two series interlace. -/
noncomputable section
namespace AdS4CFT3.CP2FormResolvent
open CP2FormHilbert CP2FormBand CP2FormBasis HilbertResolvent
def finiteLevels (N:ℕ):Finset Ix:=((Finset.range N).disjSum (Finset.range N)).sigma fun _=>Finset.univ
def deg:Label→ℕ:=Sum.elim id id
theorem finite_iff (N:ℕ) (i:Ix):i∈finiteLevels N↔deg i.1<N:=by
 rcases i with ⟨l,i⟩;cases l <;> simp [finiteLevels,deg]
theorem escapes:Escapes lam:=by
 intro a;obtain ⟨N,hN⟩:=exists_nat_gt a;refine ⟨finiteLevels N,?_⟩
 rintro ⟨l,i⟩ H;have hn:=le_of_not_gt (mt (finite_iff N ⟨l,i⟩).mpr H)
 have e:(N:ℝ)≤deg l:=by exact_mod_cast hn
 cases l with
 | inl m=>change (N:ℝ)≤m at e;change _≤4*((m:ℝ)+1)*(m+3)
          nlinarith [sq_nonneg (m:ℝ),Nat.cast_nonneg (α:=ℝ) m]
 | inr m=>change (N:ℝ)≤m at e;change _≤4*((m:ℝ)+2)*(m+3)
          nlinarith [sq_nonneg (m:ℝ),Nat.cast_nonneg (α:=ℝ) m]
theorem positive (l:Label):0<count l:=by
 cases l with
 | inl m=>change 0<Module.finrank ℂ (H (m+1) (m+1));rw [CP2FormCount.neutral];positivity
 | inr j=>
   change 0<Module.finrank ℂ (H j (j+3))
   have h:=CP2FormCount.primitive j;have z:0<(j+1)*(j+4)*(2*j+5):=by positivity
   omega
theorem misses (z:ℂ):(¬∃l:Label,z=(band l:ℂ))↔∀i:Ix,(lam i:ℂ)≠z:=by
 constructor
 · intro h i e;exact h ⟨i.1,e.symm⟩
 · rintro h ⟨l,e⟩;exact h ⟨l,⟨0,positive l⟩⟩ e.symm
theorem full (z:ℂ):¬Regular hodge z↔∃l:Label,z=(band l:ℂ):=by
 have h:Regular hodge z↔¬∃l:Label,z=(band l:ℂ):=(regular_iff basis lam z escapes).trans (misses z).symm
 exact (not_congr h).trans not_not
theorem compact (z:ℂ) (hz:¬∃l:Label,z=(band l:ℂ)):
 ∃R:F→L[ℂ]F,Resolves hodge z R ∧ IsCompactOperator R:=compact_resolvent basis lam z escapes ((misses z).mp hz)
theorem interlace (m:ℕ):band (.inl m)<band (.inr m) ∧ band (.inr m)<band (.inl (m+1)):=by
 simp [band];constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) m]
theorem injective_band:Function.Injective band:=by
 have Mono:StrictMono (fun m:ℕ=>band (.inl m)):=strictMono_nat_of_lt_succ (fun m=>lt_trans (interlace m).1 (interlace m).2)
 have Mono':StrictMono (fun m:ℕ=>band (.inr m)):=strictMono_nat_of_lt_succ (fun m=>lt_trans (interlace m).2 (interlace (m+1)).1)
 have dis (a b:ℕ):band (.inl a)≠band (.inr b):=by
  rcases le_or_gt a b with H|H
  · exact (lt_of_le_of_lt (Mono.monotone H) (interlace b).1).ne
  · exact (lt_of_lt_of_le (interlace b).2 (Mono.monotone (show b+1≤a by omega))).ne'
 rintro (a|a) (b|b) H
 · exact congrArg Sum.inl (Mono.injective H)
 · exact (dis a b H).elim
 · exact (dis b a H.symm).elim
 · exact congrArg Sum.inr (Mono'.injective H)
end AdS4CFT3.CP2FormResolvent
#print axioms AdS4CFT3.CP2FormResolvent.full
#print axioms AdS4CFT3.CP2FormResolvent.compact
