import AdS4CFT3.MellinEvenKKAllBarnes
/-! # Finite-twist reconstruction and two independent 11D Wilson sum rules

At fixed external KK charge the unknown curvature pieces have s-degrees two
and four. Third and fifth forward differences of the actual normalized lower
Barnes integrals independently return the physical degree-seven flat coefficient.
With a common symbol, three spin-2 and five spin-0 measurements suffice above
any chosen base twist to reconstruct all later lower raw projections. -/
namespace AdS4CFT3.MellinEvenKKWilsonSum
open Finset MellinD6MixedWard MellinEvenKKWard MellinEvenKKTomography MellinEvenKKAllShell MellinEvenKKAllBarnes
noncomputable section
def D₃ (f:ℕ→ℂ)(m:ℕ):=f (m+3)-3*f (m+2)+3*f (m+1)-f m
def D₅ (f:ℕ→ℂ)(m:ℕ):=f (m+5)-5*f (m+4)+10*f (m+3)-10*f (m+2)+5*f (m+1)-f m
theorem third {k:ℕ}{M:Amp}(F:FlatLocal k M)(C:Contact k M)(m:ℕ):
    D₃ (fun i=>rec₄ k i M) m= -1024*F.g:=by
  have e (i:ℕ):rec₄ k i M=q₄ F.g F.a (p i):=(recover F C i).1
  norm_num only [D₃,e,q₄,coef,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,Nat.reduceAdd,p]
  push_cast;ring
theorem fifth {k:ℕ}{M:Amp}(F:FlatLocal k M)(C:Contact k M)(m:ℕ):
    D₅ (fun i=>rec₂ k i M) m=20480/3*F.g:=by
  have e (i:ℕ):rec₂ k i M=q₂ F.g F.a (p i):=(recover F C i).2
  norm_num only [D₅,e,q₂,coef,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,Nat.reduceAdd,p]
  push_cast;ring
theorem sum_rule {k:ℕ}{M:Amp}(F:FlatLocal k M)(C:Contact k M)(m:ℕ):
    20*D₃ (fun i=>rec₄ k i M) m+3*D₅ (fun i=>rec₂ k i M) m=0:=by
  rw [third F C,fifth F C];ring
theorem wilson {k:ℕ}{M:Amp}(F:FlatLocal k M)(C:Contact k M)(m:ℕ):
    F.g= -D₃ (fun i=>rec₄ k i M) m/1024:=by rw [third F C];ring
theorem rigidity₃ (f g:ℕ→ℂ)(base:∀i,i<3→f i=g i)(h:∀i,D₃ f i=D₃ g i):∀i,f i=g i:=by
  intro i;induction i using Nat.strong_induction_on with
  | ind i ih=>
    by_cases b:i<3
    · exact base i b
    obtain ⟨t,rfl⟩:∃t,i=t+3:=⟨i-3,by omega⟩
    have e:=h t;rw [D₃,D₃,ih t (by omega),ih (t+1) (by omega),ih (t+2) (by omega)] at e
    linear_combination e
theorem rigidity₅ (f g:ℕ→ℂ)(base:∀i,i<5→f i=g i)(h:∀i,D₅ f i=D₅ g i):∀i,f i=g i:=by
  intro i;induction i using Nat.strong_induction_on with
  | ind i ih=>
    by_cases b:i<5
    · exact base i b
    obtain ⟨t,rfl⟩:∃t,i=t+5:=⟨i-5,by omega⟩
    have e:=h t;rw [D₅,D₅,ih t (by omega),ih (t+1) (by omega),ih (t+2) (by omega),ih (t+3) (by omega),ih (t+4) (by omega)] at e
    linear_combination e
theorem finite {k:ℕ}{M N:Amp}(F:FlatLocal k M)(G:FlatLocal k N)(C:Contact k M)(E:Contact k N)
    (g:F.g=G.g)(b:ℕ)(m₂:∀i,i<3→measuredAt k (b+i) 2 M=measuredAt k (b+i) 2 N)
    (m₀:∀i,i<5→measuredAt k (b+i) 0 M=measuredAt k (b+i) 0 N)(i:ℕ):
    measuredAt k (b+i) 2 M=measuredAt k (b+i) 2 N ∧ measuredAt k (b+i) 0 M=measuredAt k (b+i) 0 N:=by
  have t (l:ℕ):rec₄ k (b+l) M=rec₄ k (b+l) N:=by
    apply rigidity₃ (fun i=>rec₄ k (b+i) M) (fun i=>rec₄ k (b+i) N) _ _ l
    · intro i hi;unfold rec₄;rw [m₂ i hi]
    · intro i
      have z: D₃ (fun u=>rec₄ k u M) (b+i)=D₃ (fun u=>rec₄ k u N) (b+i):=by rw [third F C,third G E,g]
      simpa only [D₃,Nat.add_assoc] using z
  have u (l:ℕ):rec₂ k (b+l) M=rec₂ k (b+l) N:=by
    apply rigidity₅ (fun i=>rec₂ k (b+i) M) (fun i=>rec₂ k (b+i) N) _ _ l
    · intro i hi;unfold rec₂;rw [m₀ i hi,t]
    · intro i
      have z:D₅ (fun u=>rec₂ k u M) (b+i)=D₅ (fun u=>rec₂ k u N) (b+i):=by rw [fifth F C,fifth G E,g]
      simpa only [D₅,Nat.add_assoc] using z
  have four: q₄ F.g F.a (p (b+i))=q₄ G.g G.a (p (b+i)):=by rw [←(recover F C _).1,←(recover G E _).1,t]
  have two: q₂ F.g F.a (p (b+i))=q₂ G.g G.a (p (b+i)):=by rw [←(recover F C _).2,←(recover G E _).2,u]
  exact ⟨by rw [(low F C _).2,(low G E _).2,four],by rw [(low F C _).1,(low G E _).1,two,four]⟩
#print axioms sum_rule
#print axioms finite
end
end AdS4CFT3.MellinEvenKKWilsonSum
