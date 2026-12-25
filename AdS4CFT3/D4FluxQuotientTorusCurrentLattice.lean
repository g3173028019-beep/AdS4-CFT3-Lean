import AdS4CFT3.D4FluxTopologicalCurrentDictionary

/-! # Global form of the Cartan current lattice on S⁷/μₖ

A closed 2π orbit lifts to four angles which, at its endpoint, are
equal modulo a common kth root of unity. In units of 1/k turns its
velocity vector therefore has integer entries all congruent modulo k.
We prove the resulting dual character lattice, including the integral
mixed pairing, the exact redundancy in the description by a deck
rotation and four whole windings, and the charge detected by the
primitive Hopf loop. In particular the lattice is not the direct product
of k independent U(1) copies. -/
namespace AdS4CFT3.D4FluxQuotientTorusCurrentLattice
open D4FluxTopologicalCurrentDictionary (permitted unitCharge)
abbrev Row:=Fin 4→ℤ
def dot (w u:Row):ℤ:=∑i,w i*u i
def total (w:Row):ℤ:=∑i,w i
def numerator (k:ℕ) (n:Row) (m:ℤ):Row:=fun i=>(k:ℤ)*n i+m
/-- The difference of any two lifted endpoint angles is a full turn. -/
def closed (k:ℕ) (u:Row):Prop:=∀i j,(k:ℤ)∣u i-u j
theorem admitted (k:ℕ) (n:Row) (m:ℤ):closed k (numerator k n m):=by
  intro i j;refine ⟨n i-n j,?_⟩;unfold numerator;ring
theorem deck_form (k:ℕ) (u:Row):closed k u ↔ ∃(n:Row)(m:ℤ),u=numerator k n m :=by
  constructor
  · intro h
    choose n e using fun i=>h i 0
    refine ⟨n,u 0,?_⟩;funext i;unfold numerator;have he:=e i;omega
  · rintro ⟨n,m,rfl⟩;exact admitted k n m
/-- Changing the chosen lift can only transfer a common whole turn
between the winding vector and the deck endpoint. -/
theorem same {k:ℕ} (K:0<k) (n t:Row) (m p:ℤ):
    numerator k n m=numerator k t p ↔∃a:ℤ,(∀i,n i=t i+a) ∧ p=m+k*a :=by
  have kn:(k:ℤ)≠0:=by exact_mod_cast K.ne'
  constructor
  · intro h
    have e (i:Fin 4):(k:ℤ)*n i+m=(k:ℤ)*t i+p:=congrFun h i
    refine ⟨n 0-t 0,fun i=>?_,by linear_combination -(e 0)⟩
    apply mul_left_cancel₀ kn;linear_combination e i-e 0
  · rintro ⟨a,h,rfl⟩;funext i;unfold numerator;rw [h];ring
theorem pairing (k:ℕ) (w n:Row) (m:ℤ):
    dot w (numerator k n m)=(k:ℤ)*dot w n+m*total w :=by
  unfold dot numerator total;rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;ring
/-- Pairing with *every* physical cocharacter is integral iff the
total upstairs weight vanishes on the common Z_k center. -/
theorem dual (k:ℕ) (w:Row):
    (∀u:Row,closed k u→(k:ℤ)∣dot w u) ↔ permitted k (total w) :=by
  constructor
  · intro h;have e:=h (numerator k 0 1) (admitted k 0 1)
    rw [pairing] at e;simpa [dot,permitted] using e
  · intro h u U;obtain ⟨n,m,rfl⟩:=(deck_form k u).mp U;rcases h with ⟨q,H⟩
    refine ⟨dot w n+m*q,?_⟩;rw [pairing,H];ring
/-- Real charge on a mixed closed orbit: no fractional value remains
on a physical wave. In particular a primitive Hopf winding has
magnetic charge sum(w)/k. -/
theorem unit_pair (k:ℕ) (K:0<k) (w n:Row) (m:ℤ) (H:permitted k (total w)):
    dot w (numerator k n m)/(k:ℤ)=dot w n+m*unitCharge k (total w) :=by
  have kn:(k:ℤ)≠0:=by exact_mod_cast K.ne'
  rw [pairing]
  have e:=D4FluxTopologicalCurrentDictionary.reconstruction k (total w) H
  have v:(k:ℤ)*dot w n+m*total w=(dot w n+m*unitCharge k (total w))*k:=by
    calc _=(k:ℤ)*dot w n+m*((k:ℤ)*unitCharge k (total w)):=congrArg (fun z=>(k:ℤ)*dot w n+m*z) e
         _=_:=by ring
  rw [v,Int.mul_ediv_cancel _ kn]
end AdS4CFT3.D4FluxQuotientTorusCurrentLattice
#print axioms AdS4CFT3.D4FluxQuotientTorusCurrentLattice.dual
