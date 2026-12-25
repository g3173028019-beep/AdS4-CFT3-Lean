import AdS4CFT3.MellinEvenKKOPE
/-! # Full KK tower of the R⁴ tree: only spin-zero weighted insertion

Its independently normalized universal flat tensor is (tu x+st y+su z)²;
the curvature remainder has total degree ≤3. Bose removes odd powers of v,
leaving an angular quadratic at all energies for every p, including p=2.
The physical OPE input is the same as for D⁶R⁴; subtract all descendants. -/
namespace AdS4CFT3.MellinEvenKKR4OPE
open Finset Polynomial MellinWard MellinR4Vertex MellinD6MixedWard MellinEvenKKWard
open MellinEvenKKOPE MellinEvenKKPolyBarnes
noncomputable section
def center (b:ℕ)(s:ℂ):=(p b+2-s)/2
def raw (b:ℕ)(M:Amp)(s v:ℂ):=MellinRCurrent.R (M s (center b s+2*v))
def square (s t u:ℂ):Quad ℂ:=⟨(t*u)^2,2*t*u*s*t,2*t*u*s*u,(s*t)^2,2*s*t*s*u,(s*u)^2⟩
theorem symbol (s v:ℂ):MellinRCurrent.R (square s (-s/2+2*v) (-s/2-2*v))= -s^4/9+(16/3)*s^2*v^2:=by
  unfold MellinRCurrent.R square;ring
def coef (a:ℕ→ℕ→ℂ)(s:ℂ)(j:ℕ):ℂ:=∑i∈range (4-j),a i j*s^i
structure Vertex (b:ℕ)(M:Amp) where
  g:ℂ
  a:ℕ→ℕ→ℂ
  value:∀s v,raw b M s v=g*MellinRCurrent.R (square s (-s/2+2*v) (-s/2-2*v))+∑j∈range 4,coef a s j*v^j
  bose:∀s t,M s (p b+2-s-t)=swap (M s t)
def pol {b:ℕ}{M:Amp}(F:Vertex b M)(s:ℂ):ℂ[X]:=C (coef F.a s 0-F.g*s^4/9)+C (coef F.a s 2+16/3*F.g*s^2)*X^2
theorem shape {b:ℕ}{M:Amp}(F:Vertex b M)(s v:ℂ):raw b M s v=(pol F s).eval v:=by
  have e:raw b M s (-v)=raw b M s v:=by
    rw [raw,show center b s+2*(-v)=p b+2-s-(center b s+2*v) by unfold center;ring,F.bose,raw]
    simp only [MellinRCurrent.R,swap];ring
  have x:=F.value s v;have y:=F.value s (-v);rw [e] at y
  linear_combination (norm:=(norm_num only [pol,symbol,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,
    eval_add,eval_C,eval_mul,eval_pow,eval_X] <;>ring)) (x+y)/2
theorem deg {b:ℕ}{M:Amp}(F:Vertex b M)(s:ℂ):(pol F s).natDegree≤2:=by unfold pol;compute_degree
/-- A common induction works at every proposed spin boundary. It needs
the raw cutoff and the actual descendant-degree/collinear identities; no
averaged or individual high-spin OPE coefficient is assumed zero. -/
theorem filtered {b J:ℕ}{A:ℕ→ℕ→ℂ}(E:Expansion b A)(zero:∀t i,J < i→A t i=0):∀n i,J < i→E.a n i=0:=by
  intro n;induction n using Nat.strong_induction_on with
  | ind n ih=>
    intro i hi
    have q (t:ℕ)(ht:t<n):∑'l:ℕ,E.a t l*projection (b+n) (2*i+2) (residue E.w (b+t) (b+n) (2*l))=0:=by
      have f (l:ℕ):E.a t l*projection (b+n) (2*i+2) (residue E.w (b+t) (b+n) (2*l))=0:=by
        by_cases e:J < l
        · rw [ih t ht l e,zero_mul]
        · rw [annihilate _ _ _ ((bound ..).trans_lt (by omega)),mul_zero]
      simp only [f,tsum_zero]
    have r:=E.row n i
    rw [zero n i hi,MellinEvenKKOPE.diag,sum_eq_zero (by intro t ht;exact q t (mem_range.mp ht)),add_zero] at r
    exact (mul_eq_zero.mp r.symm).resolve_left (by exact_mod_cast (lead_pos (b+n) (2*i)).ne')
def logAt {b:ℕ}{M:Amp}(F:Vertex b M)(n i:ℕ):ℂ:=
  -MellinEvenKKPole.weight b (b+n)/4*projection (b+n) (2*i+2) (pol F (p (b+n)))
theorem cutoff {b:ℕ}{M:Amp}(F:Vertex b M)(E:Expansion b (logAt F))(n i:ℕ)(hi:0 < i):E.a n i=0:=by
  apply filtered E _ n i hi
  intro t j hj;rw [logAt,annihilate _ _ _ ((deg ..).trans_lt (by omega)),mul_zero]
#print axioms shape
#print axioms cutoff
end
end AdS4CFT3.MellinEvenKKR4OPE
