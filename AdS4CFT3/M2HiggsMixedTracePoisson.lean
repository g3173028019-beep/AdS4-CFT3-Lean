import AdS4CFT3.M2HiggsMixedTraceFiniteRank
import Mathlib.Algebra.MvPolynomial.PDeriv
/-! # Poisson multiplication of all mixed k=1 Higgs traces
On the labeled cover the two-form is the direct-sum symplectic form
of the N brane positions. The full kernel is delta_ij; quotienting
out the freely translating center replaces it by delta_ij−1/N.
The same-particle part joins two traces and the rank-one part splits
off their product. Neither term presupposes distinct eigenvalues. -/
noncomputable section
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}

def peel (side:Bool)(w:Weight):Weight:=if side then (w.1,w.2-1) else (w.1-1,w.2)
def multiplicity (side:Bool)(w:Weight):ℕ:=if side then w.2 else w.1

theorem particle_gradient (side:Bool)(i j:Fin N)(w:Weight):
    pderiv (i,side) (particle j w)=
      if i=j then ((multiplicity side w:ℕ):Functions N)*particle j (peel side w) else 0:=by
  by_cases ij:i=j
  · subst j;cases side <;>simp [particle,multiplicity,peel,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply] <;>ring
  · have ji:j≠i:=Ne.symm ij
    cases side <;>simp [particle,multiplicity,peel,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,ij,ji]

theorem diagonal_gradient (side:Bool)(i:Fin N)(w:Weight):
    pderiv (i,side) (mixedTrace N w)=
      ((multiplicity side w:ℕ):Functions N)*particle i (peel side w):=by
  rw [mixedTrace,map_sum];simp only [particle_gradient];simp

def halfBracket (ρ:Functions N)(P Q:Functions N):Functions N:=
  (∑i:Fin N,pderiv (i,false) P*pderiv (i,true) Q)-
    ρ*(∑i:Fin N,pderiv (i,false) P)*(∑j:Fin N,pderiv (j,true) Q)

def braneBracket (h ρ:Functions N)(P Q:Functions N):Functions N:=
  h*(halfBracket ρ P Q-halfBracket ρ Q P)

theorem joined_sum (A B:Weight)(c d:Functions N):
    (∑i:Fin N,(c*particle i A)*(d*particle i B))=(c*d)*mixedTrace N (A+B):=by
  rw [mixedTrace,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  rw [join_weight];ring

def traceJoin (ρ:Functions N)(A B:Weight):Functions N:=
  mixedTrace N (A+B)-ρ*mixedTrace N A*mixedTrace N B

theorem oriented_join (ρ:Functions N)(a b:Weight):
    halfBracket ρ (mixedTrace N a) (mixedTrace N b)=
      ((a.1:Functions N)*(b.2:Functions N))*traceJoin ρ (peel false a) (peel true b):=by
  unfold halfBracket traceJoin
  simp only [diagonal_gradient,multiplicity,Bool.false_eq_true,if_false,if_true,joined_sum,←Finset.mul_sum]
  unfold mixedTrace;ring

/-- All four exponents may vanish. Subtractions in peel saturate at
zero, but their coefficients are then zero, so no Laurent generator
or negative-power convention enters the result. -/
theorem all_mixed_trace_brackets (h ρ:Functions N)(a b:Weight):
    braneBracket h ρ (mixedTrace N a) (mixedTrace N b)=h*(
      ((a.1:Functions N)*(b.2:Functions N))*traceJoin ρ (peel false a) (peel true b)-
      ((b.1:Functions N)*(a.2:Functions N))*traceJoin ρ (peel false b) (peel true a)):=by
  rw [braneBracket,oriented_join,oriented_join]

theorem standard_necklace (h:Functions N)(a b:Weight)
    (x:0<a.1)(y:0<a.2)(s:0<b.1)(t:0<b.2):
    braneBracket h 0 (mixedTrace N a) (mixedTrace N b)=
    h*((a.1:Functions N)*b.2-(b.1:Functions N)*a.2)*
      mixedTrace N (a.1+b.1-1,a.2+b.2-1):=by
  have w1:peel false a+peel true b=(a.1+b.1-1,a.2+b.2-1):=by
    apply Prod.ext <;>simp [peel] <;>omega
  have w2:peel false b+peel true a=(a.1+b.1-1,a.2+b.2-1):=by
    apply Prod.ext <;>simp [peel] <;>omega
  rw [all_mixed_trace_brackets];simp only [traceJoin,w1,w2,zero_mul,sub_zero];ring

theorem bracket_of_generators_is_invariant (h ρ:ℂ)(a b:Weight):
    braneBracket (C h) (C ρ) (mixedTrace N a) (mixedTrace N b)∈invariantRing N:=by
  let S:=invariantRing N
  have mem(z:Weight):mixedTrace N z∈S:=invariant_single_trace N z
  have joinMem(u v:Weight):traceJoin (C ρ) u v∈S:=
    S.sub_mem (mem _) (S.mul_mem (S.mul_mem (S.algebraMap_mem ρ) (mem u)) (mem v))
  rw [all_mixed_trace_brackets]
  exact S.mul_mem (S.algebraMap_mem h) (S.sub_mem
    (S.mul_mem (S.mul_mem (S.natCast_mem _) (S.natCast_mem _)) (joinMem _ _))
    (S.mul_mem (S.mul_mem (S.natCast_mem _) (S.natCast_mem _)) (joinMem _ _)))

#print axioms all_mixed_trace_brackets
#print axioms standard_necklace
#print axioms bracket_of_generators_is_invariant
end AdS4CFT3.M2HiggsMixedTrace

