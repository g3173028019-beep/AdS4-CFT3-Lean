import AdS4CFT3.M2HiggsMixedTraceOrbit
import Mathlib.Algebra.MvPolynomial.Rename
/-! # The complete simultaneous-Weyl invariant ring on Sym^N(C²)
All polynomials, not just products of named same-polarization traces,
are treated. A monomial orbit is the distinct-slot sum with N slots;
zero rows and stabilizers simply repeat terms. Reynolds averaging in
characteristic zero then recovers exactly the physical invariant ring. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}

def relabel (g:Equiv.Perm (Fin N))(c:Coordinate N):Coordinate N:=(g c.1,c.2)
def action (g:Equiv.Perm (Fin N)):Functions N→ₐ[ℂ] Functions N:=rename (relabel g)
def invariantRing (N:ℕ):Subalgebra ℂ (Functions N) where
  carrier:={F|∀g,action g F=F}
  zero_mem':=by intro g;exact map_zero _
  one_mem':=by intro g;exact map_one _
  mul_mem':=by intro P Q p q g;rw [map_mul,p g,q g]
  add_mem':=by intro P Q p q g;rw [map_add,p g,q g]
  algebraMap_mem':=by intro c g;exact (action g).commutes c

theorem relabel_slot (g:Equiv.Perm (Fin N))(i:Fin N)(w:Weight):
    action g (particle i w)=particle (g i) w:=by simp [action,relabel,particle]
theorem invariant_single_trace (N:ℕ)(w:Weight):mixedTrace N w∈invariantRing N:=by
  intro g;rw [mixedTrace,map_sum];simp only [relabel_slot];exact Equiv.sum_comp g (fun i=>particle i w)

def rows (s:Coordinate N→₀ℕ)(i:Fin N):Weight:=(s (i,false),s (i,true))
theorem literal_monomial (s:Coordinate N→₀ℕ)(c:ℂ):
    monomial s c=C c*∏i:Fin N,particle i (rows s i):=by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  apply congrArg (fun Q:Functions N=>C c*Q)
  apply Finset.prod_congr rfl;intro i _
  exact mul_comm _ _

def reynoldsSum (F:Functions N):Functions N:=∑g:Equiv.Perm (Fin N),action g F

def permToInjection (N:ℕ):Equiv.Perm (Fin N)≃(Fin N↪Fin N) where
  toFun:=Equiv.toEmbedding
  invFun:=fun e=>Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective)
  left_inv _:=by ext i;rfl
  right_inv _:=by ext i;rfl

theorem reynolds_monomial (s:Coordinate N→₀ℕ)(c:ℂ):
    reynoldsSum (monomial s c)=C c*spread N (rows s):=by
  rw [literal_monomial,reynoldsSum,spread,Finset.mul_sum]
  have term (g:Equiv.Perm (Fin N)):action g (C c*∏i:Fin N,particle i (rows s i))=
      C c*block (rows s) g.toEmbedding:=by
    rw [map_mul,map_prod,show (action g) (C c)=C c from (action g).commutes c];simp only [relabel_slot,block];rfl
  simp only [term];exact Equiv.sum_comp (permToInjection N) (fun e=>C c*block (rows s) e)

theorem reynolds_lands_in_traces (F:Functions N):reynoldsSum F∈traceAlgebra N:=by
  induction F using MvPolynomial.induction_on' with
  | monomial s c=>
    rw [reynolds_monomial]
    exact (traceAlgebra N).mul_mem ((traceAlgebra N).algebraMap_mem c) (spread_in_trace_algebra _ _ _)
  | add P Q p q=>
    have split:reynoldsSum (P+Q)=reynoldsSum P+reynoldsSum Q:=by simp [reynoldsSum,Finset.sum_add_distrib]
    rw [split];exact (traceAlgebra N).add_mem p q

theorem invariant_lands_in_traces {F:Functions N}(h:F∈invariantRing N):F∈traceAlgebra N:=by
  let d:ℂ:=Fintype.card (Equiv.Perm (Fin N))
  have nonzero:d≠0:=by dsimp only [d];exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm (Fin N))≠0)
  have times:reynoldsSum F=C d*F:=by
    change (∑g:Equiv.Perm (Fin N),action g F)=_
    have fixed(g:Equiv.Perm (Fin N)):action g F=F:=h g
    simp only [fixed,Finset.sum_const,card_univ,nsmul_eq_mul,d,map_natCast]
  have restore:F=C d⁻¹*reynoldsSum F:=by rw [times,←mul_assoc,←map_mul,inv_mul_cancel₀ nonzero,map_one,one_mul]
  rw [restore];exact (traceAlgebra N).mul_mem ((traceAlgebra N).algebraMap_mem d⁻¹) (reynolds_lands_in_traces F)

/-- On the chosen k=1 Higgs complex slice, the complete polynomial
coordinate ring on the simultaneous Weyl quotient equals the algebra
of traces Tr(X^a Y^b) on diagonal representatives. This does not
identify independently Weyl-permuted x and y configurations. -/
theorem entire_classical_higgs_ring (N:ℕ):traceAlgebra N=invariantRing N:=by
  apply le_antisymm
  · apply Algebra.adjoin_le;rintro _ ⟨a,rfl⟩;exact invariant_single_trace N a
  · intro F h;exact invariant_lands_in_traces h

#print axioms reynolds_monomial
#print axioms entire_classical_higgs_ring
end AdS4CFT3.M2HiggsMixedTrace

