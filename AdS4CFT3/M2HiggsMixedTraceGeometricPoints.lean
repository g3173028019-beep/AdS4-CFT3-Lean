import AdS4CFT3.M2HiggsMixedTraceFiniteRank
import Mathlib.LinearAlgebra.Matrix.Trace
/-! # Finite mixed traces distinguish the actual indistinguishable-brane configurations
The functions are literally traces of products on simultaneous
diagonal representatives, and the resulting finite trace data retain
the x-y pairing. The proof works at coincident branes: it averages
a holomorphic separating polynomial over the finite Weyl orbit and
does not divide by an eigenvalue discriminant. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
abbrev configuration (N:ℕ):=Coordinate N→ℂ
variable {N:ℕ}
def diagonalField (u:configuration N)(side:Bool):Matrix (Fin N) (Fin N) ℂ:=
  Matrix.diagonal (fun i=>u (i,side))
def actualTrace (u:configuration N)(a:Weight):ℂ:=
  ((diagonalField u false)^a.1*(diagonalField u true)^a.2).trace

theorem literal_mixed_trace (u:configuration N)(a:Weight):
    actualTrace u a=MvPolynomial.eval u (mixedTrace N a):=by
  simp only [actualTrace,diagonalField,Matrix.diagonal_pow,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,
    mixedTrace,map_sum,particle,map_mul,map_pow,MvPolynomial.eval_X,Pi.pow_apply,Pi.mul_apply]

def permute (g:Equiv.Perm (Fin N))(u:configuration N):configuration N:=u∘relabel g
def physicalOrbit (u:configuration N):Finset (configuration N):=univ.image (fun g:Equiv.Perm (Fin N)=>permute g u)
theorem orbit_self (u:configuration N):u∈physicalOrbit u:=by
  apply Finset.mem_image.mpr;exact ⟨1,mem_univ _,rfl⟩
theorem action_at (g:Equiv.Perm (Fin N))(u:configuration N)(F:Functions N):
    MvPolynomial.eval u (action g F)=MvPolynomial.eval (permute g u) F:=MvPolynomial.eval_rename _ _ _

theorem invariant_average (F:Functions N):reynoldsSum F∈invariantRing N:=by
  intro h;rw [reynoldsSum,map_sum]
  have comp (g:Equiv.Perm (Fin N)):action h (action g F)=action (h*g) F:=by
    rw [action,action,rename_rename];rfl
  simp only [comp];exact Equiv.sum_comp (Equiv.mulLeft h) (fun g=>action g F)

theorem one_difference {u v:configuration N}(different:u≠v):∃j,u j≠v j:=by
  by_contra! h;exact different (funext h)

def coordinateProbe (u v:configuration N):Functions N:=
  if h:u=v then 1 else
    let j:=(one_difference h).choose
    C ((u j-v j)⁻¹)*(X j-C (v j))

theorem probe_target (u v:configuration N):MvPolynomial.eval u (coordinateProbe u v)=1:=by
  by_cases h:u=v
  · simp [coordinateProbe,h]
  · let j:=(one_difference h).choose
    have d:u j≠v j:=(one_difference h).choose_spec
    rw [coordinateProbe,dif_neg h]
    simp only [map_mul,map_sub,MvPolynomial.eval_C,MvPolynomial.eval_X]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr d)

theorem probe_other {u v:configuration N}(h:u≠v):MvPolynomial.eval v (coordinateProbe u v)=0:=by
  simp [coordinateProbe,h]

def isolate (S:Finset (configuration N))(u:configuration N):Functions N:=
  ∏v∈S,coordinateProbe u v
theorem isolate_on (S:Finset (configuration N))(u v:configuration N)(hv:v∈S):
    MvPolynomial.eval v (isolate S u)=if u=v then 1 else 0:=by
  rw [isolate,map_prod]
  by_cases eq:u=v
  · subst v;simp [probe_target]
  · rw [if_neg eq];exact Finset.prod_eq_zero hv (probe_other eq)

theorem bounded_evaluations_determine {u v:configuration N}
    (data:∀a,degree a≤N→actualTrace u a=actualTrace v a)(F:Functions N)(hf:F∈invariantRing N):
    MvPolynomial.eval u F=MvPolynomial.eval v F:=by
  have le:boundedRing N≤AlgHom.equalizer (MvPolynomial.aeval u) (MvPolynomial.aeval v):=by
    apply Algebra.adjoin_le;rintro _ ⟨a,ha,rfl⟩
    exact (literal_mixed_trace u a).symm.trans ((data a ha).trans (literal_mixed_trace v a))
  rw [←finite_classical_higgs_generators] at hf;exact le hf

theorem genuine_orbit_separation {u v:configuration N}
    (data:∀a,degree a≤N→actualTrace u a=actualTrace v a):v∈physicalOrbit u:=by
  by_contra non
  let S:=physicalOrbit u∪physicalOrbit v
  let F:=isolate S v
  have U(g:Equiv.Perm (Fin N)):MvPolynomial.eval (permute g u) F=0:=by
    have mem:permute g u∈physicalOrbit u:=Finset.mem_image.mpr ⟨g,mem_univ _,rfl⟩
    have neq:v≠permute g u:=fun e=>non (e.symm▸mem)
    dsimp only [F];rw [isolate_on S v _ (Finset.mem_union_left _ mem),if_neg neq]
  have V(g:Equiv.Perm (Fin N)):MvPolynomial.eval (permute g v) F=if v=permute g v then 1 else 0:=by
    have mem:permute g v∈physicalOrbit v:=Finset.mem_image.mpr ⟨g,mem_univ _,rfl⟩
    exact isolate_on S v _ (Finset.mem_union_right _ mem)
  have eq:=bounded_evaluations_determine data (reynoldsSum F) (invariant_average F)
  simp only [reynoldsSum,map_sum,action_at,U,V,Finset.sum_const_zero] at eq
  let G:=univ.filter (fun g:Equiv.Perm (Fin N)=>v=permute g v)
  have pos:0<G.card:=Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have e:(0:ℂ)=G.card:=by simpa [G,Finset.sum_boole] using eq
  exact (Nat.ne_of_gt pos) (by exact_mod_cast e.symm)

theorem trace_data_iff_true_orbit (u v:configuration N):
    (∀a,degree a≤N→actualTrace u a=actualTrace v a) ↔ v∈physicalOrbit u:=by
  refine ⟨genuine_orbit_separation,?_⟩;intro h
  obtain ⟨g,_,rfl⟩:=Finset.mem_image.mp h
  intro a _;rw [literal_mixed_trace,literal_mixed_trace,←action_at,
    show action g (mixedTrace N a)=mixedTrace N a from invariant_single_trace N a g]

#print axioms literal_mixed_trace
#print axioms trace_data_iff_true_orbit
end AdS4CFT3.M2HiggsMixedTrace

