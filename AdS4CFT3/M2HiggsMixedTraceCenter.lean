import AdS4CFT3.M2HiggsMixedTraceHamiltonian
/-! # Exact all-rank center subtraction in both Higgs polarizations
The two freely translating coordinates are normalized barycenters
(1/N) Tr X, (1/N) Tr Y. Subtracting both is an idempotent, Weyl-
equivariant polynomial operation, not a choice of ordered roots or a
quotient by independent permutations of the two coordinates. -/
noncomputable section
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}
def barycenter (N:ℕ)(s:Bool):Functions N:=C (N:ℂ)⁻¹*∑i:Fin N,X (i,s)
def relativeVariable (a:Coordinate N):Functions N:=X a-barycenter N a.2
def projectCenter (N:ℕ):Functions N→ₐ[ℂ] Functions N:=MvPolynomial.aeval relativeVariable
def relativeTrace (N:ℕ)(w:Weight):Functions N:=projectCenter N (mixedTrace N w)

theorem center_weyl (g:Equiv.Perm (Fin N))(s:Bool):action g (barycenter N s)=barycenter N s:=by
  rw [barycenter,map_mul,map_sum,show action g (C (N:ℂ)⁻¹)=C (N:ℂ)⁻¹ from (action g).commutes _]
  apply congrArg (C (N:ℂ)⁻¹*·)
  simpa only [action,relabel,MvPolynomial.rename_X] using Equiv.sum_comp g (fun i=>(X (i,s):Functions N))
theorem projector_generator (c:Coordinate N):projectCenter N (X c)=relativeVariable c:=by simp [projectCenter]
theorem bary_scale [NeZero N]:(N:Functions N)*C (N:ℂ)⁻¹=1:=by
  have ne:(N:ℂ)≠0:=by exact_mod_cast NeZero.ne N
  rw [←map_natCast C N,←map_mul,mul_inv_cancel₀ ne,map_one]

theorem projector_kills_center [NeZero N] (s:Bool):projectCenter N (barycenter N s)=0:=by
  rw [barycenter,map_mul,map_sum,show projectCenter N (C (N:ℂ)⁻¹)=C (N:ℂ)⁻¹ from (projectCenter N).commutes _]
  simp only [projector_generator,relativeVariable,Finset.sum_sub_distrib,Finset.sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,barycenter,←mul_assoc,bary_scale,one_mul,sub_self,mul_zero]

theorem projector_relative [NeZero N] (a:Coordinate N):projectCenter N (relativeVariable a)=relativeVariable a:=by
  change projectCenter N (X a-barycenter N a.2)=relativeVariable a
  rw [map_sub,projector_generator,projector_kills_center,sub_zero]
theorem projection_idempotent [NeZero N] (P:Functions N):projectCenter N (projectCenter N P)=projectCenter N P:=by
  induction P using MvPolynomial.induction_on with
  | C c=>simp only [show projectCenter N (C c)=C c from (projectCenter N).commutes _]
  | add P Q p q=>simp only [map_add,p,q]
  | mul_X P a p=>simp only [map_mul,projector_generator,projector_relative,p]

theorem relative_weyl (g:Equiv.Perm (Fin N))(a:Coordinate N):
    action g (relativeVariable a)=relativeVariable (relabel g a):=by
  change action g (X a-barycenter N a.2)=X (relabel g a)-barycenter N a.2
  rw [map_sub,center_weyl,show action g (X a)=X (relabel g a) from MvPolynomial.rename_X _ _]
theorem projection_equivariant (g:Equiv.Perm (Fin N))(P:Functions N):
    action g (projectCenter N P)=projectCenter N (action g P):=by
  induction P using MvPolynomial.induction_on with
  | C c=>simp only [show projectCenter N (C c)=C c from (projectCenter N).commutes _,
      show action g (C c)=C c from (action g).commutes _]
  | add P Q p q=>simp only [map_add,p,q]
  | mul_X P a p=>
    simp only [map_mul,p,projector_generator,relative_weyl]
    rw [show action g (X a)=X (relabel g a) from MvPolynomial.rename_X _ _,projector_generator]

theorem relative_is_physical (a:Weight):relativeTrace N a∈invariantRing N:=by
  intro g;rw [relativeTrace,projection_equivariant,show action g (mixedTrace N a)=_ from invariant_single_trace N a g]

/-- Both translational modes have been set to zero. -/
def relativeRing (N:ℕ):Subalgebra ℂ (Functions N):=
  invariantRing N⊓AlgHom.equalizer (projectCenter N) (AlgHom.id ℂ (Functions N))

theorem relative_trace_in_relative [NeZero N] (a:Weight):relativeTrace N a∈relativeRing N:=
  ⟨relative_is_physical a,projection_idempotent _⟩
theorem relative_trace_eigenvalues (a:Weight):relativeTrace N a=
    ∑i:Fin N,(relativeVariable (i,false))^a.1*(relativeVariable (i,true))^a.2:=by
  simp only [relativeTrace,mixedTrace,map_sum,particle,map_mul,map_pow,projector_generator]

#print axioms projector_kills_center
#print axioms projection_equivariant
#print axioms relative_trace_in_relative
end AdS4CFT3.M2HiggsMixedTrace

