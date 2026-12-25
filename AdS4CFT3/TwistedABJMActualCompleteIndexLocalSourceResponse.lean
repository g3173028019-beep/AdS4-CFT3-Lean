import AdS4CFT3.TwistedABJMActualAllGenusOrbitalSourceResponse
/-! # Physical complete finite-index response on a certified stable branch family

Given a finite differentiable family that enumerates the
entire original active Weyl spectrum on a parameter
neighborhood, the actual total signed index derivative is
the sum of its exact orbital source responses. The
enumeration hypothesis is deliberately equality of the
WHOLE current spectrum, by genuine original Weyl quotient
bijection, not just continuation of a collection of known
saddles. This eliminates an unproved exchange of limits
or differentiation of an index through an escaping or
colliding branch. The local physical chemical half lift
remains valid on the balanced family. For exponential
balanced source variations the global nonzero/balance
constraints are explicit. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{Y H:Flavors}{τ:ℂ}

def actualExponentialChemicalSource(Y h:Flavors)(t:ℂ):Flavors:=
  fun a=>Y a*Complex.exp (h a*t)
def actualExponentialTopologicalSource(τ u:ℂ)(t:ℂ):ℂ:=τ*Complex.exp (u*t)

theorem actual_exponential_chemical_source_at_zero(Y h:Flavors):
    actualExponentialChemicalSource Y h 0=Y:=by
  funext a;simp [actualExponentialChemicalSource]
theorem actual_exponential_chemical_source_nonzero {Y h:Flavors}(ny:∀a,Y a≠0)(t:ℂ)(a:Fin 4):
    actualExponentialChemicalSource Y h t a≠0:=
  mul_ne_zero (ny a) (Complex.exp_ne_zero _)
theorem actual_exponential_chemical_source_balanced {Y h:Flavors}(B:balanced Y)(D:∑a:Fin 4,h a=0)(t:ℂ):
    balanced (actualExponentialChemicalSource Y h t):=by
  unfold balanced actualExponentialChemicalSource
  rw [prod_mul_distrib,B,one_mul,←Complex.exp_sum,←sum_mul,D,zero_mul,Complex.exp_zero]
theorem actual_exponential_chemical_source_derivative(Y h:Flavors)(a:Fin 4):
    HasDerivAt (fun t=>actualExponentialChemicalSource Y h t a) (Y a*h a) 0:=by
  simpa [actualExponentialChemicalSource] using ((((hasDerivAt_id' (0:ℂ)).const_mul (h a)).cexp).const_mul (Y a))
theorem actual_exponential_topological_source_at_zero(τ u:ℂ):actualExponentialTopologicalSource τ u 0=τ:=by
  simp [actualExponentialTopologicalSource]
theorem actual_exponential_topological_source_derivative(τ u:ℂ):
    HasDerivAt (actualExponentialTopologicalSource τ u) (τ*u) 0:=by
  change HasDerivAt (fun t:ℂ=>τ*Complex.exp (u*t)) (τ*u) 0
  simpa using ((((hasDerivAt_id' (0:ℂ)).const_mul u).cexp).const_mul τ)

theorem actual_complete_local_index_source_response {I:Type*}[Fintype I]
    {Yt:ℂ→Flavors}{τt:ℂ→ℂ}{h:Flavors}{u:ℂ}
    (Y0:Yt 0=Y)(τ0:τt 0=τ)(L:PhysicalHalfLift Y H)
    (NY:∀t:ℂ,∀a,Yt t a≠0)(BY:∀t:ℂ,balanced (Yt t))
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (U:HasDerivAt τt (τ*u) 0)
    (z w:I→CoeffPoint N)(zt:I→ℂ→CoeffPoint N)(Z0:∀i,zt i 0=z i)
    (V:∀i:I,∀a:CoeffIndex N,HasDerivAt (fun t=>zt i t a) (z i a*w i a) 0)
    (R:∀i,ActiveOriginalVacuum k τ Y (z i))
    (Enum:∀ᶠt:ℂ in 𝓝 0,∃A:∀i:I,ActiveOriginalVacuum k (τt t) (Yt t) (zt i t),
      Function.Bijective (fun i:I=>(Quotient.mk (activeWeylSetoid N k (τt t) (Yt t))
        (⟨zt i t,A i⟩:ActiveOriginalPoint N k (τt t) (Yt t)))))
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    (∀ᶠt:ℂ in 𝓝 0,PhysicalHalfLift (Yt t) (localPhysicalChemicalHalfLift H Y Yt t))∧
    HasDerivAt (fun t=>originalActiveAllGenusIndex g n Bn N k (τt t) (NY t) (BY t)
      (localPhysicalChemicalHalfLift H Y Yt t))
      (∑i:I,rootRepresentativeWeight g n k τ Y H (z i)*
        actualAllGenusOrbitalLogRate g n k Y H (z i) (actualChemicalHolonomyDrift (R i) h u) h) 0:=by
  have ny:∀a,Y a≠0:=by intro a;simpa only [Y0] using NY 0 a
  refine ⟨local_physical_chemical_half_lift_eventual Y0 ny L D (Eventually.of_forall BY),?_⟩
  let Ht:=localPhysicalChemicalHalfLift H Y Yt
  let f(i:I)(t:ℂ):ℂ:=rootRepresentativeWeight g n k (τt t) (Yt t) (Ht t) (zt i t)
  have S(i:I):∀ᶠt:ℂ in 𝓝 0,solutions k (τt t) (Yt t) (lowerTuple (zt i t)) (upperTuple (zt i t)):=by
    filter_upwards [Enum] with t E
    obtain ⟨A,_⟩:=E
    exact (A i).1.2.2.2
  have W(i:I):HasDerivAt (f i) (rootRepresentativeWeight g n k τ Y H (z i)*
        actualAllGenusOrbitalLogRate g n k Y H (z i) (actualChemicalHolonomyDrift (R i) h u) h) 0:=
    actual_active_chemical_holonomy_orbital_response Y0 (Z0 i) τ0 ny L D (V i) U (R i) (S i) g n Bn
  apply (HasDerivAt.fun_sum (fun i _=>W i)).congr_of_eventuallyEq
  filter_upwards [Enum] with t E
  obtain ⟨A,bij⟩:=E
  let X:=Quotient (activeWeylSetoid N k (τt t) (Yt t))
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k (τt t) (NY t) (BY t))
  let e:I≃X:=Equiv.ofBijective _ bij
  let F:X→ℂ:=physicalWeylOrbitalWeight g n Bn (NY t) (BY t) (Ht t)
  unfold originalActiveAllGenusIndex
  change (∑q:X,F q)=∑i:I,f i t
  exact (Equiv.sum_comp e F).symm

#print axioms actual_exponential_chemical_source_balanced
#print axioms actual_complete_local_index_source_response
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
