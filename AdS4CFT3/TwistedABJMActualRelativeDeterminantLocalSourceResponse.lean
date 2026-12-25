import AdS4CFT3.TwistedABJMActualRelativeDeterminantLocalCharge
import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectorIndex
import AdS4CFT3.TwistedABJMActualCompleteIndexLocalSourceResponse
/-! # Exact local source derivative of physical determinant-resolved indices

At a germ with a genuine complete enumerating family of actual
active original Weyl branches, each normalized determinant
label is locally constant, even under a varying topological
source with continuous compatible normalization. Thus any
function of the finite labels, including a discontinuous
sector indicator or an integer determinant moment, is constant
along each branch. Its physical full inserted derivative is
exactly the sum of the original orbital source derivatives
times these initial label values. No differentiation of a
moving cutoff and no claim of completeness at a singular
boundary. The complete spectrum enumeration remains explicit.
-/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{Y H:Flavors}{τ:ℂ}

theorem actual_complete_determinant_inserted_local_source_response {I:Type*}[Fintype I]
    {Yt:ℂ→Flavors}{τt αt:ℂ→ℂ}{h:Flavors}{u:ℂ}(hk:0<k)
    (Y0:Yt 0=Y)(τ0:τt 0=τ)(L:PhysicalHalfLift Y H)
    (NY:∀t:ℂ,∀a,Yt t a≠0)(BY:∀t:ℂ,balanced (Yt t))
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (U:HasDerivAt τt (τ*u) 0)(AC:ContinuousAt αt 0)(AQ:∀ᶠt:ℂ in 𝓝 0,(αt t)^k=τt t)
    (z w:I→CoeffPoint N)(zt:I→ℂ→CoeffPoint N)(Z0:∀i,zt i 0=z i)
    (V:∀i:I,∀a:CoeffIndex N,HasDerivAt (fun t=>zt i t a) (z i a*w i a) 0)
    (R:∀i,ActiveOriginalVacuum k τ Y (z i))
    (Enum:∀ᶠt:ℂ in 𝓝 0,∃A:∀i:I,ActiveOriginalVacuum k (τt t) (Yt t) (zt i t),
      Function.Bijective (fun i:I=>(Quotient.mk (activeWeylSetoid N k (τt t) (Yt t))
        (⟨zt i t,A i⟩:ActiveOriginalPoint N k (τt t) (Yt t)))))
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(F:ℂ→ℂ):
    (∀ᶠt:ℂ in 𝓝 0,PhysicalHalfLift (Yt t) (localPhysicalChemicalHalfLift H Y Yt t))∧
    HasDerivAt (fun t=>actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τt t) g n Bn (NY t) (BY t)
      (localPhysicalChemicalHalfLift H Y Yt t) (fun o=>F (actualNormalizedRelativeDet (αt t) o)))
      (∑i:I,F (actualRootNormalizedDet (αt 0) (z i))*
        (rootRepresentativeWeight g n k τ Y H (z i)*
          actualAllGenusOrbitalLogRate g n k Y H (z i) (actualChemicalHolonomyDrift (R i) h u) h)) 0:=by
  have ny:∀a,Y a≠0:=by intro a;simpa only [Y0] using NY 0 a
  refine ⟨local_physical_chemical_half_lift_eventual Y0 ny L D (Eventually.of_forall BY),?_⟩
  let Ht:=localPhysicalChemicalHalfLift H Y Yt
  let f(i:I)(t:ℂ):ℂ:=rootRepresentativeWeight g n k (τt t) (Yt t) (Ht t) (zt i t)
  let c(i:I):ℂ:=F (actualRootNormalizedDet (αt 0) (z i))
  have S(i:I):∀ᶠt:ℂ in 𝓝 0,solutions k (τt t) (Yt t) (lowerTuple (zt i t)) (upperTuple (zt i t)):=by
    filter_upwards [Enum] with t E
    obtain ⟨A,_⟩:=E
    exact (A i).1.2.2.2
  have RD(i:I):∀ᶠt:ℂ in 𝓝 0,
      configurationRegular (Yt t) (lowerTuple (zt i t)) (upperTuple (zt i t))∧
      solutions k (τt t) (Yt t) (lowerTuple (zt i t)) (upperTuple (zt i t)):=by
    filter_upwards [Enum] with t E
    obtain ⟨A,_⟩:=E
    exact (A i).1.2.2
  have charge(i:I):∀ᶠt:ℂ in 𝓝 0,actualRootNormalizedDet (αt t) (zt i t)=actualRootNormalizedDet (αt 0) (z i):=by
    have ZC:ContinuousAt (zt i) 0:=(hasDerivAt_pi.mpr (V i)).continuousAt
    have R0:configurationRegular (Yt 0) (lowerTuple (zt i 0)) (upperTuple (zt i 0)):=by
      rw [Y0,Z0 i]
      exact (R i).1.2.2.1
    have E:=actual_root_normalized_det_branch_constant hk AC ZC R0 AQ (RD i)
    exact E.mono (fun t Q=>by simpa only [Z0 i] using Q)
  have AllCharge:∀ᶠt:ℂ in 𝓝 0,∀i:I,actualRootNormalizedDet (αt t) (zt i t)=actualRootNormalizedDet (αt 0) (z i):=
    eventually_all.mpr charge
  have W(i:I):HasDerivAt (fun t=>c i*f i t)
      (c i*(rootRepresentativeWeight g n k τ Y H (z i)*
        actualAllGenusOrbitalLogRate g n k Y H (z i) (actualChemicalHolonomyDrift (R i) h u) h)) 0:=
    (actual_active_chemical_holonomy_orbital_response Y0 (Z0 i) τ0 ny L D (V i) U (R i) (S i) g n Bn).const_mul (c i)
  apply (HasDerivAt.fun_sum (fun i _=>W i)).congr_of_eventuallyEq
  filter_upwards [Enum,AllCharge] with t E T
  obtain ⟨A,bij⟩:=E
  let X:=Quotient (activeWeylSetoid N k (τt t) (Yt t))
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k (τt t) (NY t) (BY t))
  let e:I≃X:=Equiv.ofBijective _ bij
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn (NY t) (BY t) (Ht t)
  let G:X→ℂ:=fun o=>F (actualNormalizedRelativeDet (αt t) o)*w o
  unfold actualAllGenusInsertedIndex
  change (∑q:X,G q)=∑i:I,c i*f i t
  calc
    _=∑i:I,G (e i):=(Equiv.sum_comp e G).symm
    _=_:=by
      apply sum_congr rfl
      intro i _
      change F (actualRootNormalizedDet (αt t) (zt i t))*f i t=c i*f i t
      rw [T i]

#print axioms actual_complete_determinant_inserted_local_source_response
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
