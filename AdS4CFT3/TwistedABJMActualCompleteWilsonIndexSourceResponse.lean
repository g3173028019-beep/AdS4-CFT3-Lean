import AdS4CFT3.TwistedABJMActualCompleteIndexLocalSourceResponse
/-! # Complete physical inserted index response and normalized Wilson expectation

Under the genuine complete local active-Weyl enumeration,
the original signed flux-weighted Wilson inserted index
has derivative equal to the sum over the entire spectrum
of W·(d Wilson + Wilson·dlog W). This combines the actual
integer-winding Wilson root response with the actual
unsquared determinant/vector-Weyl and full Ramond orbital
response; no division by a possibly zero Wilson insertion.

For a normalized Wilson expectation the quotient rule
additionally requires the complete signed index nonzero at
the base. This condition cannot be replaced by nonempty
support or nonzero individual weights, as earlier exact
phase cancellation shows. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
variable {N k:ℕ}{Y H:Flavors}{τ:ℂ}

theorem actual_complete_local_inserted_wilson_source_response {I:Type*}[Fintype I]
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
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))) (upper:Bool)(d:ℤ):
    HasDerivAt (fun t=>actualAllGenusInsertedIndex (N:=N) g n Bn (NY t) (BY t)
      (localPhysicalChemicalHalfLift H Y Yt t) (actualOrbitalWilsonTrace (k:=k) (τ:=τt t) (Y:=Yt t) upper d))
      (∑i:I,rootRepresentativeWeight g n k τ Y H (z i)*
        (actualWilsonLogVelocity upper d (z i) (actualChemicalHolonomyDrift (R i) h u)+
          actualRootWilsonTrace upper d (z i)*
          actualAllGenusOrbitalLogRate g n k Y H (z i) (actualChemicalHolonomyDrift (R i) h u) h)) 0:=by
  have ny:∀a,Y a≠0:=by intro a;simpa only [Y0] using NY 0 a
  let Ht:=localPhysicalChemicalHalfLift H Y Yt
  let W(i:I)(t:ℂ):ℂ:=rootRepresentativeWeight g n k (τt t) (Yt t) (Ht t) (zt i t)
  let F(i:I)(t:ℂ):ℂ:=actualRootWilsonTrace upper d (zt i t)
  let Wr(i:I):ℂ:=rootRepresentativeWeight g n k τ Y H (z i)
  let Fr(i:I):ℂ:=actualRootWilsonTrace upper d (z i)
  let m(i:I):ℂ:=actualAllGenusOrbitalLogRate g n k Y H (z i) (actualChemicalHolonomyDrift (R i) h u) h
  let f(i:I):ℂ:=actualWilsonLogVelocity upper d (z i) (actualChemicalHolonomyDrift (R i) h u)
  have S(i:I):∀ᶠt:ℂ in 𝓝 0,solutions k (τt t) (Yt t) (lowerTuple (zt i t)) (upperTuple (zt i t)):=by
    filter_upwards [Enum] with t E
    obtain ⟨A,_⟩:=E
    exact (A i).1.2.2.2
  have WD(i:I):HasDerivAt (W i) (Wr i*m i) 0:=
    actual_active_chemical_holonomy_orbital_response Y0 (Z0 i) τ0 ny L D (V i) U (R i) (S i) g n Bn
  have FD(i:I):HasDerivAt (F i) (f i) 0:=
    actual_active_wilson_chemical_holonomy_response Y0 (Z0 i) τ0 ny D (V i) U (R i) (S i) upper d
  have H0:Ht 0=H:=local_physical_chemical_lift_at_base Y0 ny
  have W0(i:I):W i 0=Wr i:=by simp only [W,Wr,Y0,τ0,H0,Z0]
  have F0(i:I):F i 0=Fr i:=by simp only [F,Fr,Z0]
  have M(i:I):HasDerivAt (fun t=>F i t*W i t) (Wr i*(f i+Fr i*m i)) 0:=by
    have E:=(FD i).mul (WD i)
    rw [F0,W0] at E
    exact E.congr_deriv (by ring)
  apply (HasDerivAt.fun_sum (fun i _=>M i)).congr_of_eventuallyEq
  filter_upwards [Enum] with t E
  obtain ⟨A,bij⟩:=E
  let X:=Quotient (activeWeylSetoid N k (τt t) (Yt t))
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k (τt t) (NY t) (BY t))
  let e:I≃X:=Equiv.ofBijective _ bij
  let f':X→ℂ:=actualOrbitalWilsonTrace upper d
  let w':X→ℂ:=physicalWeylOrbitalWeight g n Bn (NY t) (BY t) (Ht t)
  unfold actualAllGenusInsertedIndex
  change (∑q:X,f' q*w' q)=∑i:I,F i t*W i t
  exact (Equiv.sum_comp e (fun q=>f' q*w' q)).symm

theorem actual_normalized_wilson_response_of_complete_derivatives
    {Z F:ℂ→ℂ}{ZD FD:ℂ}(NZ:Z 0≠0)
    (DZ:HasDerivAt Z ZD 0)(DF:HasDerivAt F FD 0):
    HasDerivAt (fun t=>F t/Z t) (FD/Z 0-(F 0/Z 0)*(ZD/Z 0)) 0:=by
  apply (DF.div DZ NZ).congr_deriv
  field_simp [NZ] <;>ring

#print axioms actual_complete_local_inserted_wilson_source_response
#print axioms actual_normalized_wilson_response_of_complete_derivatives
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
