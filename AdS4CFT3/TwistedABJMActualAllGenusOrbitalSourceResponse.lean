import AdS4CFT3.TwistedABJMActualDeterminantWeylSourceResponse
import AdS4CFT3.TwistedABJMActualRamondMatterLogResponse
import AdS4CFT3.TwistedABJMActualWilsonChemicalHolonomyResponse
/-! # Exact chemical/topological log derivative of the original all-genus term

At any active original vacuum, the true local gauge/Ramond
weight has response
 W' = W [(g−1) γ + Σ_a (1−g−n_a) m_a],
where γ is the derivative of the UNSQUARED original
Jacobian determinant divided by the actual determinant
minus both original vector Weyl responses, and m_a is the
previously derived complete N² physical Ramond-pair response.
All integer exponents, including genus zero and negative
magnetic exponents, use the genuine zpow derivative.

Although the canonical representative weight chooses
square roots separately at every z, the physical gauge-lift
independence theorem identifies it locally with the analytic
lifts at every nearby nonzero root. Thus we actually
differentiate the original representative weight, rather
than merely a convenient continuous substitute. The
chemical lift is physical on a balanced germ, and the log
root drift is uniquely determined by the actual Jw=b.
No full-index differentiation across a boundary is assumed. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix
variable {N k:ℕ}{Y H:Flavors}{τ:ℂ}{z w:CoeffPoint N}

def actualAllGenusOrbitalLogRate(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(Y H:Flavors)(z w:CoeffPoint N)(h:Flavors):ℂ:=
  (((g:ℤ)-1:ℤ):ℂ)*actualPhysicalGaugeLogRate k Y z w h+
    ∑a:Fin 4,((1-(g:ℤ)-n a:ℤ):ℂ)*actualRamondMatterLogRate H
      (chosenLowerGaugeLift z) (chosenUpperGaugeLift z) h (lowerTuple w) (upperTuple w) a

def actualLocalLowerLift(z:CoeffPoint N)(zt:ℂ→CoeffPoint N)(t:ℂ)(i:Fin N):ℂ:=
  localGaugeLift (chosenLowerGaugeLift z i) (lowerTuple z i) (zt t (.inl i))
def actualLocalUpperLift(z:CoeffPoint N)(zt:ℂ→CoeffPoint N)(t:ℂ)(j:Fin N):ℂ:=
  localGaugeLift (chosenUpperGaugeLift z j) (upperTuple z j) (zt t (.inr j))

def actualLocalPhysicalOrbitalPath(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(Y H:Flavors)(z:CoeffPoint N)
    (Yt:ℂ→Flavors)(zt:ℂ→CoeffPoint N)(τt:ℂ→ℂ)(t:ℂ):ℂ:=
  actualAllGenusLiftedTerm g n k (τt t) (Yt t) (localPhysicalChemicalHalfLift H Y Yt t)
    (zt t) (actualLocalLowerLift z zt t) (actualLocalUpperLift z zt t)

theorem actualLocalLowerLift_base {zt:ℂ→CoeffPoint N}(z0:zt 0=z)(nx:∀i,lowerTuple z i≠0):
    actualLocalLowerLift z zt 0=chosenLowerGaugeLift z:=by
  funext i
  unfold actualLocalLowerLift
  rw [z0]
  exact localGaugeLift_at_base (nx i)

theorem actualLocalUpperLift_base {zt:ℂ→CoeffPoint N}(z0:zt 0=z)(ny:∀j,upperTuple z j≠0):
    actualLocalUpperLift z zt 0=chosenUpperGaugeLift z:=by
  funext j
  unfold actualLocalUpperLift
  rw [z0]
  exact localGaugeLift_at_base (ny j)

theorem actual_local_physical_orbital_path_derivative
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)(L:PhysicalHalfLift Y H)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (R:ActiveOriginalVacuum k τ Y z)
    (S:∀ᶠt:ℂ in 𝓝 0,solutions k (τt t) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t)))
    (g:ℕ)(n:Fin 4→ℤ):
    HasDerivAt (actualLocalPhysicalOrbitalPath g n k Y H z Yt zt τt)
      (rootRepresentativeWeight g n k τ Y H z*actualAllGenusOrbitalLogRate g n k Y H z w h) 0:=by
  let G:=physicalGaugeFactor k τ Y z
  let Gt(t:ℂ):ℂ:=physicalGaugeFactor k (τt t) (Yt t) (zt t)
  let γ:=actualPhysicalGaugeLogRate k Y z w h
  let p:=chosenLowerGaugeLift z
  let q:=chosenUpperGaugeLift z
  let M(a:Fin 4):ℂ:=liftedMatterProducts H p q a
  let Mt(a:Fin 4)(t:ℂ):ℂ:=liftedMatterProducts (localPhysicalChemicalHalfLift H Y Yt t)
    (actualLocalLowerLift z zt t) (actualLocalUpperLift z zt t) a
  let μ(a:Fin 4):ℂ:=actualRamondMatterLogRate H p q h (lowerTuple w) (upperTuple w) a
  let e(a:Fin 4):ℤ:=1-(g:ℤ)-n a
  let f:ℤ:=(g:ℤ)-1
  have G0:Gt 0=G:=by simp only [Gt,G,τ0,Y0,z0]
  have M0(a:Fin 4):Mt a 0=M a:=by
    simp only [Mt,M,p,q,local_physical_chemical_lift_at_base Y0 ny,
      actualLocalLowerLift_base z0 R.1.2.2.1.1,actualLocalUpperLift_base z0 R.1.2.2.1.2.1]
  have GN:G≠0:=active_physicalGaugeFactor_nonzero R
  have MN(a:Fin 4):M a≠0:=
    liftedMatterProducts_nonzero L (chosenLowerGaugeLift_square z) (chosenUpperGaugeLift_square z)
      R.1.2.2.1.1 R.1.2.2.1.2.1
      (fun i j=>regular_homogeneous_edge (R.1.2.2.1.1 i) (R.1.2.2.1.2.2 i j)) a
  have DG:HasDerivAt Gt (G*γ) 0:=
    actual_physical_gauge_log_derivative Y0 z0 τ0 ny D V R S
  have DM(a:Fin 4):HasDerivAt (Mt a) (M a*μ a) 0:=
    actual_local_lifted_matter_response Y0 z0 ny L R.1.2.2.1 D V a
  have GX:HasDerivAt (fun t=>Gt t^f) (G^f*((f:ℂ)*γ)) 0:=
    actual_zpow_log_path_derivative G0 GN DG f
  let r(a:Fin 4):ℂ:=(e a:ℂ)*μ a
  have MX(a:Fin 4):HasDerivAt (fun t=>Mt a t^e a) ((Mt a 0)^e a*r a) 0:=by
    rw [M0]
    exact actual_zpow_log_path_derivative (M0 a) (MN a) (DM a) (e a)
  have E:=GX.mul (finite_product_log_derivative (fun a t=>Mt a t^e a) r MX)
  rw [G0] at E
  apply E.congr_deriv
  simp only [M0]
  change _=G^f*(∏a:Fin 4,(M a)^e a)*((f:ℂ)*γ+∑a:Fin 4,r a)
  ring

theorem actual_root_representative_chemical_holonomy_response
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)(L:PhysicalHalfLift Y H)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (R:ActiveOriginalVacuum k τ Y z)
    (S:∀ᶠt:ℂ in 𝓝 0,solutions k (τt t) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t)))
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    HasDerivAt (fun t=>rootRepresentativeWeight g n k (τt t) (Yt t)
      (localPhysicalChemicalHalfLift H Y Yt t) (zt t))
      (rootRepresentativeWeight g n k τ Y H z*actualAllGenusOrbitalLogRate g n k Y H z w h) 0:=by
  have E:=actual_local_physical_orbital_path_derivative Y0 z0 τ0 ny L D V R S g n
  apply E.congr_of_eventuallyEq
  have NZ:∀ᶠt:ℂ in 𝓝 0,∀a:CoeffIndex N,zt t a≠0:=by
    apply Filter.eventually_all.mpr
    intro a
    apply (V a).continuousAt.eventually_ne
    rw [z0]
    cases a with
    | inl i=>exact R.1.2.2.1.1 i
    | inr j=>exact R.1.2.2.1.2.1 j
  filter_upwards [NZ] with t nt
  let p:=actualLocalLowerLift z zt t
  let q:=actualLocalUpperLift z zt t
  have P(i:Fin N):p i^2=lowerTuple (zt t) i:=
    localGaugeLift_square (chosenLowerGaugeLift_square z i) (R.1.2.2.1.1 i) (nt (.inl i))
  have Q(j:Fin N):q j^2=upperTuple (zt t) j:=
    localGaugeLift_square (chosenUpperGaugeLift_square z j) (R.1.2.2.1.2.1 j) (nt (.inr j))
  have np(i:Fin N):p i≠0:=by
    intro F;apply nt (.inl i);change lowerTuple (zt t) i=0
    rw [←P i,F,zero_pow (by decide)]
  have nq(j:Fin N):q j≠0:=by
    intro F;apply nt (.inr j);change upperTuple (zt t) j=0
    rw [←Q j,F,zero_pow (by decide)]
  unfold rootRepresentativeWeight actualLocalPhysicalOrbitalPath
  exact actual_all_genus_independent_gauge_lifts g n Bn k (τt t) (Yt t)
    (localPhysicalChemicalHalfLift H Y Yt t) (zt t) p (chosenLowerGaugeLift (zt t)) q (chosenUpperGaugeLift (zt t))
      (fun i=>(chosenLowerGaugeLift_square (zt t) i).trans (P i).symm)
      (fun j=>(chosenUpperGaugeLift_square (zt t) j).trans (Q j).symm) np nq

theorem actual_active_chemical_holonomy_orbital_response
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}{u:ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)(L:PhysicalHalfLift Y H)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (U:HasDerivAt τt (τ*u) 0)
    (R:ActiveOriginalVacuum k τ Y z)
    (S:∀ᶠt:ℂ in 𝓝 0,solutions k (τt t) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t)))
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    HasDerivAt (fun t=>rootRepresentativeWeight g n k (τt t) (Yt t)
      (localPhysicalChemicalHalfLift H Y Yt t) (zt t))
      (rootRepresentativeWeight g n k τ Y H z*
        actualAllGenusOrbitalLogRate g n k Y H z (actualChemicalHolonomyDrift R h u) h) 0:=by
  rw [←actual_branch_chemical_holonomy_drift_identifies Y0 z0 τ0 ny D V U R S]
  exact actual_root_representative_chemical_holonomy_response Y0 z0 τ0 ny L D V R S g n Bn

#print axioms actual_local_physical_orbital_path_derivative
#print axioms actual_root_representative_chemical_holonomy_response
#print axioms actual_active_chemical_holonomy_orbital_response
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
