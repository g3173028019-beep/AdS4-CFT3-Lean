import AdS4CFT3.TwistedABJMActualAllGenusMixedOrbitalLogRate
/-! # True mixed derivative of the original all-genus orbital weight

For the actual physical representative weight W, its first
probe response is W ℓ_probe, where ℓ is the true unsquared
Jacobian/vector-Weyl plus full integer-exponent Ramond
log rate. Its derivative along another genuine source branch
is exactly W(ℓ₁ℓ₂+H₁₂), with the verified true microscopic
mixed log-Hessian H. Symmetry holds in the two directions.
The derivative is of the local physical lift through the
original root, preserving the full signed weight, not its
absolute value. This supplies the actual constituent needed
for a genuine complete finite index Hessian on a locally
complete active Weyl enumeration. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}{z:CoeffPoint N}

def actualPhysicalAllGenusMixedWeightRate(g:ℕ)(n:Fin 4→ℤ)(H:Flavors)(R:ActiveOriginalVacuum k τ Y z)
    (h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):ℂ:=
  rootRepresentativeWeight g n k τ Y H z*
    (actualAllGenusSquaredOrbitalLogRate g n k Y z (actualChemicalHolonomyDrift R h u) h*
      actualAllGenusSquaredOrbitalLogRate g n k Y z (actualChemicalHolonomyDrift R probe u') probe+
      actualPhysicalAllGenusLogHessian g n R h u probe u')

theorem actual_physical_all_genus_mixed_weight_rate_symm(g:ℕ)(n:Fin 4→ℤ)(H:Flavors)(R:ActiveOriginalVacuum k τ Y z)
    (h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):
    actualPhysicalAllGenusMixedWeightRate g n H R h u probe u'=
      actualPhysicalAllGenusMixedWeightRate g n H R probe u' h u:=by
  unfold actualPhysicalAllGenusMixedWeightRate
  rw [actual_physical_all_genus_log_hessian_symm g n R h u probe u']
  ring

theorem actual_active_all_genus_mixed_weight_derivative
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}{u:ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)(L:PhysicalHalfLift Y H)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (R:ActiveOriginalVacuum k τ Y z)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*actualChemicalHolonomyDrift R h u a) 0)
    (U:HasDerivAt τt (τ*u) 0)
    (B:∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt t))
    (probe:Flavors)(u':ℂ)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    HasDerivAt (fun t=>rootRepresentativeWeight g n k (τt t) (Yt t) (localPhysicalChemicalHalfLift H Y Yt t) (zt t)*
      actualAllGenusSquaredOrbitalLogRate g n k (Yt t) (zt t) (actualCramerChemicalHolonomyDrift k (Yt t) (zt t) probe u') probe)
      (actualPhysicalAllGenusMixedWeightRate g n H R h u probe u') 0:=by
  let f(t:ℂ):ℂ:=rootRepresentativeWeight g n k (τt t) (Yt t) (localPhysicalChemicalHalfLift H Y Yt t) (zt t)
  let m(t:ℂ):ℂ:=actualAllGenusSquaredOrbitalLogRate g n k (Yt t) (zt t) (actualCramerChemicalHolonomyDrift k (Yt t) (zt t) probe u') probe
  let f0:=rootRepresentativeWeight g n k τ Y H z
  let m0:=actualAllGenusSquaredOrbitalLogRate g n k Y z (actualChemicalHolonomyDrift R probe u') probe
  have F0:f 0=f0:=by simp only [f,f0,Y0,z0,τ0,local_physical_chemical_lift_at_base Y0 ny]
  have M0:m 0=m0:=by
    unfold m m0
    rw [Y0,z0,actual_cramer_drift_eq_physical R probe u']
  have FD:HasDerivAt f (f0*actualAllGenusSquaredOrbitalLogRate g n k Y z (actualChemicalHolonomyDrift R h u) h) 0:=by
    have E:=actual_root_representative_chemical_holonomy_response Y0 z0 τ0 ny L D V R (B.mono (fun _ A=>A.1.2.2.2)) g n Bn
    rw [actual_all_genus_squared_orbital_log_rate_eq g n k L] at E
    exact E
  have MD:HasDerivAt m (actualPhysicalAllGenusLogHessian g n R h u probe u') 0:=
    actual_active_all_genus_probe_rate_mixed_derivative Y0 z0 τ0 ny L D R V U B probe u' g n
  have E:=FD.mul MD
  rw [F0,M0] at E
  apply E.congr_deriv
  unfold actualPhysicalAllGenusMixedWeightRate f0 m0
  ring

#print axioms actual_physical_all_genus_mixed_weight_rate_symm
#print axioms actual_active_all_genus_mixed_weight_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
