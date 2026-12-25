import AdS4CFT3.TwistedABJMActualJacobianMixedSourceRate
import AdS4CFT3.TwistedABJMActualDeterminantMixedLogRate
import AdS4CFT3.TwistedABJMActualVectorWeylMixedLogRate
import AdS4CFT3.TwistedABJMActualRamondSquaredMixedResponse
import AdS4CFT3.TwistedABJMActualAllGenusOrbitalSourceResponse
/-! # Actual full all-genus physical mixed orbital logarithmic derivative

At an active genuine original orbit the actual gauge log
rate consists of the unsquared original determinant log
response minus both complete ordered vector-Weyl log rates.
Its mixed derivative follows from the exact finite determinant
Leibniz Hessian, full actual microscopic mixed Jacobian, and
both vector-Weyl mixed curvature sums. Combined with all
N² genuine Ramond pair mixed log scores, it gives the
source Hessian of the true all-genus integer-twist orbital
logarithmic weight, with exponents exactly g−1 and 1−g−n_a.
The physical squared-Ramond form ensures independence from
square-root signs. At fixed k the actual mixed drift and the
resulting orbital log-rate derivative are symmetric in
chemical/topological directions. No saddle projection,
large-rank approximation, or index phase normalization. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}{z w v acc:CoeffPoint N}

def actualPhysicalGaugeMixedLogRate(k:ℕ)(Y:Flavors)(z w v acc:CoeffPoint N)(h probe:Flavors):ℂ:=
  let J:=originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)
  let A:=actualLogJacobianRate Y z w h
  let B:=actualLogJacobianRate Y z v probe
  let C:=actualLogJacobianMixedRate Y z w v acc h probe
  actualDeterminantMixedLogRate J A B C-
    actualVectorWeylMixedLogRate (lowerTuple z) (lowerTuple w) (lowerTuple v) (lowerTuple acc)-
    actualVectorWeylMixedLogRate (upperTuple z) (upperTuple w) (upperTuple v) (upperTuple acc)

theorem actual_physical_gauge_mixed_log_rate_symm(k:ℕ)(Y:Flavors)(z w v acc:CoeffPoint N)(h probe:Flavors):
    actualPhysicalGaugeMixedLogRate k Y z w v acc h probe=actualPhysicalGaugeMixedLogRate k Y z v w acc probe h:=by
  unfold actualPhysicalGaugeMixedLogRate
  dsimp only
  rw [actual_determinant_mixed_log_rate_symmetric,
    actual_log_jacobian_mixed_rate_symm Y z w v acc h probe,
    actual_vector_Weyl_mixed_rate_symm (lowerTuple z) (lowerTuple w) (lowerTuple v) (lowerTuple acc),
    actual_vector_Weyl_mixed_rate_symm (upperTuple z) (upperTuple w) (upperTuple v) (upperTuple acc)]

theorem actual_physical_gauge_log_rate_mixed_path_derivative {Yt:ℂ→Flavors}{zt vt:ℂ→CoeffPoint N}{h:Flavors}
    (Y0:Yt 0=Y)(z0:zt 0=z)(v0:vt 0=v)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (W:∀i:CoeffIndex N,HasDerivAt (fun t=>zt t i) (z i*w i) 0)
    (A:∀i:CoeffIndex N,HasDerivAt (fun t=>vt t i) (acc i) 0)
    (R:ActiveOriginalVacuum k τ Y z)(probe:Flavors):
    HasDerivAt (fun t=>actualPhysicalGaugeLogRate k (Yt t) (zt t) (vt t) probe)
      (actualPhysicalGaugeMixedLogRate k Y z w v acc h probe) 0:=by
  let J:=originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)
  let Jt(t:ℂ):Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=originalLogJacobian (k:ℂ) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t))
  let Bt(t:ℂ):Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=actualLogJacobianRate (Yt t) (zt t) (vt t) probe
  have J0:Jt 0=J:=by simp only [Jt,J,Y0,z0]
  have B0:Bt 0=actualLogJacobianRate Y z v probe:=by simp only [Bt,Y0,z0,v0]
  have Jnz:J.det≠0:=actual_active_logJacobian_det_ne_zero R
  have E:=actual_determinant_log_rate_mixed_path_derivative J0 B0 Jnz
    (actual_log_jacobian_entry_path_derivative (k:=k) Y0 z0 ny D W R.1.2.2.1)
    (actual_log_jacobian_rate_path_derivative Y0 z0 v0 ny D W A R.1.2.2.1 probe)
  have X:=actual_vector_Weyl_log_rate_mixed_path_derivative (x:=lowerTuple z) (w:=lowerTuple w)
    (v:=lowerTuple v) (acc:=lowerTuple acc) (xt:=fun t=>lowerTuple (zt t)) (vt:=fun t=>lowerTuple (vt t))
    (by rw [z0]) (by rw [v0]) R.1.2.2.1.1 R.1.1 (fun i=>W (.inl i)) (fun i=>A (.inl i))
  have Z:=actual_vector_Weyl_log_rate_mixed_path_derivative (x:=upperTuple z) (w:=upperTuple w)
    (v:=upperTuple v) (acc:=upperTuple acc) (xt:=fun t=>upperTuple (zt t)) (vt:=fun t=>upperTuple (vt t))
    (by rw [z0]) (by rw [v0]) R.1.2.2.1.2.1 R.1.2.1 (fun i=>W (.inr i)) (fun i=>A (.inr i))
  exact (E.sub X).sub Z

def actualAllGenusSquaredOrbitalLogRate(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(Y:Flavors)(z v:CoeffPoint N)(probe:Flavors):ℂ:=
  (((g:ℤ)-1:ℤ):ℂ)*actualPhysicalGaugeLogRate k Y z v probe+
    ∑a:Fin 4,((1-(g:ℤ)-n a:ℤ):ℂ)*actualRamondSquaredMatterLogRate Y z v probe a

theorem actual_all_genus_squared_orbital_log_rate_eq(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(L:PhysicalHalfLift Y H)
    (z v:CoeffPoint N)(probe:Flavors):
    actualAllGenusOrbitalLogRate g n k Y H z v probe=actualAllGenusSquaredOrbitalLogRate g n k Y z v probe:=by
  unfold actualAllGenusOrbitalLogRate actualAllGenusSquaredOrbitalLogRate
  simp_rw [actual_ramond_squared_matter_log_rate_eq Y H L z v probe]

def actualAllGenusMixedOrbitalLogRate(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(Y:Flavors)(z w v acc:CoeffPoint N)(h probe:Flavors):ℂ:=
  (((g:ℤ)-1:ℤ):ℂ)*actualPhysicalGaugeMixedLogRate k Y z w v acc h probe+
    ∑a:Fin 4,((1-(g:ℤ)-n a:ℤ):ℂ)*actualRamondMatterMixedLogRate Y z w v acc h probe a

theorem actual_all_genus_mixed_orbital_log_rate_symm(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(Y:Flavors)(z w v acc:CoeffPoint N)(h probe:Flavors):
    actualAllGenusMixedOrbitalLogRate g n k Y z w v acc h probe=actualAllGenusMixedOrbitalLogRate g n k Y z v w acc probe h:=by
  unfold actualAllGenusMixedOrbitalLogRate
  rw [actual_physical_gauge_mixed_log_rate_symm k Y z w v acc h probe]
  have E(a:Fin 4):actualRamondMatterMixedLogRate Y z w v acc h probe a=
      actualRamondMatterMixedLogRate Y z v w acc probe h a:=by
    unfold actualRamondMatterMixedLogRate
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact physical_ramond_mixed_pair_score_symm _ _ _ _ _ _ _ _ _ _
  simp_rw [E]

theorem actual_all_genus_squared_log_rate_mixed_derivative {Yt:ℂ→Flavors}{zt vt:ℂ→CoeffPoint N}{h:Flavors}
    (Y0:Yt 0=Y)(z0:zt 0=z)(v0:vt 0=v)(ny:∀a,Y a≠0)(L:PhysicalHalfLift Y H)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (W:∀i:CoeffIndex N,HasDerivAt (fun t=>zt t i) (z i*w i) 0)
    (A:∀i:CoeffIndex N,HasDerivAt (fun t=>vt t i) (acc i) 0)
    (R:ActiveOriginalVacuum k τ Y z)(probe:Flavors)(g:ℕ)(n:Fin 4→ℤ):
    HasDerivAt (fun t=>actualAllGenusSquaredOrbitalLogRate g n k (Yt t) (zt t) (vt t) probe)
      (actualAllGenusMixedOrbitalLogRate g n k Y z w v acc h probe) 0:=by
  unfold actualAllGenusSquaredOrbitalLogRate actualAllGenusMixedOrbitalLogRate
  apply HasDerivAt.add
  · apply HasDerivAt.const_mul
    exact actual_physical_gauge_log_rate_mixed_path_derivative Y0 z0 v0 ny D W A R probe
  · apply HasDerivAt.fun_sum
    intro a _
    apply HasDerivAt.const_mul
    exact actual_complete_ramond_mixed_log_rate_derivative Y0 z0 v0 L D W A R.1.2.2.1 probe a

def actualPhysicalAllGenusLogHessian(g:ℕ)(n:Fin 4→ℤ)(R:ActiveOriginalVacuum k τ Y z)
    (h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):ℂ:=
  actualAllGenusMixedOrbitalLogRate g n k Y z (actualChemicalHolonomyDrift R h u)
    (actualChemicalHolonomyDrift R probe u') (actualMixedChemicalHolonomyDrift R h u probe u') h probe

theorem actual_physical_all_genus_log_hessian_symm(g:ℕ)(n:Fin 4→ℤ)(R:ActiveOriginalVacuum k τ Y z)
    (h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):
    actualPhysicalAllGenusLogHessian g n R h u probe u'=actualPhysicalAllGenusLogHessian g n R probe u' h u:=by
  unfold actualPhysicalAllGenusLogHessian
  rw [actual_all_genus_mixed_orbital_log_rate_symm,actual_mixed_chemical_holonomy_drift_symmetric]

theorem actual_active_all_genus_probe_rate_mixed_derivative
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}{u:ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)(L:PhysicalHalfLift Y H)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (R:ActiveOriginalVacuum k τ Y z)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*actualChemicalHolonomyDrift R h u a) 0)
    (U:HasDerivAt τt (τ*u) 0)
    (B:∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt t))
    (probe:Flavors)(u':ℂ)(g:ℕ)(n:Fin 4→ℤ):
    HasDerivAt (fun t=>actualAllGenusSquaredOrbitalLogRate g n k (Yt t) (zt t)
      (actualCramerChemicalHolonomyDrift k (Yt t) (zt t) probe u') probe)
      (actualPhysicalAllGenusLogHessian g n R h u probe u') 0:=by
  let vt(t:ℂ):CoeffPoint N:=actualCramerChemicalHolonomyDrift k (Yt t) (zt t) probe u'
  have v0:vt 0=actualChemicalHolonomyDrift R probe u':=by
    unfold vt
    rw [Y0,z0,actual_cramer_drift_eq_physical R probe u']
  have E(i:CoeffIndex N):HasDerivAt (fun t=>vt t i) (actualMixedChemicalHolonomyDrift R h u probe u' i) 0:=
    actual_mixed_chemical_holonomy_probe_derivative Y0 z0 τ0 ny D R V U B probe u' i
  exact actual_all_genus_squared_log_rate_mixed_derivative Y0 z0 v0 ny L D V E R probe g n

#print axioms actual_physical_gauge_log_rate_mixed_path_derivative
#print axioms actual_physical_all_genus_log_hessian_symm
#print axioms actual_active_all_genus_probe_rate_mixed_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
