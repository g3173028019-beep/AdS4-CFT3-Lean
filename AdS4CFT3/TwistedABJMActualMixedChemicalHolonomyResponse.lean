import AdS4CFT3.TwistedABJMActualMixedChemicalEdgeCurvature
import AdS4CFT3.TwistedABJMPhysicalFiniteCramerResponse
import AdS4CFT3.TwistedABJMActualWilsonChemicalHolonomyResponse
/-! # Exact mixed response of the genuine microscopic logarithmic drift

An active original Bethe root has nonsingular true J.
Its unique physical log drift for each chemical and
topological source is therefore given by Cramer's actual
finite solution (no chart or determinant approximation).
Along any smooth genuine branch in direction (h,u), the
varying probe drift in direction (h',u') is differentiable
and its derivative satisfies J a=b'−J'v. The explicit
four-letter mixed edge curvature from the prior module
computes its full source, symmetric in the two physical
source directions. N² actual matter pairs included, no
Chern–Simons/topological derivative omitted: their log
source is constant. The derivative of the true linear
response is thus a uniquely determined symmetric Hessian
entry of the log-root germ, at every active root. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix Filter
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}{z:CoeffPoint N}

theorem actual_active_logJacobian_det_ne_zero(R:ActiveOriginalVacuum k τ Y z):
    (originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).det≠0:=by
  intro E
  have H:(originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det=0:=by
    rw [original_on_solutions R.1.2.2.2,E]
  apply R.2
  simp [handleElement,H]

def actualCramerChemicalHolonomyDrift(k:ℕ)(Y:Flavors)(z:CoeffPoint N)(h:Flavors)(u:ℂ):CoeffPoint N:=
  physicalCramerSolution (originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z))
    (microscopicChemicalHolonomySource Y z h u)

theorem actual_cramer_drift_eq_physical(R:ActiveOriginalVacuum k τ Y z)(h:Flavors)(u:ℂ):
    actualCramerChemicalHolonomyDrift k Y z h u=actualChemicalHolonomyDrift R h u:=by
  symm
  exact physical_cramer_solution_unique _ _ _ (actual_active_logJacobian_det_ne_zero R)
    (actual_chemical_holonomy_drift_solves R h u)

def actualMixedChemicalHolonomyDrift(R:ActiveOriginalVacuum k τ Y z)(h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):CoeffPoint N:=
  physicalCramerSolution (originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z))
    (actualMixedChemicalHolonomyRHS Y z (actualChemicalHolonomyDrift R h u)
      (actualChemicalHolonomyDrift R probe u') h probe)

theorem actual_mixed_chemical_holonomy_drift_solves(R:ActiveOriginalVacuum k τ Y z)(h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):
    (originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec (actualMixedChemicalHolonomyDrift R h u probe u')=
      actualMixedChemicalHolonomyRHS Y z (actualChemicalHolonomyDrift R h u)
        (actualChemicalHolonomyDrift R probe u') h probe:=
  physical_cramer_solution_solves _ _ (actual_active_logJacobian_det_ne_zero R)

theorem actual_mixed_chemical_holonomy_drift_symmetric(R:ActiveOriginalVacuum k τ Y z)(h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):
    actualMixedChemicalHolonomyDrift R h u probe u'=actualMixedChemicalHolonomyDrift R probe u' h u:=by
  unfold actualMixedChemicalHolonomyDrift
  rw [actual_mixed_chemical_holonomy_rhs_symmetric]

theorem actual_mixed_chemical_holonomy_drift_barycenters(R:ActiveOriginalVacuum k τ Y z)
    (h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):
    (k:ℂ)*((∑j:Fin N,actualMixedChemicalHolonomyDrift R h u probe u' (.inr j))-
      (∑i:Fin N,actualMixedChemicalHolonomyDrift R h u probe u' (.inl i)))=0:=by
  let a:=actualMixedChemicalHolonomyDrift R h u probe u'
  let f(i j:Fin N):ℂ:=actualMixedEdgeCurvature Y (z (.inr j)/z (.inl i))
    (actualChemicalHolonomyDrift R h u (.inr j)-actualChemicalHolonomyDrift R h u (.inl i))
    (actualChemicalHolonomyDrift R probe u' (.inr j)-actualChemicalHolonomyDrift R probe u' (.inl i)) h probe
  have E:=actual_mixed_chemical_holonomy_drift_solves R h u probe u'
  have L(i:Fin N):(k:ℂ)*a (.inl i)+(∑j:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(a (.inr j)-a (.inl i)))=∑j:Fin N,f i j:=by
    have T:=congrFun E (.inl i)
    rw [original_lower_log_action] at T
    exact T
  have H(j:Fin N):(k:ℂ)*a (.inr j)+(∑i:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(a (.inr j)-a (.inl i)))=∑i:Fin N,f i j:=by
    have T:=congrFun E (.inr j)
    rw [original_upper_log_action] at T
    exact T
  have L':=(sum_congr (rfl:(univ:Finset (Fin N))=univ) (fun i _=>L i))
  have H':=(sum_congr (rfl:(univ:Finset (Fin N))=univ) (fun j _=>H j))
  simp only [sum_add_distrib,←mul_sum] at L' H'
  rw [Finset.sum_comm (f:=fun j i=>tangentEdge Y (z (.inr j)/z (.inl i))*(a (.inr j)-a (.inl i))),
    Finset.sum_comm (f:=fun j i=>f i j)] at H'
  change (k:ℂ)*((∑j:Fin N,a (.inr j))-(∑i:Fin N,a (.inl i)))=0
  linear_combination H'-L'

theorem actual_mixed_chemical_holonomy_probe_derivative
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}{u:ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (R:ActiveOriginalVacuum k τ Y z)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*actualChemicalHolonomyDrift R h u a) 0)
    (U:HasDerivAt τt (τ*u) 0)
    (B:∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt t))
    (probe:Flavors)(u':ℂ)(i:CoeffIndex N):
    HasDerivAt (fun t=>actualCramerChemicalHolonomyDrift k (Yt t) (zt t) probe u' i)
      (actualMixedChemicalHolonomyDrift R h u probe u' i) 0:=by
  let w:=actualChemicalHolonomyDrift R h u
  let v:=actualChemicalHolonomyDrift R probe u'
  let Mt(t:ℂ):Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=originalLogJacobian (k:ℂ) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t))
  let M:=originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)
  let M':=actualLogJacobianRate Y z w h
  let bt(t:ℂ):CoeffPoint N:=microscopicChemicalHolonomySource (Yt t) (zt t) probe u'
  let b:=microscopicChemicalHolonomySource Y z probe u'
  let b':=microscopicChemicalHolonomySourceRate Y z w h probe
  let a:=actualMixedChemicalHolonomyDrift R h u probe u'
  have M0:Mt 0=M:=by simp only [Mt,M,Y0,z0]
  have b0:bt 0=b:=by simp only [bt,b,Y0,z0]
  have MD(i j:CoeffIndex N):HasDerivAt (fun t=>Mt t i j) (M' i j) 0:=
    actual_log_jacobian_entry_path_derivative Y0 z0 ny D V R.1.2.2.1 i j
  have BD(i:CoeffIndex N):HasDerivAt (fun t=>bt t i) (b' i) 0:=
    actual_microscopic_source_rate Y0 z0 ny D V R.1.2.2.1 probe u' i
  have nd:M.det≠0:=actual_active_logJacobian_det_ne_zero R
  have X:M.mulVec v=b:=actual_chemical_holonomy_drift_solves R probe u'
  have A:M.mulVec a=b'-M'.mulVec v:=by
    change M.mulVec a=microscopicChemicalHolonomySourceRate Y z w h probe-(actualLogJacobianRate Y z w h).mulVec v
    rw [actual_mixed_chemical_holonomy_rhs_difference]
    exact actual_mixed_chemical_holonomy_drift_solves R h u probe u'
  have C:=physical_cramer_coordinate_rate_unique nd v a X A Mt bt M0 b0 MD BD
  have E:=physical_cramer_coordinate_path_derivative M0 b0 nd MD BD i
  rw [C] at E
  exact E

theorem actual_probe_drift_physical_nearby {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{τt:ℂ→ℂ}
    (B:∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt t))
    (probe:Flavors)(u:ℂ):
    ∀ᶠt:ℂ in 𝓝 0,∃R:ActiveOriginalVacuum k (τt t) (Yt t) (zt t),
      actualCramerChemicalHolonomyDrift k (Yt t) (zt t) probe u=actualChemicalHolonomyDrift R probe u:=by
  filter_upwards [B] with t R
  exact ⟨R,actual_cramer_drift_eq_physical R probe u⟩

#print axioms actual_mixed_chemical_holonomy_drift_symmetric
#print axioms actual_mixed_chemical_holonomy_drift_barycenters
#print axioms actual_mixed_chemical_holonomy_probe_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
