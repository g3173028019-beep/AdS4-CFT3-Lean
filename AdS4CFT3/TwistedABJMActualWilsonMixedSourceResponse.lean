import AdS4CFT3.TwistedABJMActualMixedChemicalHolonomyResponse
/-! # Exact mixed chemical/topological derivative of physical Wilson traces

For the original integer-winding Wilson trace, the first
probe derivative on the actual root log drift v is
  d Σ_i z_i^d v_i.
Its derivative in another genuine source direction w is
  d Σ_i z_i^d (d w_i v_i+a_i),
where a is the unique true microscopic mixed log curvature.
All integer powers (including negative and zero) are
retained, no division by a possibly zero Wilson observable.
The original full-node sum, not an independent formal
trace variable, has a symmetric mixed rate. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}{z w v a:CoeffPoint N}

def actualWilsonMixedLogRate(upper:Bool)(d:ℤ)(z w v a:CoeffPoint N):ℂ:=
  if upper then ∑i:Fin N,z (.inr i)^d*((d:ℂ)*((d:ℂ)*w (.inr i)*v (.inr i)+a (.inr i)))
    else ∑i:Fin N,z (.inl i)^d*((d:ℂ)*((d:ℂ)*w (.inl i)*v (.inl i)+a (.inl i)))

theorem actual_wilson_mixed_log_rate_symmetric(upper:Bool)(d:ℤ)(z w v a:CoeffPoint N):
    actualWilsonMixedLogRate upper d z w v a=actualWilsonMixedLogRate upper d z v w a:=by
  cases upper <;>unfold actualWilsonMixedLogRate <;>simp only [Bool.false_eq_true,if_false,if_true] <;>
    apply sum_congr rfl <;>intro i _ <;>ring

theorem actual_wilson_log_velocity_path_derivative {zt vt:ℂ→CoeffPoint N}(z0:zt 0=z)(v0:vt 0=v)
    (nz:∀i,z i≠0)
    (W:∀i:CoeffIndex N,HasDerivAt (fun t=>zt t i) (z i*w i) 0)
    (V:∀i:CoeffIndex N,HasDerivAt (fun t=>vt t i) (a i) 0)(upper:Bool)(d:ℤ):
    HasDerivAt (fun t=>actualWilsonLogVelocity upper d (zt t) (vt t)) (actualWilsonMixedLogRate upper d z w v a) 0:=by
  have E(i:CoeffIndex N):HasDerivAt (fun t=>zt t i^d*((d:ℂ)*vt t i))
      (z i^d*((d:ℂ)*((d:ℂ)*w i*v i+a i))) 0:=by
    have Q:=(actual_zpow_log_path_derivative (congrFun z0 i) (nz i) (W i) d).mul ((V i).const_mul (d:ℂ))
    rw [z0,v0] at Q
    exact Q.congr_deriv (by ring)
  cases upper
  · change HasDerivAt (fun t=>∑i:Fin N,zt t (.inl i)^d*((d:ℂ)*vt t (.inl i)))
      (∑i:Fin N,z (.inl i)^d*((d:ℂ)*((d:ℂ)*w (.inl i)*v (.inl i)+a (.inl i)))) 0
    exact HasDerivAt.fun_sum (fun i _=>E (.inl i))
  · change HasDerivAt (fun t=>∑i:Fin N,zt t (.inr i)^d*((d:ℂ)*vt t (.inr i)))
      (∑i:Fin N,z (.inr i)^d*((d:ℂ)*((d:ℂ)*w (.inr i)*v (.inr i)+a (.inr i)))) 0
    exact HasDerivAt.fun_sum (fun i _=>E (.inr i))

def actualPhysicalWilsonMixedSourceRate (R:ActiveOriginalVacuum k τ Y z)(h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ)
    (upper:Bool)(d:ℤ):ℂ:=
  actualWilsonMixedLogRate upper d z (actualChemicalHolonomyDrift R h u) (actualChemicalHolonomyDrift R probe u')
    (actualMixedChemicalHolonomyDrift R h u probe u')

theorem actual_physical_wilson_mixed_source_rate_symmetric
    (R:ActiveOriginalVacuum k τ Y z)(h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ)(upper:Bool)(d:ℤ):
    actualPhysicalWilsonMixedSourceRate R h u probe u' upper d=actualPhysicalWilsonMixedSourceRate R probe u' h u upper d:=by
  unfold actualPhysicalWilsonMixedSourceRate
  rw [actual_wilson_mixed_log_rate_symmetric,actual_mixed_chemical_holonomy_drift_symmetric]

theorem actual_physical_wilson_mixed_source_derivative
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}{u:ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (R:ActiveOriginalVacuum k τ Y z)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*actualChemicalHolonomyDrift R h u a) 0)
    (U:HasDerivAt τt (τ*u) 0)
    (B:∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt t))
    (probe:Flavors)(u':ℂ)(upper:Bool)(d:ℤ):
    HasDerivAt (fun t=>actualWilsonLogVelocity upper d (zt t) (actualCramerChemicalHolonomyDrift k (Yt t) (zt t) probe u'))
      (actualPhysicalWilsonMixedSourceRate R h u probe u' upper d) 0:=by
  let vt(t:ℂ):CoeffPoint N:=actualCramerChemicalHolonomyDrift k (Yt t) (zt t) probe u'
  have v0:vt 0=actualChemicalHolonomyDrift R probe u':=by
    unfold vt
    rw [Y0,z0,actual_cramer_drift_eq_physical R probe u']
  have nz(i:CoeffIndex N):z i≠0:=by cases i with
    | inl i=>exact R.1.2.2.1.1 i
    | inr j=>exact R.1.2.2.1.2.1 j
  have E(i:CoeffIndex N):HasDerivAt (fun t=>vt t i) (actualMixedChemicalHolonomyDrift R h u probe u' i) 0:=
    actual_mixed_chemical_holonomy_probe_derivative Y0 z0 τ0 ny D R V U B probe u' i
  exact actual_wilson_log_velocity_path_derivative z0 v0 nz V E upper d

#print axioms actual_physical_wilson_mixed_source_rate_symmetric
#print axioms actual_physical_wilson_mixed_source_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
