import AdS4CFT3.TwistedABJMActualChemicalHolonomyLinearResponse
import AdS4CFT3.TwistedABJMActualAllGenusWilsonSelection
import Mathlib.Analysis.Calculus.Deriv.ZPow
/-! # All integer-winding physical Wilson response on a genuine active branch

The complete microscopic mass and topological source equation
Jw=b determines the actual log-holonomy drift at an active
Bethe root. For the original power-sum Wilson loops, including
negative windings, the derivative is then the genuine
observable d∑ x_i^d w_i, respectively d∑ y_j^d w_j. All
finite mixed-node multi-traces follow by the product rule
without dividing by possibly zero Wilson expectation values.
These are local orbital responses, not a differentiation of
the whole signed index through a singular boundary. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix Filter
variable {N k:ℕ}{Y:Flavors}{τ:ℂ}{z w:CoeffPoint N}

def actualWilsonLogVelocity (upper:Bool)(d:ℤ)(z w:CoeffPoint N):ℂ:=
  if upper then ∑i:Fin N,z (.inr i)^d*((d:ℂ)*w (.inr i))
    else ∑i:Fin N,z (.inl i)^d*((d:ℂ)*w (.inl i))

def actualRootWilsonTrace (upper:Bool)(d:ℤ)(z:CoeffPoint N):ℂ:=
  if upper then actualRootUpperWilson d z else actualRootLowerWilson d z

theorem actual_zpow_log_path_derivative {f:ℂ→ℂ}{x v:ℂ}
    (F:f 0=x)(nx:x≠0)(D:HasDerivAt f (x*v) 0)(d:ℤ):
    HasDerivAt (fun t=>f t^d) (x^d*((d:ℂ)*v)) 0:=by
  apply ((hasDerivAt_zpow d x (Or.inl nx)).comp_of_eq 0 D F.symm).congr_deriv
  have E:x^(d-1)*x=x^d:=by
    calc
      _=x^(d-1)*x^(1:ℤ):=by rw [zpow_one]
      _=x^(d-1+1):=(zpow_add₀ nx _ _).symm
      _=x^d:=by congr 1;ring
  calc
    _=(x^(d-1)*x)*((d:ℂ)*v):=by ring
    _=_:=by rw [E]

theorem actual_root_wilson_response {zt:ℂ→CoeffPoint N}(z0:zt 0=z)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (nz:∀a:CoeffIndex N,z a≠0)(upper:Bool)(d:ℤ):
    HasDerivAt (fun t=>actualRootWilsonTrace upper d (zt t)) (actualWilsonLogVelocity upper d z w) 0:=by
  cases upper
  · change HasDerivAt (fun t=>∑i:Fin N,zt t (.inl i)^d)
      (∑i:Fin N,z (.inl i)^d*((d:ℂ)*w (.inl i))) 0
    apply HasDerivAt.fun_sum
    intro i _
    exact actual_zpow_log_path_derivative (congrFun z0 (.inl i)) (nz (.inl i)) (V (.inl i)) d
  · change HasDerivAt (fun t=>∑i:Fin N,zt t (.inr i)^d)
      (∑i:Fin N,z (.inr i)^d*((d:ℂ)*w (.inr i))) 0
    apply HasDerivAt.fun_sum
    intro i _
    exact actual_zpow_log_path_derivative (congrFun z0 (.inr i)) (nz (.inr i)) (V (.inr i)) d

theorem actual_wilson_response_weyl (upper:Bool)(d:ℤ){z z' w w':CoeffPoint N}
    (ez ey:Equiv.Perm (Fin N))
    (Z1:lowerTuple z=lowerTuple z'∘ez)(Z2:upperTuple z=upperTuple z'∘ey)
    (V1:lowerTuple w=lowerTuple w'∘ez)(V2:upperTuple w=upperTuple w'∘ey):
    actualWilsonLogVelocity upper d z w=actualWilsonLogVelocity upper d z' w':=by
  cases upper
  · change (∑i:Fin N,(lowerTuple z i)^d*((d:ℂ)*lowerTuple w i))=_
    rw [Z1,V1]
    exact Equiv.sum_comp ez (fun i=>(lowerTuple z' i)^d*((d:ℂ)*lowerTuple w' i))
  · change (∑i:Fin N,(upperTuple z i)^d*((d:ℂ)*upperTuple w i))=_
    rw [Z2,V2]
    exact Equiv.sum_comp ey (fun i=>(upperTuple z' i)^d*((d:ℂ)*upperTuple w' i))

theorem actual_root_multitrace_response {J:Type*}[Fintype J]{zt:ℂ→CoeffPoint N}(z0:zt 0=z)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (nz:∀a:CoeffIndex N,z a≠0)(upper:J→Bool)(d:J→ℤ):
    HasDerivAt (fun t=>∏a:J,actualRootWilsonTrace (upper a) (d a) (zt t))
      (∑a:J,actualWilsonLogVelocity (upper a) (d a) z w*
        ∏b∈univ.erase a,actualRootWilsonTrace (upper b) (d b) z) 0:=by
  have E:=HasDerivAt.fun_finsetProd (u:=(univ:Finset J))
    (fun a _=>actual_root_wilson_response z0 V nz (upper a) (d a))
  rw [z0] at E
  exact E.congr_deriv (by simp only [smul_eq_mul,mul_comm])

def actualChemicalHolonomyDrift (V:ActiveOriginalVacuum k τ Y z)(h:Flavors)(u:ℂ):CoeffPoint N:=
  Classical.choose (active_actual_chemical_holonomy_drift_unique V h u).exists

theorem actual_chemical_holonomy_drift_solves (V:ActiveOriginalVacuum k τ Y z)(h:Flavors)(u:ℂ):
    (originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec (actualChemicalHolonomyDrift V h u)=
      microscopicChemicalHolonomySource Y z h u:=
  Classical.choose_spec (active_actual_chemical_holonomy_drift_unique V h u).exists

theorem actual_branch_chemical_holonomy_drift_identifies
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}{u:ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (U:HasDerivAt τt (τ*u) 0)
    (R:ActiveOriginalVacuum k τ Y z)
    (B:∀ᶠt:ℂ in 𝓝 0,solutions k (τt t) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t))):
    w=actualChemicalHolonomyDrift R h u:=by
  have W:=actual_branch_chemical_holonomy_linear_system Y0 z0 τ0 ny D V U R.1.2.2.1 R.1.2.2.2 B
  have J:=actual_chemical_holonomy_drift_solves R h u
  obtain ⟨v,hv,uniq⟩:=active_actual_chemical_holonomy_drift_unique R h u
  exact (uniq w W).trans (uniq _ J).symm

theorem actual_active_wilson_chemical_holonomy_response
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}{u:ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (U:HasDerivAt τt (τ*u) 0)
    (R:ActiveOriginalVacuum k τ Y z)
    (B:∀ᶠt:ℂ in 𝓝 0,solutions k (τt t) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t)))
    (upper:Bool)(d:ℤ):
    HasDerivAt (fun t=>actualRootWilsonTrace upper d (zt t))
      (actualWilsonLogVelocity upper d z (actualChemicalHolonomyDrift R h u)) 0:=by
  have nz(a:CoeffIndex N):z a≠0:=by cases a with
    | inl i=>exact R.1.2.2.1.1 i
    | inr j=>exact R.1.2.2.1.2.1 j
  have E:=actual_branch_chemical_holonomy_drift_identifies Y0 z0 τ0 ny D V U R B
  rw [←E]
  exact actual_root_wilson_response z0 V nz upper d

#print axioms actual_root_wilson_response
#print axioms actual_root_multitrace_response
#print axioms actual_active_wilson_chemical_holonomy_response
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
