import AdS4CFT3.TwistedABJMActualCartanResidualSectorMatch
import Mathlib.Analysis.Calculus.Deriv.Basic
/-! # Exact microscopic unwrapped relative-log source Ward identity

A differentiable germ of actual regular original Bethe solutions
must remain on one full logarithmic winding integer when continuous
unwrapped lifts are used. The discrete-lattice separation suffices
locally and therefore does not require a global regular path,
complete vacuum enumeration or invertibility of a particular
microscopic Jacobian. Differentiating the exact global equation gives
k Σ(v'_i-u'_i)+N η'=0. This independently checks the total relative
drift of any actual chemical/topological branch and its continuum
mean if available.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}

theorem local_actual_cartan_log_winding_drift
    {t₀:ℂ}(z:ℂ→CoeffPoint N)(Yt:ℂ→Flavors)(τt:ℂ→ℂ)
    (u v:ℂ→Fin N→ℂ)(η:ℂ→ℂ)(du dv:Fin N→ℂ)(dη:ℂ)
    (DU:∀i,HasDerivAt (fun t=>u t i) (du i) t₀)
    (DV:∀i,HasDerivAt (fun t=>v t i) (dv i) t₀)
    (DE:HasDerivAt η dη t₀)
    (L:∀ᶠt in 𝓝 t₀,(∀i,Complex.exp (u t i)=lowerTuple (z t) i)∧
      (∀j,Complex.exp (v t j)=upperTuple (z t) j)∧Complex.exp (η t)=τt t)
    (R:∀ᶠt in 𝓝 t₀,configurationRegular (Yt t) (lowerTuple (z t)) (upperTuple (z t))∧
      solutions k (τt t) (Yt t) (lowerTuple (z t)) (upperTuple (z t))):
    (N:ℂ)*dη+(k:ℂ)*∑i:Fin N,(dv i-du i)=0:=by
  let W(t:ℂ):ℂ:=(N:ℂ)*η t+(k:ℂ)*actualRelativeUnwrappedLog (u t) (v t)
  have DS:HasDerivAt (fun t=>actualRelativeUnwrappedLog (u t) (v t))
      (∑i:Fin N,(dv i-du i)) t₀:=by
    unfold actualRelativeUnwrappedLog
    exact HasDerivAt.fun_sum (fun i _=>(DV i).sub (DU i))
  have DW:HasDerivAt W ((N:ℂ)*dη+(k:ℂ)*∑i:Fin N,(dv i-du i)) t₀:=
    (DE.const_mul _).add (DS.const_mul _)
  have Q:∀ᶠt in 𝓝 t₀,∃l:ℤ,W t=(l:ℂ)*(2*(Real.pi:ℂ)*I):=by
    filter_upwards [L,R] with t ht hr
    exact actual_relative_cartan_log_winding_exists hr.1 hr.2 (u t) (v t) ht.1 ht.2.1 ht.2.2
  obtain ⟨l,L₀⟩:=Q.self_of_nhds
  have near:∀ᶠt in 𝓝 t₀,‖W t-W t₀‖<2*Real.pi:=by
    have E:Metric.ball (W t₀) (2*Real.pi)∈𝓝 (W t₀):=
      Metric.ball_mem_nhds _ (by positivity)
    have F:∀ᶠt in 𝓝 t₀,W t∈Metric.ball (W t₀) (2*Real.pi):=DW.continuousAt E
    exact F.mono (fun t ht=>by
      change dist (W t) (W t₀)<2*Real.pi at ht
      simpa only [dist_eq_norm] using ht)
  have C:∀ᶠt in 𝓝 t₀,W t=W t₀:=by
    filter_upwards [near,Q] with t close h
    obtain ⟨m,M⟩:=h
    have E:m=l:=by
      by_contra ne
      have F:=cartan_winding_lattice_separation ne
      rw [←M,←L₀] at F
      exact (not_le_of_gt close) F
    rw [M,L₀,E]
  have Zero:HasDerivAt W 0 t₀:=
    (hasDerivAt_const t₀ (W t₀)).congr_of_eventuallyEq C
  exact DW.unique Zero

theorem local_actual_cartan_relative_mean_log_drift
    {t₀:ℂ}(hN:0<N)(hk:0<k)(z:ℂ→CoeffPoint N)(Yt:ℂ→Flavors)(τt:ℂ→ℂ)
    (u v:ℂ→Fin N→ℂ)(η:ℂ→ℂ)(du dv:Fin N→ℂ)(dη:ℂ)
    (DU:∀i,HasDerivAt (fun t=>u t i) (du i) t₀)
    (DV:∀i,HasDerivAt (fun t=>v t i) (dv i) t₀)
    (DE:HasDerivAt η dη t₀)
    (L:∀ᶠt in 𝓝 t₀,(∀i,Complex.exp (u t i)=lowerTuple (z t) i)∧
      (∀j,Complex.exp (v t j)=upperTuple (z t) j)∧Complex.exp (η t)=τt t)
    (R:∀ᶠt in 𝓝 t₀,configurationRegular (Yt t) (lowerTuple (z t)) (upperTuple (z t))∧
      solutions k (τt t) (Yt t) (lowerTuple (z t)) (upperTuple (z t))):
    (∑i:Fin N,(dv i-du i))/(N:ℂ)= -dη/(k:ℂ):=by
  have E:=local_actual_cartan_log_winding_drift z Yt τt u v η du dv dη DU DV DE L R
  field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne',show (k:ℂ)≠0 by exact_mod_cast hk.ne']
  linear_combination E

#print axioms local_actual_cartan_log_winding_drift
#print axioms local_actual_cartan_relative_mean_log_drift
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
