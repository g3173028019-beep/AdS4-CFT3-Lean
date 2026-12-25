import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantBoundary
/-!
# Actual source-free coupled longitudinal invariants from continued polar masters
The physical inverse basis is defined without any causal
sign restriction. If the genuine continued polar normal
solutions have zero individual Robin sources, their
recombined true coupled metric/electric invariants obey
both original source-free UV rows. A nonzero normal trace
in at least one master cannot disappear in recombination.
This is the first original longitudinal physical reconstruction
of the actual damped polar modes.
-/
noncomputable section
set_option maxHeartbeats 140000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

theorem actual_source_free_invariants {a K:ℝ} (ha:0≤a) (K0:0<K)
    {s:ℂ} {Y D X Q:ℝ→ℂ}
    (A:Regular a K (rootP a K) s Y D) (B:Regular a K (rootM a K) s X Q)
    (P:robin K (rootP a K) s Y D=0) (M:robin K (rootM a K) s X Q=0)
    (N:Y 0≠0∨X 0≠0):
    let ψ:=invPsi (rootP a K) (rootM a K) Y X
    let ψd:=invPsi (rootP a K) (rootM a K) D Q
    let v:=invV a (rootP a K) (rootM a K) Y X
    let vd:=invSlopeV a (rootP a K) (rootM a K) Y D X Q
    InvariantPair a K (rootP a K) (rootM a K) s ψ ψd v vd∧
    ψd 0-s*ψ 0+(3*(1+(a:ℂ))/(K:ℂ))*ψ 0+4/(K:ℂ)*v 0=0∧
    vd 0-s*v 0=0∧(ψ 0≠0∨v 0≠0):=by
  let c:=rootP a K
  let e:=rootM a K
  have ce:c≠e:=(roots_order ha K0.le).2.2.ne'
  have sum:c+e=3*(1+a):=root_sum a K
  have prod:c*e= -4*a*K:=root_product ha K0.le
  have P0:robin K c s Y D=(K:ℂ)*(-(c:ℂ)*(0:ℂ)/8-(1:ℝ)*(0:ℂ)):=by simpa using P
  have M0:robin K e s X Q=(K:ℂ)*(-(e:ℂ)*(0:ℂ)/8-(1:ℝ)*(0:ℂ)):=by simpa using M
  obtain ⟨H,Z⟩:=source_rows_coupled K0.ne' ce sum prod P0 M0
  simp only [mul_zero,neg_zero,zero_div] at H Z
  refine ⟨global_invariant_pair ce A B,H,Z,?_⟩
  by_contra F
  push_neg at F
  obtain ⟨R,T⟩:=invariant_forward (a:=a) (u:=0) ce Y X
  rw [F.1,F.2,mul_zero,add_zero] at R T
  exact N.elim (fun n=>n R.symm) (fun n=>n T.symm)

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
