import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantRadial
import AdS4CFT3.HydroElectricRNFiniteKPolarFullResponse
/-!
# Exact UV source conditions on the true electric polar invariants

The original gauge invariant electric field has an especially
simple physical UV row: v'−s v=−K ν z. The metric invariant
becomes a mixed Robin row, ψ'−sψ+3(1+a)ψ/K+4v/K=−K h/2.
This is obtained from the actual master Robin rows using
the full a-dependent eigenvalue polynomial. Both invariants
exist globally, and determine the physical energy and density
normal coefficients with all local metric contacts.
-/
noncomputable section
open Complex Real Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

lemma source_rows_coupled {a K ν c e:ℝ} {s h z:ℂ} {Y D X Q:ℝ→ℂ}
    (K0:K≠0) (ce:c≠e) (sum:c+e=3*(1+a)) (prod:c*e= -4*a*K)
    (R:robin K c s Y D=(K:ℂ)*(-(c:ℂ)*h/8-(ν:ℂ)*z))
    (T:robin K e s X Q=(K:ℂ)*(-(e:ℂ)*h/8-(ν:ℂ)*z)):
    let ψ:=invPsi c e Y X 0
    let ψd:=invPsi c e D Q 0
    let v:=invV a c e Y X 0
    let vd:=invSlopeV a c e Y D X Q 0
    ψd-s*ψ+(3*(1+(a:ℂ))/(K:ℂ))*ψ+4/(K:ℂ)*v= -(K:ℂ)*h/2 ∧
    vd-s*v= -(K:ℂ)*(ν:ℂ)*z:=by
  have k:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0
  have cne:(c:ℂ)-(e:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast ce)
  have S:(c:ℂ)+(e:ℂ)=3*(1+(a:ℂ)):=by exact_mod_cast sum
  have P:(c:ℂ)*(e:ℂ)=-4*(a:ℂ)*(K:ℂ):=by exact_mod_cast prod
  unfold robin at R T
  push_cast at R T
  dsimp [invPsi,invV,invSlopeV,mixing,gap]
  simp only [ofReal_zero,mul_zero,sub_zero]
  constructor
  · field_simp [k,cne] at ⊢ R T
    linear_combination (norm:=ring) R-T-8*(Y 0-X 0)*S
  · have H:(K:ℂ)*(4*(a:ℂ)*(Y 0-X 0)+(c:ℂ)*Q 0-(e:ℂ)*D 0-
        s*((c:ℂ)*X 0-(e:ℂ)*Y 0)+(K:ℂ)*(ν:ℂ)*z*((c:ℂ)-(e:ℂ)))=0:=by
      field_simp [k] at R T
      linear_combination (norm:=ring) ((c:ℂ)*T-(e:ℂ)*R)/8+(Y 0-X 0)*P
    have H₀:=(mul_eq_zero.mp H).resolve_left k
    field_simp [cne]
    linear_combination (norm:=ring) H₀

lemma invariant_uv_traces {a K ν c e:ℝ} (K0:K≠0) (ce:c≠e)
    (sum:c+e=3*(1+a)) (prod:c*e= -4*a*K)
    (M:MetricSources) (E J:ℂ) {Y X:ℝ→ℂ}
    (Y0:Y 0=fullTrace a K ν c M E J) (X0:X 0=fullTrace a K ν e M E J):
    invPsi c e Y X 0= -3*(E-(1+(a:ℂ))*M.yy) ∧
    invV a c e Y X 0= -(ν:ℂ)*(K:ℂ)*J+(a:ℂ)*(K:ℂ)*M.yy-(a:ℂ)*(K:ℂ)/2*M.tt:=by
  have cne:(c:ℂ)-(e:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast ce)
  have S:(c:ℂ)+(e:ℂ)=3*(1+(a:ℂ)):=by exact_mod_cast sum
  have P:(c:ℂ)*(e:ℂ)=-4*(a:ℂ)*(K:ℂ):=by exact_mod_cast prod
  unfold invPsi invV mixing gap fullTrace at *
  rw [Y0,X0]
  norm_num
  constructor
  · field_simp [cne]
    linear_combination (norm:=ring) (c-(e:ℂ))*M.yy*S
  · field_simp [cne]
    linear_combination (norm:=ring) -2*(c-(e:ℂ))*M.yy*P

structure CoupledUV (a K ν:ℝ) (s h z:ℂ) (M:MetricSources)
    (P:NormalCoefficients) (ψ ψd v vd:ℝ→ℂ):Prop where
  metricSource:ψd 0-s*ψ 0+(3*(1+(a:ℂ))/(K:ℂ))*ψ 0+4/(K:ℂ)*v 0= -(K:ℂ)*h/2
  electricSource:vd 0-s*v 0= -(K:ℂ)*(ν:ℂ)*z
  energyReadout:ψ 0= -3*(P.tt-(1+(a:ℂ))*M.yy)
  densityReadout:v 0= -(ν:ℂ)*(K:ℂ)*P.a_t+(a:ℂ)*(K:ℂ)*M.yy-(a:ℂ)*(K:ℂ)/2*M.tt

set_option maxHeartbeats 400000 in
/-- True coupled radial metric/electric gauge invariant pair
with all physical longitudinal UV source components. -/
theorem PhysicalFamily.actual_coupled_invariants (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (A:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd ∧
      CoupledUV F.a F.K F.μ s (F.h M s) (F.z A s) M (F.normal S M A) ψ ψd v vd:=by
  obtain ⟨Y,D,X,Q,G⟩:=F.actual_full_normal S M A
  have ce:(rootP F.a F.K)≠(rootM F.a F.K):=(roots_order F.apos.le F.Kpos.le).2.2.ne'
  have sum:=root_sum F.a F.K
  have prod:=root_product F.apos.le F.Kpos.le
  have H:=source_rows_coupled F.Kpos.ne' ce sum prod G.plusRobin G.minusRobin
  have T:=invariant_uv_traces F.Kpos.ne' ce sum prod M _ _ G.plusTrace G.minusTrace
  refine ⟨_,_,_,_,global_invariant_pair ce G.plusRegular G.minusRegular,?_⟩
  exact ⟨H.1,H.2,T.1,T.2⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

