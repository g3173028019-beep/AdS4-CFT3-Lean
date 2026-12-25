import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalLongitudinalPassive
/-!
# Actual full extremal longitudinal energy/charge response matrix

For arbitrary true coupled physical UV invariant sources h,z,
both source-normalized polar Robin masters give their exact
full fixed-source two-response matrix. The metric-dependent
normal-coordinate contact is separated from the genuine
charge response. This is the physical basis needed before
rotating the electric-magnetic boundary source graph.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def extremalEnergyReadout (M:MetricSources) (P:NormalCoefficients):ℂ:=P.tt-4*M.yy
def extremalChargeReadout (K ν:ℝ) (M:MetricSources) (P:NormalCoefficients):ℂ:=
  P.a_t-3/(ν:ℂ)*M.yy+3/(2*(ν:ℂ))*M.tt

theorem actual_extremal_longitudinal_matrix {K ν:ℝ} {s:ℂ}
    (K0:0<K) (ν0:ν≠0) (S:0≤s.re) (s0:s≠0):
    ∃x y:ℂ,
      (∃Y D:ℝ→ℂ,Regular 3 K (rootP 3 K) s Y D∧robin K (rootP 3 K) s Y D=1∧Y 0=x)∧
      (∃X E:ℝ→ℂ,Regular 3 K (rootM 3 K) s X E∧robin K (rootM 3 K) s X E=1∧X 0=y)∧
      let R:=Longitudinal.response 3 (K:ℂ) (ν:ℂ) (rootP 3 K:ℂ) (rootM 3 K:ℂ) x y
      ∀h z:ℂ,∀M:MetricSources,∀P:NormalCoefficients,∀ψ ψd v vd:ℝ→ℂ,
        InvariantPair 3 K (rootP 3 K) (rootM 3 K) s ψ ψd v vd→
        CoupledUV 3 K ν s h z M P ψ ψd v vd→
        extremalEnergyReadout M P=R.energy h z∧
        extremalChargeReadout K ν M P=R.charge h z-3/(2*(ν:ℂ)*(K:ℂ))*h:=by
  let c:=rootP 3 K
  let e:=rootM 3 K
  have ce:c≠e:=(roots_order (by norm_num:0≤(3:ℝ)) K0.le).2.2.ne'
  have sum:c+e=3*(1+3):=root_sum 3 K
  have prod:c*e= -4*3*K:=root_product (by norm_num:0≤(3:ℝ)) K0.le
  have sm:e+c=3*(1+3):=by rw [add_comm,sum]
  have pr:e*c= -4*3*K:=by rw [mul_comm,prod]
  have k0:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0.ne'
  have n0:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  have ce0:(c:ℂ)≠(e:ℂ):=by exact_mod_cast ce
  obtain ⟨rp,rm⟩:=roots (by norm_num:0≤(3:ℝ)) K0.le
  obtain ⟨H,Y,D,A,ys,_,_⟩:=ext_actual_global_regular K0 rp S s0 1
  obtain ⟨G,X,E,B,xs,_,_⟩:=ext_actual_global_regular K0 rm S s0 1
  have ys':robin K c s Y D=1:=ys
  have xs':robin K e s X E=1:=xs
  refine ⟨Y 0,X 0,⟨Y,D,A,ys',rfl⟩,⟨X,E,B,xs',rfl⟩,?_⟩
  dsimp only
  intro h z M P ψ ψd v vd I U
  let g:=sourcePlus 3 K ν h z
  let j:=sourceMinus 3 K ν h z
  obtain ⟨IP,IM⟩:=invariant_to_master ce I
  have hp:robin K c s (makeMaster 3 c ψ v) (makeSlope 3 c ψ ψd vd)=g:=
    invariant_to_robin K0.ne' sum prod U.metricSource U.electricSource
  have hm:robin K e s (makeMaster 3 e ψ v) (makeSlope 3 e ψ ψd vd)=j:=
    invariant_to_robin K0.ne' sm pr U.metricSource U.electricSource
  have hps:robin K c s (fun u=>g*Y u) (fun u=>g*D u)=g:=by rw [robin_scale,ys',mul_one]
  have hms:robin K e s (fun u=>j*X u) (fun u=>j*E u)=j:=by rw [robin_scale,xs',mul_one]
  have ep:=arbitrary_extremal_regular_unique K0 rp S s0 IP (A.scale g) (hp.trans hps.symm)
    (show (0:ℝ)∈Icc 0 1 by norm_num)
  have em:=arbitrary_extremal_regular_unique K0 rm S s0 IM (B.scale j) (hm.trans hms.symm)
    (show (0:ℝ)∈Icc 0 1 by norm_num)
  change mixing 3 c 0*ψ 0+v 0=g*Y 0 at ep
  change mixing 3 e 0*ψ 0+v 0=j*X 0 at em
  let p:=extremalEnergyReadout M P
  let q:=extremalChargeReadout K ν M P+3/(2*(ν:ℂ)*(K:ℂ))*h
  have Yeq:ψ 0= -3*p:=by simpa [p,extremalEnergyReadout,show (1:ℂ)+3=4 by norm_num] using U.energyReadout
  have Veq:v 0= -(ν:ℂ)*(K:ℂ)*q+3*h/2:=by
    unfold q extremalChargeReadout
    have F:=U.densityReadout
    norm_num at F ⊢
    rw [F]
    field_simp [k0,n0] <;>ring
  have R₁:traceRow 3 (K:ℂ) (ν:ℂ) (c:ℂ) h z p q (Y 0) 1 g:=by
    constructor
    · rw [←ep,Yeq,Veq]
      unfold mixing
      simp only [ofReal_zero,mul_zero,sub_zero]
      ring
    · unfold g sourcePlus;ring
  have R₂:traceRow 3 (K:ℂ) (ν:ℂ) (e:ℂ) h z p q (X 0) 1 j:=by
    constructor
    · rw [←em,Yeq,Veq]
      unfold mixing
      simp only [ofReal_zero,mul_zero,sub_zero]
      ring
    · unfold j sourceMinus;ring
  have Z:=unique_readout k0 n0 ce0 one_ne_zero one_ne_zero R₁ R₂
  simp only [div_one] at Z
  refine ⟨Z.1,?_⟩
  -- subtract precisely the local metric Ward term from the
  -- physical canonical charge response.
  have E:=Z.2
  change extremalChargeReadout K ν M P+3/(2*(ν:ℂ)*(K:ℂ))*h= _ at E
  exact eq_sub_of_add_eq E

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
