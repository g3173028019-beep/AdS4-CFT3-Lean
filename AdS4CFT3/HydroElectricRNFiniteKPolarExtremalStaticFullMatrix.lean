import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalFullResponseMatrix
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticCoupledUnique
/-!
# Full genuine static polar coupled normal matrix

The static decaying coupled fields are in a different
endpoint class from the dynamic strong regular fields.
The actual static diagonalization and Robin uniqueness
give the full energy and electric normal response matrix
with exactly the same local metric Ward contact.
The normalized physical matrix traces now refer to true
static master solutions, not to an assumed limit.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_static_longitudinal_matrix_of_masters {K ν:ℝ}
    (K0:0<K) (ν0:ν≠0)
    {Y D P X E Q:ℝ→ℂ}
    (A:StaticOuterRegular K (rootP 3 K) Y D P) (ys:P 0+((rootP 3 K/K:ℝ):ℂ)*Y 0=1)
    (B:StaticOuterRegular K (rootM 3 K) X E Q) (xs:Q 0+((rootM 3 K/K:ℝ):ℂ)*X 0=1):
    let R:=Longitudinal.response 3 (K:ℂ) (ν:ℂ) (rootP 3 K:ℂ) (rootM 3 K:ℂ) (Y 0) (X 0)
    ∀h z:ℂ,∀M:MetricSources,∀N:NormalCoefficients,∀ψ ψd v vd:ℝ→ℂ,
      StaticInvariantPair K (rootP 3 K) (rootM 3 K) ψ ψd v vd→
      CoupledUV 3 K ν 0 h z M N ψ ψd v vd→
      extremalEnergyReadout M N=R.energy h z∧
      extremalChargeReadout K ν M N=R.charge h z-3/(2*(ν:ℂ)*(K:ℂ))*h:=by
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
  dsimp only
  intro h z M N ψ ψd v vd I U
  let g:=sourcePlus 3 K ν h z
  let j:=sourceMinus 3 K ν h z
  obtain ⟨IP,IM⟩:=static_invariant_to_master ce I
  have hp:staticMakeMomentum c ψ ψd vd 0+((c/K:ℝ):ℂ)*makeMaster 3 c ψ v 0=g:=by
    simpa [g,sourcePlus,robin,staticMakeMomentum,f] using (invariant_to_robin K0.ne' sum prod U.metricSource U.electricSource)
  have hm:staticMakeMomentum e ψ ψd vd 0+((e/K:ℝ):ℂ)*makeMaster 3 e ψ v 0=j:=by
    simpa [j,sourceMinus,robin,staticMakeMomentum,f] using (invariant_to_robin K0.ne' sm pr U.metricSource U.electricSource)
  have hps:g*P 0+((c/K:ℝ):ℂ)*(g*Y 0)=g:=by
    rw [show g*P 0+((c/K:ℝ):ℂ)*(g*Y 0)=g*(P 0+((c/K:ℝ):ℂ)*Y 0) by ring,ys,mul_one]
  have hms:j*Q 0+((e/K:ℝ):ℂ)*(j*X 0)=j:=by
    rw [show j*Q 0+((e/K:ℝ):ℂ)*(j*X 0)=j*(Q 0+((e/K:ℝ):ℂ)*X 0) by ring,xs,mul_one]
  have ep:makeMaster 3 c ψ v 0=g*Y 0:=(static_outer_unique K0 rp IP (A.scale g) (hp.trans hps.symm)).1 (by norm_num)
  have em:makeMaster 3 e ψ v 0=j*X 0:=(static_outer_unique K0 rm IM (B.scale j) (hm.trans hms.symm)).1 (by norm_num)
  change mixing 3 c 0*ψ 0+v 0=g*Y 0 at ep
  change mixing 3 e 0*ψ 0+v 0=j*X 0 at em
  let p:=extremalEnergyReadout M N
  let q:=extremalChargeReadout K ν M N+3/(2*(ν:ℂ)*(K:ℂ))*h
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
  have C:=unique_readout k0 n0 ce0 one_ne_zero one_ne_zero R₁ R₂
  simp only [div_one] at C
  refine ⟨C.1,?_⟩
  have E:=C.2
  change extremalChargeReadout K ν M N+3/(2*(ν:ℂ)*(K:ℂ))*h= _ at E
  exact eq_sub_of_add_eq E

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
