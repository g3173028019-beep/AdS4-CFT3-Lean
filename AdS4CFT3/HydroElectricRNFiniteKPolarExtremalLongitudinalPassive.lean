import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalPositiveReal
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalCoupledUV
import AdS4CFT3.HydroElectricRNFiniteKPolarLongitudinalSpectrum
/-!
# Physical longitudinal extremal positive-real admittance

At fixed zero metric source the true canonical boundary
density is a strictly positively weighted sum of the
normalized unit physical Robin fields. This identity
holds for every actual coupled invariant solution and its
full physical normal-data dictionary at a=3. Therefore
the physical −s times density response is positive-real
throughout the nonzero closed retarded half-plane.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

def zeroLabMetric:MetricSources:=⟨0,0,0,0⟩
def unitLabElectric (F:ExtremePhysicalFamily):ElectricSources:=⟨(F.K:ℂ)⁻¹,0⟩

lemma lab_metric_zero (F:ExtremePhysicalFamily) (s:ℂ):F.h s zeroLabMetric=0:=by
  simp [ExtremePhysicalFamily.h,invMetric,zeroLabMetric]
lemma lab_electric_unit (F:ExtremePhysicalFamily) (s:ℂ):F.z s (unitLabElectric F)=1:=by
  have k0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  unfold ExtremePhysicalFamily.z invElectric unitLabElectric
  dsimp only
  have E:=F.K_eq
  field_simp [k0]
  linear_combination (norm:=ring) -E

theorem actual_extremal_longitudinal_positive_real {K ν:ℝ} {s:ℂ}
    (K0:0<K) (ν0:ν≠0) (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} {P:NormalCoefficients}
    (A:InvariantPair 3 K (rootP 3 K) (rootM 3 K) s ψ ψd v vd)
    (B:CoupledUV 3 K ν s 0 1 zeroLabMetric P ψ ψd v vd):
    0<(-s*P.a_t).re:=by
  let c:=rootP 3 K
  let e:=rootM 3 K
  have signs:=root_signs (by norm_num:0<(3:ℝ)) K0
  have ce:c≠e:=(roots_order (by norm_num:0≤(3:ℝ)) K0.le).2.2.ne'
  have diff:0<c-e:=by dsimp [c,e];linarith [signs.1,signs.2]
  have α:0<weightP c e:=div_pos (neg_pos.mpr signs.2) diff
  have β:0<weightM c e:=div_pos signs.1 diff
  have sum:c+e=3*(1+3):=root_sum 3 K
  have prod:c*e= -4*3*K:=root_product (by norm_num:0≤(3:ℝ)) K0.le
  have sm:e+c=3*(1+3):=by rw [add_comm,sum]
  have pr:e*c= -4*3*K:=by rw [mul_comm,prod]
  obtain ⟨rp,rm⟩:=roots (by norm_num:0≤(3:ℝ)) K0.le
  obtain ⟨Hp,Y,D,Rp,yp,_,_⟩:=ext_actual_global_regular K0 rp S s0 1
  obtain ⟨Hm,X,E,Rm,xm,_,_⟩:=ext_actual_global_regular K0 rm S s0 1
  have yp':robin K c s Y D=1:=yp
  have xm':robin K e s X E=1:=xm
  let g:ℂ:= -(K:ℂ)*(ν:ℂ)
  have ypS:robin K c s (fun u=>g*Y u) (fun u=>g*D u)=g:=by rw [robin_scale,yp',mul_one]
  have xmS:robin K e s (fun u=>g*X u) (fun u=>g*E u)=g:=by rw [robin_scale,xm',mul_one]
  obtain ⟨AP,AM⟩:=invariant_to_master ce A
  have hp:robin K c s (makeMaster 3 c ψ v) (makeSlope 3 c ψ ψd vd)=g:=by
    simpa [g] using invariant_to_robin K0.ne' sum prod B.metricSource B.electricSource
  have hm:robin K e s (makeMaster 3 e ψ v) (makeSlope 3 e ψ ψd vd)=g:=by
    simpa [g] using invariant_to_robin K0.ne' sm pr B.metricSource B.electricSource
  have EP:=arbitrary_extremal_regular_unique K0 rp S s0 AP (Rp.scale g) (hp.trans ypS.symm)
    (show (0:ℝ)∈Icc 0 1 by norm_num)
  have EM:=arbitrary_extremal_regular_unique K0 rm S s0 AM (Rm.scale g) (hm.trans xmS.symm)
    (show (0:ℝ)∈Icc 0 1 by norm_num)
  change mixing 3 c 0*ψ 0+v 0=g*Y 0 at EP
  change mixing 3 e 0*ψ 0+v 0=g*X 0 at EM
  have D0:=B.densityReadout
  simp [zeroLabMetric] at D0
  have n0:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  have k0:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0.ne'
  have ce0:(c:ℂ)-(e:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast ce)
  have readout:P.a_t=(weightP c e:ℂ)*Y 0+(weightM c e:ℂ)*X 0:=by
    unfold mixing at EP EM
    simp only [ofReal_zero,mul_zero,sub_zero] at EP EM
    unfold weightP weightM
    push_cast
    have H:(c:ℂ)*v 0-(e:ℂ)*v 0=g*((c:ℂ)*X 0-(e:ℂ)*Y 0):=by
      linear_combination (norm:=ring) (c:ℂ)*EM-(e:ℂ)*EP
    rw [D0] at H
    unfold g at H
    have E: (-(K:ℂ)*(ν:ℂ))*((c:ℂ)-(e:ℂ))*P.a_t=
        (-(K:ℂ)*(ν:ℂ))*((c:ℂ)*X 0-(e:ℂ)*Y 0):=by linear_combination (norm:=ring) H
    have J:=mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr k0) n0) (by
      simpa only [mul_assoc] using E)
    field_simp [ce0]
    linear_combination (norm:=ring) J
  have p:=actual_extremal_polar_positive_real K0 rp S s0 Rp yp'
  have m:=actual_extremal_polar_positive_real K0 rm S s0 Rm xm'
  rw [readout,show -s*((weightP c e:ℂ)*Y 0+(weightM c e:ℂ)*X 0)=
    (weightP c e:ℂ)*(-s*Y 0)+(weightM c e:ℂ)*(-s*X 0) by ring]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact add_pos (mul_pos α p) (mul_pos β m)

theorem ExtremePhysicalFamily.actual_longitudinal_admittance_positive (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd ∧
      CoupledUV 3 F.K F.μ s 0 1 zeroLabMetric
        (F.normalFromPair s zeroLabMetric (unitLabElectric F) ψ v) ψ ψd v vd∧
      0<(-s*(F.normalFromPair s zeroLabMetric (unitLabElectric F) ψ v).a_t).re:=by
  obtain ⟨ψ,ψd,v,vd,A,B,_⟩:=F.actual_coupled_extremal S s0 zeroLabMetric (unitLabElectric F)
  rw [lab_metric_zero,lab_electric_unit] at B
  exact ⟨ψ,ψd,v,vd,A,B,actual_extremal_longitudinal_positive_real F.Kpos F.μ0.ne' S s0 A B⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
