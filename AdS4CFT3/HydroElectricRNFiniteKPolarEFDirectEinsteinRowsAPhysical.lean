import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinVZPhysical
import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinVVRelation
import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinVUPhysical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

theorem efEinstein_temporal_onshell (b:Background) (k:ℂ) (j:EFInvariantJet)
    (φddd vdd vddd:ℂ) (dd:EFComponents)
    (a0:b.a≠0) (q0:b.q≠0) (x0:b.x≠0) (H0:b.H≠0)
    (K:k^2= -b.K) (F:RNBlackeningIdentity b)
    (P:efPResidual b k j=0) (V:efVResidual b k j vdd=0)
    (PD:efPResidualD b k j φddd=0) (VD:efVResidualD b k j vdd vddd=0):
    let r:=efEinsteinResidual b (efFrequency b k) k (efReadout b k j)
      (efReadoutD b k j φddd vdd) (efTimeLongSecond b k j φddd vdd vddd dd)
    r 0 0=0∧r 0 1=0∧r 0 2=0:=by
  dsimp only
  have vu:=efEinsteinVU_offshell b k j φddd vdd vddd dd a0 q0 x0 H0 K F
  rw [P,V,PD,VD] at vu
  simp at vu
  refine ⟨?_,(efEinstein_vu_direct b _ _ _ _ _ a0 x0).trans vu,?_⟩
  · rw [efEinstein_vv_direct b _ _ _ _ _ a0 x0,
      efEinsteinVV_VU_identity b k j φddd vdd _ a0 q0 x0 H0 K F,vu,mul_zero]
  · have e:efTimeLongSecond b k j φddd vdd vddd dd=
        efLongSecond b k j φddd vdd {dd with vv:=efVVDD b k j φddd vdd vddd}:=rfl
    rw [e,efEinstein_vz_direct b _ _ _ _ _ a0 x0,
      efEinsteinVZ_offshell b k j φddd vdd _ a0 q0 x0 H0 K F]
end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
