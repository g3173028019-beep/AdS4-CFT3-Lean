import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusDensityContinuation
/-! Actual arbitrary two-source fields on the joint analytic charts,
using the original trace dictionary of the same density response. -/
noncomputable section
set_option maxHeartbeats 150000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_continued_two_source_fields {a K ν:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (ν0:ν≠0) {s:ℂ} (P:shearPhysicalP a K s∈shearJointDomain a ha.le hot)
    (Q:photonContinuedP a K s∈photonJointDomain a ha.le hot)
    (N:soundRobinSource a K ha.le hot s≠0) (M:incoherentRobinSource a K ha.le hot s≠0)
    (h z:ℂ):
    let R:=continuedDensityCurve a K ν ha.le hot s
    ∃Y D X V:ℝ→ℂ,
      Regular a K (rootP a K) s Y D∧Regular a K (rootM a K) s X V∧
      robin K (rootP a K) s Y D=sourcePlus a K ν h z∧
      robin K (rootM a K) s X V=sourceMinus a K ν h z∧
      Y 0= -(3/4:ℂ)*(rootP a K:ℂ)*R.energy h z-(ν:ℂ)*(K:ℂ)*R.charge h z+(a:ℂ)*h/2∧
      X 0= -(3/4:ℂ)*(rootM a K:ℂ)*R.energy h z-(ν:ℂ)*(K:ℂ)*R.charge h z+(a:ℂ)*h/2:=by
  dsimp only
  obtain ⟨Y,D,A,Y0,R0⟩:=actual_sound_continued_partner ha hot K0 P
  obtain ⟨X,V,B,X0,T0⟩:=actual_incoherent_continued_partner ha hot K0 Q
  let p:=sourcePlus a K ν h z/soundRobinSource a K ha.le hot s
  let q:=sourceMinus a K ν h z/incoherentRobinSource a K ha.le hot s
  have ce:(rootP a K:ℂ)≠(rootM a K:ℂ):=(by exact_mod_cast (roots_order ha.le K0.le).2.2.ne')
  have T:=amplitudes (a:=(a:ℂ)) (A:=soundRobinValue a K ha.le hot s)
    (B:=incoherentRobinValue a K ha.le hot s) (ofReal_ne_zero.mpr K0.ne')
    (ofReal_ne_zero.mpr ν0) ce N M h z
  have U: continuedDensityCurve a K ν ha.le hot s =
    AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response
      (a:ℂ) (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)
        (soundRobinValue a K ha.le hot s/soundRobinSource a K ha.le hot s)
        (incoherentRobinValue a K ha.le hot s/incoherentRobinSource a K ha.le hot s):=by
    simp only [continuedDensityCurve,soundContinuedPolar,incoherentContinuedPolar,neg_div,neg_neg]
  refine ⟨fun u=>p*Y u,fun u=>p*D u,fun u=>q*X u,fun u=>q*V u,A.scale p,B.scale q,?_,?_,?_,?_⟩
  · rw [robin_scale,R0]
    exact div_mul_cancel₀ _ N
  · rw [robin_scale,T0]
    exact div_mul_cancel₀ _ M
  · dsimp only
    rw [Y0]
    simpa only [p,sourcePlus,U] using T.1.1
  · dsimp only
    rw [X0]
    simpa only [q,sourceMinus,U] using T.2.1

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
