import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusDensityPoleResidues
import AdS4CFT3.HydroElectricRNContinuedDensityPoleOrder
/-! A genuine isolated master pole is a simple pole in each
of the four actual physical boundary density matrix entries.
The nonzero charged physical roots, momentum and charge
normalization make every individual coefficient nonzero. -/
noncomputable section
set_option maxHeartbeats 150000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

lemma actual_sound_density_simple_order {a K ν:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (ν0:ν≠0) {s:ℂ}
    (P:shearPhysicalP a K s∈shearJointDomain a ha.le hot)
    (Q:photonContinuedP a K s∈photonJointDomain a ha.le hot)
    (Z:soundRobinSource a K ha.le hot s=0)
    (N:deriv (soundRobinSource a K ha.le hot) s≠0)
    (V:soundRobinValue a K ha.le hot s≠0)
    (M:incoherentRobinSource a K ha.le hot s≠0):
    DensitySimplePoleAt (continuedDensityCurve a K ν ha.le hot) s:=by
  obtain ⟨A,B⟩:=sound_robin_analytic ha.le hot P
  obtain ⟨X,O⟩:=analytic_simple_zero_quotient_pole A B Z N V
  obtain ⟨C,D⟩:=incoherent_robin_analytic ha.le hot Q
  have Y:AnalyticAt ℂ (fun z=>-incoherentContinuedPolar a K ha.le hot z) s:=(D.neg.div C M).neg
  have E:(fun z=>-soundContinuedPolar a K ha.le hot z)=
      (fun z=>soundRobinValue a K ha.le hot z/soundRobinSource a K ha.le hot z):=by
    funext z
    simp only [soundContinuedPolar,neg_div,neg_neg]
  have X0:MeromorphicAt (fun z=>-soundContinuedPolar a K ha.le hot z) s:=by rw [E];exact X
  have O0:meromorphicOrderAt (fun z=>-soundContinuedPolar a K ha.le hot z) s=(-1):=by rw [E];exact O
  have ce:(rootP a K:ℂ)≠(rootM a K:ℂ):=by exact_mod_cast (roots_order ha.le K0.le).2.2.ne'
  obtain ⟨c,e⟩:=root_signs ha K0
  exact density_positive_pole_order (ofReal_ne_zero.mpr K0.ne') (ofReal_ne_zero.mpr ν0)
    (ofReal_ne_zero.mpr c.ne') (ofReal_ne_zero.mpr e.ne) ce X0 O0 Y

lemma actual_incoherent_density_simple_order {a K ν:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (ν0:ν≠0) {s:ℂ}
    (P:shearPhysicalP a K s∈shearJointDomain a ha.le hot)
    (Q:photonContinuedP a K s∈photonJointDomain a ha.le hot)
    (Z:incoherentRobinSource a K ha.le hot s=0)
    (N:deriv (incoherentRobinSource a K ha.le hot) s≠0)
    (V:incoherentRobinValue a K ha.le hot s≠0)
    (M:soundRobinSource a K ha.le hot s≠0):
    DensitySimplePoleAt (continuedDensityCurve a K ν ha.le hot) s:=by
  obtain ⟨A,B⟩:=incoherent_robin_analytic ha.le hot Q
  obtain ⟨X,O⟩:=analytic_simple_zero_quotient_pole A B Z N V
  obtain ⟨C,D⟩:=sound_robin_analytic ha.le hot P
  have Y:AnalyticAt ℂ (fun z=>-soundContinuedPolar a K ha.le hot z) s:=(D.neg.div C M).neg
  have E:(fun z=>-incoherentContinuedPolar a K ha.le hot z)=
      (fun z=>incoherentRobinValue a K ha.le hot z/incoherentRobinSource a K ha.le hot z):=by
    funext z
    simp only [incoherentContinuedPolar,neg_div,neg_neg]
  have X0:MeromorphicAt (fun z=>-incoherentContinuedPolar a K ha.le hot z) s:=by rw [E];exact X
  have O0:meromorphicOrderAt (fun z=>-incoherentContinuedPolar a K ha.le hot z) s=(-1):=by rw [E];exact O
  have ce:(rootP a K:ℂ)≠(rootM a K:ℂ):=by exact_mod_cast (roots_order ha.le K0.le).2.2.ne'
  obtain ⟨c,e⟩:=root_signs ha K0
  exact density_negative_pole_order (ofReal_ne_zero.mpr K0.ne') (ofReal_ne_zero.mpr ν0)
    (ofReal_ne_zero.mpr c.ne') (ofReal_ne_zero.mpr e.ne) ce Y X0 O0

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
