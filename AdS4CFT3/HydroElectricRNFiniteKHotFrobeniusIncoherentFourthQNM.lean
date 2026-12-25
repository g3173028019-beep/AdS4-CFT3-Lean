import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhotonPolarTip
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentQNM
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundFourthQNM
/-!
# Actual incoherent normalizable negative polar fourth-jet mode
Both genuine polar masters are supplied: the normalized
continued negative-root Darboux partner at its true source
zero, and the identically vanishing positive-root master.
Their exact inverse-mixed original metric and Maxwell
invariants obey both source-free UV rows and possess the
full true fourth derivative graph needed for EF reconstruction.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotDarboux HotPhotonHydro Polar

lemma actual_photon_partner_UV {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) {s:ℂ}
    (P:photonContinuedP a K s∈photonJointDomain a ha.le hot):
    let p:=photonContinuedP a K s
    let Y:=partnerY a K (rootM a K) s (photonJointY a ha.le hot p) (photonJointD a ha.le hot p)
    let D:=partnerD a K (rootM a K) s (photonJointY a ha.le hot p) (photonJointD a ha.le hot p)
    Y 0=incoherentRobinValue a K ha.le hot s∧
      robin K (rootM a K) s Y D=incoherentRobinSource a K ha.le hot s:=by
  dsimp only
  let p:=photonContinuedP a K s
  let y:=photonJointY a ha.le hot p
  let d:=photonJointD a ha.le hot p
  have A:=actual_photon_joint_regular ha.le hot P
  have Rt:rootEq a K (rootM a K):=(roots ha.le K0.le).2
  have N:=actual_partner_UV ha K0 Rt s y d
  have U:y 0=1:=A.2.1
  have C:canonical s y d=photonContinuedG a K ha.le hot s:=A.2.2
  have D0:d 0=photonContinuedG a K ha.le hot s+s:=by
    unfold canonical at C
    rw [U,mul_one] at C
    exact eq_add_of_sub_eq C
  have L:(b K (rootM a K):ℂ)*((rootM a K/K:ℝ):ℂ)=(K:ℂ)/2:=by
    unfold b
    push_cast
    field_simp [ofReal_ne_zero.mpr K0.ne',ofReal_ne_zero.mpr (root_nonzero ha K0 Rt)]
  constructor
  · change partnerY a K (rootM a K) s y d 0=_
    rw [N.1,D0,U]
    unfold incoherentRobinValue
    ring
  · change robin K (rootM a K) s (partnerY a K (rootM a K) s y d) (partnerD a K (rootM a K) s y d)=_
    rw [N.2,D0,U]
    unfold incoherentRobinSource
    linear_combination (norm:=ring) -L

theorem actual_hot_incoherent_fourth_QNM {a r:ℝ} (ha:0<a) (hot:a<3) (r0:0<r) (rh:r < incoherentD a):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∃ell∈ball (incoherentQNMCenter a) r,
      let s:=ell*(K:ℂ)
      s.re<0∧meromorphicOrderAt (incoherentContinuedPolar a K ha.le hot) s=(-1)∧
      ∃ψ ψd v vd:ℝ→ℂ,
        InvariantFourthPair a K s ψ ψd v vd
          (invariantPhiSecond a K s ψ ψd v vd) (invariantVSecond a K s ψ ψd v vd)
          (invariantPhiThird a K s ψ ψd v vd) (invariantVThird a K s ψ ψd v vd)
          (invariantPhiFourth a K s ψ ψd v vd) (invariantVFourth a K s ψ ψd v vd)∧
      ψd 0-s*ψ 0+(3*(1+(a:ℂ))/(K:ℂ))*ψ 0+4/(K:ℂ)*v 0=0∧vd 0-s*v 0=0∧
      (ψ 0≠0∨v 0≠0):=by
  filter_upwards [actual_hot_incoherent_QNM ha hot r0 rh,
    photon_physical_disk_eventual ha.le (photon_joint_domain_mem_nhds ha.le hot) (incoherentQNMCenter a) r,
    actual_incoherent_value_nonzero_disk ha hot rh,self_mem_nhdsWithin] with K E P N KP
  obtain ⟨ell,L,H,Z,_,_,O,_⟩:=E
  let s:=ell*(K:ℂ)
  have K0:0<K:=KP
  have P0:=P ell (ball_subset_closedBall L)
  have S:s∈frobDisk a:=P0.1.1.1
  have B:=actual_photon_partner_fourth ha hot K0 P0
  obtain ⟨V,R⟩:=actual_photon_partner_UV ha hot K0 P0
  have C:=zero_polar_fourth ha.le hot K0 (roots ha.le K0.le).1 S
  have R0:robin K (rootP a K) s (fun _=>0) (fun _=>0)=0:=by simp [robin]
  have A:=actual_source_free_invariants ha.le K0 C.second.regular B.second.regular R0 (R.trans Z)
    (Or.inr (V ▸ N ell (ball_subset_closedBall L)))
  have T:=actual_continued_invariant_fourth ha.le K0 C B
  exact ⟨ell,L,H,O,_,_,_,_,T,A.2⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
