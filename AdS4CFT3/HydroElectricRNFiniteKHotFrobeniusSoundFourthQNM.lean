import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundAnalyticQNM
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundInvariantQNM
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusInvariantFourth
/-!
# Source-free actual sound QNM with the full invariant fourth radial jet
The two true polar masters, the nonzero analytic sound field
and the identically vanishing second field, provide actual
canonical derivative extensions through order four. Their
inverse mixing gives the ordinary original invariant graph,
whose two physical boundary source rows vanish.
-/
noncomputable section
set_option maxHeartbeats 190000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro Polar

lemma zero_polar_fourth {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) {s:ℂ} (S:s∈frobDisk a):
    RegularFourth a K c s (fun _=>0) (fun _=>0)
      (filledAccel a K c s (fun _=>0) (fun _=>0))
      (masterThird a K c s (fun _=>0) (fun _=>0))
      (masterFourth a K c s (fun _=>0) (fun _=>0)):=by
  exact actual_polar_fourth_from_analytic_tip ha hot K0 rt S
    (polar_zero_regular a K c s) (show (0:ℝ)<1/2 by norm_num)
    (show (1/2:ℝ)<1 by norm_num) analyticAt_const (fun _ _=>rfl)

theorem actual_hot_sound_fourth_QNM {a r:ℝ} (ha:0<a) (hot:a<3) (r0:0<r)
    (rh:r<soundAttenuation a) {ell:ℂ} (L:ell^2= -1/2) (LR:ell.re=0):
    ∀ᶠ ε:ℝ in 𝓝[>] 0,∃d∈ball (soundQNMCenter a) r,
      let K:=ε^2
      let s:=soundContinuedFrequency ε ell d
      s.re<0∧meromorphicOrderAt (soundContinuedPolar a K ha.le hot) s=(-1)∧
      ∃ψ ψd v vd:ℝ→ℂ,
        InvariantFourthPair a K s ψ ψd v vd
          (invariantPhiSecond a K s ψ ψd v vd) (invariantVSecond a K s ψ ψd v vd)
          (invariantPhiThird a K s ψ ψd v vd) (invariantVThird a K s ψ ψd v vd)
          (invariantPhiFourth a K s ψ ψd v vd) (invariantVFourth a K s ψ ψd v vd)∧
      ψd 0-s*ψ 0+(3*(1+(a:ℂ))/(K:ℂ))*ψ 0+4/(K:ℂ)*v 0=0∧vd 0-s*v 0=0∧
      (ψ 0≠0∨v 0≠0):=by
  filter_upwards [actual_hot_sound_analytic_QNM ha hot r0 rh L LR,
    sound_physical_disk_eventual ha.le (shearJointDomain_mem_nhds ha.le hot) ell (soundQNMCenter a) r,
    self_mem_nhdsWithin] with ε E P EP
  obtain ⟨d,D,H,O,Y,V,B,R,N,A,G⟩:=E
  let K:=ε^2
  let s:=soundContinuedFrequency ε ell d
  have K0:0<K:=sq_pos_of_pos (show 0<ε from EP)
  have S:s∈frobDisk a:=(P d (ball_subset_closedBall D)).1.1
  have C:=actual_polar_fourth_from_analytic_tip ha.le hot K0 (roots ha.le K0.le).1 S B
    (shear_match_pos hot) (shear_match_lt_one hot) A G
  have Z:=zero_polar_fourth ha.le hot K0 (roots ha.le K0.le).2 S
  have R0:robin K (rootM a K) s (fun _=>0) (fun _=>0)=0:=by simp [robin]
  have Q:=actual_source_free_invariants ha.le K0 B Z.second.regular R R0 (Or.inl N)
  have T:=actual_continued_invariant_fourth ha.le K0 C Z
  exact ⟨d,D,H,O,_,_,_,_,T,Q.2⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
