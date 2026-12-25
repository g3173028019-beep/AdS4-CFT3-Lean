import AdS4CFT3.HydroNonlinearRNRiemannBranches

/-!
# The wave-type diagram for charged holographic Riemann data

With the lower-pressure reservoir on the left, two sharp thresholds
in the incoming relative rapidity are determined by the log pressure
ratio. Below the first are two rarefactions, between them the lower-
pressure side compresses and the other spreads, above the second are
two shocks. At either threshold one wave is absent. The pressure
ratio itself is a fixed-momentum spectral observable on each brane.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 490000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

theorem matching_endpoints {a b : ℝ} (le : a≤b) :
    matchCurve a b a=waveSlope*(a-b) ∧ matchCurve a b b=compressCurve (b-a) := by
  unfold matchCurve
  rw [sub_self,sub_self,wave_curve_zero,zero_add,add_zero,expansion_side (sub_nonpos.mpr le),compression_side (sub_nonneg.mpr le)]
  exact ⟨rfl,rfl⟩

theorem thresholds {a b l δ : ℝ} (le : a≤b) (state : matchCurve a b l=δ) :
    (l<a ↔ δ<waveSlope*(a-b)) ∧ (l=a ↔ δ=waveSlope*(a-b)) ∧
    (a<l ∧ l<b ↔ waveSlope*(a-b)<δ ∧ δ<compressCurve (b-a)) ∧
    (l=b ↔ δ=compressCurve (b-a)) ∧ (b<l ↔ compressCurve (b-a)<δ) := by
  obtain ⟨L,R⟩:=matching_endpoints le; rw [←L,←R,←state]
  have m:=match_strict a b
  simp only [m.lt_iff_lt,m.injective.eq_iff,iff_self,and_self]

theorem links_give_equation {Q r v X s V P R Y S w p : ℝ} (rp : 0<r) (sp : 0<s)
    (L : WaveLink Q r v P R w) (K : WaveLink X s (-V) Y S (-w))
    (pL : RN.pressure P R=p) (pR : RN.pressure Y S=p) (pos : 0<p) :
    matchCurve (Real.log (RN.pressure Q r)) (Real.log (RN.pressure X s)) (Real.log p)=v-V := by
  have a:0<RN.pressure Q r := by unfold RN.pressure; positivity
  have b:0<RN.pressure X s := by unfold RN.pressure; positivity
  have m:=wave_implies_law rp L
  have n:=wave_implies_law sp K
  rw [pL,Real.log_div pos.ne' a.ne'] at m; rw [pR,Real.log_div pos.ne' b.ne'] at n
  unfold matchCurve; linarith only [m,n]

theorem primitive_uniqueness {Q r v X s V P R Y S w p P' R' Y' S' w' p' : ℝ}
    (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (xp : 0<X) (sp : 0<s) (Hot : X^2<3)
    (a : WaveLink Q r v P R w) (b : WaveLink X s (-V) Y S (-w))
    (a' : WaveLink Q r v P' R' w') (b' : WaveLink X s (-V) Y' S' (-w'))
    (pl : RN.pressure P R=p) (pr : RN.pressure Y S=p) (po : 0<p)
    (pl' : RN.pressure P' R'=p') (pr' : RN.pressure Y' S'=p') (po' : 0<p') :
    p=p' ∧ w=w' ∧ P=P' ∧ R=R' ∧ Y=Y' ∧ S=S' := by
  have e:=links_give_equation rp sp a b pl pr po
  have e':=links_give_equation rp sp a' b' pl' pr' po'
  have eq:Real.log p=Real.log p' := (match_strict ..).injective (e.trans e'.symm)
  have pe:=Real.log_injOn_pos po po' eq
  rw [←pe] at pl' pr'
  have x:=wave_implies_law rp a; have y:=wave_implies_law rp a'
  rw [pl] at x; rw [pl'] at y
  have we:w=w' := by linarith only [x,y]
  rw [←we] at a' b'
  obtain ⟨E,F⟩:=wave_link_unique qp rp hot po a a' pl pl'
  obtain ⟨G,H⟩:=wave_link_unique xp sp Hot po b b' pr pr'
  exact ⟨pe,we,E,F,G,H⟩

theorem compression_iff_jump {Q r v P R w : ℝ} (rp : 0<r) (H : WaveLink Q r v P R w) :
    RN.pressure Q r<RN.pressure P R ↔ ∃z,1<z ∧ JumpSolution Q r z P R := by
  have p:0<RN.pressure Q r := by unfold RN.pressure; positivity
  constructor
  · intro growth; cases H with
    | shock z g h _ _ => exact ⟨z,g,h⟩
    | smooth q dir lift =>
      have e:=wave_implies_law rp (.smooth q dir lift)
      have ratio:1<RN.pressure P R/RN.pressure Q r := (one_lt_div p).mpr growth
      have pos:=wave_curve_strict (Real.log_pos ratio)
      rw [wave_curve_zero,←e] at pos; linarith only [dir,pos]
  · rintro ⟨z,k,J⟩
    rw [J.pressure_ratio]; exact lt_mul_of_one_lt_left p k

/-- Both pressure inputs are read from actual charged equilibrium
spectra. Equality with either threshold means equality of a center
and reservoir pressure, so it does not count a spurious extra shock. -/
theorem spectral_phase_boundaries {Q r X s v V P R Y S w p K H : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    (xp : 0<X) (sp : 0<s) (Hot : X^2<3) (k : K≠0) (h : H≠0)
    (L : WaveLink Q r v P R w) (N : WaveLink X s (-V) Y S (-w)) (pos : 0<p)
    (le : RN.pressure Q r≤RN.pressure X s) (pL : RN.pressure P R=p) (pR : RN.pressure Y S=p) :
    let a:=Real.log (pressureReading K (dimensionalAxis hot r K))
    let b:=Real.log (pressureReading H (dimensionalAxis Hot s H))
    (Real.log p<a ↔ v-V<waveSlope*(a-b)) ∧
    (a<Real.log p ∧ Real.log p<b ↔ waveSlope*(a-b)<v-V ∧ v-V<compressCurve (b-a)) ∧
    (b<Real.log p ↔ compressCurve (b-a)<v-V) := by
  dsimp only
  rw [(one_point_readback qp rp hot k).1,(one_point_readback xp sp Hot h).1]
  have p₀:0<RN.pressure Q r := by unfold RN.pressure; positivity
  have ord:=Real.log_le_log p₀ le
  obtain ⟨u,_,m,_,d⟩:=thresholds ord (links_give_equation rp sp L N pL pR pos)
  exact ⟨u,m,d⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
