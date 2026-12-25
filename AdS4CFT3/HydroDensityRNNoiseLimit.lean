import AdS4CFT3.HydroDensityRNCentralHeight

/-!
# RN fluctuation-dissipation at zero detuning without exchanging limits

First extract the two-sided zero-frequency noise for each fixed, nonzero
spatial wave number. Then shrink q. The central coefficient is obtained
from the complementary-sheet radial moment, not assumed by extrapolation
from the nonzero-u hydrodynamic profile. A value assigned to a density
at one point is neither measurable by a finite bandwidth nor fixed here.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.Optical
open Sound Mixed Charge

theorem fixed_q_dc {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (u v : Source) :
    ∀ᶠ q : ℝ in realPunct,
      Tendsto (fun ω => (measuredResponse ap ha ν u v q ω).im/ω) realPunct
        (𝓝 (dcMatrix ap ha ν u v q)) := by
  filter_upwards [static_data ap ha] with q D
  rcases D with ⟨R,C,U,O,en,ed,eo,_⟩
  let p:=axis ap ha (q,0)
  let m:=(mix a p.1).re
  let n:=3*(1+a)-m
  exact @dc_slope a (q^2) m n ν ap ha p.1 R C U O ed eo en vn u v

theorem fixed_q_noise_positive {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0)
    (v : Source) (v0 : v≠0) : ∀ᶠ q : ℝ in realPunct, 0<dcMatrix ap ha ν v v q := by
  filter_upwards [static_data ap ha,self_mem_nhdsWithin (s:=({0}ᶜ : Set ℝ))] with q D z
  rcases D with ⟨_,_,_,_,opp,ed,eo,_⟩
  let p:=axis ap ha (q,0)
  let m:=(mix a p.1).re
  exact @dc_strict a (q^2) m (3*(1+a)-m) ν ha p.1
    (sq_pos_of_ne_zero (show q≠0 from z)) opp vn ed eo v v0

theorem central_coefficient {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (u v : Source) :
    Tendsto (fun q : ℝ => q^2*dcMatrix ap ha ν u v q) realPunct
      (𝓝 (u.2*v.2*(DC.h a)^2/(dc a)^2)) := by
  let w : ℝ → E := fun q => Density.stat ((q:ℂ)^2)
  let p : ℝ → E := fun q => axis ap ha (q,0)
  let m : ℝ → ℝ := fun q => (mix a (p q).1).re
  let n : ℝ → ℝ := fun q => 3*(1+a)-m q
  have ww : Tendsto w realPunct (𝓝 0) := Density.statT.comp (real_qsq.mono_right nhdsWithin_le_nhds)
  have eq (q : ℝ) : p q=Iso.pp ap ha (w q) := by unfold p w axis Density.stat; simp [lap]
  obtain ⟨_,P,_,M,A,_⟩ := Density.data ap ha
  have P0 : Tendsto (fun q => mom ha 0 (p q)) realPunct (𝓝 (1/2)) :=
    (P.comp ww).congr (fun q => congrArg (mom ha 0) (eq q).symm)
  have M0 : Tendsto (fun q => mom ha 0 (Double.other a (p q))) realPunct
      (𝓝 ((dc a/DC.h a:ℝ):ℂ)) := by
    push_cast
    apply (M.comp ww).congr; intro q; rw [eq]; rfl
  have m0 : Tendsto m realPunct (𝓝 (3*(1+a))) := by
    have L := Complex.continuous_re.continuousAt.tendsto.comp (A.comp ww)
    have r : (c0 a).re=3*(1+a) := by simp [c0,Complex.mul_re]
    rw [r] at L
    apply L.congr
    intro q; change (mix a (Iso.pp ap ha (w q)).1).re=(mix a (p q).1).re
    rw [eq]
  have n0 : Tendsto n realPunct (𝓝 0) := by
    simpa only [sub_self] using m0.const_sub (3*(1+a))
  have L := @moment_limit ℝ realPunct m n _ _ (3*(1+a)) (DC.h a) (dc a) ν
    (by positivity) (DC.hp ap.le ha).ne' (dcp ap).ne' vn m0 n0 P0 M0 u v
  apply L.congr'
  filter_upwards [static_data ap ha,self_mem_nhdsWithin (s:=({0}ᶜ : Set ℝ))] with q H z
  rcases H with ⟨R,C,U,O,opp,_,_,P,M⟩
  exact (@static_gram a (q^2) (m q) (n q) ν ap ha (p q).1 R C U O
    (pow_ne_zero 2 (show q≠0 from z)) (left_ne_zero_of_mul opp.ne)
    (right_ne_zero_of_mul opp.ne) P M u v).symm

/-- Both Wightman orderings acquire the same fixed-q zero-frequency
limit solely from a thermal pair on the local real neighbourhood.
The second assertion evaluates the resulting measured central height on
the diffusive q² resolution scale, including exactly zero detuning. -/
theorem actual_central_noise {a ν β : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (hb : 0<β)
    (v : Source) {F G : ℝ → ℝ → ℝ}
    (H : thermalMeasurement (measuredResponse ap ha ν v v) β F G) :
    (∀ᶠ q : ℝ in realPunct,
      Tendsto (F q) realPunct (𝓝 ((2/β)*dcMatrix ap ha ν v v q)) ∧
      Tendsto (G q) realPunct (𝓝 ((2/β)*dcMatrix ap ha ν v v q))) ∧
    Tendsto (fun q : ℝ => q^2*((2/β)*dcMatrix ap ha ν v v q)) realPunct
      (𝓝 ((2/β)*v.2^2*(DC.h a)^2/(dc a)^2)) := by
  constructor
  · have localPair := H.curry_nhds.filter_mono (nhdsWithin_le_nhds (s:=({0}ᶜ : Set ℝ)))
    filter_upwards [localPair,fixed_q_dc ap ha vn v v] with q hs dt
    apply thermal_dc hb _ dt
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ : Set ℝ))] with ω h w
    exact h (show ω≠0 from w)
  · have T := (central_coefficient ap ha vn v v).const_mul (2/β)
    rw [show (2/β)*(v.2*v.2*(DC.h a)^2/(dc a)^2)=(2/β)*v.2^2*(DC.h a)^2/(dc a)^2 by ring] at T
    exact T.congr (fun q => by ring)

end AdS4CFT3.Planar.Hydro.Spectral.Optical
