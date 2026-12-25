import AdS4CFT3.TwistedFlavorPhaseClusterGrowth
import AdS4CFT3.TwistedRadialPopulationIteration
/-!
# Quasipolynomial same-wall exclusion on actual four-flavor vacua

At fixed positive level and strictly split chemical potentials, no box
at either wall can contain two roots at radius W/(A N)^J, with W,A fixed
and J=ceil(log N / log(4/3))+1. Otherwise, iterating the genuine phase
deficit would give more roots than the rank. The constants do not depend
on the baryonic phase, the root configuration, or the box center.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning

structure ClusterSettings (p : Region) (k : ℕ) where
  width : ℝ
  amp : ℝ
  width_pos : 0<width
  width_one : width≤1
  amp_two : 2≤amp
  walls : 2*width≤(upper p-lower p)/2
  cs : (k:ℝ)*width≤Real.pi/16
  far : 16*farPrefactor p≤Real.pi*amp
  phase : ∀ {q s : ℝ},Independent.allowed p q → |s|≤2*width → |phK p s q|≤2*Real.pi/3

theorem cluster_settings {p : Region} (ha : 0<p.α) (hb : 0<p.β) {k : ℕ} (hk : 0<k) :
    Nonempty (ClusterSettings p k) := by
  obtain ⟨r,rp,cap⟩ := uniform_small_phase p ha hb
  let W := min (min 1 (r/2)) (min ((upper p-lower p)/4) (Real.pi/(16*(k:ℝ))))
  let A := max 2 (16*farPrefactor p/Real.pi)
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have gap : 0<upper p-lower p := by unfold upper lower;linarith [p.total]
  have w1 : W≤1 := (min_le_left ..).trans (min_le_left ..)
  have wr : W≤r/2 := (min_le_left ..).trans (min_le_right ..)
  have wg : W≤(upper p-lower p)/4 := (min_le_right ..).trans (min_le_left ..)
  have wk : W≤Real.pi/(16*(k:ℝ)) := (min_le_right ..).trans (min_le_right ..)
  have aa : 16*farPrefactor p/Real.pi≤A := le_max_right .. 
  refine ⟨⟨W,A,lt_min (lt_min zero_lt_one (by positivity))
    (lt_min (by positivity) (by positivity)),w1,le_max_left ..,by linarith,?_,?_,?_⟩⟩
  · have e := (le_div_iff₀ (by positivity : 0<16*(k:ℝ))).mp wk
    linarith only [e]
  · simpa [mul_comm] using (div_le_iff₀ Real.pi_pos).mp aa
  · intro q s allowed radius
    exact cap allowed (radius.trans (by linarith))

theorem settings_step {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (D : ClusterSettings p k) (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (hn : 0<N)
    (S : State p (levelTime k hk) η w) (side : Bool) (c : ℝ) {R : ℝ}
    (rp : 0<R) (fits : D.amp*N*R≤D.width) (two : 2≤(wallBox p w side c R).card) :
    gain*((((wallBox p w side c R).card):ℝ)-1) ≤
      (((wallBox p w side c (D.amp*N*R)).card):ℝ)-1 := by
  let U := D.amp*N*R
  have np : 0<(N:ℝ) := by exact_mod_cast hn
  have N1 : 1≤(N:ℝ) := by exact_mod_cast hn
  have amp0 := (by norm_num : (0:ℝ)<2).trans_le D.amp_two
  have large : 2≤D.amp*N := D.amp_two.trans (le_mul_of_one_le_right amp0.le N1)
  have twice : 2*R≤U := mul_le_mul_of_nonneg_right large rp.le
  have diff : R≤U := by linarith
  have room : R+U≤2*D.width := by linarith
  have cs := (mul_le_mul_of_nonneg_left (diff.trans fits) (Nat.cast_nonneg k (α:=ℝ))).trans D.cs
  have fr : (N:ℝ)*(farPrefactor p*R/U)≤Real.pi/16 := by
    rw [show (N:ℝ)*(farPrefactor p*R/U)=farPrefactor p/D.amp by dsimp [U];field_simp]
    apply (div_le_iff₀ amp0).mpr
    nlinarith only [D.far]
  have phase := microscopic_box_budget ha hb hk S side c rp twice (fits.trans D.width_one)
    (room.trans D.walls) room D.phase two
  apply budget_forces_growth _ _ phase
  · have card : (2:ℝ)≤((wallBox p w side c R).card:ℝ) := by exact_mod_cast two
    linarith only [card]
  · linarith only [cs,fr]

theorem forbidden_two_site_box {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (D : ClusterSettings p k) (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (hn : 0<N)
    (S : State p (levelTime k hk) η w) (side : Bool) (c : ℝ) :
    (wallBox p w side c (excludedScale N D.width D.amp)).card≤1 := by
  let dilation := D.amp*(N:ℝ)
  let M := rounds N
  let start := excludedScale N D.width D.amp
  let R := fun j : ℕ=>start*dilation^j
  let pop := fun j : ℕ=>(((wallBox p w side c (R j)).card):ℝ)-1
  have one : 1≤(N:ℝ) := by exact_mod_cast hn
  have a1 : 1≤D.amp := (by norm_num : (1:ℝ)≤2).trans D.amp_two
  have l1 : 1≤dilation := one_le_mul_of_one_le_of_one_le a1 one
  have lp := zero_lt_one.trans_le l1
  have pos : 0<start := div_pos D.width_pos (pow_pos lp _)
  have top : R M=D.width := by dsimp [R,start,excludedScale,M,dilation];field_simp
  have succ (j : ℕ) : R (j+1)=D.amp*N*R j := by dsimp [R,dilation];rw [pow_succ];ring
  have mono : Monotone R := fun a b ab=>mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 ab) pos.le
  by_contra! two
  have z : 1≤pop 0 := by
    dsimp [pop,R];simp only [pow_zero,mul_one]
    have e : (2:ℝ)≤((wallBox p w side c start).card:ℝ) := by exact_mod_cast two
    linarith only [e]
  have iter := gain_induction pop M z (by
    intro j jm grow
    have bound : R (j+1)≤D.width := (mono (by omega : j+1≤M)).trans_eq top
    rw [succ] at bound
    have P : 2≤(wallBox p w side c (R j)).card := by
      dsimp [pop] at grow
      exact_mod_cast (by linarith only [grow] : (2:ℝ)≤((wallBox p w side c (R j)).card:ℝ))
    have force := settings_step D ha hb hk hn S side c (mul_pos pos (pow_pos lp j)) bound P
    simpa only [pop,succ] using force)
  have stop := iter M le_rfl
  have size : ((wallBox p w side c (R M)).card:ℝ)≤(N:ℝ) := by
    exact_mod_cast (by simpa using card_le_univ (wallBox p w side c (R M)) :
      (wallBox p w side c (R M)).card≤N)
  have overflow := population_overflow hn
  change gain^M≤((wallBox p w side c (R M)).card:ℝ)-1 at stop
  change (N:ℝ)<gain^M at overflow
  linarith only [stop,size,overflow]

#print axioms forbidden_two_site_box
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
