import AdS4CFT3.TwistedFlavorRadialNoNegativeRate
import AdS4CFT3.TwistedRadialCollisionRate
import AdS4CFT3.TwistedFlavorAngularLimit
/-!
# Recombining the actual angular and radial Jacobian factors

No exponential loss at N^(3/2) occurs after extracting the true
self-scattering product. With an explicitly stated subexponential
radial-separation regulator the remainder has zero logarithmic rate
from both sides. The separation condition concerns distinct radial
sites; angles and self-poles may still approach either wall at an
exponential rate.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Matrix Finset Filter Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology Matrix

def poleRemovedJacobian {N : ℕ} (k : ℝ) (G : Fin N→Fin N→ℂ) : ℝ :=
  ‖(jMatrix (k:ℂ) G).det‖/(∏ i,selfWeight G i)

theorem pole_removed_factorization {N : ℕ} {k : ℝ} (hk : k≠0) (G : Fin N→Fin N→ℂ)
    (H : ∀ i j,star (G i j)= -G j i) (Y : ∀ i j,0<pairDiss G i j) :
    poleRemovedJacobian k G=(normalizedAngular G).det*(radialSchur k G).det := by
  have pos : 0<∏ i,selfWeight G i :=
    prod_pos (fun i _ => mul_pos (by norm_num : (0:ℝ)<2) (Y i i))
  rw [poleRemovedJacobian,paired_positive_factorization k G hk H Y,normalized_det_exact G Y]
  field_simp

theorem genuine_radial_rate_of_subexponential_collisions {k : ℕ} (hk : 0<k) {p : Region} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hη : Independent.allowed p η)
    (w : (N:ℕ)→Point N) (S : ∀ N,State p (levelTime k hk) η (w N))
    (δ : ℕ→ℝ) (pos : ∀ᶠ N : ℕ in atTop,0<δ N)
    (sep : ∀ᶠ N : ℕ in atTop,∀ i j : Fin N,i≠j → δ N≤|rpart (w N) j-rpart (w N) i|)
    (logGap : Tendsto (fun N=>Real.log (1+(δ N)⁻¹)/Real.sqrt N) atTop (𝓝 0)) :
    Tendsto (fun N => Real.log (radialSchur (k:ℝ) (fun i j=>coeff p (dif (w N) i j))).det/
      sizeScale N) atTop (𝓝 0) := by
  let G := fun N (i j : Fin N) => coeff p (dif (w N) i j)
  let m := fun N => 1+(δ N)⁻¹
  let K := 2/cosFloor p
  let u := 2*cosFloor p
  have γ := floor_positive p ha hb
  have hK : 0<K := div_pos (by norm_num) γ
  have hu : 0<u := mul_pos (by norm_num) γ
  have kc : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have Y (N : ℕ) (i j : Fin N) : 0<pairDiss (G N) i j := dissipative ((S N).1 i j)
  apply complete_of_collision_control _ m (k:ℝ) hK hu
    (pos.mono fun N h => by dsimp [m];linarith [inv_nonneg.mpr h.le])
    (genuine_radial_no_negative_rate hk ha hb hη w S)
    (Eventually.of_forall fun N=>(radialSchur_posDef (k:ℝ) (G N) kc
      (genuine_pair_symmetry (S N)) (Y N)).det_pos) _ logGap
  filter_upwards [pos,sep] with N pN hN
  have upper := genuine_separated_radial_det_upper ha hb (S N) kc pN hN
  have norm : 2*(1+(δ N)⁻¹)/cosFloor p=K*m N := by dsimp [K,m];ring
  simpa only [norm,K,u] using upper

theorem genuine_normalized_jacobian_no_negative_rate {k : ℕ} (hk : 0<k) {p : Region} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hη : Independent.allowed p η)
    (w : (N:ℕ)→Point N) (S : ∀ N,State p (levelTime k hk) η (w N)) :
    noNegativeRate (fun N => poleRemovedJacobian (k:ℝ) (fun i j => coeff p (dif (w N) i j))) := by
  let G := fun N (i j : Fin N) => coeff p (dif (w N) i j)
  have kc : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have Y (N : ℕ) (i j : Fin N) : 0<pairDiss (G N) i j := dissipative ((S N).1 i j)
  have low := genuine_radial_no_negative_rate hk ha hb hη w S
  intro ε e
  filter_upwards [low ε e,eventually_gt_atTop 0] with N l hN
  have P := (radialSchur_posDef (k:ℝ) (G N) kc (genuine_pair_symmetry (S N)) (Y N)).det_pos
  have ang := (genuine_angular_polynomial ha hb (S N)).1
  have plus : (radialSchur (k:ℝ) (G N)).det ≤
      (normalizedAngular (G N)).det*(radialSchur (k:ℝ) (G N)).det := by
    simpa using mul_le_mul_of_nonneg_right ang P.le
  change -ε ≤ Real.log (poleRemovedJacobian (k:ℝ) (G N))/sizeScale N
  rw [pole_removed_factorization kc (G N) (genuine_pair_symmetry (S N)) (Y N)]
  exact l.trans (div_le_div_of_nonneg_right (Real.log_le_log P plus) (scale_pos hN).le)

theorem genuine_normalized_jacobian_rate {k : ℕ} (hk : 0<k) {p : Region} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hη : Independent.allowed p η)
    (w : (N:ℕ)→Point N) (S : ∀ N,State p (levelTime k hk) η (w N))
    (δ : ℕ→ℝ) (pos : ∀ᶠ N : ℕ in atTop,0<δ N)
    (sep : ∀ᶠ N : ℕ in atTop,∀ i j : Fin N,i≠j → δ N≤|rpart (w N) j-rpart (w N) i|)
    (logGap : Tendsto (fun N=>Real.log (1+(δ N)⁻¹)/Real.sqrt N) atTop (𝓝 0)) :
    Tendsto (fun N=>Real.log (poleRemovedJacobian (k:ℝ) (fun i j=>coeff p (dif (w N) i j)))/
      sizeScale N) atTop (𝓝 0) := by
  let G := fun N (i j : Fin N) => coeff p (dif (w N) i j)
  have kc : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have Y (N : ℕ) (i j : Fin N) : 0<pairDiss (G N) i j := dissipative ((S N).1 i j)
  have A := genuine_angular_subleading ha hb (levelTime k hk) η w S
  have R := genuine_radial_rate_of_subexponential_collisions hk ha hb hη w S δ pos sep logGap
  have out := A.add R
  apply (by simpa [G,sizeScale] using out : Tendsto (fun N => Real.log (normalizedAngular (G N)).det/sizeScale N+
      Real.log (radialSchur (k:ℝ) (G N)).det/sizeScale N) atTop (𝓝 0)).congr
  intro N
  change _=Real.log (poleRemovedJacobian (k:ℝ) (G N))/sizeScale N
  rw [pole_removed_factorization kc (G N) (genuine_pair_symmetry (S N)) (Y N),Real.log_mul,add_div]
  · exact (zero_lt_one.trans_le (genuine_angular_polynomial ha hb (S N)).1).ne'
  · exact (radialSchur_posDef (k:ℝ) (G N) kc (genuine_pair_symmetry (S N)) (Y N)).det_pos.ne'

#print axioms genuine_normalized_jacobian_no_negative_rate
#print axioms genuine_normalized_jacobian_rate
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
