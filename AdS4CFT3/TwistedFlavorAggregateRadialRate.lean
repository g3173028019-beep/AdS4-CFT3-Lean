import AdS4CFT3.TwistedFlavorJointCollisionControl
import AdS4CFT3.TwistedFlavorNormalizedJacobianRate
import AdS4CFT3.TwistedRadialAggregateCosts
/-!
# Genuine radial and original-Jacobian limits from an aggregate local cost

Use one regulator per site. Each nonself incident pair only needs *one*
of radial separation or distance from both angular walls. The sum of
their log prices, not their maximum, must be o(N sqrt N). In particular
a vanishing fraction of sites can have exp(-c sqrt N) clearance while
the remaining sites have inverse-polynomial clearance. The exceptional
set is a property to establish for a given root sequence; it is not
assumed absent in the unconditional lower-rate theorem.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Filter Matrix Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology Matrix

theorem local_price_of_rare_rows (m : (N:ℕ)→Fin N→ℝ) (bad : (N:ℕ)→Finset (Fin N))
    {A B D : ℝ} (a0 : 0≤A) (b0 : 0≤B) (d0 : 0≤D)
    (nonnegative : ∀ᶠ n : ℕ in atTop,∀ i,1≤m n i)
    (good : ∀ᶠ n : ℕ in atTop,∀ i,i∉bad n → Real.log (m n i)≤A+B*Real.log ((n:ℝ)+1))
    (exceptional : ∀ᶠ n : ℕ in atTop,∀ i,i∈bad n → Real.log (m n i)≤D*Real.sqrt n)
    (rare : Tendsto (fun n : ℕ => ((bad n).card:ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ i,Real.log (m n i))/sizeScale n) atTop (𝓝 0) := by
  have cost : Tendsto (fun n : ℕ => A/Real.sqrt n+B*(Real.log ((n:ℝ)+1)/Real.sqrt n)+
        D*(((bad n).card:ℝ)/(n:ℝ))) atTop (𝓝 0) := by
    simpa using ((const_root_decay A).add (log_succ_root_decay.const_mul B)).add (rare.const_mul D)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cost
  · filter_upwards [nonnegative,eventually_gt_atTop 0] with n pos hn
    exact div_nonneg (sum_nonneg (fun i _=>Real.log_nonneg (pos i))) (scale_pos hn).le
  · filter_upwards [good,exceptional,eventually_gt_atTop 0] with n g e hn
    have p : 0<(n:ℝ) := by exact_mod_cast hn
    have s : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr p
    have lm : 0≤Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith)
    have h := split_local_cost (bad n) (m n) (add_nonneg a0 (mul_nonneg b0 lm))
      (mul_nonneg d0 s.le) g e
    apply (div_le_iff₀ (scale_pos hn)).mpr
    convert h using 1 <;> dsimp [sizeScale] <;> field_simp <;> ring

theorem genuine_aggregate_radial_rate {k : ℕ} (hk : 0<k) {p : Region} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hη : Independent.allowed p η)
    (w : (N:ℕ)→Point N) (S : ∀ n,State p (levelTime k hk) η (w n))
    (δ : (n:ℕ)→Fin n→ℝ) (pos : ∀ᶠ n : ℕ in atTop,∀ i,0<δ n i)
    (edges : ∀ᶠ n : ℕ in atTop,∀ i j : Fin n,i≠j →
      pairSafe p (δ n i) (rpart (w n) j-rpart (w n) i) (apart (w n) i+apart (w n) j))
    (avg : Tendsto (fun n : ℕ => (∑ i,Real.log (1+(δ n i)⁻¹))/sizeScale n) atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (radialSchur (k:ℝ) (fun i j=>coeff p (dif (w n) i j))).det/
      sizeScale n) atTop (𝓝 0) := by
  let G := fun n (i j : Fin n)=>coeff p (dif (w n) i j)
  let m := fun n (i : Fin n) => 1+(δ n i)⁻¹
  have kp : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have Y (n : ℕ) (i j : Fin n) : 0<pairDiss (G n) i j := dissipative ((S n).1 i j)
  have γ := floor_positive p ha hb
  apply complete_aggregate_rate _ m (k:ℝ) (jointScoreConst_pos p) (u:=2*cosFloor p)
    (by positivity) (genuine_radial_no_negative_rate hk ha hb hη w S)
    (Eventually.of_forall fun n => (radialSchur_posDef (k:ℝ) (G n) kp
      (genuine_pair_symmetry (S n)) (Y n)).det_pos) _ _ avg
  · exact pos.mono (fun n q i=>by dsimp [m];linarith [inv_nonneg.mpr (q i).le])
  · filter_upwards [pos,edges] with n hδ E
    exact genuine_site_det_upper ha hb (S n) kp (δ n) hδ E

theorem genuine_aggregate_jacobian_rate {k : ℕ} (hk : 0<k) {p : Region} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hη : Independent.allowed p η)
    (w : (N:ℕ)→Point N) (S : ∀ n,State p (levelTime k hk) η (w n))
    (δ : (n:ℕ)→Fin n→ℝ) (pos : ∀ᶠ n : ℕ in atTop,∀ i,0<δ n i)
    (edges : ∀ᶠ n : ℕ in atTop,∀ i j : Fin n,i≠j →
      pairSafe p (δ n i) (rpart (w n) j-rpart (w n) i) (apart (w n) i+apart (w n) j))
    (avg : Tendsto (fun n : ℕ => (∑ i,Real.log (1+(δ n i)⁻¹))/sizeScale n) atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (poleRemovedJacobian (k:ℝ) (fun i j => coeff p (dif (w n) i j)))/
      sizeScale n) atTop (𝓝 0) := by
  let G := fun n (i j:Fin n) => coeff p (dif (w n) i j)
  have kc : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have Y (n : ℕ) (i j : Fin n) : 0<pairDiss (G n) i j := dissipative ((S n).1 i j)
  have A := genuine_angular_subleading ha hb (levelTime k hk) η w S
  have R := genuine_aggregate_radial_rate hk ha hb hη w S δ pos edges avg
  have Sum : Tendsto (fun n => Real.log (normalizedAngular (G n)).det/sizeScale n+
      Real.log (radialSchur (k:ℝ) (G n)).det/sizeScale n) atTop (𝓝 0) := by
    simpa [G,sizeScale] using A.add R
  apply Sum.congr
  intro n
  change _=Real.log (poleRemovedJacobian (k:ℝ) (G n))/sizeScale n
  rw [pole_removed_factorization kc (G n) (genuine_pair_symmetry (S n)) (Y n),Real.log_mul,add_div]
  · exact (zero_lt_one.trans_le (genuine_angular_polynomial ha hb (S n)).1).ne'
  · exact (radialSchur_posDef (k:ℝ) (G n) kc (genuine_pair_symmetry (S n)) (Y n)).det_pos.ne'

#print axioms genuine_aggregate_jacobian_rate
#print axioms local_price_of_rare_rows
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
