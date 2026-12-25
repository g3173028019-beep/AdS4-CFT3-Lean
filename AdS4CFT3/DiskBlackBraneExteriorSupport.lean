import AdS4CFT3.DiskBlackBraneMinimum

/-!
# A global supporting plane against arbitrary exterior graph slopes

Convexity of the full radial Lagrangian has only been established in
the on-shell slope sector. This does *not* restrict its supporting
planes there: at any exterior height the same momenta are realized
inside that height's admissible slope interval. Transport the given
momentum to the new height using this common range, then use strict
global convexity in slope at fixed height. This removes any off-shell
monotonicity or no-fold slope hypothesis from the tangent comparison.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

def zeroSlope (t k : ℝ) := -t*loadRatio t k

theorem zeroSlope_flux {t k : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : k<1) :
    momentum t k (zeroSlope t k)=0 := by
  have N : coeffA t k*zeroSlope t k+coeffB t k=0 := by
    unfold coeffA coeffB zeroSlope loadRatio
    field_simp [(taper_pos ht hk).ne',(sub_pos.mpr hk).ne'] <;> ring
  simp [momentum,N]

theorem turnFlux_negative {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : turnFlux t<0 := by
  unfold turnFlux; apply sub_neg.mpr
  apply (lt_div_iff₀ (sq_pos_of_pos ht.1)).mpr
  simpa only [one_mul] using pow_lt_one₀ ht.1.le ht.2 (by decide : 2≠0)

theorem sector_common_flux {m t u p : ℝ} (ht : t∈Ioo (0:ℝ) 1) (U : DiskSector m t u p) :
    momentum t (load m t u) p∈Ioc (turnFlux t) 0 := by
  have M := momentum_strictMono ht U.exterior
  have low : -1/t<p := (div_lt_iff₀ ht.1).mpr (by linarith only [U.incline,mul_comm t p])
  have hi : p≤zeroSlope t (load m t u) := U.decay
  exact ⟨(turn_value ht.1 U.exterior) ▸ M low,(zeroSlope_flux ht U.exterior) ▸ M.monotone hi⟩

theorem sector_flux_realizes {m t v P : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : load m t v<1)
    (J : P∈Ioc (turnFlux t) 0) : ∃q, DiskSector m t v q ∧ momentum t (load m t v) q=P := by
  let k := load m t v
  have mono := momentum_strictMono ht hk
  have hl : momentum t k (-1/t)=turnFlux t := turn_value ht.1 hk
  have hu : momentum t k (zeroSlope t k)=0 := zeroSlope_flux ht hk
  have lh : -1/t<zeroSlope t k := mono.lt_iff_lt.mp (by rw [hl,hu]; exact turnFlux_negative ht)
  have C : Continuous (momentum t k) := continuous_iff_continuousAt.mpr fun p=>(momentum_slope ht hk p).continuousAt
  obtain ⟨q,Q,E⟩ := intermediate_value_Icc lh.le C.continuousOn
    (show P∈Icc (momentum t k (-1/t)) (momentum t k (zeroSlope t k)) by rw [hl,hu]; exact Ioc_subset_Icc_self J)
  have qp : -1/t<q := mono.lt_iff_lt.mp (by rw [hl,E]; exact J.1)
  have lo := (div_lt_iff₀ ht.1).mp qp
  exact ⟨q,⟨hk,by linarith only [lo,mul_comm q t],Q.2⟩,E⟩

/-- Weierstrass excess in the entire unconstrained slope line. -/
theorem velocity_support_strict {t k p q : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : k<1) (ne : p≠q) :
    (q-p)*momentum t k p<lagrangian t k q-lagrangian t k p := by
  have C : Continuous (lagrangian t k) := continuous_iff_continuousAt.mpr fun x=>(lagrangian_slope ht hk x).continuousAt
  have M := momentum_strictMono ht hk
  rcases lt_or_gt_of_ne ne with l|g
  · obtain ⟨c,hc,E⟩ := exists_hasDerivAt_eq_slope (lagrangian t k) (momentum t k) l C.continuousOn
      (fun x _=>lagrangian_slope ht hk x)
    have W := M hc.1
    rw [E] at W
    simpa only [mul_comm (momentum t k p)] using (lt_div_iff₀ (sub_pos.mpr l)).mp W
  · obtain ⟨c,hc,E⟩ := exists_hasDerivAt_eq_slope (lagrangian t k) (momentum t k) g C.continuousOn
      (fun x _=>lagrangian_slope ht hk x)
    have W := M hc.2
    rw [E] at W
    have J := (div_lt_iff₀ (sub_pos.mpr g)).mp W
    linarith only [J,show (q-p)*momentum t k p= -(momentum t k p*(p-q)) by ring]

theorem velocity_support {t k p q : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : k<1) :
    (q-p)*momentum t k p≤lagrangian t k q-lagrangian t k p := by
  by_cases e : p=q
  · simp [e]
  exact (velocity_support_strict ht hk e).le

theorem exterior_support_strict {m t u p v r : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hm : 0<m)
    (U : DiskSector m t u p) (hk : load m t v<1) (ne : u≠v ∨ p≠r) :
    firstVariation t (load m t u) p (v-u) (r-p) <
      lagrangian t (load m t v) r-lagrangian t (load m t u) p := by
  obtain ⟨q,Q,E⟩ := sector_flux_realizes (m:=m) ht hk (sector_common_flux ht U)
  have A := sector_tangent_le U Q hm ht
  have B := velocity_support (p:=q) (q:=r) ht hk
  rw [E] at B; unfold firstVariation at *
  by_cases dif : u≠v ∨ p≠q
  · have J := sector_tangent_strict U Q hm ht dif
    unfold firstVariation at J; linarith only [J,B,show (r-p)*momentum t (load m t u) p=
      (q-p)*momentum t (load m t u) p+(r-q)*momentum t (load m t u) p by ring]
  · have qr : q≠r := by intro e; apply dif; exact ne.imp_right fun n h=>n (h.trans e)
    have J := velocity_support_strict ht hk qr
    rw [E] at J; linarith only [A,J,show (r-p)*momentum t (load m t u) p=
      (q-p)*momentum t (load m t u) p+(r-q)*momentum t (load m t u) p by ring]

theorem exterior_support {m t u p v r : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hm : 0<m)
    (U : DiskSector m t u p) (hk : load m t v<1) :
    firstVariation t (load m t u) p (v-u) (r-p) ≤
      lagrangian t (load m t v) r-lagrangian t (load m t u) p := by
  by_cases e : u=v ∧ p=r
  · simp [firstVariation,e.1,e.2]
  exact (exterior_support_strict ht hm U hk (by tauto)).le

#print axioms exterior_support_strict
end AdS4CFT3.DiskThermal.BlackBrane
