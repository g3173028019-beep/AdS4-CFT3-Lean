import AdS4CFT3.DiskBlackBraneGradient
import AdS4CFT3.DiskBlackBraneRenormalized

/-!
# Supporting-plane inequality for the unexpanded area

On the entire physical sector the tangent plane at any exterior
height/slope pair lies strictly below the exact area at every distinct
admissible pair. This is an off-shell estimate, not an equation only
along solutions, and includes the mass-dependent radial force term.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem lagrangian_path {a b s t : ℝ} {K p : ℝ→ℝ} (ht : t∈Ioo (0:ℝ) 1)
    (hk : K s<1) (dk : HasDerivAt K (3*K s*a) s) (dp : HasDerivAt p b s) :
    HasDerivAt (fun x=>lagrangian t (K x) (p x)) (firstVariation t (K s) (p s) a b) s := by
  have D := (gram_path_d (t:=t) hk dk dp).sqrt (gram_pos ht hk _).ne'
  apply (D.div_const (t^2)).congr_deriv
  rw [firstVariation_ratio]
  field_simp [ht.1.ne',(sqrt_pos.mpr (gram_pos ht hk _)).ne'] <;> ring

theorem mix_offset (u v s : ℝ) : mix u v s-u=s*(v-u) := by
  unfold mix; ring

theorem mix_ne_left {u v s : ℝ} (hs : s≠0) (h : u≠v) : u ≠ mix u v s := by
  intro e
  have z := mix_offset u v s
  rw [←e,sub_self] at z
  exact mul_ne_zero hs (sub_ne_zero.mpr h.symm) z.symm

theorem sector_tangent_strict {m t u p v q : ℝ} (h : DiskSector m t u p) (g : DiskSector m t v q)
    (hm : 0<m) (ht : t∈Ioo (0:ℝ) 1) (hneq : u≠v ∨ p≠q) :
    firstVariation t (load m t u) p (v-u) (q-p) <
      lagrangian t (load m t v) q-lagrangian t (load m t u) p := by
  let U := mix u v
  let Q := mix p q
  let N₀ := firstVariation t (load m t u) p (v-u) (q-p)
  let f (s : ℝ) := lagrangian t (load m t (U s)) (Q s) - s*N₀
  have d (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivAt f (firstVariation t (load m t (U s)) (Q s) (v-u) (q-p)-N₀) s := by
    have D := lagrangian_path (K:=fun x=>load m t (mix u v x)) (p:=mix p q)
      (a:=v-u) (b:=q-p) (s:=s) ht (h.interpolate g hm.le ht hs).exterior
      (load_mix_d m t u v s) (mix_d p q s)
    simpa only [one_mul] using D.fun_sub ((hasDerivAt_id' s).mul_const N₀)
  have M : StrictMonoOn f (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs=>(d s hs).continuousAt.continuousWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    have J := h.interpolate g hm.le ht (Ioo_subset_Icc_self hs)
    have S := sector_gradient_strict h J hm ht
      (hneq.imp (mix_ne_left hs.1.ne') (mix_ne_left hs.1.ne'))
    rw [mix_offset,mix_offset] at S
    have X : 0 < s*(firstVariation t (load m t (U s)) (Q s) (v-u) (q-p)-N₀) := by
      unfold N₀ U Q firstVariation
      linarith [show s*((v-u)*force t (load m t (mix u v s)) (mix p q s)+
        (q-p)*momentum t (load m t (mix u v s)) (mix p q s) -
        ((v-u)*force t (load m t u) p+(q-p)*momentum t (load m t u) p)) =
        s*(v-u)*(force t (load m t (mix u v s)) (mix p q s)-force t (load m t u) p)+
        s*(q-p)*(momentum t (load m t (mix u v s)) (mix p q s)-momentum t (load m t u) p) by ring]
    rw [(d s (Ioo_subset_Icc_self hs)).deriv]
    exact pos_of_mul_pos_right X hs.1.le
  have B := M (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) zero_lt_one
  simp only [f,U,Q,mix,zero_mul,one_mul,sub_zero,zero_add,add_zero,sub_self,N₀] at B
  linarith

theorem sector_tangent_le {m t u p v q : ℝ} (h : DiskSector m t u p) (g : DiskSector m t v q)
    (hm : 0<m) (ht : t∈Ioo (0:ℝ) 1) :
    firstVariation t (load m t u) p (v-u) (q-p) ≤
      lagrangian t (load m t v) q-lagrangian t (load m t u) p := by
  by_cases e : u=v ∧ p=q
  · rcases e with ⟨rfl,rfl⟩; simp [firstVariation]
  · exact (sector_tangent_strict h g hm ht (by tauto)).le

theorem excess_difference (m : ℝ) (u p v q : ℝ→ℝ) (t : ℝ) :
    excessDensity m v q t-excessDensity m u p t =
      lagrangian t (load m t (v t)) (q t)-lagrangian t (load m t (u t)) (p t) := by
  unfold excessDensity lagrangian; ring

#print axioms sector_tangent_strict
end AdS4CFT3.DiskThermal.BlackBrane
