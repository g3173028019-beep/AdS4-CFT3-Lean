import AdS4CFT3.DiskBlackBraneGradient

/-!
# Global uniqueness of a regular exterior extremal disk

For two disks at the same positive black-brane mass the product
(height difference)(momentum difference) vanishes at both endpoints.
Its derivative is the two-point Euler gradient pairing: nonnegative
everywhere, strictly positive wherever the height or slope differs.
Thus the entire anchored disk, including its cap, is unique *if it
exists*. The vacuum hemisphere is treated explicitly at zero mass.
This does not assume a small mass, closeness to a perturbative seed,
or equality of the UV shooting momenta.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def pairing (m : ℝ) (u p v q : ℝ→ℝ) (t : ℝ) : ℝ :=
  (v t-u t)*(radialFlux m v q t-radialFlux m u p t)

def comparisonDensity (m : ℝ) (u p v q : ℝ→ℝ) (t : ℝ) : ℝ :=
  (v t-u t)*(force t (load m t (v t)) (q t)-force t (load m t (u t)) (p t))+
    (q t-p t)*(radialFlux m v q t-radialFlux m u p t)

theorem pairing_boundary {m : ℝ} {u p v q : ℝ→ℝ} (s : Extremal m u p) (r : Extremal m v q) :
    pairing m u p v q 0=0 := by simp [pairing,s.anchored,r.anchored]

theorem pairing_cap (m : ℝ) (u p v q : ℝ→ℝ) :
    pairing m u p v q 1=0 := by simp [pairing,radialFlux,axis_momentum]

theorem pairing_deriv {m : ℝ} {u p v q : ℝ→ℝ} (s : Extremal m u p) (r : Extremal m v q)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (pairing m u p v q) (comparisonDensity m u p v q t) t := by
  apply (((r.tangent t ht).fun_sub (s.tangent t ht)).fun_mul
    ((r.equation t ht).fun_sub (s.equation t ht))).congr_deriv
  unfold comparisonDensity
  ring

theorem pairing_cont {m : ℝ} {u p v q : ℝ→ℝ} (s : Extremal m u p) (r : Extremal m v q)
    (hm : 0≤m) : ContinuousOn (pairing m u p v q) (Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with z|t0
  · subst t
    apply ContinuousWithinAt.mono (s:=Icc (0:ℝ) 1) (t:=Ici 0) _ Icc_subset_Ici_self
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto (pairing m u p v q) _ (𝓝 (pairing m u p v q 0))
    rw [pairing_boundary s r]
    have L := ((uv_height r).sub (uv_height s)).mul
      ((radialFlux_boundary_limit r hm).sub (radialFlux_boundary_limit s hm))
    change Tendsto (fun t=>(v t-u t)*(radialFlux m v q t-radialFlux m u p t)) _ (𝓝 0)
    simpa only [sub_self,zero_mul] using L
  · have C : ContinuousOn (pairing m u p v q) (Ioc 0 1) :=
      ((r.continuous.sub s.continuous).mono Ioc_subset_Icc_self).mul
        ((flux_continuous r).sub (flux_continuous s))
    apply (C t ⟨t0,ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds t0).filter_mono
      (nhdsWithin_le_nhds (s:=Icc 0 1))] with x hx x0
    exact ⟨x0,hx.2⟩

theorem comparison_strict {m : ℝ} {u p v q : ℝ→ℝ} (s : Extremal m u p) (r : Extremal m v q)
    (hm : 0<m) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) (n : u t≠v t ∨ p t≠q t) :
    0 < comparisonDensity m u p v q t :=
  sector_gradient_strict (extremal_in_sector s hm.le ht) (extremal_in_sector r hm.le ht) hm ht n

theorem comparison_nonneg {m : ℝ} {u p v q : ℝ→ℝ} (s : Extremal m u p) (r : Extremal m v q)
    (hm : 0<m) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : 0 ≤ comparisonDensity m u p v q t := by
  by_cases e : u t=v t ∧ p t=q t
  · simp only [comparisonDensity,e.1,e.2,sub_self,zero_mul,zero_add,le_refl]
  · apply (comparison_strict s r hm ht ?_).le
    tauto

theorem pairing_zero {m : ℝ} {u p v q : ℝ→ℝ} (s : Extremal m u p) (r : Extremal m v q)
    (hm : 0<m) : EqOn (pairing m u p v q) (fun _=>0) (Icc 0 1) := by
  have M : MonotoneOn (pairing m u p v q) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (pairing_cont s r hm.le)
    · intro t h; rw [interior_Icc] at h; exact (pairing_deriv s r h).differentiableAt.differentiableWithinAt
    · intro t h; rw [interior_Icc] at h
      rw [(pairing_deriv s r h).deriv]; exact comparison_nonneg s r hm h
  intro t ht
  have lo := M (show (0:ℝ)∈Icc 0 1 by norm_num) ht ht.1
  have hi := M ht (show (1:ℝ)∈Icc 0 1 by norm_num) ht.2
  rw [pairing_boundary s r] at lo
  rw [pairing_cap] at hi
  exact le_antisymm hi lo

theorem extremal_unique_positive {m : ℝ} {u p v q : ℝ→ℝ} (s : Extremal m u p) (r : Extremal m v q)
    (hm : 0<m) : EqOn u v (Icc 0 1) ∧ EqOn p q (Ioc 0 1) := by
  have W := pairing_zero s r hm
  have interiorEq (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : u t=v t ∧ p t=q t := by
    have A : pairing m u p v q =ᶠ[𝓝 t] fun _=>0 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      exact W (Ioo_subset_Icc_self hx)
    have D := ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq A).unique (pairing_deriv s r ht)
    by_contra n
    have pos := comparison_strict s r hm ht (show u t≠v t ∨ p t≠q t from by tauto)
    linarith
  have c : Icc (0:ℝ) 1 ⊆ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]
  have U : EqOn u v (Icc (0:ℝ) 1) := (show EqOn u v (Ioo 0 1) from fun t h=>(interiorEq t h).1)
    |>.of_subset_closure s.continuous r.continuous Ioo_subset_Icc_self c
  have P : EqOn p q (Ioc (0:ℝ) 1) := (show EqOn p q (Ioo 0 1) from fun t h=>(interiorEq t h).2)
    |>.of_subset_closure s.regular r.regular Ioo_subset_Ioc_self (Ioc_subset_Icc_self.trans c)
  exact ⟨U,P⟩

/-- At zero mass the exact integrated flux is zero, hence the slope itself
vanishes. This also gives the unique anchored solution without any shooting. -/
theorem vacuum_rigidity {u p : ℝ→ℝ} (s : Extremal 0 u p) :
    EqOn u (fun _=>0) (Icc 0 1) ∧ EqOn p (fun _=>0) (Ioc 0 1) := by
  have slopeZero {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : p t=0 := by
    have Z := radialFlux_boundary_tail s (le_refl _) ⟨ht.1,ht.2.le⟩
    have h : momentum t 0 (p t)=0 := by simpa [boundaryMomentum,radialFlux,load] using Z
    apply (momentum_strictMono ht (show (0:ℝ)<1 by norm_num)).injective
    simpa [momentum,coeffB] using h
  have hd {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt u 0 t := (slopeZero ht) ▸ s.tangent t ht
  have M : MonotoneOn u (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) s.continuous
    · intro t h; rw [interior_Icc] at h; exact (hd h).differentiableAt.differentiableWithinAt
    · intro t h; rw [interior_Icc] at h; rw [(hd h).deriv]
  have A : AntitoneOn u (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) s.continuous
    · intro t h; rw [interior_Icc] at h; exact (hd h).differentiableAt.differentiableWithinAt
    · intro t h; rw [interior_Icc] at h; rw [(hd h).deriv]
  refine ⟨fun t ht=>?_,?_⟩
  · have z : (0:ℝ)∈Icc 0 1 := by norm_num
    simpa [s.anchored] using le_antisymm (A z ht ht.1) (M z ht ht.1)
  · apply (show EqOn p (fun _=>0) (Ioo (0:ℝ) 1) from fun _ ht=>slopeZero ht).of_subset_closure
      s.regular continuousOn_const Ioo_subset_Ioc_self
    rw [closure_Ioo zero_ne_one]
    exact Ioc_subset_Icc_self

theorem extremal_unique {m : ℝ} {u p v q : ℝ→ℝ} (s : Extremal m u p) (r : Extremal m v q)
    (hm : 0≤m) : EqOn u v (Icc 0 1) ∧ EqOn p q (Ioc 0 1) := by
  rcases eq_or_lt_of_le hm with e|h
  · subst m
    exact ⟨(vacuum_rigidity s).1.trans (vacuum_rigidity r).1.symm,
      (vacuum_rigidity s).2.trans (vacuum_rigidity r).2.symm⟩
  · exact extremal_unique_positive s r h

#print axioms extremal_unique
end AdS4CFT3.DiskThermal.BlackBrane
