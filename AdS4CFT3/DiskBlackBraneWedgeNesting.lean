import AdS4CFT3.DiskBlackBraneStrongComparison

/-!
# Entanglement-wedge nesting for all concentric thermal disks

In the static exterior slice, a polar ray t=z/√(ρ²+z²) intersects the
rotational disk once, at physical radius R exp(u(t)). The preceding
strong comparison strictly orders these radii. We turn that comparison
into disjoint surfaces and strictly included enclosed bulk regions in
the physical (ρ,z) meridional plane; rotation about the same axis
recovers the spatial regions. The statement concerns the static RT
homology regions and uses no inequality of boundary quantum theory.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def rayLength (M R t : ℝ) := R*exp ((physicalDisk (M*R^3)).1 t)

theorem rayLength_pos {M R : ℝ} (hR : 0<R) (t : ℝ) : 0<rayLength M R t :=
  mul_pos hR (exp_pos _)

theorem rayLength_boundary {M R : ℝ} (hM : 0≤M) (hR : 0≤R) : rayLength M R 0=R := by
  simp [rayLength,(physical_disk_regular (mul_nonneg hM (pow_nonneg hR 3))).anchored]

theorem rayLength_vacuum (R : ℝ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : rayLength 0 R t=R := by
  have U := (vacuum_rigidity (physical_disk_regular (le_refl 0))).1 ht
  simp only [rayLength,zero_mul,U,exp_zero,mul_one]

theorem rayLength_strictMono {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (h : r<R)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : rayLength M r t<rayLength M R t := by
  rcases eq_or_lt_of_le hM with eq|mp
  · subst M; simpa only [rayLength_vacuum _ ht] using h
  have hp := hr.trans h
  let d := log (R/r)
  have ed : exp d=R/r := exp_log (div_pos hp hr)
  have n : M*R^3=M*r^3*exp (3*d) := by
    rw [show 3*d=d+d+d by ring,exp_add,exp_add,ed]
    field_simp [hr.ne']
  have mn : M*r^3<M*R^3 := mul_lt_mul_of_pos_left (by gcongr) mp
  have H := exp_lt_exp.mpr ((physical_disk_order (mul_pos mp (pow_pos hr 3)) mn n).1 t ht)
  rw [exp_add,ed] at H
  unfold rayLength
  calc
    r*exp ((physicalDisk (M*r^3)).1 t) < r*(exp ((physicalDisk (M*R^3)).1 t)*(R/r)) := mul_lt_mul_of_pos_left H hr
    _ = R*exp ((physicalDisk (M*R^3)).1 t) := by field_simp [hr.ne']

/-- Positive-quadrant meridian of the Poincaré time slice. Coordinate
one is boundary distance ρ, coordinate two is holographic depth z. -/
def rayPoint (t v : ℝ) : ℝ×ℝ := (v*sqrt (1-t^2),v*t)

theorem rayPoint_norm {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (v : ℝ) :
    (rayPoint t v).1^2+(rayPoint t v).2^2=v^2 := by
  have h := Real.sq_sqrt (show 0≤1-t^2 by nlinarith [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  change (v*sqrt (1-t^2))^2+(v*t)^2=v^2
  rw [mul_pow,mul_pow,h]; ring

theorem rayPoint_radius_unique {s t a b : ℝ} (hs : s∈Icc (0:ℝ) 1)
    (ht : t∈Icc (0:ℝ) 1) (ha : 0≤a) (hb : 0≤b)
    (e : rayPoint s a=rayPoint t b) : a=b := by
  have Q := rayPoint_norm hs a
  rw [e,rayPoint_norm ht] at Q
  nlinarith [sq_nonneg (a-b)]

theorem rayPoint_unique {s t a b : ℝ} (hs : s∈Icc (0:ℝ) 1)
    (ht : t∈Icc (0:ℝ) 1) (ha : 0<a) (hb : 0≤b)
    (e : rayPoint s a=rayPoint t b) : s=t ∧ a=b := by
  have ab := rayPoint_radius_unique hs ht ha.le hb e
  subst b; have d := congrArg Prod.snd e
  exact ⟨mul_left_cancel₀ ha.ne' d,rfl⟩

def thermalSurface (M R : ℝ) : Set (ℝ×ℝ) :=
  {x | ∃t∈Icc (0:ℝ) 1, rayPoint t (rayLength M R t)=x}

def thermalWedge (M R : ℝ) : Set (ℝ×ℝ) :=
  {x | ∃t∈Icc (0:ℝ) 1, ∃a∈Icc (0:ℝ) (rayLength M R t), rayPoint t a=x}

theorem surface_inside_wedge {M R : ℝ} (hR : 0<R) : thermalSurface M R⊆thermalWedge M R := by
  rintro x ⟨t,ht,rfl⟩
  exact ⟨t,ht,rayLength M R t,⟨(rayLength_pos hR _).le,le_rfl⟩,rfl⟩

theorem thermal_surfaces_disjoint {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (h : r<R) :
    Disjoint (thermalSurface M r) (thermalSurface M R) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s,hs,rfl⟩ ⟨t,ht,eq⟩
  have K := rayPoint_unique ht hs (rayLength_pos (hr.trans h) t) (rayLength_pos hr s).le eq
  rw [K.1] at K
  exact (rayLength_strictMono hM hr h hs).ne' K.2

theorem thermal_wedge_subset {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (h : r<R) :
    thermalWedge M r⊆thermalWedge M R := by
  rintro x ⟨t,ht,a,ha,eq⟩
  exact ⟨t,ht,a,⟨ha.1,ha.2.trans (rayLength_strictMono hM hr h ht).le⟩,eq⟩

/-- Strict nesting in spacetime's meridional coordinates, not just a
comparison of areas or of tip depths. Even the outer RT surface is
entirely outside the smaller filled region. -/
theorem outer_surface_outside {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (h : r<R) :
    Disjoint (thermalWedge M r) (thermalSurface M R) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s,hs,a,ha,rfl⟩ ⟨t,ht,eq⟩
  have K := rayPoint_unique ht hs (rayLength_pos (hr.trans h) t) ha.1 eq
  have L := rayLength_strictMono hM hr h hs
  rw [K.1] at K
  exact L.not_ge (K.2.le.trans ha.2)

theorem thermal_wedge_strict_nesting {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (h : r<R) :
    thermalWedge M r⊂thermalWedge M R := by
  refine ⟨thermal_wedge_subset hM hr h,?_⟩
  intro rev
  let x := rayPoint 1 (rayLength M R 1)
  have hx : x∈thermalSurface M R := ⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩
  exact Set.disjoint_left.mp (outer_surface_outside hM hr h)
    (rev (surface_inside_wedge (hr.trans h) hx)) hx

#print axioms thermal_wedge_strict_nesting
#print axioms thermal_surfaces_disjoint
end AdS4CFT3.DiskThermal.BlackBrane
