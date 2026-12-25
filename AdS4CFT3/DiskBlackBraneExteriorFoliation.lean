import AdS4CFT3.DiskBlackBraneHorizonProfile

/-!
# Every exterior bulk point lies on a unique concentric disk

A non-grazing polar ray with fixed angle t sees every local horizon
load c∈(0,1) exactly once as the boundary disk radius runs from zero
to infinity. Surjectivity comes from the continuous tip shooting
problem, not from a presumed smooth moduli space. In physical (ρ,z)
the resulting disjoint disk leaves foliate the punctured static
exterior, and their filled wedges exhaust the entire exterior.
No finite-radius disk touches or crosses the horizon.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def exteriorMeridian (M : ℝ) : Set (ℝ×ℝ) :=
  {x | 0≤x.1 ∧ 0≤x.2 ∧ M*x.2^3<1}

/-- The polar parameterization covers also the two coordinate axes and
the origin. The origin is the only point at which the angle is ambiguous. -/
theorem quadrant_polar {ρ z : ℝ} (hρ : 0≤ρ) (hz : 0≤z) :
    ∃t∈Icc (0:ℝ) 1, ∃v≥0, rayPoint t v=(ρ,z) := by
  let v := sqrt (ρ^2+z^2)
  have v0 : 0≤v := sqrt_nonneg _
  have vs : v^2=ρ^2+z^2 := sq_sqrt (by positivity)
  rcases eq_or_lt_of_le v0 with zero|vp
  · have r : ρ=0 := by nlinarith [sq_nonneg z]
    have d : z=0 := by nlinarith [sq_nonneg ρ]
    exact ⟨0,⟨le_rfl,zero_le_one⟩,0,le_rfl,by simp [r,d,rayPoint]⟩
  have zv : z≤v := by nlinarith [sq_nonneg ρ,sq_nonneg (z-v)]
  have ht : z/v∈Icc (0:ℝ) 1 := ⟨div_nonneg hz v0,(div_le_one vp).mpr zv⟩
  have eq : v*(z/v)=z := by field_simp
  have N := rayPoint_norm ht v
  change (v*sqrt (1-(z/v)^2))^2+(v*(z/v))^2=v^2 at N
  rw [eq,vs] at N
  have pos := mul_nonneg v0 (sqrt_nonneg (1-(z/v)^2))
  have Q : v*sqrt (1-(z/v)^2)=ρ := by nlinarith [sq_nonneg (v*sqrt (1-(z/v)^2)-ρ)]
  exact ⟨z/v,ht,v,v0,Prod.ext Q eq⟩

theorem shoot_given_local_load {c t : ℝ} (hc : c∈Ioo (0:ℝ) 1) (ht : t∈Ioc (0:ℝ) 1) :
    ∃m>0, diskLoad m t=c := by
  let F (q : ℝ) := (capOrbit q (1-t)).1
  have C : ContinuousOn F (Icc 0 1) := (orbit_section_cont (reverse_mem ht)).fst
  have h0 := orbit_square (q:=0) ⟨le_rfl,zero_le_one⟩ (reverse_mem ht)
  have f0 : F 0=0 := le_antisymm h0.2.1 h0.1
  have f1 : F 1=1 := horizon_orbit_load (reverse_mem ht)
  obtain ⟨q,hq,A⟩ := intermediate_value_Icc zero_le_one C (show c∈Icc (F 0) (F 1) by rw [f0,f1]; exact Ioo_subset_Icc_self hc)
  have qp : 0<q := lt_of_le_of_ne hq.1 (by intro e; subst q; exact hc.1.ne (f0.symm.trans A))
  have ql : q<1 := lt_of_le_of_ne hq.2 (by intro e; subst q; exact hc.2.ne (A.symm.trans f1))
  have m := boundaryMass q
  have mp := qp.trans_le (boundaryMass_ge_tip (show q∈Ico (0:ℝ) 1 from ⟨qp.le,ql⟩))
  refine ⟨boundaryMass q,mp,?_⟩
  rw [diskLoad_from_tip mp ht,physicalTip_eq ⟨qp,ql⟩]; exact A

theorem local_load_radius {M t v : ℝ} (hM : 0<M) (ht : t∈Ioc (0:ℝ) 1) (hv : 0<v)
    (ext : M*(v*t)^3<1) : ∃R>0, rayLength M R t=v := by
  have cp := mul_pos hM (pow_pos (mul_pos hv ht.1) 3)
  obtain ⟨m,mp,e⟩ := shoot_given_local_load ⟨cp,ext⟩ ht
  let R := (m/M)^(1/3:ℝ)
  have R0 : 0<R := rpow_pos_of_pos (div_pos mp hM) _
  have ec : M*R^3=m := by
    unfold R; rw [←rpow_mul_natCast (div_pos mp hM).le]; norm_num
    field_simp [hM.ne']
  refine ⟨R,R0,?_⟩
  have E := dimensional_disk_load M R t
  rw [ec,e] at E
  have cube := mul_left_cancel₀ hM.ne' E
  have eq : rayLength M R t*t=v*t := by
    by_contra neq
    rcases lt_or_gt_of_ne neq with l|g
    · exact (pow_lt_pow_left₀ l (mul_pos (rayLength_pos R0 _) ht.1).le (by decide : 3≠0)).ne cube
    · exact (pow_lt_pow_left₀ g (mul_pos hv ht.1).le (by decide : 3≠0)).ne cube.symm
  exact mul_right_cancel₀ ht.1.ne' eq

theorem rayLength_realizes {M t v : ℝ} (hM : 0≤M) (ht : t∈Icc (0:ℝ) 1) (hv : 0<v)
    (ext : M*(v*t)^3<1) : ∃!R : ℝ, 0<R ∧ rayLength M R t=v := by
  have existsR : ∃R>0,rayLength M R t=v := by
    rcases eq_or_lt_of_le hM with e|mp
    · subst M; exact ⟨v,hv,rayLength_vacuum v ht⟩
    rcases eq_or_lt_of_le ht.1 with z|tp
    · subst t; exact ⟨v,hv,rayLength_boundary mp.le hv.le⟩
    exact local_load_radius mp ⟨tp,ht.2⟩ hv ext
  obtain ⟨R,R0,H⟩ := existsR
  refine ⟨R,⟨R0,H⟩,?_⟩
  rintro r ⟨r0,K⟩
  by_contra ne
  rcases lt_or_gt_of_ne ne with l|g
  · exact (rayLength_strictMono hM r0 l ht).ne (K.trans H.symm)
  · exact (rayLength_strictMono hM R0 g ht).ne (H.trans K.symm)

theorem thermal_surface_foliation {M : ℝ} (hM : 0≤M) {x : ℝ×ℝ}
    (hx : x∈exteriorMeridian M) (nz : x≠(0,0)) : ∃! R : ℝ, 0<R ∧ x∈thermalSurface M R := by
  obtain ⟨t,ht,v,v0,e⟩ := quadrant_polar hx.1 hx.2.1
  have eq : rayPoint t v=x := e
  have vp : 0<v := lt_of_le_of_ne v0 (by intro z; subst v; exact nz (by simpa [rayPoint] using eq.symm))
  have ext : M*(v*t)^3<1 := by change M*(rayPoint t v).2^3<1; rw [eq]; exact hx.2.2
  obtain ⟨R,hr,_⟩ := rayLength_realizes hM ht vp ext
  have H : x∈thermalSurface M R := ⟨t,ht,by rw [hr.2]; exact eq⟩
  refine ⟨R,⟨hr.1,H⟩,?_⟩
  rintro r ⟨rp,K⟩
  by_contra ne; rcases lt_or_gt_of_ne ne with l|g
  · exact Set.disjoint_left.mp (thermal_surfaces_disjoint hM rp l) K H
  · exact Set.disjoint_left.mp (thermal_surfaces_disjoint hM hr.1 g) H K

theorem wedge_is_exterior {M R : ℝ} (hM : 0≤M) (hR : 0<R) : thermalWedge M R⊆exteriorMeridian M := by
  rintro x ⟨t,ht,v,hv,rfl⟩
  have z := mul_nonneg hv.1 ht.1
  have dz := mul_le_mul_of_nonneg_right hv.2 ht.1
  refine ⟨mul_nonneg hv.1 (sqrt_nonneg _),z,?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z dz 3) hM).trans_lt (physical_disk_exterior hM hR ht)

theorem thermal_wedges_exhaust_exterior {M : ℝ} (hM : 0≤M) :
    (⋃R>0, thermalWedge M R)=exteriorMeridian M := by
  ext x; constructor
  · intro h; obtain ⟨R,hR,inside⟩ := mem_iUnion₂.mp h
    exact wedge_is_exterior hM hR inside
  · intro hx
    by_cases z : x=(0,0)
    · subst x
      apply mem_iUnion₂.mpr
      exact ⟨1,zero_lt_one,0,⟨le_rfl,zero_le_one⟩,0,⟨le_rfl,(rayLength_pos zero_lt_one _).le⟩,by simp [rayPoint]⟩
    obtain ⟨R,hR,_⟩ := thermal_surface_foliation hM hx z
    exact mem_iUnion₂.mpr ⟨R,hR.1,surface_inside_wedge hR.1 hR.2⟩

#print axioms thermal_surface_foliation
#print axioms thermal_wedges_exhaust_exterior
end AdS4CFT3.DiskThermal.BlackBrane
