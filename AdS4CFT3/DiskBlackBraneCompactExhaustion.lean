import AdS4CFT3.DiskBlackBraneReconstructionRadius

/-!
# Compact exhaustion by physical entanglement wedges

The radius reconstruction function extends continuously through the
origin by assigning it radius zero. Its finite sublevels are precisely
the nested filled RT wedges, and these sublevels are compact subsets
of the planar black-brane exterior. Conversely every compact exterior
region is enclosed by one *finite* boundary disk, not just covered by
the union of all finite disks.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem boundaryAnchor_nonnegative {M : ℝ} (hM : 0≤M) {x : ℝ×ℝ} (hx : x∈exteriorMeridian M) :
    0≤boundaryAnchor M x := by
  by_cases atZero : x=(0,0)
  · rw [atZero,boundaryAnchor_zero]
  exact (boundaryAnchor_positive hM ⟨hx,atZero⟩).le

theorem boundaryAnchor_zero_iff {M : ℝ} (hM : 0≤M) {x : ℝ×ℝ} (hx : x∈exteriorMeridian M) :
    boundaryAnchor M x=0 ↔ x=(0,0) := by
  constructor
  · intro e; by_contra n; exact (boundaryAnchor_positive hM ⟨hx,n⟩).ne' e
  · rintro rfl; exact boundaryAnchor_zero _

theorem boundaryAnchor_continuous {M : ℝ} (hM : 0≤M) : ContinuousOn (boundaryAnchor M) (exteriorMeridian M) := by
  intro x hx
  by_cases z : x=(0,0)
  · subst x
    apply tendsto_order.mpr
    rw [boundaryAnchor_zero]
    constructor
    · intro b hb; filter_upwards [self_mem_nhdsWithin] with y hy; exact hb.trans_le (boundaryAnchor_nonnegative hM hy)
    · intro b bp
      obtain ⟨s,hs,ls⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) (rayLength_continuous hM bp)
      have Q := pointRadius_continuous.tendsto ((0,0):ℝ×ℝ)
      have Z : pointRadius ((0,0):ℝ×ℝ)=0 := by simp [pointRadius]
      rw [Z] at Q
      have evt := (Q.eventually_lt_const (rayLength_pos (M:=M) bp s)).filter_mono (nhdsWithin_le_nhds (s:=exteriorMeridian M))
      filter_upwards [self_mem_nhdsWithin,evt] with y hy low
      by_cases o : y=(0,0)
      · rwa [o,boundaryAnchor_zero]
      have yp : y∈puncturedExterior M := ⟨hy,o⟩
      have I := (exterior_coordinates yp).1
      exact (leafRadius_lt hM bp I).mpr (low.trans_le (ls I.1))
  · have p : puncturedExterior M ∈𝓝[exteriorMeridian M] x := by
      have E : ({(0,0)}:Set (ℝ×ℝ))ᶜ∈𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds z
      filter_upwards [self_mem_nhdsWithin,(show ∀ᶠ y in 𝓝 x, y≠(0,0) from E).filter_mono (nhdsWithin_le_nhds (s:=exteriorMeridian M))] with y hy ne
      exact ⟨hy,ne⟩
    exact ((boundaryAnchor_punctured_continuous hM) x ⟨hx,z⟩).mono_of_mem_nhdsWithin p

theorem wedge_membership {M R : ℝ} (hM : 0≤M) (hr : 0<R) {x : ℝ×ℝ} :
    x∈thermalWedge M R ↔ x∈exteriorMeridian M ∧ boundaryAnchor M x≤R := by
  constructor
  · intro W
    have E := wedge_is_exterior hM hr W
    refine ⟨E,?_⟩
    by_cases z : x=(0,0)
    · rw [z,boundaryAnchor_zero]; exact hr.le
    obtain ⟨t,ht,v,hv,eq⟩ := W
    have vp : 0<v := lt_of_le_of_ne hv.1 (by intro h; subst v; exact z (by simpa [rayPoint] using eq.symm))
    have C : rayCoordinates x=(t,v) := by rw [←eq,rayCoordinates_ray vp ht]
    have I := (exterior_coordinates (M:=M) (x:=x) ⟨E,z⟩).1
    apply le_of_not_gt
    intro g
    have L := (lt_leafRadius hM hr I).mp g
    rw [C] at L
    exact L.not_ge hv.2
  · rintro ⟨E,small⟩
    by_cases z : x=(0,0)
    · subst x; exact ⟨0,⟨le_rfl,zero_le_one⟩,0,⟨le_rfl,(rayLength_pos hr _).le⟩,by simp [rayPoint]⟩
    obtain ⟨I,Q⟩ := exterior_coordinates (M:=M) (x:=x) ⟨E,z⟩
    have L : pointRadius x≤rayLength M R (pointAngle x) := by
      apply le_of_not_gt; intro n; exact small.not_gt ((lt_leafRadius hM hr I).mpr n)
    exact ⟨pointAngle x,I.1,pointRadius x,⟨I.2.1.le,L⟩,Q⟩

theorem compact_exterior_captured {M : ℝ} (hM : 0≤M) {K : Set (ℝ×ℝ)}
    (C : IsCompact K) (H : K⊆exteriorMeridian M) :
    ∃R>0, ∀r≥R,K⊆thermalWedge M r := by
  rcases K.eq_empty_or_nonempty with e|ne
  · subst K; exact ⟨1,zero_lt_one,fun _ _=>empty_subset _⟩
  obtain ⟨x,hx,maximum⟩ := C.exists_isMaxOn ne ((boundaryAnchor_continuous hM).mono H)
  have p := boundaryAnchor_nonnegative hM (H hx)
  refine ⟨boundaryAnchor M x+1,by linarith,?_⟩
  intro r large y hy
  exact (wedge_membership hM (by linarith : 0<r)).mpr ⟨H hy,(maximum hy).trans (by linarith)⟩

def filledParam (M R : ℝ) (v : ℝ×ℝ) := rayPoint v.1 (v.2*rayLength M R v.1)

theorem compact_wedge {M R : ℝ} (hM : 0≤M) (hR : 0<R) : IsCompact (thermalWedge M R) := by
  let I := Icc (0:ℝ) 1
  have Q : filledParam M R '' (I×ˢI)=thermalWedge M R := by
    ext x; constructor
    · rintro ⟨⟨t,v⟩,⟨ht,hv⟩,rfl⟩
      have a := rayLength_pos (M:=M) hR t
      exact ⟨t,ht,v*rayLength M R t,⟨mul_nonneg hv.1 a.le,mul_le_of_le_one_left a.le hv.2⟩,rfl⟩
    · rintro ⟨t,ht,v,hv,rfl⟩
      have a := rayLength_pos (M:=M) hR t
      refine ⟨(t,v/rayLength M R t),⟨ht,div_nonneg hv.1 a.le,(div_le_one a).mpr hv.2⟩,?_⟩
      simp [filledParam,a.ne']
  have L : ContinuousOn (fun w : ℝ×ℝ=>rayLength M R w.1) (I×ˢI) :=
    (rayLength_continuous hM hR).comp continuous_fst.continuousOn (fun _ hx=>hx.1)
  have A := (continuous_snd.continuousOn (s:=I×ˢI)).mul L
  have C : ContinuousOn (filledParam M R) (I×ˢI) :=
    (A.mul (continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuous_fst.continuousOn.pow 2)))).prodMk
      (A.mul continuous_fst.continuousOn)
  rw [←Q]; exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn C

#print axioms boundaryAnchor_continuous
#print axioms compact_wedge
#print axioms compact_exterior_captured
end AdS4CFT3.DiskThermal.BlackBrane
