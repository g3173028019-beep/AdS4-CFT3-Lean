import AdS4CFT3.DiskBlackBraneExteriorFoliation

/-!
# The boundary radius as a continuous geometric reconstruction observable

Assign to a nonzero exterior point the radius of the unique boundary
disk whose RT surface contains it. Strict separation on each polar ray
makes all strict radius sublevels and superlevels open, even without
assuming transverse differentiability of the family. Thus small changes
in bulk position produce small changes in the recovering boundary radius.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def polarExterior (M : ℝ) : Set (ℝ×ℝ) :=
  {x | x.1∈Icc (0:ℝ) 1 ∧ 0<x.2 ∧ M*(x.2*x.1)^3<1}

def leafRadius (M : ℝ) (x : ℝ×ℝ) := by
  classical
  exact if h:∃R>0,rayLength M R x.1=x.2 then h.choose else 0

theorem leafRadius_spec {M : ℝ} (hM : 0≤M) {x : ℝ×ℝ} (hx : x∈polarExterior M) :
    0<leafRadius M x ∧ rayLength M (leafRadius M x) x.1=x.2 := by
  have H : ∃R>0,rayLength M R x.1=x.2 := (rayLength_realizes hM hx.1 hx.2.1 hx.2.2).exists
  unfold leafRadius; rw [dite_eq_left H]; exact H.choose_spec

theorem leafRadius_lt {M R : ℝ} (hM : 0≤M) (hr : 0<R) {x : ℝ×ℝ} (hx : x∈polarExterior M) :
    leafRadius M x<R ↔ x.2<rayLength M R x.1 := by
  obtain ⟨p,d⟩ := leafRadius_spec hM hx
  constructor
  · intro l; exact d.symm.trans_lt (rayLength_strictMono hM p l hx.1)
  · intro l; by_contra n
    rcases lt_or_eq_of_le (le_of_not_gt n) with g|eq
    · exact l.not_ge ((rayLength_strictMono hM hr g hx.1).le.trans_eq d)
    · rw [eq,d] at l; exact l.false

theorem lt_leafRadius {M R : ℝ} (hM : 0≤M) (hr : 0<R) {x : ℝ×ℝ} (hx : x∈polarExterior M) :
    R<leafRadius M x ↔ rayLength M R x.1<x.2 := by
  obtain ⟨p,d⟩ := leafRadius_spec hM hx
  constructor
  · intro l; exact (rayLength_strictMono hM hr l hx.1).trans_eq d
  · intro l; by_contra n
    rcases lt_or_eq_of_le (le_of_not_gt n) with g|eq
    · exact l.not_ge (d.symm.trans_le (rayLength_strictMono hM p g hx.1).le)
    · rw [←eq,d] at l; exact l.false

theorem rayLength_continuous {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    ContinuousOn (rayLength M R) (Icc 0 1) :=
  continuousOn_const.mul (continuous_exp.comp_continuousOn (physical_disk_regular (mul_nonneg hM (pow_nonneg hr.le 3))).continuous)

theorem rayLength_angular_continuous {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    ContinuousOn (fun x : ℝ×ℝ=>rayLength M R x.1) (polarExterior M) :=
  (rayLength_continuous hM hr).comp continuous_fst.continuousOn (fun _ h=>h.1)

theorem leafRadius_continuous {M : ℝ} (hM : 0≤M) : ContinuousOn (leafRadius M) (polarExterior M) := by
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases lt_or_ge 0 a with ap|an
    · have q := (lt_leafRadius hM ap hx).mp ha
      have C := (rayLength_angular_continuous hM ap) x hx
      have S : ContinuousWithinAt Prod.snd (polarExterior M) x := continuous_snd.continuousWithinAt
      filter_upwards [self_mem_nhdsWithin,C.tendsto.eventually_lt S.tendsto q] with y hy h
      exact (lt_leafRadius hM ap hy).mpr h
    · filter_upwards [self_mem_nhdsWithin] with y hy; exact an.trans_lt (leafRadius_spec hM hy).1
  · intro b hb
    have bp := (leafRadius_spec hM hx).1.trans hb
    have q := (leafRadius_lt hM bp hx).mp hb
    have C := (rayLength_angular_continuous hM bp) x hx
    have S : ContinuousWithinAt Prod.snd (polarExterior M) x := continuous_snd.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin,S.tendsto.eventually_lt C.tendsto q] with y hy h
    exact (leafRadius_lt hM bp hy).mpr h

def pointRadius (x : ℝ×ℝ) := sqrt (x.1^2+x.2^2)
def pointAngle (x : ℝ×ℝ) := x.2/pointRadius x
def rayCoordinates (x : ℝ×ℝ) : ℝ×ℝ := (pointAngle x,pointRadius x)

theorem pointRadius_ray {v t : ℝ} (hv : 0≤v) (ht : t∈Icc (0:ℝ) 1) :
    pointRadius (rayPoint t v)=v := by rw [pointRadius,rayPoint_norm ht,sqrt_sq hv]

theorem rayCoordinates_ray {v t : ℝ} (hv : 0<v) (ht : t∈Icc (0:ℝ) 1) :
    rayCoordinates (rayPoint t v)=(t,v) := by
  unfold rayCoordinates pointAngle; rw [pointRadius_ray hv.le ht]
  congr 1
  change v*t/v=t; field_simp [hv.ne']

theorem pointRadius_continuous : Continuous pointRadius :=
  continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))

def puncturedExterior (M : ℝ) := exteriorMeridian M \ {(0,0)}

theorem exterior_coordinates {M : ℝ} {x : ℝ×ℝ} (hx : x∈puncturedExterior M) :
    rayCoordinates x∈polarExterior M ∧ rayPoint (pointAngle x) (pointRadius x)=x := by
  have Q := hx.1
  obtain ⟨t,ht,v,hv,eq⟩ := quadrant_polar Q.1 Q.2.1
  change rayPoint t v=x at eq
  have vp : 0<v := lt_of_le_of_ne hv (by intro z; subst v; exact hx.2 (by simpa [rayPoint] using eq.symm))
  have C : rayCoordinates x=(t,v) := eq ▸ rayCoordinates_ray vp ht
  constructor
  · rw [C]; exact ⟨ht,vp,by have F := Q.2.2; rw [←eq] at F; exact F⟩
  · change rayPoint (rayCoordinates x).1 (rayCoordinates x).2=x
    rw [C]; exact eq

theorem rayCoordinates_continuousOn (M : ℝ) : ContinuousOn rayCoordinates (puncturedExterior M) := by
  apply (continuous_snd.continuousOn.div pointRadius_continuous.continuousOn ?_).prodMk pointRadius_continuous.continuousOn
  exact fun x hx=>(exterior_coordinates hx).1.2.1.ne'

def boundaryAnchor (M : ℝ) (x : ℝ×ℝ) := leafRadius M (rayCoordinates x)

theorem boundaryAnchor_positive {M : ℝ} (hM : 0≤M) {x : ℝ×ℝ} (hx : x∈puncturedExterior M) :
    0<boundaryAnchor M x := (leafRadius_spec hM (exterior_coordinates hx).1).1

theorem boundaryAnchor_zero (M : ℝ) : boundaryAnchor M (0,0)=0 := by
  have H : ¬∃R>0,rayLength M R (rayCoordinates (0,0)).1=(rayCoordinates (0,0)).2 := by
    rintro ⟨R,r0,h⟩
    have p := rayLength_pos (M:=M) r0 ((rayCoordinates (0,0)).1)
    rw [h] at p; simpa [rayCoordinates,pointRadius] using p
  simp [boundaryAnchor,leafRadius,H]

theorem boundaryAnchor_punctured_continuous {M : ℝ} (hM : 0≤M) :
    ContinuousOn (boundaryAnchor M) (puncturedExterior M) :=
  (leafRadius_continuous hM).comp (rayCoordinates_continuousOn M) fun _ hx=>(exterior_coordinates hx).1

#print axioms boundaryAnchor_punctured_continuous
end AdS4CFT3.DiskThermal.BlackBrane
