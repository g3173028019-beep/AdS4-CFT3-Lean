import AdS4CFT3.DiskBlackBraneTipThresholdDetuning

/-!
# The actual last-contact depth as a function of boundary separation

The maximum critical depth occurs at the tip threshold D. Its leading
curvature is quadratic on both sides with a *common* coefficient; this
statement takes d itself as the independent boundary control parameter.
It rules out a cusp in the depth response even though the type of the
last tangency changes from internal to external.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def actualContactDepth (M r R d : ℝ) := by
  classical
  exact if h : ∃t,LastRimPoint M r R d t then h.choose else 0

theorem actualContactDepth_spec {M r R d : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R)
    (lo : R-r<d) (hi : d<R+r) : LastRimPoint M r R d (actualContactDepth M r R d) := by
  have H := actual_last_rim hM hr rR lo hi
  rw [actualContactDepth,dite_eq_left H]; exact H.choose_spec

theorem LastRimPoint.strict_before {M r R d t z : ℝ} (P : LastRimPoint M r R d t)
    (hz : z∈Icc (0:ℝ) (capDepth M r)) (C : strictCrossRange M r R d z) : z<t := by
  rcases lt_trichotomy z t with h|e|h
  · exact h
  · subst z
    rcases P.tangent with g|s
    · exact False.elim (C.1.ne g)
    · exact False.elim (C.2.ne' s)
  · rcases P.after z hz h with g|s
    · exact False.elim (g.asymm C.1)
    · exact False.elim (s.asymm C.2)

theorem actualDepth_near_threshold {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    Tendsto (actualContactDepth M r R) (𝓝[≠] (tipRadiusThreshold M r R)) (𝓝[<] (capDepth M r)) := by
  let D := tipRadiusThreshold M r R
  let T := capDepth M r
  let Z := actualContactDepth M r R
  have B := tipRadiusThreshold_bounds hM hr rR
  have low : R-r<D := B.1
  have high : D<R+r := by dsimp [D]; linarith only [hr,B.2]
  have domain : ∀ᶠ d in 𝓝[≠] D, d∈Ioo (R-r) (R+r) := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds low high)
  have strict : ∀ᶠ d in 𝓝[≠] D,Z d<T := by
    filter_upwards [domain,self_mem_nhdsWithin] with d I n
    have P := actualContactDepth_spec hM hr rR I.1 I.2
    apply P.depth.2.lt_of_ne
    intro e
    rcases P.tangent with g|s
    · rw [e,(contact_boundary_and_tip hM hr rR).2.2.1] at g; exact n g.symm
    · rw [e,(contact_boundary_and_tip hM hr rR).2.2.2] at s; exact n s.symm
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,fun a ha=>strict.mono (fun _ l=>l.trans ha)⟩,strict⟩
  intro b bt
  obtain ⟨z,za,zt⟩ := exists_between (max_lt (capDepth_positive (M:=M) hr) bt)
  have I : z∈Ico (0:ℝ) T := ⟨((le_max_left _ _).trans_lt za).le,zt⟩
  have C := tip_last_contact hM hr rR I
  have V : ∀ᶠ d in 𝓝[≠] D, d∈Ioo (contactGap M r R z) (contactSum M r R z) :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds C.1 C.2)
  filter_upwards [domain,V] with d Dm K
  exact ((le_max_right _ _).trans_lt za).trans ((actualContactDepth_spec hM hr rR Dm.1 Dm.2).strict_before (Ico_subset_Icc_self I) K)

theorem boundary_contact_depth_curvature {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    Tendsto (fun d=>(capDepth M r-actualContactDepth M r R d)/(d-tipRadiusThreshold M r R)^2)
      (𝓝[≠] (tipRadiusThreshold M r R)) (𝓝 ((1-M*(capDepth M r)^3)/(2*capDepth M r))) := by
  classical
  let D := tipRadiusThreshold M r R
  let Z := actualContactDepth M r R
  have F := actualDepth_near_threshold hM hr rR
  have L := (critical_spacing_quadratic hM hr rR (d:=contactGap M r R) (Eventually.of_forall (fun _=>Or.inl rfl))).comp F
  have H := (critical_spacing_quadratic hM hr rR (d:=contactSum M r R) (Eventually.of_forall (fun _=>Or.inr rfl))).comp F
  apply (L.if' (p:=fun d=>contactGap M r R (Z d)=d) H).congr'
  have B := tipRadiusThreshold_bounds hM hr rR
  have domain : ∀ᶠ d in 𝓝[≠] D,d∈Ioo (R-r) (R+r) :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds B.1 (B.2.trans (lt_add_of_pos_right R hr)))
  filter_upwards [domain] with d I
  obtain ⟨_p,_,g,_⟩ := actualContactDepth_spec hM hr rR I.1 I.2
  change (if contactGap M r R (Z d)=d then (capDepth M r-Z d)/(contactGap M r R (Z d)-D)^2 else (capDepth M r-Z d)/(contactSum M r R (Z d)-D)^2)=(capDepth M r-Z d)/(d-D)^2
  by_cases c : contactGap M r R (Z d)=d
  · rw [ite_eq_left c,c]
  · rw [ite_eq_right c,g.resolve_left c]

#print axioms boundary_contact_depth_curvature
end AdS4CFT3.DiskThermal.BlackBrane
