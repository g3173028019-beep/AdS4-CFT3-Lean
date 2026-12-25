import AdS4CFT3.DiskQESCovariantRadialSmallAmbientWeakSlice

/-! # Topological boundary of the true radial cap solid

A continuous finite-height radial cap with positive interior
radius, vanishing axial radius, and nonzero base radius bounds
a literal solid in the ordinary spatial coordinate half space.
Its topological frontier is exactly the cap side and base
disk, with no additional top face. The result is proved by
characterizing the actual interior and checking endpoint and
radial-line perturbations, not by a boundary assumption.
It is the geometric homology-region witness for an embedded
disk after identifying its physical radial profile.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

abbrev SolidPoint := ℝ×ℝ×ℝ
def solidDepth (p : SolidPoint):ℝ:=p.2.2
def solidRadiusSq (p : SolidPoint):ℝ:=p.1^2+p.2.1^2

theorem solidDepth_continuous : Continuous solidDepth:=continuous_snd.comp continuous_snd
theorem solidRadiusSq_continuous : Continuous solidRadiusSq:=by unfold solidRadiusSq;fun_prop
theorem solidRadiusSq_nonneg (p : SolidPoint):0≤solidRadiusSq p:=by unfold solidRadiusSq;positivity

def radialSolid (Z : ℝ) (R : ℝ→ℝ):Set SolidPoint:=
  {p|solidDepth p∈Icc (0:ℝ) Z ∧ solidRadiusSq p≤(R (solidDepth p))^2}

def radialSolidOpen (Z : ℝ) (R : ℝ→ℝ):Set SolidPoint:=
  {p|solidDepth p∈Ioo (0:ℝ) Z ∧ solidRadiusSq p<(R (solidDepth p))^2}

def radialSolidBase (R : ℝ→ℝ):Set SolidPoint:=
  {p|solidDepth p=0 ∧ solidRadiusSq p≤(R 0)^2}

def radialSolidSide (Z : ℝ) (R : ℝ→ℝ):Set SolidPoint:=
  {p|solidDepth p∈Icc (0:ℝ) Z ∧ solidRadiusSq p=(R (solidDepth p))^2}

theorem radial_solid_closed {Z : ℝ} {R : ℝ→ℝ} (C : Continuous R):
    IsClosed (radialSolid Z R) :=
  (isClosed_Icc.preimage solidDepth_continuous).inter (isClosed_le solidRadiusSq_continuous ((C.comp solidDepth_continuous).pow 2))

theorem radial_solid_open_domain {Z : ℝ} {R : ℝ→ℝ} (C : Continuous R):
    IsOpen (radialSolidOpen Z R):=
  (isOpen_Ioo.preimage solidDepth_continuous).inter
    (isOpen_lt solidRadiusSq_continuous ((C.comp solidDepth_continuous).pow 2))

theorem radial_solid_open_subset_interior {Z : ℝ} {R : ℝ→ℝ} (C : Continuous R):
    radialSolidOpen Z R⊆interior (radialSolid Z R) :=
  interior_maximal (fun _ h=>⟨Ioo_subset_Icc_self h.1,h.2.le⟩) (radial_solid_open_domain C)

theorem interior_continuous_curve_eventually_member {K : Set SolidPoint} {p : SolidPoint} (P : p∈interior K)
    {f : ℝ→SolidPoint} (C : Continuous f) (E : f 0=p):
    ∀ᶠs in 𝓝 (0:ℝ),f s∈K := by
  have T:f 0∈interior K:=by rwa [E]
  have J:=C.continuousAt (x:=(0:ℝ))
  exact (J.eventually (isOpen_interior.mem_nhds T)).mono fun _ X=>interior_subset X

theorem radial_solid_interior_depth {Z : ℝ} {R : ℝ→ℝ} {p : SolidPoint}
    (P : p∈interior (radialSolid Z R)):
    solidDepth p∈Ioo (0:ℝ) Z := by
  have U:p∈radialSolid Z R:=interior_subset P
  have T:solidDepth p∈Icc (0:ℝ) Z:=U.1
  let f:=fun s:ℝ=>(p.1,p.2.1,p.2.2+s)
  have C:Continuous f:=by unfold f;fun_prop
  have E:f 0=p:=by simp [f]
  have J:=interior_continuous_curve_eventually_member P C E
  constructor
  · by_contra! N
    have P0:solidDepth p=0:=le_antisymm N T.1
    have K:∀ᶠs in 𝓝[<] (0:ℝ),f s∈radialSolid Z R:=J.filter_mono nhdsWithin_le_nhds
    obtain ⟨s,S,W⟩:=(K.and (self_mem_nhdsWithin (s:=Iio (0:ℝ)))).exists
    have F:solidDepth (f s)∈Icc (0:ℝ) Z:=S.1
    change 0≤p.2.2+s ∧ p.2.2+s≤Z at F
    change p.2.2=0 at P0
    exact (not_lt_of_ge F.1) (by linarith only [W,P0])
  · by_contra! N
    have P0:solidDepth p=Z:=le_antisymm T.2 N
    have K:∀ᶠs in 𝓝[>] (0:ℝ),f s∈radialSolid Z R:=J.filter_mono nhdsWithin_le_nhds
    obtain ⟨s,S,W⟩:=(K.and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
    have F:solidDepth (f s)∈Icc (0:ℝ) Z:=S.1
    change 0≤p.2.2+s ∧ p.2.2+s≤Z at F
    change p.2.2=Z at P0
    exact (not_lt_of_ge F.2) (by linarith only [W,P0])

theorem radial_solid_interior_radius {Z : ℝ} {R : ℝ→ℝ} (Q : ∀z∈Ioo (0:ℝ) Z,0<R z)
    {p : SolidPoint} (P : p∈interior (radialSolid Z R)):
    solidRadiusSq p<(R (solidDepth p))^2 := by
  have U:p∈radialSolid Z R:=interior_subset P
  have T:=radial_solid_interior_depth P
  by_contra! N
  have E:solidRadiusSq p=(R (solidDepth p))^2:=le_antisymm U.2 N
  have B:0<solidRadiusSq p:=by rw [E];exact sq_pos_of_pos (Q _ T)
  let f:=fun s:ℝ=>((1+s)*p.1,(1+s)*p.2.1,p.2.2)
  have C:Continuous f:=by unfold f;fun_prop
  have F:f 0=p:=by simp [f]
  have J:=interior_continuous_curve_eventually_member P C F
  obtain ⟨s,S,W⟩:=((J.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)).and
    (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  have J0:solidRadiusSq (f s)=(1+s)^2*solidRadiusSq p:=by unfold f solidRadiusSq;ring
  have J1:solidDepth (f s)=solidDepth p:=rfl
  have L:solidRadiusSq p<solidRadiusSq (f s):=by
    rw [J0]
    have X:1<(1+s)^2:=by nlinarith only [W,sq_nonneg s]
    nlinarith only [mul_lt_mul_of_pos_right X B]
  have H:solidRadiusSq (f s)≤(R (solidDepth (f s)))^2:=S.2
  rw [J1,←E] at H
  exact (not_lt_of_ge H) L

theorem radial_solid_interior_exact {Z : ℝ} {R : ℝ→ℝ} (C : Continuous R) (Q : ∀z∈Ioo (0:ℝ) Z,0<R z):
    interior (radialSolid Z R)=radialSolidOpen Z R := by
  apply Subset.antisymm ?_ (radial_solid_open_subset_interior C)
  intro p P
  exact ⟨radial_solid_interior_depth P,radial_solid_interior_radius Q P⟩

theorem radial_solid_frontier_exact {Z : ℝ} {R : ℝ→ℝ} (Z0:0<Z) (C : Continuous R)
    (Q : ∀z∈Ioo (0:ℝ) Z,0<R z) (Tip : R Z=0):
    frontier (radialSolid Z R)=radialSolidBase R∪radialSolidSide Z R := by
  rw [(radial_solid_closed (Z:=Z) C).frontier_eq,radial_solid_interior_exact C Q]
  ext p
  constructor
  · rintro ⟨S,N⟩
    by_cases H:solidDepth p=0
    · exact Or.inl ⟨H,by simpa only [H] using S.2⟩
    · by_cases X:solidDepth p=Z
      · have E:=S.2
        rw [X,Tip,zero_pow (by decide : (2:ℕ)≠0)] at E
        exact Or.inr ⟨S.1,by rw [X,Tip,zero_pow (by decide : (2:ℕ)≠0)];exact le_antisymm E (solidRadiusSq_nonneg _)⟩
      · have T:solidDepth p∈Ioo (0:ℝ) Z:=⟨lt_of_le_of_ne S.1.1 (Ne.symm H),lt_of_le_of_ne S.1.2 X⟩
        exact Or.inr ⟨S.1,le_antisymm S.2 (le_of_not_gt fun H=>N ⟨T,H⟩)⟩
  · rintro (H|H)
    · exact ⟨⟨by rw [H.1];exact ⟨le_rfl,Z0.le⟩,by rw [H.1];exact H.2⟩,
        fun N=>((ne_of_gt N.1.1) H.1).elim⟩
    · exact ⟨⟨H.1,H.2.le⟩,fun N=>((ne_of_lt N.2) H.2).elim⟩

#print axioms radial_solid_frontier_exact
end AdS4CFT3.DiskQES.Covariant
