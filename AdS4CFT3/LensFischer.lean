import AdS4CFT3.LensReynolds

/-! Every averaged polynomial restricts to a finite linear combination of the
already counted geometric modes. Fischer splitting subtracts r² times a lower
biform with precisely the same trace. The averaged upper harmonic is an actual
member of the residually invariant space, even when its coefficient vanishes. -/
noncomputable section
namespace AdS4CFT3.LensFischer
open ABJM Gravity MvPolynomial SpherePolynomialDensity LensReynolds
open scoped BigOperators
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
local instance (k : ℕ) [NeZero k] : Fintype (HopfGroup k) := hopfFinite k

theorem fischer_split {a b : ℕ} {p : MixedPolynomial} (hp : p ∈ biSpace (a+1) (b+1)) :
    ∃ q ∈ biSpace a b, mixedTrace (p-mixedRadius*q)=0 := by
  let F := (mixedLower a b).comp (mixedRaise a b)
  have hi : Function.Injective F := by
    intro x y h; apply sub_eq_zero.mp;apply Subtype.ext
    apply biform_fischer_injective a b 0 (x-y).val (x-y).property
    rw [zero_nsmul,add_zero]
    have hz : F (x-y)=0 := by rw [map_sub,h,sub_self]
    exact congrArg Subtype.val hz
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hi
  obtain ⟨q,hq⟩ := hs ((mixedLower a b) ⟨p,hp⟩)
  exact ⟨q.val,q.property,by rw [map_sub,←show mixedTrace (mixedRadius*q.val)=mixedTrace p from congrArg Subtype.val hq,sub_self]⟩

theorem sphere_radius_one : spherePoly mixedRadius = 1 := by
  apply ContinuousMap.ext;intro s
  change spherePoly mixedRadius s = (1:ℂ)
  rw [spherePoly_apply]
  simp only [mixedEval,mixedRadius,map_sum,map_mul,eval_X,Sum.elim_inl,Sum.elim_inr]
  have h := EuclideanSpace.norm_sq_eq s.val
  rw [mem_sphere_zero_iff_norm.mp s.property,one_pow] at h
  have he (z : ℂ) : z*star z = ((‖z‖^2:ℝ):ℂ) := by rw [Complex.sq_norm]; exact Complex.mul_conj z
  simp only [he,←Complex.ofReal_sum,h.symm,Complex.ofReal_one]

def mode (k d : ℕ) (p : totalModes k d) : C(Lens k,ℂ) where
  toFun := totalLensRestriction k d p
  continuous_toFun := continuous_quot_lift _ (by
    simpa only [←spherePoly_apply] using (spherePoly p.val).continuous)

def tower (k : ℕ) : Submodule ℂ C(Lens k,ℂ) :=
  Submodule.span ℂ {f | ∃ (d : ℕ) (p : totalModes k d), f = mode k d p}

def character (k a b : ℕ) (g : HopfGroup k) : ℂ := ((g.val:Circle):ℂ)^((a:ℤ)-b)

theorem character_residue (k a b : ℕ) [NeZero k] (h : HopfGroup k) :
    (𝔼 g : HopfGroup k, character k a b g)*character k a b h = 𝔼 g : HopfGroup k, character k a b g := by
  rw [Finset.expect_mul]
  apply Fintype.expect_equiv (Equiv.mulRight h)
  intro g; change _ = (((g.val:ℂ)*(h.val:ℂ))^((a:ℤ)-b));rw [mul_zpow];rfl

theorem harmonic_in_tower (k a b : ℕ) [NeZero k] {p : MixedPolynomial} (hb : p ∈ biSpace a b)
    (ht : mixedTrace p=0) : avgPoly k p ∈ tower k := by
  let c : ℂ := 𝔼 g : HopfGroup k, character k a b g
  have hq : c • p ∈ totalModes k (a+b) := by
    apply (mem_totalModes _).2
    refine ⟨biform_homogeneous ((biSpace a b).smul_mem c hb),by rw [map_smul,ht,smul_zero],?_⟩
    intro g;rw [map_smul,mixedPhase_biform _ hb,smul_smul,show c*((g.val:ℂ)^((a:ℤ)-b))=c from character_residue k a b g]
  apply Submodule.subset_span
  refine ⟨a+b,⟨c • p,hq⟩,?_⟩
  ext z;induction z using Quotient.inductionOn with
  | _ s =>
    change (𝔼 g : HopfGroup k, spherePoly p (g • s)) = mixedEval (fun i => s.val i) (c • p)
    have he (g : HopfGroup k) : spherePoly p (g • s) = character k a b g * mixedEval (fun i => s.val i) p :=
      (spherePoly_apply _ _).trans (mixed_hopf_transform hb g.val (fun i => s.val i))
    simp only [he,←Finset.expect_mul,c]
    change c * mixedEval (fun i => s.val i) p = MvPolynomial.aeval _ (c • p)
    rw [map_smul]; rfl

theorem every_biform (k a b : ℕ) [NeZero k] {p : MixedPolynomial} (hb : p ∈ biSpace a b) :
    avgPoly k p ∈ tower k := by
  induction a generalizing b p with
  | zero => exact harmonic_in_tower k 0 b hb (mixed_axis_trace_zero hb (Or.inl rfl))
  | succ a ih =>
    cases b with
    | zero => exact harmonic_in_tower k (a+1) 0 hb (mixed_axis_trace_zero hb (Or.inr rfl))
    | succ b =>
      obtain ⟨q,hq,ht⟩ := fischer_split hb
      have hh := harmonic_in_tower k (a+1) (b+1) ((biSpace _ _).sub_mem hb (mixed_raise_mem hq)) ht
      have he : avgPoly k (mixedRadius*q) = avgPoly k q := by
        change average k (spherePoly (mixedRadius*q)) = average k (spherePoly q)
        rw [map_mul,sphere_radius_one,one_mul]
      rw [map_sub,he] at hh
      simpa only [sub_add_cancel] using (tower k).add_mem hh (ih b hq)

theorem every_polynomial (k : ℕ) [NeZero k] (p : MixedPolynomial) : avgPoly k p ∈ tower k := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    let w := Finsupp.weight biWeight e
    apply every_biform k w.1 w.2
    exact isWeightedHomogeneous_monomial biWeight e c rfl
  | add p q hp hq => rw [map_add];exact (tower k).add_mem hp hq

/-- Uniform density of the linear span of exactly the invariant geometric
harmonics, not just of unstructured functions or of arbitrary polynomials. -/
theorem tower_uniformly_dense (k : ℕ) [NeZero k] : Dense (tower k : Set C(Lens k,ℂ)) :=
  (dense_averaged_polys k).mono (by rintro _ ⟨p,rfl⟩;exact every_polynomial k p)

end AdS4CFT3.LensFischer
#print axioms AdS4CFT3.LensFischer.tower_uniformly_dense
