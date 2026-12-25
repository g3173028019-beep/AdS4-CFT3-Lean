import AdS4CFT3.ThermalHairPolarDynamicHarmonicGrowthCounting

/-!
# Compact resolvent implies finite compact-horizon harmonic sublevels

For the real Hilbert space of scalar harmonics, the
compact resolvent (1+Δ)⁻¹ maps unit-normalized eigenvectors
to (1+λ)⁻¹ times themselves. On each finite positive λ
sublevel these images are uniformly separated. A totally
bounded image of the unit ball cannot contain infinitely
many of them. This derives the exact multiplicity-counted
finite-sublevel property from the standard physical
compact resolvent input, instead of assuming it separately.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set
open scoped RealInnerProductSpace

theorem finite_index_of_uniform_separation {ι E:Type*} [MetricSpace E]
    {I:Set ι} (v:ι→E) (T:TotallyBounded (v '' I))
    {δ:ℝ} (dp:0<δ) (sep:∀i∈I,∀j∈I,i≠j→δ≤dist (v i) (v j)):
    I.Finite:=by
  classical
  obtain ⟨C,fin,cover⟩:=Metric.totallyBounded_iff.mp T (δ/3) (by positivity)
  have each(i:I):∃c:C,dist (v i) c<δ/3:=by
    have h:=cover (show v i∈v '' I from ⟨i,i.2,rfl⟩)
    simp only [mem_iUnion] at h
    obtain ⟨c,hc,mem⟩:=h
    exact ⟨⟨c,hc⟩,mem⟩
  let f:I→C:=fun i=>Classical.choose (each i)
  have hf:Function.Injective f:=by
    intro i j eq
    by_contra ne
    have ineq:=sep i i.2 j j.2 (fun e=>ne (Subtype.ext e))
    have h₁:=Classical.choose_spec (each i)
    have h₂:=Classical.choose_spec (each j)
    change dist (v i) (f i)<δ/3 at h₁
    change dist (v j) (f j)<δ/3 at h₂
    rw [←eq,dist_comm (v j)] at h₂
    have tri:=dist_triangle (v i) (f i:E) (v j)
    linarith
  letI:Finite C:=fin
  letI:Finite I:=Finite.of_injective f hf
  exact Set.toFinite I

theorem resolvent_images_separated {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v:ι→E} (O:Orthonormal ℝ v) {a:ι→ℝ} {i j:ι} (ne:i≠j) {δ:ℝ}
    (dp:0<δ) (hi:δ≤a i) (hj:δ≤a j):
    δ≤dist (a i•v i) (a j•v j):=by
  have h : inner ℝ (a i • v i) (a j • v j) = 0 := by
    rw [real_inner_smul_left,real_inner_smul_right,O.inner_eq_zero ne,mul_zero,mul_zero]
  rw [dist_eq_norm]
  have sq:=norm_sub_sq_eq_norm_sq_add_norm_sq_real h
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (dp.trans_le hi),abs_of_pos (dp.trans_le hj),
    O.norm_eq_one,mul_one] at sq
  by_contra! w
  have A:δ^2≤(a i)^2:=(sq_le_sq₀ dp.le (dp.trans_le hi).le).mpr hi
  have B:‖a i•v i-a j•v j‖^2<δ^2:=(sq_lt_sq₀ (norm_nonneg _) dp.le).mpr w
  nlinarith [sq_nonneg (a j)]

theorem compact_resolvent_harmonic_sublevel {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam:ι→ℝ) (v:ι→E) (lp:∀i,0<lam i) (O:Orthonormal ℝ v)
    (compactImage:TotallyBounded (range (fun i=>(1+lam i)⁻¹•v i)))
    (L:ℝ):{i|lam i≤L}.Finite:=by
  by_cases Lp:0<L
  · let δ:ℝ:=(1+L)⁻¹
    have dp:0<δ:=by dsimp [δ];positivity
    apply finite_index_of_uniform_separation (v:=fun i=>(1+lam i)⁻¹•v i) (δ:=δ)
      (compactImage.subset (image_subset_range _ _)) dp
    intro i hi j hj n
    have one(k:ι)(hk:lam k≤L):δ≤(1+lam k)⁻¹:=by
      dsimp [δ]
      exact (inv_le_inv₀ (by linarith : 0<1+L) (by linarith [lp k] : 0<1+lam k)).2 (by linarith)
    exact resolvent_images_separated O (a:=fun i=>(1+lam i)⁻¹) n dp (one i hi) (one j hj)
  · have eq:{i|lam i≤L}=∅:=by ext i;simp only [mem_setOf_eq,mem_empty_iff_false,iff_false];exact not_le.mpr ((le_of_not_gt Lp).trans_lt (lp i))
    rw [eq];exact finite_empty

def CompactHarmonicSpectrum.ofCompactResolvent {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam:ι→ℝ) (v:ι→E) (lp:∀i,0<lam i) (O:Orthonormal ℝ v)
    (compactImage:TotallyBounded (range (fun i=>(1+lam i)⁻¹•v i))):CompactHarmonicSpectrum ι where
  eigenvalue:=lam
  positive:=lp
  finiteSublevel:=compact_resolvent_harmonic_sublevel lam v lp O compactImage

#print axioms compact_resolvent_harmonic_sublevel
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
