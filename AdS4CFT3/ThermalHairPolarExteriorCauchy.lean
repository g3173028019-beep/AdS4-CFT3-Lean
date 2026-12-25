import AdS4CFT3.ThermalHairPolarExteriorSeries

/-!
# The radial Cauchy propagator on the entire connected exterior

Convergence is local on all compact slabs; the same ordered-integral series
uses one reference point c and agrees on overlaps by definition. The
result includes exact initial values and uniqueness both toward the
horizon and toward the boundary, without asserting a limit at either.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton.Series
open Set Filter
open scoped Topology Interval NNReal

def evolution (A : ℝ→Op) (c : ℝ) (v : Vec) (x : ℝ) := ∑' n,term A c v n x

lemma series_bound {A : ℝ→Op} {l h c M : ℝ} (hc : c∈Icc l h) (m : 0≤M)
    (B : ∀ x∈Icc l h,‖A x‖≤M) (v : Vec) {x : ℝ} (hx : x∈Icc l h) (n : ℕ) :
    ‖term A c v n x‖≤‖v‖*((M*(h-l))^n/(n.factorial:ℝ)) := by
  have b:=term_bound hc m B v n x hx
  have scale:|x-c|≤h-l:=abs_le.mpr ⟨by linarith [hc.1,hc.2,hx.1,hx.2],by linarith [hc.1,hc.2,hx.1,hx.2]⟩
  calc
    _ ≤ ‖v‖*M^n/(n.factorial:ℝ)*|x-c|^n := b
    _ ≤ ‖v‖*M^n/(n.factorial:ℝ)*(h-l)^n :=by gcongr
    _ = _ := by rw [mul_pow];ring

lemma summable_term {A : ℝ→Op} {l h c M : ℝ} (hc : c∈Icc l h) (m : 0≤M)
    (B : ∀ x∈Icc l h,‖A x‖≤M) (v : Vec) {x : ℝ} (hx : x∈Icc l h) :
    Summable (fun n=>term A c v n x) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (M*(h-l))).mul_left ‖v‖)
    (series_bound hc m B v hx)

def derivCap (M L b : ℝ) : ℕ→ℝ
  | 0=>0
  | n+1=>M*b*((M*L)^n/(n.factorial:ℝ))

lemma cap_sums (M L b : ℝ) : Summable (derivCap M L b) := by
  apply (summable_nat_add_iff 1).mp
  exact (Real.summable_pow_div_factorial (M*L)).mul_left (M*b)

lemma slab_slope_bound {A : ℝ→Op} {l h c M : ℝ} (hc : c∈Icc l h) (m : 0≤M)
    (B : ∀ x∈Icc l h,‖A x‖≤M) (v : Vec) {x : ℝ} (hx : x∈Icc l h) (n : ℕ) :
    ‖slope A c v n x‖≤derivCap M (h-l) ‖v‖ n := by
  cases n with
  | zero=>simp [slope,derivCap]
  | succ n=>
    exact (A x).le_opNorm _ |>.trans ((mul_le_mul (B x hx) (series_bound hc m B v hx n) (norm_nonneg _) m).trans_eq
      (by dsimp [derivCap];ring))

lemma common_slab {R c x : ℝ} (hc : R<c) (hx : R<x) :
    ∃ l h : ℝ,R<l ∧ c∈Ioo l h ∧ x∈Ioo l h := by
  obtain ⟨l,el,le⟩:=exists_between (lt_min hc hx)
  exact ⟨l,max c x+1,el,⟨le.trans_le (min_le_left _ _),(le_max_left c x).trans_lt (lt_add_one _)⟩,
    ⟨le.trans_le (min_le_right _ _),(le_max_right c x).trans_lt (lt_add_one _)⟩⟩

theorem evolution_initial (A : ℝ→Op) (c : ℝ) (v : Vec) : evolution A c v c=v := by
  unfold evolution
  simp_rw [initial_terms]
  simp

theorem evolution_jet {A : ℝ→Op} {R c : ℝ} (ac : ContinuousOn A (Ioi R)) (hc : R<c)
    (v : Vec) {x : ℝ} (hx : R<x) :
    HasDerivAt (evolution A c v) ((A x) (evolution A c v x)) x := by
  obtain ⟨l,h,lr,ci,xi⟩:=common_slab hc hx
  obtain ⟨M,m,B⟩:=compact_norm_bound ac lr (ci.1.trans ci.2).le
  have cs:=Ioo_subset_Icc_self ci
  have xs:=Ioo_subset_Icc_self xi
  have j:=hasDerivAt_tsum_of_isPreconnected (cap_sums M (h-l) ‖v‖) isOpen_Ioo isPreconnected_Ioo
    (fun n t et=>term_jet ac hc v n (lr.trans et.1))
    (fun n t et=>slab_slope_bound cs m B v (Ioo_subset_Icc_self et) n)
    ci (summable_term cs m B v cs) xi
  apply j.congr_deriv
  have d : Summable (fun n=>slope A c v n x):=Summable.of_norm_bounded (cap_sums M (h-l) ‖v‖)
    (slab_slope_bound cs m B v xs)
  rw [d.tsum_eq_zero_add]
  simp only [slope,zero_add]
  exact ((A x).map_tsum (summable_term cs m B v xs)).symm

theorem evolution_unique {A : ℝ→Op} {R c : ℝ} (ac : ContinuousOn A (Ioi R)) (hc : R<c)
    {f g : ℝ→Vec} (F : ∀ r,R<r → HasDerivAt f ((A r) (f r)) r)
    (G : ∀ r,R<r → HasDerivAt g ((A r) (g r)) r) (initial : f c=g c) {x : ℝ} (hx : R<x) :
    f x=g x := by
  obtain ⟨l,h,lr,ci,xi⟩:=common_slab hc hx
  obtain ⟨M,m,B⟩:=compact_norm_bound ac lr (ci.1.trans ci.2).le
  let K:ℝ≥0:=⟨M,m⟩
  have L (t : ℝ) (e : t∈Ioo l h) : LipschitzOnWith K (A t) Set.univ :=
    ((A t).lipschitzWith.weaken (show ‖A t‖₊≤K from B t (Ioo_subset_Icc_self e))).lipschitzOnWith
  exact ODE_solution_unique_of_mem_Ioo (s:=fun _=>univ) L ci
    (fun t e=>⟨F t (lr.trans e.1),mem_univ _⟩)
    (fun t e=>⟨G t (lr.trans e.1),mem_univ _⟩) initial xi

#print axioms evolution_jet
#print axioms evolution_unique
end AdS4CFT3.Scalar.Thermal.Polar.Hamilton.Series
