import AdS4CFT3.HilbertMultiplier

/-! Unbounded Hilbert operators: a regular spectral parameter means that the
shifted operator has a two-sided, everywhere-defined bounded inverse, not
merely that it is injective. A real diagonal escaping finite sets has compact
resolvent and its entire finite spectrum consists of the diagonal entries. -/
noncomputable section
namespace AdS4CFT3.HilbertResolvent
open HilbertDiagonal HilbertMultiplier
open scoped ENNReal Topology LinearPMap
variable {ι 𝕜 E : Type*} [DecidableEq ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- R is an actual bounded inverse of A-zI, with the range condition. -/
def Resolves (A : E →ₗ.[𝕜] E) (z : 𝕜) (R : E →L[𝕜] E) : Prop :=
  (∀ x : E, ∃ hx : R x ∈ A.domain, A ⟨R x,hx⟩ - z • R x = x) ∧
    ∀ u : A.domain, R (A u - z • u.val) = u.val

def Regular (A : E →ₗ.[𝕜] E) (z : 𝕜) : Prop := ∃ R, Resolves A z R

variable (b : HilbertBasis ι 𝕜 E) (lam : ι → ℝ) (z : 𝕜)

theorem resolves_of_symbol (c : ι → 𝕜) {K : ℝ} (hK : 0≤K) (hc : ∀ i,‖c i‖≤K)
    (hinv : ∀ i, ((lam i:𝕜)-z)*c i=1) :
    Resolves (operator b lam) z (multiplier b c hK hc) := by
  let R := multiplier b c hK hc
  have hcoef (x : E) (i : ι) : (lam i:𝕜)*b.repr (R x) i=b.repr (x+z • R x) i := by
    simp only [map_add,map_smul,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    rw [show b.repr (R x) i=c i*b.repr x i from repr_multiplier b c hK hc x i]
    linear_combination b.repr x i * hinv i
  constructor
  · intro x
    have hx : R x ∈ (operator b lam).domain := by
      rw [mem_operator_domain]
      convert (b.repr (x+z • R x)).memℓp using 1
      funext i;exact hcoef x i
    refine ⟨hx,?_⟩
    have eqn : operator b lam ⟨R x,hx⟩ = x+z • R x := by
      apply b.repr.injective;ext i
      rw [repr_operator];exact hcoef x i
    change operator b lam ⟨R x,hx⟩ - z • R x=x
    rw [eqn,add_sub_cancel_right]
  · intro u;apply b.repr.injective;ext i
    rw [repr_multiplier,map_sub,map_smul]
    change c i*(b.repr (operator b lam u) i-z*b.repr u.val i)=_
    rw [repr_operator]
    linear_combination b.repr u.val i * hinv i

/-- Every bounded set in the energy line meets only finitely many labelled
basis states below its upper endpoint; multiplicities are counted. -/
def Escapes (lam : ι → ℝ) : Prop :=
  ∀ a : ℝ, ∃ s : Finset ι, ∀ i, i∉s → a≤lam i

def symbol (i : ι) : 𝕜 := ((lam i:𝕜)-z)⁻¹

theorem reciprocal_vanishes (hg : Escapes lam) (ε : ℝ) (hε : 0<ε) :
    ∃ s : Finset ι, ∀ i, i∉s → ‖symbol lam z i‖≤ε := by
  obtain ⟨s,hs⟩ := hg (‖z‖+1/ε);refine ⟨s,?_⟩;intro i hi
  have hi' := hs i hi
  have hpos : 0≤lam i := by linarith [one_div_pos.mpr hε,norm_nonneg z]
  have hdist : 1/ε≤‖(lam i:𝕜)-z‖ := by
    calc 1/ε ≤ lam i - ‖z‖ := by linarith
         _ = ‖(lam i:𝕜)‖-‖z‖ := by rw [RCLike.norm_ofReal,abs_of_nonneg hpos]
         _ ≤ _ := norm_sub_norm_le _ _
  rw [symbol,norm_inv,←one_div]
  simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hε) hdist

theorem reciprocal_bounded (hg : Escapes lam) :
    ∃ K : ℝ, 0≤K ∧ ∀ i, ‖symbol lam z i‖≤K := by
  obtain ⟨s,hs⟩ := reciprocal_vanishes lam z hg 1 zero_lt_one
  let M := ∑ i ∈ s, ‖symbol lam z i‖
  have hM : 0≤M := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  refine ⟨1+M,by linarith,?_⟩;intro i
  by_cases hi : i∈s
  · have hm : ‖symbol lam z i‖≤M := Finset.single_le_sum (fun j _ => norm_nonneg _) hi
    linarith
  · linarith [hs i hi]

theorem compact_resolvent (hg : Escapes lam) (hp : ∀ i, (lam i:𝕜)≠z) :
    ∃ R : E →L[𝕜] E, Resolves (operator b lam) z R ∧ IsCompactOperator R := by
  obtain ⟨K,hK,hc⟩ := reciprocal_bounded lam z hg
  refine ⟨multiplier b (symbol lam z) hK hc,resolves_of_symbol b lam z _ hK hc ?_,?_⟩
  · intro i;exact mul_inv_cancel₀ (sub_ne_zero.mpr (hp i))
  · exact compact_of_vanishes b (symbol lam z) hK hc (reciprocal_vanishes lam z hg)

/-- The *full* spectrum, defined by failure of bounded two-sided
invertibility of A-zI; in particular there is no residual or continuous
spectrum at any other finite parameter. -/
theorem regular_iff (hg : Escapes lam) :
    Regular (operator b lam) z ↔ ∀ i, (lam i:𝕜)≠z := by
  constructor
  · rintro ⟨R,_,hl⟩ i hi
    have h := hl ⟨b i,vector_mem b lam i⟩
    change R (operator b lam ⟨b i,vector_mem b lam i⟩ - z • b i)=b i at h
    rw [vector_eigen,hi,sub_self,map_zero] at h
    exact b.orthonormal.ne_zero i h.symm
  · intro hp;obtain ⟨R,h,_⟩ := compact_resolvent b lam z hg hp;exact ⟨R,h⟩

end AdS4CFT3.HilbertResolvent
#print axioms AdS4CFT3.HilbertResolvent.regular_iff
