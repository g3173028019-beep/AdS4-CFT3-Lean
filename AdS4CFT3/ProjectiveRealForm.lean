import AdS4CFT3.ProjectiveBochner
import AdS4CFT3.AngularCasimir
/-! Real-locus faithfulness and ambient harmonic lift of all projective
biforms, in arbitrary finite complex dimension. -/
noncomputable section
namespace AdS4CFT3.ProjectiveRealForm
open ProjectiveBiform ProjectiveBochner AngularCasimir
open scoped BigOperators
variable (n:ℕ)
abbrev Vectors:=Fin (n+1)→ℂ
abbrev RealAxes := Bool × Fin (n+1)
abbrev AmbientPolynomial := MvPolynomial (RealAxes n) ℂ

/-- The polynomial `xⱼ+i yⱼ` in the real coordinate symbols. The coefficients
    of these complex-valued functions remain complex. -/
def holVar (j : Fin (n+1)) : (AmbientPolynomial n) :=
  MvPolynomial.X (false,j) + MvPolynomial.C Complex.I * MvPolynomial.X (true,j)

def jacobianFactor (b : Bool) : ℂ := if b then Complex.I else 1

theorem holVar_pderiv (b : Bool) (i j : Fin (n+1)) :
    MvPolynomial.pderiv (b,i) ((holVar n) j) =
      if j = i then MvPolynomial.C (jacobianFactor b) else 0 := by
  classical
  cases b <;> by_cases h : j = i <;>
    simp [holVar, jacobianFactor, MvPolynomial.pderiv_X, Pi.single_apply, h, Ne.symm]

/-- A polynomial chain rule for the actual embedding z=x+i y. -/
def realCoords (x : (Vectors n)) (j : (RealAxes n)) : ℂ :=
  if j.1 then ((x j.2).im : ℂ) else ((x j.2).re : ℂ)

def antiVar (j : Fin (n+1)) : (AmbientPolynomial n) :=
  MvPolynomial.X (false,j) - MvPolynomial.C Complex.I * MvPolynomial.X (true,j)

def mixedLift : (MixedPolynomial n) →ₐ[ℂ] (AmbientPolynomial n) := MvPolynomial.aeval (Sum.elim (holVar n) (antiVar n))

def mixedUnlift : (AmbientPolynomial n) →ₐ[ℂ] (MixedPolynomial n) := MvPolynomial.aeval (fun u =>
  if u.1 then (-Complex.I/2) • (MvPolynomial.X (.inl u.2) - MvPolynomial.X (.inr u.2))
  else (1/2 : ℂ) • (MvPolynomial.X (.inl u.2) + MvPolynomial.X (.inr u.2)))

theorem mixedLift_injective : Function.Injective (mixedLift n) := by
  have hi : Complex.I * (-Complex.I/2) = 1/2 := by
    rw [mul_div_assoc',mul_neg,Complex.I_mul_I, neg_neg]
  have hc : (mixedUnlift n).comp (mixedLift n) = AlgHom.id ℂ (MixedPolynomial n) := by
    apply MvPolynomial.algHom_ext
    intro q
    cases q with
    | inl i =>
      simp only [AlgHom.comp_apply, mixedLift, MvPolynomial.aeval_X, Sum.elim_inl, holVar,
        ← MvPolynomial.smul_eq_C_mul, map_add, map_smul, mixedUnlift, Bool.false_eq_true,
        ite_false, ite_true, smul_smul, hi, AlgHom.id_apply]
      module
    | inr i =>
      simp only [AlgHom.comp_apply, mixedLift, MvPolynomial.aeval_X, Sum.elim_inr, antiVar,
        ← MvPolynomial.smul_eq_C_mul, map_sub, map_smul, mixedUnlift, Bool.false_eq_true,
        ite_false, ite_true, smul_smul, hi, AlgHom.id_apply]
      module
  exact Function.LeftInverse.injective (show Function.LeftInverse (mixedUnlift n) (mixedLift n) from
    fun p => DFunLike.congr_fun hc p)

theorem eval_mixedLift_realCoords (x : (Vectors n)) (p : (MixedPolynomial n)) :
    MvPolynomial.eval ((realCoords n) x) ((mixedLift n) p) = (mixedEval n) x p := by
  change MvPolynomial.aeval ((realCoords n) x) (MvPolynomial.aeval _ p) = MvPolynomial.aeval _ p
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f : (MixedIndex n) → ℂ => MvPolynomial.aeval f p)
  funext q
  cases q with
  | inl i =>
    change MvPolynomial.aeval _ ((holVar n) i) = x i
    simp [holVar, realCoords]
    simpa only [mul_comm Complex.I] using Complex.re_add_im (x i)
  | inr i =>
    change MvPolynomial.aeval _ ((antiVar n) i) = star (x i)
    simp [antiVar, realCoords]
    apply Complex.ext <;> simp

/-- A formal polynomial in z and w is determined by its evaluations at
    w=conj z. This uses infinite-field extensionality on the real locus of C⁸,
    not a false assumption that z and its conjugate vary independently. -/
theorem mixedEval_injective : Function.Injective (fun p : (MixedPolynomial n) => fun x : (Vectors n) => (mixedEval n) x p) := by
  intro p q h
  apply (mixedLift_injective n)
  apply MvPolynomial.funext_set (fun _ : (RealAxes n) => Set.range ((↑) : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro y hy
  have hr (i : (RealAxes n)) : ∃ r : ℝ, (r : ℂ) = y i := hy i (Set.mem_univ _)
  choose f hf using hr
  let x : (Vectors n) := fun i => ⟨f (false,i), f (true,i)⟩
  have he : y = (realCoords n) x := by
    funext i
    rcases i with ⟨b,i⟩
    cases b <;> simp [realCoords,x,hf]
  rw [he, (eval_mixedLift_realCoords n), (eval_mixedLift_realCoords n)]
  exact congrFun h x

theorem mixed_bigrade_scaling {a b : ℕ} {p : (MixedPolynomial n)} (h : p ∈ (biSpace n) a b)
    (c t : ℂ) (x : (MixedIndex n) → ℂ) :
    MvPolynomial.eval (fun i => Sum.elim (fun _ => c) (fun _ => t) i * x i) p =
      (c^a * t^b) * MvPolynomial.eval x p := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hb := h (MvPolynomial.mem_support_iff.mp hu)
  rw [(biWeight_eq n)] at hb
  have hu₁ : (∑ i : Fin (n+1), u (.inl i)) = a := by
    simpa [Finsupp.degree_eq_sum,splitExponent] using congrArg Prod.fst hb
  have hu₂ : (∑ i : Fin (n+1), u (.inr i)) = b := by
    simpa [Finsupp.degree_eq_sum,splitExponent] using congrArg Prod.snd hb
  simp only [mul_pow,Finset.prod_mul_distrib]
  rw [Fintype.prod_sum_type (fun i => (Sum.elim (fun _ => c) (fun _ => t) i)^(u i))]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_pow_eq_pow_sum, hu₁, hu₂]
  ring

/-- The Hopf phase on the actual real locus acts with integer charge a−b. -/
theorem mixed_hopf_transform {a b : ℕ} {p : (MixedPolynomial n)} (h : p ∈ (biSpace n) a b)
    (g : Circle) (x : (Vectors n)) :
    (mixedEval n) (g • x) p = (g : ℂ)^((a : ℤ)-b) * (mixedEval n) x p := by
  have he : (Sum.elim (g • x) (fun i => star ((g • x) i)) : (MixedIndex n) → ℂ) =
      fun i => Sum.elim (fun _ => (g:ℂ)) (fun _ => (g:ℂ)⁻¹) i *
        Sum.elim x (fun j => star (x j)) i := by
    funext i
    cases i with
    | inl j => rfl
    | inr j =>
      change star ((g : ℂ)*x j) = (g : ℂ)⁻¹ * star (x j)
      rw [star_mul, ← show ((g⁻¹ : Circle):ℂ) = star (g:ℂ) from Circle.coe_inv_eq_conj g,
        Circle.coe_inv, mul_comm]
  rw [mixedEval, he, (mixed_bigrade_scaling n) h, zpow_sub₀ (Circle.coe_ne_zero g), zpow_natCast,zpow_natCast,div_eq_mul_inv,inv_pow];rfl


theorem antiVar_pderiv (b : Bool) (i j : Fin (n+1)) :
    MvPolynomial.pderiv (b,i) ((antiVar n) j) =
      if j = i then MvPolynomial.C (if b then -Complex.I else 1) else 0 := by
  classical
  cases b <;> by_cases h : j = i <;> simp [antiVar, MvPolynomial.pderiv_X, h, Ne.symm]

theorem mixedLift_deriv_real (i : Fin (n+1)) (p : (MixedPolynomial n)) :
    MvPolynomial.pderiv (false,i) ((mixedLift n) p) =
      (mixedLift n) (MvPolynomial.pderiv (Sum.inl (β := Fin (n+1)) i) p) + (mixedLift n) (MvPolynomial.pderiv (Sum.inr (α := Fin (n+1)) i) p) := by
  rw [mixedLift, ABJM.pderiv_aeval_rule, Fintype.sum_sum_type]
  simp [(holVar_pderiv n),(antiVar_pderiv n),jacobianFactor,ite_mul,mixedLift]

theorem mixedLift_deriv_imag (i : Fin (n+1)) (p : (MixedPolynomial n)) :
    MvPolynomial.pderiv (true,i) ((mixedLift n) p) =
      MvPolynomial.C Complex.I * ((mixedLift n) (MvPolynomial.pderiv (Sum.inl (β := Fin (n+1)) i) p) -
        (mixedLift n) (MvPolynomial.pderiv (Sum.inr (α := Fin (n+1)) i) p)) := by
  rw [mixedLift, ABJM.pderiv_aeval_rule, Fintype.sum_sum_type]
  simp [(holVar_pderiv n),(antiVar_pderiv n),jacobianFactor,ite_mul,mixedLift]
  ring

/-- Wirtinger trace = 1/4 of the genuine ambient real-coordinate Laplacian.
    Neither harmonicity nor the normalization factor is a hypothesis. -/
theorem mixed_laplacian_intertwines (p : (MixedPolynomial n)) :
    flatLaplacian ((mixedLift n) p) = 4 * (mixedLift n) ((mixedTrace n) p) := by
  have h (i : Fin (n+1)) :
      MvPolynomial.pderiv (true,i) (MvPolynomial.pderiv (true,i) ((mixedLift n) p)) +
      MvPolynomial.pderiv (false,i) (MvPolynomial.pderiv (false,i) ((mixedLift n) p)) =
      4 * (mixedLift n) (MvPolynomial.pderiv (Sum.inl (β := Fin (n+1)) i) (MvPolynomial.pderiv (Sum.inr (α := Fin (n+1)) i) p)) := by
    simp only [(mixedLift_deriv_real n), (mixedLift_deriv_imag n), MvPolynomial.pderiv_C_mul, map_add, map_sub]
    have hI : (MvPolynomial.C Complex.I : (AmbientPolynomial n)) * MvPolynomial.C Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I]; simp
    rw [MvPolynomial.pderiv_comm (Sum.inr (α := Fin (n+1)) i) (Sum.inl (β := Fin (n+1)) i)]
    linear_combination (-(mixedLift n) (MvPolynomial.pderiv (Sum.inl (β := Fin (n+1)) i) (MvPolynomial.pderiv (Sum.inl (β := Fin (n+1)) i) p))
      + 2*(mixedLift n) (MvPolynomial.pderiv (Sum.inl (β := Fin (n+1)) i) (MvPolynomial.pderiv (Sum.inr (α := Fin (n+1)) i) p))
      - (mixedLift n) (MvPolynomial.pderiv (Sum.inr (α := Fin (n+1)) i) (MvPolynomial.pderiv (Sum.inr (α := Fin (n+1)) i) p))) * (-hI)
  rw [flatLaplacian, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib,
    (mixedTrace_apply n), map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i

theorem mixedLift_homogeneous {a b : ℕ} {p : (MixedPolynomial n)} (h : p ∈ (biSpace n) a b) :
    ((mixedLift n) p).IsHomogeneous (a+b) := by
  have hv (t : (MixedIndex n)) : ((Sum.elim (holVar n) (antiVar n)) t).IsHomogeneous 1 := by
    cases t with
    | inl i =>
      exact (MvPolynomial.isHomogeneous_X ℂ (false,i)).add ((MvPolynomial.isHomogeneous_X ℂ (true,i)).C_mul _)
    | inr i =>
      exact (MvPolynomial.isHomogeneous_X ℂ (false,i)).sub ((MvPolynomial.isHomogeneous_X ℂ (true,i)).C_mul _)
  simpa [mixedLift] using ((biform_homogeneous n) h).aeval _ hv
theorem mixedEval_smul {a b : ℕ} {p : (MixedPolynomial n)} (h : p ∈ (biSpace n) a b) (r : ℂ) (x : (Vectors n)) :
    (mixedEval n) (r • x) p = (r^a * (star r)^b) * (mixedEval n) x p := by
  have he : (Sum.elim (r • x) (fun j => star ((r • x) j)) : (MixedIndex n) → ℂ) =
      fun i => Sum.elim (fun _ => r) (fun _ => star r) i * Sum.elim x (fun j => star (x j)) i := by
    funext i
    cases i with
    | inl j => rfl
    | inr j => change star (r*x j) = star r * star (x j); rw [star_mul,mul_comm]
  rw [mixedEval, he, (mixed_bigrade_scaling n) h]; rfl

theorem angular {a b:ℕ} (p:harmonicBiforms n a b):
    sphereCasimir (mixedLift n p.val.val)=(((a:ℂ)+b)*((a:ℂ)+b+2*n)) • mixedLift n p.val.val:=by
  have h:flatLaplacian (mixedLift n p.val.val)=0:=by rw [mixed_laplacian_intertwines n,show mixedTrace n p.val.val=0 from p.property,map_zero,mul_zero]
  rw [sphereCasimir_harmonic_homogeneous _ _ h (mixedLift_homogeneous n p.val.property),MvPolynomial.smul_eq_C_mul];congr 1
  simp [RealAxes,Fintype.card_prod,Fintype.card_bool];push_cast;norm_num [map_ofNat] <;> ring <;> simp
end AdS4CFT3.ProjectiveRealForm
#print axioms AdS4CFT3.ProjectiveRealForm.mixedEval_injective
#print axioms AdS4CFT3.ProjectiveRealForm.angular
