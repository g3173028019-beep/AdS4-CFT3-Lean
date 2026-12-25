import AdS4CFT3.TwistedBetheClosedWallStability
import Mathlib.Analysis.Complex.Polynomial.Basic
/-!
# Monotone amplification by passive self-scattering

For an arbitrary sparse damped off-diagonal or already loaded Bethe
kernel, increasing any finite collection of diagonal dampings cannot
decrease the modulus of the full complex Jacobian determinant. This
is a finite-rank quantitative stability inequality, not merely absence
of zeros. The proof places every zero of the scalar feedback pencil
in the open left half-plane, then compares its distance to each point
on the positive real ray.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
open Matrix Finset Complex Polynomial
open scoped Matrix Polynomial

theorem distance_from_left {a b : ℝ} (a0 : 0≤a) (ab : a≤b) (z : ℂ) (left : z.re≤0) :
    ‖(a:ℂ)-z‖≤‖(b:ℂ)-z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_sub]
  have m : 0≤(b-a)*(b+a-2*z.re) := mul_nonneg (sub_nonneg.mpr ab) (by linarith)
  nlinarith only [m]

theorem root_product_growth (roots : Multiset ℂ) {a b : ℝ} (a0 : 0≤a) (ab : a≤b)
    (left : ∀ z∈roots,z.re≤0) :
    ‖(roots.map (fun z=>(a:ℂ)-z)).prod‖≤‖(roots.map (fun z=>(b:ℂ)-z)).prod‖ := by
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact mul_le_mul (distance_from_left a0 ab z (left z (Multiset.mem_cons_self ..)))
      (ih (fun y hy=>left y (Multiset.mem_cons_of_mem hy))) (norm_nonneg _) (norm_nonneg _)

theorem stable_polynomial_growth (P : ℂ[X]) (stable : ∀ z : ℂ,0≤z.re → P.eval z≠0)
    {a b : ℝ} (a0 : 0≤a) (ab : a≤b) : ‖P.eval (a:ℂ)‖≤‖P.eval (b:ℂ)‖ := by
  have H := IsAlgClosed.splits P
  rw [H.eval_eq_prod_roots (a:ℂ),H.eval_eq_prod_roots (b:ℂ),norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left (root_product_growth _ a0 ab _) (norm_nonneg _)
  intro z hz
  exact le_of_lt (lt_of_not_ge (fun re=>(stable z re) (isRoot_of_mem_roots hz)))

theorem loaded_path {N : ℕ} {k : ℝ} (hk : k≠0)
    (g : Fin N→Fin N→ℂ) (Y : activeDissipative g) (d : Fin N→ℂ) (t : ℂ) :
    let J := jMatrix (k:ℂ) g
    (jMatrix (k:ℂ) (withSelf g (t • d))).det=J.det*(polePolynomial (wallTransfer J) d).eval t := by
  dsimp only
  rw [det_self_update _ _ _ (sparse_regular hk Y),eval_polePolynomial,
    Matrix.diagonal_smul,Matrix.smul_mul]

theorem passive_diagonal_monotone {N : ℕ} {k : ℝ} (hk : k≠0)
    (g : Fin N→Fin N→ℂ) (Y : activeDissipative g)
    (w : Fin N→ℝ) (nonneg : ∀ i,0≤w i) {a b : ℝ} (a0 : 0≤a) (ab : a≤b) :
    let d := fun i=> -I*(w i:ℂ)
    ‖(jMatrix (k:ℂ) (withSelf g ((a:ℂ) • d))).det‖ ≤
    ‖(jMatrix (k:ℂ) (withSelf g ((b:ℂ) • d))).det‖ := by
  dsimp only
  rw [loaded_path hk g Y _ (a:ℂ),loaded_path hk g Y _ (b:ℂ),norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact stable_polynomial_growth _ (fun _ re=>imaginary_profile_zero_free hk g Y w nonneg re) a0 ab

theorem passive_diagonal_lifts_norm {N : ℕ} {k : ℝ} (hk : k≠0)
    (g : Fin N→Fin N→ℂ) (Y : activeDissipative g)
    (w : Fin N→ℝ) (nonneg : ∀ i,0≤w i) :
    ‖(jMatrix (k:ℂ) g).det‖≤‖(jMatrix (k:ℂ) (withSelf g (fun i=> -I*(w i:ℂ)))).det‖ := by
  have h := passive_diagonal_monotone hk g Y w nonneg (a:=0) (b:=1) le_rfl zero_le_one
  have e : withSelf g 0=g := by ext i j;simp [withSelf]
  simpa [e] using h

/-- Pointwise ordering, not just a joint one-parameter ray: start the
stable pencil at the smaller damping profile and insert the difference. -/
theorem self_profile_order {N : ℕ} {k : ℝ} (hk : k≠0)
    (g : Fin N→Fin N→ℂ) (Y : activeDissipative g)
    (w v : Fin N→ℝ) (w0 : ∀ i,0≤w i) (wv : ∀ i,w i≤v i) :
    ‖(jMatrix (k:ℂ) (withSelf g (fun i=> -I*(w i:ℂ)))).det‖ ≤
      ‖(jMatrix (k:ℂ) (withSelf g (fun i=> -I*(v i:ℂ)))).det‖ := by
  let h := withSelf g (fun i=> -I*(w i:ℂ))
  have damp : activeDissipative h := by
    intro i j
    by_cases eq : i=j
    · subst j
      rcases Y i i with zero|positive
      · by_cases z : w i=0
        · left;simp [h,withSelf,z,zero]
        · right;simpa [h,withSelf,zero,Complex.mul_im] using lt_of_le_of_ne (w0 i) (Ne.symm z)
      · right;simp only [h,withSelf,ite_true,Complex.add_im,Complex.neg_mul,Complex.neg_im,
          Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re,
          zero_mul,one_mul,zero_add]
        linarith only [positive,w0 i]
    · simpa [h,withSelf,eq] using Y i j
  have mono := passive_diagonal_lifts_norm hk h damp (fun i=>v i-w i) (fun i=>sub_nonneg.mpr (wv i))
  have combine : withSelf h (fun i=> -I*((v i-w i:ℝ):ℂ))=withSelf g (fun i=> -I*(v i:ℂ)) := by
    funext i j
    by_cases eq : i=j
    · subst j;simp [withSelf,h];ring
    · simp [withSelf,h,eq]
  rw [combine] at mono
  exact mono

#print axioms passive_diagonal_monotone
#print axioms self_profile_order
end AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
