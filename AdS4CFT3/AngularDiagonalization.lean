import AdS4CFT3.AngularBalance
/-! # Exact angular eigenbases via positive diagonal similarity
In addition to factoring a determinant, exhibit a change of basis to a real
diagonal matrix, so algebraic degeneracies count eigenvectors. -/
noncomputable section
namespace AdS4CFT3.OneLoop.Angular
open Matrix
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def weightUnit (g:ι→ℝ) (hg:∀i,0<g i) : (Matrix ι ι ℂ)ˣ where
  val:=diagonal fun i=>(Real.sqrt (g i):ℂ)
  inv:=diagonal fun i=>(Real.sqrt (g i):ℂ)⁻¹
  val_inv:=by
    rw [diagonal_mul_diagonal,diagonal_eq_one]
    funext i;simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hg i))]
  inv_val:=by
    rw [diagonal_mul_diagonal,diagonal_eq_one]
    funext i;simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hg i))]
theorem normalization_hermitian {A:Matrix ι ι ℂ} {g:ι→ℝ} (hg:∀i,0<g i) (h:balanced A g) :
    ((weightUnit g hg).val*A*(weightUnit g hg).inv).IsHermitian := by
  apply Matrix.IsHermitian.ext;intro i j
  change star ((diagonal (fun k=>(Real.sqrt (g k):ℂ))*A*diagonal (fun k=>(Real.sqrt (g k):ℂ)⁻¹)) j i)=
    (diagonal (fun k=>(Real.sqrt (g k):ℂ))*A*diagonal (fun k=>(Real.sqrt (g k):ℂ)⁻¹)) i j
  rw [mul_diagonal,diagonal_mul,mul_diagonal,diagonal_mul]
  simp only [star_mul',star_inv₀,Complex.star_def,Complex.conj_ofReal]
  have hz (a:ι) : (Real.sqrt (g a):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hg a))
  have hs (a:ι) : (Real.sqrt (g a):ℂ)^2=(g a:ℂ):=by exact_mod_cast Real.sq_sqrt (hg a).le
  have he:=h i j
  rw [←hs i,←hs j] at he
  simp only [Complex.star_def] at he
  field_simp [hz]
  linear_combination -he
/-- Positive diagonal similarity and the finite spectral theorem produce an
actual eigenbasis, in the original unnormalized coordinates. -/
theorem balanced_diagonalization {A:Matrix ι ι ℂ} {g:ι→ℝ} (hg:∀i,0<g i) (h:balanced A g) :
    ∃ U:(Matrix ι ι ℂ)ˣ,∃ ev:ι→ℝ,A=(U:Matrix ι ι ℂ)*diagonal (fun i=>(ev i:ℂ))*U.inv := by
  let W:=weightUnit g hg
  let H:Matrix ι ι ℂ:=W.val*A*W.inv
  have hH:H.IsHermitian:=normalization_hermitian hg h
  let V: (Matrix ι ι ℂ)ˣ:=Unitary.toUnits hH.eigenvectorUnitary
  refine ⟨W⁻¹*V,hH.eigenvalues,?_⟩
  have he : H=V.val*diagonal (fun i=>(hH.eigenvalues i:ℂ))*V.inv := hH.spectral_theorem
  calc
    A = W.inv*H*W.val := by simp [H,mul_assoc]
    _ = W.inv*(V.val*diagonal (fun i=>(hH.eigenvalues i:ℂ))*V.inv)*W.val :=
      congrArg (fun X:Matrix ι ι ℂ => W.inv*X*W.val) he
    _ = _ := by simp [mul_assoc]
theorem dirac_eigenbasis (l:ℕ) :
    ∃ U:(Matrix (Raw l) (Raw l) ℂ)ˣ,∃ ev:Raw l→ℝ,
    diracMatrix l=(U:Matrix (Raw l) (Raw l) ℂ)*diagonal (fun i=>(ev i:ℂ))*U.inv :=
  balanced_diagonalization (fun a => gram_pos a.2) (dirac_balanced l)
theorem curl_eigenbasis (l:ℕ) :
    ∃ U:(Matrix (Vector.RawV l) (Vector.RawV l) ℂ)ˣ,∃ ev:Vector.RawV l→ℝ,
    Vector.curlMatrix l=(U:Matrix (Vector.RawV l) (Vector.RawV l) ℂ)*diagonal (fun i=>(ev i:ℂ))*U.inv :=
  balanced_diagonalization (fun a => mul_pos (gram_pos a.1) (gram_pos a.2)) (curl_balanced l)
#print axioms dirac_eigenbasis
#print axioms curl_eigenbasis
end AdS4CFT3.OneLoop.Angular
