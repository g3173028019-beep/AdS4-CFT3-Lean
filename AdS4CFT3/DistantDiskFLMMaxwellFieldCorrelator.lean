import AdS4CFT3.DistantDiskFLMMaxwellImageKernel

/-!
# All normal-field polarizations from the actual AdS Maxwell images

The diagonal tangential potential Green function is odd and the
normal potential Green function is even. The two contributions
∂z∂a⟨A_i A_j⟩ and ∂xi∂yj⟨A_z A_a⟩ have equal leading local terms.
Their sum, rather than either alone, gives the correctly normalized
CFT₃ vector inversion tensor. Gauge potential cross terms vanish
in this gauge-fixed image input; the result itself is field-strength
data away from coincident points.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DistantDiskFLM.MaxwellImage

def shift (r : V) (i : Fin 3) (u : ℝ) : V := fun j=>r j+u*δ i j
def tangD (r : V) (z a σ : ℝ) (i : Fin 3) := -2*r i/(den (normSq r) z a σ)^2
def tangMixed (r : V) (z a σ : ℝ) (i j : Fin 3) :=
  2*δ i j/(den (normSq r) z a σ)^2-8*r i*r j/(den (normSq r) z a σ)^3
def fieldKernel (g2 : ℝ) (r : V) (z a : ℝ) (i j : Fin 3) := g2/(4*π^2)*
  (δ i j*(radialMixed (normSq r) z a 1-radialMixed (normSq r) z a (-1))+
    tangMixed r z a 1 i j+tangMixed r z a (-1) i j)

theorem shift_zero (r : V) (i : Fin 3) : shift r i 0=r := by funext j; simp [shift]
theorem norm_shift (r : V) (i : Fin 3) (u : ℝ) : normSq (shift r i u)=normSq r+2*r i*u+u^2 := by
  fin_cases i <;> simp [normSq,Fin.sum_univ_three,shift,δ] <;> ring

theorem norm_d (r : V) (i : Fin 3) : HasDerivAt (fun u=>normSq (shift r i u)) (2*r i) 0 := by
  simp_rw [norm_shift]
  have I:=hasDerivAt_id' (0:ℝ)
  apply ((((I.const_mul (2*r i)).const_add (normSq r)).fun_add (I.fun_pow 2))).congr_deriv; simp

theorem tangential_d (r : V) (P : 0<normSq r) (z a σ : ℝ) (i : Fin 3) :
    HasDerivAt (fun u=>green (normSq (shift r i u)) z a σ) (tangD r z a σ i) 0 := by
  have H:=(norm_d r i).add_const ((z-σ*a)^2)
  have N : den (normSq (shift r i 0)) z a σ≠0:=by rw [shift_zero]; exact (positive_den P z a σ).ne'
  unfold green den; simp_rw [one_div]
  apply (H.inv (by simpa [den] using N)).congr_deriv
  unfold tangD den; rw [shift_zero]; ring

theorem tangential_mixed (r : V) (P : 0<normSq r) (z a σ : ℝ) (i j : Fin 3) :
    HasDerivAt (fun u=>tangD (shift r j u) z a σ i) (-tangMixed r z a σ i j) 0 := by
  have I:=(hasDerivAt_id' (0:ℝ)).mul_const (δ j i) |>.const_add (r i)
  have H:=(norm_d r j).add_const ((z-σ*a)^2)
  have N : den (normSq (shift r j 0)) z a σ≠0:=by rw [shift_zero]; exact (positive_den P z a σ).ne'
  unfold tangD
  apply (((I.const_mul (-2)).fun_div (H.fun_pow 2) (by simpa [den] using pow_ne_zero 2 N))).congr_deriv
  rw [shift_zero]; unfold tangMixed den
  have E:δ j i=δ i j:=by simp [δ,eq_comm]
  rw [E]; field_simp [(positive_den P z a σ).ne'] <;> ring

theorem boundary_vector (g2 : ℝ) (r : V) (P : 0<normSq r) (i j : Fin 3) :
    fieldKernel g2 r 0 0 i j=2*g2/π^2*(δ i j-2*r i*r j/normSq r)/(normSq r)^2 := by
  unfold fieldKernel radialMixed tangMixed den; simp
  field_simp [P.ne',pi_ne_zero] <;> ring

theorem normalized_current (g2 : ℝ) (G : 0<g2) (r : V) (P : 0<normSq r) (i j : Fin 3) :
    fieldKernel g2 r 0 0 i j/g2^2=(2/(π^2*g2))*(δ i j-2*r i*r j/normSq r)/(normSq r)^2 := by
  rw [boundary_vector g2 r P]; field_simp [G.ne',P.ne',pi_ne_zero] <;> ring

#print axioms tangential_d
#print axioms tangential_mixed
#print axioms normalized_current
end AdS4CFT3.DistantDiskFLM.MaxwellImage
