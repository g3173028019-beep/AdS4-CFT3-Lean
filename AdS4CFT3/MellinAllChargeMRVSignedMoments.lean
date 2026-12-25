import AdS4CFT3.MellinOddKKBarnesNewtonCoordinates
/-!
# Signed Jacobi angular moments for an arbitrary four-charge MRV residue

At fixed allowed p=L+2r, the original i=0 angular weight is proportional
to (-1)^j (L+r+j)!/[(r-j)! j! (g_t+j)!]. After removing the constant
transverse factorial this is exactly a Newton derivative of the
rising polynomial (g_t+1+j)_(r+g_u), not an assumed positive density.
The zero-, one- and two-mark moments are derived from the already
proved full Barnes/Newton coordinate rule, for arbitrary transverse
imbalances g_u,g_t. These moments determine the quadratic residue.
-/
namespace AdS4CFT3.MellinAllChargeMRVSignedMoments
open Finset
open MellinOddKKChargeReadout (newton₀)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBarnesNewtonCoordinates (other_coordinate opposite)
noncomputable section

def D (a:ℚ) (n r:ℕ):ℚ:=newton₀ (fun j=>poch (a+j) n) r
def first (a:ℚ) (n r:ℕ):ℚ:=newton₀ (fun j=>(j:ℚ)*poch (a+j) n) r
def second (a:ℚ) (n r:ℕ):ℚ:=newton₀ (fun j=>(j:ℚ)*((j:ℚ)-1)*poch (a+j) n) r

theorem linear_sub (f g:ℕ→ℚ) (r:ℕ) (c:ℚ):
    newton₀ (fun j=>f j-c*g j) r=newton₀ f r-c*newton₀ g r:=by
  unfold newton₀
  simp only [mul_sub,sum_sub_distrib,sub_div]
  congr 1
  rw [←mul_div_assoc]
  congr 1;rw [mul_sum];apply sum_congr rfl;intro j hj;ring

theorem linear_add (f g:ℕ→ℚ) (r:ℕ) (c:ℚ):
    newton₀ (fun j=>f j+c*g j) r=newton₀ f r+c*newton₀ g r:=by
  unfold newton₀
  simp only [mul_add,sum_add_distrib,add_div]
  congr 1
  rw [←mul_div_assoc]
  congr 1;rw [mul_sum];apply sum_congr rfl;intro j hj;ring

theorem first_raw (a:ℚ) (n r:ℕ):first a n r=D a (n+1) r-(a+n)*D a n r:=by
  unfold first D;rw [←linear_sub]
  congr 1;funext j;rw [poch];ring

theorem second_raw (a:ℚ) (n r:ℕ):second a n r=
    D a (n+2) r-(2*(a+n)+2)*D a (n+1) r+(a+n)*(a+n+1)*D a n r:=by
  unfold second D;rw [←linear_sub,←linear_add]
  congr 1;funext j;rw [show n+2=(n+1)+1 by omega,poch,poch];push_cast;ring

theorem original (a:ℚ) (n r:ℕ):D a n r=opposite a n r:=other_coordinate a n r

theorem raise_mul (a:ℚ) (r g:ℕ):
    ((g:ℚ)+1)*D a (r+g+1) r=((r:ℚ)+g+1)*(a+r+g)*D a (r+g) r:=by
  rw [original,original];unfold opposite
  rw [show r+g+1-r=g+1 by omega,show r+g-r=g by omega,poch]
  have H:=congrArg (fun n:ℕ=>(n:ℚ)) (Nat.choose_mul_succ_eq (r+g) r)
  rw [show r+g+1-r=g+1 by omega] at H
  push_cast at H
  linear_combination (norm:=ring) -((-1:ℚ)^r*(a+r+g)*poch (a+r) g)*H

theorem raise (a:ℚ) (r g:ℕ):
    D a (r+g+1) r=((r:ℚ)+g+1)*(a+r+g)/((g:ℚ)+1)*D a (r+g) r:=by
  have H:=raise_mul a r g
  apply mul_left_cancel₀ (show (g:ℚ)+1≠0 by positivity)
  rw [H];field_simp (disch:=positivity) <;> ring

theorem mark_one (a:ℚ) (r g:ℕ):
    first a (r+g) r=(r:ℚ)*(a+r+g)/((g:ℚ)+1)*D a (r+g) r:=by
  rw [first_raw,raise];push_cast;simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp (disch:=positivity);ring

theorem mark_two (a:ℚ) (r g:ℕ):
    second a (r+g) r=(r:ℚ)*((r:ℚ)-1)*(a+r+g)*(a+r+g+1)/
      (((g:ℚ)+1)*((g:ℚ)+2))*D a (r+g) r:=by
  rw [second_raw,show r+g+2=r+(g+1)+1 by omega,raise a r (g+1),
    show r+(g+1)=r+g+1 by omega,raise]
  push_cast
  field_simp (disch:=positivity) <;> ring

#print axioms mark_one
#print axioms mark_two
end
end AdS4CFT3.MellinAllChargeMRVSignedMoments
