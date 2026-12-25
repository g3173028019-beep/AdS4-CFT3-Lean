import AdS4CFT3.MellinOddKKTopRootNegativeBeta
import AdS4CFT3.MellinOddKKDescendantColumnMarker
/-!
# Finite Newton to signed Bernstein conversion at the highest root

The same finite column occupancy marked by the original Mack
kernel has a Bernstein representation. Hence its genuine
highest-root moment is an algebraic beta-binomial weighted
average of the profile itself. No interpolation of spin
coefficients and no positive beta distribution is imposed.
-/
namespace AdS4CFT3.MellinOddKKTopRootBernstein
open Finset Polynomial
open MellinOddKKDescendantColumnMarker (mark mono extract delta shifted)
open MellinOddKKDirichletNodeFunctional (B rule node power)
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

def bernstein (f:ℕ→ℚ) (J:ℕ) (x:ℚ):ℚ:=
  ∑k∈range (J+1),(J.choose k:ℚ)*f k*x^k*(1-x)^(J-k)

def newton (f:ℕ→ℚ) (J:ℕ) (x:ℚ):ℚ:=
  ∑j∈range (J+1),(J.choose j:ℚ)*delta f j*x^j

theorem polynomial (f:ℕ→ℚ) (J:ℕ) (x:ℚ):
    bernstein f J x=newton f J x:=by
  have H:C x*X+C (1-x)=C x*(X-1)+1:=by
    rw [C_sub,C_1,mul_sub,mul_one];ring
  have L:mark f ((C x*X+C (1-x))^J)=bernstein f J x:=by
    rw [add_pow,map_sum]
    unfold bernstein
    apply sum_congr rfl;intro k hk
    rw [show (C x*X)^k*C (1-x)^(J-k)*(J.choose k:ℚ[X])=
        C ((J.choose k:ℚ)*x^k*(1-x)^(J-k))*X^k by
      simp only [mul_pow,←C_pow,←C_eq_natCast]
      rw [show C (x^k)*X^k*C ((1-x)^(J-k))*C ((J.choose k:ℕ):ℚ)=
          (C ((J.choose k:ℕ):ℚ)*C (x^k)*C ((1-x)^(J-k)))*X^k by ac_rfl,←C_mul,←C_mul],mono]
    ring
  have R:mark f ((C x*(X-1)+1)^J)=newton f J x:=by
    rw [add_pow,map_sum]
    unfold newton
    apply sum_congr rfl;intro j hj
    rw [show (C x*(X-1))^j*(1:ℚ[X])^(J-j)*(J.choose j:ℚ[X])=
        C ((J.choose j:ℚ)*x^j)*(X-1)^j by
      simp only [one_pow,mul_one,mul_pow,←C_pow,←C_eq_natCast]
      rw [show C (x^j)*(X-1)^j*C ((J.choose j:ℕ):ℚ)=
          (C ((J.choose j:ℕ):ℚ)*C (x^j))*(X-1)^j by ac_rfl,←C_mul],
      extract,shifted]
    ring
  rw [←L,H,R]

theorem signed (f:ℕ→ℚ) (J:ℕ) {u v:ℚ} (H:u+v+J<0):
    (∑j∈range (J+1),(J.choose j:ℚ)*delta f j*poch u j/poch (u+v) j)=
    ∑k∈range (J+1),(J.choose k:ℚ)*f k*poch u k*poch v (J-k)/poch (u+v) J:=by
  have E:(fun i=>newton f J (node i))=(fun i=>bernstein f J (node i)):=by
    funext i;exact (polynomial f J (node i)).symm
  have L:rule J u v (fun i=>newton f J (node i))=
      ∑j∈range (J+1),(J.choose j:ℚ)*delta f j*poch u j/poch (u+v) j:=by
    have F:(fun i=>newton f J (node i))=
        ∑j∈range (J+1),((J.choose j:ℚ)*delta f j) • (fun i=>node i^j):=by
      funext i;simp [newton,Finset.sum_apply,smul_eq_mul]
    rw [F,map_sum]
    apply sum_congr rfl;intro j hj
    rw [map_smul,power (by have:=mem_range.mp hj;omega)]
    simp only [smul_eq_mul,B,poch,Nat.add_zero,mul_one]
    ring
  have R:rule J u v (fun i=>bernstein f J (node i))=
      ∑k∈range (J+1),(J.choose k:ℚ)*f k*poch u k*poch v (J-k)/poch (u+v) J:=by
    have F:(fun i=>bernstein f J (node i))=
        ∑k∈range (J+1),((J.choose k:ℚ)*f k) • (fun i=>node i^k*(1-node i)^(J-k)):=by
      funext i;simp [bernstein,Finset.sum_apply,smul_eq_mul,mul_assoc]
    rw [F,map_sum]
    apply sum_congr rfl;intro k hk
    have K:k≤J:=by have:=mem_range.mp hk;omega
    rw [map_smul,MellinOddKKTopRootNegativeBeta.mixed J k (J-k) H (by omega)]
    simp only [smul_eq_mul,B,Nat.add_sub_of_le K]
    ring
  rw [←L,E,R]

#print axioms signed
end
end AdS4CFT3.MellinOddKKTopRootBernstein
