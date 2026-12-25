import AdS4CFT3.MellinOddKKRayMack
/-!
# Removing the four-leg angular sum from the charge degree calculation

At fixed angular node every denominator inside a Mack composition is
a factorial. Its external-charge dependence is polynomial, even when
the contour abscissas have been shifted by arbitrary d and m. Six
Pochhammer strings depend on charge; the other two are constants at
the integer Newton node. The total charge degree is at most 3J−2r,
uniformly in the composition and the node. This lets the pole/degree
pass see a single polynomial sheet rather than rediscover its lack
of poles at every angular composition. Its retained value is the
original, unmodified Mellin angular kernel, not a surrogate.
-/
namespace AdS4CFT3.MellinOddKKPolynomialAngularShell
open Finset Polynomial
open MellinChargeFactoredPoles (Sheet)
open MellinChargeRayCertificate (Affine c)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKRayMack (angular angularSum)
noncomputable section

def line (a:Affine):ℚ[X]:=C a.slope*X+C a.shift
def liftP (a:Affine):ℕ→ℚ[X]
  | 0=>1
  | n+1=>(line a+C (n:ℚ))*liftP a n

theorem line_eval (a:Affine) (p:ℚ):(line a).eval p=a.at p:=by simp [line,Affine.at]
theorem lift_eval (a:Affine) (p:ℚ) (k:ℕ):(liftP a k).eval p=poch (a.at p) k := by
  induction k with
  | zero=>simp [liftP,poch]
  | succ k ih=>simp [liftP,poch,line_eval,ih]

theorem lift_degree (a:Affine) (n:ℕ):(liftP a n).natDegree≤n := by
  induction n with
  | zero=>simp [liftP]
  | succ n ih=>
    rw [liftP]
    have d:(line a+C (n:ℚ)).natDegree≤1:=by unfold line;compute_degree
    apply natDegree_mul_le.trans
    omega

def scalar (m k₀ k₁ k₂ k₃:ℕ):ℚ:=
  (-1:ℚ)^(k₀+k₃)*poch (-(m:ℚ)) k₁*poch (-(m:ℚ)) k₂/
  ((k₀.factorial:ℚ)*k₁.factorial*k₂.factorial*k₃.factorial)
def term (a:Affine) (J d m r k₀ k₁ k₂ k₃:ℕ):ℚ[X]:=
  let u:=a-c (1/2)
  let w:=c 1-a-c J
  let v:=a+c d+c m
  C (scalar m k₀ k₁ k₂ k₃)*
    (liftP u (J-r-k₀-k₁)*liftP u (J-r-k₂-k₃)*liftP w (J-r-k₀-k₂)*liftP w (J-r-k₁-k₃)*
      liftP v k₀*liftP v k₃)

theorem term_val (a:Affine) (p:ℚ) (J d m r k₀ k₁ k₂ k₃:ℕ):
   (term a J d m r k₀ k₁ k₂ k₃).eval p=(angular a J d m r k₀ k₁ k₂ k₃).at p := by
  simp [term,scalar,angular,lift_eval,div_eq_mul_inv]
  <;> ring

theorem mul_cap {f g:ℚ[X]} {m n:ℕ} (a:f.natDegree≤m) (b:g.natDegree≤n):
    (f*g).natDegree≤m+n:=natDegree_mul_le.trans (Nat.add_le_add a b)

theorem term_degree (a:Affine) (J d m r k₀ k₁ k₂ k₃:ℕ)
    (hr:2*r≤J) (total:k₀+k₁+k₂+k₃=J-2*r):
    (term a J d m r k₀ k₁ k₂ k₃).natDegree≤3*J-2*r := by
  have chain:(term a J d m r k₀ k₁ k₂ k₃).natDegree≤
      (J-r-k₀-k₁)+(J-r-k₂-k₃)+(J-r-k₀-k₂)+(J-r-k₁-k₃)+k₀+k₃ := by
    unfold term;dsimp only
    apply (natDegree_C_mul_le _ _).trans
    exact mul_cap (mul_cap (mul_cap (mul_cap (mul_cap (lift_degree _ _) (lift_degree _ _))
      (lift_degree _ _)) (lift_degree _ _)) (lift_degree _ _)) (lift_degree _ _)
  exact chain.trans (by omega)

def poly (a:Affine) (J d m r:ℕ):ℚ[X]:=
  let M:=J-2*r
  ∑i∈range (M+1),∑j∈range (min m (M-i)+1),∑k∈range (min m (M-i-j)+1),
    term a J d m r i j k (M-i-j-k)

theorem evaluated (a:Affine) (p:ℚ) (J d m r:ℕ):
    (poly a J d m r).eval p=(angularSum a J d m r).value p := by
  simp only [poly,angularSum,eval_finsetSum,MellinChargeRayCertificate.sum_value,
    MellinChargeFactoredPoles.pure_val,term_val]

theorem degree (a:Affine) (J d m r:ℕ) (hr:2*r≤J):(poly a J d m r).natDegree≤3*J-2*r := by
  unfold poly;dsimp only
  apply natDegree_sum_le_of_forall_le;intro i hi
  apply natDegree_sum_le_of_forall_le;intro j hj
  apply natDegree_sum_le_of_forall_le;intro k hk
  apply term_degree _ _ _ _ _ _ _ _ _ hr
  simp only [mem_range] at hi hj hk
  omega

def sheet (a:Affine) (J d m r:ℕ) (hr:2*r≤J):Sheet where
  den:=0
  cap:=3*J-2*r
  threshold:=1
  value:=(angularSum a J d m r).value
  witness:=⟨poly a J d m r,degree a J d m r hr,by intro p _;simp [evaluated]⟩

#print axioms evaluated
#print axioms degree
end
end AdS4CFT3.MellinOddKKPolynomialAngularShell
