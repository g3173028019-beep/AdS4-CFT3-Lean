import AdS4CFT3.MellinOddKKFusedWardSource
/-!
# Common Pochhammer strings in the physical four-leg angular projection

Complementary pairs of angular exponents add to J, irrespective of
the Newton abscissa and the Mack trace. At least one member of each
pair therefore contains its first floor(J/2) factors. Extract both
known affine strings before multiplying by the radial propagators;
no division, and hence no exclusion of any charge, is required.
-/
namespace AdS4CFT3.MellinOddKKAngularFactorExtraction
open Finset Polynomial
open MellinChargeRayCertificate (Affine c rise)
open MellinOddKKPolynomialAngularShell (liftP line lift_degree poly term scalar)
open MellinChargeFactoredPoles (Mono Sheet)
noncomputable section

theorem shifted (a:Affine) (s n:ℕ):
    line (a+c (s:ℚ))+C (n:ℚ)=line a+C ((s+n:ℕ):ℚ) :=by
  unfold line
  change C (a.slope+0)*X+C (a.shift+s)+C (n:ℚ)=_
  push_cast;simp only [map_add,map_zero,add_zero,zero_mul];ring

theorem split (a:Affine) (s n:ℕ):liftP a (s+n)=liftP a s*liftP (a+c (s:ℚ)) n :=by
  induction n with
  | zero=>simp [liftP]
  | succ n ih=>
    rw [Nat.add_succ,liftP,ih,liftP,shifted];ring

def pair (a:Affine) (h x y:ℕ):ℚ[X]:=
  if h≤x then liftP (a+c (h:ℚ)) (x-h)*liftP a y
  else liftP a x*liftP (a+c (h:ℚ)) (y-h)

theorem pair_value (a:Affine) {x y h:ℕ} (H:h≤x ∨ h≤y):
    liftP a x*liftP a y=liftP a h*pair a h x y :=by
  unfold pair;split_ifs with hx
  · have T:=split a h (x-h)
    rw [show h+(x-h)=x by omega] at T
    rw [T];ring
  · have T:=split a h (y-h)
    rw [show h+(y-h)=y by omega] at T
    rw [T];ring

theorem pair_degree (a:Affine) {x y h:ℕ} (H:h≤x ∨ h≤y):
    (pair a h x y).natDegree≤x+y-h :=by
  unfold pair;split_ifs with hx
  · apply (MellinOddKKPolynomialAngularShell.mul_cap (lift_degree ..) (lift_degree ..)).trans
    omega
  · apply (MellinOddKKPolynomialAngularShell.mul_cap (lift_degree ..) (lift_degree ..)).trans
    omega

def commonPoly (a:Affine) (J:ℕ):ℚ[X]:=
  liftP (a-c (1/2)) (J/2)*liftP (c 1-a-c J) (J/2)
def common (a:Affine) (J:ℕ):Mono:=rise (a-c (1/2)) (J/2)*rise (c 1-a-c J) (J/2)
theorem common_value (a:Affine) (J:ℕ) (p:ℚ):(commonPoly a J).eval p=(common a J).at p:=by
  simp [commonPoly,common,MellinOddKKPolynomialAngularShell.lift_eval]

def reducedTerm (a:Affine) (J d m r i j k e:ℕ):ℚ[X]:=
  let u:=a-c (1/2)
  let w:=c 1-a-c J
  let v:=a+c d+c m
  C (scalar m i j k e)*
    (pair u (J/2) (J-r-i-j) (J-r-k-e)*pair w (J/2) (J-r-i-k) (J-r-j-e)*
      liftP v i*liftP v e)

theorem factored_term (a:Affine) (J d m r i j k e:ℕ) (hr:2*r≤J) (tot:i+j+k+e=J-2*r):
    term a J d m r i j k e=commonPoly a J*reducedTerm a J d m r i j k e :=by
  have U:J/2≤J-r-i-j ∨ J/2≤J-r-k-e:=by omega
  have W:J/2≤J-r-i-k ∨ J/2≤J-r-j-e:=by omega
  unfold term commonPoly reducedTerm
  dsimp only
  rw [pair_value _ U]
  calc
    _ = C (scalar m i j k e)*
        ((liftP (a-c (1/2)) (J/2)*pair (a-c (1/2)) (J/2) (J-r-i-j) (J-r-k-e))*
         (liftP (c 1-a-c J) (J-r-i-k)*liftP (c 1-a-c J) (J-r-j-e))*
          liftP (a+c d+c m) i*liftP (a+c d+c m) e) :=by ring
    _ = _ :=by rw [pair_value _ W];ring

theorem reduced_degree (a:Affine) (J d m r i j k e:ℕ) (hr:2*r≤J) (tot:i+j+k+e=J-2*r):
    (reducedTerm a J d m r i j k e).natDegree≤3*J-2*r-2*(J/2) :=by
  have U:J/2≤J-r-i-j ∨ J/2≤J-r-k-e:=by omega
  have W:J/2≤J-r-i-k ∨ J/2≤J-r-j-e:=by omega
  unfold reducedTerm
  apply (natDegree_C_mul_le ..).trans
  apply (MellinOddKKPolynomialAngularShell.mul_cap
    (MellinOddKKPolynomialAngularShell.mul_cap
      (MellinOddKKPolynomialAngularShell.mul_cap (pair_degree _ U) (pair_degree _ W))
      (lift_degree ..)) (lift_degree ..)).trans
  omega

def row (a:Affine) (J d m r:ℕ):ℚ[X]:=
  let M:=J-2*r
  ∑i∈range (M+1),∑j∈range (min m (M-i)+1),∑k∈range (min m (M-i-j)+1),
    reducedTerm a J d m r i j k (M-i-j-k)

theorem multiplicity (a:Affine) (J d m r:ℕ) (hr:2*r≤J):
    poly a J d m r=commonPoly a J*row a J d m r :=by
  unfold poly row
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl;intro i hi
  apply sum_congr rfl;intro j hj
  apply sum_congr rfl;intro k hk
  apply factored_term _ _ _ _ _ _ _ _ _ hr
  simp only [mem_range] at hi hj hk;omega

theorem row_degree (a:Affine) (J d m r:ℕ) (hr:2*r≤J):
    (row a J d m r).natDegree≤3*J-2*r-2*(J/2) :=by
  unfold row;dsimp only
  apply natDegree_sum_le_of_forall_le;intro i hi
  apply natDegree_sum_le_of_forall_le;intro j hj
  apply natDegree_sum_le_of_forall_le;intro k hk
  apply reduced_degree _ _ _ _ _ _ _ _ _ hr
  simp only [mem_range] at hi hj hk;omega
#print axioms multiplicity
end
end AdS4CFT3.MellinOddKKAngularFactorExtraction
