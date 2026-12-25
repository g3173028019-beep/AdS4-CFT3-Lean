import AdS4CFT3.M2RationalJets
import AdS4CFT3.M2GapFourierAll
/-! # Exact three-rational integration of every positive three-brane gap monomial -/
namespace AdS4CFT3.M2ThreeGapMoments
noncomputable section
open Real MeasureTheory Finset M2RankThreeFourier M2RankThreeMeasure M2RankThreeIntegral M2RankThreeMixed
open M2QuinticTransform M2RationalJets M2GapFourierAll
open scoped BigOperators
def atoms (k:ℤ) (p:RP):List Atom:= (List.range (p.natDegree+1)).map fun d=>⟨k,d,p.coeff d⟩
lemma axes (m:ℕ) (k:ℤ) (p:RP) (l:List ℕ) (q:ℝ):
    eval m (l.map (fun d=>⟨k,d,p.coeff d⟩:ℕ→Atom)) q=(Dd q)⁻¹^m*(E q)^k*(l.map fun d=>(p.coeff d:ℝ)*q^d).sum:=by
  induction l with
  | nil=>simp [eval]
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,eval,monZ,ih];ring
lemma rsum (n:ℕ) (f:ℕ→ℝ):((List.range n).map f).sum=∑i∈range n,f i:=by
  induction n with | zero=>simp | succ n ih=>rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ];simp
lemma evaluation (m:ℕ) (k:ℤ) (p:RP) (q:ℝ):eval m (atoms k p) q=(Dd q)⁻¹^m*(E q)^k*pe q p:=by
  rw [atoms,axes,rsum];congr 1;exact (Polynomial.eval₂_eq_sum_range (p:=p) (algebraMap ℚ ℝ) q).symm
lemma k_only {k:ℤ} {p:RP} {x:Atom} (h:x∈atoms k p):x.k=k:=by
  obtain ⟨d,_,rfl⟩:=List.mem_map.mp h;rfl
lemma eval_join (m:ℕ) (a b:List Atom) (q:ℝ):eval m (a++b) q=eval m a q+eval m b q:=by
  induction a with | nil=>simp [eval] | cons x xs ih=>simp only [List.cons_append,eval,ih];ring
def plus (i:ℕ):RP:=Polynomial.C (1/2)*((legP i).1+(legP i).2)
def minus (i:ℕ):RP:=Polynomial.C (1/2)*((legP i).1-(legP i).2)
lemma expand_leg (i:ℕ) (q:ℝ):numerator i q=pe q (plus i)*E q+pe q (minus i)*(E q)⁻¹:=by
  unfold M2GapFourierAll.numerator;rw [ce,se];simp [plus,minus];ring
def single (i:ℕ):List Atom:=atoms 1 (plus i)++atoms (-1) (minus i)
lemma single_safe (i:ℕ):∀x∈single i,sound 1 x:=by
  intro x hx;rcases List.mem_append.mp hx with h|h <;>rw [sound,k_only h] <;>decide
theorem leg_integrable (i:ℕ):Integrable (F (leg i)):=by
  apply F_integrable (single_safe i) _ (M2GapFourierAll.transform i)
  intro q;rw [single,eval_join,evaluation,evaluation,expand_leg];norm_num <;>ring
def low (i j k:ℕ):RP:=minus i*minus j*minus k
def oneUp (i j k:ℕ):RP:=plus i*minus j*minus k+minus i*plus j*minus k+minus i*minus j*plus k
def twoUp (i j k:ℕ):RP:=plus i*plus j*minus k+plus i*minus j*plus k+minus i*plus j*plus k
def high (i j k:ℕ):RP:=plus i*plus j*plus k
def packed (i j k:ℕ):List Atom:=
    atoms (-3) (low i j k)++atoms (-1) (oneUp i j k)++atoms 1 (twoUp i j k)++atoms 3 (high i j k)
lemma all_safe (i j k:ℕ):∀x∈packed i j k,admissible x:=by
  intro x hx;unfold packed at hx;simp only [List.mem_append] at hx
  rcases hx with ((h|h)|h)|h <;>unfold admissible <;>rw [k_only h] <;>decide
lemma product_program (i j k:ℕ) (q:ℝ):eval 3 (packed i j k) q=
    (Dd q)⁻¹^3*(numerator i q*numerator j q*numerator k q):=by
  simp only [packed,eval_join,evaluation,low,oneUp,twoUp,high,map_add,map_mul,expand_leg]
  have hq:E q≠0:=exp_ne_zero _
  norm_num <;>field_simp [hq] <;>ring
def certificate (i j k:ℕ):Triple:=(2:ℚ) • spectral (packed i j k)
/-- Exact physical master integral indexed only by the nonnegative powers on the triangle.
Rational arithmetic constructs its coefficients; there is no free coefficient to fit. -/
theorem all_moments (i j k:ℕ):Tri (leg i) (leg j) (leg k)=realize (certificate i j k):=by
  apply rational_master (lint i) (lint j) (lint k) (lcont k) (leven k) (leg_integrable k) (all_safe i j k)
  intro q;simp only [M2GapFourierAll.transform,←Complex.ofReal_mul];apply congrArg Complex.ofReal
  rw [product_program];unfold rr amp;ring
#print axioms all_moments
end
end AdS4CFT3.M2ThreeGapMoments

