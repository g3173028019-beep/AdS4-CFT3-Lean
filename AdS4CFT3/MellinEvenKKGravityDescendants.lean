import AdS4CFT3.MellinEvenKKPositionData
import AdS4CFT3.MellinEvenKKNewtonSix
/-! # Removing the genuine lower-twist conformal descendants in mixed gravity

The standard radial-primary scaling is the named OPE interface: after
factoring its leading twist power a spin J block starts at homogeneous
degree J when U→r²U and 1−V→r(1−V). Coefficient extraction from that
polynomial statement bounds the *source* spin by target spin+2×depth.
Unlike contact interactions, Einstein gravity may have unbounded spin.
The [0040] channel has one actual conformal primary per long superblock. -/
namespace AdS4CFT3.MellinEvenKKGravityDescendants
open Finset Polynomial BarnesFirst MellinEvenKKMack MellinEvenKKPolyBarnes
open MellinEvenKKDescendantKinematics MellinEvenKKPositionData MellinProjection
noncomputable section
def channel (t j:ℕ):ℚ:=let l:ℚ:=j;let d:ℚ:=2*t+2+l;
  128*(d-l+1)*(d-l-1)*(d+l)*(d+l+2)/(3*(d-l+2)*(d-l)*(d+l+1)*(d+l+3))
def D (t j:ℕ):ℕ:=2*t+6+j
def first (t j:ℕ):ℚ:=nrm (D t j) j*channel t j/2
def weight (t j d:ℕ):ℚ:=channel t j*mag (D t j) j d/2
def mode (t j d:ℕ):ℂ[X]:=descendant (3/2) (D t j) j d
def jet (t j d i:ℕ):ℂ:=(weight t j d:ℂ)*B (input (t+d+2) (mode t j d) i)
def projected (t j d J:ℕ):ℂ:=∑i∈range (J+1),(anti (t+d+2+J) (J-i):ℂ)*jet t j d i
def sub (t j d J:ℕ):ℚ:=let h:ℚ:=3/2;let δ:=D t j;let τ:=theta δ j d;
  weight t j d*(if j≤4 then MellinEvenKKMackQ.projected (t+d+2) j J h (h-δ) τ else
    MellinEvenKKNewtonSix.mackSum (t+d+2) j J h (h-δ) τ)
theorem true_sub (t j d J:ℕ)(hj:j≤6):projected t j d J=(sub t j d J:ℂ):=by
  have e:projected t j d J=(weight t j d:ℂ)*projection (t+d+2) J (mode t j d):=by
    unfold projected projection MellinEvenKKBarnes.proj jet;rw [mul_sum]
    apply sum_congr rfl;intro i hi;ring
  rw [e];unfold sub;dsimp only
  by_cases a:j≤4
  · rw [if_pos a,Rat.cast_mul];congr 1
    rw [←MellinEvenKKMackQ.integral _ _ _ _ _ _ a]
    unfold mode descendant theta;push_cast;rfl
  · rw [if_neg a,Rat.cast_mul];congr 1
    rw [←MellinEvenKKNewtonSix.mack_integral _ _ _ _ _ _ hj]
    unfold mode descendant theta;push_cast;rfl
def homogeneous (t j N:ℕ):ℂ[X]:=∑d∈range (N/2+1),monomial (N-2*d) (jet t j d (N-2*d))
def Radial (t j:ℕ):Prop:=∀N:ℕ,N<j→∀x:ℂ,(homogeneous t j N).eval x=0
theorem jet_starts (t j d i:ℕ)(p:Radial t j)(h:2*d+i<j):jet t j d i=0:=by
  have z:homogeneous t j (2*d+i)=0:=Polynomial.funext (fun x=>by rw [eval_zero,p _ h x])
  have e:=congrArg (fun P:ℂ[X]=>P.coeff i) z
  simp only [homogeneous,finsetSum_coeff,coeff_monomial,Finsupp.single_apply,coeff_zero] at e
  rw [sum_eq_single d] at e
  · simpa [show 2*d+i-2*d=i by omega] using e
  · intro l hl hld
    have r:=mem_range.mp hl;split_ifs <;> first |rfl |omega
  · intro hf;exact (hf (mem_range.mpr (by omega))).elim
theorem sparse (t j d J:ℕ)(p:Radial t j)(h:2*d+J<j):projected t j d J=0:=by
  apply sum_eq_zero;intro i hi;rw [jet_starts _ _ _ _ p (by have :=mem_range.mp hi;omega),mul_zero]
structure Matching (b:ℕ) where
  G:ℕ→ℕ→ℂ
  radial:∀t l,Radial (b+t) (2*l)
  row:∀d i,A b d (2*i)=(first (b+d) (2*i):ℂ)*G d i+
    ∑t∈range d,∑'l:ℕ,G t l*projected (b+t) (2*l) (d-t) (2*i)
theorem finite {b:ℕ}(E:Matching b)(d i:ℕ)(h:i+d≤3):
    (A' b d (2*i):ℂ)=(first (b+d) (2*i):ℂ)*E.G d i+
    ∑t∈range d,∑l∈range (i+(d-t)+1),E.G t l*(sub (b+t) (2*l) (d-t) (2*i):ℂ):=by
  rw [←MellinEvenKKPositionData.actual,E.row];congr 1;apply sum_congr rfl;intro t ht
  rw [tsum_eq_sum (s:=range (i+(d-t)+1)) (by
    intro l hl;rw [sparse _ _ _ _ (E.radial t l) (by simp only [mem_range,not_lt] at hl;omega),mul_zero])]
  apply sum_congr rfl;intro l hl;rw [true_sub _ _ _ _ (by have :=mem_range.mp hl;omega)]
#print axioms finite
end
end AdS4CFT3.MellinEvenKKGravityDescendants
