import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Strict monotonicity of the exact physical square-root gradient
The true two-component weighted area gradient is
(r,a)/sqrt(1+t²(r²+a²)). Its difference pairing has an
explicit positive lower bound proportional to the squared
Euclidean gradient difference, with the actual two
induced-area roots in the denominator. This is strict
monotonicity without a global artificial coercivity
assumption on unbounded physical gradients.
-/
noncomputable section
open Real
namespace AdS4CFT3.DiskQES.Angular

def physicalPairAreaRoot (t r a : ℝ):ℝ :=sqrt (1+t^2*(r^2+a^2))

def physicalPairAreaMonotoneWork (t r a s b : ℝ):ℝ :=
  (r/physicalPairAreaRoot t r a-s/physicalPairAreaRoot t s b)*(r-s)+
  (a/physicalPairAreaRoot t r a-b/physicalPairAreaRoot t s b)*(a-b)

theorem physical_pair_area_root_pos (t r a : ℝ):0<physicalPairAreaRoot t r a:=by
  unfold physicalPairAreaRoot
  positivity

theorem exact_pair_area_monotonicity_bound (t r a s b : ℝ):
    ((r-s)^2+(a-b)^2)/(physicalPairAreaRoot t r a*physicalPairAreaRoot t s b*
      (physicalPairAreaRoot t r a+physicalPairAreaRoot t s b))≤physicalPairAreaMonotoneWork t r a s b := by
  let A:=physicalPairAreaRoot t r a
  let B:=physicalPairAreaRoot t s b
  let p:=r^2+a^2
  let q:=s^2+b^2
  let c:=r*s+a*b
  let d:=(r-s)^2+(a-b)^2
  let e:=(r+s)^2+(a+b)^2
  let W:=physicalPairAreaMonotoneWork t r a s b
  have A0:0<A:=physical_pair_area_root_pos t r a
  have B0:0<B:=physical_pair_area_root_pos t s b
  have P:0≤p:=by unfold p;positivity
  have Q:0≤q:=by unfold q;positivity
  have D:0≤d:=by unfold d;positivity
  have A2:A^2=1+t^2*p:=sq_sqrt (by positivity)
  have B2:B^2=1+t^2*q:=sq_sqrt (by positivity)
  have C:c^2≤p*q:=by unfold c p q;nlinarith only [sq_nonneg (r*b-a*s)]
  have H:(p-q)^2≤d*e:=by unfold p q d e;nlinarith only [sq_nonneg (r*b-a*s)]
  have AB:t^2*c≤A*B:=by
    have C0:(t^2*c)^2≤(A*B)^2:=by
      rw [mul_pow,mul_pow,A2,B2]
      have E:=mul_le_mul_of_nonneg_left C (sq_nonneg (t^2))
      nlinarith only [E,mul_nonneg (sq_nonneg t) P,mul_nonneg (sq_nonneg t) Q]
    have E:|t^2*c|≤A*B:=by
      apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg A0.le B0.le)).mp
      rwa [sq_abs]
    exact (le_abs_self _).trans E
  have L:2≤(A+B)^2-t^2*e:=by
    have L0:e=p+q+2*c:=by unfold e p q c;ring
    rw [L0]
    nlinarith only [A2,B2,AB]
  have S:(A-B)*(A+B)=t^2*(p-q):=by nlinarith only [A2,B2]
  have E0:2*A*B*W=(A+B)*d-(A-B)*(p-q):=by
    unfold W physicalPairAreaMonotoneWork
    change 2*A*B*((r/A-s/B)*(r-s)+(a/A-b/B)*(a-b))=_
    unfold d p q
    field_simp [A0.ne',B0.ne'] <;>ring
  have R:2*A*B*(A+B)*W=(A+B)^2*d-t^2*(p-q)^2:=by
    have E:=congrArg (fun x:ℝ=>x*(A+B)) E0
    have C:=congrArg (fun x:ℝ=>x*(p-q)) S
    nlinarith only [E,C]
  have N:2*d≤(A+B)^2*d-t^2*(p-q)^2:=by
    have C:=mul_le_mul_of_nonneg_left H (sq_nonneg t)
    have L0:=mul_le_mul_of_nonneg_right L D
    nlinarith only [C,L0]
  change d/(A*B*(A+B))≤W
  apply (div_le_iff₀ (mul_pos (mul_pos A0 B0) (add_pos A0 B0))).mpr
  nlinarith only [R,N]

theorem exact_pair_area_monotonicity (t r a s b : ℝ):
    0≤physicalPairAreaMonotoneWork t r a s b :=
  (div_nonneg (by positivity) (by unfold physicalPairAreaRoot;positivity)).trans
    (exact_pair_area_monotonicity_bound t r a s b)

theorem exact_pair_area_monotone_zero_iff (t r a s b : ℝ):
    physicalPairAreaMonotoneWork t r a s b=0↔r=s∧a=b := by
  constructor
  · intro E
    have D:=exact_pair_area_monotonicity_bound t r a s b
    rw [E] at D
    have P:0<physicalPairAreaRoot t r a*physicalPairAreaRoot t s b*
      (physicalPairAreaRoot t r a+physicalPairAreaRoot t s b):=
      mul_pos (mul_pos (physical_pair_area_root_pos _ _ _) (physical_pair_area_root_pos _ _ _))
        (add_pos (physical_pair_area_root_pos _ _ _) (physical_pair_area_root_pos _ _ _))
    have Z:= (div_le_iff₀ P).mp D
    simp only [zero_mul] at Z
    constructor <;> nlinarith only [Z,sq_nonneg (r-s),sq_nonneg (a-b)]
  · rintro ⟨rfl,rfl⟩
    unfold physicalPairAreaMonotoneWork
    simp

#print axioms exact_pair_area_monotonicity_bound
#print axioms exact_pair_area_monotone_zero_iff
end AdS4CFT3.DiskQES.Angular
