import AdS4CFT3.MellinOddKKHalfResolvent
/-!
# Odd-twist contribution to the physical lightcone projector at every spin

The physical integer-spin block is characterized here by its archived
Euler/Rodrigues expansion. This is a statement about the *kernel*, not
the incoming cut or its OPE values. The odd-twist integral itself was
not part of that archived expansion. It is evaluated below from the
square-root discontinuity and primitive, with absolute integrability.
-/
namespace AdS4CFT3.MellinOddKKHalfSpinProjection
open Real MeasureTheory Set Filter Finset
open MellinOddKKHalfResolvent (unit ray mono halfMono moment)
noncomputable section

def leg (n k : ℕ) : ℚ := (-1)^k*(n.choose k:ℚ)*((n+k).choose n:ℚ)
/-- π² coefficient of the even-twist arctangent row in the same
normalization, written as the finite signed Legendre contraction. -/
def angularW (n m : ℕ) : ℚ :=
  ∑ k∈range (n+1), ((-1:ℚ)^m*leg n k)/(3*(2*((k:ℚ)+m)+1))

/-- Exact Stieltjes expansion with the first m polynomial moments
removed by orthogonality of the physical spin-n Legendre projector. -/
def EulerKernel (n : ℕ) (B : ℝ → ℝ) : Prop :=
  ∀ m, m≤n → ∀ x, 0<x → x^m*B x=
    (-1:ℝ)^m*(∑ k∈range (n+1), (leg n k:ℝ)*mono (k+m) x)

theorem spin_moment {n i : ℕ} {B : ℝ → ℝ} (kernel : EulerKernel n B)
    (reg : i<n) :
    Integrable (fun x => x^i*sqrt x*B x) ray ∧
    ∫ x, x^i*sqrt x*B x ∂ray=6*π*(angularW n (i+1):ℝ) := by
  let c (k:ℕ):ℝ:=(-1:ℝ)^(i+1)*(leg n k:ℝ)
  have e:(fun x => x^i*sqrt x*B x)=ᵐ[ray]
      fun x=>∑k∈range (n+1),c k*halfMono (k+(i+1)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have pos:0<x:=hx
    have sq:=sqrt_pos.mpr pos
    have rearr:x^i*sqrt x*B x=(x^(i+1)*B x)/sqrt x := by
      apply (eq_div_iff sq.ne').2
      rw [pow_succ]
      linear_combination (x^i*B x)*(sq_sqrt pos.le)
    rw [rearr,kernel _ (by omega) _ pos,mul_sum,sum_div]
    apply sum_congr rfl
    intro k _
    unfold c halfMono
    ring
  have hterm (k:ℕ):Integrable (fun x=>c k*halfMono (k+(i+1)) x) ray :=
    (moment _).1.const_mul _
  refine ⟨(integrable_finsetSum _ (fun k _ => hterm k)).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_finsetSum _ (fun k _=>hterm k)]
  simp only [integral_const_mul,fun k=>(moment (k+(i+1))).2,angularW,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_neg,
    Rat.cast_one,Rat.cast_ofNat,Rat.cast_add,Rat.cast_natCast,mul_sum]
  apply sum_congr rfl
  intro k _
  unfold c
  push_cast
  field_simp (disch:=positivity) <;> ring

def polynomial {d : ℕ} (q : Fin d → ℚ) (x : ℝ) : ℝ :=
  ∑ i:Fin d, (q i:ℝ)*x^i.val

def shadow {d : ℕ} (n : ℕ) (q : Fin d → ℚ) : ℚ :=
  ∑ i:Fin d,9*q i*angularW n (i.val+1)

/-- The square-root lattice supplies exactly six times the rational
shadow of the even arctangent transform after its explicit factor 9.
The factor six comes from the actual positive resolvent integral. -/
theorem cut {d n : ℕ} {B : ℝ → ℝ} (q : Fin d → ℚ) (reg : d≤n)
    (kernel : EulerKernel n B) :
    Integrable (fun x=>B x*(sqrt x*polynomial q x)) ray ∧
    ∫ x, B x*(sqrt x*polynomial q x) ∂ray=
      (2*π/3)*(shadow n q:ℝ) := by
  have cells (i:Fin d):i.val<n:=by have:=i.isLt;omega
  have eq:(fun x=>B x*(sqrt x*polynomial q x))=
      fun x=>∑ i:Fin d,(q i:ℝ)*(x^i.val*sqrt x*B x):=by
    funext x
    simp only [polynomial,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [eq]
  have I (i:Fin d):Integrable (fun x=> (q i:ℝ)*(x^i.val*sqrt x*B x)) ray :=
    (spin_moment kernel (cells i)).1.const_mul _
  refine ⟨integrable_finsetSum _ (fun i _=>I i),?_⟩
  rw [integral_finsetSum _ (fun i _=>I i)]
  simp only [integral_const_mul,fun i:Fin d=>(spin_moment kernel (cells i)).2,
    shadow,Rat.cast_sum,Rat.cast_mul,Rat.cast_ofNat,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- Include the positive original discontinuity scale 9π, and the
π⁻² lightcone-kernel normalization. -/
theorem normalized {d n : ℕ} {B : ℝ → ℝ} (q : Fin d → ℚ) (reg : d≤n)
    (kernel : EulerKernel n B) (scale : ℝ) :
    (scale/π^2)*∫x,B x*(9*π*(sqrt x*polynomial q x)) ∂ray=
      6*scale*(shadow n q:ℝ) := by
  have move:(fun x=>B x*(9*π*(sqrt x*polynomial q x)))=
      fun x=>(9*π)*(B x*(sqrt x*polynomial q x)):=by funext;ring
  rw [move,integral_const_mul,(cut q reg kernel).2]
  field_simp [pi_ne_zero] <;> ring
#print axioms spin_moment
#print axioms normalized
end
end AdS4CFT3.MellinOddKKHalfSpinProjection
