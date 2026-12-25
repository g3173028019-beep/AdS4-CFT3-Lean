import AdS4CFT3.GlobalSpectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Orthogonality of the actual global scalar radial modes
The polynomial solutions constructed from the normalized hypergeometric
equation are orthogonal in the radial Klein–Gordon weight, derived via
the weighted Wronskian with vanishing endpoints. This is a finite-mode
orthogonality theorem and not yet an L² completeness proof.
-/
namespace AdS4CFT3.RadialOrthogonality
open GlobalSpectrum Polynomial MeasureTheory Set
open scoped Polynomial
noncomputable section

def weight (Δ : ℝ) (l : ℕ) (x : ℝ) :=
    x^((l:ℝ)+1/2)*(1-x)^(Δ-3/2)

def leadingWeight (Δ : ℝ) (l : ℕ) (x : ℝ) :=
    x^((l:ℝ)+3/2)*(1-x)^(Δ-1/2)

def eigen (Δ : ℝ) (l n : ℕ) : ℝ :=
    (n:ℝ)*(n+l+Δ)

def pODE (Δ : ℝ) (l n : ℕ) (p : ℝ[X]) : Prop :=
    hyperOp (paramA Δ (Δ+l+2*n) l) (paramB Δ (Δ+l+2*n) l) (paramC l) p = 0

theorem leadingWeight_eq (Δ : ℝ) (l : ℕ) {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    leadingWeight Δ l x = x*(1-x)*weight Δ l x := by
  unfold leadingWeight weight
  have hy : 0 < 1-x := by linarith
  rw [show (l:ℝ)+3/2 = (l:ℝ)+1/2+1 by ring,
      show Δ-1/2 = Δ-3/2+1 by ring]
  rw [Real.rpow_add hx,Real.rpow_add hy,Real.rpow_one,Real.rpow_one]
  ring

theorem leadingWeight_hasDerivAt (Δ : ℝ) (l : ℕ) {x : ℝ}
    (hx : 0<x) (h1:x<1) :
    HasDerivAt (leadingWeight Δ l)
      (weight Δ l x*((l:ℝ)+3/2-((l:ℝ)+Δ+1)*x)) x := by
  have hy : 0 < 1-x := by linarith
  have hinner : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
    convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num [id]
  have h₁ := Real.hasDerivAt_rpow_const (p := (l:ℝ)+3/2) (Or.inl hx.ne')
  have h₂ := (Real.hasDerivAt_rpow_const (p := Δ-1/2) (Or.inl hy.ne')).comp x hinner
  have hd := h₁.mul h₂
  convert hd using 1
  · rfl
  · unfold weight
    simp only [Function.comp_apply]
    have hxshift : x^((l:ℝ)+3/2) = x^((l:ℝ)+1/2)*x := by
      rw [show (l:ℝ)+3/2=(l:ℝ)+1/2+1 by ring, Real.rpow_add hx, Real.rpow_one]
    have hyshift : (1-x)^(Δ-1/2) = (1-x)^(Δ-3/2)*(1-x) := by
      rw [show Δ-1/2=Δ-3/2+1 by ring, Real.rpow_add hy,Real.rpow_one]
    rw [show (l:ℝ)+3/2-1=(l:ℝ)+1/2 by ring,
      show Δ-1/2-1=Δ-3/2 by ring,hxshift,hyshift]
    ring

theorem equation_at (Δ : ℝ) (l n : ℕ) (p : ℝ[X]) (hp : pODE Δ l n p) (x : ℝ) :
    x*(1-x)*p.derivative.derivative.eval x +
      ((l:ℝ)+3/2-((l:ℝ)+Δ+1)*x)*p.derivative.eval x +
      eigen Δ l n*p.eval x = 0 := by
  have h := congrArg (fun a : ℝ[X] => a.eval x) hp
  simp only [pODE, hyperOp, eval_sub, eval_add, eval_mul, eval_X,eval_C,eval_zero] at h
  unfold paramA paramB paramC at h
  unfold eigen
  linarith only [h]

theorem weight_integrable (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) :
    IntervalIntegrable (weight Δ l) volume 0 1 := by
  have h := mode_radial_normalizable Δ l (1:ℝ[X]) hΔ
  have h' : IntervalIntegrable (fun x=>weight Δ l x/2) volume 0 1 := by
    convert h using 1
    funext x
    simp [normWeight,weight]
  convert h'.const_mul 2 using 1
  funext x; ring

def wronskian (p q : ℝ[X]) (x : ℝ) :=
    p.derivative.eval x*q.eval x-p.eval x*q.derivative.eval x

theorem wronskian_hasDerivAt (p q : ℝ[X]) (x : ℝ) :
    HasDerivAt (wronskian p q)
      (p.derivative.derivative.eval x*q.eval x-p.eval x*q.derivative.derivative.eval x) x := by
  have h := ((p.derivative.hasDerivAt x).mul (q.hasDerivAt x)).sub
    ((p.hasDerivAt x).mul (q.derivative.hasDerivAt x))
  convert h using 1
  · rfl
  · ring

theorem weighted_wronskian (Δ : ℝ) (l n m : ℕ) (p q : ℝ[X])
    (hp : pODE Δ l n p) (hq : pODE Δ l m q) {x : ℝ} (hx : 0<x) (h1 : x<1) :
    HasDerivAt (fun y => leadingWeight Δ l y*wronskian p q y)
      ((eigen Δ l m-eigen Δ l n)*weight Δ l x*p.eval x*q.eval x) x := by
  have h := (leadingWeight_hasDerivAt Δ l hx h1).mul (wronskian_hasDerivAt p q x)
  convert h using 1
  rw [leadingWeight_eq Δ l hx h1]
  unfold wronskian
  linear_combination -(weight Δ l x*q.eval x)*equation_at Δ l n p hp x +
    (weight Δ l x*p.eval x)*equation_at Δ l m q hq x

theorem orthogonal (Δ : ℝ) (l n m : ℕ) (hΔ : 1/2<Δ) (hnm : n ≠ m)
    (p q : ℝ[X]) (hp : pODE Δ l n p) (hq : pODE Δ l m q) :
    ∫ x in (0:ℝ)..1, weight Δ l x*p.eval x*q.eval x = 0 := by
  have hΔp : 0 < Δ-1/2 := by linarith
  have hlp : 0 < (l:ℝ)+3/2 := by positivity
  have hcont : Continuous (fun y => leadingWeight Δ l y*wronskian p q y) := by
    unfold leadingWeight wronskian
    exact ((Real.continuous_rpow_const hlp.le).mul
      ((Real.continuous_rpow_const hΔp.le).comp (continuous_const.sub continuous_id))).mul
      ((p.derivative.differentiable.continuous.mul q.differentiable.continuous).sub
      (p.differentiable.continuous.mul q.derivative.differentiable.continuous))
  have hi : IntervalIntegrable (fun x=>weight Δ l x*p.eval x*q.eval x) volume 0 1 :=
    ((weight_integrable Δ l hΔ).mul_continuousOn p.differentiable.continuous.continuousOn).mul_continuousOn
      q.differentiable.continuous.continuousOn
  have hi' : IntervalIntegrable (fun x=>(eigen Δ l m-eigen Δ l n)*weight Δ l x*p.eval x*q.eval x)
      volume 0 1 := by
    convert hi.const_mul (eigen Δ l m-eigen Δ l n) using 1 <;> funext x <;> ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ) ≤ 1)
    hcont.continuousOn (fun x hx => weighted_wronskian Δ l n m p q hp hq hx.1 hx.2) hi'
  have h0 : leadingWeight Δ l 0 = 0 := by simp [leadingWeight, Real.zero_rpow hlp.ne']
  have h1 : leadingWeight Δ l 1 = 0 := by
    unfold leadingWeight
    rw [show (1:ℝ)-1=0 by norm_num,Real.zero_rpow hΔp.ne',mul_zero]
  rw [h0,h1,zero_mul,zero_mul,sub_self] at hFTC
  have heq : (fun x=>(eigen Δ l m-eigen Δ l n)*weight Δ l x*p.eval x*q.eval x) =
      fun x=>(eigen Δ l m-eigen Δ l n)*(weight Δ l x*p.eval x*q.eval x) := by funext x; ring
  rw [heq,intervalIntegral.integral_const_mul] at hFTC
  have he : eigen Δ l m-eigen Δ l n ≠ 0 := by
    unfold eigen
    have hmn : (m:ℝ) ≠ n := by exact_mod_cast hnm.symm
    intro h
    apply hmn
    have hfac : ((m:ℝ)-n)*((m:ℝ)+n+l+Δ)=0 := by linarith only [h]
    have hΔ0 : 0<Δ := by linarith
    have hsum : 0<(m:ℝ)+n+l+Δ := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum.ne')
  exact (mul_eq_zero.mp hFTC).resolve_left he

end
end AdS4CFT3.RadialOrthogonality
#print axioms AdS4CFT3.RadialOrthogonality.orthogonal
