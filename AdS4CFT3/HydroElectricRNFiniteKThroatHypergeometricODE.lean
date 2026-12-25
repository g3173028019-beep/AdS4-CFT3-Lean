import AdS4CFT3.HydroElectricRNFiniteKThroatHypergeometricCore
/-!
# Genuine Gauss ODE for the generic finite-temperature AdS₂ axial solution

The series derivatives are actual functions on |x|<1. Reindexing
their absolutely convergent sums proves the full Gauss equation of
the AdS₂ black-hole ingoing mode for every Re μ≥0. The recurrence
uses the true finite-k IR dimension, not a formal asymptotic expansion.
-/
noncomputable section
set_option maxHeartbeats 750000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatHypergeom

lemma first_weighted_sum (d:ℝ) {μ:ℂ} (M:0≤μ.re) (j:ℕ) {x:ℝ} (X:|x|<1):
    HasSum (fun n:ℕ=>(n:ℂ)*jet d μ j n*(x:ℂ)^n) ((x:ℂ)*series d μ (j+1) x):=by
  have A:=((series_summable d M (j+1) X).hasSum.mul_left (x:ℂ))
  have H:HasSum (fun n:ℕ=>((n+1:ℕ):ℂ)*jet d μ j (n+1)*(x:ℂ)^(n+1))
      ((x:ℂ)*series d μ (j+1) x):=by
    have e:(fun n:ℕ=>(x:ℂ)*(jet d μ (j+1) n*(x:ℂ)^n))=
        fun n:ℕ=>((n+1:ℕ):ℂ)*jet d μ j (n+1)*(x:ℂ)^(n+1):=by
      funext n;rw [jet,pow_succ];ring
    rw [e] at A;exact A
  apply (hasSum_nat_add_iff' 1).1
  simpa using H

lemma second_weighted_sum (d:ℝ) {μ:ℂ} (M:0≤μ.re) {x:ℝ} (X:|x|<1):
    HasSum (fun n:ℕ=>(n:ℂ)*((n:ℂ)-1)*jet d μ 0 n*(x:ℂ)^n)
      ((x:ℂ)^2*series d μ 2 x):=by
  have A:=((series_summable d M 2 X).hasSum.mul_left ((x:ℂ)^2))
  have H:HasSum (fun n:ℕ=>((n+2:ℕ):ℂ)*(((n+2:ℕ):ℂ)-1)*jet d μ 0 (n+2)*(x:ℂ)^(n+2))
      ((x:ℂ)^2*series d μ 2 x):=by
    have e:(fun n:ℕ=>(x:ℂ)^2*(jet d μ 2 n*(x:ℂ)^n))=
        fun n:ℕ=>((n+2:ℕ):ℂ)*(((n+2:ℕ):ℂ)-1)*jet d μ 0 (n+2)*(x:ℂ)^(n+2):=by
      funext n
      simp only [jet,Nat.cast_add,Nat.cast_one,pow_add]
      ring
    rw [e] at A;exact A
  apply (hasSum_nat_add_iff' 2).1
  simpa [Finset.sum_range_succ] using H

lemma exact_coeff_relation (d:ℝ) {μ:ℂ} (M:0≤μ.re) (n:ℕ):
    ((n:ℂ)+1+μ)*jet d μ 1 n=((n:ℂ)+(d:ℂ))*((n:ℂ)+(d:ℂ)+μ)*jet d μ 0 n:=by
  change ((n:ℂ)+1+μ)*(((n+1:ℕ):ℂ)*jet d μ 0 (n+1))=((n:ℂ)+(d:ℂ))*((n:ℂ)+(d:ℂ)+μ)*jet d μ 0 n
  rw [jet_step d M]
  unfold fac
  have P:=nat_one_ne n
  have Q:=μden_ne M 0 n;simp only [Nat.cast_zero,add_zero] at Q
  push_cast
  field_simp [P,Q] <;>ring

theorem actual_gauss_equation (d:ℝ) {μ:ℂ} (M:0≤μ.re) {x:ℝ} (X:|x|<1):
    (x:ℂ)*(1-(x:ℂ))*series d μ 2 x+
      (1+μ-(1+μ+2*(d:ℂ))*(x:ℂ))*series d μ 1 x-
      (d:ℂ)*((d:ℂ)+μ)*series d μ 0 x=0:=by
  have A:=first_weighted_sum d M 1 X
  have B:=second_weighted_sum d M X
  have C:=first_weighted_sum d M 0 X
  have D:=series_summable d M 1 X
  have E:=series_summable d M 0 X
  have P:HasSum (fun n:ℕ=>((n:ℂ)+1+μ)*jet d μ 1 n*(x:ℂ)^n)
      ((x:ℂ)*series d μ 2 x+(1+μ)*series d μ 1 x):=by
    have e:(fun n:ℕ=>(n:ℂ)*jet d μ 1 n*(x:ℂ)^n+(1+μ)*(jet d μ 1 n*(x:ℂ)^n))=
        fun n:ℕ=>((n:ℂ)+1+μ)*jet d μ 1 n*(x:ℂ)^n:=by funext n;ring
    rw [←e];exact A.add (D.hasSum.mul_left (1+μ))
  have Q:HasSum (fun n:ℕ=>((n:ℂ)+(d:ℂ))*((n:ℂ)+(d:ℂ)+μ)*jet d μ 0 n*(x:ℂ)^n)
      ((x:ℂ)^2*series d μ 2 x+(1+μ+2*(d:ℂ))*(x:ℂ)*series d μ 1 x+
        (d:ℂ)*((d:ℂ)+μ)*series d μ 0 x):=by
    have e:(fun n:ℕ=>(n:ℂ)*((n:ℂ)-1)*jet d μ 0 n*(x:ℂ)^n+
        (1+μ+2*(d:ℂ))*((n:ℂ)*jet d μ 0 n*(x:ℂ)^n)+(d:ℂ)*((d:ℂ)+μ)*(jet d μ 0 n*(x:ℂ)^n))=
        fun n:ℕ=>((n:ℂ)+(d:ℂ))*((n:ℂ)+(d:ℂ)+μ)*jet d μ 0 n*(x:ℂ)^n:=by funext n;ring
    rw [←e]
    convert (B.add (C.mul_left (1+μ+2*(d:ℂ)))).add (E.hasSum.mul_left ((d:ℂ)*((d:ℂ)+μ))) using 1
    simp only [series,mul_comm];ring
  have H:(fun n:ℕ=>((n:ℂ)+1+μ)*jet d μ 1 n*(x:ℂ)^n)=
      fun n:ℕ=>((n:ℂ)+(d:ℂ))*((n:ℂ)+(d:ℂ)+μ)*jet d μ 0 n*(x:ℂ)^n:=by
    funext n;rw [exact_coeff_relation d M n]
  rw [H] at P
  linear_combination (norm:=ring) P.unique Q

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatHypergeom
