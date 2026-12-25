import AdS4CFT3.DistantDiskFLMScalarHypergeometricSeries

/-!
# The massive scalar AdS₄ Gauss equation as an identity of actual sums

For each real Δ>1/2, the normalized Gauss series solves the radial
equation on the entire open invariant interval |w|<1. No analytic
continuation or formal derivative is used.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

theorem first_weighted_sum {d : ℝ} (D : 1/2<d) (j:ℕ) {w:ℝ} (W:|w|<1):
    HasSum (fun n:ℕ=>(n:ℝ)*seriesJet d j n*w^n) (w*hyperSeries d (j+1) w):=by
  have A:=((series_summable D (j+1) W).hasSum.mul_left w)
  have H:HasSum (fun n:ℕ=>((n+1:ℕ):ℝ)*seriesJet d j (n+1)*w^(n+1))
      (w*hyperSeries d (j+1) w):=by
    have E:(fun n:ℕ=>w*(seriesJet d (j+1) n*w^n))=
        fun n:ℕ=>((n+1:ℕ):ℝ)*seriesJet d j (n+1)*w^(n+1):=by
      funext n;rw [seriesJet,pow_succ];ring
    rw [E] at A;exact A
  apply (hasSum_nat_add_iff' 1).1
  simpa using H

theorem second_weighted_sum {d : ℝ} (D:1/2<d) {w:ℝ} (W:|w|<1):
    HasSum (fun n:ℕ=>(n:ℝ)*((n:ℝ)-1)*seriesJet d 0 n*w^n)
      (w^2*hyperSeries d 2 w):=by
  have A:=((series_summable D 2 W).hasSum.mul_left (w^2))
  have H:HasSum (fun n:ℕ=>((n+2:ℕ):ℝ)*(((n+2:ℕ):ℝ)-1)*seriesJet d 0 (n+2)*w^(n+2))
      (w^2*hyperSeries d 2 w):=by
    have E:(fun n:ℕ=>w^2*(seriesJet d 2 n*w^n))=
        fun n:ℕ=>((n+2:ℕ):ℝ)*(((n+2:ℕ):ℝ)-1)*seriesJet d 0 (n+2)*w^(n+2):=by
      funext n
      simp only [seriesJet,Nat.cast_add,Nat.cast_one,pow_add]
      ring
    rw [E] at A;exact A
  apply (hasSum_nat_add_iff' 2).1
  simpa [Finset.sum_range_succ] using H

theorem exact_coeff_relation {d : ℝ} (D : 1/2<d) (n:ℕ):
    ((n:ℝ)+hyperC d)*seriesJet d 1 n=
      ((n:ℝ)+hyperA d)*((n:ℝ)+hyperB d)*seriesJet d 0 n:=by
  change ((n:ℝ)+hyperC d)*(((n+1:ℕ):ℝ)*seriesJet d 0 (n+1))=_
  rw [jet_step D]
  unfold step
  obtain ⟨_,_,C⟩:=hyper_params_pos D
  have P:(0:ℝ)<1+n:=by positivity
  have Q:0<hyperC d+n:=by positivity
  push_cast; field_simp [P.ne',Q.ne'] <;>ring

theorem actual_gauss_equation {d : ℝ} (D : 1/2<d) {w:ℝ} (W:|w|<1):
    w*(1-w)*hyperSeries d 2 w+
      (hyperC d-(1+hyperA d+hyperB d)*w)*hyperSeries d 1 w-
      hyperA d*hyperB d*hyperSeries d 0 w=0:=by
  have A:=first_weighted_sum D 1 W
  have B:=second_weighted_sum D W
  have C:=first_weighted_sum D 0 W
  have H1:=series_summable D 1 W
  have H0:=series_summable D 0 W
  have P:HasSum (fun n:ℕ=>((n:ℝ)+hyperC d)*seriesJet d 1 n*w^n)
      (w*hyperSeries d 2 w+hyperC d*hyperSeries d 1 w):=by
    have E:(fun n:ℕ=>(n:ℝ)*seriesJet d 1 n*w^n+hyperC d*(seriesJet d 1 n*w^n))=
        fun n:ℕ=>((n:ℝ)+hyperC d)*seriesJet d 1 n*w^n:=by funext n;ring
    rw [←E];exact A.add (H1.hasSum.mul_left _)
  have Q:HasSum (fun n:ℕ=>((n:ℝ)+hyperA d)*((n:ℝ)+hyperB d)*seriesJet d 0 n*w^n)
      (w^2*hyperSeries d 2 w+(1+hyperA d+hyperB d)*w*hyperSeries d 1 w+
        hyperA d*hyperB d*hyperSeries d 0 w):=by
    have E:(fun n:ℕ=>(n:ℝ)*((n:ℝ)-1)*seriesJet d 0 n*w^n+
        (1+hyperA d+hyperB d)*((n:ℝ)*seriesJet d 0 n*w^n)+
        hyperA d*hyperB d*(seriesJet d 0 n*w^n))=
        fun n:ℕ=>((n:ℝ)+hyperA d)*((n:ℝ)+hyperB d)*seriesJet d 0 n*w^n:=by funext n;ring
    rw [←E]
    convert (B.add (C.mul_left (1+hyperA d+hyperB d))).add (H0.hasSum.mul_left (hyperA d*hyperB d)) using 1
    unfold hyperSeries;ring
  have E:(fun n:ℕ=>((n:ℝ)+hyperC d)*seriesJet d 1 n*w^n)=
      fun n:ℕ=>((n:ℝ)+hyperA d)*((n:ℝ)+hyperB d)*seriesJet d 0 n*w^n:=by
    funext n;rw [exact_coeff_relation D n]
  rw [E] at P
  linear_combination (norm:=ring) P.unique Q

#print axioms actual_gauss_equation
end AdS4CFT3.DistantDiskFLM.ScalarGreen
