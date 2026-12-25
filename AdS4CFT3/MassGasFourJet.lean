import AdS4CFT3.MassGasSinhc

/-! # Fourth derivatives of the actual normalized partition

Jet multiplication and inversion below follow from Mathlib's fourth-order
Leibniz rule. They neither assume individual derivatives nor treat a
formal Taylor truncation as an analytic equality. -/
noncomputable section
namespace AdS4CFT3.MassGas.Two
open Real

def coeff4 (u v:ℝ) : ℕ→ℝ
  | 0 => 1 | 2 => u | 4 => v | _ => 0

structure EvenJet4 (f:ℝ→ℝ) (u v:ℝ) : Prop where
  smooth : ContDiff ℝ 4 f
  ev : ∀ n:ℕ,n≤4→iteratedDeriv n f 0=coeff4 u v n

namespace EvenJet4
variable {f g:ℝ→ℝ} {a b c d:ℝ}
lemma at_order (h:EvenJet4 f a b) {n:ℕ} (hn:n≤4) : ContDiff ℝ n f := h.smooth.of_le (by exact_mod_cast hn)
lemma mul (hf:EvenJet4 f a b) (hg:EvenJet4 g c d) :
    EvenJet4 (fun x=>f x*g x) (a+c) (b+6*a*c+d) where
  smooth := hf.smooth.mul hg.smooth
  ev n hn := by
    rw [iteratedDeriv_fun_mul (hf.at_order hn).contDiffAt (hg.at_order hn).contDiffAt]
    interval_cases n <;> simp (disch:=decide) [Finset.sum_range_succ,Nat.choose,hf.ev,hg.ev,coeff4] <;> ring

lemma scale (hf:EvenJet4 f a b) (u:ℝ) :
    EvenJet4 (fun x=>f (u*x)) (u^2*a) (u^4*b) where
  smooth := hf.smooth.comp (contDiff_const.mul contDiff_id)
  ev n hn := by
    rw [iteratedDeriv_comp_const_mul (hf.at_order hn) u];simp only [mul_zero,hf.ev n hn]
    interval_cases n <;> norm_num [coeff4]

lemma inv (hf:EvenJet4 f a b) (hp:∀x,f x≠0) :
    EvenJet4 (fun x=>(f x)⁻¹) (-a) (6*a^2-b) := by
  let g (x:ℝ) := (f x)⁻¹
  have cg : ContDiff ℝ 4 g := hf.smooth.inv hp
  have hfg : (fun x=>f x*g x)=fun _=>1 := funext fun x=>mul_inv_cancel₀ (hp x)
  have hz (n:ℕ) (hn:n≤4) (hp':n≠0) :
      (0:ℝ)=∑i ∈ Finset.range (n+1), n.choose i*iteratedDeriv i f 0*iteratedDeriv (n-i) g 0 := by
    have h:=iteratedDeriv_fun_mul (x:=0) (hf.at_order hn).contDiffAt (cg.of_le (show (n:WithTop ℕ∞)≤4 by exact_mod_cast hn)).contDiffAt
    rw [hfg,iteratedDeriv_const,if_neg hp'] at h;exact h
  have g0 : iteratedDeriv 0 g 0=1 := by
    have h:=hf.ev 0 (by decide);rw [iteratedDeriv_zero] at h ⊢;change f 0=1 at h;simp [g,h]
  have g1 : iteratedDeriv 1 g 0=0 := by
    have h:=hz 1 (by decide) (by decide);simp (disch:=decide) [Finset.sum_range_succ,Nat.choose,hf.ev,coeff4,g0] at h;simpa only [iteratedDeriv_one] using h.symm
  have g2 : iteratedDeriv 2 g 0= -a := by
    have h:=hz 2 (by decide) (by decide);simp (disch:=decide) [Finset.sum_range_succ,Nat.choose,hf.ev,coeff4,g0,g1] at h;linarith
  have g3 : iteratedDeriv 3 g 0=0 := by
    have h:=hz 3 (by decide) (by decide);simp (disch:=decide) [Finset.sum_range_succ,Nat.choose,hf.ev,coeff4,g0,g1,g2] at h;linarith
  have g4 : iteratedDeriv 4 g 0=6*a^2-b := by
    have h:=hz 4 (by decide) (by decide);simp (disch:=decide) [Finset.sum_range_succ,Nat.choose,hf.ev,coeff4,g0,g1,g2,g3] at h;nlinarith
  refine ⟨cg,?_⟩;intro n hn;interval_cases n <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact g4
end EvenJet4

lemma cosh_jet : EvenJet4 cosh 1 1 := by
  refine ⟨contDiff_cosh,?_⟩;intro n hn;interval_cases n <;>
    norm_num [coeff4,iteratedDeriv_eq_iterate,Function.iterate_succ_apply',Real.deriv_cosh,Real.deriv_sinh]

lemma sinhc_jet : EvenJet4 sinhc (1/3) (1/5) := by
  have h4:=iteratedDeriv_fun_mul (n:=4) (x:=0) (f:=fun x:ℝ=>x) (g:=sinhc) contDiffAt_id sinhc_smooth.contDiffAt
  have h5:=iteratedDeriv_fun_mul (n:=5) (x:=0) (f:=fun x:ℝ=>x) (g:=sinhc) contDiffAt_id sinhc_smooth.contDiffAt
  rw [sinhc_factor] at h4 h5
  have S4 : iteratedDeriv 4 sinh 0=0 := by norm_num [iteratedDeriv_eq_iterate,Function.iterate_succ_apply',Real.deriv_cosh,Real.deriv_sinh]
  have S5 : iteratedDeriv 5 sinh 0=1 := by norm_num [iteratedDeriv_eq_iterate,Function.iterate_succ_apply',Real.deriv_cosh,Real.deriv_sinh]
  rw [S4] at h4;rw [S5] at h5
  norm_num [Finset.sum_range_succ,iteratedDeriv_fun_id_zero,Nat.choose] at h4 h5
  refine ⟨sinhc_smooth,?_⟩;intro n hn;interval_cases n
  · exact (iteratedDeriv_zero (f:=sinhc) ▸ sinhc_zero)
  · simpa [iteratedDeriv_one,coeff4] using sinhc_jets.1
  · change iteratedDeriv 2 sinhc 0=1/3
    have hh (f:ℝ→ℝ) : iteratedDeriv 2 f=deriv (deriv f) := by rw [show 2=1+(1:ℕ) by decide,iteratedDeriv_succ,iteratedDeriv_one]
    rw [hh];exact sinhc_jets.2
  · change iteratedDeriv 3 sinhc 0=0;linarith
  · change iteratedDeriv 4 sinhc 0=1/5;linarith

end AdS4CFT3.MassGas.Two
