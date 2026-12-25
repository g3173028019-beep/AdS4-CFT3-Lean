import AdS4CFT3.ThermalFrobenius
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Laurent coefficients needed for Lorentzian hyperbolic black-hole poles.
We use punctured limits, not the totalized value of Gamma at a pole. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Filter Set
open scoped Topology
noncomputable section

def gammaResidue (n : ℕ) : ℂ := (-1 : ℂ)^n / (n.factorial : ℂ)

theorem gammaResidue_ne (n:ℕ) : gammaResidue n ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Exact nonzero Laurent coefficient at every Gamma pole. -/
theorem gamma_residue (n:ℕ) : Tendsto (fun z:ℂ=>(z+(n:ℂ))*Complex.Gamma z)
    (𝓝[≠] (-(n:ℂ))) (𝓝 (gammaResidue n)) := by
  induction n with
  | zero => simpa [gammaResidue] using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ n ih =>
    set P:ℂ:= -((n+1:ℕ):ℂ) with hP
    have P0:P≠0:=by rw[hP];exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have Pt:P+1= -(n:ℂ):=by simp [hP]
    have F: Tendsto (fun z:ℂ=>z+1) (𝓝[≠]P) (𝓝[≠] (-(n:ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · rw [←Pt]; exact (continuous_add_const (1:ℂ)).continuousAt.continuousWithinAt.tendsto
      · filter_upwards [self_mem_nhdsWithin] with z hz
        change z≠P at hz; change z+1≠ -(n:ℂ);rw [←Pt];exact fun h=>hz (add_right_cancel h)
    have Z:Tendsto (fun z:ℂ=>z) (𝓝[≠]P) (𝓝 P):=nhdsWithin_le_nhds
    have Q:=((ih.comp F).div Z P0)
    have V:gammaResidue n/P=gammaResidue (n+1):=by
      have hn:(n:ℂ)+1≠0:=n.cast_add_one_ne_zero
      have hf:(n.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      unfold gammaResidue;rw[hP,Nat.factorial_succ,pow_succ];push_cast;field_simp [hf,hn] <;> ring
    rw [←V]; apply Q.congr'
    filter_upwards [nhdsWithin_le_nhds (s:={P}ᶜ) (compl_singleton_mem_nhds P0)] with z hz
    have h:z≠0:=hz; change (z+1+(n:ℂ))*Complex.Gamma (z+1)/z=(z+((n+1:ℕ):ℂ))*Complex.Gamma z;rw [Complex.Gamma_add_one z h];push_cast;field_simp[h] <;> ring

/-- Affine frequency pullback of the actual Gamma Laurent coefficient. -/
theorem gamma_affine_pole (n:ℕ) {P k:ℂ}(hk:k≠0)(w:ℂ→ℂ)
    (hw:∀z,w z+(n:ℂ)=k*(z-P)):
    Tendsto (fun z:ℂ=>(z-P)*Complex.Gamma (w z)) (𝓝[≠] P) (𝓝 (gammaResidue n/k)) := by
  have E: w=fun z=>k*(z-P)-(n:ℂ):=funext fun z=>(eq_sub_iff_add_eq.mpr (hw z))
  have At:w P= -(n:ℂ):=by rw[E];simp
  have W:Tendsto w (𝓝[≠]P) (𝓝[≠] (-(n:ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw[←At];apply ContinuousAt.continuousWithinAt;rw[E];fun_prop
    · filter_upwards[self_mem_nhdsWithin] with z hz
      change z≠P at hz;change w z≠ -(n:ℂ);intro h
      have T:=hw z;rw[h,neg_add_cancel] at T
      exact (mul_ne_zero hk (sub_ne_zero.mpr hz)) T.symm
  have T:=((gamma_residue n).comp W).div_const k
  apply T.congr';filter_upwards with z;dsimp only[Function.comp_apply];rw[hw];field_simp[hk]

#print axioms gamma_affine_pole
end
end AdS4CFT3.Scalar.Thermal
