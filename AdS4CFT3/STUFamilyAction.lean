import AdS4CFT3.STUFamily
import AdS4CFT3.STURegulatedDictionary
/-! # Generic alternate quantization of the nonlinear STU filling
All exact momentum counterterms are retained at the cutoff. Its finite
Legendre transform is derived for any complex scalar triple with regular
real product; it is not imported as a gravitational free-energy formula. -/
noncomputable section
namespace AdS4CFT3.STU
open Real Filter Set
open scoped Topology
def mom (p:ℝ) (v w:Triple) : Triple := fun i=>(cof (scal v (A p)) i-scal w (B p) i)/16
def boundaryCharge (p:ℝ) (v:Triple) : Triple := fun i=>(scal v (A p) i-scal (dual v) (A p) i)/8
def regulated (p:ℝ) (v:Triple) (q:ℝ):ℂ := ((cutoff p ((rad q)^2):ℝ):ℂ)-
  (∑i,(scal v (A p) i+scal (dual v) (A p) i)*(Pfull p p v (dual v) i q+
    Pfull p (-p^2) (dual v) v i q))/2
def alternate (p:ℝ) (v:Triple) : ℂ := ((1-p)/(1+p):ℝ)-
  (∑i,(scal v (A p) i+scal (dual v) (A p) i)*(mom p v (dual v) i+mom p (dual v) v i))/2
lemma full_mom {p:ℝ} (hp:-1<p) (e:ℝ) (v w:Triple) (i:Fin 3) :
    Tendsto (Pfull p e v w i) (𝓝[>] 0) (𝓝 (mom p v w i)) := by
  obtain ⟨hN,hU,hA⟩:=momentum_coeff_limit hp
  have h0:Tendsto (Pcut p v w i) (𝓝[>] 0) (𝓝 (mom p v w i)):=by
    have hh:Tendsto (Pcut p v w i) (𝓝[>] 0) (𝓝 (((1/16:ℝ):ℂ)*(w i*((-B p:ℝ):ℂ)+cof v i*(((A p:ℝ):ℂ)^2)))):=hA.ofReal.mul ((hN.ofReal.const_mul (w i)).add ((hU.ofReal.pow 2).const_mul (cof v i)))
    convert hh using 2;unfold mom;rw [cof_scal];unfold scal;push_cast;ring
  have h:=pole_correction hp e
  have H:=hA.ofReal.mul (((hU.mul h.1).ofReal.const_mul (w i)).add (((hU.pow 2).mul h.2).ofReal.const_mul (cof v i)))
  have hH:Tendsto (fun q:ℝ=>Pfull p e v w i q-Pcut p v w i q) (𝓝[>] 0) (𝓝 0):=by
    simpa [Pfull,mul_div_assoc] using H
  simpa using hH.add h0
lemma family_regulated {p:ℝ} (hp:-1<p) (hn:p≤0) (v:Triple) :
    Tendsto (regulated p v) (𝓝[>] 0) (𝓝 (alternate p v)) := by
  have hd:=((dirichlet_limit hp hn).comp radial_collar).ofReal
  have hs:=tendsto_finsetSum Finset.univ (fun i _=>((full_mom hp p v (dual v) i).add
    (full_mom hp (-p^2) (dual v) v i)).const_mul (scal v (A p) i+scal (dual v) (A p) i))
  exact hd.sub (hs.div_const 2)
lemma family_momentum_sum {p:ℝ} (hp:-1<p) {v:Triple} (h:tri v=(p:ℂ)) (i:Fin 3) :
    mom p v (dual v) i + mom p (dual v) v i=boundaryCharge p v i := by
  have H:=coefficients_relation hp
  have h1:=congrArg Complex.ofReal H.1;have h2:=congrArg Complex.ofReal H.2
  push_cast at h1 h2
  unfold mom boundaryCharge
  rw [cof_scal,cof_scal,(dual_rel v i).2.2,(dual_rel v i).2.1,h];unfold scal
  linear_combination (v i/16)*h1+(dual v i/16)*h2
theorem family_action {p:ℝ} (hp:-1<p) {v:Triple} (h:tri v=(p:ℂ)) :
    alternate p v=(∏i:Fin 3,(1-v i^2))/(1+(p:ℂ))^2 := by
  have hr:1+p≠0:=by linarith
  have hc:1+(p:ℂ)≠0:=by exact_mod_cast hr
  have e(i:Fin 3):(scal v (A p) i+scal (dual v) (A p) i)*boundaryCharge p v i=
      ((A p:ℂ)^2/8)*(v i^2-dual v i^2) := by unfold boundaryCharge scal;ring
  unfold alternate;simp_rw [family_momentum_sum hp h,e,←Finset.mul_sum]
  rw [Fin.sum_univ_three,Fin.prod_univ_three]
  simp only [dual,cof,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  unfold A;push_cast;field_simp [hc];rw [←h];unfold tri;norm_num [Fin.isValue,Matrix.cons_val,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
end AdS4CFT3.STU
