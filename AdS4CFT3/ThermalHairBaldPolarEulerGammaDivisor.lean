import AdS4CFT3.ThermalHairBaldPolarEulerWindow
import AdS4CFT3.ThermalGammaPole

/-!
# Exact poles of the compact longitudinal response coefficient

At λ>0 the shifted Gamma factors in the denominator cannot cancel a
pole from either numerator: the real part of the branch split has
absolute value strictly below a half. Distinct branches have simple
poles; at λ=1/4 the two coincide and produce a genuine second-order
Laurent term. Punctured limits, not Lean's totalized Gamma values at
its poles, implement both statements. This describes a meromorphic
readout; it does not assert existence or nonexistence of hidden sectors.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
open AdS4CFT3.Scalar.Thermal Complex Set Filter
open scoped Topology

def plusArgument (δ z : ℂ) :=(z+1/2+δ)/2
def poleAt (n : ℕ) (δ : ℂ) := -2*(n:ℂ)-1/2-δ
def gammaWave (δ z : ℂ) :=
  Gamma (plusArgument δ z)*Gamma (plusArgument (-δ) z)/
    (Gamma (plusArgument δ z+1/2)*Gamma (plusArgument (-δ) z+1/2))
def contactsPole (w : ℂ) := ∃n : ℕ,w= -(n:ℂ)

theorem quotient_branch (lam : ℝ) (z : ℂ) : ratio lam z=gammaWave (rootShift lam) z :=by
  dsimp [ratio,gammaWave,a,b,plusArgument];rw [sub_eq_add_neg]

theorem branch_symmetry (δ z : ℂ) : gammaWave (-δ) z=gammaWave δ z :=by
  dsimp [gammaWave];rw [neg_neg];ring

theorem plus_pole_iff (n : ℕ) (δ z : ℂ) :
    plusArgument δ z= -(n:ℂ) ↔ z=poleAt n δ :=by
  dsimp [plusArgument,poleAt]
  constructor
  · intro j;linear_combination (norm:=ring) 2*j
  · intro j;linear_combination (norm:=ring) j/2

theorem affine_centers (n : ℕ) (δ : ℂ) :
    plusArgument δ (poleAt n δ)= -(n:ℂ) ∧ plusArgument (-δ) (poleAt n δ)= -(n:ℂ)-δ :=by
  dsimp [plusArgument,poleAt];constructor <;> ring

theorem separated_numerator {δ : ℂ} (small : |δ.re|<1/2) (nonzero : δ≠0) (n : ℕ):
    ¬contactsPole (-(n:ℂ)-δ) :=by
  rintro ⟨m,j⟩
  by_cases e : n=m
  · subst m;apply nonzero;linear_combination (norm:=ring) -j
  · have h:=congrArg Complex.re j
    simp only [Complex.sub_re,Complex.neg_re,Complex.natCast_re] at h
    obtain ⟨lo,hi⟩:=abs_lt.mp small
    rcases lt_or_gt_of_ne e with lt|gt
    · have q:(n:ℝ)+1≤(m:ℝ):=by exact_mod_cast Nat.succ_le_of_lt lt
      linarith
    · have q:(m:ℝ)+1≤(n:ℝ):=by exact_mod_cast Nat.succ_le_of_lt gt
      linarith

theorem shifted_no_pole {δ : ℂ} (small : |δ.re|<1/2) (n : ℕ) :
    ¬contactsPole (-(n:ℂ)-δ+1/2) :=by
  rintro ⟨m,j⟩
  have h:=congrArg Complex.re j
  simp only [Complex.add_re,Complex.sub_re,Complex.neg_re,Complex.natCast_re,Complex.div_ofNat_re,Complex.one_re] at h
  obtain ⟨lo,hi⟩:=abs_lt.mp small
  rcases le_or_gt n m with le|gt
  · have q:(n:ℝ)≤(m:ℝ):=by exact_mod_cast le
    linarith
  · have q:(m:ℝ)+1≤(n:ℝ):=by exact_mod_cast Nat.succ_le_of_lt gt
    linarith

theorem shifted_boundaries {δ : ℂ} (small : |δ.re|<1/2) (n : ℕ) :
    ¬contactsPole (plusArgument δ (poleAt n δ)+1/2) ∧
    ¬contactsPole (plusArgument (-δ) (poleAt n δ)+1/2) :=by
  rw [(affine_centers n δ).1,(affine_centers n δ).2]
  exact ⟨by simpa using shifted_no_pole (δ:=0) (by norm_num) n,shifted_no_pole small n⟩

theorem analytic_affine (δ z : ℂ) : AnalyticAt ℂ (plusArgument δ) z :=by
  unfold plusArgument;fun_prop

theorem analytic_Gamma_at {w : ℂ} (regular : ¬contactsPole w) : AnalyticAt ℂ Gamma w :=by
  have g:Gamma w≠0:=Gamma_ne_zero (fun n e=>regular ⟨n,e⟩)
  have j:AnalyticAt ℂ (fun s : ℂ=>(Gamma s)⁻¹) w:=Complex.differentiable_one_div_Gamma.analyticAt _
  simpa only [Pi.inv_def,inv_inv] using j.inv (inv_ne_zero g)

theorem quotient_regular {δ z : ℂ} (p : ¬contactsPole (plusArgument δ z)) (m : ¬contactsPole (plusArgument (-δ) z)) :
    AnalyticAt ℂ (gammaWave δ) z :=by
  have A:AnalyticAt ℂ (fun w : ℂ=>(Gamma w)⁻¹) (plusArgument δ z+1/2):=Complex.differentiable_one_div_Gamma.analyticAt _
  have B:AnalyticAt ℂ (fun w : ℂ=>(Gamma w)⁻¹) (plusArgument (-δ) z+1/2):=Complex.differentiable_one_div_Gamma.analyticAt _
  have J:=((analytic_Gamma_at p).comp (analytic_affine δ z)).mul ((analytic_Gamma_at m).comp (analytic_affine (-δ) z))
  have affine (q : ℂ):AnalyticAt ℂ (fun w=>plusArgument q w+1/2) z:=by unfold plusArgument;fun_prop
  have D:=(A.comp_of_eq (affine δ) rfl).mul (B.comp_of_eq (affine (-δ)) rfl)
  have k : gammaWave δ=fun w=>Gamma (plusArgument δ w)*Gamma (plusArgument (-δ) w)*
      ((Gamma (plusArgument δ w+1/2))⁻¹*(Gamma (plusArgument (-δ) w+1/2))⁻¹):=by
    funext w;rw [gammaWave,div_eq_mul_inv,mul_inv_rev];ac_rfl
  rw [k];exact J.mul D

theorem regular_off_tower {δ z : ℂ} (h : ∀n : ℕ,z≠poleAt n δ ∧ z≠poleAt n (-δ)) :
    AnalyticAt ℂ (gammaWave δ) z :=by
  apply quotient_regular
  · rintro ⟨n,e⟩;exact (h n).1 ((plus_pole_iff n δ z).mp e)
  · rintro ⟨n,e⟩;exact (h n).2 ((plus_pole_iff n (-δ) z).mp e)

theorem Gamma_limits {δ z : ℂ} (p : ¬contactsPole (plusArgument δ z)) :
    Tendsto (fun w=>Gamma (plusArgument δ w)) (𝓝[≠]z) (𝓝 (Gamma (plusArgument δ z))) ∧
    Gamma (plusArgument δ z)≠0 :=by
  exact ⟨((analytic_Gamma_at p).continuousAt.comp (analytic_affine δ z).continuousAt).continuousWithinAt.tendsto,
    Gamma_ne_zero (fun n e=>p ⟨n,e⟩)⟩

theorem shifted_limits {δ z : ℂ} (p : ¬contactsPole (plusArgument δ z+1/2)) :
    Tendsto (fun w=>Gamma (plusArgument δ w+1/2)) (𝓝[≠]z) (𝓝 (Gamma (plusArgument δ z+1/2))) ∧
    Gamma (plusArgument δ z+1/2)≠0 :=by
  have k:AnalyticAt ℂ (fun w=>plusArgument δ w+1/2) z:=by unfold plusArgument;fun_prop
  exact ⟨((analytic_Gamma_at p).comp_of_eq k rfl).continuousAt.continuousWithinAt.tendsto,
    Gamma_ne_zero (fun n e=>p ⟨n,e⟩)⟩

theorem leading_Gamma (n : ℕ) (δ : ℂ) :
    Tendsto (fun w=>(w-poleAt n δ)*Gamma (plusArgument δ w)) (𝓝[≠]poleAt n δ) (𝓝 (2*gammaResidue n)) :=by
  have j:=gamma_affine_pole n (P:=poleAt n δ) (k:=(1/2:ℂ)) (by norm_num) (plusArgument δ)
    (fun w=>by dsimp [plusArgument,poleAt];ring)
  rwa [show gammaResidue n/(1/2)=2*gammaResidue n by ring] at j

theorem simple_quotient {δ : ℂ} (small : |δ.re|<1/2) (ne : δ≠0) (n : ℕ) :
    ∃c : ℂ,c≠0 ∧ Tendsto (fun w=>(w-poleAt n δ)*gammaWave δ w) (𝓝[≠]poleAt n δ) (𝓝 c) :=by
  have b:¬contactsPole (plusArgument (-δ) (poleAt n δ)):=by rw [(affine_centers n δ).2];exact separated_numerator small ne n
  obtain ⟨u,v⟩:=shifted_boundaries small n
  obtain ⟨T,tn⟩:=Gamma_limits b
  obtain ⟨U,un⟩:=shifted_limits u
  obtain ⟨V,vn⟩:=shifted_limits v
  refine ⟨_,div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (gammaResidue_ne n)) tn) (mul_ne_zero un vn),
    (((leading_Gamma n δ).mul T).div (U.mul V) (mul_ne_zero un vn)).congr' ?_⟩
  filter_upwards with z;dsimp [gammaWave];ring

theorem double_quotient (n : ℕ) :
    ∃c : ℂ,c≠0 ∧ Tendsto (fun w=>(w-poleAt n 0)^2*gammaWave 0 w) (𝓝[≠]poleAt n 0) (𝓝 c) :=by
  have p:¬contactsPole (plusArgument 0 (poleAt n 0)+1/2):=(shifted_boundaries (δ:=0) (by norm_num) n).1
  obtain ⟨U,un⟩:=shifted_limits p
  refine ⟨_,div_ne_zero (pow_ne_zero 2 (mul_ne_zero (by norm_num) (gammaResidue_ne n))) (pow_ne_zero 2 un),
    (((leading_Gamma n 0).pow 2).div (U.pow 2) (pow_ne_zero 2 un)).congr' ?_⟩
  filter_upwards with z;dsimp [gammaWave];rw [neg_zero];ring

#print axioms regular_off_tower
#print axioms simple_quotient
#print axioms double_quotient
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
