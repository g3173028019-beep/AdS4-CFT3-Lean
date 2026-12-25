import AdS4CFT3.AngularNormDictionary

/-! # Full finite-mode sesquilinear Gram comparison
Checks the off-diagonal KG current and the radial-quantization Gram
form for any two trace harmonics, and extends the identity to arbitrary
finite linear combinations. -/
namespace AdS4CFT3.FullGram
open CartesianHarmonics BoundaryFischer BallGenerators BallEquation BallPBW TraceShapovalov RadialNormDictionary
open AngularNormDictionary JacobiNorm BallJacobi SphereHilbertCasimir GlobalSpectrum RadialOrthogonality MvPolynomial MeasureTheory Set
open scoped BigOperators
noncomputable section

def Hermitian (B : Form) : Prop := ∀ p q : CPoly,star (B p q)=B q p

theorem reverse_adj {Δ : ℝ} {B : Form} (ha : Adjoint Δ B) (hh : Hermitian B) (i : Fin 3) (p q : CPoly) :
    B (bdK (Δ:ℂ) i p) q=B p (X i*q) := by
  rw [←hh q (bdK _ _ _),←ha i q p,hh]

private theorem Dcomm (Δ : ℂ) (p : CPoly) :
    C (2:ℂ)*bdD Δ p=bdK Δ 0 (X 0*p)-X 0*bdK Δ 0 p := by
  rw [map_ofNat,bdK_X];simp [J,AngularCasimir.planeRotation]

theorem energy_adjoint {Δ : ℝ} {B : Form} (ha : Adjoint Δ B) (hh : Hermitian B) (p q : CPoly) :
    B (bdD (Δ:ℂ) p) q=B p (bdD (Δ:ℂ) q) := by
  have h : B (C (2:ℂ)*bdD (Δ:ℂ) p) q=B p (C (2:ℂ)*bdD (Δ:ℂ) q) := by
    rw [Dcomm,Dcomm,map_sub,LinearMap.sub_apply,map_sub,reverse_adj ha hh,ha,ha,reverse_adj ha hh]
  rw [C_mul',C_mul',map_smulₛₗ,map_smul] at h
  simp only [LinearMap.smul_apply,smul_eq_mul,map_ofNat] at h
  exact mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) h

theorem degree_orth {Δ : ℝ} {B : Form} (ha : Adjoint Δ B) (hh : Hermitian B)
    {d e : ℕ} (hne : d≠e) {p q : CPoly} (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous e) : B p q=0 := by
  have h := energy_adjoint ha hh p q
  have hd (f : CPoly) (k : ℕ) (hf : f.IsHomogeneous k) : bdD (Δ:ℂ) f=C ((Δ:ℂ)+k)*f := by
    rw [bdD,E_hom hf,map_add];ring
  rw [hd p d hp,hd q e hq,C_mul',C_mul',map_smulₛₗ,map_smul] at h
  simp only [LinearMap.smul_apply,smul_eq_mul,map_add,Complex.conj_ofReal,map_natCast] at h
  have hf : ((d:ℂ)-e)*B p q=0 := by linear_combination h
  have he : (d:ℂ)≠e := by exact_mod_cast hne
  exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr he)

theorem Ksq_harmonic (Δ : ℂ) (l : ℕ) (p : CPoly) (hp : p.IsHomogeneous l) (hz : lap p=0) :
    Ksq Δ p=0 := by
  have hconst (q : CPoly) (hc : q.IsHomogeneous 0) (i : Fin 3) : bdK Δ i q=0 := by
    have h : q=C (q.coeff 0) := by simpa using (homogeneousComponent_eq_self hc).symm
    rw [h];simp [bdK,E,AngularCasimir.flatLaplacian]
  cases l with
  | zero =>
    unfold Ksq;simp_rw [hconst p hp];simp [bdK,E,AngularCasimir.flatLaplacian]
  | succ l =>
    cases l with
    | zero =>
      have hi (i : Fin 3) : bdK Δ i (bdK Δ i p)=0 := by
        rw [K_hom_eq Δ i hp,hz,mul_zero,sub_zero,K_C,hconst _ (by simpa using hp.pderiv (i:=i)),mul_zero]
      simp [Ksq,hi]
    | succ l => rw [Ksq_hom Δ l p hp,hz];simp [lap,AngularCasimir.flatLaplacian]

theorem overlower (Δ : ℝ) (l m s : ℕ) (hs : m<s) (q : CPoly) (hq : q.IsHomogeneous l) (hz : lap q=0) :
    ((Ksq (Δ:ℂ))^[s]) (radius^m*q)=0 := by
  obtain ⟨t,ht⟩ : ∃ t,s=t+(m+1) := ⟨s-(m+1),by omega⟩
  rw [ht,Function.iterate_add_apply,Function.iterate_succ_apply',trace_power Δ l m q hq hz,Ksq_C,Ksq_harmonic _ l q hq hz,mul_zero]
  have hf : Function.IsFixedPt (Ksq (Δ:ℂ)) 0 := by simp [Function.IsFixedPt,Ksq,bdK,E,AngularCasimir.flatLaplacian]
  exact hf.iterate t

theorem radial_orth {Δ : ℝ} {B : Form} (ha : Adjoint Δ B) (hh : Hermitian B) (l n m s : ℕ)
    (hne : n≠s) (p q : CPoly) (hp : p.IsHomogeneous l) (hq : q.IsHomogeneous m) (h0 : lap p=0) (h1 : lap q=0) :
    B (radius^n*p) (radius^s*q)=0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [←hh,adjoint_trace_pow ha,overlower Δ l n s h p hp h0,map_zero,star_zero]
  · rw [adjoint_trace_pow ha,overlower Δ m s n h q hq h1,map_zero]

theorem spin_orth (l m : ℕ) (hne : l≠m) (p q : CPoly)
    (hp : p.IsHomogeneous l) (hq : q.IsHomogeneous m) (h0 : lap p=0) (h1 : lap q=0) :
    pair p q=0 := by
  have h : (l:ℝ)*(l+1)≠(m:ℝ)*(m+1) := by
    intro he
    have hfac : ((l:ℝ)-m)*((l:ℝ)+m+1)=0 := by linarith only [he]
    have ht : (l:ℝ)+m+1≠0 := by positivity
    exact hne (by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right ht))
  apply eigen_orthogonal p q ((l:ℝ)*(l+1)) ((m:ℝ)*(m+1)) h
  · simpa only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,←C_mul'] using angular_eigen hp h0
  · simpa only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,←C_mul'] using angular_eigen hq h1

def crossWeight (Δ : ℝ) (l m : ℕ) (x : ℝ) := x^(((l:ℝ)+m)/2+1/2)*(1-x)^(Δ-3/2)
def crossPoly (Δ : ℝ) (l n m s : ℕ) (x : ℝ) :=
  crossWeight Δ l m x*(hyperPoly Δ l n).eval x*(hyperPoly Δ m s).eval x

theorem cross_integrable {Δ : ℝ} (hΔ : 1/2<Δ) (l n m s : ℕ) :
    IntervalIntegrable (crossPoly Δ l n m s) volume 0 1 := by
  have hc : Continuous (fun x : ℝ => x^(((l:ℝ)+m)/2)) := Real.continuous_rpow_const (by positivity)
  have hi : IntervalIntegrable (crossWeight Δ l m) volume 0 1 := by
    apply ((weight_integrable Δ 0 hΔ).mul_continuousOn hc.continuousOn).congr_uIoo
    intro x hx
    rw [uIoo_of_lt (by norm_num : (0:ℝ)<1)] at hx
    change weight Δ 0 x*x^(((l:ℝ)+m)/2)=crossWeight Δ l m x
    unfold weight crossWeight
    rw [Real.rpow_add hx.1 (((l:ℝ)+m)/2) (1/2)]
    simp only [Nat.cast_zero,zero_add];ring
  exact (hi.mul_continuousOn (hyperPoly Δ l n).differentiable.continuous.continuousOn).mul_continuousOn
    (hyperPoly Δ m s).differentiable.continuous.continuousOn

/-- Actual mixed positive-frequency KG current on a constant-t slice.
The one-half is the radial change-of-variables Jacobian; the two
frequencies come from time differentiating the two waves. -/
def mixed (Δ : ℝ) (l n m s : ℕ) (p q : CPoly) : ℂ :=
    ((((Δ+freq l n)+(Δ+freq m s))/2*amp Δ l n*amp Δ m s*
      (∫ x in (0:ℝ)..1,crossPoly Δ l n m s x):ℝ):ℂ)*pair p q

theorem cross_same (Δ : ℝ) (l : ℕ) (x : ℝ) : crossWeight Δ l l x=weight Δ l x := by
  unfold crossWeight weight;rw [show ((l:ℝ)+l)/2=l by ring]

theorem mixed_diag (Δ : ℝ) (l n : ℕ) (p q : CPoly) : mixed Δ l n l n p q=(kg Δ l n:ℂ)*pair p q := by
  rw [mixed,kg_integral]
  have he : (∫ x in (0:ℝ)..1,crossPoly Δ l n l n x)=JNorm Δ l n := by
    unfold JNorm
    apply intervalIntegral.integral_congr;intro x hx;dsimp only [crossPoly];rw [cross_same];ring
  rw [he];congr 2;ring

theorem mixed_radial_orth {Δ : ℝ} (hΔ : 1/2<Δ) (l n s : ℕ) (hne : n≠s) (p q : CPoly) :
    mixed Δ l n l s p q=0 := by
  have hi : (∫ x in (0:ℝ)..1,crossPoly Δ l n l s x)=0 := by
    simpa only [crossPoly,cross_same] using orthogonal Δ l n s hΔ hne _ _ (hyper_ode Δ l n) (hyper_ode Δ l s)
  simp [mixed,hi]

/-- Full mixed Gram comparison with the same vacuum calibration, even
for different radial, spin, energy, and magnetic labels. -/
theorem all_pair {Δ : ℝ} (hΔ : 1/2<Δ) {B : Form} (ha : Adjoint Δ B) (hh : Hermitian B)
    (l n m s : ℕ) (p q : CPoly)
    (hp : p.IsHomogeneous l) (hq : q.IsHomogeneous m) (h0 : lap p=0) (h1 : lap q=0) :
    ((kg Δ 0 0:ℂ)*pair (1:CPoly) 1)*B (radius^n*p) (radius^s*q)=
      mixed Δ l n m s p q*B 1 1 := by
  by_cases el : l=m
  · subst m
    by_cases en : n=s
    · subst s;rw [mixed_diag];exact mode_pair hΔ ha l n p q hp hq h0 h1
    · rw [radial_orth ha hh l n l s en p q hp hq h0 h1,mixed_radial_orth hΔ l n s en];ring
  · have hmix : mixed Δ l n m s p q=0 := by rw [mixed,spin_orth l m el p q hp hq h0 h1,mul_zero]
    by_cases en : n=s
    · subst s
      have hdeg : 2*n+l≠2*n+m := by omega
      rw [degree_orth ha hh hdeg ((Singleton.radius_homogeneous.pow n).mul hp) ((Singleton.radius_homogeneous.pow n).mul hq),hmix];ring
    · rw [radial_orth ha hh l n m s en p q hp hq h0 h1,hmix];ring


structure ModeSeed where
  l : ℕ
  n : ℕ
  h : CPoly
  homogeneous : h.IsHomogeneous l
  harmonic : lap h=0

def src (a : ModeSeed) : CPoly := radius^a.n*a.h
def kernel (Δ : ℝ) (a b : ModeSeed) := mixed Δ a.l a.n b.l b.n a.h b.h

/-- Equality of the full finite Gram matrices, not an assertion only
about norms of basis elements. -/
theorem finite_gram {Δ : ℝ} (hΔ : 1/2<Δ) {B : Form} (ha : Adjoint Δ B) (hh : Hermitian B)
    {ι κ : Type*} (s : Finset ι) (t : Finset κ) (u : ι→ModeSeed) (v : κ→ModeSeed)
    (a : ι→ℂ) (b : κ→ℂ) :
    ((kg Δ 0 0:ℂ)*pair (1:CPoly) 1)*
      B (∑ i∈s, a i • src (u i)) (∑ j∈t,b j • src (v j))=
      (∑ i∈s,∑ j∈t,star (a i)*b j*kernel Δ (u i) (v j))*B 1 1 := by
  simp only [map_sum,LinearMap.sum_apply,map_smulₛₗ,LinearMap.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s:=t) (t:=s)]
  simp only [RingHom.id_apply,starRingEnd_apply]
  apply Finset.sum_congr rfl;intro i hi
  apply Finset.sum_congr rfl;intro j hj
  unfold src kernel
  linear_combination (star (a i))*(b j) *
    all_pair hΔ ha hh (u i).l (u i).n (v j).l (v j).n _ _ (u i).homogeneous (v j).homogeneous
      (u i).harmonic (v j).harmonic

#print axioms finite_gram

#print axioms all_pair
end
end AdS4CFT3.FullGram

