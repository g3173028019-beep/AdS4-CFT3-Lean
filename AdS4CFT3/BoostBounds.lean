import AdS4CFT3.OneParticleUnitary

/-! # Noncompact conformal generators on the actual positive Hilbert core
The bounds here are for the independently constructed CFT Shapovalov
metric; the K and P are the differential and multiplication operators
previously intertwined with geometric AdS boosts. -/
namespace AdS4CFT3.BoostBounds
open MvPolynomial CartesianHarmonics BoundaryFischer BallGenerators BallPBW BallJacobi JacobiNorm
open HilbertPackets
open scoped InnerProductSpace BigOperators
noncomputable section

def P (d : Dimension) (i : Fin 3) : Module.End ℂ (Boundary d) := SingletonAction.PE i
def K (d : Dimension) (i : Fin 3) : Module.End ℂ (Boundary d) := SingletonAction.KE (d.val : ℂ) i
abbrev Hom (d : Dimension) (k : ℕ) (p : Boundary d) := (p:CPoly).IsHomogeneous k

theorem Padj (d : Dimension) (i : Fin 3) (p q : Boundary d) :
  inner ℂ (P d i p) q=inner ℂ p (K d i q) := CanonicalShapovalov.mom_adj _ i p q

theorem Kadj (d : Dimension) (i : Fin 3) (p q : Boundary d) :
  inner ℂ (K d i p) q=inner ℂ p (P d i q) := CanonicalShapovalov.K_adj _ i p q

theorem Pdeg (d : Dimension) (i : Fin 3) {k : ℕ} {p : Boundary d} (hp : Hom d k p) :
    Hom d (k+1) (P d i p) := by
  let q : CPoly := p
  have hq : q.IsHomogeneous k := hp
  change ((X i:CPoly)*q).IsHomogeneous (k+1)
  simpa only [Nat.add_comm 1 k] using (isHomogeneous_X ℂ i).mul hq

private theorem asConstant {p : CPoly} (hp : p.IsHomogeneous 0) : p=C (p.coeff 0) := by
  rw [←homogeneousComponent_zero,homogeneousComponent_eq_self hp]

theorem Kdeg (d : Dimension) (i : Fin 3) {k : ℕ} {p : Boundary d} (hp : Hom d (k+1) p) :
    Hom d k (K d i p) := by
  cases k with
  | succ k => exact TraceShapovalov.K_hom (d.val:ℂ) i hp
  | zero =>
    change (bdK _ i p).IsHomogeneous 0
    have hD (j : Fin 3) : (pderiv j (p:CPoly)).IsHomogeneous 0 := by simpa using (hp.pderiv (i:=j))
    have hDD (j : Fin 3) : pderiv j (pderiv j (p:CPoly))=0 := by
      rw [asConstant (hD j),pderiv_C]
    have hL : BallEquation.lap p=0 := by
      change (∑ j : Fin 3,pderiv j (pderiv j (p:CPoly)))=0
      simp only [hDD,Finset.sum_const_zero]
    rw [TraceShapovalov.K_hom_eq _ i hp,hL,mul_zero,sub_zero]
    exact (hD i).C_mul _

theorem Kdeg0 (d : Dimension) (i : Fin 3) {p : Boundary d} (hp : Hom d 0 p) : K d i p=0 := by
  change bdK _ i (p:CPoly)=0
  rw [asConstant hp,CanonicalShapovalov.Kzero]

theorem comm (d : Dimension) (i : Fin 3) {k : ℕ} {p : Boundary d} (hp : Hom d k p) :
    K d i (P d i p)=P d i (K d i p)+(((2*(d.val+k):ℝ):ℂ) • p) := by
  let q : CPoly := p
  change bdK (d.val:ℂ) i ((X i:CPoly)*q)=(X i:CPoly)*bdK (d.val:ℂ) i q+(((2*(d.val+k):ℝ):ℂ) • q)
  have hq : q.IsHomogeneous k := hp
  rw [bdK_X,CanonicalShapovalov.Jself,if_pos rfl,mul_zero,sub_zero,bdD,TraceShapovalov.E_hom hq,←C_mul']
  push_cast;simp only [map_mul,map_add,map_ofNat];ring

theorem gap (d : Dimension) (i : Fin 3) {k : ℕ} {p : Boundary d} (hp : Hom d k p) :
    ‖P d i p‖^2=‖K d i p‖^2+2*(d.val+k)*‖p‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),Padj,comm d i hp,inner_add_right,←Kadj,inner_smul_right]
  have h (x y : ℂ) (r : ℝ) : RCLike.re (x+(r:ℂ)*y)=RCLike.re x+r*RCLike.re y := by
    change (x+(r:ℂ)*y).re=x.re+r*y.re
    simp [Complex.add_re,Complex.mul_re]
  rw [h,←norm_sq_eq_re_inner (𝕜:=ℂ),←norm_sq_eq_re_inner (𝕜:=ℂ)]

/-- Sharp grade-to-grade coefficient for the positive discrete series of the axis subgroup. -/
def b (d : Dimension) : ℕ → ℝ
  | 0 => 0
  | k+1 => Real.sqrt (((k:ℝ)+1)*(2*d.val+k))

theorem bpos (d : Dimension) (k : ℕ) : 0≤b d k := by cases k <;> simp [b,Real.sqrt_nonneg]
theorem bsucc (d : Dimension) (k : ℕ) :
    b d (k+1)^2=(((k:ℝ)+1)*(2*d.val+k)) := by
  rw [b,Real.sq_sqrt];have := d.property; positivity

theorem bstep (d : Dimension) (k : ℕ) : b d (k+1)^2=b d k^2+2*(d.val+k) := by
  cases k with
  | zero => rw [bsucc];simp [b]
  | succ k => rw [bsucc,bsucc];push_cast;ring

theorem b_le (d : Dimension) (k : ℕ) : b d (k+1)≤2*d.val+k+1 := by
  have h := bsucc d k;have hd := d.property; have hk : 0≤(k:ℝ) := by positivity
  have ha : 0≤2*d.val+k+1 := by linarith
  have hprod : ((k:ℝ)+1)*(2*d.val+k)≤(2*d.val+k+1)*(2*d.val+k+1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) ha
  nlinarith [bpos d (k+1)]
theorem bmono (d : Dimension) (k : ℕ) : b d k≤b d (k+1) := by
  have h:=bstep d k;have hd:=d.property;have hk : 0≤(k:ℝ) := by positivity
  nlinarith [bpos d k,bpos d (k+1)]

private theorem estimateP (d : Dimension) (i : Fin 3) {k : ℕ} {p : Boundary d} (hp : Hom d k p)
    (hb : ‖K d i p‖≤b d k*‖p‖) : ‖P d i p‖≤b d (k+1)*‖p‖ := by
  have hs:=sq_le_sq' (by linarith [norm_nonneg (K d i p),mul_nonneg (bpos d k) (norm_nonneg p)] : -(b d k*‖p‖)≤‖K d i p‖) hb
  have h : ‖P d i p‖^2≤(b d (k+1)*‖p‖)^2 := by
    rw [gap d i hp,mul_pow,bstep]
    nlinarith [show ‖K d i p‖^2≤b d k^2*‖p‖^2 by simpa only [mul_pow] using hs]
  nlinarith [norm_nonneg (P d i p),mul_nonneg (bpos d (k+1)) (norm_nonneg p)]

/-- P†=K and [K_i,P_i]=2D imply explicit linear, not quadratic, energy bounds. -/
theorem energy_estimate (d : Dimension) (i : Fin 3) (k : ℕ) (p : Boundary d) (hp : Hom d k p) :
    ‖K d i p‖≤b d k*‖p‖ ∧ ‖P d i p‖≤b d (k+1)*‖p‖ := by
  have lower : ‖K d i p‖≤b d k*‖p‖ := by
    induction k generalizing p with
    | zero => rw [Kdeg0 d i hp];simp [b]
    | succ k ih =>
      let q := K d i p
      have hdeg : Hom d k q := Kdeg d i hp
      have hP := estimateP d i hdeg (ih q hdeg)
      have hCS := re_inner_le_norm (𝕜:=ℂ) (P d i q) p
      rw [Padj] at hCS
      change (inner ℂ q q).re≤_ at hCS
      have hqq : (inner ℂ q q).re=‖q‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) q).symm
      rw [hqq] at hCS
      have hfinal := hCS.trans (mul_le_mul_of_nonneg_right hP (norm_nonneg p))
      change ‖q‖≤_
      by_cases hn : ‖q‖=0
      · rw [hn];exact mul_nonneg (bpos _ _) (norm_nonneg _)
      · have hpos : 0<‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hn)
        apply (le_of_mul_le_mul_left (a:=‖q‖) _ hpos)
        nlinarith only [hfinal]
  exact ⟨lower,estimateP d i hp lower⟩

#print axioms energy_estimate
end
end AdS4CFT3.BoostBounds
