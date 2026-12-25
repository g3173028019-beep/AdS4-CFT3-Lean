import AdS4CFT3.TwistedVacuumFreeze
/-! # Centered finite lattice and its exact quadratic comparison value
The optimal mesh follows from the coefficient of the original integrated
Bethe interaction. Both the full diagonal and the finite lattice variance
are retained. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
def centered (N i:ℕ):ℝ:=((N:ℝ)-1)/2-i
def refR {N:ℕ}(h:ℝ)(i:Fin N):ℝ:=h*centered N i
def refA {N:ℕ}(h η:ℝ)(i:Fin N):ℝ:=(1-η)*h*refR h i/(4*Real.pi)
theorem centered_moments (N:ℕ):(∑i∈range N,centered N i)=0 ∧
    (∑i∈range N,centered N i^2)=(N:ℝ)*((N:ℝ)^2-1)/12:=by
  induction N with
  | zero=>simp
  | succ N ih=>
    have shift (i:ℕ):centered (N+1) i=centered N i+1/2:=by unfold centered;push_cast;ring
    have z:centered (N+1) N= -(N:ℝ)/2:=by unfold centered;push_cast;ring
    constructor
    · rw [sum_range_succ,z];simp_rw [shift,sum_add_distrib,ih.1,sum_const,card_range,nsmul_eq_mul];ring
    · rw [sum_range_succ,z];have q(i:ℕ):centered (N+1) i^2=centered N i^2+centered N i+1/4:=by rw [shift];ring
      simp_rw [q,sum_add_distrib,ih.1,ih.2,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ];ring
theorem radius_bound {N:ℕ}{h:ℝ}(hp:0≤h)(i:Fin N):|refR h i|≤h*N/2:=by
  have b:(i:ℝ)+1≤N:=by exact_mod_cast i.isLt
  have lo:=Nat.cast_nonneg (α:=ℝ) (i:ℕ)
  have B:|centered N i|≤(N:ℝ)/2:=by unfold centered;apply abs_le.mpr;constructor <;>linarith
  unfold refR;rw [abs_mul,abs_of_nonneg hp];linarith [mul_le_mul_of_nonneg_left B hp]
theorem radius_variance {N:ℕ}(h:ℝ):(∑i:Fin N,refR h i^2)=h^2*(N:ℝ)*((N:ℝ)^2-1)/12:=by
  simp only [refR,mul_pow,←mul_sum];rw [Fin.sum_univ_eq_sum_range (fun i=>centered N i^2) N,(centered_moments N).2];ring
theorem radius_gap {N:ℕ}(h:ℝ)(i j:Fin N):orderedGap (refR h) i j=gridGap h i j:=by
  unfold orderedGap refR gridGap centered;split_ifs with e
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast e.le:(i:ℝ)≤(j:ℝ)))];ring
  · have q:j ≤ i:=le_of_not_gt e
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast q:(j:ℝ)≤(i:ℝ)))];ring
theorem rdiff {N:ℕ}{h:ℝ}(hp:0≤h)(i j:Fin N):|refR h j-refR h i|=gridGap h i j:=by
  have e:refR h j-refR h i= -((j:ℝ)-(i:ℝ))*h:=by unfold refR centered;ring
  rw [e,abs_mul,abs_neg,abs_of_nonneg hp];rfl
theorem angular_ref {N:ℕ}{h η:ℝ}(hp:0<h)(he:0<η)(he1:η≤1)(norm:(N:ℝ)*h^2=2*Real.pi^2):
    (∀i:Fin N,|refA h η i|≤((1-η)*(Real.pi/2))/2) ∧
    (∀i j:Fin N,|refA h η j-refA h η i|≤(1/(4*Real.pi))*h*gridGap h i j) ∧
    allowed (refA (N:=N) h η):=by
  have pos:0<4*Real.pi:=by positivity
  have b(i:Fin N): |refA h η i|≤((1-η)*(Real.pi/2))/2:=by
    simp only [refA,abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg (sub_nonneg.mpr he1),abs_of_pos Real.pi_pos,abs_of_pos (show (0:ℝ)<4 by norm_num)]
    apply (div_le_iff₀ pos).mpr
    calc
      _≤(1-η)*h*(h*N/2):=mul_le_mul_of_nonneg_left (radius_bound hp.le i) (by positivity)
      _=_:=by linear_combination ((1-η)/2)*norm
  refine ⟨b,?_,?_⟩
  · intro i j;have e:refA h η j-refA h η i=((1-η)*h/(4*Real.pi))*(refR h j-refR h i):=by unfold refA;ring
    rw [e,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤(1-η)*h/(4*Real.pi)),rdiff hp.le]
    apply mul_le_mul_of_nonneg_right _ (by unfold gridGap;positivity)
    apply (div_le_iff₀ pos).mpr;field_simp [Real.pi_ne_zero];nlinarith [mul_nonneg he.le hp.le]
  · intro i;have hb:=abs_le.mp (b i);constructor <;>nlinarith [hb.1,hb.2,mul_pos he Real.pi_pos]
theorem quadratic_comparison {N:ℕ}{h:ℝ}(hp:0<h)(norm:(N:ℝ)*h^2=2*Real.pi^2)(a:Fin N→ℝ)(ha:allowed a):
    (∑i:Fin N,(h*refR h i*a i+pairMass (2*a i)))≤(Real.pi^3/6)*N:=by
  have pt(i:Fin N):h*refR h i*a i+pairMass (2*a i)≤Real.pi^3/8+(h^2/(8*Real.pi))*refR h i^2:=by
    have inside:angle (2*a i):=⟨by linarith [(ha i).1],by linarith [(ha i).2]⟩
    rw [pair_mass_exact inside];field_simp [Real.pi_pos];nlinarith [sq_nonneg (h*refR h i-4*Real.pi*a i)]
  have p:=sum_le_sum (s:=univ) (fun i _=>pt i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at p
  rw [radius_variance] at p;rw [sum_add_distrib];apply p.trans
  have N0:=Nat.cast_nonneg (α:=ℝ) N
  have e:((N:ℝ)*h^2)^2=(2*Real.pi^2)^2:=congrArg (fun t:ℝ=>t^2) norm
  apply (mul_le_mul_iff_right₀ (show 0<96*Real.pi by positivity)).mp
  field_simp [Real.pi_ne_zero] <;>nlinarith [sq_nonneg (h^2),mul_nonneg N0 (sq_nonneg (h^2)),congrArg (fun t:ℝ=>t*N) e]
#print axioms quadratic_comparison
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

