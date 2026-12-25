import AdS4CFT3.MellinMixedKKJointSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Charge-resolved 11D Einstein/contact interference angular moments

In critical massless two-body kinematics the s-, t-, u-channel product
in the Einstein side supplies 1/(1-v²) after the common invariants
cancel. This is the actual angular weight on S⁹, not a spherically
uniform effective contact vertex.  The compact moment problem therefore
distinguishes the differential bulk cuts even after total normalization. -/
namespace AdS4CFT3.MellinMixedKKAngularMoments
open Real MeasureTheory Filter Set Metric MellinKKPhaseSphere MellinMixedKKJointSphere
open scoped Topology
noncomputable section
theorem hn (d j:ℕ)(s:S9):0≤h d j s:=by
  unfold h;rw [pow_mul,pow_mul];positivity
theorem mn (d j:ℕ):0≤M d j:=integral_nonneg (hn d j)
theorem hi (d j:ℕ):Integrable (h d j) Ω:=by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  unfold h x v;fun_prop
theorem vle (s:S9):v s^2≤1:=by
  have t:=WithLp.prod_norm_sq_eq_of_L2 s.val
  rw [mem_sphere_zero_iff_norm.mp s.property,EuclideanSpace.real_norm_sq_eq s.val.snd,
    Fin.sum_univ_three] at t
  unfold v;nlinarith [sq_nonneg (s.val.snd 1),sq_nonneg (s.val.snd 2),sq_nonneg ‖s.val.fst‖]
def tail (d j:ℕ):ℝ:=M d j*((j:ℝ)+d+4)/((d:ℝ)+7/2)
theorem telescope (d j:ℕ):tail d j-tail d (j+1)=M d j:=by
  unfold tail;push_cast;field_simp (disch:=positivity)
  linear_combination -2*step d j
theorem bound (d j:ℕ):M d j*((j:ℝ)+1)*(j+2)≤2*M d 0:=by
  induction j with
  | zero=>norm_num;ring_nf;exact le_rfl
  | succ j ih=>
    have a:M d (j+1)*((j:ℝ)+3)≤M d j*(j+1):=calc
      _≤M d (j+1)*((j:ℝ)+d+5):=mul_le_mul_of_nonneg_left (by have :=Nat.cast_nonneg (α:=ℝ) d;linarith) (mn ..)
      _=M d j*(j+1/2):=step d j
      _≤_:=mul_le_mul_of_nonneg_left (by linarith) (mn ..)
    have b:=mul_le_mul_of_nonneg_right a (show 0≤(j:ℝ)+2 by positivity)
    push_cast;nlinarith
theorem vanish (d:ℕ):Tendsto (tail d) atTop (𝓝 0):=by
  apply squeeze_zero (fun j=>by unfold tail;have :=mn d j;positivity)
      (g:=fun j:ℕ=>(2*M d 0*((d:ℝ)+4)/((d:ℝ)+7/2))/((j:ℝ)+2))
  · intro j
    have z:((j:ℝ)+d+4)≤((d:ℝ)+4)*(j+1):=by nlinarith [Nat.cast_nonneg (α:=ℝ) j,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) j)]
    have a:=mul_le_mul_of_nonneg_left z (mn d j)
    have b:=mul_le_mul_of_nonneg_right a (show 0≤(j:ℝ)+2 by positivity)
    have c:=mul_le_mul_of_nonneg_right (bound d j) (show 0≤(d:ℝ)+4 by positivity)
    unfold tail;apply (le_div_iff₀ (by positivity)).2
    rw [div_mul_eq_mul_div];apply (div_le_div_iff_of_pos_right (by positivity)).2
    linarith only [b,c]
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
theorem rows (d:ℕ):HasSum (M d) (tail d 0):=by
  apply (hasSum_iff_tendsto_nat_of_nonneg (mn d) _).2
  have val (N:ℕ):∑j ∈ Finset.range N,M d j=tail d 0-tail d N:=by
    induction N with
    | zero=>simp
    | succ n ih=>rw [Finset.sum_range_succ,ih,←telescope d n];ring
  simp_rw [val];simpa only [sub_zero] using (tendsto_const_nhds.sub (vanish d))
def W (d:ℕ):ℝ:=∫s:S9,x s^(2*d)/(1-v s^2) ∂Ω
theorem resolvent (d:ℕ)(s:S9):(∑' j,h d j s)=x s^(2*d)/(1-v s^2):=by
  simp only [h,pow_mul,tsum_mul_left];rw [div_eq_mul_inv]
  by_cases q:v s^2=1
  · simp [q]
  · rw [tsum_geometric_of_lt_one (sq_nonneg _) (lt_of_le_of_ne (vle s) q)]
theorem moments (d:ℕ):W d=mass d*((d:ℝ)+4)/((d:ℝ)+7/2):=by
  have sm:Summable fun j=>∫s:S9,‖h d j s‖ ∂Ω:=by
    simp only [Real.norm_eq_abs,abs_of_nonneg (hn d _ _)];exact (rows d).summable
  have v:=hasSum_integral_of_summable_integral_norm (hi d) sm
  simp_rw [resolvent] at v
  have eq:(tail d 0)=W d:=(rows d).unique v
  simpa only [tail,base,Nat.cast_zero,zero_add] using eq.symm
theorem not_contact:W 0=8/7*mass 0 ∧ W 1/W 0=49/72 ∧ mass 1/mass 0=7/10:=by
  have e:=all_moments 1
  norm_num only [Nat.cast_one] at e
  rw [show (6:ℝ)=5+1 by norm_num,show (9/2:ℝ)=7/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_add_one (by norm_num)] at e
  have g:Gamma (5:ℝ)*Gamma (7/2)≠0:=mul_ne_zero (Gamma_pos_of_pos (by norm_num)).ne' (Gamma_pos_of_pos (by norm_num)).ne'
  have m:mass 1=7/10*mass 0:=by apply (mul_right_cancel₀ g);linear_combination e/5
  have z:=MellinKKPhaseDictionary.mass_pos.ne'
  rw [moments,moments,m];push_cast
  constructor
  · norm_num;ring
  · constructor <;>field_simp [z] <;>ring
#print axioms moments
#print axioms not_contact
end
end AdS4CFT3.MellinMixedKKAngularMoments
