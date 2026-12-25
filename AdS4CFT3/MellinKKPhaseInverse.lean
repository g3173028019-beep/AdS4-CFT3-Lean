import AdS4CFT3.MellinKKCasimir
/-! # The finite physical KK measure is reconstructible from S⁹ moments

Only m+1 moments are needed for the m+1 physical intermediate charges.
The 2s-th Casimir factorial polynomial vanishes at every lower charge
and is strictly positive on its own charge. Together with the exact
curved momentum sum rule, this allows backwards substitution, not a
continuum limit or a fit. The reconstruction concerns R⁴|R⁴ cut weights,
not individual CFT-dilatation eigenvalues or D⁶R⁴ Wilson coefficients. -/
namespace AdS4CFT3.MellinKKPhaseInverse
open Finset Real MellinKKCasimir MellinKKPhaseSphere
noncomputable section
def moment (r:ℕ):ℝ:=mass r/mass 0
theorem gamma (r:ℕ):(R r:ℝ)*Gamma ((r:ℝ)+5)*Gamma (7/2)=Gamma 5*Gamma ((r:ℝ)+7/2):=by
  induction r with
  | zero=>norm_num [R]
  | succ r ih=>
    rw [R];push_cast
    rw [show (r:ℝ)+1+5=(r+5)+1 by ring,Gamma_add_one (by positivity),
      show (r:ℝ)+1+7/2=(r+7/2)+1 by ring,Gamma_add_one (by positivity)]
    have a:(2*(r:ℝ)+7)/(2*r+10)*(r+5)=r+7/2:=by field_simp [show 2*(r:ℝ)+10≠0 by positivity];ring
    calc
      _=((2*(r:ℝ)+7)/(2*r+10)*(r+5))*((R r:ℝ)*Gamma ((r:ℝ)+5)*Gamma (7/2)):=by ring
      _=_:=by rw [a,ih];ring
theorem sphere_eq (r:ℕ):moment r=(R r:ℝ):=by
  unfold moment;apply (div_eq_iff MellinKKPhaseDictionary.mass_pos.ne').2
  apply mul_right_cancel₀ (b:=Gamma ((r:ℝ)+5)*Gamma (7/2))
    (mul_ne_zero (Gamma_pos_of_pos (by positivity)).ne' (Gamma_pos_of_pos (by norm_num)).ne')
  have v:=all_moments r
  linear_combination v-mass 0*gamma r
def rate (m b:ℕ):ℝ:=(MellinEvenKKConvolution.measure m b:ℝ)/(MellinEvenKKConvolution.weight m:ℝ)
def C (s b:ℕ):ℝ:=steps 6 (L b:ℝ) (2*s)
def rhs (m s:ℕ):ℝ:=moment (2*s)*steps 9 (T m:ℝ) (2*s)
theorem inputs (m s:ℕ):∑b:Fin (m+1),rate m b*C s b=rhs m s:=by
  unfold rate C rhs;rw [sphere_eq]
  have h:=weighted m (2*s)
  simp_rw [direct,steps_cast] at h;push_cast at h
  have w:0<(MellinEvenKKConvolution.weight m:ℝ):=by unfold MellinEvenKKConvolution.weight;push_cast;positivity
  rw [←Fin.sum_univ_eq_sum_range] at h
  rw [steps_cast] at h
  simp_rw [div_mul_eq_mul_div,←sum_div]
  apply (div_eq_iff w.ne').2
  unfold MellinKKPhaseFold.w at h;linear_combination h
theorem product {K:Type*}[CommRing K](gap r:ℕ)(v:K):
    steps gap v r=∏i∈range r,(v-(i:K)*(i+gap)):=by
  induction r with
  | zero=>simp [steps]
  | succ r ih=>rw [steps,ih,prod_range_succ]
theorem zero (s b:ℕ)(h:b<s):C s b=0:=by
  unfold C;rw [product];apply Finset.prod_eq_zero (mem_range.mpr (show 2*b<2*s by omega))
  unfold L;push_cast;ring
theorem diag (s:ℕ):0<C s s:=by
  unfold C;rw [product];apply prod_pos;intro i hi;have e:i<2*s:=mem_range.mp hi
  have e':(i:ℝ)<2*(s:ℝ):=by exact_mod_cast e
  unfold L;push_cast
  rw [show 2*(s:ℝ)*(2*s+6)-i*(i+6)=(2*s-i)*(2*s+i+6) by ring]
  exact mul_pos (sub_pos.mpr e') (by positivity)
def Matches (m:ℕ)(v:Fin (m+1)→ℝ):Prop:=∀s:Fin (m+1),∑b,v b*C s b=rhs m s
/-- Uniqueness among *all real* rows, even signed ones, so positivity
or a specific Gamma-shaped ansatz is not a hidden input to this inversion. -/
theorem reconstruct (m:ℕ)(v:Fin (m+1)→ℝ)(h:Matches m v)(b:Fin (m+1)):v b=rate m b:=by
  suffices ∀n:ℕ,∀b:Fin (m+1),m-b.val=n→v b=rate m b from this _ b rfl
  intro n;induction n using Nat.strong_induction_on with
  | ind n ih=>
    intro t ht
    have e: (∑b:Fin (m+1),(v b-rate m b)*C t b)=0:=by
      simp only [sub_mul,sum_sub_distrib,h t,inputs,sub_self]
    rw [sum_eq_single t] at e
    · exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (diag t).ne')
    · intro i _ hit
      by_cases k:i.val<t.val
      · rw [zero _ _ k,mul_zero]
      · have ne:i.val≠t.val:=fun q=>hit (Fin.ext q)
        rw [ih (m-i.val) (by have :=i.isLt;have :=t.isLt;omega) i rfl,sub_self,zero_mul]
    · simp
theorem top (m:ℕ):rate m m=rhs m m/C m m:=by
  have e:=inputs m m;rw [sum_eq_single (Fin.last m)] at e
  · apply (eq_div_iff (diag m).ne').2;exact e
  · intro i _ hi;rw [zero _ _ (by have h:i.val≠m:=fun t=>hi (Fin.ext t);have q:=i.isLt;omega),mul_zero]
  · simp
#print axioms reconstruct
end
end AdS4CFT3.MellinKKPhaseInverse
