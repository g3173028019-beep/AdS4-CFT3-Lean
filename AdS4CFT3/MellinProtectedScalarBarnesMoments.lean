import AdS4CFT3.MellinContactSphereActualBarnes
/-!
# Independent angular Barnes projection of the [0200] short scalar

The general-charge R422pp numerator in this representation contains
3y²−3y+2 rather than a constant. At V=1 the moment must be
calculated, not set to the [0040] value by a crossing assumption.
The shifted complex Gamma pairs are absolutely integrable.
-/
namespace AdS4CFT3.MellinProtectedScalarBarnesMoments
open Real MeasureTheory FourierTransform
open scoped FourierTransform
open MellinContactSphereBetaTriangle (Profile pair vertical ft_cont)
open MellinContactDoubleFourier (phase)
noncomputable section
abbrev P:=MellinContactSphereActualBarnes.actual

theorem four {a c b d:ℝ} (ha:0<a) (hc:0<c) (hb:0<b) (hd:0<d):
    (∫ξ,pair a c ξ*pair b d ξ)=
      ((Gamma (a+c)*Gamma (b+d)*Gamma (b+c)*Gamma (d+a)/Gamma (b+c+(d+a)):ℝ):ℂ):=by
  have F:=MellinContactDoubleFourier.translated (𝓕 (P.h a c)) (P.h b d)
    (ft_cont _ (P.integ ha hc)) (P.cont _ _) (P.freqInt ha hc) (P.integ hb hd) 0
  simp only [add_zero,phase,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] at F
  simp_rw [P.twice ha hc,P.add] at F
  rw [P.euler (by positivity) (by positivity)] at F
  simp_rw [P.vertical_pair ha hc,P.vertical_pair hb hd]
  have E (x:ℝ):((Gamma (a+c):ℂ)*𝓕 (P.h a c) x)*((Gamma (b+d):ℂ)*𝓕 (P.h b d) x)=
    ((Gamma (a+c):ℂ)*Gamma (b+d))*(𝓕 (P.h a c) x*𝓕 (P.h b d) x):=by ring
  simp_rw [E,integral_const_mul,F]
  push_cast;ring

theorem four_abs {a c b d:ℝ} (ha:0<a) (hc:0<c) (hb:0<b) (hd:0<d):
    Integrable (fun ξ=>pair a c ξ*pair b d ξ):=by
  have Ac:Continuous (pair a c):=by
    rw [show pair a c=(fun x=>(Gamma (a+c):ℂ)*𝓕 (P.h a c) x) from funext (P.vertical_pair ha hc)]
    exact continuous_const.mul (ft_cont _ (P.integ ha hc))
  have Bc:Continuous (pair b d):=by
    rw [show pair b d=(fun x=>(Gamma (b+d):ℂ)*𝓕 (P.h b d) x) from funext (P.vertical_pair hb hd)]
    exact continuous_const.mul (ft_cont _ (P.integ hb hd))
  have I:Integrable (pair a c):=by
    rw [show pair a c=(fun x=>(Gamma (a+c):ℂ)*𝓕 (P.h a c) x) from funext (P.vertical_pair ha hc)]
    exact (P.freqInt ha hc).const_mul _
  apply (I.norm.mul_const (‖(Gamma (b+d):ℂ)‖*(∫v,‖P.h b d v‖))).mono' (Ac.mul Bc).aestronglyMeasurable
  filter_upwards with z
  change ‖pair a c z*pair b d z‖≤_
  rw [norm_mul,P.vertical_pair hb hd,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)) (norm_nonneg _)

def shifted (n:ℕ) (ξ:ℝ):ℂ:=pair (1/2+n) (1/2) ξ*pair (1/2) (1/2) ξ
def y (ξ:ℝ):ℂ:=(1/2:ℂ)+((-2*π*ξ:ℝ):ℂ)*Complex.I
def weight (y:ℂ):ℂ:=3*y^2-3*y+2

theorem shifted_abs (n:ℕ):Integrable (shifted n):=
  four_abs (by positivity) (by norm_num) (by norm_num) (by norm_num)

/-- All angular factorial moments on the scalar contour, not merely
the first readings used by this degree-two insertion. -/
theorem shifted_value (n:ℕ):(∫z,shifted n z)=((n.factorial:ℝ)/((n:ℝ)+1):ℝ):=by
  unfold shifted
  rw [four (by positivity) (by norm_num) (by norm_num) (by norm_num)]
  have A:(1/2+(n:ℝ))+(1/2)=n+1:=by ring
  have B:(1/2:ℝ)+1/2=1:=by norm_num
  have C:(1/2:ℝ)+(1/2+n)=(n:ℝ)+1:=by ring
  rw [A,B,C,add_comm 1 ((n:ℝ)+1),Gamma_add_one (s:=(n:ℝ)+1) (by positivity),
    Gamma_nat_eq_factorial,Gamma_one]
  push_cast
  have nz:((n.factorial:ℝ):ℂ)≠0:=by exact_mod_cast n.factorial_ne_zero
  field_simp <;> ring

theorem polynomial (ξ:ℝ):weight (y ξ)*shifted 0 ξ=
    3*shifted 2 ξ-6*shifted 1 ξ+2*shifted 0 ξ:=by
  have h₀:(y ξ).re=1/2:=by simp [y,Complex.add_re,Complex.mul_re]
  have n₀:y ξ≠0:=by intro H;rw [H,Complex.zero_re] at h₀;norm_num at h₀
  have n₁:y ξ+1≠0:=by intro H;have R:=congrArg Complex.re H;simp [h₀] at R;norm_num at R
  let c:ℂ:=Complex.Gamma ((1/2:ℂ)+((-(-2*π*ξ):ℝ):ℂ)*Complex.I)
  have A (n:ℕ):shifted n ξ=Complex.Gamma (y ξ+n)*c*(Complex.Gamma (y ξ)*c):=by
    unfold shifted pair vertical y c
    push_cast;ring_nf
  rw [A,A,A]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero]
  rw [show y ξ+2=y ξ+1+1 by ring,Complex.Gamma_add_one _ n₁,Complex.Gamma_add_one _ n₀]
  unfold weight;ring

theorem local_weight :
    Integrable (fun x=>weight (y x)*shifted 0 x) ∧
      (∫x,weight (y x)*shifted 0 x)=1:=by
  simp_rw [polynomial]
  have A:Integrable (fun x=>3*shifted 2 x):=(shifted_abs 2).const_mul _
  have B:Integrable (fun x=>6*shifted 1 x):=(shifted_abs 1).const_mul _
  have C:Integrable (fun x=>2*shifted 0 x):=(shifted_abs 0).const_mul _
  refine ⟨(A.sub B).add C,?_⟩
  rw [integral_add (f:=fun x=>3*shifted 2 x-6*shifted 1 x) (g:=fun x=>2*shifted 0 x) (A.sub B) C,
    integral_sub (f:=fun x=>3*shifted 2 x) (g:=fun x=>6*shifted 1 x) A B]
  simp_rw [integral_const_mul,shifted_value]
  norm_num

#print axioms shifted_value
#print axioms local_weight
end
end AdS4CFT3.MellinProtectedScalarBarnesMoments
