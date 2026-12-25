import AdS4CFT3.BarnesFirst
import AdS4CFT3.MellinGamma
/-! # The genuine crossed-exchange Mellin–Barnes moment equals −π
Choose t/2=1/4+i y in each crossed channel's own variable. Then Re t<1,
so all its dynamical poles are on the correct side. A single line through
t=u=1 would be pinched and would not justify this computation. -/
namespace AdS4CFT3.MellinExchangeMoment
open Real MeasureTheory Filter BarnesProfile BarnesAsym BarnesFirst MellinScalarTower
noncomputable section
def line (y:ℝ):ℂ:=2*z (1/4) y
def K₀:=P (1/4) (1/4) (3/4) (3/4)
def K₁:=P (1/4+1) (1/4) (3/4) (3/4)
def K₂:=P (1/4+1+1) (1/4) (3/4) (3/4)
def X:=P (1/4) (1/4) (3/4) (1/4)
theorem line_re (v:ℝ):(line v).re=1/2:=by norm_num [line,z,Complex.add_re,Complex.mul_re]
theorem plus (a v:ℝ) (ha:0<a):G (a+1) v=z a v*G a v:=by
  have h:z a v≠0:=by intro e;have H:=congrArg Complex.re e;simp [z,Complex.add_re,Complex.mul_re] at H;linarith
  unfold G;rw [show z (a+1) v=z a v+1 by unfold z;push_cast;ring,Complex.Gamma_add_one _ h]
theorem kernel (v:ℝ):Complex.Gamma (1-line v/2)^2*Complex.Gamma (line v/2)^2=K₀ v:=by
  have hd:1-line v/2=z (3/4) (-v):=by unfold line z;push_cast;ring
  have hn:line v/2=z (1/4) v:=by unfold line;ring
  rw [hd,hn];unfold K₀ P G;ring
theorem shifted (v:ℝ):K₁ v=z (1/4) v*K₀ v ∧ K₂ v=(z (1/4) v+1)*z (1/4) v*K₀ v:=by
  unfold K₀ K₁ K₂ P
  rw [plus _ _ (show 0<(1/4:ℝ)+1 by norm_num),plus _ _ (show 0<(1/4:ℝ) by norm_num),
    show z (1/4+1) v=z (1/4) v+1 by unfold z;push_cast;ring];constructor <;>ring
theorem master_product (v:ℝ):K₀ v*F (line v)= -(sqrt π:ℂ)/2*X v:=by
  have hd:1-line v/2=z (3/4) (-v):=by unfold line z;push_cast;ring
  have hn:(1-line v)/2=z (1/4) (-v):=by unfold line z;push_cast;ring
  have hg : G (3/4) (-v)≠0:=Complex.Gamma_ne_zero_of_re_pos (by norm_num [z,Complex.add_re,Complex.mul_re])
  rw [MellinGamma.complex (by rw [line_re];norm_num),MellinGamma.master,hd,hn]
  change K₀ v*(-(sqrt π:ℂ)/2*G (1/4) (-v)/G (3/4) (-v))=_
  unfold K₀ X P;field_simp [hg] <;>ring

theorem basic : B K₀=1 ∧ B K₁=1/2 ∧ B K₂=2/3 ∧ B X=2*(sqrt π:ℂ):=by
  have g3: Gamma (3/2)=1/2*sqrt π:=by rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
  have gp2:=Real.Gamma_nat_eq_factorial 1
  have gp3:=Real.Gamma_nat_eq_factorial 2
  have gp4:=Real.Gamma_nat_eq_factorial 3
  norm_num at gp2 gp3 gp4
  constructor
  · rw [K₀,barnes (by norm_num) (by norm_num) (by norm_num) (by norm_num)];norm_num [val,gp2]
  constructor
  · rw [K₁,barnes (by norm_num) (by norm_num) (by norm_num) (by norm_num)];norm_num [val,gp2,gp3]
  constructor
  · rw [K₂,barnes (by norm_num) (by norm_num) (by norm_num) (by norm_num)];norm_num [val,gp2,gp3,gp4]
  · rw [X,barnes (by norm_num) (by norm_num) (by norm_num) (by norm_num)];norm_num [val,g3,Real.Gamma_one_half_eq]
    have h:(sqrt π:ℂ)≠0:=by exact_mod_cast (sqrt_pos.mpr pi_pos).ne'
    field_simp [h] <;>ring

theorem linear (a b c d:ℂ):
    B (fun v=>a*K₀ v+b*K₁ v+c*K₂ v+d*X v)= a+b/2+2*c/3+2*(sqrt π:ℂ)*d :=by
  have i₀:Integrable K₀:=BarnesFirst.integrable (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have i₁:Integrable K₁:=BarnesFirst.integrable (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have i₂:Integrable K₂:=BarnesFirst.integrable (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ix:Integrable X:=BarnesFirst.integrable (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have addB (f g:ℝ→ℂ)(hf:Integrable f)(hg:Integrable g):B (fun v=>f v+g v)=B f+B g:=by unfold B;rw [integral_add hf hg];ring
  have mulB (c:ℂ) (f:ℝ→ℂ):B (fun x=>c*f x)=c*B f:=by unfold B;rw [integral_const_mul];ring
  have i01:Integrable (fun v=>a*K₀ v+b*K₁ v):=(i₀.const_mul a).add (i₁.const_mul b)
  have i012:Integrable (fun v=>a*K₀ v+b*K₁ v+c*K₂ v):=i01.add (i₂.const_mul c)
  rw [addB _ _ i012 (ix.const_mul d),addB _ _ i01 (i₂.const_mul c),addB _ _ (i₀.const_mul a) (i₁.const_mul b),
    mulB,mulB,mulB,mulB,basic.1,basic.2.1,basic.2.2.1,basic.2.2.2];ring

theorem exchange_moment : B (fun v=>K₀ v*F (line v))= -(π:ℂ) :=by
  have h:=linear 0 0 0 (-(sqrt π:ℂ)/2)
  simp only [zero_mul,zero_div,add_zero,zero_add,mul_zero,ne_eq] at h
  simp_rw [master_product];rw [h]
  have hs:=congrArg Complex.ofReal (Real.sq_sqrt pi_pos.le);push_cast at hs;linear_combination -hs
#print axioms exchange_moment
end
end AdS4CFT3.MellinExchangeMoment
