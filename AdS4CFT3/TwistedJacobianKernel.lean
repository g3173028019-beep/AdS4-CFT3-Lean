import AdS4CFT3.TwistedBetheJacobian
import AdS4CFT3.TwistedUniformBulk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! # Angular control and dissipation of the actual Jacobian on the open trial
For any pair on the symmetric trial, |Gᵢⱼ|≤N+1 and Im Gᵢⱼ<0.  For diagonal
and nearest-neighbour pairs, −Im Gᵢⱼ is bounded below by an explicit inverse
polynomial. The distant moduli may be exponential in √N, but these norm
bounds do not lose that exponential on the nearest-neighbour graph. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Set Filter RadialBethe
def trialPoint (N:ℕ):Point N:=Sum.elim (fun i=>openX true N i) (fun j=>openX false N j)
def angleN {N:ℕ}(i j:Fin N):ℝ:=pairAngle (N+1) (i+1) (j+1)
def radialN {N:ℕ}(i j:Fin N):ℝ:=signedRadius (N+1) (i+1) (j+1)
def rGap (θ T:ℝ):ℂ:=(Real.exp (-T):ℂ)*phase (-θ)-(Real.exp T:ℂ)*phase θ
theorem radial_inverse (θ T:ℝ):(Real.exp (-T):ℂ)*phase (-θ)=((Real.exp T:ℂ)*phase θ)⁻¹:=by
  rw [unit_cis,unit_cis,Complex.ofReal_exp,Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add,←Complex.exp_neg];congr 1;push_cast;ring
theorem polar_scatter {z:ℂ}{θ T:ℝ}(hz:I*z=(Real.exp T:ℂ)*phase θ):
    scatter z= -4/rGap θ T:=by
  let w:ℂ:=(Real.exp T:ℂ)*phase θ
  have hw:w≠0:=by apply norm_ne_zero_iff.mp;dsimp [w];rw [norm_mul,norm_phase,mul_one];simp [Real.exp_ne_zero]
  have he:(1-w)*(1+w)=(w⁻¹-w)*w:=by rw [sub_mul (w⁻¹) w w,inv_mul_cancel₀ hw];ring
  unfold scatter rGap;rw [hz,radial_inverse];change -4*w/((1-w)*(1+w))= -4/(w⁻¹-w)
  rw [he,mul_div_mul_right _ _ hw]
private theorem gap_im (θ T:ℝ):(rGap θ T).im= -(Real.exp (-T)+Real.exp T)*Real.sin θ:=by
  simp only [rGap,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,phase_im,Real.sin_neg,zero_mul,add_zero];ring
private theorem exp_pair (T:ℝ):2≤Real.exp (-T)+Real.exp T:=by linarith [Real.add_one_le_exp T,Real.add_one_le_exp (-T)]
theorem normGap_ge {θ T:ℝ}(h:0≤Real.sin θ):2*Real.sin θ≤‖rGap θ T‖:=by
  calc
    _≤(Real.exp (-T)+Real.exp T)*Real.sin θ:=mul_le_mul_of_nonneg_right (exp_pair T) h
    _=|(rGap θ T).im|:=by rw [gap_im,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg (by positivity) h)]
    _≤_:=Complex.abs_im_le_norm _
theorem polar_bound {z:ℂ}{θ T:ℝ}(hz:I*z=(Real.exp T:ℂ)*phase θ)(h:0<Real.sin θ):
    ‖scatter z‖≤2/Real.sin θ:=by
  rw [polar_scatter hz,norm_div,norm_neg];norm_num
  have d:=normGap_ge (T:=T) h.le
  rw [div_le_div_iff₀ (by nlinarith:0<‖rGap θ T‖) h];nlinarith
theorem polar_dissipation {z:ℂ}{θ T:ℝ}(hz:I*z=(Real.exp T:ℂ)*phase θ):
    -(scatter z).im=4*((Real.exp (-T)+Real.exp T)*Real.sin θ)/‖rGap θ T‖^2:=by
  rw [polar_scatter hz,Complex.div_im,gap_im,Complex.normSq_eq_norm_sq];norm_num;ring
private theorem open_bounds {N:ℕ}(i:Fin N):
    1/((N:ℝ)+1)≤openQuantile N i ∧ openQuantile N i≤1-1/((N:ℝ)+1):=by
  have hn:0<(N:ℝ)+1:=by positivity
  unfold openQuantile origin;push_cast
  constructor
  · apply div_le_div_of_nonneg_right _ hn.le;linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  · have h:((i:ℕ):ℝ)+1≤N:=by exact_mod_cast i.isLt
    field_simp;linarith
theorem sin_angle_lower {N:ℕ}(i j:Fin N):2/((N:ℝ)+1)≤Real.sin (angleN i j):=by
  obtain ⟨a,A⟩:=open_bounds i;obtain ⟨b,B⟩:=open_bounds j
  have hθ:angleN i j=Real.pi/2*(openQuantile N i+openQuantile N j):=rfl
  have h₁:Real.pi/((N:ℝ)+1)≤angleN i j:=by
    rw [hθ];have e:=mul_le_mul_of_nonneg_left (add_le_add a b) Real.pi_div_two_pos.le;convert e using 1;ring
  have h₂:Real.pi/((N:ℝ)+1)≤Real.pi-angleN i j:=by
    rw [hθ];have e:=mul_le_mul_of_nonneg_left (add_le_add A B) Real.pi_div_two_pos.le;linarith only [e,show Real.pi/2*(1-1/((N:ℝ)+1)+(1-1/((N:ℝ)+1)))=Real.pi-Real.pi/((N:ℝ)+1) by ring]
  have hp:0<Real.pi/((N:ℝ)+1):=by positivity
  have l (x:ℝ)(w:Real.pi/((N:ℝ)+1)≤x)(hm:x≤Real.pi/2):2/((N:ℝ)+1)≤Real.sin x:=by
    have e:=mul_le_mul_of_nonneg_left w (show 0≤2/Real.pi by positivity)
    exact (show 2/((N:ℝ)+1)=2/Real.pi*(Real.pi/((N:ℝ)+1)) by field_simp).le.trans (e.trans (Real.mul_le_sin (hp.le.trans w) hm))
  by_cases H:angleN i j≤Real.pi/2
  · exact l _ h₁ H
  · rw [←Real.sin_pi_sub (angleN i j)];exact l _ h₂ (by linarith)
theorem trial_polar {N:ℕ}(i j:Fin N):
    I*(trialPoint N (high j)/trialPoint N (low i))=(Real.exp (radialN i j):ℂ)*phase (angleN i j):=
  fugacity_pair true (N+1) (i+1) (j+1)
theorem G_bound {N:ℕ}(i j:Fin N):‖G (trialPoint N) i j‖≤(N:ℝ)+1:=by
  have h:=sin_angle_lower i j
  have hp:0<2/((N:ℝ)+1):=by positivity
  have v:=polar_bound (trial_polar i j) (hp.trans_le h)
  exact v.trans ((div_le_iff₀ (hp.trans_le h)).mpr (by have E:=(div_le_iff₀ (show 0<(N:ℝ)+1 by positivity)).mp h;linarith))
theorem G_dissipative {N:ℕ}(i j:Fin N):0< -(G (trialPoint N) i j).im:=by
  have h:0<Real.sin (angleN i j):=(show 0<2/((N:ℝ)+1) by positivity).trans_le (sin_angle_lower i j)
  have he:0<‖rGap (angleN i j) (radialN i j)‖:=(mul_pos (by positivity) h).trans_le (normGap_ge h.le)
  rw [G,polar_dissipation (trial_polar i j)];positivity
theorem radial_near {N:ℕ}(i j:Fin N)(near:|((i:ℕ):ℝ)-(j:ℕ)|≤1):|radialN i j|≤symSpacing:=by
  let r:=Real.sqrt ((N:ℝ)+1)
  have hr:0<r:=by unfold r;positivity
  have hr1:1≤r:=Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hs:r^2=(N:ℝ)+1:=Real.sq_sqrt (by positivity)
  have E:radialN i j=symSpacing*((i:ℕ)-(j:ℕ):ℝ)/r:=by
    unfold radialN signedRadius symX origin symSpacing;push_cast;change r*(_-_) = _/r
    field_simp [hr.ne'];nlinarith only [hs] <;>ring_nf
  rw [E,abs_div,abs_mul,abs_of_pos (by unfold symSpacing;positivity),abs_of_pos hr]
  rw [div_le_iff₀ hr];exact mul_le_mul_of_nonneg_left (near.trans hr1) (by unfold symSpacing;positivity)
def stiff (N:ℕ):ℝ:=1/(((N:ℝ)+1)*(Real.exp symSpacing)^2)
theorem G_near {N:ℕ}(i j:Fin N)(near:|((i:ℕ):ℝ)-(j:ℕ)|≤1):
    stiff N≤ -(G (trialPoint N) i j).im:=by
  let T:=radialN i j;let θ:=angleN i j;let e:=Real.exp symSpacing
  have ht:=abs_le.mp (radial_near i j near)
  have E1:Real.exp (-T)≤e:=Real.exp_le_exp.mpr (by dsimp [T];linarith only [ht.1])
  have E2:Real.exp T≤e:=Real.exp_le_exp.mpr ht.2
  have D:‖rGap θ T‖≤2*e:=by
    calc
      _≤‖(Real.exp (-T):ℂ)*phase (-θ)‖+‖(Real.exp T:ℂ)*phase θ‖:=norm_sub_le _ _
      _≤_:=by simp only [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le];linarith
  have hs:=sin_angle_lower i j;have hn:0<(N:ℝ)+1:=by positivity
  have hθ:0<Real.sin θ:=(div_pos (by norm_num) hn).trans_le hs
  have hd:0<‖rGap θ T‖:=(mul_pos (by norm_num) hθ).trans_le (normGap_ge hθ.le)
  rw [G,polar_dissipation (trial_polar i j)]
  change stiff N≤4*((Real.exp (-T)+Real.exp T)*Real.sin θ)/‖rGap θ T‖^2
  calc
    _≤(4*(2*(2/((N:ℝ)+1))))/(2*e)^2:=by unfold stiff;dsimp [e];field_simp;linarith [Nat.cast_nonneg (α:=ℝ) N,Real.exp_pos symSpacing,sq_pos_of_pos (Real.exp_pos symSpacing)]
    _≤_:=by
      apply div_le_div₀ (by positivity) _ (sq_pos_of_pos hd) (by gcongr)
      gcongr <;> first | exact exp_pair T | exact hs
#print axioms G_bound
#print axioms G_dissipative
#print axioms G_near
end AdS4CFT3.Twisted.AlgebraicBethe
