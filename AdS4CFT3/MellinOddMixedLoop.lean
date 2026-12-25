import AdS4CFT3.MellinOddGravityThreshold
/-! # Direct odd-pole residue of the independent complete one-loop R|R⁴ source

The public ACR arXiv:2207.11138v3 ancillary 3dnotebook2.nb, section
“2222 1-loop mellin amplitudes”, second input (R|R⁴ in its accompanying
caption); SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
In its s channel the eleven terms with Γ((1−s)/2)/Γ(1−s/2) use the
six SO(8) tensors. Ten lie in the other five representations. We retain
the exact surviving scalar coefficient, not an inferred OPE row.
Regular terms and crossed channels are excluded in the named local
pole extraction; this does not determine the polynomial contact terms. -/
namespace AdS4CFT3.MellinOddMixedLoop
open Real Filter Finset MellinOddGravitySource MellinOddKKR4 MellinTwistFourOPE
open MellinEvenKKR4Physical
open scoped Topology
noncomputable section
def y₁₁ (P Q:ℂ):ℂ:=P+Q-1/4
def y₂₀ (P Q:ℂ):ℂ:=P^2-P*(6*Q+1)/3+Q^2-Q/3+1/21
def y₂₁ (P Q:ℂ):ℂ:=(P-Q)*(5*P+5*Q-2)
def y₂₂ (P Q:ℂ):ℂ:=P^2+P*(4*Q-2/3)+Q^2-2*Q/3+1/15
def notebook (s:ℂ):ℂ:= -524288/315*(3/2-s/2)*(s/2-2)*(s/2-1)*(s/2-1/2)*
  (350*s^5-18935*s^4/2+207245*s^3/2-573140*s^2+1600248*s-1802115)
def quart {K:Type*}[Field K](s:K):K:=700*s^4-15435*s^3+130070*s^2-495930*s+720846
def poly {K:Type*}[Field K](s:K):K:=16384/315*(s-5)*(s-4)*(s-3)*(s-2)*(s-1)*quart s
theorem projection (s a b c d e:ℂ):Y (fun P Q=>a+b*y₁₁ P Q+c*(P-Q)+d*y₂₀ P Q+e*y₂₁ P Q+
    notebook s*y₂₂ P Q)=poly s:=by unfold Y y₁₁ y₂₀ y₂₁ y₂₂ notebook poly quart;ring
theorem excluded:poly (3:ℂ)=0 ∧ poly (5:ℂ)=0:=by norm_num [poly,quart]
theorem castpoly (x:ℝ):poly (x:ℂ)=((poly x:ℝ):ℂ):=by unfold poly quart;push_cast;rfl
theorem ca (s:ℂ):ContinuousAt (poly (K:=ℂ)) s:=by unfold poly quart;fun_prop
def E (n:ℕ):ℝ:=2*n+1
def weight (n:ℕ):ℝ:=-2*poly (E n)*(hf n:ℝ)/(π*n.factorial)
def polar (s:ℂ):ℂ:=poly s/(sqrt π:ℂ)*Complex.Gamma ((1-s)/2)/Complex.Gamma (1-s/2)
theorem nn (n:ℕ):Gamma (1/2-(n:ℝ))≠0:=by
  intro g;have v:=half n;rw [g,zero_mul] at v
  have h:(-1:ℝ)^n≠0:=pow_ne_zero _ (by norm_num)
  exact mul_ne_zero h (sqrt_pos.mpr pi_pos).ne' v.symm
theorem chart_pole (n:ℕ):Tendsto (fun z:ℂ=>(-2*z)*polar ((E n:ℂ)-2*z)) (𝓝[≠] 0) (𝓝 (weight n:ℂ)):=by
  let h:ℝ:=1/2-n
  have hn:∀j:ℕ,(h:ℂ)≠-j:=by
    intro j eq;have t:=congrArg Complex.re eq;simp [h] at t
    have z:2*n=2*j+1:=by exact_mod_cast (show 2*(n:ℝ)=2*(j:ℝ)+1 by linarith)
    omega
  have co:ContinuousAt (fun z:ℂ=>Complex.Gamma (z+(h:ℂ))) 0:=by
    apply ContinuousAt.comp (g:=Complex.Gamma) (f:=fun z:ℂ=>z+(h:ℂ))
    · simpa using Complex.continuousAt_Gamma _ hn
    · fun_prop
  have cc:ContinuousAt (fun z:ℂ=> -2*poly ((E n:ℂ)-2*z)/(sqrt π:ℂ)) 0:=by unfold poly quart;fun_prop
  have rad:=MellinEvenKKPole.primary n
  have den:Complex.Gamma (0+(h:ℂ))≠0:=by
    rw [zero_add,Complex.Gamma_ofReal];exact_mod_cast nn n
  have v:=(cc.continuousWithinAt.tendsto (s:={0}ᶜ)).mul (rad.div (co.continuousWithinAt.tendsto (s:={0}ᶜ)) den)
  have dat: -2*poly ((E n:ℂ)-2*0)/(sqrt π:ℂ)*(MellinEvenKKPole.res n/Complex.Gamma (0+(h:ℂ)))=(weight n:ℂ):=by
    rw [mul_zero,sub_zero,zero_add,Complex.Gamma_ofReal,castpoly]
    have g:Gamma h≠0:=nn n
    have ss:sqrt π≠0:=(sqrt_pos.mpr pi_pos).ne'
    have sg:(-1:ℝ)^n=Gamma h*(hf n:ℝ)/sqrt π:=(eq_div_iff ss).2 (half n).symm
    have realId: -2*poly (E n)/sqrt π*((-1:ℝ)^n/(n.factorial:ℝ)/Gamma h)=weight n:=by
      unfold weight;rw [sg]
      have sq:=sq_sqrt pi_nonneg
      generalize q:sqrt π=v at sq ss ⊢
      rw [←sq];field_simp [ss,g,show (n.factorial:ℝ)≠0 by exact_mod_cast n.factorial_ne_zero] <;>ring
    unfold MellinEvenKKPole.res;exact_mod_cast realId
  rw [dat] at v
  apply v.congr';filter_upwards with z
  simp only [Pi.div_apply];unfold polar;rw [show (1-((E n:ℂ)-2*z))/2=z-(n:ℂ) by unfold E;push_cast;ring,
    show 1-((E n:ℂ)-2*z)/2=z+(h:ℂ) by unfold E h;push_cast;ring];ring
theorem genuine_pole (n:ℕ):Tendsto (fun s:ℂ=>(s-(E n:ℂ))*polar s) (𝓝[≠] (E n:ℂ)) (𝓝 (weight n:ℂ)):=by
  let f:ℂ→ℂ:=fun s=>((E n:ℂ)-s)/2
  have v:Tendsto f (𝓝[≠] (E n:ℂ)) (𝓝[≠] 0):=by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · have c:ContinuousAt f (E n:ℂ):=by unfold f;fun_prop
      simpa [f] using c.continuousWithinAt.tendsto (s:={(E n:ℂ)}ᶜ)
    · filter_upwards [self_mem_nhdsWithin] with s h
      change s≠(E n:ℂ) at h
      change ((E n:ℂ)-s)/2≠0;intro e;apply h;linear_combination -2*e
  apply ((chart_pole n).comp v).congr';filter_upwards with s
  dsimp [f];rw [show (E n:ℂ)-2*(((E n:ℂ)-s)/2)=s by ring];ring
def visible (m:ℕ):ℝ:=-weight (m+3)/2*Gamma (1/2-((m+3:ℕ):ℝ))^2
def row (m:ℕ):ℝ:=poly (E (m+3))/((m+3).factorial*(hf (m+3):ℝ))
theorem weight_row (m:ℕ):visible m=row m:=by
  let r:=m+3
  have zz:=halfweight r
  have h:(hf r:ℝ)≠0:=by exact_mod_cast (MellinEvenKKR4Sum.hp r).ne'
  have hn:(r.factorial:ℝ)≠0:=by exact_mod_cast r.factorial_ne_zero
  have g:Gamma (1/2-(r:ℝ))^2=π/(hf r:ℝ)^2:=by
    apply (eq_div_iff (pow_ne_zero 2 h)).2
    have e:=(div_eq_div_iff (pow_ne_zero 2 (nn r)) pi_ne_zero).1 zz
    linear_combination -e
  change -weight r/2*Gamma (1/2-(r:ℝ))^2=poly (E r)/((r.factorial:ℝ)*(hf r:ℝ))
  rw [g,weight];field_simp [pi_ne_zero,h,hn] <;>ring
def physicalRow (m n:ℕ):ℂ:=((3*C₄ 1*visible m:ℝ):ℂ)*BarnesFirst.B (MellinOddKKSource.kernel 0 (m+2) n)/(n.factorial:ℂ)
theorem row_integral (m n:ℕ):physicalRow m n=((3*C₄ 1*row m*MellinOddKKSource.angular 0 (m+2) n:ℝ):ℂ):=by
  unfold physicalRow;rw [weight_row,mul_div_assoc,(MellinOddKKSource.line ..).2];push_cast;rfl
#print axioms genuine_pole
#print axioms row_integral
end
end AdS4CFT3.MellinOddMixedLoop
