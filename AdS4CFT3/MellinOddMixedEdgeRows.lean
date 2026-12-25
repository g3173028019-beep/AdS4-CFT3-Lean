import AdS4CFT3.MellinOddMixedMeasure
/-! # Edge of the mixed KK distribution from independent physical CFT vertices

Divide the mixed Einstein-contact weight by the squared-contact weight
at the same charge, normalizing each by its own independently measured
shell total. At the two outermost charges the result is a closed rational
function of the twist. This tests the differential flat limit and its
first inward shape, not only the integrated optical theorem. -/
namespace AdS4CFT3.MellinOddMixedEdgeRows
open MellinOddKKR4
open MellinOddMixedMeasure (g row)
open MellinOddGravitySpectrum (solve)
open MellinOddGravityFirstExcited (shift)
open MellinEvenKKR4Sum (f hp fp)
open MellinTwistFourOPE (hf)
open MellinKKPhaseGrowth (fs)
open MellinDescendantWeights (hf_succ)
noncomputable section
def M (m:ℕ):ℚ:=MellinEvenKKConvolution.closed 3 (2*(m:ℚ)+4)/2
def raw (m b:ℕ):ℚ:=g b*solve b (m-b) 0/ov m b
def response (m b:ℕ):ℚ:=224*M m/MellinOddMixedRatio.d m*raw m b
def base (m:ℕ):ℚ:=1/((2*(m:ℚ)+4)*(m+1)*(2*m+5)^2*(2*m+7)*(2*m+9))
def edge (m:ℕ):ℚ:=35*((m:ℚ)+3)*(m+4)*(2*m+3)/(4*(2*m+5)*MellinOddMixedRatio.d m)
def step (m:ℕ):ℚ:=(6*(m:ℚ)+13)/(3*(2*m+3))
theorem fpow (m:ℕ):f (2*m+1)=(2:ℚ)^(2*m+1)*f m*hf (m+1):=by
  rw [fs,MellinKKPhaseGrowth.double,hf_succ,pow_succ,pow_mul];norm_num;push_cast;ring
theorem nzV (m:ℕ):vO m≠0:=by unfold vO;exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (hp _).ne') (hp _).ne') (hp _).ne'
theorem nzO (m b:ℕ):ov m b≠0:=by
  unfold ov vC vT
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (nzV _)) (div_ne_zero (by positivity) (fp _).ne')) (div_ne_zero (hp _).ne' (fp _).ne')
theorem nzG (m b:ℕ):og m b≠0 ∧ gO m≠0:=by
  have z:gO m≠0:=by unfold gO; exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (fp _).ne') (hp _).ne') (fp _).ne') (mul_ne_zero (mul_ne_zero (hp _).ne' (hp _).ne') (fp _).ne')
  refine ⟨?_,z⟩;unfold og gC gT
  apply mul_ne_zero (mul_ne_zero z (div_ne_zero (by positivity) (mul_ne_zero (fp _).ne' (fp _).ne')))
  exact div_ne_zero (mul_ne_zero (fp _).ne' (hp _).ne') (mul_ne_zero (fp _).ne' (hp _).ne')
theorem mpos (m:ℕ):0<M m:=by
  have q:=MellinOddKKPhase.positive m;unfold MellinOddKKPhase.massO MellinOddKKPhase.nO at q;unfold M
  push_cast at q;exact_mod_cast q
theorem norm (m b:ℕ):row m b/MellinOddMixedRatio.Q m=response m b*(rate m b/M m):=by
  have d:0<MellinOddMixedRatio.d m:=by unfold MellinOddMixedRatio.d;positivity
  have r:rate m b=(ov m b^2/og m b)/(vO m^2/gO m):=by
    apply (eq_div_iff (div_ne_zero (pow_ne_zero _ (nzV _)) (nzG m b).2)).2
    rw [factorize];ring
  unfold row response raw MellinOddMixedRatio.Q;rw [r]
  field_simp [(nzG m b).1,(nzG m b).2,nzV m,nzO m b,(mpos m).ne',d.ne'] <;>ring
theorem diag (m:ℕ):g m=base m*ov m m:=by
  have h3:hf (m+3)=((m:ℚ)+5/2)*(m+3/2)*hf (m+1):=by rw [hf_succ (m+2),hf_succ (m+1)];push_cast;ring
  have h5:hf (m+5)=((m:ℚ)+9/2)*(m+7/2)*hf (m+3):=by rw [hf_succ (m+4),hf_succ (m+3)];push_cast;ring
  unfold g ov vO vC vT base
  rw [Nat.sub_self,show f 0=1 by decide,show m+m+5=2*m+5 by omega,fpow,fs m,h5,h3,
    show (2:ℚ)^(2*m+13)=2^(2*m+3)*1024 by rw [show 2*m+13=(2*m+3)+10 by omega,pow_add];norm_num]
  field_simp (disch:=first | positivity | exact (hp _).ne' | exact (fp _).ne') <;>ring
theorem data0 (m:ℕ):raw m m=base m:=by
  unfold raw;rw [Nat.sub_self,MellinOddGravityFirstExcited.zero,mul_one,diag];field_simp [nzO]
def vg (b:ℕ):ℚ:= -((2*(b:ℚ)+3)/(2*b+5))^2*(b+2)/(4*(b+3/2))
def vv (b:ℕ):ℚ:= -((b:ℚ)+1)*(2*b+3)/(4*b+13)
theorem gnext (b:ℕ):g b=vg b*g (b+1):=by
  unfold g vg;rw [show b+1+3=(b+3)+1 by omega,pow_succ,show 2*(b+1)+3=(2*b+3)+2 by omega,pow_add,
    hf_succ (b+1),fs (b+1)]
  push_cast;field_simp (disch:=first | positivity | exact (fp _).ne') <;>ring
theorem vnext (b:ℕ):ov (b+1) b=vv b*ov (b+1) (b+1):=by
  unfold ov vC vT vv
  rw [show b+1+3=(b+3)+1 by omega,pow_succ,show 2*(b+1)+1=(2*b+1)+2 by omega,pow_add,
    fs (2*b+1+1),fs (2*b+1),
    show b+1+(b+1)+5=(b+1+b+5)+1 by omega,hf_succ (b+1+b+5)]
  simp only [show b+1-b=1 by omega,Nat.sub_self,show f 0=1 by decide,show f 1=1 by decide]
  push_cast;field_simp (disch:=first | positivity | exact (fp _).ne') <;>ring
theorem data1 (b:ℕ):raw (b+1) b=base (b+1)*step (b+1):=by
  unfold raw;rw [show b+1-b=1 by omega,MellinOddGravityFirstExcited.rational,gnext,diag,vnext]
  unfold vg vv shift MellinOddGravityFirstExcited.p step;push_cast
  field_simp (disch:=first | positivity | exact nzO _ _ | linarith [Nat.cast_nonneg (α:=ℚ) b]) <;>ring
theorem leading (m:ℕ):response m m=edge m:=by
  unfold response;rw [data0];unfold M MellinEvenKKConvolution.closed base edge MellinOddMixedRatio.d
  dsimp only
  field_simp (disch:=first | positivity | linarith [Nat.cast_nonneg (α:=ℚ) m]) <;>ring
theorem next (b:ℕ):response (b+1) b=edge (b+1)*step (b+1):=by
  have a:=leading (b+1);unfold response at a ⊢;rw [data0] at a;rw [data1,←a];ring
#print axioms norm
#print axioms leading
#print axioms next
end
end AdS4CFT3.MellinOddMixedEdgeRows
