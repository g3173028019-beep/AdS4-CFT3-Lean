import AdS4CFT3.MellinOneLoopGravity
/-! # Basis-independent unmixing with two generalized-free OPE vectors
Following the moment identity of Alday–Chester–Raj arXiv:2107.10274 §3.1,
the mixed matrix element stays symbolic here. Its normalization will be
determined independently by the mixed Witten integrals. Orthogonality and
the dimension of the twist-four two-particle sector are explicit inputs. -/
namespace AdS4CFT3.MellinMixedPair
open Real Finset MellinOneLoopGravity MellinTwistFourOPE
noncomputable section
/-- In the same stripped units π²c_T as the twist-two/four anomalous data. -/
def mixing (x:ℝ):ℝ:=2048*(2*x+3)*(2*x+5)*(2*x+7)*(2*x+9)*(2*x+11)/
  ((x+1)*(x+2)*(x+3)*(x+4)*(x+5)*(x+6))
def a44 (j:ℕ):ℚ:=let x:ℚ:=j;(2*x+1)*(j+1).factorial*(j+6).factorial/(28*hf (j+5)*hf (j+1))
/-- Generalized-free (p,t)=(4,4) versus (p,t)=(2,4), ACR 2.14. -/
theorem ff_ratio (j:ℕ):a44 j=a4 j*((2*(j:ℚ)+3)*(2*j+11)/7):=by
  have a (n:ℕ):0<hf n:=by unfold hf;positivity
  unfold a44 a4;rw [show hf (j+6)=((j:ℚ)+5+1/2)*hf (j+5) by simpa using MellinDescendantWeights.hf_succ (j+5),
    show hf (j+2)=((j:ℚ)+1+1/2)*hf (j+1) by simpa using MellinDescendantWeights.hf_succ (j+1)]
  have h₁:=a (j+1);have h₅:=a (j+5)
  field_simp <;>ring
/-- The projected mixed tree input is often tabulated in terms of harmonic
numbers. This reduction uses an actual digamma shift, not a fit to spins. -/
theorem mixed_digamma (j:ℕ):
    (mixing j:ℂ)=32*(-9*(2*(j:ℂ)+7)*(2*(j:ℂ)^2+14*j+32)+
       (6*(j:ℂ)^4+84*(j:ℂ)^3+446*(j:ℂ)^2+1064*j+1200)*
       (Complex.digamma ((j:ℂ)+7)-Complex.digamma ((j:ℂ)+1))):=by
  have d:=Complex.digamma_apply_add_nat (s:=(j:ℂ)+1) (by intro m h;have r:=congrArg Complex.re h;simp at r;linarith) 6
  norm_num [Finset.sum_range_succ] at d;rw [show (j:ℂ)+7=j+1+6 by ring,d];unfold mixing;push_cast
  have n (k:ℕ)(hk:0<k):((j:ℂ)+k)≠0:=by exact_mod_cast (by omega :j+k≠0)
  rw [show (j:ℂ)+1+1=j+2 by ring,show (j:ℂ)+1+2=j+3 by ring,show (j:ℂ)+1+3=j+4 by ring,show (j:ℂ)+1+4=j+5 by ring,show (j:ℂ)+1+5=j+6 by ring]
  have h1:(j:ℂ)+1≠0:=by simpa using n 1 (by decide)
  have h2:(j:ℂ)+2≠0:=by simpa using n 2 (by decide)
  have h3:(j:ℂ)+3≠0:=by simpa using n 3 (by decide)
  have h4:(j:ℂ)+4≠0:=by simpa using n 4 (by decide)
  have h5:(j:ℂ)+5≠0:=by simpa using n 5 (by decide)
  have h6:(j:ℂ)+6≠0:=by simpa using n 6 (by decide)
  field_simp [h1,h2,h3,h4,h5,h6] <;>ring

abbrev Vec:=Fin 2→ℝ
def dot (x y:Vec):ℝ:=∑i,x i*y i
def applyG (γ x:Vec):Vec:=fun i=>γ i*x i
theorem gram (x y u:Vec)(perp:dot x y=0)(hx:dot x x≠0)(hy:dot y y≠0):
    dot u u=dot x u^2/dot x x+dot y u^2/dot y y:=by
  unfold dot at *;simp only [Fin.sum_univ_two] at *
  rw [div_add_div _ _ hx hy];apply (eq_div_iff (mul_ne_zero hx hy)).2
  linear_combination -(x 0*y 0*(u 0^2-u 1^2)+2*x 0*y 1*u 0*u 1+
       2*x 1*y 0*u 0*u 1-x 1*y 1*(u 0^2-u 1^2))*perp
/-- Σ λ₂² γ² from known elastic and specified mixed tree OPEs, precisely
the p=2,4 terms. This is a squared moment, not the square of the elastic mean. -/
theorem unmix (j:ℕ)(hj:Even j)(x y γ:Vec)(m:ℝ)(perp:dot x y=0)
    (free₂:dot x x=(a4 j:ℝ))(free₄:dot y y=(a44 j:ℝ))
    (elastic:(-32:ℝ)*(MellinTwistFour.block4 j:ℝ)=(w j:ℝ)*dot x (applyG γ x)+
      (d j:ℝ)*(long₂ j:ℝ)-(e j:ℝ)*(long₂ (j+2):ℝ))
    (mixed:dot y (applyG γ x)=m):
    dot (applyG γ x) (applyG γ x)=(a4 j:ℝ)*(mean₄ j:ℝ)^2+m^2/(a44 j:ℝ):=by
  have hₐ:=MellinTwistFourSpectrum.positive j
  have ha:(a4 j:ℝ)>0:=by exact_mod_cast hₐ.2
  have hb:(a44 j:ℝ)>0:=by rw [ff_ratio];push_cast;positivity
  have ht:=congrArg (fun r:ℚ=>(r:ℝ)) (MellinTwistFourSpectrum.extracted j hj)
  push_cast at ht
  have he:dot x (applyG γ x)=(a4 j:ℝ)*(mean₄ j:ℝ):=by
    apply mul_left_cancel₀ (a:=(w j:ℝ)) (by exact_mod_cast hₐ.1.ne');linear_combination ht-elastic
  rw [gram x y _ perp (by rw [free₂];exact ha.ne') (by rw [free₄];exact hb.ne'),he,mixed,free₂,free₄]
  field_simp [ha.ne',hb.ne'] <;>ring
theorem strict (j:ℕ): (0:ℝ)<((a4 j:ℝ)*mixing j)^2/(a44 j:ℝ):=by
  have ha:(a4 j:ℝ)>0:=by exact_mod_cast (MellinTwistFourSpectrum.positive j).2
  rw [ff_ratio];push_cast;unfold mixing;positivity
#print axioms unmix
#print axioms mixed_digamma
end
end AdS4CFT3.MellinMixedPair
