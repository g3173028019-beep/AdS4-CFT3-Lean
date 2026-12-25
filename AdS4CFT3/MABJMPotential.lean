import AdS4CFT3.HoloFTheorem
/-! Real SU(3)-symmetric slice of the U(1)^3 invariant gauged-supergravity
truncation, with vector scalars z_i=tilde z_i=t and hypermultiplet
product X=z tilde z. Physical Lorentzian section permits X≥0.
Source: Bobev et al., arXiv:1812.01026 eqs. (3.3)-(3.5).
Rather than input the two tabulated critical cosmological constants,
evaluate the actual bosonic potential and vanishing SUSY factors. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter

def K (t:ℝ):ℝ:=1/(sqrt (1-t^2))^3
def W (t X:ℝ):ℝ:=K t/(1-X)*(2*(t^3-1)+X*(1-t)^3)
def F (t X:ℝ):ℝ:=K t/(1-X)*(2*(t-t^2)+X*(1-t)^3)
def H (t:ℝ):ℝ:=K t*(2*(t^3-1)+(1-t)^3)
def potential (t X:ℝ):ℝ:=(3*F t X^2+4*X/(1-X)^2*H t^2-3*W t X^2)/2
def warner : ℝ:=sqrt 3-2

theorem warner_range:warner∈Ioo (-1) 0:=by
  have s:=sq_sqrt (by norm_num : (0:ℝ)≤3)
  have n:=sqrt_nonneg (3:ℝ)
  unfold warner
  constructor <;> nlinarith

theorem warner_poly:warner^2+4*warner+1=0:=by
  unfold warner
  nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem superpotential_zero_factors :
    F warner (1/3)=0 ∧ H warner=0:=by
  have t:=warner_poly
  have t1:=congrArg (fun p:ℝ=>p*warner) t
  have t3:warner^3=15*warner+4:=by nlinarith
  have G:2*(warner^3-1)+(1-warner)^3=0:=by nlinarith
  have B:2*(warner-warner^2)+(1/3:ℝ)*(1-warner)^3=0:=by nlinarith
  unfold F H
  rw [G,B];simp

theorem warner_W_squared:W warner (1/3)^2=3*sqrt 3:=by
  have t:=warner_poly
  have t1:=congrArg (fun p:ℝ=>p*warner) t
  have t3:warner^3=15*warner+4:=by nlinarith
  have H:2*(warner^3-1)+(1-warner)^3=0:=by nlinarith
  have p:0<1-warner^2:=by
    have h:=warner_range
    nlinarith [mul_pos (show 0<1+warner by linarith [h.1]) (show 0<1-warner by linarith [h.2])]
  have D:W warner (1/3)=2*K warner*(warner^3-1):=by
    unfold W
    norm_num
    ring_nf
    nlinarith [congrArg (fun x:ℝ=>x*K warner) H]
  rw [D]
  unfold K
  rw [mul_pow,mul_pow,div_pow,one_pow]
  have eq:((sqrt (1-warner^2))^3)^2=(1-warner^2)^3:=by
    rw [show ((sqrt (1-warner^2))^3)^2=((sqrt (1-warner^2))^2)^3 by ring,sq_sqrt p.le]
  rw [eq]
  field_simp [p.ne']
  -- t obeys the quadratic exactly, and sqrt 3=t+2.
  have s:sqrt 3=warner+2:=by unfold warner;ring
  rw [s]
  rw [t3]
  have t2:warner^2= -4*warner-1:=by linarith
  rw [t2]
  ring_nf
  nlinarith [t2,t3]

theorem UV_potential:potential 0 0= -6:=by
  norm_num [potential,W,F,H,K]

theorem IR_potential:potential warner (1/3)= -9*sqrt 3/2:=by
  unfold potential
  rw [superpotential_zero_factors.1,superpotential_zero_factors.2,warner_W_squared]
  ring

#print axioms superpotential_zero_factors
#print axioms UV_potential
#print axioms IR_potential
end AdS4CFT3.MABJM
