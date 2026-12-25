import AdS4CFT3.ThermalHairPolarADMFlux

/-!
# Positive ingoing spectral flux on a finite-hair compact horizon

The gravitational part is proportional to λ(λ+2), not λ². The two
regular horizon values are not initially diagonal: the scalar norm is
shifted by the radial background gradient times a regular metric lapse.
Completing the square leaves strictly positive scalar and geometric slots
if γ>0, λ>0, d=D(R)>0 and the frequency is nonzero imaginary.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Complex
open scoped ComplexConjugate

def gap (r d lam z : ℂ) := lam*d/(2*r^2)+z/r
def chi (r d lam z : ℂ) := -z/gap r d lam z
def angularWeight (r d lam : ℂ) := d^2*lam*(lam+2)/(4*r^4)

structure TipRows (r d k p γ lam z : ℂ) (a : Advanced) : Prop where
  lapse : gap r d lam z*a.lapse=z*(2*z-k)*a.size
  volume : (k+2*z)*a.volumeJet=(1-γ*r^2*p^2)/r^2*a.lapse+
    (d*(lam+2)/r^2-2*z/r)*a.size-2*γ*k*p*a.matter

theorem tip_lapse {r d k p γ lam z : ℂ} {a : Advanced} (T : TipRows r d k p γ lam z a)
    (ng : gap r d lam z≠0) : a.lapse=(k-2*z)*chi r d lam z*a.size := by
  apply mul_left_cancel₀ ng
  rw [T.lapse];dsimp [chi];field_simp [ng] <;> ring

def rawNormalized (r p γ z : ℂ) (a b : Advanced) := a.lapse*(b.volumeJet+2*γ*p*b.matter)-
  (a.volumeJet+2*γ*p*a.matter)*b.lapse-4*γ*z*a.matter*b.matter

theorem tip_shifted_volume {r d k p γ lam z : ℂ} {a : Advanced} (T : TipRows r d k p γ lam z a) :
    (k+2*z)*(a.volumeJet+2*γ*p*a.matter)=
      (1-γ*r^2*p^2)/r^2*a.lapse+(d*(lam+2)/r^2-2*z/r)*a.size+4*γ*p*z*a.matter := by
  linear_combination (norm:=ring) T.volume

theorem finite_metric_weight {r d lam z : ℂ} (rn : r≠0) (gp : gap r d lam z≠0) (gm : gap r d lam (-z)≠0) :
    4*z/r^2*chi r d lam z*chi r d lam (-z)+(d*(lam+2)/r^2+2*z/r)*chi r d lam z-
      (d*(lam+2)/r^2-2*z/r)*chi r d lam (-z)=
    -4*z*angularWeight r d lam/(gap r d lam z*gap r d lam (-z)) := by
  dsimp only [chi,angularWeight]
  field_simp [rn,gp,gm];dsimp [gap];field_simp [rn] <;> ring

theorem horizon_factorization {r d k p γ lam z : ℂ} (rn : r≠0)
    {a b : Advanced} (A : TipRows r d k p γ lam z a) (B : TipRows r d k p γ lam (-z) b)
    (gp : gap r d lam z≠0) (gm : gap r d lam (-z)≠0) :
    rawNormalized r p γ z a b= -4*z*(
      γ*(a.matter+p*chi r d lam z*a.size)*(b.matter+p*chi r d lam (-z)*b.size)+
      angularWeight r d lam*(a.size/gap r d lam z)*(b.size/gap r d lam (-z))) := by
  let x:=chi r d lam z;let y:=chi r d lam (-z);let b₀:=(1-γ*r^2*p^2)/r^2
  let t:=d*(lam+2)/r^2
  have e1:=tip_lapse A gp;have e2:=tip_lapse B gm
  have j1:=tip_shifted_volume A;have j2:=tip_shifted_volume B
  have s1:(k-2*z)*(b.volumeJet+2*γ*p*b.matter)=b₀*b.lapse+(t+2*z/r)*b.size-4*γ*p*z*b.matter:=by
    dsimp [b₀,t];convert j2 using 1 <;> ring
  have s2:(k+2*z)*(a.volumeJet+2*γ*p*a.matter)=b₀*a.lapse+(t-2*z/r)*a.size+4*γ*p*z*a.matter:=j1
  have e2':b.lapse=(k+2*z)*y*b.size:=by dsimp [y];rw [e2];ring
  have first:a.lapse*(b.volumeJet+2*γ*p*b.matter)=x*a.size*(b₀*b.lapse+(t+2*z/r)*b.size-4*γ*p*z*b.matter):=by
    rw [←s1,e1];dsimp [x];ring
  have second:(a.volumeJet+2*γ*p*a.matter)*b.lapse=y*b.size*(b₀*a.lapse+(t-2*z/r)*a.size+4*γ*p*z*a.matter):=by
    rw [←s2,e2'];ring
  unfold rawNormalized;rw [first,second,e1,e2']
  have W:=finite_metric_weight rn gp gm
  dsimp [x,y,t,b₀];linear_combination (norm:=field_simp [rn,gp,gm] <;> ring) a.size*b.size*W

theorem gap_real {r d lam : ℝ} (rp : 0<r) (dp : 0<d) (lp : 0<lam) {z : ℂ} (iz : z.re=0) :
    gap r d lam z≠0 := by
  intro e;have q:=congrArg Complex.re e
  have g:gap r d lam z=(((lam*d/(2*r^2):ℝ):ℂ))+z*(r:ℂ)⁻¹:=by simp [gap,div_eq_mul_inv]
  rw [g,←Complex.ofReal_inv] at q
  simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re,Complex.mul_re,Complex.ofReal_im,iz,zero_mul,mul_zero,sub_zero,add_zero] at q
  have h:0<lam*d/(2*r^2):=by positivity
  linarith

theorem reflected_gap (r d lam : ℝ) {z : ℂ} (iz : conj z= -z) :
    conj (gap r d lam z)=gap r d lam (-z) ∧ conj (chi r d lam z)=chi r d lam (-z) := by
  have two : conj (2:ℂ)=(2:ℂ):=by simpa using Complex.conj_ofReal (2:ℝ)
  simp [gap,chi,iz,two]

def ingoingNorm (r d p γ lam : ℝ) (z C V : ℂ) :=
  γ*Complex.normSq (V+(p:ℂ)*chi r d lam z*C)+(d^2*lam*(lam+2)/(4*r^4))*Complex.normSq (C/gap r d lam z)

theorem horizon_norm (r d k p γ lam : ℝ) (rp : 0<r) (dp : 0<d) (lp : 0<lam) {z : ℂ}
    (iz : z.re=0) (cj : conj z= -z) {a b : Advanced} (A : TipRows r d k p γ lam z a)
    (B : TipRows r d k p γ lam (-z) b) (hc : b.size=conj a.size) (hv : b.matter=conj a.matter) :
    advancedPair r 0 p γ z a b= -4*z*(r:ℂ)^2*(ingoingNorm r d p γ lam z a.size a.matter:ℂ) := by
  have gm:=gap_real rp dp lp (z:=-z) (by simp [iz]);have gp:=gap_real rp dp lp iz
  have T:=horizon_factorization (Complex.ofReal_ne_zero.mpr rp.ne') A B gp gm
  rw [tip_pair];change (r:ℂ)^2*rawNormalized r p γ z a b=_
  rw [T,hc,hv]
  have red:=reflected_gap r d lam cj
  dsimp [ingoingNorm,angularWeight];push_cast
  rw [←red.1,←red.2]
  have q:conj (a.matter+(p:ℂ)*chi r d lam z*a.size)=conj a.matter+(p:ℂ)*conj (chi r d lam z)*conj a.size:=by simp
  rw [←q,←map_div₀,←Complex.mul_conj (a.matter+(p:ℂ)*chi r d lam z*a.size),←Complex.mul_conj (a.size/gap r d lam z)]
  ring

theorem ingoingNorm_zero_iff (r d p γ lam : ℝ) (rp : 0<r) (dp : 0<d) (gp : 0<γ) (lp : 0<lam)
    {z : ℂ} (iz : z.re=0) (C V : ℂ) : ingoingNorm r d p γ lam z C V=0 ↔ C=0 ∧ V=0 := by
  let q:=gap (r:ℂ) d lam z;have n:q≠0:=gap_real rp dp lp iz
  have k:0<d^2*lam*(lam+2)/(4*r^4):=by positivity
  constructor
  · intro zero
    have ha:=Complex.normSq_nonneg (V+(p:ℂ)*chi r d lam z*C)
    have hb:=Complex.normSq_nonneg (C/q)
    have eq:γ*Complex.normSq (V+(p:ℂ)*chi r d lam z*C)+(d^2*lam*(lam+2)/(4*r^4))*Complex.normSq (C/q)=0:=zero
    have bs:Complex.normSq (C/q)=0:=by by_contra! h;nlinarith [mul_nonneg gp.le ha,mul_pos k (lt_of_le_of_ne hb (Ne.symm h))]
    have cs:C=0:=(div_eq_zero_iff.mp (Complex.normSq_eq_zero.mp bs)).resolve_right n
    rw [cs] at eq;simpa [q,gp.ne',Complex.normSq_eq_zero] using And.intro cs eq
  · rintro ⟨rfl,rfl⟩;simp [ingoingNorm]

#print axioms horizon_factorization
#print axioms horizon_norm
#print axioms ingoingNorm_zero_iff
end AdS4CFT3.Scalar.Thermal.Polar.Flux
