import AdS4CFT3.MellinFlatSymbol
import AdS4CFT3.MellinFlatHyper
/-! # k=2 AdS₄ Mellin highest symbols in Planck units

The sign of each tree R⁴ vertex is displayed as η; its square enters the
second sector. Fixed-angle radial subtractions are arbitrary polynomials.
The flat map is the p=2 Penedones prescription with L=1 and ACR's k=2
Planck/c_T dictionary, not an assumed value of either one-loop cut. -/
namespace AdS4CFT3.MellinFlatMatching
open Real Filter MellinFlatPoleMaster MellinFlatBranch MellinFlatSymbol
open scoped Topology Polynomial
noncomputable section
def A:ℝ:=(2:ℝ)^(1/6:ℝ)
def B:ℝ:=(3:ℝ)^(1/3:ℝ)
def D:ℝ:=π^(1/6:ℝ)
theorem pos:0<A ∧ 0<B ∧ 0<D:=by unfold A B D;constructor <;>(try constructor) <;>positivity
theorem rp {z:ℝ}(hz:0≤z)(n m:ℕ): (z^(1/(m:ℝ)))^n=z^((n:ℝ)/m):=by
  rw [←rpow_mul_natCast hz];congr 1;ring
theorem powers:A^6=2 ∧ B^3=3 ∧ D^6=π:=by
  unfold A B D
  constructor
  · convert! rp (z:=2) (by norm_num) 6 6 using 1 <;>norm_num
  constructor
  · convert! rp (z:=3) (by norm_num) 3 3 using 1 <;>norm_num
  · convert! rp (z:=π) pi_pos.le 6 6 using 1 <;>norm_num
theorem radicals:sqrt 2=A^3 ∧ sqrt π=D^3:=by
  have t:=powers;have p:=pos
  constructor
  · apply (pow_left_inj₀ (sqrt_nonneg _) (pow_nonneg p.1.le 3) (by decide:2≠0)).1
    rw [sq_sqrt (by norm_num),←pow_mul];exact t.1.symm
  · apply (pow_left_inj₀ (sqrt_nonneg _) (pow_nonneg p.2.2.le 3) (by decide:2≠0)).1
    rw [sq_sqrt pi_pos.le,←pow_mul];exact t.2.2.symm
/-- One k=2 R⁴ factor, common to both computations, stripped of the
appropriate power of c_T. At k=2 it is the tree coefficient B⁴(2)/1120. -/
def wilson:ℝ:=1/(A^2*B^2*D^16)
theorem wilson_eq:wilson= (2:ℝ)^(1/3:ℝ)/((3:ℝ)^(2/3:ℝ)*(2:ℝ)^(2/3:ℝ)*π^(8/3:ℝ)):=by
  have a:A^2=(2:ℝ)^(1/3:ℝ):=by convert! rp (z:=2) (by norm_num) 2 6 using 1 <;>norm_num
  have b:B^2=(3:ℝ)^(2/3:ℝ):=by convert! rp (z:=3) (by norm_num) 2 3 using 1 <;>norm_num
  have a':A^4=(2:ℝ)^(2/3:ℝ):=by convert! rp (z:=2) (by norm_num) 4 6 using 1 <;>norm_num
  have d:D^16=π^(8/3:ℝ):=by convert! rp (z:=π) pi_pos.le 16 6 using 1 <;>norm_num
  rw [←a,←b,←a',←d,wilson];field_simp [pos.1.ne',pos.2.1.ne',pos.2.2.ne'] <;>ring
/-- Direction (-s,t) = u(1,T), eleven resolved highest symbols in each sector. -/
def rawMixed (η T σ τ:ℝ):=η*wilson*(4/sqrt π)*(655360/(3*π*sqrt π))*(-1:ℝ)^5*tensor11 (-1) T σ τ
def rawSquare (η T σ τ:ℝ):=η^2*wilson^2*(4/sqrt π)*(63078400*sqrt π)*(-1:ℝ)^8*tensor11 (-1) T σ τ
def CM:ℝ:=655360*A/(B^5*D^19)
def CS:ℝ:=63078400/(A*B^4*D^23)
theorem normalized (η T σ τ:ℝ):
    sqrt 2*C*rawMixed η T σ τ= -η*CM*Pflat (-1) T σ τ^2 ∧
    sqrt 2*C*rawSquare η T σ τ= η^2*CS*Pflat (-1) T σ τ^2:=by
  simp only [C,rawMixed,rawSquare,wilson,CM,CS,factor,radicals.1,radicals.2]
  simp only [←powers.2.2,←powers.2.1]
  constructor <;>field_simp [pos.1.ne',pos.2.1.ne',pos.2.2.ne'] <;>ring
theorem both (η T σ τ:ℝ)(P Q H P' Q':ℝ[X]):
    Tendsto (fun u:ℝ=>channel 8 (rawMixed η T σ τ) P Q H u/(u^8*sqrt u)) atTop
      (𝓝 (-η*CM*Pflat (-1) T σ τ^2)) ∧
    Tendsto (fun u:ℝ=>channel 11 (rawSquare η T σ τ) P' Q' 0 u/(u^11*sqrt u)) atTop
      (𝓝 (η^2*CS*Pflat (-1) T σ τ^2)):=by
  rw [←(normalized η T σ τ).1,←(normalized η T σ τ).2];exact ⟨subleading ..,subleading ..⟩
/-- 11d length from the k=2 flux dictionary, after the c_T powers cancel. -/
def lengthUnit:ℝ:=(3*π/1024)^(1/3:ℝ)
theorem length_eq:lengthUnit=B*D^2/A^20:=by
  have q:lengthUnit^3=3*π/1024:=by unfold lengthUnit;convert! rp (z:=3*π/1024) (by positivity) 3 3 using 1 <;>norm_num
  apply (pow_left_inj₀ (by unfold lengthUnit;positivity) (by positivity [pos.1,pos.2.1,pos.2.2]) (by decide:3≠0)).1
  rw [q,div_pow,mul_pow,←pow_mul,←pow_mul,powers.2.1,show 2*3=6 by decide,powers.2.2,
    show 20*3=6*10 by decide,pow_mul,powers.1];norm_num
/-- p=2, degrees 17/2 and 23/2: Γ((2a+1)/2) is Γ(9) and Γ(12). -/
def fluxMixed:ℝ:=π^2*sqrt π/(2^13*sqrt 2*Gamma 9)*lengthUnit^5
def fluxSquare:ℝ:=π^2*sqrt π/(2^16*sqrt 2*Gamma 12)*lengthUnit^7
theorem weights:fluxMixed*CM=π/66060288 ∧ fluxSquare*CS=π/231928233984:=by
  have g:Gamma 9=40320:=by convert! Gamma_nat_eq_factorial 8 using 1 <;>norm_num [Nat.factorial]
  have h:Gamma 12=39916800:=by convert! Gamma_nat_eq_factorial 11 using 1 <;>norm_num [Nat.factorial]
  rw [fluxMixed,fluxSquare,CM,CS,length_eq,radicals.1,radicals.2,g,h]
  have p:=powers
  have m:A^102=2^17:=by rw [show 102=6*17 by decide,pow_mul,p.1]
  have s:A^144=2^24:=by rw [show 144=6*24 by decide,pow_mul,p.1]
  constructor
  · calc _=655360*D^6/(2^13*40320*A^102):=by rw [←p.2.2];field_simp [pos.1.ne',pos.2.1.ne',pos.2.2.ne'] <;>ring
         _=_:=by rw [m,p.2.2];ring
  · calc _=63078400*B^3*D^6/(2^16*39916800*A^144):=by rw [←p.2.2];field_simp [pos.1.ne',pos.2.1.ne',pos.2.2.ne'] <;>ring
         _=_:=by rw [s,p.2.1,p.2.2];ring
#print axioms both
#print axioms weights
end
end AdS4CFT3.MellinFlatMatching
