import AdS4CFT3.MellinAllBPSFirstMixedAmplitudes
/-!
# Independent printed 3333 amplitude versus the general d=3 residue

The two angular numerators below are read from the worked 3333
example in section 4 of Alday–Zhou, not defined by evaluating the
general K×L×N formula. The comparison is on s+t+u=6, before any
specialization of σ,τ and before setting m=0.
-/
namespace AdS4CFT3.MellinBPS3333PublishedProjection
open Real
open MellinAllBPSPairedResidue (boson common paired shifted)
open MellinAllBPSFirstMixedAmplitudes (tensor first second)
open MellinAllBPSExchangeResidue (radial)
noncomputable section

def stress (s t u σ τ:ℝ):ℝ:=
  (t-3)*(u-3)+(s+2)*((t-3)*σ+(u-3)*τ)
def massive (s t u σ τ:ℝ):ℝ:=
  (t-3)*(u-3)+4*(s+3)*((s+2)*σ*τ-(t-3)*σ^2-(u-3)*τ^2)+
    (s+3)*((t-3)*σ+(u-3)*τ)-4*((t-3)*(u-15/4)*σ+(u-3)*(t-15/4)*τ)

theorem angular {s t u:ℝ} (shell:s+t+u=6) (σ τ:ℝ):
    first (shifted 3 3 t) (shifted 3 3 u) σ τ=8*stress s t u σ τ ∧
    second (shifted 3 3 t) (shifted 3 3 u) σ τ=24*massive s t u σ τ:=by
  have S:s=6-t-u:=by linarith
  rw [S];unfold first second shifted boson stress massive
  norm_num <;> constructor <;> ring

/-- The original pole denominator in each worked-example sum; an
inverse Gamma at a nonpositive integer is exactly zero. -/
def R (h m:ℕ):ℝ:=1/((m.factorial:ℝ)*Gamma (((3:ℝ)-h)/2-m)^2*Gamma ((h:ℝ)+3/2+m))

theorem printed_radial (h m:ℕ):radial (paired 3 3) (2*h) m=R h m:=by
  unfold radial R MellinAllBPSExchangeSupport.gate MellinAllBPSExchangeSupport.gap paired
  push_cast
  rw [show ((3:ℝ)+3-2*h)/4-m=(3-h)/2-m by ring,
    show (2*(h:ℝ)+3)/2+m=h+3/2+m by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,pow_two];ring

def unit (N:ℝ):ℝ:=sqrt (2*π)*N^(3/2:ℝ)

theorem weights {N:ℝ} (n:0<N) (m:ℕ):
    common N 3 3 1 m=(-27/(32*unit N))*R 1 m ∧
    common N 3 3 2 m=(2/(5*unit N))*R 2 m:=by
  have C:=MellinAllBPSFirstMixedAmplitudes.relative_constants n
  have row (h:ℕ):common N 3 3 h m*R h 0=common N 3 3 h 0*R h m:=by
    unfold common;rw [printed_radial,printed_radial];ring
  have S:=row 1;have H:=row 2
  rw [C.1] at S;rw [C.2.1] at H
  obtain ⟨g₁,g₃,g₅,g₇,G1,_,_,_⟩:=MellinAllBPSFirstMixedAmplitudes.discrete (sqrt π) rfl
  have W: R 1 0=4/(3*sqrt π) ∧ R 2 0=8/(15*π*sqrt π):=by
    have sqr: sqrt π^2=π:=sq_sqrt pi_pos.le
    have nz:sqrt π≠0:=(sqrt_pos.mpr pi_pos).ne'
    constructor <;> norm_num [R,G1,g₁,g₅,g₇] <;> rw [←sqr] <;> field_simp [nz] <;> ring
  rw [W.1] at S;rw [W.2] at H
  have sqr:sqrt π^2=π:=sq_sqrt pi_pos.le
  have nz:sqrt π≠0:=(sqrt_pos.mpr pi_pos).ne'
  have n2:sqrt (2:ℝ)≠0:=(sqrt_pos.mpr (by norm_num)).ne'
  have nn:N^(3/2:ℝ)≠0:=(rpow_pos_of_pos n _).ne'
  unfold unit
  rw [sqrt_mul (by norm_num:0≤(2:ℝ))]
  rw [←sqr] at S H ⊢
  field_simp [nz,n2,nn] at S H ⊢
  constructor
  · linarith only [S]
  · linarith only [H]

/-- Both printed s-channel summands, including exact sign and absolute
normalization, agree level by level for every physical large M2 charge. -/
theorem two_terms {N s t u:ℝ} (n:0<N) (shell:s+t+u=6) (σ τ:ℝ) (m:ℕ):
    tensor N 3 3 1 m t u σ τ/(s-1-2*m)=
      (-27/(4*unit N))*R 1 m*stress s t u σ τ/(s-1-2*m) ∧
    tensor N 3 3 2 m t u σ τ/(s-2-2*m)=
      (48/(5*unit N))*R 2 m*massive s t u σ τ/(s-2-2*m):=by
  obtain ⟨A,B⟩:=angular shell σ τ
  obtain ⟨C,D⟩:=weights n m
  rw [MellinAllBPSFirstMixedAmplitudes.first_source (by decide),
    MellinAllBPSFirstMixedAmplitudes.second_source (by decide),A,B,C,D]
  constructor <;> ring

#print axioms two_terms
end
end AdS4CFT3.MellinBPS3333PublishedProjection
