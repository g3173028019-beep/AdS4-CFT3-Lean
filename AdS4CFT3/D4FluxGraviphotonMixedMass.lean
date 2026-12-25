import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Genuine flux/metric mixing of the other TWO round-S⁷ vector towers

Standard physical input: the gauge-invariant Freund–Rubin quadratic
vector action of Hinterbichler, Levin & Zukowski, arXiv:1310.6353,
eq. (6.44), in its magnetic-dual form. R₇=1, R₄=1/2 gives
Ric₇=6, Ric₄=−12 and Q²=18 in their normalization. The 11d CS term
does not enter this sector: its linear F has at least two external legs.
Canonical normalization is B=√2 A for their metric vector A; C is the
dual six-form vector. The mass potential before diagonalization is
(λ−12) B² + (6B+√λ C)², not (λ−12) B²+λ C². Both physical modes are
mixtures, including the massless SO(8) isometry vector. Coexact one-form
harmonics of degree n+1 have λ=(n+2)(n+6) (unit sphere). The computed
eigenvalue pair belongs to distinct OSp supermultiplet levels n and n+2.
The action is an explicit reduction input, not derived from 11d GR here. -/
noncomputable section
namespace AdS4CFT3.D4FluxGraviphotonMixedMass
def lowRoot (n:ℕ):ℝ:=Real.sqrt (n+2)
def highRoot (n:ℕ):ℝ:=Real.sqrt (n+6)
def angular (n:ℕ):ℝ:=((n:ℝ)+2)*(n+6)
def speed (n:ℕ):ℝ:=lowRoot n*highRoot n
theorem low_sq (n:ℕ):(lowRoot n)^2=(n:ℝ)+2:=Real.sq_sqrt (by positivity)
theorem high_sq (n:ℕ):(highRoot n)^2=(n:ℝ)+6:=Real.sq_sqrt (by positivity)
theorem coexact_root (n:ℕ):Real.sqrt (angular n)=speed n:=by
  unfold angular speed lowRoot highRoot;rw [Real.sqrt_mul (by positivity)]
theorem root_sq (n:ℕ):(speed n)^2=angular n:=by
  unfold speed angular;rw [mul_pow,low_sq,high_sq]
def low (n:ℕ):ℝ:=(n:ℝ)*(n+2)
def high (n:ℕ):ℝ:=((n:ℝ)+6)*(n+8)
def flux:ℝ:=3*Real.sqrt 2
theorem flux_sq:flux^2=18:=by unfold flux;rw [mul_pow,Real.sq_sqrt (by positivity)];norm_num
theorem canonical_flux:Real.sqrt 2*flux=6:=by
  unfold flux;nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
/-- With the fields in eq. (6.44), only the metric kinetic term has a
factor two. These scalar products can be polarized componentwise before
contracting with the inverse Lorentzian metric. -/
def sourcePotential (e A C:ℝ):ℝ:=(e-2*(-12)-2*flux^2)*A^2+2*(flux*A+Real.sqrt e*C/2)^2
def potential (n:ℕ) (B C:ℝ):ℝ:=(angular n-12)*B^2+(6*B+speed n*C)^2
theorem normalize (n:ℕ) (B C:ℝ):
    2*sourcePotential (angular n) (B/Real.sqrt 2) C=potential n B C := by
  have S:(Real.sqrt 2)^2=(2:ℝ):=Real.sq_sqrt (by norm_num)
  have P:Real.sqrt 2≠0:=by positivity
  rw [sourcePotential,flux_sq,coexact_root,potential,flux]
  field_simp [P]
  nlinarith only [S,congrArg (fun x:ℝ=>x*(angular n-12)*B^2) S]
def first (n:ℕ) (B C:ℝ):ℝ:=(angular n+24)*B+6*speed n*C
def second (n:ℕ) (B C:ℝ):ℝ:=6*speed n*B+angular n*C
/-- Direct polarization of the action fixes BOTH off-diagonal signs. -/
theorem bilinear (n:ℕ) (B C b c:ℝ):
    potential n (B+b) (C+c)-potential n B C-potential n b c=
       2*(first n B C*b+second n B C*c) := by
  unfold potential first second
  linear_combination 2*C*c*root_sq n
def light (n:ℕ) (B C:ℝ):ℝ:=lowRoot n*B-highRoot n*C
def heavy (n:ℕ) (B C:ℝ):ℝ:=highRoot n*B+lowRoot n*C
def scale (n:ℕ):ℝ:=2*((n:ℝ)+4)
theorem scale_pos (n:ℕ):0<scale n:=by unfold scale;positivity
theorem norm (n:ℕ):(lowRoot n)^2+(highRoot n)^2=scale n:=by rw [low_sq,high_sq,scale];ring
theorem orthogonal (n:ℕ) (B C b c:ℝ):light n B C*light n b c+heavy n B C*heavy n b c=
    scale n*(B*b+C*c):=by unfold light heavy;linear_combination (B*b+C*c)*norm n
theorem restore_B (n:ℕ) (B C:ℝ):lowRoot n*light n B C+highRoot n*heavy n B C=scale n*B:=by
  unfold light heavy;linear_combination B*norm n
theorem restore_C (n:ℕ) (B C:ℝ): -highRoot n*light n B C+lowRoot n*heavy n B C=scale n*C:=by
  unfold light heavy;linear_combination C*norm n
theorem complete (n:ℕ) (B C:ℝ):light n B C=0 ∧heavy n B C=0 ↔B=0 ∧C=0:=by
  constructor
  · rintro ⟨E,F⟩
    have a:=restore_B n B C;have b:=restore_C n B C
    rw [E,F] at a b;simp only [mul_zero,add_zero] at a b
    exact ⟨(mul_eq_zero.mp a.symm).resolve_left (scale_pos n).ne',
      (mul_eq_zero.mp b.symm).resolve_left (scale_pos n).ne'⟩
  · rintro ⟨rfl,rfl⟩;simp [light,heavy]
theorem light_mass (n:ℕ) (B C:ℝ):
    light n (first n B C) (second n B C)=low n*light n B C:=by
  unfold light first second speed angular low
  linear_combination 6*(highRoot n)*C*low_sq n-6*(lowRoot n)*B*high_sq n
theorem heavy_mass (n:ℕ) (B C:ℝ):
    heavy n (first n B C) (second n B C)=high n*heavy n B C:=by
  unfold heavy first second speed angular high
  linear_combination 6*(highRoot n)*B*low_sq n+6*(lowRoot n)*C*high_sq n
theorem diagonal_action (n:ℕ) (B C:ℝ):
    scale n*potential n B C=low n*(light n B C)^2+high n*(heavy n B C)^2 := by
  have E:potential n B C=first n B C*B+second n B C*C:=by
    unfold potential first second;linear_combination C^2*root_sq n
  rw [E,←orthogonal,light_mass,heavy_mass];ring
theorem lowest (n:ℕ):low n=0 ↔n=0 := by
  have P:(n:ℝ)+2≠0:=by positivity
  rw [low,mul_eq_zero];simp [P]
theorem separated (n:ℕ):high n-low n=12*((n:ℝ)+4):=by unfold low high;ring
/-- The ordinary AdS vector law is m²L²=(Δ−1)(Δ−2). The lower
solution Δ<2 is excluded by the spin-one unitarity bound here. -/
theorem dimensions (n:ℕ) (Δ:ℝ) (U:2≤Δ):
    ((Δ-1)*(Δ-2)=low n/4 ↔Δ=2+(n:ℝ)/2) ∧
    ((Δ-1)*(Δ-2)=high n/4 ↔Δ=5+(n:ℝ)/2) := by
  have N:(0:ℝ)≤n:=by positivity
  constructor
  · constructor
    · intro e;have f:(Δ-(2+(n:ℝ)/2))*(Δ-1+(n:ℝ)/2)=0:=by unfold low at e;linear_combination e
      rcases mul_eq_zero.mp f with a|a <;>linarith
    · rintro rfl;unfold low;ring
  · constructor
    · intro e;have f:(Δ-(5+(n:ℝ)/2))*(Δ+2+(n:ℝ)/2)=0:=by unfold high at e;linear_combination e
      rcases mul_eq_zero.mp f with a|a <;>linarith
    · rintro rfl;unfold high;ring
end AdS4CFT3.D4FluxGraviphotonMixedMass
#print axioms AdS4CFT3.D4FluxGraviphotonMixedMass.diagonal_action
#print axioms AdS4CFT3.D4FluxGraviphotonMixedMass.dimensions
