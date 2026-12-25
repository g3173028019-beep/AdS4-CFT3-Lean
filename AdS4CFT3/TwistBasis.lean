import AdS4CFT3.QuarticGround
import AdS4CFT3.UnitaryTime

/-! # Null-polarized leading-twist scalars and their actual bulk waves
A highest-weight null direction makes all powers harmonic. Normalization
is fixed by the previously derived normalizable global-wave map, rather
than by stipulating the coincident contact amplitude. -/
namespace AdS4CFT3.TwistBasis
open CartesianHarmonics MvPolynomial BallEquation BallPBW BallJacobi JacobiNorm TraceShapovalov
open RadialNormDictionary FullGram PhysicalGram GlobalWave UniformRotation
open scoped BigOperators
noncomputable section

def u : CPoly := forward (X 0)
def ξ (i : Fin 3) : ℂ := ![1,Complex.I,0] i
theorem du (i : Fin 3) : pderiv i u=C (ξ i) := by
  fin_cases i <;> simp [u,forward,forwardVar,ξ,pderiv_X,Pi.single_apply]
theorem uh (n : ℕ) : (u^n).IsHomogeneous n := by
  rw [u,←map_pow];apply forward_homogeneous
  simpa using (isHomogeneous_X ℂ (0:Fin 3)).pow n

theorem ulap (n : ℕ) : lap (u^n)=0 := by
  change AngularCasimir.flatLaplacian ((forward (X 0))^n)=0
  rw [←map_pow,forward_laplace]
  simp [uvLap,pderiv_pow,pderiv_X,Pi.single_apply]

theorem raw_lower (Δ : ℝ) (i : Fin 3) (n : ℕ) :
    SingletonAction.KE (Δ:ℂ) i (u^(n+1))=
      (2*((Δ:ℂ)+n)*(n+1)*ξ i) • (u^n) := by
  change bdK _ _ _=_
  rw [K_hom_eq (Δ:ℂ) i (uh (n+1)),ulap,mul_zero,sub_zero,pderiv_pow,du,Nat.add_sub_cancel]
  rw [←C_mul']
  simp only [map_mul,map_add,map_ofNat,map_natCast,map_one,Nat.cast_succ];ring

def amp0 (Δ : ℝ) (n : ℕ) := (2:ℝ)^n*rising Δ n
theorem amp0_pos {Δ : ℝ} (hΔ : 0<Δ) (n : ℕ) : 0<amp0 Δ n :=
  mul_pos (pow_pos (by norm_num) _) (rising_pos hΔ n)
theorem amp0_succ (Δ : ℝ) (n : ℕ) : amp0 Δ (n+1)=2*(Δ+n)*amp0 Δ n := by
  unfold amp0;rw [pow_succ,rising_succ_right];ring

def Q (Δ : ℝ) (n : ℕ) : CPoly := (1/(amp0 Δ n:ℂ)) • (u^n)

theorem lower_succ {Δ : ℝ} (hΔ : 0<Δ) (i : Fin 3) (n : ℕ) :
    SingletonAction.KE (Δ:ℂ) i (Q Δ (n+1))=((n+1:ℂ)*ξ i) • Q Δ n := by
  simp only [Q,map_smul,raw_lower,smul_smul]
  congr 1;rw [amp0_succ];push_cast
  have hn : (amp0 Δ n:ℂ)≠0:=by exact_mod_cast (amp0_pos hΔ n).ne'
  have hd : (Δ:ℂ)+n≠0:=by exact_mod_cast (by positivity : 0<Δ+n).ne'
  field_simp [hn,hd] <;> ring

theorem lower_all {Δ : ℝ} (hΔ : 0<Δ) (i : Fin 3) (n : ℕ) :
    SingletonAction.KE (Δ:ℂ) i (Q Δ n)=((n:ℂ)*ξ i) • Q Δ (n-1) := by
  cases n with
  | zero =>
    simp only [Q,pow_zero,map_smul,Nat.cast_zero,zero_mul,zero_smul]
    change _ • bdK _ _ 1=0
    rw [show (1:CPoly)=C (1:ℂ) by simp,CanonicalShapovalov.Kzero,smul_zero]
  | succ n => simpa using lower_succ hΔ i n

def seed (n : ℕ) : ModeSeed := ⟨n,0,u^n,uh n,ulap n⟩
abbrev Point := ℝ×ℝ×PhysicalGram.S2
def base (Δ : ℝ) (p : Point) := phase Δ p.1*((Real.cos p.2.1)^Δ:ℝ)
def Z (p : Point) : ℂ := phase 1 p.1*(Real.sin p.2.1:ℂ)*realPoly u p.2.2

/-- The wave of the normalized tensor leg. -/
def atom (Δ : ℝ) (n : ℕ) (p : Point) : ℂ :=
  (1/(amp0 Δ n:ℂ))*wave Δ (seed n) p.1 p.2.1 p.2.2

theorem atom_value {Δ : ℝ} (hΔ : 0<Δ) (n : ℕ) (p : Point) :
    atom Δ n p=base Δ p*Z p^n := by
  rw [atom,wave_phase hΔ]
  have hpoly : hyperPoly Δ n 0=1 := by simp [hyperPoly,GlobalSpectrum.truncPoly,GlobalSpectrum.coeff_zero]
  have ham : amp Δ n 0=amp0 Δ n := by simp [amp,amp0,freq,a,GlobalSpectrum.coeff_zero]
  simp only [seed,freq,Nat.mul_zero,Nat.zero_add,ham,radial,hpoly,Polynomial.eval_one,mul_one,map_pow,ContinuousMap.pow_apply]
  rw [UnitaryTime.phase_energy,UnitaryTime.phase_nat]
  unfold base Z
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
  have hn : (amp0 Δ n:ℂ)≠0:=by exact_mod_cast (amp0_pos hΔ n).ne'
  field_simp [hn] <;>ring

#print axioms lower_all
#print axioms atom_value
end
end AdS4CFT3.TwistBasis
