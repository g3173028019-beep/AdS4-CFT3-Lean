import AdS4CFT3.MellinAllBPSFirstMixedAmplitudes
import AdS4CFT3.MellinAllBPSCanonicalCubic
/-!
# The entire 22kk direct s-channel, in its absolute M2 normalization

Alday–Zhou's worked 22kk expression and their general four-external
formula are independent transcriptions. Legendre duplication at the
cubic ends leaves exactly one linear power of k; it is not an
arbitrary extrapolation of 2222 or 2244. The odd/even cutoff is
an inverse-Gamma zero distinct from polarization-dependent zeros.
-/
namespace AdS4CFT3.MellinBPS22kkStressAbsolute
open Real Finset
open MellinAllBPSExchangeSupport (transmits gate gap dead)
open MellinAllBPSExchangeResidue (radial ends)
open MellinAllBPSPairedResidue (paired common shifted boson multiplier)
open MellinAllBPSFirstMixedAmplitudes (first tensor)
noncomputable section

theorem support {k:ℕ} (hk:2≤k):transmits (paired 2 k) 2:=by
  simp [transmits,paired,MellinAllBPSExchangeSupport.low,MellinAllBPSExchangeSupport.high,Nat.dist]
  omega

theorem stopping {k:ℕ} (hk:2≤k) (m:ℕ):
    radial (paired 2 k) 2 m=0 ↔ k%2=1 ∧ k≤2*m+1:=by
  rw [MellinAllBPSExchangeResidue.radial_iff (support hk)]
  unfold paired dead;omega

def gammaRow (k m:ℕ):ℝ:=1/((m.factorial:ℝ)*Gamma (((k:ℝ)-1)/2-m)*
    Gamma ((1:ℝ)/2-m)*Gamma (5/2+(m:ℝ)))

theorem radial_source (k m:ℕ):radial (paired 2 k) 2 m=gammaRow k m:=by
  unfold radial gammaRow gate gap paired
  norm_num only [Nat.cast_ofNat]
  rw [show ((2:ℝ)+2-2)/4=1/2 by norm_num,show ((k:ℝ)+k-2)/4=(k-1)/2 by ring,
    show ((2:ℝ)+3)/2=5/2 by norm_num]
  simp only [div_eq_mul_inv,mul_inv_rev];ring

/-- Transparent retention of the physical three-point Gamma quotient,
prior to the use of its independent stress-multiplet Ward law. -/
theorem metric {k:ℕ} (hk:2≤k):
    ((k+1).factorial:ℝ)/(Gamma (((k:ℝ)+1)/2+1)*Gamma ((k:ℝ)/2))=
      (2:ℝ)^k*(k:ℝ)/sqrt π:=by
  have Q:=MellinAllBPSCanonicalCubic.stress_form (a:=(k:ℝ))
    (by exact_mod_cast (show 0<k by omega))
  have G:Gamma ((k:ℝ)+2)=((k+1).factorial:ℝ):=by
    convert Gamma_nat_eq_factorial (k+1) using 1 <;> push_cast <;> ring
  unfold MellinAllBPSCanonicalCubic.form at Q
  norm_num only [Nat.cast_one,show ((k:ℝ)-1+1)/2=k/2 by ring,rpow_natCast,G] at Q
  exact Q

def unit (N:ℝ):ℝ:=sqrt (2*π)*N^(3/2:ℝ)

theorem absolute {k:ℕ} (hk:2≤k) {N:ℝ} (hN:0<N) (m:ℕ):
    common N 2 k 1 m=(-3*(k:ℝ)/(16*unit N))*gammaRow k m:=by
  obtain ⟨_,_,GG,_,G1,_,_,_⟩:=MellinAllBPSFirstMixedAmplitudes.discrete (sqrt π) rfl
  have W:=metric hk
  have hK:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have h0:Gamma (((k:ℝ)+1)/2+1)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  have h1:Gamma ((k:ℝ)/2)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  have h2:sqrt (2:ℝ)≠0:=(sqrt_pos.mpr (by norm_num)).ne'
  have hP:sqrt π≠0:=(sqrt_pos.mpr pi_pos).ne'
  have hM:N^(3/2:ℝ)≠0:=(rpow_pos_of_pos hN _).ne'
  have g:ends (paired 2 k) 2=Gamma ((k:ℝ)/2)*(3/4*sqrt π)*Gamma (((k:ℝ)+1)/2+1):=by
    unfold ends paired
    norm_num only [Nat.cast_ofNat,show (((2:ℝ)+2-2+2)/4)=1 by norm_num,
      show ((2:ℝ)+2+2+4)/4=5/2 by norm_num,G1,GG,one_mul]
    rw [show ((k:ℝ)+k-2+2)/4=k/2 by ring,show ((k:ℝ)+k+2+4)/4=(k+1)/2+1 by ring]
  unfold common unit
  rw [MellinAllBPSFirstMixedAmplitudes.paired_scale]
  norm_num only [Nat.reduceMul,Nat.cast_one,pow_one,one_mul,Nat.reduceAdd,Nat.factorial_succ,
    Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_one,add_comm 7 k,pow_add,Nat.reducePow]
  rw [g,radial_source,sqrt_mul (by norm_num:0≤(2:ℝ))]
  have hT:(2:ℝ)^k≠0:=by positivity
  field_simp [h0,h1,h2,hP,hM,hT] at W ⊢
  linear_combination (norm:=ring) -3*gammaRow k m*W

def polynomial (k:ℕ) (s t u σ τ:ℝ):ℝ:=
  (2*t-k-2)*(2*u-k-2)+4*(s+2)*(σ*(t-(k:ℝ)/2-1)+τ*(u-(k:ℝ)/2-1))

theorem weighted {k:ℕ} (hk:2≤k) (N t u σ τ:ℝ) (m:ℕ):tensor N 2 k 1 m t u σ τ=
    common N 2 k 1 m*first (shifted 2 k t) (shifted 2 k u) σ τ:=by
  unfold tensor
  simp_rw [MellinAllBPSPairedResidue.factor N hk]
  norm_num [first,Finset.sum_range_succ,multiplier];ring

theorem literal {k:ℕ} {s t u:ℝ} (H:s+t+u=k+2) (σ τ:ℝ):
    first (shifted 2 k t) (shifted 2 k u) σ τ=2*polynomial k s t u σ τ:=by
  rw [show s=(k:ℝ)+2-t-u by linarith]
  unfold first shifted boson polynomial;push_cast;ring

theorem published {k:ℕ} (hk:2≤k) {N s t u:ℝ} (hN:0<N) (H:s+t+u=k+2)
    (σ τ:ℝ) (m:ℕ):tensor N 2 k 1 m t u σ τ/(s-1-2*m)=
      (-3*(k:ℝ)/(8*unit N))*gammaRow k m*polynomial k s t u σ τ/(s-1-2*m):=by
  rw [weighted hk,absolute hk hN,literal H];ring

#print axioms stopping
#print axioms published
end
end AdS4CFT3.MellinBPS22kkStressAbsolute
