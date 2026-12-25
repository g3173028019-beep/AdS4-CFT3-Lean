import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectorDecomposition
/-! # Physical determinant moment Parseval identity

For the actual entire active spectrum at positive level,
let Z_ρ be each normalized relative determinant-sector sum and
M_m its actual determinant Wilson insertion of order m.
The verified complete Fourier decomposition implies
  Σ_{m=0}^{k−1} |M_m|² = k Σ_{ρ∈μ_k} |Z_ρ|².
Thus cancellation among distinct determinant sectors cannot cancel
ALL determinant insertions unless every sector sum vanishes.
This is true for the original complex weights without a positivity
assumption, and says nothing about cancellations inside a sector.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a:ℂ}{Y H:Flavors}

theorem actual_determinant_label_norm(hk:0<k)(ρ:rootsOfUnity k ℂ):‖(ρ.val:ℂ)‖=1:=by
  have E:‖(ρ.val:ℂ)‖^k=(1:ℝ)^k:=by rw [←norm_pow,actual_center_root_phase,norm_one,one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').mp E

theorem actual_determinant_label_orthogonality(hk:0<k)(ρ σ:rootsOfUnity k ℂ):
    ∑m∈range k,((ρ.val:ℂ)*conj (σ.val:ℂ))^m=if ρ=σ then (k:ℂ) else 0:=by
  rw [←Complex.inv_eq_conj (actual_determinant_label_norm hk σ),←div_eq_mul_inv]
  have E:=actual_determinant_fourier_indicator hk (actual_center_root_phase ρ) (actual_center_root_phase σ)
  have K:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have Q:= (div_eq_iff K).mp E
  by_cases H:ρ=σ
  · subst σ
    simpa using Q
  · have h:(ρ.val:ℂ)≠(σ.val:ℂ):=fun E=>H (Subtype.ext (Units.ext E))
    simpa only [if_neg h,if_neg H,zero_mul] using Q

theorem actual_determinant_parseval_complex(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    let M:=actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a
    let Z:=fun ρ:rootsOfUnity k ℂ=>actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val
    (∑m∈range k,M m*conj (M m))=(k:ℂ)*(∑ρ:rootsOfUnity k ℂ,Z ρ*conj (Z ρ)):=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  let M:=actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a
  let Z:=fun ρ:rootsOfUnity k ℂ=>actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val
  change (∑m∈range k,M m*conj (M m))=(k:ℂ)*(∑ρ:rootsOfUnity k ℂ,Z ρ*conj (Z ρ))
  have F(m:ℕ):M m=∑ρ:rootsOfUnity k ℂ,(ρ.val:ℂ)^m*Z ρ:=
    actual_determinant_moment_sector_decomposition hk A ny B g n Bn m
  calc
    _=∑m∈range k,∑ρ:rootsOfUnity k ℂ,∑σ:rootsOfUnity k ℂ,
      ((ρ.val:ℂ)*conj (σ.val:ℂ))^m*(Z ρ*conj (Z σ)):=by
      apply sum_congr rfl
      intro m _
      rw [F m,map_sum,sum_mul_sum]
      apply sum_congr rfl
      intro ρ _
      apply sum_congr rfl
      intro σ _
      simp only [map_mul,map_pow,mul_pow]
      ring
    _=∑ρ:rootsOfUnity k ℂ,∑σ:rootsOfUnity k ℂ,∑m∈range k,
      ((ρ.val:ℂ)*conj (σ.val:ℂ))^m*(Z ρ*conj (Z σ)):=by
      rw [sum_comm]
      apply sum_congr rfl
      intro ρ _
      rw [sum_comm]
    _=∑ρ:rootsOfUnity k ℂ,∑σ:rootsOfUnity k ℂ,
      (if ρ=σ then (k:ℂ) else 0)*(Z ρ*conj (Z σ)):=by
      apply sum_congr rfl
      intro ρ _
      apply sum_congr rfl
      intro σ _
      rw [←sum_mul,actual_determinant_label_orthogonality hk]
    _=∑ρ:rootsOfUnity k ℂ,(k:ℂ)*(Z ρ*conj (Z ρ)):=by
      apply sum_congr rfl
      intro ρ _
      calc
        _=(if ρ=ρ then (k:ℂ) else 0)*(Z ρ*conj (Z ρ)):=by
          apply sum_eq_single ρ
          · intro σ _ hσ
            rw [if_neg (Ne.symm hσ),zero_mul]
          · intro E
            exact False.elim (E (mem_univ _))
        _=_:=by simp
    _=_:=(mul_sum _ _ _).symm

theorem actual_determinant_parseval(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    let M:=actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a
    let Z:=fun ρ:rootsOfUnity k ℂ=>actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val
    (∑m∈range k,‖M m‖^2)=(k:ℝ)*(∑ρ:rootsOfUnity k ℂ,‖Z ρ‖^2):=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  have E:=actual_determinant_parseval_complex (N:=N) (H:=H) hk A ny B g n Bn
  simp_rw [Complex.mul_conj',←Complex.ofReal_pow,←Complex.ofReal_sum,←Complex.ofReal_natCast,←Complex.ofReal_mul] at E
  exact Complex.ofReal_injective E

theorem actual_determinant_all_moments_zero_iff_sectors_zero(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    (∀m<k,actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m=0)↔
      (∀ρ:rootsOfUnity k ℂ,actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ.val=0):=by
  constructor
  · intro E ρ
    rw [actual_determinant_sector_fourier hk A (actual_center_root_phase ρ) ny B g n Bn]
    have Q:(∑m∈range k,(ρ.val:ℂ)⁻¹^m*actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m)=0:=by
      apply sum_eq_zero
      intro m hm
      rw [E m (mem_range.mp hm),mul_zero]
    rw [Q,zero_div]
  · intro E m hm
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    rw [actual_determinant_moment_sector_decomposition hk A ny B g n Bn m]
    apply sum_eq_zero
    intro ρ _
    rw [E ρ,mul_zero]

#print axioms actual_determinant_parseval
#print axioms actual_determinant_all_moments_zero_iff_sectors_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
