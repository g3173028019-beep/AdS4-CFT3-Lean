import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectors
import AdS4CFT3.TwistedABJMActualAllGenusWilsonSelection
/-! # All-genus genuine determinant-sector indices and exact Fourier projection

A determinant insertion is the actual product of the upper holonomy
eigenvalues divided by the product of lower eigenvalues. Its normalized
integer powers are center neutral. For each normalized kth-root label
ρ, the exact projection onto its actual regular active orbits is the
finite Fourier sum of these physical determinant moments. The
antiunitary symmetry preserves ρ (not merely a pair of different
sectors), so every sector's complete signed index is separately real
for physical unit parameters. It may have internal sign cancellation
and may have either sign. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a ρ:ℂ}{Y H:Flavors}

def actualDeterminantSectorIndex(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(a ρ:ℂ):ℂ:=
  actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H
    (fun o=>if actualNormalizedRelativeDet a o=ρ then 1 else 0)

def actualDeterminantMoment(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors)(a:ℂ)(m:ℕ):ℂ:=
  actualAllGenusInsertedIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H
    (fun o=>actualNormalizedRelativeDet a o^m)

theorem actual_determinant_sector_real_conj(hk:0<k)(T:‖τ‖=1)
    (U:∀b,‖Y b‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a ρ:ℂ):
    conj (actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a ρ)=
      actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a ρ:=by
  obtain ⟨ell,L,Uell⟩:=unit_tau_compensation_exists hk T
  have nell:ell≠0:=by intro E;rw [E,norm_zero] at Uell;exact zero_ne_one Uell
  let ny:=unit_chemical_ne_zero U
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let e:Equiv.Perm X:=Function.Involutive.toPerm _ (compensated_anti_orbit_involutive T nell L Uell U B)
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let f:X→ℂ:=fun o=>if actualNormalizedRelativeDet a o=ρ then 1 else 0
  unfold actualDeterminantSectorIndex actualAllGenusInsertedIndex
  change conj (∑o:X,f o*w o)=∑o:X,f o*w o
  rw [map_sum]
  calc
    _=∑o:X,f (e o)*w (e o):=by
      apply sum_congr rfl
      intro o _
      rw [map_mul,show w (e o)=conj (w o) from compensated_anti_orbital_weight T nell L U B HL g n Bn o]
      have E:actualNormalizedRelativeDet a (e o)=actualNormalizedRelativeDet a o:=
        actual_normalized_relative_det_anti hk T nell L U B a o
      unfold f
      rw [E]
      split_ifs <;>simp
    _=_:=Equiv.sum_comp e (fun o=>f o*w o)

theorem actual_determinant_sector_real(hk:0<k)(T:‖τ‖=1)
    (U:∀b,‖Y b‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a ρ:ℂ):
    (actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn (unit_chemical_ne_zero U) B H a ρ).im=0:=by
  have E:=congrArg Complex.im (actual_determinant_sector_real_conj (N:=N) hk T U B HL g n Bn a ρ)
  simp only [Complex.conj_im] at E
  linarith

theorem actual_determinant_fourier_indicator(hk:0<k){D ρ:ℂ}(A:D^k=1)(B:ρ^k=1):
    (∑m∈range k,(D/ρ)^m)/(k:ℂ)=if D=ρ then 1 else 0:=by
  have nr:ρ≠0:=by intro E;rw [E,zero_pow hk.ne'] at B;exact zero_ne_one B
  have K:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  by_cases E:D=ρ
  · rw [E,div_self nr,if_pos rfl]
    simp [K]
  · have F:(D/ρ)^k=1:=by rw [div_pow,A,B,div_one]
    have Q:D/ρ-1≠0:=sub_ne_zero.mpr (by intro H;exact E ((div_eq_one_iff_eq nr).mp H))
    have I:=geom_sum_mul (D/ρ) k
    rw [F,sub_self] at I
    have Z:∑m∈range k,(D/ρ)^m=0:=(mul_eq_zero.mp I).resolve_right Q
    rw [Z,zero_div,if_neg E]

theorem actual_determinant_sector_fourier(hk:0<k)(A:a^k=τ)(R:ρ^k=1)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a ρ=
      (∑m∈range k,ρ⁻¹^m*actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m)/(k:ℂ):=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let D:X→ℂ:=actualNormalizedRelativeDet a
  unfold actualDeterminantSectorIndex actualDeterminantMoment actualAllGenusInsertedIndex
  change (∑o:X,(if D o=ρ then 1 else 0)*w o)=
    (∑m∈range k,ρ⁻¹^m*(∑o:X,D o^m*w o))/(k:ℂ)
  calc
    _=∑o:X,((∑m∈range k,(D o/ρ)^m)/(k:ℂ))*w o:=by
      apply sum_congr rfl
      intro o _
      rw [actual_determinant_fourier_indicator hk (actual_normalized_relative_det_root A o) R]
    _=(∑o:X,∑m∈range k,(D o/ρ)^m*w o)/(k:ℂ):=by
      simp_rw [div_mul_eq_mul_div,←sum_mul,sum_div]
    _=(∑m∈range k,∑o:X,(D o/ρ)^m*w o)/(k:ℂ):=by rw [sum_comm]
    _=_:=by
      congr 1
      apply sum_congr rfl
      intro m _
      rw [mul_sum]
      apply sum_congr rfl
      intro o _
      rw [div_pow,inv_pow,div_eq_mul_inv]
      ring

theorem actual_determinant_moment_period(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(m:ℕ):
    actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a (m+k)=
      actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a m:=by
  unfold actualDeterminantMoment actualAllGenusInsertedIndex
  apply sum_congr rfl
  intro o _
  simp only [pow_add,actual_normalized_relative_det_root A,mul_one]

theorem actual_determinant_moment_zero
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(a:ℂ):
    actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a 0=
      originalActiveAllGenusIndex g n Bn N k τ ny B H:=by
  unfold actualDeterminantMoment actualAllGenusInsertedIndex originalActiveAllGenusIndex
  simp only [pow_zero,one_mul]

#print axioms actual_determinant_sector_real
#print axioms actual_determinant_sector_fourier
#print axioms actual_determinant_moment_period
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
