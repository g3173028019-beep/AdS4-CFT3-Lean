import AdS4CFT3.M2TwoDisplacedRegulatorRemoval
/-! # Canonical two-mass ABJM partition for every positive integer CS level
At general k the Abel/Fresnel normalization of the signed Fourier gas
is exactly 1/(k^N N!). The two physical masses are the two literal
chiral displacements d_i=−π m_i, not two copies of a one-source fit.
The mass axes recover the previously defined original one-mass integral;
the N=1 partition is the direct product of the two sech factors / k.
The mirror derivation does not assert positivity with two real sources. -/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset

def spectralTwoMass (k n:ℕ)(a b:ℝ):ℂ:=
  ((n.factorial:ℂ)*(k:ℂ)^n)⁻¹*alt n (csLevel k) (-π*b) (-π*a)

theorem positive_level_absolute_prefactor {k:ℕ}(hk:0<k)(n:ℕ):
    originalPref n*(n.factorial:ℂ)*((π/csLevel k:ℝ):ℂ)^n=
      ((n.factorial:ℂ)*(k:ℂ)^n)⁻¹:=by
  have nz:(2*(π:ℂ))≠0:=mul_ne_zero (by norm_num) (by exact_mod_cast pi_pos.ne')
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have fn:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have h:=norm_cancel (k:=k) (n:=n) hk
  rw [←mul_pow,show (2*(π:ℂ))⁻¹*(2*(π:ℂ)*k)=k by field_simp [nz]] at h
  apply (mul_left_inj' (pow_ne_zero n kn)).mp
  rw [h,mul_inv_rev];field_simp [fn,kn]

theorem original_two_node_limit {k:ℕ}(hk:0<k)(n:ℕ)(a b:ℝ):
    Tendsto (doubleAbel k n (-π*a) (-π*b)) (𝓝[>] 0) (𝓝 (spectralTwoMass k n a b)):=by
  have h:=canonical_two_flavor_limit hk n (-π*a) (-π*b)
  simpa only [spectralTwoMass,positive_level_absolute_prefactor hk] using h

theorem exact_level_mass_transposition (k n:ℕ)(a b:ℝ):
    spectralTwoMass k n a b=spectralTwoMass k n b a:=by
  unfold spectralTwoMass;rw [full_signed_exchange n (csLevel k) (-π*b) (-π*a)]

theorem both_original_mass_axes {k:ℕ}(hk:0<k)(n:ℕ)(m:ℝ):
    spectralTwoMass k n 0 m=partition k n m ∧ spectralTwoMass k n m 0=partition k n m:=by
  have t:=original_two_node_limit hk n 0 m
  have h:Tendsto (abel k n (-π*m)) (𝓝[>] 0) (𝓝 (spectralTwoMass k n 0 m)):=by
    have same:doubleAbel k n (-π*0) (-π*m)=abel k n (-π*m):=by funext e;rw [mul_zero,same_zero_first]
    rwa [same] at t
  have ax:=tendsto_nhds_unique h (original_characteristic hk n m)
  exact ⟨ax,(exact_level_mass_transposition k n m 0).trans ax⟩

theorem shifted_transpose {n:ℕ}(q:Vec n)(s:ℝ):
    hyperMatrix (fun i=>q i+(-s)) q=(hyperMatrix (fun i=>q i+s) q).transpose:=by
  ext i j;simp only [hyperMatrix,Matrix.of_apply,Matrix.transpose_apply,boltz]
  rw [show (q i+ -s-q j)/2= -((q j+s-q i)/2) by ring,cosh_neg]

theorem source_reflects_minor {n:ℕ}(q:Vec n)(s:ℝ):
    hyperRatio (fun i=>q i+(-s)) q=hyperRatio (fun i=>q i+s) q:=by
  rw [←hyperbolic_cauchy,←hyperbolic_cauchy,shifted_transpose,Matrix.det_transpose]

theorem signed_transform_even_link (n:ℕ)(a d t:ℝ):alt n a d (-t)=alt n a d t:=by
  rw [actual_displaced_density,actual_displaced_density]
  apply integral_congr_ae;exact .of_forall (fun q=>by
    change _*(_*(hyperRatio (fun i=>(nodes a q).1 i+ -t) (nodes a q).1:ℂ))=_
    rw [source_reflects_minor];rfl)

theorem signed_transform_even_phase (n:ℕ)(a d t:ℝ):alt n a (-d) t=alt n a d t:=by
  rw [full_signed_exchange n a (-d) t,signed_transform_even_link,full_signed_exchange n a t d]

theorem conjugation_of_native_sum (n:ℕ)(a d t:ℝ):conj (alt n a d t)=alt n a (-d) t:=by
  rw [actual_displaced_density,actual_displaced_density,←integral_conj]
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro q
  simp only [map_mul,dualSingle,map_prod,Complex.conj_ofReal,twist,char_conj]

theorem physical_two_source_reality {k:ℕ}(n:ℕ)(a b:ℝ):
    ((spectralTwoMass k n a b).re:ℂ)=spectralTwoMass k n a b:=by
  apply Complex.conj_eq_iff_re.mp
  simp only [spectralTwoMass,map_mul,map_inv₀,map_pow,map_natCast,conjugation_of_native_sum,signed_transform_even_phase]

theorem independent_even_masses (k n:ℕ)(a b:ℝ):
    spectralTwoMass k n (-a) b=spectralTwoMass k n a b ∧
      spectralTwoMass k n a (-b)=spectralTwoMass k n a b:=by
  simp only [spectralTwoMass,mul_neg,signed_transform_even_link,signed_transform_even_phase,and_self]

theorem single_fugacity_letter (a t:ℝ)(q:Vec 1):
    hyperRatio (move t (nodes a q)).1 (nodes a q).2=boltz t:=by
  rw [←hyperbolic_cauchy,Matrix.det_fin_one]
  change boltz ((q 0/(2*a)+t)-q 0/(2*a))=boltz t
  congr 1;ring

theorem single_complete_fourier (a d t:ℝ):alt 1 a d t=(boltz t:ℂ)*(boltz d:ℂ):=by
  rw [actual_displaced_density]
  simp_rw [single_fugacity_letter]
  have e(q:Vec 1):twist d q*(dualSingle q*(boltz t:ℂ))=(boltz t:ℂ)*(dualSingle q*chars (fun _=>d) q):=by
    rw [twist_prod,chars];ring
  simp_rw [e,integral_const_mul,chars_inverse]
  simp

theorem exact_one_M2_two_mass {k:ℕ}(hk:0<k)(mA mB:ℝ):
    spectralTwoMass k 1 mA mB=
      ((4*(k:ℝ)*cosh (π*mA/2)*cosh (π*mB/2):ℝ):ℂ)⁻¹:=by
  rw [spectralTwoMass,single_complete_fourier]
  simp only [boltz,neg_mul,neg_div,cosh_neg,Nat.factorial_one,Nat.cast_one,pow_one,one_mul,
    Complex.ofReal_inv,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_mul]
  have nz:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have na:((cosh (π*mA/2):ℝ):ℂ)≠0:=by exact_mod_cast (cosh_pos _).ne'
  have nb:((cosh (π*mB/2):ℝ):ℂ)≠0:=by exact_mod_cast (cosh_pos _).ne'
  push_cast;field_simp [nz,na,nb] <;>ring

#print axioms original_two_node_limit
#print axioms physical_two_source_reality
#print axioms exact_one_M2_two_mass
end AdS4CFT3.MassGas.TwoSource
