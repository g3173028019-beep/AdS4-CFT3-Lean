import AdS4CFT3.TwistedFiniteOrbitSum
/-! # The full nonzero genus-three Bethe-orbit sum is exactly real
Conjugating and exchanging the two gauge tuples is an involution on all
regular Bethe vacua, not just within the principal chamber. Opposite orbit
weights are conjugate, so the full finite sum is real. This does not assert
positivity: a non-fixed pair contributes twice a possibly negative real part. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Finset Set
def anti {N:ℕ}(z:Point N)(u:Cartan N):ℂ:=starRingEnd ℂ (z (exch N u))
theorem anti_twice {N:ℕ}(z:Point N):anti (anti z)=z:=by funext u;cases u <;>simp [anti,exch]
theorem anti_perm {N:ℕ}(z:Point N)(g:Weyl N):anti (act g z)=act (g.2,g.1) (anti z):=by funext u;cases u <;>rfl
private theorem anti_ratio {N:ℕ}(z:Point N)(i j:Fin N):starRingEnd ℂ (z (high j)/z (low i))=((anti z) (high i)/(anti z) (low j))⁻¹:=by
  simp only [map_div₀,inv_div];rfl
private theorem anzn {N:ℕ}{z:Point N}(nz:∀u,z u≠0)(u:Cartan N):anti z u≠0:=by simp [anti,nz]
theorem anti_mult {N k:ℕ}{z:Point N}(nz:∀u,z u≠0)(u:Cartan N):
    starRingEnd ℂ (multiplicative k z u)=multiplicative k (anti z) (exch N u):=by
  have ch(i j:Fin N):starRingEnd ℂ (FiniteBethe.hyper (z (high j)/z (low i)))=FiniteBethe.hyper (anti z (high i)/anti z (low j)):=by
    rw [hyper_conj,anti_ratio,hyper_reciprocal (div_ne_zero (anzn nz _) (anzn nz _)),inv_inv]
  cases u with
  | inl i=>change starRingEnd ℂ (z (low i)^k*(∏j,FiniteBethe.hyper (z (high j)/z (low i))))=_
           simp only [map_mul,map_pow,map_prod,ch];rfl
  | inr j=>change starRingEnd ℂ (z (high j)^k*(∏i,FiniteBethe.hyper (z (high j)/z (low i))))=_
           simp only [map_mul,map_pow,map_prod,ch];rfl
private theorem anti_G {N:ℕ}{z:Point N}(nz:∀u,z u≠0)(i j:Fin N):starRingEnd ℂ (G z i j)= -G (anti z) j i:=by
  unfold G;rw [scatter_conj,anti_ratio,scatter_reciprocal (div_ne_zero (anzn nz _) (anzn nz _))]
theorem anti_j {N:ℕ}(k:ℕ){z:Point N}(nz:∀u,z u≠0)(u v:Cartan N):
    starRingEnd ℂ (jMatrix k (G z) u v)=jMatrix k (G (anti z)) (exch N u) (exch N v):=by
  cases u <;>cases v <;>simp [jMatrix,exch,apply_ite,map_sub,map_add,map_sum,anti_G nz,Finset.sum_neg_distrib] <;>split_ifs <;>simp_all [sub_eq_add_neg]
theorem anti_det {N:ℕ}(k:ℕ){z:Point N}(nz:∀u,z u≠0):starRingEnd ℂ (ordinaryAt k z).det=(ordinaryAt k (anti z)).det:=by
  have mat:(starRingEnd ℂ).mapMatrix (ordinaryAt k z)=(ordinaryAt k (anti z)).submatrix (exch N) (exch N):=by
    ext u v;change starRingEnd ℂ (ordinaryAt k z u v)=ordinaryAt k (anti z) (exch N u) (exch N v)
    simp only [ordinaryAt,Matrix.diagonal_mul,map_mul,anti_mult nz,anti_j k nz]
  rw [RingHom.map_det,mat,Matrix.det_submatrix_equiv_self]
def canonicalMatter {N:ℕ}(z:Point N)(i j:Fin N):ℂ:=z (low i)^2+z (high j)^2
def spectralAmp {N:ℕ}(k:ℕ)(z:Point N):ℂ:=(ordinaryAt k z).det*((∏i,∏j,canonicalMatter z i j)/(cartanAt z*(∏i,∏j,vectorAt z i j)))
theorem handle_as_square {N:ℕ}(k:ℕ)(z:Point N):handleAt k z=spectralAmp k z^2:=by
  have m(i j:Fin N):matterAt z i j= -I*canonicalMatter z i j:=by unfold matterAt canonicalMatter;linear_combination (z (low i)*z (high j))*Complex.I_sq
  have m':(∏i,∏j,matterAt z i j)=(-I)^(N^2)*(∏i,∏j,canonicalMatter z i j):=by
    simp_rw [m,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul,Nat.pow_two]
  have ph(n:ℕ):(-1:ℂ)^n*((-I)^n)^2=1:=by
    rw [←pow_mul,Nat.mul_comm n 2,pow_mul,neg_sq,Complex.I_sq,←mul_pow];norm_num
  unfold handleAt spectralAmp;rw [m']
  rw [show ∀a b c d:ℂ,a*((b*c)/d)=b*(a*(c/d)) by intros;ring,mul_pow,←mul_assoc,ph,one_mul]
theorem anti_amp {N:ℕ}(k:ℕ){z:Point N}(nz:∀u,z u≠0):starRingEnd ℂ (spectralAmp k z)=spectralAmp k (anti z):=by
  have m(i j:Fin N):starRingEnd ℂ (canonicalMatter z i j)=canonicalMatter (anti z) j i:=by simp [canonicalMatter,anti,exch,low,high,map_pow,add_comm]
  have M:starRingEnd ℂ (∏i,∏j,canonicalMatter z i j)=∏i,∏j,canonicalMatter (anti z) i j:=by
    simp only [map_prod,m];rw [Finset.prod_comm]
  have C:starRingEnd ℂ (cartanAt z)=cartanAt (anti z):=by simp [cartanAt,anti,exch,low,high,map_mul,map_pow,map_prod,mul_comm]
  have V(i j:Fin N):starRingEnd ℂ (vectorAt z i j)=vectorAt (anti z) i j:=by
    by_cases e:i=j <;>simp [vectorAt,e,anti,exch,low,high,map_mul,map_div₀,mul_comm]
  unfold spectralAmp;rw [map_mul,map_div₀,map_mul,M,C,anti_det k nz];simp only [map_prod,V]
theorem anti_handle {N k:ℕ}{z:Point N}(nz:∀u,z u≠0):starRingEnd ℂ (handleAt k z)=handleAt k (anti z):=by simp only [handle_as_square,map_pow,anti_amp _ nz]
theorem anti_solution {N k:ℕ}{z:Point N}(hk:0<k)(s:z∈solutionSet N k):anti z∈solutionSet N k:=by
  intro u;have h:=anti_mult (k:=k) (solution_domain hk s).1.1 ((exch N).symm u)
  rw [s _,map_one,Equiv.apply_symm_apply] at h;exact h.symm
private theorem orbit_conjugate {N:ℕ}{z y:Point N}(e:orbit z=orbit y):orbit (anti z)=orbit (anti y):=by
  have own:z∈orbit z:=⟨(Equiv.refl _,Equiv.refl _),by funext u;cases u <;>rfl⟩
  rw [e] at own;obtain ⟨g,h⟩:=own;rw [←h,anti_perm,orbit_act]
def conjOrbit {N k:ℕ}(hk:0<k)(q:ActiveOrbit N k):ActiveOrbit N k:=mkOrbit (anti (chosen q)) (anti_solution hk (chosen_spec q).1) (by
  rw [←anti_handle (solution_domain hk (chosen_spec q).1).1.1];simpa using (chosen_spec q).2.1)
theorem conjOrbit_weight {N k:ℕ}(hk:0<k)(q:ActiveOrbit N k):handleAt k (chosen (conjOrbit hk q))=starRingEnd ℂ (handleAt k (chosen q)):=by
  unfold conjOrbit;rw [orbit_weight_mk,←anti_handle (solution_domain hk (chosen_spec q).1).1.1]
theorem conjOrbit_involutive {N k:ℕ}(hk:0<k):Function.Involutive (conjOrbit (N:=N) hk):=by
  intro q;apply Subtype.ext
  have eq:= (chosen_spec (conjOrbit hk q)).2.2
  change orbit (anti (chosen q))=orbit (chosen (conjOrbit hk q)) at eq
  have eq':=orbit_conjugate eq.symm
  rw [anti_twice] at eq'
  exact eq'.trans (chosen_spec q).2.2.symm
theorem orbitTotal_real {N k:ℕ}(hk:0<k):starRingEnd ℂ (orbitTotal N k hk)=orbitTotal N k hk:=by
  letI:Fintype (ActiveOrbit N k):=@Fintype.ofFinite _ (active_finite hk)
  let p:ActiveOrbit N k≃ActiveOrbit N k:=Function.Involutive.toPerm _ (conjOrbit_involutive hk)
  unfold orbitTotal;rw [map_sum];simp_rw [←conjOrbit_weight hk]
  exact Equiv.sum_comp p (fun q=>handleAt k (chosen q))
#print axioms anti_handle
#print axioms orbitTotal_real
end AdS4CFT3.Twisted.AlgebraicBethe
