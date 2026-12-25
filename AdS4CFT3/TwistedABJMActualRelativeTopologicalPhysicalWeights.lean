import AdS4CFT3.TwistedABJMActualRelativeTopologicalRescaling
import AdS4CFT3.TwistedABJMPhysicalRamondLifts
/-! # Exact relative-source covariance of physical all-genus weights

Relative upper-node scaling y→cy with Y'=(cY₀,cY₁,Y₂/c,Y₃/c)
and τ'=τ/c^k preserves all vector Weyl factors and the
true on-shell microscopic determinant. The raw chiral
numerator scales by c^(2N²), cartan denominator by c^N²;
their factors cancel exactly, preserving the genuine
genus-three handle, hence active support. Choose t²=c
and scale the actual physical half-fugacities by
(t,t,t^-1,t^-1) and upper gauge lifts by t. Every single
original physical Ramond half-ratio is IDENTICAL, so the
full all-genus original balanced integral-flux weight
is invariant, not merely its modulus. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}{τ c:ℂ}{Y H:Flavors}

theorem relative_topological_vector_weyl(nc:c≠0)(x:Fin N→ℂ):
    vectorWeyl (fun i=>c*x i)=vectorWeyl x:=by
  unfold vectorWeyl
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  unfold vectorEntry
  split_ifs
  · rfl
  · rw [mul_div_mul_left _ _ nc]

theorem relative_topological_four_chiral(nc:c≠0)(Y:Flavors)(x y:ℂ):
    fourChirals (relativeTopologicalFlavor c Y) x (c*y)=c^2*fourChirals Y x y:=by
  unfold fourChirals
  simp only [relative_topological_flavor_zero,relative_topological_flavor_one,
    relative_topological_flavor_two,relative_topological_flavor_three]
  field_simp [nc] <;>ring

theorem relative_topological_chiral_numerator(nc:c≠0)(Y:Flavors)(z:CoeffPoint N):
    chiralNumerator (relativeTopologicalFlavor c Y)
      (lowerTuple (relativeTopologicalRoot c z)) (upperTuple (relativeTopologicalRoot c z))=
      (c^2)^(N*N)*chiralNumerator Y (lowerTuple z) (upperTuple z):=by
  unfold chiralNumerator
  simp_rw [relative_topological_root_lower,relative_topological_root_upper,relative_topological_four_chiral nc]
  simp [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul,Nat.mul_assoc]

theorem relative_topological_cartan_weight(c:ℂ)(z:CoeffPoint N):
    cartanWeight (lowerTuple (relativeTopologicalRoot c z)) (upperTuple (relativeTopologicalRoot c z))=
      c^(N*N)*cartanWeight (lowerTuple z) (upperTuple z):=by
  unfold cartanWeight
  simp only [relative_topological_root_lower,relative_topological_root_upper,Fintype.card_fin]
  have E(i:Fin N):lowerTuple z i*(c*upperTuple z i)=c*(lowerTuple z i*upperTuple z i):=by ring
  simp_rw [E,mul_pow]
  simp [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul]

theorem relative_topological_full_denominator(nc:c≠0)(z:CoeffPoint N):
    fullDenominator (lowerTuple (relativeTopologicalRoot c z)) (upperTuple (relativeTopologicalRoot c z))=
      c^(N*N)*fullDenominator (lowerTuple z) (upperTuple z):=by
  unfold fullDenominator
  rw [relative_topological_cartan_weight]
  change _*(vectorWeyl (lowerTuple z)*vectorWeyl (fun j=>c*upperTuple z j))=
    c^(N*N)*(cartanWeight (lowerTuple z) (upperTuple z)*(vectorWeyl (lowerTuple z)*vectorWeyl (upperTuple z)))
  rw [relative_topological_vector_weyl nc]
  ring

theorem relative_topological_handle(nc:c≠0)(ny:∀a,Y a≠0)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    handleElement k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y)
      (lowerTuple (relativeTopologicalRoot c z)) (upperTuple (relativeTopologicalRoot c z))=
      handleElement k τ Y (lowerTuple z) (upperTuple z):=by
  unfold handleElement
  rw [relative_topological_original_jacobian nc ny z R S,relative_topological_chiral_numerator nc,
    relative_topological_full_denominator nc,mul_pow,←pow_mul,←pow_mul]
  rw [Nat.mul_comm 2 (N*N)]
  rw [show (-1:ℂ)^(Fintype.card (Fin N))^2*(originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det^2*
      (c^(N*N*2)*chiralNumerator Y (lowerTuple z) (upperTuple z))=
      c^(N*N*2)*((-1:ℂ)^(Fintype.card (Fin N))^2*(originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det^2*
        chiralNumerator Y (lowerTuple z) (upperTuple z)) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ nc)

theorem relative_topological_active(nc:c≠0)(ny:∀a,Y a≠0){z:CoeffPoint N}(R:ActiveOriginalVacuum k τ Y z):
    ActiveOriginalVacuum k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y) (relativeTopologicalRoot c z):=by
  refine ⟨relative_topological_original_regular nc R.1,?_⟩
  rw [relative_topological_handle nc ny z R.1.2.2.1 R.1.2.2.2]
  exact R.2

theorem relative_topological_physical_gauge(nc:c≠0)(ny:∀a,Y a≠0)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    physicalGaugeFactor k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y) (relativeTopologicalRoot c z)=
      physicalGaugeFactor k τ Y z:=by
  unfold physicalGaugeFactor
  rw [relative_topological_original_jacobian nc ny z R S]
  change (originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det/
    (vectorWeyl (lowerTuple z)*vectorWeyl (fun j=>c*upperTuple z j))=_
  rw [relative_topological_vector_weyl nc]

theorem relative_topological_half_lift {t:ℂ}(nt:t≠0)(T:t^2=c)(L:PhysicalHalfLift Y H):
    PhysicalHalfLift (relativeTopologicalFlavor c Y) (relativeTopologicalFlavor t H):=by
  refine ⟨?_,?_⟩
  · intro a
    fin_cases a
    · change (t*H 0)^2=c*Y 0
      rw [mul_pow,T,L.1]
    · change (t*H 1)^2=c*Y 1
      rw [mul_pow,T,L.1]
    · change (H 2/t)^2=Y 2/c
      rw [div_pow,T,L.1]
    · change (H 3/t)^2=Y 3/c
      rw [div_pow,T,L.1]
  · have E:=L.2
    rw [Fin.prod_univ_four] at E ⊢
    simp only [relative_topological_flavor_zero,relative_topological_flavor_one,
      relative_topological_flavor_two,relative_topological_flavor_three]
    field_simp [nt]
    linear_combination E

theorem relative_topological_half_ratio {t:ℂ}(nt:t≠0)(H:Flavors)(p q:ℂ)(a:Fin 4):
    physicalHalfRatio (relativeTopologicalFlavor t H) p (t*q) a=physicalHalfRatio H p q a:=by
  unfold physicalHalfRatio
  fin_cases a
  · change (t*H 0)*(p/(t*q))=H 0*(p/q)
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    calc
      _=(t*t⁻¹)*(H 0*(p*q⁻¹)):=by ring
      _=_:=by rw [mul_inv_cancel₀ nt,one_mul]
  · change (t*H 1)*(p/(t*q))=H 1*(p/q)
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    calc
      _=(t*t⁻¹)*(H 1*(p*q⁻¹)):=by ring
      _=_:=by rw [mul_inv_cancel₀ nt,one_mul]
  · change (H 2/t)*(t*q/p)=H 2*(q/p)
    simp only [div_eq_mul_inv]
    calc
      _=(t*t⁻¹)*(H 2*(q*p⁻¹)):=by ring
      _=_:=by rw [mul_inv_cancel₀ nt,one_mul]
  · change (H 3/t)*(t*q/p)=H 3*(q/p)
    simp only [div_eq_mul_inv]
    calc
      _=(t*t⁻¹)*(H 3*(q*p⁻¹)):=by ring
      _=_:=by rw [mul_inv_cancel₀ nt,one_mul]

theorem relative_topological_lifted_ramond {t:ℂ}(nt:t≠0)(H:Flavors)(p q:ℂ)(a:Fin 4):
    liftedRamond (relativeTopologicalFlavor t H) p (t*q) a=liftedRamond H p q a:=by
  unfold liftedRamond
  rw [relative_topological_half_ratio nt]

theorem relative_topological_lifted_weight(nc:c≠0)(ny:∀a,Y a≠0){t:ℂ}(nt:t≠0)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(S:solutions k τ Y (lowerTuple z) (upperTuple z))
    (p q:Fin N→ℂ)(g:ℕ)(n:Fin 4→ℤ):
    actualAllGenusLiftedTerm g n k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y)
      (relativeTopologicalFlavor t H) (relativeTopologicalRoot c z) p (fun j=>t*q j)=
      actualAllGenusLiftedTerm g n k τ Y H z p q:=by
  unfold actualAllGenusLiftedTerm liftedMatterProducts
  rw [relative_topological_physical_gauge nc ny z R S]
  simp_rw [relative_topological_lifted_ramond nt]

#print axioms relative_topological_active
#print axioms relative_topological_lifted_weight
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
