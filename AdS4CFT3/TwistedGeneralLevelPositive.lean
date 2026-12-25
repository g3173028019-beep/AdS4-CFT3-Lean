import AdS4CFT3.TwistedGeneralLevelRegular
/-! # The selected central family shares a strictly positive handle.
The original paired logarithmic state is real but the k-level shift can
destroy literal conjugate pairing. Homogeneous cancellation of the full
handle, including the ordinary Jacobian, transfers positivity. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Finset

theorem rotate_ratio {N:ℕ}(z:Point N){ζ:ℂ}(nz:ζ≠0)(u v:Cartan N):
    centerRotate ζ z u/centerRotate ζ z v=z u/z v:=by
  unfold centerRotate;exact mul_div_mul_left _ _ nz

theorem rotate_mult {N k:ℕ}(z:Point N){ζ:ℂ}(nz:ζ≠0)(u:Cartan N):
    multiplicative k (centerRotate ζ z) u=ζ^k*multiplicative k z u:=by
  cases u with
  | inl i=>
    change (ζ*z (low i))^k*(∏j,FiniteBethe.hyper (centerRotate ζ z (high j)/centerRotate ζ z (low i)))=
      ζ^k*(z (low i)^k*(∏j,FiniteBethe.hyper (z (high j)/z (low i))))
    simp_rw [rotate_ratio z nz];rw [mul_pow,mul_assoc]
  | inr j=>
    change (ζ*z (high j))^k*(∏i,FiniteBethe.hyper (centerRotate ζ z (high j)/centerRotate ζ z (low i)))=
      ζ^k*(z (high j)^k*(∏i,FiniteBethe.hyper (z (high j)/z (low i))))
    simp_rw [rotate_ratio z nz];rw [mul_pow,mul_assoc]

theorem rotate_jacobian {N k:ℕ}(z:Point N){ζ:ℂ}(nz:ζ≠0):
    ordinaryAt k (centerRotate ζ z)=(ζ^k) • ordinaryAt k z:=by
  have g:G (centerRotate ζ z)=G z:=by funext i j;unfold G;rw [rotate_ratio z nz]
  ext u v;rw [ordinaryAt,ordinaryAt,g,Matrix.diagonal_mul,Matrix.smul_apply,Matrix.diagonal_mul,rotate_mult z nz]
  simp [smul_eq_mul,mul_assoc]

theorem rotate_chiral_ratio {N:ℕ}(z:Point N){ζ:ℂ}(nz:ζ≠0):
    (∏i:Fin N,∏j:Fin N,matterAt (centerRotate ζ z) i j)/
      (cartanAt (centerRotate ζ z)*(∏i:Fin N,∏j:Fin N,vectorAt (centerRotate ζ z) i j))=
    (∏i:Fin N,∏j:Fin N,matterAt z i j)/(cartanAt z*(∏i:Fin N,∏j:Fin N,vectorAt z i j)):=by
  have m(i j:Fin N):matterAt (centerRotate ζ z) i j=ζ^2*matterAt z i j:=by unfold matterAt centerRotate;ring
  have c(i:Fin N):(centerRotate ζ z (low i)*centerRotate ζ z (high i))^N=(ζ^2)^N*(z (low i)*z (high i))^N:=by
    rw [←mul_pow];congr 1;unfold centerRotate;ring
  have v(i j:Fin N):vectorAt (centerRotate ζ z) i j=vectorAt z i j:=by
    by_cases h:i=j <;>simp [vectorAt,h,rotate_ratio z nz]
  simp_rw [m,v,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul]
  unfold cartanAt;simp_rw [c,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul]
  rw [mul_assoc (ζ^(2*N*N)),mul_div_mul_left _ _ (pow_ne_zero _ nz)]

theorem handle_rotate {N k:ℕ}(z:Point N){ζ:ℂ}(nz:ζ≠0)(h:ζ^(2*k)=1):
    handleAt k (centerRotate ζ z)=handleAt k z:=by
  unfold handleAt;rw [rotate_chiral_ratio z nz,rotate_jacobian z nz,Matrix.det_smul]
  have eq:(ζ^k)^Fintype.card (Cartan N)=1:=by
    simp only [Cartan,Fintype.card_sum,Fintype.card_fin,←two_mul]
    rw [←pow_mul,Nat.mul_comm k (2*N),Nat.mul_assoc,Nat.mul_comm N k] -- rearranged below
    rw [←Nat.mul_assoc,pow_mul,h,one_pow]
  rw [eq,one_mul]

theorem level_shift_phase (k:ℕ)(hk:0<k):
    (Complex.exp (levelShift k))^(2*k)=1:=by
  rw [←Complex.exp_natCast_mul]
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have e:((2*k:ℕ):ℂ)*levelShift k=(-(k:ℤ)+1:ℤ)*(2*(Real.pi:ℂ)*I):=by
    unfold levelShift center;push_cast;field_simp [kn];ring
  rw [e];exact Complex.exp_eq_one_iff.mpr ⟨-(k:ℤ)+1,rfl⟩

theorem stage_hol_paired {N:ℕ}{t:ℝ}{w:Point N}(S:State t w):
    hol w=paired (fun i=>hol w (low i)):=by
  funext u;cases u with
  | inl i=>rfl
  | inr i=>
    change Complex.exp (w (high i))=starRingEnd ℂ (Complex.exp (w (low i)))
    rw [high_im S i,Complex.exp_add]
    have per:Complex.exp period=1:=Complex.exp_eq_one_iff.mpr ⟨1,by simp [period]⟩
    rw [per,mul_one];exact Complex.exp_conj _

theorem level_positive {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w):
    0<(handleAt k (hol (shiftPoint (levelShift k) w))).re:=by
  have nz:=level_handle_nonzero hk S
  have h:handleAt k (hol (shiftPoint (levelShift k) w))=handleAt k (hol w):=by
    rw [shifted_hol,handle_rotate _ (Complex.exp_ne_zero _) (level_shift_phase k hk)]
  rw [h] at nz ⊢
  have p:handleAt k (hol w)=((‖amplitude k (fun i=>hol w (low i))‖^2:ℝ):ℂ):=by
    rw [stage_hol_paired S];exact paired_nonnegative k _ (fun _=>Complex.exp_ne_zero _)
  rw [p] at nz ⊢;simp only [Complex.ofReal_ne_zero,Complex.ofReal_re] at nz ⊢
  exact lt_of_le_of_ne (sq_nonneg _) nz.symm


theorem level_positive_family (N k:ℕ)(hN:0<N)(hk:0<k):
    ∃ (z:rootsOfUnity k ℂ→Point N)(H:ℂ),0<H.re ∧ H.im=0 ∧
      (∀a,z a∈solutionSet N k ∧ handleAt k (z a)=H) ∧
      ∀a b,∀g q:Weyl N,act g (z a)=act q (z b)→a=b:=by
  obtain ⟨w,S⟩:=every_stage N (levelTime k hk)
  let v:=hol (shiftPoint (levelShift k) w)
  let H:=handleAt k v
  have common:H=handleAt k (hol w):=by
    change handleAt k (hol (shiftPoint (levelShift k) w))=handleAt k (hol w)
    rw [shifted_hol,handle_rotate _ (Complex.exp_ne_zero _) (level_shift_phase k hk)]
  have hr:H=((‖amplitude k (fun i=>hol w (low i))‖^2:ℝ):ℂ):=by
    rw [common,stage_hol_paired S];exact paired_nonnegative k _ (fun _=>Complex.exp_ne_zero _)
  refine ⟨fun ζ=>centerRotate (ζ.val:ℂ) v,H,level_positive hk S,by rw [hr];exact Complex.ofReal_im _,?_,?_⟩
  · intro a;have pow:(a.val:ℂ)^k=1:=congrArg (fun u:ℂˣ=>(u:ℂ)) a.property
    refine ⟨rotate_solution (level_solution hk S) (Units.ne_zero a.val) pow,?_⟩
    exact handle_rotate v (Units.ne_zero a.val) (by rw [Nat.mul_comm 2 k,pow_mul,pow,one_pow])
  · intro a b g q eq;apply Subtype.ext;apply Units.ext
    exact distinct_rotations (level_shift_sum_nonzero hN S) eq

#print axioms level_positive
#print axioms level_positive_family
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
