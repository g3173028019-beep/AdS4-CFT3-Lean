import AdS4CFT3.D4FluxRegularMagneticDeterminant

/-! # First fixed-sector coefficient for arbitrary regular signed GNO charges

For matched cocharacters m with distinct nonzero eigenvalues, the
leading coefficient of the full color-projected index occurs at
D=kΣ|mᵢ| and equals the product of χ_{k|mᵢ|} with the positive or
negative flavor Cartan selected independently for each i. The bare
magnetic Casimir vanishes since both cocharacters agree. The
strict subthreshold vanishing, residual Weyl divisor, CS insertion
and cancellation of non-selected modes are all retained in the
finite-cutoff compact integral. -/
noncomputable section
namespace AdS4CFT3.D4FluxRegularMagneticGround
open MeasureTheory
open D4FluxNonabelianOrdinaryIndexShell (Flux singletPhase)
open D4FluxNonabelianHolonomyShell (projected stabilizer division)
open D4FluxNonabelianMagneticWindow (size)
open D4FluxIndexHaarProjection (Holonomy character)
open D4FluxAnyRankResidualWeylIntegral (Color)
open D4FluxRegularMagneticDeterminant (orientation sign flavor determinant)
open D4FluxSeparatedColorGauss (natural phase diagonal fourier)
open D4FluxRankTwoGroundCharacter (chi)
def amount {n:ℕ} (k:ℕ) (m:Flux n) (i:Fin n):ℕ:=k*(m i).natAbs
def threshold {n:ℕ} (k:ℕ) (m:Flux n):ℕ:=∑i,amount k m i
theorem total {n:ℕ} (k:ℕ) (m:Flux n):(threshold k m:ℤ)=(k:ℤ)*size m := by
  simp [threshold,amount,size,Finset.mul_sum]
theorem cap {n:ℕ} (k:ℕ) (m:Flux n) (i:Fin n):amount k m i≤threshold k m:=
  Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
theorem orientation_nonzero {n:ℕ} (m:Flux n) (i:Fin n):sign m i≠0:=by cases O:orientation m i <;>simp [sign,O]
theorem signed_absolute {n:ℕ} (m:Flux n) (i:Fin n):sign m i*|m i|=m i := by
  by_cases E:0<m i
  · simp [sign,orientation,E,abs_of_pos E]
  · simp [sign,orientation,E,abs_of_nonpos (by omega: m i≤0)]
theorem chern_simons {n:ℕ} (k:ℕ) (m:Flux n) (x:Holonomy (Color n)):
    character (singletPhase k m m) x=phase (sign m) (-natural (amount k m)) x := by
  rw [D4FluxSeparatedColorGauss.fourier]
  apply congrArg (fun v=>character v x)
  funext c;rcases c with ⟨b,i⟩
  have v:sign m i*(natural (amount k m) i)=(k:ℤ)*m i:=by
    simp only [natural,amount,Nat.cast_mul,Int.natCast_natAbs]
    calc _=(k:ℤ)*(sign m i*|m i|):=by ring
         _=_:=by rw [signed_absolute]
  cases b <;>simp [singletPhase,diagonal,v]
theorem residual_free {n:ℕ} (m:Flux n) (I:Function.Injective m):stabilizer m=1 := by
  classical
  unfold stabilizer;apply Finset.prod_eq_one;intro b hb
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hb
  have F:Finset.univ.filter (fun a=>m a=m i)={i}:=by ext a;simp [I.eq_iff]
  rw [F,Finset.card_singleton,Nat.factorial_one]
theorem below {n:ℕ} (k D:ℕ) (m:Flux n) (H:D<threshold k m) (r s:ℂ):
    projected D k m m r s=0 := by
  by_contra N;have B:=D4FluxNonabelianMagneticWindow.sector D k m m r s N
  have E:=total k m;have C:(D:ℤ)<threshold k m:=by exact_mod_cast H
  linarith
theorem ground {n:ℕ} (k:ℕ) (m:Flux n) (I:Function.Injective m) (Z:∀i,m i≠0) (r s:ℂ):
    projected (threshold k m) k m m r s=∏i,chi (amount k m i) (flavor m r s i) := by
  let d:=threshold k m
  have g:(k:ℤ)*(size m+size m)=2*d:=by change _=2*(threshold k m:ℤ);rw [total];ring
  rw [D4FluxSaturatedMagneticDeterminant.projected_selected _ k m m r s g]
  simp_rw [chern_simons,determinant _ _ I Z]
  rw [D4FluxSeparatedScalarTrace.physical _ _ _ (orientation_nonzero m) _ _ (cap k m)]
  simp [division,residual_free m I,d,threshold]
theorem unrefined {n:ℕ} (k:ℕ) (m:Flux n) (I:Function.Injective m) (Z:∀i,m i≠0):
    projected (threshold k m) k m m 1 1=∏i,((amount k m i+1:ℕ):ℂ) := by
  rw [ground k m I Z];apply Finset.prod_congr rfl;intro i _;simp [flavor,D4FluxRankTwoGroundCharacter.dimension]
theorem fixed_index {n:ℕ} (k:ℕ) (m:Flux n) (I:Function.Injective m) (Z:∀i,m i≠0) (r s:ℂ):
    D4FluxCompleteIndexFiniteSum.atDegree (threshold k m) k m m r s=
      ∏i,chi (amount k m i) (flavor m r s i) := by
  rw [D4FluxIndexPerturbativeWindow.diagonal,ground k m I Z]
end AdS4CFT3.D4FluxRegularMagneticGround
#print axioms AdS4CFT3.D4FluxRegularMagneticGround.fixed_index
