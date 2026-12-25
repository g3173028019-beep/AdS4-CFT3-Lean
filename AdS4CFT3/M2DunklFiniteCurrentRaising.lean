import AdS4CFT3.M2DunklFinitePhysicalCurrentRing
import AdS4CFT3.M2DunklFiniteBinomialWeights
/-! # Raising action in the exact normalized protected current ring
The angular rotation t₂₀ is even under the physical twist. Expressing
every mixed current carrying a momentum as its commutator fixes its
sphere one-point function without a guessed measure or a vacuum. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite
variable {N:ℕ}

instance finiteCurrentRing (N:ℕ)(c:ℂ):Ring (currentAlgebra N c):=Subalgebra.toRing (R:=ℂ) (A:=BosonicEnd N) (currentAlgebra N c)

theorem raw_generator_row (c:ℂ)(d j:ℕ):
    bracket (shearGenerator N c) (rawMixed N c d j)=((j:ℂ)+1) • rawMixed N c d (j+1):=by
  unfold rawMixed
  rw [←coefficient_transport (true_pencil_transport c d) j,←Nat.cast_succ,←Nat.cast_succ,
    Nat.cast_smul_eq_nsmul,nsmul_eq_mul,Nat.cast_comm]

theorem raising_binomial (a b:ℕ):
    (((a+b+1).choose a:ℂ)⁻¹)*((a:ℂ)+1)*((a+b+1).choose (a+1):ℂ)=(b:ℂ)+1:=by
  have e:=congrArg (fun z:ℕ=>(z:ℂ)) (Nat.choose_succ_right_eq (a+b+1) a)
  rw [show a+b+1-a=b+1 by omega] at e;push_cast at e
  have h:=binomial_unit (show a≤a+b+1 by omega)
  calc
    _=(((a+b+1).choose a:ℂ)⁻¹)*(((a+b+1).choose (a+1):ℂ)*((a:ℂ)+1)):=by ring
    _=_:=by rw [e,←mul_assoc,inv_mul_cancel₀ h,one_mul]

theorem physical_raising_row (c:ℂ)(a b:ℕ):
    bracket (mixedTrace N c 2 0) (mixedTrace N c a (b+1))=
      (2*((b:ℂ)+1)) • mixedTrace N c (a+1) b:=by
  have q:mixedTrace N c 2 0=(2:ℂ) • shearGenerator N c:=by
    rw [normalized_momentum,shearGenerator,smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul];rfl
  have t:mixedTrace N c a (b+1)=(((a+b+1).choose a:ℂ)⁻¹) • rawMixed N c (a+b+1) a:=by
    rw [mixedTrace,Nat.add_assoc]
  rw [q,t,bracket_smul_left,bracket_smul_right,raw_generator_row,true_trace_multiplicity,
    show a+b+1-(a+1)=b by omega,smul_smul,smul_smul,smul_smul]
  congr 1
  calc
    _=2*((((a+b+1).choose a:ℂ)⁻¹)*((a:ℂ)+1)*((a+b+1).choose (a+1):ℂ)):=by ring
    _=_:=by rw [raising_binomial]

theorem current_raising (c:ℂ)(a b:ℕ):
    bracket (currentJ N c 2 0) (currentJ N c a (b+1))=
      (2*((b:ℂ)+1)) • currentJ N c (a+1) b:=by
  apply current_ext;intro P
  change bracket (mixedTrace N c 2 0) (mixedTrace N c a (b+1)) P=_
  rw [physical_raising_row];rfl

#print axioms current_raising
end AdS4CFT3.M2DunklFinite
