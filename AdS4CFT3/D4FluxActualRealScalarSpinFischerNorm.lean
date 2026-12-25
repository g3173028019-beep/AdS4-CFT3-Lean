import AdS4CFT3.D4FluxActualRealScalarSpinOverlap

/-! # Exact all-degree real scalar–Killing-spinor Fischer norm fractions

The actual ordinary two-term polynomial harmonic split
of a degree-ℓ scalar × constant Weyl polarization has
normal partner (slash(x) D(fη))/(2ℓ+6). For real scalar
and real Cartesian gradient polarizations, independently
prove its squared norm and its mixed overlap with the
whole polarized field are equal, both exactly
ℓ/(2ℓ+6) of the genuine Haar L² norm squared.

Subtracting then gives true mutual orthogonality; the
upper monogenic component retains (ℓ+6)/(2ℓ+6).
This is a physical Haar angular normalization formula
for every positive scalar degree (ℓ=1 recovers 1/8
and 7/8). Its real-mode hypotheses are explicit; no
false generalization to a complex charged polarization
annihilated by an individual Killing-spinor gradient.
The result does not include external bulk interaction
normalization factors or full interacting SCFT OPEs.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualRealScalarSpinFischerNorm
open D4FluxActualRealScalarSpinGradientNorm
open D4FluxActualRealScalarSpinOverlap (realScalar actual_mixed_overlap)
open D4FluxActualHaarAmbientGradientEnergy (pairing_sub_left pairing_sub_right pairing_smul_right)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxEightCliffordChiralRealization (S Ket)
open D4FluxRealSphereRotationalGreen (pair)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

theorem fieldPair_sub_left (u v w:Field):fieldPair (u-v) w=fieldPair u w-fieldPair v w:=by
  simp only [fieldPair,Pi.sub_apply,pairing_sub_left,Finset.sum_sub_distrib]
theorem fieldPair_sub_right (u v w:Field):fieldPair u (v-w)=fieldPair u v-fieldPair u w:=by
  simp only [fieldPair,Pi.sub_apply,pairing_sub_right,Finset.sum_sub_distrib]
theorem fieldPair_smul_right (a:ℂ) (u v:Field):fieldPair u (fun s=>a • v s)=a*fieldPair u v:=by
  simp only [fieldPair,pairing_smul_right,Finset.mul_sum]
theorem fieldPair_swap (u v:Field):star (fieldPair u v)=fieldPair v u:=by
  unfold fieldPair
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro s _
  unfold pair
  exact inner_conj_symm _ _

def upperField (c:Bool) (n:ℕ) (η:S) (f:P):Field:=
  constantPolarized η f-partner c n η f

theorem normalized_mixed {n:ℕ} {f:P} (hf:scalarHarmonic n f) (h:realScalar f) (c:Bool) (η:S):
    fieldPair (constantPolarized η f) (partner c n η f)=
      ((n:ℂ)/(2*(n:ℂ)+6))*fieldPair (constantPolarized η f) (constantPolarized η f):=by
  unfold partner
  rw [fieldPair_smul_right,actual_mixed_overlap hf h]
  ring

theorem real_ratio (n:ℕ):star ((n:ℂ)/(2*(n:ℂ)+6))=(n:ℂ)/(2*(n:ℂ)+6):=by simp

theorem normalized_mixed_reverse {n:ℕ} {f:P} (hf:scalarHarmonic n f) (h:realScalar f) (c:Bool) (η:S):
    fieldPair (partner c n η f) (constantPolarized η f)=
      ((n:ℂ)/(2*(n:ℂ)+6))*fieldPair (constantPolarized η f) (constantPolarized η f):=by
  have E:=congrArg star (normalized_mixed hf h c η)
  rw [fieldPair_swap,star_mul,real_ratio,fieldPair_swap,mul_comm] at E
  exact E

theorem physical_orthogonality {n:ℕ} {f:P} (hf:scalarHarmonic n f) (hn:0<n)
    (h:realScalar f) (hG:realGradient f) (c:Bool) (η:S):
    fieldPair (upperField c n η f) (partner c n η f)=0:=by
  rw [upperField,fieldPair_sub_left,normalized_mixed hf h,
    physical_normal_partner_fraction hf hn hG,sub_self]

theorem actual_upper_norm {n:ℕ} {f:P} (hf:scalarHarmonic n f) (hn:0<n)
    (h:realScalar f) (hG:realGradient f) (c:Bool) (η:S):
    fieldPair (upperField c n η f) (upperField c n η f)=
      (((n:ℂ)+6)/(2*(n:ℂ)+6))*fieldPair (constantPolarized η f) (constantPolarized η f):=by
  calc
    _=fieldPair (upperField c n η f) (constantPolarized η f)-
        fieldPair (upperField c n η f) (partner c n η f):=fieldPair_sub_right _ _ _
    _=_:=by
      rw [physical_orthogonality hf hn h hG,sub_zero,upperField,fieldPair_sub_left,normalized_mixed_reverse hf h]
      have NZ:2*(n:ℂ)+6≠0:=by exact_mod_cast (by omega:2*n+6≠0)
      have E:(1:ℂ)-(n:ℂ)/(2*(n:ℂ)+6)=((n:ℂ)+6)/(2*(n:ℂ)+6):=by
        apply (mul_right_cancel₀ NZ)
        rw [sub_mul,one_mul,div_mul_cancel₀ _ NZ,div_mul_cancel₀ _ NZ]
        ring
      calc
        _=(1-(n:ℂ)/(2*(n:ℂ)+6))*fieldPair (constantPolarized η f) (constantPolarized η f):=by ring
        _=_:=by rw [E]

theorem actual_split_fractions {n:ℕ} {f:P} (hf:scalarHarmonic n f) (hn:0<n)
    (h:realScalar f) (hG:realGradient f) (c:Bool) (η:S):
    fieldPair (upperField c n η f) (upperField c n η f)=
      (((n:ℂ)+6)/(2*(n:ℂ)+6))*fieldPair (constantPolarized η f) (constantPolarized η f)∧
    fieldPair (partner c n η f) (partner c n η f)=
      ((n:ℂ)/(2*(n:ℂ)+6))*fieldPair (constantPolarized η f) (constantPolarized η f)∧
    fieldPair (upperField c n η f) (partner c n η f)=0:=
  ⟨actual_upper_norm hf hn h hG c η,physical_normal_partner_fraction hf hn hG c η,
    physical_orthogonality hf hn h hG c η⟩
end D4FluxActualRealScalarSpinFischerNorm
#print axioms AdS4CFT3.D4FluxActualRealScalarSpinFischerNorm.actual_split_fractions
