import AdS4CFT3.D4FluxActualPureHopfHaarSpan
import AdS4CFT3.D4FluxActualProtectedKKParticleLabels

/-! # Actual ABJM positive protected letter and genuine angular basis labels

The positive classical four-flavor residual GNO/Weyl row
letter at level k has the exact occupations of a genuine
highest Hopf harmonic basis mode. Its matter degree is
a positive multiple of k, at most kJ, so the actual harmonic
descends to the physical lens. Conversely every basis
label in those genuine full-charge Haar layers is a unique
allowed positive row letter. The active mixed trace/flux
light branch has BPS dimension n/2 and kinetic positivity
iff n≥2. This is a direct physical protected operator label
bridge, not a claim about interacting SCFT normalization. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualProtectedAngularLetterBridge
open MvPolynomial
open D4FluxActualProtectedKKParticleLabels (Particle)
open D4FluxActualMultiflavorResidualRing (weight)
open D4FluxActualScalarNullBidegreeCount (ExDegree4)
open D4FluxActualIndependentComplexPhaseWeights (mode)
open D4FluxActualPureHopfHaarSpan (pureLayer modeVector vector_mem actualBasis)
open D4FluxActualHolomorphicModeLensSelection (lens_membership actual_scalar_lens_mode propagating_light)
open D4FluxActualScalarWeakLensTower (lens eigen actualWeak)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxKKTraceFluxScalarMixing (kinetic ms)
variable (k J:ℕ)
abbrev ShellDegree (k J:ℕ):={n:ℕ//k∣n ∧ n≤k*J ∧ 0<n}
abbrev AngularLetter (k J:ℕ):=Σd:ShellDegree k J,ExDegree4 d.val
def angularLabel (r:Particle k J):AngularLetter k J:=
  ⟨⟨weight r.val,r.property⟩,⟨Finsupp.equivFunOnFinite.symm r.val,by rw [Finsupp.degree_eq_sum];rfl⟩⟩
def boundaryLabel (s:AngularLetter k J):Particle k J:=⟨s.2.val,by
  have W:weight (s.2.val:Fin 4→ℕ)=s.1.val:=by rw [weight,←Finsupp.degree_eq_sum];exact s.2.property
  rw [W];exact s.1.property⟩
theorem boundary_angular (r:Particle k J):boundaryLabel k J (angularLabel k J r)=r:=by
  apply Subtype.ext
  exact Finsupp.equivFunOnFinite.apply_symm_apply r.val
theorem angular_boundary (s:AngularLetter k J):angularLabel k J (boundaryLabel k J s)=s:=by
  obtain ⟨⟨d,hd⟩,e,he⟩:=s
  dsimp only [angularLabel,boundaryLabel]
  have E:weight (e:Fin 4→ℕ)=d:=by rw [weight,←Finsupp.degree_eq_sum];exact he
  apply Sigma.ext
  · exact Subtype.ext E
  · have T:Finsupp.equivFunOnFinite.symm (e:Fin 4→ℕ)=e:=
      Finsupp.equivFunOnFinite.symm_apply_apply e
    cases E
    exact heq_of_eq (Subtype.ext T)
def exact_label_equiv:Particle k J≃AngularLetter k J where
  toFun:=angularLabel k J
  invFun:=boundaryLabel k J
  left_inv:=boundary_angular k J
  right_inv:=angular_boundary k J
def angularVector (s:AngularLetter k J):H 0:=modeVector s.1.val s.2
theorem actual_highest_charge (s:AngularLetter k J):angularVector k J s∈pureLayer s.1.val:=
  vector_mem _ _
theorem actual_lens_letter (hk:0<k) (s:AngularLetter k J):
    angularVector k J s∈lens s.1.val k 0:=by
  have E: (k:ℤ)∣(s.2.val.degree:ℤ)-(0:ℤ):=by
    rw [s.2.property,sub_zero]
    exact_mod_cast s.1.property.1
  have F:modeVector s.1.val s.2∈lens s.2.val.degree k 0:=(lens_membership hk _ _).mpr E
  simpa only [s.2.property,angularVector] using F
theorem actual_weak_letter (hk:0<k) (s:AngularLetter k J):
    actualWeak k 0 (eigen s.1.val) (angularVector k J s):=by
  simpa only [s.2.property,angularVector,modeVector] using actual_scalar_lens_mode hk s.2.val (by rw [s.2.property];exact s.1.property.1)
theorem physical_light_letter (s:AngularLetter k J):
    (0 < kinetic s.1.val↔ 2 ≤ s.1.val)∧
      ((s.1.val:ℝ)/2)*((s.1.val:ℝ)/2-3)=ms s.1.val/4:=by
  simpa only [s.2.property] using propagating_light s.2.val
theorem no_singleton_for_k_ge_two (hk:2≤k) (s:AngularLetter k J):0 < kinetic s.1.val:=by
  have H:k ≤ s.1.val:=Nat.le_of_dvd s.1.property.2.2 s.1.property.1
  exact (physical_light_letter k J s).1.mpr (hk.trans H)
theorem charge_energy (s:AngularLetter k J):∃M:ℕ,0<M ∧ M≤J∧s.1.val=k*M:=by
  obtain ⟨M,E⟩:=s.1.property.1
  have H:=s.1.property.2.1
  have P:=s.1.property.2.2
  rw [E] at H P
  have K:0<k:=Nat.pos_of_ne_zero (fun Z=>by rw [Z,zero_mul] at P;omega)
  have Q:0<M:=Nat.pos_of_ne_zero (fun Z=>by rw [Z,mul_zero] at P;omega)
  exact ⟨M,Q,Nat.le_of_mul_le_mul_left H K,E⟩
end AdS4CFT3.D4FluxActualProtectedAngularLetterBridge
#print axioms AdS4CFT3.D4FluxActualProtectedAngularLetterBridge.exact_label_equiv
#print axioms AdS4CFT3.D4FluxActualProtectedAngularLetterBridge.actual_weak_letter
