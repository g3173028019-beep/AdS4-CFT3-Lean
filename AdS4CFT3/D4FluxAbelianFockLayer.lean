import AdS4CFT3.D4FluxAbelianFirstIndexCharacter

/-! # The actual lowest two color-oscillator spaces in uniform grading

Write the local excess as the number of reverse bosons plus forward
fermions plus twice reverse fermions. This grading is deduced from
the localized oscillator degree via Gauss, so its nonnegative integer
values do not depend on a choice of representative monomial.
The zero-layer trace and one-layer signed trace are then usable
as factors in the finite-rank regular-flux index. -/
noncomputable section
namespace AdS4CFT3.D4FluxAbelianFockLayer
open D4FluxAbelianFirstFockSpace (Fock charge positiveF negativeF degree2 First allowed)
open D4FluxAbelianFirstIndexCharacter (amplitude coefficient orientationWeight first_coefficient)
open D4FluxRankTwoGroundCharacter (chi)
def excess (f:Fock):ℕ:=f.c+f.d+positiveF f+2*negativeF f
theorem graded {p:ℕ} {f:Fock} (h:charge f=p):degree2 f=p+2*excess f := by unfold charge at h;unfold degree2 excess;omega
abbrev Local (p d:ℕ):={f:Fock//charge f=p ∧ excess f=d}
def lowest {p:ℕ} (u:Fin (p+1)):Fock:=⟨u.val,p-u.val,0,0,false,false,false,false⟩
theorem lowest_ok {p:ℕ} (u:Fin (p+1)):charge (lowest u)=p ∧ excess (lowest u)=0 := by
  simp [charge,excess,lowest,negativeF,positiveF];omega
def ground (p:ℕ):Fin (p+1)≃Local p 0 where
  toFun u:=⟨lowest u,lowest_ok u⟩
  invFun f:=⟨f.val.a,by have a:=f.property.1;have b:=f.property.2;unfold charge at a;unfold excess at b;omega⟩
  left_inv _:=rfl
  right_inv f:=by
    rcases f with ⟨f,q,d⟩;apply Subtype.ext
    have z:f.c=0 ∧ f.d=0 ∧ positiveF f=0 ∧ negativeF f=0:=by unfold excess at d;omega
    have a:f.fa=false ∧ f.fb=false:=by cases u:f.fa <;>cases v:f.fb <;>simp [positiveF,u,v] at z ⊢
    have b:f.fc=false ∧ f.fd=false:=by cases u:f.fc <;>cases v:f.fd <;>simp [negativeF,u,v] at z ⊢
    apply Fock.ext <;>simp [lowest,a.1,a.2,b.1,b.2,z.1,z.2.1] <;>unfold charge at q <;>omega
def first (p:ℕ):Local p 1≃First p:=Equiv.subtypeEquivRight (fun f=>by
  change charge f=p ∧ excess f=1 ↔ charge f=p ∧ degree2 f=p+2
  constructor <;>rintro ⟨h,e⟩ <;>have q:=graded h <;>exact ⟨h,by omega⟩)
theorem ground_trace (p:ℕ) [Fintype (Local p 0)] (r s:ℂ):
    (∑f:Local p 0,amplitude r s f.val)=chi p r := by
  rw [←Equiv.sum_comp (ground p) (fun f:Local p 0=>amplitude r s f.val)]
  simpa [ground,lowest,amplitude,orientationWeight,positiveF,negativeF] using D4FluxAbelianFirstIndexCharacter.forward p r
theorem first_trace (p:ℕ) [Fintype (Local p 1)] {r:ℂ} (hr:r≠0) (s:ℂ):
    (∑f:Local p 1,amplitude r s f.val)=(r^(p+1)+r⁻¹^(p+1))*(s+s⁻¹) := by
  rw [←first_coefficient p hr s,coefficient,←Equiv.sum_comp (first p) (fun f:First p=>amplitude r s f.val)];rfl
end AdS4CFT3.D4FluxAbelianFockLayer
#print axioms AdS4CFT3.D4FluxAbelianFockLayer.first_trace
