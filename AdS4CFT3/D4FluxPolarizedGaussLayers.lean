import AdS4CFT3.D4FluxPolarizedLensRing
import AdS4CFT3.D4FluxAbelianFirstIndexCharacter

/-! # All scalar chiral layers at fixed rank-one signed monopole charge

The real U(1) gauge phase, including the CS bare monopole, selects
a+b−c−d=km. At j neutral A–B pairs above the polarized ground
the exact occupations are (p+j,q+j), p=max(km,0), q=max(−km,0).
An explicit finite Fock bijection and two independent flavor
sums produce χ_{p+j}(r)χ_{q+j}(s) at R energy k|m|/2+j.
In particular this full scalar-polynomial character does not
include the fermionic subtraction of the superconformal index. -/
noncomputable section
namespace AdS4CFT3.D4FluxPolarizedGaussLayers
open ABJM
open D4FluxPolarizedLensRing (Word pos neg degree charge flux P phase eval_P)
open D4FluxExtremalKKDoublet (level)
open D4FluxRankTwoGroundCharacter (chi dimension)
open D4FluxAbelianFirstIndexCharacter (orientationWeight)
def compact (k:ℕ) (m:ℤ) (w:Word):Prop:=∀g:Circle,∀x:C4,
    (g:ℂ)^(-((k:ℤ)*m))*mixedEval (g • x) (P w)=mixedEval x (P w)
theorem actual_gauss (k:ℕ) (m:ℤ) (w:Word):compact k m w ↔ flux k m w := by
  constructor
  · intro H
    have E:∀g:Circle,(g:ℂ)^(charge w-(k:ℤ)*m)=1:=by
      intro g;have A:=H g (fun _=>1);rw [phase] at A
      simp only [eval_P,map_one,one_pow,one_mul,mul_one] at A
      rw [sub_eq_add_neg,zpow_add₀ (Circle.coe_ne_zero g),mul_comm];exact A
    exact sub_eq_zero.mp ((ABJM.Hilbert.circle_character_zero_iff _).mp E)
  · intro H g x;rw [phase,H,←mul_assoc,←zpow_add₀ (Circle.coe_ne_zero g)]
    simp
def baseP (k:ℕ) (m:ℤ):ℕ:=((k:ℤ)*m).toNat
def baseQ (k:ℕ) (m:ℤ):ℕ:=(-((k:ℤ)*m)).toNat
def pairs (w:Word):ℕ:=min (pos w) (neg w)
theorem balance (k:ℕ) (m:ℤ):(baseP k m:ℤ)-baseQ k m=(k:ℤ)*m := by unfold baseP baseQ;omega
theorem magnitude (k:ℕ) (m:ℤ):baseP k m+baseQ k m=level k m := by
  have A:(baseP k m:ℤ)+baseQ k m=|((k:ℤ)*m)|:=by unfold baseP baseQ;rw [abs_eq_max_neg];omega
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg k),←Int.natCast_natAbs] at A
  exact_mod_cast A
theorem occupations {k:ℕ} {m:ℤ} {w:Word} (h:flux k m w):
    pos w=baseP k m+pairs w ∧ neg w=baseQ k m+pairs w := by
  change (pos w:ℤ)-neg w=(k:ℤ)*m at h
  unfold baseP baseQ pairs;omega
theorem physical_degree {k:ℕ} {m:ℤ} {w:Word} (H:flux k m w):degree w=level k m+2*pairs w := by
  obtain ⟨a,b⟩:=occupations H;unfold degree;rw [a,b,←magnitude];omega
abbrev Sector (k:ℕ) (m:ℤ) (j:ℕ):={w:Word//flux k m w ∧ degree w=level k m+2*j}
abbrev Labels (k:ℕ) (m:ℤ) (j:ℕ):=Fin (baseP k m+j+1)×Fin (baseQ k m+j+1)
def fill {k:ℕ} {m:ℤ} {j:ℕ} (u:Labels k m j):Word:=⟨u.1.val,baseP k m+j-u.1.val,u.2.val,baseQ k m+j-u.2.val⟩
theorem content {k:ℕ} {m:ℤ} {j:ℕ} (u:Labels k m j):pos (fill u)=baseP k m+j ∧ neg (fill u)=baseQ k m+j := by
  simp only [pos,neg,fill];have p:=u.1.isLt;have q:=u.2.isLt;omega
theorem valid {k:ℕ} {m:ℤ} {j:ℕ} (u:Labels k m j):flux k m (fill u) ∧ degree (fill u)=level k m+2*j := by
  obtain ⟨a,b⟩:=content u
  constructor
  · unfold flux charge;rw [a,b];push_cast;linear_combination balance k m
  · unfold degree;rw [a,b,←magnitude];omega
theorem inverse_content {k:ℕ} {m:ℤ} {j:ℕ} (w:Sector k m j):pos w.val=baseP k m+j ∧ neg w.val=baseQ k m+j := by
  have A:=physical_degree w.property.1;have B:=w.property.2;have E:pairs w.val=j:=by omega
  simpa [E] using occupations w.property.1
def read {k:ℕ} {m:ℤ} {j:ℕ} (w:Sector k m j):Labels k m j:=
  (⟨w.val.a,by have A:=(inverse_content w).1;unfold pos at A;omega⟩,
   ⟨w.val.c,by have A:=(inverse_content w).2;unfold neg at A;omega⟩)
def basis (k:ℕ) (m:ℤ) (j:ℕ):Labels k m j≃Sector k m j where
  toFun u:=⟨fill u,valid u⟩
  invFun:=read
  left_inv _:=rfl
  right_inv w:=by
    obtain ⟨a,b⟩:=inverse_content w;apply Subtype.ext
    change Word.mk w.val.a (baseP k m+j-w.val.a) w.val.c (baseQ k m+j-w.val.c)=w.val
    have B:w.val.b=baseP k m+j-w.val.a:=by unfold pos at a;omega
    have D:w.val.d=baseQ k m+j-w.val.c:=by unfold neg at b;omega
    rw [←B,←D]
instance finite (k:ℕ) (m:ℤ) (j:ℕ):Fintype (Sector k m j):=Fintype.ofEquiv _ (basis k m j)
def flavor (w:Word) (r s:ℂ):ℂ:=orientationWeight r w.a w.b*orientationWeight s w.c w.d
theorem trace (k:ℕ) (m:ℤ) (j:ℕ) (r s:ℂ):
    (∑w:Sector k m j,flavor w.val r s)=chi (baseP k m+j) r*chi (baseQ k m+j) s := by
  rw [←Equiv.sum_comp (basis k m j) (fun w:Sector k m j=>flavor w.val r s)]
  change (∑u:Fin (baseP k m+j+1)×Fin (baseQ k m+j+1),orientationWeight r u.1.val (baseP k m+j-u.1.val)*
    orientationWeight s u.2.val (baseQ k m+j-u.2.val))=_
  rw [Fintype.sum_prod_type];simp_rw [←Finset.mul_sum,D4FluxAbelianFirstIndexCharacter.forward]
  rw [←Finset.sum_mul,D4FluxAbelianFirstIndexCharacter.forward]
theorem count (k:ℕ) (m:ℤ) (j:ℕ):Fintype.card (Sector k m j)=(baseP k m+j+1)*(baseQ k m+j+1) := by
  rw [←Fintype.card_congr (basis k m j)];simp [Labels]
end AdS4CFT3.D4FluxPolarizedGaussLayers
#print axioms AdS4CFT3.D4FluxPolarizedGaussLayers.actual_gauss
#print axioms AdS4CFT3.D4FluxPolarizedGaussLayers.trace
