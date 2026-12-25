import AdS4CFT3.MellinProtectedMixedPrimaryResidues
import AdS4CFT3.MellinProtectedScalarBarnesMoments
import AdS4CFT3.MellinProtectedCollinearDbar
import AdS4CFT3.MellinProtectedWickHead
import AdS4CFT3.MellinMixedShortTreeData
/-!
# Independently normalized protected scalar matching for every 22pp charge

Inputs: the known flat 11d coefficient of the full polynomial, the
original two ancillary amplitudes, normalized disconnected Wick
contractions, and the distinct k=1 mass-deformed ABJM Fermi-gas
prediction. Their previously unfixed answers are compared only at
the end. These are mixed OPE products, not positive norms in general.
The k-dependence of the bulk source is explicit; the independent
localization column used here is the k=1 result of ACR (22ppc).
-/
namespace AdS4CFT3.MellinProtectedShortChargeMatch
open Real MeasureTheory Filter
open scoped Topology
open MellinProtectedMixedPrimaryResidues (Channel angularCharge shape kernel)
open MellinProtectedScalarBarnesMoments (y shifted weight)
noncomputable section

def localized (c:Channel) (p:ℚ):ℚ:=
  match c with
  | .plus=>MellinMixedShortTreeData.p4 p
  | .two=>MellinMixedShortTreeData.t4 p

def physical (c:Channel) (p:ℝ):ℂ:=∫ξ:ℝ,((angularCharge c p:ℂ)*shape c (y ξ))*shifted 0 ξ

theorem no_fitted_measure (c:Channel) (p:ℝ):physical c p=(angularCharge c p:ℂ):=by
  unfold physical
  simp_rw [mul_assoc,integral_const_mul]
  cases c
  · simp only [shape,one_mul]
    rw [MellinProtectedScalarBarnesMoments.shifted_value]
    norm_num
  · change _*(∫ξ:ℝ,weight (y ξ)*shifted 0 ξ)=_
    rw [MellinProtectedScalarBarnesMoments.local_weight.2,mul_one]

theorem radial_to_angular (s:Channel) (p:ℝ) (hp:2≤p) (ξ:ℝ):
    Tendsto (fun z:ℂ=>z*kernel s p (y ξ) z) (𝓝[≠] 0)
      (𝓝 ((angularCharge s p:ℂ)*shape s (y ξ))):=
  MellinProtectedMixedPrimaryResidues.all_charges s hp _

/-- One physical leading scalar OPE in each representation at every
allowed integer p, with the nonzero common radius/π units stripped. -/
theorem two_scalars (s:Channel) (p:ℕ) (hp:2≤p):
    16*physical s p=(localized s (p:ℚ):ℂ):=by
  have _:=radial_to_angular s p (by exact_mod_cast hp)
  rw [no_fitted_measure]
  cases s <;> simp only [localized,angularCharge,MellinMixedShortTreeData.p4,MellinMixedShortTreeData.t4] <;>
    push_cast <;> ring

/-- A freely rescaled superblock basis cannot repair an erroneous
sign: its head is fixed by Wick data prior to the interacting match. -/
theorem normalization_independent (a b:ℚ)
    (plusHead:(16/3)*a=1/3) (twoHead:(32/3)*b=2/3) (p:ℕ) (hp:2≤p):
    physical .plus p=(a*localized .plus p:ℚ) ∧
      physical .two p=(b*localized .two p:ℚ):=by
  obtain ⟨rfl,rfl⟩:=MellinProtectedWickHead.calibrate a b plusHead twoHead
  constructor
  · have E:=two_scalars .plus p hp;push_cast;linear_combination E/16
  · have E:=two_scalars .two p hp;push_cast;linear_combination E/16

def dbarScale (p:ℝ):=64*(p^2-1)/(9*Gamma (p/2))
def angularPlus (p v:ℝ):ℂ:=(dbarScale p:ℂ)*((12*p*Gamma (p/2):ℝ):ℂ)*
  MellinProtectedCollinearDbar.angular v

theorem independent_position (p:ℕ) (hp:2≤p) {v:ℝ} (hv:0<v):
    16*angularPlus p v=(localized .plus (p:ℚ):ℂ)*MellinProtectedCollinearDbar.collinear v:=by
  have hG:0<Gamma ((p:ℝ)/2):=Gamma_pos_of_pos (by
    have H:0<(p:ℝ):=by exact_mod_cast (show 0<p by omega)
    positivity)
  have G:((Gamma ((p:ℝ)/2):ℝ):ℂ)≠0:=by exact_mod_cast hG.ne'
  rw [angularPlus,MellinProtectedCollinearDbar.full_angular hv]
  unfold dbarScale localized MellinMixedShortTreeData.p4
  push_cast;field_simp [G] <;> ring

theorem three_charge (v:ℝ) (hv:0<v):
    16*angularPlus 3 v=32768*MellinProtectedCollinearDbar.collinear v ∧
    16*physical .plus 3=32768 ∧ 16*physical .two 3=131072:=by
  have A:=independent_position 3 (by omega) hv
  have B:=two_scalars .plus 3 (by omega)
  have C:=two_scalars .two 3 (by omega)
  norm_num [localized,MellinMixedShortTreeData.p4,MellinMixedShortTreeData.t4] at A B C
  exact ⟨A,B,C⟩
#print axioms two_scalars
#print axioms independent_position
end
end AdS4CFT3.MellinProtectedShortChargeMatch
