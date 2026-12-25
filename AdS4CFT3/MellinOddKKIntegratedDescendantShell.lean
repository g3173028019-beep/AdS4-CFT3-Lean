import AdS4CFT3.MellinOddKKFourLegBarnesProduct
import AdS4CFT3.MellinOddKKDescendantMarkedShell
import AdS4CFT3.MellinOddKKPrimaryBarnesOrthogonality
/-!
# Direct four-leg Barnes projection of the original descendant shell

Project in the Mellin variable before summing over the three
independent angular compositions. At scalar Taylor readout every
one of these integrals is a single Barnes product; at general
order only the same-side overlap remains. The clipped integer
source and its original absolute block prefactor are preserved.
-/
namespace AdS4CFT3.MellinOddKKIntegratedDescendantShell
open Finset
open MellinOddKKFourLegBarnesProduct (barnes legs foldLeg four scalar)
open MellinOddKKMixedLegBarnesMoment (RisingBasis measure)
open MellinOddKKIntegerAngular (shell multinomial term denom)
open MellinOddKKIntegerReplay (block node radial sum_range)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (head₀ mag₀)
noncomputable section

def simplex {R:Type} [AddCommMonoid R] (M:ℕ) (f:ℕ→ℕ→ℕ→ℕ→R):R:=
  ∑a∈range (M+1),∑b∈range (M-a+1),∑c∈range (M-a-b+1),f a b c (M-a-b-c)

def flux (V:ℤ) (J r a b c e:ℕ):ℚ:=
  let A:ℚ:=(V:ℚ)/2;let u:=((V:ℚ)-1)/2
  (2:ℚ)^(3*J-2*r)*(multinomial (J-2*r) a b c:ℚ)*(-1:ℚ)^(a+e)*
    poch u (r+(a+b))*poch u (r+(c+e))*
    poch (1-A-J) (J-r-(a+c))*poch (1-A-J) (J-r-(e+b))

theorem factor (V:ℤ) (J d m r a b c e:ℕ) (hr:2*r≤J) (N:a+b+c+e=J-2*r):
    (term V J d m r a b c e:ℚ)=flux V J r a b c e*legs ((V:ℚ)/2+d) a b c e m:=by
  rw [MellinOddKKDescendantFourLegFactor.stripped _ _ _ _ _ _ _ _ _ hr N]
  unfold flux MellinOddKKDescendantFourLegFactor.raw legs;ring

theorem physical_legs (V:ℤ) (J d r:ℕ) (hr:2*r≤J):
    (fun m=>(shell V J d m r:ℚ))=simplex (J-2*r)
      (fun a b c e=>flux V J r a b c e • legs ((V:ℚ)/2+d) a b c e):=by
  funext m;rw [MellinOddKKDescendantMarkedShell.unclip]
  simp only [simplex,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb;apply sum_congr rfl;intro c hc
  simp only [mem_range] at ha hb hc
  exact factor V J d m r a b c (J-2*r-a-b-c) hr (by omega)

def residue (A:ℚ) (n a b c e:ℕ):ℚ:=
  if n=0 then barnes A a b c e else foldLeg A n b c e a

def shellMass (V:ℤ) (J d r n:ℕ):ℚ:=
  simplex (J-2*r) (fun a b c e=>flux V J r a b c e*residue ((V:ℚ)/2+d) n a b c e)

theorem integration {A:ℚ} (h:0<A) {J:ℕ} (B:RisingBasis J) (n a b c e:ℕ)
    (D:a+b+c+e≤J):measure A n J (legs A a b c e)=residue A n a b c e:=by
  unfold residue;split_ifs with hn
  · subst n;exact scalar h B a b c e D
  · exact four h B n a b c e D

theorem original_shell {V:ℤ} (hV:0<V) (J d r n:ℕ) (hr:2*r≤J) (B:RisingBasis J):
    measure ((V:ℚ)/2+d) n J (fun m=>(shell V J d m r:ℚ))=shellMass V J d r n:=by
  have hv:0<(V:ℚ):=by exact_mod_cast hV
  rw [physical_legs _ _ _ _ hr];unfold simplex shellMass
  simp only [simplex,map_sum,map_smul,smul_eq_mul]
  apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb;apply sum_congr rfl;intro c hc
  simp only [mem_range] at ha hb hc
  rw [integration (by positivity) B n a b c (J-2*r-a-b-c) (by omega)]

def reduced (p i J d n:ℕ):ℚ:=
  let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2
  head₀ p i J*mag₀ A J d*
    ∑r∈range (min d (J/2)+1),radial V J d r/denom J r*shellMass V J d r n

theorem node_sum (V:ℤ) (J d:ℕ):
    node V J d=∑r∈range (min d (J/2)+1),
      (radial V J d r/denom J r) • (fun m=>(shell V J d m r:ℚ)):=by
  funext m;simp only [node,sum_range,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl;intro r hr;ring

theorem original (p i J d n:ℕ) (B:RisingBasis J):block p i J d n=reduced p i J d n:=by
  let V:ℤ:=(p:ℤ)+4+2*i
  have hv:0<V:=by unfold V;omega
  rw [MellinOddKKPrimaryBarnesOrthogonality.block_paired];try dsimp only
  rw [node_sum];simp only [map_sum,map_smul,smul_eq_mul]
  unfold reduced;try dsimp only
  congr 1;apply sum_congr rfl;intro r hr
  rw [original_shell hv J d r n (by have:=mem_range.mp hr;omega) B]

#print axioms physical_legs
#print axioms original
end
end AdS4CFT3.MellinOddKKIntegratedDescendantShell
