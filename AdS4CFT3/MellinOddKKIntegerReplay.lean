import AdS4CFT3.MellinOddKKIntegerAngular
import AdS4CFT3.MellinOddKKTriangularReplay
/-!
# Integer-node replay of the full projected CFT primary equation

Compute the four-leg angular shell over integers precisely once per
radial index and Newton node. The remaining radial prefactors, Mellin
moments and primary head remain exact rationals. The cached numerical
evaluator is proved equal to the original pointwise source/descendant
equation before being used in charge-polynomial interpolation proofs.
-/
namespace AdS4CFT3.MellinOddKKIntegerReplay
open Finset
open MellinChargeGermCertificate (Entry)
open MellinOddKKIntegerAngular (denom shell shell_spec)
open MellinOddKKTriangularReplay (addTerms proposed cell)
open MellinOddKKCompositionQuadrature (poch rising_phys)
open MellinOddKKNodeKinematics
open MellinOddKKChargeReadout (a₀ source₀ head₀ block₀ mesh₀ newton₀ mag₀ moment₀)
local notation "Σq" => addTerms

def radial (V:ℤ) (J d r:ℕ):ℚ:=
  let A:ℚ:=(V:ℚ)/2
  let wave:=(-1:ℚ)^r*J.factorial/
    (poch (3/2+J-1-r) r*(2:ℚ)^(2*r)*r.factorial*(J-2*r).factorial)
  wave*(2:ℚ)^(J+2*r)*poch (3/2-2*A-J-d) r*poch (-(d:ℚ)) r*(J-2*r).factorial/
    (poch (2-2*A-J) J*poch (2*A+J-1) J)

def node (V:ℤ) (J d m:ℕ):ℚ:=
  Σq (fun r=>radial V J d r*((shell V J d m r:ℚ)/denom J r)) (min d (J/2)+1)

def block (p i J d n:ℕ):ℚ:=
  let V:ℤ:=(p:ℤ)+4+2*i
  let A:ℚ:=(V:ℚ)/2
  let nodes:=((List.range (J+1)).map (node V J d)).toArray
  let diff (k:ℕ):ℚ:=Σq (fun m=>(-1:ℚ)^m*(k.choose m:ℚ)*nodes[m]?.getD 0) (k+1)/k.factorial
  head₀ p i J*mag₀ A J d*Σq (fun k=>diff k*moment₀ (A+d) n k) (J+1)

def trial (p q l:ℕ):ℚ:=
  (source₀ p q (2*l)-
    Σq (fun i=>Σq (fun j=>proposed p i j*block p i (2*j) (q-i) (2*l)) (l+(q-i)+1)) q-
    Σq (fun j=>proposed p q j*block p q (2*j) 0 (2*l)) l)/head₀ p q (2*l)

theorem radial_exact {V:ℤ} {U:Entry} (p:ℚ) (UV:U.phys p=(V:ℚ)/2) (J d r:ℕ):
    radial V J d r=(MellinOddKKChargeCircuit.radial U J d r).phys p := by
  simp [radial,MellinOddKKChargeCircuit.radial,Entry.mul_val,Entry.div_val,Entry.add_val,Entry.sub_val,
    Entry.neg_val,Entry.lit_val,UV]

theorem sum_range (v:ℕ→ℚ) (n:ℕ):Σq v n=∑j∈range n,v j := by
  induction n with
  | zero=>simp [addTerms]
  | succ n ih=>rw [addTerms,ih,sum_range_succ]

theorem node_exact {V:ℤ} {U:Entry} (p:ℚ) (UV:U.phys p=(V:ℚ)/2) (J d m:ℕ) :
    node V J d m=(MellinOddKKChargeCircuit.node U J d m).phys p := by
  simp only [node,MellinOddKKChargeCircuit.node,Entry.sum_val,Entry.mul_val,sum_range]
  apply sum_congr rfl;intro r hr
  have h:2*r≤J:=by have:=mem_range.mp hr;omega
  rw [radial_exact p UV,shell_spec p UV J d m r h]

theorem node_original (V:ℤ) (J d m:ℕ) : node V J d m=
    original (3/2) (eta ((V:ℚ)/2) J) (tau ((V:ℚ)/2) d) (abscissa ((V:ℚ)/2) d m) J := by
  rw [node_exact (U:=Entry.lit ((V:ℚ)/2)) 0 rfl,mesh_node,Entry.lit_val]

theorem block_exact (p i J d n:ℕ):block p i J d n=block₀ p i J d n := by
  let V:ℤ:=(p:ℤ)+4+2*i
  have a:((V:ℤ):ℚ)/2=a₀ p+i:=by unfold V a₀;push_cast;ring
  unfold block block₀ mesh₀
  change head₀ p i J*mag₀ ((V:ℚ)/2) J d*_ = _
  rw [a,sum_range]
  congr 1
  apply sum_congr rfl;intro k hk
  congr 1
  unfold newton₀;dsimp only;rw [sum_range];congr 1
  apply sum_congr rfl;intro m hm
  have mJ:m<J+1:=by have:=mem_range.mp hm;have:=mem_range.mp hk;omega
  simp only [List.getElem?_toArray,List.getElem?_map,List.getElem?_range mJ,Option.map_some,
    Option.getD_some]
  rw [node_original];simp only [←a];rfl

theorem trial_exact (p q l:ℕ):trial p q l=cell p (proposed p) q l := by
  simp only [trial,cell,MellinOddKKChargeReadout.source_read,MellinOddKKChargeReadout.head_read,
    MellinOddKKChargeReadout.block_read,Entry.lit_val,block_exact]

/-- Each cell receives only as many arithmetic charge samples as its
proof-derived numerator degree requires. -/
def Checked (q l n:ℕ):Prop:=∀i:Fin n,trial (i.val+2) q l=proposed (i.val+2) q l
instance (q l n:ℕ):Decidable (Checked q l n):=inferInstanceAs (Decidable (∀i:Fin n,_))

theorem original_samples {q l n:ℕ} (h:Checked q l n) (i:Fin n) :
    cell ((i.val:ℚ)+2) (proposed ((i.val:ℚ)+2)) q l=proposed ((i.val:ℚ)+2) q l := by
  have z:=h i
  rw [trial_exact] at z
  simpa only [Nat.cast_add,Nat.cast_ofNat] using z

#print axioms trial_exact
end AdS4CFT3.MellinOddKKIntegerReplay
