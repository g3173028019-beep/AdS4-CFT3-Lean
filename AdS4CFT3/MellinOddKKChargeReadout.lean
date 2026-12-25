import AdS4CFT3.MellinOddKKNodeKinematics
import AdS4CFT3.MellinOddKKChargeValuation
/-!
# Pointwise charge readout against the unoptimized Barnes–Mack spectrum

Here the reference evaluation takes ordinary rational inputs, uses Finset
sums, runs over *all* four-index conformal monomials, and evaluates the
Newton nodes directly without an array. The independent germ program
runs over clipped composition loops, caches the nodes in an array and
cancels polynomial factors at each arithmetic operation. They coincide
for each rational charge and each finite descendant/spin label. Thus
the symbolic valuation is meaningful for the ordinary conformal
expression, not just for an internal state of the simplifier.
-/
namespace AdS4CFT3.MellinOddKKChargeReadout
open Finset Filter Asymptotics
open MellinOddKKChargeCircuit MellinOddKKCompositionQuadrature MellinOddKKNodeKinematics
open MellinChargeGermCertificate (Entry)

def B₀ (p:ℚ):ℚ:=(p+3)/2
def a₀ (p:ℚ):ℚ:=(p+4)/2

def c₀ (p:ℚ):ℕ→ℕ→ℚ
  | 0,k => if k=0 then 1 else 0
  | i+1,0=>((i:ℚ)+1/2)^2*c₀ p i 0
  | i+1,k+1=>((i:ℚ)-(k+1:ℕ)+1/2)^2*c₀ p i (k+1)+(2*(i:ℚ)+B₀ p-k)*c₀ p i k

def residue₀ (p:ℚ) (i k:ℕ):ℚ:=
  B₀ p*poch (a₀ p) i*c₀ p i k*poch (B₀ p) k/(i.factorial*poch (2*B₀ p) (2*i))

def U₀ (p:ℚ) (i n:ℕ):ℚ:=
  let α:=a₀ p+i
  ∑k∈range (i+1),residue₀ p i k * (poch α n^2/
    (n.factorial*poch (2*α-1) n*(B₀ p+2*i-k+n)))

def source₀ (p:ℚ) (i n:ℕ):ℚ:=
  let α:=a₀ p+i
  ((∑k∈range (n+1),(-1:ℚ)^k*poch (α+k) (n-k)/(n-k).factorial*U₀ p i k)+U₀ p i n)/2

def ward₀ (p:ℚ) (j:ℕ):ℚ:=
  128*(p+1)*(p-1)*(p+2*j)*(p+2*j+2)/
   (3*(p+2)*p*(p+2*j+1)*(p+2*j+3))

def head₀ (p:ℚ) (i j:ℕ):ℚ:=
  poch (1/2) j*ward₀ (p+2*i) j/((4:ℚ)^(2*i+j)*j.factorial*ward₀ p 0)

def mag₀ (A:ℚ) (j d:ℕ):ℚ:=
  let D:=2*A+j
  poch (D-1) j*poch (2*A) (2*j)*poch A d^4/
    ((2:ℚ)^j*d.factorial*poch (D-1/2) d*poch (2*A) (2*d)*poch A j^4)

def newton₀ (f:ℕ→ℚ) (k:ℕ):ℚ:=
  (∑m∈range (k+1),(-1:ℚ)^m*(k.choose m)*f m)/k.factorial

def moment₀ (α:ℚ) (n k:ℕ):ℚ:=
  poch α (n+k)*poch α n*poch α k/(poch (2*α) (n+k)*n.factorial)

def mesh₀ (A:ℚ) (J d n:ℕ):ℚ:=
  ∑k∈range (J+1),newton₀ (fun m=>original (3/2) (eta A J) (tau A d) (abscissa A d m) J) k *
    moment₀ (A+d) n k

def block₀ (p:ℚ) (i J d n:ℕ):ℚ:=
  let A:=a₀ p+i
  head₀ p i J*mag₀ A J d*mesh₀ A J d n

def spectrum (p:ℚ) (q l:ℕ):ℚ:=
  (source₀ p q (2*l) -
    (∑i:Fin q,∑j:Fin (l+(q-i.val)+1),spectrum p i j*block₀ p i (2*j) (q-i) (2*l))-
    (∑j:Fin l,spectrum p q j*block₀ p q (2*j) 0 (2*l)))/head₀ p q (2*l)
termination_by (q,l)
decreasing_by
  all_goals first | apply Prod.Lex.left;exact Fin.is_lt _ | apply Prod.Lex.right;exact Fin.is_lt _

macro "expose_charge" : tactic =>`(tactic|
  simp only [Entry.add_val,Entry.sub_val,Entry.div_val,Entry.mul_val,Entry.pow_val,
    Entry.lit_val,N_phys,factorial_phys,half_phys,one_phys,zero_phys,ofNat_phys,
    Nat.cast_ofNat,rising_phys,Entry.sum_val])

theorem B_read (z:Entry) (p:ℚ) : (B z).phys p=B₀ (z.phys p) := by unfold B B₀;expose_charge
theorem a_read (z:Entry) (p:ℚ) : (a z).phys p=a₀ (z.phys p) := by unfold a a₀;expose_charge
theorem front_read (z:Entry) (i k:ℕ) (p:ℚ) :
    (front z i k).phys p=c₀ (z.phys p) i k := by
  induction i generalizing k with
  | zero => cases k <;> rfl
  | succ i ih =>
    cases k <;> simp only [front,c₀,Entry.pow_val,Entry.add_val,Entry.sub_val,
      Entry.mul_val,N_phys,half_phys,ofNat_phys,Nat.cast_ofNat,B_read,ih]

theorem residue_read (z:Entry) (i k:ℕ) (p:ℚ) :
    (residue z i k).phys p=residue₀ (z.phys p) i k := by
  unfold residue residue₀
  expose_charge
  rw [front_read,B_read,a_read]

theorem side_read (z:Entry) (i n:ℕ) (p:ℚ) :
    (oneSide z i n).phys p=U₀ (z.phys p) i n := by
  unfold oneSide U₀; expose_charge
  simp only [residue_read,B_read,a_read]
  apply sum_congr rfl;intro k hk;ring

theorem source_read (z:Entry) (i n:ℕ) (p:ℚ) :
    (source z i n).phys p=source₀ (z.phys p) i n := by
  unfold source source₀; expose_charge
  simp only [side_read,a_read,add_comm]

theorem ward_read (z:Entry) (j:ℕ) (p:ℚ) : (W z j).phys p=ward₀ (z.phys p) j := by
  unfold W ward₀;expose_charge

theorem head_read (z:Entry) (i j:ℕ) (p:ℚ) : (head z i j).phys p=head₀ (z.phys p) i j := by
  unfold head head₀
  simp only [Entry.div_val,Entry.mul_val,rising_phys,half_phys,Entry.lit_val,
    factorial_phys,ward_read,Entry.add_val,ofNat_phys,N_phys,Nat.cast_ofNat]

theorem mag_read (z:Entry) (j d:ℕ) (p:ℚ) : (mag z j d).phys p=mag₀ (z.phys p) j d := by
  unfold mag mag₀;expose_charge

theorem moment_read (U:Entry) (n k:ℕ) (p:ℚ) :
    (moment U n k).phys p=moment₀ (U.phys p) n k := by
  unfold moment moment₀;expose_charge

/-- Array totalization outside the mesh is immaterial: every node
appearing in a k-th difference has m≤k≤J. -/
theorem cached (J:ℕ) {m:ℕ} (hm:m≤J) (g:ℕ→Entry) :
    (((List.range (J+1)).map g).toArray[m]?).getD 0=g m := by
  have h:m<J+1:=by omega
  simp [List.getElem?_range h]

theorem block_read (z:Entry) (i J d n:ℕ) (p:ℚ) :
    (block z i J d n).phys p=block₀ (z.phys p) i J d n := by
  unfold block block₀ mesh₀
  simp only [Entry.mul_val,Entry.sum_val,head_read,mag_read,Entry.add_val,N_phys,a_read]
  congr 1
  apply sum_congr rfl;intro k hk
  unfold newton₀
  simp only [Entry.div_val,Entry.sum_val,factorial_phys,moment_read,Entry.add_val,N_phys,a_read]
  congr 2
  apply sum_congr rfl;intro m hm
  have h:m≤J:=by have u:=mem_range.mp hk;have v:=mem_range.mp hm;omega
  simp only [Entry.mul_val,Entry.lit_val,show Entry.lit 0=(0:Entry) by rfl,
    cached _ h,mesh_node,Entry.add_val,N_phys,a_read]

/-- Full equality of the optimized and unoptimized descendant subtractions,
with the primary head normalization restored at each row. -/
theorem primary_read (z:Entry) (q l:ℕ) (p:ℚ) :
    (primary z q l).phys p=spectrum (z.phys p) q l := by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q iq =>
    induction l using Nat.strong_induction_on with
    | ind l il =>
      rw [primary,spectrum]
      simp only [Entry.div_val,Entry.sub_val,Entry.mul_val,finSum_eval,source_read,head_read,block_read]
      have low (i:Fin q) (r:ℕ) := iq i i.isLt r
      have ang (j:Fin l) := il j j.isLt
      simp only [low,ang]

/-- Physical odd-charge lattice, licensed by equality with the ordinary
pointwise rational Mack spectrum, not merely an internal symbolic state. -/
theorem large_odd (q l:ℕ) :
    match MellinOddKKChargeValuation.radialAngularPower q l with
    | none => ∀ᶠ b:ℕ in atTop,spectrum (MellinOddKKChargeValuation.oddCharge b) q l=0
    | some (d,c) => c≠0 ∧ (fun b=>spectrum (MellinOddKKChargeValuation.oddCharge b) q l) ~[atTop]
      (fun b=>c*MellinOddKKChargeValuation.oddCharge b^d) := by
  have z:=MellinOddKKChargeValuation.physical_power q l
  cases h:MellinOddKKChargeValuation.radialAngularPower q l with
  | none =>
    rw [h] at z
    simpa only [MellinOddKKChargeValuation.row,primary_read,Entry.charge_val] using z
  | some t =>
    obtain ⟨d,c⟩:=t;rw [h] at z
    simpa only [MellinOddKKChargeValuation.row,primary_read,Entry.charge_val] using z

#print axioms primary_read
#print axioms large_odd
end AdS4CFT3.MellinOddKKChargeReadout
