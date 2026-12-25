import AdS4CFT3.MellinOddKKRayBarnes
/-!
# Certified pole rays for the four-index Mack block and its Newton projection

Angular legs contain charge polynomials only. The radial normalization,
head, moment, and Pochhammer factorials are factored before multiplying
the polynomial sheet. This gives a degree bound for a full projected
block without constructing a Euclidean denominator reduction of the
original four-index rational circuit. The value agrees pointwise with
the unoptimized conformal polynomial at every rational charge.
-/
namespace AdS4CFT3.MellinOddKKRayMack
open Finset
open MellinChargeFactoredPoles (Mono Sheet scalar pure)
open MellinChargeRayCertificate (Affine c z twice factor const rise)
open MellinOddKKRayBarnes (A fac head mag moment)
open MellinChargeGermCertificate (Entry)
open MellinOddKKNodeKinematics
open MellinOddKKCompositionQuadrature (rising_phys poch)
open MellinOddKKChargeReadout (block₀ mesh₀ newton₀)
local notation "Σₛ" => MellinChargeRayCertificate.sum

def angular (a:Affine) (J d m r k₀ k₁ k₂ k₃:ℕ):Mono:=
  let u:=a-c (1/2)
  let w:=c 1-a-c J
  let v:=a+c d+c m
  let v':=c (-(m:ℚ))
  const ((-1:ℚ)^(k₀+k₃))*rise u (J-r-k₀-k₁)*rise u (J-r-k₂-k₃)*
    rise w (J-r-k₀-k₂)*rise w (J-r-k₁-k₃)*rise v k₀*rise v' k₁*rise v' k₂*rise v k₃/
    (fac k₀*fac k₁*fac k₂*fac k₃)

def angularSum (a:Affine) (J d m r:ℕ):Sheet:=
  let M:=J-2*r
  Σₛ (fun k₀=>Σₛ (fun k₁=>Σₛ (fun k₂=>pure (angular a J d m r k₀ k₁ k₂ (M-k₀-k₁-k₂)))
    (min m (M-k₀-k₁)+1)) (min m (M-k₀)+1)) (M+1)

def radial (a:Affine) (J d r:ℕ):Mono:=
  let wav:=const ((-1:ℚ)^r)*fac J/
    (rise (c (3/2)+c J-c 1-c r) r*const ((2:ℚ)^(2*r))*fac r*fac (J-2*r))
  wav*const ((2:ℚ)^(J+2*r))*rise (c (3/2)-twice a-c J-c d) r*
    rise (c (-(d:ℚ))) r*fac (J-2*r)/
    (rise (c 2-twice a-c J) J*rise (twice a+c J-c 1) J)

def node (a:Affine) (J d m:ℕ):Sheet:=
  Σₛ (fun r=>(angularSum a J d m r).weight (radial a J d r)) (min d (J/2)+1)

def diff (a:Affine) (J d k:ℕ):Sheet:=
  (Σₛ (fun m=>(node a J d m).weight (const ((-1:ℚ)^m*(k.choose m:ℚ)))) (k+1)).weight (fac k).inv

def block (i J d n:ℕ):Sheet:=
  let a:=A i
  (Σₛ (fun k=>(diff a J d k).weight (moment (a+c d) n k)) (J+1)).weight (head i J*mag a J d)

theorem angular_val (a:Affine) (U:Entry) (p:ℚ) (h:U.phys p=a.at p) (J d m r k₀ k₁ k₂ k₃:ℕ):
    (angular a J d m r k₀ k₁ k₂ k₃).at p=
      (MellinOddKKChargeCircuit.angular U J d m r k₀ k₁ k₂ k₃).phys p := by
  simp [angular,MellinOddKKChargeCircuit.angular,Entry.div_val,Entry.mul_val,Entry.lit_val,
    Entry.add_val,Entry.sub_val,h]

theorem angularSum_val (a:Affine) (U:Entry) (p:ℚ) (h:U.phys p=a.at p) (J d m r:ℕ) :
    (angularSum a J d m r).value p=(MellinOddKKChargeCircuit.angularSum U J d m r).phys p := by
  simp only [angularSum,MellinOddKKChargeCircuit.angularSum,MellinChargeRayCertificate.sum_value,
    MellinChargeFactoredPoles.pure_val,Entry.sum_val,angular_val a U p h]

theorem radial_val (a:Affine) (U:Entry) (p:ℚ) (h:U.phys p=a.at p) (J d r:ℕ) :
    (radial a J d r).at p=(MellinOddKKChargeCircuit.radial U J d r).phys p := by
  simp [radial,MellinOddKKChargeCircuit.radial,Entry.div_val,Entry.mul_val,Entry.add_val,Entry.neg_val,
    Entry.sub_val,Entry.lit_val,h]

theorem node_val (a:Affine) (U:Entry) (p:ℚ) (h:U.phys p=a.at p) (J d m:ℕ) :
    (node a J d m).value p=(MellinOddKKChargeCircuit.node U J d m).phys p := by
  simp only [node,MellinOddKKChargeCircuit.node,MellinChargeRayCertificate.sum_value,Entry.sum_val,
    MellinChargeFactoredPoles.weight_val,Entry.mul_val,angularSum_val a U p h,radial_val a U p h]
  apply sum_congr rfl;intro r hr;ring

theorem physical_node (a:Affine) (J d m:ℕ) (p:ℚ) : (node a J d m).value p=
    original (3/2) (eta (a.at p) J) (tau (a.at p) d) (abscissa (a.at p) d m) J := by
  rw [node_val a (Entry.lit (a.at p)) p rfl,mesh_node,Entry.lit_val]

theorem block_val (i J d n:ℕ) (p:ℚ):(block i J d n).value p=block₀ p i J d n := by
  simp only [block,block₀,mesh₀,MellinChargeFactoredPoles.weight_val,MellinChargeRayCertificate.sum_value,
    MellinChargeRayCertificate.mono_mul,MellinOddKKRayBarnes.head_val,MellinOddKKRayBarnes.mag_val,
    MellinOddKKRayBarnes.A_val,MellinOddKKRayBarnes.moment_val,MellinChargeRayCertificate.add_at,
    MellinChargeRayCertificate.c_at]
  rw [mul_comm]
  congr 1
  apply sum_congr rfl;intro k _
  congr 1
  simp only [diff,MellinChargeFactoredPoles.weight_val,MellinChargeRayCertificate.sum_value,
    MellinChargeRayCertificate.const_at,Mono.inv_at,MellinOddKKRayBarnes.fac_val,physical_node,
    MellinOddKKRayBarnes.A_val,newton₀,div_eq_mul_inv]
  congr 1;apply sum_congr rfl;intro m _;ring

#print axioms block_val
end AdS4CFT3.MellinOddKKRayMack
