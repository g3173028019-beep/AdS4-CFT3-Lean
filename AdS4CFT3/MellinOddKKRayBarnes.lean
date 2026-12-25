import AdS4CFT3.MellinChargeRayCertificate
import AdS4CFT3.MellinOddKKChargeReadout
/-!
# Pole and degree tracing of the actual crossed Barnes source

Every Pochhammer in a source denominator is a product of explicit
affine charge factors. The only non-factorized polynomial input is the
finite positive-pole recurrence, carried by a degree-certified sheet.
The reflected source is assembled at fixed external charge before any
identification of an OPE coefficient.
-/
namespace AdS4CFT3.MellinOddKKRayBarnes
open Finset
open MellinChargeFactoredPoles (Mono Sheet scalar pure)
open MellinChargeRayCertificate (Affine c z twice halve factor const rise)
open MellinOddKKChargeReadout (a₀ B₀ c₀ residue₀ U₀ source₀ ward₀ head₀ mag₀ moment₀)
open MellinOddKKCompositionQuadrature (poch)
local notation "Σₛ" => MellinChargeRayCertificate.sum

def A (i:ℕ):Affine:=halve (z+c 4)+c i
def B:Affine:=halve (z+c 3)
def fac (i:ℕ):Mono:=const (i.factorial:ℚ)
@[simp] theorem A_val (i:ℕ) (p:ℚ):(A i).at p=a₀ p+i:=by simp [A,a₀]
@[simp] theorem B_val (p:ℚ):B.at p=B₀ p:=by simp [B,B₀]
@[simp] theorem fac_val (n:ℕ) (p:ℚ):(fac n).at p=(n.factorial:ℚ):=MellinChargeRayCertificate.const_at ..

def front : ℕ→ℕ→Sheet
  | 0,k=>scalar (if k=0 then 1 else 0)
  | i+1,0=>(front i 0).weight (const (((i:ℚ)+1/2)^2))
  | i+1,k+1=>((front i (k+1)).weight (const (((i:ℚ)-(k+1:ℕ)+1/2)^2))).plus
      ((front i k).weight (factor (c (2*(i:ℚ))+B-c k)))

theorem front_val (i k:ℕ) (p:ℚ):(front i k).value p=c₀ p i k := by
  induction i generalizing k with
  | zero=>rfl
  | succ i ih=>cases k <;> simp only [front,c₀,MellinChargeFactoredPoles.weight_val,
      MellinChargeFactoredPoles.plus_val,MellinChargeRayCertificate.const_at,
      MellinChargeRayCertificate.factor_at,MellinChargeRayCertificate.add_at,
      MellinChargeRayCertificate.sub_at,MellinChargeRayCertificate.c_at,B_val,ih] <;> ring

def pref (i k:ℕ):Mono:=factor B*rise (A 0) i*rise B k/(fac i*rise (twice B) (2*i))
def residue (i k:ℕ):Sheet:=(front i k).weight (pref i k)

theorem residue_val (i k:ℕ) (p:ℚ):(residue i k).value p=residue₀ p i k := by
  simp [residue,pref,front_val,residue₀];ring

def side (i n:ℕ):Sheet:=
  Σₛ (fun k=>(residue i k).weight
    ((rise (A i) n)^2/(fac n*rise (twice (A i)-c 1) n*
      factor (B+c (2*(i:ℚ))-c k+c n)))) (i+1)

theorem side_val (i n:ℕ) (p:ℚ):(side i n).value p=U₀ p i n := by
  simp [side,U₀,residue_val]

def source (i n:ℕ):Sheet:=
  ((side i n).plus (Σₛ (fun k=>(side i k).weight
    (const ((-1:ℚ)^k)*rise (A i+c k) (n-k)/fac (n-k))) (n+1))).weight (const (1/2))

theorem source_val (i n:ℕ) (p:ℚ):(source i n).value p=source₀ p i n := by
  simp [source,source₀,side_val]
  have t:(∑k∈range (n+1),U₀ p i k*((-1:ℚ)^k*poch (a₀ p+i+k) (n-k)/(n-k).factorial))=
    ∑k∈range (n+1),(-1:ℚ)^k*poch (a₀ p+i+k) (n-k)/(n-k).factorial*U₀ p i k:=by
    apply sum_congr rfl;intro k hk;ring
  rw [t];ring

def ward (t:Affine) (J:ℕ):Mono:=
  const 128*factor (t+c 1)*factor (t-c 1)*factor (t+c (2*(J:ℚ)))*factor (t+c (2*(J:ℚ))+c 2)/
   (const 3*factor (t+c 2)*factor t*factor (t+c (2*(J:ℚ))+c 1)*factor (t+c (2*(J:ℚ))+c 3))

def head (i J:ℕ):Mono:=
  rise (c (1/2)) J*ward (z+c (2*(i:ℚ))) J/(const ((4:ℚ)^(2*i+J))*fac J*ward z 0)

def mag (a:Affine) (J d:ℕ):Mono:=
  let D:=twice a+c J
  rise (D-c 1) J*rise (twice a) (2*J)*(rise a d)^4/
    (const ((2:ℚ)^J)*fac d*rise (D-c (1/2)) d*rise (twice a) (2*d)*(rise a J)^4)

def moment (a:Affine) (n k:ℕ):Mono:=
  rise a (n+k)*rise a n*rise a k/(rise (twice a) (n+k)*fac n)

@[simp] theorem ward_val (t:Affine) (J:ℕ) (p:ℚ):(ward t J).at p=ward₀ (t.at p) J:=by simp [ward,ward₀]
@[simp] theorem head_val (i J:ℕ) (p:ℚ):(head i J).at p=head₀ p i J:=by simp [head,head₀]
@[simp] theorem mag_val (a:Affine) (J d:ℕ) (p:ℚ):(mag a J d).at p=mag₀ (a.at p) J d:=by simp [mag,mag₀]
@[simp] theorem moment_val (a:Affine) (n k:ℕ) (p:ℚ):(moment a n k).at p=moment₀ (a.at p) n k:=by
  simp [moment,moment₀]

#print axioms source_val
end AdS4CFT3.MellinOddKKRayBarnes
