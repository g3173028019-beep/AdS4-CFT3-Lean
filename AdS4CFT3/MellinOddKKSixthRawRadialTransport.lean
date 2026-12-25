import AdS4CFT3.MellinOddKKFifthEdgeForecast
import AdS4CFT3.MellinOddKKChargeVertexProduct
import AdS4CFT3.MellinOddKKSixthTriangle
/-!
# The seven raw on-shell radial inputs on a common sixth shell

The compact H functions use one total twist coordinate, but the source
coefficients originate at *seven distinct external charges*. This file
transports the table at each original charge using the product of the
actual signed contact/Einstein vertex ratios. The identity is kinematic
until the associated primary coefficients have been source-certified.
-/
namespace AdS4CFT3.MellinOddKKSixthRawRadialTransport
open MellinOddKKThirdEdgeShape (H1 H2 H3)
open MellinOddKKFourthEdgeDrift (H4)
open MellinOddKKFifthEdgeForecast (H5)
open MellinOddKKChargeVertexProduct (vertex leg)
open MellinOddKKSixthTriangle (table)

def H6 (m:ℚ):ℚ:=(512512*m^9-256256*m^8-6662656*m^7-1208064*m^6+24426688*m^5+
 14167712*m^4-21170592*m^3-14803952*m^2+1066418*m+549815)/
 (1001*(2*m-7)*(2*m-5)*(2*m-3)*(2*m-1)^2*(2*m+1)^2*(2*m+3)^2)
def shape (m:ℚ):ℕ→ℚ
  | 0=>1 | 1=>H1 m | 2=>H2 m | 3=>H3 m | 4=>H4 m | 5=>H5 m | 6=>H6 m | _=>0

theorem transport {b:ℚ} (hb:0≤b) {j:ℕ} (hj:j≤6):
    table (2*b+3) j 0*vertex j b=shape (b+j) j:=by
  interval_cases j
  · change (1:ℚ)*1=1
    norm_num
  · change MellinOddKKTriangularReplay.proposed (2*b+3) 1 0 * vertex 1 b=H1 (b+1)
    rw [MellinOddKKChargeVertexProduct.closed 1 hb]
    norm_num [MellinOddKKTriangularReplay.proposed,MellinOddKKChargeVertexProduct.rise,H1]
    field_simp (disch:=first|positivity|linarith [hb]) <;> ring
  · change MellinOddKKTriangularReplay.proposed (2*b+3) 2 0 * vertex 2 b=H2 (b+2)
    rw [MellinOddKKChargeVertexProduct.closed 2 hb]
    norm_num [MellinOddKKTriangularReplay.proposed,MellinOddKKChargeVertexProduct.rise,H2]
    field_simp (disch:=first|positivity|linarith [hb]) <;> ring
  · change MellinOddKKThirdEdgeShape.thirdPrimary (2*b+3)*vertex 3 b=H3 (b+3)
    convert! MellinOddKKThirdEdgeShape.third_row hb using 1
    simp only [vertex,leg,mul_one]
    ring_nf
  · change MellinOddKKFourthTriangle.scalar (2*b+3)*vertex 4 b=H4 (b+4)
    convert! MellinOddKKFourthEdgeDrift.transfer hb using 1
    simp only [vertex,leg,mul_one]
    ring_nf
  · change MellinOddKKFifthTriangle.scalar (2*b+3)*vertex 5 b=H5 (b+5)
    convert! MellinOddKKFifthEdgeForecast.transported hb using 1
    simp only [vertex,leg,MellinOddKKFifthEdgeForecast.vertex,mul_one]
    ring_nf
  · change MellinOddKKSixthTriangle.scalar (2*b+3)*vertex 6 b=H6 (b+6)
    rw [MellinOddKKChargeVertexProduct.closed 6 hb]
    norm_num [MellinOddKKSixthTriangle.scalar,MellinOddKKChargeVertexProduct.rise,H6,Nat.factorial]
    field_simp (disch:=first|positivity|linarith [hb]) <;> ring

/-- All bins use the common m=b+6 only *after* the charge shift. -/
theorem shifted (b j:ℕ) (hj:j≤6):
    table (MellinOddKKChargeValuation.oddCharge (b+(6-j))) j 0*
      vertex j ((b+(6-j):ℕ):ℚ)=shape ((b:ℚ)+6) j :=by
  unfold MellinOddKKChargeValuation.oddCharge
  rw [transport (Nat.cast_nonneg _) hj]
  have E:((b+(6-j):ℕ):ℚ)+(j:ℚ)=(b:ℚ)+6:=by
    exact_mod_cast (show b+(6-j)+j=b+6 by omega)
  rw [E]
#print axioms shifted
end AdS4CFT3.MellinOddKKSixthRawRadialTransport
