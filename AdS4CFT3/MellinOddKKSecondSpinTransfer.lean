import AdS4CFT3.MellinOddKKConnectedRadialNormalization
/-!
# The second radial transfer divided by the leading wave of the same spin

The five independently reconstructed sixth-triangle input functions
collapse to one cubic in the physical charge with a small set of spin
polynomial coefficients. The result is finite-band. Extending this
formula to unmeasured spins would require *new* descendant equations.
`transfer` is the factorial-normalized second radial weight, so a
factor of two must be restored when using it as a primary coefficient.
-/
namespace AdS4CFT3.MellinOddKKSecondSpinTransfer
open MellinOddKKConnectedRadialNormalization (raw)
def cubic (J p:ℚ):ℚ := (2*J+3)*(2*J+5)*p^3+
  2*(2*J+5)*(2*J^2+16*J+19)*p^2+
  4*(J^4+20*J^3+122*J^2+273*J+194)*p+
  4*(3*J^4+42*J^3+203*J^2+392*J+252)
def transfer (J p:ℚ):ℚ := 4*(p-1)*(p+1)*(p+2*J)*(p+2*J+2)*cubic J p/
  ((2*J+3)*(2*J+5)*p*(p+2*J+1)*(p+2*J+3)*(2*p+2*J+9)*(2*p+2*J+11))

theorem positive {J p:ℚ} (h:0≤J) (hp:1<p):0<transfer J p :=by
  have z:0<p:=by linarith
  unfold transfer cubic;positivity [sub_pos.mpr hp]

theorem finite_band {p:ℚ} (hp:1<p) {l:ℕ} (d:l≤4) : raw p 2 l=transfer (2*(l:ℚ)) p := by
  have z:0<p:=by linarith
  interval_cases l
  · change 2*(2*(p-1)*(p+2)*(3*p+14)*(5*p^2+40*p+72)/(15*(p+3)*(2*p+9)*(2*p+11)))/(1)=transfer _ p
    norm_num [transfer,cubic] <;> field_simp (disch:=positivity) <;> ring
  · change 2*(16*(p-1)*(p+2)*(p+4)*(p+6)*(7*p^3+118*p^2+624*p+992)/ (21*(p+3)*(p+5)*(p+7)*(2*p+13)*(2*p+15)))/(8*p*(p+2)/(3*(p+1)*(p+3)))=transfer _ p
    norm_num [transfer,cubic] <;> field_simp (disch:=positivity) <;> ring
  · change 2*(256*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)* (143*p^3+2990*p^2+19096*p+34096)/ (5005*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(2*p+17)*(2*p+19)))/(128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7)))=transfer _ p
    norm_num [transfer,cubic] <;> field_simp (disch:=positivity) <;> ring
  · change 2*(2048*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(255*p^3+6358*p^2+47360*p+91488)/(58905*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(2*p+21)*(2*p+23)))/(1024*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10) / (231*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)))=transfer _ p
    norm_num [transfer,cubic] <;> field_simp (disch:=positivity) <;> ring
  · change 2*(65536*(p-1)*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(p+18)*(133*p^3+3850*p^2+32696*p+66896)/(855855*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(p+19)*(2*p+25)*(2*p+27)))/(32768*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)/ (6435*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)))=transfer _ p
    norm_num [transfer,cubic] <;> field_simp (disch:=positivity) <;> ring

#print axioms finite_band
end AdS4CFT3.MellinOddKKSecondSpinTransfer
