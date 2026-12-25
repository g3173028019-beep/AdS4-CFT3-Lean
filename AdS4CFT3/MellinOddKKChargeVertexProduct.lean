import AdS4CFT3.MellinOddKKThirdEdgeShape
/-!
# All-depth contact/threshold vertex transport on fixed 22pp shells

At each inward radial step the physical charge increases by two on
the shifted ancestor; the contact depth decreases by one. The two
signed Einstein/contact ratios cancel to a positive rational product.
The complete product telescopes at every depth, without assuming a
formula for any unmeasured primary, or matching an optical moment.
-/
namespace AdS4CFT3.MellinOddKKChargeVertexProduct
open MellinOddKKThirdEdgeShape (thresholdStep contactStep)

def leg (b:ℚ) (d:ℕ):ℚ:=thresholdStep b/contactStep b d
def vertex : ℕ→ℚ→ℚ
  | 0,_=>1
  | r+1,b=>leg b r*vertex r (b+1)
def rise (x:ℚ):ℕ→ℚ
  | 0=>1
  | r+1=>x*rise (x+1) r

theorem leg_reduced {b:ℚ} (hb:0≤b) (d:ℕ):
    leg b d=(b+2)*((d:ℚ)+1)*(4*b+2*d+13)/(2*(b+1)*(2*b+5)^2) :=by
  unfold leg thresholdStep contactStep
  field_simp (disch:=positivity) <;> ring
theorem leg_pos {b:ℚ} (hb:0≤b) (d:ℕ):0<leg b d := by rw [leg_reduced hb];positivity
theorem rise_pos (r:ℕ) {x:ℚ} (h:0<x):0<rise x r :=by
  induction r generalizing x with
  | zero=>norm_num [rise]
  | succ n ih=>exact mul_pos h (ih (by linarith))

theorem positive (r:ℕ) {b:ℚ} (h:0≤b):0<vertex r b :=by
  induction r generalizing b with
  | zero=>norm_num [vertex]
  | succ n ih=>exact mul_pos (leg_pos h _) (ih (by linarith))

/-- The simple telescoping endpoint factor is indispensable. Dropping
it changes the first inverse-charge correction already at depth one. -/
theorem closed (r:ℕ) {b:ℚ} (h:0≤b):vertex r b=
    ((b+r+1)/(b+1))*(r.factorial:ℚ)*rise (2*b+r+11/2) r/
      (4^r*(rise (b+5/2) r)^2) :=by
  induction r generalizing b with
  | zero=>norm_num [vertex,rise,show b+1≠0 by positivity]
  | succ k ih=>
    rw [vertex,leg_reduced h,ih (by linarith),Nat.factorial_succ,pow_succ,rise,rise]
    push_cast
    have e:2*b+((k:ℚ)+1)+11/2+1=2*(b+1)+k+11/2:=by ring
    have w:b+5/2+1=b+1+5/2:=by ring
    rw [e,w]
    have arg:0<b+1+5/2:=by linarith
    have Z:0<rise (b+1+5/2) k:=rise_pos k arg
    field_simp (disch:=positivity) <;> ring

def normalized (r:ℕ) (p:ℚ):ℚ:=p^r*vertex r ((p-3)/2)/(r.factorial:ℚ)
def multiplier (r:ℕ) (p:ℚ):ℚ:=
  (p+1)*(p+r+7/2)*p/((p-1)*(p+2)^2)*(p/(p+2))^r
theorem normalize_step (r:ℕ) {p:ℚ} (hp:3≤p):
    normalized (r+1) p=multiplier r p*normalized r (p+2) :=by
  have z:0<p:=by linarith
  have hz:0≤(p-3)/2:=by linarith
  have E:(p-3)/2+1=(p+2-3)/2:=by ring
  have nz:(r.factorial:ℚ)≠0:=by positivity
  unfold normalized multiplier
  rw [vertex,leg_reduced hz,E,Nat.factorial_succ,pow_succ,div_pow]
  push_cast
  have D:2*((p-3)/2)+5=p+2:=by ring
  have B:(p+2-3)/2=(p-1)/2:=by ring
  rw [D,B]
  field_simp (disch:=first | positivity | linarith) <;> ring
#print axioms closed
#print axioms normalize_step
end AdS4CFT3.MellinOddKKChargeVertexProduct
