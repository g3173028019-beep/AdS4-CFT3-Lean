import AdS4CFT3.MellinOddKKFourthEdgeDrift
/-!
# Two measured charge shells remove the first discretization bias

Fix the total KK shell m and restore all contact and Einstein vertex
ratios before forming a forward difference. Combine the resulting
Taylor coefficients at m and 2m as 2 C(2m)−C(m). This extrapolation
does not use the unknown limiting coefficient. The residual for each
of the first four derivatives is now O(1/m²), with explicit constants
valid already at m=4, not merely asymptotically. The residual changes
sign with jet order, so the extrapolates are not simultaneous lower
(or upper) estimates of the physical Stieltjes moments.
-/
namespace AdS4CFT3.MellinOddKKTwoShellReadout
open MellinOddKKThirdEdgeShape (H1 H2 H3)
open MellinOddKKFourthEdgeDrift (H4)
set_option maxHeartbeats 3000000

def read:ℕ→ℚ→ℚ
  | 0,_=>1
  | 1,m=>(m+2)*(H1 m-1)
  | 2,m=>(m+2)^2*(H2 m-2*H1 m+1)/2
  | 3,m=>(m+2)^3*(H3 m-3*H2 m+3*H1 m-1)/6
  | 4,m=>(m+2)^4*(H4 m-4*H3 m+6*H2 m-4*H1 m+1)/24
  | _,_=>0

def extrap (k:ℕ) (m:ℚ):ℚ:=2*read k (2*m)-read k m
def target:ℕ→ℚ|0=>1|1=>2/3|2=>7/15|3=>12/35|4=>83/315|_=>0
def allowance:ℕ→ℚ|1=>1/4|2=>1/5|3=>1|4=>7|_=>0
def sign:ℕ→ℚ|1=>1|2=>1|3=> -1|4=> -1|_=>0

def evaluate:List ℚ→ℚ→ℚ
  | [],_=>0
  | a::s,u=>a+u*evaluate s u

def num:ℕ→List ℚ
  | 1=>[2]
  | 2=>[1065249,825802,239272,30704,1472]
  | 3=>[1312672140,1657146544,870082624,243174752,38152064,3185664,110592]
  | 4=>[948094652094075,2106316778406840,2101253085577052,1239593432611584,478913101497408,126619185831808,23201434643584,2909507080192,238972971008,11609079808,253296640]
  | _=>[]

def den:ℕ→ℚ→ℚ
  | 1,m=>(2*m+3)*(4*m+3)
  | 2,m=>15*(2*m+1)*(2*m+3)^2*(4*m+1)*(4*m+3)^2
  | 3,m=>35*(2*m-1)*(2*m+1)*(2*m+3)^2*(4*m-1)*(4*m+1)*(4*m+3)^2
  | 4,m=>315*(2*m-3)*(2*m-1)*(2*m+1)^2*(2*m+3)^2*(4*m-3)*(4*m-1)*(4*m+1)^2*(4*m+3)^2
  | _,_=>1

def margin:ℕ→List ℚ
  | 1=>[81/4,9/2]
  | 2=>[3005595,3170870,1367499,307870,38072,2448,64]
  | 3=>[3557980035,7060635116,5995687604,2858359232,839350416,155809312,17885312,1162240,32768]
  | 4=>[218645215481925,4259971317198960,10047150349625833,11275030580282600,7671337913181268,3489862738396544,1111753789605504,252792790395008,41004816260992,4648480075776,350689957888,15843950592,324730880]
  | _=>[]


theorem positive_den {m:ℚ} (h:4≤m) {k:ℕ} (ku:k≤4):0<den k m:=by
  have h0:0<m:=by linarith
  have n1:0<2*m-1:=by linarith
  have n3:0<2*m-3:=by linarith
  have n4:0<4*m-1:=by linarith
  have n5:0<4*m-3:=by linarith
  rcases k with _|_|_|_|_|k
  all_goals first | omega | (simp only [den];positivity)

theorem exact_error {m:ℚ} (h:4≤m) {k:ℕ} (ku:k≤4):
    extrap k m-target k=sign k*evaluate (num k) (m-4)/den k m := by
  have h0:0<m:=by linarith
  rcases k with _|_|_|_|_|k
  all_goals first | omega | (norm_num [extrap,read,target,num,den,evaluate,sign,H1,H2,H3,H4]
    <;> field_simp (disch:=first|positivity|linarith) <;> ring)

theorem certificate (m:ℚ) {k:ℕ} (ku:k≤4) :
    allowance k*den k m-m^2*evaluate (num k) (m-4)=evaluate (margin k) (m-4) := by
  rcases k with _|_|_|_|_|k
  all_goals first | omega | (norm_num [allowance,num,margin,den,evaluate] <;> ring)

theorem positive_num {m:ℚ} (hm:4≤m) {k:ℕ} (kl:1≤k) (ku:k≤4):
    0<evaluate (num k) (m-4) := by
  have u:0≤m-4:=sub_nonneg.mpr hm
  rcases k with _|_|_|_|_|k
  all_goals first | omega | (norm_num [num,evaluate] <;> positivity)

theorem nonnegative_margin {m:ℚ} (hm:4≤m) {k:ℕ} (ku:k≤4):
    0≤evaluate (margin k) (m-4) := by
  have u:0≤m-4:=sub_nonneg.mpr hm
  rcases k with _|_|_|_|_|k
  all_goals first | omega | (norm_num [margin,evaluate] <;> positivity)

theorem signed {m:ℚ} (hm:4≤m) {k:ℕ} (kl:1≤k) (ku:k≤4):
    0<sign k*(extrap k m-target k) := by
  rw [exact_error hm ku,mul_div_assoc']
  have one:sign k*sign k=1:=by rcases k with _|_|_|_|_|k <;> first | omega | norm_num [sign]
  rw [←mul_assoc,one,one_mul]
  exact div_pos (positive_num hm kl ku) (positive_den hm ku)

theorem bounded {m:ℚ} (hm:4≤m) {k:ℕ} (ku:k≤4):
    |extrap k m-target k|≤allowance k/m^2 := by
  rcases eq_or_ne k 0 with rfl|kn
  · norm_num [extrap,read,target,allowance]
  have kl:1≤k:=by omega
  have p:0<m:=by linarith
  have n:0<evaluate (num k) (m-4):=positive_num hm kl ku
  have d:=positive_den hm ku
  have a:|sign k|=1:=by rcases k with _|_|_|_|_|k <;> first | omega | norm_num [sign]
  rw [exact_error hm ku,abs_div,abs_mul,a,one_mul,abs_of_pos n,abs_of_pos d]
  apply (div_le_div_iff₀ d (sq_pos_of_pos p)).2
  linarith only [certificate m ku,nonnegative_margin hm ku]

#print axioms signed
#print axioms bounded
end AdS4CFT3.MellinOddKKTwoShellReadout
