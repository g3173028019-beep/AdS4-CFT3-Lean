import AdS4CFT3.D4BosonicCharacter
/-! The one-particle bosonic thermal character (not a full determinant or
a supersymmetric index). Zero-energy collective coordinates are not
included in the trace. -/
noncomputable section
namespace AdS4CFT3.D4BosonicCharacter
theorem descending (n:ℕ):positive n=8*n.descFactorial 3+24*n.descFactorial 2+18*n.descFactorial 1:=by
 cases n with
 | zero=>decide
 | succ m=>
   rw [bosons];rcases m with _|m
   · decide
   · rcases m with _|m
     · decide
     · simp [Nat.descFactorial];ring
theorem character {x:ℂ} (hx:‖x‖<1):
 HasSum (fun n:ℕ=>(positive n:ℂ)*x^n) ((18*x+12*x^2+18*x^3)/(1-x)^4):=by
 have H (j:ℕ):HasSum (fun n:ℕ=>(n.descFactorial j:ℂ)*x^n) ((j.factorial:ℂ)*x^j/(1-x)^(j+1)):=
   hasSum_descFactorial_mul_geometric_of_norm_lt_one j hx
 have d:1-x≠0:=by
   intro E;have X:x=1:=by linear_combination -E
   subst x;simpa using hx
 convert (((H 3).mul_left 8).add ((H 2).mul_left 24)).add ((H 1).mul_left 18) using 1
 · funext n;rw [descending];push_cast;change _=8*(_*x^n)+24*(_*x^n)+18*(_*x^n);ring
 · norm_num [Nat.factorial];field_simp [d];ring
end AdS4CFT3.D4BosonicCharacter
#print axioms AdS4CFT3.D4BosonicCharacter.character
