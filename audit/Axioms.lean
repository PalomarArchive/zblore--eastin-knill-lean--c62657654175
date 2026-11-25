/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import EastinKnill

/-!
# Axioms of the main results

Fails if any of the four theorems of `Challenge.lean`, or the error-detection step near the
identity, comes to depend on anything beyond Lean's three standard axioms.
-/

/--
info: 'EastinKnill.isLogical_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EastinKnill.isLogical_iff

/--
info: 'EastinKnill.finitely_many_logical_gates' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EastinKnill.finitely_many_logical_gates

/--
info: 'EastinKnill.eastin_knill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EastinKnill.eastin_knill

/--
info: 'EastinKnill.eastin_knill_transversal' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EastinKnill.eastin_knill_transversal

/--
info: 'EastinKnill.exists_transversal_mul_eq_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EastinKnill.exists_transversal_mul_eq_smul
