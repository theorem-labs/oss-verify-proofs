(* Machine-generated data computed from the task's compiled program image. *)
(* Modified by Theorem Labs, 2026-11: move the checked image table entries for Malloc into a separate data module. *)
From Stdlib Require Import ZArith List String.
Import ListNotations.
Open Scope Z_scope.

Abbreviation size_classes_table_0 := ([1; 2; 3; 4; 5; 6; 7; 8;
   9; 10; 12; 15;
   18; 20; 25; 31;
   36; 42; 50; 63;
   72; 84; 102; 127;
   146; 170; 204; 255;
   292; 340; 409; 511;
   584; 682; 818; 1023;
   1169; 1364; 1637; 2047;
   2340; 2730; 3276; 4095;
   4680; 5460; 6552; 8191] : list Z) (only parsing).
