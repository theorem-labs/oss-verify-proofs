(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: psel, prun and follow moved here, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MallocCtrl.v (lines 13-16, 18-20, 30-32, 505-511: psel, prun with their section's context, follow), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Malloc.v, SHA-256
   dd49959f05ddb7cce32be9c07a9243d26a4e140fb4cc6ef757d5e63297499d47; the items that hold data of
   asan_agrees_alloc_forced_only/Spec/Malloc.v; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: comments reworded. *)
(* 1 module: data of the program that stood in MallocAnd3More.Malloc (Malloc). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool.
From stdpp Require gmap.

Module Malloc.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool stdpp.gmap.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.
Definition size_classes : list Z :=
  [1; 2; 3; 4; 5; 6; 7; 8;
   9; 10; 12; 15;
   18; 20; 25; 31;
   36; 42; 50; 63;
   72; 84; 102; 127;
   146; 170; 204; 255;
   292; 340; 409; 511;
   584; 682; 818; 1023;
   1169; 1364; 1637; 2047;
   2340; 2730; 3276; 4095;
   4680; 5460; 6552; 8191].
Definition small_cnt_tab : list (list Z) :=
  [[30;30;30]; [31;15;15]; [20;10;10]; [31;15;7]; [25;12;6];
   [21;10;5]; [18;8;4]; [31;15;7]; [28;14;6]].
Definition med_cnt_tab : list Z := [28; 24; 20; 32].
End Malloc.
