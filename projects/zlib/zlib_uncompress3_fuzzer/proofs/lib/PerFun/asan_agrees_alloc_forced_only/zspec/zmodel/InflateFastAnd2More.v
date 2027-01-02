(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/InflateFast.v, SHA-256
   4edf50bca96b97bdb11b4a5f326d29719c136c20b9ecf029cd60e21fd9c897b8 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/InflateArms.v, SHA-256
   0e825e1200d5736352867bc625862f2be3ed03a551f6bdd67343afa2c43d0d53 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/InftreesCoverage.v,
   SHA-256 b4c1f9e4dd88532d6032ba36461e391dd8a55a606bbd56a1f1b73257dbac7fa0; 3 files joined in one, each a module with
   its old name; only the library's path. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/InflateArmsAnd2More.v,
   SHA-256 25b0fe6a2b355cd019671e40aff00c1912c3d2d132a6b4e0a47c70a977bbbe87; 3 modules of that file joined in this one;
   lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/InflateFastAnd2More.v,
   SHA-256 7b4a50647a0130a171d9370f342f77b2f4d13dc06d8646b3f75dc5fd427b3afb; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them InflateFastAnd2More.<module>: InflateFast,
   InflateArms, InftreesCoverage. *)
From Stdlib Require ZArith.ZArith Lists.List Bool.Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require Prog
  ZIface
  InflateState Inftrees.

Module InflateFast.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Prog ZIface
  InflateState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition zmask (n : Z) : Z := wrap32 (Z.shiftl 1 n - 1).

Inductive fromptr : Set := FWin (i : Z) | FOut (i : Z).

Record ffs : Type := mkF {
  f_in : Z; f_out : Z; f_hold : Z; f_bits : Z;
  f_len : Z; f_dist : Z; f_op : Z;
  f_from : fromptr;
  f_ob : arr
}.
End InflateFast.

Module InflateArms.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Prog ZIface
  InflateState
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.


Definition BITSv (hold n : Z) : Z := Z.land (wrap32 hold) (zmask n).

Definition BITS (n : Z) : AM Z := gr (fun r => BITSv (ir_hold r) n).
Definition HOLD : AM Z := gr ir_hold.
End InflateArms.

Module InftreesCoverage.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Prog ZIface
  InflateState
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition it_room (ty : codetype) : Z :=
  match ty with CODES => 128 | LENS => ENOUGH_LENS | DISTS => ENOUGH_DISTS end.
End InftreesCoverage.
