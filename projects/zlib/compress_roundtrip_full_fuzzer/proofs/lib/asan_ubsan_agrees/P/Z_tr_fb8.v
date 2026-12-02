(* reloc-zl14g5 5a85f2a45b2fb7bb262057c194bf0240 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_tr_stored Z_tr_fb1 Z_tr_fb2 Z_tr_fb3 Z_tr_fb7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel TreeModel FlushBlockModel RefFlushBlk12 RefFlushBlk13.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).



Definition tfb_SL (X6 : deflate_state) : Z := Z.shiftr (wrap64 (ds_static_len X6 + 3 + 7)) 3.
Definition tfb_OL (X6 : deflate_state) : Z :=
  let opt_lenb := Z.shiftr (wrap64 (ds_opt_len X6 + 3 + 7)) 3 in
  if (tfb_SL X6 <=? opt_lenb) || (ds_strategy X6 =? Z_FIXED) then tfb_SL X6 else opt_lenb.


