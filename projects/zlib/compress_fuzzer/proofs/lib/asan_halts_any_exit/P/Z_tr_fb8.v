(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: the lemmas tfb_emit_ns, tfb_emit_all and tfb_optlen, which no proof uses, are
   taken out; files that nothing here uses are no longer loaded; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_tr_fb1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel TreeModel FlushBlockModel RefFlushBlk12 RefFlushBlk13.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition tfb_SL (X6 : deflate_state) : Z := Z.shiftr (wrap64 (ds_static_len X6 + 3 + 7)) 3.
Definition tfb_OL (X6 : deflate_state) : Z :=
  let opt_lenb := Z.shiftr (wrap64 (ds_opt_len X6 + 3 + 7)) 3 in
  if (tfb_SL X6 <=? opt_lenb) || (ds_strategy X6 =? Z_FIXED) then tfb_SL X6 else opt_lenb.

Definition tfb_optlen_post (L : dlay) (X5 : deflate_state) (sp : word) (last len bufp mb : Z)
    (ra gp tp t0 t1 t2 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a2 a4 m',
    ms' = MS (tfR L sp last len bufp ra gp tp t0 t1 t2 (wz mb) (wz (tfb_SL (tfb_X6 X5 mb))) a2 (wz (tfb_OL (tfb_X6 X5 mb))) a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz 0x1b544) fc None m' (seg_rom psegs)
    /\ munch [(dl_As L + 5912, dl_As L + 5920)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ dsD m' L (tfb_X6 X5 mb).
