(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zl_defl_iface.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 23 of its 76 lines of code are new or changed and 20 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDP/DP_Stmt.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 7d9005f2faaab90e9bb09c75af226e09 *)
                                                  
(** * GzDP.DP_Stmt: the statements of deflateParams (0x19090) and slide_hash (0x1a2dc) on gzio_fuzzer's issued
(* reloc_lits: moved to the unpatched link (inv3) *)
    image

    The source's [P.Zl_defl_iface] (example_large) moved to gzio's link and widened to what gzsetparams hands
    deflateParams: any int level and strategy (Z_DEFAULT_COMPRESSION is 6; an invalid one returns Z_STREAM_ERROR
    with the state unchanged), strategy 0..4, the four states gzio's streams take (42, 57, 113, 666), and its own
    deflate(Z_BLOCK) through [GzDA.DA_Stmt.deflate_in_stmtg4] (path [defl_pathg4]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_defl_iface Z_defl_model Z_defl_path Zg_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Model DA_Stmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(** ** slide_hash (deflate.c), called by deflateParams' level change from level 0 with matches = 1 *)

Definition ZL_SLIDE_HASH : Z := 0x1a6c0.

Definition slide_hash_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (d : deflate_state) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_As L + 5960, dl_As L + 5964)] m m'  (* 1.4: slide_hash also sets s->slid = 1 *)
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ DST m' L (slide_hash d).

Definition slide_hash_stmt : Prop :=
  forall (L : dlay) (d : deflate_state)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DST m L d -> mem_inv psegs m ->
  ds_w_size d = 32768 -> ds_hash_size d = 32768 ->
  (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_head d) i < 65536) ->
  (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_prev d) i < 65536) ->
  a0 = wz (dl_As L) ->
  evt psegs (slide_hash_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L d m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZL_SLIDE_HASH) fc None m (seg_rom psegs)).

(** ** deflateParams *)

Definition ZL_DEFLATEPARAMS : Z := 0x194d0.
Definition Z_DPARAMS_STACK : Z := 48 + Z_DEFLATE_IN_STACK.

(** The level change at [X] (after any flush), for a valid [level] and [strategy] *)
Definition dparams_lv (level strategy : Z) (R : deflate_state * Z) (X : deflate_state) : Prop :=
  0 <= ds_level X <= 9 /\ 0 <= ds_matches X < 2^31
  /\ (ds_level X = level -> R = (set_strategy X strategy, 0))
  /\ (ds_level X <> level ->
      (ds_level X = 0 -> ds_matches X <> 0 ->
         ds_w_size X = 32768 /\ ds_hash_size X = 32768
         /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_head X) i < 65536)
         /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_prev X) i < 65536))
      /\ R = (set_strategy (dparams_set_level X level) strategy, 0)).

(** The path: the source's [dparams_path] with the -1 mapping, invalid parameters (no premise: the result is
    [(d, Z_STREAM_ERROR)], [DP_Model.deflateParams_core_bad]), strategy 0..4, status 57, and deflate's path
    [defl_pathg4] at flush 5. *)
Definition dparams_path4 (inp : list Z) (level strategy : Z) (R : deflate_state * Z) (d : deflate_state) : Prop :=
  (ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666)
  /\ 0 <= ds_level d <= 9 /\ 0 <= ds_strategy d < 2^31 /\ - 2 <= ds_last_flush d <= 5
  /\ - 2^31 <= level < 2^31 /\ - 2^31 <= strategy < 2^31
  /\ (dp_valid level strategy ->
      (dparams_flushes d (dp_level level) strategy = true ->
       let X1 := fst (deflate_core d 5) in
       defl_pathg4 inp 5 (deflate_core d 5) d
       /\ 0 <= cs_avail_in (ds_strm X1) < 2^31 /\ 0 <= ds_strstart X1 < 2^32 /\ 0 <= ds_lookahead X1 < 2^32
       /\ - 2^62 <= ds_block_start X1 < 2^62
       /\ (length (cs_out_rev (ds_strm X1)) <= length (cs_out_rev (ds_strm (fst R))))%nat
       /\ - 5 <= snd (deflate_core d 5) <= 1
       /\ (snd (deflate_core d 5) = -2 -> R = (X1, -2))
       /\ (snd (deflate_core d 5) <> -2 ->
           (cs_avail_in (ds_strm X1) <> 0 \/ (ds_strstart X1 - ds_block_start X1) + ds_lookahead X1 <> 0) -> R = (X1, -5))
       /\ (snd (deflate_core d 5) <> -2 -> cs_avail_in (ds_strm X1) = 0 -> (ds_strstart X1 - ds_block_start X1) + ds_lookahead X1 = 0 ->
           dparams_lv (dp_level level) strategy R X1))
      /\ (dparams_flushes d (dp_level level) strategy = false -> dparams_lv (dp_level level) strategy R d)).

(** deflateParams(strm, level, strategy) on gzio's image: level and strategy are C ints (sign-extended in a1, a2) *)
Definition deflateParams_in_stmtg4 : Prop :=
  forall (L : dlay) (d : deflate_state) (level strategy : Z) (inp : list Z) (rest0 : list byte) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREP m L d -> din m L inp -> dout m L rest0 (ds_strm d) -> mem_inv psegs m -> relro_clean m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_DPARAMS_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo ->
  dparams_path4 inp level strategy (deflateParams_core d level strategy) d ->
  (length (cs_out_rev (ds_strm (fst (deflateParams_core d level strategy)))) <= length rest0)%nat ->
  a0 = wz (dl_S L) -> a1 = wz level -> a2 = wz strategy ->
  evt psegs (deflate_in_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L
               (fst (deflateParams_core d level strategy)) (snd (deflateParams_core d level strategy)) inp rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZL_DEFLATEPARAMS) fc None m (seg_rom psegs)).
