(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: the lemmas tfb_post_gen_eq and tfb_finish, which no proof uses, are taken out;
   comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_tr_cb3 Z_tr_cb4 Z_tr_fbtail.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel FlushBlockModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.

Notation tfW L lo sp := [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] (only parsing).

Notation tfWz L lo sp := [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] (only parsing).

Definition tfb_post_gen (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (Rfin : deflate_state) (lo : Z) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch (tfW L lo sp) m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ DREP m' L Rfin.

Definition tfR (L : dlay) (sp : word) (last len bufp : Z) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz (dl_As L)) (wz last) a0 a1 a2 a3 a4 a5 a6 a7
      (wz len) (wz bufp) (wz (dl_As L + 2047)) (wz (dl_As L + 5912)) (wz (dl_As L + 2506)) s7 s8 s9 s10 s11 t3 t4 t5 t6.

Definition tf_frame (ra0 s0o s1o s2o s3o s4o s5o s6o : word) : list cell := [C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra0].

Lemma bi_windup_flat : forall Z0, bi_windup Z0 = upd4 Z0 (wuF_PB (ds_pending_buf Z0) (ds_pending Z0) (ds_bi_buf Z0) (ds_bi_valid Z0)) (wuF_PD (ds_pending Z0) (ds_bi_valid Z0)) 0 0.
Proof. intros Z0. rewrite <- (upd4_self Z0) at 1. apply bi_windup_wuF. Qed.

Lemma wuF_PB_len : forall PB PD BB BV, arr_len (wuF_PB PB PD BB BV) = arr_len PB.
Proof. intros. unfold wuF_PB. destruct (8 <? BV); [|destruct (0 <? BV)]; rewrite ?arr_len_set; reflexivity. Qed.
