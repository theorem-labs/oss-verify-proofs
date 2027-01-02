(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 7 lemmas that no proof uses are taken out; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit Z_tr_kit Zg_defl_iface Zg_sto_model Zg_sto_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel RefDeflStored2 RefDeflStored5 RefDeflStored6 RefDeflStored7.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_EMIT : Z := 0x17f9c.

Section PURE.
Variable X : deflate_state.
Let v := ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X).
Let have := cs_avail_out (ds_strm X) - sb_hdr X.

Lemma sb_left_eq' : 0 <= ds_block_start X <= ds_strstart X -> ds_strstart X <= 65536 -> sb_left X = ds_strstart X - ds_block_start X.
Proof using have v. intros H1 H2. unfold sb_left. rewrite wrap32_mod. apply Z.mod_small. lia. Qed.

Lemma sb_len1_mach : 0 <= ds_block_start X <= ds_strstart X -> ds_strstart X <= 65536 -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  sb_len1 X = (if v <? 65535 then v else 65535).
Proof using have.
  intros H1 H2 H3. unfold sb_len1. rewrite sb_left_eq' by assumption. subst v.
  destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) 65535); [|reflexivity].
  rewrite wrap32_mod. apply Z.mod_small. lia.
Qed.

Lemma sb_len_mach : sb_len X = (if have <? sb_len1 X then have else sb_len1 X).
Proof using. reflexivity. Qed.
End PURE.

Section HEAD.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctx L inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.

Definition KEMIT (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINV L flush ai0 1 rest0 lo r me X m' ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 (wz (sb_len X)) y10 y11 y12 y13 y14 y15 y16 y17 (wz (sb_lastv X flush)) y19 y20
                        (wz (ds_strstart X - ds_block_start X)) (wz (ds_strstart X)) (wz (ds_block_start X)) y28 y29 y30 y31)
                    F (wz Z_STO_EMIT) fc None m' (seg_rom psegs)).

Variables (Q : machine_state -> Prop) (X : deflate_state).
Hypothesis RBV : 0 <= ds_bi_valid X <= 16.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X) < 2^31.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 65536.
Hypothesis KB : sb_broke X flush 32768 = true -> TK10 L flush ai0 1 rest0 lo r F fc me Q Z_STO_BREAK (dl_S L) X.
Hypothesis KB2 : sb_broke X flush 32768 = true -> TK10 L flush ai0 1 rest0 lo r F fc me Q Z_STO_BREAK2 (dl_S L) X.
Hypothesis KE : sb_broke X flush 32768 = false -> KEMIT Q X.

Let v := ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X).
Let have := cs_avail_out (ds_strm X) - sb_hdr X.

End HEAD.
