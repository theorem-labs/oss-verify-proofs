(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 4 lemmas that no proof uses are taken out; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit Z_tr_kit Z_tr_emit
     Zg_defl_iface Zg_sto_model Zg_sto_kit Zg_sto_head.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel TrSmallModel
     RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_COPY : Z := 0x18078.

Lemma patb0 : forall len, bv_unsigned (wz len) mod 2^8 = wrap8 len mod 2^8.
Proof. intros len. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma patb1 : forall len, 0 <= len -> bv_unsigned (wz (Z.shiftr len 8)) mod 2^8 = wrap8 (Z.shiftr len 8) mod 2^8.
Proof. intros len H. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma patb2 : forall len, 0 <= len -> bv_unsigned (wz (Z.lxor len 18446744073709551615)) mod 2^8 = wrap8 (Z.lnot len) mod 2^8.
Proof. intros len H. rewrite lo8_unsigned_wz. change 18446744073709551615 with (Z.ones 64). bits8. Qed.

Ltac pb_store' ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.

Ltac emit_close ZS GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY OUT ES Ek FR STK MU WM KL :=
  rewrite ES; split; [split|];
  [ eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; unfold cs_emit; dsred;
    rewrite ?rev_append_rev, ?length_app, ?length_rev, ?arr_slice_length', <- ?Ek; close_cells ZS
  | constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY]
  | split; [unfold dout; dsred; exact OUT|];
    split; [constructor; dsred; rewrite cs_emit_out_len, arr_slice_length', <- Ek; exact KL|];
    split; [eexists; exact FR|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| assumption] ].

Section EMIT.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctx L inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis HTSB : tr_stored_block_stmt.
Hypothesis HTFB : tr_flush_bits_stmt.

Definition KCOPY (Q : machine_state -> Prop) (X X4 : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y23 y28 y29 y30 y31 : word) (m' : mem),
    STOINV L flush ai0 1 rest0 lo r me X4 m' ->
    evt psegs Q (MS (stoR7 L r y1 y5 y6 y7 (wz (sb_len X)) y10 y11 y12 y13 y14 y15 y16 y17 (wz (sb_lastv X flush)) y19 y20
                        (wz (ds_strstart X - ds_block_start X)) (wz (ds_strstart X)) y23 (wz (ds_block_start X)) y28 y29 y30 y31)
                    F (wz Z_STO_COPY) fc None m' (seg_rom psegs)).

Variables (Q : machine_state -> Prop) (X : deflate_state).
Hypothesis RBV : 0 <= ds_bi_valid X <= 16.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X) < 2^31.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 65536.
Hypothesis LBS : ds_lit_bufsize X = 16384.
Hypothesis HH : sb_hdr X <= cs_avail_out (ds_strm X).
Hypothesis EOK : so_emit_ok X flush.
Hypothesis RM4 : Box (length (cs_out_rev (ds_strm (st_emit1 X flush))) <= length rest0)%nat.
Hypothesis KC : KCOPY Q X (st_emit1 X flush).

End EMIT.
