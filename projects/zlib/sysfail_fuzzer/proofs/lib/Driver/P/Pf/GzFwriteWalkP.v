(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require SeqExec.




Definition FW_24 : Z := (addr! (AddrPS.f_gzfwrite + 0x24)).

Section FwGuard.

  Lemma fw_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 (wz 0) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (wz 0) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz AddrPS.f_gzfwrite) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K.
    zstep. first [br_t G; try clear G | if_true]. zstep. zstep.
    exact K.
  Qed.

  Lemma fw_mode : forall (Q : machine_state -> Prop) (p mode : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= mode < 2^31 -> mode <> 31153 ->
    rw_cells psegsS m (p + 24) [C4 (wz mode)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 (wz p) (wz mode) (wz 31153) x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (wz p) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz AddrPS.f_gzfwrite) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB MR MW CM K.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    rewrite (sx32_small mode MR).
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

  Lemma fw_errE : forall (Q : machine_state -> Prop) (p err : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> err <> 0 ->
    rw_cells psegsS m (p + 24) [C4 (wz 31153)] ->
    rw_cells psegsS m (p + 120) [C4 (wz err)] -> rw_cells psegsS m (p + 76) [C4 (wz 0)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 (wz p) (wz 0) (wz 31153) x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (wz p) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz AddrPS.f_gzfwrite) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB ER EN CM CE CA K.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    rewrite (sx32_small 31153 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small err ER).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

  Lemma fw_pass0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 ->
    rw_cells psegsS m (p + 24) [C4 (wz 31153)] -> rw_cells psegsS m (p + 120) [C4 (wz 0)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (wz p) (wz 0) (wz 31153) x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_24) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (wz p) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz AddrPS.f_gzfwrite) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB CM CE K. unfold FW_24 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    rewrite (sx32_small 31153 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma fw_pass1 : forall (Q : machine_state -> Prop) (p err again : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> err <> 0 -> -2^31 <= again < 2^31 -> again <> 0 ->
    rw_cells psegsS m (p + 24) [C4 (wz 31153)] ->
    rw_cells psegsS m (p + 120) [C4 (wz err)] -> rw_cells psegsS m (p + 76) [C4 (wz again)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (wz p) (wz again) (wz 31153) x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_24) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (wz p) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz AddrPS.f_gzfwrite) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB ER EN AR AN CM CE CA K. unfold FW_24 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    rewrite (sx32_small 31153 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small err ER).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small again AR).
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.
End FwGuard.





Definition FW_58 : Z := (addr! (AddrPS.f_gzfwrite + 0x58)).

Definition FW_5c : Z := (addr! (AddrPS.f_gzfwrite + 0x5c)).

Definition FW_84 : Z := (addr! (AddrPS.f_gzfwrite + 0x84)).

Definition FW_88 : Z := (addr! (AddrPS.f_gzfwrite + 0x88)).

Definition FW_94 : Z := (addr! (AddrPS.f_gzfwrite + 0x94)).

Definition FW_a8 : Z := (addr! (AddrPS.f_gzfwrite + 0xa8)).

Definition FW_ac : Z := (addr! (AddrPS.f_gzfwrite + 0xac)).

Definition FW_b8 : Z := (addr! (AddrPS.f_gzfwrite + 0xb8)).

Lemma shr64_small : forall x, 0 <= x < 2^64 -> Z.shiftr x 64 = 0.
Proof. intros x H. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. lia. Qed.

Lemma shr64_pos : forall x, 2^64 <= x -> (0 <? Z.shiftr x 64) = true.
Proof.
  intros x H. apply Z.ltb_lt. rewrite Z.shiftr_div_pow2 by lia.
  apply Z.div_str_pos. lia.
Qed.

Lemma divu_wz : forall a b, 0 <= a < 2^64 -> 0 < b < 2^64 -> mul_div M_DIVU (wz a) (wz b) = wz (a / b).
Proof.
  intros a b Ha Hb. rewrite SeqExec.m_divu by (rewrite unsigned_lit by lia; lia).
  unfold SeqExec.v_divu. rewrite !unsigned_lit by lia. reflexivity.
Qed.

Section FwBody.

  Lemma fw_pro : forall (Q : machine_state -> Prop) (p buf size nitems SP lo : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo SP -> lo <= SP - 48 ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -48, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (SP + -48) ->
       rw_cells psegsS m' (SP + -48) [CB 8 j; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt psegsS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 (wz p) (wz buf) (wz p) (wz 0) (wz 0) (wz p) x14 x15 x16 x17
                             (wz size) (wz nitems) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz FW_58) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz buf) (wz size) (wz nitems) (wz p) x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_24) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST LO K. unfold FW_24, FW_58 in *.
    pose proof (munch_refl [(SP + -48, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 48%nat ST.
    do 6 zstep. do 7 zstep.
    eapply K; eassumption.
  Qed.

  Lemma fw_chk0 : forall (Q : machine_state -> Prop) (p buf nitems : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz buf) (wz nitems) (wz 0) x12 x13 x14 x15 x16 x17 (wz 0) (wz nitems)
                          x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_94) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz buf) x10 x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz nitems) x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_5c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold FW_5c, FW_94 in *.
    zstep. zstep. zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma fw_chkN : forall (Q : machine_state -> Prop) (p buf size nitems : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < size < 2^64 -> 0 <= nitems < 2^64 -> size * nitems < 2^64 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz buf) (wz nitems) (wz size) (wz 0) x13 x14 x15 x16 x17 (wz size)
                          (wz nitems) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_94) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz buf) x10 x11 x12 x13 x14 x15 x16 x17 (wz size) (wz nitems) x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_5c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros SR NR OV K. unfold FW_5c, FW_94 in *.
    assert (P0 : 0 <= size * nitems) by (apply Z.mul_nonneg_nonneg; lia).
    zstep. zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    rewrite (shr64_small (size * nitems) ltac:(lia)).
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma fw_chkO : forall (Q : machine_state -> Prop) (p buf size nitems : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < size < 2^64 -> 0 <= nitems < 2^64 -> 2^64 <= size * nitems ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz buf) (wz p) (wz (-2)) (wz AddrPS.a_gzfwrite_1) x13 x14 x15 x16 x17
                          (wz size) (wz nitems) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_84) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz buf) x10 x11 x12 x13 x14 x15 x16 x17 (wz size) (wz nitems) x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_5c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros SR NR OV K. unfold FW_5c, FW_84 in *.
    assert (X : size * nitems < 2^128) by nia.
    zstep. zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    lazymatch goal with |- context [Z.b2z (0 <? ?e)] =>
      replace (0 <? e) with true
        by (symmetry; apply Z.ltb_lt;
            first [ rewrite Z.shiftr_div_pow2 by lia; apply Z.div_str_pos; lia
                  | rewrite Z.shiftr_div_pow2 by lia;
                    rewrite Z.mod_small by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]);
                    apply Z.div_str_pos; lia
                  | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia;
                    rewrite Z.shiftr_div_pow2 by lia; rewrite Z.mod_small;
                    [ apply Z.div_str_pos; lia
                    | split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ] ] ]) end.
    first [br_f G; try clear G | if_false].
    zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  Lemma fw_after : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz FW_b8) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz FW_88) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold FW_88, FW_b8 in *.
    zstep. zstep.
    exact K.
  Qed.

  Lemma fw_len0 : forall (Q : machine_state -> Prop) (p buf size nitems : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= size < 2^64 -> 0 <= nitems < 2^64 -> size * nitems = 0 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz buf) (wz 0) (wz size) (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_b8) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz buf) (wz nitems) (wz size) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_94) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros SR NR LZ K. unfold FW_94, FW_b8 in *.
    zstep. try rewrite LZ. zstep.
    first [br_t G; try clear G | if_true].
    zstep.
    exact K.
  Qed.

  Lemma fw_len : forall (Q : machine_state -> Prop) (p buf size nitems : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= size < 2^64 -> 0 <= nitems < 2^64 -> 0 < size * nitems < 2^64 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz size) (wz buf) (wz p) (wz buf) (wz (size * nitems)) x13 x14 x15 x16 x17 x18
                          x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_a8) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz buf) (wz nitems) (wz size) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_94) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros SR NR LN K. unfold FW_94, FW_a8 in *.
    zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    exact K.
  Qed.

  Lemma fw_ret : forall (Q : machine_state -> Prop) (n size : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^64 -> 0 < size < 2^64 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz size) x9 (wz (n / size)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_b8) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz size) x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz FW_ac) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros NR SR K. unfold FW_ac, FW_b8 in *.
    zstep. rewrite (divu_wz n size NR SR). zstep.
    exact K.
  Qed.

  Lemma fw_epi : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte) (r1 r8 r9 r18 r19 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo (SP + -48) -> lo <= SP + -48 ->
    rw_cells psegsS m (SP + -48) [CB 8 j; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    (stk psegsS m lo SP ->
     evt psegsS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x10 x11 x12 x13 x14 x15 x16 x17 r18 r19 x20 x21 x22 x23 x24 x25 x26
                           x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz FW_b8) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold FW_b8 in *.
    do 7 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.
End FwBody.
