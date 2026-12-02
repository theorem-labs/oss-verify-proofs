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




Definition PUTC_18 : Z := (addr! (AddrPS.f_gzputc + 0x18)).

Section PutcGuard.

  Lemma putc_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 (wz (-1)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz AddrPS.f_gzputc) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K.
    zstep. zstep. first [br_t G; try clear G | if_true]. zstep. zstep.
    exact K.
  Qed.

  Lemma putc_mode : forall (Q : machine_state -> Prop) (p mode : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= mode < 2^31 -> mode <> 31153 ->
    rw_cells psegsS m (p + 24) [C4 (wz mode)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 (wz (-1)) (wz mode) (wz 31153) x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz AddrPS.f_gzputc) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB MR MW CM K.
    zstep. zstep. first [br_f G; try clear G | if_false]. zstep. zstep. zstep.
    rewrite (sx32_small mode MR).
    zstep.
    first [br_t G; try clear G | if_true]. zstep. zstep.
    exact K.
  Qed.

  Lemma putc_pass : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 ->
    rw_cells psegsS m (p + 24) [C4 (wz 31153)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 (wz (-1)) (wz 31153) (wz 31153) x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_18) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz AddrPS.f_gzputc) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB CM K. unfold PUTC_18 in *.
    zstep. zstep. first [br_f G; try clear G | if_false]. zstep. zstep. zstep.
    rewrite (sx32_small 31153 ltac:(lia)).
    zstep.
    first [br_f G; try clear G | if_false].
    exact K.
  Qed.
End PutcGuard.





Definition PUTC_48 : Z := (addr! (AddrPS.f_gzputc + 0x48)).

Definition PUTC_108 : Z := (addr! (AddrPS.f_gzputc + 0x108)).

Section PutcPro.

  Lemma putc_proA0 : forall (Q : machine_state -> Prop) (p c SP lo : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 ->
    mem_inv psegsS m -> stk psegsS m lo SP -> lo <= SP - 32 ->
    (p + 248 <= SP - 32 \/ SP <= p) ->
    rw_cells psegsS m (p + 120) [C4 (wz 0)] ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -32, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (SP + -32) ->
       rw_cells psegsS m' (SP + -32) [CB 8 j; C8 x9; C8 x8; C8 x1] ->
       evt psegsS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 (wz p) (wz c) (wz p) (wz 0) (wz 0) (wz 31153) (wz 31153) x15 x16
                             x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz PUTC_48) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) (wz c) (wz (-1)) (wz 31153) (wz 31153) x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_18) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB MI ST LO SEP CE K. unfold PUTC_18, PUTC_48 in *.
    pose proof (munch_refl [(SP + -32, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 32%nat ST.
    do 6 zstep.
    rewrite (sx32_small 0 ltac:(lia)).
    zstep.
    first [br_t G; try clear G | if_true].
    zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  Lemma putc_proA1 : forall (Q : machine_state -> Prop) (p c SP lo err again : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> err <> 0 -> -2^31 <= again < 2^31 -> again <> 0 ->
    mem_inv psegsS m -> stk psegsS m lo SP -> lo <= SP - 32 ->
    (p + 248 <= SP - 32 \/ SP <= p) ->
    rw_cells psegsS m (p + 120) [C4 (wz err)] -> rw_cells psegsS m (p + 76) [C4 (wz again)] ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -32, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (SP + -32) ->
       rw_cells psegsS m' (SP + -32) [CB 8 j; C8 x9; C8 x8; C8 x1] ->
       evt psegsS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 (wz p) (wz c) (wz p) (wz 0) (wz 0) (wz 31153) (wz 31153) x15 x16
                             x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz PUTC_48) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) (wz c) (wz (-1)) (wz 31153) (wz 31153) x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_18) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB ER EN AR AN MI ST LO SEP CE CA K. unfold PUTC_18, PUTC_48 in *.
    pose proof (munch_refl [(SP + -32, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 32%nat ST.
    do 6 zstep.
    rewrite (sx32_small err ER).
    zstep.
    first [br_f G; try clear G | if_false].
    zstep.
    rewrite (sx32_small again AR).
    zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  Lemma putc_proE : forall (Q : machine_state -> Prop) (p c SP lo err : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> err <> 0 ->
    mem_inv psegsS m -> stk psegsS m lo SP -> lo <= SP - 32 ->
    (p + 248 <= SP - 32 \/ SP <= p) ->
    rw_cells psegsS m (p + 120) [C4 (wz err)] -> rw_cells psegsS m (p + 76) [C4 (wz 0)] ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -32, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (SP + -32) ->
       rw_cells psegsS m' (SP + -32) [CB 8 j; C8 x9; C8 x8; C8 x1] ->
       evt psegsS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 (wz c) (wz p) (wz 0) (wz (-1)) (wz 31153) (wz 31153) x15 x16
                             x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz PUTC_108) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) (wz c) (wz (-1)) (wz 31153) (wz 31153) x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_18) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB ER EN MI ST LO SEP CE CA K. unfold PUTC_18, PUTC_108 in *.
    pose proof (munch_refl [(SP + -32, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 32%nat ST.
    do 6 zstep.
    rewrite (sx32_small err ER).
    zstep.
    first [br_f G; try clear G | if_false].
    zstep.
    rewrite (sx32_small 0 ltac:(lia)).
    zstep.
    first [br_t G; try clear G | if_true].
    eapply K; eassumption.
  Qed.
End PutcPro.





Definition PUTC_4c : Z := (addr! (AddrPS.f_gzputc + 0x4c)).

Definition PUTC_5c : Z := (addr! (AddrPS.f_gzputc + 0x5c)).

Definition PUTC_60 : Z := (addr! (AddrPS.f_gzputc + 0x60)).

Definition PUTC_70 : Z := (addr! (AddrPS.f_gzputc + 0x70)).

Definition PUTC_e0 : Z := (addr! (AddrPS.f_gzputc + 0xe0)).

Lemma zx32_smallL : forall a, 0 <= a < 2^32 -> zx32 (wz a) = wz a.
Proof. intros a Ha. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma swrap32_have : forall a b, 0 <= (a - b) mod 2^32 < 2^31 ->
  bv_swrap 32 (a mod 18446744073709551616 - b) = (a - b) mod 2^32.
Proof.
  intros a b H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn.
  Z.div_mod_to_equations. lia.
Qed.

Section PutcMid.

  Lemma putc_mid0 : forall (Q : machine_state -> Prop) (p c : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 ->
    rw_cells psegsS m (p + 112) [C8 (wz 0)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) (wz p) (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_70) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_4c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB CK K. unfold PUTC_4c, PUTC_70 in *.
    zstep. zstep. zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma putc_mid1 : forall (Q : machine_state -> Prop) (p c skip : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^63 <= skip < 2^63 -> skip <> 0 ->
    rw_cells psegsS m (p + 112) [C8 (wz skip)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) (wz p) (wz skip) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_5c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_4c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB SR SN CK K. unfold PUTC_4c, PUTC_5c in *.
    zstep. zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep.
    exact K.
  Qed.

  Lemma putc_zok : forall (Q : machine_state -> Prop) (p c r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) (wz p) (wz r) (wz (-1)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_70) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz PUTC_60) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros RR RN K. unfold PUTC_60, PUTC_70 in *.
    zstep. zstep. zstep. zstep.
    first [br_f G; try clear G | if_false].
    exact K.
  Qed.

  Lemma putc_zerr : forall (Q : machine_state -> Prop) (p c : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) (wz p) (wz (-1)) (wz (-1)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_108) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_60) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold PUTC_60, PUTC_108 in *.
    zstep. zstep. zstep. zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma putc_size0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 ->
    rw_cells psegsS m (p + 40) [C4 (wz 0)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x9 (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz PUTC_e0) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz PUTC_70) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB CS K. unfold PUTC_70, PUTC_e0 in *.
    zstep. zstep. zstep.
    rewrite (sx32_small 0 ltac:(lia)).
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma putc_full : forall (Q : machine_state -> Prop) (p size avail nexti inb : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < size < 2^31 -> 0 < avail < 2^32 -> 0 <= nexti < 2^64 -> 0 <= inb < 2^64 ->
    size <= (nexti + avail - inb) mod 2^32 < 2^31 ->
    mem_inv psegsS m ->
    rw_cells psegsS m (p + 40) [C4 (wz size)] -> rw_cells psegsS m (p + 144) [C4 (wz avail)] ->
    rw_cells psegsS m (p + 136) [C8 (wz nexti)] -> rw_cells psegsS m (p + 48) [C8 (wz inb)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x9 (wz size) (wz inb) (wz (nexti + avail))
                          (wz ((nexti + avail - inb) mod 2^32)) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_e0) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz PUTC_70) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB SZ AV NX IB HV MI CS CA CN CI K. unfold PUTC_70, PUTC_e0 in *.
    zstep. zstep. zstep.
    rewrite (sx32_small size ltac:(lia)).
    first [br_f G; try clear G | if_false].
    zstep. zstep.
    rewrite (zx32_smallL avail ltac:(lia)).
    first [br_f G; try clear G | if_false].
    do 4 zstep. zstep.
    rewrite (swrap32_have (nexti + avail) inb ltac:(lia)).
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.
End PutcMid.





Definition PUTC_98 : Z := (addr! (AddrPS.f_gzputc + 0x98)).

Lemma mod64_32 : forall a b,
  ((a mod 18446744073709551616 - b) mod 18446744073709551616) mod 4294967296 = (a - b) mod 2^32.
Proof. intros a b. Z.div_mod_to_equations. lia. Qed.

Lemma le1_single : forall v, exists b, le1 v = [b].
Proof.
  intros v. pose proof (length_le1 v) as L.
  destruct (le1 v) as [|b [|b' l]]; cbn in L; try discriminate; eauto.
Qed.

Section PutcFast.

  Lemma putc_fastA : forall (Q : machine_state -> Prop) (p size avail nexti inb : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < size < 2^31 -> 0 < avail < 2^32 -> 0 <= nexti < 2^64 -> 0 <= inb < 2^64 ->
    0 <= (nexti + avail - inb) mod 2^32 < size ->
    mem_inv psegsS m ->
    rw_cells psegsS m (p + 40) [C4 (wz size)] -> rw_cells psegsS m (p + 144) [C4 (wz avail)] ->
    rw_cells psegsS m (p + 136) [C8 (wz nexti)] -> rw_cells psegsS m (p + 48) [C8 (wz inb)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x9 (wz size) (wz inb) (wz (nexti + avail))
                          (wz ((nexti + avail - inb) mod 2^32)) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_98) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz PUTC_70) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB SZ AV NX IB HV MI CS CA CN CI K. unfold PUTC_70, PUTC_98 in *.
    zstep. zstep. zstep.
    rewrite (sx32_small size ltac:(lia)).
    first [br_f G; try clear G | if_false].
    zstep. zstep.
    rewrite (zx32_smallL avail ltac:(lia)).
    first [br_f G; try clear G | if_false].
    do 4 zstep. zstep.
    rewrite (swrap32_have (nexti + avail) inb ltac:(lia)).
    first [br_f G; try clear G | if_false].
    exact K.
  Qed.

  Lemma putc_fastB : forall (Q : machine_state -> Prop) (p size avail t inb pos c have q : Z) (w0 : byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < size < 2^31 -> 0 <= avail < 2^31 - 1 -> 0 <= t < 2^64 -> 0 <= inb < 2^64 ->
    0 <= pos < 2^64 -> 0 <= c < 2^64 ->
    have = (t - inb) mod 2^32 -> have < size -> q = inb + have -> q + 1 <= 2^64 ->
    (q + 1 <= p \/ p + 248 <= q) ->
    mem_inv psegsS m ->
    rw_cells psegsS m q [C1 w0] -> rw_cells psegsS m (p + 144) [C4 (wz avail)] ->
    rw_cells psegsS m (p + 16) [C8 (wz pos)] ->
    (forall (m' : word -> option byte) (cb : byte),
       le1 (wz c) = [cb] ->
       munch [(q, q + 1); (p + 144, p + 148); (p + 16, p + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' q [C1 cb] -> rw_cells psegsS m' (p + 144) [C4 (wz (avail + 1))] ->
       rw_cells psegsS m' (p + 16) [C8 (wz (pos + 1))] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz c) (wz p) (wz c) (wz (Z.land c 255)) (wz (pos + 1)) (wz have)
                             (wz have) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz PUTC_108) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz c) (wz p) (wz c) (wz size) (wz inb) (wz t) (wz have) x16
                          x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_98) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB SZ AV NX IB PS CR HAVE HV QA IH SEP MI CB CA CP K. unfold PUTC_98, PUTC_108 in *.
    pose proof (munch_refl [(q, q + 1); (p + 144, p + 148); (p + 16, p + 24)] m) as MU.
    pose proof (wmono_refl psegsS m) as WM.
    assert (H0 : 0 <= have) by (rewrite HAVE; apply Z.mod_pos_bound; lia).
    do 4 zstep.
    lazymatch goal with |- context [Z_to_bv 64 (inb + ?e)] =>
      replace e with have by (rewrite HAVE; Z.div_mod_to_equations; lia) end.
    rewrite <- QA.
    destruct (le1_single (wz c)) as (cb & ECB).
    zstep. rewrite ECB. mem_after_store.
    do 8 zstep.
    rewrite (sx32_small avail ltac:(lia)) in *. rewrite unsigned_lit in * by lia.
    eapply K; eassumption.
  Qed.
  Lemma putc_fastA0 : forall (Q : machine_state -> Prop) (p size inb : Z) (w136 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < size < 2^31 -> 0 <= inb < 2^64 ->
    mem_inv psegsS m ->
    rw_cells psegsS m (p + 40) [C4 (wz size)] -> rw_cells psegsS m (p + 144) [C4 (wz 0)] ->
    rw_cells psegsS m (p + 136) [C8 w136] -> rw_cells psegsS m (p + 48) [C8 (wz inb)] ->
    (forall (m' : word -> option byte),
       munch [(p + 136, p + 144)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 136) [C8 (wz inb)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x9 (wz size) (wz inb) (wz inb) (wz 0) x16 x17 x18 x19 x20 x21 x22 x23 x24
                             x25 x26 x27 x28 x29 x30 x31)
              F (wz PUTC_98) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz PUTC_70) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB SZ IB MI CS CA CN CI K. unfold PUTC_70, PUTC_98 in *.
    pose proof (munch_refl [(p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep. zstep.
    rewrite (sx32_small size ltac:(lia)).
    first [br_f G; try clear G | if_false].
    zstep. zstep.
    rewrite (zx32_smallL 0 ltac:(lia)).
    first [br_t G; try clear G | if_true].
    do 4 zstep. zstep.
    replace (bv_swrap 32 (inb - inb)) with 0 by (rewrite Z.sub_diag; vm_compute; reflexivity).
    first [br_t G; try clear G | if_true].
    eapply K; eassumption.
  Qed.
End PutcFast.





Definition PUTC_f0 : Z := (addr! (AddrPS.f_gzputc + 0xf0)).

Definition PUTC_f4 : Z := (addr! (AddrPS.f_gzputc + 0xf4)).

Lemma land255_mod64 : forall c, Z.land (c mod 18446744073709551616) 255 = Z.land c 255.
Proof.
  intros c. change 255 with (Z.ones 8). rewrite !Z.land_ones by lia.
  Z.div_mod_to_equations. lia.
Qed.

Lemma lor_ones64 : forall x, 0 <= x < 2^64 -> Z.lor 18446744073709551615 x = 18446744073709551615.
Proof.
  intros x Hx. change 18446744073709551615 with (Z.ones 64).
  apply Z.bits_inj'. intros i Hi. rewrite Z.lor_spec.
  destruct (Z.ltb_spec i 64) as [L|L].
  - rewrite Z.ones_spec_low by lia. reflexivity.
  - rewrite Z.ones_spec_high by lia. rewrite <- (Z.mod_small x (2^64)) by lia.
    rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Section PutcTail.

  Lemma putc_slow : forall (Q : machine_state -> Prop) (p c SP lo : Z) (j : list byte) (r1 r8 r9 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo (SP + -32) -> lo <= SP + -32 ->
    rw_cells psegsS m (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
    (forall (m' : word -> option byte) (cb : byte),
       le1 (wz c) = [cb] ->
       munch [(SP + -32, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (SP + -32) ->
       rw_cells psegsS m' (SP + -32) [CB 7 (firstn 7 j); C1 cb; C8 r9; C8 r8; C8 r1] ->
       evt psegsS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 (wz c) x9 (wz p) (wz (SP + -25)) (wz 1) x13 x14 x15 x16 x17 x18
                             x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz PUTC_f0) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 (wz p) (wz c) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_e0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold PUTC_e0, PUTC_f0 in *.
    pose proof (munch_refl [(SP + -32, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    destruct (le1_single (wz c)) as (cb & ECB).
    zstep. rewrite ECB. mem_after_store.
    zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  Lemma putc_sret_gen : forall (Q : machine_state -> Prop) (c n : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= c < 2^31 -> 0 <= n < 2^64 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz c) x9 (wz (Z.b2z ((n + -1) mod 18446744073709551616 <? 1) + -1))
                          (wz (Z.land (c mod 18446744073709551616) 255))
                          (wz (Z.lor ((Z.b2z ((n + -1) mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616)
                                     (Z.land (c mod 18446744073709551616) 255)))
                          x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_108) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz c) x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_f4) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros CR NR K. unfold PUTC_f4, PUTC_108 in *.
    do 5 zstep.
    exact K.
  Qed.

  Lemma putc_sret1 : forall (Q : machine_state -> Prop) (c : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= c < 2^31 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz c) x9 (wz 0) (wz (Z.land c 255)) (wz (Z.land c 255)) x13 x14 x15 x16 x17 x18
                          x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_108) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz c) x9 (wz 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_f4) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros CR K.
    apply putc_sret_gen; [exact CR | lia | ].
    lazymatch goal with |- context [Z.b2z ?b + -1] => replace (Z.b2z b + -1) with 0 by reflexivity end.
    rewrite (Z.mod_0_l 18446744073709551616) by lia. rewrite Z.lor_0_l. rewrite land255_mod64.
    exact K.
  Qed.

  Lemma putc_sretF : forall (Q : machine_state -> Prop) (c n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= c < 2^31 -> 0 <= n < 2^64 -> n <> 1 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz c) x9 (wz (-1)) (wz (Z.land c 255)) (wz (-1)) x13 x14 x15 x16 x17 x18
                          x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_108) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz c) x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_f4) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros CR NR N1 K.
    apply putc_sret_gen; [exact CR | exact NR | ].
    assert (B : (n + -1) mod 18446744073709551616 <? 1 = false)
      by (apply Z.ltb_ge; Z.div_mod_to_equations; lia).
    lazymatch goal with |- context [Z.b2z ?b + -1] => replace (Z.b2z b + -1) with (-1) by (rewrite B; reflexivity) end.
    rewrite land255_mod64.
    change ((-1) mod 18446744073709551616) with 18446744073709551615.
    assert (LB : 0 <= Z.land c 255 < 2^64).
    { change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound c (2^8) ltac:(lia)). lia. }
    rewrite (lor_ones64 (Z.land c 255) LB).
    replace (wz 18446744073709551615) with (wz (-1)) by (apply bv_eq; vm_compute; reflexivity).
    exact K.
  Qed.

  Lemma putc_epi : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte) (r1 r8 r9 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo (SP + -32) -> lo <= SP + -32 ->
    rw_cells psegsS m (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
    (stk psegsS m lo SP ->
     evt psegsS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x12 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                           x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_108) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold PUTC_108 in *.
    do 6 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.

  Lemma putc_epiS : forall (Q : machine_state -> Prop) (SP lo : Z) (j7 : list byte) (cb : byte) (r1 r8 r9 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo (SP + -32) -> lo <= SP + -32 ->
    rw_cells psegsS m (SP + -32) [CB 7 j7; C1 cb; C8 r9; C8 r8; C8 r1] ->
    (stk psegsS m lo SP ->
     evt psegsS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x12 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                           x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_108) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold PUTC_108 in *.
    do 6 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.
End PutcTail.
