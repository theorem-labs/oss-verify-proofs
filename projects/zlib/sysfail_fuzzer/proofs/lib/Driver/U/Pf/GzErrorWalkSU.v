(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Import ListNotations.
Open Scope Z_scope.

Definition GZE_44 : Z := (addr! (AddrUS.f_gz_error + 0x44)).
Definition GZE_48 : Z := (addr! (AddrUS.f_gz_error + 0x48)).
Definition GZE_4c : Z := (addr! (AddrUS.f_gz_error + 0x4c)).
Definition GZE_50 : Z := (addr! (AddrUS.f_gz_error + 0x50)).
Definition GZE_64 : Z := (addr! (AddrUS.f_gz_error + 0x64)).
Definition GZE_68 : Z := (addr! (AddrUS.f_gz_error + 0x68)).
Definition GZE_70 : Z := (addr! (AddrUS.f_gz_error + 0x70)).
Definition GZE_74 : Z := (addr! (AddrUS.f_gz_error + 0x74)).
Definition GZE_7c : Z := (addr! (AddrUS.f_gz_error + 0x7c)).
Definition GZE_80 : Z := (addr! (AddrUS.f_gz_error + 0x80)).
Definition GZE_94 : Z := (addr! (AddrUS.f_gz_error + 0x94)).
Definition GZE_98 : Z := (addr! (AddrUS.f_gz_error + 0x98)).
Definition GZE_a0 : Z := (addr! (AddrUS.f_gz_error + 0xa0)).
Definition GZE_a4 : Z := (addr! (AddrUS.f_gz_error + 0xa4)).
Definition GZE_ec : Z := (addr! (AddrUS.f_gz_error + 0xec)).

Definition GZE_FMT : Z := (addr! (AddrUS.f_gz_error - 83248)).
Definition GZE_SEP : Z := (addr! (AddrUS.f_gz_error - 82944)).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

Lemma ge_pro_nomsg : forall (Q : machine_state -> Prop) (p err q SP lo : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 ->
  mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 48 ->
  (p + 248 <= SP - 48 \/ SP <= p) ->
  rw_cells psegsUS m (p + 128) [C8 (wz 0)] ->
  (forall (m' : word -> option byte) (j : list byte),
     munch [(SP + -48, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -48) ->
     rw_cells psegsUS m' (SP + -48) [CB 8 j; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
     evt psegsUS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 (wz q) (wz p) (wz 0) (wz err) (wz q) x13 x14 x15 x16 x17 x18
                           x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (wz GZE_50) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) (wz err) (wz q) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
         F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB PA MI ST LO SEP CM K. unfold GZE_50 in *.
  pose proof (munch_refl [(SP + -48, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 48%nat ST.
  do 7 zstep. br_f GN.
  zstep. zstep. rewrite (land7_mod8 p ltac:(lia) PA). zstep. br_f GA.
  do 3 zstep.
  first [br_t G; try clear G | if_true].
  eapply K; eassumption.
Qed.

Lemma ge_pro_mem : forall (Q : machine_state -> Prop) (p err q mp SP lo : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> 0 < mp < 2^64 ->
  mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 48 ->
  (p + 248 <= SP - 48 \/ SP <= p) ->
  rw_cells psegsUS m (p + 128) [C8 (wz mp)] -> rw_cells psegsUS m (p + 120) [C4 (wz (-4))] ->
  (forall (m' : word -> option byte) (j : list byte),
     munch [(SP + -48, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -48) ->
     rw_cells psegsUS m' (SP + -48) [CB 8 j; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
     evt psegsUS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 (wz q) (wz p) (wz mp) (wz err) (wz (-4)) (wz (-4)) x14 x15 x16
                           x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (wz GZE_4c) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) (wz err) (wz q) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
         F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB PA MP MI ST LO SEP CM CE K. unfold GZE_4c in *.
  pose proof (munch_refl [(SP + -48, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 48%nat ST.
  do 7 zstep. br_f GN.
  zstep. zstep. rewrite (land7_mod8 p ltac:(lia) PA). zstep. br_f GA.
  do 3 zstep.
  first [br_f G; try clear G | if_false].
  zstep. zstep.
  rewrite (sx32_small (-4) ltac:(lia)).
  zstep.
  first [br_t G; try clear G | if_true].
  eapply K; eassumption.
Qed.

Lemma ge_pro_free : forall (Q : machine_state -> Prop) (p err q mp e0 SP lo : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> 0 < mp < 2^64 -> -2^31 <= e0 < 2^31 -> e0 <> -4 ->
  mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 48 ->
  (p + 248 <= SP - 48 \/ SP <= p) ->
  rw_cells psegsUS m (p + 128) [C8 (wz mp)] -> rw_cells psegsUS m (p + 120) [C4 (wz e0)] ->
  (forall (m' : word -> option byte) (j : list byte),
     munch [(SP + -48, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -48) ->
     rw_cells psegsUS m' (SP + -48) [CB 8 j; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
     evt psegsUS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 (wz q) (wz p) (wz mp) (wz err) (wz e0) (wz (-4)) x14 x15 x16
                           x17 (wz err) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (wz GZE_44) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) (wz err) (wz q) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
         F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB PA MP ER EN MI ST LO SEP CM CE K. unfold GZE_44 in *.
  pose proof (munch_refl [(SP + -48, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 48%nat ST.
  do 7 zstep. br_f GN.
  zstep. zstep. rewrite (land7_mod8 p ltac:(lia) PA). zstep. br_f GA.
  do 3 zstep.
  first [br_f G; try clear G | if_false].
  zstep. zstep.
  rewrite (sx32_small e0 ER).
  zstep.
  first [br_f G; try clear G | if_false].
  zstep.
  eapply K; eassumption.
Qed.

Lemma ge_afree : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x18 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz GZE_4c) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz GZE_48) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold GZE_48, GZE_4c in *.
  zstep.
  exact K.
Qed.

Lemma ge_clr : forall (Q : machine_state -> Prop) (p : Z) (w128 : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
  0 < p -> p + 248 <= 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (p + 128) [C8 w128] ->
  (forall (m' : word -> option byte),
     munch [(p + 128, p + 136)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (p + 128) [C8 (wz 0)] ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                           x26 x27 x28 x29 x30 x31)
            F (wz GZE_50) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                        x27 x28 x29 x30 x31)
         F (wz GZE_4c) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB MI CM K. unfold GZE_4c, GZE_50 in *.
  pose proof (munch_refl [(p + 128, p + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep.
  eapply K; eassumption.
Qed.

Lemma ge_set_mem : forall (Q : machine_state -> Prop) (p : Z) (w120 : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < p -> p + 248 <= 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (p + 120) [C4 w120] ->
  (forall (m' : word -> option byte),
     munch [(p + 120, p + 124)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (p + 120) [C4 (wz (-4))] ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz (-4)) (wz (-4)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                           x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (wz GZE_ec) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 (wz (-4)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
         F (wz GZE_50) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB MI CE K. unfold GZE_50, GZE_ec in *.
  pose proof (munch_refl [(p + 120, p + 124)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep.
  first [br_t G; try clear G | if_true].
  eapply K; eassumption.
Qed.

Lemma ge_set_null : forall (Q : machine_state -> Prop) (p err : Z) (w120 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> err <> -4 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (p + 120) [C4 w120] ->
  (forall (m' : word -> option byte),
     munch [(p + 120, p + 124)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (p + 120) [C4 (wz err)] ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz 0) (wz p) (wz (-4)) (wz err) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                           x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (wz GZE_ec) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz 0) (wz p) x10 (wz err) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
         F (wz GZE_50) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB ER EN MI CE K. unfold GZE_50, GZE_ec in *.
  pose proof (munch_refl [(p + 120, p + 124)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep.
  first [br_f G; try clear G | if_false].
  zstep.
  first [br_t G; try clear G | if_true].
  eapply K; eassumption.
Qed.

Lemma ge_set_go : forall (Q : machine_state -> Prop) (p err q pa : Z) (w120 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> err <> -4 -> 0 < q < 2^64 -> 0 <= pa < 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (p + 120) [C4 w120] -> rw_cells psegsUS m (p + 32) [C8 (wz pa)] ->
  (forall (m' : word -> option byte),
     munch [(p + 120, p + 124)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (p + 120) [C4 (wz err)] ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz q) (wz p) (wz pa) (wz err) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                           x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (wz GZE_64) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz q) (wz p) x10 (wz err) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
         F (wz GZE_50) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB ER EN QR PR MI CE CP K. unfold GZE_50, GZE_64 in *.
  pose proof (munch_refl [(p + 120, p + 124)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep.
  first [br_f G; try clear G | if_false].
  zstep.
  first [br_f G; try clear G | if_false].
  zstep.
  eapply K; eassumption.
Qed.

Lemma ge_s1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17 x10 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz GZE_70) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz GZE_68) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold GZE_68, GZE_70 in *.
  zstep. zstep.
  exact K.
Qed.

Lemma ge_s3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17 x18 x10 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz GZE_a0) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz GZE_98) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold GZE_98, GZE_a0 in *.
  zstep. zstep.
  exact K.
Qed.

Lemma ge_s2 : forall (Q : machine_state -> Prop) (lp lm : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= lp -> 0 <= lm -> lp + lm + 3 < 2^64 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (lp + lm + 3)) x11 x12 x13 x14 x15 x16 x17 (wz lp) x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
         F (wz GZE_7c) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz lm) x11 x12 x13 x14 x15 x16 x17 (wz lp) x19 x20 x21 x22 x23 x24 x25
                        x26 x27 x28 x29 x30 x31)
         F (wz GZE_74) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros LP LM LS K. unfold GZE_74, GZE_7c in *.
  zstep. zstep.
  rewrite ?unsigned_lit by lia.
  exact K.
Qed.

Lemma ge_m_oom : forall (Q : machine_state -> Prop) (p : Z) (w120 w128 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < p -> p + 248 <= 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (p + 128) [C8 w128] -> rw_cells psegsUS m (p + 120) [C4 w120] ->
  (forall (m' : word -> option byte),
     munch [(p + 128, p + 136); (p + 120, p + 124)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (p + 128) [C8 (wz 0)] -> rw_cells psegsUS m' (p + 120) [C4 (wz (-4))] ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz (-4)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
            F (wz GZE_ec) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                        x26 x27 x28 x29 x30 x31)
         F (wz GZE_80) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB MI CM CE K. unfold GZE_80, GZE_ec in *.
  pose proof (munch_refl [(p + 128, p + 136); (p + 120, p + 124)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep.
  first [br_t G; try clear G | if_true].
  zstep. zstep.
  eapply K; eassumption.
Qed.

Lemma ge_m_ok : forall (Q : machine_state -> Prop) (p b pa : Z) (w128 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < p -> p + 248 <= 2^64 -> 0 < b < 2^64 -> 0 <= pa < 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (p + 128) [C8 w128] -> rw_cells psegsUS m (p + 32) [C8 (wz pa)] ->
  (forall (m' : word -> option byte),
     munch [(p + 128, p + 136)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (p + 128) [C8 (wz b)] ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz pa) (wz pa) x11 x12 x13 x14 x15 x16 x17 (wz b) x19 x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
            F (wz GZE_94) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz b) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                        x26 x27 x28 x29 x30 x31)
         F (wz GZE_80) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB BR PR MI CM CP K. unfold GZE_80, GZE_94 in *.
  pose proof (munch_refl [(p + 128, p + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep.
  first [br_f G; try clear G | if_false].
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

Lemma ge_tail : forall (Q : machine_state -> Prop) (lp lm b pa q SP lo : Z) (j : list byte)
    (r1 r8 r9 r18 r19 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= lp -> 0 <= lm -> lp + lm + 3 < 2^64 ->
  mem_inv psegsUS m -> stk psegsUS m lo (SP + -48) -> lo <= SP + -48 ->
  rw_cells psegsUS m (SP + -48) [CB 8 j; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
  (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 (wz b) (wz (lp + lm + 3)) (wz GZE_FMT) (wz pa) (wz GZE_SEP) (wz q)
                           x16 x17 r18 r19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (wz AddrUS.f_snprintf) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 (wz q) (wz pa) (wz lm) x11 x12 x13 x14 x15 x16 x17 (wz b) (wz lp)
                        x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (wz GZE_a4) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros LP LM LS MI ST LO FR K. unfold GZE_a4 in *.
  do 16 zstep.
  release_frame FR ST SP.
  rewrite ?unsigned_lit by lia.
  exact (K ST).
Qed.

Lemma ge_epi : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte) (r1 r8 r9 r18 r19 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
  mem_inv psegsUS m -> stk psegsUS m lo (SP + -48) -> lo <= SP + -48 ->
  rw_cells psegsUS m (SP + -48) [CB 8 j; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
  (stk psegsUS m lo SP ->
   evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x10 x11 x12 x13 x14 x15 x16 x17 r18 r19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
         F (wz GZE_ec) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI ST LO FR K. unfold GZE_ec in *.
  do 7 zstep.
  release_frame FR ST SP.
  exact (K ST).
Qed.
