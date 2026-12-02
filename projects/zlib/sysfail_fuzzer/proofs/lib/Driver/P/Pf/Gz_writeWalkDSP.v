(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

Definition GWD_110 : Z := (addr! (AddrPS.f_gz_write + 0x110)).   
Definition GWD_124 : Z := (addr! (AddrPS.f_gz_write + 0x124)).   
Definition GWD_12c : Z := (addr! (AddrPS.f_gz_write + 0x12c)).
Definition GWD_13c : Z := (addr! (AddrPS.f_gz_write + 0x13c)).   
Definition GWD_158 : Z := (addr! (AddrPS.f_gz_write + 0x158)).   
Definition GWD_178 : Z := (addr! (AddrPS.f_gz_write + 0x178)).
Definition GWD_1b4 : Z := (addr! (AddrPS.f_gz_write + 0x1b4)).   

 
Lemma tail_res_d : forall again x, -2^31 <= again < 2^31 -> 0 <= x < 2^64 ->
  Z.land ((Z.b2z (again mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616) x
  = (if again =? 0 then 0 else x).
Proof.
  intros again x AR XR. destruct (Z.eqb_spec again 0) as [->|NE].
  - change ((Z.b2z (0 mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616) with 0. apply Z.land_0_l.
  - replace (again mod 18446744073709551616 <? 1) with false
      by (symmetry; apply Z.ltb_ge; Z.div_mod_to_equations; lia).
    change ((Z.b2z false + -1) mod 18446744073709551616) with (Z.ones 64).
    rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Section WrDirectP.

   
  Lemma wr_d0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 ->
    rw_cells psegsS m (p + 144) [C4 (wz 0)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWD_12c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GWD_110) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB CA K. unfold GWD_110, GWD_12c in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_d1 : forall (Q : machine_state -> Prop) (p avail : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= avail < 2^31 -> avail <> 0 ->
    rw_cells psegsS m (p + 144) [C4 (wz avail)] ->
    evt psegsS Q (MS (mkR (wz GWD_124) x2 x3 x4 x5 x6 x7 x8 (wz p) (wz p) (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_gz_comp) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GWD_110) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB AR AN CA K. unfold GWD_110, GWD_124 in *.
    zstep. rewrite (sx32_small avail AR).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_d1ok : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWD_12c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GWD_124) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros RR RN K. unfold GWD_124, GWD_12c in *.
    zstep. zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma wr_d1err : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz 0) x9 (wz (-1)) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWD_1b4) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWD_124) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold GWD_124, GWD_1b4 in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_dset : forall (Q : machine_state -> Prop) (p len : Z) (w136 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (p + 136) [C8 w136] ->
    (forall (m' : word -> option byte),
       munch [(p + 136, p + 144)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 136) [C8 x18] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17 (wz len) (wz (-1))
                             (wz (2^32 - 1)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GWD_13c) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GWD_12c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB MI CN K. unfold GWD_12c, GWD_13c in *.
    pose proof (munch_refl [(p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    do 4 zstep.
    change 4294967295 with (2^32 - 1).
    eapply K; eassumption.
  Qed.

   
  Lemma wr_dsl : forall (Q : machine_state -> Prop) (p left : Z) (w144 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < left < 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (p + 144) [C4 w144] ->
    (forall (m' : word -> option byte),
       munch [(p + 144, p + 148)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 144) [C4 (wz (Z.min left (2^32 - 1)))] ->
       evt psegsS Q (MS (mkR (wz GWD_158) x2 x3 x4 x5 x6 x7 x8 (wz p) (wz p) (wz 0) x12 x13 x14 x15 x16 x17 (wz left) x19
                             (wz (2^32 - 1)) (wz (Z.min left (2^32 - 1))) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrPS.f_gz_comp) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 (wz left) x19 (wz (2^32 - 1)) x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWD_13c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB LR MI CA K. unfold GWD_13c, GWD_158 in *.
    pose proof (munch_refl [(p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    destruct (Z.lt_ge_cases left (2^32 - 1)) as [LT|GE].
    - replace (Z.min left (2^32 - 1)) with left in K by lia.
      zstep. zstep. first [br_t G; try clear G | if_true].
      zstep. zstep. zstep. zstep.
      change 4294967295 with (2^32 - 1).
      eapply K; eassumption.
    - replace (Z.min left (2^32 - 1)) with (2^32 - 1) in K by lia.
      zstep. zstep. change 4294967295 with (2^32 - 1). first [br_f G; try clear G | if_false].
      zstep. zstep. zstep. zstep. zstep.
      eapply K; eassumption.
  Qed.
End WrDirectP.

Section WrDirectUpdP.

   
  Lemma wr_dupd : forall (Q : machine_state -> Prop) (p n av pos left : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= av <= n -> n < 2^31 -> n <= left < 2^64 -> 0 <= pos -> pos + (n - av) < 2^64 ->
    mem_inv psegsS m ->
    rw_cells psegsS m (p + 144) [C4 (wz av)] -> rw_cells psegsS m (p + 16) [C8 (wz pos)] ->
    (forall (m' : word -> option byte) (y11 y12 : word),
       munch [(p + 16, p + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 16) [C8 (wz (pos + (n - av)))] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 y11 y12 x13 x14 x15 x16 x17 (wz (left - (n - av))) x19 x20
                             (wz n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GWD_178) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 (wz left) x19 x20 (wz n) x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GWD_158) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB AV NR LR PS0 PC MI CA CP K. unfold GWD_158, GWD_178 in *.
    pose proof (munch_refl [(p + 16, p + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. rewrite (sx32_small av ltac:(lia)).
    do 4 zstep.
    rewrite (swrap32_id (n - av) ltac:(lia)).
    rewrite (Z.mod_small (n - av) 18446744073709551616) by lia.
    rewrite (Z.mod_small (n - av) 4294967296) by lia.
    zstep. zstep. zstep.
    try rewrite (Z.mod_small (left - (n - av))) by lia.
    eapply K; eassumption.
  Qed.

   
  Lemma wr_dmore : forall (Q : machine_state -> Prop) (r left : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 -> 0 < left < 2^64 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 (wz left) (wz (-1)) x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWD_13c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 (wz left) (wz (-1)) x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWD_178) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros RR RN LR K. unfold GWD_178, GWD_13c in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_ddone : forall (Q : machine_state -> Prop) (p r inb : Z) (w136 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -1 -> mem_inv psegsS m ->
    rw_cells psegsS m (p + 48) [C8 (wz inb)] -> rw_cells psegsS m (p + 136) [C8 w136] ->
    (forall (m' : word -> option byte) (y10 : word),
       munch [(p + 136, p + 144)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 136) [C8 (wz inb)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) y10 x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz (-1)) x20 x21 x22 x23
                             x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GWD_1b4) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz r) x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz (-1)) x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWD_178) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB RR RN MI CI CN K. unfold GWD_178, GWD_1b4 in *.
    pose proof (munch_refl [(p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma wr_derr : forall (Q : machine_state -> Prop) (p len left again inb : Z) (w136 w144 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= left <= len -> len < 2^64 -> -2^31 <= again < 2^31 -> mem_inv psegsS m ->
    rw_cells psegsS m (p + 48) [C8 (wz inb)] -> rw_cells psegsS m (p + 76) [C4 (wz again)] ->
    rw_cells psegsS m (p + 136) [C8 w136] -> rw_cells psegsS m (p + 144) [C4 w144] ->
    (forall (m' : word -> option byte) (y10 y11 : word),
       munch [(p + 136, p + 144); (p + 144, p + 148)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 136) [C8 (wz inb)] -> rw_cells psegsS m' (p + 144) [C4 (wz 0)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz (if again =? 0 then 0 else len - left)) (wz p) y10 y11 x12 x13 x14
                             x15 x16 x17 (wz left) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GWD_1b4) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) (wz (-1)) x11 x12 x13 x14 x15 x16 x17 (wz left) (wz (-1)) x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWD_178) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB LR LN AR MI CI CA CN CV K. unfold GWD_178, GWD_1b4 in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep. rewrite (sx32_small again AR).
    zstep. zstep.
    do 4 zstep.
    rewrite (tail_res_d again (len - left) AR ltac:(lia)).
    eapply K; eassumption.
  Qed.
End WrDirectUpdP.
