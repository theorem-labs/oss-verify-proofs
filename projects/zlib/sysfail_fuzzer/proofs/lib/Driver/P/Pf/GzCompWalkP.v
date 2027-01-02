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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma sextw_any : forall r, -2^31 <= r < 2^31 -> wz (bv_swrap 32 (r mod 18446744073709551616 + 0)) = wz r.
Proof.
  intros r Hr. rewrite Z.add_0_r. destruct (Z_lt_dec r 0).
  - replace (r mod 18446744073709551616) with (18446744073709551616 + r).
    2:{ replace r with ((18446744073709551616 + r) + (-1) * 18446744073709551616) at 2 by lia.
        rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. reflexivity. }
    rewrite swrap32_high by lia. f_equal. lia.
  - rewrite Z.mod_small by lia. rewrite swrap32_small by lia. reflexivity.
Qed.

 
Lemma lts_small : forall a b, 0 <= a < 2^63 -> 0 <= b < 2^63 -> bv_lts (wz a) (wz b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !zb_signed, !unsigned_lit by lia.
  replace (a <? 2^63) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (b <? 2^63) with true by (symmetry; apply Z.ltb_lt; lia).
  reflexivity.
Qed.

 
Lemma swrap32_mid : forall u, 2^31 <= u < 2^32 -> bv_swrap 32 u = u - 2^32.
Proof.
  intros u Hu. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
  replace (u + 2^31) with ((u + 2^31 - 2^32) + 1 * 2^32) by lia.
  rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
Qed.
Lemma sx32_mid : forall e, 2^31 <= e < 2^32 -> sx32 (wz e) = wz (e - 2^32).
Proof. intros e He. unfold sx32. rewrite unsigned_lit by lia. rewrite swrap32_mid by lia. reflexivity. Qed.

 
Lemma c4_cell_mod : forall (segs : list Segment) (m : word -> option byte) (A x y : Z), x mod 2^32 = y mod 2^32 ->
  rw_cells segs m A [C4 (wz x)] -> rw_cells segs m A [C4 (wz y)].
Proof.
  intros segs m A x y E [[W B] WR].
  assert (L : le4 (wz x) = le4 (wz y)).
  { rewrite !CellBridge.le4_Z_to_bv. rewrite <- (Z_to_le_bytes_mod 4 x 32), <- (Z_to_le_bytes_mod 4 y 32) by lia.
    rewrite E. reflexivity. }
  split; [split; [exact W|]| exact WR]. cbn [cells_bytes cbytes] in *. rewrite <- L. exact B.
Qed.
Lemma swrap32_mod : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
  rewrite Zminus_mod, Z.mod_mod, <- Zminus_mod by lia. f_equal. lia.
Qed.

 
Local Ltac sextw r :=
  first [ rewrite (sextw_any r) by lia
        | rewrite (Z.mod_small r 18446744073709551616) by lia; rewrite (Z.add_0_r r), (swrap32_small r) by lia
        | rewrite (Z.add_0_r r), (swrap32_small r) by lia
        | rewrite (swrap32_small r) by lia ].

Definition COMP_44 : Z := (addr! (AddrPS.f_gz_comp + 0x44)).
Definition COMP_50 : Z := (addr! (AddrPS.f_gz_comp + 0x50)).

Section CompPro.
  

  Lemma comp_pro1 : forall (Q : machine_state -> Prop) (p SP lo size : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 ->
    mem_inv psegsS m -> stk psegsS m lo SP -> lo <= SP - 96 ->
    (p + 248 <= SP - 96 \/ SP <= p) ->
    rw_cells psegsS m (p + 40) [C4 (wz size)] -> -2^31 <= size < 2^31 -> size <> 0 ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -96, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (SP + -96) ->
       rw_cells psegsS m' (SP + -96)
         [CB 8 j; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt psegsS Q (MS (mkR x1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz p) x11 (wz size) x11 x12 x13 x14 x15 x16 x17
                             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_50) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_gz_comp) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB MI ST LO SEP CS SR SN K. unfold COMP_50 in *.
    pose proof (munch_refl [(SP + -96, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 96%nat ST.
    do 5 zstep. do 5 zstep. do 4 zstep.
    rewrite (sx32_small size SR).
    zstep. zstep.
    first [br_t G; try clear G | if_true].
    eapply K; eassumption.
  Qed.

  

  Lemma comp_pro0 : forall (Q : machine_state -> Prop) (p SP lo : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 ->
    mem_inv psegsS m -> stk psegsS m lo SP -> lo <= SP - 96 ->
    (p + 248 <= SP - 96 \/ SP <= p) ->
    rw_cells psegsS m (p + 40) [C4 (wz 0)] ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -96, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (SP + -96) ->
       rw_cells psegsS m' (SP + -96)
         [CB 8 j; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt psegsS Q (MS (mkR x1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz p) x11 (wz p) x11 x12 x13 x14 x15 x16 x17
                             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_44) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_gz_comp) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB MI ST LO SEP CS K. unfold COMP_44 in *.
    pose proof (munch_refl [(SP + -96, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 96%nat ST.
    do 5 zstep. do 5 zstep. do 4 zstep.
    rewrite (sx32_small 0 ltac:(lia)).
    zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep.
    eapply K; eassumption.
  Qed.
End CompPro.

Definition COMP_48 : Z := (addr! (AddrPS.f_gz_comp + 0x48)).
Definition COMP_28c : Z := (addr! (AddrPS.f_gz_comp + 0x28c)).
Definition COMP_c0 : Z := (addr! (AddrPS.f_gz_comp + 0xc0)).

Section CompInit.
   
  Lemma comp_ini_fail : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 (wz (-1)) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_28c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_48) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold COMP_48, COMP_28c in *.
    zstep. zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma comp_ini_ok : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 (wz (-1)) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_50) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_48) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold COMP_48, COMP_50 in *.
    zstep. zstep.
    first [br_f G; try clear G | if_false].
    exact K.
  Qed.
End CompInit.

Definition COMP_214 : Z := (addr! (AddrPS.f_gz_comp + 0x214)).
Definition COMP_6c : Z := (addr! (AddrPS.f_gz_comp + 0x6c)).
Definition COMP_74 : Z := (addr! (AddrPS.f_gz_comp + 0x74)).
Definition COMP_90 : Z := (addr! (AddrPS.f_gz_comp + 0x90)).
Definition COMP_94 : Z := (addr! (AddrPS.f_gz_comp + 0x94)).
Definition COMP_21c : Z := (addr! (AddrPS.f_gz_comp + 0x21c)).

Section CompDir.
   
  Lemma comp_dir0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 ->
    rw_cells psegsS m (p + 64) [C4 (wz 0)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_c0) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_50) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB CD K. unfold COMP_50, COMP_c0 in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)). zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma comp_dirA0 : forall (Q : machine_state -> Prop) (p dv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> -2^31 <= dv < 2^31 -> dv <> 0 ->
    rw_cells psegsS m (p + 64) [C4 (wz dv)] -> rw_cells psegsS m (p + 144) [C4 (wz 0)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_28c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_50) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB DR DN CD CA K. unfold COMP_50, COMP_28c in *.
    zstep. rewrite (sx32_small dv DR). zstep.
    first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)). zstep.
    first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

  

  Lemma comp_dirA1 : forall (Q : machine_state -> Prop) (p dv av TP : Z) (ni : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> -2^31 <= dv < 2^31 -> dv <> 0 -> -2^31 <= av < 2^31 -> av <> 0 ->
    164 <= TP < 2^64 ->
    rw_cells psegsS m (p + 64) [C4 (wz dv)] -> rw_cells psegsS m (p + 144) [C4 (wz av)] ->
    rw_cells psegsS m (p + 136) [C8 ni] ->
    evt psegsS Q (MS (mkR (wz COMP_6c) x2 x3 (wz TP) x5 x6 x7 (wz p) (wz (TP + -164)) (wz (TP + -164)) ni x12 x13 x14 x15 x16
                          x17 (wz 2147483647) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_74) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 (wz TP) x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_50) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB DR DN AR AN TR CD CA CN K. unfold COMP_50, COMP_74, COMP_6c in *.
    zstep. rewrite (sx32_small dv DR). zstep.
    first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small av AR). zstep.
    first [br_f G; try clear G | if_false].
    do 8 zstep.
    exact K.
  Qed.

  

  Lemma comp_dlS : forall (Q : machine_state -> Prop) (p av fd E : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32) (e0 g0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 0 < av < 2^30 -> -2^31 <= fd < 2^31 -> 0 <= E -> E + 4 <= 2^64 ->
    (E + 4 <= p \/ p + 248 <= E) ->
    rw_cells psegsS m E [C4 e0] -> rw_cells psegsS m (p + 76) [C4 g0] ->
    rw_cells psegsS m (p + 144) [C4 (wz av)] -> rw_cells psegsS m (p + 28) [C4 (wz fd)] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(E, E + 4); (p + 76, p + 80)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' E [C4 (wz 0)] -> rw_cells psegsS m' (p + 76) [C4 (wz 0)] ->
       rw_cells psegsS m' (p + 144) [C4 (wz av)] -> rw_cells psegsS m' (p + 28) [C4 (wz fd)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz E) (wz fd) x11 (wz av) x13 x14 x15 x16 x17 x18 x19 x20 x21
                             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_90) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz E) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_74) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB AR FR E0 EB SEP CE CG CA CF MI K. unfold COMP_74, COMP_90 in *.
    pose proof (munch_refl [(E, E + 4); (p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep.
    zstep. rewrite (sx32_small av ltac:(lia)).
    zstep. zstep.
    zstep.
    first [br_t G; try clear G | if_true].
    zstep. rewrite (sx32_small fd FR).
    eapply K; eassumption.
  Qed.

   
  Lemma comp_dlB : forall (Q : machine_state -> Prop) (p av fd E : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32) (e0 g0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 2^30 <= av < 2^31 -> -2^31 <= fd < 2^31 -> 0 <= E -> E + 4 <= 2^64 ->
    (E + 4 <= p \/ p + 248 <= E) ->
    rw_cells psegsS m E [C4 e0] -> rw_cells psegsS m (p + 76) [C4 g0] ->
    rw_cells psegsS m (p + 144) [C4 (wz av)] -> rw_cells psegsS m (p + 28) [C4 (wz fd)] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(E, E + 4); (p + 76, p + 80)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' E [C4 (wz 0)] -> rw_cells psegsS m' (p + 76) [C4 (wz 0)] ->
       rw_cells psegsS m' (p + 144) [C4 (wz av)] -> rw_cells psegsS m' (p + 28) [C4 (wz fd)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz E) (wz fd) x11 (wz 1073741824) x13 x14 x15 x16 x17 x18 x19 x20
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_90) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz E) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_74) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB AR FR E0 EB SEP CE CG CA CF MI K. unfold COMP_74, COMP_90 in *.
    pose proof (munch_refl [(E, E + 4); (p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep.
    zstep. rewrite (sx32_small av ltac:(lia)).
    zstep. zstep.
    zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. rewrite (sx32_small fd FR).
    eapply K; eassumption.
  Qed.

   
  Lemma comp_dlH : forall (Q : machine_state -> Prop) (p av fd E : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32) (e0 g0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 2^31 <= av < 2^32 -> -2^31 <= fd < 2^31 -> 0 <= E -> E + 4 <= 2^64 ->
    (E + 4 <= p \/ p + 248 <= E) ->
    rw_cells psegsS m E [C4 e0] -> rw_cells psegsS m (p + 76) [C4 g0] ->
    rw_cells psegsS m (p + 144) [C4 (wz av)] -> rw_cells psegsS m (p + 28) [C4 (wz fd)] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(E, E + 4); (p + 76, p + 80)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' E [C4 (wz 0)] -> rw_cells psegsS m' (p + 76) [C4 (wz 0)] ->
       rw_cells psegsS m' (p + 144) [C4 (wz av)] -> rw_cells psegsS m' (p + 28) [C4 (wz fd)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz E) (wz fd) x11 (wz 1073741824) x13 x14 x15 x16 x17 x18 x19 x20
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_90) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz E) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_74) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB AR FR E0 EB SEP CE CG CA CF MI K. unfold COMP_74, COMP_90 in *.
    pose proof (munch_refl [(E, E + 4); (p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep.
    zstep. rewrite (sx32_mid av ltac:(lia)).
    zstep. zstep.
    zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. rewrite (sx32_small fd FR).
    eapply K; eassumption.
  Qed.
End CompDir.

Section CompDirW.
   
  Lemma comp_wrN : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 0 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 (wz r) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_21c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_94) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros RR K. unfold COMP_94, COMP_21c in *.
    zstep. sextw r. zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma comp_wrM : forall (Q : machine_state -> Prop) (p av r NI : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 0 < av < 2^31 -> 0 <= r < av -> 0 <= NI -> NI + av <= 2^64 ->
    rw_cells psegsS m (p + 136) [C8 (wz NI)] -> rw_cells psegsS m (p + 144) [C4 (wz av)] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 136, p + 144); (p + 144, p + 148)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 136) [C8 (wz (NI + r))] -> rw_cells psegsS m' (p + 144) [C4 (wz (av - r))] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz (av - r)) (wz (NI + r)) (wz r) (wz av) (wz r) x15 x16 x17
                             (wz 2147483647) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_74) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 (wz 2147483647) x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_94) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB AR RR N0 NB CN CA MI K. unfold COMP_94, COMP_74 in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. sextw r. zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. rewrite (sx32_small av ltac:(lia)).
    do 5 zstep.
    zstep.
    first [br_t G; try clear G | if_true].
    assert (LR : Z.land r 2147483647 = r)
      by (change 2147483647 with (Z.ones 31); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
    rewrite LR in *. rewrite (swrap32_small (av - r)) in * by lia.
    eapply K; eassumption.
  Qed.

  

  Lemma comp_wrMH : forall (Q : machine_state -> Prop) (p av r NI : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 2^31 <= av < 2^32 -> 0 <= r <= 2^30 -> 0 <= NI -> NI + av <= 2^64 ->
    rw_cells psegsS m (p + 136) [C8 (wz NI)] -> rw_cells psegsS m (p + 144) [C4 (wz av)] -> mem_inv psegsS m ->
    (forall (m' : word -> option byte) (a0 a3 : word),
       munch [(p + 136, p + 144); (p + 144, p + 148)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 136) [C8 (wz (NI + r))] -> rw_cells psegsS m' (p + 144) [C4 (wz (av - r))] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 a0 (wz (NI + r)) (wz r) a3 (wz r) x15 x16 x17
                             (wz 2147483647) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_74) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 (wz 2147483647) x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_94) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB AR RR N0 NB CN CA MI K. unfold COMP_94, COMP_74 in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. sextw r. zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. rewrite (sx32_mid av ltac:(lia)).
    do 5 zstep.
    zstep.
    first [br_t G; try clear G | if_true].
    assert (LR : Z.land r 2147483647 = r)
      by (change 2147483647 with (Z.ones 31); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
    rewrite LR in *.
    assert (EM : bv_swrap 32 ((av - 4294967296) mod 18446744073709551616 - r) mod 2^32 = (av - r) mod 2^32).
    { rewrite swrap32_mod. replace ((av - 4294967296) mod 18446744073709551616) with (av - 4294967296 + 18446744073709551616).
      2:{ symmetry. replace (av - 4294967296) with ((av - 4294967296 + 18446744073709551616) + (-1) * 18446744073709551616)
            at 1 by lia. rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
      replace (av - 4294967296 + 18446744073709551616 - r) with ((av - r) + (2^32 - 1) * 2^32) by lia.
      apply Z.mod_add. lia. }
    match goal with H : rw_cells psegsS ?mm (p + 144) [C4 (wz (bv_swrap 32 _))] |- _ =>
      apply (c4_cell_mod psegsS mm (p + 144) _ (av - r) EM) in H end.
    eapply K; eassumption.
  Qed.

  

  Lemma comp_wrD : forall (Q : machine_state -> Prop) (p av NI : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 0 < av < 2^31 -> 0 <= NI -> NI + av <= 2^64 ->
    rw_cells psegsS m (p + 136) [C8 (wz NI)] -> rw_cells psegsS m (p + 144) [C4 (wz av)] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 136, p + 144); (p + 144, p + 148)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 136) [C8 (wz (NI + av))] -> rw_cells psegsS m' (p + 144) [C4 (wz 0)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz (NI + av)) (wz av) (wz av) (wz av) x15 x16 x17
                             (wz 0) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_28c) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz av) x11 x12 x13 x14 x15 x16 x17 (wz 2147483647) x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_94) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB AR N0 NB CN CA MI K. unfold COMP_94, COMP_28c in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. sextw av. zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. rewrite (sx32_small av ltac:(lia)).
    do 5 zstep.
    zstep.
    first [br_f G; try clear G | if_false].
    do 3 zstep.
    assert (LR : Z.land av 2147483647 = av)
      by (change 2147483647 with (Z.ones 31); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
    rewrite LR in *. rewrite (swrap32_small (av - av)) in * by lia. replace (av - av) with 0 in * by lia.
    eapply K; eassumption.
  Qed.
End CompDirW.

Definition COMP_dc : Z := (addr! (AddrPS.f_gz_comp + 0xdc)).
Definition COMP_e8 : Z := (addr! (AddrPS.f_gz_comp + 0xe8)).
Definition COMP_ec : Z := (addr! (AddrPS.f_gz_comp + 0xec)).
Definition COMP_f8 : Z := (addr! (AddrPS.f_gz_comp + 0xf8)).
Definition COMP_114 : Z := (addr! (AddrPS.f_gz_comp + 0x114)).
Definition COMP_118 : Z := (addr! (AddrPS.f_gz_comp + 0x118)).
Definition COMP_11c : Z := (addr! (AddrPS.f_gz_comp + 0x11c)).

Section CompFinish.
   
  Lemma comp_fin0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 ->
    rw_cells psegsS m (p + 108) [C4 (wz 0)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_f8) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_c0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB CF K. unfold COMP_c0, COMP_f8 in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)). zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma comp_fin1S : forall (Q : machine_state -> Prop) (p fv : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> -2^31 <= fv < 2^31 -> fv <> 0 ->
    rw_cells psegsS m (p + 108) [C4 (wz fv)] -> rw_cells psegsS m (p + 144) [C4 (wz 0)] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 108, p + 112)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 108) [C4 (wz 0)] -> rw_cells psegsS m' (p + 144) [C4 (wz 0)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 4) (wz 4) x11 x12 x13 x14 x15 x16 x17 x18 (wz 0) x20 x21 x22
                             x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_f8) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 4) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_c0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB FR FN CF CA MI K. unfold COMP_c0, COMP_f8 in *.
    pose proof (munch_refl [(p + 108, p + 112)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. rewrite (sx32_small fv FR). zstep.
    first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)). zstep. zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep.
    first [br_t G; try clear G | if_true].
    eapply K; eassumption.
  Qed.

  

  Lemma comp_fin1A : forall (Q : machine_state -> Prop) (p fv fl av : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> -2^31 <= fv < 2^31 -> fv <> 0 -> 0 <= fl <= 5 -> fl <> 4 -> -2^31 <= av < 2^31 ->
    rw_cells psegsS m (p + 108) [C4 (wz fv)] -> rw_cells psegsS m (p + 144) [C4 (wz av)] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 108, p + 112); (p + 144, p + 148)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 108) [C4 (wz 0)] -> rw_cells psegsS m' (p + 144) [C4 (wz 0)] ->
       evt psegsS Q (MS (mkR (wz COMP_ec) x2 x3 x4 x5 x6 x7 (wz p) (wz fl) (wz p) (wz 4) x12 x13 x14 x15 x16 x17 x18 (wz av)
                             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrPS.f_gz_comp) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_c0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB FR FN FLR FL4 AR CF CA MI K. unfold COMP_c0, COMP_ec in *.
    pose proof (munch_refl [(p + 108, p + 112); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. rewrite (sx32_small fv FR). zstep.
    first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small av AR). zstep. zstep. zstep.
    first [br_t G; try clear G | if_true].
    do 4 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma comp_fin1B : forall (Q : machine_state -> Prop) (p fv av : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> -2^31 <= fv < 2^31 -> fv <> 0 -> -2^31 <= av < 2^31 -> av <> 0 ->
    rw_cells psegsS m (p + 108) [C4 (wz fv)] -> rw_cells psegsS m (p + 144) [C4 (wz av)] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 108, p + 112); (p + 144, p + 148)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 108) [C4 (wz 0)] -> rw_cells psegsS m' (p + 144) [C4 (wz 0)] ->
       evt psegsS Q (MS (mkR (wz COMP_ec) x2 x3 x4 x5 x6 x7 (wz p) (wz 4) (wz p) (wz 4) x12 x13 x14 x15 x16 x17 x18 (wz av)
                             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrPS.f_gz_comp) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 4) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_c0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB FR FN AR AN CF CA MI K. unfold COMP_c0, COMP_ec in *.
    pose proof (munch_refl [(p + 108, p + 112); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. rewrite (sx32_small fv FR). zstep.
    first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small av AR). zstep. zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep.
    first [br_f G; try clear G | if_false].
    do 4 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma comp_nestF : forall (Q : machine_state -> Prop) (p av : Z) (c0 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> -2^31 <= av < 2^31 ->
    rw_cells psegsS m (p + 144) [C4 c0] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 144, p + 148)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 144) [C4 (wz av)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 (wz (-1)) (wz av) x20 x21
                             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_28c) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 (wz av) x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_ec) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB AR CA MI K. unfold COMP_ec, COMP_28c in *.
    pose proof (munch_refl [(p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep. zstep.
    first [br_t G; try clear G | if_true].
    eapply K; eassumption.
  Qed.

   
  Lemma comp_nestK : forall (Q : machine_state -> Prop) (p av : Z) (c0 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> -2^31 <= av < 2^31 ->
    rw_cells psegsS m (p + 144) [C4 c0] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 144, p + 148)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 144) [C4 (wz av)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 (wz (-1)) (wz av) x20 x21
                             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_f8) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 (wz av) x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_ec) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB AR CA MI K. unfold COMP_ec, COMP_f8 in *.
    pose proof (munch_refl [(p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep. zstep.
    first [br_f G; try clear G | if_false].
    eapply K; eassumption.
  Qed.
End CompFinish.

Section CompReset.
   
  Lemma comp_rst0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 ->
    rw_cells psegsS m (p + 104) [C4 (wz 0)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 (wz (p + 136)) x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_11c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_f8) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB CR K. unfold COMP_f8, COMP_11c in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)). zstep. zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  

  Lemma comp_rstS : forall (Q : machine_state -> Prop) (p rv : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> -2^31 <= rv < 2^31 -> rv <> 0 ->
    rw_cells psegsS m (p + 104) [C4 (wz rv)] -> rw_cells psegsS m (p + 144) [C4 (wz 0)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 0) (wz 0) x11 x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_28c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 0) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_f8) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB RR RN CR CA K. unfold COMP_f8, COMP_28c in *.
    zstep. rewrite (sx32_small rv RR). zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)). zstep. zstep.
    first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

  

  Lemma comp_rstG : forall (Q : machine_state -> Prop) (p rv av fl : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> -2^31 <= rv < 2^31 -> rv <> 0 -> 0 <= av < 2^31 -> 0 <= fl <= 5 ->
    (av <> 0 \/ fl <> 0) ->
    rw_cells psegsS m (p + 104) [C4 (wz rv)] -> rw_cells psegsS m (p + 144) [C4 (wz av)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) (wz (p + 136)) x11 x12 x13 x14 x15 x16 x17 (wz (p + 136)) x19
                          x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_114) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_f8) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB RR RN AR FLR DAT CR CA K. unfold COMP_f8, COMP_114 in *.
    zstep. rewrite (sx32_small rv RR). zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small av ltac:(lia)). zstep. zstep.
    first [br_f_by G ltac:(rewrite Z.lor_eq_0_iff in G; lia) | br_f G; try clear G | if_false].
    zstep.
    exact K.
  Qed.

   
  Lemma comp_rstA : forall (Q : machine_state -> Prop) (p : Z) (c0 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 ->
    rw_cells psegsS m (p + 104) [C4 c0] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 104, p + 108)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 104) [C4 (wz 0)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                             x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_11c) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_118) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB CR MI K. unfold COMP_118, COMP_11c in *.
    pose proof (munch_refl [(p + 104, p + 108)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma comp_rcall114 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR (wz COMP_118) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_deflateReset) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_114) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold COMP_114, COMP_118 in *.
    zstep.
    exact K.
  Qed.
End CompReset.

Definition COMP_13c : Z := (addr! (AddrPS.f_gz_comp + 0x13c)).
Definition COMP_154 : Z := (addr! (AddrPS.f_gz_comp + 0x154)).
Definition COMP_1e0 : Z := (addr! (AddrPS.f_gz_comp + 0x1e0)).

Section CompDloopHead.
  

  Lemma comp_dsetup : forall (Q : machine_state -> Prop) (p ao fl : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> -2^31 <= ao < 2^31 -> 0 <= fl <= 5 ->
    rw_cells psegsS m (p + 168) [C4 (wz ao)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) z64 (wz ao) (wz (fl + -4)) x13 x14 x15 x16 x17 x18 x19
                          (wz (-2)) (wz 2147483647) (wz 2147483648)
                          (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_13c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_11c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB AR FLR CO K. unfold COMP_11c, COMP_13c in *.
    zstep. zstep. zstep. rewrite (sx32_small ao AR).
    do 5 zstep.
    exact K.
  Qed.

   
  Lemma s7_ne4 : forall fl, 0 <= fl <= 5 -> fl <> 4 -> (0 <? (fl + -4) mod 18446744073709551616) = true.
  Proof.
    intros fl H N. assert (fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 5) as C by lia.
    destruct C as [ E | [ E | [ E | [ E | E ] ] ] ]; rewrite E; reflexivity.
  Qed.
  Lemma rt_ne1 : forall rt, -2^31 <= rt < 2^31 -> rt <> 1 -> ((rt + -1) mod 18446744073709551616 <? 1) = false.
  Proof. intros rt H N. apply Z.ltb_ge. Z.div_mod_to_equations. lia. Qed.

  Local Notation S7 fl := (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))).

   
  Lemma comp_hdA : forall (Q : machine_state -> Prop) (p fl : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) x10 (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_154) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) x10 (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_13c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold COMP_13c, COMP_154 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma comp_hdN : forall (Q : machine_state -> Prop) (p ao : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < ao < 2^31 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 0) x10 (wz ao) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_1e0) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 0) x10 (wz ao) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_13c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros AR K. unfold COMP_13c, COMP_1e0 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma comp_hdW : forall (Q : machine_state -> Prop) (p ao fl rt : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < ao < 2^31 -> 0 < fl <= 5 -> fl <> 4 -> -2^31 <= rt < 2^31 ->
    (forall y12 : word,
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) (wz rt) (wz ao) y12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                             x22 (S7 fl) x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_154) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) (wz rt) (wz ao) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          (S7 fl) x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_13c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros AR FLR FL4 RR K. unfold COMP_13c, COMP_154 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep. zstep.
    match goal with |- context [Z.lor (Z.b2z ?a) (Z.b2z ?b)] =>
      replace (Z.lor (Z.b2z a) (Z.b2z b)) with 1
        by (rewrite (s7_ne4 fl ltac:(lia) FL4); destruct b; reflexivity) end.
    first [br_f G; try clear G | if_false].
    eapply K.
  Qed.

   
  Lemma comp_hdF : forall (Q : machine_state -> Prop) (p ao : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < ao < 2^31 ->
    (forall y12 : word,
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 4) (wz 1) (wz ao) y12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                             x22 (S7 4) x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_154) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 4) (wz 1) (wz ao) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          (S7 4) x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_13c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros AR K. unfold COMP_13c, COMP_154 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    do 4 zstep.
    first [br_f G; try clear G | if_false].
    eapply K.
  Qed.

   
  Lemma comp_hdS : forall (Q : machine_state -> Prop) (p ao rt : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < ao < 2^31 -> -2^31 <= rt < 2^31 -> rt <> 1 ->
    (forall y12 : word,
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 4) (wz rt) (wz ao) y12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                             x22 (S7 4) x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_1e0) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 4) (wz rt) (wz ao) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          (S7 4) x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_13c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros AR RR R1 K. unfold COMP_13c, COMP_1e0 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. rewrite (rt_ne1 rt RR R1). zstep. zstep.
    first [br_t G; try clear G | if_true].
    eapply K.
  Qed.
End CompDloopHead.

Definition COMP_16c : Z := (addr! (AddrPS.f_gz_comp + 0x16c)).
Definition COMP_174 : Z := (addr! (AddrPS.f_gz_comp + 0x174)).
Definition COMP_198 : Z := (addr! (AddrPS.f_gz_comp + 0x198)).
Definition COMP_19c : Z := (addr! (AddrPS.f_gz_comp + 0x19c)).
Definition COMP_1c0 : Z := (addr! (AddrPS.f_gz_comp + 0x1c0)).
Definition COMP_1e4 : Z := (addr! (AddrPS.f_gz_comp + 0x1e4)).
Definition COMP_1ec : Z := (addr! (AddrPS.f_gz_comp + 0x1ec)).
Definition COMP_1f0 : Z := (addr! (AddrPS.f_gz_comp + 0x1f0)).
Definition COMP_238 : Z := (addr! (AddrPS.f_gz_comp + 0x238)).
Definition COMP_2c4 : Z := (addr! (AddrPS.f_gz_comp + 0x2c4)).

Section CompWriteOut.
   
  Lemma comp_woN : forall (Q : machine_state -> Prop) (p NO XN : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 0 <= NO < 2^64 -> 0 <= XN < 2^64 -> NO <= XN ->
    rw_cells psegsS m (p + 160) [C8 (wz NO)] -> rw_cells psegsS m (p + 8) [C8 (wz XN)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 (wz XN) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          (wz NO) x26 x27 x28 x29 x30 x31)
           F (wz COMP_1c0) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_154) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB NR XR NX CNO CXN K. unfold COMP_154, COMP_1c0 in *.
    zstep. zstep. zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  

  Lemma comp_woG : forall (Q : machine_state -> Prop) (p NO XN TP : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 0 <= NO < 2^64 -> 0 <= XN < 2^64 -> XN < NO -> 164 <= TP < 2^64 ->
    rw_cells psegsS m (p + 160) [C8 (wz NO)] -> rw_cells psegsS m (p + 8) [C8 (wz XN)] ->
    evt psegsS Q (MS (mkR (wz COMP_16c) x2 x3 (wz TP) x5 x6 x7 (wz p) x9 (wz (TP + -164)) (wz XN) (wz XN) x13 x14 x15 x16
                          x17 x18 (wz (TP + -164)) x20 x21 x22 x23 x10 (wz NO) x26 x27 x28 x29 x30 x31)
           F (wz COMP_174) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 (wz TP) x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_154) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB NR XR NX TR CNO CXN K. unfold COMP_154, COMP_174, COMP_16c in *.
    zstep. zstep. zstep.
    first [br_f G; try clear G | if_false].
    do 8 zstep.
    exact K.
  Qed.

  

  Lemma comp_wbS : forall (Q : machine_state -> Prop) (p NO XN fd E : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32) (e0 g0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 0 <= XN -> XN < NO < 2^64 -> NO - XN < 2^30 -> -2^31 <= fd < 2^31 -> 0 <= E ->
    E + 4 <= 2^64 -> (E + 4 <= p \/ p + 248 <= E) ->
    rw_cells psegsS m E [C4 e0] -> rw_cells psegsS m (p + 76) [C4 g0] -> rw_cells psegsS m (p + 28) [C4 (wz fd)] ->
    mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(E, E + 4); (p + 76, p + 80)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' E [C4 (wz 0)] -> rw_cells psegsS m' (p + 76) [C4 (wz 0)] ->
       rw_cells psegsS m' (p + 28) [C4 (wz fd)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz fd) (wz XN) (wz (NO - XN)) x13 x14 x15 x16 x17 x18 (wz E)
                             x20 x21 x22 x23 x24 (wz NO) x26 x27 x28 x29 x30 x31)
              F (wz COMP_198) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 (wz XN) x12 x13 x14 x15 x16 x17 x18 (wz E) x20 x21 x22 x23 x24
                          (wz NO) x26 x27 x28 x29 x30 x31)
           F (wz COMP_174) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB XR NR DR FR E0 EB SEP CE CG CF MI K. unfold COMP_174, COMP_198 in *.
    pose proof (munch_refl [(E, E + 4); (p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (lts_small (NO - XN) 1073741824) by lia.
    first [br_t G; try clear G | if_true].
    zstep. rewrite (sx32_small fd FR). zstep. zstep.
    rewrite (Z.mod_small (NO - XN) 4294967296) by lia.
    eapply K; eassumption.
  Qed.

   
  Lemma comp_wbB : forall (Q : machine_state -> Prop) (p NO XN fd E : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32) (e0 g0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 0 <= XN -> XN < NO < 2^64 -> 2^30 <= NO - XN < 2^63 -> -2^31 <= fd < 2^31 -> 0 <= E ->
    E + 4 <= 2^64 -> (E + 4 <= p \/ p + 248 <= E) ->
    rw_cells psegsS m E [C4 e0] -> rw_cells psegsS m (p + 76) [C4 g0] -> rw_cells psegsS m (p + 28) [C4 (wz fd)] ->
    mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(E, E + 4); (p + 76, p + 80)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' E [C4 (wz 0)] -> rw_cells psegsS m' (p + 76) [C4 (wz 0)] ->
       rw_cells psegsS m' (p + 28) [C4 (wz fd)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz fd) (wz XN) (wz 1073741824) x13 x14 x15 x16 x17 x18 (wz E)
                             x20 x21 x22 x23 x24 (wz NO) x26 x27 x28 x29 x30 x31)
              F (wz COMP_198) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 (wz XN) x12 x13 x14 x15 x16 x17 x18 (wz E) x20 x21 x22 x23 x24
                          (wz NO) x26 x27 x28 x29 x30 x31)
           F (wz COMP_174) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB XR NR DR FR E0 EB SEP CE CG CF MI K. unfold COMP_174, COMP_198 in *.
    pose proof (munch_refl [(E, E + 4); (p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (lts_small (NO - XN) 1073741824) by lia.
    first [br_f G; try clear G | if_false].
    zstep. zstep. rewrite (sx32_small fd FR). zstep. zstep.
    try rewrite (Z.mod_small 1073741824 4294967296) by lia.
    eapply K; eassumption.
  Qed.

   
  Lemma land_2p31_small : forall r, 0 <= r < 2^31 -> Z.land r 2147483648 = 0.
  Proof.
    intros r Hr. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    change 2147483648 with (2^31). rewrite Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec 31 n) as [<-|NE]; [| apply andb_false_r].
    rewrite <- (Z.mod_small r (2^31)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
  Qed.
  Lemma land_2p31m1_small : forall r, 0 <= r < 2^31 -> Z.land r 2147483647 = r.
  Proof. intros r Hr. change 2147483647 with (Z.ones 31). rewrite Z.land_ones by lia. apply Z.mod_small; lia. Qed.

   
  Lemma comp_waE : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (forall y11 : word,
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                             (wz 2147483648) x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_238) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz 2147483648)
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_19c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold COMP_19c, COMP_238 in *.
    zstep. zstep.
    first [br_t G; try clear G | if_true | (match goal with |- context [if ?c then _ else _] =>
                                             replace c with false by (vm_compute; reflexivity) end; cbv iota)].
    eapply K.
  Qed.

   
  Lemma comp_waM : forall (Q : machine_state -> Prop) (p r NO XN : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 0 <= r < 2^31 -> 0 <= XN -> XN + r < NO < 2^64 ->
    rw_cells psegsS m (p + 8) [C8 (wz XN)] -> rw_cells psegsS m (p + 160) [C8 (wz NO)] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 8, p + 16)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 8) [C8 (wz (XN + r))] -> rw_cells psegsS m' (p + 160) [C8 (wz NO)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) (wz (XN + r)) x12 x13 x14 x15 x16 x17 x18 x19 x20
                             (wz 2147483647) (wz 2147483648) x23 x24 (wz NO) x26 x27 x28 x29 x30 x31)
              F (wz COMP_174) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 2147483647)
                          (wz 2147483648) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_19c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB RR XR NR CX CN MI K. unfold COMP_19c, COMP_174 in *.
    pose proof (munch_refl [(p + 8, p + 16)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. rewrite (land_2p31_small r RR). zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. zstep. rewrite (land_2p31m1_small r RR). zstep. zstep. zstep.
    first [br_t G; try clear G | if_true].
    eapply K; eassumption.
  Qed.

   
  Lemma comp_waD : forall (Q : machine_state -> Prop) (p r NO XN ao : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 0 <= r < 2^31 -> 0 <= XN -> XN + r = NO -> NO < 2^64 -> -2^31 <= ao < 2^31 ->
    rw_cells psegsS m (p + 8) [C8 (wz XN)] -> rw_cells psegsS m (p + 160) [C8 (wz NO)] ->
    rw_cells psegsS m (p + 168) [C4 (wz ao)] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 8, p + 16)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 8) [C8 (wz NO)] -> rw_cells psegsS m' (p + 160) [C8 (wz NO)] ->
       rw_cells psegsS m' (p + 168) [C4 (wz ao)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) (wz ao) x12 x13 x14 x15 x16 x17 x18 x19 x20
                             (wz 2147483647) (wz 2147483648) x23 x24 (wz NO) x26 x27 x28 x29 x30 x31)
              F (wz COMP_1c0) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 2147483647)
                          (wz 2147483648) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_19c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB RR XR NE NR AR CX CN CA MI K. unfold COMP_19c, COMP_1c0 in *.
    pose proof (munch_refl [(p + 8, p + 16)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. rewrite (land_2p31_small r RR). zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. zstep. rewrite (land_2p31m1_small r RR). zstep. zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small ao AR).
    rewrite NE in *.
    eapply K; eassumption.
  Qed.
End CompWriteOut.

Section CompDeflCall.
   
  Lemma comp_bufK : forall (Q : machine_state -> Prop) (ao : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= ao < 2^31 -> ao <> 0 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz ao) x12 x13 x14 x15 x16 x17 x18 (wz ao) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_1e4) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz ao) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_1c0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros AR AN K. unfold COMP_1c0, COMP_1e4 in *.
    zstep. zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma comp_bufR : forall (Q : machine_state -> Prop) (p OA sz : Z) (c160 c168 c8 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 0 <= OA < 2^64 -> -2^31 <= sz < 2^31 ->
    rw_cells psegsS m (p + 56) [C8 (wz OA)] -> rw_cells psegsS m (p + 40) [C4 (wz sz)] ->
    rw_cells psegsS m (p + 160) [C8 c160] -> rw_cells psegsS m (p + 168) [C4 c168] -> rw_cells psegsS m (p + 8) [C8 c8] ->
    mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 160, p + 168); (p + 168, p + 172); (p + 8, p + 16)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 160) [C8 (wz OA)] -> rw_cells psegsS m' (p + 168) [C4 (wz sz)] ->
       rw_cells psegsS m' (p + 8) [C8 (wz OA)] ->
       rw_cells psegsS m' (p + 56) [C8 (wz OA)] -> rw_cells psegsS m' (p + 40) [C4 (wz sz)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz OA) (wz 0) x12 x13 x14 x15 x16 x17 x18 (wz sz) x20 x21 x22
                             x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_1e4) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_1c0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB OR SR C56 C40 C160 C168 C8 MI K. unfold COMP_1c0, COMP_1e4 in *.
    pose proof (munch_refl [(p + 160, p + 168); (p + 168, p + 172); (p + 8, p + 16)] m) as MU.
    pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. rewrite (sx32_small sz SR).
    do 4 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma comp_dcA : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x9 x12 x13 x14 x15 x16 x17 x18 x11 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_1ec) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_1e0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold COMP_1e0, COMP_1ec in *.
    zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma comp_dcB : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_1ec) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_1e4) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold COMP_1e4, COMP_1ec in *.
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma comp_daC : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-2)) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (-2)) x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_2c4) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-2)) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (-2)) x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_1f0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold COMP_1f0, COMP_2c4 in *.
    zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma comp_daL : forall (Q : machine_state -> Prop) (p rc aob ao2 : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> -2^31 <= rc < 2^31 -> rc <> -2 -> -2^31 <= aob < 2^31 -> -2^31 <= ao2 < 2^31 ->
    aob <> ao2 ->
    rw_cells psegsS m (p + 168) [C4 (wz ao2)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz rc) (wz ao2) x12 x13 x14 x15 x16 x17 x18 (wz aob) (wz (-2))
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_13c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz rc) x11 x12 x13 x14 x15 x16 x17 x18 (wz aob) (wz (-2)) x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_1f0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB RR RN BR AR NE CA K. unfold COMP_1f0, COMP_13c in *.
    zstep.
    first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small ao2 AR). zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma comp_daF : forall (Q : machine_state -> Prop) (p rc ao : Z) (c104 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> -2^31 <= rc < 2^31 -> rc <> -2 -> -2^31 <= ao < 2^31 ->
    rw_cells psegsS m (p + 168) [C4 (wz ao)] -> rw_cells psegsS m (p + 104) [C4 c104] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 104, p + 108)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 104) [C4 (wz 1)] -> rw_cells psegsS m' (p + 168) [C4 (wz ao)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 4) (wz 1) (wz ao) x12 x13 x14 x15 x16 x17 (wz 0) (wz ao)
                             (wz (-2)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_28c) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 4) (wz rc) x11 x12 x13 x14 x15 x16 x17 x18 (wz ao) (wz (-2)) x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_1f0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB RR RN AR CA CR MI K. unfold COMP_1f0, COMP_28c in *.
    pose proof (munch_refl [(p + 104, p + 108)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep.
    first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small ao AR). zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma comp_daN : forall (Q : machine_state -> Prop) (p rc ao fl : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> -2^31 <= rc < 2^31 -> rc <> -2 -> -2^31 <= ao < 2^31 -> 0 <= fl <= 5 -> fl <> 4 ->
    rw_cells psegsS m (p + 168) [C4 (wz ao)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) (wz 4) (wz ao) x12 x13 x14 x15 x16 x17 (wz 0) (wz ao)
                          (wz (-2)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_28c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) (wz rc) x11 x12 x13 x14 x15 x16 x17 x18 (wz ao) (wz (-2)) x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_1f0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB RR RN AR FLR FL4 CA K. unfold COMP_1f0, COMP_28c in *.
    zstep.
    first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small ao AR). zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  

  Lemma comp_dl_after : forall (Q : machine_state -> Prop) (p fl rc aob made : Z) (c104 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> -2^31 <= rc < 2^31 -> -2^31 <= aob < 2^31 -> 0 <= made <= aob -> 0 <= fl <= 5 ->
    rw_cells psegsS m (p + 168) [C4 (wz (aob - made))] -> rw_cells psegsS m (p + 104) [C4 c104] -> mem_inv psegsS m ->
    (rc = -2 ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) (wz (-2)) x11 x12 x13 x14 x15 x16 x17 x18 (wz aob)
                             (wz (-2)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_2c4) fc None m (seg_rom psegsS))) ->
    (rc <> -2 -> made <> 0 ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) (wz rc) (wz (aob - made)) x12 x13 x14 x15 x16 x17 x18
                             (wz aob) (wz (-2)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_13c) fc None m (seg_rom psegsS))) ->
    (rc <> -2 -> made = 0 ->
       forall (m' : word -> option byte) (y10 : word),
         munch [(p + 104, p + 108)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
         (fl = 4 -> rw_cells psegsS m' (p + 104) [C4 (wz 1)]) -> (fl <> 4 -> m' = m) ->
         rw_cells psegsS m' (p + 168) [C4 (wz aob)] ->
         evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) y10 (wz aob) x12 x13 x14 x15 x16 x17 (wz 0) (wz aob)
                               (wz (-2)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F (wz COMP_28c) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz fl) (wz rc) x11 x12 x13 x14 x15 x16 x17 x18 (wz aob) (wz (-2))
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_1f0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB RR AR MR FLR CA CR MI KC KL KO.
    destruct (Z.eq_dec rc (-2)) as [RC|RC].
    - subst rc. apply comp_daC. exact (KC eq_refl).
    - destruct (Z.eq_dec made 0) as [M0|M0].
      + subst made. rewrite Z.sub_0_r in CA.
        pose proof (munch_refl [(p + 104, p + 108)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
        destruct (Z.eq_dec fl 4) as [F4|F4].
        * subst fl. apply (comp_daF _ p rc aob c104 m F fc); [lia| lia| lia| exact RC| lia| exact CA| exact CR| exact MI|].
          intros m' MU' WM' MI' C104' C168'.
          apply (KO RC eq_refl m' (wz 1) MU' WM' MI'); [intros _; exact C104'| intros N; exfalso; exact (N eq_refl)|
                                                       exact C168'].
        * apply (comp_daN _ p rc aob fl m F fc); [lia| lia| lia| exact RC| lia| lia| exact F4| exact CA|].
          apply (KO RC eq_refl m (wz 4) MU WM MI); [intros E; exfalso; exact (F4 E)| intros _; reflexivity| exact CA].
      + apply (comp_daL _ p rc aob (aob - made) m F fc); [lia| lia| lia| exact RC| lia| lia| lia| exact CA|].
        exact (KL RC M0).
  Qed.

   
  Lemma comp_dcall1ec : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR (wz COMP_1f0) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_deflate) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_1ec) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold COMP_1ec, COMP_1f0 in *.
    zstep.
    exact K.
  Qed.
End CompDeflCall.

Definition COMP_24c : Z := (addr! (AddrPS.f_gz_comp + 0x24c)).
Definition COMP_274 : Z := (addr! (AddrPS.f_gz_comp + 0x274)).
Definition COMP_278 : Z := (addr! (AddrPS.f_gz_comp + 0x278)).
Definition COMP_288 : Z := (addr! (AddrPS.f_gz_comp + 0x288)).
Definition COMP_2d4 : Z := (addr! (AddrPS.f_gz_comp + 0x2d4)).
Definition COMP_2d8 : Z := (addr! (AddrPS.f_gz_comp + 0x2d8)).
 
Definition COMP_MSGC : Z := AddrPS.f_gz_comp - 91147.

Section CompWerr.
   
  Lemma comp_weDn : forall (Q : machine_state -> Prop) (E e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= E -> E + 4 <= 2^64 -> -2^31 <= e < 2^31 -> e <> 11 ->
    rw_cells psegsS m E [C4 (wz e)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz E) (wz e) (wz 11) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_274) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz E) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_21c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros E0 EB ER EN CE K. unfold COMP_21c, COMP_274 in *.
    zstep. rewrite (sx32_small e ER). zstep. zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma comp_weDa : forall (Q : machine_state -> Prop) (p E : Z) (c76 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 0 <= E -> E + 4 <= 2^64 -> (E + 4 <= p \/ p + 248 <= E) ->
    rw_cells psegsS m E [C4 (wz 11)] -> rw_cells psegsS m (p + 76) [C4 c76] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 76, p + 80)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' E [C4 (wz 11)] -> rw_cells psegsS m' (p + 76) [C4 (wz 1)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz E) (wz 11) (wz 11) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                             x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_274) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz E) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_21c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB E0 EB SEP CE CG MI K. unfold COMP_21c, COMP_274 in *.
    pose proof (munch_refl [(p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. rewrite (sx32_small 11 ltac:(lia)). zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep. zstep. rewrite (sx32_small 11 ltac:(lia)). zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma comp_weLn : forall (Q : machine_state -> Prop) (E e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= E -> E + 4 <= 2^64 -> -2^31 <= e < 2^31 -> e <> 11 ->
    rw_cells psegsS m E [C4 (wz e)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz e) (wz 11) x12 x13 x14 x15 x16 x17 x18 (wz E) x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_24c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz E) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_238) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros E0 EB ER EN CE K. unfold COMP_238, COMP_24c in *.
    zstep. rewrite (sx32_small e ER). zstep. zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma comp_weLa : forall (Q : machine_state -> Prop) (p E : Z) (c76 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 0 <= E -> E + 4 <= 2^64 -> (E + 4 <= p \/ p + 248 <= E) ->
    rw_cells psegsS m E [C4 (wz 11)] -> rw_cells psegsS m (p + 76) [C4 c76] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 76, p + 80)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' E [C4 (wz 11)] -> rw_cells psegsS m' (p + 76) [C4 (wz 1)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 1) (wz 11) x12 x13 x14 x15 x16 x17 x18 (wz E) x20 x21 x22
                             x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_24c) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz E) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_238) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB E0 EB SEP CE CG MI K. unfold COMP_238, COMP_24c in *.
    pose proof (munch_refl [(p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. rewrite (sx32_small 11 ltac:(lia)). zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma comp_wfN : forall (Q : machine_state -> Prop) (E e fl : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= E -> E + 4 <= 2^64 -> -2^31 <= e < 2^31 -> 0 <= fl <= 5 -> fl <> 4 ->
    rw_cells psegsS m E [C4 (wz e)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz fl) (wz e) x11 x12 x13 x14 x15 x16 x17 x18 (wz E) x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_274) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz fl) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz E) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_24c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros E0 EB ER FLR FL4 CE K. unfold COMP_24c, COMP_274 in *.
    zstep. zstep.
    first [br_t G; try clear G | if_true].
    zstep.
    first [br_t G; try clear G | if_true].
    zstep. rewrite (sx32_small e ER).
    exact K.
  Qed.

   
  Lemma comp_wfR : forall (Q : machine_state -> Prop) (p E e : Z) (c104 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 0 <= E -> E + 4 <= 2^64 -> (E + 4 <= p \/ p + 248 <= E) -> -2^31 <= e < 2^31 ->
    rw_cells psegsS m E [C4 (wz e)] -> rw_cells psegsS m (p + 104) [C4 c104] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 104, p + 108)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' E [C4 (wz e)] -> rw_cells psegsS m' (p + 104) [C4 (wz 1)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 4) (wz e) (wz 1) x12 x13 x14 x15 x16 x17 x18 (wz E) x20 x21
                             x22 x23 (wz 1) x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_274) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 4) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz E) x20 x21 x22 x23
                          (wz 1) x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_24c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB E0 EB SEP ER CE CR MI K. unfold COMP_24c, COMP_274 in *.
    pose proof (munch_refl [(p + 104, p + 108)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep.
    zstep. rewrite (sx32_small e ER).
    eapply K; eassumption.
  Qed.

   
  Lemma comp_wfF : forall (Q : machine_state -> Prop) (p E e rt : Z) (c108 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= p -> p + 248 <= 2^64 -> 0 <= E -> E + 4 <= 2^64 -> (E + 4 <= p \/ p + 248 <= E) -> -2^31 <= e < 2^31 ->
    -2^31 <= rt < 2^31 -> rt <> 1 ->
    rw_cells psegsS m E [C4 (wz e)] -> rw_cells psegsS m (p + 108) [C4 c108] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(p + 108, p + 112)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' E [C4 (wz e)] -> rw_cells psegsS m' (p + 108) [C4 (wz 1)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 4) (wz e) (wz 1) x12 x13 x14 x15 x16 x17 x18 (wz E) x20 x21
                             x22 x23 (wz rt) x25 x26 x27 x28 x29 x30 x31)
              F (wz COMP_274) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 4) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz E) x20 x21 x22 x23
                          (wz rt) x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_24c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB E0 EB SEP ER RR R1 CE CF MI K. unfold COMP_24c, COMP_274 in *.
    pose proof (munch_refl [(p + 108, p + 112)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep.
    first [br_t G; try clear G | if_true].
    zstep.
    first [br_f G; try clear G | if_false].
    zstep. zstep.
    zstep. rewrite (sx32_small e ER).
    eapply K; eassumption.
  Qed.

  

  Lemma comp_se : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-1)) x10 x13 x14 x15 x16 x17 (wz (-1)) x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_288) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_278) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold COMP_278, COMP_288 in *.
    do 4 zstep.
    exact K.
  Qed.

   
  Lemma comp_ecall288 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR (wz COMP_28c) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_gz_error) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_288) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold COMP_288, COMP_28c in *.
    zstep.
    exact K.
  Qed.

   
  Lemma comp_ecall2d4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR (wz COMP_2d8) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_gz_error) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_2d4) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold COMP_2d4, COMP_2d8 in *.
    zstep.
    exact K.
  Qed.

   
  Lemma comp_cg : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz (-1)) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_28c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_2d8) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold COMP_2d8, COMP_28c in *.
    zstep. zstep.
    exact K.
  Qed.

  

  Lemma comp_cp : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-2)) (wz COMP_MSGC) x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_2d4) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_2c4) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold COMP_2c4, COMP_2d4, COMP_MSGC in *.
    do 4 zstep.
    exact K.
  Qed.
End CompWerr.

Section CompEpi.
   
  Lemma comp_epi : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte)
      (r1 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo (SP + -96) -> lo <= SP + -96 ->
    rw_cells psegsS m (SP + -96) [CB 8 j; C8 r25; C8 r24; C8 r23; C8 r22; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    (stk psegsS m lo SP ->
     evt psegsS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x18 x11 x12 x13 x14 x15 x16 x17 r18 r19 r20 r21 r22 r23 r24 r25
                           x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz COMP_28c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold COMP_28c in *.
    do 14 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.
End CompEpi.
