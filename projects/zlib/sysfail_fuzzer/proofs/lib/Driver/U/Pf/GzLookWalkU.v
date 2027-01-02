(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

Definition GL_24 : Z := (addr! (AddrUS.f_gz_look + 0x24)).     
Definition GL_28 : Z := (addr! (AddrUS.f_gz_look + 0x28)).     
Definition GL_44 : Z := (addr! (AddrUS.f_gz_look + 0x44)).     
Definition GL_6c : Z := (addr! (AddrUS.f_gz_look + 0x6c)).     
Definition GL_80 : Z := (addr! (AddrUS.f_gz_look + 0x80)).     
Definition GL_c8 : Z := (addr! (AddrUS.f_gz_look + 0xc8)).     
Definition GL_d0 : Z := (addr! (AddrUS.f_gz_look + 0xd0)).     
Definition GL_16c : Z := (addr! (AddrUS.f_gz_look + 0x16c)).   
Definition GL_184 : Z := (addr! (AddrUS.f_gz_look + 0x184)).   
Definition GL_1bc : Z := (addr! (AddrUS.f_gz_look + 0x1bc)).   

 
Lemma gl_land7 : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.

 
Lemma gl_zx32 : forall a, 0 <= a < 2^32 -> zx32 (wz a) = wz a.
Proof. intros a Ha. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Section GlHead.

  Lemma gl_pro : forall (Q : machine_state -> Prop) (SP lo p size : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 32 ->
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> -2^31 <= size < 2^31 -> (p + 248 <= lo \/ SP <= p) ->
    rw_cells psegsUS m (p + 40) [C4 (wz size)] ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -32, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -32) ->
       rw_cells psegsUS m' (SP + -32) [CB 8 j; C8 x9; C8 x8; C8 x1] ->
       evt psegsUS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz size) x11 x12 x13 x14 x15 x16
                             x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GL_24) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_look) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO P0 PB P8 SR SEP CS K. unfold GL_24 in *.
    pose proof (munch_refl [(SP + -32, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 32%nat ST.
    do 5 zstep.
    zstep. rewrite (gl_land7 p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small size SR).
    zstep. try rewrite (Z.mod_small (p + 136)) by lia.
    eapply K; eassumption.
  Qed.

  Lemma gl_sz0 : forall (Q : machine_state -> Prop) (p want : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= want < 2^31 -> rw_cells psegsUS m (p + 44) [C4 (wz want)] ->
    evt psegsUS Q (MS (mkR (wz GL_d0) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz want) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_tramp_malloc) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_24) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB WR CW K. unfold GL_24, GL_d0 in *.
    zstep. first [br_t G; try clear G | if_true].
    zstep. rewrite (gl_zx32 want ltac:(lia)).
    zstep.
    exact K.
  Qed.

  Lemma gl_szn : forall (Q : machine_state -> Prop) (size : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= size < 2^31 -> size <> 0 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_28) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_24) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros SR SN K. unfold GL_24, GL_28 in *.
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

  

  Lemma gl_28a : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 64) [C4 (wz (-1))] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz (-1)) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_80) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_28) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB C64 K. unfold GL_28, GL_80 in *.
    zstep. rewrite (sx32_small (-1) ltac:(lia)).
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gl_28b : forall (Q : machine_state -> Prop) (p h64 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= h64 < 2^31 -> h64 <> -1 ->
    rw_cells psegsUS m (p + 64) [C4 (wz h64)] -> rw_cells psegsUS m (p + 68) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_80) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_28) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB HR HN C64 C68 K. unfold GL_28, GL_80 in *.
    zstep. rewrite (sx32_small h64 HR).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gl_28c : forall (Q : machine_state -> Prop) (p h64 h68 : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= h64 < 2^31 -> h64 <> -1 -> -2^31 <= h68 < 2^31 -> h68 <> 0 ->
    rw_cells psegsUS m (p + 64) [C4 (wz h64)] -> rw_cells psegsUS m (p + 68) [C4 (wz h68)] ->
    evt psegsUS Q (MS (mkR (wz GL_44) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_avail) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_28) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB HR HN GR GN C64 C68 K. unfold GL_28, GL_44 in *.
    zstep. rewrite (sx32_small h64 HR).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small h68 GR).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma gl_44m1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_6c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_44) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GL_44, GL_6c in *.
    zstep. zstep.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gl_44z : forall (Q : machine_state -> Prop) (p r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -1 -> rw_cells psegsUS m (p + 144) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz (-1)) (wz r) (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_184) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_44) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN CA K. unfold GL_44, GL_184 in *.
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (gl_zx32 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gl_44big : forall (Q : machine_state -> Prop) (p r ain : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -1 -> 3 < ain < 2^31 ->
    rw_cells psegsUS m (p + 144) [C4 (wz ain)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 3) (wz r) (wz ain) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_1bc) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_44) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN AR CA K. unfold GL_44, GL_1bc in *.
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (gl_zx32 ain ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gl_44e0 : forall (Q : machine_state -> Prop) (p r ain : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -1 -> 0 < ain <= 3 ->
    rw_cells psegsUS m (p + 144) [C4 (wz ain)] -> rw_cells psegsUS m (p + 76) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz r) (wz ain) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_1bc) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_44) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN AR CA CE K. unfold GL_44, GL_1bc in *.
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (gl_zx32 ain ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gl_44e1 : forall (Q : machine_state -> Prop) (p r ain eof : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -1 -> 0 < ain <= 3 -> -2^31 <= eof < 2^31 -> eof <> 0 ->
    rw_cells psegsUS m (p + 144) [C4 (wz ain)] -> rw_cells psegsUS m (p + 76) [C4 (wz eof)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz r) (wz ain) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_6c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_44) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN AR ER EN CA CE K. unfold GL_44, GL_6c in *.
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (gl_zx32 ain ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small eof ER).
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    exact K.
  Qed.

   
  Lemma gl_epi6c : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte) (r1 r8 r9 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -32) -> lo <= SP + -32 ->
    rw_cells psegsUS m (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_6c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GL_6c in *.
    do 5 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.

  Lemma gl_16c : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte) (r1 r8 r9 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -32) -> lo <= SP + -32 ->
    rw_cells psegsUS m (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                           x24 x25 x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_16c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GL_16c in *.
    do 6 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.

  Lemma gl_184 : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte) (r1 r8 r9 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -32) -> lo <= SP + -32 ->
    rw_cells psegsUS m (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                           x24 x25 x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_184) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GL_184 in *.
    do 6 zstep.
    release_frame FR ST SP.
    try change z64 with (wz 0).
    exact (K ST).
  Qed.
End GlHead.

Definition GL_98 : Z := (addr! (AddrUS.f_gz_look + 0x98)).     
Definition GL_b4 : Z := (addr! (AddrUS.f_gz_look + 0xb4)).     
Definition GL_1a4 : Z := (addr! (AddrUS.f_gz_look + 0x1a4)).   
Definition GL_128 : Z := (addr! (AddrUS.f_gz_look + 0x128)).   
Definition GL_134 : Z := (addr! (AddrUS.f_gz_look + 0x134)).   
Definition GL_13c : Z := (addr! (AddrUS.f_gz_look + 0x13c)).   
Definition GL_14c : Z := (addr! (AddrUS.f_gz_look + 0x14c)).   
Definition GL_150 : Z := (addr! (AddrUS.f_gz_look + 0x150)).   
Definition GL_158 : Z := (addr! (AddrUS.f_gz_look + 0x158)).   
Definition GL_21c : Z := (addr! (AddrUS.f_gz_look + 0x21c)).   
Definition GL_22c : Z := (addr! (AddrUS.f_gz_look + 0x22c)).   
Definition GL_240 : Z := (addr! (AddrUS.f_gz_look + 0x240)).   
Definition GL_250 : Z := (addr! (AddrUS.f_gz_look + 0x250)).   
Definition GL_268 : Z := (addr! (AddrUS.f_gz_look + 0x268)).   



Section GlReset.

  Lemma gl_80n : forall (Q : machine_state -> Prop) (p h68 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= h68 < 2^31 -> h68 <> 0 -> rw_cells psegsUS m (p + 68) [C4 (wz h68)] ->
    evt psegsUS Q (MS (mkR (wz GL_98) x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz (p + 136)) x11 x12 x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_inflateReset) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_80) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB HR HN C68 K. unfold GL_80, GL_98 in *.
    zstep. rewrite (sx32_small h68 HR).
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

  Lemma gl_80a : forall (Q : machine_state -> Prop) (p ain : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= ain < 2^31 -> ain <> 0 ->
    rw_cells psegsUS m (p + 68) [C4 (wz 0)] -> rw_cells psegsUS m (p + 144) [C4 (wz ain)] ->
    evt psegsUS Q (MS (mkR (wz GL_98) x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz (p + 136)) x11 x12 x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_inflateReset) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_80) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR AN C68 CA K. unfold GL_80, GL_98 in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small ain AR).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

  Lemma gl_80z : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 ->
    rw_cells psegsUS m (p + 68) [C4 (wz 0)] -> rw_cells psegsUS m (p + 144) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR (wz GL_1a4) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_avail) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_80) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB C68 CA K. unfold GL_80, GL_1a4 in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

  Lemma gl_1a4m1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_6c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_1a4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GL_1a4, GL_6c in *.
    zstep. zstep.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gl_1a4n : forall (Q : machine_state -> Prop) (p r ain : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -1 -> -2^31 <= ain < 2^31 -> ain <> 0 ->
    rw_cells psegsUS m (p + 144) [C4 (wz ain)] ->
    evt psegsUS Q (MS (mkR (wz GL_98) x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz (p + 136)) (wz r) x12 x13 x14 x15 x16
                          x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_inflateReset) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_1a4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN AR AN CA K. unfold GL_1a4, GL_98 in *.
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small ain AR).
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

  Lemma gl_1a4z : forall (Q : machine_state -> Prop) (p r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -1 -> rw_cells psegsUS m (p + 144) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz r) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_6c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_1a4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN CA K. unfold GL_1a4, GL_6c in *.
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    exact K.
  Qed.

  Lemma gl_128ok : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GL_28) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GL_128) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GL_128, GL_28 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gl_128f : forall (Q : machine_state -> Prop) (p r outb : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> 0 -> rw_cells psegsUS m (p + 56) [C8 (wz outb)] ->
    evt psegsUS Q (MS (mkR (wz GL_134) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz outb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_free) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_128) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN CO K. unfold GL_128, GL_134 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

  Lemma gl_134 : forall (Q : machine_state -> Prop) (p inb : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 48) [C8 (wz inb)] ->
    evt psegsUS Q (MS (mkR (wz GL_13c) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz inb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_free) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_134) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CI K. unfold GL_134, GL_13c in *.
    zstep. zstep.
    exact K.
  Qed.

  Lemma gl_13c : forall (Q : machine_state -> Prop) (p : Z) (w40 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> mem_inv psegsUS m -> rw_cells psegsUS m (p + 40) [C4 w40] ->
    (forall (m' : word -> option byte),
       munch [(p + 40, p + 44)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 40) [C4 (wz 0)] ->
       evt psegsUS Q (MS (mkR (wz GL_16c) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-4)) (wz AddrUS.a_gz_look_2) x13 x14 x15
                             x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_gz_error) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_13c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB MI C40 K. unfold GL_13c, GL_16c in *.
    pose proof (munch_refl [(p + 40, p + 44)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep.
    do 6 zstep.
    eapply K; eassumption.
  Qed.

  Lemma gl_14c : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evt psegsUS Q (MS (mkR (wz GL_150) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_free) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GL_14c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GL_14c, GL_150 in *.
    zstep.
    exact K.
  Qed.

  Lemma gl_150 : forall (Q : machine_state -> Prop) (p inb : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 48) [C8 (wz inb)] ->
    evt psegsUS Q (MS (mkR (wz GL_158) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz inb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_free) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_150) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CI K. unfold GL_150, GL_158 in *.
    zstep. zstep.
    exact K.
  Qed.

  Lemma gl_158 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evt psegsUS Q (MS (mkR (wz GL_16c) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-4)) (wz AddrUS.a_gz_look_2) x13 x14 x15
                          x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_158) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GL_158, GL_16c in *.
    do 5 zstep.
    exact K.
  Qed.

  Lemma gl_21c : forall (Q : machine_state -> Prop) (p : Z) (w64 w72 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> mem_inv psegsUS m -> rw_cells psegsUS m (p + 64) [C8 w64] ->
    rw_cells psegsUS m (p + 72) [C4 w72] ->
    (forall (m' : word -> option byte),
       munch [(p + 64, p + 72); (p + 72, p + 76)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 64) [C8 (wz 0)] -> rw_cells psegsUS m' (p + 72) [C4 (wz 2)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz 2) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                             x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GL_22c) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_21c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB MI C64 C72 K. unfold GL_21c, GL_22c in *.
    pose proof (munch_refl [(p + 64, p + 72); (p + 72, p + 76)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    do 4 zstep.
    try change z64 with (wz 0).
    eapply K; eassumption.
  Qed.

  Lemma gl_240 : forall (Q : machine_state -> Prop) (p ain outb ni : Z) (w8 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 56) [C8 (wz outb)] -> rw_cells psegsUS m (p + 136) [C8 (wz ni)] ->
    rw_cells psegsUS m (p + 8) [C8 w8] ->
    (forall (m' : word -> option byte),
       munch [(p + 8, p + 16)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 8) [C8 (wz outb)] ->
       evt psegsUS Q (MS (mkR (wz GL_250) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz outb) (wz ni) (wz ain) x13 x14 x15 x16 x17 x18
                             x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_memcpy) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 (wz ain) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_240) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB MI CO CN C8 K. unfold GL_240, GL_250 in *.
    pose proof (munch_refl [(p + 8, p + 16)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    do 4 zstep.
    eapply K; eassumption.
  Qed.

  Lemma gl_250 : forall (Q : machine_state -> Prop) (p ain : Z) (w0 w72 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= ain < 2^31 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 144) [C4 (wz ain)] -> rw_cells psegsUS m (p + 72) [C4 w72] -> rw_cells psegsUS m p [C4 w0] ->
    (forall (m' : word -> option byte),
       munch [(p + 72, p + 76); (p, p + 4); (p + 144, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 72) [C4 (wz 1)] -> rw_cells psegsUS m' p [C4 (wz ain)] ->
       rw_cells psegsUS m' (p + 144) [C4 (wz 0)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz ain) (wz 1) x13 x14 x15 x16 x17 x18 x19 x20 x21
                             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GL_268) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_250) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR MI CA C72 C0 K. unfold GL_250, GL_268 in *.
    pose proof (munch_refl [(p + 72, p + 76); (p, p + 4); (p + 144, p + 148)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep.
    zstep. rewrite (sx32_small ain AR).
    do 4 zstep.
    try change z64 with (wz 0).
    eapply K; eassumption.
  Qed.

   
  Lemma gl_epib4 : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte) (r1 r8 r9 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -32) -> lo <= SP + -32 ->
    rw_cells psegsUS m (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_b4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GL_b4 in *.
    do 5 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.

  Lemma gl_epi22c : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte) (r1 r8 r9 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -32) -> lo <= SP + -32 ->
    rw_cells psegsUS m (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_22c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GL_22c in *.
    do 5 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.

  Lemma gl_epi268 : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte) (r1 r8 r9 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -32) -> lo <= SP + -32 ->
    rw_cells psegsUS m (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_268) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GL_268 in *.
    do 5 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.
End GlReset.

Definition GL_e4 : Z := (addr! (AddrUS.f_gz_look + 0xe4)).     

 
Lemma gl_shl33 : forall w, 0 <= w < 2^30 -> Z.shiftr (Z.shiftl w 33 mod 18446744073709551616) 32 = 2 * w.
Proof.
  intros w W. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 33) with 8589934592.
  rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 32) with 4294967296.
  replace (w * 8589934592) with ((2 * w) * 4294967296) by ring. rewrite Z.div_mul by lia. reflexivity.
Qed.

 
Lemma gl_sltiu_ne : forall h, -2^31 <= h < 2^31 -> h <> -1 -> (h mod 18446744073709551616 <? 18446744073709551615) = true.
Proof. intros h H N. apply Z.ltb_lt. Z.div_mod_to_equations. lia. Qed.



Section GlAlloc.

  Lemma gl_d0 : forall (Q : machine_state -> Prop) (p want inb : Z) (w48 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= want < 2^30 -> 0 <= inb < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 44) [C4 (wz want)] -> rw_cells psegsUS m (p + 48) [C8 w48] ->
    (forall (m' : word -> option byte),
       munch [(p + 48, p + 56)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 48) [C8 (wz inb)] ->
       evt psegsUS Q (MS (mkR (wz GL_e4) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz (2 * want)) (wz want) x12 x13 x14 x15 x16 x17 x18
                             x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_tramp_malloc) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz inb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_d0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB WR IR MI CW C48 K. unfold GL_d0, GL_e4 in *.
    pose proof (munch_refl [(p + 48, p + 56)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small want ltac:(lia)).
    zstep.
    zstep. zstep.
    try rewrite (Z.mod_small want 18446744073709551616) by lia.
    rewrite (gl_shl33 want WR).
    zstep.
    eapply K; eassumption.
  Qed.

  Lemma gl_98n : forall (Q : machine_state -> Prop) (p h68 : Z) (w64 w72 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= h68 < 2^31 -> h68 <> -1 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 64) [C4 w64] -> rw_cells psegsUS m (p + 68) [C4 (wz h68)] ->
    rw_cells psegsUS m (p + 72) [C4 w72] ->
    (forall (m' : word -> option byte),
       munch [(p + 64, p + 68); (p + 68, p + 72); (p + 72, p + 76)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 64) [C4 (wz 0)] -> rw_cells psegsUS m' (p + 68) [C4 (wz 1)] ->
       rw_cells psegsUS m' (p + 72) [C4 (wz 2)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz 1) (wz 2) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                             x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GL_b4) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_98) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB HR HN MI C64 C68 C72 K. unfold GL_98, GL_b4 in *.
    pose proof (munch_refl [(p + 64, p + 68); (p + 68, p + 72); (p + 72, p + 76)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep.
    zstep. rewrite (sx32_small h68 HR).
    zstep.
    zstep. rewrite (gl_sltiu_ne h68 HR HN). cbn [Z.b2z].
    zstep. zstep. zstep.
    try change z64 with (wz 0).
    eapply K; eassumption.
  Qed.

  Lemma gl_98m : forall (Q : machine_state -> Prop) (p : Z) (w64 w72 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 64) [C4 w64] -> rw_cells psegsUS m (p + 68) [C4 (wz (-1))] ->
    rw_cells psegsUS m (p + 72) [C4 w72] ->
    (forall (m' : word -> option byte),
       munch [(p + 64, p + 68); (p + 68, p + 72); (p + 72, p + 76)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 64) [C4 (wz 0)] -> rw_cells psegsUS m' (p + 68) [C4 (wz 0)] ->
       rw_cells psegsUS m' (p + 72) [C4 (wz 2)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz 0) (wz 2) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                             x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GL_b4) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_98) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB MI C64 C68 C72 K. unfold GL_98, GL_b4 in *.
    pose proof (munch_refl [(p + 64, p + 68); (p + 68, p + 72); (p + 72, p + 76)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep.
    zstep. rewrite (sx32_small (-1) ltac:(lia)).
    zstep.
    zstep. try (replace ((-1) mod 18446744073709551616 <? 18446744073709551615) with false by reflexivity). cbn [Z.b2z].
    zstep. zstep. zstep.
    try change z64 with (wz 0).
    eapply K; eassumption.
  Qed.

  Lemma gl_e4i0 : forall (Q : machine_state -> Prop) (p outb : Z) (w56 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= outb < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 48) [C8 (wz 0)] -> rw_cells psegsUS m (p + 56) [C8 w56] ->
    (forall (m' : word -> option byte),
       munch [(p + 56, p + 64)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 56) [C8 (wz outb)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz outb) (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                             x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GL_14c) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz outb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_e4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB OR MI C48 C56 K. unfold GL_e4, GL_14c in *.
    pose proof (munch_refl [(p + 56, p + 64)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep.
    zstep. first [br_t G; try clear G | if_true].
    eapply K; eassumption.
  Qed.

  Lemma gl_e4o0 : forall (Q : machine_state -> Prop) (p inb : Z) (w56 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < inb < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 48) [C8 (wz inb)] -> rw_cells psegsUS m (p + 56) [C8 w56] ->
    (forall (m' : word -> option byte),
       munch [(p + 56, p + 64)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 56) [C8 (wz 0)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz inb) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                             x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GL_14c) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_e4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB IR MI C48 C56 K. unfold GL_e4, GL_14c in *.
    pose proof (munch_refl [(p + 56, p + 64)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_t G; try clear G | if_true].
    try change z64 with (wz 0).
    eapply K; eassumption.
  Qed.

  Lemma gl_e4ok : forall (Q : machine_state -> Prop) (p want inb outb : Z) (w40 w56 w136 w144 w200 w208 w216 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= want < 2^31 -> 0 < inb < 2^64 -> 0 < outb < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 44) [C4 (wz want)] -> rw_cells psegsUS m (p + 48) [C8 (wz inb)] ->
    rw_cells psegsUS m (p + 56) [C8 w56] -> rw_cells psegsUS m (p + 136) [C8 w136] ->
    rw_cells psegsUS m (p + 144) [C4 w144] -> rw_cells psegsUS m (p + 200) [C8 w200] ->
    rw_cells psegsUS m (p + 208) [C8 w208] -> rw_cells psegsUS m (p + 40) [C4 w40] ->
    rw_cells psegsUS m (p + 216) [C8 w216] ->
    (forall (m' : word -> option byte),
       munch [(p + 56, p + 64); (p + 136, p + 144); (p + 144, p + 148); (p + 200, p + 208); (p + 208, p + 216);
              (p + 40, p + 44); (p + 216, p + 224)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 56) [C8 (wz outb)] -> rw_cells psegsUS m' (p + 136) [C8 (wz 0)] ->
       rw_cells psegsUS m' (p + 144) [C4 (wz 0)] -> rw_cells psegsUS m' (p + 200) [C8 (wz 0)] ->
       rw_cells psegsUS m' (p + 208) [C8 (wz 0)] -> rw_cells psegsUS m' (p + 40) [C4 (wz want)] ->
       rw_cells psegsUS m' (p + 216) [C8 (wz 0)] ->
       evt psegsUS Q (MS (mkR (wz GL_128) x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz (p + 136)) (wz 31)
                             (wz AddrUS.a_gz_look_1) (wz 112) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                             x29 x30 x31)
              F (wz AddrUS.f_inflateInit2_) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz outb) (wz inb) (wz 0) (wz 0) x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_e4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB WR IR OR MI C44 C48 C56 C136 C144 C200 C208 C40 C216 K. unfold GL_e4, GL_128 in *.
    pose proof (munch_refl [(p + 56, p + 64); (p + 136, p + 144); (p + 144, p + 148); (p + 200, p + 208);
                            (p + 208, p + 216); (p + 40, p + 44); (p + 216, p + 224)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small want ltac:(lia)).
    do 6 zstep.
    do 6 zstep.
    try change z64 with (wz 0).
    eapply K; eassumption.
  Qed.
End GlAlloc.



 
Lemma gl_u8 : forall c, 0 <= c < 256 -> bv_unsigned (Z_to_bv 8 c) = c.
Proof.
  intros c C. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. lia.
Qed.

Section GlHeader.

  Lemma gl_1bcs : forall (Q : machine_state -> Prop) (ain : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < ain < 4 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 (wz ain) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_240) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz ain) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_1bc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros AR K. unfold GL_1bc, GL_240 in *.
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gl_mb0 : forall (Q : machine_state -> Prop) (p ain ni c0 : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 4 <= ain < 2^31 -> 0 < ni -> ni + 4 <= 2^64 -> 0 <= c0 < 256 -> c0 <> 31 ->
    rw_cells psegsUS m (p + 136) [C8 (wz ni)] -> rw_cells psegsUS m ni [CB 1 [Z_to_bv 8 c0]] ->
    (forall y10 y11 y13 : word,
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) y10 y11 (wz ain) y13 x14 x15 x16 x17 x18 x19 x20
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GL_240) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) x10 x11 (wz ain) x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_1bc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR N0 NB CR CN C136 CB0 K. unfold GL_1bc, GL_240 in *.
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. cbv beta. rewrite (gl_u8 c0 CR).
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    eapply K.
  Qed.

  Lemma gl_mb1 : forall (Q : machine_state -> Prop) (p ain ni c0 c1 c2 c3 : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 4 <= ain < 2^31 -> 0 < ni -> ni + 4 <= 2^64 ->
    0 <= c0 < 256 -> 0 <= c1 < 256 -> 0 <= c2 < 256 -> 0 <= c3 < 256 -> c0 = 31 -> c1 <> 139 ->
    rw_cells psegsUS m (p + 136) [C8 (wz ni)] ->
    rw_cells psegsUS m ni [CB 1 [Z_to_bv 8 c0]; CB 1 [Z_to_bv 8 c1]; CB 1 [Z_to_bv 8 c2]; CB 1 [Z_to_bv 8 c3]] ->
    (forall y10 y11 y13 : word,
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) y10 y11 (wz ain) y13 x14 x15 x16 x17 x18 x19 x20
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GL_240) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) x10 x11 (wz ain) x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_1bc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR N0 NB R0 R1 R2 R3 E0 N1 C136 CBS K. unfold GL_1bc, GL_240 in *. subst c0.
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. cbv beta. rewrite (gl_u8 31 ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. cbv beta. rewrite (gl_u8 c1 R1).
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    eapply K.
  Qed.

  Lemma gl_mb2 : forall (Q : machine_state -> Prop) (p ain ni c0 c1 c2 c3 : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 4 <= ain < 2^31 -> 0 < ni -> ni + 4 <= 2^64 ->
    0 <= c0 < 256 -> 0 <= c1 < 256 -> 0 <= c2 < 256 -> 0 <= c3 < 256 -> c0 = 31 -> c1 = 139 -> c2 <> 8 ->
    rw_cells psegsUS m (p + 136) [C8 (wz ni)] ->
    rw_cells psegsUS m ni [CB 1 [Z_to_bv 8 c0]; CB 1 [Z_to_bv 8 c1]; CB 1 [Z_to_bv 8 c2]; CB 1 [Z_to_bv 8 c3]] ->
    (forall y10 y11 y13 : word,
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) y10 y11 (wz ain) y13 x14 x15 x16 x17 x18 x19 x20
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GL_240) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) x10 x11 (wz ain) x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_1bc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR N0 NB R0 R1 R2 R3 E0 E1 N2 C136 CBS K. unfold GL_1bc, GL_240 in *. subst c0 c1.
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. cbv beta. rewrite (gl_u8 31 ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. cbv beta. rewrite (gl_u8 139 ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. cbv beta. rewrite (gl_u8 c2 R2).
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    eapply K.
  Qed.

  Lemma gl_mb3 : forall (Q : machine_state -> Prop) (p ain ni c0 c1 c2 c3 : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 4 <= ain < 2^31 -> 0 < ni -> ni + 4 <= 2^64 ->
    0 <= c0 < 256 -> 0 <= c1 < 256 -> 0 <= c2 < 256 -> 0 <= c3 < 256 -> c0 = 31 -> c1 = 139 -> c2 = 8 -> 31 < c3 ->
    rw_cells psegsUS m (p + 136) [C8 (wz ni)] ->
    rw_cells psegsUS m ni [CB 1 [Z_to_bv 8 c0]; CB 1 [Z_to_bv 8 c1]; CB 1 [Z_to_bv 8 c2]; CB 1 [Z_to_bv 8 c3]] ->
    (forall y10 y11 y13 : word,
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) y10 y11 (wz ain) y13 x14 x15 x16 x17 x18 x19 x20
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GL_240) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) x10 x11 (wz ain) x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_1bc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR N0 NB R0 R1 R2 R3 E0 E1 E2 G3 C136 CBS K. unfold GL_1bc, GL_240 in *.
    subst c0 c1 c2.
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. cbv beta. rewrite (gl_u8 31 ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. cbv beta. rewrite (gl_u8 139 ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. cbv beta. rewrite (gl_u8 8 ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. cbv beta. rewrite (gl_u8 c3 R3).
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    eapply K.
  Qed.

  Lemma gl_mok : forall (Q : machine_state -> Prop) (p ain ni c0 c1 c2 c3 : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 4 <= ain < 2^31 -> 0 < ni -> ni + 4 <= 2^64 ->
    0 <= c0 < 256 -> 0 <= c1 < 256 -> 0 <= c2 < 256 -> 0 <= c3 < 256 -> c0 = 31 -> c1 = 139 -> c2 = 8 -> c3 <= 31 ->
    rw_cells psegsUS m (p + 136) [C8 (wz ni)] ->
    rw_cells psegsUS m ni [CB 1 [Z_to_bv 8 c0]; CB 1 [Z_to_bv 8 c1]; CB 1 [Z_to_bv 8 c2]; CB 1 [Z_to_bv 8 c3]] ->
    (forall y11 y13 : word,
       evt psegsUS Q (MS (mkR (wz GL_21c) x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz (p + 136)) y11 (wz ain) y13 x14 x15
                             x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_inflateReset) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) x10 x11 (wz ain) x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GL_1bc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR N0 NB R0 R1 R2 R3 E0 E1 E2 L3 C136 CBS K. unfold GL_1bc, GL_21c in *.
    subst c0 c1 c2.
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. cbv beta. rewrite (gl_u8 31 ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. cbv beta. rewrite (gl_u8 139 ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. cbv beta. rewrite (gl_u8 8 ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. cbv beta. rewrite (gl_u8 c3 R3).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    eapply K.
  Qed.
End GlHeader.
