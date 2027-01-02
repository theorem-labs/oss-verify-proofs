(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Ltac rnf26 m S1 :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAUS m mx |- _ => rename H into WM1 end | idtac "noWM"];
    first [lazymatch goal with H : rw_cells psegsAUS mx (S1 + 16) _ |- _ => rename H into FR1 end | idtac "noFR"]
  end.

Definition sc_page : Z := addr! (AddrAUS.d_sc_in - 104).
Section Checksum.
  Context {rc : runConstT}.

  Lemma call_1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2b3c))) x2 x3 x4 x5 x6 x7 x8 x9
             (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17 x18 x19
             x20 x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_adler32) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2b28))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K.
    do 5 zstep.
    exact K.
  Qed.

  Lemma call_2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (D n : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x28 x29 x30 x31 : word),
    0 <= D < 2^64 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz D)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 <= n <= 8192 ->
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2b4c))) x2 x3 x4 x5 x6 x7 x8 x9
             x10 (wz D) (wz n) x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 (wz n) (wz sc_page) (wz n) x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_adler32) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 (wz sc_page) (wz n) x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2b3c))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros DR MI SC RI NR K.
    unfold sc_page in *.
    do 2 zstep.
    try replace (bv_swrap 32 (n + 0)) with n by (rewrite Z.add_0_r, swrap32_id by lia; reflexivity).
    try replace (bv_swrap 32 n) with n by (rewrite swrap32_id by lia; reflexivity).
    do 2 zstep.
    exact K.
  Qed.

  Lemma call_3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (S1 : Z)
    (w16 w24 w32 w40 w48 w56 w64 w72 w80 w88 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 ->
    S1 + 224 <= 2^47 ->
    S1 mod 8 = 0 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88] ->
    rng RNG (S1 + 16) 80 ->
    (forall m', munch [(S1 + 16, S1 + 96)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 x10; C8 w88] ->
     evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2b60))) x2 x3 x4 x5 x6 x7 x8 (wz S1)
             (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_adler32_z) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2b4c))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros SL SH SA MI FW RF K.
    pose proof (munch_refl [(S1 + 16, S1 + 96)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 5 zstep.
    rnf26 m S1. eapply K; [exact MU1|exact WM1|exact MI1|exact FR1].
  Qed.

  Lemma call_4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (D : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= D < 2^64 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz D)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2b6c))) x2 x3 x4 x5 x6 x7 x8 x9
             x10 (wz D) x25 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 (wz sc_page) x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_adler32_z) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 (wz sc_page) x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2b60))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros DR MI SC RI K.
    unfold sc_page in *.
    do 3 zstep.
    exact K.
  Qed.

  Lemma call_5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (S1 : Z)
    (w16 w24 w32 w40 w48 w56 w64 w72 w80 w88 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 ->
    S1 + 224 <= 2^47 ->
    S1 mod 8 = 0 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88] ->
    rng RNG (S1 + 16) 80 ->
    (forall m', munch [(S1 + 16, S1 + 96)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 x10; C8 w80; C8 w88] ->
     evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2b80))) x2 x3 x4 x5 x6 x7 x8 (wz S1)
             (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_crc32) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2b6c))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros SL SH SA MI FW RF K.
    pose proof (munch_refl [(S1 + 16, S1 + 96)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 5 zstep.
    rnf26 m S1. eapply K; [exact MU1|exact WM1|exact MI1|exact FR1].
  Qed.

  Lemma call_6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (D : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= D < 2^64 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz D)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2b8c))) x2 x3 x4 x5 x6 x7 x8 x9
             x10 (wz D) x23 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 (wz sc_page) x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_crc32) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 (wz sc_page) x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2b80))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros DR MI SC RI K.
    unfold sc_page in *.
    do 3 zstep.
    exact K.
  Qed.

  Lemma call_7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (S1 : Z)
    (w16 w24 w32 w40 w48 w56 w64 w72 w80 w88 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 ->
    S1 + 224 <= 2^47 ->
    S1 mod 8 = 0 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88] ->
    rng RNG (S1 + 16) 80 ->
    (forall m', munch [(S1 + 16, S1 + 96)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 x10; C8 w72; C8 w80; C8 w88] ->
     evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2ba0))) x2 x3 x4 x5 x6 x7 x8 (wz S1)
             (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_crc32_z) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2b8c))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros SL SH SA MI FW RF K.
    pose proof (munch_refl [(S1 + 16, S1 + 96)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 5 zstep.
    rnf26 m S1. eapply K; [exact MU1|exact WM1|exact MI1|exact FR1].
  Qed.

  Lemma call_8 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (D : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= D < 2^64 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz D)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2bac))) x2 x3 x4 x5 x6 x7 x8 x9
             x10 (wz D) x25 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 (wz sc_page) x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_crc32_z) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 (wz sc_page) x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2ba0))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros DR MI SC RI K.
    unfold sc_page in *.
    do 3 zstep.
    exact K.
  Qed.

  Lemma call_9 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (S1 : Z)
    (w16 w24 w32 w40 w48 w56 w64 w72 w80 w88 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 ->
    S1 + 224 <= 2^47 ->
    S1 mod 8 = 0 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88] ->
    rng RNG (S1 + 16) 80 ->
    (forall m', munch [(S1 + 16, S1 + 96)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 x10; C8 w64; C8 w72; C8 w80; C8 w88] ->
     evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2bc0))) x2 x3 x4 x5 x6 x7 x8 (wz S1)
             (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_adler32) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2bac))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros SL SH SA MI FW RF K.
    pose proof (munch_refl [(S1 + 16, S1 + 96)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 5 zstep.
    rnf26 m S1. eapply K; [exact MU1|exact WM1|exact MI1|exact FR1].
  Qed.

  Lemma call_10 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (D : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= D < 2^64 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz D)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2bcc))) x2 x3 x4 x5 x6 x7 x8 x9
             x10 (wz D) x22 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 (wz sc_page) x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_adler32) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 (wz sc_page) x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2bc0))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros DR MI SC RI K.
    unfold sc_page in *.
    do 3 zstep.
    exact K.
  Qed.

  Lemma call_11 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2be0))) x2 x3 x4 x5 x6 x7 x8 x9
             (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_adler32) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2bcc))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K.
    do 5 zstep.
    exact K.
  Qed.

  Lemma call_12 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (D n cut : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x26 x27 x28 x29 x30 x31 : word),
    0 <= D < 2^64 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz D)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < D ->
    D + n < 2^47 ->
    0 <= cut <= n ->
    n <= 8192 ->
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2c0c))) x2 x3 x4 x5 x6 x7 x8 x9
             x10 (wz (cut + D)) (wz (n - cut)) (wz 0) x14 x15 x16 x17 x18 x19
             x20 x21 (wz cut) x23 (wz sc_page) (wz n) x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_adler32) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 (wz cut) x23 (wz sc_page) (wz n) x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2be0))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros DR MI SC RI DP DH CN NH K.
    unfold sc_page in *.
    do 3 zstep.
    brF_t Good; clear Good.
    zstep.
    try replace (0 <? D) with true by (symmetry; apply Z.ltb_lt; lia).
    try replace (cut + D <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    zstep.
    try replace (0 <? D) with true by (symmetry; apply Z.ltb_lt; lia).
    try replace (cut + D <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    do 2 zstep.
    match goal with |- evtF _ _ _ (MS _ _ (if ?b then ?t else ?f) _ _ _ _) => change (if b then t else f) with t end.
    zstep.
    try replace (n + - cut) with (n - cut) by lia.
    try replace (bv_swrap 32 (n - cut)) with (n - cut) by (rewrite swrap32_id by lia; reflexivity).
    zstep.
    exact K.
  Qed.

  Lemma call_13 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2c20))) x2 x3 x4 x5 x6 x7 x8 x9
             (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x10 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_crc32) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2c0c))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K.
    do 5 zstep.
    exact K.
  Qed.

  Lemma call_14 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (D : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= D < 2^64 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz D)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2c2c))) x2 x3 x4 x5 x6 x7 x8 x9
             x10 (wz D) x22 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 (wz sc_page) x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_crc32) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 (wz sc_page) x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2c20))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros DR MI SC RI K.
    unfold sc_page in *.
    do 3 zstep.
    exact K.
  Qed.

  Lemma call_15 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2c40))) x2 x3 x4 x5 x6 x7 x8 x9
             (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17 x18 x19
             x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_crc32) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2c2c))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K.
    do 5 zstep.
    exact K.
  Qed.

  Lemma call_16 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (D n cut : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x26 x27 x28 x29 x30 x31 : word),
    0 <= D < 2^64 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz D)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < D ->
    D + n < 2^47 ->
    0 <= cut <= n ->
    n <= 8192 ->
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2c70))) x2 x3 x4 x5 x6 x7 x8 x9
             x10 (wz (cut + D)) (wz (n - cut)) (wz 0) x14 x15 x16 x17 x18 x19
             x20 x21 (wz cut) x23 (wz (n - cut)) (wz n) x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_crc32) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 (wz cut) x23 (wz sc_page) (wz n) x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2c40))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros DR MI SC RI DP DH CN NH K.
    unfold sc_page in *.
    do 3 zstep.
    brF_t Good; clear Good.
    zstep.
    try replace (0 <? D) with true by (symmetry; apply Z.ltb_lt; lia).
    try replace (cut + D <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    zstep.
    try replace (0 <? D) with true by (symmetry; apply Z.ltb_lt; lia).
    try replace (cut + D <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    do 2 zstep.
    match goal with |- evtF _ _ _ (MS _ _ (if ?b then ?t else ?f) _ _ _ _) => change (if b then t else f) with t end.
    zstep.
    try replace (n + - cut) with (n - cut) by lia.
    try replace (bv_swrap 32 (n - cut)) with (n - cut) by (rewrite swrap32_id by lia; reflexivity).
    zstep.
    try replace (bv_swrap 32 (n - cut + 0)) with (n - cut) by (rewrite Z.add_0_r, swrap32_id by lia; reflexivity).
    try replace (bv_swrap 32 (n - cut)) with (n - cut) by (rewrite swrap32_id by lia; reflexivity).
    zstep.
    exact K.
  Qed.

  Lemma call_17 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2c84))) x2 x3 x4 x5 x6 x7 x8 x9
             x23 x26 x24 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x10 x28 x29 x30 x31) FR (wz AddrAUS.f_adler32_combine) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2c70))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K.
    do 5 zstep.
    exact K.
  Qed.

  Lemma call_18 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (S1 : Z)
    (w16 w24 w32 w40 w48 w56 w64 w72 w80 w88 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 ->
    S1 + 224 <= 2^47 ->
    S1 mod 8 = 0 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88] ->
    rng RNG (S1 + 16) 80 ->
    (forall m', munch [(S1 + 16, S1 + 96)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (S1 + 16) [C8 x10; C8 w24; C8 w32; C8 w40; C8 x26; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88] ->
     evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2ca0))) x2 x3 x4 x5 x6 x7 x8 (wz S1)
             x21 x27 x24 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x21 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_crc32_combine) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2c84))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros SL SH SA MI FW RF K.
    pose proof (munch_refl [(S1 + 16, S1 + 96)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 7 zstep.
    rnf26 m S1. eapply K; [exact MU1|exact WM1|exact MI1|exact FR1].
  Qed.

  Lemma call_19 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (S1 : Z)
    (w16 w24 w32 w40 w48 w56 w64 w72 w80 w88 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 ->
    S1 + 224 <= 2^47 ->
    S1 mod 8 = 0 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88] ->
    rng RNG (S1 + 16) 80 ->
    (forall m', munch [(S1 + 16, S1 + 96)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (S1 + 16) [C8 w16; C8 w24; C8 x10; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88] ->
     evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2cb0))) x2 x3 x4 x5 x6 x7 x8 (wz S1)
             x24 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_crc32_combine_gen) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2ca0))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros SL SH SA MI FW RF K.
    pose proof (munch_refl [(S1 + 16, S1 + 96)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 4 zstep.
    rnf26 m S1. eapply K; [exact MU1|exact WM1|exact MI1|exact FR1].
  Qed.

  Lemma call_20 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (S1 : Z)
    (w16 w24 w32 w40 w48 w56 w64 w72 w80 w88 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 ->
    S1 + 224 <= 2^47 ->
    S1 mod 8 = 0 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88] ->
    rng RNG (S1 + 16) 80 ->
    (forall m', munch [(S1 + 16, S1 + 96)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 x10; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88] ->
     evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2cc4))) x2 x3 x4 x5 x6 x7 x8 (wz S1)
             x26 x27 x10 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_crc32_combine_op) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
             x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2cb0))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros SL SH SA MI FW RF K.
    pose proof (munch_refl [(S1 + 16, S1 + 96)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 5 zstep.
    rnf26 m S1. eapply K; [exact MU1|exact WM1|exact MI1|exact FR1].
  Qed.
End Checksum.
