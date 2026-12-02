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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import ChecksumWalkAU.
Definition entry : Z := addr! (AddrAUS.f_dsl_step + 0x2af4).
Definition stage_ret : Z := addr! (AddrAUS.f_dsl_step + 0x2b14).
Lemma entry_arm : entry = SAU_ARM_ENTRY 26.
Proof. reflexivity. Qed.

Section Control.
  Context {rc : runConstT}.
  Lemma entry_stage : forall (Q : machine_state -> Prop) (RNG : footprint) (vA D : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    0 <= D < 2^64 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz D)] -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (D = 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz D) x12 x13 x14 x15 x16 x17
                                   x18 x19 x20 x21 x22 x23 (wz ChecksumWalkAU.sc_page) x25 x26 (wz vA) x28 x29 x30 x31)
                              FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (D <> 0 ->
       evtF psegsAUS RNG Q (MS (mkR (wz stage_ret) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz D) (wz 8192) (wz 1)
                                   x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz ChecksumWalkAU.sc_page) x25 x26 (wz vA) x28 x29 x30 x31)
                              FR (wz AddrAUS.f_stage_bytes) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                           FR (wz entry) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros DR MI SC RIMG KS KC.
    unfold entry, stage_ret, SAU_DEPI in *.
    
    zstep. zstep. zstep.
    destruct (Z.eq_dec D 0) as [DZ|DNZ].
    - subst D. brF_f B0. try clear B0.
      
      zstep. exact (KS eq_refl).
    - brF_t B0. try clear B0.
      
      zstep. zstep. zstep. zstep. exact (KC DNZ).
  Qed.
  Lemma stage_bounded : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (S1 n vA : Z)
    (w16 w24 w32 w40 w48 w56 w64 w72 w80 w88 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88] -> rng RNG (S1 + 16) 80 ->
    (forall m', munch [(S1 + 16, S1 + 96)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80; C8 (wz vA)] ->
     evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2b28))) x2 x3 x4 x5 x6 x7 x8 (wz S1)
           (wz vA) (wz n) x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 (wz n) x26 (wz vA) x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_bounded) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
           (wz n) x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2b14))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros SL SH SA MI FW RF K.
    pose proof (munch_refl [(S1 + 16, S1 + 96)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 5 zstep. rnf26 m S1. eapply K; [exact MU1|exact WM1|exact MI1|exact FR1].
  Qed.
  Lemma finish : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2d6c))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SAU_DEPI in *. do 2 zstep. exact K.
  Qed.
End Control.
