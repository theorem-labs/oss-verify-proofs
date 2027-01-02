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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Lemma entry : SAU_ARM_ENTRY 45=(addr! (AddrAUS.f_dsl_step+0x24f0)). Proof. reflexivity. Qed.
Lemma lookup {rc:runConstT} (Q:machine_state->Prop)(RNG:footprint)  (m:mem)(FR:bvmap 5 word)(fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9
  x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word)  :
evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x2500))) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz 5) (wz 0) x13 x14 x15 x16
  x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)) ->
evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
  x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x24f0))) fc None m (seg_rom psegsAUS)).
Proof. intros  K. do 4 zstep. exact K. Qed.
Lemma stage {rc:runConstT} (Q:machine_state->Prop)(RNG:footprint)  (m:mem)(FR:bvmap 5 word)(fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9
  x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word)  :
evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x251c))) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz AddrAUS.d_sc_io) (wz 32768)
  (wz 1) x14 x15 x16 x17 x18 x19 x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_stage_bytes) fc None m (seg_rom
  psegsAUS)) ->
evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
  x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2500))) fc None m (seg_rom psegsAUS)).
Proof. intros  K. do 7 zstep. exact K. Qed.
Lemma read_byte {rc:runConstT} (Q:machine_state->Prop)(RNG:footprint)  (m:mem)(FR:bvmap 5 word)(fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8
  x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word)  :
evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x2528))) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15 x16 x17 x18
  x19 x20 x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)) ->
evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
  x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x251c))) fc None m (seg_rom psegsAUS)).
Proof. intros  K. do 3 zstep. exact K. Qed.
Definition SA45_K17V : Z := (2^64 + 16) / 17.                              

Definition rom_b45 (a : Z) : Z := match seg_rom psegsAUS (wa a) with Some b => bv_unsigned b | None => 0 end.
Definition rom_w45 (a : Z) : Z := rom_b45 a + 256 * rom_b45 (a + 1) + 65536 * rom_b45 (a + 2) + 16777216 * rom_b45 (a + 3).
Definition sx_45 (bits v : Z) : Z := if v <? 2 ^ (bits - 1) then v else v - 2 ^ bits.
Definition SA45_K17 : Z :=
  Eval vm_compute in
    ((addr! (AddrAUS.f_dsl_step+0x2528)) + sx_45 32 (rom_w45 (addr! (AddrAUS.f_dsl_step+0x2528)) - rom_w45 (addr!
      (AddrAUS.f_dsl_step+0x2528)) mod 4096)
     + sx_45 12 (rom_w45 ((addr! (AddrAUS.f_dsl_step+0x2528)) + 4) / 1048576)).



 
Lemma k17_cell45A : forall m, mem_inv psegsAUS m -> ro_cells psegsAUS m SA45_K17 [C8 (Z_to_bv 64 SA45_K17V)].
Proof.
  intros m MI. unfold SA45_K17, SA45_K17V.
  split; [cbn; repeat split; try reflexivity; try exact I; try lia
         | cbn [cells_bytes cbytes]; rewrite ?app_nil_r;
           apply ro_bytes_at; [exact MI | lia | vm_compute; congruence | apply ro_bytes_b_sound; vm_compute; reflexivity]].
Qed.

Lemma flag {rc:runConstT} (Q:machine_state->Prop)(RNG:footprint) (b:Z) (m:mem)(FR:bvmap 5 word)(fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8
  x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word)  :
0<=b<256 -> mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> (forall u1 u2:word, evtF psegsAUS RNG
  Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x254c))) x2 x3 x4 x5 x6 x7 x8 x9 x27 u1 u2 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
  x23 x24 (wz (b mod 17)) x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_flag) fc None m (seg_rom psegsAUS))) ->
evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
  x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2528))) fc None m (seg_rom psegsAUS)).
Proof.
intros BR MI RI K. pose proof (k17_cell45A m MI) as CC.
unfold SA45_K17,SA45_K17V in CC. do 9 zstep.
lazymatch goal with |- context [Z.land b 255 - ?expr] =>
 replace (Z.land b 255-expr) with (b mod 17) by (clear - BR;byte_eq20 b BR) end. apply K.
Qed.
