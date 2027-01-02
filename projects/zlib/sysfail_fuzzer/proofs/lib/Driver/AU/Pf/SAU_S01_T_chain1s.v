(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S11_XR_walk SAU_S01_T0_walk SAU_S01_T0f_walk SAU_S01_T1_walk SAU_S01_T_chain1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import SAU_T_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section TrT01s.
Context {rc : runConstT}.

Lemma SAU_tr_T01s : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SPE lo : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  SAU_TR_FRAME <= SPE -> SPE mod 16 = 0 -> AddrAUS.img_hi <= lo -> lo <= sau_tr_s1 SPE -> SPE <= 2^47 ->
  stk psegsAUS m lo SPE ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> mem_inv psegsAUS m ->
  ExecF.rng RNG (SPE - SAU_TR_FRAME) SAU_TR_FRAME -> ExecF.rng RNG (sau_tr_s1 SPE) 184 ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  (forall (m' : word -> option byte),
     rw_cells psegsAUS m' (SPE - SAU_TR_FRAME) [C8 (Z_to_bv 64 0)] ->
     rw_cells psegsAUS m' (SPE - SAU_TR_SAVES) (sau_saves_cells x27 x26 x25 x24 x23 x22 x21 x20 x19 x18 x9 x8 x1) ->
     rw_cells psegsAUS m' (sau_tr_s1 SPE + 144) [C8 x12; C8 x13] ->
     rw_cells psegsAUS m' (sau_tr_s1 SPE + 176) [C8 x11] ->
     munch (t01_wrSAU SPE) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR (Z_to_bv 64 SAU_T_SM_RA) (Z_to_bv 64 (sau_tr_s1 SPE)) x3 x4 x5 x6 x7 (Z_to_bv 64 SPE)
                (Z_to_bv 64 (sau_tr_s1 SPE)) (Z_to_bv 64 SAU_TR_FKN) (Z_to_bv 64 A_SHVAR) (Z_to_bv 64 1)
                x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 SHB) x10 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_SM5) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SPE) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T_ENTRY) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros S00 M16 LIMG LOS S47 ST RTC MI RFR RS RIMG K.
  assert (B : SPE - 464 <= sau_tr_s1 SPE <= SPE - 448).
  { destruct (sau_tr_s1_cases SPE ltac:(unfold SAU_TR_FRAME in S00; lia) M16) as ([E|E] & _); lia. }
  unfold SAU_TR_FRAME, SAU_TR_SAVES in *.
   
  destruct (stk_wordSAU m lo SPE (SPE - 448) ST ltac:(lia) ltac:(lia)) as [w0 C0].
  destruct (stk_wordsSAU 12 m lo SPE (SPE - 104) ST ltac:(lia) ltac:(lia)) as (ws & LW & SAV).
  destruct ws as [|a1 [|a2 [|a3 [|a4 [|a5 [|a6 [|a7 [|a8 [|a9 [|a10 [|a11 [|a12 [|a13 [|a14 ws]]]]]]]]]]]]]];
    try discriminate LW.
  cbn [map] in SAV.
  destruct (stk_wordsSAU 1 m lo SPE (sau_tr_s1 SPE + 144) ST ltac:(lia) ltac:(lia)) as (ws2 & LW2 & SL1).
  destruct ws2 as [|j144 [|j152 [|j3 ws2]]]; try discriminate LW2.
  cbn [map] in SL1.
  destruct (stk_wordSAU m lo SPE (sau_tr_s1 SPE + 176) ST ltac:(lia) ltac:(lia)) as [j176 SL2].
   
  destruct RTC as ((SG & SV) & UO & UG & _).
  eapply (SAU_tr_T01 RNG Q SPE w0);
    [unfold SAU_TR_FRAME; lia| exact M16| lia| exact S47| exact RFR| exact RS| exact C0| exact SAV| exact SL1| exact SL2| exact UG| exact UO
    | exact SG| exact SV| exact MI| exact RIMG| exact K].
Qed.
End TrT01s.
