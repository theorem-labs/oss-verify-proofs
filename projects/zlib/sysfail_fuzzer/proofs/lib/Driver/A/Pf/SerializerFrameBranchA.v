(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA RTlsA StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a Callee6a CalleeF6a FrameA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require SerializerFrameAllocationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_entryA A_armexitA A_minvA A_dnoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA EntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SerializerLayoutA.
Section Frame.
Context {rc : runConstT}.
  Local Ltac ser_brc v :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with v by (vm_compute; reflexivity)
    end.

   
  Lemma ser_join_fakeA : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (F : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    0 < F < 2^64 ->
    Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 F) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 F) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 F) x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_SER_JOIN) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 F) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_SER_SMRET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until fc. intros FB K. unfold A_SER_SMRET, A_SER_JOIN in *.
    assert (NZ : bv_eqb (Z_to_bv 64 F) (Z_to_bv 64 0) = false).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_eqb_neq. intro E.
      apply (f_equal bv_unsigned) in E. rewrite !wa_unsigned in E; lia. }
     
    zstep. zstep. zstep. zstep. rewrite NZ. cbn [negb].
    apply evtF_done. exact K.
  Qed.

  

  Lemma ser_join_realA : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (lo SPF : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    ATOP + 4096 <= lo -> lo + 4096 <= SPF - 192 -> SPF mod 32 = 0 -> SPF <= 2^47 ->
    stk psegsAS m lo SPF -> mem_inv psegsAS m -> rng RNG (SPF - 4096) 4096 ->
    (forall (m' : word -> option byte) (z10 : word),
       munch [(SPF - 4096, SPF - 4088)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       stk psegsAS m' lo SPF -> rw_cells psegsAS m' (SPF - 4096) [C8 (Z_to_bv 64 0)] ->
       Q (MS (mkR x1 (Z_to_bv 64 (SPF - 192)) x3 x4 x5 x6 x7 x8 x9 z10 x11 x12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 0) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (SPF - 192)) x28 x29 x30 x31)
             FRG (Z_to_bv 64 A_SER_JOIN) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_SER_SMRET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until fc. intros LOA LOS SF32 SPH ST MI RP K. unfold A_SER_SMRET, A_SER_JOIN in *.
    pose proof (@ATOP_lo rc) as ALO.
    destruct (stk_split psegsAS m lo (SPF - 4088) SPF ST ltac:(lia)) as [STa STb].
    destruct (stk_carve psegsAS m lo (SPF - 4088) 8 STa ltac:(cbn; lia)) as [STc [junk PR]].
    change (Z.of_nat 8) with 8 in STc, PR. replace (SPF - 4088 - 8) with (SPF + -4096) in STc, PR by lia.
    replace (SPF - 4096) with (SPF + -4096) in K by lia. replace (SPF - 4088) with (SPF + -4088) in K, STb by lia.
    clear STa ST.
    pose proof (munch_refl [(SPF + -4096, SPF + -4088)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    zstep. zstep. zstep. zstep. ser_brc false.
     
    zstep. zstep.
    assert (aligned : Z.land (SPF + -192) 18446744073709551584 = SPF - 192).
    { rewrite land_m32 by lia. clear - SF32 LOS. Z.div_mod_to_equations. lia. }
    rewrite aligned. clear aligned.
     
    zstep. zstep. change (Z.add SPF (Z.opp 4096)) with (SPF + -4096).
    zstep. zstep.
     
    assert (BL : bv_lts (Z_to_bv 64 (SPF - 192)) (Z_to_bv 64 (SPF + -4096)) = false).
    { unfold bv_lts. rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_signed_small by (rewrite unsigned_lit by lia; lia).
      rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia. }
    rewrite BL. clear BL.
     
    zstep.
    assert (S2 : stk psegsAS m0 (SPF + -4096) (SPF + -4088)).
    { pose proof (stk_of_rw_cells psegsAS m0 (SPF + -4096) _ PR) as S2.
      replace (SPF + -4096 + Z.of_nat (cells_size [C8 (Z_to_bv 64 0)])) with (SPF + -4088) in S2 by (cbn; lia). exact S2. }
    assert (ST' : stk psegsAS m0 lo SPF).
    { eapply stk_merge; [eapply stk_merge; [exact STc| exact S2| lia]| exact STb| lia]. }
    apply evtF_done. eapply K; [exact MU| exact WM| exact MI| exact ST'| exact PR].
  Qed.

End Frame.
