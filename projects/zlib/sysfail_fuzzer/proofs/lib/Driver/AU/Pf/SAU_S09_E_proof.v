(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Nodes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeIF6a CalleeF6a CalleeR6a AMemsetW AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require F_tramp_sysm_reset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA A_u32 ASpPresSAU A_imemsetXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_E0a_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep ITree Nodes Decode FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA ASpPresSAU A_minvA ASpKitFSAU ASpCloseSAU ASpKitBSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmKeepKitSAU KillKeepSA ArmReadLemA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFreeStepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFreeIshzSAU ArmFrameSAU AFpZoneSAU KillKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFreeListSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_S09_E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StdioFilesA ArmStmtSAU PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface Stdio_kit StdioFiles F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU ASpKitBSAU.
Import -(notations) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslRun.
Import -(notations) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpCloseSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitBSAU.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Local Ltac zc := apply Z.leb_le; vm_compute; reflexivity.
 
Local Ltac csz := cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].


Definition SAU_E0_BODY : Z := (addr! (AddrAUS.f_target_run + 0xe28)).
Section ReleaseWalk.
  Import BvBase. Open Scope Z_scope.
  Context {rc : runConstT}.
  Lemma tr_E0_headSAU : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB CL : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegsAUS m V v -> vmc_wf v -> rng RNG V VSIZE ->
    0 <= S1 -> S1 + 448 <= 2^64 -> rng RNG S1 344 ->
    rw_cells psegsAUS m (S1 + 96) [C8 (Z_to_bv 64 CL)] -> rw_cells psegsAUS m (S1 + 216) [C8 (Z_to_bv 64 (V + 176))] ->
    (mv_arena v = 0 ->
       ExecF.evtF psegsAUS RNG Q
         (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 CL) x24
                      x28 x29 x30 x31)
             F (Z_to_bv 64 SAU_S0) fc None m (seg_rom psegsAUS))) ->
    (mv_arena v <> 0 ->
       ExecF.evtF psegsAUS RNG Q
         (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_arena v)) x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 CL) x24 x28 x29 x30 x31)
             F (Z_to_bv 64 SAU_E0_BODY) fc None m (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q
      (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (Z_to_bv 64 SAU_E0_FREE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros VI VB V0 WF RV S10 S1B RS SCL SVA KZ KN. unfold lregs0SAU in *. unfold VSIZE in *.
    pose proof (wf_arena v WF) as RA. unfold zu64 in RA.
    unfold SAU_E0_FREE, SAU_S0, SAU_E0_BODY in *. vat_open V0.
     
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec (mv_arena v) 0) as [E0|N0].
    - brF_t Br. clear Br. rewrite E0 in *. apply KZ. reflexivity.
    - brF_f Br. clear Br. apply (KN N0).
  Qed.

   
   
   
  Lemma tr_E0_bodySAU : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB A next t : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    A mod 16 = 0 -> AddrAUS.img_hi <= A -> A + 16 <= 2^47 -> rw_cells psegsAUS m A [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 t)] ->
    rng RNG A 16 -> u8ro psegsAUS m (shadow_of A) [Z_to_bv 8 0] -> rng RNG (shadow_of A) 1 ->
    (forall y11 : word,
       ExecF.evtF psegsAUS RNG Q
         (MS (lregs0SAU S1 GP SPE V FB (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.SAU_TR_FREE_RA) x5 x6 x7 (Z_to_bv 64 A) y11 x12 x13 x14 x15 x16
                      x17 (Z_to_bv 64 next) x22 x24 x28 x29 x30 x31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_SYM) fc None m (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q
      (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (Z_to_bv 64 SAU_E0_BODY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros A16 AI AB' CA RA SZA RSAU K. unfold lregs0SAU in *.
    unfold SAU_E0_BODY, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.SAU_TR_FREE_RA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_SYM in *.
    assert (SH0 : 0 <= Z.shiftr A 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (RD : ov_read_bytes psegsAUS m (wa (Z.shiftr A 3 + SHB)) 1 = Some [Z_to_bv 8 0]).
    { eapply (u8ro_read psegsAUS m (shadow_of A) [Z_to_bv 8 0] 0); [exact SZA| reflexivity| lia|].
      unfold shadow_of. rewrite Z.add_0_r. reflexivity. }
    unfold shadow_of in RSAU.
    zstep. zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.land7_mod8 A) by (Z.div_mod_to_equations; lia). brF_f Br. clear Br.
     
    zstep. zstep. zstep. zstep.
    brF_f Br. clear Br.
     
    zstep. zstep.
    apply K.
  Qed.

   
   
   
  Lemma tr_E0_tailSAU : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB next : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x24 x28 x29 x30 x31 : word),
    0 <= next < 2^64 ->
    (next = 0 ->
       ExecF.evtF psegsAUS RNG Q
         (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0) x22 x24
                      x28 x29 x30 x31)
             F (Z_to_bv 64 SAU_S0) fc None m (seg_rom psegsAUS))) ->
    (next <> 0 ->
       ExecF.evtF psegsAUS RNG Q
         (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 (Z_to_bv 64 next) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 next) x22 x24
                      x28 x29 x30 x31)
             F (Z_to_bv 64 SAU_E0_BODY) fc None m (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q
      (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 next) x22 x24 x28 x29 x30 x31)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.SAU_TR_FREE_RA) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros NR KZ KN. unfold lregs0SAU in *. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.SAU_TR_FREE_RA, SAU_S0, SAU_E0_BODY in *.
     
    zstep. zstep.
    destruct (Z.eq_dec next 0) as [E0|N0].
    - brF_f Br. clear Br. subst next. apply KZ. reflexivity.
    - brF_t Br. clear Br. apply (KN N0).
  Qed.
End ReleaseWalk.

Section ReleaseImports.
Import -(notations) DslBytes DslState DslRun.
Import -(notations) ZIface DeflateState InflateState.
Import -(notations) DslZlibS.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Nodes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Decode OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.FP.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpCloseSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitBSAU.
Open Scope Z_scope.


#[local] Abbreviation DSS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr
                                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).

 
Local Ltac cszSAU H := match type of H with context [Z.of_nat (cells_size ?cs)] =>
  let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n in H end.
 
Local Ltac rkSAU KR := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; apply KR; cszSAU Hx; clear - Hx;
  unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, RAUXV_CELL, A_GOT_STDOUT, A_STDOUT_CONST,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI in *; lia.
Section E0ProofSAU.
  Context {rc : runConstT}.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_AUXV : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= AddrAUS.d___stack_chk_guard /\ AddrAUS.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= AddrAUS.d_ofl_lock /\ (AddrAUS.d_stdout__buf + 0x428) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= AddrAUS.img_lo /\ (AddrAUS.seg1_lo + 0x1000) <= snd iv.

  Hypothesis FISHZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFreeIshzSAU.AFREE_ISHZ AI.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation rdk := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS).

   
   
   
   
  Lemma u8ro_byteSAU : forall (m : mem) x b, m (wa x) = Some b -> AddrAUS.img_hi <= x -> x + 1 <= 2^64 ->
    u8ro psegsAUS m x [b].
  Proof.
    intros m x b H H1 H2. unfold u8ro, bytes_at. split; [lia|]. split; [cbn; lia|].
    intros [|i] Hi; [| cbn in Hi; lia]. cbn [nth_error]. rewrite Z.add_0_r.
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia). exact H.
  Qed.

   
  Lemma arena_head_rangeSAU : forall (m : mem) head ar LA L RNG st LB, arena_chain psegsAUS m head ar LA ->
    AHEAPa L RNG st LB m -> (forall b, In b LA -> In (to_ablock b) LB) -> 0 <= head < 2^64.
  Proof.
    intros m head [|[b t] ar] [|[[b' A] sz] LA] L RNG st LB CH HP SUB; cbn in CH; try contradiction; [lia|].
    destruct CH as (E1 & E2 & E3 & A0 & _). subst.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & B0 & B).
    cbn in B0, B. pose proof (@ATOP_hi rc). lia.
  Qed.

   
  Lemma shz0_keepSAU : forall (m m' : mem) P len, shz0 psegsAUS m P len -> 0 <= P -> 0 < len ->
    (forall a', P <= a' < P + len -> rdk m m' (shadow_of a')) -> shz0 psegsAUS m' P len.
  Proof.
    intros m m' P len H P0 L0 K. unfold shz0, u8ro in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact H|]. intros i Hi.
    rewrite repeat_length in Hi. pose proof (nshz_val P len P0 L0) as NV.
    assert (IB : Z.of_nat i < (P + len - 1) / 8 - P / 8 + 1) by lia.
    assert (E : shadow_of P + Z.of_nat i = shadow_of (Z.max P (8 * (P / 8 + Z.of_nat i)))).
    { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (R : P <= Z.max P (8 * (P / 8 + Z.of_nat i)) < P + len) by (Z.div_mod_to_equations; lia).
    rewrite E. apply (proj1 (K _ R)).
  Qed.

  Lemma shw_keepSAU : forall (m m' : mem) P len, shw psegsAUS m P len -> 0 <= P -> 0 < len ->
    (forall a', P <= a' < P + len -> rdk m m' (shadow_of a')) -> shw psegsAUS m' P len.
  Proof.
    intros m m' P len (W0 & W1 & W) P0 L0 K. split; [exact W0|]. split; [exact W1|]. intros i Hi.
    pose proof (nshz_val P len P0 L0) as NV.
    assert (IB : i < (P + len - 1) / 8 - P / 8 + 1) by lia.
    assert (E : shadow_of P + i = shadow_of (Z.max P (8 * (P / 8 + i)))).
    { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (R : P <= Z.max P (8 * (P / 8 + i)) < P + len) by (Z.div_mod_to_equations; lia).
    rewrite E. apply (proj2 (K _ R)). rewrite <- E. apply W. exact Hi.
  Qed.

   
   
   
  

  Lemma aunw_trSAU : forall F K SPE s sv m RNG,
    spctx_okSAU F K SPE -> sprivSAU F SPE s sv m -> unw_okSAU F SPE sv -> fpA F RNG ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aunw m (ac_L F) RNG (ac_lo F) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 SPE) (Z_to_bv 64 SAU_TR_FREE_RA)
      (atr_unwSAU (ac_L F) (Z_to_bv 64 SPE) (sv1 sv)).
  Proof.
    intros F K SPE s sv m RNG SP SPR UW FP.
    close_ctxSAU F K SPE SP.
    unfold ARM_STACK_A in ALS.
    pose proof (al_top_speSAU F K SPE SP) as TOPB.
    pose proof FP as (FP1 & _).
    pose proof UW as (U1 & U2 & U3 & CST & _ & UF).
    destruct SPR as (_ & _ & _ & _ & _ & SV & _). unfold SAU_TR_SAVES in SV.
    pose proof (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 11 SV)) as S8.
    pose proof (rw_cells_skipSAU _ _ _ 12 SV) as S1.
    unfold sv_cellsSAU in S8, S1.
    cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in S8, S1.
    replace (SPE - 104 + 88) with (SPE - 16) in S8 by lia. replace (SPE - 104 + 96) with (SPE - 8) in S1 by lia.
    apply rw_cells_bytes_at in S8. apply rw_cells_bytes_at in S1.
    cbn [cells_bytes cbytes] in S8, S1. rewrite app_nil_r in S8, S1.
    pose proof (bv_unsigned_in_range 64 (sv8 sv)) as R8. pose proof (bv_unsigned_in_range 64 (sv1 sv)) as R1.
    unfold bv_modulus in R8, R1. cbn in R8, R1.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aunw.
    rewrite (unsigned_lit SPE) by lia. rewrite (unsigned_lit (ac_sp F)) by lia.
    rewrite (unsigned_lit SAU_TR_FREE_RA) by (unfold SAU_TR_FREE_RA; lia).
    left. split; [lia|].
    split; [| split; [unfold atr_unwSAU; destruct (_ <? _); cbn; lia| split; [exact UF| exact FP1]]].
    unfold atr_unwSAU. rewrite (unsigned_lit SPE) by lia.
    destruct (Z.ltb_spec (SPE + 16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F))) as [LT|GE].
    - replace [bv_unsigned (sv1 sv)]
        with ((if bv_unsigned (sv1 sv) =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC then [] else [bv_unsigned (sv1 sv)]) ++ [])
        by (rewrite (proj2 (Z.eqb_neq _ _) U3); reflexivity).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.uc_step _ _ _ _ _ _ (bv_unsigned (sv8 sv)) (bv_unsigned (sv1 sv)) []).
      + lia.
      + lia.
      + clear - S16. Z.div_mod_to_equations. lia.
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.UDEPTH. lia.
      + rewrite Z_to_bv_bv_unsigned. exact S8.
      + rewrite Z_to_bv_bv_unsigned. exact S1.
      + lia.
      + lia.
      + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.uc_stop. unfold atr_cstopSAU in CST.
        rewrite (unsigned_lit SPE) in CST by lia. intros (X1 & X2 & X3 & _). apply CST. lia.
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.uc_stop. lia.
  Qed.
  Lemma free_callSAU : forall F K SPE s sv RNG (st : PStateA) (m : mem) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr)
      A t LB {B : Type}
      (f : unit -> MD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj B)
      (d : DSS) Q (x5 x6 x7 y11 x12 x13 x14 x15 x16 x17 x22 x24 x28 x29 x30 x31 : word) (next : Z)
      (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSAU F K SPE -> fpA F RNG -> unw_okSAU F SPE sv -> sprivSAU F SPE s sv m ->
    AHEAPa (ac_L F) RNG (psa_m st) LB m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A t) LB ->
    mem_inv psegsAUS m -> stk psegsAUS m (ac_lo F) (ac_sp F) ->
    (forall (st1 : PStateA) (RNG1 : ExecF.footprint) (m1 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       psa_so st1 = psa_so st -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG1 ->
       mem_inv psegsAUS m1 -> stk psegsAUS m1 (ac_lo F) (ac_sp F) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres CI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.lb_remove p LB) (ac_sp F) m m1 ->
       (forall x, AsanEmbed.shad (Stdio_kit.r_rlo Stdio_kit.RBstdout) <= x < AsanEmbed.shad (Stdio_kit.r_rhi Stdio_kit.RBstdout) -> m1 (Mem.wa x) = m (Mem.wa x) /\ (wview psegsAUS m (Mem.wa x) <> None -> wview psegsAUS m1 (Mem.wa x) <> None)) ->
       AHEAPa (ac_L F) RNG1 (psa_m st1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.lb_remove p LB) m1 ->
       ImplA.implMDA RNG1 (f tt d) st1 Q
         (MS (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) (Z_to_bv 64 SAU_TR_FREE_RA) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 next) x22 x24 t3 t4 t5 t6)
             FR (Z_to_bv 64 SAU_TR_FREE_RA) fc None m1 (seg_rom psegsAUS))) ->
    ImplA.implMDA RNG (bindD (liftP (afreeD p)) f d) st Q
      (MS (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) (Z_to_bv 64 SAU_TR_FREE_RA) x5 x6 x7 (Z_to_bv 64 A) y11
             x12 x13 x14 x15 x16 x17 (Z_to_bv 64 next) x22 x24 x28 x29 x30 x31)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_SYM) fc None m (seg_rom psegsAUS)).
  Proof.
    intros F K SPE s sv RNG st m p A t LB B f d Q x5 x6 x7 y11 x12 x13 x14 x15 x16 x17 x22 x24 x28 x29 x30 x31 next FR fc
      SP FP UW SPR HP INH MI STK KC.
    close_ctxSAU F K SPE SP.
    unfold ARM_STACK_A in ALS.
    pose proof FP as (FP1 & _).
    pose proof (al_top_speSAU F K SPE SP) as TOPB.
    pose proof (aunw_trSAU F K SPE s sv m RNG SP SPR UW FP) as UNW.
    assert (US : bv_unsigned (Z_to_bv 64 (ac_sp F)) = ac_sp F) by (apply unsigned_lit; lia).
    assert (UE : bv_unsigned (Z_to_bv 64 SPE) = SPE) by (apply unsigned_lit; lia).
    assert (UR : bv_unsigned (Z_to_bv 64 SAU_TR_FREE_RA) = SAU_TR_FREE_RA) by (apply unsigned_lit; unfold SAU_TR_FREE_RA; lia).
    eapply (GzFreeStepSAU.implMDA_liftP_bindS RNG (afreeD p) f d st
              (fun (u : unit) (s' : PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => psa_so s' = psa_so st
                 /\ AFreeIshzSAU.afree_ishz_post CI AHEAPa (ac_L F) RNG (Z_to_bv 64 SAU_TR_FREE_RA) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F))
                      (Z_to_bv 64 RATP_A) (Z_to_bv 64 SPE) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (V_A F + 192)) (Z_to_bv 64 16) (Z_to_bv 64 next) (Z_to_bv 64 SHB) x22 (Z_to_bv 64 (shadow_of (ac_fr F))) x24 (Z_to_bv 64 (V_A F)) (Z_to_bv 64 1) (Z_to_bv 64 (V_A F + 576)) FR fc (psa_m st) LB p (ac_lo F) m (psa_m s') RNG' ms')).
    - apply A_hookF.implMDA_afree.
      eapply ITreeAU2.implF_epost_mono.
      + unfold lregs0SAU.
        eapply (FISHZ (ac_L F) RNG _ _ _ _  _ _ _  _ _  _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _
                  FR fc m (psa_m st) LB p A t
                  (ac_lo F) (atr_unwSAU (ac_L F) (Z_to_bv 64 SPE) (sv1 sv))); rewrite ?US, ?UE, ?UR.
        all: first [ exact HP | exact INH | exact MI | exact STK | exact UNW | reflexivity
                   | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK, ARM_STACK_A in *; lia)
                   | (unfold SAU_TR_FREE_RA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; lia)
                   | (clear - Q1; Z.div_mod_to_equations; lia)
                   | (eapply ExecF.rng_sub'; [exact FP1| lia]) ].
      + cbv beta. intros r RNG' ms' PO. split; [reflexivity| exact PO].
    - cbv beta. intros [] st1 RNG1 ms1 (SOE & PO).
      destruct PO as (LE & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & EMS & MI1 & ST1 & PR1 & KRB & HP1).
      subst ms1. rewrite US in ST1, PR1.
      replace (ret_pc (Z_to_bv 64 SAU_TR_FREE_RA)) with (Z_to_bv 64 SAU_TR_FREE_RA)
        by (symmetry; apply ret_pc_even; [unfold SAU_TR_FREE_RA; lia| reflexivity]).
      exact (KC st1 RNG1 m1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 SOE LE MI1 ST1 PR1 KRB HP1).
  Qed.

   
  Local Lemma release_rowsSAU : Forall (fun p : Z * list Z => AddrAUS.img_lo <= fst p /\ fst p + zlength (snd p) + 64 <= (AddrAUS.seg1_lo + 0x1000))
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.A_SPINE_STRS.
  Proof.
    assert (B : forallb (fun p : Z * list Z => (AddrAUS.img_lo <=? fst p) && (fst p + zlength (snd p) + 64 <=? (AddrAUS.seg1_lo + 0x1000)))
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.A_SPINE_STRS = true) by (vm_compute; reflexivity).
    apply Forall_forall. intros p Hp. pose proof (proj1 (forallb_forall _ _) B p Hp) as X.
    apply andb_prop in X. destruct X as [X1 X2]. apply Z.leb_le in X1, X2. lia.
  Qed.
  Local Lemma release_penvSAU : forall m m' L RNG st LB0 L' RNG' st' LB',
    (forall a, (AddrAUS.d___stack_chk_guard <= a < AddrAUS.d___stack_chk_guard + 8 \/ AddrAUS.img_lo <= a < (AddrAUS.seg1_lo + 0x1000)) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    (forall a', (exists iv, In iv CI /\ fst iv <= a' < snd iv) ->
       m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a')) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a')) <> None)) ->
    AHEAPa L RNG st LB0 m -> AHEAPa L' RNG' st' LB' m' ->
    (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout) <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout) -> m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegsAUS m (Mem.wa x) <> None -> wview psegsAUS m' (Mem.wa x) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m'.
  Proof.
    intros m m' L RNG st LB0 L' RNG' st' LB' KCI KCS HP HP' KRB.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m.
    intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP') as RTC'.
    assert (KSH : forall lo hi s0, (exists iv, In iv CI /\ fst iv <= 8 * (lo / 8) /\ hi <= snd iv) -> 0 <= lo -> lo < hi ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad lo <= s0
                <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (hi - 1) ->
              m' (Mem.wa s0) = m (Mem.wa s0) /\ (wview psegsAUS m (Mem.wa s0) <> None -> wview psegsAUS m' (Mem.wa s0) <> None)).
    { intros lo hi s0 (iv & IN & I1 & I2) L0 LH Hs.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in Hs.
      rewrite !Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs.
      assert (E : shadow_of (8 * (s0 - 2147450880)) = s0).
      { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (8 * (s0 - 2147450880)) with ((s0 - 2147450880) * 8) by ring. rewrite Z.div_mul by lia. lia. }
      rewrite <- E. apply KCS. exists iv. split; [exact IN|].
      Z.div_mod_to_equations. lia. }
    split.
    { unfold ABase.artcells in RTC'. unfold Stdio_kit.ashenv. repeat match type of RTC' with _ /\ _ => let H := fresh in destruct RTC' as [H RTC'] end. repeat (match goal with |- _ /\ _ => split end); assumption. }
    split.
    { exists can. split.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.rw_cells_agreeA; [exact S1|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp in Ha.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP' a),
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP a)
          by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI; lia).
        reflexivity.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.rw_cells_agreeA; [exact S2|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard in Ha.
        apply (proj1 (KCI a ltac:(left; lia))). }
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout in *.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_lo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_hi
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi] in *.
      split; [| exact LT]. destruct SH as (U & H64 & WR & AB).
      split; [| split; [exact H64| split; [| exact AB]]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_agree; [exact U|]. intros s0 Hs.
        apply (proj1 (KSH (AddrAUS.d_stdout__buf + 0x8) (AddrAUS.d_stdout__buf + 0x408) s0
                        ltac:(destruct ACI_BUFH as (iv & IN & I1 & I2); exists iv; split; [exact IN| split; [eapply Z.le_trans; [exact I1| intro X; vm_compute in X; discriminate X]| eapply Z.le_trans; [| exact I2]; intro X; vm_compute in X; discriminate X]])
                        ltac:(lia) ltac:(lia) Hs)).
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.wr_at_keepA; [exact WR|]. intros x Hx.
        destruct (KRB x ltac:(clear - Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout in *; cbn in Hx |- *; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in Hx |- *; lia)) as [E W].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption. }
    pose proof release_rowsSAU as SB.
    apply Forall_forall. intros [a str] Hp.
    pose proof (proj1 (Forall_forall _ _) STRS _ Hp) as (B & FB & A1 & A2 & U & AW).
    pose proof (proj1 (Forall_forall _ _) SB _ Hp) as (R1 & R2). cbn [fst snd] in *.
    destruct ACI_RSEG as (iv & IN & I1 & I2).
    assert (CI1 : forall x, AddrAUS.img_lo <= x < (AddrAUS.seg1_lo + 0x1000) -> exists iv, In iv CI /\ fst iv <= x < snd iv)
      by (intros x Hx; exists iv; split; [exact IN| lia]).
    split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact B|]. intros i Hi.
      rewrite length_app in Hi. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb in Hi.
      rewrite length_map in Hi. cbn [length] in Hi. unfold zlength in R2.
      destruct (KCI (a + Z.of_nat i) ltac:(right; lia)) as [E _].
      unfold mrd. rewrite E. reflexivity.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_agree; [exact U|]. intros s0 Hs.
      apply (proj1 (KSH a (a + zlength str + 1) s0
                      ltac:(exists iv; split; [exact IN| unfold zlength in *; Z.div_mod_to_equations; lia])
                      ltac:(lia) ltac:(unfold zlength in *; lia) Hs)).
    - destruct AW as (AR & AN & RLO & RHI & W1 & W2 & W3 & W4 & SW). split; [exact AR|]. split; [exact AN|].
      exists (64 * (a / 64)), (64 * ((a + (zlength str + 1) + 63) / 64)).
      assert (Wb : RLO <= 64 * (a / 64) /\ 64 * ((a + (zlength str + 1) + 63) / 64) <= RHI) by (Z.div_mod_to_equations; lia).
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      unfold shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *. destruct SW as (Sw0 & Sw1 & Sw2).
      unfold zlength in *.
      assert (WIN : shadow_of RLO <= shadow_of (64 * (a / 64))
                    /\ shadow_of (64 * (a / 64))
                       + Z.of_nat (nshz (64 * (a / 64)) (64 * ((a + (Z.of_nat (length str) + 1) + 63) / 64) - 64 * (a / 64)))
                       <= shadow_of RLO + Z.of_nat (nshz RLO (RHI - RLO))
                    /\ AddrAUS.img_lo <= 8 * (shadow_of (64 * (a / 64)) - 2147450880)
                    /\ 8 * (shadow_of (64 * (a / 64))
                            + Z.of_nat (nshz (64 * (a / 64)) (64 * ((a + (Z.of_nat (length str) + 1) + 63) / 64) - 64 * (a / 64)))
                            - 2147450880) <= (AddrAUS.seg1_lo + 0x1000)).
      { unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      destruct WIN as (WN1 & WN2 & WN3 & WN4).
      split; [lia|]. split; [lia|]. intros i Hi.
      assert (E : shadow_of (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) = shadow_of (64 * (a / 64)) + i).
      { unfold shadow_of at 1. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) with ((shadow_of (64 * (a / 64)) + i - 2147450880) * 8) by ring.
        rewrite Z.div_mul by lia. lia. }
      destruct (KCS (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) ltac:(apply CI1; lia)) as [_ W1'].
      rewrite E in W1'. apply W1'.
      replace (shadow_of (64 * (a / 64)) + i) with (shadow_of RLO + (shadow_of (64 * (a / 64)) + i - shadow_of RLO)) by ring.
      apply Sw2. lia.
  Qed.
  Lemma free_keepSAU : forall F K SPE RNG RNG' (d : DSS) (st st' : PStateA) (m m' : mem) s sv c LA' head ar LB,
    spctx_okSAU F K SPE ->
    AHEAPa (ac_L F) RNG (psa_m st) LB m -> incl (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) LB ->
    AHEAPa (ac_L F) RNG' (psa_m st') (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres CI (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) (ac_sp F) m m' ->
    (forall x, AsanEmbed.shad (Stdio_kit.r_rlo Stdio_kit.RBstdout) <= x < AsanEmbed.shad (Stdio_kit.r_rhi Stdio_kit.RBstdout) -> m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegsAUS m (Mem.wa x) <> None -> wview psegsAUS m' (Mem.wa x) <> None)) ->
    mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) -> psa_so st' = psa_so st ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
    VAT psegsAUS m (V_A F) c -> statics0SAU m -> shz0 psegsAUS m (V_A F) SAU_V_SIZE -> BaseSAU F RNG d st m ->
    sprivSAU F SPE s sv m -> arena_chain psegsAUS m head ar LA' -> vhull_okA RNG m (V_A F) ->
    VAT psegsAUS m' (V_A F) c /\ statics0SAU m' /\ shz0 psegsAUS m' (V_A F) SAU_V_SIZE /\ BaseSAU F RNG' d st' m'
    /\ sprivSAU F SPE s sv m' /\ arena_chain psegsAUS m' head ar LA' /\ presFA AI F (winFSAU F SPE) m m'
    /\ vhull_okA RNG' m' (V_A F).
  Proof.
    intros F K SPE RNG RNG' d st st' m m' s sv c LA' head ar LB SP HP INC HP' P KRB MI' ST' SOE LE V0 S0 SZV BASE SPR CH VHU.
    close_ctxSAU F K SPE SP.
    unfold ARM_STACK_A in ALS.
    assert (FK5' : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC) (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC))
                      (map to_ablock (ac_lb F ++ LA') ++ ac_fk F))
      by (apply in_or_app; right; exact FK5).
     
    assert (KP : forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) (ac_sp F) a ->
                   rdk m m' a).
    { intros a Ha HC. destruct (P a Ha HC) as [E W]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (KS : forall x, ac_sp F <= x < 2^47 -> rdk m m' x) by (intros x Hx; apply KP; [lia| left; lia]).
    assert (KIe : forall iv x, In iv CI -> fst iv <= x < snd iv ->
                    m' (wa x) = m (wa x) /\ (wview psegsAUS m (wa x) <> None -> wview psegsAUS m' (wa x) <> None)).
    { intros iv x IN Hx. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1. apply P; [lia|]. right. left. exists iv. split; [exact IN| lia]. }
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> rdk m m' x).
    { intros iv x IN Hx. destruct (KIe iv x IN Hx) as [E W]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> rdk m m' x).
    { intros x Hx. apply KP; [lia|]. right. right. left. eexists. split; [exact FK5'|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. rewrite fk_fsize_trSAU. lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA') -> ab3_addr b <= x < ab3_addr b + ab3_size b -> rdk m m' x).
    { intros b x Hb Hx.
      assert (IN : In (to_ablock b) (map to_ablock (ac_lb F ++ LA') ++ ac_fk F))
        by (apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP' IN) as (BB0 & _ & BB1).
      destruct b as [[q A] n]. unfold ab3_addr, ab3_size in Hx. cbn [to_ablock fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in BB0, BB1, Hx.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BB0.
      apply KP; [lia|]. right. right. left. exists (to_ablock (q, A, n)). split; [exact IN| cbn; lia]. }
    assert (KHe : forall a', 0 <= a' < 2^47 ->
                  (ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a' \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) a') ->
                  m' (wa (shadow_of a')) = m (wa (shadow_of a'))
                  /\ (wview psegsAUS m (wa (shadow_of a')) <> None -> wview psegsAUS m' (wa (shadow_of a')) <> None)).
    { intros a' R H. apply P; [rewrite shadow_of_div; pose proof (div8_bounds a'); unfold SHB; lia|].
      right. right. right. exists a'. split; [exact H| symmetry; apply ArmKeepKitSAU.shad_shadow_of]. }
    assert (KH : forall a', 0 <= a' < 2^47 ->
                 (ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a' \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) a') ->
                 rdk m m' (shadow_of a')).
    { intros a' R H. destruct (KHe a' R H) as [E W]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (KHS : forall a', ATOP <= a' < 2^47 -> rdk m m' (shadow_of a')) by (intros a' Ha'; apply KH; [lia| left; lia]).
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> rdk m m' (shadow_of a')).
    { intros a' Ha'. apply KH; [lia|]. right. right. exists SAU_TR_FKC, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC).
      split; [exact FK5'| rewrite fk_fsize_trSAU; lia]. }
    assert (KFS : forall x, shadow_of (ac_fr F) <= x < shadow_of (ac_fr F) + 256 -> rdk m m' x).
    { intros x Hx.
      assert (E : shadow_of (ac_fr F + 8 * (x - shadow_of (ac_fr F))) = x
                  /\ ac_fr F <= ac_fr F + 8 * (x - shadow_of (ac_fr F)) < ac_fr F + 2048).
      { clear - Hx FR32 F0. rewrite !shadow_of_div in *. Z.div_mod_to_equations. lia. }
      destruct E as [E R]. rewrite <- E. apply KHF. exact R. }
    assert (DSL : forall x, A_DSLC_LO <= x < A_DSLC_HI -> rdk m m' x).
    { destruct ACI_DSLC as (iv & IN & L1 & L2). intros x Hx. apply (KI iv x IN). clear - L1 L2 Hx. lia. }
    assert (DSLe : forall x, A_DSLC_LO <= x < A_DSLC_HI -> m' (wa x) = m (wa x)).
    { destruct ACI_DSLC as (iv & IN & L1 & L2). intros x Hx.
      exact (proj1 (KIe iv x IN ltac:(clear - L1 L2 Hx; lia))). }
    assert (ERRK : forall x, RERRNO_A <= x < RERRNO_A + 4 -> rdk m m' x).
    { destruct ACI_ERRNO as (iv & IN & L1 & L2). intros x Hx. apply (KI iv x IN). clear - L1 L2 Hx. lia. }
    assert (AUXK : forall x, RAUXV_CELL <= x < RAUXV_CELL + 8 -> rdk m m' x).
    { destruct ACI_AUXV as (iv & IN & L1 & L2). intros x Hx. apply (KI iv x IN). clear - L1 L2 Hx. lia. }
    assert (FILEK : forall x, RSTDOUT <= x < RSTDOUT + 232 -> rdk m m' x).
    { destruct ACI_FILE as (iv & IN & L1 & L2). intros x Hx. apply (KI iv x IN). clear - L1 L2 Hx. lia. }
    assert (BUFK : forall x, RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024 -> rdk m m' x).
    { destruct ACI_BUF as (iv & IN & L1 & L2). intros x Hx. apply (KI iv x IN). clear - L1 L2 Hx. lia. }
    assert (RELK : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI -> rdk m m' x).
    { intros x Hx. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep_none; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP x Hx)| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP' x Hx)]. }
    pose proof (vhullA_in_frame (ac_fr F) 2048 FR32 F0 ltac:(lia)) as (VH1 & _ & _ & VH4 & VH5).
    split.
    { unfold VAT in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact V0|]. intros x Hx. rewrite vcells_size in Hx.
      apply KF. clear - Hx. unfold VSIZE, V_A, SAU_V_OFF in *. lia. }
    split.
    { destruct S0 as ((armed & ARB & ARMC) & FAR & IHD & SCI & SCO & SCD & SCW). unfold statics0SAU.
      split; [exists armed; split; [exact ARB| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact ARMC| rkSAU DSL]]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact FAR| rkSAU DSL]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact IHD| rkSAU DSL]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact SCI| rkSAU DSL]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact SCO| rkSAU DSL]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact SCD| rkSAU DSL]| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact SCW| rkSAU DSL]]. }
    split.
    { eapply shz0_keepSAU; [exact SZV| unfold V_A, SAU_V_OFF in *; lia| unfold SAU_V_SIZE; lia|]. intros a' Ha'. apply KHF.
      clear - Ha'. unfold V_A, SAU_V_OFF, SAU_V_SIZE in *. lia. }
    split.
    { destruct BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & PENV & ERRV & SYS & SBUF). exists errv.
      split.
      { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)).
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact A1| rkSAU DSL]|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact A2| rkSAU DSL]|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact A3| rkSAU DSL]|].
        exists rest. split; [exact LRr| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact A4| rkSAU DSL]]. }
      split.
      { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
        exists flags, mode, tail, bufbytes.
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact F1| rkSAU FILEK]|]. split; [exact F2|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact F3| rkSAU BUFK]|]. split; [exact F4|]. split; [exact F5| exact F6]. }
      assert (INBb : In (ac_buf F) (ac_lb F ++ LA')) by (apply in_or_app; left; exact INB).
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact PAY|]. intros i Hi.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi.
        apply (proj1 (KB (ac_buf F) (ac_pay F + Z.of_nat i) INBb ltac:(lia))). }
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact CFG|]. intros i Hi.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi.
        apply (proj1 (KB (ac_buf F) (ac_cfg F + Z.of_nat i) INBb ltac:(lia))). }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact ERR| rkSAU ERRK]|].
      split.
      { destruct SPC as [U1 U2].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact U1| rkSAU RELK]| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact U2| rkSAU RELK]]. }
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & ATB & BA & R1 & BR & R2 & XS).
        exists av, auxvs, auxr, rnd. split; [| split; [| split]].
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact C1| rkSAU AUXK].
        - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
        - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
        - repeat (split; [assumption|]). exact XS. }
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap; [exact HP| exact HP'| exact RTC]|].
      split.
      { unfold stk_shz0, ARM_STACK_A in *. eapply shz0_keepSAU; [exact SZ0| lia| lia|]. intros a' Ha'. apply KHS. lia. }
      split.
      { unfold stk_shw, ARM_STACK_A in *. eapply shw_keepSAU; [exact SW| lia| lia|]. intros a' Ha'. apply KHS. lia. }
      assert (KCSH : forall a', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a' ->
                       m' (wa (shadow_of a')) = m (wa (shadow_of a'))
                       /\ (wview psegsAUS m (wa (shadow_of a')) <> None -> wview psegsAUS m' (wa (shadow_of a')) <> None)).
      { intros a' (iv & Hiv & Hr). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1. apply KHe; [lia| right; left; exists iv; split; [exact Hiv| lia]]. }
      split; [exact (GS_FRAME m m' GLOB KCSH)|].
      split.
      { destruct PENV as (PM & PR). split.
        - eapply (release_penvSAU m m'); [| | exact HP| exact HP'| exact KRB| exact PM].
          + intros a Ha. destruct Ha as [Ha|Ha].
            * destruct ACI_SSP as (iv & IN & L1 & L2). apply (KIe iv a IN). clear - Ha L1 L2. lia.
            * destruct ACI_RSEG as (iv & IN & L1 & L2). apply (KIe iv a IN). clear - Ha L1 L2. lia.
          + intros a' Ha'. apply KCSH. exact Ha'.
        - exact (AFpZoneSAU.penvA_rng_fpk _ _ _ LE PR). }
      split; [exact ERRV|]. split.
      { eapply KillKeepSA.sys_cells_agreeSA; [exact SYS|]. intros x Hx. apply DSLe.
        clear - Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END, A_DSLC_LO, A_DSLC_HI in *. lia. }
      eapply KillKeepSA.sbufs_cellsA_agree; [exact SBUF|]. intros x Hx. apply DSLe.
      clear - Hx. unfold A_DSLC_LO, A_DSLC_HI. lia. }
    split.
    { destruct SPR as ((j1 & C1) & C2 & (j3 & C3) & C4 & (j5 & C5) & C6 & FK & SZ & ST & SW).
      destruct FK as (F1 & (j2 & F2) & (ln & F3) & (j4 & F4) & F5 & F6 & F7).
      unfold sprivSAU.
      split; [exists j1; eapply RtCellsHeapA.rw_cells_keep; [exact C1| intros x HX; apply KS; cszSAU HX; unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_S_OFF, SAU_SLOT_FR2, SAU_TR_SAVES, SAU_TR_MID, SAU_TR_LINE, SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *; lia]|].
      split; [eapply RtCellsHeapA.rw_cells_keep; [exact C2| intros x HX; apply KS; cszSAU HX; unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_S_OFF, SAU_SLOT_FR2, SAU_TR_SAVES, SAU_TR_MID, SAU_TR_LINE, SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *; lia]|].
      split; [exists j3; eapply RtCellsHeapA.rw_cells_keep; [exact C3| intros x HX; apply KS; cszSAU HX; unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_S_OFF, SAU_SLOT_FR2, SAU_TR_SAVES, SAU_TR_MID, SAU_TR_LINE, SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *; lia]|].
      split; [eapply RtCellsHeapA.rw_cells_keep; [exact C4| intros x HX; apply KS; cszSAU HX; unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_S_OFF, SAU_SLOT_FR2, SAU_TR_SAVES, SAU_TR_MID, SAU_TR_LINE, SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *; lia]|].
      split; [exists j5; eapply RtCellsHeapA.rw_cells_keep; [exact C5| intros x HX; apply KS; cszSAU HX; unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_S_OFF, SAU_SLOT_FR2, SAU_TR_SAVES, SAU_TR_MID, SAU_TR_LINE, SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *; lia]|].
      split; [eapply RtCellsHeapA.rw_cells_keep; [exact C6| intros x HX; apply KS; cszSAU HX; unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_S_OFF, SAU_SLOT_FR2, SAU_TR_SAVES, SAU_TR_MID, SAU_TR_LINE, SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *; lia]|].
      split.
      { unfold fkprivSAU.
        split; [eapply RtCellsHeapA.rw_cells_keep; [exact F1| intros x HX; apply KF; cszSAU HX; unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_S_OFF, SAU_SLOT_FR2, SAU_TR_SAVES, SAU_TR_MID, SAU_TR_LINE, SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *; lia]|].
        split; [exists j2; eapply RtCellsHeapA.rw_cells_keep; [exact F2| intros x HX; apply KF; cszSAU HX; unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_S_OFF, SAU_SLOT_FR2, SAU_TR_SAVES, SAU_TR_MID, SAU_TR_LINE, SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *; lia]|].
        split; [exists ln; eapply RtCellsHeapA.rw_cells_keep; [exact F3| intros x HX; apply KF; cszSAU HX; unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_S_OFF, SAU_SLOT_FR2, SAU_TR_SAVES, SAU_TR_MID, SAU_TR_LINE, SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *; lia]|].
        split; [exists j4; eapply RtCellsHeapA.rw_cells_keep; [exact F4| intros x HX; apply KF; cszSAU HX; unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_S_OFF, SAU_SLOT_FR2, SAU_TR_SAVES, SAU_TR_MID, SAU_TR_LINE, SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *; lia]|].
        split; [eapply RtCellsHeapA.rw_cells_keep; [exact F5| intros x HX; apply KF; cszSAU HX; unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_S_OFF, SAU_SLOT_FR2, SAU_TR_SAVES, SAU_TR_MID, SAU_TR_LINE, SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *; lia]|].
        split; [eapply RtCellsHeapA.rw_cells_keep; [exact F6| intros x HX; apply KFS; cszSAU HX; unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_S_OFF, SAU_SLOT_FR2, SAU_TR_SAVES, SAU_TR_MID, SAU_TR_LINE, SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *; lia]|].
        eapply RtCellsHeapA.rw_cells_keep; [exact F7| intros x HX; apply KFS; cszSAU HX; unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_S_OFF, SAU_SLOT_FR2, SAU_TR_SAVES, SAU_TR_MID, SAU_TR_LINE, SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *; lia]. }
      split; [eapply shz0_keepSAU; [exact SZ| lia| lia| intros; apply KHS; lia]|].
      split; [eapply ArmFrameSAU.stk_keepA; [exact ST| intros; apply KS; lia]|].
      eapply shw_keepSAU; [exact SW| lia| lia| intros; apply KHS; lia]. }
    split.
    { eapply ArmKeepKitSAU.arena_chain_keepA; [| exact CH].
      intros b A cs Hb H1 H2 RC. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|]. intros x Hx.
      apply (KB b x); [apply in_or_app; right; exact Hb| lia]. }
    split.
    { intros a Ha HC. unfold aclientA, winFSAU in HC.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      - apply P; [exact Ha|]. left. lia.
      - apply P; [exact Ha|]. right. right. left. exists (to_ablock b).
        split; [apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb|].
        destruct b as [[q A] n]. unfold ab3_addr, ab3_size in Hr. cbn. cbn in Hr. lia.
      - apply P; [exact Ha|]. right. right. left. exists b. split; [apply in_or_app; right; exact Hb| exact Hr].
      - apply P; [exact Ha|]. right. left. exact Hi.
      - assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [X|(b & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as FKb.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKb. lia. }
        destruct Ha' as [X|(b & Hb & Hr)].
        + apply P; [exact Ha|]. right. right. right. exists a'. split; [left; lia| symmetry; apply ArmKeepKitSAU.shad_shadow_of].
        + destruct b as [[q|cl] A n].
          * assert (INb : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap q) A n) (map to_ablock (ac_lb F ++ LA') ++ ac_fk F))
              by (apply in_or_app; right; exact Hb).
            cbn in Hr.
            destruct (ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ q A n a' HP (INC _ INb) HP' INb Hr) as [E W].
            split; [exact E| intros _; exact W].
          * apply P; [exact Ha|]. right. right. right. exists a'. split; [| symmetry; apply ArmKeepKitSAU.shad_shadow_of].
            right. right. exists cl, A, n. split; [apply in_or_app; right; exact Hb| cbn in Hr; exact Hr]. }
    destruct VHU as (VHW & VHR).
    split.
    - unfold V_A in *. eapply shw_keepSAU; [exact VHW| lia| lia|]. intros a' Ha'. apply KHF. lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact LE| exact VHR|].
      exact (AFpZoneSAU.vhull_zapart AI F _ _ _ _ (actx_okA_site F AOK) HP').
  Qed.

  Lemma e0_loopSAU : forall ar LA F K SPE RNG (d : DSS) (st : PStateA) (m m0 : mem) c head s sv
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSAU F K SPE -> fpA F RNG -> unw_okSAU F SPE sv ->
    arena_chain psegsAUS m head ar LA -> head <> 0 ->
    AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m ->
    VAT psegsAUS m (V_A F) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> 0 <= mv_arena c < 2^64 ->
    statics0SAU m -> shz0 psegsAUS m (V_A F) SAU_V_SIZE -> BaseSAU F RNG d st m -> vhull_okA RNG m (V_A F) ->
    sprivSAU F SPE s sv m -> presFA AI F (winFSAU F SPE) m0 m -> frm0 fc ->
    ImplA.implMDA RNG (free_blocksD afreeD ar d) st
      (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
         /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (FR' : bvmap 5 word)
                   (fc' : bv 32) (m' : mem),
              ms' = MS (lregsSAU F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 (Z_to_bv 64 (ac_cfg F)) x24
                                  y28 y29 y30 y31)
                       FR' (Z_to_bv 64 SAU_S0) fc' None m' (seg_rom psegsAUS)
              /\ frm0 fc' /\ snd r = d /\ FreedSAU hp AI F RNG' d st' m' /\ sprivSAU F SPE s sv m'
              /\ presFA AI F (winFSAU F SPE) m0 m')
      (MS (lregsSAU F SPE x1 x5 x6 x7 (Z_to_bv 64 head) x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 (ac_cfg F)) x24
                   x28 x29 x30 x31)
          FR (Z_to_bv 64 SAU_E0_BODY) fc None m (seg_rom psegsAUS)).
  Proof.
    induction ar as [|[p t] ar IH];
      intros LA F K SPE RNG d st m m0 c head s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 FR fc
        SP FP UW CH HNZ HP V REL WF AR S0 SZV BASE VHU SPR PR0 FRM.
    { destruct LA; cbn in CH; [exfalso; exact (HNZ CH)| contradiction]. }
    destruct LA as [|[[p' A] sz] LA']; [cbn in CH; contradiction|].
    cbn in CH. destruct CH as (Ep & Et & Eh & A0 & TR & next & CELLS & CH'). subst p' sz head.
    pose proof SP as (AOK & _).
    pose proof BASE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & STK & _).
    assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A t) (map to_ablock (ac_lb F ++ (p, A, t) :: LA') ++ ac_fk F)).
    { apply in_or_app. left. apply in_map_iff. exists (p, A, t). split; [reflexivity|].
      apply in_or_app. right. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A t HP INH) as (NB & (ABK & N0 & ATP & A16) & RA & RSH & ASH & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
    pose proof (@ATOP_hi rc) as AH.
    assert (SZA : u8ro psegsAUS m (shadow_of A) [Z_to_bv 8 0]).
    { pose proof (ASH 0 ltac:(lia) ltac:(lia)) as SB. rewrite Z.add_0_r, ArmKeepKitSAU.shad_shadow_of in SB.
      replace (8 * 0 + 8 <=? t) with true in SB by (symmetry; apply Z.leb_le; lia).
      pose proof (div8_bounds A) as D8.
      apply u8ro_byteSAU; [exact SB| rewrite shadow_of_div; unfold SHB; lia| rewrite shadow_of_div; unfold SHB; lia]. }
    assert (RSAU : ExecF.rng RNG (shadow_of A) 1).
    { rewrite <- ArmKeepKitSAU.shad_shadow_of. eapply ExecF.rng_sub'; [exact RSH|].
      unfold AsanEmbed.shlen. rewrite ?Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. }
    assert (RA16 : ExecF.rng RNG A 16) by (eapply ExecF.rng_sub'; [exact RA| lia]).
    assert (NR : 0 <= next < 2^64)
      by (eapply (arena_head_rangeSAU m next ar LA' (ac_L F) RNG (psa_m st) _ CH' HP);
          intros b Hb; apply in_or_app; left; apply in_map; apply in_or_app; right; right; exact Hb).
     
    cbn [free_blocksD].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    change (lregsSAU F SPE x1 x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 (ac_cfg F)) x24
              x28 x29 x30 x31)
      with (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) x1 x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 (ac_cfg F)) x24 x28 x29 x30 x31).
    apply (tr_E0_bodySAU RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) A next t m FR fc
             x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 (ac_cfg F)) x24 x28 x29 x30 x31);
      [exact A16| lia| lia| exact CELLS| exact RA16| exact SZA| exact RSAU|].
    intros y11. apply ExecF.evtF_done. cbv beta.
     
    eapply (free_callSAU F K SPE s sv RNG st m p A t _ (fun _ => free_blocksD afreeD ar) d _
              x5 x6 x7 y11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (ac_cfg F)) x24 x28 x29 x30 x31 next FR fc
              SP FP UW SPR HP INH MEMI STK).
    intros st1 RNG1 m1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 SOE LE MI1 ST1 PR1 KRB HP1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP) as ND.
    assert (ELB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.lb_remove p (map to_ablock (ac_lb F ++ (p, A, t) :: LA') ++ ac_fk F)
                  = map to_ablock (ac_lb F ++ LA') ++ ac_fk F)
      by exact (GzFreeListSAU.lb_remove_midS p (ac_lb F) LA' A t (ac_fk F) ND).
    rewrite ELB in PR1, HP1.
    destruct (free_keepSAU F K SPE RNG RNG1 d st st1 m m1 s sv c LA' next ar _ SP HP
                ltac:(intros b Hb; apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb]; [left| right; exact Hb];
                      rewrite map_app in Hb |- *; apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb];
                      [left; exact Hb| right; right; exact Hb])
                HP1 PR1 KRB MI1 ST1 SOE LE V S0 SZV BASE SPR CH' VHU)
      as (V1 & S01 & SZV1 & BASE1 & SPR1 & CH1 & PR1' & VHU1).
     
    cbv beta. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    apply (tr_E0_tailSAU RNG1 _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) next m1 FR fc
             (Z_to_bv 64 SAU_TR_FREE_RA) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (ac_cfg F)) x24 t3 t4 t5 t6);
      [exact NR| |].
    -  
      intros ->. apply ExecF.evtF_done. cbv beta.
      destruct ar as [|[b0 tb0] ar']; [| destruct LA' as [|[[b' A'] sz'] LA'']; cbn in CH1; [contradiction| lia]].
      destruct LA' as [|x LA'']; [| cbn in CH1; contradiction]. rewrite app_nil_r in HP1.
      cbn [free_blocksD]. apply KillKeepSA.implMDA_retDS. apply ExecF.evtF_done. cbv beta.
      split; [exact LE|].
      exists (Z_to_bv 64 SAU_TR_FREE_RA), t0, t1, t2, (Z_to_bv 64 0), a1, a2, a3, a4, a5, a6, a7, (Z_to_bv 64 0),
        t3, t4, t5, t6, FR, fc, m1.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR1| eapply presFA_trans; [exact PR0| exact PR1']]].
      exists c. split; [exact V1|]. split; [exact REL|]. split; [exact WF|]. split; [exact AR|]. split; [exact HP1|].
      split; [exact S01|]. split; [exact SZV1|]. split; [exact BASE1| exact VHU1].
    -  
      intros NZ. apply ExecF.evtF_done. cbv beta.
      eapply ImplAKit.implMDA_mono.
      { change (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) (Z_to_bv 64 SAU_TR_FREE_RA) t0 t1 t2 (Z_to_bv 64 next)
                  a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 next) (Z_to_bv 64 (ac_cfg F)) x24 t3 t4 t5 t6)
          with (lregsSAU F SPE (Z_to_bv 64 SAU_TR_FREE_RA) t0 t1 t2 (Z_to_bv 64 next) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 next)
                  (Z_to_bv 64 (ac_cfg F)) x24 t3 t4 t5 t6).
        eapply (IH LA' F K SPE RNG1 d st1 m1 m0 c next s sv); try eassumption.
        - exact (AFpZoneSAU.fpA_fpk_ok AI F RNG RNG1 RNG1 (psa_m st1) _ m1 AOK HP1 LE FP).
        - eapply presFA_trans; [exact PR0| exact PR1']. }
      cbv beta. intros r st' RNG' ms' (LE2 & REST). split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans; [exact LE| exact LE2]| exact REST].
  Qed.
  Lemma frag_E0_proofSAU : SAU_S09_E.frag_E0_stmtSAU hp AI.
  Proof.
    unfold SAU_S09_E.frag_E0_stmtSAU.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc
      SP FP EN SPR SLI DC DINV UW FRM.
    destruct EN as (c & LA & V & REL & WF & CH & HP & S0 & SZV & BASE & VHU).
    close_ctxSAU F K SPE SP.
    unfold ARM_STACK_A in ALS.
    destruct (frame_ctxSAU F K SPE RNG SP FP) as (_ & _ & RS1).
    pose proof FP as (_ & _ & _ & _ & _ & FP6 & _).
    assert (AR : 0 <= mv_arena c < 2^64).
    { eapply (arena_head_rangeSAU m _ _ LA (ac_L F) RNG (psa_m st) _ CH HP). intros b Hb. apply in_or_app. left.
      apply in_map. apply in_or_app. right. exact Hb. }
    pose proof BASE as (_ & _ & _ & _ & _ & IB1 & IB2 & IB3 & _).
    assert (WFC : vmc_wf c).
    { pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA [] m (ac_buf F)
                    ltac:(unfold LBa; rewrite app_nil_r; exact HP) ltac:(apply in_or_app; left; exact INB)) as (BK & _ & BB).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
      pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
      eapply (ArmReadLemA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF); try exact AR;
        [unfold Prelim.zlength in *; lia..| exact (proj1 (ArmReadLemA.VAT_lengthsA _ _ _ V))]. }
    pose proof SPR as (_ & SLOTS & _).
    destruct (proj1 SLI) as (_ & _ & _ & _ & _ & _ & _ & _ & SCFG & _ & _ & _ & _ & _ & _ & _ & SVA & _).
    assert (SL96 : rw_cells psegsAUS m (ac_sp F + 96) [C8 (Z_to_bv 64 (ac_cfg F))]).
    { pose proof (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 9 SLOTS)) as R.
      unfold slotsSAU_cells, slotsSAU_list in R. cbn [map firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in R.
      unfold SAU_SLOT_OFF in R. rewrite SCFG in R. replace (ac_sp F + 24 + 72) with (ac_sp F + 96) in R by lia. exact R. }
    assert (SL216 : rw_cells psegsAUS m (ac_sp F + 216) [C8 (Z_to_bv 64 (V_A F + 176))]).
    { pose proof (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 24 SLOTS)) as R.
      unfold slotsSAU_cells, slotsSAU_list in R. cbn [map firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in R.
      unfold SAU_SLOT_OFF in R. rewrite SVA in R. replace (ac_sp F + 24 + 192) with (ac_sp F + 216) in R by lia. exact R. }
    unfold arena_releaseD. apply GzFreeStepSAU.gfs_getS. cbv beta.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    change (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
      with (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24
              x28 x29 x30 x31).
    apply (tr_E0_headSAU RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (ac_cfg F) c m FR fc
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31).
    1: exact VIM.
    1: unfold V_A, SAU_V_OFF, VSIZE, SAU_V_SIZE in *; lia.
    1: exact V.
    1: exact WFC.
    1: exact FP6.
    1, 2: lia.
    1: eapply ExecF.rng_sub; [exact RS1| lia| lia].
    1: exact SL96.
    1: exact SL216.
    -  
      intros E0. apply ExecF.evtF_done. cbv beta. rewrite E0 in CH.
      destruct (d_arena d) as [|[b t] ar] eqn:EA.
      2:{ destruct LA as [|[[b' A] sz] LA']; cbn in CH; [contradiction| lia]. }
      destruct LA as [|x LA']; [| cbn in CH; contradiction]. rewrite app_nil_r in HP.
      cbn [free_blocksD]. apply KillKeepSA.implMDA_retDS. apply ExecF.evtF_done. cbv beta.
      split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
      exists x1, x5, x6, x7, (Z_to_bv 64 0), x11, x12, x13, x14, x15, x16, x17, x20, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR| apply presFA_refl]].
      exists c. split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact AR|]. split; [exact HP|].
      split; [exact S0|]. split; [exact SZV|]. split; [exact BASE| exact VHU].
    -  
      intros N0. apply ExecF.evtF_done. cbv beta.
      change (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) x1 x5 x6 x7 (Z_to_bv 64 (mv_arena c)) x11 x12 x13 x14 x15 x16 x17
                x20 (Z_to_bv 64 (ac_cfg F)) x24 x28 x29 x30 x31)
        with (lregsSAU F SPE x1 x5 x6 x7 (Z_to_bv 64 (mv_arena c)) x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 (ac_cfg F)) x24 x28 x29 x30 x31).
      eapply (e0_loopSAU (d_arena d) LA F K SPE RNG d st m m c (mv_arena c) s sv); try eassumption.
      apply presFA_refl.
  Qed.
End E0ProofSAU.
Check (@frag_E0_proofSAU : forall (rc : runConstT) (hp : option zobj -> Z -> Prop) (AI : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface rc),
  (forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m') ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv) ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv) ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv) ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv) ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv) ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) /\ fst iv <= AddrAUS.d___stack_chk_guard /\ AddrAUS.d___stack_chk_guard + 8 <= snd iv) ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) /\ fst iv <= AddrAUS.d_ofl_lock /\ (AddrAUS.d_stdout__buf + 0x428) <= snd iv) ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) /\ fst iv <= AddrAUS.img_lo /\ (AddrAUS.seg1_lo + 0x1000) <= snd iv) ->
  (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFreeIshzSAU.AFREE_ISHZ rc AI) ->
  @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg.SAU_S09_E.frag_E0_stmtSAU rc hp AI).
Print Assumptions frag_E0_proofSAU.
End ReleaseImports.

Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_E0a_walk.
Lemma e0a_ws_apartSAU : forall S1 A k,
  (A + k <= AddrAUS.d_ihdr \/ AddrAUS.d_sc_win + 8 <= A) ->
  (A + k <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent <= A) ->
  (A + k <= S1 - 4112 \/ S1 <= A) ->
  (A + k <= shadow_of (S1 - 4112) \/ shadow_of S1 <= A) ->
  disjoint_from (e0a_wsSAU S1) A k.
Proof.
  intros S1 A k H1 H2 H3 H4. unfold e0a_wsSAU. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.RESET_DEPTH_A with 4112.
  cbn [disjoint_from]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in *. repeat split; lia.
Qed.

 
Lemma e0a_ws_aboveSAU : forall S1, HIGHMEM_LO + 4112 <= S1 -> S1 <= 2^47 -> S1 mod 16 = 0 ->
  forall A k, S1 <= A -> disjoint_from (e0a_wsSAU S1) A k.
Proof.
  intros S1 H1 H2 H3 A k HA.
  pose proof (e0a_shSAU S1 H1 H2 H3) as (_ & E2 & _ & _ & _ & SL & SU).
  apply e0a_ws_apartSAU; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END, HIGHMEM_LO in *; lia.
Qed.

 
Lemma e0a_ws_imgSAU : forall S1, HIGHMEM_LO + 4112 <= S1 -> S1 <= 2^47 -> S1 mod 16 = 0 ->
  forall A k, A + k <= AddrAUS.img_hi ->
  (A + k <= AddrAUS.d_ihdr \/ AddrAUS.d_sc_win + 8 <= A) ->
  (A + k <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent <= A) ->
  disjoint_from (e0a_wsSAU S1) A k.
Proof.
  intros S1 H1 H2 H3 A k HA G1 G2.
  pose proof (e0a_shSAU S1 H1 H2 H3) as (_ & _ & _ & _ & _ & SL & _).
  apply e0a_ws_apartSAU; [exact G1| exact G2| unfold HIGHMEM_LO in *; lia| lia].
Qed.

 
Lemma e0a_ws_bandSAU : forall S1, HIGHMEM_LO + 4112 <= S1 -> S1 <= 2^47 -> S1 mod 16 = 0 ->
  forall A k, AddrAUS.img_hi <= A -> A + k <= shadow_of (S1 - 4112) -> disjoint_from (e0a_wsSAU S1) A k.
Proof.
  intros S1 H1 H2 H3 A k HA HB.
  pose proof (e0a_shSAU S1 H1 H2 H3) as (_ & E2 & _ & _ & _ & SL & SU).
  apply e0a_ws_apartSAU; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END; lia.
Qed.

 
Lemma e0a_ws_midSAU : forall S1, HIGHMEM_LO + 4112 <= S1 -> S1 <= 2^47 -> S1 mod 16 = 0 ->
  forall A k, shadow_of S1 <= A -> A + k <= S1 - 4112 -> disjoint_from (e0a_wsSAU S1) A k.
Proof.
  intros S1 H1 H2 H3 A k HA HB.
  pose proof (e0a_shSAU S1 H1 H2 H3) as (_ & E2 & _ & _ & _ & SL & SU).
  apply e0a_ws_apartSAU; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END; lia.
Qed.

 
Lemma arena_chain_munchSAU : forall W (m m' : mem) head ar (LA : list ablk3),
  VmRepA.arena_chain psegsAUS m head ar LA -> munch W m m' -> wmono psegsAUS m m' ->
  (forall b, In b LA -> disjoint_from W (ab3_addr b) (ab3_size b)) ->
  VmRepA.arena_chain psegsAUS m' head ar LA.
Proof.
  intros W m m' head ar LA CH MU WM. revert head LA CH.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH DJ; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
  exists next. split.
  - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
    pose proof (DJ (b', A, sz) (or_introl eq_refl)) as D. cbn in D.
    eapply disjoint_from_sub; [exact D| lia| cbn; lia].
  - apply IH; [exact CH'|]. intros b0 Hb0. apply DJ. right. exact Hb0.
Qed.

Section E0aProofSAU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis LR_EMPTY : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [].
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

   
  Lemma e0a_ws_blkSAU : forall S1, ATOP + 8208 <= S1 -> S1 <= 2^47 -> S1 mod 16 = 0 ->
    forall A k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk A (A + k) -> disjoint_from (e0a_wsSAU S1) A k.
  Proof.
    intros S1 H1 H2 H3 A k HB. pose proof (@ATOP_lo rc) as AL.
    assert (H0 : HIGHMEM_LO + 4112 <= S1) by (unfold HIGHMEM_LO; lia).
    pose proof (e0a_shSAU S1 H0 H2 H3) as (_ & E2 & _ & _ & _ & SL & SU).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HB.
    destruct HB as [(B1 & B2)|(B1 & B2)].
    - apply (e0a_ws_bandSAU S1 H0 H2 H3); lia.
    - apply (e0a_ws_midSAU S1 H0 H2 H3); [| lia].
      rewrite shadow_of_div. pose proof (div8_bounds S1). unfold SHB. lia.
  Qed.

   
  Lemma sys_asan_ofSAU : forall (m : mem) (RNG : footprint),
    ShadowA.shz0 psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) -> glob_shzSAU m -> rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.sys_asanA m RNG.
  Proof.
    intros m RNG SZS G R4. pose proof G as (_ & _ & SHWD).
    split; [exact SZS|]. split.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END, amem_rng, SHB; lia|]. split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END; lia|].
      exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent + 40).
      split; [reflexivity|]. split; [reflexivity|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END.
      split; [lia|]. split; [lia|].
      eapply (shw_sub psegsAUS m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)); [| | | | | exact SHWD]; unfold A_DSLC_LO, A_DSLC_HI; lia.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng. eapply rng_sub; [exact R4| zc| zc].
  Qed.

   
  Lemma rt_imem_of_aheapSAU : forall L RNG st LB (m : mem), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m.
  Proof.
    intros L RNG st LB m H. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ H) as AC.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells in AC.
    destruct AC as (_ & _ & G3 & G4 & _ & _ & G7 & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots. split; [exact G3|]. split; [exact G7| exact G4].
  Qed.

   
  Lemma aheap_e0aSAU : forall L RNG st LB (m m' : mem) S1,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m -> munch (e0a_wsSAU S1) m m' -> wmono psegsAUS m m' ->
    ATOP + 8208 <= S1 -> S1 <= 2^47 -> S1 mod 16 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m'.
  Proof.
    intros L RNG st LB m m' S1 HP MU WM H1 H2 H3.
    destruct ACI_DSLC as (iv & Hiv & I1 & I2). unfold A_DSLC_LO, A_DSLC_HI in I1, I2.
    assert (IMG : forall l h, AddrAUS.d_fa_n <= l -> h <= AddrAUS.d_environ ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) LB (ATOP + 4096) l (h - l)).
    { intros l h L1 L2. left. right. left. exists iv. split; [exact Hiv| lia]. }
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU| exact WM|].
    unfold e0a_wsSAU. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.RESET_DEPTH_A with 4112.
    apply Forall_cons; [cbn [fst snd]; apply IMG; lia|].
    apply Forall_cons; [cbn [fst snd]; apply IMG; lia|].
    apply Forall_cons; [cbn [fst snd]; apply IMG; lia|].
    apply Forall_cons; [cbn [fst snd]; apply IMG; lia|].
    apply Forall_cons; [cbn [fst snd]; apply IMG; lia|].
    apply Forall_cons; [cbn [fst snd]; left; left; lia|].
    apply Forall_cons.
    { cbn [fst snd]. right. right. left. rewrite !shadow_of_div. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB.
      clear - H1 H2 H3. Z.div_mod_to_equations. lia. }
    apply Forall_cons; [cbn [fst snd]; apply IMG; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END; lia| apply Forall_nil].
  Qed.

   
  Lemma e0a_ctx_factsSAU : forall F K SPE, spctx_okSAU F K SPE ->
    HIGHMEM_LO + 4112 <= ac_sp F /\ 2^44 <= ac_sp F /\ ac_sp F + 448 <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP + 8208 <= ac_sp F.
  Proof.
    intros F K SPE SP. close_ctxSAU F K SPE SP. unfold ARM_STACK_A in ALS.
    split; [unfold HIGHMEM_LO; lia|]. split; [lia|]. split; [lia|].
    split; [clear - Q1; Z.div_mod_to_equations; lia| lia].
  Qed.

   
  Local Ltac e0a_ctx F K SPE SP :=
    close_ctxSAU F K SPE SP; unfold ARM_STACK_A in *;
    destruct (e0a_ctx_factsSAU F K SPE SP) as (HLO & S1L & S47' & S16' & SAT);
    assert (RD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.RESET_DEPTH_A = 4112) by reflexivity;
    pose proof (e0a_shSAU (ac_sp F) HLO ltac:(lia) S16') as (SH1 & SH2 & NZ1 & NZ2 & NZ3 & SHL & SHU);
    pose proof (e0a_ws_imgSAU (ac_sp F) HLO ltac:(lia) S16') as DIMG;
    pose proof (e0a_ws_aboveSAU (ac_sp F) HLO ltac:(lia) S16') as DABV;
    pose proof (e0a_ws_bandSAU (ac_sp F) HLO ltac:(lia) S16') as DBND;
    pose proof (e0a_ws_midSAU (ac_sp F) HLO ltac:(lia) S16') as DMID;
    pose proof (e0a_ws_blkSAU (ac_sp F) SAT ltac:(lia) S16') as DBLK;
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in DIMG.

   
  Lemma spriv_e0aSAU : forall F K SPE s sv (m m' : mem),
    spctx_okSAU F K SPE -> sprivSAU F SPE s sv m -> munch (e0a_wsSAU (ac_sp F)) m m' -> wmono psegsAUS m m' ->
    sprivSAU F SPE s sv m'.
  Proof.
    intros F K SPE s sv m m' SP SPR MU WM.
    e0a_ctx F K SPE SP.
    eapply (sprivSAU_frame F K SPE s sv m m' _ SP SPR MU WM).
    - apply DABV. lia.
    - apply DBLK. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, SAU_V_OFF. lia.
    - rewrite fk_fsize_trSAU. apply DBLK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, SAU_V_OFF, SAU_V_SIZE. lia.
    - apply DMID; [lia|].
      rewrite nshz_val by lia. rewrite shadow_of_div. pose proof (div8_bounds (ac_sp F)).
      pose proof (div8_bounds (ac_sp F + (SPE - ac_sp F) - 1)). unfold SHB, HIGHMEM_LO in *. lia.
    - apply DBND.
      + rewrite shadow_of_div. pose proof (div8_bounds (ac_fr F)). unfold SHB. lia.
      + rewrite !shadow_of_div. pose proof (div8_bounds (ac_fr F)). pose proof (div8_bounds (ac_sp F - 4112)).
        change (Z.of_nat (cells_size (shcellsSAU SAU_TR_SH_LEFT))) with 4. lia.
    - apply DBND.
      + rewrite shadow_of_div. pose proof (div8_bounds (ac_fr F)). unfold SAU_TR_SH_TAIL_OFF, SHB. lia.
      + let n := eval vm_compute in (Z.of_nat (cells_size (shcellsSAU SAU_TR_SH_TAIL))) in
          change (Z.of_nat (cells_size (shcellsSAU SAU_TR_SH_TAIL))) with n.
        rewrite !shadow_of_div. pose proof (div8_bounds (ac_fr F)). pose proof (div8_bounds (ac_sp F - 4112)).
        unfold SAU_TR_SH_TAIL_OFF. lia.
  Qed.

   
  Lemma pres_e0aSAU : forall F K SPE RNG st (LA LBL : list ablk3) (m m' : mem),
    spctx_okSAU F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m ->
    munch (e0a_wsSAU (ac_sp F)) m m' -> wmono psegsAUS m m' ->
    presFA AI F (winFSAU F SPE) m m'.
  Proof.
    intros F K SPE RNG st LA LBL m m' SP HP MU WM.
    e0a_ctx F K SPE SP.
    set (W := e0a_wsSAU (ac_sp F)) in *. clearbody W.
    intros a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite Mem.wa_unsigned by lia.
    unfold aclientA, alib_w, A_DSLC_LO, A_DSLC_HI in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NV)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - eapply disjoint_outside'; [apply (DABV a 1); lia| lia].
    - assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      destruct (blkA_range AI _ _ _ F LA LBL m b HP HbL) as (BK & _ & _).
      eapply disjoint_outside'; [exact (DBLK _ _ BK)| lia].
    - pose proof (FKA b Hb) as BK. eapply disjoint_outside'; [exact (DBLK _ _ BK)| lia].
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
      eapply disjoint_outside'; [apply (DIMG a 1); lia| lia].
    - destruct Ha' as [H1|(b & Hb & Hr)].
      + eapply disjoint_outside'; [apply (DMID (shadow_of a') 1)| lia].
        * rewrite !shadow_of_div. pose proof (Z.div_le_mono (ac_sp F) a' 8 ltac:(lia) ltac:(lia)). lia.
        * rewrite !shadow_of_div. pose proof (div8_bounds a'). unfold SHB, HIGHMEM_LO in *. lia.
      + pose proof (FKA b Hb) as BK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
        eapply disjoint_outside'; [apply (DBND (shadow_of a') 1)| lia].
        * rewrite shadow_of_div. pose proof (div8_bounds a'). unfold SHB. lia.
        * rewrite !shadow_of_div. pose proof (div8_bounds a'). pose proof (div8_bounds (ac_sp F - 4112)). lia.
  Qed.

  

  Lemma base_e0aSAU : forall F K SPE RNG (d : DS) st (m m' : mem) (LA LBL : list ablk3),
    spctx_okSAU F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m ->
    BaseSAU F RNG d st m ->
    munch (e0a_wsSAU (ac_sp F)) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    stk psegsAUS m' (ac_lo F) (ac_sp F) -> stk_shz0 psegsAUS m' (ac_sp F) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.RESET_DEPTH_A ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_reset (zt_sys (d_t d))) ->
    BaseSAU F RNG (sd_t d (zt_end (d_t d))) st m'.
  Proof.
    intros F K SPE RNG d st m m' LA LBL SP HP BASE MU WM MI' ST' SZ' SC'.
    e0a_ctx F K SPE SP.
    destruct BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PENV
                      & ERRV & SYSC & SBUF). subst errv.
    set (W := e0a_wsSAU (ac_sp F)) in *. clearbody W.
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP ltac:(apply in_or_app; left; exact INB)) as (BKB & _ & _).
    pose proof (DBLK _ _ BKB) as DBUF.
    pose proof (Zle_0_nat (length (d_prog d))) as LP0. pose proof (Zle_0_nat (length (d_cfg d))) as LC0.
    assert (AEF' : VmRepA.aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d).
    { destruct AEF as (AE1 & AE2 & AE3 & (rest & LRS & AE4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [eapply rw_cells_munchD; [exact AE1| exact MU| csz; apply DIMG; lia]|].
      split; [eapply rw_cells_munchD; [exact AE2| exact MU| csz; apply DIMG; lia]|].
      split; [eapply rw_cells_munchD; [exact AE3| exact MU| csz; apply DIMG; lia]|].
      exists rest. split; [exact LRS|]. eapply rw_cells_munchD; [exact AE4| exact MU|].
      match goal with |- disjoint_from _ _ ?n => replace n with 4096 by (vm_compute; reflexivity) end.
      apply DIMG; lia. }
    assert (SO' : stdout_file m' (psa_so st)).
    { eapply stdout_file_munchA; [exact SO| exact MU| apply DIMG; lia| apply DIMG; lia]. }
    assert (PAY' : bytes_at psegsAUS m' (ac_pay F) (to_bytes (d_prog d))).
    { eapply bytes_at_munchD; [exact PAY| exact MU|]. eapply disjoint_from_sub; [exact DBUF| |];
        unfold Prelim.zlength, to_bytes in *; rewrite ?length_map; lia. }
    assert (CFG' : bytes_at psegsAUS m' (ac_cfg F) (to_bytes (d_cfg d))).
    { eapply bytes_at_munchD; [exact CFG| exact MU|]. eapply disjoint_from_sub; [exact DBUF| |];
        unfold Prelim.zlength, to_bytes in *; rewrite ?length_map; lia. }
    assert (ERR' : rw_cells psegsAUS m' RERRNO_A [C4 (Z_to_bv 64 (zt_errno (d_t d)))]).
    { eapply rw_cells_munchD; [exact ERR| exact MU| unfold RERRNO_A; csz; apply DIMG; lia]. }
    assert (SPC' : astdout_ptr_cells m').
    { destruct SPC as [U1 U2]. unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *.
      split; [eapply rw_cells_munchD; [exact U1| exact MU| csz; apply DIMG; lia]|].
      eapply rw_cells_munchD; [exact U2| exact MU| csz; apply DIMG; lia]. }
    assert (AUX' : rauxv_okA m' (ac_ab F)).
    { destruct AUX as (av & vs & r & rnd & XC & XB1 & XB2 & XAT & XBA & XR1 & XBR & XR2 & XS).
      exists av, vs, r, rnd.
      split; [eapply rw_cells_munchD; [exact XC| exact MU| unfold RAUXV_CELL; csz; apply DIMG; lia]|].
      split; [eapply bytes_at_munchD; [exact XB1| exact MU| apply DABV; lia]|].
      split; [eapply bytes_at_munchD; [exact XB2| exact MU| apply DABV; lia]|].
      repeat (split; [assumption|]). exact XS. }
    assert (RTC' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|].
      intros x Hx. eapply disjoint_outside'; [apply (DIMG x 1); lia| lia]. }
    assert (SZ0' : stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. rewrite RD in SZ'. unfold ARM_STACK_A in *.
      assert (P1 : shz0 psegsAUS m' (ac_sp F - 131072) (131072 - 4112)).
      { eapply shz0_munchA; [eapply (shz0_sub psegsAUS m (ac_sp F - 131072) 131072); [lia| lia| lia| lia| lia| exact SZ0]| exact MU|].
        apply DBND.
        - rewrite shadow_of_div. pose proof (div8_bounds (ac_sp F - 131072)). unfold SHB. lia.
        - rewrite nshz_val by lia. rewrite !shadow_of_div. clear - S16' S1L. Z.div_mod_to_equations. lia. }
      pose proof (shz0_app psegsAUS m' (ac_sp F - 131072) (131072 - 4112) 4112) as P2.
      replace (ac_sp F - 131072 + (131072 - 4112)) with (ac_sp F - 4112) in P2 by lia.
      replace (131072 - 4112 + 4112) with 131072 in P2 by lia.
      apply P2; [lia| lia| lia| clear - S16'; Z.div_mod_to_equations; lia| clear - S16'; Z.div_mod_to_equations; lia
                | lia| exact P1| exact SZ']. }
    assert (SW' : stk_shw psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    assert (GLOB' : glob_shzSAU m').
    { apply (GS_FRAME m m' GLOB). intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
      split; [| intros X; apply WM; exact X]. apply MU.
      pose proof (div8_bounds a) as D8. rewrite (shadow_of_div a).
      rewrite Mem.wa_unsigned by (unfold SHB; lia).
      eapply disjoint_outside'; [apply (DBND (a / 8 + SHB) 1)| lia]; unfold SHB in *; lia. }
    assert (PENV' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA RNG m').
    { destruct PENV as (PM & PR). split; [| exact PR].
      destruct PM as (ASH & (can & SS1 & SS2) & (SHC & LTC) & STRS).
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashsafe.
        repeat split; apply DIMG; lia. }
      split.
      { exists can.
        split; [eapply rw_cells_transport; [exact SS1| exact MU| exact WM| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp; csz; apply DIMG; lia]|].
        eapply rw_cells_transport; [exact SS2| exact MU| exact WM| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard; csz; apply DIMG; lia]. }
      split.
      { split; [| exact LTC]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.shclean_transport; [exact SHC| exact MU| exact WM| | exact LTC].
        apply DBND; [zc|].
        match goal with |- ?x + (?y - ?x) <= _ => assert (E : y <= 2^40) by zc end. lia. }
      eapply Forall_impl; [| exact STRS]. intros [a str] (B & FBz & A1 & A2 & U & AW).
      cbn [fst snd] in B, FBz, A1, A2, U, AW |- *.
      split; [| split; [exact FBz| split; [exact A1| split; [exact A2| split]]]].
      - eapply bytes_at_munchD; [exact B| exact MU|]. rewrite length_app.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb. rewrite length_map. cbn [length].
        unfold Prelim.zlength in *. apply DIMG; lia.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. unfold Prelim.zlength in *.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        pose proof (div8_bounds a). pose proof (div8_bounds (a + Z.of_nat (length str) + 1 - 1)).
        apply DBND; lia.
      - destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW0). split; [exact AR|]. split; [exact AN|].
        exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SW0| exact WM]. }
    assert (SBUF' : sbufs_cellsA m').
    { eapply sbufs_cellsA_munch; [exact SBUF| exact MU| apply DIMG; lia| apply DIMG; lia| apply DIMG; lia| apply DIMG; lia]. }
    exists (Z_to_bv 64 (zt_errno (d_t d))).
    refine (conj AEF' (conj SO' (conj PAY' (conj CFG' (conj IB1 (conj IB2 (conj IB3 (conj ERR' (conj SPC' _))))))))).
    exact (conj MI' (conj ST' (conj AUX' (conj RTC' (conj SZ0' (conj SW' (conj GLOB' (conj PENV' (conj eq_refl (conj SC' SBUF')))))))))).
  Qed.

   
  Lemma frag_E0a_proofSAU : SAU_S09_E.frag_E0a_stmtSAU librep hp AI.
  Proof.
    unfold SAU_S09_E.frag_E0a_stmtSAU.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc
      SP FP MI SPR SLI DC HK SL FRM.
     
    destruct MI as (c & LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                    & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & MREST).
    destruct (LR_EMPTY _ _ _ _ _ LR HK) as [-> DB0].
    destruct SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & C1 & C2 & C3 & C4
                     & J1 & J2 & J3).
    destruct SL as ((armed & ARB & ARMC) & FAR & (ih & CIH)).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
     
    pose proof GLOB as (_ & (_ & _ & SZI0 & _) & SHWD).
    e0a_ctx F K SPE SP.
    destruct (frame_ctxSAU F K SPE RNG SP FP) as (_ & _ & RS1).
    pose proof (al_top_speSAU F K SPE SP) as ATS.
    assert (HP0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m)
      by (rewrite app_nil_r in HP; exact HP).
    pose proof SPR as (_ & SLOTS & _).
    pose proof (rw_cells_takeSAU _ _ _ 4 (rw_cells_skipSAU _ _ _ 25 SLOTS)) as SLW.
    unfold slotsSAU_cells, slotsSAU_list in SLW. cbn [map firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SLW.
    destruct (proj1 SLI) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SWI & SDI & SOI & SII & _).
    rewrite SWI, SDI, SOI, SII in SLW. unfold SAU_SLOT_OFF in SLW.
    replace (ac_sp F + 24 + 200) with (ac_sp F + 224) in SLW by lia.
    assert (BASE : BaseSAU F RNG d st m).
    { exists errv. repeat (split; [assumption|]). exact SBUF. }
     
    change (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
      with (lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31).
    eapply (tr_E0aSAU RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (ac_lo F)
              (Z_to_bv 64 (A4 + 16)) (Z_to_bv 64 (A3 + 16)) (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 (A1 + 16)) ih (zt_sys (d_t d))
              m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31).
    1: exact ALO.
    1: rewrite RD; lia.
    1: exact S47'.
    1: exact S16'.
    1: exact STK.
    1: unfold stk_shz0 in *; rewrite RD;
         eapply (shz0_sub psegsAUS m (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SZ0]; unfold ARM_STACK_A; lia.
    1: exact SLW.
    1: exact C4.
    1: exact C3.
    1: exact C2.
    1: exact C1.
    1: exact CIH.
    1: apply shz0_shz; [lia| lia| exact SZI0].
    1: { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB; lia|]. split; [lia|].
         exists AddrAUS.d_ihdr, (AddrAUS.d_ihdr + 64). split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
         change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
         eapply (shw_sub psegsAUS m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)); [| | | | | exact SHWD]; unfold A_DSLC_LO, A_DSLC_HI; lia. }
    1: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng; eapply rng_sub; [exact FP4| zc| zc].
    1: exact SYSC.
    1: { apply (sys_asan_ofSAU m RNG); [shelve | exact GLOB | exact FP4]. }
    1: exact RTC.
    1: exact (rt_imem_of_aheapSAU _ _ _ _ _ HP).
    1: exact MEMI.
    1: exact FP3.
    1: eapply rng_sub; [exact FP1| lia| lia].
    1: eapply rng_sub; [exact RS1| lia| lia].
     
    intros m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 Z1 Z2 Z3 Z4 ZI SC' MU WM MI' ST' SZ'.
    apply ExecF.evtF_done.
    exists y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|].
    split; [| split].
    -  
      exists c, LA.
      split.
      { unfold VAT in *. eapply rw_cells_munchD; [exact V| exact MU|]. rewrite vcells_size. apply DBLK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, V_A, SAU_V_OFF, VSIZE. lia. }
      split; [exact REL|].
      split; [destruct WF; constructor; dvcbnA; assumption|].
      split.
      { eapply arena_chain_munchSAU; [exact CH| exact MU| exact WM|]. intros b Hb.
        assert (HbL : In b (ac_lb F ++ LA ++ [])) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
        destruct (blkA_range AI _ _ _ F LA [] m b HP HbL) as (BK & _ & _). exact (DBLK _ _ BK). }
      split; [exact (aheap_e0aSAU _ _ _ _ m m' (ac_sp F) HP0 MU WM ltac:(lia) ltac:(lia) S16')|].
      split.
      { split; [exists armed; split; [exact ARB| eapply rw_cells_munchD; [exact ARMC| exact MU| csz; apply DIMG; lia]]|].
        split; [eapply rw_cells_munchD; [exact FAR| exact MU| csz; apply DIMG; lia]|].
        split; [exact ZI|]. split; [exact Z4|]. split; [exact Z3|]. split; [exact Z2| exact Z1]. }
      split.
      { eapply shz0_munchA; [exact SHZV| exact MU|]. apply DBND.
        - rewrite shadow_of_div. pose proof (div8_bounds (V_A F)). unfold SHB. lia.
        - rewrite nshz_val by (unfold V_A, SAU_V_OFF, SAU_V_SIZE; lia). rewrite !shadow_of_div.
          pose proof (div8_bounds (V_A F)). pose proof (div8_bounds (V_A F + SAU_V_SIZE - 1)).
          pose proof (div8_bounds (ac_sp F - 4112)). unfold SAU_V_SIZE in *. lia. }
      split; [exact (base_e0aSAU F K SPE RNG d st m m' LA [] SP HP BASE MU WM MI' ST' SZ' SC')|].
      eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl].
    - exact (spriv_e0aSAU F K SPE s sv m m' SP SPR MU WM).
    - exact (pres_e0aSAU F K SPE RNG st LA [] m m' SP HP MU WM).
    Unshelve. destruct GLOB as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSYS & _) & _); exact GSYS.
  Qed.
End E0aProofSAU.
Check (@frag_E0a_proofSAU : forall (rc : runConstT) (librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) (hp : option zobj -> Z -> Prop) (AI : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface rc),
  (forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = []) ->
  (forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m') ->
  (exists iv, In iv (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci rc AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv) ->
  @SAU_S09_E.frag_E0a_stmtSAU rc librep hp AI).
Print Assumptions frag_E0a_proofSAU.
