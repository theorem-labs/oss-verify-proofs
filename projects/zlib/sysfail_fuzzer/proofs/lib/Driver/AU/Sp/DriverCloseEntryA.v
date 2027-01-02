(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzInHeapSA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzCloseM GzStateS SysState GzBoundS SysAbsentOk AstrOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU SchedRepSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverClosePreA DriverRuntimeKitA DriverCloseDepthA LibRepA LblNoDupA GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAUx GzCallInstSAU GzCloseFullSAU GzRepsCAU LibRepFullA LocPin0SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From stdpp Require base.

Section Site.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Local Notation AI := (@AInstanceFSAU.AI_SA rc).
  Local Notation HP := LibRepA.hpA.
  Local Notation depth := DriverCloseDepthA.depth.

  Definition close_pre := @GzCloseFullSAU.gzclose_preA rc (GzCallInstSAU.gzc_AHEAPA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv) GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA depth.

  Theorem from_site HA (F : actxA) RNG i pv g (d : DS) st m (c : vmc) (LA LBL : list ablk3)
    (ra sp : word) (fc : bv 32) :
    actx_siteA F -> fpA F RNG -> ArmStmtSAUx.MemInvKcA (LibRepFullA.librepFullAH HA) HP AI F RNG i pv d st m c LA LBL ->
    dinv d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> AMalloc_iface.aresv_ok (ac_L F) resv ->
    ac_sp F - ARM_STACK_A + depth <= bv_unsigned sp <= ac_sp F ->
    bv_unsigned sp + 16 < ABase.al_top (ac_L F) -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc -> GzLocaleP.LOCALE_OK psegsAUS m (Z_to_bv 64 ABase.ATP) ->
    DriverRuntimeKitA.kit m -> d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
    0 < pv < 2^64 /\
    LocPin0SAU.gz_locale_pin0A psegsAUS AciLocaleSAU.LOCP_SAU m (Z_to_bv 64 ABase.ATP) /\
    close_pre (ac_L F) RNG m st (hclr i d) (ac_lb F ++ LA) LBL (ac_fk F) pv g ra sp
      (Z_to_bv 64 ABase.ATP) fc (ac_lo F) (ac_ab F).
  Proof.
    intros site fp mk di slot res stack top aligned ret frm locale kit ticks.
    pose proof mk as (er & _ & _ & _ & _ & _ & heap & lr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rt & _).
    destruct lr as (statics & (trep & slots) & blocks & perm & apart & count & h16 & p16 & rest).
    pose proof slot as selected. rewrite nthN_nth in selected.
    assert (in_slot : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16); [assumption|].
      rewrite nth_overflow in selected by lia. discriminate. }
    specialize (slots _ in_slot). unfold LibRepA.slot_repA in slots. rewrite selected in slots.
    assert (word_at : nth (N.to_nat i) (set_nthN i (pws c) pv) 0 = pv).
    { rewrite set_nthN_set_nth. apply nth_set_nth_same. rewrite length_set_nthN in p16. lia. }
    rewrite word_at in slots. destruct slots as (_ & range & handle & _).
    split; [exact range|]. split.
    - exact (proj2 (DriverRuntimeKitA.original _ kit)).
    - split.
      + pose proof (DriverClosePreA.from_site resv _ _ F RNG i pv d st m c LA LBL ra fc (bv_unsigned sp) depth
          GzCloseM.GZCLOSE_TICKS_S site fp mk blocks di ticks res ltac:(unfold depth, DriverCloseDepthA.depth; lia)
          stack top aligned ret frm locale) as make_pre.
        rewrite Z_to_bv_bv_unsigned in make_pre. apply make_pre.
        exact rt.
      + split; [exact handle|].
        apply (GzInHeapSA.gz_in_heap_slotSA d LBL i g slot (proj2 (di_ids _ di)) perm blocks).
        exact (LblNoDupA.lbl_ptr_nodupA (ac_lb F) LA LBL (ac_fk F) (AMalloc_iface.AI_hb_ids AI _ _ _ _ _ heap)).
  Qed.
  Lemma model_ok L RNG m st d LB LBL FK pv g ra sp tp fc lo B :
    close_pre L RNG m st d LB LBL FK pv g ra sp tp fc lo B ->
    GzCloseRunS.gzclose_ok g.
  Proof.
    intros (_ & (obj & reader & writer) & owned & _).
    destruct obj as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
      _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & msg & _) & buf & mode & _).
    unfold GzCloseRunS.gzclose_ok. split; [exact (proj1 (base.NoDup_ListNoDup _) owned)|]. split; [|split].
    - destruct mode as [e|e].
      + left. split; [exact e|exact (proj1 (reader e))].
      + right. split; [exact e|exact (proj1 (proj2 (writer e)))].
    - intro size. apply buf. unfold GzStateP.gz_bufs. rewrite size. reflexivity.
    - intro memerr. unfold GzStateAU.msg_okA in msg. destruct (GzStateS.gz_msg g); [reflexivity|].
      exfalso. now apply (proj1 msg).
  Qed.

  Lemma owned_window L RNG m st d LB LBL FK pv g ra sp tp fc lo B :
    close_pre L RNG m st d LB LBL FK pv g ra sp tp fc lo B ->
    forall a, (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) pv g a \/
               GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (d_blocks d) LBL) [GzStateS.gz_self g] a) ->
      exists b k, In b (GzStateS.gz_blks g) /\ LibBlkMapA.bmapA (d_blocks d) LBL b = Some k /\
        LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.
  Proof.
    intros (_ & (obj & _) & _) a [[range|(b & k & own & _ & found & range)]|(b & k & [<-|[]] & found & range)].
    - destruct obj as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
        (k & found & addr & len) & _).
      exists (GzStateS.gz_self g), k. split; [now left|]. split; [exact found|]. lia.
    - exists b, k. easy.
    - exists (GzStateS.gz_self g), k. split; [now left|easy].
  Qed.
End Site.
