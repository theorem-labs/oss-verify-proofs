(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSetparamsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU AddrAUS GzSetparamsSAU
  GzCallInstSAU PinnedWriteAU GzRepsCAU GzEntryKitAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU GzSlotLeafSA GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsBodyAU GzipParamsFrameAU GzipParamsStoreAU
  GzipParamsResumeAU GzipParamsComposeAU GzipParamsWriterAU GzipParamsDeflateInputAU
  GzipParamsDeflatePostAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsStmtA.
#[local] Abbreviation native_stack := ZdParamsStmtA.PARAMS_STACK_A.
Import ListNotations.
Local Open Scope Z_scope.
Module S := GzSetparamsSAU.
Module G := GzCallInstSAU.
Module Rep := GzRepsCAU.
Module Input := GzipParamsDeflateInputAU.
Module Body := GzipParamsBodyAU.
Module Frame := GzipParamsFrameAU.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Local Notation pc offset := (wz (addr! (AddrAUS.f_gzsetparams + offset + 8))).

Section Return.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  Variables depth ticks:Z.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation aheap := (G.gzc_AHEAPA AI).
  #[local] Abbreviation reserve := (fun L => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L resv).
  #[local] Abbreviation pre := (S.cpreA aheap G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA
    G.gzc_errno_addrA G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA reserve depth ticks).
  #[local] Abbreviation shared f := (f aheap (G.gzc_apresA AI) G.gzc_sched_repA G.gzc_sched_fpA
    G.gzc_rauxv_okA G.gzc_sys_cellsA G.gzc_errno_addrA G.gzc_sys_fpA G.gzc_rt_cellsA G.gzc_glob_shzA).
  #[local] Abbreviation bmap d blocks := (LibBlkMapA.bmapA (DState.d_blocks d) blocks).
  #[local] Abbreviation window d blocks p g := (GzStateBlkA.gzfpA (bmap d blocks) p g).
  #[local] Abbreviation handle := (PinnedWriteAU.gz_whandleAU Rep.gz_defrepCA Rep.gz_infrepCA).
  #[local] Abbreviation geometry := (GzEntryKitAU.gz_entryA aheap G.gzc_sched_repA G.gzc_rauxv_okA
    G.gzc_sys_preA G.gzc_errno_preA G.gzc_sys_cellsA G.gzc_errno_addrA G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA
    ArmStmtSAU.atraces_okA reserve Rep.gz_defrepCA Rep.gz_infrepCA G.gzc_sys_pre_lawA
    (G.gzc_aheap_below_lawA AI) (G.gzc_aheap_fp_lawA AI) G.gzc_rt_shbase_lawA).
  #[local] Abbreviation finish_post := (shared S.gzsetparams_postA Rep.gz_defrepCA Rep.gz_infrepCA GzRhinvCAU.gz_rhinvCA depth).

  Theorem run L R m st d LB bs FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fr
    t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 r0 r6 junk lo B p lv sv g :
    depth mod 8=0 -> 80+native_stack<=depth -> 0<p -> gz_s32 lv -> gz_s32 sv ->
    pre L R m st d LB bs FK ra sp tp fc lo B -> handle m d bs p g ->
    GzipRuntimePinAU.pin segs AciLocaleSAU.LOCP_SAU m tp ->
    rw_cells segs m (bv_unsigned sp-80) (Frame.saved junk [s7;s6;s5;s4;s3;s2;s1;s0;ra]) ->
    gz_size g<>0 -> gz_avail_in g=0 -> gz_direct g=0 ->
    (forall ni,GzipParamsDeflateSpecAU.native AI ni) ->
    evtF segs R (finish_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK
      p g lo m B d ((0,gz_set_strategy sv (gz_set_level lv (GzSetparamsM.params_step g lv sv))),d) st R)
      (MS (mkR (pc 0x1a8) (wz (bv_unsigned sp-80)) gp tp t0 t1 t2 r0 (wz sv) (wz (p+136))
        (wz lv) (wz sv) a3 a4 a5 a6 a7 (wz lv) (wz (p+96)) (wz p) (wz SHB) r6 (wz (shadow_of (p+96)))
        s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_deflateParams) fc None m (seg_rom segs)).
  Proof.
    intros aligned room positive lr sr entry live pin saved size empty direct machine.
    pose proof live as (_ & rep & _ & _ & heap).
    assert (atleast:8<=native_stack) by (apply Z.leb_le;reflexivity).
    pose proof (geometry depth ticks 80 L R m st d LB bs FK ra sp tp fc lo B p g ltac:(lia) entry rep heap)
      as (inv & full & avail & _ & _ & _ & image_fp & _).
    assert (stack:stk segs m lo (bv_unsigned sp-80)).
    { destruct full as (low & high & bytes). split;[lia|]. split;[lia|]. intros a h;apply bytes;lia. }
    set (sp1:=wz (bv_unsigned sp-80)).
    set (bk:=pc 0x1a8).
    destruct (Input.at_site resv depth ticks L R st d LB bs FK m fr fc ra sp gp tp t0 t1 t2 r0 (wz sv)
      a3 a4 a5 a6 a7 (wz lv) (wz (p+96)) (wz p) (wz SHB) r6 (wz (shadow_of (p+96))) s8 s9 s10 s11 t3 t4 t5 t6
      lo B p g lv sv entry room stack live size empty direct lr sr machine)
      as (z & ds & ni & b & os & k & q & stream & output & found & next_out & ni_bound & cell & run).
    eapply evtF_cut;[exact run|].
    intros mx raw. fold sp1 bk in raw.
    assert (inner:S.cpreA aheap G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA
      G.gzc_errno_addrA G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA reserve
      8 ticks L R m st d LB bs FK bk sp1 tp fc lo B).
    { unfold sp1. eapply (GzipParamsWriterAU.callee_pre resv depth ticks);first [exact entry|exact inv|exact stack|lia|reflexivity]. }
    destruct (GzipParamsDeflatePostAU.canonical resv 8 ticks L R st d LB bs FK m p g z ds ni b os k q lv sv
      fr bk sp1 gp tp fc B r0 (wz sv) (wz lv) (wz (p+96)) (wz p) (wz SHB) r6 (wz (shadow_of (p+96)))
      s8 s9 s10 s11 lo mx ltac:(lia) inner live size empty direct stream output found next_out cell raw)
      as (updated & called & bkeep & lkeep & clock & same & ids).
    unfold Input.returned in raw. match type of raw with context [let '(_,_) := ?x in _] => destruct x as [ds1 zr] end.
    destruct raw as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & fx & mf & -> & _).
    cbn [ms_mem ms_fcsr] in updated,called.
    destruct (GzipParamsResumeAU.nested resv depth ticks aligned 8 ticks L R R m mf st st d d LB bs bs FK
      ra sp tp fc fx lo B p g _ entry pin live called ltac:(lia) eq_refl ltac:(lia) saved eq_refl eq_refl eq_refl ltac:(lia))
      as (outer & resumed & pinf & kept).
    unfold bk. rewrite (ret_pc_even (addr! (AddrAUS.f_gzsetparams+0x1a8+8)) ltac:(lia) eq_refl).
    eapply Body.params_return;[exact image_fp|].
    set (gx:=GzSetparamsM.params_step g lv sv) in *.
    eapply (evtF_mono segs R (finish_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK
      p gx lo mf B d ((0,gz_set_strategy sv (gz_set_level lv gx)),d) st R)).
    - eapply (GzipParamsStoreAU.finish resv depth ticks);first [exact positive|lia|exact lr|exact sr|exact resumed|exact updated|exact kept].
    - intros final post. eapply (GzipParamsComposeAU.combine resv depth ticks) with (g1:=gx)(d1:=d)(m1:=mf)(R1:=R)(bs1:=bs)(st1:=st)(fc1:=fx);[exact entry|lia| |lia|intros id v small h;exact h|exact post].
      exact (conj outer (conj bkeep (conj lkeep (conj clock (conj same ids))))).
  Qed.
End Return.
