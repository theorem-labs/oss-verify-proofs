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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsGuardAU GzipParamsBodyAU GzipParamsFrameAU GzipParamsUpdateAU.
Import ListNotations.
Local Open Scope Z_scope.
Module S := GzSetparamsSAU.
Module G := GzCallInstSAU.
Module Rep := GzRepsCAU.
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

  Theorem finish L R m st d LB blocks FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fr
    link t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 r0 r6 junk lo B p lv sv g :
    0<p -> 80<=depth -> gz_s32 lv -> gz_s32 sv ->
    pre L R m st d LB blocks FK ra sp tp fc lo B -> handle m d blocks p g ->
    rw_cells segs m (bv_unsigned sp-80) (Frame.saved junk [s7;s6;s5;s4;s3;s2;s1;s0;ra]) ->
    evtF segs R (finish_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB blocks FK
      p g lo m B d ((0,gz_set_strategy sv (gz_set_level lv g)),d) st R)
      (MS (mkR link (wz (bv_unsigned sp-80)) gp tp t0 t1 t2 r0 (wz sv) a0 (wz p) a2 a3 a4 a5 a6 a7
        (wz lv) (wz (p+96)) (wz p) (wz SHB) r6 (wz (shadow_of (p+96)))
        s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 0x1ac) fc None m (seg_rom segs)).
  Proof.
    intros positive room lr sr entry (mode & rep & have & writer & heap) saved.
    pose proof (geometry depth ticks 80 L R m st d LB blocks FK ra sp tp fc lo B p g ltac:(lia) entry rep heap)
      as (inv & stack & avail & floor & fits & stk_rng & img & base & fp & sep & [p0 top] & bounds).
    pose proof entry as [(_ & _ & _ & _ & spB & _) (_ & align & _ & _ & Btop & _ & _ & _ & _ & _ & _ & stack_top & _)].
    pose proof rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & facts).
    assert (ordinary:gz_blkA m p) by tauto.
    destruct self as (ks & found & addr & len).
    assert (listed:In ks blocks) by (eapply LibBlkMapA.bmapA_In;exact found).
    pose proof (GzipParamsGuardAU.handle_fields_after [] R m m _ _ _ _ _ rep fp
      (munch_refl [] m) (wmono_refl segs m) I (fun _ _ => I)) as (_ & _ & _ & _ & level & strategy & _).
    assert (sp_hi:bv_unsigned sp<=2^47) by (pose proof (@ATOP_hi rc);lia).
    eapply Body.store with (level:=gz_level g)(strategy:=gz_strategy g);
      first [eassumption|exact (proj2 (proj2 (proj2 (proj2 level))))|exact (proj2 (proj2 (proj2 (proj2 strategy))))|
        solve [pose proof (@ATOP_hi rc);lia]|idtac].
    intros mf mu mono invf lcell scell.
    assert (stack1:stk segs mf lo (bv_unsigned sp-80)).
    { eapply stk_transport_disjoint;[|exact mu|exact mono|cbn [disjoint_from fst snd];auto with zarith].
      destruct stack as (low & high & bytes). split;[lia|]. split;[lia|]. intros a h;apply bytes;lia. }
    assert (saved1:rw_cells segs mf (bv_unsigned sp-80) (Frame.saved junk [s7;s6;s5;s4;s3;s2;s1;s0;ra])).
    { eapply rw_cells_transport;[exact saved|exact mu|exact mono|]. cbn [disjoint_from fst snd];auto with zarith. }
    eapply Frame.leave with (lo:=lo);first [eassumption|lia|idtac].
    - eapply rng_sub;[exact stk_rng|lia|lia].
    - intro full. apply evtF_done. exists t0,t1,t2,(wz (p+100)),a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr,fc,mf,blocks.
      split;[now rewrite Z_to_bv_bv_unsigned|].
      assert (allowed:GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB blocks FK) lo (bv_unsigned sp)
        (window d blocks p g) [(p+96,p+104)]).
      { constructor;[|constructor]. right. split;[exists ks|intros a h;left;change (p+96<=a<p+104) in h;lia]. split;[|cbn;lia].
        unfold GzCallAU.gz_blocksA. apply in_or_app;left;apply in_map,in_or_app;now right. }
      assert (written:shared S.cpostA depth sp tp L R LB blocks FK (window d blocks p g) lo m st d mf blocks fc B R).
      { apply (GzDpostSeqAU.gz_call_post_wrA segs AddrAUS.img_lo AddrAUS.img_hi
          aheap (G.gzc_apresA AI) G.gzc_sched_repA G.gzc_sched_fpA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA G.gzc_sys_cellsA
          G.gzc_errno_addrA G.gzc_sys_fpA G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA reserve
          (G.gzc_aheap_wrA AI) (G.gzc_aheap_below_lawA AI) (G.gzc_apres_wr_lawA AI) (G.gzc_rauxv_wrA AI) (G.gzc_sched_wrA AI)
          (G.gzc_rt_wrA AI) (G.gzc_glob_wrA AI) (G.gzc_stksh_wrA AI) G.gzc_sys_pre_lawA G.gzc_errno_cell_lawA (G.gzc_sys_wrA AI)
          (G.gzc_errno_wrA AI) depth _ L R m mf st d LB blocks FK ra sp tp fc lo B lo (window d blocks p g) [(p+96,p+104)] entry);
          first [exact mu|exact mono|exact allowed|exact invf|exact full|lia]. }
      split;[exact written|]. split;[intros key item seen;now left|].
      split;[intros bid entry_value k hx outside hk;exact (LibBlkMapA.bmapA_In _ _ _ _ hk)|].
      eapply GzipParamsUpdateAU.write_handle;[|exact mode|exact lr|exact sr| |exact mu|exact mono|exact lcell|exact scell].
      + split;[|exact heap]. split;[exact rep|]. split;[rewrite mode;discriminate|auto].
      + intros k hin. destruct (bounds k (in_or_app _ _ _ (or_intror hin))) as (ka & sz & hi).
        pose proof (@ATOP_hi rc);lia.
  Qed.
End Return.
