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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsGuardAU GzipParamsBodyAU GzipParamsFrameAU.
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

  Theorem finish (from_zero:bool) inner L R Rx m mx st sx d dx LB blocks next_blocks FK
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fx fr
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 junk lo B p level strategy g gx :
    let link := if from_zero then pc 0x13c else pc 0x18c in
    let frame_sp := wz (bv_unsigned sp-80) in
    0<p -> 0<inner -> inner mod 8=0 -> 80+inner <= depth ->
    pre L R m st d LB blocks FK ra sp tp fc lo B ->
    handle m d blocks p g ->
    rw_cells segs m (bv_unsigned sp-80) (Frame.saved junk [s7;s6;s5;s4;s3;s2;s1;s0;ra]) ->
    shared S.cpostA inner frame_sp tp L R LB blocks FK (window d blocks p g) lo m sx dx mx next_blocks fx B Rx ->
    GzCallAU.gz_bkeepA d dx blocks (window d blocks p g) ->
    GzCallAU.gz_lkeepA d dx blocks next_blocks -> handle mx dx next_blocks p gx ->
    evtF segs Rx (finish_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB blocks FK
      p g lo m B d ((gz_err gx,gx),dx) sx Rx)
      (MS (mkR link frame_sp gp tp t0 t1 t2 (wz (p+120)) (wz strategy) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
        (wz level) (wz (p+96)) (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+96)))
        s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc link) fx None mx (seg_rom segs)).
  Proof.
    intros link frame_sp ppos inner0 aligned room entry (wm & rep & have & writer & heap) saved called
      blocks_kept listed (wmx & repx & havex & writerx & heapx).
    pose proof (geometry depth ticks 80 L R m st d LB blocks FK ra sp tp fc lo B p g ltac:(lia) entry rep heap)
      as (_ & _ & avail & floor & _ & _ & _ & _ & _ & _ & [pos top] & _).
    pose proof entry as [(_ & _ & _ & _ & spB & _ & _ & _ & _ & _ & _ & _ & _ & _ & fp0 & _)
      (_ & _ & _ & _ & high & _ & _ & _ & _ & _ & _ & stack_top & _)].
    pose proof rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
    assert (owned:forall a,window d blocks p g a -> exists k,In k (LB++blocks) /\
      LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros a [inside|(b & k & member & neq & at_b & inside)].
      - destruct self as (k & at_b & start & cap). exists k.
        split;[apply in_or_app;right;eapply LibBlkMapA.bmapA_In;exact at_b|lia].
      - exists k. split;[apply in_or_app;right;eapply LibBlkMapA.bmapA_In;exact at_b|exact inside]. }
    destruct (GzipErrorDeniedAU.caller_return resv depth ticks 80 inner L R Rx m mx st sx d dx
      LB blocks next_blocks FK ra sp tp fc fx lo B _ _ inner0 aligned ltac:(lia) eq_refl room entry called owned saved eq_refl)
      as (outer & frame).
    pose proof called as [(fpk & inv & stack & _ & arena & _) _].
    assert (qval:bv_unsigned frame_sp=bv_unsigned sp-80)
      by (unfold frame_sp;apply unsigned_lit;pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia).
    rewrite qval in stack.
    assert (foot:gz_fpA Rx p).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzSlotLeafSA.gz_fp_of_heapA;[exact arena| |exact repx|exact heapx].
      intros k member. unfold GzCallAU.gz_blocksA. apply in_or_app;left;apply in_map,in_or_app;now right. }
    pose proof (GzipParamsGuardAU.handle_fields_after [] Rx mx mx _ _ _ _ _ repx foot
      (munch_refl [] mx) (wmono_refl segs mx) I (fun _ _ => I)) as (_ & error_cell & _).
    pose proof (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L R Rx lo
      ltac:(apply Z.leb_le;reflexivity) ltac:(apply Z.leb_le;reflexivity) floor fpk fp0) as (stack_fp & _ & image_fp & _).
    assert (sp_hi:bv_unsigned sp<=2^47) by (pose proof (@ATOP_hi rc);lia).
    assert (frame_fp:rng Rx (bv_unsigned sp-80) 80) by (eapply rng_sub;[exact stack_fp|lia|lia]).
    assert (leave:
      evtF segs Rx (finish_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB blocks FK
        p g lo m B d ((gz_err gx,gx),dx) sx Rx)
        (MS (mkR link frame_sp gp tp t0 t1 t2 (wz (p+120)) (wz strategy) (wz (gz_err gx)) (wz p) (wz (-1))
          a3 a4 a5 a6 a7 (wz level) (wz (p+96)) (wz p) (wz SHB) (wz (shadow_of (p+120)))
          (wz (shadow_of (p+96))) s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 0x200) fx None mx (seg_rom segs))).
    { unfold frame_sp. eapply Frame.leave with (lo:=lo);first [eassumption|lia|idtac].
      intro released. apply evtF_done. exists t0,t1,t2,(wz p),(wz (-1)),a3,a4,a5,a6,a7,t3,t4,t5,t6,fr,fx,mx,next_blocks.
      split;[now rewrite Z_to_bv_bv_unsigned|]. split;[exact outer|]. split;[exact blocks_kept|]. split;[exact listed|].
      split;[|exact heapx]. split;[exact repx|]. split;[rewrite wmx;discriminate|auto]. }
    destruct from_zero;unfold link;unfold link in leave.
    - rewrite (ret_pc_even (addr! (AddrAUS.f_gzsetparams+0x13c+8)) ltac:(lia) eq_refl).
      eapply Body.zero_result;[lia|exact image_fp| |intros nz;contradiction].
      intros _. eapply Body.error_value with (from_zero:=true);
        first [exact ppos|solve [pose proof (@ATOP_hi rc);lia]|reflexivity|exact error_cell|exact image_fp|exact leave].
    - rewrite (ret_pc_even (addr! (AddrAUS.f_gzsetparams+0x18c+8)) ltac:(lia) eq_refl).
      eapply Body.drain_result;[lia|exact image_fp| |intros nz;contradiction].
      intros _. eapply Body.error_value with (from_zero:=false);
        first [exact ppos|solve [pose proof (@ATOP_hi rc);lia]|reflexivity|exact error_cell|exact image_fp|exact leave].
  Qed.
End Return.
