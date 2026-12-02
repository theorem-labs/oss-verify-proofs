(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadFuel GzRdSFuel GzErrorS StrError ZHooksS GzBoundS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAU GzReadSAUW2 GzCallAU GzCallInstSAU GzWriteSAU GzRepsCAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcNestedAU GzipGetcScratchAU GzipGetcHeadAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Contracts := GzReadSAUW2.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation fake f := (B.mkABlock (B.ABFake 0) f 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).
Local Notation thread := (wz C.gzc_RATPA).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation blocks := GzCallAU.gz_blocksA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharPrivateFrameAU WriterHandleAU GzipPrintfNestedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstFkSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface FsKit ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
Module Private := CharPrivateFrameAU.
Local Notation sh := ShadowA.shadow_of.
Local Notation marker z := (C1 (Z_to_bv 8 z)).
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReadTraceAU GzipGetcReadResultAU
  GzipGetcRefillModelAU GzipGetcAfterReadAU GzipGetcInvokeAU GzipGetcSubcallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require D_DISPATCH_proofSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcAgainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcRetryModelAU GzipGetcRetryStateAU
  GzipGetcRetryComposeAU GzipGetcCallFrameAU GzipGetcReadAU CharNativeRepresentationAU GzWriteIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Local Notation error_depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Open Scope Z_scope.
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Theorem public_from eligible outer_depth child_depth ticks L R m st d lb lib fk lo bound p g fuel skip_fuel
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop) :
  GzipGetcInvokeAU.service resv child_depth eligible -> 4224<=outer_depth -> error_depth<=child_depth<=outer_depth-112 ->
  GzReadPW2.GZREAD_TICKS_W<=ticks -> pre outer_depth ticks L R m st d lb lib fk ra sp tp fc lo bound ->
  FrameOccA.sm_free L (blocks lb lib fk) 0 -> pin m tp -> handle m d lib p g -> bv_unsigned a0=p -> 0<p<2^64 ->
  gz_mode g=GZ_READ -> gz_again g<>0 -> gz_have g=0 ->
  eligible (gz_error_m g 0 None None) -> GzBoundS.gz_bndU g -> Contracts.rd_f2sA g d ->
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> (GzRdSFuel.GZ_RD_SFUEL g<=skip_fuel)%nat ->
  (forall v g' d' st' R' i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' mf lib',
    post outer_depth sp tp L R lb lib fk (fp d lib p g) lo m st' d' mf lib' fc' bound R' ->
    handle mf d' lib' p g' -> gz_mode g'=GZ_READ -> -1<=v<256 ->
    GzCallAU.gz_lkeepA d d' lib lib' ->
    Q ((v,g'),d') st' R' (MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz v) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr' (ret_pc ra) fc' None mf (seg_rom image))) ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (fun hk=>GzRdOpsM.gzgetc_m
    StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m fuel)
    hk fuel skip_fuel fuel g) d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (pc 0) fc None m (seg_rom image)).
Proof.
  intros native deep fits budget orig free pinned hand arg pos mode retry empty conditions bounded dpre f_ok sf_ok next.
  eapply (GzipGetcRetryModelAU.public_retry resv outer_depth ticks L R m st d lb lib fk lo bound p g fuel skip_fuel);
    try solve [eassumption|lia|unfold GzOpenS.GZERROR_TICKS,GzReadPW2.GZREAD_TICKS_W in *;lia|exact (proj1 (proj2 dpre))].
  intros first fb v4 d1 st1 R1 mx frame err schedule cfg ticks_same sys errno.
  set (top:=bv_unsigned sp) in *. set (q:=32*((top-96)/32)) in *.
  set (ret0:=pc 0x1ac) in *. set (ret1:=pc 0x244).
  set (cleared:=gz_error_m g 0 None None) in *.
  destruct err as (fr1 & fc1 & freg & u0 & u1 & u2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 &
    now & lib1 & -> & after & bkeep1 & keep1 & rep & own & lookup).
  replace (ret_pc ret0) with ret0 by (apply bv_eq;reflexivity).
  assert (fits':0<child_depth<=outer_depth-112) by (unfold error_depth in fits;lia).
  destruct (GzipGetcNestedAU.push resv outer_depth ticks L R m first st d lb lib fk lo bound fb ra sp tp fc
    s0 s1 s2 s3 s4 s5 s6 s7 s8 p g child_depth GzReadPW2.GZREAD_TICKS_W ret1 deep fits' budget eq_refl orig pinned hand frame)
    as (entered & child_pin & present & safe & high & unsigned). fold top q in entered,safe,unsigned.
  assert (align:(bv_unsigned (wz q)-error_depth) mod 8=0)
    by (rewrite unsigned;unfold q,error_depth;Z.div_mod_to_equations;lia).
  destruct (GzipGetcRetryStateAU.reenter resv child_depth GzReadPW2.GZREAD_TICKS_W error_depth L R R1 first st d lb lib (fake fb::fk) ret1 (wz q) tp fc lo bound
    p g st1 d1 now lib1 fc1 ltac:(unfold error_depth in *;lia) align entered child_pin mode present schedule cfg ticks_same after rep own)
    as (resume & pin1 & updated & whole). fold cleared in updated.
  assert (read:gz_mode cleared=GZ_READ) by exact mode. assert (none:gz_have cleared=0) by exact empty.
  assert (env:Contracts.rd_f2sA cleared d1).
  { unfold Contracts.rd_f2sA,Contracts.rd_f2A in *. change (gz_fd cleared) with (gz_fd g). now rewrite sys,errno. }
  pose proof whole as [(pk & valid & _ & _ & active & _) _].
  assert (whole_buf:post child_depth (wz q) tp L R lb lib (fake fb::fk) (fun a=>fp d lib p g a \/ GzReadP.in_buf (fb+32) 1 a)
    lo first st1 d1 now lib1 fc1 bound R1).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact whole|auto]. }
  pose proof (GzipGetcCallFrameAU.keep resv child_depth GzReadPW2.GZREAD_TICKS_W L R R1 first now st d lb lib (fake fb::fk)
    ret1 (wz q) tp fc lo bound p g (fb+32) st1 d1 lib1 fc1 entered (proj1 fits') present whole_buf) as unchanged.
  rewrite unsigned in unchanged. pose proof frame as (live & al & geo & _).
  pose proof orig as [(original_heap & _ & _ & _ & _ & sys0 & _ & _ & floor & _) (_ & stack_al & _ & _ & _ & _ & _ & _ & _ & _ & _ & cap & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & _ & room). fold top in stack_al,cap,room.
  change (ATOP+4096<=lo) in floor.
  assert (qr:top-112<=q<=top-96) by (unfold q;Z.div_mod_to_equations;lia).
  assert (limit:top<2^47) by (pose proof (ALayout.ao_stack L (proj1 original_heap)) as (_ & _ & h & _);lia).
  destruct (GzipGetcCallFrameAU.cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fk q now frame qr ltac:(lia) limit unchanged) as (_ & _ & shadow & _).
  set (finish:=fun z:list Z*gzst=>match fst z with []=>@ZIface.sret ZHooksS.zgS _ (-1,snd z) | h::_=>ZIface.sret (h,snd z) end).
  eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (GzipGetcInvokeAU.read_one cleared fuel skip_fuel hk) finish).
  { cbv beta. unfold GzGetcAgainP.kA. rewrite none;reflexivity. }
  eapply (GzipGetcRefillModelAU.map_result resv R1 _ _ GzipGetcRefillModelAU.result finish);
    [intros [[|b tail] gg] gs;reflexivity|].
  apply A_zallocA.implMDA_prefix.
  pose proof (CharNativeRepresentationAU.footprint L R1 (ModelA.psa_m st1) now d1 lb lib1 (fake fb::fk) p cleared updated active) as gzfp.
  pose proof (GzWriteIdlePfAU.gzwi_cellsA gd gi _ _ _ _ (proj1 (proj1 updated))) as (_ & _ & blk & _).
  pose proof (proj1 (proj1 updated)) as (pa & ma & ia & oa & nx & sta & jk & hw & ef & rs & fn & ni & no & ao & pad & pad2 & z1 & z2 & self & cells & _).
  unfold GzStateP.gz_cells,GzStateP.c4,GzStateP.c8 in cells. rdk_split_groups cells [1;32]%nat. rewrite none in *.
  eapply GzipGetcReadAU.pending with (have:=0);try solve [eassumption|lia|intros;lia].
  intros _. apply GzipGetcReadAU.request,evtF_done.
  apply D_DISPATCH_proofSAU.implMDA_evtF_postSAU. eapply IK.implMDA_mono.
  - eapply (GzipGetcReadTraceAU.fresh resv R1 now d1 lib1 p cleared fuel skip_fuel st1 _
      (fun z sx rx current=>(forall x e,ZHooksD.blk_lookup x (DState.d_blocks (snd z))=Some e -> ZHooksD.blk_lookup x (DState.d_blocks d1)=Some e \/ DState.d_alloc_n d1<=Z.of_N x) ->
        evtF image rx (Q (GzipGetcRefillModelAU.result (fst z),snd z) sx rx) current));try solve
      [eassumption|destruct resume as [(_ & _ & nd & _) (_ & _ & _ & _ & _ & _ & _ & low & hi & _)];unfold GzReadPW2.GZREAD_TICKS_W in hi;first [exact nd|lia]].
    eapply (GzipGetcReadTraceAU.trace resv R1 now d1 lib1 p cleared fuel skip_fuel st1 _ _
      (fun z sx rx current=>Forall (fun b=>0<=b<256) (fst (fst z)) -> GzReadRun.gz_rdWB (snd (fst z)) ->
        (forall x e,ZHooksD.blk_lookup x (DState.d_blocks (snd z))=Some e -> ZHooksD.blk_lookup x (DState.d_blocks d1)=Some e \/ DState.d_alloc_n d1<=Z.of_N x) ->
        evtF image rx (Q (GzipGetcRefillModelAU.result (fst z),snd z) sx rx) current) updated read env).
    + eapply (native L R1 now st1 d1 lb lib1 fk lo bound fb q tp fc1 p cleared fuel skip_fuel);
        try solve [eassumption|exact conditions|exact bounded|exact sf_ok].
      intros bytes g2 d2 st2 R2 b0 b1 b2 a1' a2' a3' a4' a5' a6' a7' b3 b4 b5 b6 fr2 fc2 mf lib2 post2 keep2 owned2 bkeep2 rep2 data map junk count values wb fresh.
      destruct (GzipGetcRetryComposeAU.compose resv child_depth GzReadPW2.GZREAD_TICKS_W L R R1 R2 first now mf st st1 st2 d d1 d2 lb lib lib1 lib2
        (fake fb::fk) ret1 (wz q) tp fc fc1 fc2 lo bound p g (fb+32) entered present whole keep1 lookup ticks_same post2 keep2 fresh) as (combined & kept).
      eapply (GzipGetcAfterReadAU.run resv outer_depth child_depth ticks L R R2 m first mf st st2 d d2 lb lib lib2 fk lo bound fb p g g2 bytes);
        try eassumption.
      intros memory returned final. eapply next;try solve [exact returned|exact final|exact kept|exact (proj1 (proj2 (proj1 rep2)))].
      destruct bytes as [|b tail];[cbn;lia|inversion values;cbn;lia].
    + intros bytes g2 gh es d2 st2 R2 ms run relation values events cost sched2 cfg2 tick2 done fresh.
      apply done;[exact values|exact (proj1 (proj2 relation))|exact fresh].
  - intros [[bytes g2] d2] st2 R2 ms [done fresh]. apply done,fresh.
Qed.
Theorem public_read outer_depth child_depth ticks L R m st d lb lib fk lo bound p g fuel skip_fuel
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop) :
  GzipGetcInvokeAU.specification resv child_depth -> 4224<=outer_depth -> error_depth<=child_depth<=outer_depth-112 ->
  GzReadPW2.GZREAD_TICKS_W<=ticks -> pre outer_depth ticks L R m st d lb lib fk ra sp tp fc lo bound ->
  FrameOccA.sm_free L (blocks lb lib fk) 0 -> pin m tp -> handle m d lib p g -> bv_unsigned a0=p -> 0<p<2^64 ->
  gz_mode g=GZ_READ -> gz_again g<>0 -> gz_have g=0 ->
  GzipGetcInvokeAU.conditions g -> GzBoundS.gz_bndU g -> Contracts.rd_f2sA g d ->
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> (GzRdSFuel.GZ_RD_SFUEL g<=skip_fuel)%nat ->
  (forall v g' d' st' R' i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' mf lib',
    post outer_depth sp tp L R lb lib fk (fp d lib p g) lo m st' d' mf lib' fc' bound R' ->
    handle mf d' lib' p g' -> gz_mode g'=GZ_READ -> -1<=v<256 ->
    GzCallAU.gz_lkeepA d d' lib lib' ->
    Q ((v,g'),d') st' R' (MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz v) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr' (ret_pc ra) fc' None mf (seg_rom image))) ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (fun hk=>GzRdOpsM.gzgetc_m
    StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m fuel)
    hk fuel skip_fuel fuel g) d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (pc 0) fc None m (seg_rom image)).
Proof.
  intros native deep fits budget entry free pinned hand arg pos mode again empty conditions bounded env fuel_ok skip_ok next.
  apply (public_from GzipGetcInvokeAU.conditions outer_depth child_depth ticks L R m st d lb lib fk lo bound p g fuel skip_fuel
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc Q);
    first [apply GzipGetcInvokeAU.from_contract;exact native|assumption|apply GzipGetcInvokeAU.no_retry;assumption|apply GzipGetcInvokeAU.clear;exact conditions].
Qed.
End Frame.
