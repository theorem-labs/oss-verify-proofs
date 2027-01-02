(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookAvailImmediateModel GzReadFuel DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzErrorS StrError ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzReadSAUW2 GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReadTraceAU GzipLookAvailReturnAU GzipLookAvailEntryAU GzipLookAvailInvokeAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module W := GzReadSAUW2.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA ZliftSKitF.

Local Notation frame_size:=GzipLookAvailInvokeAU.frame_size.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitSequenceAU GzipLookInitScheduledAU GzipLookInitOracleAU
  GzipLookInitScheduleAU GzipLookInitLiftAU GzipLookInitDispatchAU GzipLookInitGrowthAU GzipLookInitCellsAU
  GzipLookInitBudgetAU LookAllocationAU LookCleanupAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInitStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadLfrS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitCasesAU.
Module Cases:=GzipLookInitCasesAU.
Module Sequence:=GzipLookInitSequenceAU. Module Cells:=GzipLookInitCellsAU.
Module Oracle:=GzipLookInitOracleAU. Module EK:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzipDecompGrowth.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU LookExistingAU GzLookWalkPfAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitAllGrantsAU GzipLookInitMissingAU
  GzipLookInitStateFailureAU GzipLookInitMissingTableAU LookBufferFlowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation rd:=(W.rdo_contractBKDHA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv) (C.gzc_aclientA AI)
  resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Local Notation pre:=(GzipAvailFrameAU.pre resv).
Local Notation post:=GzipAvailFrameAU.post.
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem call {Context:Type} (resource:(word->option byte)->Context->Prop)
   (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource) (ghost:Context) D p g a1 a2 :
  frame_size+208+GzStackDepthsSA.GZERROR_STACK_SA<=D -> gz_size g=0 ->
  rd D GzReadP.GZLOOK_TICKS_S AddrAUS.f_gz_look (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g) fst p g
    (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rinv h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h /\ gz_how h<>COPY /\ GzBoundS.gz_sum h<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP)
    (W.rd_f2sA g) (fun m _ tp=>pin m tp /\ resource m ghost) GzReadP.no_buf snd
    (fun r dx=>W.rd_f2sA (snd r) dx)
    (fun r _ table0 mx table1=>W.rd_hpostW2A gd gi snd p r mx table1 /\ W.blk_mkeepA g (snd r) table0 table1 /\
       GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r) /\ resource mx ghost).
Proof.
  intros deep zero L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B (addr & _ & _) pre0 rep0 owned ([rh have] & wq & ui & msg & wb & nc & bound) file (pin0 & held) _ _.
  set (initial:=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_look) fc None m (seg_rom image)).
  assert (native_handle:handle m d lib p g).
  { apply (GzipGetcReadTraceAU.returned_handle d lib m p [] g).
    - split;[exact (conj rep0 rh)|]. split;[exact wq|]. split;[exact ui|contradiction].
    - destruct owned as (ids & members & distinct). split;[exact ids|]. split;[|exact distinct]. intros id present.
      destruct (members id present) as (k & hit & member). exists k;split;[exact hit|eapply LibBlkMapA.bmapA_In;exact hit].
    - exact wb. }
  eapply (Sequence.run resv R d st initial _ g);[exact rh|exact msg|exact (proj1 (proj2 file))|].
  assert (malloc_depth:frame_size+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK<=D).
  { assert (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK<=208+GzStackDepthsSA.GZERROR_STACK_SA) by (apply Z.leb_le;reflexivity);lia. }
  assert (init_depth:frame_size+UncompressInitStmtA.IIZ_LO_A<=D).
  { assert (UncompressInitStmtA.IIZ_LO_A<=208+GzStackDepthsSA.GZERROR_STACK_SA) by (apply Z.leb_le;reflexivity);lia. }
  eapply GzipLookInitScheduledAU.run;[exact malloc_depth|exact addr|exact zero|exact pre0|exact (proj1 pin0)|exact (proj1 (proj1 native_handle))|exact owned|exact rh|exact msg|exact (proj1 (proj2 file))|].
  intros pad ri i d1 lib1 st1 R1 m1 mx ro o d2 lib2 st2 R2 m2 m3 before input_answer output_answer mi mo cp1 store mono cp2 parent ready locale frame pi dst.

  set (saved:=GzipLookAvailEntryAU.restore pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
  assert (width:Z.of_nat (cells_size saved)=frame_size) by reflexivity.
  pose ((wz 0)) as kept.
  assert (free_depth:frame_size+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK<=D).
  { assert (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK<=208+GzStackDepthsSA.GZERROR_STACK_SA) by (apply Z.leb_le;reflexivity);lia. }
  assert (deep_error:frame_size+GzStackDepthsSA.GZERROR_STACK_SA<=D) by lia.
  assert (public_fields:GzReadM.gz_rinv g) by exact (conj rh have).
  assert (driver_read:GzReadRun.gz_rdW g) by exact (conj wb (conj wq ui)).
  destruct (LookBufferFlowAU.both ri ro) eqn:pair.
  2:{ assert (missing:ri=None \/ ro=None) by (destruct ri,ro;cbn [LookBufferFlowAU.both] in pair;congruence || tauto).
      eapply EK.implMDA_mono.
      - eapply (GzipLookInitMissingAU.run resv resource ghost D L R R1 R2 st st1 st2 d d1 d2 lb lib lib1 lib2 fk ra _ sp gp tp fr fc lo B p g
           ri ro i o m m1 mx m2 m3 before pad kept s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
          first [eassumption|exact (proj1 pin0)|solve [unfold kept,frame_size;intros;congruence]].
      - intros [[ok h2] dx] sx Rx last2 (-> & returned & file'' & msg' & wb').
        eapply ZliftSKitA.zliftS_idleA;[reflexivity|]. apply evtF_done;cbn [fst snd Sequence.next].
        destruct returned as (x0 & x1 & x2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x3 & x4 & x5 & x6 & fr' & fc'' & me & libx &
          -> & effect & keep & own & rep & keys & resource').
        exists x0,x1,x2,c1,c2,c3,c4,c5,c6,c7,x3,x4,x5,x6,fr',fc'',me,libx;split;[reflexivity|].
        exact (conj effect (conj keep (conj own (conj file'' (conj rep (conj keys (conj msg' (conj wb' resource')))))))).
    }
  destruct ri as [[bi fi]|],ro as [[bo fo]|];try discriminate.
  destruct (GzipLookInitMissingTableAU.system _ _ _ _ _ _ _ _ mi) as [sy1 _].
  destruct (GzipLookInitMissingTableAU.system _ _ _ _ _ _ _ _ mo) as [sy2 _].
  assert (system2:DslZlibS.zt_sys (DState.d_t d2)=DslZlibS.zt_sys (DState.d_t d)) by now rewrite sy2,sy1.
  assert (init:=GzipLookInitDispatchAU.call resv D GzReadP.GZLOOK_TICKS_S L R R1 R2 st st1 st2 d d1 d2 lb lib lib1 lib2 fk lo B
    ra sp tp gp kept fr fc _ fc m m1 mx m2 m3 before p g i o bi fi bo fo saved init_depth ltac:(unfold GzReadP.GZLOOK_TICKS_S;lia) pre0
    (proj1 (proj1 native_handle)) owned rh zero file mi cp1 store mono mo cp2 parent ready frame width pi dst).

  rewrite Cases.split_grants.
  eapply (LookAllocationAU.sequence resv Oracle.init (Cases.after g bi fi bo fo) d2 R2 st2 _ before).
  - exact (GzLookAllocU.tot_init2 (ZIface.mkZCall [] 0 ZIface.zstrm0) 31).
  - intros [os zr];destruct os;[apply GzLookAllocU.tot_ret|].
    apply GzLookAllocU.tot_bind;[apply GzLookAllocU.tot_free_opt|intros []].
    apply GzLookAllocU.tot_bind;[apply GzLookAllocU.tot_free_opt|intros []].
    apply GzLookAllocU.tot_bind;[apply GzLookAllocU.tot_error_mem;exact msg|intros;apply GzLookAllocU.tot_ret].
  - intros [os zr];destruct os;[apply GzReadLfrS.lf_ret|].
    apply GzReadLfrS.lf_bind;[apply GzReadLfrS.free_opt_lf|intros []].
    apply GzReadLfrS.lf_bind;[apply GzReadLfrS.free_opt_lf|intros []].
    apply GzReadLfrS.lf_bind;[apply GzReadLfrS.error_h_lf|intros;apply GzReadLfrS.lf_ret].
  - rewrite system2;exact (proj1 (proj2 file)).
  - eapply EK.implMDA_mono;[exact init|].
    intros [[os zr] df] sf Rf last native.
    destruct os as [ist|].
    2:{ destruct native as (mf & fresh & ff & fc' & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
          frame' & total & ticks & schedule & cfg & sys & -> & -> & same & file' & ci & co & sz & cn & ca & fields & objects & wr).
        pose (MS (ms_regs initial) ff (ms_pc initial) fc' None mf (seg_rom image)) as current.
        destruct (GzipLookInitBudgetAU.next resource ghost resv D L R Rf st sf d d1 d2 df lb lib lib1 lib2 lib2 fk lo B ra sp tp fc fc' initial current
           p g i o m1 m2 bi fi bo fo local ltac:(change (frame_size+208+32768<=D) in deep;unfold frame_size in deep;lia) pre0 pin0 native_handle held mi mo total ticks schedule cfg)
           as (pre1 & pinned & retained).
        eapply EK.implMDA_mono.
        - exact (GzipLookInitStateFailureAU.run resv resource ghost D L R Rf st sf d d1 d2 df lb lib lib1 lib2 fk ra sp gp tp ff fc fc' lo B p g
            bi fi bo fo i o m m1 m2 mf pad kept s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6
            local deep_error free_depth width ltac:(unfold kept,frame_size;intros;congruence) pre0 native_handle held mi mo (proj1 (proj2 (proj2 cp1))) same
            total pre1 (proj1 pinned) frame' sz ci co cn ca fields objects zero public_fields msg driver_read nc file').
        - intros [[ok h2] dx] sx Rx last2 (-> & returned & file'' & msg' & wb').
          eapply ZliftSKitA.zliftS_idleA;[reflexivity|]. apply evtF_done;cbn [fst snd Sequence.next].
          destruct returned as (x0 & x1 & x2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x3 & x4 & x5 & x6 & fr' & fc'' & me & libx &
            -> & effect & keep & own & rep & keys & resource').
          exists x0,x1,x2,c1,c2,c3,c4,c5,c6,c7,x3,x4,x5,x6,fr',fc'',me,libx;split;[reflexivity|].
          exact (conj effect (conj keep (conj own (conj file'' (conj rep (conj keys (conj msg' (conj wb' resource')))))))).
      }
    destruct native as (mf & fresh & ff & fc' & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
      frame' & total & ticks & schedule & cfg & sys & -> & represented & ri' & rd' & file' & mapped & grew).
    set (h:=Cells.state g bi fi bo fo (GzInf (ZIface.zr_strm zr) ist)) in *.
    eapply ZliftSKitA.zliftS_idleA;[reflexivity|]. apply evtF_done;cbn [fst snd Sequence.next].
    pose (MS (ms_regs initial) ff (ms_pc initial) fc' None mf (seg_rom image)) as current.
    destruct (GzipLookInitBudgetAU.next resource ghost resv D L R Rf st sf d d1 d2 df lb lib lib1 lib2 (fresh++lib2) fk lo B
      ra sp tp fc fc' initial current p g i o m1 m2 bi fi bo fo local ltac:(change (frame_size+208+32768<=D) in deep;unfold frame_size in deep;lia) pre0 pin0 native_handle held mi mo total ticks schedule cfg)
      as (pre1 & pinned & retained).
    assert (span:0<=p<2^64) by (rewrite <-addr;apply bv_unsigned_in_range).
    pose proof (GzReadM.gz_rhinv_want g rh) as (want & _).
    pose proof (GzipLookInitGrowthAU.included g bi fi bo fo (ZIface.zr_strm zr) ist rh zero) as includes.
    pose proof (GzipLookInitAllGrantsAU.dispatch resv resource ghost D L R Rf m mf st sf d df lb lib (fresh++lib2) fk ra sp gp tp fc fc' lo B p g h pad
       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz (p+56)) kept (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) u0 u1 u2 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 ff
       local deep pre0 owned total grew includes mapped pre1 pinned retained represented file' msg rd' span (proj1 (proj1 ri'))
       ltac:(change (0<gz_want g);lia) nc eq_refl ltac:(unfold kept,frame_size;intros;congruence) frame' width
       (conj have bound)) as complete.
    eapply EK.implMDA_mono;[exact complete|].
    intros [[code h'] dx] sx Rx last' (returned & file'' & msg' & wb').
    destruct returned as (x0 & x1 & x2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x3 & x4 & x5 & x6 & fr' & fc'' & me & libx &
      -> & effect & keep & own & rep & keys & resource').
    exists x0,x1,x2,c1,c2,c3,c4,c5,c6,c7,x3,x4,x5,x6,fr',fc'',me,libx;split;[reflexivity|].
    exact (conj effect (conj keep (conj own (conj file'' (conj rep (conj keys (conj msg' (conj wb' resource')))))))).
Qed.
Definition with_read_buffer:=call GzipGetsNativeFetchAU.read_buffer GzipGetsNativeFetchAU.read_buffer_local.
End Caller.
