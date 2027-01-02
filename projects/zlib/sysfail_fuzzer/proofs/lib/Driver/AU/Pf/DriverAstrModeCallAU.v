(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require CloseCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrModeReturnAU DriverAstrRepAU DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_s0kit.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA GzCallAU GzCallInstSAU GzCloseFullSAU GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA DriverRuntimeKitA DriverCloseDepthA DriverCloseEntryA
 LibRepA LibRepAP LblNoDupA GzRhinvCAU LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRestoreAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Open Scope Z_scope.
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation depth := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth.
Local Notation wz := (Z_to_bv 64).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require CloseModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzipCloseBlocks GzipCloseOutcome GzipCloseReplay.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmBudLemSAU LocPin0SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSExitSoA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ClosePreparationAU CloseReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import CloseModel.
Definition address k := match k with Generic=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_gzclose | Reader=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_gzclose_r | Writer=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_gzclose_w end.

Section Call.
 Context {rc:runConstT}.
 Variable resv:list (Z*Z).
 Variables (comp:CloseCombined.compress resv) (init:CloseCombined.initialize resv).
 Definition native_post := @GzCloseFullSAU.gzclose_post_sA rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
      GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
      GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA depth.
 Lemma native k L RNG m s d LB LBL FK p g lo B
     ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc :
  accepts k g -> 0<p<2^64 -> GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
  DriverCloseEntryA.close_pre resv L RNG m s d LB LBL FK p g ra sp tp fc lo B ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (GzCloseFullSAU.gzclose_zA resv g d) s
     (native_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo m
        (GzCloseFullSAU.gzc_LA d LBL) p g B)
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       FR (wz (address k)) fc None m (seg_rom psegsAUS)).
 Proof.
   intros mode range pin pre. pose proof (MState.unsigned_lit p ltac:(lia)) as value.
   unfold GzCloseFullSAU.gzclose_zA. rewrite (CloseModel.selects _ k g mode). destruct k.
   - apply (CloseCombined.close resv comp init);easy.
   - apply (CloseCombined.reader resv);easy.
   - apply (CloseCombined.writer resv comp init);easy.
 Qed.

 Lemma call k F FB RNG d s m c LA LBL i e g p ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F RNG ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL (wz (zt_errno (d_t d))) ->
  dinv d -> ShadowGzipHandle.source d c i e g p -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  bv_unsigned ra mod 2=0 -> frm0 fc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> d_alloc_n d+GZCLOSE_TICKS_S<2^31 -> accepts k g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (GzCloseFullSAU.gzclose_zA resv g d) s
  (fun r sx Rx ms =>
   let '(a,dx):=r in -2^31<=a<2^31 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG Rx /\ kill_frame_gz (hclr i d) (hclr i dx) /\
   exists y0 y1 y2 b1 b2 b3 b4 b5 b6 b7 y3 y4 y5 y6 Fx fx mx lbl,
    ms=MS (mkR ra (wz (ac_s1 F)) gp (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) y0 y1 y2 s0 s1 (wz a) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y3 y4 y5 y6)
      Fx (ret_pc ra) fx None mx (seg_rom psegsAUS) /\ frm0 fx /\ DriverAstrModeReturnAU.pending (arm_ctxA F FB) Rx dx sx mx c LA lbl i /\
      presFA AI (arm_ctxA F FB) (fun _=>False) m mx /\ (forall x,ac_s1 F<=x<2^47 -> mx (wa x)=m (wa x)) /\ dinv dx)
  (MS (mkR ra (wz (ac_s1 F)) gp (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (address k)) fc None m (seg_rom psegsAUS)).
 Proof.
   intros OK ESP BK FP MO DI SRC RSV R2 FC RT budget mode.
   apply (proj1 (DriverAstrSerializationFrameAU.opened OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI _ _ _ _ _ _ _ _ _)) in MO as [ordinary buffer]. rename ordinary into MO.
   pose proof (ClosePreparationAU.prepare resv F FB RNG d s m c LA LBL _ i e g p ra fc OK ESP FP MO DI SRC RSV R2 FC RT budget) as pre.
   pose proof (DriverCloseEntryA.model_ok resv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre) as usable.
   assert (env:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA RNG m) by (pose proof MO as H;do 25 (destruct H as [_ H]);exact (proj1 H)).
   pose proof (GzipRuntimePinAU.make_pin _ _ _ _ (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original _ RT))
     (proj1 (SAU_s0kit.pfx_of_penv RNG m (proj1 env) (proj2 env))) (proj2 RT)) as pin.
   pose proof MO as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & zt & _) & _).
   pose proof SRC as (range & slot & hn & kind & handle & eq & ptr).
   rewrite <-eq in handle.
   assert (old_range:GzStateS.gz_s32 (GzStateS.gz_err g)).
   { destruct pre as (_ & (obj & _) & _).
     destruct obj as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2
       & _ & _ & _ & _ & _ & _ & rg & _). unfold GzStateS.gz_ranges in rg;tauto. }
   assert (owned:forall b,In b (GzStateS.gz_blks g) -> In b (map fst (d_blocks d))).
   { intros b own. destruct pre as (_ & _ & _ & mapped & _). destruct (mapped b own) as (bk & found & _).
     exact (GzipCloseBlocks.mapped_id _ _ _ _ found). }
   destruct (CloseModel.run d i g DI usable old_range zt owned budget) as (a & gh & run & ar & shape).
   pose proof (native k _ _ _ _ _ _ _ _ _ _ _ _ ra _ gp _ t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mode range pin pre) as got.
   set (model:=fun hk : ZHooksS.gzhooks ZHooksS.zgS=>GzCloseM.gzclose_m hk g).
   pose proof (GzipCloseReplay.refine (ModelA.amallocD resv) ModelA.afreeD psegsAUS (NodesA.at_nodeA psegsAUS)
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AProto.fstepS Z RNG ZHooksD.G0 model d a gh s _ _ run got) as refined.
   pose proof (ArmBudLemSAU.implMDA_tall_and RNG _ s _ (fun p=>psa_so (snd p)=psa_so s) _ refined
     (ZliftSExitSoA.zliftS_keeps psa_so (ModelA.amallocD resv) ModelA.afreeD
       (ZliftSExitSoA.amallocD_keeps_so resv) ZliftSExitSoA.afreeD_keeps_so Z ZHooksD.G0 model d s)) as execution.
   eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;[exact execution|].
   intros [v dx] sx Rx ms ((post & eqv & ps & len & eqd) & so). cbn [fst snd] in eqv,eqd,so;subst v dx.
   destruct (shape ps len) as (rel & bounded & ztx & frame).
   pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as site.
   pose proof OK as (_ & LO & ROOM & SP & HI & _). pose proof (@ATOP_lo rc) as ALT.
   assert (US:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply MState.unsigned_lit;unfold ATOP_MIN,SAU_DS_FRAME,ARM_STACK_A in *;lia).
   destruct (DriverAstrModeReturnAU.from_call resv (arm_ctxA F FB) RNG i p g d s m c LA LBL ra (wz (ac_s1 F)) fc gh ps a sx Rx ms
        gp (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 site FP MO DI handle ltac:(rewrite US;cbn;unfold SAU_DS_FRAME,ARM_STACK_A,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth in *;lia)
        eq_refl pre buffer rel bounded ztx so post) as (fk & result).
   rewrite US in result. exact (conj ar (conj fk (conj frame result))).
 Qed.
End Call.
