(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun StrError ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzEntryKitAU GzCallAU GzCallInstSAU GzDpostSeqAU GzReadSAUW2 GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeFetchAU GzipRuntimePinAU GzLookWalkPfAU LookExistingAU GzipReadModeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookResetExitAU GzipLookResetServiceAU GzipLookResetPublicAU.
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
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinAU.pin image loc).

Local Notation frame_size:=GzipLookResetServiceAU.frame_size.
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookResetModel.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation rd:=(W.rdo_contractBKDHA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv) (C.gzc_aclientA AI)
  resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Lemma dispatch g p gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 v7 v8 s9 s10 s11 t3 t4 t5 t6 fr fc m top :
  let sh:=wz (shadow_of p+8) in let link:=wz (AddrAUS.f_gz_look+GzipLookResetExitAU.site false) in
  (gz_direct g= -1 \/ gz_junk g=0) -> (gz_junk g<>0 \/ gz_avail_in g<>0) ->
  exists c4 c8, LookExistingAU.dispatch g p gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 v7 v8 s9 s10 s11 t3 t4 t5 t6 fr fc m top =
    GzLookWalkPfAU.glk_msAU AddrAUS.f_inflateReset p (wz (p+64)) (wz (p+68)) c4 sh sh c8 s9 s10 s11 link gp tp t0 t1 t2
       (wz (p+136)) (wz (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top.
Proof.
  intros sh link choose available. unfold LookExistingAU.dispatch;destruct (Z.eqb_spec (gz_junk g) 0).
  - assert (positive:gz_avail_in g<>0) by tauto. rewrite (proj2 (Z.eqb_neq _ _) positive);do 2 eexists;reflexivity.
  - assert (forced:gz_direct g= -1) by tauto. rewrite forced,Z.eqb_refl;do 2 eexists;reflexivity.
Qed.

Theorem call {Context:Type} (resource:(word->option byte)->Context->Prop)
   (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource) (ghost:Context) D p g a1 a2 :
  frame_size+A_irwStmt.IR_STACK_A<=D -> 0<gz_size g -> (gz_direct g= -1 \/ gz_junk g=0) -> (gz_junk g<>0 \/ gz_avail_in g<>0) ->
  rd D GzReadP.GZLOOK_TICKS_S AddrAUS.f_gz_look (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g) fst p g
    (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rinv h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h /\ gz_how h=LOOK /\
       GzBoundS.gz_sum h<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP)
    (W.rd_f2sA g) (fun m _ tp=>pin m tp /\ resource m ghost) GzReadP.no_buf snd (fun r dx=>W.rd_f2sA (snd r) dx)
    (fun r _ table0 mx table1=>W.rd_hpostW2A gd gi snd p r mx table1 /\ W.blk_mkeepA g (snd r) table0 table1 /\
       GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r) /\ resource mx ghost).
Proof.
  intros depth size choose current L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B (addr & _ & _) pre0 rep0 owned ([rh no_output] & wq & ui & msg & wb & how & bounded) f2 (pin0 & held) _ _.
  destruct (GzReadM.gz_rhinv_bufs g rh ltac:(lia)) as [_ [_ (z & ist & stream)]].
  set (h:=GzipLookResetModel.commit (GzipLookResetModel.pending g) g (GzipLookResetModel.value ist z)).
  eapply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (0,h) d st).
  - exact (GzipLookResetModel.forced ZHooksD.G0 g z ist (ZHooksS.gs0 d) size choose current stream (proj1 (wq _ _ stream))).
  - assert (positive:0<A_irwStmt.IR_STACK_A) by (apply Z.ltb_lt;reflexivity).
    eapply evtF_cut.
    + eapply (LookExistingAU.start resv D L R m st d lb lib fk ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B p g).
      all:first [exact addr|exact pre0|exact (proj1 pin0)|exact rep0|exact owned|exact rh|unfold frame_size,GzipLookResetServiceAU.frame_size in *;lia].
    + intros first (pad &  m1 & -> & writes & wm & pre1 & _ & native & framed).
      pose proof framed as (_ & (saved & stk1 & mi1 & geo & fp) & _).
      set (top:=bv_unsigned sp) in *. set (q:=top-frame_size). change (munch [(top-frame_size,top)] m m1) in writes.
      set (link:=wz (AddrAUS.f_gz_look+GzipLookResetExitAU.site false)).
      pose proof pre0 as [(_ & _ & _ & _ & _ & sys & _ & _ & page & _) _];change (ATOP+4096<=lo) in page.
      destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & bottom);fold top in bottom.
      assert (tick:1<=GzReadP.GZLOOK_TICKS_S) by (apply Z.leb_le;reflexivity).
      assert (even:bv_unsigned link mod 2=0) by (vm_compute;reflexivity).
      pose proof (GzipLookResetPublicAU.push resv D _ L R m1 st d lb lib fk ra link sp tp fc lo B depth tick even pre1 mi1 stk1) as inner.
      set (X:=window d lib p g).
      pose proof (GzEntryKitAU.gz_chg_of_munchA m m1 lo top frame_size ltac:(lia) ltac:(unfold frame_size,GzipLookResetServiceAU.frame_size;lia) writes wm) as change.
      assert (parent:post D sp tp L R lb lib fk X lo m st d m1 lib fc B R).
      { eapply GzDpostSeqAU.gz_call_post_frameA;try first [eassumption|GzipReadModeAU.frame_law].
        pose proof pre1 as [(_ & _ & _ & _ & _ & sys1 & _) _]. exact (proj1 (proj2 (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys1))). }
      assert (resource1:resource m1 ghost).
      { eapply local;[|exact held]. eapply LazyCallRegion.munch_agrees;[|exact writes|exact wm].
        intros a band;unfold GzipGetsNativeFetchAU.destination in band.
        assert (static:0<=AddrAUS.d_sc_io /\ AddrAUS.d_sc_io+32769<=HIGHMEM_LO) by (split;apply Z.leb_le;reflexivity).
        pose proof (@ATOP_lo rc). split;[unfold HIGHMEM_LO in static;lia|cbn [outside];split;[unfold HIGHMEM_LO in static;lia|exact I]]. }
      lazymatch goal with |- evtF _ _ _ (LookExistingAU.dispatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?prev7 ?prev8 _ _ _ _ _ _ _ _ _ _ _) =>
        destruct (dispatch g p gp tp t0 t1 t2 c a3 a4 a5 a6 a7 s4 prev7 prev8 s9 s10 s11 t3 t4 t5 t6 fr fc m1 top choose current)
          as (v4 & v8 & selected);rewrite selected end.
      eapply evtF_mono.
      * eapply (GzipLookResetServiceAU.call resv (D-frame_size) 1 L R m1 st d lb lib fk p g z ist false top lo B v4 (wz (shadow_of p+8)) v8
           ra gp tp t0 t1 t2 s0 s1 (wz (-1)) c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc pad).
        all:first [reflexivity|exact inner|exact native|exact owned|exact rh|exact wq|exact size|exact stream|exact framed|lia].
      * intros final (u0 & u1 & u2 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mf & -> & fmt & valid & stack & represented & native_writes & mono).
        assert (ids:forall id,In id (gz_inf_blks ist) -> In id (gz_blks g)).
        { intros id own;right;apply GzStateP.in_owned_strm;rewrite stream;exact own. }
        destruct (GzipLookResetPublicAU.finish resv resource local ghost D _ L R m st d lb lib fk ra sp tp fc lo B p g st d m1 lib R fc mf fc' g z ist (GzipLookResetModel.pending g) q
            pre0 parent owned native rh (conj wb (conj wq ui)) stream eq_refl (fun _ _ _=>eq_refl) ids ltac:(unfold q,frame_size,GzipLookResetServiceAU.frame_size in *;lia)
            represented native_writes mono fmt valid stack resource1) as (done_ & live & rep' & map & wb' & held').
        unfold top;rewrite Z_to_bv_bv_unsigned. do 18 eexists;split;[reflexivity|]. split;[exact done_|].
        split;[intros id data k _ _ hit;eapply LibBlkMapA.bmapA_In;exact hit|]. split;[exact live|].
        assert (file:W.rd_f2sA h d /\ GzReadRun.gz_msgok h).
        { unfold h;destruct (GzipLookResetModel.value ist z) as [[ist' z'] code];exact (conj f2 msg). }
        exact (conj (proj1 file) (conj rep' (conj map (conj (proj2 file) (conj wb' held'))))).
Qed.
Definition with_read_buffer:=call GzipGetsNativeFetchAU.read_buffer GzipGetsNativeFetchAU.read_buffer_local.
End Caller.
