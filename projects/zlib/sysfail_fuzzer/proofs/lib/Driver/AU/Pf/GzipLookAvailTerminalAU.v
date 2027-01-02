(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzErrorS StrError ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzCallAU GzCallInstSAU GzDpostSeqAU GzReadSAUW2 GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookAvailEntryAU GzipAvailStartAU GzipLookAvailInvokeAU LookExistingAU GzipReadModeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0InstSAU ShadowA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module W := GzReadSAUW2.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation ticks := GzReadP.GZAVAIL_TICKS_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.

Local Notation frame_size:=GzipLookAvailInvokeAU.frame_size.
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookAvailReturnAU GzipLookReturnedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.

Theorem clean {Context:Type} (resource:(word->option byte)->Context->Prop) (ghost:Context)
    D L R m st d lb lib fk ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    h dx sx Rx ms :
  frame_size<=D -> pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lib fk ra sp tp fc lo B ->
  (gz_avail_in h=0 \/ (gz_junk g<>0 /\ gz_again h<>0 /\ gz_avail_in h<4)) ->
  GzipLookAvailEntryAU.resumed resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (0,h) dx sx Rx ms ->
  evtF image Rx (GzipLookAvailReturnAU.returned resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 0 h dx sx Rx) ms.
Proof.
  intros width pre0 stop (pad & v4 & v7 & v8 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & libx &
    -> & cache & saved & parent & kept & live & repr & map & res).
  set (top:=bv_unsigned sp) in *. set (q:=top-frame_size) in *.
  destruct (GzipLookAvailReturnAU.return_frame resv D L R m st d lb lib fk ra sp tp fc lo B p g sx dx mx libx fc' Rx _
     width pre0 parent saved) as [foot mid].
  pose proof repr as [[physical rh] _].
  pose proof (proj1 parent) as (_ & _ & _ & _ & heap1 & _).
  destruct (GzipLookReturnedAU.fields L Rx mx (ModelA.psa_m sx) (DState.d_blocks dx) lb libx fk p h heap1 physical rh)
     as (block & handlefp & _ & mode & ain & again).
  assert (ready:GzLookWalkPfAU.glk_rd_preAU p mx Rx top) by (exact (conj block (conj foot handlefp))).
  change (GzReadM.gz_rhinv h) in rh. pose proof rh as (_ & _ & _ & _ & _ & arange & _ & _ & retry & _).
  destruct (Z.eq_dec (gz_avail_in h) 0) as [zero|nonempty].
  1:rewrite zero in ain;destruct (Z.eqb_spec (gz_junk g) 0) as [yes|jnz].
  1:destruct (cache eq_refl) as [-> ->];eapply evtF_cut;
      [eapply GzLookWalkPfAU.gz_look_avail2_ret_none_walkAU with (a0:=wz 0)(s4:=wz (p+144))(s8:=wz (shadow_of p+18));[exact ready|exact ain]|].
  2:eapply evtF_cut;[eapply GzLookWalkPfAU.gz_look_avail_ret_none_walkAU with (a0:=wz 0);[exact ready|exact ain]|].
  3:destruct stop as [zero|[junk [set_ few]]];[contradiction|];rewrite (proj2 (Z.eqb_neq _ _) junk);
    eapply evtF_cut;[eapply GzLookWalkPfAU.gz_look_avail_ret_short_walkAU with (a0:=wz 0);[exact ready|exact ain|exact again|lia|lia]|].
  all:intros last ->;eapply evtF_mono;[eapply GzLookWalkPfAU.gz_look_exit_walkAU;exact mid|].
  all:intros last (-> & _);unfold top;rewrite Z_to_bv_bv_unsigned;do 18 eexists;split;[reflexivity|];exact (conj parent (conj kept (conj live (conj repr (conj map res))))).
Qed.
End Caller.
