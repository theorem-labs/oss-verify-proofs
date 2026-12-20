(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require SkipCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLayoutBinder.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
Local Ltac with_layout statement := GzipLayoutBinder.after_layout statement
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout (list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) GzipFetchLayoutAU.required.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchIndexedAU GzipSkipLayoutEntryAU GzipSkipLayoutLoopAU.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk ZBridge Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadSkipNx GzBoundS GzStateBlkA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzReadSAUW2 GzReadSAUW2C
  GzRepsCAU GzWriteSAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeSkipAU GzipGetsNativeFetchAU GzipSkipFrameAU
  GzipSkipReturnAU GzipSkipSiteAU GzipSkipGlobalsAU GzipSkipCallStateAU GzSkipWalkAU GzSkipWalkPfAU
  GzipReadFieldsAU GzRdOpsNrPfAU GzipGetcReadTraceAU.
Import ListNotations. Local Open Scope Z_scope.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module C := GzCallInstSAU.
Module U := GzipSkipCallStateAU.
Module S := GzipSkipSiteAU.
Module W := GzSkipWalkAU.
Module N := GzSkipWalkPfAU.
Local Notation wz := (Z_to_bv 64).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation image := psegsAUS.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation de := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation table d lib := (bmapA (d_blocks d) lib).
Local Notation hnd := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Section Native.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (U.pre resv C.gzc_glob_shzA).
Local Notation post := (U.post C.gzc_glob_shzA).
Local Notation effect child := (@W.skip_postA rc heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA GzipSkipGlobalsAU.globals gd gi child de loc).
Local Notation frame junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
  (N.gsk_spillAU junk++N.gsk_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).

Definition returned D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (v:(Z*gzst)*_) sx Rx last :=
  let '(res,dx):=v in let h:=snd res in
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf libx,
    last=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (fst res)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (ret_pc ra) fc None mf (seg_rom image) /\
    post D sp tp L R lb lib fk (fun a=>fp d lib p g a \/ GzReadP.no_buf a) lo m sx dx mf libx fc B Rx /\
    GzCallAU.gz_lkeepA d dx lib libx /\ GzStateBlkA.gz_in_heapA (table dx libx) h (lb++libx) /\ GzReadSAUW2.rd_f2sA h dx /\
    GzReadSAUW2.rd_hpostW2A gd gi snd p res mf (table dx libx) /\ GzReadSAUW2.blk_mkeepA g h (table d lib) (table dx libx) /\
    GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h.

Lemma finish good D L R Rx m first mf d dx st sx lb lib libx fk ra sp gp tp fc fcx lo B p g h junk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    rs link u0 u1 u2 y0 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fr :
  let top:=bv_unsigned sp in let q:=top-144 in let saved:=frame junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 in
  144<D -> de<=D-144 -> pre D 15 L R m st d lb lib fk ra sp tp fc lo B -> hnd m d lib p g ->
  munch [(q,top)] m first -> wmono image m first -> rw_cells image first q saved -> (good=false -> y0=wz (-1)) ->
  effect (D-144) 144 top tp L R lb lib fk lo B p saved first d g sx dx mf libx fcx Rx h ->
  evtF image Rx (returned D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ((if good then 0 else -1,h),dx) sx Rx)
    (W.sk_msA 144 rs (AddrAUS.f_gz_skip+(if good then 644 else 648)) link gp tp u0 u1 u2 y0 y1 y2 y3 y4 y5 y6 y7
      u3 u4 u5 u6 fr fcx mf top).
Proof.
  intros top q saved depth diagnostic orig hand edits wm cells result
    ((inner & kept & mapped & _) & rep & owned & (rh & (wb & wq & ui) & msg & copy & _) & lower & upper & files & middle & _).
  rewrite Z.max_l in inner by exact diagnostic.
  pose proof (GzipSkipFrameAU.leave resv D L R Rx m first mf st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g saved
    depth eq_refl orig hand edits wm cells inner) as outer.
  eapply evtF_mono.
  - exact (GzipSkipReturnAU.run good rs link gp tp u0 u1 u2 y0 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fr fcx mf top lo Rx junk
      ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 result middle).
  - intros last (same & _). unfold top in same;rewrite Z_to_bv_bv_unsigned in same.
    exists u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,fr,fcx,mf,libx.
    exact (conj same (conj outer (conj kept (conj owned (conj files (conj (conj (conj rep rh) (conj wq (conj ui copy)))
      (conj mapped (conj msg wb)))))))).
Qed.

Theorem skip_machine D : 144<D -> de<=D-144 -> (D-144) mod 8=0 ->
  GzipFetchIndexedAU.specification resv (D-144) -> GzipSkipLayoutEntryAU.indexed resv D.
Proof.
  intros depth diagnostic aligned refill p g x1 x2 f n fuel turns L R d st lb lib fk m layout ra sp gp tp t0 t1 t2 s0 s1
    a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B (ptr & -> & ->)
    orig rep owned (positive & rh & wq & ui & msg & wb & pending & copy & eof & low & bound & fresh) files [errno pin] _ _.
  assert (hand:hnd m d lib p g).
  { apply (GzipGetcReadTraceAU.returned_handle d lib m p [] g);[exact (conj (conj rep rh) (conj wq (conj ui copy)))| |exact wb].
    destruct owned as (ids & members & uniq). split;[exact ids|];split;[|exact uniq].
    intros b hit. destruct (members b hit) as (k & map & listed). exists k;split;[exact map|eapply bmapA_In;exact map]. }
  pose proof (GzipReadFieldsAU.status_fields m _ p g rep) as (ranges & block & _).
  assert (inv:GzUngetcInvP.INV g) by exact (conj rh (conj (conj wb (conj wq ui)) (conj msg (conj copy (conj eof (conj fresh ranges)))))).
  pose proof (GzReadSkipNx.skip_nx_entry f n g (ZHooksS.gs0 d) (conj rh msg) (conj wb (conj wq ui))
    (proj1 (proj2 files)) copy eof (proj1 files) fuel turns) as nx.
  destruct (GzRdOpsNrPfAU.nr_entryA (C.gzc_AHEAPA AI) C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA
    C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)
    gd gi ltac:(apply C.gzc_sys_pre_lawA) ltac:(apply C.gzc_aheap_below_lawA) ltac:(apply C.gzc_aheap_fp_lawA)
    ltac:(apply C.gzc_rt_shbase_lawA) D 15 144 L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) orig rep owned)
    as (valid & stack & geo & foot & apart & [null|[shadow hfp]] & _);[lia|].
  set (top:=bv_unsigned sp) in *. set (Q:=returned D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply evtF_cut.
  - exact (N.gz_skip_entry_walkAU ra sp gp tp t0 t1 t2 s0 s1 a0 x1 x2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      fr fc m p R lo (conj ptr (conj block (conj valid (conj stack (conj geo (conj foot (conj apart (conj shadow hfp))))))))).
  - intros cut (y0 & y1 & y2 & junk & first & -> & cells & edits & valid1 & stack1 & wm).
    set (saved:=frame junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) in *.
    fold top in cells,edits,stack1.
    destruct (GzipSkipFrameAU.enter resv D L R m first st d lb lib fk ra sp tp fc lo B p g depth orig pin hand edits wm valid1 stack1)
      as (inner & pin1 & hand1). rewrite <- (Z.max_l (D-144) de diagnostic) in inner at 1.
    assert (spill:S.frame p saved).
    { exists junk,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,s0,ra;split;[exact (proj1 (proj1 (proj1 cells)))|reflexivity]. }
    pose proof (proj1 (proj1 hand1)) as rep1. pose proof (proj1 (proj2 (GzipReadFieldsAU.status_fields first _ p g rep1))) as block1.
    apply evtF_done. eapply (GzipSkipLayoutLoopAU.run resv (D-144) S.site ltac:(lia) aligned refill n f p top lo B g d st L R lb lib fk first layout
      x1 x2 ra gp tp t0 t1 t2 y0 y1 y2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ra fr fc saved Q S.pieces eq_refl eq_refl fuel nx pending spill
      (Z.le_refl 144) inner rep1 owned (conj inv (conj (conj low bound) files))
      (conj block1 (conj (conj cells (conj stack1 (conj valid1 (conj geo foot)))) (conj apart hfp))) (proj1 pin1) S.eof_literal).
    + intros rs sx dx mf libx fcx Rx h link u0 u1 u2 v0 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 frx _ after _.
      exact (finish true D L R Rx m first mf d dx st sx lb lib libx fk ra sp gp tp fc fcx lo B p g h junk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        rs link u0 u1 u2 v0 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 frx depth diagnostic orig hand edits wm cells ltac:(discriminate) after).
    + intros sx dx mf libx fcx Rx h last after _ [ended same].
      destruct ended as (link & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & frx & fx & ->).
      cbn [W.sk_msA MS ms_fcsr] in same;subst fx.
      exact (finish false D L R Rx m first mf d dx st sx lb lib libx fk ra sp gp tp fc fcx lo B p g h junk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        (S.loop p x1 x2) link u0 u1 u2 (wz (-1)) v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 frx depth diagnostic orig hand edits wm cells (fun _=>eq_refl) after).
Qed.

Definition skip_contract D depth diagnostic aligned refill :=
  SkipCombined.lift resv D GzipFetchLayoutAU.required (skip_machine D depth diagnostic aligned refill).

Theorem call D : 144<D -> de<=D-144 -> (D-144) mod 8=0 ->
  GzipFetchIndexedAU.specification resv (D-144) -> GzipSkipLayoutEntryAU.indexed resv D.
Proof.
  intros depth diagnostic aligned refill.
  exact (SkipCombined.lower resv D GzipFetchLayoutAU.required
    (skip_contract D depth diagnostic aligned refill)).
Qed.
End Native.
