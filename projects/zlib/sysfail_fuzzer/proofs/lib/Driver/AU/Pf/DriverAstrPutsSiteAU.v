(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require WriteCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PutsCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPuts Require Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PutsDriverBridgeAU PutsDriverAU PutsDriverWalkAU PutsStringAU CharSlotAU
  DriverAstrPutsReportAU DriverAstrRepAU SAU_A53_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require StringOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA PinnedGzipCloseAU DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
Import ListNotations. Local Open Scope Z_scope.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit.
Local Notation ret := (w44 PutsDriverWalkAU.SA47_RET_GZPS).
Section Sites.
Context {rc : runConstT}.
Definition owned := PutsStringAU.CS47c lr hp AI.

Theorem string resv : PutsDriverAU.CSTR47_stmt resv lr hp AI owned 0.
Proof.
  apply PutsStringAU.CSTR47_cl; [| |lia].
  - eapply StringOperationA.framed;[exact DriverAstrRepAU.frame|exact DriverAstrRepAU.vm|].
    intros m d ps la lib old p a n arena handles target blocks [rep valid]. split;[|exact valid].
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_arenaA _ _
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full);eassumption.
  - intros F FB R d s m mx c ok _ mem keep fake.
    exact (SAU_A53_sites.site_dfk53 lr hp AI F FB R d s m c mx ok mem fake keep).
Qed.

Theorem puts resv (compress:PinnedGzipCloseAU.compress resv) (initialize:PinnedGzipCloseAU.initialize resv) :
  PutsDriverAU.GZPUTS47_stmt resv lr hp AI kit owned DriverAstrPutsReportAU.filed 0 8.
Proof.
  intros F FB R d0 d s m c sv i e g p a cs t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc
    (ok & stack & blk & align & len & res) (fp & mc & frame & fake & mi & global) room same_handles src addr
    (id & base & tail & lib & err & address & strong & arena & cell & chars & nul & width) kr flags.
  pose proof room as (arm & gz & mf & inv & cap & bits). pose proof src as (p_range & sl & hn_range & kind & payload & found & pointer).
  assert (errval:err=w44 (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in strong;tauto). subst err.
  assert (prior:GzBoundS.gz_runU (d_steps d-1) g).
  { rewrite (ArmKitPA.mf_stepsA _ _ _ mf). apply (proj2 gz i g sl). now rewrite <-same_handles,found. }
  assert (steps:1<=d_steps d) by (rewrite (ArmKitPA.mf_stepsA _ _ _ mf);exact (proj1 gz)).
  assert (space:d_alloc_n d+32<2^31).
  { destruct arm as ((_ & ticks & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ mf);unfold ARM_TICKS_MAX in ticks;lia. }
  pose proof (PutsDriverBridgeAU.run resv F FB R d s m c sv i e g p a cs id base tail lib ret (w44 (ac_sp F)) (w44 (ac_s1 F))
    (w44 FB) (w44 (shadow_of FB)) (w44 FB) (w44 (FB+144)) (w44 p) (w44 a) s8 s9 s10 (w44 (V_A F))
    (GzipPuts.Combined.lift resv (PutsCallAU.call resv (WriteCombined.verified resv compress initialize)))
    t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc (conj ok (conj stack (conj blk (conj len res)))) fp frame fake strong src inv
    steps prior space address addr ltac:(rewrite address;exact cell) chars nul ltac:(lia) kr flags ltac:(vm_compute;reflexivity)) as run.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;[exact run|].
  intros [[r gx] dx] sx Rx ms (public & signed & ticks & exit & di & valid & got & ptr & fp' & mem' & frame' & fake' & saved & retained & scan).
  destruct public as (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & frx & fx & mx & lib' & eq_ms & pc & _).
  subst ms. split;[exact (proj1 (proj1 pc))|]. exists fx,mx. split.
  { exists ret,i0,i1,i2,b1,b2,b3,b4,b5,b6,b7,i3,i4,i5,i6,frx.
    assert (even:ret_pc ret=ret) by (apply bv_eq;vm_compute;reflexivity). now rewrite even. }
  split;[exact (proj1 (proj2 pc))|]. split;[exact signed|]. split;[exact saved|]. split.
  { split;[exact arm|]. split;[exact gz|]. split;[|exact (conj di (conj cap bits))].
    apply (ArmKitPA.mf_transA 0 8 d0 d dx mf);try lia.
    pose proof (ArmKitPA.mf_pcA _ _ _ mf);constructor;try solve [exact ticks|rewrite exit;reflexivity|rewrite exit;cbn;lia|rewrite exit;exists [];reflexivity].
    rewrite exit. change (d_pc d<=d_pc d<=d_fe d). split;[lia|]. pose proof (di_wf _ inv) as wf;destruct wf;lia. }
  split;[exact scan|]. unfold DriverAstrPutsReportAU.filed,CharSlotAU.PS46c.
  assert (dh:d_h dx=d_h d) by (rewrite exit;reflexivity).
  assert (store:sd_h dx (set_nthN i (d_h dx) {|h_kind:=K_GZ;h_p:=Some(ZO_gz gx);h_n:=h_n e|})=GzSlotUpdatesA.store dx i gx).
  { unfold GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h. now rewrite dh,found. }
  rewrite store. split;[exact valid|]. split;[exact sl|]. split;[exact p_range|]. split;[exact got|].
  exists c. exact (conj fp' (conj mem' (conj frame' (conj fake' ptr)))).
Qed.
End Sites.
