(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Frame Cells FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsBufferedOperationA
  GzipGetsBufferedModelA GzipGetsBufferedScanA GzipGetsBufferedFrameA GzipGetsBufferedPostA GzipGetsMemchrWindowA
  GzipGetsBufferedEntryA GzipGetsBufferedReturnA GzipGetsPublicEntryA GzipReadFrameA.
Import ListNotations.
Local Open Scope Z_scope.
Module M := GzipGetsBufferedModelA.
Module Op := GzipGetsBufferedOperationA.
Module Site := SA_A43_proof.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation io := AddrAS.d_sc_io.
Local Notation link := (wz (AddrAS.f_gzgets+956)).

Theorem callee {rc:runConstT} resv : Op.callee resv.
Proof.
  intros F FB R d0 d s m c sv i e g p n fc ms ctx state room slot kind payload available width form runtime
    (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s9 & s10 & t3 & t4 & t5 & t6 & fr & ->).
  pose proof ctx as (ok & upper & fb & slen & _). pose proof state as (fp & mc & frame & fake).
  pose proof room as (_ & _ & _ & inv). pose proof available as (mode & again & skip & have & more & stops).
  destruct (GzipGetsMemchrWindowA.prepare F FB R d s m c i e g p n mc inv slot payload mode have ltac:(lia))
    as (la & lib & er & cursor & opened & hand & window).
  assert (accepted:GzipBufferedGets.accepted g) by (repeat first [assumption|split|right]).
  set (top:=ac_s1 F). set (sp:=wz top). set (lo:=ac_lo F).
  pose proof (GzipGetsBufferedScanA.run F FB R d s m c sv i e g p n la lib er cursor
    ret (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB)) (wz (V_A F))
    (wz 2) (wz p) (wz (FB+208)) (wz n) s9 s10 (wz SHB) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ok upper fb slen fp opened hand window frame fake inv slot payload accepted have ltac:(lia)) as scan.
  eapply evtF_cut;[exact scan|].
  intros ms (junk & u0 & u1 & u2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 &
    mx & -> & saved & handx & ptr & wscan & mono & valid & stack).
  destruct (GzipGetsBufferedFrameA.ready resv F FB R d0 d s m c sv la lib er fc mx
    ctx fp room opened form runtime wscan mono valid) as (pre & (old & array) & topw & low).
  pose proof window as (cursor_lo & cursor_hi & _).
  fold top sp lo in saved,wscan,stack,pre,low,topw.
  unfold GzipGetsBufferedEntryA.slots in saved.
  replace (shadow_of p+15) with (shadow_of (p+120)) in saved by
    (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  pose proof (GzipGetsBufferedReturnA.run resv 4448 0 (ac_L F) R mx s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
    p g n cursor lo (ac_ab F) ret sp (wz (ac_gp F)) (wz RATP_A) (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB))
    (wz (V_A F)) (wz 2) (wz p) (wz (FB+208)) (wz n) s9 s10 (wz SHB) junk old
    link (wz (p+112)) (wz (FB+208)) u0 u1 u2 x1 x2 x3 x4 x5 x6 x7 u3 u4 u5 u6 fr fc
    ltac:(lia) pre handx mode skip have ltac:(lia) stops cursor_lo ltac:(lia) ptr array ltac:(rewrite topw;exact saved)) as copy.
  unfold GzipGetsBufferedReturnA.returned,GzipGetsBufferedReturnA.returned_at in copy;cbv zeta in copy.
  change (Z.of_nat (length (@nil Z))) with 0 in copy. rewrite ?Z.add_0_r,topw in copy. eapply evtF_mono;[exact copy|].
  intros ms (v0 & v1 & v2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & v3 & v4 & v5 & v6 & final &
    -> & updated & data & entire & wcopy & mono' & valid' & restored).
  eapply (GzipGetsBufferedPostA.restore resv F FB R d0 d s m c la lib er final sv i e g p n fc s9 s10 (wz SHB));
    try solve [eassumption|eapply wmono_trans;eassumption].
  - eapply munch_trans;eapply munch_weaken;[|exact wscan| |exact wcopy];
      intros a away;cbn [outside] in *;intuition lia.
  - unfold Site.ret43,arm_regsSA. rewrite ret_pc_even by
      (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]).
    repeat eexists.
Qed.

Definition dispatch {rc:runConstT} resv := Op.dispatch resv (callee resv).
