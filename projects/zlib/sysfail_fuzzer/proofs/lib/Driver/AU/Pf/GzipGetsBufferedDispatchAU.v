(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Frame Cells FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsBufferedModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU GzipGetsOneContextAU
  GzipGetsBufferedOperationAU GzipGetsMemchrWindowAU GzipGetsBufferedScanAU
  GzipGetsBufferedInputsAU GzipGetsBufferedReturnAU GzipGetsBufferedPostAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz GzipGetsOneContextAU.SA43_RET_GETS).
Local Notation link := (wz (AddrAUS.f_gzgets+476)).

Local Notation io := AddrAUS.d_sc_io.

Definition return_frame {rc:runConstT} F p m final :=
  AddrAUS.img_hi<=p /\ wmono psegsAUS m final /\
  munch [(io,io+32769);(ac_s1 F-4240,ac_s1 F);(p,p+4);(p+8,p+24)] m final.

Definition framed_callee {rc:runConstT} resv : Prop :=
  ltac:(let T:=eval unfold GzipGetsBufferedOperationAU.callee in (GzipGetsBufferedOperationAU.callee resv) in
    let T:=eval pattern (@GzipGetsBufferedOperationAU.returned rc) in T in
    lazymatch T with ?service _ =>
      exact (service (fun F FB R d s m sv i e g p n fc ms =>
        GzipGetsBufferedOperationAU.returned F FB R d s m sv i e g p n fc ms /\ return_frame F p m (ms_mem ms))) end).

Theorem callee_with_frame {rc:runConstT} resv : framed_callee resv.
Proof.
  intros F FB R d0 d s m c sv i e g p n fc ms ctx state room slot kind payload available width form runtime
    (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s9 & t3 & t4 & t5 & t6 & fr & ->).
  pose proof ctx as (ok & upper & fb & slen & _). pose proof state as (fp & mc & frame & fake).
  pose proof room as (_ & _ & _ & inv). pose proof available as (mode & again & skip & have & more & stops).
  destruct (GzipGetsMemchrWindowAU.prepare F FB R d s m c i e g p n mc inv slot payload mode have ltac:(lia))
    as (la & lib & er & cursor & opened & hand & window).
  assert (accepted:GzipBufferedGets.accepted g) by (repeat first [assumption|split|right]).
  set (top:=ac_s1 F). set (lo:=ac_lo F).
  pose proof (GzipGetsBufferedScanAU.run F FB R d s m c sv i e g p n la lib er cursor
    ret (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz top) (wz FB) (wz (shadow_of FB)) (wz FB)
    (wz 2) (wz n) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F)) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ok upper fb slen fp opened hand window frame fake inv slot payload accepted have ltac:(lia)) as scan.
  eapply evtF_cut;[exact scan|].
  intros ms (junk & u0 & u1 & u2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 &
    mx & -> & saved & handx & ptr & wscan & mono & valid & stack).
  destruct (GzipGetsBufferedInputsAU.prepare F FB R d s m c la lib er mx p g n cursor
    ok upper fp opened hand window mode have ltac:(lia) stops wscan mono valid stack) as (old & original & ready).
  pose proof window as (cursor_lo & cursor_hi & _). pose proof ok as (_ & floor & _).
  pose proof (GzipGetsBufferedReturnAU.run R mx d lib p g n cursor top lo
    ret (wz (ac_gp F)) (wz RATP_A) (wz (ac_sp F)) (wz top) (wz FB) (wz (shadow_of FB)) (wz FB)
    (wz 2) (wz n) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F)) junk old
    link (wz SHB) (wz p) u0 u1 u2 x1 x2 x3 x4 x5 x6 x7 u3 u4 u5 u6 fr fc
    mode have ltac:(lia) stops cursor_lo ltac:(unfold lo;lia) ready saved) as copy.
  eapply evtF_mono;[exact copy|].
  intros ms (v0 & v1 & v2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & v3 & v4 & v5 & v6 & final &
    -> & updated & data & entire & wcopy & mono' & valid' & restored).
  pose proof ready as (raw & byte & _ & copied & _ & _ & _ & _ & heap & _).
  set (k:=Z.of_nat (length (GzipGetsBufferedModelA.contents n g))).
  change (0<k<n) in copied.
  assert (writes:munch [(io,io+k+1);(top-4240,top);(p,p+4);(p+8,p+24)] m final).
  { fold top in wscan. fold k in wcopy.
    eapply munch_trans;eapply munch_weaken;[|exact wscan| |exact wcopy];
      intros a away;clear -away;cbn [outside] in *;intuition lia. }
  split.
  - eapply (GzipGetsBufferedPostAU.restore resv 4240 F FB R d0 d s m c la lib er final sv i e g p n fc s9 (wz SHB));
      try solve [eassumption|eapply wmono_trans;eassumption].
    + unfold ARM_STACK_A,SAU_DS_FRAME;lia.
    + unfold BufferContractAU.ret37,arm_regsSAU. rewrite ret_pc_even by
        (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]).
      repeat eexists.
  - unfold return_frame;cbn [ms_mem]. fold top. split;[exact heap|]. split;[eapply wmono_trans;eassumption|].
    eapply munch_weaken;[|exact writes]. intros a away;cbn [outside] in *;intuition lia.
Qed.

Theorem callee {rc:runConstT} resv : GzipGetsBufferedOperationAU.callee resv.
Proof.
  intros F FB R d0 d s m c sv i e g p n fc ms ctx state room slot kind value ready size form kit call.
  eapply evtF_mono;[exact (callee_with_frame resv F FB R d0 d s m c sv i e g p n fc ms
    ctx state room slot kind value ready size form kit call)|intros last [returned _];exact returned].
Qed.

Definition dispatch {rc:runConstT} resv := GzipGetsBufferedOperationAU.dispatch resv (callee resv).
