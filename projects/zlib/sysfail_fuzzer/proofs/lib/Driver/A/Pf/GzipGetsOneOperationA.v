(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA RTlsA ArmStmtSA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmKitM1SA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsOperandsA GzipGetsOneCallA GzipGetsOneSiteA.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsOneEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsOneModelA GzipGetsOneQueriesA GzipGetsOneOutputA GzipGetsOneStrlenA GzipGetsLineA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibDSA DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
Module Model := GzipGetsOneModelA.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Module Entry := GzipGetsOneEntryA.
Module Calc := ArmKitM1SA.
Module Op := SA_A43_proof.
Module W := SA_A43_walk.
Module Input := GzipGetsOperandsA.
Module One := GzipGetsOneSiteA.
#[local] Abbreviation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDA := (MD PStateA AsanCtrl.aptr zt zobj).

Section Row.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition scoped : Prop :=
  ltac:(let t:=eval unfold DriverOperationsA.operation, arm_stmtSAx in (DriverOperationsA.operation resv 43%N) in
    let applied:=eval pattern gz_roomSA in t in lazymatch applied with ?goal _ =>
      exact (goal (fun d=>gz_roomSA d /\ fst (Input.length_arg d)=1%N /\ Model.accepted_selection d)) end).

Local Definition same_slot := Model.same_slot.

Local Lemma same_model {T} R (a b:M PStateA T) s Q ms :
  a s=b s -> implMDA R b s Q ms -> implMDA R a s Q ms.
Proof. intros eq after;unfold implMDA in *;now rewrite eq. Qed.

 
Theorem success F FB R Rx d dx sx m mx cx sv i g p len raw k s9 s10 s11 fx ms :
  Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB Rx dx sx mx cx sv -> Op.room43 d k dx ->
  0<=k<=60 -> 0<=len<=32768 -> Op.gzslot43 dx cx i g p -> (gz_mode g=GZ_READ \/ gz_mode g=GZ_WRITE) ->
  GzipGetsLineA.line mx (Some raw) -> frm0 fx -> Zone.fpk (ac_L F) R Rx ->
  presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx ->
  Op.ret43 F FB (wz 2) W.SA43_RET_GETS (wz AddrAS.d_sc_io) (wz p) (wz (FB+208)) (wz len) s9 s10 s11 fx mx ms ->
  implMDA Rx (bindD (Op.mNT43 len 0 (GzqS.gz_errnum g) (GzqS.gzeof_m g))
    (fun _=>bindD (Op.mRP43 raw) (fun _=>retD DSL_OK)) dx) sx
    (fun r sy Ry my=>Zone.fpk (ac_L F) R Ry /\
      arm_postSA lr hp AI F FB 43%N d m sv (wz (ac_gp F)) (wz RATP_A) r sy Ry my) ms.
Proof.
  intros ctx state room ticks width slot mode bytes form fk kept
    (rr & j0 & j1 & j2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & j3 & j4 & j5 & j6 & fr & ->).
  apply Op.implMDA_prefix43. eapply (GzipGetsOneQueriesA.query resv F FB Rx dx sx mx cx sv i g p len AddrAS.d_sc_io);first [eassumption|exact (proj2 (proj2 (proj2 room)))|split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|idtac].
  intros m2 l1 l2 l3 l4 l5 l6 state2 held2 writes err eof.
  assert (line2:GzipGetsLineA.line m2 (Some raw)).
  { eapply GzipGetsLineA.keep;[exact bytes|exact writes|]. destruct ctx as (ok & top & block & _);apply GzipGetsOneQueriesA.away;assumption. }
  unfold arm_regsSA. eapply (W.sa43_s5 _ Rx (V_A F) (wz (GzqS.gzeof_m g)) (wz (GzqS.gz_errnum g)) (wz len) (wz 0) m2 fr fx),evtF_done.
  eapply Op.implMDA_bindD43.
  { eapply (GzipGetsOneOutputA.note_at resv F FB Rx d dx sx m2 cx sv k len 0 AddrAS.d_sc_io (Some raw));first [eassumption|now left]. }
  intros [] d2 s2 R2 ms (fk2 & ret & f2 & m3 & (r2 & u0 & u1 & u2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 & fr2 & ->)
      & form2 & (c2 & state3) & held3 & room2 & line).
  apply Op.implMDA_prefix43. unfold arm_regsSA. eapply (W.sa43_s6 _ R2 AddrAS.d_sc_io m3 fr2 f2);[exact (conj (Z.lt_le_incl _ _ (proj1 Op.scio43)) (proj2 Op.scio43))|intro zero;pose proof Op.scio43;lia|].
  intros _. eapply (GzipGetsOneStrlenA.run_line resv F FB R2 d2 s2 m3 c2 sv raw);try eassumption.
  intros m4 w0 w1 w2 h1 h2 h3 h4 h5 h6 h7 w3 w4 w5 w6 state4 held4 line4.
  unfold arm_regsSA. eapply (W.sa43_s7 _ R2 (V_A F) (wz AddrAS.d_sc_io) (wz (Z.of_nat (DeflateApi2.zstrlen raw))) m4 fr2 f2),evtF_done.
  eapply Op.implMDA_bindD43.
  { eapply (GzipGetsOneOutputA.report_at resv F FB R2 d d2 s2 m4 c2 sv (k+1) raw);first [eassumption|lia]. }
  intros [] d3 s3 R3 ms (fk3 & ret3 & f3 & m5 & (r3 & v0 & v1 & v2 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & v3 & v4 & v5 & v6 & fr3 & ->)
      & form3 & state5 & held5 & room3).
  apply implMDA_ret. unfold arm_regsSA. eapply (W.sa43_s8 _ R3 m5 fr3 f3),evtF_done.
  eapply (Op.post43 lr hp AI F FB R R3 d d3 s3 m m5 sv _ _ DSL_OK (k+1+1));try solve [eassumption|unfold DSL_OK;lia|lia].
  - eapply Zone.fpk_trans;[exact fk|]. eapply Zone.fpk_trans;eassumption.
  - eapply Op.presFA_trans43;[exact kept|]. eapply Op.presFA_trans43;[exact held2|].
    eapply Op.presFA_trans43;[exact held3|]. eapply Op.presFA_trans43;eassumption.
Qed.

Theorem operation : scoped.
Proof.
  unfold scoped. intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok top block fp (c & mc) len frame fake inv room nbits reserved -> -> frm cap (gz & capacity & accepted) kit.
  pose proof (Model.ordinary d accepted) as table.
  cbn [DslRunD.dtD_step DslZlibDSA.zlib_targetSA DslZlibDS.zlib_targetS DslZlibDS.zlib_targetS_e].
  unfold DslZlibDS.z_stepS. cbn [N.eqb N.leb Pos.eqb Pos.leb Pos.compare].
  apply (A_hsiteSA.implMDA_run_bind R _ (fun d0:DS=>(d_t d0,d0)));[intros;reflexivity|].
  cbn [fst snd]. rewrite (proj2 (Z.ltb_ge _ _) (proj1 (cap ltac:(lia)))).
  assert (ctx:Op.ctx43 resv F FB sv) by exact (conj ok (conj top (conj block (conj len reserved)))).
  assert (state:Op.st43 lr hp AI F FB R d s m sv) by (exists c;exact (conj fp (conj mc (conj (ex_intro _ lo (ex_intro _ mid frame)) fake)))).
  assert (room0:Op.room43 d 0 d) by exact (conj room (conj gz (conj (ArmKitPA.mf_reflA 0 d ltac:(lia) (proj1 (proj1 room))) inv))).
  eapply same_model;[exact (Model.operation resv d s capacity table)|].
  eapply Op.implMDA_bindD43;[eapply Entry.enter;eassumption|].
  intros item dx sx Rx ms (fk & fx & mx & form & kept & roomx & exit).
  destruct item as [[[i e] [out g]]|].
  2:{ destruct exit as (v & rs7 & rs8 & present & (ra' & j0 & j1 & j2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & j3 & j4 & j5 & j6 & fr' & ->)).
      apply implMDA_ret,evtF_done. eapply (Op.post43 lr hp AI F FB R Rx d dx sx m mx sv _ _ DSL_SKIP 0);try solve [eassumption|unfold DSL_SKIP;lia|lia]. }
  destruct exit as (p & machine_return &
    (cx & statex & handle & count) & (-> & byte) & kind & payload & selected & mode).
  pose proof roomx as (_ & _ & _ & invx).
  pose proof (same_slot dx i e g invx (proj1 (proj2 handle)) selected payload kind) as same.
  cbv beta iota zeta delta [Model.tail].
  match goal with |- implMDA _ _ _ _ ?M => eapply Op.implMDA_bindD43 with (Q1:=fun r sy Ry ms=>r=(tt,dx) /\ sy=sx /\ Ry=Rx /\ ms=M) end.
  { eapply Op.implMDA_run43 with (g:=fun _=>(tt,dx)).
    - intro s0. change (mret (tt,Op.hs43 dx i g (h_n e)) s0=mret (tt,dx) s0). now rewrite same.
    - apply evtF_done;repeat split. }
  intros [] d1 s1 R1 after_store (eqd & -> & -> & ->). injection eqd as ->.
  eapply success with (cx:=cx)(mx:=mx)(k:=0)(i:=i)(g:=g)(p:=p)(raw:=[0]);first
    [eassumption|lia|now left|apply GzipGetsLineA.one;exact byte].
Qed.
End Row.
