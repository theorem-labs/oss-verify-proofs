(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame GzHandleSA ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzRepsCA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA ABase AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA GzRhinvCA LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetsOneInputsA GzipGetsBufferedEntryA
  GzipGetsRefillWalkA GzipGetsRefillStartA GzipGetsRefillFrameA GzipGetsPublicEntryA GzipReadFrameA GzRdOpsNrLeafPfA
  GzipFetchCallerFrameA GzipReadFileStartFrameA GzipRuntimePinA SA_A43_walk.
Import ListNotations.
Local Open Scope Z_scope.

Module E := GzipGetsBufferedEntryA.
Module W := GzipGetsRefillWalkA.
Module FC := GzipFetchCallerFrameA.
Module Op := SA_A43_proof.
Module I := GzipGetsOneInputsA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ret := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation back := (wz (AddrAS.f_gzgets+884)).
Local Notation thread := (wz RATP_A).
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

Definition outer F FB p n junk s9 s10 := E.slots junk p n 3 ++
  GzipReadFrameA.grd_savedA (wz SHB) s10 s9 (wz n) (wz (FB+208)) (wz p) (wz 2) (wz (V_A F))
    (wz (shadow_of FB)) (wz FB) (wz (ac_s1 F)) (wz (ac_sp F)) ret.

Definition at_fetch {rc:runConstT} resv D F FB R d s m c p g n fc ms :=
  let top:=ac_s1 F in let lo:=ac_lo F in
  exists la lib er junk s9 s10 mx t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 fr,
    ms=MS (W.loop_regs p top back (wz (ac_gp F)) thread t0 t1 t2 (wz p) (wz SHB) (wz io) (wz io)
      (wz (-5)) a5 a6 a7 (wz io) (wz (p+112)) (wz (FB+208)) (wz n) (wz 0) (n-1) t3 t4 t5 t6)
      fr (wz AddrAS.f_gz_fetch) fc None mx (seg_rom psegsAS) /\
    A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er /\ handle m d lib p g /\
    GzipReadFileStartFrameA.pre resv D 0 (ac_L F) R mx s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
      ret (wz top) thread fc lo (ac_ab F) /\ GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA mx thread /\
    handle mx d lib p g /\ FC.saved FC.gzgets p mx R top lo (outer F FB p n junk s9 s10) /\
    Z.of_nat (cells_size (outer F FB p n junk s9 s10))=176 /\ bv_unsigned (wz top)=top /\
    munch [(top-176,top)] m mx /\ wmono psegsAS m mx /\
    exists old,rw_cells psegsAS m io [CB 32769 old] /\ rw_cells psegsAS mx io [CB 32769 old].

Theorem run {rc:runConstT} resv D F FB R d0 d s m c sv i e g p n fc ms :
  4528<=D<=ARM_STACK_A-SA_DS_FRAME -> Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R d s m c sv ->
  Op.room43 d0 0 d -> Op.hslot43 d c i e p -> h_p e=Some (DslZlibS.ZO_gz g) ->
  GzipBufferedGets.accepted g -> gz_have g=0 -> 1<n<=32768 -> frm0 fc ->
  (exists m0,DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  GzipGetsPublicEntryA.callsite F FB p n fc m ms -> evtF psegsAS R (at_fetch resv D F FB R d s m c p g n fc) ms.
Proof.
  intros depth ctx state room slot payload allowed empty width form runtime
    (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s9 & s10 & t3 & t4 & t5 & t6 & fr & ->).
  pose proof ctx as (ok & upper & fb & slen & _). pose proof state as (fp & mc & frame & fake).
  pose proof room as (_ & _ & _ & inv).
  destruct (I.selected_handle F FB R d s m c i e g p mc inv slot payload) as (la & lib & er & opened & hand).
  destruct (I.inputs F FB R d s m c sv i e g p 176 ltac:(unfold ARM_STACK_A,SA_DS_FRAME;lia)
    ok upper fb slen fp mc frame fake inv slot payload allowed) as
    (byte0 & ptr & above & block & hfp & base & geo & area & apart & valid & stack & modecell & errcell &
     havecell & againcell & skipcell & e32 & h32 & guard & dest & shadow & sfp & topw).
  set (top:=ac_s1 F) in *. set (lo:=ac_lo F) in *.
  pose proof (E.enter ret (wz top) (wz (ac_gp F)) thread t0 t1 t2 (wz (ac_sp F)) (wz top) (wz p) n a3 a4 a5 a6 a7
    (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) (wz p) (wz (FB+208)) (wz n) s9 s10 (wz SHB) t3 t4 t5 t6
    fr fc m R p lo (gz_err g) (gz_have g) ptr above block hfp base geo area apart valid stack modecell errcell havecell
    againcell skipcell e32 h32 guard ltac:(lia)) as enter.
  rewrite topw in enter,geo,area,apart,stack.
  assert (kept:forall mx,munch [(top-176,top)] m mx -> wmono psegsAS m mx ->
       gz_blkA mx p /\ rw_cells psegsAS mx p [C4 (wz 0)]).
  { intros mx edits mono. split.
    - eapply gz_blkA_munch;[exact (Z.lt_le_incl _ _ (proj1 (proj1 slot)))| |exact block|exact edits].
      intros x band. pose proof geo as (_ & _ & _ & high & _). cbn [outside];split;[lia|exact Logic.I].
    - rewrite empty in havecell. eapply rw_cells_transport;[exact havecell|exact edits|exact mono|].
      cbn [disjoint_from cells_size csize];intuition lia. }
  eapply evtF_cut;[exact enter|]. intros cut (m1 & junk & -> & saved & edits1 & valid1 & free1 & wm1).
  destruct (kept m1 edits1 wm1) as (block1 & _).
  pose proof (GzipGetsRefillStartA.header R m1 top lo p n junk ret (wz (ac_sp F)) (wz top) (wz FB) (wz (shadow_of FB))
    (wz (V_A F)) (wz 2) (wz p) (wz (FB+208)) (wz n) s9 s10 (wz SHB) ret (wz (ac_gp F)) thread t0 t1 t2 (wz 2)
    (wz (FB+208)) (wz n) s9 s10 a5 a6 a7 t3 t4 t5 t6 fr fc block1 hfp geo area apart valid1 free1 saved width) as header.
  eapply evtF_cut;[exact header|]. intros cut (mx & -> & saved' & edits2 & good & free & wm2).
  pose proof (munch_trans _ _ _ _ edits1 edits2) as edits. pose proof (wmono_trans _ _ _ _ wm1 wm2) as wm.
  destruct (kept mx edits wm) as (blockx & none).
  eapply evtF_mono;[eapply W.call_empty;[exact blockx|exact hfp|exact (proj1 area)|exact none]|].
  intros ms ->. unfold at_fetch;fold top lo.
  destruct (GzipGetsRefillFrameA.ready resv D F FB R d0 d s m c sv la lib er p g fc mx
      depth ctx fp room opened hand form runtime edits wm good) as (pre & pin & handx & old).
  exists la,lib,er,junk,s9,s10,mx,t0,t1,t2,a5,a6,a7,t3,t4,t5,t6,fr.
  split;[reflexivity|]. refine (conj opened (conj hand (conj pre (conj pin (conj handx _))))).
  split.
  - exact (conj blockx (conj (conj saved' (conj free (conj good (conj geo area)))) (conj (or_introl apart) hfp))).
  - exact (conj eq_refl (conj topw (conj edits (conj wm old)))).
Qed.
