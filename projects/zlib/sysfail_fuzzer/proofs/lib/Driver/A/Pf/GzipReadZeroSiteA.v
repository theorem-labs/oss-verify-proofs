(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac MState Walk FP Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadWrongModeA GzipReadSiteA GzipReadReturnA GzipReadOperationA GzipReadPublicZeroA GzipReadSeriousA GzipReadModeA GzRdOpsNrPfA
  GzipReadBufferPostA GzipGetcCallerA SA_A39_model SA_A39_steps SA_A39_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzRepsCA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadWrapperStatusA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuelS ZHooksS.
Import ListNotations.
Local Open Scope Z_scope.
Module Site := GzipReadSiteA.
Module Model := SA_A39_model.
Module After := GzipReadReturnA.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz SA_A39_walk.SA39_RET_READ).
Module C := GzCallInstSA.
Module Public := GzipReadPublicZeroA.
Module Status := GzipReadWrapperStatusA.
Local Notation io := AddrAS.d_sc_io.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation AI := AInstanceFSA.AI_SA.

Local Lemma model f sf g gh : gz_mode g=GZ_READ -> gz_again g=0 ->
  GzReadFuelS.rd_gzread2 f sf 0 g gh=Prog.MRet ((Public.answer (gz_err g),[],g),gh).
Proof.
  intros mode idle. unfold GzReadFuelS.rd_gzread2,GzReadM.gzread_m,Public.answer.
  rewrite mode,idle,!Z.eqb_refl. cbn [negb]. unfold GzReadM.gz_serious.
  change ZIface.Z_OK with 0. change ZIface.Z_BUF_ERROR with (-5).
  destruct ((gz_err g=?0) || (gz_err g=?-5))%bool eqn:err,(gz_have g=?0) eqn:have;
    cbn [negb andb];cbv beta iota zeta delta [ZIface.sbind ZIface.sret GzReadM.gz_read_m Prog.mbind fst snd];
    cbn [Z.eqb Z.leb Nat.eqb length negb];rewrite ?idle,?Z.eqb_refl,?err;reflexivity.
Qed.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).

Local Lemma reading :
  Site.call resv (fun n g => n=0 /\ gz_mode g=GZ_READ /\ gz_again g=0 /\ Status.destination (gz_err g) 0 (gz_have g)=188).
Proof.
  intros F FB R d0 s m0 m c0 sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
    ctx inv0 room gzip file bits (fp & mem & frame & fake) kept found kit pin frm src width cursor (zero & mode & idle & next).
  set (d:=Model.rd39_d4 d0) in *. set (c:=Model.rd39_c3 c0 (to_bytes (d_prog d0))) in *.
  rewrite zero. pose proof ctx as (ok & sp & block & ln & reserved).
  pose proof (Model.rd39_dinv d0 inv0 cursor) as inv. fold d in inv.
  pose proof (Model.rd39_mf d0 cursor) as effect. fold d in effect.
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
  pose proof room as ((_ & alloc & _) & _).
  assert (ticks:d_alloc_n d + 0 < 2^31) by (pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect);unfold ARM_TICKS_MAX in alloc;lia).
  assert (fit:0<4448<=ARM_STACK_A-SA_DS_FRAME) by (unfold ARM_STACK_A,SA_DS_FRAME;lia).
  destruct (GzipGetcCallerA.ready resv F FB R d s m c la lib ret fc 4448 0 ok sp fp opened inv fit ticks frm eq_refl reserved
    ltac:(exists m;split;[exact kit|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_refl])) as [pre _].
  eapply (After.join F FB R d m g p 0 s6 s10 s11 resv d0 s m0 c sv idx e 4448 la lib);
    try solve [eassumption|apply Site.handles|lia].
  apply After.reader_lift.
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _
    (Public.answer (gz_err g),([]:list Z),g) d s).
  { apply model;assumption. }
  pose proof (proj1 (proj1 hand)) as rep.
  assert (owned:GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (d_blocks d) lib) g ((ac_lb F++la)++lib)).
  { destruct (proj2 hand) as (distinct & listed & ids). split;[exact distinct|]. split;[|exact ids].
    intros id member. destruct (listed id member) as (k & at_id & present). exists k;split;[exact at_id|apply in_or_app;now right]. }
  set (top:=ac_s1 F).
  assert (lit:bv_unsigned (wz top)=top) by (apply wa_unsigned;pose proof ok as (_ & low & deep & high & ceil & _);
    pose proof (@ATOP_lo rc);unfold top,ARM_STACK_A,SA_DS_FRAME,ATOP_MIN in *;lia).
  destruct (GzRdOpsNrPfA.nr_entryA (C.gzc_AHEAPA AI) C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA
    C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun L=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L resv)
    gd gi ltac:(apply C.gzc_sys_pre_lawA) ltac:(apply C.gzc_aheap_below_lawA) ltac:(apply C.gzc_aheap_fp_lawA)
    ltac:(apply C.gzc_rt_shbase_lawA) 4448 0 352 (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
    ret (wz top) (wz RATP_A) fc (ac_lo F) (ac_ab F) p g ltac:(lia) pre rep owned)
    as (valid & stack & geo & area & _ & shadows & (lower & upper) & floor & bound & blocks).
  pose proof (proj1 src) as pos. destruct shadows as [null|[base hfp]];[lia|].
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & copy).
  unfold arm_regsSA. eapply evtF_mono.
  { eapply (Public.native R m fr fc ret (wz top) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz top) a3 a4 a5 a6 a7
    (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) s6 (wz p) (wz 0) (wz (FB+272)) s10 s11 t3 t4 t5 t6 (ac_lo F) (wz io) p _ g);
    try eassumption;lia. }
  intros ms (y1 & y3 & final & -> & written & wm & mi & restored).
  assert (changed:GzCallA.gz_stk_chgA psegsAS (ac_lo F) (bv_unsigned (wz top)) m final)
    by (split;[exact wm|intros x away;apply written;cbn [outside];intuition lia]).
  pose proof (proj1 (GzRdOpsNrPfA.nr_reppostA gd gi ltac:(GzipReadModeA.frame_law) ltac:(GzipReadModeA.frame_law)
    m final _ p g _ (ac_lo F) (bv_unsigned (wz top)) rep owned blocks lower upper floor changed)) as rep'.
  assert (empty:rw_cells psegsAS final io [CB 0 []]).
  { split;[split;[cbn;tauto|apply bytes_at_nil;split;apply Z.leb_le || apply Z.ltb_lt;reflexivity]|].
    unfold wr_at. split;[change (0<=io);apply Z.leb_le;reflexivity|]. split;[change (io+0<=2^64);apply Z.leb_le;reflexivity|].
    intros j interval;cbn in interval;lia. }
  rewrite lit in written,restored.
  exists t0,t1,t2,y1,(wz 0),y3,(wz (-5)),a5,a6,a7,t3,t4,t5,t6,fr,fc,final,lib.
  split;[reflexivity|]. split.
  - eapply (GzipReadBufferPostA.buffered F FB R d s m final c la lib fc p g 0 [] 4448);
      try solve [eassumption|unfold ARM_STACK_A,SA_DS_FRAME;lia].
    eapply munch_weaken;[|exact written]. intros x away;cbn [outside fst snd] in *;intuition lia.
  - split;[intros id ent k _ _ mapped;eapply LibBlkMapA.bmapA_In;exact mapped|].
    split;[exact (proj2 hand)|]. split;[intros id ent at_id;left;exact at_id|].
    split;[exact (conj (conj rep' rh) (conj wq (conj ui copy)))|].
    split;[exact empty|]. split;[intros id _ _;reflexivity|now exists []].
Qed.

Theorem call : Site.call resv (fun n g => n=0 /\ gz_again g=0).
Proof.
  intros F FB R d s m0 m c sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
    ctx inv room gzip file bits state kept found kit pin frm src width cursor (zero & idle).
  destruct (Z.eq_dec (gz_mode g) GZ_READ) as [mode|wrong].
  2:{ eapply GzipReadWrongModeA.call;eassumption. }
  destruct (GzReadM.gz_serious g) eqn:bad,(Z.eq_dec (gz_have g) 0) as [empty|pending].
  1:{ eapply GzipReadSeriousA.call;eassumption || exact (conj bad (conj idle empty)). }
  all: eapply reading;try eassumption;split;[exact zero|];split;[exact mode|];split;[exact idle|].
  - unfold Status.destination. rewrite (proj2 (Z.eqb_neq _ _) pending). cbn [negb];now rewrite Bool.orb_true_r.
  - unfold GzReadM.gz_serious in bad. apply Bool.negb_false_iff in bad.
    unfold Status.destination. rewrite (Bool.orb_comm (gz_err g=?-5) (gz_err g=?0)),bad. reflexivity.
  - unfold Status.destination. rewrite (proj2 (Z.eqb_neq _ _) pending). cbn [negb];now rewrite Bool.orb_true_r.
Qed.
Theorem operation d : Site.accesses d (fun n g => n=0 /\ gz_again g=0) -> GzipReadOperationA.on_input resv d.
Proof. exact (Site.operation_on resv _ call d). Qed.
End Caller.
