(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Walk Cells FP SysStep RunConst ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzBoundS GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DispatchSA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame ArmStmtSA RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWriteSA AddrAS GzRepsCA GzCallInstSA GzCallA GzReadSA GzReadSAW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA A_minvA ASpPresSA DriverOperationsA AciRowsSA DriverRuntimeKitA ArmKitSimSA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A39_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadReturnA GzipReadSiteA GzipReadStaticA GzipReadWrongModeA
  GzipGetcRegistrationA GzipGetcEffectSiteA GzipGetcInvokeA GzipGetcCallerA SA_A39_steps SA_A39_walk SA_A39_model.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module Site := GzipReadSiteA.
Module Model := SA_A39_model.
Module Reg := GzipGetcRegistrationA.
Module Source := GzipGetcCallerA.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ret := (wz SA_A39_walk.SA39_RET_READ).
Local Notation tp := (wz RATP_A).
Local Notation loc := AciLocaleSA.LOCP_SA.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation ticks := GzReadPW2.GZREADX_TICKS_W.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).

Local Lemma prepared_target (d:DS) : d_t (Model.rd39_d4 d)=d_t d.
Proof.
  destruct (Model.rd39_prstep3 d) as (pc & rng & step & _).
  assert (target:d_t (Model.rd39_d3 d)=d_t d) by (rewrite step;reflexivity).
  unfold Model.rd39_d4,ArmKitSimSA.flagDA,ArmKitSimSA.flag_fillA,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA.
  destruct (d_nbits (Model.rd39_d3 d)=?0),(d_fe (Model.rd39_d3 d)<=?d_pc (Model.rd39_d3 d));exact target.
Qed.
Definition reachable g := exists hs idx,Reg.model_table hs /\ DslState.h_p (DslBytes.nthN idx hs DslState.h_empty)=Some (ZO_gz g).
Section Invoke.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition specification := @GzReadSAW2.gzread_stmtSAW2K rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv) (C.gzc_aclientA AI) loc resv gd gi.
Lemma prepare D F FB R d0 s m c0 sv idx e g p fc :
  let d:=Model.rd39_d4 d0 in let c:=Model.rd39_c3 c0 (to_bytes (d_prog d0)) in
  Site.Row.ctx39 resv F FB sv -> dinv d0 -> arm_roomA d0 -> gz_roomSA d0 -> Site.Row.fcap39 d0 ->
  Site.Row.st39c OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA AI F FB R d s m c sv ->
  DriverRuntimeKitA.kit m -> frm0 fc -> ShadowGzipHandle.source d c idx e g p ->
  d_pc d0<=d_fe d0 -> 0<D<=ARM_STACK_A-SA_DS_FRAME ->
  exists la lib, ArmKitPA.mfSA 0 d0 d /\ dinv d /\
    Opened.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) /\
    GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA m d lib p g /\ GzBoundS.gz_bndU g /\ GzReadSAW2.rd_f2sA g d /\
    Source.pre resv D ticks (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) ret (wz (ac_s1 F)) tp fc (ac_lo F) (ac_ab F) /\
    sbufs_cellsA m.
Proof.
  intros d c ctx inv0 room gzip cap state kit frm src cursor fits.
  pose proof ctx as (ok & stack & block & length_sv & reserved). destruct state as (fp & mem & frame & fake).
  pose proof (Model.rd39_mf d0 cursor) as prefix. pose proof (Model.rd39_dinv d0 inv0 cursor) as inv.
  pose proof (Site.handles d0) as hs. pose proof (prepared_target d0) as sys. fold d in prefix,inv,hs,sys.
  destruct (Source.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
  pose proof src as (pv & slot & number & kind & payload & selected & ptr). rewrite <-selected in payload.
  assert (steps:1<=d_steps d) by (rewrite (ArmKitPA.mf_stepsA _ _ _ prefix);exact (proj1 gzip)).
  assert (run:GzBoundS.gz_runU (d_steps d-1) g).
  { rewrite (ArmKitPA.mf_stepsA _ _ _ prefix). apply (proj2 gzip idx g slot). now rewrite <-hs. }
  change (Site.Row.fcap39 d0) in cap. destruct cap as [capped absent]. rewrite <-sys in capped,absent.
  assert (environment:GzBoundS.gz_bndU g /\ GzReadSAW2.rd_f2sA g d).
  { exact (GzipGetcEffectSiteA.environment F FB R d s m c sv g 0 length_sv inv ltac:(lia) la lib opened steps run capped absent). }
  destruct environment as [bounded dpre].
  assert (room_ticks:d_alloc_n d+ticks<2^31).
  { pose proof (ArmKitPA.mf_alloc_nA _ _ _ prefix). destruct room as ((_ & slack & _) & _). unfold GzReadPW2.GZREADX_TICKS_W,ARM_TICKS_MAX in *;lia. }
  assert (self_kit:exists old,DriverRuntimeKitA.kit old /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) old m).
  { exists m. split;[exact kit|apply ASpPresSA.presFA_refl]. }
  destruct (Source.ready resv F FB R d s m c la lib ret fc D ticks ok stack fp opened inv fits room_ticks frm eq_refl reserved self_kit) as (entered & _).
  assert (scbuf:sbufs_cellsA m) by (unfold Opened.MemInvAo in opened;tauto).
  exists la,lib. repeat first [assumption|split].
Qed.
Theorem call D : specification D -> 0<D<=ARM_STACK_A-SA_DS_FRAME ->
  Site.call resv (fun _ g=>gz_mode g=GZ_READ /\ GzipGetcInvokeA.conditions g).
Proof.
  intros public fits F FB R d0 s m0 m c0 sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
    ctx inv0 room gzip cap bits state kept found kit old_locale frm src width cursor [mode [eof fresh]].
  set (d:=Model.rd39_d4 d0) in *. set (c:=Model.rd39_c3 c0 (to_bytes (d_prog d0))) in *.
  set (len:=Z.of_N (Model.rd39_b d0)) in *.
  destruct (prepare D F FB R d0 s m c0 sv idx e g p fc ctx inv0 room gzip cap state kit frm src cursor fits)
    as (la & lib & prefix & inv & opened & hand & bounded & dpre & entered & scbuf).
  pose proof (Site.handles d0) as hs. fold d in prefix,inv,opened,hand,dpre,entered,hs. fold c in opened.
  pose proof ctx as (ok & stack & block & length_sv & reserved). destruct state as (fp & mem & frame & fake).
  pose proof (proj1 src) as pv.
  eapply (GzipReadReturnA.join F FB R d m g p len s6 s10 s11 resv d0 s m0 c sv idx e D la lib);
    try solve [eassumption].
  apply GzipReadReturnA.reader_lift.
  assert (buf:GzReadSA.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA p g io len m (LibBlkMapA.bmapA (d_blocks d) lib) tp).
  { destruct (Z.eq_dec len 0) as [->|positive].
    - split;[|split;[lia|intros x within;unfold GzReadP.in_buf in within;lia]].
      exists []. split;[split;[cbn;tauto|apply bytes_at_nil;lia]|]. unfold wr_at;split;[lia|]. split;[cbn;lia|intros j inside;cbn in inside;lia].
    - destruct (GzipReadStaticA.arguments resv D ticks F (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) ret (wz (ac_s1 F)) tp fc
        (ac_lo F) (ac_ab F) p g (Z.to_nat len) entered fp scbuf hand ltac:(rewrite Z2Nat.id;lia)) as [buffer _].
      cbv zeta in buffer. now rewrite Z2Nat.id in buffer by lia. }
  assert (owned:GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (d_blocks d) lib) g ((ac_lb F++la)++lib)).
  { destruct (proj2 hand) as (distinct & listed & ids). split;[exact distinct|]. split;[|exact ids].
    intros b inside. destruct (listed b inside) as (k & mapped & existing). exists k;split;[exact mapped|apply in_or_app;now right]. }
  pose proof (proj1 (proj2 (proj1 hand)) mode) as (rhinv & wq & ui & wb & copy).
  assert (length_word:bv_unsigned (wz len) mod 4294967296=len) by (rewrite wa_unsigned by lia;apply Z.mod_small;lia).
  pose proof (public p g (wz io) (wz len) io len eq_refl length_word (S_A39_proof.sx32_small39 len ltac:(lia)) width fuel (GzRdSFuel.GZ_RD_SFUEL g)
    (Nat.le_refl _) (Nat.le_refl _) (ac_L F) R d s (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) m
    ret (wz (ac_s1 F)) (wz (ac_gp F)) tp t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) (wz p) (wz io) (wz len) a3 a4 a5 a6 a7
    (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) s6 (wz p) (wz len) (wz (FB+272)) s10 s11 t3 t4 t5 t6 fr fc (ac_lo F) (ac_ab F)) as native.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  - apply native.
    + split;[apply wa_unsigned;lia|auto].
    + exact entered.
    + exact (proj1 (proj1 hand)).
    + exact owned.
    + repeat first [exact rhinv|exact wq|exact ui|exact wb|exact copy|exact (GzipGetcInvokeA.msgok m d lib p g hand)|exact bounded|exact eof|exact fresh|split].
    + exact dpre.
    + split;[exact buf|].
      assert (tls:io+32768<=bv_unsigned tp-48) by (apply Z.leb_le;reflexivity).
      assert (locale:io+32768<=loc+40 \/ loc+48<=io) by (first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]).
      split;[intros;lia|]. split;[apply Z.ltb_lt;reflexivity|]. split.
      * unfold GzReadP.in_buf,GzCallA.gz_locale_fpA;intros;lia.
      * exact (proj1 (proj2 (proj1 kit))).
    + pose proof ok as (_ & floor & deep & limit & ceiling & _). pose proof (@ATOP_lo rc) as atop.
      assert (bottom:io+32768<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
      assert (sp:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply wa_unsigned;clear -floor deep limit ceiling stack atop;unfold ARM_STACK_A,SA_DS_FRAME,ATOP_MIN in *;lia).
      rewrite sp. unfold GzReadP.in_buf. intros a within. clear -width within bottom floor deep limit stack atop fits.
      unfold ARM_STACK_A,SA_DS_FRAME in *. split;[left|];lia.
    + intros a within. right;left. rewrite AInstanceFSA.AI_SA_aci.
      apply (AciRowsSA.covb_in_ranges _ a io (io+32769));[unfold GzReadP.in_buf in within;lia|vm_compute;reflexivity].
  - intros [[[val bytes] g'] dx] sx Rx ms after. exact after.
Qed.
Theorem at_model D : specification D -> 0<D<=ARM_STACK_A-SA_DS_FRAME ->
  Site.call resv (fun _ g=>gz_mode g=GZ_READ /\ reachable g).
Proof.
  intros native fits F FB R d s m0 m c sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
    ctx inv room gzroom cap bits state saved found kit pin frm src width cursor [mode [hs [slot [valid selected]]]].
  eapply (call D native fits);try eassumption. split;[exact mode|exact (Reg.read_of_model hs slot g valid selected mode)].
Qed.
Theorem on_model D : specification D -> 0<D<=ARM_STACK_A-SA_DS_FRAME ->
  forall d, Reg.model_table (d_h d) -> GzipReadOperationA.on_input resv d.
Proof.
  intros native fits d table.
  apply (Site.operation_on resv (fun _ g => gz_mode g=GZ_READ -> reachable g)).
  - intros F FB R dx s m0 m c sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
      ctx inv room gzroom cap bits state saved found kit pin frm src width cursor registered.
    destruct (Z.eq_dec (gz_mode g) GZ_READ) as [mode|mode].
    + eapply (at_model D native fits);eassumption || exact (conj mode (registered mode)).
    + eapply GzipReadWrongModeA.call;eassumption.
  - unfold Site.accesses,GzRdArmsS.gz_of. destruct (Model.rd39_w d) as [[slot e]|] eqn:selected;[|exact I].
    destruct (DslState.h_p e) as [o|] eqn:payload;[|exact I]. destruct o;try exact I.
    intros _. exists (d_h d),slot. split;[exact table|]. rewrite <- (Site.selected_handle d slot e selected);exact payload.
Qed.

Theorem dispatch D : specification D -> 0<D<=ARM_STACK_A-SA_DS_FRAME ->
  DispatchSA.dsl_step_call_stmtSA_for resv (ZArmsModelSA.ZSTEPSA resv io) (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS
    ZSerS.ser_gzS ZSerS.ser_fdS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA AI DriverRuntimeKitA.kit
    (fun _ _ _ d => SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) /\ Reg.model_table (d_h d)) 39%N.
Proof.
  intros native fits. apply GzipReadOperationA.dispatch_on. exact (on_model D native fits).
Qed.

Theorem operation D : specification D -> 0<D<=ARM_STACK_A-SA_DS_FRAME ->
  Site.call resv (fun _ g=>gz_mode g=GZ_READ /\ ~GzipGetcInvokeA.conditions g) ->
  DriverOperationsA.operation resv 39%N.
Proof.
  intros native fits outside. apply Site.operation.
  intros F FB R d s m0 m c sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
    ctx inv room gzroom cap bits state saved found kit pin frm src width cursor _.
  destruct (Z.eq_dec (gz_mode g) GZ_READ) as [mode|mode].
  - destruct (Reg.conditions_cases g) as [allowed|other].
    + eapply (call D native fits);eassumption || exact (conj mode allowed).
    + eapply outside;eassumption || exact (conj mode other).
  - eapply GzipReadWrongModeA.call;eassumption.
Qed.
End Invoke.
