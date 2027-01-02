(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac MState Walk FP Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel GzReadFuelSPf GzipBufferedRead LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ASpPresSA DriverOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadWrongModeA GzipReadSiteA GzipReadReturnA GzipReadPublicA
  GzipReadBufferPostA GzipGetcCallerA SA_A39_model SA_A39_steps SA_A39_walk.
Import ListNotations.
Local Open Scope Z_scope.
Module Site := GzipReadSiteA.
Module Model := SA_A39_model.
Module After := GzipReadReturnA.
Module Machine := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz SA_A39_walk.SA39_RET_READ).
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Lemma fuel_step : S (Nat.pred fuel)=fuel.
Proof.
  assert (pos:0<Z.of_nat fuel) by (rewrite GzReadFuelSPf.GZ_RD_FUEL_Z;lia).
  generalize dependent fuel;intros [|k] H;[cbn in H;lia|reflexivity].
Qed.
Definition available n g := gz_mode g=GZ_READ /\ gz_again g=0 /\ gz_skip g=0 /\ 0<n<=gz_have g.
Section Read.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem call : Site.call resv available.
Proof.
  intros F FB R d0 s m0 m c0 sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
    ctx inv0 room gzip file bits (fp & mem & frame & fake) kept found kit pin frm src width cursor
    (mode & again & skip & take).
  set (d:=Model.rd39_d4 d0) in *. set (c:=Model.rd39_c3 c0 (to_bytes (d_prog d0))) in *.
  set (n:=Z.of_N (Model.rd39_b d0)) in *. set (depth:=4448).
  pose proof ctx as (ok & sp & block & ln & reserved).
  pose proof (Model.rd39_dinv d0 inv0 cursor) as inv. fold d in inv.
  pose proof (Model.rd39_mf d0 cursor) as effect. fold d in effect.
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
  pose proof room as ((_ & alloc & _) & _).
  assert (ticks:d_alloc_n d + 0 < 2^31) by (pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect);unfold ARM_TICKS_MAX in alloc;lia).
  assert (fit:0<depth<=ARM_STACK_A-SA_DS_FRAME) by (unfold depth,ARM_STACK_A,SA_DS_FRAME;lia).
  destruct (GzipGetcCallerA.ready resv F FB R d s m c la lib ret fc depth 0 ok sp fp opened inv fit ticks frm eq_refl reserved
    ltac:(exists m;split;[exact kit|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_refl])) as [pre _].
  assert (buf:sbufs_cellsA m) by (unfold O.MemInvAo in opened;tauto).
  assert (len:Z.of_nat (Z.to_nat n)=n) by (apply Z2Nat.id;lia).
  eapply (After.join F FB R d m g p n s6 s10 s11 resv d0 s m0 c sv idx e depth la lib);
    try solve [eassumption|apply Site.handles].
  apply After.reader_lift.
  pose proof (GzipReadPublicA.buffered resv depth 0 F (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) (ac_lo F) (ac_ab F) p g
      (Z.to_nat n) (Nat.pred fuel) (GzRdSFuel.GZ_RD_SFUEL g) fuel fuel ret (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A)
      t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) (wz p) a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2)
      s6 (wz p) (wz n) (wz (FB+272)) s10 s11 t3 t4 t5 t6 fr fc) as native.
  cbv zeta in native. rewrite len,fuel_step in native.
  specialize (native (Z.le_refl _) pre fp buf ltac:(apply wa_unsigned;exact (conj (Z.lt_le_incl _ _ (proj1 (proj1 src))) (proj2 (proj1 src))))
    hand mode again skip take ltac:(lia)).
  unfold arm_regsSA. eapply Machine.implMDA_mono;[exact native|].
  intros [[[val bytes] g'] dx] sx Rx ms (ident & -> & -> & -> & i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6
    & final & -> & updated & data & writes & wm & valid & stack).
  injection ident as -> -> ->.
  pose proof (proj1 ((proj1 (proj2 (proj1 hand))) mode)) as orig.
  pose proof (GzipBufferedRead.bytes_length g n orig take) as count.
  assert (amount:length (GzipBufferedRead.bytes g n)=Z.to_nat n) by lia.
  assert (lit:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by
    (apply wa_unsigned;pose proof ok as (_ & low & deep & high & ceil & _);pose proof (@ATOP_lo rc);
     unfold ARM_STACK_A,SA_DS_FRAME,ATOP_MIN in *;lia).
  rewrite lit in stack,writes.
  assert (prefix:rw_cells _ final AddrAS.d_sc_io [CB (Z.to_nat n) (map (Z_to_bv 8) (GzipBufferedRead.bytes g n))])
    by (rewrite <-amount;exact data).
  assert (after_mode:gz_mode (GzipBufferedRead.consumed g n)=GZ_READ) by exact mode.
  destruct ((proj1 (proj2 (proj1 updated))) after_mode) as (rh & wq & ui & wb & copy).
  exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fr,fc,final,lib.
  split;[reflexivity|]. split.
  - pose proof (GzipReadBufferPostA.buffered F FB R d s m final c la lib fc p g (Z.to_nat n)
      (map (Z_to_bv 8) (GzipBufferedRead.bytes g n)) depth) as out.
    cbv zeta in out;rewrite len in out;apply out;try assumption;unfold depth in *;lia.
  - split;[intros id ent k _ _ mapped;eapply LibBlkMapA.bmapA_In;exact mapped|].
    split;[exact (proj2 updated)|]. split;[intros id ent at_id;left;exact at_id|].
    split;[exact (conj (conj (proj1 (proj1 updated)) rh) (conj wq (conj ui copy)))|].
    split;[exact data|]. split;[intros id _ _;reflexivity|eauto].
Qed.
Theorem remaining : Site.call resv (fun n g=>gz_mode g=GZ_READ /\ ~available n g) ->
    DriverOperationsA.operation resv 39%N.
Proof.
  intros other. apply Site.operation.
  intros F FB R d s m0 m c sv idx e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
    ctx inv room gzroom file bits state kept lookup kit pin frm src width cursor _.
  destruct (Z.eq_dec (gz_mode g) GZ_READ) as [read|wrong].
  2:{ eapply GzipReadWrongModeA.call;eassumption. }
  set (count:=Z.of_N (Model.rd39_b d)).
  assert (cases:available count g \/ ~available count g).
  { unfold available. destruct (Z.eq_dec (gz_again g) 0),(Z.eq_dec (gz_skip g) 0),
      (Z_lt_dec 0 count),(Z_le_dec count (gz_have g));intuition lia. }
  destruct cases as [ready|outside].
  - eapply call;eassumption.
  - eapply other;try eassumption. exact (conj read outside).
Qed.
End Read.
