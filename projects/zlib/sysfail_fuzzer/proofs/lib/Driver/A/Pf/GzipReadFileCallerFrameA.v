(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA TrampSysStmt2SA GzReadSA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFileTurnsA
  GzipReadFileEntryA GzipOpenSystemA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module C := GzCallInstSA.
Module P := TrampSysStmt.
Module Turns := GzipReadFileTurnsA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation tab := (P.PLAN_TAB AddrAS.d_fabsent).
Local Notation fin := (P.SYS_END AddrAS.d_fabsent).
Local Notation depth := TrampSysStmt2SA.READ_DEPTH_A.
Local Ltac number := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].

Lemma join_prefix sp tp len prior bytes before after :
  let offset:=Z.of_nat (length prior) in
  tp=wz C.gzc_RATPA -> io+32768<=bv_unsigned sp-depth -> 0<=len -> offset+len<=32768 ->
  munch (Turns.writes_at sp tp offset len) before after -> wmono psegsAS before after ->
  GzReadSA.buf_bytesA io prior before -> GzReadSA.buf_bytesA (io+offset) bytes after ->
  GzReadSA.buf_bytesA io (prior++bytes) after.
Proof.
  intros offset -> floor positive width changed wm prefix next.
  assert (sys:io+32768<=tab \/ fin<=io) by (first [left;number|right;number]).
  assert (errno:io+32768<=errno_addr (wz C.gzc_RATPA) \/ errno_addr (wz C.gzc_RATPA)+4<=io)
    by (first [left;number|right;number]).
  unfold GzReadSA.buf_bytesA. rewrite length_app,map_app.
  apply stage_siteSA_io_proof.rw_cells_CB_appA;[|exact next].
  eapply rw_cells_transport;[exact prefix|exact changed|exact wm|].
  unfold Turns.writes_at,P.errno_ivl. cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r;fold offset.
  clear -floor positive width sys errno;intuition lia.
Qed.

Theorem after_at {rc:runConstT} resv T L R st d lb lib fk lo B p fd offset n SP tp fc before bytes sy err m saved :
  let E:=C.gzc_errno_addrA tp in
  0<=offset -> 0<n /\ offset+n<=32768 -> AddrAS.img_hi<=p -> p+248<=ATOP -> cells_size saved=272%nat ->
  F.grd_st_preA p before R SP lo saved ->
  Turns.memory_at resv T L R st d lb lib fk lo B p fd offset n SP tp fc before bytes sy err m ->
  F.grd_st_preA p m R SP lo saved /\ GzipReadFileEntryA.grd_errnoA p E m R SP /\
  rw_cells psegsAS m E [C4 (wz err)] /\ 0<=err<2^31 /\ 0<=Z.of_nat (length bytes)<=n /\
  (forall a cs, p<=a -> a+Z.of_nat (cells_size cs)<=p+248 ->
       rw_cells psegsAS before a cs -> rw_cells psegsAS m a cs).
Proof.
  intros E start width lower upper size (_ & (frame & _ & _ & geo & footprint) & apart & hfp)
    (ready & pin & loop & err_range & prefix & suffix & changed & wm).
  pose proof loop as (nonneg & count & _ & _ & _ & block & _).
  pose proof geo as (room & alg & ceiling & high & image).
  assert (word:bv_unsigned (wz (SP-272))=SP-272) by (apply unsigned_lit;unfold HIGHMEM_LO in high;lia).
  pose proof ready as [(_ & _ & _ & _ & _ & syst & eno & _ & floor & valid & _ & glob & _ & _ & (_ & _ & _ & shade) & _)
                         (thread & _)].
  destruct syst as (sc & stack & stackroom & _). destruct eno as (errcell & _).
  change (rw_cells psegsAS m E [C4 (wz err)]) in errcell. rewrite word in stack,stackroom.
  change (ATOP+4096<=lo) in floor. unfold Turns.writes_at in changed;rewrite word in changed.
  change depth with 4144 in changed,stackroom.
  assert (fixed:fin<=AddrAS.img_hi /\ io+32768<=AddrAS.img_hi /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAS.img_hi)
    by (repeat split;number).
  assert (saved':rw_cells psegsAS m (SP+ -272) saved).
  { eapply rw_cells_transport;[exact frame|exact changed|exact wm|]. rewrite size.
    unfold P.errno_ivl;rewrite thread;clear -fixed image width room start;cbn [disjoint_from];intuition lia. }
  split;[exact (conj block (conj (conj saved' (conj stack (conj valid (conj geo footprint)))) (conj apart hfp)))|].
  split.
  - destruct (GzipOpenSystemA.interceptor resv depth T L R st _ lb lib fk lo B _ _ tp fc m
        ltac:(change (0<4144);lia) ready) as (_ & _ & _ & errfp & errmem).
    unfold E. rewrite thread in *. split;[exact (C.gzc_errno_shzA m glob)|]. split;[reflexivity|].
    split;[exact errmem|]. split;[left;change (errno_addr (wz C.gzc_RATPA)+4<=SP-272);lia|].
    split;[left;change (errno_addr (wz C.gzc_RATPA)+4<=p);lia|]. split;[exact errfp|].
    eapply rng_sub;[exact shade|number|number].
  - split;[exact errcell|]. split;[exact err_range|]. split;[lia|].
    intros a cs low bound original. eapply rw_cells_transport;[exact original|exact changed|exact wm|].
    unfold P.errno_ivl;rewrite thread;clear -low bound lower upper fixed width floor stackroom start.
    cbn [disjoint_from];intuition lia.
Qed.

Theorem after {rc:runConstT} resv T L R st d lb lib fk lo B p fd n SP tp fc before bytes sy err m saved :
  let E:=C.gzc_errno_addrA tp in
  0<n<=32768 -> AddrAS.img_hi<=p -> p+248<=ATOP -> cells_size saved=272%nat ->
  F.grd_st_preA p before R SP lo saved ->
  Turns.memory resv T L R st d lb lib fk lo B p fd n SP tp fc before bytes sy err m ->
  F.grd_st_preA p m R SP lo saved /\ GzipReadFileEntryA.grd_errnoA p E m R SP /\
  rw_cells psegsAS m E [C4 (wz err)] /\ 0<=err<2^31 /\ 0<=Z.of_nat (length bytes)<=n /\
  (forall a cs, p<=a -> a+Z.of_nat (cells_size cs)<=p+248 ->
       rw_cells psegsAS before a cs -> rw_cells psegsAS m a cs).
Proof.
  intros E width. exact (after_at resv T L R st d lb lib fk lo B p fd 0 n SP tp fc before bytes sy err m saved ltac:(lia) ltac:(lia)).
Qed.
