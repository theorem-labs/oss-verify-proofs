(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAfterErrorBudgetA.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzBoundS GzipReadSmallCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require AfterErrorReadSmallCopyStepA AfterErrorReadFileLoopRunA GzipReadFileHandleA
  GzipFetchFileCallerA GzipFetchFileHandleA GzipReadFileFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module Step := AfterErrorReadSmallCopyStepA.
Module Run := AfterErrorReadFileLoopRunA.
Module Small := GzipReadSmallCopyModel.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.

Lemma fetched_fields g bo oo r bytes : gz_out g=Some (bo,oo) ->
  let h:=Small.fetched g bo oo r bytes in
  gz_self h=gz_self g /\ gz_blks h=gz_blks g /\
  GzBoundS.gz_sum h=gz_pos g+gz_skip g+count bytes.
Proof.
  intros allocated h. unfold h,Small.fetched. destruct (r<?0),(r=?0).
  all: split;[reflexivity|];split;[unfold gz_blks;rewrite allocated;reflexivity|reflexivity].
Qed.

Theorem from_allowed {rc:runConstT} resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  4624<=D -> n<=32768 ->
  Step.copied resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  Step.ordinary_for resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Step.eligible.
Proof.
  intros depth width copied m d g prior ms bo oo r bytes next err len ready allocated trace ordinary.
  destruct ready as (small & status & margin & head).
  destruct head as (offset & mode & how & empty & eof & skip & _ & suffix & j0 & j8 & j56 & v2 & v4 & v9 & link &
    t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & -> & pre & pin & hand & frame & prefix & tail).
  fold len in small,margin,tail |- *. set (cap:=2*gz_size g) in *.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _ & _ & _ & no_input).
  pose proof (proj2 (GzReadM.gz_rhinv_want g rh)) as bound.
  assert (allowed:gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0)
    by exact (Step.fetch_status g status).
  eapply evtF_cut;[exact (GzipFetchFileCallerA.run resv D GzipReadAfterErrorBudgetA.remaining L R m st d lb lib fk lo B p g n len
    (wz (io+count prior)) (wz (count prior)) ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j56
    v2 v4 v9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes next err
    depth ltac:(unfold len;lia) width (proj2 small) mode how empty eof allowed ordinary trace pre pin hand frame)|].
  intros cut (bi & oi & obj & mf & i0 & i1 & i2 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & original &
    -> & found & mapped & capacity & caller & nextpre & nextpin & first & c0 & c8 & c76 & c88 & filled &
    suffix_cell & shadow & used & full & changes & wm & old & keep).
  rewrite allocated in found;inversion found;subst bi oi.
  set (h:=Small.fetched g bo oo r bytes).
  set (dx:=GzipReadFileFrameA.state d next err).
  pose proof (GzipFetchFileHandleA.from_return resv D GzipReadAfterErrorBudgetA.remaining L R st d lb lib fk m mf p g bo oo obj bytes r next err
    (skipn (length bytes) original) ra sp tp fc lo B len depth small mode empty eof margin trace pre hand allocated mapped
    (proj1 caller) used c0 c8 c76 c88 filled suffix_cell shadow changes wm) as represented. fold h dx in represented.
  cut (Run.frame resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mf dx h prior
     (Run.F.grd_ms2A (AddrAS.f_gz_read+848) p (wz len) (wz (io+count prior)) (wz len) (wz len) (wz (count prior))
       (wz 0) (wz (AddrAS.f_gz_read+1176)) gp tp i0 i1 i2 (wz 0) (wz (-1)) y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc mf (bv_unsigned sp))).
  - intros next_frame. destruct (fetched_fields g bo oo r bytes allocated) as (self & blocks & sum). fold h in self,blocks,sum.
    assert (space:GzipReadFileHandleA.room h len).
    { unfold GzipReadFileHandleA.room in *;rewrite sum. unfold GzBoundS.gz_sum in margin. unfold cap in used. lia. }
    eapply evtF_mono;[eapply (copied mf dx g prior _ bo oo r bytes err);first [eassumption|exact (no_input how)|rewrite capacity;assumption|intros pos;rewrite capacity;apply full;exact pos|lia]|].
    intros result last. eapply Step.prefix with (di:=dx)(gi:=h)(mid:=mf)(fc:=fc);
      [reflexivity|exact blocks|exact self|exact first|exact last].
  - exists suffix,j0,j8,j56,(wz len),(wz len),(wz 0),(wz (AddrAS.f_gz_read+1176)),i0,i1,i2,(wz 0),(wz (-1)),y2,y3,y4,y5,y6,y7,
      i3,i4,i5,i6,fr,fc. split;[reflexivity|]. split;[exact nextpre|]. split;[exact nextpin|]. split;[exact represented|].
    split;[exact caller|]. split.
    + unfold GzReadSA.buf_bytesA in prefix |- *. apply keep;[lia|cbn [cells_size csize];rewrite Nat.add_0_r;lia|exact prefix].
    + apply keep;[lia|cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;lia|exact tail].
Qed.

Theorem from_fetch {rc:runConstT} resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  4624<=D -> n<=32768 ->
  Step.copied resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  Step.ordinary resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Proof.
  intros depth width copied m d g prior ms bo oo r bytes next err len (small & normal & room & header).
  eapply (from_allowed resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 depth width copied
    m d g prior ms bo oo r bytes next err).
  split;[exact small|]. split;[unfold Step.eligible;now rewrite normal|exact (conj room header)].
Qed.
