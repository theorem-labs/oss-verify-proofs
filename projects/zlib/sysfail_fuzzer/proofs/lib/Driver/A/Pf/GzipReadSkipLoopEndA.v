(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtEofModel GzipReadAtEofSkipWalkA GzipReadAtEofHandleA
  GzipReadBufferLoopFrameA GzipReadBufferLoopEndA GzipReadSkipLoopA GzipReadFileLoopRunA GzipUngetcCallA.
Import ListNotations. Local Open Scope Z_scope.
Module Eof := GzipReadAtEofModel.
Module Frame := GzipReadBufferLoopFrameA.
Module Run := GzipReadFileLoopRunA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.

Theorem at_end {rc:runConstT} resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m d g junk fc ms :
  4368<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> gz_avail_in g=0 -> (gz_how g<>GZIP \/ gz_err g<>0) -> 0<gz_skip g -> gz_have g=0 -> gz_eof g<>0 ->
  GzipReadSkipLoopA.frame resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms ->
  evtF psegsAS R (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (([],Eof.after_skip g),d) st R) ms.
Proof.
  intros depth width mode none ordinary _ empty ended (j & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    t3 & t4 & t5 & t6 & fr & -> & pre & pinned & hand & spill & dst).
  destruct (Frame.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth pre hand) as (above & upper & floor & space & owned).
  assert (image:0<=io /\ io+32768<=AddrAS.img_hi) by (split;apply Z.leb_le;reflexivity).
  pose proof (proj1 (proj1 hand)) as rep.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & copy).
  destruct (GzipReadBufferLoopEndA.fields m _ p g rep mode) as (have & eof & past & howcell & err & avail & eof32 & how32 & err32).
  rewrite empty in have. rewrite none in avail.
  pose proof rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & cells & _).
  pose proof (GzipUngetcCallA.field m p _ 112%nat _ cells eq_refl) as skip.
  change (rw_cells psegsAS m (p+112) [C8 (wz (gz_skip g))]) in skip.
  eapply evtF_mono.
  - eapply GzipReadAtEofSkipWalkA.from_skip with (hw:=gz_how g)(ef:=gz_eof g)(er:=gz_err g)(sk:=gz_skip g)(pa:=gz_past g);
      first [eassumption|lia].
  - intros final (y2 & y3 & y4 & y5 & mf & -> & past' & skip' & changes & wm & valid & stack).
    unfold Run.result;cbn [fst snd]. eapply Frame.pack.
    + eapply Frame.caller;first [exact pre|exact hand|eassumption|lia|idtac].
      eapply munch_weaken;[|exact changes]. intros a away;cbn [outside] in *;intuition lia.
    + split;[|exact (proj2 hand)]. split.
      * eapply GzipReadAtEofHandleA.represented_after_skip with (m:=m)(sp:=bv_unsigned sp)(lo:=lo);first [eassumption|lia].
      * split;[intros _;exact (conj (Eof.after_skip_rhinv g rh) (conj wq (conj ui (conj wb copy))))|].
        intros impossible. change (gz_mode g=GZ_WRITE) in impossible. rewrite mode in impossible;discriminate.
    + exact mode.
    + unfold GzReadSA.buf_bytesA. split;[split;[cbn;tauto|apply bytes_at_nil;split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]]|].
      unfold wr_at;split;[apply Z.leb_le;reflexivity|]. split;[cbn;apply Z.leb_le;reflexivity|intros off range;cbn in range;lia].
    + exists junk. eapply rw_cells_transport;[exact dst|exact changes|exact wm|].
      cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;intuition lia.
    + cbn;lia.
Qed.

Theorem eof {rc:runConstT} resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m d g junk fc ms :
  4368<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> gz_how g=COPY -> 0<gz_skip g -> gz_have g=0 -> gz_eof g<>0 ->
  GzipReadSkipLoopA.frame resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms ->
  evtF psegsAS R (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (([],Eof.after_skip g),d) st R) ms.
Proof.
  intros deep width mode how pending empty ended frame.
  pose proof frame as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & hand & _).
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (_ & _ & _ & _ & copy).
  eapply at_end;first [eassumption|exact (copy how)|left;rewrite how;discriminate].
Qed.
