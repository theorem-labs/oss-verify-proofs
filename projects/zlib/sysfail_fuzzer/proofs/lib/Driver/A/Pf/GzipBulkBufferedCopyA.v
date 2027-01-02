(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Mem Cells Tac Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead GzipBulkBufferedModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSA AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadBufferLoopEndA GzipReadBufferLoopCopyA GzipReadBufferLoopFrameA
  GzipBulkBufferedNativeA GzipBulkReadDestinationA GzipReadPrefixFinishA GzipReadFrameA GzipReadPrefixUpdateA.
Import ListNotations. Local Open Scope Z_scope.
Module Out:=GzipBulkBufferedNativeA. Module Dst:=GzipBulkReadDestinationA. Module M:=GzipBulkBufferedModel.
Module F:=GzipReadFrameA. Module End:=GzipReadBufferLoopEndA. Module Buf:=GzipBufferedRead. Module Fr:=GzipReadBufferLoopFrameA.
Local Notation img:=psegsAS. Local Notation wz:=(Z_to_bv 64).
Theorem run {rc:runConstT} resv : Out.transfer resv.
Proof.
  intros D T L R m st d lb lib fk ra sp gp tp fc lo B p g base n got k junk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms
    left dst depth width size amount occupied mode skip lower upper placed parent pinned held tail head.
  pose proof (M.select left g ltac:(unfold left;lia) occupied) as take. rewrite <-amount in take.
  pose proof (Dst.geometry resv D T L R m st d lb lib fk ra sp tp fc lo B p g base n placed ltac:(lia) depth parent held)
    as (_ & distinct & stack_floor & _).
  destruct (Dst.arguments resv D T L R m st d lb lib fk ra sp tp fc lo B p g base n got k junk placed ltac:(lia)
     ltac:(unfold left in *;lia) size depth parent held tail) as (buffer & apart & range & win & shadow).
  destruct head as (j0 & j8 & j56 & r2 & r4 & r9 & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & -> & spill).
  fold dst left in spill |- *.
  eapply evtF_cut.
  - exact (GzipReadBufferLoopCopyA.copy resv D T L R m st d lb lib fk lo B p g dst got left k ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      j0 j8 j56 r2 r4 r9 link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc depth ltac:(unfold left;lia)
      ltac:(rewrite amount;unfold M.count;apply Z.min_comm) occupied mode skip parent held spill buffer apart range win shadow).
  - intros last (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & mf & moved & data & writes & mono & next).
    unfold Out.outcome. rewrite <-amount. set (h:=Buf.consumed g k) in *. fold h.
    destruct (Z.leb_spec left (gz_have g)) as [full|partial].
    + assert (complete:k=left) by (rewrite amount;unfold M.count;lia). destruct next as [-> [valid stack]]. apply evtF_done.
      exists mf;split;[exact data|]. split;[exact writes|]. split;[exact mono|]. split;[exact valid|]. split;[exact stack|].
      unfold M.done,Out.result. rewrite complete,Z.sub_diag,Z.eqb_refl. split;[exact moved|].
      exists i0,i1,i2,b1,b2,b3,b4,b5,b6,b7,i3,i4,i5,i6,fr;now rewrite Z_to_bv_bv_unsigned.
    + assert (short:k<left) by (rewrite amount;unfold M.count;lia).
      assert (leftover:(left-k=?0)=false) by (apply Z.eqb_neq;lia).
      destruct next as (r9' & -> & frame).
      destruct (Fr.whole_stack p mf R (bv_unsigned sp) lo
         (F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) eq_refl frame) as (valid & stack).
      unfold M.done. rewrite leftover. destruct (Z.eqb_spec (gz_err g) 0) as [good|bad].
      * apply evtF_done. exists mf;split;[exact data|]. split;[exact writes|]. split;[exact mono|]. split;[exact valid|]. split;[exact stack|].
        split;[exact moved|]. exists j0,j8,j56,(wz left),(wz k),r9',(wz (AddrAS.f_gz_read+936)),i0,i1,i2,
          (wz (GzipReadPrefixUpdateA.status (gz_err g))),b1,b2,b3,b4,b5,b6,b7,i3,i4,i5,i6,fr.
        split;[unfold GzipReadPrefixUpdateA.target;now rewrite good,Z.eqb_refl|exact frame].
      * assert (static:base=AddrAS.d_sc_io).
        { destruct placed as [same|(fb & rest & addr & single & _)];[exact same|]. unfold left in *;lia. }
        subst base.
        assert (bounds:munch [(AddrAS.d_sc_io,AddrAS.d_sc_io+n);(bv_unsigned sp-4368,bv_unsigned sp);(p,p+248)] m mf).
        { eapply munch_weaken;[|exact writes]. intros x out;cbn [outside fst snd] in *;unfold dst,left in *;intuition lia. }
        pose proof (Fr.caller resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g n depth ltac:(lia) parent held bounds mono valid stack) as effect.
        destruct (Fr.reenter resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g n ltac:(lia) ltac:(lia) parent pinned held effect) as (parent1 & _).
        destruct (End.fields mf _ p h (proj1 (proj1 moved)) mode) as (_ & eof & past & _ & _ & _ & signed & _).
        unfold GzipReadPrefixUpdateA.target;rewrite (proj2 (Z.eqb_neq _ _) bad).
        eapply evtF_mono.
        -- exact (GzipReadPrefixFinishA.tail p lo (gz_eof h) (gz_past h) R j0 j8 j56 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             gp tp i0 i1 i2 b6 b7 i3 i4 i5 i6 fr fc mf (wz left) (wz (dst+k)) (wz k) (wz (left-k)) (wz (got+k)) r9' (wz (AddrAS.f_gz_read+936))
             (wz (GzipReadPrefixUpdateA.status (gz_err g))) b1 b2 b3 b4 b5 frame eof past signed).
        -- intros ret (c1 & c2 & c3 & c4 & c5 & final & -> & field & updated & wm & inv & free).
           exists final. split.
           ++ unfold GzReadSA.buf_bytesA in *. eapply rw_cells_transport;[exact data|exact updated|exact wm|].
              pose proof (Buf.bytes_length g k (proj1 ((proj1 (proj2 (proj1 held))) mode)) (proj1 take)) as length_ok.
              cbn [disjoint_from cells_size csize fst snd];rewrite Nat.add_0_r. unfold dst,left in *;intuition lia.
           ++ split.
              ** eapply munch_trans;[exact writes|]. eapply munch_weaken;[|exact updated]. intros x out;cbn [outside fst snd] in *;intuition lia.
              ** split;[exact (wmono_trans _ _ _ _ mono wm)|]. split;[exact inv|]. split;[exact free|].
                 split;[|exists i0,i1,i2,c1,c2,c3,c4,c5,b6,b7,i3,i4,i5,i6,fr;reflexivity].
                 pose proof (End.restored resv D T L R mf final st d lb lib fk ra sp tp fc lo B p h depth parent1 moved mode updated wm field) as final_hand.
                 unfold Out.result;rewrite leftover. destruct (gz_eof h=?0);exact final_hand.
Qed.
