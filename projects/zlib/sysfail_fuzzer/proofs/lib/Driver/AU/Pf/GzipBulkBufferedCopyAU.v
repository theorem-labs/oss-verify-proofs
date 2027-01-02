(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Cells Walk Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead GzipBulkBufferedModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzReadSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadSourceAU GzipReadFrameAU GzipReadBufferedTurnAU GzipReadBufferedInputsAU
  GzipReadHaveStartAU GzipReadLoopExitAU GzipBulkReadStackAU GzipReadBufferedTransferAU GzipBulkReadFrameAU GzipReadBufferLoopFrameAU
  GzipBulkReadDestinationAU GzipBulkBufferedNativeAU GzipReadBufferLoopEndAU.
Import ListNotations. Local Open Scope Z_scope.
Module Out:=GzipBulkBufferedNativeAU. Module Dst:=GzipBulkReadDestinationAU. Module M:=GzipBulkBufferedModel. Module Buf:=GzipBufferedRead.
Module Start:=GzipReadHaveStartAU. Module Move:=GzipReadBufferedTurnAU. Module W:=GzipReadBufferedTransferAU.
Module Fr:=GzipReadBufferLoopFrameAU. Module F:=GzipReadFrameAU. Module Reg:=GzipBulkReadFrameAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Theorem run {rc:runConstT} resv : Out.transfer resv.
Proof.
  intros D T L R m st d lb lib fk ra sp gp tp fc lo B p g base n got k junk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms
    left dst depth width size amount occupied mode skip lower upper placed parent pinned held tail head.
  set (top:=bv_unsigned sp). set (q:=top-240). set (regs:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
  pose proof (M.select left g ltac:(unfold left;lia) occupied) as take. rewrite <-amount in take.
  destruct (Dst.geometry resv D T L R m st d lb lib fk ra sp tp fc lo B p g base n placed ltac:(lia) depth parent held)
    as (basepos & distinct & floor & _). fold top in floor.
  destruct (Fr.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth parent held) as (above & upper_p & allocator_top & space & _).
  assert (p0:0<p) by (assert (0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity);lia).
  destruct (GzipReadSourceAU.output L R _ lb lib fk m d p g k (proj1 (proj1 parent)) held mode (proj1 take)) as (hv32 & _ & block & hv & _).
  eapply evtF_cut.
  - exact (Start.select R m lo p dst got left (gz_have g) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms
       ltac:(unfold left;lia) ltac:(lia) hv head).
  - intros mid (pad & link & t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & temp & t3 & t4 & t5 & t6 & fr & m1 & -> &
      (slots & stack1 & valid1 & geo & cover) & changed1 & mono1 & below).
    fold top q regs in slots,stack1,geo,cover,changed1 |- *. change (rw_cells img m1 q (Start.saved p pad (wz (M.count left g)) regs)) in slots. rewrite <-amount in slots.
    pose proof geo as (room & _). fold top in space.
    assert (spilled:munch [(lo,top)] m m1).
    { eapply munch_weaken;[|exact changed1]. intros x out;cbn [outside fst snd] in *;unfold q in *;intuition lia. }
    destruct (GzipBulkReadStackAU.run resv D T L R m m1 st d lb lib fk ra sp tp fc lo B p g depth parent pinned held spilled mono1 valid1)
      as (stack_post & pre1 & pin1 & held1).
    pose proof (Dst.transport resv D T L R R m m1 st st d d lb lib lib fk ra sp tp fc fc lo B p g base n placed ltac:(lia) parent held (stack_post _)) as place1.
    assert (tail1:rw_cells img m1 dst [CB (Z.to_nat left) junk]).
    { eapply rw_cells_transport;[exact tail|exact changed1|exact mono1|]. cbn [disjoint_from cells_size csize fst snd];rewrite Nat.add_0_r,Z2Nat.id by (unfold left;lia).
      unfold dst,left,q in *;intuition lia. }
    destruct (Dst.arguments resv D T L R m1 st d lb lib fk ra sp tp fc lo B p g base n got k junk place1 ltac:(lia)
      ltac:(unfold left in *;lia) size depth pre1 held1 tail1) as (buffer & apart & range & win & shadow).
    pose proof (Move.run resv D T L R m1 st d lb lib fk ra sp gp tp fc lo B p g dst got left (Z.to_nat k)
       link t0 t1 t2 (wz left) (wz (gz_have g)) a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr) as native.
    cbv zeta in native;rewrite Z2Nat.id in native by lia.
    specialize (native ltac:(lia) pre1 p0 held1 mode (proj1 take) ltac:(unfold left in *;lia) lower upper ltac:(unfold dst;lia)
      buffer apart range win shadow (Start.amount _ _ _ _ _ _ slots) stack1).
    eapply evtF_cut;[exact native|].
    intros last (i0 & i1 & i2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & mf & -> & moved & data & writes & mono & valid & free).
    fold top q in free,writes |- *. set (h:=Buf.consumed g k) in *.
    assert (frame1:rw_cells img mf q (Start.saved p pad (wz k) regs)).
    { exact (Move.saved p top dst k m1 mf q (Start.saved p pad (wz k) regs) writes mono ltac:(unfold q in *;lia) ltac:(left;unfold dst,left in *;lia)
           ltac:(unfold q;lia) ltac:(change (q+240<=top);unfold q;lia) slots). }
    assert (saved:rw_cells img mf (q+136) regs) by (exact (GzqRepCellsP.rw_cells_slice img mf q _ 18 13 frame1)).
    assert (whole:stk img mf lo top).
    { pose proof (stk_release img mf lo q _ free frame1 ltac:(unfold q;lia)) as stack.
      change (stk img mf lo (q+240)) in stack. replace (q+240) with top in stack by (unfold q;ring). exact stack. }
    assert (changed:munch [(dst,dst+k);(top-4368,top);(p,p+248)] m mf).
    { eapply munch_trans;eapply munch_weaken;[|exact changed1| |exact writes];intros x out;unfold Move.writes in *;
        cbn [outside fst snd] in *;unfold q in *;intuition lia. }
    pose proof (wmono_trans _ _ _ _ mono1 mono) as wm.
    unfold Out.outcome. rewrite <-amount. fold h top.
    destruct (Z.eqb_spec left k) as [complete|partial].
    + assert (zero:(left-k=?0)=true) by (apply Z.eqb_eq;lia).
      unfold W.next,W.destination;rewrite (proj2 (Z.eqb_eq _ _) complete).
      eapply evtF_mono.
      * exact (W.restore p (got+k) (left-k) (wz (shadow_of (p+8))) (wz dst) top lo R mf W.link ra gp tp i0 i1 i2
          (wz (W.status (gz_err g))) (wz (dst+k)) (wz k) b3 b4 b5 b6 b7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6 fr fc geo cover saved).
      * intros ret ->. exists mf;split;[exact data|]. split;[exact changed|]. split;[exact wm|]. split;[exact valid|]. split;[exact whole|].
        unfold M.done,Out.result;rewrite zero. split;[exact moved|].
        exists i0,i1,i2,(wz (dst+k)),(wz k),b3,b4,b5,b6,b7,i3,i4,i5,i6,fr;unfold top;now rewrite Z_to_bv_bv_unsigned.
    + assert (short:k<left) by lia. assert (leftover:(left-k=?0)=false) by (apply Z.eqb_neq;lia).
      assert (static:base=AddrAUS.d_sc_io).
      { destruct placed as [same|(fb & rest & addr & single & _)];[exact same|]. unfold left in *;lia. }
      subst base.
      assert (bounds:munch [(AddrAUS.d_sc_io,AddrAUS.d_sc_io+n);(top-4368,top);(p,p+248)] m mf).
      { eapply munch_weaken;[|exact changed]. intros x out;cbn [outside fst snd] in *;unfold dst,left in *;intuition lia. }
      pose proof (Fr.caller resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g n depth ltac:(lia) parent held bounds wm valid whole) as effect.
      destruct (Fr.reenter resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g n ltac:(lia) ltac:(lia) parent pinned held effect) as (pre2 & _).
      assert (app:amem_rng dst k) by (destruct buffer as [_ [buf _]];exact (proj2 (buf ltac:(lia)))).
      assert (bloc:gz_blkA mf p).
      { eapply (gz_blkA_munch _ m mf p);[lia| |exact block|exact changed]. intros x band.
        pose proof block as (_ & _ & live). pose proof (@ATOP_lo rc) as band_high.
        unfold amem_rng,HIGHMEM_LO in *;cbn [outside fst snd];unfold q in *;intuition lia. }
      assert (p_fp:gz_fpA R p) by (destruct head as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & captured & _);exact captured).
      unfold W.next,W.destination,M.done;rewrite (proj2 (Z.eqb_neq _ _) partial),leftover.
      destruct (Z.eqb_spec (gz_err g) 0) as [good|bad].
      * apply evtF_done. exists mf;split;[exact data|]. split;[exact changed|]. split;[exact wm|]. split;[exact valid|]. split;[exact whole|].
        split;[exact moved|].
        exists pad,(wz k),W.link,i0,i1,i2,(wz (W.status (gz_err g))),(wz (dst+k)),(wz k),b3,b4,b5,b6,b7,(wz (shadow_of (p+8))),i3,i4,i5,i6,fr.
        split;[reflexivity|]. split;[exact (conj frame1 (conj free (conj valid (conj geo cover))))|exact (conj bloc (conj p_fp below))].
      * assert (local:Reg.locals q p mf) by (unfold Reg.locals;replace q with (q+0) at 1 by lia;exact (GzqRepCellsP.rw_cells_slice img mf q _ 0 16 frame1)).
        eapply evtF_mono.
        -- exact (GzipReadLoopExitAU.return_from resv D T L R mf st d lb lib fk ra sp gp tp fc lo B p h (got+k) (left-k) (wz (shadow_of (p+8))) (wz (dst+k)) W.link
           i0 i1 i2 (wz (W.status (gz_err g))) (wz (dst+k)) (wz k) b3 b4 b5 b6 b7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           i3 i4 i5 i6 fr depth pre2 moved mode bloc p_fp geo cover local saved valid free).
        -- intros ret (b1 & final & -> & last_hand & updated & mono2 & inv & back).
           exists final;split.
           ++ unfold GzReadSAU.buf_bytesA in *. eapply rw_cells_transport;[exact data|exact updated|exact mono2|].
              pose proof (Buf.bytes_length g k (proj1 ((proj1 (proj2 (proj1 held))) mode)) (proj1 take)) as length_ok.
              cbn [disjoint_from cells_size csize fst snd];rewrite Nat.add_0_r;unfold dst,left in *;intuition lia.
           ++ split.
              ** eapply munch_trans;[exact changed|]. eapply munch_weaken;[|exact updated]. intros x out;cbn [outside fst snd] in *;intuition lia.
              ** split;[exact (wmono_trans _ _ _ _ wm mono2)|]. split;[exact inv|]. split;[exact back|]. split.
                 --- unfold Out.result;rewrite leftover. unfold GzipReadLoopExitAU.result in last_hand. destruct (gz_eof h=?0);exact last_hand.
                 --- exists i0,i1,i2,b1,(wz k),b3,b4,b5,b6,b7,i3,i4,i5,i6,fr;reflexivity.
Qed.
