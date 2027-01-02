(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Walk Mem Cells Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadBufferedA GzipReadTransferA
  GzipReadPrefixUpdateA GzipReadPrefixFinishA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module T := GzipReadTransferA.
Local Notation wz := (Z_to_bv 64).

Theorem read {rc:runConstT} (R:footprint) p lo dest cursor pos err ef pa how avail n
    (count:nat) (bytes junk:list byte)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 regs fc m :
  let k:=Z.of_nat count in let top:=bv_unsigned sp in
  F.grd_entry_preA a0 sp p 0 m R lo -> T.copy_pre R top dest cursor count bytes junk m ->
  T.separation p top dest cursor count -> (cursor+k<=top-272 \/ top<=cursor) ->
  rw_cells psegsAS m p [C4 (wz k)] -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAS m (p+16) [C8 (wz pos)] -> rw_cells psegsAS m (p+120) [C4 (wz err)] ->
  rw_cells psegsAS m (p+88) [C4 (wz ef)] -> rw_cells psegsAS m (p+92) [C4 (wz pa)] ->
  rw_cells psegsAS m (p+72) [C4 (wz how)] -> rw_cells psegsAS m (p+144) [C4 (wz avail)] ->
  -2^31<=err<2^31 -> -2^31<=ef<2^31 -> -2^31<=how<2^31 -> 0<k<n -> n<2^31 ->
  (err<>0 \/ (ef<>0 /\ avail=0 /\ how<>2)) ->
  evtF psegsAS R (fun ms=>exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 mf,
    ms=MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz k) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) regs (ret_pc ra) fc None mf (seg_rom psegsAS) /\
    rw_cells psegsAS mf dest [CB count bytes] /\ rw_cells psegsAS mf p [C4 (wz 0)] /\
    rw_cells psegsAS mf (p+8) [C8 (wz (cursor+k))] /\ rw_cells psegsAS mf (p+16) [C8 (wz (pos+k))] /\
    rw_cells psegsAS mf (p+92) [C4 (wz (if ef=?0 then pa else 1))] /\
    munch [(dest,dest+k);(top-4368,top);(p,p+4);(p+8,p+24);(p+92,p+96)] m mf /\
    wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo top)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz dest) (wz n) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) regs (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros k top enter copy separate srcframe have pointer position error eof past mode available err32 ef32 how32 width nr stops.
  eapply GzipReadBufferedA.to_copy with (cursor:=cursor)(have:=k);[exact enter|lia|lia|exact have|exact pointer|].
  intros u3 u4 u5 j0 j8 j56 m1 writes1 wm1 ready1. cbv zeta. rewrite Z.min_l by lia.
  pose proof separate as (_ & _ & _ & _ & dest_handle & dest_frame & _ & _ & high).
  pose proof enter as (_ & _ & _ & _ & _ & _ & (_ & _ & cap & _) & _ & handle_frame & _).
  fold top in cap,handle_frame,writes1,ready1. fold k in dest_handle,dest_frame.
  assert (copy1:T.copy_pre R top dest cursor count bytes junk m1).
  { eapply T.prepare;[exact copy|lia|exact high|exact cap|lia|exact srcframe|exact writes1|exact wm1]. }
  eapply evtF_cut.
  - eapply T.copy_to_update with (bs:=bytes)(junk:=junk)(lo:=lo);first [eassumption|lia].
  - intros ms (i0 & i1 & i2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & i3 & i4 & i5 & i6 & m2 &
      -> & ready2 & copied & writes2 & wm2 & fields).
    assert (keep2:forall a cs,p<=a -> a+Z.of_nat (cells_size cs)<=p+248 ->
                         rw_cells psegsAS m a cs -> rw_cells psegsAS m2 a cs).
    { intros a cs low bound cells. apply fields;[exact low|exact bound|]. eapply rw_cells_transport;
      [exact cells|exact writes1|exact wm1|]. clear -low bound handle_frame. cbn [disjoint_from];intuition lia. }
    eapply evtF_cut.
    + eapply GzipReadPrefixUpdateA.run with (err:=err)(pos:=pos)(cursor:=cursor)(lo:=lo);
      first [eassumption|eapply keep2;[lia|cbn;lia|eassumption]].
    + intros ms (r9 & c1 & c2 & m3 & -> & ready3 & empty & advanced & position3 & writes3 & wm3).
      assert (keep3:forall a cs,p+24<=a -> a+Z.of_nat (cells_size cs)<=p+248 ->
                         rw_cells psegsAS m a cs -> rw_cells psegsAS m3 a cs).
      { intros a cs low limit cells. eapply rw_cells_transport;
        [apply keep2;[lia|exact limit|exact cells]|exact writes3|exact wm3|]. clear -low limit. cbn [disjoint_from];intuition lia. }
      eapply evtF_mono.
      * eapply GzipReadPrefixFinishA.stop with (sp:=sp)(ra:=ra)(how:=how)(ef:=ef)(pa:=pa)(avail:=avail)(err:=err)(lo:=lo);
        first [eassumption|lia|eapply keep3;[lia|cbn;lia|eassumption]].
      * intros ms (y1 & y2 & y3 & y4 & y5 & mf & -> & past' & writes4 & wm4 & inv & stack).
        exists i0,i1,i2,y1,y2,y3,y4,y5,x6,x7,i3,i4,i5,i6,mf. split;[reflexivity|].
        assert (last:munch [(p,p+4);(p+8,p+24);(p+92,p+96)] m2 mf).
        { eapply munch_trans;eapply munch_weaken;[|exact writes3| |exact writes4];intros x off;clear -off;cbn [outside] in *;tauto. }
        split.
        -- eapply rw_cells_transport;[exact copied|exact last|eapply wmono_trans;eassumption|].
           cbn [cells_size csize];rewrite Nat.add_0_r. clear -dest_handle. cbn [disjoint_from];intuition lia.
        -- split;[eapply rw_cells_transport;[exact empty|exact writes4|exact wm4|clear;cbn;intuition lia]|].
           split;[eapply rw_cells_transport;[exact advanced|exact writes4|exact wm4|clear;cbn;intuition lia]|].
           split;[eapply rw_cells_transport;[exact position3|exact writes4|exact wm4|clear;cbn;intuition lia]|].
           split;[exact past'|]. split.
           ++ eapply munch_trans;[eapply munch_weaken;[|exact writes1]|eapply munch_trans;eapply munch_weaken;[|exact writes2| |exact last]];
                intros x off;clear -off;cbn [outside] in *;intuition lia.
           ++ split;[exact (wmono_trans _ _ _ _ wm1 (wmono_trans _ _ _ _ wm2 (wmono_trans _ _ _ _ wm3 wm4)))|exact (conj inv stack)].
Qed.
