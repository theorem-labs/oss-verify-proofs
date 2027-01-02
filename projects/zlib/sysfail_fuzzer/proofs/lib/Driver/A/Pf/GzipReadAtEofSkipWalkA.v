(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Walk Tac Mem FP Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadEntryA GzipReadEofA GzipReadBufferedA GzipReadAtEofWalkA GzipReadSkipA GzipReadSkipEofA GzipReadAtSkipBufferWalkA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
Module F := GzipReadFrameA.
Module E := GzipReadSkipEofA.

Local Ltac retain changed write original :=
  eapply rw_cells_transport;[exact original|exact changed|exact write|
    cbn [disjoint_from cells_size csize fst snd];intuition lia].

Lemma from_skip ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 dest a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 regs fc m p len rng lo hw ef pa er sk j link :
  0<=p -> F.grd_st_preA p m rng (bv_unsigned sp) lo (F.grd_spill1A j p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells psegsAS m (p+112) [C8 (wz sk)] -> 0<len<2^31 ->
  rw_cells psegsAS m p [C4 (wz 0)] -> rw_cells psegsAS m (p+88) [C4 (wz ef)] ->
  rw_cells psegsAS m (p+144) [C4 (wz 0)] -> rw_cells psegsAS m (p+92) [C4 (wz pa)] ->
  rw_cells psegsAS m (p+72) [C4 (wz hw)] -> rw_cells psegsAS m (p+120) [C4 (wz er)] ->
  -2^31<=hw<2^31 -> -2^31<=ef<2^31 -> -2^31<=er<2^31 ->
  ef<>0 -> (hw<>2 \/ er<>0) ->
  ExecF.evtF psegsAS rng
    (fun ms=>exists y2 y3 y4 y5 mf, ms=
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) (wz 1) y2 y3 y4 y5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6) regs (ret_pc ra) fc None mf (seg_rom psegsAS) /\
      rw_cells psegsAS mf (p+92) [C4 (wz 1)] /\ rw_cells psegsAS mf (p+112) [C8 (wz 0)] /\
      munch [(bv_unsigned sp-272,bv_unsigned sp);(p+92,p+96);(p+112,p+120)] m mf /\
      wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo (bv_unsigned sp))
    (F.grd_ms1A (AddrAS.f_gz_read+260) p dest (wz len) link gp tp t0 t1 t2
       a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 regs fc m (bv_unsigned sp)).
Proof.
  intros low ready1 skip size have eof avail past how error how32 eof32 err32 ended ordinary.
  set (SP:=bv_unsigned sp) in *.
  pose proof ready1 as (block1 & (_ & _ & _ & geo & fp) & apart & handle_fp).
  eapply ExecF.evtF_cut.
  + eapply GzipReadSkipA.gz_read_skip_end_walkA with (ef:=ef);
      first [exact ready1|exact eof32|exact ended|exact have|
             exact eof|exact avail].
  + intros ms ->. eapply ExecF.evtF_cut.
    * destruct (Z.eq_dec hw 2) as [->|other].
      -- eapply E.gz_read_skip_eof_plain_err_walkA;[exact ready1|exact how|
           exact error|exact err32|tauto].
      -- eapply E.gz_read_skip_eof_plain_how_walkA;[exact ready1|exact how|exact how32|exact other].
    * intros ms (c0 & c1 & c2 & ->). eapply ExecF.evtF_cut.
      -- eapply E.gz_read_skip_eof_end_walkA;[exact ready1|exact skip|exact past].
      -- intros ms (m2 & -> & zero2 & past2 & change2 & frame2 & inv2 & stack2 & write2).
         pose proof block1 as (_ & _ & region).
         assert (block2:gz_blkA m2 p).
         { eapply gz_blkA_munch;[exact low| |exact block1|exact change2].
           intros x band. cbn [outside fst snd]. unfold amem_rng in region. intuition lia. }
         assert (ready2:F.grd_st_preA p m2 rng SP lo (F.grd_spill1A j p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
           by exact (conj block2 (conj (conj frame2 (conj stack2 (conj inv2 (conj geo fp)))) (conj apart handle_fp))).
         eapply ExecF.evtF_cut;[eapply GzipReadAtSkipBufferWalkA.main;[exact low|exact ready2]|].
         intros ms (b0 & b1 & b2 & b3 & b4 & b5 & j0 & j8 & j56 & m3 & -> & change3 & ready3 & write3).
         set (W:=[(SP-272,SP);(p+92,p+96);(p+112,p+120)]).
         assert (changes:munch W m m3).
         { eapply munch_trans;[|eapply munch_weaken;[|exact change3]].
           2:{ unfold W;intros x away;cbn [outside] in *;tauto. }
           eapply munch_weaken;[|exact change2];
             unfold W;intros x away;cbn [outside] in *;tauto. }
         pose proof (wmono_trans _ _ _ _ write2 write3) as writable.
         eapply ExecF.evtF_mono.
         ** eapply GzipReadAtEofWalkA.finish with (hw:=hw)(ef:=ef)(er:=er)(pa:=1);
              first [eassumption|retain change3 write3 past2|
                 unfold W in changes;first [retain changes writable have|retain changes writable eof|
                   retain changes writable avail|retain changes writable how|retain changes writable error]].
         ** intros ms (y2 & y3 & y4 & y5 & mf & -> & pastf & change4 & write4 & invf & stackf).
            exists y2,y3,y4,y5,mf. split;[reflexivity|]. split;[exact pastf|]. split.
            --- assert (zero3:rw_cells psegsAS m3 (p+112) [C8 (wz 0)]) by (retain change3 write3 zero2).
                retain change4 write4 zero3.
            --- split;[eapply munch_trans;[exact changes|eapply munch_weaken;[|exact change4]]|
                  exact (conj (wmono_trans _ _ _ _ writable write4) (conj invf stackf))].
                unfold W;intros x away;cbn [outside] in *;tauto.
Qed.

Lemma read ra sp gp tp t0 t1 t2 s0 s1 a0 dest a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 regs fc m p len rng lo hw ef pa er sk :
  F.grd_entry_preA a0 sp p sk m rng lo -> 0<sk -> 0<len<2^31 ->
  rw_cells psegsAS m p [C4 (wz 0)] -> rw_cells psegsAS m (p+88) [C4 (wz ef)] ->
  rw_cells psegsAS m (p+144) [C4 (wz 0)] -> rw_cells psegsAS m (p+92) [C4 (wz pa)] ->
  rw_cells psegsAS m (p+72) [C4 (wz hw)] -> rw_cells psegsAS m (p+120) [C4 (wz er)] ->
  -2^31<=hw<2^31 -> -2^31<=ef<2^31 -> -2^31<=er<2^31 ->
  ef<>0 -> (hw<>2 \/ er<>0) ->
  ExecF.evtF psegsAS rng
    (fun ms=>exists y2 y3 y4 y5 mf, ms=
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) (wz 1) y2 y3 y4 y5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6) regs (ret_pc ra) fc None mf (seg_rom psegsAS) /\
      rw_cells psegsAS mf (p+92) [C4 (wz 1)] /\ rw_cells psegsAS mf (p+112) [C8 (wz 0)] /\
      munch [(bv_unsigned sp-272,bv_unsigned sp);(p+92,p+96);(p+112,p+120)] m mf /\
      wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 dest (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6) regs (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros entry pending size have eof avail past how error how32 eof32 err32 ended ordinary.
  pose proof entry as (address & _ & skip & block & _ & _ & geo & fp & apart & _ & handle_fp).
  pose proof (F.word_rangeL a0 p address) as low.
  set (SP:=bv_unsigned sp) in *.
  eapply ExecF.evtF_cut.
  - eapply GzipReadEntryA.gz_read_entry_skip_walkA;[exact entry|lia|exact pending].
  - intros ms (v0 & v1 & v2 & j & m1 & -> & change1 & frame1 & inv1 & stack1 & write1).
    pose proof (GzipReadBufferedA.stack_keeps_block p SP lo m m1 (proj1 low) geo block change1) as block1.
    assert (ready1:F.grd_st_preA p m1 rng SP lo
      (F.grd_spill1A j p ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      by exact (conj block1 (conj (conj frame1 (conj stack1 (conj inv1 (conj geo fp)))) (conj apart handle_fp))).
    eapply ExecF.evtF_mono.
    + eapply from_skip with (ef:=ef)(hw:=hw)(sk:=sk)(pa:=pa)(er:=er);first [exact ready1|eassumption|lia|
        retain change1 write1 have|retain change1 write1 eof|retain change1 write1 avail|retain change1 write1 past|
        retain change1 write1 skip|retain change1 write1 how|retain change1 write1 error].
    + intros ms (y2 & y3 & y4 & y5 & mf & -> & past' & skip' & change2 & write2 & invf & stackf).
      exists y2,y3,y4,y5,mf. split;[reflexivity|]. split;[exact past'|]. split;[exact skip'|]. split.
      * eapply munch_trans;[eapply munch_weaken;[|exact change1]|exact change2]. intros x away;cbn [outside] in *;tauto.
      * exact (conj (wmono_trans _ _ _ _ write1 write2) (conj invf stackf)).
Qed.

Lemma any_skip ra sp gp tp t0 t1 t2 s0 s1 a0 dest a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 regs fc m p len rng lo hw ef pa er sk :
  F.grd_entry_preA a0 sp p sk m rng lo -> 0<len<2^31 ->
  rw_cells psegsAS m p [C4 (wz 0)] -> rw_cells psegsAS m (p+88) [C4 (wz ef)] ->
  rw_cells psegsAS m (p+144) [C4 (wz 0)] -> rw_cells psegsAS m (p+92) [C4 (wz pa)] ->
  rw_cells psegsAS m (p+72) [C4 (wz hw)] -> rw_cells psegsAS m (p+120) [C4 (wz er)] ->
  -2^31<=hw<2^31 -> -2^31<=ef<2^31 -> -2^31<=er<2^31 ->
  ef<>0 -> (hw<>2 \/ er<>0) ->
  ExecF.evtF psegsAS rng
    (fun ms=>exists y2 y3 y4 y5 mf, ms=
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) (wz 1) y2 y3 y4 y5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6) regs (ret_pc ra) fc None mf (seg_rom psegsAS) /\
      rw_cells psegsAS mf (p+92) [C4 (wz 1)] /\ rw_cells psegsAS mf (p+112) [C8 (wz 0)] /\
      munch [(bv_unsigned sp-272,bv_unsigned sp);(p+92,p+96);(p+112,p+120)] m mf /\
      wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 dest (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6) regs (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros pre size have eof avail past how error how32 eof32 err32 ended ordinary.
  destruct (Z.eq_dec sk 0) as [->|pending].
  - pose proof pre as (_ & _ & skip & _ & _ & _ & _ & _ & apart & _).
    eapply ExecF.evtF_mono.
    + eapply GzipReadAtEofWalkA.read with (ef:=ef)(hw:=hw)(pa:=pa)(er:=er);eassumption.
    + intros ms (y2 & y3 & y4 & y5 & mf & -> & flag & changes & write & valid & released).
      exists y2,y3,y4,y5,mf. split;[reflexivity|]. split;[exact flag|]. split.
      * retain changes write skip.
      * split;[|exact (conj write (conj valid released))].
        eapply munch_weaken;[|exact changes]. intros x away;cbn [outside] in *;tauto.
  - eapply read with (sk:=sk)(ef:=ef)(hw:=hw)(pa:=pa)(er:=er);try eassumption.
    pose proof pre as (_ & bounds & _);lia.
Qed.
