(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Walk Tac Mem FP Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadEntryA GzipReadEofA GzipReadBufferedA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
Module F := GzipReadFrameA.
Module E := GzipReadEofA.

Lemma finish ra sp gp tp t0 t1 t2 s0 s1 dest a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 regs fc m p len rng lo hw ef pa er u2 u4 u9 b0 b1 b2 b3 b4 b5 j0 j8 j56 {got link:word} :
  F.grd_st_preA p m rng (bv_unsigned sp) lo
    (F.grd_spill2A j0 j8 j56 p ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  0<len<2^31 ->
  rw_cells psegsAS m p [C4 (wz 0)] -> rw_cells psegsAS m (p+88) [C4 (wz ef)] ->
  rw_cells psegsAS m (p+144) [C4 (wz 0)] -> rw_cells psegsAS m (p+92) [C4 (wz pa)] ->
  rw_cells psegsAS m (p+72) [C4 (wz hw)] -> rw_cells psegsAS m (p+120) [C4 (wz er)] ->
  -2^31<=hw<2^31 -> -2^31<=ef<2^31 -> -2^31<=er<2^31 ->
  ef<>0 -> (hw<>2 \/ er<>0) ->
  ExecF.evtF psegsAS rng
    (fun ms=>exists y2 y3 y4 y5 mf, ms=
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 got (wz 1) y2 y3 y4 y5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6) regs (ret_pc ra) fc None mf (seg_rom psegsAS) /\
      rw_cells psegsAS mf (p+92) [C4 (wz 1)] /\ munch [(p+92,p+96)] m mf /\
      wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo (bv_unsigned sp))
    (F.grd_ms2A (AddrAS.f_gz_read+848) p u2 dest u4 (wz len) got u9 link gp tp t0 t1 t2
       b0 b1 b2 b3 b4 b5 a6 a7 t3 t4 t5 t6 regs fc m (bv_unsigned sp)).
Proof.
  intros ready size have eof available past how error how32 eof32 err32 at_end ordinary.
  pose proof ready as (_ & (_ & _ & _ & geometry & foot) & apart & _).
  eapply ExecF.evtF_cut.
  - eapply E.gz_read_loop_nohave_end_walkA;[exact ready|exact have|
      exact eof|exact available|exact size|exact eof32|exact at_end].
  - intros ms ->. eapply ExecF.evtF_cut.
    + destruct (Z.eq_dec hw 2) as [->|non_gzip].
      * eapply E.gz_read_end_plain_err_walkA;[exact ready|exact how|
          exact error|exact err32|tauto].
      * eapply E.gz_read_end_plain_how_walkA;[exact ready|exact how|exact how32|exact non_gzip].
    + intros ms (r0 & r1 & r2 & ->). eapply ExecF.evtF_cut.
      * eapply E.gz_read_tail_eof_walkA;[exact ready|exact eof|
          exact past|exact eof32|exact at_end].
      * intros ms (mf & -> & field & update & cells & inv & stack & writable).
        destruct (F.grd_spill2_mergeA _ _ _ _ _ _ _ cells) as (j & frame).
        eapply ExecF.evtF_mono.
        -- eapply GzipReadEntryA.gz_read_exit_walkA;exact (conj frame (conj stack (conj inv (conj geometry foot)))).
        -- intros ms (-> & restored). rewrite Z_to_bv_bv_unsigned. exists r2,b3,b4,b5,mf.
           exact (conj eq_refl (conj field (conj update (conj writable (conj inv restored))))).
Qed.

 
Lemma read ra sp gp tp t0 t1 t2 s0 s1 a0 dest a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 regs fc m p len rng lo hw ef pa er :
  F.grd_entry_preA a0 sp p 0 m rng lo -> 0<len<2^31 ->
  rw_cells psegsAS m p [C4 (wz 0)] -> rw_cells psegsAS m (p+88) [C4 (wz ef)] ->
  rw_cells psegsAS m (p+144) [C4 (wz 0)] -> rw_cells psegsAS m (p+92) [C4 (wz pa)] ->
  rw_cells psegsAS m (p+72) [C4 (wz hw)] -> rw_cells psegsAS m (p+120) [C4 (wz er)] ->
  -2^31<=hw<2^31 -> -2^31<=ef<2^31 -> -2^31<=er<2^31 ->
  ef<>0 -> (hw<>2 \/ er<>0) ->
  ExecF.evtF psegsAS rng
    (fun ms=>exists y2 y3 y4 y5 mf, ms=
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) (wz 1) y2 y3 y4 y5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6) regs (ret_pc ra) fc None mf (seg_rom psegsAS) /\
      rw_cells psegsAS mf (p+92) [C4 (wz 1)] /\ munch [(bv_unsigned sp-272,bv_unsigned sp);(p+92,p+96)] m mf /\
      wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 dest (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6) regs (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros pre size have eof available past how error how32 eof32 err32 at_end ordinary.
  eapply GzipReadBufferedA.start;[exact pre|lia|].
  intros b0 b1 b2 b3 b4 b5 j0 j8 j56 m1 writes writ ready.
  pose proof ready as (_ & (_ & _ & _ & geometry & foot) & apart & _).
  assert (keep:forall a cs,p<=a -> a+Z.of_nat (cells_size cs)<=p+248 ->
    rw_cells psegsAS m a cs -> rw_cells psegsAS m1 a cs).
  { intros a cs lower upper cells. eapply rw_cells_transport;[exact cells|exact writes|exact writ|].
    clear -lower upper apart. cbn [disjoint_from];intuition lia. }
  eapply ExecF.evtF_mono.
  - eapply finish with (hw:=hw)(ef:=ef)(er:=er)(pa:=pa); first [eassumption|
      eapply keep;[lia|cbn;lia|eassumption]].
  - intros ms (y2 & y3 & y4 & y5 & mf & -> & field & update & writable & inv & restored).
    exists y2,y3,y4,y5,mf. split;[reflexivity|]. split;[exact field|]. split.
    + eapply munch_trans; eapply munch_weaken;[|exact writes| |exact update];
        intros x clear;cbn [outside] in *;tauto.
    + exact (conj (wmono_trans _ _ _ _ writ writable) (conj inv restored)).
Qed.
