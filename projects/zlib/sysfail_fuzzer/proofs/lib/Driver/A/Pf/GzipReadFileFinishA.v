(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Walk Tac Mem Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFileEntryA GzipReadUpdateA GzipReadEntryA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module File := GzipReadFileEntryA.
Local Notation wz := (Z_to_bv 64).

 
Lemma spill m base j0 p E rest :
  rw_cells psegsAS m base (File.grd_spill3A j0 p E ++ rest) ->
  exists j8 j56, rw_cells psegsAS m base (F.grd_spill2A j0 j8 j56 p ++ rest).
Proof.
  intros frame.
  set (j8:=cells_bytes [C8 (wz (shadow_of E))]).
  pose proof (rw_cells_merge psegsAS m base [CB 8 j0] [C8 (wz (shadow_of E))]
    (skipn 2 (File.grd_spill3A j0 p E) ++ rest) frame) as first.
  pose proof (rw_cells_merge psegsAS m base (firstn 7 (F.grd_spill2A j0 j8 [] p))
    [C8 (wz E)] (skipn 8 (File.grd_spill3A j0 p E) ++ rest) first) as second.
  exists j8,(cells_bytes [C8 (wz E)]). exact second.
Qed.

 
Theorem finish_at caller_ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    live_ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p offset n ps R lo j0 E :
  let SP:=bv_unsigned sp in
  F.grd_st_preA p m R SP lo (File.grd_spill3A j0 p E ++
    F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 caller_ra) ->
  rw_cells psegsAS m (p+16) [C8 (wz ps)] -> 0<=n<2^31 ->
  evtF psegsAS R (fun ms=>exists y1 y2 mf,
    ms=MS (mkR caller_ra sp gp tp t0 t1 t2 s0 s1 (wz (offset+n)) y1 y2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc caller_ra) fc None mf (seg_rom psegsAS) /\
    rw_cells psegsAS mf (p+16) [C8 (wz (ps+n))] /\ munch [(p+16,p+24)] m mf /\
    wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo SP)
    (F.grd_ms2A (AddrAS.f_gz_read+1000) p (wz n) (wz (AddrAS.d_sc_io+offset)) (wz n) (wz n)
       (wz offset) (wz n) live_ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros SP (block & (frame & stack & inv & geo & foot) & away & blockfp) pos width.
  destruct (spill _ _ _ _ _ _ frame) as (j8 & j56 & cells).
  eapply evtF_cut.
  - eapply GzipReadUpdateA.gz_read_update_done_walkA with (ps:=ps) (lo:=lo) (j0:=j0) (j8:=j8) (j56:=j56);
      [|reflexivity]. unfold F.grd_upd_preA,F.grd_st_preA,F.grd_midA.
    repeat first [eassumption|solve [lia]|split].
  - intros ms (r9 & y1 & y2 & mf & -> & newpos & writes & saved & valid & stk' & wm).
    destruct (F.grd_spill2_mergeA _ _ _ _ _ _ _ saved) as (j & merged).
    eapply evtF_mono.
    + eapply GzipReadEntryA.gz_read_exit_walkA.
      exact (conj merged (conj stk' (conj valid (conj geo foot)))).
    + intros ms (-> & restored). unfold SP. rewrite Z_to_bv_bv_unsigned.
      exists y1,y2,mf. exact (conj eq_refl (conj newpos (conj writes (conj wm (conj valid restored))))).
Qed.

Theorem finish caller_ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    live_ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p n ps R lo j0 E :
  let SP:=bv_unsigned sp in
  F.grd_st_preA p m R SP lo (File.grd_spill3A j0 p E ++
    F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 caller_ra) ->
  rw_cells psegsAS m (p+16) [C8 (wz ps)] -> 0<=n<2^31 ->
  evtF psegsAS R (fun ms=>exists y1 y2 mf,
    ms=MS (mkR caller_ra sp gp tp t0 t1 t2 s0 s1 (wz n) y1 y2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc caller_ra) fc None mf (seg_rom psegsAS) /\
    rw_cells psegsAS mf (p+16) [C8 (wz (ps+n))] /\ munch [(p+16,p+24)] m mf /\
    wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo SP)
    (F.grd_ms2A (AddrAS.f_gz_read+1000) p (wz n) (wz AddrAS.d_sc_io) (wz n) (wz n)
       (wz 0) (wz n) live_ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  pose proof (finish_at caller_ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    live_ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p 0 n ps R lo j0 E) as theorem.
  now rewrite Z.add_0_l,Z.add_0_r in theorem.
Qed.
