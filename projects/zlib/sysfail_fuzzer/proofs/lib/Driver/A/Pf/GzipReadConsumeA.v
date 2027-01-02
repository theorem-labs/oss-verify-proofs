(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadEntryA GzipReadCopyA GzipReadUpdateA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module F := GzipReadFrameA.

Lemma full p sp lo rng dest got len have cursor pos err s2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 regs fc m j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' :
  F.grd_st_preA p m rng sp lo (F.grd_spill2A j0 j8 j56 p ++
    F.grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
  rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAS m (p+16) [C8 (wz pos)] -> rw_cells psegsAS m (p+120) [C4 (wz err)] ->
  -2^31 <= err < 2^31 ->
  0 < len -> len <= have < 2^31 ->
  ExecF.evtF psegsAS rng
    (fun ms => exists b1 b2 m', ms =
        MS (mkR ra' (wz sp) gp tp t0 t1 t2 s0' s1' (wz (got+len)) b1 b2 a3 a4 a5 a6 a7
              s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3 t4 t5 t6) regs (ret_pc ra') fc None m' (seg_rom psegsAS) /\
      rw_cells psegsAS m' p [C4 (wz (have-len))] /\ rw_cells psegsAS m' (p+8) [C8 (wz (cursor+len))] /\
      rw_cells psegsAS m' (p+16) [C8 (wz (pos+len))] /\
      munch [(p,p+4); (p+8,p+24)] m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo sp)
    (F.grd_ms2A (AddrAS.f_gz_read+936) p s2 (wz dest) (wz len) (wz len) (wz got) (wz len)
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 regs fc m sp).
Proof.
  intros ready count pointer position error_cell error_range npos bounded.
  eapply ExecF.evtF_cut with (P:=fun ms => exists b1 b2 m1,
    ms = F.grd_ms2A (AddrAS.f_gz_read+1000) p s2 (wz dest) (wz len) (wz len) (wz got) (wz len)
      ra gp tp t0 t1 t2 (wz (if err =? 0 then 0 else -1)) b1 b2 a3 a4 a5 a6 a7 t3 t4 t5 t6 regs fc m1 sp /\
    rw_cells psegsAS m1 (p+8) [C8 (wz (cursor+len))] /\ rw_cells psegsAS m1 p [C4 (wz (have-len))] /\
    munch [(p+8,p+16);(p,p+4)] m m1 /\ F.grd_st_postA m m1 sp lo (F.grd_spill2A j0 j8 j56 p ++
      F.grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra')).
  - destruct (Z.eqb_spec err 0) as [->|nonzero].
    + eapply GzipReadCopyA.gz_read_copy_ret_ok_walkA; first [eassumption|lia].
    + eapply GzipReadCopyA.gz_read_copy_ret_err_walkA with (e:=err); first [eassumption|lia].
  - intros ms (b1 & b2 & m1 & -> & ptr1 & count1 & writes1 & frame1 & mi1 & stk1 & wr1).
    destruct ready as (block & (_ & _ & _ & geo & fp) & apart & fields).
    destruct block as (aligned & sh & range).
    assert (block1 : gz_blkA m1 p).
    { eapply gz_blkA_munch with (W:=[(p+8,p+16);(p,p+4)]).
      - unfold amem_rng, HIGHMEM_LO in range. lia.
      - intros x band. cbn [outside]. unfold amem_rng in range. intuition lia.
      - exact (conj aligned (conj sh range)).
      - exact writes1. }
    eapply ExecF.evtF_cut.
    + eapply GzipReadUpdateA.gz_read_update_done_walkA with (ps:=pos); [|reflexivity].
      split; [exact (conj block1 (conj (conj frame1 (conj stk1 (conj mi1 (conj geo fp)))) (conj apart fields)))|].
      split; [eapply rw_cells_transport; [exact position|exact writes1|exact wr1|cbn; intuition lia]|lia].
    + intros ms (r9 & c1 & c2 & m2 & -> & pos2 & writes2 & frame2 & mi2 & stk2 & wr2).
      destruct (F.grd_spill2_mergeA _ _ _ _ _ _ _ frame2) as (j & restored).
      eapply ExecF.evtF_mono.
      * eapply GzipReadEntryA.gz_read_exit_walkA.
        exact (conj restored (conj stk2 (conj mi2 (conj geo fp)))).
      * intros ms (-> & stack). exists c1,c2,m2. split; [reflexivity|].
        split; [eapply rw_cells_transport; [exact count1|exact writes2|exact wr2|cbn; intuition lia]|].
        split; [eapply rw_cells_transport; [exact ptr1|exact writes2|exact wr2|cbn; intuition lia]|].
        split; [exact pos2|]. split.
        { eapply munch_trans; eapply munch_weaken; [|exact writes1| |exact writes2];
          intros x outside_fields; cbn [outside] in *; intuition lia. }
        exact (conj (wmono_trans _ _ _ _ wr1 wr2) (conj mi2 stack)).
Qed.
