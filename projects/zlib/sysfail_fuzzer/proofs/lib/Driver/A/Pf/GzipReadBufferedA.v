(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadEntryA GzipReadCopyA GzRdOpsNrLeafPfA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module F := GzipReadFrameA.
Module E := GzipReadEntryA.
Module C := GzipReadCopyA.

Lemma stack_keeps_block p sp lo m m' :
  0 <= p -> GzRdOpsNrLeafPfA.nrl_geoA 272 sp lo -> gz_blkA m p ->
  munch [(sp-272,sp)] m m' -> gz_blkA m' p.
Proof.
  intros low (_ & _ & _ & high & _) block writes.
  eapply gz_blkA_munch; [exact low| |exact block|exact writes].
  intros x band. cbn [outside]. split; [lia|exact I].
Qed.

Lemma start ra sp gp tp t0 t1 t2 s0 s1 a0 dest a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 regs fc m p len rng lo Q :
  F.grd_entry_preA a0 sp p 0 m rng lo -> 0 < len < 2^64 ->
  (forall r0 r1 r2 r3 r4 r5 j0 j8 j56 m',
    munch [(bv_unsigned sp-272,bv_unsigned sp)] m m' -> wmono psegsAS m m' ->
    F.grd_st_preA p m' rng (bv_unsigned sp) lo
      (F.grd_spill2A j0 j8 j56 p ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    ExecF.evtF psegsAS rng Q
      (F.grd_ms2A (AddrAS.f_gz_read+848) p s2 dest (wz (shadow_of p+14)) (wz len) (wz 0) s9
        ra gp tp t0 t1 t2 r0 r1 r2 r3 r4 r5 a6 a7 t3 t4 t5 t6 regs fc m' (bv_unsigned sp))) ->
  ExecF.evtF psegsAS rng Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 dest (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
         s8 s9 s10 s11 t3 t4 t5 t6) regs (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros pre size next.
  eapply ExecF.evtF_cut.
  - exact (E.gz_read_entry_main_walkA ra sp gp tp t0 t1 t2 s0 s1 a0 dest a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 regs fc m p len rng lo pre size).
  - intros ms (v1 & j & j136 & m1 & -> & changed1 & fr1 & valid1 & stack1 & wr1).
    destruct pre as (address & _ & _ & block & _ & _ & geo & area & apart & _ & fields).
    pose proof (F.word_rangeL a0 p address) as low.
    pose proof (stack_keeps_block p (bv_unsigned sp) lo m m1 (proj1 low) geo block changed1) as block1.
    eapply ExecF.evtF_cut.
    + eapply C.gz_read_main_setup_walkA.
      exact (conj block1 (conj (conj fr1 (conj stack1 (conj valid1 (conj geo area)))) (conj apart fields))).
    + intros ms (v0 & u1 & v2 & v3 & v4 & v5 & j0 & j8 & j56 & m2 & -> & changed2 & fr2 & valid2 & stack2 & wr2).
      pose proof (stack_keeps_block p (bv_unsigned sp) lo m1 m2 (proj1 low) geo block1 changed2) as block2.
      eapply next; [eapply munch_trans; eassumption|eapply wmono_trans; eassumption|].
      exact (conj block2 (conj (conj fr2 (conj stack2 (conj valid2 (conj geo area)))) (conj apart fields))).
Qed.

Lemma copy_count p sp lo rng s2 dest s4 got s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    regs fc m have len cursor j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' :
  F.grd_st_preA p m rng sp lo (F.grd_spill2A j0 j8 j56 p ++
    F.grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
  rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  0 < have < 2^31 -> 0 < len < 2^31 ->
  let n := wz (Z.min have len) in
  ExecF.evtF psegsAS rng
    (fun ms => ms = F.grd_ms2A AddrAS.f___asan_memcpy p (wz len) dest n (wz len) got n
      (wz (AddrAS.f_gz_read+936)) gp tp t0 t1 t2 dest (wz cursor) n a3 a4 a5 a6 a7 t3 t4 t5 t6 regs fc m sp)
    (F.grd_ms2A (AddrAS.f_gz_read+848) p s2 dest s4 (wz len) got s9 ra gp tp t0 t1 t2 a0 a1 a2
        a3 a4 a5 a6 a7 t3 t4 t5 t6 regs fc m sp).
Proof.
  intros pre count pointer pos room. cbv zeta.
  destruct (Z_lt_ge_dec have len) as [partial|full].
  - rewrite Z.min_l by lia. eapply C.gz_read_loop_copy_part_walkA; first [eassumption|lia].
  - rewrite Z.min_r by lia. eapply C.gz_read_loop_copy_full_walkA; first [eassumption|lia].
Qed.

Lemma to_copy ra sp gp tp t0 t1 t2 s0 s1 a0 dest a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 regs fc m p have len cursor rng lo Q :
  F.grd_entry_preA a0 sp p 0 m rng lo -> 0 < have < 2^31 -> 0 < len < 2^31 ->
  rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  (forall r3 r4 r5 j0 j8 j56 m',
    munch [(bv_unsigned sp-272,bv_unsigned sp)] m m' -> wmono psegsAS m m' ->
    F.grd_st_preA p m' rng (bv_unsigned sp) lo
      (F.grd_spill2A j0 j8 j56 p ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    let n := wz (Z.min have len) in
    ExecF.evtF psegsAS rng Q
      (F.grd_ms2A AddrAS.f___asan_memcpy p (wz len) dest n (wz len) (wz 0) n
        (wz (AddrAS.f_gz_read+936)) gp tp t0 t1 t2 dest (wz cursor) n r3 r4 r5
        a6 a7 t3 t4 t5 t6 regs fc m' (bv_unsigned sp))) ->
  ExecF.evtF psegsAS rng Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 dest (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
         s8 s9 s10 s11 t3 t4 t5 t6) regs (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros pre have_ok len_ok count ptr next.
  eapply start; [exact pre|lia|].
  intros r0 r1 r2 r3 r4 r5 j0 j8 j56 m' writes writable ready.
  destruct pre as (_ & _ & _ & _ & _ & _ & _ & _ & apart & _).
  eapply ExecF.evtF_cut.
  - eapply copy_count; [exact ready| | |exact have_ok|exact len_ok].
    all: eapply rw_cells_transport; [eassumption|exact writes|exact writable|].
    all: cbn [disjoint_from cells_size csize]; split; [lia|exact I].
  - intros ms ->. exact (next r3 r4 r5 j0 j8 j56 m' writes writable ready).
Qed.
