(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/InitMem.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed for zlib/example_dict_fuzzer, comments removed. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Bytes.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_InitMem () := "I4ELinuxProcessSemantics?LinuxProcessSem;StackLayout:LaunchAuxv00I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType8PhdrInfo00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4list00I4ELinuxProcessSemantics?LinuxProcessSem;StackLayout9EntryDraw00C47Corelib4Init5Logic8eq_ind_rC45stdpp9bitvector;definitions7Z_to_bvC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs8str_baseI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics?LinuxProcessSem;StackLayout<string_addrsC47Corelib4Init9Datatypes3appC4ELinuxProcessSemantics?LinuxProcessSem6BvBase8word_le8C4ELinuxProcessSemantics?LinuxProcessSem6BvBase8len_wordC46Stdlib5Lists4List8flat_mapK47Corelib7Numbers7BinNums1Z01C4ELinuxProcessSemantics?LinuxProcessSem;StackLayout:auxv_bytesC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout=at_random_ptrC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout7la_rseqC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout=at_execfn_ptrC47Corelib5Lists7ListDef6repeatC47Corelib4Init3Nat3mulK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C56Stdlib5Arith8PeanoNat3Nat6moduloC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout;block_itemsC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout?at_random_bytesC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout9ed_randomC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout=block_pad_lenC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout?flatten_stringsK47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le8C:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs4argcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr4u64sC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs9argv_ptrsC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs9envp_ptrsC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs:auxv_wordsC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs7gap_lenK47Corelib4Init9Datatypes4prod01C47Corelib5Lists7ListDef3mapI47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs8str_ptrsC56Stdlib6ZArith6BinInt1Z3addC4ELinuxProcessSemantics?LinuxProcessSem3Run?total_arg_bytesC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs8rnd_addrC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs8xfn_baseC47Corelib4Init5Logic6eq_indC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout<auxv_entriesK47Corelib4Init5Logic2eq01C46Stdlib5Lists4List9app_assocC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMemAflat_map_word_le8C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem<word_le8_le8C:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs?u64s_flat_pairsC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs@at_execfn_ptr_eqC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs@at_random_ptr_eqC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs?string_addrs_eqC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout@string_base_addrC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegsCstring_base_addr_eqC4ELinuxProcessSemantics?LinuxProcessSem;StackLayoutAbuild_stack_bytesI47Corelib4Init9Datatypes3nat00I47Corelib4Init9Datatypes6option00C46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes6option01C:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs<str_ptrs_nthI47Corelib4Init5Logic2ex00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init9Datatypes6lengthK47Corelib7Numbers7BinNums1Z02C47Corelib5Lists7ListDef6firstnC47Corelib4Init3Nat3addC47Corelib5Lists7ListDef5skipnC56Stdlib6ZArith6BinInt1Z6to_natC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3oppC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs:img_lengthC56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegsFflatten_strings_lengthC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs6lsb_eqC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs3lsbC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs;str_base_geC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs8head_lenC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs;head_len_geC56Stdlib6ZArith6BinInt1Z3mulC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs4envcK47Corelib7Numbers7BinNums8positive01C4ELinuxProcessSemantics?LinuxProcessSem;StackLayout9auxv_sizeC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegsFtotal_arg_bytes_nonnegC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z2ltK47Corelib4Init5Logic3and01C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init5Logic2ex01C47Corelib4Init9Datatypes:option_mapC46Stdlib5Lists4List=nth_error_mapC47Corelib4Init3Nat3minC47Corelib4Init3Nat3subC46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z3minC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith4Znat5Nat2Z7inj_minC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z8min_specK46Stdlib9micromega5Tauto8GFormula06C46Stdlib5Lists4List<length_skipnC46Stdlib5Lists4List=length_firstnC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses7rew_iffC;9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs6Pieces:img_piecesC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs9envp_addrC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs9auxv_addrC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs8env_baseC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem8WithSegs>bytes_at_sliceI47Corelib4Init5Peano2le00C56Stdlib6ZArith4Znat5Nat2Z6inj_leC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC46Stdlib5Lists4List:length_appC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem<bytes_at_appC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr06I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z6shiftrC45stdpp9bitvector;definitions:bv_extractK47Corelib7Numbers7BinNums1N01C56Stdlib6ZArith6BinInt1Z4of_NC56Stdlib6ZArith6BinInt1Z:shiftr_0_rC56Stdlib6NArith6BinNat1N3addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7InitMem>extract8_via64C56Stdlib6NArith6BinNat1N2leI47Corelib7Numbers7BinNums1N00C56Stdlib6ZArith4Znat3N2Z6inj_leC56Stdlib6ZArith4Znat3N2Z7inj_addC56Stdlib6ZArith6BinInt1Z=shiftr_shiftrC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytes".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Lemma extract_byte_eq : forall (v : word) (k : N),
  bv_extract k 8 v = Z_to_bv 8 (Z.shiftr (bv_unsigned v) (Z.of_N k)).
Proof. intros v k. apply bv_eq. rewrite bv_extract_unsigned, Z_to_bv_unsigned. reflexivity. Qed.

Lemma word_le8_le8 : forall v : word, word_le8 v = le8 v.
Proof.
  intros v. unfold word_le8, le8, word_to_le_bytes. cbn [Z_to_le_bytes].
  rewrite !extract_byte_eq. rewrite !Z.shiftr_shiftr by lia. cbn [Z.of_N Z.add].
  rewrite Z.shiftr_0_r. reflexivity.
Qed.

Lemma flat_map_word_le8 : forall ws, flat_map word_le8 ws = u64s ws.
Proof. induction ws as [|w ws IH]; [reflexivity|]. cbn [flat_map u64s]. rewrite word_le8_le8, IH. reflexivity. Qed.

Section WithSegs.
Variable segs : list Segment.

Fixpoint rw_bytes_b (A : Z) (bs : list byte) : bool :=
  match bs with
  | [] => true
  | b :: bs' =>
      match seg_rom segs (wa A), wview segs (fun _ => None) (wa A) with
      | Some b', Some _ => bv_eqb b b' && rw_bytes_b (A + 1) bs'
      | _, _ => false
      end
  end.

Lemma rw_bytes_b_sound : forall bs A (m : word -> option byte),
  rw_bytes_b A bs = true ->
  (forall a : word, (A <= bv_unsigned a < A + Z.of_nat (length bs))%Z -> m a = None) ->
  (0 <= A)%Z -> (A + Z.of_nat (length bs) <= 2^64)%Z ->
  forall i b, nth_error bs i = Some b ->
    mrd segs m (wa (A + Z.of_nat i)) = Some b /\ wview segs m (wa (A + Z.of_nat i)) <> None.
Proof.
  induction bs as [|b0 bs IH]; intros A m Hb Hm HA Hl i b Hn; [destruct i; discriminate|].
  cbn [rw_bytes_b] in Hb.
  destruct (seg_rom segs (wa A)) as [b'|] eqn:Er; [|discriminate].
  destruct (wview segs (fun _ => None) (wa A)) as [bw|] eqn:Ew; [|discriminate].
  apply andb_prop in Hb. destruct Hb as [Hbe Hb]. unfold bv_eqb in Hbe. apply Z.eqb_eq in Hbe. apply bv_eq in Hbe. subst b'.
  cbn [length] in Hl, Hm.
  destruct i as [|i].
  - cbn in Hn. injection Hn as ->. rewrite Z.add_0_r.
    assert (Hnone : m (wa A) = None). { apply Hm. rewrite wa_unsigned by lia. lia. }
    split. { unfold mrd. rewrite Hnone. exact Er. }
    unfold wview in *. rewrite Hnone. intros C. rewrite C in Ew. discriminate.
  - cbn in Hn. replace (A + Z.of_nat (S i))%Z with ((A + 1) + Z.of_nat i)%Z by lia.
    apply (IH (A + 1)%Z m Hb); try lia; [|exact Hn]. intros a Ha. apply Hm. lia.
Qed.

Lemma rw_cells_image0 : forall (m : word -> option byte) A bs,
  (forall a : word, (A <= bv_unsigned a < A + Z.of_nat (length bs))%Z -> m a = None) ->
  rw_bytes_b A bs = true -> (0 <= A)%Z -> (A + Z.of_nat (length bs) <= 2^64)%Z ->
  rw_cells segs m A [CB (length bs) bs].
Proof.
  intros m A bs Hm Hb HA Hl. pose proof (rw_bytes_b_sound bs A m Hb Hm HA Hl) as G.
  split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [lia|].
    intros i Hi. destruct (nth_error bs i) as [b|] eqn:E. { apply (proj1 (G i b E)). } apply nth_error_None in E. lia.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. replace i with (Z.of_nat (Z.to_nat i)) by lia.
    destruct (nth_error bs (Z.to_nat i)) as [b|] eqn:E. { apply (proj2 (G _ b E)). } apply nth_error_None in E. lia.
Qed.

Lemma rw_cells_recast : forall m A cs cs',
  rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs ->
  rw_cells segs m A cs'.
Proof. intros m A cs cs' [[Hwf Hb] Hw] Hwf' Eb Es. split; [split; [exact Hwf'| rewrite Eb; exact Hb] | rewrite Es; exact Hw]. Qed.

Lemma wr_at_sub : forall m a n a' n', wr_at segs m a n -> (a <= a')%Z -> (a' + n' <= a + n)%Z -> wr_at segs m a' n'.
Proof.
  intros m a n a' n' (Ha & Hn & H) H1 H2. split; [lia|]. split; [lia|].
  intros i Hi. replace (a' + i)%Z with (a + (a' - a + i))%Z by lia. apply H. lia.
Qed.

Lemma rw_cells_of_parts : forall m A cs,
  cells_wf cs -> bytes_at segs m A (cells_bytes cs) -> wr_at segs m A (Z.of_nat (cells_size cs)) -> rw_cells segs m A cs.
Proof. intros m A cs Hwf Hb Hw. split; [split; assumption| exact Hw]. Qed.

Lemma bytes_at_eqa : forall m a b bs, bytes_at segs m a bs -> a = b -> bytes_at segs m b bs.
Proof. intros m a b bs H E. subst b. exact H. Qed.

Lemma bytes_at_slice : forall m a bs off k,
  bytes_at segs m a bs -> (off + k <= length bs)%nat ->
  bytes_at segs m (a + Z.of_nat off) (firstn k (skipn off bs)).
Proof.
  intros m a bs off k H Hk.
  rewrite <- (firstn_skipn off bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite firstn_length in H. replace (Nat.min off (length bs)) with off in H by lia.
  rewrite <- (firstn_skipn k (skipn off bs)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

Fixpoint segs_top (sg : list Segment) : Z :=
  match sg with
  | [] => 0
  | s0 :: rest => Z.max (Z.of_N (seg_base s0) + Z.of_N (seg_size s0)) (segs_top rest)
  end.

Lemma find_segment_high : forall sg a n, (1 <= n)%Z -> (segs_top sg <= a)%Z -> find_segment sg a n = None.
Proof.
  induction sg as [|s0 sg IH]; intros a n Hn Ha; [reflexivity|]. cbn [find_segment segs_top] in *.
  replace (Z.leb (a + n) (Z.of_N (seg_base s0) + Z.of_N (seg_size s0))) with false by (symmetry; apply Z.leb_gt; lia).
  rewrite andb_false_r. apply IH; lia.
Qed.

Section Init.

  Variables (inp : ProcInput) (mbase : word) (ph : PhdrInfo) (entry sp : word) (draw : EntryDraw).
  Notation m0 := (wrap_mem inp mbase ph entry sp draw).
  Notation ent := (entry_stack_image inp mbase ph entry sp draw).
  Notation wlo := (stack_window_lo (in_kernel inp) mbase draw).

  Lemma init_at : forall a : word,
    m0 a = if (Z.leb (bv_unsigned sp) (bv_unsigned a)) then
             (if Z.ltb (bv_unsigned a - bv_unsigned sp) (Z.of_nat (length ent))
              then nth_error ent (Z.to_nat (bv_unsigned a - bv_unsigned sp)) else None)
           else if Z.leb wlo (bv_unsigned a) then Some (Z_to_bv 8 0) else None.
  Proof.
    intros a. unfold wrap_mem, stack_to_mem.
    destruct (Z.leb_spec0 (bv_unsigned sp) (bv_unsigned a)).
    - destruct (Z.ltb_spec0 (bv_unsigned a - bv_unsigned sp) (Z.of_nat (length ent))).
      + destruct (nth_error ent (Z.to_nat (bv_unsigned a - bv_unsigned sp))) eqn:E; [reflexivity|].
        apply nth_error_None in E. lia.
      + replace (Z.ltb (bv_unsigned a) (bv_unsigned sp)) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite andb_false_r. reflexivity.
    - replace (Z.ltb (bv_unsigned a) (bv_unsigned sp)) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite andb_true_r. reflexivity.
  Qed.

  Lemma init_at_block : forall a : word,
    (bv_unsigned sp <= bv_unsigned a < bv_unsigned sp + Z.of_nat (length ent))%Z ->
    m0 a = nth_error ent (Z.to_nat (bv_unsigned a - bv_unsigned sp)).
  Proof.
    intros a Ha. rewrite init_at.
    replace (Z.leb (bv_unsigned sp) (bv_unsigned a)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.ltb (bv_unsigned a - bv_unsigned sp) (Z.of_nat (length ent))) with true by (symmetry; apply Z.ltb_lt; lia).
    reflexivity.
  Qed.

  Lemma init_none : forall a : word,
    (bv_unsigned a < bv_unsigned sp)%Z -> (bv_unsigned a < wlo)%Z -> m0 a = None.
  Proof.
    intros a H1 H2. rewrite init_at.
    replace (Z.leb (bv_unsigned sp) (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.leb wlo (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; lia).
    reflexivity.
  Qed.

  Lemma init_none_above : forall a : word, (bv_unsigned sp + Z.of_nat (length ent) <= bv_unsigned a)%Z -> m0 a = None.
  Proof.
    intros a Ha. rewrite init_at.
    replace (Z.leb (bv_unsigned sp) (bv_unsigned a)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.ltb (bv_unsigned a - bv_unsigned sp) (Z.of_nat (length ent))) with false by (symmetry; apply Z.ltb_ge; lia).
    reflexivity.
  Qed.

  Lemma init_stk : forall lo, (wlo <= lo)%Z -> (0 <= lo)%Z -> stk segs m0 lo (bv_unsigned sp).
  Proof.
    intros lo Hlo H0. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
    split; [lia|]. split; [lia|]. intros a Ha.
    assert (E : m0 (wa a) = Some (Z_to_bv 8 0)).
    { rewrite init_at, wa_unsigned by lia.
      replace (Z.leb (bv_unsigned sp) a) with false by (symmetry; apply Z.leb_gt; lia).
      replace (Z.leb wlo a) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
    split. { unfold wview. rewrite E. discriminate. } exists (Z_to_bv 8 0). unfold mrd. rewrite E. reflexivity.
  Qed.

  Section Inv.
    Variable L : Z.
    Hypothesis SEGS_LOW : forall a : word, (L <= bv_unsigned a)%Z -> find_segment segs (bv_unsigned a) 1 = None.
    Hypothesis LSP : (L <= bv_unsigned sp)%Z.
    Hypothesis LWLO : (L <= wlo)%Z.
    Hypothesis IMGTOP : (bv_unsigned sp + Z.of_nat (length ent) <= UTOP)%Z.

    Lemma init_mem_inv : mem_inv segs m0.
    Proof.
      apply mem_inv_intro.
      - intros a Hs. unfold seg_addr in Hs.
        destruct (Z.lt_ge_cases (bv_unsigned a) L) as [Hl|Hh].
        + pose proof (Nat2Z.is_nonneg (length ent)). lia.
        + rewrite SEGS_LOW in Hs by lia. discriminate.
      - intros a b H. unfold ro_addr.
        destruct (Z.lt_ge_cases (bv_unsigned a) L) as [Hl|Hh].
        + rewrite init_none in H by lia. discriminate.
        + rewrite SEGS_LOW by lia. split; [reflexivity|].
          destruct (Z.lt_ge_cases (bv_unsigned a) (bv_unsigned sp + Z.of_nat (length ent))) as [Hl'|Hh']; [lia|].
          rewrite init_none_above in H by lia. discriminate.
    Qed.
  End Inv.

  Hypothesis IMGHI : (bv_unsigned sp + Z.of_nat (length ent) <= 2^64)%Z.

  Lemma init_stack_bytes : bytes_at segs m0 (bv_unsigned sp) ent.
  Proof.
    pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
    split; [lia|]. split; [lia|]. intros i Hi. unfold mrd.
    assert (EA : bv_unsigned (wa (bv_unsigned sp + Z.of_nat i)) = (bv_unsigned sp + Z.of_nat i)%Z) by (apply wa_unsigned; lia).
    rewrite init_at_block by (rewrite EA; lia). rewrite EA.
    replace (Z.to_nat (bv_unsigned sp + Z.of_nat i - bv_unsigned sp)) with i by lia.
    destruct (nth_error ent i) eqn:E; [reflexivity|]. apply nth_error_None in E. lia.
  Qed.

  Lemma init_stack_wr : wr_at segs m0 (bv_unsigned sp) (Z.of_nat (length ent)).
  Proof.
    pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
    split; [lia|]. split; [lia|]. intros i Hi. unfold wview.
    assert (EA : bv_unsigned (wa (bv_unsigned sp + i)) = (bv_unsigned sp + i)%Z) by (apply wa_unsigned; lia).
    rewrite init_at_block by (rewrite EA; lia). rewrite EA.
    destruct (nth_error ent (Z.to_nat (bv_unsigned sp + i - bv_unsigned sp))) eqn:E; [discriminate|].
    apply nth_error_None in E. lia.
  Qed.
End Init.

Lemma init_mem_inv' : forall inp mbase ph entry sp draw L,
  (L <= bv_unsigned sp)%Z -> (L <= stack_window_lo (in_kernel inp) mbase draw)%Z ->
  (bv_unsigned sp + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw)) <= UTOP)%Z ->
  (segs_top segs <= L)%Z ->
  mem_inv segs (wrap_mem inp mbase ph entry sp draw).
Proof.
  intros inp mbase ph entry sp draw L H1 H2 H3 H4. apply (init_mem_inv inp mbase ph entry sp draw L); try assumption.
  intros a Ha. apply find_segment_high; lia.
Qed.

Fixpoint str_ptrs (base : Z) (strs : list (list byte)) : list Z :=
  match strs with
  | [] => []
  | s :: rest => base :: str_ptrs (base + Z.of_nat (length s) + 1)%Z rest
  end.

Lemma str_ptrs_length : forall strs base, length (str_ptrs base strs) = length strs.
Proof. induction strs; intros; cbn; [reflexivity|]. now rewrite IHstrs. Qed.

Lemma total_arg_bytes_cons : forall s0 strs, total_arg_bytes (s0 :: strs) = (Z.of_nat (length s0) + 1 + total_arg_bytes strs)%Z.
Proof. reflexivity. Qed.
Lemma total_arg_bytes_nil : total_arg_bytes [] = 0%Z.
Proof. reflexivity. Qed.

Lemma total_arg_bytes_nonneg : forall strs, (0 <= total_arg_bytes strs)%Z.
Proof. induction strs; [rewrite total_arg_bytes_nil | rewrite total_arg_bytes_cons]; lia. Qed.

Lemma flatten_strings_length : forall strs, Z.of_nat (length (flatten_strings strs)) = total_arg_bytes strs.
Proof.
  induction strs as [|s0 strs IH]; [reflexivity|]. rewrite total_arg_bytes_cons. unfold flatten_strings in *. cbn [flat_map].
  rewrite app_length, app_length. cbn [length]. lia.
Qed.

Lemma string_addrs_eq : forall strs base,
  string_addrs (Z_to_bv 64 base) strs = (map (Z_to_bv 64) (str_ptrs base strs), Z_to_bv 64 (base + total_arg_bytes strs)%Z).
Proof.
  induction strs as [|s0 strs IH]; intros base; cbn [string_addrs str_ptrs map].
  - rewrite total_arg_bytes_nil, Z.add_0_r. reflexivity.
  - unfold len_word. rewrite !lit_add_lit.
    change (Z_to_bv 64 (base + Z.of_nat (length s0))) with (wa (base + Z.of_nat (length s0))). rewrite wa_succ. unfold wa.
    rewrite IH. cbn [fst snd]. f_equal. f_equal. rewrite total_arg_bytes_cons. lia.
Qed.

Lemma str_ptrs_nth : forall strs base i s, nth_error strs i = Some s ->
  exists off, nth_error (str_ptrs base strs) i = Some (base + off)%Z /\
    (0 <= off)%Z /\ (off + Z.of_nat (length s) + 1 <= total_arg_bytes strs)%Z /\
    firstn (length s + 1) (skipn (Z.to_nat off) (flatten_strings strs)) = s ++ [Z_to_bv 8 0].
Proof.
  induction strs as [|s0 strs IH]; intros base [|i] s Hn; cbn in Hn; try discriminate.
  - injection Hn as ->. exists 0%Z. cbn [str_ptrs nth_error]. rewrite Z.add_0_r. split; [reflexivity|].
    split; [lia|]. split. { rewrite total_arg_bytes_cons. pose proof (total_arg_bytes_nonneg strs). lia. }
    unfold flatten_strings. change (Z.to_nat 0) with 0%nat. rewrite skipn_O. cbn [flat_map].
    rewrite firstn_app. rewrite (@firstn_all2 _ (length s + 1) (s ++ [Z_to_bv 8 0])) by (rewrite app_length; cbn; lia).
    rewrite app_length. cbn [length]. replace (length s + 1 - (length s + 1))%nat with 0%nat by lia. cbn [firstn]. apply app_nil_r.
  - destruct (IH (base + Z.of_nat (length s0) + 1)%Z i s Hn) as (off & Hp & Ho & Ht & Hf).
    exists (Z.of_nat (length s0) + 1 + off)%Z. cbn [str_ptrs nth_error].
    split. { rewrite Hp. f_equal. lia. } split; [lia|]. split. { rewrite total_arg_bytes_cons. lia. }
    unfold flatten_strings. cbn [flat_map]. rewrite skipn_app, app_length. cbn [length].
    replace (Z.to_nat (Z.of_nat (length s0) + 1 + off) - (length s0 + 1))%nat with (Z.to_nat off) by lia.
    rewrite skipn_all2 by (rewrite app_length; cbn; lia). cbn [app]. exact Hf.
Qed.

Lemma str_ptrs_bounds : forall strs base i p, nth_error (str_ptrs base strs) i = Some p ->
  (base <= p /\ p < base + total_arg_bytes strs)%Z.
Proof.
  induction strs as [|s0 strs IH]; intros base [|i] p Hn; cbn in Hn; try discriminate.
  - injection Hn as <-. rewrite total_arg_bytes_cons. pose proof (total_arg_bytes_nonneg strs). lia.
  - apply IH in Hn. rewrite total_arg_bytes_cons. lia.
Qed.


Definition argc (argv : list (list byte)) : Z := Z.of_nat (length argv).
Definition envc (envp : list (list byte)) : Z := Z.of_nat (length envp).

Definition lsb (argv envp : list (list byte)) (execfn : list byte) : Z :=
  Z.of_nat (launch_string_bytes argv envp execfn).

Definition str_base (top : word) (argv envp : list (list byte)) (execfn : list byte) : Z :=
  (bv_unsigned top - 8 - lsb argv envp execfn)%Z.
Definition env_base (top : word) (argv envp : list (list byte)) (execfn : list byte) : Z :=
  (str_base top argv envp execfn + total_arg_bytes argv)%Z.
Definition xfn_base (top : word) (argv envp : list (list byte)) (execfn : list byte) : Z :=
  (env_base top argv envp execfn + total_arg_bytes envp)%Z.

Definition argv_ptrs (top : word) (argv envp : list (list byte)) (execfn : list byte) : list word :=
  map (Z_to_bv 64) (str_ptrs (str_base top argv envp execfn) argv).
Definition envp_ptrs (top : word) (argv envp : list (list byte)) (execfn : list byte) : list word :=
  map (Z_to_bv 64) (str_ptrs (env_base top argv envp execfn) envp).

Definition head_len (rseq : bool) (argv envp : list (list byte)) : Z :=
  Z.of_nat (block_head_size rseq argv envp).
Definition rnd_addr (rseq : bool) (sp : word) (argv envp : list (list byte)) : Z :=
  (bv_unsigned sp + head_len rseq argv envp - 16)%Z.
Definition envp_addr (sp : word) (argv : list (list byte)) : Z := (bv_unsigned sp + 8 * (argc argv + 2))%Z.
Definition auxv_addr (sp : word) (argv envp : list (list byte)) : Z := (bv_unsigned sp + 8 * (argc argv + envc envp + 3))%Z.
Definition gap_len (argv envp : list (list byte)) : nat := (8 * (block_items argv envp mod 2))%nat.

Definition auxv_words (la : LaunchAuxv) (ph : PhdrInfo) (entry sp top : word) (argv envp : list (list byte))
    (execfn : list byte) (uid gid hw : word) : list word :=
  flat_map (fun e : word * word => [fst e; snd e])
    (auxv_entries la ph entry uid gid hw (Z_to_bv 64 (rnd_addr (la_rseq la) sp argv envp))
                  (Z_to_bv 64 (xfn_base top argv envp execfn))).

Definition geom_ok (rseq : bool) (sp top : word) (argv envp : list (list byte)) (execfn : list byte) : Prop :=
  (bv_unsigned sp + head_len rseq argv envp + lsb argv envp execfn + 8 <= bv_unsigned top)%Z.

Definition launch_ok (la : LaunchAuxv) (sp top : word) (argv envp : list (list byte)) (execfn : list byte) : Prop :=
  geom_ok (la_rseq la) sp top argv envp execfn /\ (bv_unsigned top <= sp_window_hi)%Z.

Lemma lsb_eq : forall argv envp execfn,
  lsb argv envp execfn = (total_arg_bytes argv + total_arg_bytes envp + Z.of_nat (length execfn) + 1)%Z.
Proof.
  intros argv envp execfn. pose proof (flatten_strings_length argv). pose proof (flatten_strings_length envp).
  unfold lsb, launch_string_bytes. lia.
Qed.

Lemma xfn_base_eq : forall top argv envp execfn,
  xfn_base top argv envp execfn = (bv_unsigned top - 9 - Z.of_nat (length execfn))%Z.
Proof. intros. unfold xfn_base, env_base, str_base. rewrite lsb_eq. lia. Qed.

Lemma lit_sub_wrap : forall (a : word) (k : Z), a - Z_to_bv 64 k = Z_to_bv 64 (bv_unsigned a - k).
Proof.
  intros a k. apply bv_eq. rewrite bv_sub_unsigned, !Z_to_bv_unsigned, !bv_wrap64_mod.
  apply Zminus_mod_idemp_r.
Qed.

Lemma string_base_addr_eq : forall top argv envp execfn,
  string_base_addr top argv envp execfn = Z_to_bv 64 (str_base top argv envp execfn).
Proof.
  intros. unfold string_base_addr, nat_to_word. rewrite lit_sub_wrap. f_equal. unfold str_base, lsb. lia.
Qed.

Lemma at_execfn_ptr_eq : forall top argv envp execfn,
  at_execfn_ptr top execfn = Z_to_bv 64 (xfn_base top argv envp execfn).
Proof.
  intros. unfold at_execfn_ptr, nat_to_word. rewrite lit_sub_wrap, xfn_base_eq. f_equal. lia.
Qed.

Lemma at_random_ptr_eq : forall (sp : word) rseq argv envp,
  at_random_ptr sp rseq argv envp = Z_to_bv 64 (rnd_addr rseq sp argv envp).
Proof.
  intros. unfold at_random_ptr, rnd_addr, head_len, nat_to_word.
  assert (H16 : (16 <= block_head_size rseq argv envp)%nat) by (unfold block_head_size; cbv zeta; lia).
  rewrite <- (Z_to_bv_bv_unsigned sp) at 1. rewrite lit_add_lit. f_equal. lia.
Qed.

Lemma u64s_flat_pairs : forall es : list (word * word),
  u64s (flat_map (fun e : word * word => [fst e; snd e]) es)
  = flat_map (fun e : word * word => word_le8 (fst e) ++ word_le8 (snd e)) es.
Proof.
  induction es as [|e es IH]; [reflexivity|]. cbn [flat_map].
  rewrite u64s_app, IH. cbn [u64s]. rewrite ?app_nil_r.
  rewrite ?(word_le8_le8 (fst e)), ?(word_le8_le8 (snd e)).
  rewrite <- ?app_assoc. reflexivity.
Qed.

Lemma build_stack_bytes_eq : forall la ph entry (sp top : word) argv envp execfn (uid gid hw : word) draw,
  build_stack_bytes la ph entry sp top argv envp execfn uid gid hw draw =
  le8 (Z_to_bv 64 (argc argv)) ++ u64s (argv_ptrs top argv envp execfn) ++ le8 (Z_to_bv 64 0)
  ++ u64s (envp_ptrs top argv envp execfn) ++ le8 (Z_to_bv 64 0)
  ++ u64s (auxv_words la ph entry sp top argv envp execfn uid gid hw)
  ++ repeat (Z_to_bv 8 0) (gap_len argv envp) ++ at_random_bytes (ed_random draw)
  ++ repeat (Z_to_bv 8 0) (block_pad_len (la_rseq la) sp top argv envp execfn)
  ++ flatten_strings argv ++ flatten_strings envp ++ execfn ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 8.
Proof.
  ltac2:(KReplay.run1 (kr_t_InitMem ()) [] "p%1p%2p'2g0000g0011g0021S10g002TS11g0032S12Q12Q12Q12Q12Q12g003WO1O1O1S13O1O1O1O1S14O1S15Q15Q15g004<S16Q16Q10Q11Q13O1S17O1S18O1S19O1S1:Q1:Q19Q15Q15Q15g004\g005\S1;Q15g006:S1<Q14g006`S1=f7f6f5f4O4S1>O2S1?Q15g008JS1@Q19g008dS1AQ16Q15O1S1BQ15Q19g009DS1Cf0f7O2S1DQ1AQ1BQ15Q19Q1Cf0f8O2g00:ES1EQ18Q1EQ18g00:bS1Fg00;ZS1GQ19f;O2O1Q1EQ18g00<RS1HQ15Q18Q1Ff3O4S1IQ1EQ18Q1FQ1<Q14g00<oS1JO2S1KO1S1LQ1EQ18Q1HQ15Q18Q1Ff1O4S1MQ1EQ18Q1LQ1EQ18g00=MS1Nf@f?f>f8f7f6g00>LS1Of=g00?NS1Pf@O1f;f:O4g00@JS1Qf<f9O2O8Q1EQ18g00ALS1RQ18Q1<Q17Q1JO2S1Sg00AkS1Tg00BBS1UQ1UQ1UQ1UQ1UQ1UQ1UQ1Ug00BaO1O1S1VO1O1O1O1O1O1S1Wg00C@S1Xg00CcS1Yf;f:O2Q1VO2O2O3g00DcS1Zg00EgS1[f5O1O1O3O3O3O3O3O3O3Q1EQ18Q1RQ18Q1Sg00FeS1\Q1Pf@O1f=f<f;f:f9O6O3Q1EQ18Q1EQ18g00GgS1]f;O1Q1EQ18Q1]f:O1Q1EQ18f9g00HkS1^Q18Q1Sg00IKS1_Q18O1O3S1`O3O3O3Q1RQ18Q1SQ1WO3S1aO3O3O3i201xi219envp_ptrsi221bn2001120000121121122S1bi239argv_ptrsi24<env_str_basen2001120000121123124Q1EQ18g00IkS1cQ1<Q14g00KES1df7O1O2O1S1eQ1EQ18g00LkS1fg00NFS1gf8f7f6f5O4O1S1hQ1EQ18Q1cQ1KO1S1iQ1EQ18Q1fg00P1S1jf8f7f6f5O4O1S1kQ1EQ18Q1iQ1EQ18Q1fg00Q\S1lf<f;f:f9f8f7f6f5f4f3f2O;O1Q1EQ18Q1RQ18Q1Sg00SHS1mf7f6O2O3Q1EQ18Q1ZQ1[f1O1O1S1nQ1EQ18Q1RQ18Q1SQ1\Q1Pf<O1f9f8f7f6f5O6O3S1oQ1EQ18Q1]f7O1Q1EQ18Q1]f6O1Q1EQ18f5Q1EQ18Q1`Q1aO3S1pO3O3O3O3O3O3S1qO3O3O3O3O3O3S1rO3pB0122Q1;Q1AQ1BQ15O2S1sg00U1S1tQ1BQ15g00UQS1ug00UmS1vQ15Q1<Q14O1S1wg00VKS1xQ1>f6O2O4S1yQ1<Q14g00X5S1zQ1>g00XRS1{f6O1O2S1|O2S1}O4Q1sQ1@Q19Q1AQ1BQ15Q19f0Q1bn2001120000121123124Q1rO3i251ppB0125Q1;Q1sQ1tQ1BQ15Q1uQ1vQ15Q1wQ1xQ1|f5O2O4S1~Q1<Q14Q1zQ1|Q1{f5O1O2O2O4Q1sQ1@Q19Q1AQ1BQ15Q19f0Q1EQ18Q1EQ18Q1FQ1GQ19f9O2O1Q1EQ18Q1HQ15Q18Q1FQ1uQ1vQ15Q1wQ1xQ1=f:f9f8f7O4f9O2O4O4Q1EQ18Q1LQ1EQ18Q1MQ1EQ18Q1LQ1EQ18Q1Nf>f=f<f6f5f4Q1Of;Q1Pf>O1f9f8O4Q1Qf:f7O2O8Q1EQ18Q1RQ18Q1SQ1TQ1WQ1XQ1Yf9f8O2Q1VO2O2O3Q1ZQ1[f3O1O1O3O3O3O3O3O3O3Q1EQ18Q1RQ18Q1SQ1\Q1Pf>O1f;f:f9f8f7O6O3Q1EQ18Q1EQ18Q1]f9O1Q1EQ18Q1]f8O1Q1EQ18f7Q1`O3O3O3Q1aO3O3O3n2001120000121121122Q1rO3pB0125Q1;Q15Q1<Q14g00YNS20Q1Pf;O1f8f6f5O4O2S21Q15Q1@Q19Q1EQ18Q1EQ18Q1FQ1GQ19f7O2S22O1S23Q1EQ18Q1HQ15Q18Q1FQ1uQ1vQ15Q1wQ1xQ1=f8f7f6f5O4S24f7O2O4S25O4S26Q1EQ18Q1LQ1EQ18Q1HQ15Q18Q1FQ1uQ1vQ15Q1wQ1xQ1zQ24Q1{f7O1O2f6O2O4O4S27Q1EQ18Q1LQ1EQ18Q1Nf<f;f:f4f3f2f0Q1Qf8f5O2O8Q1EQ18Q1RQ18Q1SQ1TQ1WQ1XQ1Yf7f6O2Q1VO2O2O3S28Q1nO3S29O3O3O3O3O3O3Q1EQ18Q1oQ1EQ18Q1EQ18Q1]f7O1Q1EQ18Q1]f6O1Q1EQ18f5Q1`O3O3O3Q1aO3O3S2:O3Q1rO3pB0122Q1;Q15Q1<Q14g00[8S2;f7f6f5f4O4O2S2<Q15Q1@Q19Q1EQ18Q1EQ18Q23Q1EQ18Q26Q1EQ18Q1LQ1EQ18Q27Q1EQ18Q1LQ1EQ18Q1Nf<f;f:f4f3f2Q1<Q14Q20Q1Pf<O1f9f7f6O4O2S2=f0O8Q29O3O3O3O3O3O3Q2:O3Q1rO3pB0122g00\bS2>Q19Q1fQ1HQ1AQ15Q15O2S2?Q15Q2?Q1^Q15g00]>Q15Q15f0O3S2@Q1^Q15g00][Q15Q15f0O3S2AQ1_Q15O1O3O3i261epB0126S2Bg00^8S2Cf;f:f9f3f2f1Q21Q2<O8S2DO4O1S2EQ19Q1@Q19Q1EQ18Q1EQ18Q23Q1EQ18Q26Q1EQ18Q1LQ1EQ18Q27Q1EQ18Q1LQ1EQ18f0Q29O3O3O3O3O3O3Q2:O3Q1EQ18Q1eQ1EQ18Q1hQ1EQ18Q1iQ1EQ18Q1kQ1EQ18Q1iQ1EQ18Q1fQ1HQ2?Q15Q2BQ2Cf<f;f:f4f3f2Q2=Q1<Q14Q2;f8f7f6f5O4O2O8O4O1S2FQ1qO3O3O3O3O3O3S2GO3i271lpB0127Q1;Q19Q1cQ1GQ19f6O2S2HO1S2IQ19Q1@Q19Q1EQ18Q1EQ18f0Q1EQ18Q26Q1EQ18Q1LQ1EQ18Q27Q1EQ18Q1LQ1EQ18Q2FQ29O3O3O3O3S2JO3O3Q2:O3Q2GO3pB0127Q1;Q19Q1fQ1yO1S2KQ19Q1@Q19Q1EQ18Q1EQ18Q1cQ22O1S2LQ1EQ18f0Q2JO3O3Q2:O3Q2GO3pB0127Q2>Q19Q1EQ18Q2IQ1EQ18Q1EQ18Q2KQ1EQ18Q1LQ1EQ18Q1HQ15Q18Q1FQ1~O4S2MQ1EQ18Q1LQ1EQ18Q2EQ1EQ18Q1RQ18Q1SQ1TQ1WQ1XQ1Yf6f5O2Q1VO2O2O3S2NQ1ZQ1[f0O1O1S2OO3S2PO3S2QO3S2RO3S2SO3S2TO3S2UQ1EQ18Q1RQ18Q1SQ1\Q1Pf;O1f8f7f6f5f4O6O3S2VQ1EQ18Q1EQ18Q1]f6O1Q1EQ18Q1]f5O1Q1EQ18f4Q1`O3S2WO3S2XO3Q1aO3S2YO3S2ZO3S2[O3Q19Q1@Q19f0Q2GO3pB0127Q2>Q19Q1EQ18Q2KQ1EQ18Q2TQ2ZO3S2\O3Q19Q1@Q19Q1EQ18Q2Lf0O3Q2GO3pB0127Q2>Q19Q1EQ18Q1LQ1EQ18Q2SQ2ZO3S2]O3Q19Q1@Q19Q1EQ18Q2LQ1EQ18Q1fQ25O1S2^f0O3O3Q2GO3pB0127Q2>Q19Q1EQ18Q2MQ1EQ18Q2RQ2ZO3S2_O3Q19Q1@Q19Q1EQ18Q2LQ1EQ18Q2^Q1EQ18Q1Lf0O3S2`O3O3Q2GO3pB0127Q2>Q19Q1EQ18Q1LQ1EQ18Q2QQ2ZO3S2aO3Q19Q1@Q19Q1EQ18Q2LQ1EQ18Q2^Q1EQ18Q1LQ1EQ18Q27f0O3O3O3O3Q2GO3pB0127Q2>Q19Q1EQ18Q2EQ1EQ18Q2PQ2ZO3S2bO3Q19Q1@Q19Q1EQ18Q2LQ1EQ18Q2^Q1EQ18Q1LQ1EQ18Q27Q2`O3O3O3O3Q2GO3pB0127Q2>Q19Q1EQ18Q2NQ1EQ18Q2OQ2ZO3O3Q19Q1@Q19Q1EQ18Q2LQ1EQ18Q2^Q1EQ18Q1LQ1EQ18Q27Q1EQ18Q1LQ1EQ18Q2Ff0O3O3O3O3O3O3Q2GO3pB0127Q2>Q19Q1EQ18Q1]f6O1Q1EQ18Q2XQ1aO3S2cO3Q19Q1@Q19Q1EQ18Q2LQ1EQ18Q2^Q1EQ18Q1LQ1EQ18Q27Q1EQ18Q1LQ1EQ18Q2FQ1EQ18Q28Q1EQ18Q1nQ1EQ18Q1of0O3O3O3O3O3O3O3O3O3Q2GO3pB0127Q2>Q19Q1EQ18Q1]f5O1Q1EQ18Q2WQ1aO3S2dO3Q19Q1@Q19Q1EQ18Q2LQ1EQ18Q2^Q1EQ18Q1LQ1EQ18Q27Q1EQ18Q1LQ1EQ18Q2FQ1EQ18Q28Q1EQ18Q1nQ1EQ18Q1oQ1EQ18Q1]f7O1f0O3O3O3O3O3O3O3O3O3O3Q2GO3pB0127Q2>Q19Q1EQ18f4Q1pO3S2eQ19Q1@Q19Q1EQ18Q2LQ1EQ18Q2^Q1EQ18Q1LQ1EQ18Q27Q1EQ18Q1LQ1EQ18Q2FQ1EQ18Q28Q1EQ18Q1nQ1EQ18Q1oQ1EQ18Q1]f7O1Q1EQ18Q1]f6O1f0O3O3O3O3O3O3O3O3O3O3O3Q2GO3pB0127g00_9Q19Q1EQ18Q1cQ1<Q14Q1df6O1O2O1S2fQ1EQ18Q1fQ1gf7f6f5f4O4O1S2gQ1EQ18Q1iQ1EQ18Q1fQ1jf7f6f5f4O4O1S2hQ1EQ18Q1iQ1EQ18Q2EQ1EQ18Q1RQ18Q1SQ1mf6f5O2O3Q1EQ18Q2OQ1EQ18Q2VQ1EQ18Q1]f6O1Q1EQ18Q1]f5O1Q2eO3O3O3O3O3S2iO3O3O3O3O3O3O2Q2dg00_SS2jQ18f4Q1`Q1aO4O6Q2cQ2jQ18Q1]f5O1Q2WQ1aO4O6Q2YQ2jQ18Q1]f6O1Q2XQ1aO4O6Q2bQ2jQ18Q2NQ2OQ2ZO4O6Q2aQ2jQ18Q2EQ2PQ2ZO4O6Q2_Q2jQ18Q1LQ2QQ2ZO4O6Q2]Q2jQ18Q2MQ2RQ2ZO4O6Q2\Q2jQ18Q1LQ2SQ2ZO4O6Q2[Q2jQ18Q2KQ2TQ2ZO4O6Q1EQ18Q1EQ18Q2IQ2UO3Q2ZO3Q2jQ18Q2IQ2UQ2ZO4O6Q1HQ15Q18Q1FQ1yO4S2kg00`1Q1yO1O6Q1FQ2HO1S2lg00a[Q2HO1O6Q1HQ2?Q18Q2?Q1EQ18Q1FQ2@O1Q1FQ2AO1O3pB0126Q2DO4g00c@Q2DO1O6Q1@Q19Q1EQ18Q1EQ18Q2lQ1EQ18Q2kQ1EQ18Q1LQ1EQ18Q2MQ1EQ18Q1LQ1EQ18Q1Nf;f:f9f3f2f1Q21Q2<O8Q2PO3O3O3O3O3O3Q2ZO3Q1EQ18Q2fQ1EQ18Q2gQ1EQ18Q1iQ1EQ18Q2hQ1EQ18Q1iQ1EQ18Q1fQ1lf;f:f9f8f7f6f5f4f3f2f1O;O1Q2iO3O3O3O3O3O3S2mO3eQ1Qf7f4O2S2ng00e1f7f6f5f4O4O6Q1Of8Q1Pf;O1f6f5O4S2og00fcf8Q1Pf;O1f6f5O4O6Q1@Q19Q1EQ18Q1EQ18Q2lQ1EQ18Q2kQ1EQ18Q1LQ1EQ18Q2MQ1EQ18Q1LQ1EQ18Q1Nf;f:f9f3f2f1Q2oQ2nO8Q2PO3O3O3O3O3O3Q2ZO3Q2mO3eQ1CQ1}f5O2S2pg00hUS2qf5Q1|O2O6Q1@Q19Q1AQ1BQ15Q19Q2pQ1EQ18Q1EQ18Q1FQ1GQ19f8O2O1Q1EQ18Q1HQ15Q18Q1FQ1uQ1vQ15Q1wQ1xQ1=f9f8f7f6O4f8O2O4O4Q1EQ18Q1LQ1EQ18Q1MQ1EQ18Q1LQ1EQ18Q1Nf=f<f;f5f4f3Q1Of:Q1Pf=O1f8f7O4Q1Qf9f6O2O8Q1EQ18Q1RQ18Q1SQ1TQ1WQ1XQ1Yf8f7O2Q1VO2O2O3Q1ZQ1[f2O1O1O3O3O3O3O3O3O3Q1EQ18Q1RQ18Q1SQ1\Q1Pf=O1f:f9f8f7f6O6O3Q1EQ18Q1EQ18Q1]f8O1Q1EQ18Q1]f7O1Q1EQ18f6Q1`O3O3O3Q1aO3O3O3n2001120000121121122Q2mO3eQ1CQ1?f6O2Q2qf6Q1>O2O6g00jFf7f6f5f4O4S2rg00kKf7f6f5f4O4O6Q1@Q19Q1AQ1BQ15Q19Q1CQ2rf6O2Q1AQ1BQ15Q19Q1DQ1EQ18Q1EQ18Q1FQ1GQ19f:O2O1Q1EQ18Q1IQ1EQ18Q1LQ1EQ18Q1MQ1EQ18Q1LQ1EQ18Q1Nf?f>f=f7f6f5Q1Of<Q1Pf?O1f:f9O4Q1Qf;f8O2O8Q1EQ18Q1RQ18Q1SQ1TQ1WQ1XQ1Yf:f9O2Q1VO2O2O3Q1ZQ1[f4O1O1O3O3O3O3O3O3O3Q1EQ18Q1RQ18Q1SQ1\Q1Pf?O1f<f;f:f9f8O6O3Q1EQ18Q1EQ18Q1]f:O1Q1EQ18Q1]f9O1Q1EQ18f8Q1`O3O3O3Q1aO3O3O3n2001120000121121122n2001120000121123124Q2mO3eQ1@Q19g00m@f;f:f9f8f7f6f5f4f3f2f1f0O<Q2mO3ei284drawpB0128i292hwpB0129i2:3gidpB012:i2;3uidpB012;i2<6execfnpB012<i2=4envppB012=i2>4argvpB012>i2?3toppB012?i2@2sppB012@i2A5entrypB012Ai2B2phpB012Bi2C2lapB012Co").
Qed.

Lemma length_bsb : forall la ph entry (sp top : word) argv envp execfn (uid gid hw : word) draw,
  Z.of_nat (length (build_stack_bytes la ph entry sp top argv envp execfn uid gid hw draw))
  = (head_len (la_rseq la) argv envp + Z.of_nat (block_pad_len (la_rseq la) sp top argv envp execfn)
     + lsb argv envp execfn + 8)%Z.
Proof. intros. rewrite length_build_stack_bytes. unfold head_len, lsb. lia. Qed.

Lemma pad_len_eq : forall rseq (sp top : word) argv envp execfn,
  geom_ok rseq sp top argv envp execfn ->
  Z.of_nat (block_pad_len rseq sp top argv envp execfn)
  = (bv_unsigned top - 8 - lsb argv envp execfn - bv_unsigned sp - head_len rseq argv envp)%Z.
Proof.
  intros rseq sp top argv envp execfn G. unfold geom_ok in G. unfold block_pad_len. unfold lsb, head_len in *.
  rewrite Z2Nat.id by lia. lia.
Qed.

Lemma head_len_eq : forall rseq argv envp,
  head_len rseq argv envp
  = (8 * (argc argv + envc envp + 3) + 16 * Z.of_nat (auxv_count rseq) + Z.of_nat (gap_len argv envp) + 16)%Z.
Proof.
  intros. unfold head_len, block_head_size, gap_len, block_items, auxv_size, argc, envc. cbv zeta.
  remember ((length argv + length envp + 3) mod 2)%nat as q. lia.
Qed.

Lemma head_len_ge : forall rseq argv envp,
  (8 * (argc argv + envc envp + 3) + Z.of_nat (auxv_size rseq) + 16 <= head_len rseq argv envp)%Z.
Proof.
  intros. rewrite head_len_eq. unfold gap_len, auxv_size.
  pose proof (Nat.mod_upper_bound (block_items argv envp) 2 ltac:(lia)). lia.
Qed.

Lemma auxv_words_length : forall la ph entry sp top argv envp execfn uid gid hw,
  length (auxv_words la ph entry sp top argv envp execfn uid gid hw) = (2 * auxv_count (la_rseq la))%nat.
Proof. intros. unfold auxv_words, auxv_entries. destruct (la_rseq la); reflexivity. Qed.

Lemma argv_ptrs_length : forall top argv envp execfn, length (argv_ptrs top argv envp execfn) = length argv.
Proof. intros. unfold argv_ptrs. rewrite map_length. apply str_ptrs_length. Qed.
Lemma envp_ptrs_length : forall top argv envp execfn, length (envp_ptrs top argv envp execfn) = length envp.
Proof. intros. unfold envp_ptrs. rewrite map_length. apply str_ptrs_length. Qed.

Lemma img_length : forall la ph entry (sp top : word) argv envp execfn (uid gid hw : word) draw,
  geom_ok (la_rseq la) sp top argv envp execfn ->
  Z.of_nat (length (build_stack_bytes la ph entry sp top argv envp execfn uid gid hw draw))
  = (bv_unsigned top - bv_unsigned sp)%Z.
Proof. intros la ph entry sp top argv envp execfn uid gid hw draw G. rewrite length_bsb, (pad_len_eq _ _ _ _ _ _ G). lia. Qed.

Lemma str_base_ge : forall rseq (sp top : word) argv envp execfn,
  geom_ok rseq sp top argv envp execfn ->
  (bv_unsigned sp + head_len rseq argv envp <= str_base top argv envp execfn)%Z.
Proof. intros rseq sp top argv envp execfn G. unfold geom_ok in G. unfold str_base. lia. Qed.

Lemma envp_ptrs_nz : forall rseq (sp top : word) argv envp execfn,
  geom_ok rseq sp top argv envp execfn ->
  Forall (fun w : word => bv_unsigned w <> 0%Z) (envp_ptrs top argv envp execfn).
Proof.
  intros rseq sp top argv envp execfn G.
  apply Forall_forall. intros w Hw. apply In_nth_error in Hw. destruct Hw as [i Hi].
  unfold envp_ptrs in Hi. rewrite nth_error_map in Hi.
  destruct (nth_error (str_ptrs (env_base top argv envp execfn) envp) i) as [q|] eqn:E; [|discriminate].
  cbn in Hi. injection Hi as <-.
  apply str_ptrs_bounds in E.
  pose proof (str_base_ge _ _ _ _ _ _ G) as SB. pose proof (head_len_ge rseq argv envp) as HG.
  pose proof (lsb_eq argv envp execfn) as LE. pose proof (total_arg_bytes_nonneg argv) as TA.
  pose proof (bv_unsigned_in_range 64 top) as RT. unfold bv_modulus in RT. cbn in RT.
  pose proof (bv_unsigned_in_range 64 sp) as RS. unfold bv_modulus in RS. cbn in RS.
  unfold env_base, str_base, argc, envc in *.
  rewrite unsigned_lit by lia. lia.
Qed.

Section Pieces.
  Variables (la : LaunchAuxv) (ph : PhdrInfo) (entry sp top : word) (argv envp : list (list byte))
            (execfn : list byte) (uid gid hw : word) (draw : EntryDraw) (m : word -> option byte).
  Notation img := (build_stack_bytes la ph entry sp top argv envp execfn uid gid hw draw).
  Notation usp := (bv_unsigned sp).
  Notation AP := (argv_ptrs top argv envp execfn).
  Notation EP := (envp_ptrs top argv envp execfn).
  Notation AW := (auxv_words la ph entry sp top argv envp execfn uid gid hw).
  Hypothesis IMG : bytes_at segs m usp img.
  Hypothesis GEOM : geom_ok (la_rseq la) sp top argv envp execfn.

  Lemma img_pieces :
    bytes_at segs m usp (le8 (Z_to_bv 64 (argc argv))) /\
    bytes_at segs m (usp + 8) (u64s (AP ++ [Z_to_bv 64 0])) /\
    bytes_at segs m (envp_addr sp argv) (u64s EP ++ le8 (Z_to_bv 64 0) ++ u64s AW) /\
    bytes_at segs m (auxv_addr sp argv envp) (u64s AW) /\
    bytes_at segs m (rnd_addr (la_rseq la) sp argv envp) (at_random_bytes (ed_random draw)) /\
    bytes_at segs m (str_base top argv envp execfn) (flatten_strings argv) /\
    bytes_at segs m (env_base top argv envp execfn) (flatten_strings envp) /\
    bytes_at segs m (xfn_base top argv envp execfn) (execfn ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 8).
  Proof.
    pose proof IMG as B. rewrite build_stack_bytes_eq in B.
    pose proof (flatten_strings_length argv) as L1. pose proof (flatten_strings_length envp) as L2.
    pose proof (pad_len_eq _ _ _ _ _ _ GEOM) as PL.
    pose proof (head_len_eq (la_rseq la) argv envp) as HL.
    pose proof (auxv_words_length la ph entry sp top argv envp execfn uid gid hw) as AL.
    apply bytes_at_app in B. destruct B as [B0 B]. rewrite length_le8 in B.
    apply bytes_at_app in B. destruct B as [B1 B]. rewrite u64s_length, argv_ptrs_length in B.
    apply bytes_at_app in B. destruct B as [B2 B]. rewrite length_le8 in B.
    apply bytes_at_app in B. destruct B as [B3 B]. rewrite u64s_length, envp_ptrs_length in B.
    apply bytes_at_app in B. destruct B as [B4 B]. rewrite length_le8 in B.
    apply bytes_at_app in B. destruct B as [B5 B]. rewrite u64s_length, AL in B.
    apply bytes_at_app in B. destruct B as [B6 B]. rewrite repeat_length in B.
    apply bytes_at_app in B. destruct B as [B7 B]. rewrite length_at_random_bytes in B.
    apply bytes_at_app in B. destruct B as [B8 B]. rewrite repeat_length in B.
    apply bytes_at_app in B. destruct B as [B9 B].
    apply bytes_at_app in B. destruct B as [B10 B].
    unfold envp_addr, auxv_addr, rnd_addr, xfn_base, env_base, str_base, argc, envc in *.
    repeat match goal with |- _ /\ _ => split end.
    - exact B0.
    - rewrite u64s_app. cbn [u64s]. rewrite app_nil_r. apply (proj2 (bytes_at_app segs m _ _ _)). split; [exact B1|].
      rewrite u64s_length, argv_ptrs_length. apply (bytes_at_eqa _ _ _ _ B2). lia.
    - apply (proj2 (bytes_at_app segs m _ _ _)). split; [apply (bytes_at_eqa _ _ _ _ B3); lia|].
      rewrite u64s_length, envp_ptrs_length. apply (proj2 (bytes_at_app segs m _ _ _)).
      split; [apply (bytes_at_eqa _ _ _ _ B4); lia|].
      rewrite length_le8. apply (bytes_at_eqa _ _ _ _ B5). lia.
    - apply (bytes_at_eqa _ _ _ _ B5). lia.
    - apply (bytes_at_eqa _ _ _ _ B7). lia.
    - apply (bytes_at_eqa _ _ _ _ B9). lia.
    - apply (bytes_at_eqa _ _ _ _ B10). lia.
    - apply (bytes_at_eqa _ _ _ _ B). lia.
  Qed.

  Lemma img_argv_string : forall i s, nth_error argv i = Some s ->
    exists p, nth_error AP i = Some (Z_to_bv 64 p) /\ (str_base top argv envp execfn <= p)%Z /\
      (p + Z.of_nat (length s) + 1 <= env_base top argv envp execfn)%Z /\ bytes_at segs m p (s ++ [Z_to_bv 8 0]).
  Proof.
    intros i s Hn. destruct (str_ptrs_nth argv (str_base top argv envp execfn) i s Hn) as (off & Hp & Ho & Ht & Hf).
    exists (str_base top argv envp execfn + off)%Z. split. { unfold argv_ptrs. rewrite nth_error_map, Hp. reflexivity. }
    split; [lia|]. split. { unfold env_base. lia. }
    destruct img_pieces as (_ & _ & _ & _ & _ & B6 & _).
    pose proof (flatten_strings_length argv).
    pose proof (bytes_at_slice m (str_base top argv envp execfn) (flatten_strings argv) (Z.to_nat off) (length s + 1) B6 ltac:(lia)) as B.
    rewrite Hf in B. replace (str_base top argv envp execfn + Z.of_nat (Z.to_nat off))%Z with (str_base top argv envp execfn + off)%Z in B by lia.
    exact B.
  Qed.

  Lemma img_argv_cstring : forall i s, nth_error argv i = Some s ->
    exists p slack, nth_error AP i = Some (Z_to_bv 64 p) /\ (str_base top argv envp execfn <= p)%Z /\
      (p + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= usp + Z.of_nat (length img))%Z /\
      bytes_at segs m p (s ++ Z_to_bv 8 0 :: slack) /\
      ((- (p + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack))%Z.
  Proof.
    ltac2:(KReplay.run1 (kr_t_InitMem ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g00nFS10g004<S11g0021S12g002TS13g0032S14Q14Q14g003WS15O1O1S16O1S17O1S18O1S19O1S1:g008JS1;g00neS1<Q1:O1g00oGS1=Q1:p,4argvf1O3g00oeS1>Q1:f0O2O3g010Gp,4argvg006`p,3topp,4argvp,4envpp,6execfnO4S1?f2f1f0O5g0125S1@g00UmS1AQ1Ag012OS1BQ1;Q1<Q1AO1Q1=Q1Ag00VKQ1?p,4argvO2S1Cf3O3Q1>Q1Ag00X5S1DQ1?f0O2O2S1EO3Q1Bg012jS1Fg00<oS1Gf0O2S1HQ1BQ1FQ1DQ1Df0g013FS1Ig013fS1JQ19f2O2S1KO1O2g014FS1LQ15O1O2g00XRS1Mp,4argvO1O2Q1;Q1:g014dS1NQ19g015CS1OQ1Kg00BBS1Pg00BaS1QO1O2g015ZS1RQ19g0168S1Sf0O1g00GgS1Tp,4argvO1O3S1UO3g00:ES1VQ19f2g00HkS1WQ19g006:S1XQ18Q1GO2S1Yg00IKS1ZQ19O1O3S1[O3O3O2O2O2i203offpB0120O2Q1@Q1AQ1AQ1BQ1;Q1<Q1AO1Q1=Q1AQ1Cf4O3Q1EO3Q1BQ1HQ1BQ1FQ1DQ1Df0Q1IQ1JQ19f3O2S1\O1O2Q1LQ15O1O2Q1Mp,4argvO1O2Q1;Q1:Q1NQ19Q1OQ1\Q1PQ1QO1O2Q1UO3Q1VQ19f3Q1[O3O3O2O2O2pB0120Q1@Q1AQ1AQ1@Q1:Q1:Q1BQ1;Q1<Q12Q13Q14Q14Q14Q17O1S1]O1O1O1S1^O1S1_O1S1`Q1=Q1_g00NFp,3topp,4argvp,4envpp,6execfnO4S1af6O3Q1>Q1_Q1XQ1^f1O2O2S1bO3Q1BQ1FQ1?f1O2S1cQ1BQ1FQ1DQ1DQ1Df1Q1IQ1JQ19f5O2S1dO1S1eO2Q1LQ15O1O2S1fQ1IQ1JQ19f0O2O1S1gO2Q1Dg016XS1hQ1^p,2spO2S1iQ1IQ1JQ19g00m@p,2lap,2php,5entryp,2spp,3topp,4argvp,4envpp,6execfnp,3uidp,3gidp,2hwp,4drawO<S1jO2S1kO1S1lO2S1mO2Q1Bg017BS1np,4segsp,1mf1Q1VQ19f5Q1WQ19Q1Yf0O3S1oO3O4Q1Fg018aS1pg019AS1qQ1fO1Q1LQ17O1S1rO2Q1gO2O2O2O2O2i215slackpB0121O2i221ppB0122O2f0Q1AQ1BQ1;Q1<Q1AO1Q1=Q1AQ1Cf6O3Q1EO3Q1BQ1HQ1BQ1FQ1DQ1Df0Q1eO2Q1LQ15O1O2Q1Mp,4argvO1O2Q1;Q1:Q1NQ19Q1OQ1dQ1PQ1QO1O2Q1UO3Q1VQ19f5Q1[O3O3O2O2O2Q1BQ1;Q1<Q1AO1Q1=Q1AQ1Cf7O3Q1>Q1AQ1DQ1?f1O2O2O3Q1BQ1FQ1Gf1O2S1sQ1BQ1FQ1DQ1Df1Q1IQ1JQ19f6O2S1tO1O2Q1LQ15O1O2Q1Mp,4argvO1O2Q1;Q1:Q1NQ19Q1OQ1tQ1PQ1QO1O2Q1RQ19Q1Sf1O1Q1Tp,4argvO1O3O3Q1VQ19f6Q1[O3O3O2O2Q1@Q1AQ1AQ1@Q1:Q1:Q1BQ1;Q1`Q1=Q1_Q1af:O3Q1bO3Q1BQ1cQ1BQ1FQ1DQ1DQ1Df1Q1IQ1JQ19f9O2S1uO1S1vO2Q1LQ15O1O2S1wQ1gO2Q1mO2Q1BQ1np,4segsp,1mf1Q1VQ19f9Q1oO3O4Q1FQ1pQ1qQ1wO1Q1rO2Q1gO2O2O2O2O2pB0121O2pB0122O2f0Q1;Q1<Q1AO1Q1=Q1AQ1Cf9O3Q1>Q1AQ1DQ1?f3O2O2O3Q1BQ1FQ1Gf4O2Q1BQ1FQ1DQ1Df4Q1vO2Q1LQ15O1O2Q1Mp,4argvO1O2Q1;Q1:Q1NQ19Q1OQ1uQ1PQ1QO1O2Q1RQ19Q1Sf4O1Q1Tp,4argvO1O3O3Q1VQ19f9Q1[O3O3O2O2Q1BQ1FQ1Gf5O2Q1BQ1FQ1DQ1Df5Q1IQ1JQ19f:O2S1xO1O2Q1LQ15O1O2Q1Mp,4argvO1O2Q1;Q1:Q1NQ19Q1OQ1xQ1PQ1QO1O2Q1RQ19Q1Sf5O1Q1Tp,4argvO1O3O3Q1VQ19f:Q1[O3O3O2Q1@Q1AQ1AQ1@Q1:Q1:Q1BQ1;Q1`Q1=Q1_Q1af>O3Q1bO3Q1BQ1cQ1BQ1FQ1DQ1DQ1Df1Q1IQ1JQ19f=O2S1yO1S1zO2Q1LQ15O1O2S1{Q1gO2Q1mO2Q1BQ1np,4segsp,1mf1Q1VQ19f=Q1oO3O4Q1FQ1pQ1qQ1{O1Q1rO2Q1gO2O2O2O2O2pB0121O2pB0122O2f0Q1FQ1Gf7O2S1|Q1BQ1FQ1DQ1Df8Q1zO2Q1LQ15O1O2Q1Mp,4argvO1O2Q1;Q1:Q1NQ19Q1OQ1yQ1PQ1QO1O2Q1RQ19Q1Sf8O1Q1Tp,4argvO1O3O3Q1VQ19f=Q1[O3O3O2Q1BQ1FQ1DQ1Df9Q1IQ1JQ19f>O2S1}O1O2Q1LQ15O1O2Q1Mp,4argvO1O2Q1;Q1:Q1NQ19Q1OQ1}Q1PQ1QO1O2Q1RQ19Q1Sf9O1Q1Tp,4argvO1O3O3Q1VQ19f>Q1[O3O3Q1@Q1AQ1AQ1@Q1:Q1:Q1BQ1;Q1`Q1=Q1_Q1afBO3Q1bO3Q1BQ1cQ1BQ1FQ1DQ1DQ1Df1Q1IQ1JQ19fAO2S1~O1O2Q1LQ15O1O2S20Q1gO2Q1mO2Q1BQ1np,4segsp,1mf1Q1VQ19fAQ1oO3O4Q1FQ1pQ1qQ20O1Q1rO2Q1gO2O2O2O2O2pB0121O2pB0122O2f0Q1FQ1DQ1Df;Q1IQ1JQ19f@O2O1O2Q1LQ15O1O2Q1Mp,4argvO1O2Q1;Q1:Q1NQ19Q1OQ1~Q1PQ1QO1O2Q1RQ19Q1Sf<O1Q1Tp,4argvO1O3O3Q1VQ19fAQ1[O3O3g019^p,2lap,2php,5entryp,2spp,3topp,4argvp,4envpp,6execfnp,3uidp,3gidp,2hwp,4drawp,4GEOMO=Q1;Q1AQ1lg01;JS21Q1hQ1^p,3topO2S22Q1iO2O3g01;gp,4argvO1Q1;Q1AQ1IQ1JQ19Q1Tp,4argvO1O2S23O1S24Q1Mp,4argvO1O3g01=_p,4argvp,4envpp,6execfnO3Q1;Q1Ag01?Gp,4argvp,4envpp,6execfnO3S25Q1DQ1DQ1DQ1Mp,4argvO1Q1Mp,4envpO1O2Q1IQ1JQ19p,6execfnO2S26O1S27O2Q1LQ15O1O2O3g01@lg00?NS28p,2laO1p,2spp,3topp,4argvp,4envpp,6execfnp,4GEOMO7Q1FQ1DQ1ig01BYQ28p,2laO1p,4argvp,4envpO3S29O2Q1?O2g01DCQ28p,2laO1p,4argvp,4envpO3Q1FQ1DQ1Dg01F0S2:Q1rQ1DQ1Dg00KES2;p,4argvO1g01FMp,4envpO1O2Q1Lg01H3S2<Q15O1O1S2=O2O2Q1Ig01HXQ28p,2laO1O1S2>O1S2?O2Q1LQ1]O1S2@O2Q29O2g01IVp,4envpO1Q1FQ1GQ1Mp,4envpO1O2Q1DQ1?fCO2Q1AQ1DQ1Df0Q1IQ1JQ19fIO2O1O2Q1LQ15O1O2Q1AQ1pQ1qf0O1Q1rO2Q1Ag01KNS2AQ1qf1O1Q1rg00_9S2BQ1AQ1DQ1Df2Q1IQ1JQ19fKO2O1O2Q1LQ15O1O2S2CO2Q1;Q1Af1Q2CO3S2DeQ2DQ2BQ1AQ1DQ1?fGO2S2EO2Q1;Q1Af3Q2EO3S2FeQ2Fg01L5S2GQ23O1S2HQ1FQ1GQ24O2S2IQ2GQ26O1S2JQ1FQ1GQ27O2S2KQ2GQ2>O1S2LQ1FQ1GQ2?O2S2MQ2GQ1JQ1:p,4argvO2S2NO1S2OQ1FQ1GQ1IQ2NO1S2PO2S2QQ2GQ1JQ1:p,4envpO2S2RO1S2SQ1FQ1GQ1IQ2RO1S2TO2S2UQ2GQ1JQ19fRO2S2VO1Q1FQ1GQ1IQ2VO1O2Q2GQ1kO1S2WQ1FQ1GQ1lO2S2XQ1Zg01LZS2YO1Q11Q2YO1g01MFS2ZQ1AO1g01MdS2[Q1AO1g01NBS2\g01NfS2]Q1AO1g01OQS2^g01P0S2_Q2_g01PPS2`g01Q0S2aQ1Ag01Q[S2bQ1AQ1GO2S2cg01R>S2dQ2bQ1AQ1rO2S2eO4g01ReS2fO7g01SEQ2]Q1AO1Q2`O2S2gg01Sgf0f2Q2Bg01TYS2hg01U9S2iO2Q1;Q2hg01UYf0f2O2Q2iO3dg01VEQ1AQ1Gf1O3O4S2ji234__ffpB2123i248__varmappB2124i255__witpB2125g01VdS2kQ1GQ1rO2S2lf0i267__arithpB2126i275cstr5pB2127i285cstr4pB2128i295cstr3pB2129i2:5cstr2pB212:i2;5cstr1pB212;i2<5cstr0pB212<i2=4cstrpB212=i2>5heq_ppB212>i2?5heq_epB212?O3Q1BQ1HQ2kf0Q1rO2O2g01W@S2mQ1FQ1iQ1DQ21Q21Q22Q1rO2Q25O2S2nfGO2S2oO2Q1FQ1DQ1DQ1DQ2oQ1IQ1JQ19fLO2O1S2pO2Q1LQ15O1O2S2qQ1pQ1qQ2qO1Q1rO2O2Q1mO2Q2HQ2IQ2JQ2KQ2LQ2MQ2OQ2QQ2SQ2UQ2GQ1JQ19fQO2S2rO1S2sQ1FQ1GQ1IQ2rO1S2tO2S2uQ2WQ2Xg01W[S2vQ1qQ1DQ1DQ1DQ2nfNO2Q1IQ1JQ19fSO2O1O2Q1LQ15O1O2O1S2wQ1rO2S2xQ1FQ1GQ2wO2Q1FQ1GQ1rO2S2yQ1FQ1GQ1pQ1qQ1DQ1DQ1DQ2nfPO2Q1IQ1JQ19fUO2S2zO1S2{O2Q1LQ15O1O2O1Q1rO2S2|O2S2}pB1000pB1000S2~Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1WQ2Yg01XLS30g01Y8S31Q1Ag01YaS32Q1Ag01ZJQ1AQ1rO2S33g01[3S34Q1AQ1PQ1PQ1PQ1PQ1PQ1PQ1QO1O1S35O1S36O1S37O1S38O1S39O2S3:O3S3;Q31Q1AQ32Q1AQ33Q34Q1AQ38O2S3<O3Q31Q1AQ34Q1AQ37O2S3=Q31Q1AQ34Q1AQ36O2S3>Q31Q1AQ34Q1AQ35O2S3?Q31Q1AQ34Q1AQ1PQ1QO1O2S3@Q34Q1AQ1QO2S3AO3S3BO3S3CO3S3DO3S3EO3O3g01[\S3FO2Q1ZQ2YO1O3Q11Q2YO1g01\HS3GQ1AQ3GQ1AQ3GQ1AQ2ZQ1AO1f4g01\fS3HQ1Af6O2S3IO4f2Q3GQ1AQ2ZQ1AO1f8Q3HQ1Af8O2S3JO4O4f1Q3GQ1AQ3GQ1AQ2ZQ1AO1f8Q3HQ1Af7O2S3KO4f3Q3GQ1AQ3HQ1Af5O2S3Lf8Q2ZQ1AO1O4O4O4Q2[Q1AO1g01]DS3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cg01]hS3Ng01^OS3OQ1AQ2<Q14Q2<Q15O1O1S3PO1O2S3QO4Q2fO7g01_2S3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ3NQ3OQ1AQ14Q3PO1S3SO2S3TO4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ3NQ3OQ1AQ14Q2<Q2<Q15O1O1S3UO1O2S3VO4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1Ag01_TS3WQ1AQ3WQ1Ag01`7S3XQ1AQ2eQ3WQ1AQ3WQ1AQ3TQ3QO3Q2bQ1AQ2=O2S3YO3O3Q3VO3Q2bQ1AQ2@O2S3ZO3Q3NQ3OQ1AQ2<Q2<Q14Q15O1O1S3[O1S3\O2S3]O4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3WQ1AQ3OQ1AQ15O2S3^Q3]O3Q3Ng01`ZS3_Q1AQ3_Q1AQ3OQ1AQ14Q15O1O2S3`Q2eO3Q3OQ1AQ2<Q15O1O2S3aO3S3bO4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ3NQ3OQ1AQ16O2S3cO4Q2fO7S3dQ3RQ2_O1Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3^Q3NQ3WQ1AQ3bQ3cO3O4Q2fO7O8O8O8O8O8O8Q2gQ2jpB2123pB2124pB2125i2@4__x1pB012@i2A4__x2pB012Ai2B4__x3pB012Bi2C4__x4pB012Ci2D4__x5pB012Di2E4__x6pB012Ei2F4__x7pB012Fi2G4__x8pB012GQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1FQ1Gf6O2S3eQ3eQ1FQ1Gf9O2S3fQ1FQ1DQ1DQ2:Q1rQ1DQ1Df8f9O2S3gQ2=O2O2f:O2Q2@O2f7O2Q1FQ1Df4f8O2Q21Q21f5Q1rO2f6O2O2Q1FQ1Gf8O2Q1Ff6Q1DQ21Q21f7Q1rO2f8O2f9O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB112@pB112ApB112BpB112CpB112DpB112EpB112FpB112Gf0Q2?Q2TQ2PQ29fPQ25Q22Q1if4f5f6f>f?fHO>pB2126i2H6__sat6pB212HpB2127pB2128pB2129pB212:pB212;pB212<pB212=Q2HQ2IQ2JQ2KQ2LQ2MQ2OQ2QQ2SQ2UQ2sQ2uQ2WQ2XQ2xQ2~p-0Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1WQ2YQ30Q31Q1AQ3:Q31Q1AQ3<Q31Q1AQ3=Q31Q1Ag01a=S3hQ1Ag01afQ1Ag01bGQ15O1O2S3iQ3>O3S3jQ31Q1AQ3hQ1AQ3iQ3?O3S3kQ3BO3O3O3O3O3Q3FO2Q1ZQ2YO1O3Q11Q2YO1Q3GQ1AQ3GQ1AQ3GQ1AQ3Jf4Q2ZQ1AO1O4f2Q3GQ1AQ3HQ1Af9O2S3lf6Q2ZQ1AO1O4O4f1Q3GQ1AQ3Lf3Q3GQ1AQ3HQ1Af:O2S3mf7Q2ZQ1AO1O4O4O4Q2[Q1AO1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ3NQ3]O4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`g01beS3nQ2]Q1AO1Q2^Q2_Q2_Q2`g01cIS3oQ2]Q1AO1Q2^Q2_Q2_Q2`f<O6S3pQ2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3OQ1AQ3[O2S3qQ2dQ2eO4Q2fO7O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ3NQ3OQ1AQ14Q3[O1S3rO2S3sO4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3`g01cmS3tQ3WQ1AQ3WQ1AQ3WQ1AQ3OQ1AQ17O2S3uQ3sO3Q3]O3Q2bQ1AQ1LQ15O1O2S3vO3O4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3OQ1AQ3UO2S3wQ3tQ3_Q1AQ3^Q3OQ1AQ3PO2S3xO3O4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3WQ1AQ3WQ1AQ3aQ3cO3S3yQ3vO3Q3NQ3uO4Q2fO7Q3RQ2_O1Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3WQ1AQ3WQ1AQ3WQ1AQ3WQ1AQ3_Q1AQ3_Q1AQ3^Q2eO3Q3`O3Q3aO3Q3cO3Q3vO3Q3qO3Q3NQ3WQ1AQ3xQ3wO3O4Q2fO7O8O8O8O8O8O8Q2gQ2jpB2123pB2124pB2125pB012@pB012ApB012BpB012CpB012DpB012EpB012FpB012Gi2I4__x9pB012Ii2J5__x10pB012Ji2K4__p1pB012Kp-0Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ3fQ1Bf;Q2kf5Q1rO2O2Q1FQ1Gf:O2S3zQ1;Q1Af4Q1DQ1DQ1Df:f;O2f<O2Q1LQ15O1O2O3Q1;Q1Af:Q21f4f9O2O3Q1FQ1DQ1Df7f8O2Q1LQ15O1O2f<O2Q1FQ1DQ1DQ1DQ1DQ21Q21f6Q1rO2f7O2f8O2f9O2Q1LQ15O1O2f:O2Q1Df;f<O2S3{O2pB1000pB1000pB1000pB1000pB1000pB1000pB112@pB112ApB112BpB112CpB112DpB112EpB112FpB112GpB112IpB112JpB112Kf0Q2}Q27Q1Mp,4envpO1Q1Mp,4argvO1Q1lQ1iQ2|Q2{fPQ25Q22f7f9f=f@fBfDOApB2126pB212HpB2127pB2128pB2129pB212:pB212;pB212<pB212=O4Q1BQ1FQ1iQ2EO2Q1FQ1DQ1DQ1DQ2EQ2pO2Q1LQ15O1O2S3|Q1pQ1qQ3|O1Q1rO2O2Q1mO2O2eQ1BQ1FQ1if3O2Q1FQ1Df2f1O2Q1mO2O2g01dTS3}Q1AQ1AQ1@Q1:Q1:Q1BQ1;Q1`Q1=Q1_Q1afPO3Q1bO3Q1BQ1cQ1BQ1FQ1DQ1DQ1Df1Q1IQ1JQ19fOO2O1S3~O2Q1LQ15O1O2S40Q1gO2Q1mO2Q1BQ1np,4segsp,1mf1Q1VQ19fOQ1oO3O4Q1FQ1pQ1qQ40O1Q1rO2Q1gO2O2O2O2O2pB0121O2pB0122f4Q3}Q1:Q1:Q1BQ1;Q1`Q1=Q1_Q1afOO3Q1>Q1_Q1XQ1^f5O2O2S41O3Q1BQ1FQ1?f5O2Q1BQ1FQ1DQ1DQ1Df5Q1IQ1JQ19fNO2O1S42O2Q1LQ15O1O2S43Q1gO2Q1mO2Q1BQ1np,4segsp,1mf5Q1VQ19fNQ1oO3O4Q1FQ1pQ1qQ43O1Q1rO2S44Q1gO2O2O2O2O2pB0121Q1NQ19Q1Sf2O1Q1RQ19Q1SQ21f3Q1iO2O1S45Q1jO3S46O3S47Q2mQ1;Q1`Q1=Q1_Q1afNO3Q1>Q1_Q1XQ1^f4O2O2S48O3S49Q1BQ1FQ1?f4O2S4:Q1BQ1FQ1DQ1DQ1Df4Q1IQ1JQ19fMO2O1O2Q1LQ15O1O2S4;Q1IQ1JQ19Q47O2S4<O1S4=O2Q1mO2Q1BQ1np,4segsp,1mf4Q1VQ19fMQ1WQ19Q1YQ47O3O3O4Q1FQ1pQ1qQ4;O1Q1rO2Q4=O2O2O2S4>O2g005\S4?Q1`g01dnS4@Q1AQ1_Q1XQ1^O1S4AQ1=Q1AQ1CfNO3S4BO4Q1`Q1;Q1`f0Q41O3i2L1opB012LQ4?Q1<Q1AO1Q1>Q1AQ1DQ1?fHO2O2Q1<Q1AO1Q1;Q1`Q4@Q1AQ1_Q4Af0O4Q41O3pB012LQ2BQ1`Q48O2Q4BfDO6Q1=Q1_g00UQQ1AQ1_Q4AQ1CO4fNO3g01eRQ1AQ1_Q4AfNQ1CO5O6Q49eQ2mQ4:Q4>Q2BQ1AQ1pQ1qf3O1Q1rO2S4CO2Q1;Q1Af2Q4CO3S4DeS4EQ4DQ2BQ1AQ1DQ1DQ1DQ1?fIO2Q42O2Q1LQ15O1O2S4FO2Q1;Q1Af4Q4FO3S4GeQ4GQ2HQ2IQ2JQ2KQ2LQ2MQ2OQ2QQ2SQ2UQ2GQ1JQ19fTO2S4HO1Q1FQ1GQ1IQ4HO1O2Q2WQ2XQ2vQ1qf<O1Q1rO2Q1FQ1GQ1qf<O1O2Q2yQ1FQ1GQ1pQ1qf>O1Q1rO2O2pB1000pB1000Q1AQ1AQ1ZQ2YO1Q11Q2YO1Q3GQ1AQ3HQ1Af2O2S4If1Q2ZQ1AO1O4Q2[Q1AO1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ3NQ3`O4Q2fO7S4JQ3RQ2_O1Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3^Q3NQ3WQ1AQ3^Q3`O3S4KO4Q2fO7O8Q2gQ2jpB2123pB2124pB2125pB012@pB012AQ1AQ1AQ1sQ1Ff1Q1Df1f2O2S4LO2pB1000pB112@pB112Af0fSQ1?fKO3pB2126pB212HpB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212?i2M5heq_kpB212MQ4?Q10g01f4S4MQ1Sf2O1Q1JQ19Q46O2S4NO2Q10Q1;Q10f0Q1Sf3O1O3i2N1npB012NQ4?Q10g01fKS4OQ1kQ45O2Q10Q1;Q10Q4MQ1Sf3O1f0O2Q1Sf3O1O3pB012NQ4EQ4DQ2BQ1AQ43O2Q1;Q1Af4Q43O3S4PeQ4PQ2BQ1AQ1DQ1?fJO2S4QO2Q1;Q1Af6Q4QO3S4ReQ4Rg01fbS4SQ1;Q10Q4MQ1Sf5O1Q4OQ1kQ1SQ21f6Q1iO2S4TO1S4UO2S4VO2S4WQ1Sf5O1O3Q1;Q1Ag01gMS4Xg01gjS4YQ1Gf5O2S4ZQ4YQ1GQ21Q1lQ4YQ1GQ4TO2S4[O2O2S4\O2S4]Q4ZO3g01hGS4^Q10Q1AQ1;Q10O1Q1IQ1;Q1AO1Q10Q10g01hlQ1;Q1AQ1If1O1Q1If0O1O3Q1;Q10f1f0O3g01iIf1f0O2O3i2O1ypB012Oi2P1xpB012PS4_Q4WQ4]g01ilS4`Q10Q10Q10Q1AQ1AQ1Ag01jRQ1IQ1IQ1IQ4Xg01k2Q1Sf5O1Q4Zg01kUS4aQ1AQ10Q1AQ1AQ1SQ1Af0pB012PQ1IQ1AQ4YQ1Gf0O2pB012PS4bg01l:S4cf5f5Q2BQ1Af5O2O<S4dQ4VQ4\Q4`Q10Q10Q10Q1AQ1AQ1Ag01lgQ1IQ1IQ1IQ1AQ1AQ4YQ1GQ21f1f0O2O2i2Q1mpB012QpB012Ng01mGQ1kQ1lQ2BQ1AQ1lO2S4eQ4UQ4[Q4aQ1AQ10Q1AQ1AQ1SQ1Af0pB012PQ1IQ4bQ4cQ4TQ4TQ2BQ1AQ4TO2O<OBOBQ1Sf5O1Q4ZQ4dO<Q2HQ2IQ2JQ2KQ2LQ2MQ2OQ2QQ2SQ2UQ2GQ2zO1Q1FQ1GQ2{O2Q2WQ2Xg01mnS4fQ1Gf<O2g01nPS4gQ1BQ2kQ1Gf<O2Q1;Q1AQ4YQ1Gf<O2S4hf<O3O2Q1BQ1Ff<Q1GO2Q1;Q1AQ4hQ1GO3O2O2Q4YQ1Gf=O2Q1AQ4fQ1GQ21f?Q1iO2S4iO2Q4gQ1BQ2kQ1GQ4iO2Q1;Q1AQ4YQ1GQ4iO2S4jQ4iO3O2Q1BQ1FQ4iQ1GO2Q1;Q1AQ4jQ1GO3O2O2Q4YQ1GQ21f@Q1iO2O2Q1AQ4fQ1GQ21Q1lf0O2S4kO2Q4gQ1BQ2kQ1GQ4kO2Q1;Q1AQ4YQ1GQ4kO2S4lQ4kO3O2Q1BQ1FQ4kQ1GO2Q1;Q1AQ4lQ1GO3O2O2Q4YQ1GQ21Q1lf1O2O2Q1Ag01njf4f0O2Q4gQ1BQ2kf4f0O2Q1;Q1AQ4Xf4f0O2S4mf4O3O2Q1BQ1Ff0f4O2Q1;Q1AQ4mf0O3O2O2Q4Xf5f1O2Q1AQ2vQ1qfEO1Q1rO2Q1FQ1GQ1qfEO1O2Q2yQ1FQ1GQ1pQ1qfGO1Q1rO2S4nO2pB1000pB1000p-0p-0p-0Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1WQ2YQ30Q31Q1AQ34Q1AQ1PQ1PQ1PQ1PQ1PQ1PQ1PQ1PQ39O1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO2S4wQ31Q1AQ34Q1AQ4sO2S4xQ31Q1AQ32Q1AQ33Q34Q1AQ4rO2S4yO3S4zQ31Q1AQ32Q1AQ33Q34Q1AQ4qO2S4{O3Q31Q1AQ34Q1AQ4pO2S4|Q31Q1AQ3hQ1AQ3iQ34Q1AQ4oO2S4}O3S4~Q31Q1AQ3hQ1AQ3iQ3:O3S50Q31Q1AQ3>Q31Q1AQ3?Q3@O3O3S51O3O3O3O3O3O3S52O3Q3FO2S53Q1WQ2YQ53Q1WQ2YQ30Q31Q1AQ34Q1AQ1PQ4vO1S54O2S55Q52O3Q3FO2S56Q1WQ2YQ56Q1WQ2YQ30Q31Q1AQ34Q1AQ1PQ54O1S57O2S58Q31Q1AQ4wQ31Q1AQ34Q1AQ4uO2S59Q3=O3O3O3Q3FO2S5:Q1WQ2YQ5:Q1WQ2YQ30Q31Q1AQ3hQ1AQ3iQ58O3S5;Q31Q1AQ3hQ1AQ3iQ4wO3S5<Q31Q1AQ34Q1AQ4tO2S5=Q3AO3O3S5>O3Q3FO2Q1WQ2YQ30Q31Q1AQ58Q31Q1AQ4wQ31Q1AQ3hQ1AQ3iQ5=O3Q3AO3O3O3Q3FO2Q1WQ2YQ30Q31Q1AQ34Q1AQ1PQ57O1S5?O2S5@Q31Q1AQ55Q31Q1AQ5<Q5=O3O3O3Q3FO2Q1WQ2YQ30Q31Q1AQ5;Q31Q1AQ55Q5>O3O3Q3FO2Q1WQ2YQ30Q31Q1AQ3hQ1AQ3iQ5@O3S5AQ31Q1AQ3hQ1AQ3iQ55O3Q31Q1AQ4wQ31Q1AQ5=Q31Q1AQ3=Q3AO3S5BO3O3O3O3Q3FO2Q1WQ2YQ30Q31Q1AQ34Q1AQ1PQ5?O1O2Q31Q1AQ5@Q3AO3O3Q3FO2Q1WQ2YQ56Q1WQ2YQ56Q1WQ2YQ53Q1WQ2YQ53Q1WQ2YQ53Q1WQ2YQ56Q1WQ2YQ30Q31Q1AQ5AQ3AO3Q3FO2Q1WQ2YQ30Q31Q1AQ5;Q3AO3Q3FO2S5CQ1WQ2YQ5CQ1WQ2YQ5:Q1WQ2YQ56Q1WQ2YQ53Q1ZQ2YO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q11Q2YO1Q3GQ1AQ3GQ1AQ3GQ1AQ3GQ1AQ3mf6Q2ZQ1AO1O4S5Df4Q3GQ1AQ3HQ1Af>O2S5EfAQ2ZQ1AO1O4O4f2Q3GQ1AQ3GQ1AQ3HQ1Af<O2S5FfAQ2ZQ1AO1O4f5Q3GQ1AQ3HQ1Af@O2f8Q2ZQ1AO1O4O4O4f1Q3GQ1AQ3GQ1AQ3GQ1AQ3HQ1Af;O2S5GfAQ2ZQ1AO1O4fAQ3GQ1AQ3HQ1Af?O2f7Q2ZQ1AO1O4S5HO4f3Q3GQ1AQ3GQ1AQ3HQ1Af=O2S5IfAQ2ZQ1AO1O4fAQ3GQ1AQ3HQ1AfAO2f9Q2ZQ1AO1O4O4O4O4Q2[Q1AO1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`g01oLS5JQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3`Q2dQ3OQ1AQ2<Q3\O1O2S5KO4Q2fO7Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3^Q3tQ3`O4Q2fO7S5LO7Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5KQ3NQ3`O4Q2fO7Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3^Q3tQ5KO4Q2fO7O7O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5JQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ2dQ3_Q1AQ3xQ3OQ1AQ14Q3\O1O2S5MO3S5NO4Q2fO7Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5KQ3tQ5NO4Q2fO7O7Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5NQ3NQ2cO4Q2fO7Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5KQ3tQ2cO4Q2fO7O7O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5JQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q3oQ2]Q1AO1Q2^Q2_Q2_Q2`fCO6S5OQ2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5MQ3tQ3_Q1AQ3OQ1AQ14Q3rO1O2S5PQ3uO3S5QO4Q2fO7O7Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5QQ3NQ2cO4Q2fO7Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5MQ3tQ2cO4Q2fO7O7O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5JQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ2dQ3OQ1AQ14Q2<Q16O1S5RO1O2S5SO4Q2fO7Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3`Q3tQ5SO4Q2fO7S5TO7S5UQ3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q3oQ2]Q1AO1Q2^Q2_Q2_Q2`fDO6Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3`Q3tQ2cO4Q2fO7S5VO7S5WO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q3dQ3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ3NQ3OQ1AQ1]O2S5XO4Q2fO7S5YQ3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ3NQ3OQ1AQ2<Q3UO1O2S5ZO4Q2fO7S5[Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ3NQ3OQ1AQ2<Q17O1O2S5\O4Q2fO7S5]Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3OQ1AQ2<Q5RO1O2S5^Q3tQ3WQ1AQ3VQ3aO3O4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5PQ3tQ3WQ1AQ3WQ1AQ5^Q3cO3Q3vO3S5_O4Q2fO7S5`Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5SQ3tQ3OQ1AQ2<Q3rO1O2S5aO4Q2fO7S5bQ3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q3oQ2]Q1AO1Q2^Q2_Q2_Q2`fEO6S5cQ2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3WQ1AQ5PQ5SO3S5dQ3NQ3WQ1AQ3uQ3xO3O4Q2fO7O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3WQ1AQ3WQ1AQ3XQ1AQ2eQ3WQ1AQ3WQ1AQ5ZQ5XO3Q3YO3O3Q5\O3Q3ZO3Q3NQ3QO4Q2fO7S5eQ3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3WQ1AQ3uQ3QO3Q3NQ3VO4Q2fO7S5fQ3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ3NQ3aO4Q2fO7Q3RQ2_O1Q5LO8O8O8O8O8O8O8O8O8O8O8O8O8O8O8Q2gQ2jpB2123pB2124pB2125pB012@pB012ApB012BpB012CpB012DpB012EpB012FpB012GpB012IpB012Ji2R5__x11pB012Ri2S5__x12pB012Si2T5__x13pB012Ti2U5__x14pB012Ui2V5__x15pB012Vi2W5__x16pB012Wi2X5__x17pB012XpB012Ki2Y4__p2pB012Yi2Z4__p3pB012Zp-0p-0p-0Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ4gQ1BQ2kf1f@O2Q1;Q1Af0f1O3O2Q1BQ1Ff@f1O2Q1;Q1Af0f@O3O2O2Q4gQ1BQ2kQ1GQ21f5f@O2S5gO2Q1;Q1AfAQ5gO3O2Q1BQ1FQ5gQ1GO2Q1;Q1AfAQ1GO3S5hO2O2Q4gQ1BfCQ1;Q1AfAQ21f?f7O2S5iO3O2Q1BQ1FQ5iQ1GO2Q5hO2O2Q4gQ1BQ2kQ1Gf>O2Q1;Q1Af4f>O3O2Q1BfEQ1;Q1Af4Q1GO3O2O2Q1|Q1FQ1Gf>O2S5jQ5jQ1FQ1GfAO2Q1;Q1AfDQ1Df?f:O2O3Q1;Q1AfFQ1DQ1DfEf<O2Q1LQ15O1O2O3Q1;Q1AfEfHO3Q1BfNQ1FQ1DfHfFO2Q1Df@f?O2O2O2Q1FQ1DQ1DQ2:Q1rQ1DQ1DfDfEO2Q2=O2O2fFO2Q2@O2fBO2Q1FQ1DfBfCO2fDO2Q1FQ1Gf@O2S5kQ1;Q1Af?f@O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112@pB112ApB112BpB112CpB112DpB112EpB112FpB112GpB112IpB112JpB112RpB112SpB112TpB112UpB112VpB112WpB112XpB112KpB112YpB112Zf0Q1FQ1ifHO2Q1FfFQ1GO2Q2kQ1GQ21fGQ1iO2O2f4f6Q4nfGfHfFQ2?Q2TQ2PQ1?Q29Q1iQ1lQ1IQ1JQ19faO2O1f\f8f2f3f5f7f9f;f<f=f>fAfBfCfDfJfKfTOSpB2126i2[7__sat10pB212[i2\2z9pB212\i2]2H9pB212]i2^2z8pB212^i2_2H8pB212_i2`2z7pB212`i2a2H7pB212ai2b2z6pB212bi2c2H6pB212cpB2127pB2128pB2129pB212:pB212;pB212<pB212=O4pB212>pB212?pB212MQ4Ng0200Q19Q45Q1jO3O6Q4<g020QQ19Q1Sf2O1Q46O3O6Q1;Q10Q4<Q1Sf2O1O3Q4?Q10Q1Sf3O1Q10Q1BQ1FQ1DQ1DQ1Df6Q3~O2Q1LQ15O1O2S5lQ1If0O1O2Q1mO2Q1BQ1np,4segsp,1mf6Q1VQ19fOQ1WQ19Q1YQ1NQ19Q1Sf4O1Q1RQ19Q1SQ21f5Q1iO2O1Q1jO3O3O3O3O4Q1FQ1pQ1qQ5lO1Q1rO2Q1If0O1O2O2O2pB012NQ2mQ1FQ1DQ43Q1IQ1Sf3O1O1S5mO2Q1mO2Q1BQ1np,4segsp,1mf5Q1VQ19fNQ1WQ19Q1YQ1NQ19Q1Sf3O1Q1RQ19Q1SQ21f4Q1iO2O1Q1jO3O3S5nO3O3O4S5oQ1FQ44Q5mO2S5pO2Q2BQ1AQ1pQ1qf4O1Q1rO2S5qO2Q1;Q1Af3Q5qO3S5reS5sQ5rQ2BQ1AQ5lO2Q1;Q1Af5Q5lO3S5teS5uQ5tQ2BQ1AQ1DQ1?fKO2S5vO2Q1;Q1Af7Q5vO3S5weS5xQ5wQ4SQ1FQ1DQ1DQ1Df8Q2tO2Q1LQ15O1O2S5yQ1IQ1Sf6O1O1S5zO2S5{Q1mO2Q1FQ1DQ5yQ4YQ1Gf6O2S5|O2S5}Q1mO2Q4^Q1AQ1AQ1FQ1Af0pB012PQ1FQ1AQ1Ag0213S5~Q1Ff1f0O2O1pB012OpB012PS60Q5{Q5}Q4`Q1AQ1AQ1AQ1AQ1AQ1AQ1DQ1Af0pB012PQ1Af0pB012PQ1Af0pB012PQ1DQ1AQ1AQ2BQ1Ag021QQ1AQ1Ag0224Q1Df1f0O2O4O2pB012QpB012NS61Q5yQ5yQ2BQ1AQ5yO2Q5zQ5|Q4aQ10Q1AQ1AQ1AQ1IQ1IQ1Af0pB012PQ1Af0pB012PQ10Q2BQ1AQ1If0O1O2pB012PS62Q1Sf6O1Q5|Q4aQ1AQ10Q1AQ1AQ1SQ1Af0pB012PQ1IQ4bQ4cf6f6Q2BQ1Af6O2O<S63O<S64OBQ1mQ1mQ2BQ1AQ1mO2O<g022XS65Q1;Q10Q1JQ19Q1NQ19Q1Sf6O1Q1RQ19Q1SQ21f7Q1iO2O1Q1jO3O3O2S66Q1Sf6O1O3Q1;Q1AQ1IQ66O1S67Q5|O3S68Q4^Q10Q1AQ1;Q10O1Q1IQ1;Q1AO1Q4_Q66Q67Q2BQ1AQ67O2Q1Sf6O1Q4bf6O1Q63O<f3O4S69Q68Q2GQ1JQ19Q1NQ19Q1Sf7O1Q1RQ19Q1SQ21f8Q1iO2O1Q1jO3O3O2S6:O1S6;Q1FQ1GQ1IQ6:O1O2S6<Q2HQ2IQ2JQ2KQ2LQ2MQ2OQ2QQ2SQ2UQ2GQ1JQ19fXO2S6=O1S6>Q1FQ1GQ1IQ6=O1O2S6?Q2WQ2XQ4fQ1Gf?O2S6@Q4gQ1BQ2kQ1Gf?O2Q1;Q1AQ4YQ1Gf?O2S6Af?O3O2Q1BQ1Ff?Q1GO2Q1;Q1AQ6AQ1GO3O2O2S6BQ4YQ1Gf@O2S6CQ1AQ2vQ1qfBO1Q1rO2S6DQ1FQ1GQ1qfBO1O2Q2yQ1FQ1GQ1pQ1qfDO1Q1rO2S6EO2pB1000pB1000S6Fp-0p-0p-0p-0Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1WQ2YQ30Q31Q1AQ3<Q31Q1AQ3hQ1AQ3iQ3=O3S6GQ3CO3O3Q3FO2Q1WQ2YQ30Q31Q1AQ3<Q31Q1AQ6GQ31Q1AQ3?Q3AO3S6HO3O3Q3FO2Q1ZQ2YO1O3O3Q11Q2YO1Q3GQ1AQ3GQ1AQ3GQ1AQ2ZQ1AO1f4Q3GQ1AQ3Jf8Q2ZQ1AO1O4O4f2Q3GQ1AQ3GQ1AQ3If8Q2ZQ1AO1O4f8Q2ZQ1AO1O4O4f1Q3GQ1AQ3Lf3Q3GQ1AQ3GQ1AQ3Kf8Q2ZQ1AO1O4f8Q2ZQ1AO1O4O4O4Q2[Q1AO1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5JQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q3oQ2]Q1AO1Q2^Q2_Q2_Q2`f:O6Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3aQ3tQ5SO4Q2fO7O7Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q3oQ2]Q1AO1Q2^Q2_Q2_Q2`f;O6S6IQ2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3aQ3tQ2cO4Q2fO7S6JO7O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5^Q3tQ3WQ1AQ4KQ3vO3S6KO4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5SQ3tQ5PO4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q3pQ2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3WQ1AQ5^Q5SO3Q3NQ3WQ1AQ3cQ3qO3S6LO4Q2fO7O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ3NQ5SO4Q2fO7S6MQ3oQ2]Q1AO1Q2^Q2_Q2_Q2`f=O6O7Q3RQ2_O1Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3WQ1AQ6KQ3aO3Q3NQ6LO4Q2fO7O8O8O8O8O8Q2gQ2jpB2123pB2124pB2125pB012@pB012ApB012BpB012CpB012DpB012EpB012FpB012GpB012KpB012YpB012Zi2d4__p4pB012dp-0p-0p-0p-0Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ4gQ1Bf8Q1;Q1Af2f5O3O2Q1Bf9Q1;Q1Af2Q1GO3S6NO2O2Q1;Q1Af7Q1DQ4LQ1LQ15O1O2O3Q1;Q1Af7f9O3Q1Bf=Q1FQ1Df9f8O2Q1Df6f7O2O2O2Q1BQ3ff?O2Q1FQ1DQ1DQ1Df5f6O2Q1LQ15O1O2f7O2Q3gO2pB1000pB1000pB1000pB1000pB1000pB112@pB112ApB112BpB112CpB112DpB112EpB112FpB112GpB112KpB112YpB112ZpB112df0Q2kfCQ1rO2Q1FQ1ifEO2Q1FfCQ1GO2Q2kQ1GfCO2Q6EfDfCQ1lQ1if2Q1IQ1JQ19f^O2O1S6OfEf3f>f?fAfBOApB2126i2e6__sat8pB212epB212`pB212ai2f5cstr6pB212fpB2127pB2128pB2129pB212:pB212;pB212<pB212=i2g3LS0pB212gO4pB212>pB212?pB212MQ2mQ5oQ5pg023?Q1BQ1np,4segsp,1mQ1ig00IkS6PQ1XQ1^Q2;p,4argvO1O2O1O4S6QQ1BQ1np,4segsp,1mQ1DQ1iQ1rO2g00LkS6RQ1VQ1_Q1aQ1WQ1_Q1XQ1^Q1GO2S6SQ1ZQ1_O1O3O3O1O4S6TQ1BQ1np,4segsp,1mg0252p,2spp,4argvO2Q1VQ19Q6Rg00P1p,3topp,4argvp,4envpp,6execfnO4O1Q1VQ19Q6PQ6SO1Q6Rg00Q\p,2lap,2php,5entryp,2spp,3topp,4argvp,4envpp,6execfnp,3uidp,3gidp,2hwO;O1S6UO3O3O4S6VQ1BQ1np,4segsp,1mg026]p,2spp,4argvp,4envpO3Q6UO4S6WQ1BQ1np,4segsp,1mg00YNQ28p,2laO1p,2spp,4argvp,4envpO4g00Dcg00Egp,4drawO1O1O4S6XQ1BQ1np,4segsp,1mQ1?Q1Tp,4argvO1O4S6YQ1BQ1np,4segsp,1mg028Hp,3topp,4argvp,4envpp,6execfnO4Q1Tp,4envpO1O4Q1np,4segsp,1mg00[8p,3topp,4argvp,4envpp,6execfnO4Q1VQ19p,6execfnQ1VQ19Q1[g00ALQ19Q1YQ4pO3O3O3O4O2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2Q1BQ6QQ6_Q1np,4segsp,1mf7Q1VQ19fPQ1WQ19Q1YQ1NQ19Q1Sf5O1Q1RQ19Q4UQ1jO3O3O3O3O4f0Q6QQ6_Q1BQ6TQ6^Q1np,4segsp,1mf;Q1VQ19fTQ1WQ19Q1YQ1NQ19Q1Sf9O1Q1RQ19Q1SQ21f:Q1iO2O1Q1jO3O3O3O3O4f0Q6TQ6^Q1BQ6VQ6]Q1np,4segsp,1mf?Q1VQ19fXQ1WQ19Q1YQ1NQ19Q1Sf=O1Q1RQ19Q1SQ21f>Q1iO2O1Q1jO3O3O3O3O4f0Q6VQ6]Q1BQ6WQ6\Q1np,4segsp,1mfCQ1VQ19f\Q1WQ19Q1YQ1NQ19Q1SfAO1Q1RQ19Q1SQ21fBQ1iO2O1Q1jO3O3O3O3O4f0Q6WQ6\Q1BQ6XQ6[Q1np,4segsp,1mfGQ1VQ19f`Q1WQ19Q1YQ1NQ19Q1SfEO1Q1RQ19Q1SQ21fFQ1iO2O1Q1jO3O3O3O3O4f0Q6XQ6[Q1BQ6YQ6ZQ1np,4segsp,1mfKQ1VQ19fdQ1WQ19Q1YQ1NQ19Q1SfIO1Q1RQ19Q1SQ21fJQ1iO2O1Q1jO3O3O3O3O4f0Q6YQ6Zg02:2S6`p,1mQ1?Q1Tp,4argvO1Q1SfbO1Q1OQ1JQ19fgO2Q1PQ1QO1O2S6af1Q2BQ1AQ1pQ1qfMO1Q1rO2S6bO2Q1;Q1AfLQ6bO3S6ceQ6cQ2BQ1AQ1DQ1DfOQ1IQ1JQ19fhO2S6dO1O2Q1LQ15O1O2S6eO2Q1;Q1AfNQ6eO3S6feQ6fQ2BQ1AQ1DQ1?fdO2S6gO2Q1;Q1AfPQ6gO3S6heQ6hQ4Sg02;bS6iQ1OQ1SfeO1Q1OQ1JQ19fjO2S6jQ1PQ1QO1O2S6kO2S6lQ23O2Q1FQ1DQ4YQ1GfeO2S6mQ1DQ1IQ6jO1S6nQ1LQ15O1O2S6oO2S6pQ24O2Q4^Q10Q1AQ6iQ1IQ1Fg02<<S6qQ6lQ6pQ4`Q10Q10Q10Q1AQ1AQ1Ag02<^S6rQ1IQ1IQ1IQ1Dg02=>S6sQ1SfeO1Q6mQ4aQ1AQ10Q1AQ1AQ1SQ1Af0pB012PQ1IQ4bQ4cfefeQ2BQ1AfeO2O<Q6kQ6oQ4`Q10Q10Q10Q1AQ1AQ1AQ6rQ1IQ1IQ1IQ1DQ6sQ6jQ6nQ2BQ1AQ6nO2Q1PQ1QO1Q1LQ15O1Q2BQ1AQ1LQ15O1O2S6tOBOBQ23Q24Q2BQ1AQ24O2O<Q65Q1;Q10Q1JQ19Q1NQ19Q1SfOO1Q1RQ19Q1SQ21fPQ1iO2O1Q1jO3O3O2S6uQ1SfOO1O3Q1;Q1AQ1IQ6uO1S6vQ4YQ1GfOO2O3S6wQ4^Q10Q1AQ1;Q10O1Q1IQ1;Q1AO1Q4_Q6uQ6vQ2BQ1AQ6vO2Q1SfOO1Q4bfOO1Q4aQ1AQ10Q1AQ1AQ1SQ1Af0pB012PQ1IQ4bQ4cfOfOQ2BQ1AfOO2O<O<fLO4Q6wQ2GQ1JQ19Q1NQ19Q1SfPO1Q1RQ19Q1SQ21fQQ1iO2O1S6xQ1jO3O3S6yO2S6zO1Q1FQ1GQ1IQ6zO1S6{O2Q2HQ2IQ2JQ2KQ2LQ2MQ2OQ2QQ2SQ2UQ2GQ1JQ19fqO2S6|O1Q1FQ1GQ1IQ6|O1O2Q2WQ2XQ4fQ1GfnO2Q4gQ1BQ2kQ1GfnO2Q1;Q1AQ4YQ1GfnO2S6}fnO3O2Q1BQ1FfnQ1GO2Q1;Q1AQ6}Q1GO3O2O2Q4YQ1GfoO2S6~Q1AQ4fQ1GfZO2Q4gQ1BQ2kQ1GfZO2Q1;Q1AQ4YQ1GfZO2S70fZO3O2Q1BQ1FfZQ1GO2Q1;Q1AQ70Q1GO3O2O2Q4YQ1Gf[O2S71Q1AQ2vQ1qf]O1Q1rO2Q1FQ1GQ1qf]O1O2Q2yQ1FQ1GQ1pQ1qf_O1Q1rO2O2pB1000pB1000p-0p-0Q1AQ1AQ1AQ1AQ1AQ1WQ2YQ30Q31Q1AQ3=Q31Q1AQ3jQ3CO3O3Q3FO2Q1WQ2YQ30Q31Q1AQ3=Q31Q1AQ3jQ6HO3O3Q3FO2Q1ZQ2YO1O3O3Q11Q2YO1Q3GQ1AQ3GQ1AQ3HQ1Af4O2S72f2Q2ZQ1AO1O4f1Q3GQ1AQ3Lf3Q2ZQ1AO1O4O4Q2[Q1AO1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5JQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q3oQ2]Q1AO1Q2^Q2_Q2_Q2`f7O6Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3^Q3tQ3cO4Q2fO7O7Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q3oQ2]Q1AO1Q2^Q2_Q2_Q2`f8O6Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3^Q3tQ2cO4Q2fO7S73O7O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3aQ3tQ3qO4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3WQ1AQ3WQ1AQ3cQ3`O3Q3vO3Q3NQ3qO4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q3dQ3RQ2_O1Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3WQ1AQ3^Q3WQ1AQ3`Q3vO3O3S74Q3NQ3aO4Q2fO7O8O8O8O8Q2gQ2jpB2123pB2124pB2125pB012@pB012ApB012BpB012CpB012DpB012KpB012Yp-0p-0Q1AQ1AQ1AQ1AQ1AQ4gQ1Bf5Q1;Q1Af0f3O3O2Q1Bf6Q1;Q1Af0Q1GO3S75O2O2Q1;Q1Af3f5O3Q1FQ1DQ1Df5f3O2Q1LQ15O1O2f6O2Q3eQ1FQ1Df4Q1Df5Q1LQ15O1O2O2f6O2pB1000pB1000pB1000pB1000pB112@pB112ApB112BpB112CpB112DpB112KpB112Yf0Q1FftQ1GO2Q2kQ1GftO2Q1Mp,4argvO1ftQ24Q1IQ1JQ19fyO2O1f4f5fefhflO;pB2126i2h6__sat9pB212hpB212^pB212_pB212`pB212apB212fpB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212gO4pB212>pB212?pB212MO7Q1np,4segsp,1mQ1DQ1?Q1IQ1SfbO1O1O2Q1NQ19Q6aQ1RQ19Q1SfbO1Q1Tp,4argvO1O3O3O4g00\bQ1:Q1NQ19Q1OQ6dQ1PQ1QO1O2Q1RQ19Q1SfcO1Q1Tp,4argvO1O3O3Q1:Q1np,4segsp,1mQ1DQ1?Q1IQ1SfdO1O1O2S76f0O4i2i1lpB012if0Q1VQ19fhQ1[O3S77fVO6Q1np,4segsp,1mQ1DQ1?Q1IQ1SfcO1O1O2Q77O4Q2BQ1AQ1pQ1qfOO1Q1rO2S78O2Q1;Q1AfNQ78O3S79eQ79Q2BQ1AQ1DQ1DQ1DQ1?feO2Q6nO2Q1LQ15O1O2S7:O2Q1;Q1AfPQ7:O3S7;eQ7;Q4SQ1;Q1AQ1DQ1?ffO2S7<Q1DQ1?Q1IQ1SffO1O1S7=O2S7>O3Q1;Q1AQ7<Q1DQ1?Q4YQ1GffO2S7?O2S7@O3Q4^Q1AQ1AQ1;Q1AO1Q1Af0pB012PQ1;Q1AO1Q1AQ1AQ5~Q1;Q1Af1f0O3O1pB012OpB012PS7AQ7<Q7<Q2BQ1AQ7<O2Q7>Q7@Q4`Q1AQ1AQ1AQ1AQ1AQ1AQ1DQ1Af0pB012PQ1Af0pB012PQ1Af0pB012PQ1DQ61Q1?Q1?Q2BQ1AQ1?O2Q7=Q7?Q4aQ10Q1AQ1AQ1AQ1IQ1IQ1Af0pB012PQ1Af0pB012PQ62Q1SffO1Q7?Q4aQ1AQ10Q1AQ1AQ1SQ1Af0pB012PQ1IQ4bQ4cffffQ2BQ1AffO2O<O<OBO<Q65Q1;Q10Q6zQ1SfPO1O3Q1;Q1AQ6{Q4YQ1GfPO2O3S7BQ4^Q10Q1AQ1;Q10O1Q1IQ1;Q1AO1Q4_Q6zQ6{Q2BQ1AQ6{O2Q1SfPO1Q4bfPO1Q4aQ1AQ10Q1AQ1AQ1SQ1Af0pB012PQ1IQ4bQ4cfPfPQ2BQ1AfPO2O<O<fMO4Q7BQ2HQ2IQ2JQ2KQ2LQ2MQ2OQ2QQ2GQ1JQ19Q1NQ19Q1SfUO1Q1RQ19Q1SQ21fVQ1iO2O1Q1jO3O3O2S7CO1Q1FQ1GQ1IQ7CO1O2Q2SQ2UQ2GQ1JQ19frO2S7DO1Q1FQ1GQ1IQ7DO1O2Q2WQ2XQ4fQ1GfoO2Q4gQ1BQ2kQ1GfoO2Q1;Q1AQ6~foO3O2Q1BQ1FfoQ1GO2Q1;Q1AQ6~Q1GO3O2O2Q4YQ1GfpO2Q1AQ4fQ1Gf[O2Q4gQ1BQ2kQ1Gf[O2Q1;Q1AQ71f[O3O2Q1BQ1Ff[Q1GO2Q1;Q1AQ71Q1GO3O2O2Q4YQ1Gf\O2S7EQ1AQ2vQ1qf^O1Q1rO2Q1FQ1GQ1qf^O1O2Q2yQ1FQ1GQ1pQ1qf`O1Q1rO2O2pB1000pB1000p-0Q1AQ1AQ1AQ1WQ2YQ30Q31Q1AQ3>Q31Q1AQ3kQ3AO3S7FO3Q3FO2Q1WQ2YQ30Q3CQ3FO2Q1WQ2YQ30Q7FQ3FO2Q1ZQ2YO1O3O3O3Q11Q2YO1Q3GQ1AQ4If1Q3HQ1Af3O2O4Q2[Q1AO1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5JQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q3oQ2]Q1AO1Q2^Q2_Q2_Q2`f5O6Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3aQ3tQ3`O4Q2fO7O7Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3`Q3NQ2cO4Q2fO7Q6JO7O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q4JQ3RQ2_O1Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ4KQ3tQ3WQ1AQ3^Q3aO3O4Q2fO7O8O8Q2gQ2jpB2123pB2124pB2125pB012@pB012ApB012BpB012Kp-0Q1AQ1AQ1AQ4gQ1Bf3Q1;Q1Af2f1O3O2Q1BQ1Ff1Q1GO2Q6NO2O2Q1FQ1Gf2O2S7GQ1;Q1AQ1Df2f3O2Q1Df2f4O2O3pB1000pB1000pB112@pB112ApB112BpB112Kf0Q2kQ1GfuO2f4fuQ1?f5fmO6pB2126pB212hpB212^pB212_pB212`pB212apB212fpB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212gO4pB212?pB212MQ1;Q1AfPQ76O3Q4?Q1AQ1DQ1?Q1IQ1SfeO1O1O2Q1AQ1np,4segsp,1mf0Q1VQ19fkQ1[O3O4i2j1zpB012jf1fQf0O6Q1np,4segsp,1mfQQ1VQ19fjQ1[O3O4Q6`p,1mQ1iQ1jQ6xQ1SfPO1p,3IMGQ2BQ1AQ1pQ1qfQO1Q1rO2S7HO2Q1;Q1AfPQ7HO3S7IeQ7IQ2BQ1AQ1DQ1DfSQ1IQ1JQ19flO2S7JO1O2Q1LQ15O1O2S7KO2Q1;Q1AfRQ7KO3S7LeQ7LQ2BQ1AQ1DQ1?fhO2S7MO2Q1;Q1AfTQ7MO3S7NeS7OQ7NQ4SQ6iQ1OQ1SQ21fTQ1iO2S7PO1S7QQ1SfSO1O2S7RQ1kO2Q1FQ1DQ4YQ1GQ7PO2S7SQ4YQ1GfSO2S7TO2S7UQ1lO2Q4^Q10Q1AQ6iQ1IQ1FQ6qQ7RQ7UQ4`Q10Q10Q10Q1AQ1AQ1AQ6rQ1IQ1IQ1IQ1DQ6sQ7QQ7SQ4aQ1AQ10Q1AQ1AQ1SQ1Af0pB012PQ1IQ4bQ4cQ7PQ7PQ2BQ1AQ7PO2O<Q1SfSO1Q7TQ4aQ1AQ10Q1AQ1AQ1SQ1Af0pB012PQ1IQ4bQ4cfSfSQ2BQ1AfSO2O<S7VOBQ1kQ1lQ4eO<Q65Q1;Q10Q1JQ19Q1NQ19Q1SfSO1Q1RQ19Q7QQ1jO3O3S7WO2S7XQ1SfSO1O3Q1;Q1AQ1IQ7XO1S7YQ7TO3S7ZQ4^Q10Q1AQ1;Q10O1Q1IQ1;Q1AO1Q4_Q7XQ7YQ2BQ1AQ7YO2Q1SfSO1Q4bfSO1S7[Q7VO<fPO4Q7ZQ2GQ1JQ19Q1NQ19Q1SfTO1Q1RQ19Q1SQ21fUQ1iO2O1Q1jO3O3S7\O2S7]O1Q1FQ1GQ1IQ7]O1O2Q2HQ2IQ2JQ2KQ2LQ2MQ2OQ2QQ2SQ2UQ2GQ1JQ19fuO2S7^O1S7_Q1FQ1GQ1IQ7^O1O2S7`Q2WQ2XQ4fQ1Gf\O2Q4gQ1BQ2kQ1Gf\O2Q1;Q1AQ7Ef\O3O2Q1BQ1Ff\Q1GO2Q1;Q1AQ7EQ1GO3O2O2Q4YQ1Gf]O2Q1AQ4fQ1GQ21f_Q1iO2S7aO2Q4gQ1BQ2kQ1GQ7aO2Q1;Q1AQ4YQ1GQ7aO2S7bQ7aO3O2Q1BQ1FQ7aQ1GO2Q1;Q1AQ7bQ1GO3O2O2Q4YQ1GQ21f`Q1iO2O2Q1AQ2vQ1qfaO1Q1rO2Q1FQ1GQ1qfaO1O2Q2yQ1FQ1GQ1pQ1qfcO1Q1rO2S7cO2pB1000pB1000p-0p-0p-0p-0p-0p-0Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1WQ2YQ30Q31Q1AQ4wQ31Q1AQ59Q31Q1AQ5=Q31Q1AQ32Q1AQ33Q4xO3S7dQ31Q1AQ4zQ31Q1AQ4{Q31Q1AQ3hQ1AQ3iQ4|O3S7eQ31Q1AQ4~Q31Q1AQ3<Q3EO3O3O3O3O3O3O3O3O3Q3FO2Q1WQ2YQ30Q31Q1AQ4wQ31Q1AQ59Q31Q1AQ5=Q31Q1AQ7dQ31Q1AQ4zQ31Q1AQ4{Q31Q1AQ7eQ31Q1AQ4~Q31Q1AQ3<Q3DO3O3O3O3O3O3O3O3O3Q3FO2Q1WQ2YQ30Q31Q1AQ4wQ31Q1AQ59Q31Q1AQ3<Q3AO3O3O3Q3FO2Q1WQ2YQ30Q31Q1AQ4wQ31Q1AQ59Q31Q1AQ3<Q5BO3O3O3Q3FO2Q1ZQ2YO1O3O3O3O3Q11Q2YO1Q3GQ1AQ3GQ1AQ3GQ1AQ5Df4Q3GQ1AQ5Ef?Q2ZQ1AO1O4O4f2Q3GQ1AQ3GQ1AQ5Ff?Q2ZQ1AO1O4f?Q3JO4O4f1Q3GQ1AQ3GQ1AQ3GQ1AQ5Gf?Q2ZQ1AO1O4f5Q5HO4f3Q3GQ1AQ3GQ1AQ5If?Q2ZQ1AO1O4f?Q3lO4O4O4Q2[Q1AO1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5JQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q3oQ2]Q1AO1Q2^Q2_Q2_Q2`fAO6Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3^Q3tQ5QO4Q2fO7O7Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q3oQ2]Q1AO1Q2^Q2_Q2_Q2`fBO6Q73O7O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5JQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q5OQ5TO7Q5WO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ3NQ3qO4Q2fO7S7fQ3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5YQ3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5[Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5]Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5^Q3tQ3WQ1AQ3VQ3cO3O4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5PQ3tQ3WQ1AQ3WQ1AQ5^Q3qO3Q3vO3O4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5bQ3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q5cQ2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5dQ3NQ3WQ1AQ3uQ3aO3O4Q2fO7O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q6MQ3oQ2]Q1AO1Q2^Q2_Q2_Q2`fFO6O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5eQ3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5fQ3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q3dQ3RQ2_O1Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ4KQ3NQ3aO4Q2fO7O8O8O8O8O8O8O8O8O8O8O8O8O8O8Q2gQ2jpB2123pB2124pB2125pB012@pB012ApB012BpB012CpB012DpB012EpB012FpB012GpB012IpB012JpB012RpB012SpB012TpB012UpB012VpB012KpB012YpB012ZpB012di2k4__p5pB012ki2l4__p6pB012lp-0p-0p-0p-0p-0p-0Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ4gQ1Bf?Q1;Q1Af0Q21f=f5O2O3O2Q1Bf@Q75O2O2Q4gQ1BfBQ1;Q1Af2f<O3O2Q1BfCQ6NO2O2Q3eQ1FQ1Gf<O2S7gQ7gQ1FQ1Gf?O2Q1;Q1AfBQ1Df=f9O2O3Q1;Q1AfDQ1DQ1DfCf;O2Q1LQ15O1O2O3Q1;Q1AfCfFO3Q1BfLQ1FQ1DfFfDO2Q1Df>f;O2O2O2Q1BQ1FQ1GfEO2fNO2Q1FQ1DQ1DQ2:Q1rQ1DQ1DfCfDO2Q2=O2O2fEO2Q2@O2fAO2Q1FQ1DfAfBO2fCO2Q5kQ1FQ1Df>f?O2f@O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112@pB112ApB112BpB112CpB112DpB112EpB112FpB112GpB112IpB112JpB112RpB112SpB112TpB112UpB112VpB112KpB112YpB112ZpB112dpB112kpB112lf0Q2kfbQ1rO2Q1FQ1ifdO2Q1FfbQ1GO2Q2kQ1GfbO2Q1FQ21fcQ1iO2S7hQ1GO2Q2kQ1GQ7hO2Q7cfcfdfbQ2?Q2TQ2PQ1?Q29Q1iQ1IQ1JQ19f}O2O1S7ifxQ1lf4f2f3f5f7f8f9f:f?f@fAf`fafffgfpOSpB2126pB212hpB212^pB212_pB212`pB212apB212fpB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212gO4pB212>pB212?pB212MO7Q1np,4segsp,1mQ1DQ1iQ1IQ6xO1O2Q6yO4Q4?Q10Q1OQ7JQ1JQ19Q1[O2O2S7jQ10Q1;Q1AQ1DfTQ1If0O1O2Q1DQ1iQ1IQ1SQ21fSQ1iO2O1S7kO1O2S7lO3pB012NQ2BQ1AQ1pQ1qQ7KO1Q1rO2S7mO2Q1;Q1AfQQ7mO3S7neQ7nQ7OQ7NQ4SQ1;Q1AQ1DfUQ1IQ1OQ1JQ19fnO2S7oQ1PQ1QO1O2S7pO1S7qO2S7rQ1DQ1iQ1IQ1SQ21Q1DQ1DfUQ1IQ7oO1S7sO2Q1LQ15O1O2Q1iO2S7tO1S7uO1S7vO2S7wO3Q1;Q1AQ1DfUQ1DQ7sQ1LQ15O1O2S7xO2S7yQ1DQ1iQ4YQ1GQ7tO2S7zO2S7{O3Q4^Q1AQ1AQ1;Q1AO1Q1Af0pB012PQ1;Q1AO1Q7AQ7rQ7yQ4`Q1AQ1AQ1AQ1AQ1AQ1AQ1DQ1Af0pB012PQ1Af0pB012PQ1Af0pB012PQ1DQ61fUfUQ2BQ1AfUO2Q7qQ7xQ4aQ10Q1AQ1AQ1AQ1IQ1IQ1Af0pB012PQ1Af0pB012PQ62Q7pQ7xQ4`Q10Q10Q10Q1AQ1AQ1AQ6rQ1IQ1IQ1IQ1DQ6sQ7oQ7sQ2BQ1AQ7sO2Q1PQ1QO1Q1LQ15O1Q6tOBO<OBQ7wQ7{Q4`Q1AQ1AQ1AQ1AQ1AQ1AQ1DQ1Af0pB012PQ1Af0pB012PQ1Af0pB012PQ1DQ61Q1iQ1iQ2BQ1AQ1iO2Q7vQ7zQ4aQ10Q1AQ1AQ1AQ1IQ1IQ1Af0pB012PQ1Af0pB012PQ62Q7uQ7zQ4aQ1AQ10Q1AQ1AQ1SQ1Af0pB012PQ1IQ4bQ4cQ7tQ7tQ2BQ1AQ7tO2O<O<OBO<Q65Q1;Q10Q1JQ19Q1NQ19Q1SfSO1Q1RQ19Q7uQ1jO3O3O2S7|Q1SfSO1O3Q1;Q1AQ1IQ7|O1S7}Q7TO3S7~Q4^Q10Q1AQ1;Q10O1Q1IQ1;Q1AO1Q4_Q7|Q7}Q2BQ1AQ7}O2Q1SfSO1Q7[Q7VO<fPO4Q7~Q2GQ1JQ19Q1NQ19Q1SfTO1Q1RQ19Q1SQ21Q1DQ1DfVQ1IQ1JQ19foO2O1O2Q1LQ15O1O2Q1iO2O1Q1jO3O3O2S80O1Q1FQ1GQ1IQ80O1O2Q2HQ2IQ2JQ2KQ2LQ2MQ2OQ2QQ2SQ2UQ7_Q7`Q2WQ2XQ4fQ1GQ21Q1DQ1Df^Q1IQ1JQ19fwO2O1O2Q1LQ15O1O2Q1iO2S81O2Q4gQ1BQ2kQ1GQ81O2Q1;Q1AQ4YQ1GQ81O2S82Q81O3O2Q1BQ1FQ81Q1GO2Q1;Q1AQ82Q1GO3O2O2Q4YQ1GQ21Q1DQ1Df_Q1IQ1JQ19fxO2O1O2Q1LQ15O1O2Q1iO2O2Q1AQ4fQ1Gf^O2Q4gQ1BQ2kQ1Gf^O2Q1;Q1AQ4YQ1Gf^O2S83f^O3O2Q1BQ1Ff^Q1GO2Q1;Q1AQ83Q1GO3O2O2Q4YQ1Gf_O2Q1AQ2vQ1qQ1DQ1DfbQ1IQ1JQ19f{O2O1O2Q1LQ15O1O2O1S84Q1rO2Q1FQ1GQ84O2Q2yQ1FQ1GQ1pQ1qQ1DQ1DfdQ7iO2Q1LQ15O1O2S85O1Q1rO2O2pB1000pB1000p-0Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1WQ2YQ30Q31Q1AQ4yQ31Q1AQ4|Q31Q1AQ32Q1AQ33Q4}O3Q31Q1AQ3;Q31Q1AQ3<Q31Q1AQ6GQ51O3O3O3O3O3O3Q3FO2S86Q1WQ2YQ86Q1WQ2YQ30Q31Q1AQ3hQ1AQ3iQ4{O3Q3AO3Q3FO2Q1ZQ2YO1O3O3O3Q11Q2YO1Q3GQ1AQ3GQ1AQ3GQ1AQ3GQ1AQ3lf:Q2ZQ1AO1O4f4Q2ZQ1AO1O4f2Q3GQ1AQ2ZQ1AO1f:Q3KO4O4f1Q3GQ1AQ3GQ1AQ3GQ1AQ3mf:Q2ZQ1AO1O4f5Q3IO4f3Q3GQ1AQ2ZQ1AO1f:Q3JO4O4O4Q2[Q1AO1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5JQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q3pQ2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3cQ3tQ3_Q1AQ6KQ3aO3S87O4Q2fO7O7Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ87Q3NQ2cO4Q2fO7Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3cQ3tQ2cO4Q2fO7O7O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q4JQ3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5YQ3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5[Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5]Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3^Q3tQ3WQ1AQ3VQ3qO3O4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5eQ3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3WQ1AQ3aQ3QO3Q3NQ3VO4Q2fO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q7fQ3RQ2_O1Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ74Q3tQ3yO4Q2fO7O8O8O8O8O8O8O8O8O8Q2gQ2jpB2123pB2124pB2125pB012@pB012ApB012BpB012CpB012DpB012EpB012FpB012GpB012IpB012JpB012Kp-0Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ4gQ1Bf:Q1;Q1Af3Q21Q1DQ1Df0f1O2Q1LQ15O1O2f2O2S88O3O2Q1BQ1FQ88Q1GO2Q1;Q1Af3Q1GO3O2O2Q7GQ3zQ3zQ1FQ1Gf=O2Q1;Q1Af5Q1Df;f9O2O3Q1FQ1DQ1DQ2:Q1rQ1DQ1Df=f>O2Q2=O2O2f?O2Q2@O2f;O2Q1FQ1Df9f<O2f=O2Q7gQ1;Q1AQ1Df9Q1Df:Q1LQ15O1O2O2Q3{O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112@pB112ApB112BpB112CpB112DpB112EpB112FpB112GpB112IpB112JpB112Kf0Q2kQ1GQ21Q85Q1iO2O2Q2?Q2TQ2PQ1?Q29fxf4Q1iQ7ifdf5f7f8f9f:f?fffgfpODpB2126pB212hpB212^pB212_pB212`pB212apB212fpB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212gO4pB212>pB212MQ1;Q1AQ1DfSQ1IQ7jO1O2Q1DQ1iQ1IQ1SQ21fRQ1iO2O1O1O2S89O3eQ1JQ19Q1VQ19flQ1[O3O2S8:g02=aQ19flQ1[O3O6Q1;Q1AQ1DfSQ1IQ8:O1O2Q89O3Q4?Q1AQ7lQ1AQ1np,4segsp,1mf0Q7WO4pB012jf1Q1DfTQ1IQ1JQ19Q1VQ19fmQ1[O3O2O1O2S8;f0O6Q1np,4segsp,1mQ8;Q1NQ19Q1SfRO1Q1RQ19Q7kQ1jO3O3O4g02>@Q1np,4segsp,1mfUQ1VQ19Q1VQ19fnQ1[O3S8<Q7WO3O4S8=Q1BQ1np,4segsp,1mfVQ1VQ19foQ1[O3S8>O4Q1np,4segsp,1mQ1DfVQ1IQ1JQ19Q8>O2O1O2Q7\O4O2pB1000Q1BQ1np,4segsp,1mfUQ8<O4S8?Q1np,4segsp,1mQ1DfUQ1IQ1JQ19Q8<O2O1O2Q7WO4S8@O2Q1np,4segsp,1mfVQ1VQ19Q8>Q7\O3S8AO4pB1000g02>[p,4segsp,1mfUQ8<Q7WO5Q2mQ8?Q8@f3f0O4O4Q8=Q4?Q1:Q8AQ1:Q1np,4segsp,1mfWf0O4pB012if0Q1VQ19foQ1VQ19Q1[Q7\O3O3S8Bg00_SQ19foQ1[Q7\O4O6Q1np,4segsp,1mfVQ8BO4f0i2m2BBpB212mpB212mi2n2BKpB212ni2o1HpB212opB212ni2p2BSpB212ppB212opB212ppB212pi2q3_H4pB012qi2r2B6pB012rf1f0O2n2011000010121000000pB012oi2s3_H3pB012sf1f0O2n2011000010121000000pB012oi2t3_H2pB012tf1f0O2n2011000010121000000pB012oi2u3_H1pB012uf1f0O2n2111000010121000000pB012oi2v3_H0pB012vf1f0O2n2111000010121000000pB012oi2w2_HpB012wf1f0O2n2011000010121000000i2x1apB212xQ5sQ5rQ5uQ5tQ5xQ5wQ4SQ1FQ1pQ1qQ5yO1Q1rO2S8CQ5zO2Q1FQ8CQ5|O2Q4^Q1AQ1AQ1FQ1Af0pB012PQ1FQ60Q8CQ8CQ2BQ1AQ8CO2Q5zQ5|Q64O<Q69Q68Q6;Q6<Q2HQ2IQ2JQ2KQ2LQ2MQ2OQ2QQ2SQ2UQ6>Q6?Q2WQ2XQ6@Q6BQ6CQ1AQ6DQ6FQ2vQ1qQ1DQ1DfDQ1IQ1JQ19f]O2O1O2Q1LQ15O1O2O1S8DQ1rO2Q1FQ1GQ8DO2Q2yQ1FQ1GQ1pQ1qQ1DQ1DfFQ1IQ1JQ19f_O2O1O2Q1LQ15O1O2O1S8EQ1rO2S8FO2S8GpB1000pB1000g02@>S8HQ1qQ1DQ1DfEQ6OO2Q1LQ15O1O2O1Q1rO2g02@_Q1;Q1AQ1rQ1GO3S8IO1S8JQ1;Q1AQ8EQ1DQ2:Q1rg02A8S8KQ8EQ1rO2O2Q8FO2O3pB1000Q2AQ8EQ1rQ2Bg02AUg02B;O2Q2leS8LO3Q1BQ8GQ2kQ8FQ1rO2O2g02BaS8Mg02C=S8NQ1qQ1DQ1DfGQ1IQ1JQ19f`O2O1O2Q1LQ15O1O2O1Q1rO2S8OeQ8OQ8HQ1qfGO1Q1rO2Q8JQ1;Q1AQ1qfHO1Q1DQ2:Q1rQ8KQ1qfHO1Q1rO2O2Q1pQ1qfHO1Q1rO2S8PO2O3pB1000Q2AQ1qfHO1Q1rQ8LO3Q1BQ1FQ1GQ8PO2Q2kQ8PQ1rO2O2Q8MQ8NQ1qfIO1Q1rO2S8QeQ8Qp-0p-0Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1WQ2Yg02DcS8RQ31Q1AQ4|Q31Q1AQ4~Q31Q1AQ3:Q31Q1AQ3<Q3kO3O3O3O3S8SQ30Q31Q1AQ32Q1AQ33Q3AO3Q31Q1AQ4|Q31Q1AQ50Q31Q1AQ3<Q31Q1AQ6GQ31Q1AQ3>Q31Q1AQ3kQ3@O3O3O3S8TO3O3O3O3Q3FO2O2Q1WQ2YQ8RQ8SQ8RQ31Q1AQ4|Q31Q1AQ50Q8TO3O3Q30Q3BQ3FO2O2O2Q1ZQ2YO1O3O3Q11Q2YO1Q3GQ1AQ3GQ1AQ3GQ1AQ3GQ1AQ2ZQ1AO1f9Q3lO4f3Q3GQ1AQ3If9Q2ZQ1AO1O4O4f2Q3GQ1AQ3GQ1AQ72f9Q2ZQ1AO1O4f9Q2ZQ1AO1O4O4f1Q3GQ1AQ3GQ1AQ2ZQ1AO1f9Q3GQ1AQ3Kf9Q2ZQ1AO1O4O4f9Q3GQ1AQ3GQ1AQ3Lf9Q2ZQ1AO1O4f9Q3GQ1AQ3Jf9Q2ZQ1AO1O4O4O4O4Q2[Q1AO1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2cQ3NQ5aO4Q2fO7Q6IO7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`g02EOQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ2eQ3tQ2cO4Q2fO7O6S8UQ3RQ2_O1Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1Ag02F3S8VQ1AQ5PO2Q3tQ3WQ1AQ3XQ1AQ2eQ3OQ1AQ14Q3SO1O2O3Q5aO3O4Q2fO7O8Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q3pQ2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3^Q2dQ2eO4Q2fO7O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q8UQ3RQ2_O1Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ8VQ1AQ5_O2Q3tQ3WQ1AQ3XQ1AQ2eQ5KO3Q3^O3O4Q2fO7O8Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5JQ2]Q1AO1Q2^Q2_Q2_Q2`Q5UQ3nQ2]Q1AO1Q2^Q2_Q2_Q2`Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ5SQ3NQ2cO4Q2fO7Q5VO7O7Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5`Q3RQ2_O1Q3MQ2]Q1AO1Q2^Q2_Q2_Q2`Q5bQ3RQ2_O1Q2\Q2]Q1AO1Q2^Q2_Q2_Q2`Q2aQ1AQ3^Q3NQ3`O4Q2fO7O8O8O8O8O8O8O8Q2gQ2jpB2123pB2124pB2125pB012@pB012ApB012BpB012CpB012DpB012EpB012FpB012GpB012IpB012KpB012Yp-0p-0Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1BQ3ef9O2Q8Ig02FVpB1000S8WQ1;Q1AQ1qf7O1Q1DQ2:Q1rf:O2f8O2O3pB1000Q1Bf<Q2kf2Q1rO2O2Q8WQ1;Q1AQ1qQ1DQ1Df8f6O2Q1LQ15O1O2O1Q1DQ2:Q1rf;O2f4O2O3pB1000Q4gQ1BQ2kQ1Gf7O2Q1;Q1Af5f7O3O2Q1BQ1Ff7Q1GO2Q1;Q1Af5Q1GO3O2O2Q1;Q1Af:Q1DQ1Df9f7O2Q1LQ15O1O2O3Q1;Q1Af9f<O3Q1Ff7f8O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112@pB112ApB112BpB112CpB112DpB112EpB112FpB112GpB112IpB112KpB112Yf0Q1FQ1GQ1pQ1qQ1DQ1DfLQ1IQ1JQ19feO2O1S8XO2Q1LQ15O1O2O1S8YQ1rO2S8ZO2Q2kQ1pQ1qfKO1Q1rO2S8[Q1rO2Q8KQ1qfKO1Q1rO2Q8KQ8YQ1rO2Q8[fKfLfJQ8Xf9Q8Zf2f3f5f6f:fEfFOBpB2126Q1FQ1pQ1qQ1DQ1DfKQ1IQ1JQ19fdO2O1O2Q1LQ15O1O2O1Q1rO2f8O2ei2y2H4pB212yi2z2H3pB212zi2{2H2pB212{i2|2H1pB212|i2}2H0pB212}pB212opB212epB212hpB212`pB212apB212fpB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212gO4pB212>pB212?pB212MO4O4Q1JQ19Q5nO2f0O6i2~2LSpB212~O4O4O4O4i303OFFpB2130i312HKpB2131i321kpB2132i331epB2133pB2122i342TEpB2134i352HGpB2135i362SBpB2136i372LEpB2137i382L1pB2138i392BLpB2139i3:2HfpB013:i3;2HtpB013;f1f0O2n2011000010121000000pB012oi3<2HopB013<f1f0O2n2011000010121000000pB012oi3=2HppB013=f1f0O2n2011000010121000000pB012opB0120f1f0O2n201100001012112P000pB2133i3>2HnpB013>i3?1spB013?i3@1ipB013@o").
Qed.

End Pieces.
End WithSegs.

Lemma testbit_bv_wrap : forall n z i, (0 <= i)%Z ->
  Z.testbit (bv_wrap n z) i = if (i <? Z.of_N n)%Z then Z.testbit z i else false.
Proof.
  intros n z i Hi. unfold bv_wrap, bv_modulus.
  destruct (Z.ltb_spec i (Z.of_N n)).
  - apply Z.mod_pow2_bits_low. lia.
  - apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma extract8_via64 : forall (r : bv 128) (h k : N), (k + 8 <= 64)%N ->
  bv_extract (h + k) 8 r = Z_to_bv 8 (Z.shiftr (bv_unsigned (Z_to_bv 64 (bv_unsigned (bv_extract h 64 r)))) (Z.of_N k)).
Proof.
  intros r h k Hk. apply bv_eq. rewrite Z_to_bv_bv_unsigned. rewrite !bv_extract_unsigned, Z_to_bv_unsigned.
  apply Z.bits_inj'. intros i Hi.
  rewrite !testbit_bv_wrap, !Z.shiftr_spec, testbit_bv_wrap, Z.shiftr_spec by lia.
  change (Z.of_N 8) with 8%Z. destruct (Z.ltb_spec i 8); [|reflexivity].
  replace (i + Z.of_N k <? Z.of_N 64)%Z with true by (symmetry; apply Z.ltb_lt; lia). f_equal. lia.
Qed.

Definition draw_canary (d : EntryDraw) : Z := bv_unsigned (bv_extract 0 64 (ed_random d)).
Definition draw_secret (d : EntryDraw) : Z := bv_unsigned (bv_extract 64 64 (ed_random d)).

Lemma draw_canary_range : forall d, (0 <= draw_canary d < 2^64)%Z.
Proof. intros d. unfold draw_canary. pose proof (bv_unsigned_in_range 64 (bv_extract 0 64 (ed_random d))) as H. unfold bv_modulus in H. cbn in H. lia. Qed.
Lemma draw_secret_range : forall d, (0 <= draw_secret d < 2^64)%Z.
Proof. intros d. unfold draw_secret. pose proof (bv_unsigned_in_range 64 (bv_extract 64 64 (ed_random d))) as H. unfold bv_modulus in H. cbn in H. lia. Qed.

Lemma at_random_bytes_split : forall r : bv 128,
  at_random_bytes r = le8 (Z_to_bv 64 (bv_unsigned (bv_extract 0 64 r))) ++ le8 (Z_to_bv 64 (bv_unsigned (bv_extract 64 64 r))).
Proof.
  ltac2:(KReplay.run1 (kr_t_InitMem ()) [] "p%1p%2p%3p%4p'2g0021S10g002TS11g0032S12Q12Q12Q12Q12Q12Q12g003WS13O1O1S14O1S15O1S16O1S17O1S18O1O1S19O1g005\S1:g00UmS1;g02G3S1<g016XS1=Q11Q18O1S1>g006:S1?Q1>Q1=Q1>g02GSS1@Q19g02H<S1AQ1>f0O4O2O2S1BO2S1Cg00X5S1Dg014FS1EQ15O1S1FQ1FO2S1GO2S1HQ1;g008JS1Ig004<S1JQ10Q11Q15O1S1KO1S1LO1S1Mg00HkS1NQ1LQ1@Q19Q1AQ1Kf1O4Q1NQ1LQ1@Q19Q1KQ1Kf1O4Q1NQ1LQ1@Q19Q11Q16O1S1OQ1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q12Q12g01H3S1PQ13O1O1S1QO1O1S1RO1S1SQ1Kf1O4Q1NQ1LQ1@Q19Q11Q17O1S1TQ1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q12Q12Q1PQ12Q13O1O1S1UO1O1O1S1VO1S1WQ1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q1RO1S1XO1S1YQ1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q12Q12Q1PQ1PQ13O1O1S1ZO1O1O1S1[O1S1\Q1Kf1O4Q1NQ1LQ1@Q19Q1>Q1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q12Q12Q1PQ14O1O1O1O1O1S1]Q1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q1VO1O1S1^Q1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q12Q12Q1PQ1UO1O1O1O1O1S1_Q1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q1XO1O1S1`Q1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q12Q12Q1PQ1QO1O1O1O1O1S1aQ1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q1[O1O1S1bQ1Kf1O4Q1NQ1LQ1@Q19Q11Q12Q12Q12Q1PQ1ZO1O1O1O1O1S1cQ1Kf1O4g00IKS1dQ1LO1S1eO3S1fO3S1gO3S1hO3S1iO3S1jO3S1kO3S1lO3S1mO3S1nO3S1oO3S1pO3S1qO3S1rO3S1sO3S1tO3S1uQ1NQ1LQ1?Q1KQ1=Q1>Q1?Q1>Q1=Q1>Q1@Q19Q1AQ1>f1O4O2O2O2S1vO2S1wQ1NQ1LQ1?Q1KQ1<Q1vQ1FO2O2S1xQ1NQ1LQ1?Q1Kf0O2S1yQ1NQ1LQ1?Q1KQ1<f0Q1FO2S1zO2S1{Q1NQ1LQ1?Q1KQ1<Q1zQ1FO2S1|O2S1}Q1NQ1LQ1?Q1KQ1<Q1|Q1FO2S1~O2S20Q1NQ1LQ1?Q1KQ1<Q1~Q1FO2S21O2S22Q1NQ1LQ1?Q1KQ1<Q21Q1FO2O2S23Q1NQ1LQ1?Q1KQ1=Q1>Q1?Q1>Q1=Q1>Q1@Q19Q1>Q1>f1O4O2O2O2S24O2S25Q1NQ1LQ1?Q1KQ1<Q24Q1FO2S26O2S27Q1NQ1LQ1?Q1KQ1<Q26Q1FO2S28O2Q1NQ1LQ1?Q1KQ1<Q28Q1FO2S29O2Q1NQ1LQ1?Q1KQ1<Q29Q1FO2S2:O2Q1NQ1LQ1?Q1KQ1<Q2:Q1FO2S2;O2Q1NQ1LQ1?Q1KQ1<Q2;Q1FO2S2<O2Q1NQ1LQ1?Q1KQ1<Q2<Q1FO2O2Q1eO3O3O3O3O3O3O3O3S2=O3O3O3O3O3O3O3O3O3i201zpB0120Q1:Q1;Q1<Q1CQ1DQ1GQ1FO2S2>O2S2?Q1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ1?Q1KQ1<Q1vQ1GO2O2S2@Q1NQ1LQ1yQ1NQ1LQ1{Q1NQ1LQ1}Q1NQ1LQ20Q1NQ1LQ22Q2=O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q1CQ1DQ2>Q1FO2S2AO2S2BQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ1?Q1KQ1<Q1vQ2>O2O2S2CQ1NQ1LQ1yQ1NQ1LQ1{Q1NQ1LQ1}Q1NQ1LQ20Q2=O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q1CQ1DQ2AQ1FO2S2DO2S2EQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ1?Q1KQ1<Q1vQ2AO2O2S2FQ1NQ1LQ1yQ1NQ1LQ1{Q1NQ1LQ1}Q2=O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q1CQ1DQ2DQ1FO2S2GO2S2HQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ1?Q1KQ1<Q1vQ2DO2O2S2IQ1NQ1LQ1yQ1NQ1LQ1{Q2=O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q1CQ1DQ2GQ1FO2S2JO2S2KQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ1?Q1KQ1<Q1vQ2GO2O2S2LQ1NQ1LQ1yQ2=O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q1=Q1>Q1?Q1>Q1=Q1>Q1@Q19Q1>Q1>f0O4O2O2S2MO2S2NQ1GO2S2OQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ2LQ1NQ1LQ1?Q1KQ1<Q1vQ2JO2O2S2PQ1NQ1LQ25Q1NQ1LQ27Q1NQ1LQ1yQ1NQ1LQ1{Q1NQ1LQ1}Q1NQ1LQ20Q1NQ1LQ22Q1NQ1LQ23Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q2NQ2>O2S2QQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ2LQ1NQ1LQ2PQ1NQ1LQ25Q1NQ1LQ27Q1NQ1LQ1?Q1KQ1<Q24Q1GO2O2S2RQ1NQ1LQ1yQ1NQ1LQ1{Q1NQ1LQ1}Q1NQ1LQ20Q1NQ1LQ22Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q2NQ2AO2S2SQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ2LQ1NQ1LQ2PQ1NQ1LQ25Q1NQ1LQ27Q1NQ1LQ2RQ1NQ1LQ1?Q1KQ1<Q24Q2>O2O2S2TQ1NQ1LQ1yQ1NQ1LQ1{Q1NQ1LQ1}Q1NQ1LQ20Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q2NQ2DO2S2UQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ2LQ1NQ1LQ2PQ1NQ1LQ25Q1NQ1LQ27Q1NQ1LQ2RQ1NQ1LQ2TQ1NQ1LQ1?Q1KQ1<Q24Q2AO2O2S2VQ1NQ1LQ1yQ1NQ1LQ1{Q1NQ1LQ1}Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q2NQ2GO2S2WQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ2LQ1NQ1LQ2PQ1NQ1LQ25Q1NQ1LQ27Q1NQ1LQ2RQ1NQ1LQ2TQ1NQ1LQ2VQ1NQ1LQ1?Q1KQ1<Q24Q2DO2O2S2XQ1NQ1LQ1yQ1NQ1LQ1{Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120Q1:Q1;Q1<Q2NQ2JO2S2YQ1;Q1IQ1MQ1uQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ2LQ1NQ1LQ2PQ1NQ1LQ25Q1NQ1LQ27Q1NQ1LQ2RQ1NQ1LQ2TQ1NQ1LQ2VQ1NQ1LQ2XQ1NQ1LQ1?Q1KQ1<Q24Q2GO2O2S2ZQ1NQ1LQ1yQ1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3pB0120Q1:Q1LQ1?Q1KQ1<Q1Cg02HZS2[Q1AO1O2O2S2\Q1LQ1IQ1MQ1NQ1Lf0Q1tO3Q1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ2@Q1NQ1LQ2CQ1NQ1LQ2FQ1NQ1LQ2IQ1NQ1LQ2LQ1NQ1LQ2PQ1NQ1LQ25Q1NQ1LQ27Q1NQ1LQ2RQ1NQ1LQ2TQ1NQ1LQ2VQ1NQ1LQ2XQ1NQ1LQ2ZQ1NQ1LQ1?Q1KQ1<Q24Q2JO2O2Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S2]O3i211bpB0121Q1:Q1LQ1?Q1KQ1<Q1CQ2[Q1KO1S2^O2O2S2_Q1LQ1IQ1MQ1NQ1LQ1?Q1KQ1<Q1vQ2[Q1AO1O2O2S2`Q1NQ1Lf0Q1sO3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q1CQ2[Q1OO1S2aO2O2S2bQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ1?Q1KQ1<Q1vQ2^O2O2S2cQ1NQ1Lf0Q1rO3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q1CQ2[Q1SO1S2dO2O2S2eQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ1?Q1KQ1<Q1vQ2aO2O2S2fQ1NQ1Lf0Q1qO3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q1CQ2[Q1TO1S2gO2O2S2hQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ1?Q1KQ1<Q1vQ2dO2O2S2iQ1NQ1Lf0Q1pO3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q1CQ2[Q1WO1S2jO2O2S2kQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ1?Q1KQ1<Q1vQ2gO2O2S2lQ1NQ1Lf0Q1oO3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q1CQ2[Q1YO1S2mO2O2S2nQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ1?Q1KQ1<Q1vQ2jO2O2S2oQ1NQ1Lf0Q1nO3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q1CQ2[Q1\O1S2pO2O2S2qQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ1?Q1KQ1<Q1vQ2mO2O2S2rQ1NQ1Lf0Q1mO3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2[Q1AO1O2O2S2sQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ1?Q1KQ1<Q1vQ2pO2O2S2tQ1NQ1Lf0Q1lO3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2^O2O2S2uQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ2tQ1NQ1LQ1?Q1KQ1<Q24Q2[Q1AO1O2O2S2vQ1NQ1Lf0Q1kO3O3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2aO2O2S2wQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ2tQ1NQ1LQ2vQ1NQ1LQ1?Q1KQ1<Q24Q2^O2O2S2xQ1NQ1Lf0Q1jO3O3O3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2dO2O2S2yQ1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ2tQ1NQ1LQ2vQ1NQ1LQ2xQ1NQ1LQ1?Q1KQ1<Q24Q2aO2O2S2zQ1NQ1Lf0Q1iO3O3O3O3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2gO2O2S2{Q1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ2tQ1NQ1LQ2vQ1NQ1LQ2xQ1NQ1LQ2zQ1NQ1LQ1?Q1KQ1<Q24Q2dO2O2S2|Q1NQ1Lf0Q1hO3O3O3O3O3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2jO2O2S2}Q1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ2tQ1NQ1LQ2vQ1NQ1LQ2xQ1NQ1LQ2zQ1NQ1LQ2|Q1NQ1LQ1?Q1KQ1<Q24Q2gO2O2S2~Q1NQ1Lf0Q1gO3O3O3O3O3O3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2mO2O2S30Q1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ2tQ1NQ1LQ2vQ1NQ1LQ2xQ1NQ1LQ2zQ1NQ1LQ2|Q1NQ1LQ2~Q1NQ1LQ1?Q1KQ1<Q24Q2jO2O2S31Q1NQ1Lf0Q1fO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1LQ1?Q1KQ1<Q2NQ2pO2O2S32Q1LQ1IQ1MQ1NQ1LQ2`Q1NQ1LQ2cQ1NQ1LQ2fQ1NQ1LQ2iQ1NQ1LQ2lQ1NQ1LQ2oQ1NQ1LQ2rQ1NQ1LQ2tQ1NQ1LQ2vQ1NQ1LQ2xQ1NQ1LQ2zQ1NQ1LQ2|Q1NQ1LQ2~Q1NQ1LQ31Q1NQ1LQ1?Q1KQ1<Q24Q2mO2O2Q1NQ1Lf0Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q2]O3pB0121Q1:Q1;Q1CQ1;Q1IQ1MQ1NQ1LQ1yQ1NQ1LQ1xQ1NQ1LQ1?Q1KQ1<Q1vQ1EQ16O1S33O2O2S34Q1NQ1LQ1?Q1KQ1<Q1vQ1EQ1RO1S35O2O2S36Q1NQ1LQ1?Q1KQ1<Q1vQ1EQ17O1S37O2O2S38Q1NQ1LQ1?Q1KQ1<Q1vQ1EQ1VO1S39O2O2S3:Q1NQ1LQ1?Q1KQ1<Q1vQ1EQ1XO1S3;O2O2S3<Q1NQ1LQ1?Q1KQ1<Q1vQ1EQ1[O1S3=O2O2S3>Q1NQ1LQ1?Q1KQ1<Q24g00<oS3?O2O2Q1NQ1LQ27Q1NQ1LQ1?Q1KQ1<Q24Q33O2O2Q1NQ1LQ1?Q1KQ1<Q24Q35O2O2Q1NQ1LQ1?Q1KQ1<Q24Q37O2O2Q1NQ1LQ1?Q1KQ1<Q24Q39O2O2Q1NQ1LQ1?Q1KQ1<Q24Q3;O2O2Q1NQ1LQ1?Q1KQ1<Q24Q3=O2O2Q1eO3O3O3O3O3O3O3S3@O3O3O3O3O3O3O3O3O3Q2]O3pB0120Q1:Q1;Q2NQ1;Q1IQ1MQ1NQ1LQ1wQ1NQ1LQ1xQ1NQ1LQ34Q1NQ1LQ36Q1NQ1LQ38Q1NQ1LQ3:Q1NQ1LQ3<Q1NQ1LQ3>Q1NQ1LQ1yQ3@O3O3O3O3O3O3O3O3O3Q2]O3pB0120g00_9S3AQ1MQ1NQ1LQ1?Q1KQ1CO2Q1NQ1LQ1?Q1KQ1<Q1CQ1FO2S3BO2Q1NQ1LQ1?Q1KQ1HO2Q1NQ1LQ1?Q1KQ2?O2Q1NQ1LQ1?Q1KQ2BO2Q1NQ1LQ1?Q1KQ2EO2Q1NQ1LQ1?Q1KQ2HO2Q1NQ1LQ1?Q1KQ2KO2Q1NQ1LQ1?Q1KQ2NO2Q1NQ1LQ1?Q1KQ1<Q2NQ1FO2S3CO2Q1NQ1LQ1?Q1KQ2OO2Q1NQ1LQ1?Q1KQ2QO2Q1NQ1LQ1?Q1KQ2SO2Q1NQ1LQ1?Q1KQ2UO2Q1NQ1LQ1?Q1KQ2WO2Q1NQ1LQ1?Q1KQ2YO2Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S3DO2Q1<Q2NQ3?O2g02I8S3EQ2NO1O6Q1<Q1CQ3?O2Q3EQ1CO1O6Q1IQ1MQ1NQ1LQ2\Q1NQ1LQ2_Q1NQ1LQ2bQ1NQ1LQ2eQ1NQ1LQ2hQ1NQ1LQ2kQ1NQ1LQ2nQ1NQ1LQ2qQ1NQ1LQ2sQ1NQ1LQ2uQ1NQ1LQ2wQ1NQ1LQ2yQ1NQ1LQ2{Q1NQ1LQ2}Q1NQ1LQ30Q1NQ1LQ32Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q3DO3eQ1@Q19g02I\S3FQ1>Q1\O2Q1Kf0O4g02J9S3Gf0Q1>Q1\g01fbS3Hg02K`S3IQ3FQ1\Q1KO2S3JQ1>O2g012jS3KQ1DQ3=Q1FO2S3LQ1EQ18O1S3MO2S3Ng01hGS3Og02L<S3PQ1;Q3IQ2[Q3Kg02LZS3QQ3JQ3Lg01ilS3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1Dg02M:S3SQ1\Q3=Q3AQ1;Q3=O2Q1KQ1FQ3AQ1;Q1FO2S3TOBQ1>Q3MQ3AQ1;Q3MO2S3UO<Q1dg01LZS3VO1Q1JQ3VO1g01MFS3WQ1;O1g01MdS3XQ1;O1g01NBS3Yg01NfS3ZQ1;O1g01OQS3[g01P0S3\Q3\g01PPS3]g01Q0S3^Q1;g01_TS3_Q1;g01Q[S3`Q1;Q3=O2Q3`Q1;Q1FO2S3aO3g01]hS3bQ3`Q1;Q3MO2S3cO4g01ReS3dO7g01SEQ3ZQ1;O1Q3]O2S3eg01Sgf0f2Q3Ag01TYS3fg01U9S3gO2Q1IQ3fg01UYf0f2O2Q3gO3dg01VEQ1;Q3?f1O3O4S3hi224__ffpB2122i238__varmappB2123i245__witpB2124Q3Nf0i257__arithpB2125O4S3iO4O6Q1@Q19Q3FQ1>Q1YO2Q1Kf0O4Q3Gf0Q1>Q1YQ3HQ3IQ3FQ1YQ1KO2S3jQ1>O2Q3KQ1DQ3;Q1FO2S3kQ3MO2S3lQ3OQ3PQ1;Q3IQ2[Q3KQ3QQ3jQ3kQ3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1DQ3SQ1YQ3;Q3AQ1;Q3;O2Q1KQ1FQ3TOBQ1>Q3MQ3UO<Q1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q3_Q1;Q3`Q1;Q3;O2Q3aO3Q3bQ3cO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q3lf0pB2125O4S3mO4O6Q1@Q19Q3FQ1>Q1WO2Q1Kf0O4Q3Gf0Q1>Q1WQ3HQ3IQ3FQ1WQ1KO2S3nQ1>O2Q3KQ1DQ39Q1FO2S3oQ3MO2S3pQ3OQ3PQ1;Q3IQ2[Q3KQ3QQ3nQ3oQ3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1DQ3SQ1WQ39Q3AQ1;Q39O2Q1KQ1FQ3TOBQ1>Q3MQ3UO<Q1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q3_Q1;Q3`Q1;Q39O2Q3aO3Q3bQ3cO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q3pf0pB2125O4S3qO4O6Q1@Q19Q3FQ1>Q1TO2Q1Kf0O4Q3Gf0Q1>Q1TQ3HQ3IQ3FQ1TQ1KO2S3rQ1>O2Q3KQ1DQ37Q1FO2S3sQ3MO2S3tQ3OQ3PQ1;Q3IQ2[Q3KQ3QQ3rQ3sQ3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1DQ3SQ1TQ37Q3AQ1;Q37O2Q1KQ1FQ3TOBQ1>Q3MQ3UO<Q1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q3_Q1;Q3`Q1;Q37O2Q3aO3Q3bQ3cO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q3tf0pB2125O4S3uO4O6Q1@Q19Q3FQ1>Q1SO2Q1Kf0O4Q3Gf0Q1>Q1SQ3HQ3IQ3FQ1SQ1KO2S3vQ1>O2Q3KQ1DQ35Q1FO2S3wQ3MO2S3xQ3OQ3PQ1;Q3IQ2[Q3KQ3QQ3vQ3wQ3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1DQ3SQ1SQ35Q3AQ1;Q35O2Q1KQ1FQ3TOBQ1>Q3MQ3UO<Q1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q3_Q1;Q3`Q1;Q35O2Q3aO3Q3bQ3cO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q3xf0pB2125O4S3yO4O6Q1@Q19Q3FQ1>Q1OO2Q1Kf0O4Q3Gf0Q1>Q1OQ3HQ3IQ3FQ1OQ1KO2S3zQ1>O2Q3KQ1DQ33Q1FO2S3{Q3MO2S3|Q3OQ3PQ1;Q3IQ2[Q3KQ3QQ3zQ3{Q3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1DQ3SQ1OQ33Q3AQ1;Q33O2Q1KQ1FQ3TOBQ1>Q3MQ3UO<Q1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q3_Q1;Q3`Q1;Q33O2Q3aO3Q3bQ3cO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q3|f0pB2125O4S3}O4O6Q1@Q19Q3FQ1>Q1KO2Q1Kf0O4Q3Gf0Q1>Q1KQ3HQ3IQ3FQ1KQ1KO2S3~Q1>O2Q3KQ1GQ3MO2S40Q3OQ3PQ1;Q3IQ2[Q3KQ3QQ3~Q1GQ3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1DQ3SQ1KQ1FQ3TQ1KQ1FQ3TOBQ1>Q3MQ3UO<Q1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q3_Q1;Q3aQ3aO3Q3bQ3cO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q40f0pB2125O4S41O4O6Q1@Q19Q3FQ1>Q1AO2Q1Kf0O4Q3Gf0Q1>Q1AQ3HQ3IQ3FQ1AQ1KO2S42Q1>O2Q3KQ1DQ3?Q1FO2S43Q3MO2S44Q3OQ3PQ1;Q3IQ2[Q3KQ3QQ42Q43Q3RQ3PQ3PQ3PQ1;Q1;Q1;Q3FQ2[Q2[Q2[Q1DQ3SQ1AQ3?Q3AQ1;Q3?O2Q1KQ1FQ3TOBQ1>Q3MQ3UO<Q1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q3_Q1;Q3`Q1;Q3?O2S45Q3aO3Q3bQ3cO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q44f0pB2125O4S46O4O6Q1@Q19Q3FQ1AQ1\O2Q1Kf0O4Q3Gf0Q1AQ1\Q3iO4O6Q1@Q19Q3FQ1AQ1YO2Q1Kf0O4Q3Gf0Q1AQ1YQ3mO4O6Q1@Q19Q3FQ1AQ1WO2Q1Kf0O4Q3Gf0Q1AQ1WQ3qO4O6Q1@Q19Q3FQ1AQ1TO2Q1Kf0O4Q3Gf0Q1AQ1TQ3uO4O6Q1@Q19Q3FQ1AQ1SO2Q1Kf0O4Q3Gf0Q1AQ1SQ3yO4O6Q1@Q19Q3FQ1AQ1OO2Q1Kf0O4Q3Gf0Q1AQ1OQ3}O4O6Q1@Q19Q42Q1Kf0O4Q3Gf0Q1AQ1KQ41O4O6Q1@Q19Q3FQ1AQ1AO2Q1Kf0O4Q3Gf0Q1AQ1AQ46O4O6Q1IQ1MQ1NQ1LQ1@Q19Q1AQ1Kf0O4Q1NQ1LQ1@Q19Q1KQ1Kf0O4Q1NQ1LQ1@Q19Q1OQ1Kf0O4Q1NQ1LQ1@Q19Q1SQ1Kf0O4Q1NQ1LQ1@Q19Q1TQ1Kf0O4Q1NQ1LQ1@Q19Q1WQ1Kf0O4Q1NQ1LQ1@Q19Q1YQ1Kf0O4Q1NQ1LQ1@Q19Q1\Q1Kf0O4Q1NQ1LQ1@Q19Q1>Q1Kf0O4Q1NQ1LQ1@Q19Q1]Q1Kf0O4Q1NQ1LQ1@Q19Q1^Q1Kf0O4Q1NQ1LQ1@Q19Q1_Q1Kf0O4Q1NQ1LQ1@Q19Q1`Q1Kf0O4Q1NQ1LQ1@Q19Q1aQ1Kf0O4Q1NQ1LQ1@Q19Q1bQ1Kf0O4Q1NQ1LQ1@Q19Q1cQ1Kf0O4Q1eO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S47Q3DO3eQ1<Q2WQ1FO2g02M[S48Q2NQ2GQ1FQ1dQ3VO1Q1JQ3VO1Q3WQ1;O1Q3XQ1;O1Q3YQ3ZQ1;O1Q3[Q3\Q3\Q3]Q3^Q1;Q45Q3bQ3aO4Q3dO7Q3eQ3hpB2122pB2123pB2124Q3KQ3?Q1FO2f0pB2125S49O4O6Q1<Q2UQ1FO2Q48Q2NQ2DQ1FQ49O4O6Q1<Q2SQ1FO2Q48Q2NQ2AQ1FQ49O4O6Q1<Q2QQ1FO2Q48Q2NQ2>Q1FQ49O4O6Q1<Q2OQ1FO2Q48Q2NQ1GQ1FQ49O4O6Q1<Q3CQ1FO2Q48Q2NQ1FQ1FQ49O4O6Q1<Q2HQ1FO2Q48Q1CQ2GQ1FQ49O4O6Q1<Q2EQ1FO2Q48Q1CQ2DQ1FQ49O4O6Q1<Q2BQ1FO2Q48Q1CQ2AQ1FQ49O4O6Q1<Q2?Q1FO2Q48Q1CQ2>Q1FQ49O4O6Q1<Q1HQ1FO2Q48Q1CQ1GQ1FQ49O4O6Q1<Q3BQ1FO2Q48Q1CQ1FQ1FQ49O4O6Q1IQ1MQ47g00:ES4:Q1Lg02NBS4;g00BBS4<Q4<Q4<Q4<Q4<Q4<Q4<Q4<g00BaO1O1O1O1O1O1O1O1S4=Q1CO2Q4;Q4=Q2NO2O3O3eQ1IQ1Mg00Dcf0O1Q4:Q1Lg00IkS4>Q1BO1Q4>Q2MO1O3O3ei261rpB0126o").
Qed.

Definition rnd_bytes (d : EntryDraw) : list byte := at_random_bytes (ed_random d).
Lemma rnd_bytes_length : forall d, length (rnd_bytes d) = 16%nat.
Proof. reflexivity. Qed.

Lemma rnd_bytes_split : forall d,
  rnd_bytes d = le8 (Z_to_bv 64 (draw_canary d)) ++ le8 (Z_to_bv 64 (draw_secret d)).
Proof. intros d. apply at_random_bytes_split. Qed.

Definition entry_atop (en : ExecEntry) : Z := (bv_unsigned (en_sp en) - stack_max_size)%Z.
Definition entry_secret (en : ExecEntry) : Z := draw_secret (en_draw en).
Definition entry_canary (en : ExecEntry) : Z := draw_canary (en_draw en).




Lemma geom_of_launch : forall v inp (sp brk mbase : word) draw,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  geom_ok (kb_rseq (in_kernel inp)) sp (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp).
Proof.
  intros v inp sp brk mbase draw Hok.
  cbn [entry_launch_ok_va] in Hok.
  destruct Hok as (_ & (_ & _ & Hhi) & _).
  unfold launch_sp_hi, align_down16 in Hhi. unfold geom_ok, head_len, lsb.
  pose proof (Z.mod_pos_bound
    (bv_unsigned (ed_top draw) - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp) (in_execfn inp)))
    16 ltac:(lia)) as Hm.
  lia.
Qed.

Lemma top_of_launch : forall inp (sp brk mbase : word) draw,
  entry_launch_ok_va Sv48 (mkEntry sp brk mbase draw) inp ->
  (bv_unsigned (ed_top draw) <= sp_window_hi)%Z.
Proof.
  intros inp sp brk mbase draw Hok.
  cbn [entry_launch_ok_va] in Hok.
  destruct Hok as ((_ & Htop & _) & _ & _). exact Htop.
Qed.

Lemma block_head_size_le : forall rseq argv envp,
  (Z.of_nat (block_head_size rseq argv envp)
   <= 8 * Z.of_nat (length argv) + 8 * Z.of_nat (length envp) + 512)%Z.
Proof.
  intros rseq argv envp.
  unfold block_head_size, block_items, auxv_size, auxv_count.
  pose proof (Nat.mod_upper_bound
                (length argv + length envp + 3) 2 ltac:(lia)).
  destruct rseq; lia.
Qed.

Lemma launch_sp_le_top : forall inp (top sp : word),
  valid_launch_sp top inp sp ->
  (bv_unsigned sp <= bv_unsigned top)%Z.
Proof.
  intros inp top sp [_ [_ Hhi]].
  unfold launch_sp_hi, align_down16 in Hhi.
  pose proof (Nat2Z.is_nonneg
    (launch_string_bytes (in_argv inp) (in_envp inp) (in_execfn inp))).
  pose proof (Nat2Z.is_nonneg
    (block_head_size (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp))).
  pose proof (Z.mod_pos_bound
    (bv_unsigned top - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp)
                                     (in_execfn inp))) 16 ltac:(lia)).
  lia.
Qed.

Lemma launch_top_minus_sp : forall inp (top sp : word),
  valid_launch inp ->
  valid_launch_sp top inp sp ->
  (bv_unsigned top - bv_unsigned sp <= 2101782)%Z.
Proof.
  intros inp top sp [_ Hb] [_ [Hlo _]].
  unfold launch_bytes, e2big_limit in Hb.
  unfold launch_sp_lo, align_down16 in Hlo.
  pose proof (block_head_size_le (kb_rseq (in_kernel inp))
                (in_argv inp) (in_envp inp)).
  pose proof (Z.mod_pos_bound
    (bv_unsigned top - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp)
                                     (in_execfn inp))
     - 4095) 16 ltac:(lia)).
  lia.
Qed.

Lemma page_round_up_Z_fixed : forall n,
  (n mod page_size = 0)%Z -> page_round_up_Z n = n.
Proof.
  intros n Hn. unfold page_round_up_Z, page_size in *.
  apply Z.mod_divide in Hn; [|lia]. destruct Hn as [k Hk]. subst n.
  replace (k * 4096 + 4096 - 1)%Z with (k * 4096 + 4095)%Z by lia.
  rewrite Z.div_add_l by lia.
  replace (4095 / 4096)%Z with 0%Z by reflexivity. lia.
Qed.

Lemma mmap_gap_sv48 : forall kb,
  mmap_gap Sv48 kb
  = (let g := (stack_max_size + (stack_guard_gap_bytes kb
                 + if kb_aslr kb then stack_rnd_max else 0))%Z in
     if (g <? mmap_min_gap)%Z then mmap_min_gap else g).
Proof.
  intros kb. pose proof (stack_guard_gap_bytes_bounds kb) as Hgg.
  unfold mmap_gap. cbv zeta.
  rewrite Z.mod_small
    by (unfold two_pow_64, stack_max_size, stack_rnd_max;
        destruct (kb_aslr kb); lia).
  assert (Hmax : mmap_max_gap Sv48 = 117281240296105%Z)
    by (vm_compute; reflexivity).
  rewrite !Hmax.
  unfold mmap_min_gap in *. rewrite !Z.gtb_ltb.
  destruct (kb_aslr kb); cbv beta iota delta [andb];
  [ destruct (stack_max_size
              <? stack_max_size + (stack_guard_gap_bytes kb + stack_rnd_max))%Z
      eqn:Ein
  | destruct (stack_max_size
              <? stack_max_size + (stack_guard_gap_bytes kb + 0))%Z
      eqn:Ein ];
  try apply Z.ltb_lt in Ein; try apply Z.ltb_ge in Ein;
  cbv beta iota delta [andb];
  repeat (match goal with
          | |- context [(?x <? ?y)%Z] =>
              let E := fresh "E" in destruct (x <? y)%Z eqn:E;
              [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]
          end;
          cbv beta iota delta [andb]);
  unfold stack_max_size, stack_rnd_max in *; lia.
Qed.

Lemma mmap_gap_sv48_mod : forall kb,
  (mmap_gap Sv48 kb mod page_size = 0)%Z.
Proof.
  intros kb.
  assert (H4096 : forall x : Z, ((4096 * x) mod 4096 = 0)%Z)
    by (intro x; rewrite Z.mul_comm; apply Z_mod_mult).
  rewrite mmap_gap_sv48. cbv zeta.
  unfold stack_guard_gap_bytes, mmap_min_gap, stack_max_size,
    stack_rnd_max, page_size.
  destruct (_ <? _)%Z;
    [ replace (128 * 1024 * 1024)%Z with (4096 * 32768)%Z by reflexivity;
      apply H4096 |].
  destruct (kb_aslr kb);
    [ replace (8 * 1024 * 1024
               + (4096 * stack_guard_gap_pages kb + 1073737728))%Z
        with (4096 * (264191 + stack_guard_gap_pages kb))%Z by lia
    | replace (8 * 1024 * 1024 + (4096 * stack_guard_gap_pages kb + 0))%Z
        with (4096 * (2048 + stack_guard_gap_pages kb))%Z by lia ];
    apply H4096.
Qed.

Lemma stack_window_lo_ge_sp : forall inp (sp brk0 mbase : word) draw,
  entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp ->
  (bv_unsigned sp - stack_max_size
   <= stack_window_lo (in_kernel inp) mbase draw)%Z.
Proof.
  intros inp sp brk0 mbase draw (_ & Hsp & _).
  pose proof (launch_sp_le_top inp (ed_top draw) sp Hsp).
  unfold stack_window_lo.
  apply Z.le_trans with (bv_unsigned (ed_top draw) - stack_max_size)%Z;
    [lia | apply Z.le_max_l].
Qed.

Lemma launch_base_gap_le : forall kb mbase,
  valid_launch_base Sv48 kb mbase ->
  (bv_unsigned mbase + stack_guard_gap_bytes kb
   <= va_stack_top Sv48
      - (if kb_aslr kb then 0x407ff000 else 8 * 1024 * 1024))%Z.
Proof.
  intros kb mbase (r & Hr & _ & _ & Heq).
  pose proof (stack_guard_gap_bytes_bounds kb) as Hgg.
  rewrite Heq. unfold mmap_base_of.
  assert (Hdiv : (page_size
                  | va_stack_top Sv48 - mmap_gap Sv48 kb - page_size * r)%Z).
  { apply Z.divide_sub_r; [apply Z.divide_sub_r|].
    - exists 34359738368%Z. vm_compute. reflexivity.
    - apply Z.mod_divide; [unfold page_size; lia|]. apply mmap_gap_sv48_mod.
    - exists r. unfold page_size. lia. }
  rewrite page_round_up_Z_fixed
    by (apply Z.mod_divide; [unfold page_size; lia | exact Hdiv]).
  rewrite mmap_gap_sv48. cbv zeta.
  unfold mmap_min_gap, va_stack_top, sp_window_hi, stack_max_size,
    stack_rnd_max, page_size in *.
  destruct (kb_aslr kb); cbv beta iota;
  repeat (match goal with
          | |- context [(?x <? ?y)%Z] =>
              let E := fresh "E" in destruct (x <? y)%Z eqn:E;
              [ apply Z.ltb_lt in E | apply Z.ltb_ge in E ]
          end;
          cbv beta iota);
  lia.
Qed.

Lemma stack_window_lo_valid : forall inp (sp brk0 mbase : word) draw,
  valid_launch inp ->
  entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp ->
  (stack_window_lo (in_kernel inp) mbase draw
   <= bv_unsigned sp + 2244095 - stack_max_size)%Z.
Proof.
  intros inp sp brk0 mbase draw Hlaunch (Htop & Hsp & Hbase).
  pose proof (launch_top_minus_sp inp (ed_top draw) sp Hlaunch Hsp) as Hd.
  pose proof (launch_base_gap_le (in_kernel inp) mbase Hbase) as Hg.
  destruct Htop as (_ & Hhi & Hlo).
  unfold stack_window_lo, stack_max_size,
    va_stack_top, sp_window_hi, stack_rnd_max, page_size in *.
  destruct (kb_aslr (in_kernel inp)); cbv beta iota in Hg, Hlo;
    apply Z.max_lub; lia.
Qed.
