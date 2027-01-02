(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the closing theorems over the ASan record of exit's prefix contract, of
   printf_common's two contracts and of __towrite's contract; the premises of the first restate
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AF_atexit.v (lines 56, 87-88: atx_addr
   and the statement of atx_exit_munch); pcw_side and the proofs of printf_common_d_w and printf_common_toobig_w follow
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_printf_formats.v (lines 49-64, 80-89,
   91-100: pci and the proofs of printf_common_d_spec and printf_common_toobig_spec), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; in a module P5pc, the walk of printf_common for any build of the ASan
   family over code hypotheses, its callees (internal_strlen, internal_strchr, internal_memset, format_get_value_size
   and __asan_region_is_poisoned) as contract hypotheses and the strings it reads as one fact, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_printf_lib.v (lines 28-33, 36-37,
   39-40, 42-46, 48-63, 66-74, 77-79, 82-98, 101-107, 110-112, 115-118, 121-123, 125-127, 129-132, 134-136, 138-140,
   142-149: norm_sub, zs, le1_unsigned8, unsigned_lit8, bytes_eq_of_unsigned, rw_cells_recell_mid, recell (cbn and
   reflexivity in place of cbv and vm_compute), rw_cells_join, chunk_split, chunk_join, u8arr_of_chunk, zcells0,
   B_FLAGS, B_JZT, B_CCSS, B_AEFG, B_CS, B_CSB and B_SS, these 19 not renamed, and flags_bytes, jzt_bytes, ccss_bytes,
   aefg_bytes, cs_bytes, csb_bytes and ss_bytes, these 7 renamed with pcw_, with addresses as parameters and the steps
   of img_str inline, noz_tac (cbn in place of cbv), flags_noz, jzt_noz, ccss_noz, aefg_noz, cs_noz, csb_noz, ss_noz
   and dioux_noz (over fgvs.B_DIOUX));
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg, written
   out with the image's bounds as parameters);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_printf_common.v (lines 28-684: the
   sections CANSEC1 and PC, their definitions and lemmas renamed with pcw_, over code hypotheses for any build), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; and copied from
   projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer15internal_strlenEPKc_c.v (lines 50-59: the
   statement of istrlen_c), projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer15internal_strchrEPKci_c.v
   (lines 57-67: the statement of istrchr_c),
   projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/__sanitizer_internal_memset_c.v (lines 118-127: the statement of
   imemset_specZ_c), projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/_ZL21format_get_value_sizecPKcb_c.v (lines 71-80:
   the statement of fgvs_c) and projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/__asan_region_is_poisoned_c.v (lines
   48-50, 52, 54, 68-82: rt_got, rt_shbase, rt_layout and the statement of rip_c), over field Variables in place of
   the record's fields, the statements as contract hypotheses with rng_aimg written out; in the lemmas pcw_BL_ok,
   pcw_L_entry, pcw_L_head, pcw_cfacts, pcw_sfacts, pcw_L_dirB, pcw_L_last, pcw_BND_ok, pcw_LS_E, pcw_LS_C and
   pcw_L_dirS, the theorems pcw_printf_common_int1 and pcw_printf_common_str1 and the tactic unland, a goal of
   numerals alone closed by a boolean computation (zg5), not lia. *)
(* Modified by Theorem Labs, 2026-12: 20 Local redefinitions of tactics from Stdlib's Zify, PreOmega
   and Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 4 comments are reworded. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ITreeA StepF
  SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import CodeAt P5w.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import exit_c.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun Stdio_pure.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require MachineStepsAndNumberGoals
  Image.
Import MachineStepsAndNumberGoals.ZBridge Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo SymStep SharedWalkSteps SymPort
  SymAmo SymAmoAdd SymStep1 SymData SymCall SymRet SymZc SymZb SymAcc SymStore SymShadow.
Import OffsetPair OffsetLo SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2 SymPort
  SymAmo SymAmoAdd SymStep1 SymData SymCall SymRet SymZc SymZb SymAcc SymStore SymShadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import _ZN11__sanitizer15internal_strlenEPKc_c
  _ZN11__sanitizer15internal_strchrEPKci_c __sanitizer_internal_memset_c __asan_region_is_poisoned_c
  _ZL21format_get_value_sizecPKcb_c _ZL13printf_commonPvPKcS__c.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac zs_idioms_in H ::= SFModel.zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Module P5pc.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun Stdio_pure.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Image.
Import MachineStepsAndNumberGoals.ZBridge Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SymPort SymAmo
  SymAmoAdd SymStep1 SymData SymCall SymRet SymZc SymZb SymAcc SymStore SymShadow.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymData SymCall SymRet SymZc SymZb SymAcc SymStore SymShadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import _ZN11__sanitizer15internal_strlenEPKc_c
  _ZN11__sanitizer15internal_strchrEPKci_c __sanitizer_internal_memset_c __asan_region_is_poisoned_c
  _ZL21format_get_value_sizecPKcb_c _ZL13printf_commonPvPKcS__c.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
(* A goal with no evar and no variable is closed by a boolean computation over its numerals (Z.leb, Z.ltb, Z.eqb),
   not by lia; any other goal goes to lia. *)
Local Ltac zg5_go :=
  lazymatch goal with
  | |- _ /\ _ => split; zg5_go
  | |- (_ <= _)%Z => apply (proj1 (Z.leb_le _ _)); reflexivity
  | |- (_ < _)%Z => apply (proj1 (Z.ltb_lt _ _)); reflexivity
  | |- ~ (@eq Z _ _) => apply (proj1 (Z.eqb_neq _ _)); reflexivity
  end.
Local Ltac zg5 :=
  lazymatch goal with |- ?g =>
    tryif (assert_fails (idtac; has_evar g); assert_fails (idtac; match g with context [?x] => is_var x end))
    then zg5_go else lia
  end.

(* Kit: copies of names of two modules I_printf_lib that the walk uses: the one in AsanW/KitCore.v, a large kit, and the
   one in ck/C7_6.v, which loads the image of the ASan build. *)
Section KPC1. Context {rc : runConstT}.
Lemma unsigned_lit8 : forall z, (0 <= z < 256)%Z -> bv_unsigned (Z_to_bv 8 z) = z.
Proof using . ltac2:(PinC.pin_clear []). intros z Hz. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus.
  cbn. lia. Qed.
Lemma bytes_eq_of_unsigned : forall (l1 l2 : list byte), map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof using . ltac2:(PinC.pin_clear []).
  induction l1 as [|b1 l1 IH]; intros [|b2 l2] H; cbn in H; try discriminate; [reflexivity|].
  injection H as H1 H2. f_equal; [apply bv_eq; exact H1 | apply IH; exact H2].
Qed.
Lemma rw_cells_recell_mid : forall segs m A pre mid post mid',
  rw_cells segs m A (pre ++ mid ++ post) -> cells_wf mid' ->
  map bv_unsigned (cells_bytes mid') = map bv_unsigned (cells_bytes mid) ->
  rw_cells segs m A (pre ++ mid' ++ post).
Proof using . ltac2:(PinC.pin_clear []).
  intros segs m A pre mid post mid' RW WF E.
  apply bytes_eq_of_unsigned in E.
  destruct RW as [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [W1 W23]. apply cells_wf_app in W23. destruct W23 as [W2 W3].
  assert (SZ : cells_size mid' = cells_size mid).
  { rewrite <- (cells_bytes_length mid' WF), <- (cells_bytes_length mid W2), E. reflexivity. }
  split; [split|].
  - apply cells_wf_app. split; [exact W1|]. apply cells_wf_app. split; assumption.
  - rewrite !cells_bytes_app in *. rewrite E. exact Hb.
  - rewrite !cells_size_app in *. rewrite SZ. exact Hw.
Qed.
Lemma le1_unsigned8 : forall b : byte, le1 (Z_to_bv 64 (bv_unsigned b)) = [b].
Proof using . ltac2:(PinC.pin_clear []). intros b. exact (le1_zxb b). Qed.
Lemma rw_cells_join : forall segs m A B cs1 cs2,
  rw_cells segs m A cs1 -> rw_cells segs m B cs2 -> B = (A + Z.of_nat (cells_size cs1))%Z -> rw_cells segs m A (cs1 ++
    cs2).
Proof using . ltac2:(PinC.pin_clear []). intros segs m A B cs1 cs2 H1 H2 ->. apply (proj2 (rw_cells_app segs m A cs1
  cs2)). split; assumption. Qed.
Lemma u8arr_of_chunk : forall segs m A cs, rw_cells segs m A cs ->
  exists bs, u8arr segs m A bs /\ length bs = cells_size cs.
Proof using . ltac2:(PinC.pin_clear []).
  intros segs m A cs H. destruct (rw_cells_forget segs m A cs H) as [junk Hj].
  exists junk. split; [eapply u8arr_of_rw_cells; exact Hj|].
  destruct Hj as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [Hl _]. exact Hl.
Qed.
End KPC1.
Ltac recell H k len mid' :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs =>
    let pre := eval cbn [firstn] in (firstn k cs) in
    let mid := eval cbn [firstn skipn] in (firstn len (skipn k cs)) in
    let post := eval cbn [skipn Nat.add] in (skipn (k + len) cs) in
    change (rw_cells segs m A cs) with (rw_cells segs m A (pre ++ mid ++ post)) in H;
    apply (rw_cells_recell_mid segs m A pre mid post mid') in H;
    [ cbn [app] in H | cbn; repeat split; reflexivity | reflexivity ]
  end.
Ltac norm_sub :=
  repeat match goal with
  | |- context [Z.sub (bv_unsigned ?x) ?c] => is_Zlit c; let v := eval vm_compute in (- c)%Z in
        replace (Z.sub (bv_unsigned x) c) with (Z.add (bv_unsigned x) v) by lia
  end.
Ltac chunk_split H k H2 :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs =>
    let cs1 := eval cbn [firstn] in (firstn k cs) in
    let cs2 := eval cbn [skipn] in (skipn k cs) in
    change (rw_cells segs m A cs) with (rw_cells segs m A (cs1 ++ cs2)) in H;
    apply (proj1 (rw_cells_app segs m A cs1 cs2)) in H; destruct H as [H H2];
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul] in H2;
    lazymatch type of H2 with rw_cells _ _ (Z.add (Z.add ?b ?c) ?d) _ =>
      let v := eval vm_compute in (Z.add c d) in
      replace (Z.add (Z.add b c) d) with (Z.add b v) in H2 by lia
    | _ => idtac end
  end.
Ltac chunk_join H H2 :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs1 => lazymatch type of H2 with rw_cells _ _ ?B ?cs2 =>
    pose proof (rw_cells_join segs m A B cs1 cs2 H H2 ltac:(cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat
      Pos.succ Pos.add Pos.mul]; lia)) as Hj;
    clear H H2; cbn [app] in Hj; rename Hj into H
  end end.
Notation zcells0 :=
  ([C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0)
     3)]) (only parsing).
Definition B_FLAGS : list byte := [Z_to_bv 8 39; Z_to_bv 8 45; Z_to_bv 8 43; Z_to_bv 8 32; Z_to_bv 8 35; Z_to_bv 8 48].
Definition B_JZT : list byte := [Z_to_bv 8 106; Z_to_bv 8 122; Z_to_bv 8 116; Z_to_bv 8 76; Z_to_bv 8 113].
Definition B_CCSS : list byte := [Z_to_bv 8 99; Z_to_bv 8 67; Z_to_bv 8 115; Z_to_bv 8 83].
Definition B_AEFG : list byte := [Z_to_bv 8 97; Z_to_bv 8 65; Z_to_bv 8 101; Z_to_bv 8 69; Z_to_bv 8 102; Z_to_bv 8 70;
  Z_to_bv 8 103; Z_to_bv 8 71].
Definition B_CS : list byte := [Z_to_bv 8 67; Z_to_bv 8 83].
Definition B_CSB : list byte := [Z_to_bv 8 99; Z_to_bv 8 115; Z_to_bv 8 91].
Definition B_SS : list byte := [Z_to_bv 8 115; Z_to_bv 8 83].
Ltac noz_tac :=
  apply Forall_forall; let b := fresh "b" in let Hb := fresh "Hb" in intros b Hb;
  repeat (destruct Hb as [<-|Hb]; [cbn; discriminate|]); destruct Hb.
Section KPC2. Context {rc : runConstT}.
Lemma flags_noz : Forall (fun b : byte => bv_unsigned b <> 0%Z) B_FLAGS. Proof using . ltac2:(PinC.pin_clear []).
  noz_tac. Qed.
Lemma jzt_noz : Forall (fun b : byte => bv_unsigned b <> 0%Z) B_JZT. Proof using . ltac2:(PinC.pin_clear []). noz_tac.
  Qed.
Lemma ccss_noz : Forall (fun b : byte => bv_unsigned b <> 0%Z) B_CCSS. Proof using . ltac2:(PinC.pin_clear []). noz_tac.
  Qed.
Lemma aefg_noz : Forall (fun b : byte => bv_unsigned b <> 0%Z) B_AEFG. Proof using . ltac2:(PinC.pin_clear []). noz_tac.
  Qed.
Lemma cs_noz : Forall (fun b : byte => bv_unsigned b <> 0%Z) B_CS. Proof using . ltac2:(PinC.pin_clear []). noz_tac.
  Qed.
Lemma csb_noz : Forall (fun b : byte => bv_unsigned b <> 0%Z) B_CSB. Proof using . ltac2:(PinC.pin_clear []). noz_tac.
  Qed.
Lemma ss_noz : Forall (fun b : byte => bv_unsigned b <> 0%Z) B_SS. Proof using . ltac2:(PinC.pin_clear []). noz_tac.
  Qed.
Lemma dioux_noz : Forall (fun b : byte => bv_unsigned b <> 0%Z) fgvs.B_DIOUX. Proof using . ltac2:(PinC.pin_clear []).
  noz_tac. Qed.
End KPC2.

(** _ZL13printf_commonPvPKcS_: 2228 bytes, 557 instructions, the same in the ASan and ASan+UBSan builds. *)
Definition printf_common_items (s__ZN11__sanitizer15internal_strlenEPKc d_112 d_200 d_220 s___sanitizer_internal_memset
  s__ZN11__sanitizer14internal_atollEPKc s__ZN11__sanitizer15internal_strchrEPKci d_652 d_724 d_792 d_812
  s__ZL21format_get_value_sizecPKcb c_920 d_980 d_1044 s__ZN11__sanitizer16internal_strnlenEPKcm c_1312
  s___asan_region_is_poisoned s__ZN6__asan23IsInterceptorSuppressedEPKc s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  s__ZN11__sanitizer10StackTrace12GetCurrentPcEv d_1548 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
  s__ZN6__asan18ReportGenericErrorEmmmmbmjb d_2160 d_2164 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_2188
  s__ZN11__sanitizer6ReportEPKcz c_2204 : Z) : list item :=
  [IW 0x81010113; IW 0x7e113423; IW 0x7e813023; IW 0x7c913c23; IW 0x7d213823; IW 0x7d313423; IW 0x7d413023;
   IW 0x7b513c23; IW 0x7b613823; IW 0x7b713423; IW 0x7b813023; IW 0x79913c23; IW 0x79a13823; IW 0x79b13423;
   IW 0x7f010413; IW 0xf3010113; IW 0x00060a93; IW 0x00058993; IW 0x00050b93; IW 0x80040c13; IW 0xf78c0c13;
   IW 0x00058513; IJ 1 s__ZN11__sanitizer15internal_strlenEPKc; IW 0x00150913; IW 0xfff9c593; IW 0x0d25e4e3;
   IW 0x04000593; IW 0x12b57ae3; IA 11 d_112; IL (load_word 3 11 11) d_112 4; IW 0x0005b583; IW 0x01350633;
   IW 0x0039d513; IW 0x00365693; IW 0x00a58533; IW 0x00d585b3; IW 0xff857693; IW 0xff85f713; IW 0x0006b683;
   IW 0x00073703; IW 0x00d766b3; IW 0x100692e3; IW 0x00001537; IW 0x40a40533; IW 0x75753823; IW 0x0009c503;
   IW 0x02050ae3; IW 0x00001537; IW 0x80040593; IW 0xf8058593; IA 12 d_200; IW 0xfff00d13; IW 0x02500d93;
   IW 0x00900b93; IW 0x00a00913; IA 13 d_220; IW 0x8085051b; IL (load_word 3 25 12) d_200 28;
   IL (addi_word 20 13) d_220 12; IW 0x00a58533; IW 0x000015b7; IW 0x40b405b3; IW 0x74a5b423; IW 0x0180006f;
   IW 0x00800513; IW 0x16ab14e3; IW 0x008a8a93; IW 0x0009c503; IW 0x7c050e63; IW 0x019c3023; IW 0xff9c3023;
   IW 0xff9c3423; IW 0xff9c3823; IW 0xff9c3c23; IW 0x80040513; IW 0xf5850513; IW 0x02800613; IW 0x00000593;
   IJ 1 s___sanitizer_internal_memset; IW 0xffac3423; IW 0x0009c503; IW 0x01b50a63; IW 0x0a050063; IW 0x00100513;
   IW 0x00a989b3; IW 0xfedff06f; IW 0xff3c3823; IW 0x0019c503; IW 0x01b51863; IW 0x00200513; IW 0x00a989b3;
   IW 0xfd5ff06f; IW 0x76050e63; IW 0xfd050513; IW 0x00198993; IW 0x02abe863; IW 0x00098513;
   IJ 1 s__ZN11__sanitizer14internal_atollEPKc; IW 0x00098593; IW 0x0005c603; IW 0xfd060693; IW 0x00158593;
   IW 0xff26eae3; IW 0x02400693; IW 0x00d61663; IW 0xfeac2623; IW 0x00058993; IW 0xfff98613; IW 0x0009c583;
   IW 0x00060493; IW 0x000a0513; IJ 1 s__ZN11__sanitizer15internal_strchrEPKci; IW 0x00198993; IW 0x00148613;
   IW 0xfe0514e3; IW 0xfff9c503; IW 0x02a00593; IW 0x02b51063; IW 0x00100513; IW 0x00ac0023; IW 0x0009c503;
   IW 0x0440006f; IW 0x004c4503; IW 0x0c051863; IW 0x6780006f; IW 0xfff98993; IW 0x000c0023; IW 0x0009c503;
   IW 0xfd050593; IW 0x02bbe263; IW 0x00098513; IJ 1 s__ZN11__sanitizer14internal_atollEPKc; IW 0xfeac2023;
   IW 0x0014c503; IW 0x00148993; IW 0xfd050593; IW 0x00098493; IW 0xff25e8e3; IW 0x02e00593; IW 0x04b51c63;
   IW 0x0019c503; IW 0x02a00593; IW 0x16b51263; IW 0x00100513; IW 0x00ac00a3; IW 0x0029c503; IW 0xfd050513;
   IW 0x00298b13; IW 0x02abec63; IW 0x000b0513; IJ 1 s__ZN11__sanitizer14internal_atollEPKc; IW 0x000b0593;
   IW 0x0005c603; IW 0xfd060693; IW 0x00158593; IW 0xff26eae3; IW 0x02400693; IW 0x00d61a63; IW 0xfeac2623;
   IW 0x00058b13; IW 0x0080006f; IW 0x00098b13; IW 0x000b4583; IA 10 d_652; IL (addi_word 10 10) d_652 4;
   IJ 1 s__ZN11__sanitizer15internal_strchrEPKci; IW 0x000b4583; IW 0x0a050a63; IW 0x00bc0123; IW 0x001b0b13;
   IW 0x000b4503; IW 0x001b0993; IW 0xff3c3c23; IW 0x00ac0223; IW 0x5a050863; IW 0xfe8c2503; IW 0x63a51663;
   IW 0xfecc2503; IW 0x63a51263; IW 0x000c4503; IW 0x00050e63; IA 10 d_724; IL (addi_word 10 10) d_724 4;
   IW 0x06400593; IJ 1 s__ZN11__sanitizer15internal_strchrEPKci; IW 0x5a051463; IW 0x008a8a93; IW 0x001c4503;
   IW 0x00050e63; IA 10 d_724; IL (addi_word 10 10) d_724 4; IW 0x06400593;
   IJ 1 s__ZN11__sanitizer15internal_strchrEPKci; IW 0x58051e63; IW 0x008a8a93; IW 0x004c4583; IW 0x06d00513;
   IW 0xdea58ce3; IA 10 d_792; IL (addi_word 10 10) d_792 4; IJ 1 s__ZN11__sanitizer15internal_strchrEPKci;
   IW 0x004c4b83; IW 0x04050863; IA 10 d_812; IL (addi_word 10 10) d_812 4; IW 0x000b8593;
   IJ 1 s__ZN11__sanitizer15internal_strchrEPKci; IW 0x00400b13; IW 0xffe00493; IW 0x08050863; IW 0x00900b93;
   IW 0x0c40006f; IW 0x06c00613; IW 0x00c58663; IW 0x06800613; IW 0xf4c596e3; IW 0x00cc0123; IW 0x001b4503;
   IW 0xf2c51ee3; IW 0x00cc01a3; IW 0x002b0b13; IW 0xf35ff06f; IW 0x00100613; IW 0x000b8513; IW 0x80040593;
   IW 0xf7a58593; IJ 1 s__ZL21format_get_value_sizecPKcb; IW 0x00050b13; IW 0x00900b93; IW 0x08051a63; IJ 0 c_920;
   IW 0x00198b13; IW 0x000c00a3; IW 0x000b4503; IW 0xfd050513; IW 0xecabeee3; IW 0x000b0513;
   IJ 1 s__ZN11__sanitizer14internal_atollEPKc; IW 0xfeac2223; IW 0x0019c503; IW 0x00198b13; IW 0xfd050513;
   IW 0x000b0993; IW 0xff2568e3; IW 0xeb9ff06f; IA 10 d_980; IL (addi_word 10 10) d_980 4; IW 0x000b8593;
   IJ 1 s__ZN11__sanitizer15internal_strchrEPKci; IW 0x00900b93; IW 0x4c050663; IW 0x002c4503; IW 0x00050c63;
   IW 0x06c00593; IW 0x4ab51e63; IW 0x003c4503; IW 0x00050863; IJ 0 c_920; IW 0x00100b13; IW 0xfff00493;
   IW 0x004c4583; IA 10 d_1044; IL (addi_word 10 10) d_1044 4; IJ 1 s__ZN11__sanitizer15internal_strchrEPKci;
   IW 0x00050463; IW 0x00048b13; IW 0x004c4583; IW 0x06e00513; IW 0x06a59263; IW 0x000abb83; IW 0xfffbc513;
   IW 0x21656863; IW 0xfbfb0513; IW 0x008a8a93; IW 0xfc000593; IW 0x26b56a63; IA 10 d_112;
   IL (load_word 3 10 10) d_112 4; IW 0x017b0633; IW 0x00053583; IW 0x003bd513; IW 0xfff60613; IW 0x00365693;
   IW 0x00a58533; IW 0x00d585b3; IW 0xff857693; IW 0xff85f713; IW 0x0006b683; IW 0x00073703; IW 0x00d766b3;
   IW 0x2c069863; IW 0x00900b93; IW 0xc7dff06f; IW 0xffe00513; IW 0xc6ab08e3; IW 0x03ab1c63; IW 0x000abb03;
   IW 0x008a8a93; IW 0xc60b02e3; IW 0x001c4503; IW 0xc4051ee3; IW 0xfe4c2583; IW 0x06b05663; IW 0x000b0513;
   IJ 1 s__ZN11__sanitizer16internal_strnlenEPKcm; IW 0xfe4c2583; IW 0x00b53bb3; IW 0x01750bb3; IW 0x0600006f;
   IA 10 d_724; IL (addi_word 10 10) d_724 4; IJ 1 s__ZN11__sanitizer15internal_strchrEPKci; IW 0x02050263;
   IW 0x01000513; IW 0x00ab0663; IW 0x00c00513; IW 0xc0ab18e3; IW 0x00fa8a93; IW 0xff0afa93; IW 0x010a8a93;
   IW 0xc0dff06f; IW 0xfffb0513; IW 0x00200593; IW 0xbeb56ee3; IW 0x00800513; IW 0xbeab0ae3; IW 0x00400513;
   IW 0xbeab06e3; IJ 0 c_1312; IW 0x000b0513; IJ 1 s__ZN11__sanitizer15internal_strlenEPKc; IW 0x00150b93;
   IW 0xfffb4513; IW 0x25756e63; IW 0xfbfb8513; IW 0xfbf00593; IW 0x2ca5f063; IA 10 d_112;
   IL (load_word 3 10 10) d_112 4; IW 0x017b0633; IW 0x00053583; IW 0x003b5513; IW 0xfff60613; IW 0x00365693;
   IW 0x00a58533; IW 0x00d585b3; IW 0xff857693; IW 0xff85f713; IW 0x0006b683; IW 0x00073703; IW 0x00d766b3;
   IW 0xf00688e3; IW 0x00058683; IW 0x00767613; IW 0x00d03733; IW 0x00d62633; IW 0x00164613; IW 0x00c77633;
   IW 0x00b57a63; IW 0x00054683; IW 0x00150513; IW 0x00c6e633; IW 0xfeb51ae3; IW 0x0ff67513; IW 0xec050ee3;
   IW 0x000b0513; IW 0x000b8593; IJ 1 s___asan_region_is_poisoned; IW 0xec0506e3; IW 0x00050b13; IW 0x00001537;
   IW 0x40a40533; IW 0x75053503; IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0xea051ae3;
   IJ 1 s__ZN6__asan31HaveStackTraceBasedSuppressionsEv; IW 0x26050063; IW 0x00001537; IW 0x40a40533;
   IW 0x74853483; IW 0x0004b023; IW 0x80040513; IW 0xf9050513; IW 0x00ac3423; IW 0x000c3823;
   IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv; IW 0x00050593; IA 10 d_1548;
   IL (load_word 3 10 10) d_1548 4; IW 0x02154703; IW 0x0084b023; IW 0x80040513; IW 0xf8050513; IW 0x0ff00793;
   IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513;
   IW 0xf8050513; IJ 1 s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE; IW 0x00040493;
   IW 0xe40514e3; IW 0x1fc0006f; IW 0x00001537; IW 0x40a40533; IW 0x74853483; IW 0x0004b023; IW 0x80040513;
   IW 0xf9050513; IW 0x00ac3423; IW 0x000c3823; IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv; IW 0x00050593;
   IA 10 d_1548; IL (load_word 3 10 10) d_1548 4; IW 0x02154703; IW 0x0084b023; IW 0x80040513; IW 0xf8050513;
   IW 0x0ff00793; IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
   IW 0x80040613; IW 0xf8060613; IW 0x000b8513; IW 0x000b0593;
   IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; IW 0xfbfb0513;
   IW 0x008a8a93; IW 0xfc000593; IW 0xd8b57ae3; IW 0x000b8513; IW 0x000b0593; IJ 1 s___asan_region_is_poisoned;
   IW 0xdc0500e3; IW 0x00050b93; IW 0x00001537; IW 0x40a40533; IW 0x75053503;
   IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0xda0514e3;
   IJ 1 s__ZN6__asan31HaveStackTraceBasedSuppressionsEv; IW 0x10050e63; IW 0x00001537; IW 0x40a40533;
   IW 0x74853483; IW 0x0004b023; IW 0x80040513; IW 0xf9050513; IW 0x00ac3423; IW 0x000c3823;
   IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv; IW 0x00050593; IA 10 d_1548;
   IL (load_word 3 10 10) d_1548 4; IW 0x02154703; IW 0x0084b023; IW 0x80040513; IW 0xf8050513; IW 0x0ff00793;
   IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513;
   IW 0xf8050513; IJ 1 s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE; IW 0x00040493;
   IW 0xd2051ee3; IW 0x0b80006f; IW 0x00058683; IW 0x00767613; IW 0x00d03733; IW 0x00d62633; IW 0x00164613;
   IW 0x00c77633; IW 0x00b57a63; IW 0x00054683; IW 0x00150513; IW 0x00c6e633; IW 0xfeb51ae3; IW 0x0ff67513;
   IW 0xd00502e3; IW 0xf35ff06f; IW 0x00001537; IW 0x40a40533; IW 0x74853483; IW 0x0004b023; IW 0x80040513;
   IW 0xf9050513; IW 0x00ac3423; IW 0x000c3823; IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv; IW 0x00050593;
   IA 10 d_1548; IL (load_word 3 10 10) d_1548 4; IW 0x02154703; IW 0x0084b023; IW 0x80040513; IW 0xf8050513;
   IW 0x0ff00793; IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
   IW 0x80040613; IW 0xf8060613; IW 0x000b0513; IW 0x000b8593;
   IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; IW 0xfbfb8513;
   IW 0xfbf00593; IW 0xd4a5e4e3; IW 0xda0b9ae3; IW 0xc89ff06f; IW 0x00040493;
   IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv; IW 0x019c3423; IW 0x80040613; IW 0xf8060613; IW 0x00100713;
   IW 0x00048593; IW 0x000b8693; IW 0x000b0793; IW 0x00000813; IW 0x00000893;
   IJ 1 s__ZN6__asan18ReportGenericErrorEmmmmbmjb; IW 0x00900b93; IW 0x8d1ff06f; IW 0x00040493;
   IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv; IW 0x019c3423; IW 0x80040613; IW 0xf8060613; IW 0x00048593;
   IW 0x000b0693; IW 0x00000713; IW 0x000b8793; IW 0xfc9ff06f; IW 0x0009c683; IW 0x08068063; IA 10 d_2160;
   IA 11 d_2164; IL (addi_word 10 10) d_2160 8; IL (addi_word 12 11) d_2164 8; IW 0x20300593; IW 0x00000713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_2188; IL (addi_word 10 10) d_2188 4; IW 0x00400593;
   IJ 1 s__ZN11__sanitizer6ReportEPKcz; IJ 0 c_2204; IA 10 d_2188; IL (addi_word 10 10) d_2188 4; IW 0x00400593;
   IJ 1 s__ZN11__sanitizer6ReportEPKcz; IJ 0 c_2204].

Definition printf_common_tail_items (s__ZN11__sanitizer10StackTrace12GetCurrentPcEv d_108
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE c_184
  s___asan_region_is_poisoned s__ZN6__asan23IsInterceptorSuppressedEPKc s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE c_380 : Z) : list item :=
  [IW 0x0d010113; IW 0x7e813083; IW 0x7e013403; IW 0x7d813483; IW 0x7d013903; IW 0x7c813983; IW 0x7c013a03;
   IW 0x7b813a83; IW 0x7b013b03; IW 0x7a813b83; IW 0x7a013c03; IW 0x79813c83; IW 0x79013d03; IW 0x78813d83;
   IW 0x7f010113; IW 0x00008067; IW 0x80040593; IW 0xf9058593; IW 0x80040613; IW 0xf8060613; IW 0x7ff60a13;
   IW 0x000a34a3; IW 0x00bc3423; IW 0x000c3823; IW 0x00050493; IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv;
   IW 0x00050593; IA 10 d_108; IL (load_word 3 10 10) d_108 4; IW 0x02154703; IW 0x008a34a3; IW 0x80040513;
   IW 0xf8050513; IW 0x0ff00793; IW 0x00040613; IW 0x00000693;
   IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040613; IW 0xf8060613; IW 0x00098513;
   IW 0x00090593; IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
   IW 0x00048513; IW 0x04000593; IW 0xecb4ea63; IW 0x02091e63; IJ 0 c_184; IW 0x00058683; IW 0x00767613;
   IW 0x00d03733; IW 0x00d62633; IW 0x00164613; IW 0x00c77633; IW 0x00b57a63; IW 0x00054683; IW 0x00150513;
   IW 0x00c6e633; IW 0xfeb51ae3; IW 0x0ff67513; IW 0xec050863; IW 0x00098513; IW 0x00090593;
   IJ 1 s___asan_region_is_poisoned; IW 0xec050063; IW 0x00050a13; IW 0x000b8513;
   IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0xea051863;
   IJ 1 s__ZN6__asan31HaveStackTraceBasedSuppressionsEv; IW 0x08050663; IW 0x80040513; IW 0xf9050513;
   IW 0x80040593; IW 0xf8058593; IW 0x7ff58493; IW 0x0004b4a3; IW 0x00ac3423; IW 0x000c3823;
   IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv; IW 0x00050593; IA 10 d_108; IL (load_word 3 10 10) d_108 4;
   IW 0x02154703; IW 0x0084b4a3; IW 0x80040513; IW 0xf8050513; IW 0x0ff00793; IW 0x00040613; IW 0x00000693;
   IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513; IW 0xf8050513;
   IJ 1 s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE; IW 0x00040b13; IW 0xe4051263;
   IJ 0 c_380].
Local Ltac acc_hint ::= first [ acc_zrg | acc_hint_shadow2 ].
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact
  H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPC.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za : Z.
Variables g__ZN11__sanitizer21common_flags_dont_useE s__ZN11__sanitizer21common_flags_dont_useE
  s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address s__ZN6__asan10kMidMemBegE
  s__ZN6__asan10kMidMemEndE s__ZN6__asan11kHighMemEndE : Z.
Variables s__ZN11__sanitizer15internal_strlenEPKc s___sanitizer_internal_memset s__ZN11__sanitizer14internal_atollEPKc
  s__ZN11__sanitizer15internal_strchrEPKci s__ZL21format_get_value_sizecPKcb s__ZN11__sanitizer16internal_strnlenEPKcm
  s___asan_region_is_poisoned s__ZN6__asan23IsInterceptorSuppressedEPKc s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  s__ZN11__sanitizer10StackTrace12GetCurrentPcEv s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
  s__ZN6__asan18ReportGenericErrorEmmmmbmjb s__ZN11__sanitizer11CheckFailedEPKciS1_yy s__ZN11__sanitizer6ReportEPKcz :
  Z.
Variables d_200 d_220 d_652 d_724 d_792 d_812 d_980 d_1044 d_2160 d_2164 d_2188 : Z.
Hypothesis ZCA : code_at segs za (fill za (printf_common_items s__ZN11__sanitizer15internal_strlenEPKc
  (g__ZN11__sanitizer21common_flags_dont_useE + 0x10) d_200 d_220 s___sanitizer_internal_memset
  s__ZN11__sanitizer14internal_atollEPKc s__ZN11__sanitizer15internal_strchrEPKci d_652 d_724 d_792 d_812
  s__ZL21format_get_value_sizecPKcb (za + 0x8b4) d_980 d_1044 s__ZN11__sanitizer16internal_strnlenEPKcm (za + 0xa78)
  s___asan_region_is_poisoned s__ZN6__asan23IsInterceptorSuppressedEPKc s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  s__ZN11__sanitizer10StackTrace12GetCurrentPcEv g__ZN11__sanitizer21common_flags_dont_useE
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
  s__ZN6__asan18ReportGenericErrorEmmmmbmjb d_2160 d_2164 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_2188
  s__ZN11__sanitizer6ReportEPKcz (za + 0x8ec))).
Hypothesis ZOK : items_okb za 0 (printf_common_items s__ZN11__sanitizer15internal_strlenEPKc
  (g__ZN11__sanitizer21common_flags_dont_useE + 0x10) d_200 d_220 s___sanitizer_internal_memset
  s__ZN11__sanitizer14internal_atollEPKc s__ZN11__sanitizer15internal_strchrEPKci d_652 d_724 d_792 d_812
  s__ZL21format_get_value_sizecPKcb (za + 0x8b4) d_980 d_1044 s__ZN11__sanitizer16internal_strnlenEPKcm (za + 0xa78)
  s___asan_region_is_poisoned s__ZN6__asan23IsInterceptorSuppressedEPKc s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  s__ZN11__sanitizer10StackTrace12GetCurrentPcEv g__ZN11__sanitizer21common_flags_dont_useE
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
  s__ZN6__asan18ReportGenericErrorEmmmmbmjb d_2160 d_2164 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_2188
  s__ZN11__sanitizer6ReportEPKcz (za + 0x8ec)) = true.
Hypothesis ZCA2 : code_at segs (za + 0x8ec) (fill (za + 0x8ec) (printf_common_tail_items
  s__ZN11__sanitizer10StackTrace12GetCurrentPcEv g__ZN11__sanitizer21common_flags_dont_useE
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE (za + 0xa8)
  s___asan_region_is_poisoned s__ZN6__asan23IsInterceptorSuppressedEPKc s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE (za + 0xa90))).
Hypothesis ZOK2 : items_okb (za + 0x8ec) 0 (printf_common_tail_items s__ZN11__sanitizer10StackTrace12GetCurrentPcEv
  g__ZN11__sanitizer21common_flags_dont_useE s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE (za + 0xa8)
  s___asan_region_is_poisoned s__ZN6__asan23IsInterceptorSuppressedEPKc s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE (za + 0xa90)) = true.
Hypothesis ZNI : forall s1 s2 : Z, (img_hi <= s1)%Z -> no_image segs s1 s2.
Hypothesis ZRG_g__ZN11__sanitizer21common_flags_dont_useE : (img_lo <= g__ZN11__sanitizer21common_flags_dont_useE /\
  g__ZN11__sanitizer21common_flags_dont_useE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s___asan_shadow_memory_dynamic_address : (img_lo <= s___asan_shadow_memory_dynamic_address /\
  s___asan_shadow_memory_dynamic_address + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asan11kHighMemEndE : (img_lo <= s__ZN6__asan11kHighMemEndE /\ s__ZN6__asan11kHighMemEndE + 0x1000
  <= img_hi)%Z.
Hypothesis ZRG_d_200 : (img_lo <= d_200 /\ d_200 + 0x1000 <= img_hi)%Z.
Hypothesis ZRO_d_200 : ro_bytes_b segs d_200 (cbytes (C8 (Z_to_bv 64 0xaaaaaaaaaaaaaaaa%Z))) = true.
Definition pcs_ok : Prop :=
  (0 < img_lo)%Z
  /\ ((img_lo <= d_220 /\ d_220 + 0x1000 <= img_hi)%Z /\ ro_bytes_b segs d_220 (B_FLAGS ++ [Z_to_bv 8 0]) = true)
  /\ ((img_lo <= d_652 /\ d_652 + 0x1000 <= img_hi)%Z /\ ro_bytes_b segs d_652 (B_JZT ++ [Z_to_bv 8 0]) = true)
  /\ ((img_lo <= d_792 /\ d_792 + 0x1000 <= img_hi)%Z /\ ro_bytes_b segs d_792 (B_CCSS ++ [Z_to_bv 8 0]) = true)
  /\ ((img_lo <= d_724 /\ d_724 + 0x1000 <= img_hi)%Z /\ ro_bytes_b segs d_724 (B_AEFG ++ [Z_to_bv 8 0]) = true)
  /\ ((img_lo <= d_812 /\ d_812 + 0x1000 <= img_hi)%Z /\ ro_bytes_b segs d_812 (B_CS ++ [Z_to_bv 8 0]) = true)
  /\ ((img_lo <= d_980 /\ d_980 + 0x1000 <= img_hi)%Z /\ ro_bytes_b segs d_980 (B_CSB ++ [Z_to_bv 8 0]) = true)
  /\ ((img_lo <= d_1044 /\ d_1044 + 0x1000 <= img_hi)%Z /\ ro_bytes_b segs d_1044 (B_SS ++ [Z_to_bv 8 0]) = true)
  /\ True.
Hypothesis ZSTR : zbundle pcs_ok.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Local Ltac dpos CC P :=
  let C := fresh "CC" in pose proof (conj CC P) as C; clear CC; rename C into CC.
Local Ltac tail_pc :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 (za + ?k)) _ _ _ _) =>
    let b := eval vm_compute in (2284 <=? k)%Z in lazymatch b with true =>
    let k' := eval vm_compute in (k - 2284)%Z in
    change (za + k)%Z with (za + (2284 + k'))%Z; rewrite <- (pc_assoc za 2284 k') end end.
Local Ltac zstep ::= try ret_norm; pcnorm; first [ tail_pc; sstep8c ZCA2 ZOK2 | sstep8c ZCA ZOK | sym_ro d_200
  0xaaaaaaaaaaaaaaaa%Z ZRO_d_200; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments printf_common_items : simpl never.
Local Arguments printf_common_tail_items : simpl never.
Local Ltac StepF.step ::= pcnorm; first [ tail_pc; sstep8_1 ZCA2 ZOK2 | sstep8_1 ZCA ZOK | sym_ro d_200
  0xaaaaaaaaaaaaaaaa%Z ZRO_d_200; sstep8_1 ZCA ZOK ].
Local Notation rt_got m :=
  (rw_cells segs m g__ZN11__sanitizer21common_flags_dont_useE [C8 (Z_to_bv 64
    s__ZN11__sanitizer21common_flags_dont_useE);
    C8 (Z_to_bv 64 s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 s___asan_shadow_memory_dynamic_address);
    C8 (Z_to_bv 64 s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 s__ZN6__asan10kMidMemEndE);
    C8 (Z_to_bv 64 s__ZN6__asan11kHighMemEndE)]).
Local Notation rt_shbase m := (rw_cells segs m s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]).
Local Notation rt_layout m := (rw_cells segs m s__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff);
  C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac solve_load ::= solve_load_guarded.
Local Ltac solve_store ::= solve_store_guarded.
Local Ltac mem_after_store ::= cbv beta; try rewrite le1_unsigned8; mem_after_store_fast.
Ltac zs := zstep; norm_sub.
Section CANSEC1. Context {rc : runConstT}.
Definition pcb_istrlen : Prop :=
  forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : word -> option byte) (str rest : list byte),
  mem_inv segs m ->
  bytes_at segs m (bv_unsigned a0) (str ++ (Z_to_bv 8 0) :: rest) ->
  Forall (fun b : byte => bv_unsigned b <> 0%Z) str ->
  rng RNG (bv_unsigned a0) (Z.of_nat (length str) + 1) ->
  evtF segs RNG (istrlen.istrlen_post segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a3 a4 a5 a6
      a7 t3 t4 t5 t6 str m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN11__sanitizer15internal_strlenEPKc) fc None m (seg_rom segs)).
Hypothesis ZB_istrlen : zbundle pcb_istrlen.
Definition pcb_istrchr : Prop :=
  forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : word -> option byte) (str rest : list byte) (c : Z),
  mem_inv segs m ->
  bytes_at segs m (bv_unsigned a0) (str ++ (Z_to_bv 8 0) :: rest) ->
  Forall (fun b : byte => bv_unsigned b <> 0%Z) str ->
  a1 = Z_to_bv 64 c -> (0 < c < 256)%Z ->
  rng RNG (bv_unsigned a0) (Z.of_nat (length str) + 1) ->
  evtF segs RNG (istrchr.istrchr_post segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a4 a5 a6 a7
      t3 t4 t5 t6 (bv_unsigned a0) str c m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN11__sanitizer15internal_strchrEPKci) fc None m (seg_rom segs)).
Hypothesis ZB_istrchr : zbundle pcb_istrchr.
Definition pcb_imemset : Prop :=
  forall RNG ra sp gp tp t0 t1 t2 s0 s1 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : word -> option byte) (D n : Z) (junk : list byte),
  mem_inv segs m ->
  u8arr segs m D junk -> length junk = Z.to_nat n ->
  (1 <= n)%Z -> (0 <= D)%Z -> (D + n < 2^64)%Z -> Z.land n 15 <> 0%Z ->
  rng RNG D n ->
  evtF segs RNG (imemset_specZ.imemset_postZ segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a1 a4
      a5 a6 a7 t3 t4 t5 t6 m D n)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1 (Z_to_bv 64 n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6)
        F (Z_to_bv 64 s___sanitizer_internal_memset) fc None m (seg_rom segs)).
Hypothesis ZB_imemset : zbundle pcb_imemset.
Definition pcb_fgvs : Prop :=
  forall RNG ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (c : Z) (idx : nat) (LM : Z),
  mem_inv segs m -> stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z ->
  fgvs.find_byte c fgvs.B_DIOUX = Some idx -> (0 < c < 256)%Z ->
  rw_cells segs m LM [C1 (Z_to_bv 8 0)] -> (bv_unsigned sp <= LM)%Z -> (LM < 2^64)%Z ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG img_lo (img_hi - img_lo) -> rng RNG LM 1 ->
  evtF segs RNG (fgvs.fgvs_post segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 LM) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZL21format_get_value_sizecPKcb) fc None m (seg_rom segs)).
Hypothesis ZB_fgvs : zbundle pcb_fgvs.
Definition pcb_rip : Prop :=
  forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv segs m ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 80)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_layout m ->
  app_blk (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a1) ->
  unpoisoned m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a1) ->
  (bv_unsigned a1 <= 2^40)%Z ->
  rng RNG img_lo (img_hi - img_lo) ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (shad (bv_unsigned a0)) (shad (bv_unsigned a0 + bv_unsigned a1 - 1) + 1 - shad (bv_unsigned a0)) ->
  evtF segs RNG (rip.rip_post segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s___asan_region_is_poisoned) fc None m (seg_rom segs)).
Hypothesis ZB_rip : zbundle pcb_rip.
Definition ZH_istrlen := ltac:(let T := type of ZB_istrlen in let T' := eval unfold zbundle, pcb_istrlen in T in exact
  (ZB_istrlen : T')).
Definition ZH_istrchr := ltac:(let T := type of ZB_istrchr in let T' := eval unfold zbundle, pcb_istrchr in T in exact
  (ZB_istrchr : T')).
Definition ZH_imemset := ltac:(let T := type of ZB_imemset in let T' := eval unfold zbundle, pcb_imemset in T in exact
  (ZB_imemset : T')).
Definition ZH_fgvs := ltac:(let T := type of ZB_fgvs in let T' := eval unfold zbundle, pcb_fgvs in T in exact (ZB_fgvs :
  T')).
Definition ZH_rip := ltac:(let T := type of ZB_rip in let T' := eval unfold zbundle, pcb_rip in T in exact (ZB_rip :
  T')).
Section PC.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (FMT : Z) (fstr : list byte).
  Hypothesis MI : mem_inv segs m.
  Hypothesis ST : stk segs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2320)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis A1 : a1 = Z_to_bv 64 FMT.
  Hypothesis FB : bytes_at segs m FMT (fstr ++ [Z_to_bv 8 0]).
  Hypothesis NOZ : Forall (fun b : byte => bv_unsigned b <> 0%Z) fstr.
  Notation L := (Z.of_nat (length fstr)).
  Hypothesis FL : (1 <= L <= 62)%Z.
  Hypothesis FIMG : (img_lo <= FMT /\ FMT + L + 1 <= img_hi)%Z.
  Notation SLO := (shad (FMT - 64))%Z.
  Notation SHI := (shad (FMT + L + 64))%Z.
  Hypothesis FZ : shadow_bytes m SLO SHI (fun _ => 0%Z).
  Hypothesis RI : rng RNG img_lo (img_hi - img_lo).
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RSHF : rng RNG SLO (SHI - SLO).

  Lemma pcw_flags_bytes : forall m, mem_inv segs m -> bytes_at segs m d_220 (B_FLAGS ++ Z_to_bv 8 0 :: []).
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    intros m MI. destruct (proj1 (proj2 ZSTR)) as [R O].
    apply ro_bytes_at; [exact MI| lia| unfold B_FLAGS; cbn [length app]; lia|].
    apply ro_bytes_b_sound; exact O.
  Qed.
  Lemma pcw_pos_d_220 : (0 < d_220 < 2^32)%Z.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 ZSTR). pose proof (proj1 (proj1 (proj2 ZSTR))). lia.
  Qed.
  Lemma pcw_ulit_d_220 : bv_unsigned (Z_to_bv 64 d_220) = d_220.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 (proj1 (proj2 ZSTR))). apply unsigned_lit. lia.
  Qed.
  Lemma pcw_rg_d_220 : (img_lo <= d_220 /\ d_220 + 0x1000 <= img_hi)%Z.
  Proof using ZSTR. ltac2:(PinC.pin_clear [@ZSTR]). exact (proj1 (proj1 (proj2 ZSTR))). Qed.
  Lemma pcw_jzt_bytes : forall m, mem_inv segs m -> bytes_at segs m d_652 (B_JZT ++ Z_to_bv 8 0 :: []).
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    intros m MI. destruct (proj1 (proj2 (proj2 ZSTR))) as [R O].
    apply ro_bytes_at; [exact MI| lia| unfold B_JZT; cbn [length app]; lia|].
    apply ro_bytes_b_sound; exact O.
  Qed.
  Lemma pcw_pos_d_652 : (0 < d_652 < 2^32)%Z.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 ZSTR). pose proof (proj1 (proj1 (proj2 (proj2 ZSTR)))). lia.
  Qed.
  Lemma pcw_ulit_d_652 : bv_unsigned (Z_to_bv 64 d_652) = d_652.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 (proj1 (proj2 (proj2 ZSTR)))). apply unsigned_lit. lia.
  Qed.
  Lemma pcw_rg_d_652 : (img_lo <= d_652 /\ d_652 + 0x1000 <= img_hi)%Z.
  Proof using ZSTR. ltac2:(PinC.pin_clear [@ZSTR]). exact (proj1 (proj1 (proj2 (proj2 ZSTR)))). Qed.
  Lemma pcw_ccss_bytes : forall m, mem_inv segs m -> bytes_at segs m d_792 (B_CCSS ++ Z_to_bv 8 0 :: []).
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    intros m MI. destruct (proj1 (proj2 (proj2 (proj2 ZSTR)))) as [R O].
    apply ro_bytes_at; [exact MI| lia| unfold B_CCSS; cbn [length app]; lia|].
    apply ro_bytes_b_sound; exact O.
  Qed.
  Lemma pcw_pos_d_792 : (0 < d_792 < 2^32)%Z.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 ZSTR). pose proof (proj1 (proj1 (proj2 (proj2 (proj2 ZSTR))))). lia.
  Qed.
  Lemma pcw_ulit_d_792 : bv_unsigned (Z_to_bv 64 d_792) = d_792.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 (proj1 (proj2 (proj2 (proj2 ZSTR))))). apply unsigned_lit. lia.
  Qed.
  Lemma pcw_rg_d_792 : (img_lo <= d_792 /\ d_792 + 0x1000 <= img_hi)%Z.
  Proof using ZSTR. ltac2:(PinC.pin_clear [@ZSTR]). exact (proj1 (proj1 (proj2 (proj2 (proj2 ZSTR))))). Qed.
  Lemma pcw_aefg_bytes : forall m, mem_inv segs m -> bytes_at segs m d_724 (B_AEFG ++ Z_to_bv 8 0 :: []).
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    intros m MI. destruct (proj1 (proj2 (proj2 (proj2 (proj2 ZSTR))))) as [R O].
    apply ro_bytes_at; [exact MI| lia| unfold B_AEFG; cbn [length app]; lia|].
    apply ro_bytes_b_sound; exact O.
  Qed.
  Lemma pcw_pos_d_724 : (0 < d_724 < 2^32)%Z.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 ZSTR). pose proof (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 ZSTR)))))). lia.
  Qed.
  Lemma pcw_ulit_d_724 : bv_unsigned (Z_to_bv 64 d_724) = d_724.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 ZSTR)))))). apply unsigned_lit. lia.
  Qed.
  Lemma pcw_rg_d_724 : (img_lo <= d_724 /\ d_724 + 0x1000 <= img_hi)%Z.
  Proof using ZSTR. ltac2:(PinC.pin_clear [@ZSTR]). exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 ZSTR)))))). Qed.
  Lemma pcw_cs_bytes : forall m, mem_inv segs m -> bytes_at segs m d_812 (B_CS ++ Z_to_bv 8 0 :: []).
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    intros m MI. destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR)))))) as [R O].
    apply ro_bytes_at; [exact MI| lia| unfold B_CS; cbn [length app]; lia|].
    apply ro_bytes_b_sound; exact O.
  Qed.
  Lemma pcw_pos_d_812 : (0 < d_812 < 2^32)%Z.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 ZSTR). pose proof (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR))))))). lia.
  Qed.
  Lemma pcw_ulit_d_812 : bv_unsigned (Z_to_bv 64 d_812) = d_812.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR))))))). apply unsigned_lit. lia.
  Qed.
  Lemma pcw_rg_d_812 : (img_lo <= d_812 /\ d_812 + 0x1000 <= img_hi)%Z.
  Proof using ZSTR. ltac2:(PinC.pin_clear [@ZSTR]). exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR))))))).
    Qed.
  Lemma pcw_csb_bytes : forall m, mem_inv segs m -> bytes_at segs m d_980 (B_CSB ++ Z_to_bv 8 0 :: []).
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    intros m MI. destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR))))))) as [R O].
    apply ro_bytes_at; [exact MI| lia| unfold B_CSB; cbn [length app]; lia|].
    apply ro_bytes_b_sound; exact O.
  Qed.
  Lemma pcw_pos_d_980 : (0 < d_980 < 2^32)%Z.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 ZSTR). pose proof (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR)))))))). lia.
  Qed.
  Lemma pcw_ulit_d_980 : bv_unsigned (Z_to_bv 64 d_980) = d_980.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR)))))))). apply unsigned_lit. lia.
  Qed.
  Lemma pcw_rg_d_980 : (img_lo <= d_980 /\ d_980 + 0x1000 <= img_hi)%Z.
  Proof using ZSTR. ltac2:(PinC.pin_clear [@ZSTR]). exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
    ZSTR)))))))). Qed.
  Lemma pcw_ss_bytes : forall m, mem_inv segs m -> bytes_at segs m d_1044 (B_SS ++ Z_to_bv 8 0 :: []).
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    intros m MI. destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR)))))))) as [R O].
    apply ro_bytes_at; [exact MI| lia| unfold B_SS; cbn [length app]; lia|].
    apply ro_bytes_b_sound; exact O.
  Qed.
  Lemma pcw_pos_d_1044 : (0 < d_1044 < 2^32)%Z.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 ZSTR). pose proof (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR))))))))).
      lia.
  Qed.
  Lemma pcw_ulit_d_1044 : bv_unsigned (Z_to_bv 64 d_1044) = d_1044.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR))))))))). apply unsigned_lit. lia.
  Qed.
  Lemma pcw_rg_d_1044 : (img_lo <= d_1044 /\ d_1044 + 0x1000 <= img_hi)%Z.
  Proof using ZSTR. ltac2:(PinC.pin_clear [@ZSTR]). exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
    ZSTR))))))))). Qed.
  Local Ltac str_rgs := pose proof pcw_rg_d_220; pose proof pcw_rg_d_652; pose proof pcw_rg_d_792; pose proof
    pcw_rg_d_724; pose proof pcw_rg_d_812; pose proof pcw_rg_d_980; pose proof pcw_rg_d_1044.

  Notation W := [(bv_unsigned sp + -2320, bv_unsigned sp)]%Z.
  Notation SAVES := [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
  Notation PAT := 12297829382473034410%Z.

  Definition pcw_INV (mc : word -> option byte) : Prop :=
    rw_cells segs mc (bv_unsigned sp + -104) SAVES
    /\ (exists j0, rw_cells segs mc (bv_unsigned sp + -2240) [CB 8 j0; C8 (Z_to_bv 64 (bv_unsigned sp + -120)); C8 a0])
    /\ stk segs mc (bv_unsigned sp + -2176) (bv_unsigned sp + -104)
    /\ stk segs mc lo (bv_unsigned sp + -2240)
    /\ munch W m mc /\ wmono segs m mc /\ mem_inv segs mc /\ rt_got mc /\ rt_shbase mc.

  Definition pcw_BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2320 /\ 17594333495296 <= lo /\ bv_unsigned sp < 2^64
     /\ 0 <= FMT /\ FMT + L + 1 <= 2147450880 /\ 1 <= L <= 62
     /\ 0 <= Z.shiftr FMT 3 /\ Z.shiftr FMT 3 <= Z.shiftr (FMT + L) 3 /\ Z.shiftr (FMT + L) 3 <= Z.shiftr FMT 3 + 8 /\
       Z.shiftr (FMT + L) 3 <= 268431359
     /\ shad (FMT - 64) = 2147450872 + Z.shiftr FMT 3 /\ shad (FMT + L + 64) = 2147450888 + Z.shiftr (FMT + L) 3)%Z.
  Lemma pcw_BL_ok : pcw_BL.
  Proof using FIMG FL KLO LO ST ZIMG. ltac2:(PinC.pin_clear [@FIMG; @FL; @KLO; @LO; @ST; @ZIMG]).
    unfold pcw_BL. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64)%Z with
      (2^64)%Z in R.
    destruct ST as (L0 & _). unfold KHIGH in KLO. rewrite !shad_div, !Z.shiftr_div_pow2 by zg5. unfold ASHOFF.
      Z.div_mod_to_equations. lia.
  Qed.

  Ltac hide_sec :=
    try change (?P) with (sf_hide P) in MI; try change (?P) with (sf_hide P) in ST; try change (?P) with (sf_hide P) in
      GOT;
    try change (?P) with (sf_hide P) in SHB; try change (?P) with (sf_hide P) in FB;
    try change (?P) with (sf_hide P) in LO; try change (?P) with (sf_hide P) in KLO.
  Ltac inv_open H := let j0 := fresh "j0" in destruct H as (FRT & (j0 & FRL) & STM & ST1 & MU1 & WM1 & MI1 & GOT1 &
    SHB1).
  Ltac prep IV :=
    inv_open IV;
    let B := fresh "B" in pose proof pcw_BL_ok as B; unfold pcw_BL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2320) 2320) by (eapply rng_sub'; [exact RSTK| lia]);
    hide_sec.

  Lemma pcw_fmt_rd : forall mc (i : Z) b, mem_inv segs mc -> munch W m mc ->
    nth_error (fstr ++ [Z_to_bv 8 0]) (Z.to_nat i) = Some b -> (0 <= i)%Z ->
    ov_read_bytes segs mc (wa (FMT + i)) 1 = Some [b].
  Proof using FB FIMG FL KLO LO ST ZIMG. ltac2:(PinC.pin_clear [@FB; @FIMG; @FL; @KLO; @LO; @ST; @ZIMG]).
    intros mc i b MIc MUc Hn Hi. pose proof pcw_BL_ok as B; unfold pcw_BL in B.
    eapply u8ro_read; [| exact Hn | exact Hi | reflexivity].
    eapply bytes_at_transport; [exact FB | exact MUc |]. rewrite length_app; cbn [length disjoint_from]. lia.
  Qed.

  Ltac fmt_read i b Hn :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      lazymatch goal with MUc : munch _ m mc, MIc : mem_inv _ mc |- _ =>
        let H := fresh "RD" in
        pose proof (pcw_fmt_rd mc i b MIc MUc ltac:(rewrite nth_error_app1 by lia; exact Hn) ltac:(lia)) as H
    end end.

  Ltac prem :=
    lazymatch goal with
    | |- evtF _ _ _ _ => idtac
    | |- mem_inv _ _ => first [assumption | eassumption | idtac "prem: mem_inv"; fail]
    | |- context [bv_unsigned (Z_to_bv 64 _)] => first [progress rewrite ?pcw_ulit_d_220, ?pcw_ulit_d_652,
      ?pcw_ulit_d_792, ?pcw_ulit_d_724, ?pcw_ulit_d_812, ?pcw_ulit_d_980, ?pcw_ulit_d_1044; prem | rewrite !unsigned_lit
      by lia; prem]
    | |- stk _ _ _ _ => first [assumption | eassumption | idtac "prem: stk"; fail]
    | |- fgvs.find_byte _ _ = _ => first [eassumption | idtac "prem: istrchr.find_byte"; fail]
    | |- rw_cells _ _ _ _ => first [eassumption | idtac "prem: rw_cells"; fail]
    | |- u8arr _ _ _ _ => first [eassumption | idtac "prem: u8arr"; fail]
    | |- bytes_at _ _ _ _ => first [eassumption | rewrite ?pcw_ulit_d_220, ?pcw_ulit_d_652, ?pcw_ulit_d_792,
      ?pcw_ulit_d_724, ?pcw_ulit_d_812, ?pcw_ulit_d_980, ?pcw_ulit_d_1044; first [apply pcw_flags_bytes | apply
      pcw_jzt_bytes | apply pcw_ccss_bytes | apply pcw_aefg_bytes | apply pcw_cs_bytes | apply pcw_csb_bytes | apply
      pcw_ss_bytes | idtac "prem: bytes_at"; fail]; assumption]
    | |- Forall _ _ => first [exact flags_noz | exact jzt_noz | exact ccss_noz | exact aefg_noz | exact dioux_noz |
      exact cs_noz | exact csb_noz | exact ss_noz | assumption | idtac "prem: Forall"; fail]
    | |- _ = Z_to_bv 64 _ => first [reflexivity | idtac "prem: eq"; fail]
    | |- rng _ _ _ => first [ assumption | eapply rng_sub'; [exact RI | cbn; unfold sf_hide in *; lia] | eapply
      rng_sub'; [exact RI | cbn; unfold sf_hide in *; str_rgs; lia] | eapply rng_sub'; [exact RSTK | unfold sf_hide in
      *; lia] | idtac "prem: rng"; fail ]
    | |- ?g => unfold sf_hide in *; first [lia | cbn; discriminate | cbn; lia | idtac "prem: other" g; fail]
    end.

  Ltac br CC := let K := fresh "K" in if_cases K; zify_cond K; try (exfalso; clear -K CC; lia); [clear K].

  Notation CONT Q x19v x21v mc dcs :=
    (forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF segs RNG Q (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 sp y9 y10 y11 y12 y13 y14 y15
         y16 y17
                 (Z_to_bv 64 10) x19v (Z_to_bv 64 d_220) x21v y22 (Z_to_bv 64 9) (Z_to_bv 64 (bv_unsigned sp + -2184))
                 (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37) y28 y29 y30 y31)
             F (Z_to_bv 64 (za + 0x114)) fc None mc (seg_rom segs))) (only parsing).

  Lemma pcw_L_entry : forall Q,
    (forall mc dj, pcw_INV mc -> rw_cells segs mc (bv_unsigned sp + -2216) [CB 40 dj] ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF segs RNG Q (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 sp y9 y10 y11 y12 y13 y14 y15
         y16 y17
                 (Z_to_bv 64 10) (Z_to_bv 64 FMT) (Z_to_bv 64 d_220) a2 y22 (Z_to_bv 64 9) (Z_to_bv 64 (bv_unsigned sp +
                   -2184))
                 (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37) y28 y29 y30 y31)
             F (Z_to_bv 64 (za + 0x114)) fc None mc (seg_rom segs))) ->
    evtF segs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
      t6)
                       F (Z_to_bv 64 za) fc None m (seg_rom segs)).
  Proof using A1 FB FIMG FL FZ GOT KLO LO MI NOZ RI RSHF RSTK SHB ST ZB_istrlen ZCA ZIMG ZOK ZRG_d_200
    ZRG_g__ZN11__sanitizer21common_flags_dont_useE ZRG_s___asan_shadow_memory_dynamic_address ZRO_d_200.
    ltac2:(PinC.pin_clear [@A1; @FB; @FIMG; @FL; @FZ; @GOT; @KLO; @LO; @MI; @NOZ; @RI; @RSHF; @RSTK; @SHB; @ST;
    @ZB_istrlen; @ZCA; @ZIMG; @ZOK; @ZRG_d_200; @ZRG_g__ZN11__sanitizer21common_flags_dont_useE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRO_d_200]).
    intros Q K.
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl segs m) as WM.
    pose proof pcw_BL_ok as B; unfold pcw_BL in B.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2320) 2320) by (eapply rng_sub'; [exact RSTK| lia]).
    pose proof MI as MIc. pose proof FB as FBc. pose proof GOT as GOTc. pose proof SHB as SHBc. pose proof ST as ST0.
    hide_sec.
    subst a1.
    carve_frame 104%nat ST0.
    destruct (stk_split _ _ lo (bv_unsigned sp + -2176) _ ST0 ltac:(lia)) as [ST1 STM]. clear ST0.
    carve_frame 40%nat ST1. carve_frame 24%nat ST1.
    rewrite <- (Z.add_0_r za).
    do 16 zstep. do 6 zstep. zstep.
    call ZH_istrlen; [ exact MIc | rewrite unsigned_lit by lia; exact FBc | exact NOZ | rewrite unsigned_lit by lia;
      eapply rng_sub'; [exact RI| lia] | ].
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => lazymatch goal with MUc : munch _ m mc |- _ =>
      pose proof (shadow_bytes_munch _ m mc _ _ _ FZ MUc ltac:(cbn [disjoint_from]; lia)) as FZ1 end end.
    zstep. zstep. rewrite zb_lxor_ones by lia. zstep. if_cases K1; zify_cond K1. { exfalso. clear - K1 B. lia. } clear
      K1.
    zstep. zstep. if_cases K2; zify_cond K2. { exfalso. clear - K2 B. lia. } clear K2.
    do 4 zstep. replace (L + FMT)%Z with (FMT + L)%Z by lia. do 6 zstep.
    change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by zg5. zsimp.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (ov_read8_zero segs mc _ _ _ (2147450880 + Z.shiftr FMT 3 - (2147450880 + Z.shiftr FMT 3) mod 8)%Z FZ1
                    ltac:(clear -B; Z.div_mod_to_equations; lia) ltac:(clear -B; Z.div_mod_to_equations; lia)
                      ltac:(intros; reflexivity)) as P1;
      pose proof (ov_read8_zero segs mc _ _ _ (2147450880 + Z.shiftr (FMT + L) 3 - (2147450880 + Z.shiftr (FMT + L) 3)
        mod 8)%Z FZ1
                    ltac:(clear -B; Z.div_mod_to_equations; lia) ltac:(clear -B; Z.div_mod_to_equations; lia)
                      ltac:(intros; reflexivity)) as P2
    end.
    zs. zs. zs. fold_lits. zs. if_cases K3; zify_cond K3. { exfalso. clear - K3. lia. } clear K3 P1 P2.
    do 3 zs.
    destruct (nth_error fstr 0) as [c0|] eqn:E0. 2:{ exfalso. apply nth_error_None in E0. lia. }
    assert (NZ0 : bv_unsigned c0 <> 0%Z) by (eapply (proj1 (Forall_forall _ _) NOZ); eapply nth_error_In; exact E0).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => lazymatch goal with MUc : munch _ m mc, MIc : mem_inv _ mc
      |- _ =>
      pose proof (pcw_fmt_rd mc 0 c0 MIc MUc ltac:(rewrite nth_error_app1 by lia; exact E0) ltac:(zg5)) as RD0; rewrite
        Z.add_0_r in RD0 end end.
    zs. zs. if_cases K4; zify_cond K4. { exfalso. clear - K4 NZ0. pose proof (bv_unsigned_in_range 8 c0). cbn in *. lia.
      } clear K4 RD0.
    do 17 zs.
    eapply K. 2:{ exact FR0. }
    split; [exact FR|]. split; [eexists; exact FR1|]. unfold sf_hide in *. repeat (split; [assumption|]). assumption.
  Qed.


  Notation dcells1 :=
    ([C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 18446744073709551615); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8
       0) 3)]) (only parsing).

  Definition pcw_lregs (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 : word) (p aq : word) (y22 y28 y29 y30 y31 :
    word) :=
    mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 sp y9 y10 y11 y12 y13 y14 y15 y16 y17
        (Z_to_bv 64 10) p (Z_to_bv 64 d_220) aq y22 (Z_to_bv 64 9) (Z_to_bv 64 (bv_unsigned sp + -2184))
        (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37) y28 y29 y30 y31.

  Lemma pcw_L_head : forall Q mc dcs p aq,
    pcw_INV mc -> rw_cells segs mc (bv_unsigned sp + -2216) dcs -> cells_size dcs = 40%nat ->
    (forall mc', pcw_INV mc' -> rw_cells segs mc' (bv_unsigned sp + -2216) dcells1 ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF segs RNG Q (MS (pcw_lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (za + 0x140)) fc None mc' (seg_rom segs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF segs RNG Q (MS (pcw_lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (za + 0x114)) fc None mc (seg_rom segs)).
  Proof using FIMG FL KLO LO RSTK ST ZB_imemset ZCA ZIMG ZOK ZRG_g__ZN11__sanitizer21common_flags_dont_useE
    ZRG_s___asan_shadow_memory_dynamic_address. ltac2:(PinC.pin_clear [@FIMG; @FL; @KLO; @LO; @RSTK; @ST; @ZB_imemset;
    @ZCA; @ZIMG; @ZOK; @ZRG_g__ZN11__sanitizer21common_flags_dont_useE; @ZRG_s___asan_shadow_memory_dynamic_address]).
    intros Q mc dcs p aq IV DIR SZ K. intros. unfold pcw_lregs. prep IV.
    destruct (rw_cells_forget _ _ _ _ DIR) as [dj DJ]. rewrite SZ in DJ. clear DIR.
    do 5 zs. do 5 zs.
    destruct (u8arr_of_chunk _ _ _ _ DJ) as (dj2 & DA & DL). cbn in DL. clear DJ.
    call ZH_imemset; [ exact MI1 | exact DA | rewrite DL; reflexivity | zg5 | lia | lia | cbn; discriminate | ].
    match goal with H : u8arr segs ?mc _ _ |- _ => rewrite ?unsigned_lit in H by zg5;
      apply rw_cells_of_u8arr in H; recell H 0%nat 1%nat (zcells0 : list cell); rename H into DIR end.
    zs.
    eapply K. 2:{ exact DIR. }
    split; [exact FRT|]. split; [eexists; exact FRL|]. repeat (split; [assumption|]). assumption.
  Qed.


  Lemma pcw_fmt_char : forall mc (i : Z), mem_inv segs mc -> munch W m mc -> (0 <= i < L)%Z ->
    exists b, nth_error fstr (Z.to_nat i) = Some b /\ bv_unsigned b <> 0%Z /\ (0 <= bv_unsigned b < 256)%Z /\
              ov_read_bytes segs mc (wa (FMT + i)) 1 = Some [b].
  Proof using FB FIMG FL KLO LO NOZ ST ZIMG. ltac2:(PinC.pin_clear [@FB; @FIMG; @FL; @KLO; @LO; @NOZ; @ST; @ZIMG]).
    intros mc i MIc MUc Hi.
    destruct (nth_error fstr (Z.to_nat i)) as [b|] eqn:E. 2:{ exfalso. apply nth_error_None in E. lia. }
    exists b. split; [reflexivity|]. split.
    { eapply (proj1 (Forall_forall _ _) NOZ). eapply nth_error_In; exact E. }
    split. { pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia. }
    eapply pcw_fmt_rd; [exact MIc | exact MUc | rewrite nth_error_app1 by lia; exact E | lia].
  Qed.

  Lemma pcw_L_skip : forall Q mc (k : nat) (i : Z) aq,
    mem_inv segs mc -> munch W m mc -> (0 <= i)%Z -> (i + Z.of_nat k <= L)%Z ->
    (forall j b, (Z.to_nat i <= j < Z.to_nat i + k)%nat -> nth_error fstr j = Some b -> bv_unsigned b <> 37%Z) ->
    (forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF segs RNG Q (MS (pcw_lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + (i + Z.of_nat
         k))) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (za + 0x140)) fc None mc (seg_rom segs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF segs RNG Q (MS (pcw_lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + i)) aq y22 y28 y29
      y30 y31)
                       F (Z_to_bv 64 (za + 0x140)) fc None mc (seg_rom segs)).
  Proof using FB FIMG FL KLO LO NOZ RI ST ZCA ZIMG ZOK. ltac2:(PinC.pin_clear [@FB; @FIMG; @FL; @KLO; @LO; @NOZ; @RI;
    @ST; @ZCA; @ZIMG; @ZOK]).
    intros Q mc k. induction k as [|k IH]; intros i aq MIc MUc Hi Hk NP K; intros.
    - specialize (K y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31).
      rewrite Z.add_0_r in K. exact K.
    - pose proof pcw_BL_ok as B; unfold pcw_BL in B. unfold pcw_lregs.
      destruct (pcw_fmt_char mc i MIc MUc ltac:(lia)) as (b & Hn & NZ & RB & RD).
      assert (NP0 : bv_unsigned b <> 37%Z) by (eapply NP; [|exact Hn]; lia).
      zs. zs. if_cases K1; zify_cond K1. { exfalso. clear -K1 NP0 RB. lia. }
      zs. if_cases K2; zify_cond K2. { exfalso. clear -K2 NZ RB. lia. }
      zs. zs. zs.
      replace (FMT + i + 1)%Z with (FMT + (i + 1))%Z by lia.
      eapply (IH (i + 1)%Z); [exact MIc | exact MUc | lia | lia | | ].
      { intros j b' Hj Hb'. eapply NP; [|exact Hb']. lia. }
      intros. replace (i + 1 + Z.of_nat k)%Z with (i + Z.of_nat (S k))%Z by lia. apply K.
  Qed.


  Definition pcw_dirA_ok (c : Z) : Prop :=
    istrchr.find_byte c B_FLAGS = None /\ istrchr.find_byte c B_JZT = None /\ (58 <= c < 256)%Z /\ c <> 108%Z /\ c <>
      104%Z.
  Definition pcw_intconv (c : Z) : Prop := c = 100%Z \/ c = 117%Z.
  Lemma pcw_cfacts : forall c, pcw_intconv c ->
    pcw_dirA_ok c /\ istrchr.find_byte c B_CCSS = None /\ istrchr.find_byte c B_AEFG = None
    /\ (exists ix, fgvs.find_byte c fgvs.B_DIOUX = Some ix) /\ (58 <= c < 256)%Z /\ c <> 109%Z /\ c <> 110%Z.
  Proof using . ltac2:(PinC.pin_clear []). intros c [-> | ->]; repeat split; try reflexivity; try zg5; eexists;
    reflexivity. Qed.
  Definition pcw_sconv (c : Z) : Prop := c = 115%Z.
  Lemma pcw_sfacts : forall c, pcw_sconv c ->
    pcw_dirA_ok c /\ (58 <= c < 256)%Z /\ c <> 109%Z /\ c <> 110%Z
    /\ istrchr.find_byte c B_CCSS = Some 2%nat /\ istrchr.find_byte c B_CS = None /\ istrchr.find_byte c B_CSB = Some
      1%nat /\ istrchr.find_byte c B_SS = Some 0%nat.
  Proof using . ltac2:(PinC.pin_clear []). intros c ->; repeat split; try reflexivity; zg5. Qed.

  Lemma pcw_istrchr_res_none : forall A str c, istrchr.find_byte c str = None -> istrchr.istrchr_res A str c = 0%Z.
  Proof using . ltac2:(PinC.pin_clear []). intros A str c H. unfold istrchr.istrchr_res. rewrite H. reflexivity. Qed.

  Notation dcellsA p bc :=
    ([C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 18446744073709551615); C8 (Z_to_bv 64 p); C8 (Z_to_bv 64 (p +
      2));
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 bc; CB 3 (repeat (Z_to_bv 8 0) 3)])
       (only parsing).

  Lemma pcw_L_dirA : forall Q mc (i : Z) aq b37 bc,
    pcw_INV mc -> rw_cells segs mc (bv_unsigned sp + -2216) dcells1 ->
    (0 <= i)%Z -> (i + 2 <= L)%Z ->
    nth_error fstr (Z.to_nat i) = Some b37 -> bv_unsigned b37 = 37%Z ->
    nth_error fstr (Z.to_nat (i + 1)) = Some bc -> pcw_dirA_ok (bv_unsigned bc) ->
    (forall mc', pcw_INV mc' -> rw_cells segs mc' (bv_unsigned sp + -2216) (dcellsA (FMT + i) bc) ->
       forall y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31,
       evtF segs RNG Q (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 sp (Z_to_bv 64 (FMT + i))
         (Z_to_bv 64 (bv_unsigned bc)) y11 y12 y13 y14 y15 y16 y17
                 (Z_to_bv 64 10) (Z_to_bv 64 (FMT + i + 2)) (Z_to_bv 64 d_220) aq (Z_to_bv 64 (FMT + i + 1)) (Z_to_bv 64
                   9) (Z_to_bv 64 (bv_unsigned sp + -2184))
                 (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37) y28 y29 y30 y31)
                           F (Z_to_bv 64 (za + 0x2bc)) fc None mc' (seg_rom segs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF segs RNG Q (MS (pcw_lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + i)) aq y22 y28 y29
      y30 y31)
                       F (Z_to_bv 64 (za + 0x140)) fc None mc (seg_rom segs)).
  Proof using FB FIMG FL KLO LO RI RSTK ST ZB_istrchr ZCA ZIMG ZOK ZRG_g__ZN11__sanitizer21common_flags_dont_useE
    ZRG_s___asan_shadow_memory_dynamic_address ZSTR. ltac2:(PinC.pin_clear [@FB; @FIMG; @FL; @KLO; @LO; @RI; @RSTK; @ST;
    @ZB_istrchr; @ZCA; @ZIMG; @ZOK; @ZRG_g__ZN11__sanitizer21common_flags_dont_useE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZSTR]).
    intros Q mc i aq b37 bc IV DIR Hi HiL H37 E37 Hc HC K. intros. unfold pcw_lregs. prep IV.
    destruct HC as (NF1 & NF2 & CR & N108 & N104).
    pose proof (conj CR (conj N108 N104)) as CC.
    fmt_read i b37 H37. zs. clear RD. cbv beta. rewrite E37. zs. br CC.
    zs. fmt_read (i + 1)%Z bc Hc. zs. clear RD. cbv beta.
    zs. br CC.
    zs. br CC.
    zs. zs. zs. br CC.
    zs. fmt_read (i + 1)%Z bc Hc. zs. clear RD. cbv beta. zs. zs. zs.
    call ZH_istrchr; [ eassumption | rewrite pcw_ulit_d_220; apply pcw_flags_bytes; assumption | exact flags_noz |
      reflexivity | clear -CC; lia
                       | rewrite pcw_ulit_d_220; pose proof pcw_rg_d_220; eapply rng_sub'; [exact RI | cbn; lia] | ].
    rewrite (pcw_istrchr_res_none _ _ _ NF1).
    zs. zs. zs. br CC.
    replace (FMT + (i + 1) + 1 + -1)%Z with (FMT + (i + 1))%Z by lia.
    fmt_read (i + 1)%Z bc Hc. zs. clear RD. cbv beta. zs. zs. br CC.
    zs. replace (FMT + (i + 1) + 1 + -1)%Z with (FMT + (i + 1))%Z by lia.
    zs. fmt_read (i + 1)%Z bc Hc. zs. clear RD. cbv beta. zs. zs. br CC.
    zs. zs. br CC.
    zs. fmt_read (i + 1)%Z bc Hc. zs. clear RD. cbv beta. zs. zs.
    call ZH_istrchr; [ eassumption | rewrite pcw_ulit_d_652; apply pcw_jzt_bytes; assumption | exact jzt_noz |
      reflexivity | clear -CC; lia
                       | rewrite pcw_ulit_d_652; pose proof pcw_rg_d_652; eapply rng_sub'; [exact RI | cbn; lia] | ].
    rewrite (pcw_istrchr_res_none _ _ _ NF2).
    fmt_read (i + 1)%Z bc Hc. zs. clear RD. cbv beta. zs. br CC.
    zs. zs. br CC. zs. zs. br CC.
    fmt_read (i + 1)%Z bc Hc. zs. clear RD. cbv beta. zs. zs. zs.
    zs. br CC.
    replace (FMT + (i + 1) + 1)%Z with (FMT + i + 2)%Z by lia. replace (FMT + (i + 1))%Z with (FMT + i + 1)%Z by lia.
    eapply K. 2:{ match goal with H : rw_cells segs _ (bv_unsigned sp + -2216) _ |- _ => exact H end. }
    split; [exact FRT|]. split; [eexists; exact FRL|]. repeat (split; [assumption|]). assumption.
  Qed.


  Lemma pcw_L_dirB : forall Q mc (i : Z) aq bc,
    pcw_INV mc -> rw_cells segs mc (bv_unsigned sp + -2216) (dcellsA (FMT + i) bc) ->
    (0 <= i)%Z -> (i + 2 <= L)%Z -> pcw_intconv (bv_unsigned bc) ->
    (forall mc' dcs', pcw_INV mc' -> rw_cells segs mc' (bv_unsigned sp + -2216) dcs' -> cells_size dcs' = 40%nat ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF segs RNG Q (MS (pcw_lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + i + 2)) (Z_to_bv
         64 (bv_unsigned aq + 8)) y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (za + 0x10c)) fc None mc' (seg_rom segs))) ->
    forall y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31,
    evtF segs RNG Q (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 sp (Z_to_bv 64 (FMT + i)) (Z_to_bv
      64 (bv_unsigned bc)) y11 y12 y13 y14 y15 y16 y17
                 (Z_to_bv 64 10) (Z_to_bv 64 (FMT + i + 2)) (Z_to_bv 64 d_220) aq (Z_to_bv 64 (FMT + i + 1)) (Z_to_bv 64
                   9) (Z_to_bv 64 (bv_unsigned sp + -2184))
                 (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37) y28 y29 y30 y31)
                       F (Z_to_bv 64 (za + 0x2bc)) fc None mc (seg_rom segs)).
  Proof using FIMG FL KLO LO RI RSTK ST ZB_fgvs ZB_istrchr ZCA ZIMG ZOK ZRG_g__ZN11__sanitizer21common_flags_dont_useE
    ZRG_s___asan_shadow_memory_dynamic_address ZSTR. ltac2:(PinC.pin_clear [@FIMG; @FL; @KLO; @LO; @RI; @RSTK; @ST;
    @ZB_fgvs; @ZB_istrchr; @ZCA; @ZIMG; @ZOK; @ZRG_g__ZN11__sanitizer21common_flags_dont_useE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZSTR]).
    intros Q mc i aq bc IV DIR Hi HiL HC K. intros. prep IV.
    destruct (pcw_cfacts _ HC) as (_ & NF3 & NF4 & (ix & HF) & CR & N109 & N110).
    pose proof (conj CR (conj N109 N110)) as CC.
    recell DIR 2%nat 1%nat [C4 (Z_to_bv 64 4294967295); C4 (Z_to_bv 64 4294967295)].
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. br CC.
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. br CC.
    zs. cbv beta. rewrite unsigned_lit8 by zg5. zs. br CC.
    zs. cbv beta. rewrite unsigned_lit8 by zg5. zs. br CC.
    zs. cbv beta. zs. zs. br CC. zs. zs.
    call ZH_istrchr. all: prem.
    rewrite (pcw_istrchr_res_none _ _ _ NF3).
    zs. cbv beta. zs. br CC.
    zs. zs. zs. zs. zs.
    chunk_split DIR 8%nat DIR2. chunk_split DIR2 1%nat DIR3.
    call_sp ZH_fgvs. all: prem.
    zs. zs. zs. br CC.
    zs. cbv beta. zs. zs. br CC.
    zs. zs. br CC. zs. br CC.
    zs. zs.
    call ZH_istrchr. all: prem.
    rewrite (pcw_istrchr_res_none _ _ _ NF4).
    zs. br CC.
    zs. zs. zs. br CC. zs. zs. br CC. zs. zs. br CC.
    zs.
    chunk_join DIR DIR2. chunk_join DIR DIR3.
    unfold pcw_lregs in K. eapply K. 2:{ exact DIR. } 2:{ reflexivity. }
    split; [exact FRT|]. split; [eexists; exact FRL|]. repeat (split; [assumption|]). assumption.
  Qed.


  Ltac norm_stk H tgt :=
    lazymatch type of H with stk _ _ _ ?hi =>
      replace hi with tgt in H by (cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul];
        lia) end.

  Notation POST := (printf_common_int.printf_common_post segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo
    m).

  Lemma pcw_L_last : forall mc aq,
    pcw_INV mc -> rw_cells segs mc (bv_unsigned sp + -2216) dcells1 ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF segs RNG POST (MS (pcw_lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + L)) aq y22 y28
      y29 y30 y31)
                          F (Z_to_bv 64 (za + 0x140)) fc None mc (seg_rom segs)).
  Proof using FB FIMG FL KLO LO RI RSTK ST ZCA ZCA2 ZIMG ZOK ZOK2. ltac2:(PinC.pin_clear [@FB; @FIMG; @FL; @KLO; @LO;
    @RI; @RSTK; @ST; @ZCA; @ZCA2; @ZIMG; @ZOK; @ZOK2]).
    intros mc aq IV DIR. intros. unfold pcw_lregs. prep IV.
    assert (HL : nth_error (fstr ++ [Z_to_bv 8 0]) (Z.to_nat L) = Some (Z_to_bv 8 0)) by (rewrite nth_error_app2,
      Nat2Z.id, Nat.sub_diag by lia; reflexivity).
    assert (CC : True) by exact I.
    pose proof (pcw_fmt_rd mc L (Z_to_bv 8 0) MI1 MU1 HL ltac:(lia)) as RD.
    zs. cbv beta. rewrite unsigned_lit8 by zg5. zs. br CC. zs. br CC.
    zs. cbv beta. rewrite unsigned_lit8 by zg5. zs. br CC. zs.
    zs. cbv beta. rewrite unsigned_lit8 by zg5. zs. br CC.
    clear RD. zs. do 13 zs. zs. zs.
    pose proof (stk_release _ _ _ _ _ ST1 FRL ltac:(lia)) as SK1. norm_stk SK1 (bv_unsigned sp + -2216)%Z.
    pose proof (stk_release _ _ _ _ _ SK1 DIR ltac:(lia)) as SK2. norm_stk SK2 (bv_unsigned sp + -2176)%Z.
    pose proof (stk_merge _ _ _ _ _ SK2 STM ltac:(lia)) as SK3.
    pose proof (stk_release _ _ _ _ _ SK3 FRT ltac:(lia)) as SK4. norm_stk SK4 (bv_unsigned sp).
    replace (bv_unsigned sp + -2320)%Z with (bv_unsigned sp - 2320)%Z in MU1 by lia.
    finish.
  Qed.


  Theorem pcw_printf_common_int1 : forall pre b37 bc post,
    fstr = pre ++ b37 :: bc :: post ->
    Forall (fun b : byte => bv_unsigned b <> 37%Z) pre -> Forall (fun b : byte => bv_unsigned b <> 37%Z) post ->
    bv_unsigned b37 = 37%Z -> pcw_intconv (bv_unsigned bc) -> post <> [] ->
    evtF segs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
      t5 t6)
                          F (Z_to_bv 64 za) fc None m (seg_rom segs)).
  Proof using A1 FB FIMG FL FZ GOT KLO LO MI NOZ RI RSHF RSTK SHB ST ZB_fgvs ZB_imemset ZB_istrchr ZB_istrlen ZCA ZCA2
    ZIMG ZOK ZOK2 ZRG_d_200 ZRG_g__ZN11__sanitizer21common_flags_dont_useE ZRG_s___asan_shadow_memory_dynamic_address
    ZRO_d_200 ZSTR. ltac2:(PinC.pin_clear [@A1; @FB; @FIMG; @FL; @FZ; @GOT; @KLO; @LO; @MI; @NOZ; @RI; @RSHF; @RSTK;
    @SHB; @ST; @ZB_fgvs; @ZB_imemset; @ZB_istrchr; @ZB_istrlen; @ZCA; @ZCA2; @ZIMG; @ZOK; @ZOK2; @ZRG_d_200;
    @ZRG_g__ZN11__sanitizer21common_flags_dont_useE; @ZRG_s___asan_shadow_memory_dynamic_address; @ZRO_d_200; @ZSTR]).
    intros pre b37 bc post EF NP1 NP2 E37 HC NE.
    assert (LEN : length fstr = (length pre + 2 + length post)%nat) by (rewrite EF, length_app; cbn; lia).
    assert (NE' : (1 <= length post)%nat) by (destruct post; [congruence | cbn; lia]).
    set (np := Z.of_nat (length pre)).
    eapply pcw_L_entry. intros mc dj IV DIR. intros.
    eapply (pcw_L_head _ mc [CB 40 dj]); [exact IV | exact DIR | reflexivity |]. clear mc dj IV DIR. intros mc IV DIR.
      intros.
    replace (Z_to_bv 64 FMT) with (Z_to_bv 64 (FMT + 0)) by (f_equal; lia).
    pose proof IV as IV'. destruct IV' as (_ & _ & _ & _ & MUc & _ & MIc & _).
    eapply (pcw_L_skip _ mc (length pre) 0); [exact MIc | exact MUc | zg5 | lia | |].
    { intros j b Hj Hb. eapply (proj1 (Forall_forall _ _) NP1). eapply nth_error_In. rewrite EF, nth_error_app1 in Hb by
      lia. exact Hb. }
    clear MUc MIc. intros. rewrite Z.add_0_l.
    eapply (pcw_L_dirA _ mc np _ b37 bc); [exact IV | exact DIR | lia | lia | | exact E37 | | exact (proj1 (pcw_cfacts _
      HC)) |].
    { rewrite EF. replace (Z.to_nat np) with (length pre) by lia. rewrite nth_error_app2, Nat.sub_diag by lia.
      reflexivity. }
    { rewrite EF. replace (Z.to_nat (np + 1)) with (length pre + 1)%nat by lia. rewrite nth_error_app2 by lia.
      replace (length pre + 1 - length pre)%nat with 1%nat by lia. reflexivity. }
    clear mc IV DIR. intros mc IV DIR. intros.
    eapply (pcw_L_dirB _ mc np); [exact IV | exact DIR | lia | lia | exact HC |].
    clear mc IV DIR. intros mc dcs IV DIR SZ. intros. unfold pcw_lregs.
    destruct (nth_error post 0) as [b2|] eqn:E2. 2:{ exfalso. apply nth_error_None in E2. lia. }
    assert (H2 : nth_error fstr (Z.to_nat (np + 2)) = Some b2).
    { rewrite EF. replace (Z.to_nat (np + 2)) with (length pre + 2)%nat by lia. rewrite nth_error_app2 by lia.
      replace (length pre + 2 - length pre)%nat with 2%nat by lia. exact E2. }
    pose proof IV as IV'. prep IV'.
    destruct (pcw_fmt_char mc (np + 2) MI1 MU1 ltac:(lia)) as (b2' & Hb2 & NZ2 & RB2 & RD2). rewrite H2 in Hb2.
      injection Hb2 as <-.
    replace (FMT + np + 2)%Z with (FMT + (np + 2))%Z by lia.
    zs. cbv beta. zs. assert (CC : True) by exact I. br NZ2.
    eapply (pcw_L_head _ mc dcs); [exact IV | exact DIR | exact SZ |].
    clear mc IV DIR SZ FRT FRL STM ST1 MU1 WM1 MI1 GOT1 SHB1 RD2. intros mc IV DIR. intros.
    pose proof IV as IV'. destruct IV' as (_ & _ & _ & _ & MUc & _ & MIc & _).
    eapply (pcw_L_skip _ mc (length post) (np + 2)); [exact MIc | exact MUc | lia | lia | |].
    { intros j b Hj Hb. eapply (proj1 (Forall_forall _ _) NP2). eapply nth_error_In with (n := (j - (length pre +
      2))%nat).
      rewrite EF, nth_error_app2 in Hb by lia.
      replace (j - length pre)%nat with (S (S (j - (length pre + 2)))) in Hb by lia. exact Hb. }
    intros. replace (np + 2 + Z.of_nat (length post))%Z with L by lia.
    eapply pcw_L_last; [exact IV | exact DIR].
  Qed.




  Variables (Sa : Z) (sstr : list byte) (RLO RHI : Z).
  Hypothesis LAY : rt_layout m.
  Hypothesis VAQ : rw_cells segs m (bv_unsigned a2) [C8 (Z_to_bv 64 Sa)].
  Hypothesis SEPV : (bv_unsigned sp <= bv_unsigned a2 /\ bv_unsigned a2 + 8 <= 2^64)%Z.
  Hypothesis SSTR : bytes_at segs m Sa (sstr ++ [Z_to_bv 8 0]).
  Hypothesis SNOZ : Forall (fun b : byte => bv_unsigned b <> 0%Z) sstr.
  Notation LS := (Z.of_nat (length sstr)).
  Notation NS := (Z.of_nat (length sstr) + 1)%Z.
  Hypothesis SEPS : (Sa + NS <= bv_unsigned sp - 2320 \/ bv_unsigned sp <= Sa)%Z.
  Hypothesis APPS : app_blk Sa (Sa + NS).
  Hypothesis SPOS : (0 < Sa)%Z.
  Hypothesis USTR : unpoisoned m Sa (Sa + NS).
  Hypothesis NSZ : (NS <= 2^40)%Z.
  Hypothesis R1 : (RLO <= Sa /\ Sa + NS <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z.
  Hypothesis WR1 : wr_at segs m (shad RLO) (shad RHI - shad RLO).
  Hypothesis RVA : rng RNG (bv_unsigned a2) 8.
  Hypothesis RS : rng RNG Sa NS.
  Hypothesis RSH1 : rng RNG (shad RLO) (shad RHI - shad RLO).



  Definition pcw_INVS (mc : word -> option byte) : Prop :=
    pcw_INV mc /\ rt_layout mc /\ unpoisoned mc Sa (Sa + NS) /\ wr_at segs mc (shad RLO) (shad RHI - shad RLO)
    /\ bytes_at segs mc Sa (sstr ++ [Z_to_bv 8 0]) /\ rw_cells segs mc (bv_unsigned a2) [C8 (Z_to_bv 64 Sa)].

  Definition pcw_BND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2320 /\ KHIGH <= lo /\ 1 <= NS /\ NS <= 2^40
     /\ 0 < Sa /\ Sa + NS + 8 <= KEND
     /\ 2147450880 <= shad RLO /\ shad RLO <= shad Sa /\ shad (Sa + NS - 1) + 1 <= shad RHI /\ shad RHI <= KHIGH
     /\ 0 <= Z.shiftr Sa 3 < 2^44 /\ 0 <= Z.shiftr (Sa + NS + -1) 3 < 2^44
     /\ shad RLO mod 8 = 0 /\ shad RHI mod 8 = 0
     /\ RLO <= Sa /\ Sa + NS <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0
     /\ bv_unsigned sp <= bv_unsigned a2 /\ bv_unsigned a2 + 8 <= 2^64)%Z.
  Lemma pcw_BND_ok : pcw_BND.
  Proof using APPS KLO LO NSZ R1 SEPV SPOS ST. ltac2:(PinC.pin_clear [@APPS; @KLO; @LO; @NSZ; @R1; @SEPV; @SPOS; @ST]).
    unfold pcw_BND. destruct ST as (L0 & _). destruct APPS as [LES AS]. unfold KLOW, KHIGH, KEND in *.
    rewrite !shad_div, !Z.shiftr_div_pow2 by zg5. unfold ASHOFF.
    Z.div_mod_to_equations. nia.
  Qed.
  Local Ltac acc_facts B ::= pose proof pcw_BND_ok as B; unfold pcw_BND, KHIGH, KEND in B.

  Definition pcw_BLS : Prop :=
    (1 <= NS /\ NS <= 2^40 /\ 0 < Sa /\ Sa + NS + 8 <= 2^47
     /\ 0 <= Z.shiftr Sa 3 < 2^44 /\ 0 <= Z.shiftr (Sa + NS + -1) 3 < 2^44
     /\ 2147450880 <= shad RLO /\ shad RLO <= shad Sa /\ shad (Sa + NS - 1) + 1 <= shad RHI /\ shad RHI <=
       17594333495296
     /\ bv_unsigned sp <= bv_unsigned a2 /\ bv_unsigned a2 + 8 <= 2^64)%Z.
  Lemma pcw_BLS_ok : pcw_BLS. Proof using APPS KLO LO NSZ R1 SEPV SPOS ST. ltac2:(PinC.pin_clear [@APPS; @KLO; @LO;
    @NSZ; @R1; @SEPV; @SPOS; @ST]). pose proof pcw_BND_ok as B. unfold pcw_BND, KHIGH, KEND in B. unfold pcw_BLS. lia.
    Qed.

  Lemma pcw_invs_of : forall mc, pcw_INV mc -> pcw_INVS mc.
  Proof using APPS KLO LAY LO NSZ R1 SEPS SEPV SPOS SSTR ST USTR VAQ WR1 ZIMG ZRG_s__ZN6__asan11kHighMemEndE.
    ltac2:(PinC.pin_clear [@APPS; @KLO; @LAY; @LO; @NSZ; @R1; @SEPS; @SEPV; @SPOS; @SSTR; @ST; @USTR; @VAQ; @WR1; @ZIMG;
    @ZRG_s__ZN6__asan11kHighMemEndE]).
    intros mc IV. pose proof IV as (FRT & (j0 & FRL) & STM & ST1 & MU1 & WM1 & MI1 & GOT1 & SHB1).
    pose proof pcw_BND_ok as B. unfold pcw_BND, KHIGH, KEND in B.
    split; [exact IV|].
    split. { eapply rw_cells_transport; [exact LAY | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize
      Nat.add]. lia. }
    assert (SS : (shad (Sa + NS - 1) + 1 <= 17594333495296)%Z) by (rewrite shad_div; unfold ASHOFF;
      Z.div_mod_to_equations; lia).
    split. { eapply unpoisoned_munch; [exact USTR | exact MU1 |]. cbn [disjoint_from]. lia. }
    split. { eapply wr_at_transport; eassumption. }
    split. { eapply bytes_at_transport; [exact SSTR | exact MU1 |]. rewrite length_app. cbn [length disjoint_from]. lia.
      }
    eapply rw_cells_transport; [exact VAQ | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize Nat.add]. lia.
  Qed.

  Ltac preps IV :=
    let IVS := fresh "IVS" in pose proof (pcw_invs_of _ IV) as IVS;
    destruct IVS as (_ & LAY1 & US1 & WR11 & SSTR1 & VAQ1);
    prep IV;
    let B := fresh "BS" in pose proof pcw_BLS_ok as B; unfold pcw_BLS in B;
    try change (?P) with (sf_hide P) in SEPS; try change (?P) with (sf_hide P) in R1; try change (?P) with (sf_hide P)
      in SEPV;
    try change (?P) with (sf_hide P) in SSTR; try change (?P) with (sf_hide P) in NSZ.

  Ltac unland K :=
    change 18446744073709551615%Z with (Z.ones 64) in K; rewrite ?Z.land_ones in K by zg5;
    change (2 ^ 64)%Z with 18446744073709551616%Z in K.

  Definition pcw_KS (Q : machine_state -> Prop) (i : Z) : Prop :=
    forall mc' dcs', pcw_INV mc' -> rw_cells segs mc' (bv_unsigned sp + -2216) dcs' -> cells_size dcs' = 40%nat ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF segs RNG Q (MS (pcw_lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + i + 2)) (Z_to_bv
         64 (bv_unsigned a2 + 8)) y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (za + 0x10c)) fc None mc' (seg_rom segs)).

  Definition pcw_sregs (i : Z) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x23 x28 x29 x30 x31 : word) :=
    mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp x5 x6 x7 sp (Z_to_bv 64 (-1)) x10 x11 x12 x13 x14 x15 x16 x17
        (Z_to_bv 64 10) (Z_to_bv 64 (FMT + i + 2)) (Z_to_bv 64 d_220) (Z_to_bv 64 (bv_unsigned a2 + 8)) x22 x23
        (Z_to_bv 64 (bv_unsigned sp + -2184)) (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37) x28 x29 x30 x31.

  Lemma pcw_LS_X : forall Q i mc dcs, pcw_KS Q i -> pcw_INV mc -> rw_cells segs mc (bv_unsigned sp + -2216) dcs ->
    cells_size dcs = 40%nat ->
    forall x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x23 x28 x29 x30 x31,
    evtF segs RNG Q (MS (pcw_sregs i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x23 x28 x29 x30 x31)
                       F (Z_to_bv 64 (za + 0x48c)) fc None mc (seg_rom segs)).
  Proof using FIMG FL KLO LO RSTK ST ZCA ZIMG ZOK. ltac2:(PinC.pin_clear [@FIMG; @FL; @KLO; @LO; @RSTK; @ST; @ZCA;
    @ZIMG; @ZOK]).
    intros Q i mc dcs K IV DIR SZ. intros. unfold pcw_sregs. prep IV.
    zs. zs. unfold pcw_KS, pcw_lregs in K. eapply K; [| exact DIR | exact SZ].
    split; [exact FRT|]. split; [eexists; exact FRL|]. repeat (split; [assumption|]). assumption.
  Qed.

  Lemma pcw_LS_L : forall Q i mc dcs (k : nat) (c : Z), pcw_KS Q i -> pcw_INV mc -> rw_cells segs mc (bv_unsigned sp +
    -2216) dcs -> cells_size dcs = 40%nat ->
    (NS <= 64)%Z -> Z.to_nat (shad (Sa + NS - 1) - c) = k -> (shad Sa <= c < shad (Sa + NS - 1))%Z ->
    forall x1 x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31,
    evtF segs RNG Q (MS (pcw_sregs i x1 x5 x6 x7 (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (Sa + NS + -1) 3))
      (Z_to_bv 64 0) x13 x14 x15 x16 x17
                              (Z_to_bv 64 Sa) (Z_to_bv 64 NS) x28 x29 x30 x31)
                       F (Z_to_bv 64 (za + 0x59c)) fc None mc (seg_rom segs)).
  Proof using APPS FIMG FL KLO LAY LO NSZ R1 RSH1 RSTK SEPS SEPV SPOS SSTR ST USTR VAQ WR1 ZCA ZIMG ZOK
    ZRG_s__ZN6__asan11kHighMemEndE. ltac2:(PinC.pin_clear [@APPS; @FIMG; @FL; @KLO; @LAY; @LO; @NSZ; @R1; @RSH1; @RSTK;
    @SEPS; @SEPV; @SPOS; @SSTR; @ST; @USTR; @VAQ; @WR1; @ZCA; @ZIMG; @ZOK; @ZRG_s__ZN6__asan11kHighMemEndE]).
    intros Q i mc dcs k c K IV DIR SZ N1 Hk Hc. intros. unfold pcw_sregs. pose proof IV as IV0. preps IV.
    revert c x13 Hk Hc. induction k as [|k IH]; intros c x13 Hk Hc; [exfalso; lia|].
    assert (SL : (shad (Sa + NS - 1) = 2147450880 + Z.shiftr (Sa + NS + -1) 3)%Z) by (unfold shad, ASHOFF; f_equal;
      f_equal; lia).
    pose proof (unpoisoned_full_rd segs mc Sa (Sa + NS) c US1 ltac:(lia)
                  ltac:(rewrite !shad_div in Hc; unfold ASHOFF in *; Z.div_mod_to_equations; lia)) as RDc.
    zstep. cbv beta. zsimp. zstep. zstep. fold_lits. zstep. if_cases K1; zify_cond K1.
    - apply IH; lia.
    - zstep. zstep. if_cases K'; zify_cond K'. 2:{ exfalso. clear - K'. cbv in K'. lia. }
      eapply pcw_LS_X; eassumption.
  Qed.

  Lemma pcw_LS_E : forall Q i mc dcs, pcw_KS Q i -> pcw_INV mc -> rw_cells segs mc (bv_unsigned sp + -2216) dcs ->
    cells_size dcs = 40%nat ->
    (NS <= 64)%Z ->
    forall x1 x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31,
    evtF segs RNG Q (MS (pcw_sregs i x1 x5 x6 x7 (Z_to_bv 64 (2147450880 + Z.shiftr Sa 3)) (Z_to_bv 64 (2147450880 +
      Z.shiftr (Sa + NS + -1) 3))
                              (Z_to_bv 64 (Sa + NS + -1)) x13 x14 x15 x16 x17 (Z_to_bv 64 Sa) (Z_to_bv 64 NS) x28 x29
                                x30 x31)
                       F (Z_to_bv 64 (za + 0x580)) fc None mc (seg_rom segs)).
  Proof using APPS FIMG FL KLO LAY LO NSZ R1 RSH1 RSTK SEPS SEPV SPOS SSTR ST USTR VAQ WR1 ZCA ZIMG ZOK
    ZRG_s__ZN6__asan11kHighMemEndE. ltac2:(PinC.pin_clear [@APPS; @FIMG; @FL; @KLO; @LAY; @LO; @NSZ; @R1; @RSH1; @RSTK;
    @SEPS; @SEPV; @SPOS; @SSTR; @ST; @USTR; @VAQ; @WR1; @ZCA; @ZIMG; @ZOK; @ZRG_s__ZN6__asan11kHighMemEndE]).
    intros Q i mc dcs K IV DIR SZ N1. intros. unfold pcw_sregs. pose proof IV as IV0. preps IV.
    destruct (unpoisoned_check_rd segs mc Sa (Sa + NS) (Sa + NS + -1) 1 US1 ltac:(lia) ltac:(lia) ltac:(zg5)
      ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
    unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
    zstep. rewrite sxb_sval. do 5 zstep.
    rewrite land7_mod. rewrite (aip_zero ((Sa + NS + -1) mod 8) (sval b2)) by (Z.div_mod_to_equations; lia).
    zstep. if_cases K6; zify_cond K6.
    - zstep. zstep. if_cases K7; zify_cond K7. 2:{ exfalso. clear - K7. cbv in K7. lia. }
      eapply pcw_LS_X; eassumption.
    - eapply (pcw_LS_L Q i mc dcs); [exact K | exact IV0 | exact DIR | exact SZ | exact N1 | reflexivity |].
      unfold shad, ASHOFF in K6 |- *. rewrite !Z.shiftr_div_pow2 in K6 |- * by zg5. change (2^3)%Z with 8%Z in K6 |- *.
      Z.div_mod_to_equations; lia.
  Qed.

  Lemma pcw_LS_C : forall Q i mc dcs, pcw_KS Q i -> pcw_INV mc -> rw_cells segs mc (bv_unsigned sp + -2216) dcs ->
    cells_size dcs = 40%nat ->
    forall x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31,
    evtF segs RNG Q (MS (pcw_sregs i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 Sa) (Z_to_bv 64 NS) x28 x29
      x30 x31)
                       F (Z_to_bv 64 (za + 0x530)) fc None mc (seg_rom segs)).
  Proof using APPS FIMG FL KLO LAY LO NSZ R1 RI RSH1 RSTK SEPS SEPV SPOS SSTR ST USTR VAQ WR1 ZB_rip ZCA ZIMG ZNI ZOK
    ZRG_g__ZN11__sanitizer21common_flags_dont_useE ZRG_s__ZN6__asan11kHighMemEndE
    ZRG_s___asan_shadow_memory_dynamic_address. ltac2:(PinC.pin_clear [@APPS; @FIMG; @FL; @KLO; @LAY; @LO; @NSZ; @R1;
    @RI; @RSH1; @RSTK; @SEPS; @SEPV; @SPOS; @SSTR; @ST; @USTR; @VAQ; @WR1; @ZB_rip; @ZCA; @ZIMG; @ZNI; @ZOK;
    @ZRG_g__ZN11__sanitizer21common_flags_dont_useE; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s___asan_shadow_memory_dynamic_address]).
    intros Q i mc dcs K IV DIR SZ. intros. unfold pcw_sregs. pose proof IV as IV0. preps IV.
    zstep. rewrite zb_lxor_ones by lia. zstep. if_cases K1; zify_cond K1. { exfalso. clear -K1 BS. lia. }
    zstep. zstep. zstep. if_cases K2; zify_cond K2.
    -
      assert (N1 : (64 < NS)%Z) by (unland K2; clear - K2 BS; Z.div_mod_to_equations; lia).
      zstep. if_cases K3; zify_cond K3. 2:{ exfalso. clear -K3 BS. lia. }
      zstep. zstep. zstep.
      unfold sf_hide in LO.
      call_sp ZH_rip;
        [ exact MI1 | exact ST1 | lia | unfold KHIGH; lia | exact GOT1 | exact SHB1 | exact LAY1
        | zsimp; exact APPS | zsimp; exact US1
        | zsimp; pose proof pcw_BND_ok as B9; unfold pcw_BND in B9; lia
        | eapply rng_sub'; [exact RSTK | lia] | ].
      zstep. if_cases K4; zify_cond K4. 2:{ exfalso. clear -K4. cbv in K4. lia. }
      eapply pcw_LS_X; [exact K | | eassumption | exact SZ].
      split; [exact FRT|]. split; [eexists; exact FRL|]. repeat (split; [assumption|]). assumption.
    -
      assert (N1 : (NS <= 64)%Z) by (unland K2; clear - K2 BS; Z.div_mod_to_equations; lia).
      do 11 zstep.
      change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by zg5. zsimp.
      unfold sf_hide in R1.
      destruct (shadow_probe8 segs mc RLO RHI Sa WR11 ltac:(apply ZNI; pose proof pcw_BND_ok as B9; unfold pcw_BND in
        B9; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R1; lia)) as [w1 P1].
      destruct (shadow_probe8 segs mc RLO RHI (Sa + NS + -1) WR11 ltac:(apply ZNI; pose proof pcw_BND_ok as B9; unfold
        pcw_BND in B9; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R1; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      do 4 zstep. prr [10;11;12;13]%Z. if_cases K5; zify_cond K5.
      + eapply pcw_LS_X; eassumption.
      + eapply pcw_LS_E; eassumption.
  Qed.

  Lemma pcw_L_dirS : forall Q mc (i : Z) bc,
    pcw_INV mc -> rw_cells segs mc (bv_unsigned sp + -2216) (dcellsA (FMT + i) bc) ->
    (0 <= i)%Z -> (i + 2 <= L)%Z -> pcw_sconv (bv_unsigned bc) -> pcw_KS Q i ->
    forall y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31,
    evtF segs RNG Q (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 sp (Z_to_bv 64 (FMT + i)) (Z_to_bv
      64 (bv_unsigned bc)) y11 y12 y13 y14 y15 y16 y17
                 (Z_to_bv 64 10) (Z_to_bv 64 (FMT + i + 2)) (Z_to_bv 64 d_220) a2 (Z_to_bv 64 (FMT + i + 1)) (Z_to_bv 64
                   9) (Z_to_bv 64 (bv_unsigned sp + -2184))
                 (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37) y28 y29 y30 y31)
                       F (Z_to_bv 64 (za + 0x2bc)) fc None mc (seg_rom segs)).
  Proof using APPS FIMG FL KLO LAY LO NSZ R1 RI RS RSH1 RSTK RVA SEPS SEPV SNOZ SPOS SSTR ST USTR VAQ WR1 ZB_istrchr
    ZB_istrlen ZB_rip ZCA ZIMG ZNI ZOK ZRG_g__ZN11__sanitizer21common_flags_dont_useE ZRG_s__ZN6__asan11kHighMemEndE
    ZRG_s___asan_shadow_memory_dynamic_address ZSTR. ltac2:(PinC.pin_clear [@APPS; @FIMG; @FL; @KLO; @LAY; @LO; @NSZ;
    @R1; @RI; @RS; @RSH1; @RSTK; @RVA; @SEPS; @SEPV; @SNOZ; @SPOS; @SSTR; @ST; @USTR; @VAQ; @WR1; @ZB_istrchr;
    @ZB_istrlen; @ZB_rip; @ZCA; @ZIMG; @ZNI; @ZOK; @ZRG_g__ZN11__sanitizer21common_flags_dont_useE;
    @ZRG_s__ZN6__asan11kHighMemEndE; @ZRG_s___asan_shadow_memory_dynamic_address; @ZSTR]).
    intros Q mc i bc IV DIR Hi HiL HC K. intros. pose proof IV as IV0. preps IV.
    destruct (pcw_sfacts _ HC) as (_ & CR & N109 & N110 & F3 & F4 & F5 & F6).
    pose proof (conj CR (conj N109 N110)) as CC.
    recell DIR 2%nat 1%nat [C4 (Z_to_bv 64 4294967295); C4 (Z_to_bv 64 4294967295)].
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. br CC.
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. br CC.
    zs. cbv beta. rewrite unsigned_lit8 by zg5. zs. br CC.
    zs. cbv beta. rewrite unsigned_lit8 by zg5. zs. br CC.
    zs. cbv beta. zs. zs. br CC. zs. zs.
    call ZH_istrchr. all: prem. unfold istrchr.istrchr_res. rewrite F3. rewrite unsigned_lit by (pose proof
      pcw_rg_d_792; cbn; lia). dpos CC pcw_pos_d_792.
    zs. cbv beta. zs. br CC.
    zs. zs. zs. call ZH_istrchr. all: prem. rewrite (pcw_istrchr_res_none _ _ _ F4).
    zs. zs. zs. br CC.
    zs. zs. zs. call ZH_istrchr. all: prem. unfold istrchr.istrchr_res. rewrite F5. rewrite unsigned_lit by (pose proof
      pcw_rg_d_980; cbn; lia). dpos CC pcw_pos_d_980.
    zs. zs. br CC. zs. cbv beta. rewrite unsigned_lit8 by zg5. zs. br CC.
    zs. zs.
    zs. cbv beta. zs. zs. call ZH_istrchr. all: prem. unfold istrchr.istrchr_res. rewrite F6. rewrite unsigned_lit by
      (pose proof pcw_rg_d_1044; cbn; lia). dpos CC pcw_pos_d_1044.
    zs. br CC. zs.
    zs. cbv beta. zs. zs. br CC.
    zs. zs. br CC. zs. br CC.
    zs. zs. zs. br BS.
    zs. cbv beta. rewrite unsigned_lit8 by zg5. zs. br CC.
    zs. change (sx32 (Z_to_bv 64 0)) with (Z_to_bv 64 0). zs. br CC.
    zs. zs.
    unfold sf_hide in SSTR1.
    call ZH_istrlen. all: prem.
    zs.
    cbn [app] in DIR.
    eapply (pcw_LS_C Q i); [exact K | | exact DIR | reflexivity].
    split; [exact FRT|]. split; [eexists; exact FRL|]. repeat (split; [assumption|]). assumption.
  Qed.

  Theorem pcw_printf_common_str1 : forall pre b37 bc post,
    fstr = pre ++ b37 :: bc :: post ->
    Forall (fun b : byte => bv_unsigned b <> 37%Z) pre -> Forall (fun b : byte => bv_unsigned b <> 37%Z) post ->
    bv_unsigned b37 = 37%Z -> pcw_sconv (bv_unsigned bc) -> post <> [] ->
    evtF segs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
      t5 t6)
                          F (Z_to_bv 64 za) fc None m (seg_rom segs)).
  Proof using A1 APPS FB FIMG FL FZ GOT KLO LAY LO MI NOZ NSZ R1 RI RS RSH1 RSHF RSTK RVA SEPS SEPV SHB SNOZ SPOS SSTR
    ST USTR VAQ WR1 ZB_imemset ZB_istrchr ZB_istrlen ZB_rip ZCA ZCA2 ZIMG ZNI ZOK ZOK2 ZRG_d_200
    ZRG_g__ZN11__sanitizer21common_flags_dont_useE ZRG_s__ZN6__asan11kHighMemEndE
    ZRG_s___asan_shadow_memory_dynamic_address ZRO_d_200 ZSTR. ltac2:(PinC.pin_clear [@A1; @APPS; @FB; @FIMG; @FL; @FZ;
    @GOT; @KLO; @LAY; @LO; @MI; @NOZ; @NSZ; @R1; @RI; @RS; @RSH1; @RSHF; @RSTK; @RVA; @SEPS; @SEPV; @SHB; @SNOZ; @SPOS;
    @SSTR; @ST; @USTR; @VAQ; @WR1; @ZB_imemset; @ZB_istrchr; @ZB_istrlen; @ZB_rip; @ZCA; @ZCA2; @ZIMG; @ZNI; @ZOK;
    @ZOK2; @ZRG_d_200; @ZRG_g__ZN11__sanitizer21common_flags_dont_useE; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRO_d_200; @ZSTR]).
    intros pre b37 bc post EF NP1 NP2 E37 HC NE.
    assert (LEN : length fstr = (length pre + 2 + length post)%nat) by (rewrite EF, length_app; cbn; lia).
    assert (NE' : (1 <= length post)%nat) by (destruct post; [congruence | cbn; lia]).
    set (np := Z.of_nat (length pre)).
    eapply pcw_L_entry. intros mc dj IV DIR. intros.
    eapply (pcw_L_head _ mc [CB 40 dj]); [exact IV | exact DIR | reflexivity |]. clear mc dj IV DIR. intros mc IV DIR.
      intros.
    replace (Z_to_bv 64 FMT) with (Z_to_bv 64 (FMT + 0)) by (f_equal; lia).
    pose proof IV as IV'. destruct IV' as (_ & _ & _ & _ & MUc & _ & MIc & _).
    eapply (pcw_L_skip _ mc (length pre) 0); [exact MIc | exact MUc | zg5 | lia | |].
    { intros j b Hj Hb. eapply (proj1 (Forall_forall _ _) NP1). eapply nth_error_In. rewrite EF, nth_error_app1 in Hb by
      lia. exact Hb. }
    clear MUc MIc. intros. rewrite Z.add_0_l.
    eapply (pcw_L_dirA _ mc np _ b37 bc); [exact IV | exact DIR | lia | lia | | exact E37 | | exact (proj1 (pcw_sfacts _
      HC)) |].
    { rewrite EF. replace (Z.to_nat np) with (length pre) by lia. rewrite nth_error_app2, Nat.sub_diag by lia.
      reflexivity. }
    { rewrite EF. replace (Z.to_nat (np + 1)) with (length pre + 1)%nat by lia. rewrite nth_error_app2 by lia.
      replace (length pre + 1 - length pre)%nat with 1%nat by lia. reflexivity. }
    clear mc IV DIR. intros mc IV DIR. intros.
    eapply (pcw_L_dirS _ mc np); [exact IV | exact DIR | lia | lia | exact HC |].
    clear mc IV DIR. unfold pcw_KS. intros mc dcs IV DIR SZ. intros. unfold pcw_lregs.
    destruct (nth_error post 0) as [b2|] eqn:E2. 2:{ exfalso. apply nth_error_None in E2. lia. }
    assert (H2 : nth_error fstr (Z.to_nat (np + 2)) = Some b2).
    { rewrite EF. replace (Z.to_nat (np + 2)) with (length pre + 2)%nat by lia. rewrite nth_error_app2 by lia.
      replace (length pre + 2 - length pre)%nat with 2%nat by lia. exact E2. }
    pose proof IV as IV'. prep IV'.
    destruct (pcw_fmt_char mc (np + 2) MI1 MU1 ltac:(lia)) as (b2' & Hb2 & NZ2 & RB2 & RD2). rewrite H2 in Hb2.
      injection Hb2 as <-.
    replace (FMT + np + 2)%Z with (FMT + (np + 2))%Z by lia.
    zs. cbv beta. zs. assert (CC : True) by exact I. br NZ2.
    eapply (pcw_L_head _ mc dcs); [exact IV | exact DIR | exact SZ |].
    clear mc IV DIR SZ FRT FRL STM ST1 MU1 WM1 MI1 GOT1 SHB1 RD2. intros mc IV DIR. intros.
    pose proof IV as IV'. destruct IV' as (_ & _ & _ & _ & MUc & _ & MIc & _).
    eapply (pcw_L_skip _ mc (length post) (np + 2)); [exact MIc | exact MUc | lia | lia | |].
    { intros j b Hj Hb. eapply (proj1 (Forall_forall _ _) NP2). eapply nth_error_In with (n := (j - (length pre +
      2))%nat).
      rewrite EF, nth_error_app2 in Hb by lia.
      replace (j - length pre)%nat with (S (S (j - (length pre + 2)))) in Hb by lia. exact Hb. }
    intros. replace (np + 2 + Z.of_nat (length post))%Z with L by lia.
    eapply pcw_L_last; [exact IV | exact DIR].
  Qed.

End PC.
End CANSEC1.
End ZPC.
End P5pc.
Local Ltac Lia.lia ::= lia_tuned.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Import P5pc.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require __towrite_c.
Import ListNotations.
Open Scope Z_scope.

Section AExitClose.
Variable SY : AsanS.t.

(** * Closing theorem: exit's prefix contract ([aexit_prefix.aexit_prefix_c], A/Prog/exit_c.v) over the record

    Each field Variable of [aexit_top] is [AsanS.<field> SY]; [atx_exit], [funcs_on_exitA_post] and
    [funcs_on_exit_specA_stmt] are the contract's.  The contract has no [AATX_N] and no [atx_addr]: they are
    parameters here, for a build's own (AsanW/AF_atexit.v, module AF_atexit of BothW/BothExit.v), where [ADDR_eq] is the
    definition of [atx_addr] and [ATXM] is the lemma [atx_exit_munch].  [ZORD] has the conjuncts of the Section's
    [ZORD]. *)
Theorem aexit_prefix_close (segs : list Segment) (k1 k2 k3 k4 k5 k6 d_20 c_72 d_96 d_112 AATX_N : Z)
    (atx_addr : Z -> Prop)
    (IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? 0x5e7000) = true)
    (ADDR_eq : atx_addr = fun a : Z => (AsanS.s_finished_atexit SY <= a < AsanS.s_finished_atexit SY + AATX_N)
                                       \/ (AsanS.s_oft_in_callback SY <= a < AsanS.s_oft_in_callback SY + 1))
    (ATXM : forall W m m', munch W m m' -> wmono segs m m' -> (forall a, atx_addr a -> outside W a) ->
       aexit_prefix.atx_exit segs SY m -> aexit_prefix.atx_exit segs SY m')
    (ZC_EX : code_ok segs (AsanS.s_exit SY) (exit_items (AsanS.s_exit_exit_lock SY) (AsanS.s___funcs_on_exit SY)
       (AsanS.s___libc_exit_fini SY) (AsanS.s___stdio_exit SY) (AsanS.s__Exit SY)))
    (ZC_LEF : code_ok segs (AsanS.s___libc_exit_fini SY) (__libc_exit_fini_items (AsanS.g__ZL7preinit SY) d_20 c_72))
    (ZC_R72 : code_ok segs c_72 [IW 0x00008067])
    (ZC_DF : code_ok segs (AsanS.s___do_fini SY) (__do_fini_items (AsanS.s___do_fini___finalized SY)
       (AsanS.g___cxa_finalize SY) (AsanS.s___dso_handle SY) (AsanS.s___cxa_finalize SY) d_96 d_112))
    (ZC_CXA : code_ok segs (AsanS.s___cxa_finalize SY) [IW 0x00008067])
    (ZORD :
   ((0x10000 <=? (AsanS.s_exit SY)) && ((AsanS.s_exit SY) + 116 <=? 0x5f7000)
    && (0x10000 <=? (AsanS.s___libc_exit_fini SY)) && ((AsanS.s___libc_exit_fini SY) <? 0x5f7000)
    && (0x10000 <=? c_72) && (c_72 + 4 <=? 0x5f7000) && (0x10000 <=? (AsanS.s___do_fini SY))
    && ((AsanS.s___do_fini SY) <? 0x5f7000) && ((AsanS.s___do_fini SY) mod 2 =? 0)
    && (0x10000 <=? (AsanS.s_asan_module_dtor SY)) && ((AsanS.s_asan_module_dtor SY) <? 0x5f7000)
    && ((AsanS.s_asan_module_dtor SY) mod 2 =? 0) && (0x10000 <=? (AsanS.s___cxa_finalize SY))
    && ((AsanS.s___cxa_finalize SY) <? 0x5f7000) && (0x10000 <=? (AsanS.x_fini_array SY))
    && ((AsanS.s__ZL7preinit SY) =? (AsanS.x_fini_array SY) + 16) && (0x10000 <=? (AsanS.g__ZL7preinit SY))
    && (0x10000 <=? (AsanS.g___cxa_finalize SY)) && (0x10000 <=? (AsanS.s___dso_handle SY))
    && ((AsanS.s__ZL7preinit SY) <=? (AsanS.s____asan_globals_registered SY))
    && ((AsanS.g__ZL7preinit SY) + 16 <=? (AsanS.s____asan_globals_registered SY))
    && ((AsanS.g___cxa_finalize SY) + 16 <=? (AsanS.s____asan_globals_registered SY))
    && ((AsanS.s___dso_handle SY) + 8 <=? (AsanS.s____asan_globals_registered SY))
    && ((AsanS.s____asan_globals_registered SY) <=? (AsanS.s___do_init___initialized SY))
    && ((AsanS.s___do_init___initialized SY) <=? (AsanS.s___do_fini___finalized SY))
    && ((AsanS.s___do_fini___finalized SY) + 1 <=? (AsanS.s_allow_after_dynamic_init SY) + 64)
    && ((AsanS.s_allow_after_dynamic_init SY) + 72 <=? (AsanS.s____environ SY) + 40)
    && ((AsanS.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE SY) + 1 <=? (AsanS.s_exit_exit_lock SY))
    && (0x10000 <=? (AsanS.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE SY))
    && ((AsanS.s_oft_in_callback SY) + 1 <=? (AsanS.s_exit_exit_lock SY))
    && (0x10000 <=? (AsanS.s_oft_in_callback SY)) && ((AsanS.s____environ SY) + 44 <=? (AsanS.s_finished_atexit SY))
    && (24 <=? AATX_N) && ((AsanS.s_finished_atexit SY) + AATX_N <=? (AsanS.s_exit_exit_lock SY))
    && ((AsanS.s_exit_exit_lock SY) mod 4 =? 0) && ((AsanS.s_exit_exit_lock SY) + 4 <=? (AsanS.s___libc SY))
    && ((AsanS.s___libc SY) + 12 <=? 0x5f7000) && (0x5f7000 <=? k1) && (k1 <=? k2) && (k2 <=? k3) && (k3 <=? k4)
    && (k4 <=? k5) && (k5 <=? k6) && (k6 <=? KHIGH) && (d_20 =? (AsanS.g__ZL7preinit SY) + 8)
    && (d_96 =? (AsanS.g___cxa_finalize SY) + 8))%Z = true) :
  forall PRE, aexit_prefix.aexit_prefix_c segs SY k1 k2 k3 k4 k5 k6 PRE.
Proof.
  intros PRE. apply Z.eqb_eq in IMG. unfold aexit_prefix.aexit_prefix_c. intros MDTOR PRE_frame FOE.
  unfold aexit_prefix.module_dtor_stmt in MDTOR. rewrite IMG in MDTOR |- *.
  exact (aexit_top segs (AsanS.s_exit SY) (AsanS.s____environ SY) (AsanS.s_exit_exit_lock SY)
    (AsanS.s___funcs_on_exit SY) (AsanS.s___libc_exit_fini SY) (AsanS.s___stdio_exit SY) (AsanS.s__Exit SY)
    (AsanS.s___libc SY) (AsanS.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE SY) (AsanS.s_finished_atexit SY)
    (AsanS.s_oft_in_callback SY) (AsanS.g__ZL7preinit SY) (AsanS.s__ZL7preinit SY) (AsanS.x_fini_array SY)
    (AsanS.s_asan_module_dtor SY) (AsanS.s___do_fini SY) (AsanS.s___do_fini___finalized SY)
    (AsanS.g___cxa_finalize SY) (AsanS.s___cxa_finalize SY) (AsanS.s___dso_handle SY)
    (AsanS.s____asan_globals_registered SY) (AsanS.s___do_init___initialized SY)
    (AsanS.s_allow_after_dynamic_init SY) k1 k2 k3 k4 k5 k6 d_20 c_72 d_96 d_112 AATX_N atx_addr
    (aexit_prefix.atx_exit segs SY) (aexit_prefix.funcs_on_exitA_post segs SY)
    (aexit_prefix.funcs_on_exit_specA_stmt segs SY) ADDR_eq ATXM eq_refl
    ltac:(unfold aexit_prefix.funcs_on_exit_specA_stmt; rewrite IMG; reflexivity)
    ZC_EX ZC_LEF ZC_R72 ZC_DF ZC_CXA ZORD PRE MDTOR PRE_frame FOE).
Qed.

End AExitClose.

(** * printf_common: the closing theorems of its two contracts (A/Prog/_ZL13printf_commonPvPKcS__c.v) over the record *)
Section PCW.
  Context {rc : runConstT} (segs : list Segment) (SY : AsanS.t) (d_200 d_220 d_652 d_724 d_792 d_812 d_980 d_1044 d_2160
    d_2164 d_2188 : Z).
  Local Open Scope bv_scope.

(** The contracts over the record. *)
Definition pc_datab : bool :=
  (ro_bytes_b segs d_200 (cbytes (C8 (Z_to_bv 64 0xaaaaaaaaaaaaaaaa%Z))) && AsanS.rng d_200 &&
  ro_bytes_b segs d_220 (B_FLAGS ++ [Z_to_bv 8 0]) && AsanS.rng d_220 &&
  ro_bytes_b segs d_652 (B_JZT ++ [Z_to_bv 8 0]) && AsanS.rng d_652 &&
  ro_bytes_b segs d_792 (B_CCSS ++ [Z_to_bv 8 0]) && AsanS.rng d_792 &&
  ro_bytes_b segs d_724 (B_AEFG ++ [Z_to_bv 8 0]) && AsanS.rng d_724 &&
  ro_bytes_b segs d_812 (B_CS ++ [Z_to_bv 8 0]) && AsanS.rng d_812 &&
  ro_bytes_b segs d_980 (B_CSB ++ [Z_to_bv 8 0]) && AsanS.rng d_980 &&
  ro_bytes_b segs d_1044 (B_SS ++ [Z_to_bv 8 0]) && AsanS.rng d_1044)%bool.

(** What each link computes: the two code lists and the read-only data. *)
Definition pc_okb : bool :=
  (code_okb segs (AsanS.s__ZL13printf_commonPvPKcS_ SY) (printf_common_items
    (AsanS.s__ZN11__sanitizer15internal_strlenEPKc SY) ((AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) + 0x10)
    d_200 d_220 (AsanS.s___sanitizer_internal_memset SY) (AsanS.s__ZN11__sanitizer14internal_atollEPKc SY)
    (AsanS.s__ZN11__sanitizer15internal_strchrEPKci SY) d_652 d_724 d_792 d_812 (AsanS.s__ZL21format_get_value_sizecPKcb
    SY) (AsanS.s__ZL13printf_commonPvPKcS_ SY + 0x8b4) d_980 d_1044 (AsanS.s__ZN11__sanitizer16internal_strnlenEPKcm SY)
    (AsanS.s__ZL13printf_commonPvPKcS_ SY + 0xa78) (AsanS.s___asan_region_is_poisoned SY)
    (AsanS.s__ZN6__asan23IsInterceptorSuppressedEPKc SY) (AsanS.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv SY)
    (AsanS.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv SY) (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY)
    (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj SY)
    (AsanS.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE SY)
    (AsanS.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE SY)
    (AsanS.s__ZN6__asan18ReportGenericErrorEmmmmbmjb SY) d_2160 d_2164 (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
    SY) d_2188 (AsanS.s__ZN11__sanitizer6ReportEPKcz SY) (AsanS.s__ZL13printf_commonPvPKcS_ SY + 0x8ec)) &&
   code_okb segs (AsanS.s__ZL13printf_commonPvPKcS_ SY + 0x8ec) (printf_common_tail_items
     (AsanS.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv SY) (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY)
     (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj SY)
     (AsanS.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE SY)
     (AsanS.s__ZL13printf_commonPvPKcS_ SY + 0xa8) (AsanS.s___asan_region_is_poisoned SY)
     (AsanS.s__ZN6__asan23IsInterceptorSuppressedEPKc SY) (AsanS.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv SY)
     (AsanS.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE SY) (AsanS.s__ZL13printf_commonPvPKcS_ SY
     + 0xa90)) &&
   pc_datab)%bool.

Lemma pcw_rng_box : forall x, AsanS.rng x = true -> (0x10000 <= x /\ x + 0x1000 <= 0x5f7000)%Z.
Proof. intros x H. unfold AsanS.rng in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1, H2. split; assumption.
Qed.

  Hypothesis OK : pc_okb = true.
  Hypothesis IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? 0x5e7000)%Z = true.
  Hypothesis NI : forall s1 s2 : Z, (0x5f7000 <= s1)%Z -> no_image segs s1 s2.
  Definition pcw_code := code_okb_sound _ _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ OK)))).
  Definition pcw_code2 := code_okb_sound _ _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ OK)))).
  Definition pcw_data := proj2 (andb_prop _ _ OK).
  Hypothesis C_istrlen : istrlen.istrlen_c segs SY.
  Hypothesis C_istrchr : istrchr.istrchr_c segs SY.
  Hypothesis C_imemset : imemset_specZ.imemset_specZ_c segs SY.
  Hypothesis C_fgvs : fgvs.fgvs_c segs SY.
  Hypothesis C_rip : rip.rip_c segs SY.

  Lemma pcw_zstr : zbundle (pcs_ok segs 0x10000 0x5f7000 d_220 d_652 d_724 d_792 d_812 d_980 d_1044).
  Proof using OK.
    pose proof pcw_data as D. unfold pc_datab in D.
    repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end.
    unfold zbundle, pcs_ok.
    repeat match goal with |- _ /\ _ => first [ apply pcw_rng_box; assumption | split ] end;
      first [ reflexivity | assumption | exact I ].
  Qed.
  Lemma pcw_d200 : ro_bytes_b segs d_200 (cbytes (C8 (Z_to_bv 64 0xaaaaaaaaaaaaaaaa%Z))) = true
    /\ (0x10000 <= d_200 /\ d_200 + 0x1000 <= 0x5f7000)%Z.
  Proof using OK.
    pose proof pcw_data as D. unfold pc_datab in D.
    repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end.
    split; [ assumption | apply pcw_rng_box; assumption ].
  Qed.
  Lemma pcw_zimg : (0 <= 0x10000 /\ 0x10000 + (0x5f7000 - 0x10000) <= 0x7fff8000)%Z.
  Proof using. split; apply Z.leb_le; reflexivity. Qed.
  Lemma pcw_ZB_istrlen : zbundle (pcb_istrlen segs (AsanS.s__ZN11__sanitizer15internal_strlenEPKc SY)).
  Proof using IMG C_istrlen.
    pose proof C_istrlen as C. unfold istrlen.istrlen_c in C. rewrite ?(proj1 (Z.eqb_eq _ _) IMG) in C. exact C.
  Qed.
  Lemma pcw_ZB_istrchr : zbundle (pcb_istrchr segs (AsanS.s__ZN11__sanitizer15internal_strchrEPKci SY)).
  Proof using IMG C_istrchr.
    pose proof C_istrchr as C. unfold istrchr.istrchr_c in C. rewrite ?(proj1 (Z.eqb_eq _ _) IMG) in C. exact C.
  Qed.
  Lemma pcw_ZB_imemset : zbundle (pcb_imemset segs (AsanS.s___sanitizer_internal_memset SY)).
  Proof using IMG C_imemset.
    pose proof C_imemset as C. unfold imemset_specZ.imemset_specZ_c in C. rewrite ?(proj1 (Z.eqb_eq _ _) IMG) in C.
      exact C.
  Qed.
  Lemma pcw_ZB_fgvs : zbundle (pcb_fgvs segs 0x10000 0x5f7000 (AsanS.s__ZL21format_get_value_sizecPKcb SY)).
  Proof using IMG C_fgvs.
    pose proof C_fgvs as C. unfold fgvs.fgvs_c in C. rewrite ?(proj1 (Z.eqb_eq _ _) IMG) in C. exact C.
  Qed.
  Lemma pcw_ZB_rip : zbundle (pcb_rip segs 0x10000 0x5f7000 (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY)
    (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY) (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)
    (AsanS.s___asan_shadow_memory_dynamic_address SY) (AsanS.s__ZN6__asan10kMidMemBegE SY)
    (AsanS.s__ZN6__asan10kMidMemEndE SY) (AsanS.s__ZN6__asan11kHighMemEndE SY) (AsanS.s___asan_region_is_poisoned SY)).
  Proof using IMG C_rip.
    pose proof C_rip as C. unfold rip.rip_c in C. rewrite ?(proj1 (Z.eqb_eq _ _) IMG) in C. exact C.
  Qed.
  (** The walk at the record: the links (ck/C7_9.v, module C8_9 of ck/BothWalks.v) prove their build's lemmas from
      these. *)
  Definition pcw_int1_sy := pcw_printf_common_int1 segs 0x10000 0x5f7000 (AsanS.s__ZL13printf_commonPvPKcS_ SY)
    (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)
    (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY) (AsanS.s___asan_shadow_memory_dynamic_address SY)
    (AsanS.s__ZN6__asan10kMidMemBegE SY) (AsanS.s__ZN6__asan10kMidMemEndE SY) (AsanS.s__ZN6__asan11kHighMemEndE SY)
    (AsanS.s__ZN11__sanitizer15internal_strlenEPKc SY) (AsanS.s___sanitizer_internal_memset SY)
    (AsanS.s__ZN11__sanitizer14internal_atollEPKc SY) (AsanS.s__ZN11__sanitizer15internal_strchrEPKci SY)
    (AsanS.s__ZL21format_get_value_sizecPKcb SY) (AsanS.s__ZN11__sanitizer16internal_strnlenEPKcm SY)
    (AsanS.s___asan_region_is_poisoned SY) (AsanS.s__ZN6__asan23IsInterceptorSuppressedEPKc SY)
    (AsanS.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv SY) (AsanS.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv SY)
    (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj SY)
    (AsanS.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE SY)
    (AsanS.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE SY)
    (AsanS.s__ZN6__asan18ReportGenericErrorEmmmmbmjb SY) (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY)
    (AsanS.s__ZN11__sanitizer6ReportEPKcz SY) d_200 d_220 d_652 d_724 d_792 d_812 d_980 d_1044 d_2160 d_2164 d_2188
    (proj1 pcw_code) (proj2 pcw_code) (proj1 pcw_code2) (proj2 pcw_code2)
    (AsanS.g__ZN11__sanitizer21common_flags_dont_useE_rng SY) (AsanS.s___asan_shadow_memory_dynamic_address_rng SY)
    (proj2 pcw_d200) (proj1 pcw_d200) pcw_zstr pcw_zimg pcw_ZB_istrlen pcw_ZB_istrchr pcw_ZB_imemset pcw_ZB_fgvs.
  Definition pcw_str1_sy := pcw_printf_common_str1 segs 0x10000 0x5f7000 (AsanS.s__ZL13printf_commonPvPKcS_ SY)
    (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)
    (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY) (AsanS.s___asan_shadow_memory_dynamic_address SY)
    (AsanS.s__ZN6__asan10kMidMemBegE SY) (AsanS.s__ZN6__asan10kMidMemEndE SY) (AsanS.s__ZN6__asan11kHighMemEndE SY)
    (AsanS.s__ZN11__sanitizer15internal_strlenEPKc SY) (AsanS.s___sanitizer_internal_memset SY)
    (AsanS.s__ZN11__sanitizer14internal_atollEPKc SY) (AsanS.s__ZN11__sanitizer15internal_strchrEPKci SY)
    (AsanS.s__ZL21format_get_value_sizecPKcb SY) (AsanS.s__ZN11__sanitizer16internal_strnlenEPKcm SY)
    (AsanS.s___asan_region_is_poisoned SY) (AsanS.s__ZN6__asan23IsInterceptorSuppressedEPKc SY)
    (AsanS.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv SY) (AsanS.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv SY)
    (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj SY)
    (AsanS.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE SY)
    (AsanS.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE SY)
    (AsanS.s__ZN6__asan18ReportGenericErrorEmmmmbmjb SY) (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY)
    (AsanS.s__ZN11__sanitizer6ReportEPKcz SY) d_200 d_220 d_652 d_724 d_792 d_812 d_980 d_1044 d_2160 d_2164 d_2188
    (proj1 pcw_code) (proj2 pcw_code) (proj1 pcw_code2) (proj2 pcw_code2) NI
    (AsanS.g__ZN11__sanitizer21common_flags_dont_useE_rng SY) (AsanS.s___asan_shadow_memory_dynamic_address_rng SY)
    (AsanS.s__ZN6__asan11kHighMemEndE_rng SY) (proj2 pcw_d200) (proj1 pcw_d200) pcw_zstr pcw_zimg pcw_ZB_istrlen
    pcw_ZB_istrchr pcw_ZB_imemset pcw_ZB_rip.
  Local Ltac pcw_side MI FB FR :=
    lazymatch goal with
    | |- bytes_at _ _ _ _ =>
        apply ro_bytes_at; [exact MI | lia | cbn [length app map]; lia | apply ro_bytes_b_sound; exact FB]
    | |- Forall _ _ => repeat constructor; apply Z.eqb_neq; reflexivity
    | |- (1 <= _ <= _)%Z => cbn [length map]; split; apply Z.leb_le; reflexivity
    | |- (_ <= _ /\ _ <= _)%Z => cbn [length map]; lia
    | |- _ = _ ++ _ => reflexivity
    | |- bv_unsigned _ = _ => apply Z.eqb_eq; reflexivity
    | |- pcw_intconv _ => first [ left; apply Z.eqb_eq; reflexivity | right; apply Z.eqb_eq; reflexivity ]
    | |- _ <> [] => discriminate
    end.
  Theorem printf_common_d_w
    (FMT : (ro_bytes_b segs (printf_common_d.FMT_D SY) (map (Z_to_bv 8) [37; 100; 10]%Z ++ [Z_to_bv 8 0])
            && AsanS.rng (printf_common_d.FMT_D SY))%bool = true) :
    printf_common_d.printf_common_d_c segs SY.
  Proof using OK IMG C_istrlen C_istrchr C_imemset C_fgvs rc.
    unfold printf_common_d.printf_common_d_c. intros until lo. intros MI ST LO KLO GOT SHB A1 FZ RI RSTK RSHF.
    rewrite (proj1 (Z.eqb_eq _ _) IMG) in RI.
    apply andb_prop in FMT as [FB FR]. apply pcw_rng_box in FR.
    refine (pcw_int1_sy RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
      t6 F fc m lo (printf_common_d.FMT_D SY) (map (Z_to_bv 8) [37; 100; 10]%Z) MI ST LO KLO GOT SHB A1 _ _ _ _ FZ RI
      RSTK RSHF [] (Z_to_bv 8 37) (Z_to_bv 8 100) [Z_to_bv 8 10] _ _ _ _ _ _).
    all: pcw_side MI FB FR.
  Qed.
  Theorem printf_common_toobig_w
    (FMT : (ro_bytes_b segs (printf_common_toobig.FMT_TOOBIG SY) (map (Z_to_bv 8) [99; 108; 105; 58; 32; 105; 110; 112;
      117; 116; 32; 62; 61; 32; 37; 117; 32; 98; 121; 116; 101; 115; 44; 32; 114; 101; 102; 117; 115; 101; 100; 10]%Z ++
      [Z_to_bv 8 0])
            && AsanS.rng (printf_common_toobig.FMT_TOOBIG SY))%bool = true) :
    printf_common_toobig.printf_common_toobig_c segs SY.
  Proof using OK IMG C_istrlen C_istrchr C_imemset C_fgvs rc.
    unfold printf_common_toobig.printf_common_toobig_c. intros until lo. intros MI ST LO KLO GOT SHB A1 FZ RI RSTK RSHF.
    rewrite (proj1 (Z.eqb_eq _ _) IMG) in RI.
    apply andb_prop in FMT as [FB FR]. apply pcw_rng_box in FR.
    refine (pcw_int1_sy RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
      t6 F fc m lo (printf_common_toobig.FMT_TOOBIG SY) (map (Z_to_bv 8) [99; 108; 105; 58; 32; 105; 110; 112; 117; 116;
      32; 62; 61; 32; 37; 117; 32; 98; 121; 116; 101; 115; 44; 32; 114; 101; 102; 117; 115; 101; 100; 10]%Z) MI ST LO
      KLO GOT SHB A1 _ _ _ _ FZ RI RSTK RSHF [Z_to_bv 8 99; Z_to_bv 8 108; Z_to_bv 8 105; Z_to_bv 8 58; Z_to_bv 8 32;
      Z_to_bv 8 105; Z_to_bv 8 110; Z_to_bv 8 112; Z_to_bv 8 117; Z_to_bv 8 116; Z_to_bv 8 32; Z_to_bv 8 62; Z_to_bv 8
      61; Z_to_bv 8 32] (Z_to_bv 8 37) (Z_to_bv 8 117) [Z_to_bv 8 32; Z_to_bv 8 98; Z_to_bv 8 121; Z_to_bv 8 116;
      Z_to_bv 8 101; Z_to_bv 8 115; Z_to_bv 8 44; Z_to_bv 8 32; Z_to_bv 8 114; Z_to_bv 8 101; Z_to_bv 8 102; Z_to_bv 8
      117; Z_to_bv 8 115; Z_to_bv 8 101; Z_to_bv 8 100; Z_to_bv 8 10] _ _ _ _ _ _).
    all: pcw_side MI FB FR.
  Qed.
End PCW.

(** * __towrite: the closing theorem of its contract (A/Prog/__towrite_c.v) over the record *)
(* towrite_w's proof uses PinC.pin_clear, of ZArithSel's Ltac2 module PinC. *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Section W5TW.
Context {rc : runConstT} (segs : list Segment) (SY : AsanS.t).
Hypothesis CODE : code_ok segs (AsanS.s___towrite SY) __towrite_items.

Theorem towrite_w : __towrite_c.towrite.towrite_c segs SY.
Proof using rc segs SY CODE. ltac2:(PinC.pin_clear [@rc; @segs; @SY; @CODE]).
  unfold __towrite_c.towrite.towrite_c. intros until tail. intros FC NOWR B0 BHI BS0 MI RFP.
  exact (towrite_walk segs (AsanS.s___towrite SY) (proj1 CODE) (proj2 CODE) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3
           a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m flags mode (Z_to_bv 64 0xffffffff) 0 0
           (AsanS.s___stdio_close SY) wend wpos wbase writefn (AsanS.s___stdio_seek SY) buf bufsize fd lbf
           [C4 z64; CB 80 tail] FC NOWR B0 BHI BS0 MI RFP).
Qed.
End W5TW.
