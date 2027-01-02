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
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/P5t.v, SHA-256
   5ee705f9260be4ae51577ac02c5a7fc09f91e15b374bdc4f49da5c4bd229db66; items without data of zshared/P5t.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P5t_general.v,
   SHA-256 9b2cc4ad9cf0d4be8d149718cfd5c1bcd0bb2ed3ec5f0ac52456fc7197e2143d; with the module paths of this target. *)
(* 3 modules: definitions, lemmas and tactics that hold no data of the program, from P5t (P5pc, P5pc_2, P5pc_3). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw Stdio_pureAndMM_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals RegsEquivAnd2More Arr Cells LiaTuning MachineSteps_MStateAndPropExec MemAnd3More
  StoreFast Tac ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More
  AsanStartLoops_generalAnd_ZL21format_get_value_sizecPKcb_c_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require _ZN11__sanitizer15internal_strchrEPKci_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module P5pc.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia
  Stdlib.Bool.Bool LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Stdio_pureAndMM_syscalls.Stdio_pure Cells MachineStepsAndNumberGoals.Step
    STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import ZArithSel.
Lemma rw_cells_join : forall segs m A B cs1 cs2,
  rw_cells segs m A cs1 -> rw_cells segs m B cs2 -> B = (A + Z.of_nat (cells_size cs1))%Z -> rw_cells segs m A (cs1 ++
    cs2).
Proof using . ltac2:(PinC.pin_clear []). intros segs m A B cs1 cs2 H1 H2 ->. apply (proj2 (rw_cells_app segs m A cs1
  cs2)). split; assumption. Qed.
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
End P5pc.

Module P5pc_2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu RegsEquivAnd2More.Image Arr Cells MachineStepsAndNumberGoals.Step
  MemAnd3More.Mem asan_agrees_alloc_forced_only.Lib.StoreFast
  asan_agrees_alloc_forced_only.Lib.Tac StepFAndExecF.StepF STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import P5pc.
Lemma unsigned_lit8 : forall z, (0 <= z < 256)%Z -> bv_unsigned (Z_to_bv 8 z) = z.
Proof using . intros z Hz. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus.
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
Lemma u8arr_of_chunk : forall segs m A cs, rw_cells segs m A cs ->
  exists bs, u8arr segs m A bs /\ length bs = cells_size cs.
Proof using . ltac2:(PinC.pin_clear []).
  intros segs m A cs H. destruct (rw_cells_forget segs m A cs H) as [junk Hj].
  exists junk. split; [eapply u8arr_of_rw_cells; exact Hj|].
  destruct Hj as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [Hl _]. exact Hl.
Qed.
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
Ltac chunk_join H H2 :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs1 => lazymatch type of H2 with rw_cells _ _ ?B ?cs2 =>
    pose proof (rw_cells_join segs m A B cs1 cs2 H H2 ltac:(cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat
      Pos.succ Pos.add Pos.mul]; lia)) as Hj;
    clear H H2; cbn [app] in Hj; rename Hj into H
  end end.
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
Local Open Scope Z_scope.
Section ZPC.
Local Open Scope Z_scope.
Variable segs : list Segment.
Local Open Scope Z_scope.
Variables img_lo img_hi : Z.
Local Open Scope Z_scope.
Variables d_200 d_220 d_652 d_724 d_792 d_812 d_980 d_1044 d_2160 d_2164 d_2188 : Z.
Local Open Scope Z_scope.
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
End ZPC.
Local Open Scope Z_scope.
Ltac mem_after_store_of_P5pc_2 := cbv beta; try rewrite le1_unsigned8; mem_after_store_fast.
Local Open Scope Z_scope.
Ltac zs := zstep; norm_sub.
End P5pc_2.

Module P5pc_3.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu ZifyLit OffsetPairAnd3More.SymZb.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu RegsEquivAnd2More.Image Arr Cells StepFAndExecF.ExecF RegsEquivAnd2More.Frame
    MachineStepsAndNumberGoals.Step
  MachineSteps_MStateAndPropExec.MState asan_agrees_alloc_forced_only.Lib.LiaTuning
  MemAnd3More.Mem asan_agrees_alloc_forced_only.Lib.StoreFast StepFAndExecF.StepF STRW_memsetAndRunDraw.RunDraw
    OffsetPairAnd3More.SymZb
  _ZN11__sanitizer15internal_strchrEPKci_c.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import P5pc_2.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Open Scope Z_scope.
Ltac inv_open H := let j0 := fresh "j0" in destruct H as (FRT & (j0 & FRL) & STM & ST1 & MU1 & WM1 & MI1 & GOT1 &
    SHB1).
Local Open Scope Z_scope.
Ltac br CC := let K := fresh "K" in if_cases K; zify_cond K; try (exfalso; clear -K CC; lia); [clear K].
Local Open Scope Z_scope.
Lemma pcw_istrchr_res_none : forall A str c, istrchr.find_byte c str = None -> istrchr.istrchr_res A str c = 0%Z.
  Proof using . intros A str c H. unfold istrchr.istrchr_res. rewrite H. reflexivity. Qed.
Local Open Scope Z_scope.
Ltac norm_stk H tgt :=
    lazymatch type of H with stk _ _ _ ?hi =>
      replace hi with tgt in H by (cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul];
        lia) end.
Local Open Scope Z_scope.
Section PC.
Local Open Scope Z_scope.
Variable segs : list Segment.
Local Open Scope Z_scope.
Variables img_lo img_hi : Z.
Local Open Scope Z_scope.
Variables d_200 d_220 d_652 d_724 d_792 d_812 d_980 d_1044 d_2160 d_2164 d_2188 : Z.
Local Abbreviation pcs_ok := (P5pc_2.pcs_ok segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044).
Local Open Scope Z_scope.
Hypothesis ZSTR : zbundle pcs_ok.
Local Open Scope Z_scope.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Local Open Scope Z_scope.
Lemma pcw_flags_bytes : forall m, mem_inv segs m -> bytes_at segs m d_220 (B_FLAGS ++ Z_to_bv 8 0 :: []).
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    intros m MI. destruct (proj1 (proj2 ZSTR)) as [R O].
    apply ro_bytes_at; [exact MI| lia| unfold B_FLAGS; cbn [length app]; lia|].
    apply ro_bytes_b_sound; exact O.
  Qed.
Local Open Scope Z_scope.
Lemma pcw_ulit_d_220 : bv_unsigned (Z_to_bv 64 d_220) = d_220.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 (proj1 (proj2 ZSTR))). apply unsigned_lit. lia.
  Qed.
Local Open Scope Z_scope.
Lemma pcw_rg_d_220 : (img_lo <= d_220 /\ d_220 + 0x1000 <= img_hi)%Z.
  Proof using ZSTR. ltac2:(PinC.pin_clear [@ZSTR]). exact (proj1 (proj1 (proj2 ZSTR))). Qed.
Local Open Scope Z_scope.
Lemma pcw_jzt_bytes : forall m, mem_inv segs m -> bytes_at segs m d_652 (B_JZT ++ Z_to_bv 8 0 :: []).
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    intros m MI. destruct (proj1 (proj2 (proj2 ZSTR))) as [R O].
    apply ro_bytes_at; [exact MI| lia| unfold B_JZT; cbn [length app]; lia|].
    apply ro_bytes_b_sound; exact O.
  Qed.
Local Open Scope Z_scope.
Lemma pcw_ulit_d_652 : bv_unsigned (Z_to_bv 64 d_652) = d_652.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 (proj1 (proj2 (proj2 ZSTR)))). apply unsigned_lit. lia.
  Qed.
Local Open Scope Z_scope.
Lemma pcw_rg_d_652 : (img_lo <= d_652 /\ d_652 + 0x1000 <= img_hi)%Z.
  Proof using ZSTR. ltac2:(PinC.pin_clear [@ZSTR]). exact (proj1 (proj1 (proj2 (proj2 ZSTR)))). Qed.
Local Open Scope Z_scope.
Lemma pcw_ccss_bytes : forall m, mem_inv segs m -> bytes_at segs m d_792 (B_CCSS ++ Z_to_bv 8 0 :: []).
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    intros m MI. destruct (proj1 (proj2 (proj2 (proj2 ZSTR)))) as [R O].
    apply ro_bytes_at; [exact MI| lia| unfold B_CCSS; cbn [length app]; lia|].
    apply ro_bytes_b_sound; exact O.
  Qed.
Local Open Scope Z_scope.
Lemma pcw_ulit_d_792 : bv_unsigned (Z_to_bv 64 d_792) = d_792.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 (proj1 (proj2 (proj2 (proj2 ZSTR))))). apply unsigned_lit. lia.
  Qed.
Local Open Scope Z_scope.
Lemma pcw_rg_d_792 : (img_lo <= d_792 /\ d_792 + 0x1000 <= img_hi)%Z.
  Proof using ZSTR. ltac2:(PinC.pin_clear [@ZSTR]). exact (proj1 (proj1 (proj2 (proj2 (proj2 ZSTR))))). Qed.
Local Open Scope Z_scope.
Lemma pcw_aefg_bytes : forall m, mem_inv segs m -> bytes_at segs m d_724 (B_AEFG ++ Z_to_bv 8 0 :: []).
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    intros m MI. destruct (proj1 (proj2 (proj2 (proj2 (proj2 ZSTR))))) as [R O].
    apply ro_bytes_at; [exact MI| lia| unfold B_AEFG; cbn [length app]; lia|].
    apply ro_bytes_b_sound; exact O.
  Qed.
Local Open Scope Z_scope.
Lemma pcw_ulit_d_724 : bv_unsigned (Z_to_bv 64 d_724) = d_724.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 ZSTR)))))). apply unsigned_lit. lia.
  Qed.
Local Open Scope Z_scope.
Lemma pcw_rg_d_724 : (img_lo <= d_724 /\ d_724 + 0x1000 <= img_hi)%Z.
  Proof using ZSTR. ltac2:(PinC.pin_clear [@ZSTR]). exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 ZSTR)))))). Qed.
Local Open Scope Z_scope.
Lemma pcw_cs_bytes : forall m, mem_inv segs m -> bytes_at segs m d_812 (B_CS ++ Z_to_bv 8 0 :: []).
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    intros m MI. destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR)))))) as [R O].
    apply ro_bytes_at; [exact MI| lia| unfold B_CS; cbn [length app]; lia|].
    apply ro_bytes_b_sound; exact O.
  Qed.
Local Open Scope Z_scope.
Lemma pcw_ulit_d_812 : bv_unsigned (Z_to_bv 64 d_812) = d_812.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR))))))). apply unsigned_lit. lia.
  Qed.
Local Open Scope Z_scope.
Lemma pcw_rg_d_812 : (img_lo <= d_812 /\ d_812 + 0x1000 <= img_hi)%Z.
  Proof using ZSTR. ltac2:(PinC.pin_clear [@ZSTR]). exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR))))))).
    Qed.
Local Open Scope Z_scope.
Lemma pcw_csb_bytes : forall m, mem_inv segs m -> bytes_at segs m d_980 (B_CSB ++ Z_to_bv 8 0 :: []).
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    intros m MI. destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR))))))) as [R O].
    apply ro_bytes_at; [exact MI| lia| unfold B_CSB; cbn [length app]; lia|].
    apply ro_bytes_b_sound; exact O.
  Qed.
Local Open Scope Z_scope.
Lemma pcw_ulit_d_980 : bv_unsigned (Z_to_bv 64 d_980) = d_980.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR)))))))). apply unsigned_lit. lia.
  Qed.
Local Open Scope Z_scope.
Lemma pcw_rg_d_980 : (img_lo <= d_980 /\ d_980 + 0x1000 <= img_hi)%Z.
  Proof using ZSTR. ltac2:(PinC.pin_clear [@ZSTR]). exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
    ZSTR)))))))). Qed.
Local Open Scope Z_scope.
Lemma pcw_ss_bytes : forall m, mem_inv segs m -> bytes_at segs m d_1044 (B_SS ++ Z_to_bv 8 0 :: []).
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    intros m MI. destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR)))))))) as [R O].
    apply ro_bytes_at; [exact MI| lia| unfold B_SS; cbn [length app]; lia|].
    apply ro_bytes_b_sound; exact O.
  Qed.
Local Open Scope Z_scope.
Lemma pcw_ulit_d_1044 : bv_unsigned (Z_to_bv 64 d_1044) = d_1044.
  Proof using ZIMG ZSTR. ltac2:(PinC.pin_clear [@ZIMG; @ZSTR]).
    pose proof (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZSTR))))))))). apply unsigned_lit. lia.
  Qed.
Local Open Scope Z_scope.
Lemma pcw_rg_d_1044 : (img_lo <= d_1044 /\ d_1044 + 0x1000 <= img_hi)%Z.
  Proof using ZSTR. ltac2:(PinC.pin_clear [@ZSTR]). exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
    ZSTR))))))))). Qed.
End PC.
Local Open Scope Z_scope.
Ltac str_rgs_with segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR := pose proof (pcw_rg_d_220 segs
  img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR); pose proof (pcw_rg_d_652 segs img_lo img_hi d_220
  d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR); pose proof (pcw_rg_d_792 segs img_lo img_hi d_220 d_652 d_724 d_792 d_812
  d_980 d_1044 ZSTR); pose proof
    (pcw_rg_d_724 segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR); pose proof (pcw_rg_d_812 segs
      img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR); pose proof (pcw_rg_d_980 segs img_lo img_hi d_220
      d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR); pose proof (pcw_rg_d_1044 segs img_lo img_hi d_220 d_652 d_724 d_792
      d_812 d_980 d_1044 ZSTR).
Local Open Scope Z_scope.
Ltac prem_with segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG RNG sp lo RI RSTK dioux_noz :=
    lazymatch goal with
    | |- evtF _ _ _ _ => idtac
    | |- mem_inv _ _ => first [assumption | eassumption | idtac "prem: mem_inv"; fail]
    | |- context [bv_unsigned (Z_to_bv 64 _)] => first [progress rewrite ?(pcw_ulit_d_220 segs img_lo img_hi d_220 d_652
      d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG), ?(pcw_ulit_d_652 segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980
      d_1044 ZSTR ZIMG),
      ?(pcw_ulit_d_792 segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG), ?(pcw_ulit_d_724 segs
        img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG), ?(pcw_ulit_d_812 segs img_lo img_hi d_220
        d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG), ?(pcw_ulit_d_980 segs img_lo img_hi d_220 d_652 d_724 d_792
        d_812 d_980 d_1044 ZSTR ZIMG), ?(pcw_ulit_d_1044 segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044
        ZSTR ZIMG); prem_with segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG RNG sp lo RI RSTK
        dioux_noz | rewrite !unsigned_lit
      by lia; prem_with segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG RNG sp lo RI RSTK
        dioux_noz]
    | |- stk _ _ _ _ => first [assumption | eassumption | idtac "prem: stk"; fail]
    | |-
      AsanStartLoops_generalAnd_ZL21format_get_value_sizecPKcb_c_general._ZL21format_get_value_sizecPKcb_c_general.fgvs.find_byte
      _ _ = _ => first [eassumption | idtac
      "prem: istrchr.find_byte"; fail]
    | |- rw_cells _ _ _ _ => first [eassumption | idtac "prem: rw_cells"; fail]
    | |- u8arr _ _ _ _ => first [eassumption | idtac "prem: u8arr"; fail]
    | |- bytes_at _ _ _ _ => first [eassumption | rewrite ?(pcw_ulit_d_220 segs img_lo img_hi d_220 d_652 d_724 d_792
      d_812 d_980 d_1044 ZSTR ZIMG), ?(pcw_ulit_d_652 segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR
      ZIMG), ?(pcw_ulit_d_792 segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG),
      ?(pcw_ulit_d_724 segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG), ?(pcw_ulit_d_812 segs
        img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG), ?(pcw_ulit_d_980 segs img_lo img_hi d_220
        d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG), ?(pcw_ulit_d_1044 segs img_lo img_hi d_220 d_652 d_724 d_792
        d_812 d_980 d_1044 ZSTR ZIMG); first [apply (pcw_flags_bytes segs img_lo img_hi d_220 d_652 d_724 d_792 d_812
        d_980 d_1044 ZSTR ZIMG) | apply
      (pcw_jzt_bytes segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG) | apply (pcw_ccss_bytes
        segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG) | apply (pcw_aefg_bytes segs img_lo
        img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG) | apply (pcw_cs_bytes segs img_lo img_hi d_220
        d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG) | apply (pcw_csb_bytes segs img_lo img_hi d_220 d_652 d_724
        d_792 d_812 d_980 d_1044 ZSTR ZIMG) | apply
      (pcw_ss_bytes segs img_lo img_hi d_220 d_652 d_724 d_792 d_812 d_980 d_1044 ZSTR ZIMG) | idtac "prem: bytes_at";
        fail]; assumption]
    | |- Forall _ _ => first [exact flags_noz | exact jzt_noz | exact ccss_noz | exact aefg_noz | exact dioux_noz |
      exact cs_noz | exact csb_noz | exact ss_noz | assumption | idtac "prem: Forall"; fail]
    | |- _ = Z_to_bv 64 _ => first [reflexivity | idtac "prem: eq"; fail]
    | |- rng _ _ _ => first [ assumption | eapply rng_sub'; [exact RI | cbn; unfold sf_hide in *; lia] | eapply
      rng_sub'; [exact RI | cbn; unfold sf_hide in *; str_rgs_with segs img_lo img_hi d_220 d_652 d_724 d_792 d_812
        d_980 d_1044 ZSTR; lia] | eapply rng_sub'; [exact RSTK | unfold sf_hide in
      *; lia] | idtac "prem: rng"; fail ]
    | |- ?g => unfold sf_hide in *; first [lia | cbn; discriminate | cbn; lia | idtac "prem: other" g; fail]
    end.
End P5pc_3.
