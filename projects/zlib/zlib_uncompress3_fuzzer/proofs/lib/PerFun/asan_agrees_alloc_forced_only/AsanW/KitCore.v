(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the names that the walks for any image use and that load no image, moved whole,
   with their sections, into one module per source file named after it, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (amem, AREQMAX, AIMG_LO,
   AIMG_HI, KLS, sclr, iclr, ablk, ablk_sub, AINSTANCE, al_t, al_ctx, al_space_beg);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKit.v (sx32_lit, zx32_lit, sx16_lit,
   zx16_lit, zxb_lit, sxb_lit, zx32_small, lits, lstep, if_lit, nth_error_upd_other, nth_error_upd_here, skipn_upd_here,
   skipn_S_nth, callp, Box, boxed, box, unbox, amo_alignedD_intro, amo_alignedW_intro, amo_align, amo_stepA,
   word_range); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKit2.v (with_box,
   unboxed); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKitQ.v (le4_two_bytes);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AProto.v (fp_bw, MAP_NORESERVE, fstepS,
   implS); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARep.v (ARI_STRIDE, aregion,
   afreearr, aregion_info); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARefill_iface.v
   (put_cls_put_cls); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepFrame.v
   (get_cls_put_cls_eq, shlen_div, shad_div, length_removelast);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ASecFacts.v (not_primary_big,
   rz_log_big, sec_facts); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_acache3.v
   (cb_sm, cb_clz, m64, m64_eq, cb_clzF, cb_clzF_eq, smtbl);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ASecSlog.v (slogT, slogT_all, slclzT,
   slclzT_all, log2_slog, slog_range, slog_facts);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_ammap.v (RMAP_STACK, land_align4096,
   land_align2p18); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aensure.v
   (ENSURE_STACK, rup18_facts); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_ammapz.v
   (MMAPZ_STACK); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_syscalls.v (read_ret);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_printf_lib.v (unsigned_lit8,
   bytes_eq_of_unsigned, rw_cells_recell_mid, recell);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/MonadF.v (postF);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/StdioFiles.v (z64, GLOBALS_TOP); and
   copied from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (rng_aimg, which that
   file keeps), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the 2026-12 lines of those files, by file: ABase.v:
   alayout, abkind and ablock moved to lib/A/Prog/ATypes.v; uchain named from its one definition in lib/A/Prog/AGen.v;
   F_acache3.v: classblock_spec proved from the shared walk zshared/Acache4PShared.v; the lemmas no other file uses
   removed; F_syscalls.v: close_spec, open_spec, read_spec, sysret_spec proved from the shared walk
   zshared/SysPShared.v; the lemmas no other file uses removed; the walk's image range given as arguments (SysPShared);
   lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 36 section lemmas. Addresses of this build written
   as names of its symbol module, Symbols.Asan; 3 references to a deleted copy re-pointed (sx16 to v_lh).
   *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   comments that gave a merged file's path give its new place; lines that got too long are broken; 1 comment is
   reworded; 10 comments are removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/KitCore.v, SHA-256
   d024baee4b13484e91baefc92e197655dbc9ad42f2a6348338e45ad0164737d6; the end of the image is a variable or a field, not
   a number; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: with text from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/KitCore_general.v, SHA-256
   36947cb0dc512868b62d3fadd69658cf13d79b3f2fd3bf57a1ce6d09180c7b4b and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AKitAndAProto.v, SHA-256
   e6f9c08fdcd7278fd62bdd43fa1fda3891aa25bd6179ff5130d3e712cc974ed1; loads and names of other files brought up to date.
   *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/KitCore.v, SHA-256
   408479d62c53d56ece7b874eee377147bb1016d26928eae6ae616858a5622d47; with the module paths of this target. *)
(* KitCore.v: the names of the ASan kit that the walks for any image use and that load no image, in modules named after
   the parts of the kit.  A part that needs the image is a file of AsanW/, or a module of a file of AsanW/ or ck/,
   with the same name; it Exports its module here, so its importers see these names too (all but AImg.v, which
   keeps its own rng_aimg: module AImg here is a copy).  A walk loads this file in place of the kit and Imports the
   modules that it uses. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More Cells MachineStepsAndNumberGoals.
Import MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr ITree
  Nodes
  Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl_data.
Import AsanCtrl_data.AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import AsanCtrl
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require ITreeA
  NodesAAndSysStepF.
Import StepFAndExecF.StepF ITreeA NodesAAndSysStepF.NodesA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
Import AFreeModelAnd4More.AModelFacts.
Import AFreeModelAnd4More.APrimFacts.
Import MachineStepsAndNumberGoals.ZBridge.
Import AFreeModelAnd4More.KitCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_1_general KitCore_general.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* From AImg.v (a copy: that file keeps it). *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Module AImg.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation rng_aimg RNG := (rng RNG 0x10000 (img_top - 0x10000)).
End AImg.

(* From ABase.v. *)
Module ABase.
Import AImg.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition AIMG_LO : Z := 0x10000.
Import KitCore_general.ABase.
Definition iclr {ZT : imgTopT} (a n : Z) : Prop := 4096 <= a /\ (a + n <= AIMG_LO \/ AIMG_HI <= a).
Section ABLK. Context {ZT : imgTopT}.
Context {rc : runConstT}.
Local Abbreviation ablk := (KitCore_general.ABase.ablk (ZT:=ZT) (rc:=rc)).
Lemma ablk_sub : forall lo hi lo' hi', ablk lo hi -> lo <= lo' -> hi' <= hi -> ablk lo' hi'.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros lo hi lo' hi' H A B. unfold ablk, AIMG_HI, KLS in *. lia. Qed.
End ABLK.
End ABase.

Module AKitQ.
Import AImg ABase.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
End AKitQ.

(* From MonadFAndAProto.v (module AProto). *)
Module AProto.
Import AImg.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import KitCore_general.AProto.
Section CANSEC1.
Context {rc : runConstT}.
Definition fstepS (n : node) (rsp : resp) (R R' : footprint) : Prop :=
  fstepA n rsp R R' /\
  match n with
  | NMmap addr len prot flags =>
      (Z.land flags MAP_NORESERVE = 0 ->
       prot = PROT_READ + PROT_WRITE ->
       bv_unsigned (eff_ret rsp) mod page_size = 0 ->
       rng R' (shad (bv_unsigned (eff_ret rsp))) (shlen (page_round_up_Z (bv_unsigned (Z_to_bv 64 len)))))
      /\ fp_bw R'
  | NMunmap _ _ => fp_le R R'
  | _ => True
  end.
End CANSEC1.
Notation implS segs RNG t Q ms := (@implF node segs (at_nodeA segs) fstepS _ RNG t Q ms).
End AProto.

(* From AsanRuntimeState.v (module ARep). *)
Module ARep.
Import AImg ABase.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
End ARep.

Module ARefill_iface.
Import AImg ABase AProto ARep.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
End ARefill_iface.

(* From MonadFAndAProto.v (module MonadF). *)
Module MonadF.
Import AImg AProto.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import KitCore_general.MonadF.
Arguments postF {St A} RNG Q _ _ _ /.
End MonadF.

(* From F_stdio_writeAnd3More.v (module StdioFiles). *)
Module StdioFiles.
Import AImg MonadF.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation z64 := (Z_to_bv 64 0) (only parsing).
Section CANSEC1. Context {ZT : imgTopT}.
Context {rc : runConstT}.
Definition GLOBALS_TOP : Z := img_top.
End CANSEC1.
End StdioFiles.

(* From F_stdio_writeAnd3More.v (module F_syscalls). *)
Module F_syscalls.
Import AImg.
Local Open Scope bv_scope.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition read_ret (a : read_ans) : word :=
  match a with RdErr _ => Z_to_bv 64 (-1) | RdData bs => Z_to_bv 64 (Z.of_nat (length bs)) end.
End CANSEC1.
End F_syscalls.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* From AKit.v. *)
Module AKit.
Import AImg ABase.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma zx32_small : forall w : word, bv_unsigned w < 2^32 -> zx32 w = w.
Proof using . ltac2:(PinC.pin_clear []).
  intros w Hw. unfold zx32. pose proof (bv_unsigned_in_range 64 w) as R.
  rewrite Z.mod_small by lia. apply Z_to_bv_bv_unsigned.
Qed.
End CANSEC1.
Import C8_1_general.AKit.
Ltac lstep := step; lits.
Tactic Notation "callp" uconstr(SPEC) :=
  eapply evtF_cut;
  [ eapply SPEC
  | let ms' := fresh "ms'" in let PO := fresh "PO" in
    intros ms' PO; cbv beta in PO;
    repeat (lazymatch type of PO with
            | @ex _ _ => let x := fresh "x" in destruct PO as [x PO]
            end);
    subst ms';
    try (lazymatch goal with
         | |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
             replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ])
         end) ];
  try (lazymatch goal with |- rng _ _ _ => solve_rng end).
Section CANSEC4.
Context {rc : runConstT}.
Lemma amo_alignedD_intro : forall a : Z, 0 <= a < 2^64 -> a mod 8 = 0 -> amo_aligned AD (Z_to_bv 64 a) = true.
Proof using . ltac2:(PinC.pin_clear []). intros a Ha Hm. unfold amo_aligned, amo_bytes. rewrite unsigned_lit by lia.
  rewrite Hm. reflexivity. Qed.
Lemma amo_alignedW_intro : forall a : Z, 0 <= a < 2^64 -> a mod 4 = 0 -> amo_aligned AW (Z_to_bv 64 a) = true.
Proof using . ltac2:(PinC.pin_clear []). intros a Ha Hm. unfold amo_aligned, amo_bytes. rewrite unsigned_lit by lia.
  rewrite Hm. reflexivity. Qed.
End CANSEC4.
Ltac amo_stepA AMO :=
  lazymatch goal with
  | |- evtF ?segs ?RNG ?Q (MS ?R ?F (Z_to_bv 64 ?pc) ?fc ?rv ?m ?ro) =>
    let fw := eval vm_compute in (fetch_word segs (Z_to_bv 64 pc)) in
    lazymatch fw with Some ?w =>
    let d := eval vm_compute in (decode_any w) in
    lazymatch d with Some (?i, ?sz) =>
      eapply (evtF_step_acc segs RNG);
      [ reflexivity
      | rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc rv m ro w i sz) by (vm_compute; reflexivity);
        exec_cbv; simp_is_x0; simp_regs; amo_align AMO; exec_cbv; amo_align AMO; simp_is_x0; simp_regs; vnorm_for i;
        try solve_load; try solve_store; reflexivity
      | solve_accs
      | simp_regs; vnorm_for i; mem_after_store_opt ]
    end end
  end.
End AKit.

Module AKit2.
Import AImg ABase AKit.
End AKit2.

(* From AsanRuntimeState.v (module ARepFrame). *)
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Module ARepFrame.
Import AImg ABase ARep.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
End ARepFrame.

Module ASecFacts.
Import KitCore_general.ABase ABase.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import KitCore_general.ASecFacts.
Section CANSEC1.
Context {rc : runConstT}.
Lemma not_primary_big : forall n, 0 <= n -> is_primary n = false -> 64512 < n.
Proof using . ltac2:(PinC.pin_clear []).
  intros n N P. unfold is_primary, needed0, K_MAX_SIZE in P. apply Z.leb_gt in P.
  rewrite rounded_size_eq, rz_size_eq in P.
  destruct (Z_lt_le_dec 64512 n) as [L|L]; [exact L|]. exfalso.
  assert (R : rz_log n <= 6).
  { unfold rz_log. destruct (n <=? 48); [lia|]. destruct (n <=? 96); [lia|]. destruct (n <=? 448); [lia|]. destruct (n
    <=? 3968); [lia|].
    destruct (n <=? 16128); [lia|]. destruct (n <=? 32256); [lia|]. destruct (Z.leb_spec n 64512); lia. }
  pose proof (rz_log_range n) as RR.
  assert (P2 : 2 ^ rz_log n <= 64) by (change 64 with (2^6); apply Z.pow_le_mono_r; lia).
  Z.div_mod_to_equations. nia.
Qed.
Lemma sec_facts : forall n, 1 <= n <= AREQMAX -> is_primary n = false ->
     64512 < n
  /\ rz_size n = 2048
  /\ rounded_size n = (n + 7) / 8 * 8 /\ n <= rounded_size n <= n + 7 /\ rounded_size n mod 8 = 0
  /\ needed_size n = rounded_size n + 4096
  /\ sec_map_size n = (needed_size n + 4095) / 4096 * 4096 + 4096
  /\ needed_size n + 4096 <= sec_map_size n <= needed_size n + 8191 /\ sec_map_size n mod 4096 = 0
  /\ 73728 <= sec_map_size n <= 536821760.
Proof using . ltac2:(PinC.pin_clear []).
  intros n N P. pose proof (not_primary_big n ltac:(lia) P) as B.
  pose proof (rz_log_big n B) as RL.
  assert (RZ : rz_size n = 2048) by (rewrite rz_size_eq, RL; reflexivity).
  pose proof (rounded_size_eq n) as RS. rewrite Z.max_l in RS by lia.
  assert (NS : needed_size n = rounded_size n + 4096) by (unfold needed_size; rewrite P; unfold needed0; rewrite RZ;
    lia).
  assert (MS : sec_map_size n = (needed_size n + 4095) / 4096 * 4096 + 4096) by (unfold sec_map_size, rup, PG; f_equal;
    f_equal; f_equal; lia).
  unfold AREQMAX in N.
  split; [exact B|]. split; [exact RZ|]. split; [exact RS|].
  split; [rewrite RS; Z.div_mod_to_equations; lia|]. split; [rewrite RS; Z.div_mod_to_equations; lia|].
  split; [exact NS|]. split; [exact MS|].
  rewrite MS, NS, RS. Z.div_mod_to_equations. lia.
Qed.
End CANSEC1.
End ASecFacts.

Module F_acache3.
Import AImg ABase AProto AKit.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import KitCore_general.F_acache3.
Arguments cb_sm : simpl never.
Section CANSEC2.
Context {rc : runConstT}.
Definition cb_clz (y : Z) : Z :=
  let a := (y - Z.land (Z.shiftr y 1) 6148914691236517205) mod 18446744073709551616 in
  let b := Z.land a 3689348814741910323 + Z.land (Z.shiftr a 2) 3689348814741910323 in
  Z.shiftr ((Z.land ((b + Z.shiftr (b mod 18446744073709551616) 4) mod 18446744073709551616) 1085102592571150095
             * 72340172838076673) mod 18446744073709551616) 56.
End CANSEC2.
Arguments cb_clz : simpl never.
Section CANSEC4.
Context {rc : runConstT}.
Definition cb_clzF (y : Z) : Z :=
  let a := m64 (y - Z.land (Z.shiftr y 1) 6148914691236517205) in
  let b := Z.land a 3689348814741910323 + Z.land (Z.shiftr a 2) 3689348814741910323 in
  Z.shiftr (m64 (Z.land (m64 (b + Z.shiftr (m64 b) 4)) 1085102592571150095 * 72340172838076673)) 56.
Lemma cb_clzF_eq : forall y, cb_clzF y = cb_clz y.
Proof using . ltac2:(PinC.pin_clear []). intros y. unfold cb_clzF, cb_clz. cbv zeta. rewrite !m64_eq. reflexivity. Qed.
End CANSEC4.
End F_acache3.

Module ASecSlog.
Import ABase ASecFacts KitCore_general.F_acache3 F_acache3.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition slogT (j : Z) : bool := Z.eqb (cb_sm (4096 * j)) (smtbl (Z.log2 (4096 * j))).
Lemma slogT_all : forallb_range slogT 18 (Z.to_nat (131060 - 18 + 1)) = true.
Proof using . ltac2:(PinC.pin_clear []). vm_cast_no_check (eq_refl true). Qed.
Definition slclzT (l : Z) : bool :=
  let y := smtbl l in let k := cb_clzF y in ((34 <=? k) && (k <=? 47) && (0 <=? y) && (y <? 18446744073709551616))%bool.
Lemma slclzT_all : forallb_range slclzT 16 (Z.to_nat (28 - 16 + 1)) = true.
Proof using . ltac2:(PinC.pin_clear []). vm_cast_no_check (eq_refl true). Qed.
Lemma log2_slog : forall z, 18 <= z <= 131060 -> 16 <= Z.log2 (4096 * z) <= 28.
Proof using . ltac2:(PinC.pin_clear []).
  intros z R. split.
  - change 16 with (Z.log2 73728). apply Z.log2_le_mono. lia.
  - change 28 with (Z.log2 536821760). apply Z.log2_le_mono. lia.
Qed.
Local Opaque cb_sm cb_clz cb_clzF.
Lemma slog_range : forall z, 18 <= z <= 131060 ->
  0 <= cb_sm (4096 * z) < 2^64 /\ 34 <= cb_clz (cb_sm (4096 * z)) <= 47.
Proof using . ltac2:(PinC.pin_clear []).
  intros z R.
  pose proof (forallb_range_spec slogT _ 18 slogT_all z ltac:(lia)) as H1. unfold slogT in H1. apply Z.eqb_eq in H1.
  pose proof (log2_slog z R) as L.
  pose proof (forallb_range_spec slclzT _ 16 slclzT_all (Z.log2 (4096 * z)) ltac:(lia)) as H2. unfold slclzT in H2. cbv
    zeta in H2.
  rewrite !Bool.andb_true_iff in H2. destruct H2 as [[[A B] C] D].
  apply Z.leb_le in A. apply Z.leb_le in B. apply Z.leb_le in C. apply Z.ltb_lt in D.
  rewrite cb_clzF_eq in A, B. rewrite H1. change (2 ^ 64) with 18446744073709551616. repeat split; assumption.
Qed.
Local Transparent cb_sm cb_clz cb_clzF.
Lemma slog_facts : forall ms, 73728 <= ms <= 536821760 -> ms mod 4096 = 0 ->
  0 <= cb_sm ms < 2^64 /\ 34 <= cb_clz (cb_sm ms) <= 47.
Proof using . ltac2:(PinC.pin_clear []).
  intros ms R M.
  assert (E : ms = 4096 * (ms / 4096)) by (Z.div_mod_to_equations; lia). rewrite E.
  apply slog_range. Z.div_mod_to_equations; lia.
Qed.
End CANSEC1.
End ASecSlog.

Module F_ammap.
Import AImg ABase AProto AKit AKit2.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation RMAP_STACK := 400 (only parsing).
Section CANSEC2.
Context {rc : runConstT}.
Lemma land_align2p18 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709289472 = x - x mod 262144.
Proof using . ltac2:(PinC.pin_clear []).
  intros x Hx.
  replace 18446744073709289472 with (Z.ldiff (Z.ones 64) (Z.ones 18)) by reflexivity.
  replace (x - x mod 262144) with (Z.shiftl (Z.shiftr x 18) 18).
  2:{ rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2^18) with 262144. Z.div_mod_to_equations. lia. }
  rewrite <- Z.ldiff_ones_r by lia.
  apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, !Z.ldiff_spec, !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec i 64) as [L|L]; cbn.
  - reflexivity.
  - destruct (Z.eq_dec x 0) as [->|NZ]. { rewrite Z.bits_0. reflexivity. }
    rewrite (Z.bits_above_log2 x i); [reflexivity| lia |].
    apply Z.lt_le_trans with 64; [|lia]. apply Z.log2_lt_pow2; lia.
Qed.
End CANSEC2.
End F_ammap.

Module F_aensure.
Import AImg ABase AProto ARep AKit AKit2 ARepFrame F_ammap.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation ENSURE_STACK := 448 (only parsing).
Section CANSEC2.
Context {rc : runConstT}.
Lemma rup18_facts : forall x, 0 <= x -> x <= rup x 262144 <= x + 262143 /\ rup x 262144 mod 262144 = 0 /\ (x mod 262144
  = 0 -> rup x 262144 = x).
Proof using . ltac2:(PinC.pin_clear []). intros x Hx. unfold rup. Z.div_mod_to_equations. lia. Qed.
End CANSEC2.
End F_aensure.

Module F_ammapz.
Import AImg ABase AProto AKit AKit2 F_ammap.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation MMAPZ_STACK := 320 (only parsing).
End F_ammapz.

Module I_printf_lib.
Import AImg.
Local Open Scope bv_scope.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
End I_printf_lib.
