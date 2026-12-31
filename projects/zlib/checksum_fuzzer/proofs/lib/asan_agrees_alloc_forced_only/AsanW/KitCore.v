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
(* KitCore.v: the names of the ASan kit that the walks for any image use and that load no image, in modules named after
   the parts of the kit.  A part that needs the image is a file of AsanW/, or a module of a file of AsanW/ or ck/,
   with the same name; it Exports its module here, so its importers see these names too (all but AImg.v, which
   keeps its own rng_aimg: module AImg here is a copy).  A walk loads this file in place of the kit and Imports the
   modules that it uses. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Cells MachineStepsAndNumberGoals.
Import MachineSteps_MStateAndPropExec.MState Mem Cells MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import ATypes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF ITreeA NodesA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AModelFacts.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import APrimFacts.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import KitCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* From AImg.v (a copy: that file keeps it). *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Module AImg.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation rng_aimg RNG := (rng RNG 0x10000 0x5e7000).
End AImg.

(* From ABase.v. *)
Module ABase.
Import AImg.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation amem := (word -> option byte).
Definition AREQMAX : Z := 2^29 - 2^16.
Definition AIMG_LO : Z := 0x10000.
Definition AIMG_HI : Z := 0x5f7000.
Definition KLS : Z := 0x7fff7000.
Definition sclr (a n : Z) : Prop := a + n <= KLS \/ 0x10007fff8000 <= a.
Definition iclr (a n : Z) : Prop := 4096 <= a /\ (a + n <= AIMG_LO \/ AIMG_HI <= a).
Section ABLK.
Context {rc : runConstT}.
Definition ablk (lo hi : Z) : Prop := (AIMG_HI <= lo /\ hi <= KLS) \/ (0x10007fff8000 <= lo /\ hi <= ATOP).
Lemma ablk_sub : forall lo hi lo' hi', ablk lo hi -> lo <= lo' -> hi' <= hi -> ablk lo' hi'.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros lo hi lo' hi' H A B. unfold ablk, AIMG_HI, KLS in *. lia. Qed.
End ABLK.
Definition AINSTANCE : Z := Symbols.Asan.s__ZN6__asanL8instanceE.
Definition al_t (L : alayout) : Z := 4096 * al_V L 240%nat.
Definition al_ctx (L : alayout) : Z := 4096 * al_V L 241%nat.
Definition al_space_beg (L : alayout) : Z := 4096 * (al_V L 221%nat - al_V L 222%nat) + 0x10000.
End ABase.

Module AKitQ.
Import AImg ABase.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma le4_two_bytes : forall b0 b1 : Z, 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  le4 (Z_to_bv 64 (b0 + 256 * b1)) = [Z_to_bv 8 b0; Z_to_bv 8 b1; Z_to_bv 8 0; Z_to_bv 8 0].
Proof using . ltac2:(PinC.pin_clear []).
  intros b0 b1 H0 H1. unfold le4. rewrite unsigned_lit by lia. cbn [Z_to_le_bytes].
  rewrite !Z.shiftr_shiftr by lia. change (8+8) with 16. change (16+8) with 24. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^8) with 256. change (2^16) with 65536. change (2^24) with 16777216.
  f_equal; [apply Z_to_bv8_mod; change (2^8) with 256; Z.div_mod_to_equations; nia|].
  f_equal; [apply Z_to_bv8_mod; change (2^8) with 256; Z.div_mod_to_equations; nia|].
  f_equal; [apply Z_to_bv8_mod; change (2^8) with 256; Z.div_mod_to_equations; nia|].
  f_equal. apply Z_to_bv8_mod; change (2^8) with 256; Z.div_mod_to_equations; nia.
Qed.
End CANSEC1.
End AKitQ.

(* From AProto.v. *)
Module AProto.
Import AImg.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition fp_bw (R : footprint) : Prop :=
  forall b (j : nat), 0 <= b -> b + Z.of_nat j <= 2^64 ->
    (forall k, (k < j)%nat -> R (b + Z.of_nat k) 1%nat) -> R b j.
Definition MAP_NORESERVE : Z := 16384.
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
Section CANSEC1.
Context {rc : runConstT}.
Definition ARI_STRIDE : Z := 128.
Definition aregion (L : alayout) (c : Z) : Z := al_space_beg L + c * K_REGION.
Definition afreearr (L : alayout) (c : Z) : Z := aregion L c + K_FREEARR_OFF.
Definition aregion_info (L : alayout) (c : Z) : Z := al_space_beg L + K_SPACE_SIZE + c * ARI_STRIDE.
End CANSEC1.
End ARep.

Module ARefill_iface.
Import AImg ABase AProto ARep.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma put_cls_put_cls : forall c r1 r2 st, put_cls c r2 (put_cls c r1 st) = put_cls c r2 st.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold put_cls, set_cls. cbn. f_equal. apply insert_insert_eq. Qed.
End CANSEC1.
End ARefill_iface.

(* From MonadF.v. *)
Module MonadF.
Import AImg AProto.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Section ImplAM.
Context {St : Type}.
  Definition postF {A} (RNG : footprint) (Q : A -> St -> machine_state -> Prop) : A * St -> footprint -> machine_state
    -> Prop :=
    fun p RNG' ms' => RNG' = RNG /\ Q (fst p) (snd p) ms'.
End ImplAM.
End CANSEC1.
Arguments postF {St A} RNG Q _ _ _ /.
End MonadF.

(* From StdioFiles.v. *)
Module StdioFiles.
Import AImg MonadF.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation z64 := (Z_to_bv 64 0) (only parsing).
Section CANSEC1.
Context {rc : runConstT}.
Definition GLOBALS_TOP : Z := 0x5f7000.
End CANSEC1.
End StdioFiles.

(* From F_syscalls.v. *)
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
Lemma sx32_lit : forall e, -2^31 <= e < 2^31 -> sx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof using . ltac2:(PinC.pin_clear []).
  intros e He. unfold sx32. apply Z_to_bv_eqm. rewrite unsigned_lit_wrap. unfold bv_swrap, bv_wrap, bv_half_modulus,
    bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (2^64) with 18446744073709551616.
  replace (Z.of_N (32 - 1)) with 31 by reflexivity. change (2^31) with 2147483648 in *.
  Z.div_mod_to_equations. nia.
Qed.
Lemma zx32_lit : forall e, 0 <= e < 2^32 -> zx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof using . ltac2:(PinC.pin_clear []). intros e He. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by
  lia. reflexivity. Qed.
Lemma sx16_lit : forall e, -2^15 <= e < 2^15 -> v_lh (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof using . ltac2:(PinC.pin_clear []).
  intros e He. unfold v_lh. apply Z_to_bv_eqm. rewrite unsigned_lit_wrap. unfold bv_swrap, bv_wrap, bv_half_modulus,
    bv_modulus.
  change (2 ^ Z.of_N 16) with 65536. change (2^64) with 18446744073709551616.
  replace (Z.of_N (16 - 1)) with 15 by reflexivity. change (2^15) with 32768 in *.
  Z.div_mod_to_equations. nia.
Qed.
Lemma zx16_lit : forall e, 0 <= e < 2^16 -> zx16 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof using . ltac2:(PinC.pin_clear []). intros e He. unfold zx16. rewrite unsigned_lit by lia. rewrite Z.mod_small by
  lia. reflexivity. Qed.
Lemma zxb_lit : forall e, 0 <= e < 2^8 -> zxb (Z_to_bv 8 e) = Z_to_bv 64 e.
Proof using . ltac2:(PinC.pin_clear []).
  intros e He. unfold zxb. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|].
  change (bv_modulus 8) with 256. change (2^8) with 256 in He. clear -He. lia.
Qed.
Lemma sxb_lit : forall e, 0 <= e < 2^7 -> sxb (Z_to_bv 8 e) = Z_to_bv 64 e.
Proof using . ltac2:(PinC.pin_clear []).
  intros e He. unfold sxb. rewrite Z_to_bv_signed, bv_swrap_small; [reflexivity|].
  change (bv_half_modulus 8) with 128. change (2^7) with 128 in He. clear -He. lia.
Qed.
Lemma zx32_small : forall w : word, bv_unsigned w < 2^32 -> zx32 w = w.
Proof using . ltac2:(PinC.pin_clear []).
  intros w Hw. unfold zx32. pose proof (bv_unsigned_in_range 64 w) as R.
  rewrite Z.mod_small by lia. apply Z_to_bv_bv_unsigned.
Qed.
End CANSEC1.
Ltac lits :=
  repeat match goal with
  | |- context [sx32 (Z_to_bv 64 ?e)] => rewrite (sx32_lit e) by lia
  | |- context [zx32 (Z_to_bv 64 ?e)] => rewrite (zx32_lit e) by lia
  | |- context [v_lh (Z_to_bv 64 ?e)] => rewrite (sx16_lit e) by lia
  | |- context [zx16 (Z_to_bv 64 ?e)] => rewrite (zx16_lit e) by lia
  | |- context [zxb (Z_to_bv 8 ?e)] => rewrite (zxb_lit e) by lia
  | |- context [sxb (Z_to_bv 8 ?e)] => rewrite (sxb_lit e) by lia
  end.
Ltac lstep := step; lits.
Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in
      replace c with v by (vm_compute; reflexivity); cbv iota
  end.
Section CANSEC2.
Context {rc : runConstT}.
Lemma nth_error_upd_other : forall {X} (l : list X) k i x, i <> k -> nth_error (upd l k x) i = nth_error l i.
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|y l IH]; intros [|k] [|i] x Hne; cbn; try reflexivity; try congruence.
  apply IH. congruence.
Qed.
Lemma nth_error_upd_here : forall {X} (l : list X) k x, (k < length l)%nat -> nth_error (upd l k x) k = Some x.
Proof using . ltac2:(PinC.pin_clear []). induction l as [|y l IH]; intros [|k] x Hk; cbn in *; try lia; auto. apply IH.
  lia. Qed.
Lemma skipn_upd_here : forall {X} (l : list X) k x, (k < length l)%nat -> skipn k (upd l k x) = x :: skipn (S k) l.
Proof using . ltac2:(PinC.pin_clear []). induction l as [|y l IH]; intros [|k] x Hk; cbn in *; try lia; auto. apply IH.
  lia. Qed.
Lemma skipn_S_nth : forall {X} (l : list X) k x, nth_error l k = Some x -> skipn k l = x :: skipn (S k) l.
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|y l IH]; intros [|k] x H; cbn in *; try discriminate.
  - injection H as ->. reflexivity.
  - apply IH. exact H.
Qed.
End CANSEC2.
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
Section CANSEC3.
Context {rc : runConstT}.
Inductive boxed (P : Prop) : Prop := Box (p : P).
End CANSEC3.
Ltac box H := apply Box in H.
Ltac unbox H := destruct H as [H].
Section CANSEC4.
Context {rc : runConstT}.
Lemma amo_alignedD_intro : forall a : Z, 0 <= a < 2^64 -> a mod 8 = 0 -> amo_aligned AD (Z_to_bv 64 a) = true.
Proof using . ltac2:(PinC.pin_clear []). intros a Ha Hm. unfold amo_aligned, amo_bytes. rewrite unsigned_lit by lia.
  rewrite Hm. reflexivity. Qed.
Lemma amo_alignedW_intro : forall a : Z, 0 <= a < 2^64 -> a mod 4 = 0 -> amo_aligned AW (Z_to_bv 64 a) = true.
Proof using . ltac2:(PinC.pin_clear []). intros a Ha Hm. unfold amo_aligned, amo_bytes. rewrite unsigned_lit by lia.
  rewrite Hm. reflexivity. Qed.
End CANSEC4.
Ltac amo_align AMO :=
  try (rewrite AMO; cbv beta iota delta [negb]);
  try (rewrite Z.eqb_refl; cbv iota).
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
Ltac word_range w H := pose proof (bv_unsigned_in_range 64 w) as H; unfold bv_modulus in H; cbn in H.
End AKit.

Module AKit2.
Import AImg ABase AKit.
Ltac with_box D tac := let D' := fresh "DX" in pose proof D as D'; unbox D'; tac.
Ltac unboxed D := let D' := fresh "DX" in pose proof D as D'; unbox D'; exact D'.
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
Section CANSEC1.
Context {rc : runConstT}.
Lemma get_cls_put_cls_eq : forall c r st, get_cls (put_cls c r st) c = r.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold get_cls, put_cls, set_cls. cbn. rewrite lookup_insert_eq.
  reflexivity. Qed.
Lemma shlen_div : forall d, shlen d = d / 8.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold shlen. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Lemma shad_div : forall a, shad a = a / 8 + ASHOFF.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold shad. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  lia. Qed.
Lemma length_removelast : forall {A} (l : list A), l <> [] -> length (removelast l) = (length l - 1)%nat.
Proof using . ltac2:(PinC.pin_clear []).
  intros A l NE. induction l as [|a l IH]; [congruence|]. destruct l as [|b l'].
  - reflexivity.
  - cbn [removelast length]. cbn [removelast length] in IH. rewrite IH by discriminate. cbn. lia.
Qed.
End CANSEC1.
End ARepFrame.

Module ASecFacts.
Import ABase.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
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
Lemma rz_log_big : forall n, 64512 < n -> rz_log n = 7.
Proof using . ltac2:(PinC.pin_clear []). intros n N. unfold rz_log. repeat (rewrite (proj2 (Z.leb_gt _ _)) by lia).
  reflexivity. Qed.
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
Section CANSEC1.
Context {rc : runConstT}.
Definition cb_sm (s : Z) : Z :=
  let x1 := Z.lor s (Z.shiftr s 1) in let x2 := Z.lor x1 (Z.shiftr x1 2) in let x3 := Z.lor x2 (Z.shiftr x2 4) in
  let x4 := Z.lor x3 (Z.shiftr x3 8) in let x5 := Z.lor x4 (Z.shiftr x4 16) in let x6 := Z.lor x5 (Z.shiftr x5 32) in
  Z.lxor x6 18446744073709551615.
End CANSEC1.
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
Definition m64 (x : Z) : Z := Z.land x 18446744073709551615.
Lemma m64_eq : forall x, m64 x = x mod 18446744073709551616.
Proof using . ltac2:(PinC.pin_clear []). intros x. unfold m64. change 18446744073709551615 with (Z.ones 64). rewrite
  Z.land_ones by lia. reflexivity. Qed.
Definition cb_clzF (y : Z) : Z :=
  let a := m64 (y - Z.land (Z.shiftr y 1) 6148914691236517205) in
  let b := Z.land a 3689348814741910323 + Z.land (Z.shiftr a 2) 3689348814741910323 in
  Z.shiftr (m64 (Z.land (m64 (b + Z.shiftr (m64 b) 4)) 1085102592571150095 * 72340172838076673)) 56.
Lemma cb_clzF_eq : forall y, cb_clzF y = cb_clz y.
Proof using . ltac2:(PinC.pin_clear []). intros y. unfold cb_clzF, cb_clz. cbv zeta. rewrite !m64_eq. reflexivity. Qed.
Definition smtbl (l : Z) : Z := 18446744073709551616 - Z.shiftl 1 (l + 1).
End CANSEC4.
End F_acache3.

Module ASecSlog.
Import ABase ASecFacts F_acache3.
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
Lemma land_align4096 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709547520 = x - x mod 4096.
Proof using . ltac2:(PinC.pin_clear []).
  intros x Hx.
  replace 18446744073709547520 with (Z.ldiff (Z.ones 64) (Z.ones 12)) by reflexivity.
  replace (x - x mod 4096) with (Z.shiftl (Z.shiftr x 12) 12).
  2:{ rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2^12) with 4096. Z.div_mod_to_equations. lia. }
  rewrite <- Z.ldiff_ones_r by lia.
  apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, !Z.ldiff_spec, !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec i 64) as [L|L]; cbn.
  - reflexivity.
  - destruct (Z.eq_dec x 0) as [->|NZ]. { rewrite Z.bits_0. reflexivity. }
    rewrite (Z.bits_above_log2 x i); [reflexivity| lia |].
    apply Z.lt_le_trans with 64; [|lia]. apply Z.log2_lt_pow2; lia.
Qed.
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
Section CANSEC2.
Context {rc : runConstT}.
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
End CANSEC2.
Ltac recell H k len mid' :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs =>
    let pre := eval cbn [firstn] in (firstn k cs) in
    let mid := eval cbn [firstn skipn] in (firstn len (skipn k cs)) in
    let post := eval cbn [skipn Nat.add] in (skipn (k + len) cs) in
    change (rw_cells segs m A cs) with (rw_cells segs m A (pre ++ mid ++ post)) in H;
    apply (rw_cells_recell_mid segs m A pre mid post mid') in H;
    [ cbn [app] in H | cbv; repeat split; reflexivity | vm_compute; reflexivity ]
  end.
End I_printf_lib.
