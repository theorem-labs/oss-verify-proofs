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
   d024baee4b13484e91baefc92e197655dbc9ad42f2a6348338e45ad0164737d6; items without data of
   asan_agrees_alloc_forced_only/AsanW/KitCore.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: repeated tactics left out; items that other files hold now left out; loads and
   names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/KitCore_general.v, SHA-256
   40500f132b9944002d73c12f0a661f5b2bc78406b15c6e732946fa84d6ced0a4; with the module paths of this target. *)
(* 8 modules: definitions, lemmas and tactics that hold no data of the program, from AsanW.KitCore (ABase, ARepFrame,
   AProto, MonadF, AKit, ASecFacts, F_acache3, F_ammap). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ImgTop ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More MachineStepsAndNumberGoals Arr LiaTuning RunConst StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw PropExec.

Module ABase.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool ImgTop
  stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu ATypes RunConst.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Notation amem := (word -> option byte).
Definition AREQMAX : Z := 2^29 - 2^16.
Definition AIMG_HI {ZT : imgTopT} : Z := img_top.
Definition KLS : Z := 0x7fff7000.
Definition sclr (a n : Z) : Prop := a + n <= KLS \/ 0x10007fff8000 <= a.
Definition al_t (L : alayout) : Z := 4096 * al_V L 240%nat.
Definition al_ctx (L : alayout) : Z := 4096 * al_V L 241%nat.
Definition al_space_beg (L : alayout) : Z := 4096 * (al_V L 221%nat - al_V L 222%nat) + 0x10000.
Section ABLK.
Context {ZT : imgTopT}.
Context {rc : runConstT}.
Definition ablk (lo hi : Z) : Prop := (AIMG_HI <= lo /\ hi <= KLS) \/ (0x10007fff8000 <= lo /\ hi <= ATOP).
End ABLK.
End ABase.

Module ARepFrame.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu AsanCtrl
  AsanEmbed ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning asan_agrees_alloc_forced_only.Lib.StoreFast
  STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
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
End ARepFrame.

Module AProto.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
    StepFAndExecF.ExecF.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition fp_bw (R : footprint) : Prop :=
  forall b (j : nat), 0 <= b -> b + Z.of_nat j <= 2^64 ->
    (forall k, (k < j)%nat -> R (b + Z.of_nat k) 1%nat) -> R b j.
Definition MAP_NORESERVE : Z := 16384.
End AProto.

Module MonadF.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
    StepFAndExecF.ExecF.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Section ImplAM.
Context {St : Type}.
Definition postF {A} (RNG : footprint) (Q : A -> St -> machine_state -> Prop) : A * St -> footprint -> machine_state
    -> Prop :=
    fun p RNG' ms' => RNG' = RNG /\ Q (fst p) (snd p) ms'.
End ImplAM.
End MonadF.

Module AKit.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
  MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Arr Common.PropExec ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning asan_agrees_alloc_forced_only.Lib.StoreFast
  MachineStepsAndNumberGoals.ZBridge STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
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
Inductive boxed (P : Prop) : Prop := Box (p : P).
End AKit.

Module ASecFacts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu AsanCtrl ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma rz_log_big : forall n, 64512 < n -> rz_log n = 7.
Proof using . ltac2:(PinC.pin_clear []). intros n N. unfold rz_log. repeat (rewrite (proj2 (Z.leb_gt _ _)) by lia).
  reflexivity. Qed.
End ASecFacts.

Module F_acache3.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition cb_sm (s : Z) : Z :=
  let x1 := Z.lor s (Z.shiftr s 1) in let x2 := Z.lor x1 (Z.shiftr x1 2) in let x3 := Z.lor x2 (Z.shiftr x2 4) in
  let x4 := Z.lor x3 (Z.shiftr x3 8) in let x5 := Z.lor x4 (Z.shiftr x4 16) in let x6 := Z.lor x5 (Z.shiftr x5 32) in
  Z.lxor x6 18446744073709551615.
Local Arguments cb_sm : simpl never.
Definition m64 (x : Z) : Z := Z.land x 18446744073709551615.
Lemma m64_eq : forall x, m64 x = x mod 18446744073709551616.
Proof using . ltac2:(PinC.pin_clear []). intros x. unfold m64. change 18446744073709551615 with (Z.ones 64). rewrite
  Z.land_ones by lia. reflexivity. Qed.
Definition smtbl (l : Z) : Z := 18446744073709551616 - Z.shiftl 1 (l + 1).
End F_acache3.

Module F_ammap.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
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
End F_ammap.
