(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: walks of the ASan build's Quarantine Put (with its tail and refill paths),
   GetFromAllocator, EnsureFreeArraySpace, Refill, RunFreeHooks, QuarantineChunk and Deallocate (with asan_free) for any
   image and code address: each function stepped by the shared step from code hypotheses, its per-build addresses as
   section variables with range facts, the kit definitions as section variables and the kit facts that the walk uses as
   hypotheses with today's statements, its callees as bundled hypotheses that state their specs; today's proofs of these
   functions' specs moved into the walks (the names ending in _w are today's lemmas and definitions over the walk's
   variables); closing theorems for the 3 Put contracts over the symbol record; the code item lists computed from the
   program image; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its
   Requires); tlia likewise, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v
   (line 11: zify_pre_extra); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AQConst.v
   (lines 31-32, 35-36: qsz_eq0, qsz_pos);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (lines 44-45: ablk_lin);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_afree_tail.v (lines 19-64, 66-67,
   71-95, 113-140, 158-169, 171-177, 200-696: outside_In8, sub_fp_cover8, fp_cheap8, fp_find8c, fp_find8, fp_cover8,
   transport_after_call, band_lin, iclr_of, sclr_int, iclr_int, ablk_int, band_int, ek_pre (as ek_pre_w), dk_pre (as
   dk_pre_w), dk_post (as dk_post_w), put_tail_spec (as put_tail_w); the tactic ub of put_tail_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison.v (lines 20-28, 133-164:
   poison_cells (as poison_cells_w), the statement of poison_shadow_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aenqueue.v (lines 46-161, 176-224: the
   statement of enqueue_new_spec, the statement of enqueue_append_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aenqueueR.v (lines 41-91, 111-221: the
   statement of enqueue_to_refill_spec, the statement of enqueue_from_refill_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_adrain.v (lines 39-113: the statement
   of drain_norecycle_spec); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aput.v
   (lines 33-66: putA_spec (as putA_w));
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_afree_tailR.v (lines 117-222, 224-504:
   put_to_refill_spec (as put_to_refill_w), put_from_refill_spec (as put_from_refill_w));
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_agetfrom.v (lines 69-70, 95-99,
   101-102, 104-111, 113-132, 134-148, 150-155, 162-224, 226-236, 238-320, 325-327, 329-333, 335-377, 379-741:
   with_band, sx32_small, aclass_eta0, fvals_small (as fvals_small_w), u32arr_app (as u32arr_app_w), u32arr_skipn (as
   u32arr_skipn_w), firstn_S_snoc, copy_loop_spec (as copy_loop_w), gftail_post (as gftail_post_w), gf_tail_spec (as
   gf_tail_w), gfa_tree (as gfa_tree_w), the statement of cache_refill_tree_gfa, getfrom_ret (as getfrom_ret_w),
   getfrom_spec (as getfrom_w); the statement of getfrom_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepFrame.v (lines 82-83, 163-175,
   177-189, 258-266, 446-460: the statement of shad_add_shlen, the statement of junk_frame, the statement of fill_frame,
   the statement of azero_frame, the statement of azero_cb, the statement of azero_split);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepKit.v (lines 140-143: the statement
   of junk_of_cells); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aensure.v (lines
   20-37, 40-41, 45-63, 71-79, 81-97, 99-101, 103-122, 127-346: band_keep, Step.slia, with_band, aload, astore, the
   definition of m3_cells, the statement of m3_cells_frame, the statement of m3_cells_frame_rc, ensure_ret (as
   ensure_ret_w), ensure_spec (as ensure_w));
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apopulate.v (lines 137-143, 183-184,
   547-583, 970-1151: the statement of size_of_class_pos, fvals_length, the definition of populate_ret, the statement of
   populate_spec); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARep.v (lines 65-66,
   109: the definition of fill_at, the definition of acache_addr);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_ammap.v (lines 91-191: the statement
   of rmap_spec); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aalloc3.v (lines 25-72:
   the statement of thread_stats_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_arefill.v (lines 69-70, 74, 82-91,
   93-94, 97, 99-114, 116-124, 126-127, 129-133, 135-139, 141-146, 148-152, 155, 158-162, 164-254, 256-262, 267-310,
   312-479, 481-485, 487-492, 494-632, 639-752: with_band, refresh, v_divuw_lit, arec_hdr (as arec_hdr_w), zfact,
   mc_le4, mc_mid, mc_big, mc_31, size_formula2, the definition of ic_W, munch_cons_trans, ic_W_disjoint_below (as
   ic_W_disjoint_below_w), ic_W_disjoint_gen (as ic_W_disjoint_gen_w), ic_W_disjoint_chunks (as ic_W_disjoint_chunks_w),
   icdj, ic_W_outside (as ic_W_outside_w), initcache_loop_spec (as initcache_loop_w), max_cached_range, refill_tail_ret
   (as refill_tail_ret_w), refill_tail_spec (as refill_tail_w), refill_ret (as refill_ret_w), init_cache_cinit,
   init_cache_cls, init_cache_space, refill_tailK (as refill_tailK_w), refill_spec (as refill_w); the tactic acc_hint of
   refill_spec); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_afree_s.v (lines 19-46:
   run_free_hooks_spec (as run_free_hooks_w); the statement of run_free_hooks_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ADepot_iface.v (lines 26-35, 37-55,
   57-63: the definition of depot_put_post, the definition of depot_put_stmt, the definition of depot_frame_stmt);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABytes.v (lines 137-143: the statement
   of rw_cells_C4C4_to_C8); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aunwind.v
   (lines 39-70: the statement of get_current_thread_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aqchunk.v (lines 40-127: qchunk_spec
   (as qchunk_w)); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_adealloc.v (lines
   25-43, 59-131: aload, astore, dealloc_spec (as dealloc_w));
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKitQ.v (lines 43-58, 117-121, 139-141:
   the statement of rw_hdr_to_C4, the statement of rw_C4_to_hdr, the statement of byte0_of_word, the statement of
   byte0_cas), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; and copied from
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/PopPShared.v, sha256
   9c920dfd1b64bf1cfec921f22868f8b8fffbb35dff926c19d06e15a594c7803f (lines 102-106, 166-169, 174-182: the shared step's
   hooks acc_hint, SymLd.ld_rng, StepF.solve_rng, StepF.post_call, StoreFast.transport_chunks_with, zstep,
   StrwF.cur_mem_addr, if_cases, StepF.step, if_lit, amo_stepA, in each section, with zentry first in zstep and
   StepF.step, land_align in zstep, and transport_chunks_with_sym in place of transport_chunks_with_sym2). *)
(* Modified by Theorem Labs, 2026-12: 13 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: in put_tail_w the walk up to the enqueue call is made once for all the cases; in
   put_tail_w and put_from_refill_w the enqueue is passed once for each enqueue case, and the split on the drain case
   comes just after it; the facts of each case are carried over the shared part; before, each case walked the whole
   path; in put_from_refill_w two bounds (RUP and SHL) are proved with only the hypotheses that they need; 2 comments
   are new. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; a qualified name that could also
   mean another module has more of its path in front; comments that gave a merged file's path give its new place; lines
   that got too long are broken; 9 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/P3.v, SHA-256
   aa8b0d1313988f8048eb9605e49a364ffede9b385045c1344ac29e7b14c633b0; items without data of zshared/P3.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P3_general.v,
   SHA-256 2d4e487a9b2ee000feae4c6617a8dd30ae8bae7d5729850099e6ede404cc0d5f; with the module paths of this target. *)
(* 2 modules: definitions, lemmas and tactics that hold no data of the program, from P3 (P3, P3_2). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More
  LiaTuning MachineSteps_MStateAndPropExec StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.

Module P3.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu AsanCtrl ATypes KitCore_general.ABase ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Ltac zify_pre_extra ::= atop_facts.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import Common.PropExec RegsEquivAnd2More.Frame MachineSteps_MStateAndPropExec.MState.
Local Open Scope Z_scope.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac refresh H := let X := fresh in pose proof H as X; clear H; rename X into H.
Lemma v_divuw_lit : forall x y, 0 <= x < 2^31 -> 0 < y < 2^31 -> v_divuw (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x / y).
Proof using . ltac2:(PinC.pin_clear []).
  intros x y Hx Hy. unfold v_divuw. rewrite !unsigned_lit by lia.
  unfold bv_wrap, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296. replace (Z.of_N (32 - 1)) with 31 by reflexivity.
  change (2^31) with 2147483648 in *.
  rewrite (Z.mod_small y) by lia. replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite (Z.mod_small x) by lia. f_equal.
  assert (B : 0 <= x / y <= x) by (Z.div_mod_to_equations; nia).
  Z.div_mod_to_equations. nia.
Qed.
Ltac zfact := first [ split; zfact | vm_compute; first [reflexivity | discriminate | intros ?; discriminate] ].
Lemma mc_le4 : forall i, 1 <= i <= 4 -> max_cached i = 16 /\ 8 <= 1024 / (32 * i).
Proof using . ltac2:(PinC.pin_clear []).
  intros i Hi. assert (E : i = 1 \/ i = 2 \/ i = 3 \/ i = 4) by lia.
  repeat (destruct E as [->|E]; [zfact|]). subst; zfact.
Qed.
Lemma mc_mid : forall i, 5 <= i <= 16 -> max_cached i = 2 * (1024 / (32 * i)) /\ 1 <= 1024 / (32 * i) < 8.
Proof using . ltac2:(PinC.pin_clear []).
  intros i Hi. assert (E : i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16) by lia.
  repeat (destruct E as [->|E]; [zfact|]). subst; zfact.
Qed.
Lemma mc_big : forall i, 17 <= i <= 30 -> max_cached i = 2 /\ 768 <= size_of_class i <= 65536 /\ 1024 / size_of_class i <= 1.
Proof using . ltac2:(PinC.pin_clear []).
  intros i Hi. assert (E : i = 17 \/ i = 18 \/ i = 19 \/ i = 20 \/ i = 21 \/ i = 22 \/ i = 23 \/ i = 24 \/ i = 25 \/ i = 26 \/ i = 27 \/ i = 28 \/ i = 29 \/ i = 30) by lia.
  repeat (destruct E as [->|E]; [zfact|]). subst; zfact.
Qed.
Lemma mc_31 : max_cached 31 = 16. Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.
Lemma size_formula2 : forall i, 17 <= i <= 30 ->
  Z_to_bv 64 (Z.land ((Z.shiftr (bv_signed (Z_to_bv 64 (Z.shiftl i 63))) 63) mod 18446744073709551616)
                     (Z.shiftr ((Z.shiftl 512 ((Z.shiftr (i - 16) 1) mod 64)) mod 18446744073709551616) 1)
              + Z.shiftl 512 ((Z.shiftr (i - 16) 1) mod 64)) = Z_to_bv 64 (size_of_class i).
Proof using . ltac2:(PinC.pin_clear []).
  intros i Hi.
  assert (E : i = 17 \/ i = 18 \/ i = 19 \/ i = 20 \/ i = 21 \/ i = 22 \/ i = 23 \/ i = 24 \/ i = 25 \/ i = 26 \/ i = 27 \/ i = 28 \/ i = 29 \/ i = 30) by lia.
  repeat (destruct E as [->|E]; [apply f_equal; vm_compute; reflexivity|]). subst. apply f_equal. vm_compute. reflexivity.
Qed.
Lemma munch_cons_trans : forall p W m m1 m', munch [p] m m1 -> munch W m1 m' -> munch (p :: W) m m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros [lo hi] W m m1 m' A B. eapply munch_trans; [eapply munch_weaken; [| exact A] | eapply munch_weaken; [| exact B]];
    unfold sub_fp; intros x Hx; cbn [outside] in *; tauto.
Qed.
Lemma max_cached_range : forall c, 1 <= c <= 31 -> 2 <= max_cached c <= 16 /\ max_cached c mod 2 = 0.
Proof using . ltac2:(PinC.pin_clear []).
  intros c Hc. unfold max_cached.
  assert (E : c = 1 \/ c = 2 \/ c = 3 \/ c = 4 \/ c = 5 \/ c = 6 \/ c = 7 \/ c = 8 \/ c = 9 \/ c = 10 \/ c = 11 \/ c = 12 \/ c = 13 \/ c = 14 \/ c = 15 \/ c = 16
              \/ c = 17 \/ c = 18 \/ c = 19 \/ c = 20 \/ c = 21 \/ c = 22 \/ c = 23 \/ c = 24 \/ c = 25 \/ c = 26 \/ c = 27 \/ c = 28 \/ c = 29 \/ c = 30 \/ c = 31) by lia.
  repeat (destruct E as [->|E]; [zfact|]). subst; zfact.
Qed.
Lemma init_cache_cinit : forall st, a_cinit (init_cache st) = true.
Proof using . ltac2:(PinC.pin_clear []). intros st. unfold init_cache. destruct (a_cinit st) eqn:E; [exact E|
  reflexivity]. Qed.
Lemma init_cache_cls : forall st c, get_cls (init_cache st) c = get_cls st c.
Proof using . ltac2:(PinC.pin_clear []). intros st c. unfold init_cache. destruct (a_cinit st); reflexivity. Qed.
Lemma init_cache_space : forall st, a_space_beg (init_cache st) = a_space_beg st.
Proof using . ltac2:(PinC.pin_clear []). intros st. unfold init_cache. destruct (a_cinit st); reflexivity. Qed.
Section CANSEC1.
Variable acache_addr : alayout -> Z -> Z.
Variable ic_W : alayout -> Z -> nat -> list (Z * Z).
Hypothesis acache_addr_eq : forall L c, acache_addr L c = al_t L + 208 + c * 80.
Hypothesis ic_W_nil : forall L i, ic_W L i O = [].
Hypothesis ic_W_cons : forall L i d,
  ic_W L i (Datatypes.S d) = (acache_addr L i + 4, acache_addr L i + 16) :: ic_W L (i + 1) d.
Lemma ic_W_disjoint_gen_w : forall L i d A n, (A + n <= acache_addr L i + 4 \/ al_t L + 2768 <= A) -> i + Z.of_nat d <=
  32 -> 1 <= i ->
  disjoint_from (ic_W L i d) A n.
Proof using acache_addr ic_W acache_addr_eq ic_W_nil ic_W_cons. ltac2:(PinC.pin_clear [@acache_addr; @ic_W;
  @acache_addr_eq; @ic_W_nil; @ic_W_cons]).
  intros L i d. revert i. induction d as [|d IH]; intros i A n H Hd Hi; rewrite ?ic_W_nil, ?ic_W_cons; cbn
    [disjoint_from]; [exact I|].
  split; [rewrite ?acache_addr_eq in *; lia|]. apply IH; rewrite ?acache_addr_eq in *; lia.
Qed.
Lemma ic_W_disjoint_chunks_w : forall L i d c, disjoint_from (ic_W L i d) (acache_addr L c + 16) 64.
Proof using acache_addr ic_W acache_addr_eq ic_W_nil ic_W_cons. ltac2:(PinC.pin_clear [@acache_addr; @ic_W;
  @acache_addr_eq; @ic_W_nil; @ic_W_cons]).
  intros L i d. revert i. induction d as [|d IH]; intros i c; rewrite ?ic_W_nil, ?ic_W_cons; cbn [disjoint_from]; [exact
    I|].
  split; [rewrite ?acache_addr_eq; lia|]. apply IH.
Qed.
Lemma ic_W_outside_w : forall L i d x, (x < acache_addr L i + 4 \/ al_t L + 2768 <= x) -> i + Z.of_nat d <= 32 -> 1 <= i
  -> outside (ic_W L i d) x.
Proof using acache_addr ic_W acache_addr_eq ic_W_nil ic_W_cons. ltac2:(PinC.pin_clear [@acache_addr; @ic_W;
  @acache_addr_eq; @ic_W_nil; @ic_W_cons]).
  intros L i d. revert i. induction d as [|d IH]; intros i x Hx Hd Hi; rewrite ?ic_W_nil, ?ic_W_cons; cbn [outside];
    [exact I|].
  split; [rewrite ?acache_addr_eq in *; lia|]. apply IH; rewrite ?acache_addr_eq in *; lia.
Qed.
End CANSEC1.
End P3.

Module P3_2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Ltac band_keep :=
  ltac2:(Ltac2.Control.enter (fun () =>
    let keep := [@CEIL; @LO; @HC; @MFA; @NF4; @SP1; @SP2; @RU1; @RU2; @LSJ; @CX1; @CX2; @T1; @T2; @SHF1; @SHF2; @SHF3; @Hsp; @H] in
    let ids := Ltac2.List.map_filter (fun h => let (id, body, ty) := h in
                 match body with
                 | Ltac2.Init.Some _ => Ltac2.Init.None
                 | Ltac2.Init.None =>
                     if Ltac2.List.exist (Ltac2.Ident.equal id) keep then Ltac2.Init.None
                     else match Ltac2.Env.get [id] with
                          | Ltac2.Init.Some _ => Ltac2.Init.None
                          | Ltac2.Init.None => if Ltac2.Constr.equal (Ltac2.Constr.type ty) constr:(Prop) then Ltac2.Init.Some id else Ltac2.Init.None
                          end
                 end) (Ltac2.Control.hyps ()) in
    Ltac2.Std.clear ids)).
End P3_2.
