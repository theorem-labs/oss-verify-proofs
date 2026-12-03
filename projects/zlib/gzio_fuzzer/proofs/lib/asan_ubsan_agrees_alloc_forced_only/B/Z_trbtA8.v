(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_bt6.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 66 of its 86 lines of code are new or changed and 283 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trbtA8.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 RefBuildTree3 RefBuildTree4 GenBitlenModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit ZA_trrod ZA_tremit Z_bkit Z_bkit2 Z_trcbA1 Z_trcbA4 Z_trbtA_iface Z_trbtA1 Z_trbtA3 Z_trbtA5 Z_trbtA2 Z_trbtA4 Z_trbtA7.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.

Definition l4A_down_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HL HM node lo : Z) (FC DL HP DP BC : arr) (OL SL MC : Z)
    (x8 x9 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x12 x13 x16 x17 x23 x28 x29 x30 x31 HPf pcx m',
    ms' = MS (al4R L T HL (node + 1) x5 x6 x7 x8 x9 (wz (dl_As L + 5304)) (wz 1) x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp) F (wz pcx) fc None m' (seg_rom bsegs)
    /\ munch (W4h lo x9 L) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned x9)
    /\ u32arr bsegs m' (dl_As L + 3008) (av32 HPf 573) /\ u8arr bsegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells bsegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)]
    /\ pqdownheap (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t 1 = bt_upd s t FC DL HPf HL HM DP BC OL SL MC
    /\ arr_len HPf = 573 /\ (forall i, 1 <= i <= HL -> 0 <= arr_get HPf i < N)
    /\ ((pcx = BT_L4 /\ 2 <= HL) \/ (pcx = ZA_BT_PARTB /\ HL < 2)).

Section L4D.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma l4A_down : forall (s : deflate_state) (t : tree_id) (T N HL HM node n lo E : Z) (FC DL HP DP BC : arr) (OL SL MC : Z)
    (x1 x6 x7 x8 x9 x13 x14 x15 x16 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr bsegs m T (u16s (avct FC DL N)) -> u32arr bsegs m (dl_As L + 3008) (av32 HP 573) -> u8arr bsegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells bsegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  rw_cells bsegs m (bv_unsigned x9 + 256) (bt4_slots L T E) ->
  mem_inv bsegs m -> (forall m', munch (W4h lo x9 L) m m' -> wmono bsegs m m' -> ART RT Σ m') ->
  stk bsegs m lo (bv_unsigned x9) -> lo + Z_PQ_STACK <= bv_unsigned x9 -> dl_As L + 5968 <= lo -> SEGTOP_A <= lo -> bv_unsigned x9 + 480 <= 2^47 ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len HP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  1 <= HL < 573 -> 0 <= node ->
  evt bsegs (l4A_down_post L s t T N HL HM node lo FC DL HP DP BC OL SL MC x8 x9 gp tp F fc m)
      (MS (mkR x1 x9 gp tp (wz 572) x6 x7 x8 x9 (wz (dl_As L)) (wz T) (wz 1) x13 x14 x15 x16 (wz T) (wz (dl_As L + 3012)) (wz (T + node * 4)) (wz (dl_As L + 3008)) (wz (dl_As L + 5308))
               (wz node) (wz n) (wz (Z.shiftr (dl_As L + 3012) 3 + SHB)) (wz (T + node * 4)) (wz node) (wz SHB) x28 x29 x30 x31) F (wz L4_DOWN) fc None m (seg_rom bsegs)).
Proof using AF INs LAY.
  intros until m. intros ARR HPA DPA GC FR MI AM STK LO LOs LOt SPH AL4 RT1 RT2 RN LFC LHP PQ RFC RDP RHL Rnode.
  pose proof (munch_refl (W4h lo x9 L) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold Z_PQ_STACK in LO. unfold SEGTOP_A in LOt.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (PQ 1 ltac:(lia)) as R1.
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (av32_zlength HP 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  assert (SUB : sub_fp (WpqS lo x9 L) (W4h lo x9 L)) by (intros xx Hxx; cbn [outside] in *; intuition lia).
  unfold bt4_slots in FR. unfold L4_DOWN.
  zstep.
  assert (RDT : ct_readable (WpqS lo x9 L) m T FC DL N) by (eapply ct_readable_rw; [exact ARR| lia| lia| cbn [disjoint_from]; lia]).
  assert (AM1 : forall m', munch (WpqS lo x9 L) m m' -> wmono bsegs m m' -> ART RT Σ m') by exact (AM_shift0 RT Σ _ _ _ _ SUB MU WM AM).
  call (pqdownheap_specA RT AF Σ L LAY INs s t T N HL HM 1 lo FC DL HP DP BC OL SL MC).
  1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ exact RDT. } 1:{ exact MI. } 1:{ exact AM1. }
  1:{ exact STK. } 1:{ unfold Z_PQ_STACK; lia. } 1:{ exact LOs. } 1:{ unfold SEGTOP_A; exact LOt. } 1:{ lia. }
  1:{ exact AL4. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LHP. } 1:{ exact PQ. } 1:{ exact RFC. } 1:{ exact RDP. } 1:{ lia. } 1:{ lia. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }

  zstep. zstep. sl. zstep. zs2.
  zstep. zstep. zstep. reg_as (T + node * 4 + 4) (T + (node + 1) * 4). zstep.
  zstep. zstep. zstep. zstep.
  zstep. br_cases K; [|zstep];
    match goal with E : pqdownheap _ _ _ = bt_upd _ _ _ _ ?hp _ _ _ _ _ _ _, HA : u32arr bsegs ?mm _ (av32 ?hp 573), HD : u8arr bsegs ?mm (dl_As L + 5308) _, HG : rw_cells bsegs ?mm (dl_As L + 5300) _,
                     HS : stk bsegs ?mm _ _, HL' : arr_len ?hp = 573, HQ : forall i, 1 <= i <= HL -> 0 <= arr_get ?hp i < N |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      apply evt_done; unfold l4A_down_post, al4R, BT_L4, ZA_BT_PARTB; do 15 eexists;
      split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact HS|];
      split; [exact HA|]; split; [exact HD|]; split; [exact HG|]; split; [exact E|]; split; [exact HL'|]; split; [exact HQ|] end;
    [left; split; [reflexivity| lia] | right; split; [reflexivity| lia]].
Qed.
End L4D.
