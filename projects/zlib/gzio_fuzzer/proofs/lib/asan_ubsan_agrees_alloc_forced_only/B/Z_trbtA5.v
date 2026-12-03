(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_pq.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 111 of its 154 lines of code are new or changed and 255 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trbtA5.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 RefBuildTree3 GenBitlenModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit ZA_trrod ZA_tremit Z_bkit Z_bkit2 Z_trcbA1 Z_trcbA4 Z_trbtA_iface Z_trbtA3.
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
Notation WpqS lo sp L := [(lo%Z, bv_unsigned sp); (dl_As L + 3008, dl_As L + 5300)] (only parsing).

Definition pqdownheap_postA (L : dlay) (s : deflate_state) (t : tree_id) (T N HL HM k lo : Z) (FC DL HP DP BC : arr) (OL SL MC : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HP' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch (WpqS lo sp L) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ u32arr bsegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr bsegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells bsegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)]
    /\ pqdownheap (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t k = bt_upd s t FC DL HP' HL HM DP BC OL SL MC
    /\ arr_len HP' = 573 /\ (forall i, 1 <= i <= HL -> 0 <= arr_get HP' i < N).

Section PQS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma apq_fin : forall (s : deflate_state) (t : tree_id) (T N HL HM k k' v lo : Z) (FC DL HP HP' DP BC : arr) (OL SL MC : Z) (m0 : mem)
    (ra sp gp tp x7 s0 s1 x11 x12 x13 x14 x15 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word)
    (y8 y9 y18 y19 y20 y21 y22 y23 y24 y25 y26 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u32arr bsegs m (dl_As L + 3008) (av32 HP' 573) -> u8arr bsegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells bsegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] -> mem_inv bsegs m ->
  munch (WpqS lo sp L) m0 m -> wmono bsegs m0 m -> (forall m', munch (WpqS lo sp L) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  stk bsegs m lo (bv_unsigned sp + -96) ->
  rw_cells bsegs m (bv_unsigned sp + -96) [C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  lo + 96 <= bv_unsigned sp -> dl_As L + 5968 <= lo -> SEGTOP_A <= lo -> bv_unsigned sp <= 2^47 ->
  arr_len HP' = 573 -> (forall i, 1 <= i <= HL -> 0 <= arr_get HP' i < N) -> 1 <= k' <= HL -> HL < 573 -> 0 <= v < N ->
  pqdownheap (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t k = bt_upd s t FC DL (arr_set HP' k' v) HL HM DP BC OL SL MC ->
  evt bsegs (pqdownheap_postA L s t T N HL HM k lo FC DL HP DP BC OL SL MC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m0)
      (MS (mkR ra (wz (bv_unsigned sp + -96)) gp tp (wz SHB) (wz v) x7 y8 y9 (wz (k' * 4)) x11 x12 x13 x14 x15 (wz (dl_As L + 3008)) x17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 s11 x28 x29 x30 x31) F (wz PQ_FIN2) fc None m (seg_rom bsegs)).
Proof using AF INs LAY.
  intros until m. intros HPA DPA GC MI MU WM AM STK FR LO LOs LOt SPH LHP PQ Rk RHL Rv EQ. unfold PQ_FIN2. unfold SEGTOP_A in LOt.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (av32_zlength HP' 573 ltac:(lia)) as L32.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -96)) = bv_unsigned sp + -96) by (apply unsigned_lit; pose proof (bv_unsigned_in_range 64 sp); unfold bv_modulus in *; lia).
  zstep.
  ck3. sl.
  h32_store HPA HP' 573 (dl_As L + 3008) k' v ltac:(reflexivity).
  do 12 zstep. zstep. zstep.
  release_frame FR STK (bv_unsigned sp).
  apply evt_done. unfold pqdownheap_postA. do 17 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [exact HPA|]. split; [eassumption|]. split; [eassumption|]. split; [exact EQ|].
  split; [rewrite arr_len_set; exact LHP|].
  intros i Hi. destruct (Z.eq_dec k' i) as [<-|NE]; [rewrite arr_get_set_same by lia; exact Rv| rewrite arr_get_set_other by exact NE; apply PQ; exact Hi].
Qed.

Lemma pqdownheap_specA : forall (s : deflate_state) (t : tree_id) (T N HL HM k lo : Z) (FC DL HP DP BC : arr) (OL SL MC : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u32arr bsegs m (dl_As L + 3008) (av32 HP 573) -> u8arr bsegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells bsegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  ct_readable (WpqS lo sp L) m T FC DL N -> mem_inv bsegs m ->
  (forall m', munch (WpqS lo sp L) m m' -> wmono bsegs m m' -> ART RT Σ m') ->
  stk bsegs m lo (bv_unsigned sp) -> lo + Z_PQ_STACK <= bv_unsigned sp -> dl_As L + 5968 <= lo -> SEGTOP_A <= lo -> bv_unsigned sp <= 2^47 ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len HP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  1 <= k <= HL -> HL < 573 ->
  a0 = wz (dl_As L) -> a1 = wz T -> a2 = wz k ->
  evt bsegs (pqdownheap_postA L s t T N HL HM k lo FC DL HP DP BC OL SL MC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz Z_PQDOWNHEAP) fc None m (seg_rom bsegs)).
Proof using AF INs LAY.
  intros until m. intros HPA DPA GC RDT MI AM STK LO LOs LOt SPH AL4 RT1 RT2 RN LHP PQ RFC RDP Rk RHL -> -> ->. unfold Z_PQDOWNHEAP, Z_PQ_STACK in *. unfold SEGTOP_A in LOt.
  pose proof (munch_refl (WpqS lo sp L) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (av32_zlength HP 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  pose proof (PQ k ltac:(lia)) as Rv.
  destruct (af_client_consts RT AF Σ m (AM m MU WM)) as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -96)) = bv_unsigned sp + -96) by (apply unsigned_lit; pose proof (bv_unsigned_in_range 64 sp); unfold bv_modulus in *; lia).
  assert (SUB : sub_fp (Wpq L) (WpqS lo sp L)) by (intros xx Hxx; cbn [outside] in *; intuition lia).
  carve_frame 96%nat STK.

  do 13 zstep.
  zstep. zstep. ustep PQ_TRAP.
  zs2. zs2. rewrite (Z.mod_small k 4294967296) by lia.
  zstep. ustep PQ_TRAP.
  zs2. zs2. reg_as (dl_As L + 2047 + 961) (dl_As L + 3008).
  zs2. shl_norm.
  zstep. ustep PQ_TRAP.
  zstep. zstep. clear G1. zstep. clear G2.
  zstep.
  ck3. sl.
  zstep. zs2. zstep.
  ck3.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (u32arr_read bsegs mm _ (av32 HP 573) k _ (wa (dl_As L + 3008 + k * 4)) HPA (av32_nth HP 573 k ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDk end.
  zs2.
  sl.
  zs2.
  zstep. shl_norm. zs2.
  zstep. br_cases K.
  -
    zs2. zs2. zs2. zs2. shl_norm. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2.
    rewrite (zb_lxor_ones (dl_As L + 5308)) by lia.
    rewrite hz29 by lia. rewrite hz28 by first [lia | Z.div_mod_to_equations; lia]. try rewrite xor_guard by lia. rewrite hz17 by lia.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc1 _) =>
      assert (AM1 : forall m', munch (Wpq L) mc1 m' -> wmono bsegs mc1 m' -> ART RT Σ m')
        by (intros m' MU' WM'; apply AM; [eapply munch_trans; [exact MU| eapply munch_weaken; [exact SUB| exact MU']]| eapply wmono_trans; [exact WM| exact WM']]);
      callA (apq_loop RT AF Σ L LAY INs 32 s t T N HL HM (arr_get HP k) FC DL DP BC OL SL MC
                (pqdownheap_loop 32 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t (arr_get HP k) k (k * 2)) mc1 HP k (k * 2) k)
    end.
    1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. }
    1:{ eapply ct_readable_rebase; [exact RDT| exact MU| exact WM| exact SUB]. }
    1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM1. }
    1:{ exact AL4. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LHP. }
    1:{ exact PQ. } 1:{ exact RFC. } 1:{ exact RDP. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact RHL. } 1:{ exact Rv. }
    1:{ unfold fuel_ok. change (2 ^ Z.of_nat 32) with 4294967296. lia. } 1:{ reflexivity. }
    clear AM1.
    match goal with MUc : munch _ ?ma ?mb, WMc : wmono bsegs ?ma ?mb |- evt _ _ (MS _ _ _ _ _ ?mb _) =>
      apply (rw_cells_transport bsegs _ _ _ _ _ FR) in MUc as FR'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (stk_transport_disjoint bsegs _ _ _ _ _ STK) in MUc as STK'; [| exact WMc| cbn [disjoint_from]; lia];
      pose proof (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ SUB MUc)) as MUF; pose proof (wmono_trans _ _ _ _ WM WMc) as WMF;
      clear FR STK MUc WMc
    end.
    lazymatch goal with E : pqdownheap_loop _ _ _ _ _ _ = (bt_upd _ _ _ _ ?hp _ _ _ _ _ _ _, ?kk), H : u32arr bsegs ?mm _ (av32 ?hp 573), HD : u8arr bsegs ?mm _ (av8 DP 573),
                     HG : rw_cells bsegs ?mm (dl_As L + 5300) _, HL' : arr_len ?hp = 573, HQ : forall i, 1 <= i <= HL -> 0 <= arr_get ?hp i < N |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      unfold apqR;
      eapply (apq_fin s t T N HL HM k kk (arr_get HP k) lo FC DL HP hp DP BC OL SL MC m);
        [exact H| exact HD| exact HG| eassumption| exact MUF| exact WMF| exact AM| exact STK'| exact FR'| lia| exact LOs| exact LOt| exact SPH| exact HL'| exact HQ| lia| exact RHL| exact Rv|
         rewrite pqdownheap_flat, E; cbn [fst snd]; rewrite bt_heap_set; reflexivity] end.
  -
    zstep. shl_norm. gTi.
    eapply (apq_fin s t T N HL HM k k (arr_get HP k) lo FC DL HP HP DP BC OL SL MC m);
      [exact HPA| exact DPA| exact GC| eassumption| exact MU| exact WM| exact AM| exact STK| exact FR| lia| exact LOs| exact LOt| exact SPH| exact LHP| exact PQ| lia| exact RHL| exact Rv|].
    rewrite pqdownheap_flat, pq_out by (rewrite bt_heap_len; lia). cbn [fst snd]. rewrite bt_heap_set. reflexivity.
Qed.
End PQS.
