(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_fb2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 104 of its 124 lines of code are new or changed and 695 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trwuA.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_tr_fbtail Z_tr_fb1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 TrSmallModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit ZA_tremit Z_bkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation wz := (Z_to_bv 64).
Notation wuF_PB := P.Z_tr_fbtail.wuF_PB.
Notation wuF_PD := P.Z_tr_fbtail.wuF_PD.

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Definition ZB_BI_WINDUP : Z := 0xa9f14.
Definition WU_TRAP : Z := 0xa9bf0.

Notation Wwu L sp := [((bv_unsigned sp - 16)%Z, bv_unsigned sp); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] (only parsing).

Definition bi_windup_postA (L : dlay) (s : deflate_state) (PB : arr) (PD lo : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch (Wwu L sp) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
    /\ EM m' L s PB PD (wz 0) (wz 0).

Local Ltac close_EMu GA GD Gp :=
  unfold EM; split; [eexists _, _, _, _, _; unfold eA_cells; close_cells GA|];
  split; [first [ eexists _, _, _, _, _; unfold eD_cells; close_cells GD
                | eexists _, _, _, _, _; unfold eD_cells; eapply rw_cells_sim; [exact GD| cells_sim_tac] ]|];
  split; [exact Gp| rewrite ?arr_len_blit, ?arr_len_set, ?arr_len_fill; first [assumption | lia]].

(* 1.4 B (UBSan): the join first checks bi_valid - 1 for signed overflow (`addw a3,a2,-1; bge a3,a2,trap`); it never
   traps, since 0 <= bi_valid <= 16. *)
Lemma wu_ov_ok : forall BV, 0 <= BV <= 16 ->
  negb (bv_lts (wz (bv_swrap 32 (bv_unsigned (sx32 (wz BV)) + -1))) (sx32 (wz BV))) = false.
Proof.
  intros BV HB.
  assert (HC : BV = 0 \/ BV = 1 \/ BV = 2 \/ BV = 3 \/ BV = 4 \/ BV = 5 \/ BV = 6 \/ BV = 7 \/ BV = 8 \/ BV = 9
            \/ BV = 10 \/ BV = 11 \/ BV = 12 \/ BV = 13 \/ BV = 14 \/ BV = 15 \/ BV = 16) by lia.
  repeat (destruct HC as [HC | HC]; [subst BV; vm_compute; reflexivity|]); subst BV; vm_compute; reflexivity.
Qed.

Section WU.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 65536) (rt_live RT Σ).

Lemma bi_windup_specA : forall (s : deflate_state) (PB : arr) (PD BB BV lo : Z) (wbb : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> mem_inv bsegs m -> client_consts m ->
  stk bsegs m lo (bv_unsigned sp) -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  (forall m', munch (Wwu L sp) m m' -> wmono bsegs m m' -> ART RT Σ m') ->
  bv_unsigned wbb mod 2^16 = BB mod 2^16 -> 0 <= BV <= 16 -> 0 <= PD -> wuF_PD PD BV <= 65536 ->
  a0 = wz (dl_As L) ->
  evt bsegs (bi_windup_postA L s (wuF_PB PB PD BB BV) (wuF_PD PD BV) lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZB_BI_WINDUP) fc None m (seg_rom bsegs)).
Proof using AF INs INb LAY.
  intros until m. intros EMH MI CC STK LO TOP LOW AM LOB RBV RPD ROOM ->. unfold ZB_BI_WINDUP.
  pose proof (munch_refl (Wwu L sp) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  pose proof (af_live_range RT AF Σ m _ _ (AM m MU WM) INs) as (Ps & Bs & Ks). pose proof (af_live_range RT AF Σ m _ _ (AM m MU WM) INb) as (Pb & Bbs & Kb).
  pose proof (af_sp0_range RT AF Σ m (AM m MU WM)) as SPR. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  open_EM EMH. unfold P.Z_tr_fbtail.wuF_PD in ROOM.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  carve_frame 16%nat STK.

  zstep. zstep. zstep. zs2. al8 (dl_As L). gF.
  zstep. zstep. clear G1. zstep. zstep. zstep. clear G2. zstep. zstep.
  ck3. sl. zs. zstep. zstep.
  zstep. br_cases K.
  -
    zstep. br_cases K0.
    +
      zstep. sl. zstep. zstep. zstep. if_false_by (wu_ov_ok BV RBV). ck3. zstep. sl. zstep. zstep. zs. zstep. zstep. sl. zs. zstep. sl. zs.
      zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
      apply evt_done. unfold bi_windup_postA, P.Z_tr_fbtail.wuF_PB, P.Z_tr_fbtail.wuF_PD. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 16 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. close_EMu GA GD Gpend.
    +
      rewrite (proj2 (Z.ltb_ge 8 BV)), (proj2 (Z.ltb_lt 0 BV)) in ROOM by lia.
      zstep. zstep. sl. zstep. ck3. sl. zstep. ck3. sl.
      zstep. zstep. zstep. zstep. zstep. zs.
      gF. zstep. zstep. zstep. gX. gF.
      ck3. sl.
      pb_store Gpend PB 65536 (dl_Ab L) PD (wrap8 BB) ltac:(apply lo8_wrap8; rewrite lo16_zx16; exact LOB).
      zstep. sl. zstep. zstep. zstep. if_false_by (wu_ov_ok BV RBV). ck3. zstep. sl. zstep. zstep. zs. zstep. zstep. sl. zs. zstep. sl. zs.
      zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
      apply evt_done. unfold bi_windup_postA, P.Z_tr_fbtail.wuF_PB, P.Z_tr_fbtail.wuF_PD. rewrite (proj2 (Z.ltb_ge 8 BV)), (proj2 (Z.ltb_lt 0 BV)) by lia. do 16 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. close_EMu GA GD Gpend.
  -
    rewrite (proj2 (Z.ltb_lt 8 BV)) in ROOM by lia.
    zstep. zstep. sl. zstep. ck3. sl. zstep. ck3. sl.
    zstep. zstep. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. gX. gF.
    ck3. sl.
    pb_store Gpend PB 65536 (dl_Ab L) PD (wrap8 (Z.land BB 255)) ltac:(apply lo8_wrap8_land; rewrite lo16_zx16; exact LOB).
    zstep. sl. zstep. sl. zstep. sl.
    zstep. zstep. rd_c2 GD 55%nat 1. zsb. zstep. zstep. zs.
    gF. zstep. zstep. zstep. gX. gF.
    ck3. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land BB 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 BB) 8)) ltac:(apply hi8_lo16; exact LOB).
    zstep.
    zstep. sl. zstep. zstep. zstep. if_false_by (wu_ov_ok BV RBV). ck3. zstep. sl. zstep. zstep. zs. zstep. zstep. sl. zs. zstep. sl. zs.
    zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
    apply evt_done. unfold bi_windup_postA, P.Z_tr_fbtail.wuF_PB, P.Z_tr_fbtail.wuF_PD. rewrite (proj2 (Z.ltb_lt 8 BV)) by lia. do 16 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. close_EMu GA GD Gpend.
Qed.
End WU.
