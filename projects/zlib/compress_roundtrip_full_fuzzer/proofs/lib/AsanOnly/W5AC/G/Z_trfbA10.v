(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 _tr_flush_block 1.4: registers permuted; shz_sc also sees the hidden room premise; source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trfbA10.v md5                                  *)
(* w5a-carry (            ): A/Z_trfbA10.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_tr_fbpure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreesTab ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel
  ubsan_halts.Z.TreeModel ubsan_halts.Z.ScanModel ubsan_halts.Z.FlushBlockModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA8.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA9.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] | solve [ unfold hid in *; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac regs_eq tac :=
  f_equal; unfold mkR;
  repeat match goal with
  | |- TNode _ _ _ = TNode _ _ _ => f_equal
  | |- Some _ = Some _ => f_equal
  | |- Z_to_bv 64 _ = Z_to_bv 64 _ => first [reflexivity | (f_equal; tac)]
  | |- _ = _ => reflexivity
  end.

Section PRE.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Definition sc_pre1A_post (s : deflate_state) (mc : Z)
    (x1 sp gp tp x8 x9 x18 x20 x21 x24 x25 x26 x27 x28 x30 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists m',
    ms' = MS (scAR1 L (if arr_get (ds_dyn_ltree_dl s) 0 =? 0 then 138 else 7) (if arr_get (ds_dyn_ltree_dl s) 0 =? 0 then 3 else 4) 0
                  (arr_get (ds_dyn_ltree_dl s) 0) (dl_As L + 212 + 4 * 0 + 6) (-1) (mc + 1 - 0) x1 sp gp tp x8 x9 x18 (wz (dl_As L + 2506)) x20 x21 x24 x25 x26 x27 x28 x30)
             F (wz SC1_HEAD) fc None m' (seg_rom asegs)
    /\ munch [(dl_As L + 212, dl_As L + 2504)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ u8arr asegs m' (dl_As L + 212) (u16s (avct (ds_dyn_ltree_fc s) (arr_set (ds_dyn_ltree_dl s) (mc + 1) (wrap16 65535)) 573)).

Lemma sc_pre1A : forall (s : deflate_state) (mc : Z) (hB1 hB2 hB3 : list byte)
    (x1 sp gp tp x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m (dl_As L + 212) (u16s (avct (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) 573)) -> arr_len (ds_dyn_ltree_dl s) = 573 ->
  rw_cells asegs m (dl_As L + 2904) (dsB_cells haG L s hB1 hB2 hB3) -> mem_inv asegs m ->
  (forall m', munch [(dl_As L + 212, dl_As L + 2504)] m m' -> wmono asegs m m' -> ART RT Σ m') ->
  mc = ds_l_max_code s -> 0 <= mc -> mc + 1 < 573 -> 0 <= arr_get (ds_dyn_ltree_dl s) 0 < 65536 ->
  evt asegs (sc_pre1A_post s mc x1 sp gp tp x18 (wz (dl_As L)) x9 x20 x21 (wz (dl_As L + 2047)) x25 x26 x27 x28 x30 F fc m)
      (MS (mkR x1 sp gp tp x5 x6 x7 x18 (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17 x9 (wz (dl_As L + 2506)) x20 x21 x22 (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31)
          F (wz TFB_SC) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY.
  intros until m. intros ARR LND GB MI AM Emc Rmc Rmc2 Rnl. unfold TFB_SC.
  pose proof (munch_refl [(dl_As L + 212, dl_As L + 2504)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (avct_zlength (ds_dyn_ltree_fc
    s) (ds_dyn_ltree_dl s) 573 ltac:(lia)) as LCT.
  unfold dsB_cells in GB. rewrite <- Emc in GB.
  pose proof (u16arr_read asegs m (dl_As L + 212) (avct (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) 573) (2 * 0 + 1) _ (wa (dl_As L + 212 + 2 * (2 * 0 + 1))) ARR
                (avct_nth_dl _ _ 573 0 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  set (nl := arr_get (ds_dyn_ltree_dl s) 0) in *.
  zstep. ck3. sl. zstep. ck3. zs. sl. zstep. zs2. zs2. shl_norm. zstep. zstep. ck3. zs2. rewrite (zx16_small nl) by lia. sl. zstep. zstep.
  ct_store_dl ARR (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) 573 (dl_As L + 212) (mc + 1) (wrap16 65535) ltac:(apply le2_wz_mod; vm_compute; reflexivity).
  zstep. zstep. zstep. br_false.
  zs2. zstep. br_cases K.
  -
    zstep. zstep. zs2. do 6 zstep. zstep. zstep.
    replace (0 <? nl) with false by (symmetry; apply Z.ltb_ge; lia). change (bv_swrap 32 (Z.b2z false + 3)) with 3.
    apply evt_done. unfold sc_pre1A_post. fold nl. rewrite (proj2 (Z.eqb_eq nl 0) K). eexists.
    split; [unfold scAR1, SC1_HEAD; regs_eq ltac:(lia)|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact ARR].
  - zstep. zstep. zstep. zs2. do 6 zstep. zstep. zstep.
    replace (0 <? nl) with true by (symmetry; apply Z.ltb_lt; lia). change (bv_swrap 32 (Z.b2z true + 3)) with 4.
    apply evt_done. unfold sc_pre1A_post. fold nl. rewrite (proj2 (Z.eqb_neq nl 0) K). eexists.
    split; [unfold scAR1, SC1_HEAD; regs_eq ltac:(lia)|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact ARR].
Qed.

Definition sc_pre2A_post (s : deflate_state) (mc : Z)
    (x1 sp gp tp x8 x9 x18 x20 x21 x24 x25 x26 x27 x28 x30 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists m',
    ms' = MS (scAR2 L (if arr_get (ds_dyn_dtree_dl s) 0 =? 0 then 138 else 7) (if arr_get (ds_dyn_dtree_dl s) 0 =? 0 then 3 else 4) 0
                  (arr_get (ds_dyn_dtree_dl s) 0) (dl_As L + 2504 + 4 * 0 + 6) (-1) (mc + 1 - 0) x1 sp gp tp x8 x9 x18 (wz (dl_As L + 2506)) x20 x21 x24 x25 x26 x27 x28 x30)
             F (wz SC2_HEAD) fc None m' (seg_rom asegs)
    /\ munch [(dl_As L + 2504, dl_As L + 2748)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ u8arr asegs m' (dl_As L + 2504) (u16s (avct (ds_dyn_dtree_fc s) (arr_set (ds_dyn_dtree_dl s) (mc + 1) (wrap16 65535)) 61)).

Lemma sc_pre2A : forall (s : deflate_state) (mc : Z) (hB1 hB2 hB3 : list byte)
    (x1 sp gp tp x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m (dl_As L + 2504) (u16s (avct (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s) 61)) -> arr_len (ds_dyn_dtree_dl s) = 61 ->
  rw_cells asegs m (dl_As L + 2904) (dsB_cells haG L s hB1 hB2 hB3) -> mem_inv asegs m ->
  (forall m', munch [(dl_As L + 2504, dl_As L + 2748)] m m' -> wmono asegs m m' -> ART RT Σ m') ->
  mc = ds_d_max_code s -> 0 <= mc -> mc + 1 < 61 -> 0 <= arr_get (ds_dyn_dtree_dl s) 0 < 65536 ->
  evt asegs (sc_pre2A_post s mc x1 sp gp tp x18 (wz (dl_As L)) x9 x20 x21 (wz (dl_As L + 2047)) x25 x26 x27 x28 x30 F fc m)
      (MS (mkR x1 sp gp tp x5 x6 x7 x18 (wz (dl_As L)) (wz (dl_As L + 2812)) (wz (dl_As L + 2820)) (wz (dl_As L + 2816)) x13 x14 x15 x16 x17 x9 (wz (dl_As L + 2506)) x20 x21 x22 (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31)
          F (wz SC1_EXIT) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY.
  intros until m. intros ARR LND GB MI AM Emc Rmc Rmc2 Rnl. unfold SC1_EXIT.
  pose proof (munch_refl [(dl_As L + 2504, dl_As L + 2748)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (avct_zlength (ds_dyn_dtree_fc
    s) (ds_dyn_dtree_dl s) 61 ltac:(lia)) as LCT.
  unfold dsB_cells in GB. rewrite <- Emc in GB.
  pose proof (u16arr_read asegs m (dl_As L + 2504) (avct (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s) 61) (2 * 0 + 1) _ (wa (dl_As L + 2504 + 2 * (2 * 0 + 1))) ARR
                (avct_nth_dl _ _ 61 0 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  set (nl := arr_get (ds_dyn_dtree_dl s) 0) in *.
  zstep. ck3. sl. ck3. zs. sl. zstep. zs2. zs2. shl_norm. zstep. zstep. ck3. zs2. rewrite (zx16_small nl) by lia. sl. zstep.
  ct_store_dl ARR (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s) 61 (dl_As L + 2504) (mc + 1) (wrap16 65535) ltac:(apply le2_wz_mod; vm_compute; reflexivity).
  zstep. br_false.
  zs2. zstep. br_cases K.
  -
    zstep. zstep. zs2. do 7 zstep. zstep.
    replace (0 <? nl) with false by (symmetry; apply Z.ltb_ge; lia). change (bv_swrap 32 (Z.b2z false + 3)) with 3.
    apply evt_done. unfold sc_pre2A_post. fold nl. rewrite (proj2 (Z.eqb_eq nl 0) K). eexists.
    split; [unfold scAR2, SC2_HEAD; regs_eq ltac:(lia)|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact ARR].
  - zstep. zstep. zstep. zs2. do 7 zstep. zstep.
    replace (0 <? nl) with true by (symmetry; apply Z.ltb_lt; lia). change (bv_swrap 32 (Z.b2z true + 3)) with 4.
    apply evt_done. unfold sc_pre2A_post. fold nl. rewrite (proj2 (Z.eqb_neq nl 0) K). eexists.
    split; [unfold scAR2, SC2_HEAD; regs_eq ltac:(lia)|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact ARR].
Qed.
End PRE.

Notation Wsc1 L := [(dl_As L + 212, dl_As L + 2504); (dl_As L + 2748, dl_As L + 2904)] (only parsing).
Notation Wsc2 L := [(dl_As L + 2504, dl_As L + 2748); (dl_As L + 2748, dl_As L + 2904)] (only parsing).
Section SCAN.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Lemma guard_dl_facts : forall (dl : arr) N mc, arr_len dl = N -> 0 <= mc -> mc + 1 < N ->
  (forall i, 0 <= i < N -> 0 <= arr_get dl i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get dl i <= 15) ->
  (forall i, 0 <= i < N -> 0 <= arr_get (arr_set dl (mc + 1) (wrap16 65535)) i < 65536)
  /\ (forall i, 0 <= i <= mc -> 0 <= arr_get (arr_set dl (mc + 1) (wrap16 65535)) i <= 15)
  /\ arr_get (arr_set dl (mc + 1) (wrap16 65535)) 0 = arr_get dl 0.
Proof.
  intros dl N mc LN H0 H1 HA HB.
  assert (G : forall i, arr_get (arr_set dl (mc + 1) (wrap16 65535)) i = if mc + 1 =? i then 65535 else arr_get dl i).
  { intros i. rewrite arr_get_set. unfold arr_inb. rewrite LN. destruct (Z.eqb_spec (mc + 1) i); cbn [andb]; [|reflexivity].
    rewrite (proj2 (Z.leb_le 0 (mc + 1))), (proj2 (Z.ltb_lt (mc + 1) N)) by lia. reflexivity. }
  split; [|split].
  - intros i Hi. rewrite G. destruct (mc + 1 =? i); [lia| apply HA; lia].
  - intros i Hi. rewrite G. destruct (Z.eqb_spec (mc + 1) i); [lia| apply HB; lia].
  - rewrite G. destruct (Z.eqb_spec (mc + 1) 0); [lia| reflexivity].
Qed.

Definition tfb_scan1A_post (s : deflate_state)
    (x1 sp gp tp x8 x9 x18 x20 x21 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists mx mn cnt nl ptr pl x28 x30 m',
    ms' = MS (scAR1 L mx mn cnt nl ptr pl 0 x1 sp gp tp x8 x9 x18 (wz (dl_As L + 2506)) x20 x21 x24 x25 x26 x27 x28 x30) F (wz SC1_EXIT) fc None m' (seg_rom asegs)
    /\ munch (Wsc1 L) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ dlt asegs m' L (scan_tree s TL (ds_l_max_code s)) /\ dbt asegs m' L (scan_tree s TL (ds_l_max_code s)).

Lemma tfb_scan1A : forall (s : deflate_state) (hB1 hB2 hB3 : list byte)
    (x1 sp gp tp x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  dlt asegs m L s -> dbt asegs m L s -> rw_cells asegs m (dl_As L + 2904) (dsB_cells haG L s hB1 hB2 hB3) ->
  arr_len (ds_dyn_ltree_dl s) = 573 -> arr_len (ds_bl_tree_fc s) = 39 -> mem_inv asegs m ->
  (forall m', munch (Wsc1 L) m m' -> wmono asegs m m' -> ART RT Σ m') ->
  0 <= ds_l_max_code s -> ds_l_max_code s + 1 < 573 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_dl s) i < 65536) -> (forall i, 0 <= i <= ds_l_max_code s -> 0 <= arr_get (ds_dyn_ltree_dl s) i <= 15) ->
  evt asegs (tfb_scan1A_post s x1 sp gp tp x18 (wz (dl_As L)) x9 x20 x21 (wz (dl_As L + 2047)) x25 x26 x27 F fc m)
      (MS (mkR x1 sp gp tp x5 x6 x7 x18 (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17 x9 (wz (dl_As L + 2506)) x20 x21 x22 (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31)
          F (wz TFB_SC) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY.
  intros until m. intros Glt Gbt GB LND LNB MI AM Rmc1 Rmc2 HDL HLEN.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  unfold dlt, u16arr in Glt. unfold dbt, u16arr in Gbt.
  pose proof (avct_zlength (ds_bl_tree_fc s) (ds_bl_tree_dl s) 39 ltac:(lia)) as LCTb.
  remember (ds_l_max_code s) as mc eqn:Emc.
  destruct (guard_dl_facts (ds_dyn_ltree_dl s) 573 mc LND Rmc1 Rmc2 HDL HLEN) as (HDL' & HLEN' & E0).
  assert (SUB1 : sub_fp [(dl_As L + 212, dl_As L + 2504)] (Wsc1 L)) by (intros xx Hxx; cbn [outside] in *; lia).
  assert (SUB2 : sub_fp (Wbt L) (Wsc1 L)) by (intros xx Hxx; cbn [outside] in *; lia).
  eapply evt_cut; [eapply (sc_pre1A RT AF Σ L LAY INs INb s mc hB1 hB2 hB3);
    [exact Glt| exact LND| exact GB| exact MI| intros m' MU' WM'; exact (AM m' (munch_weaken _ _ _ _ SUB1 MU') WM')| exact Emc| exact Rmc1| exact Rmc2| apply HDL; lia]|].
  intros ms' (m1 & -> & MU1 & WM1 & MI1 & ARR1).
  pose proof (u8arr_transport asegs _ m m1 _ _ Gbt MU1 WM1 ltac:(rewrite avct_zlength by lia; cbn [disjoint_from]; lia)) as Gbt1.
  set (nl := arr_get (ds_dyn_ltree_dl s) 0) in *.
  set (dlT := arr_set (ds_dyn_ltree_dl s) (mc + 1) (wrap16 65535)) in *.
  set (s1 := set_Len s TL (mc + 1) 65535).
  pose proof (avct_zlength (ds_dyn_ltree_fc s) dlT 573 ltac:(lia)) as LCTl.
  remember (scan_tree s TL mc) as R eqn:ER.
  destruct (Z.to_nat (mc + 1)) as [|f] eqn:Ef; [lia|].
  assert (ER' : R = scan_tree_loop (S f) (set_bl_tree_fc s1 (ds_bl_tree_fc s)) TL mc 0 (-1) nl 0 (if nl =? 0 then 138 else 7) (if nl =? 0 then 3 else 4)).
  { rewrite ER. unfold scan_tree. change (Len s TL 0) with nl. rewrite Ef. change (set_Len s TL (mc + 1) 65535) with s1.
    change (ds_bl_tree_fc s) with (ds_bl_tree_fc s1). rewrite (sbf_self s1). destruct (nl =? 0); reflexivity. }
  pose proof (ct_readable_rw (Wbt L) m1 (dl_As L + 212) (ds_dyn_ltree_fc s) dlT 573 573 ARR1 ltac:(lia) ltac:(lia) ltac:(cbn [disjoint_from]; lia)) as RDT.
  assert (AM1 : forall m', munch (Wbt L) m1 m' -> wmono asegs m1 m' -> ART RT Σ m').
  { intros m' MU' WM'. apply AM; [| exact (wmono_trans _ _ _ _ WM1 WM')]. eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB1 MU1)| exact (munch_weaken _ _ _ _ SUB2 MU')]. }
  eapply evt_cut; [eapply (scA1_loop RT AF Σ L LAY INs INb f s1 TL (dl_As L + 212) 573 mc (ds_dyn_ltree_fc s) dlT (ds_bl_tree_dl s) R m1 0 (ds_bl_tree_fc s) (-1) nl 0
                                        (if nl =? 0 then 138 else 7) (if nl =? 0 then 3 else 4))|].
  1:{ exact Gbt1. } 1:{ exact LNB. } 1:{ exact MI1. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM1. } 1:{ exact RDT. }
  1:{ lia. } 1:{ lia. } 1:{ intros i. reflexivity. } 1:{ exact HDL'. } 1:{ exact HLEN'. } 1:{ lia. } 1:{ subst dlT. rewrite E0. reflexivity. }
  1:{ destruct (nl =? 0); lia. } 1:{ destruct (nl =? 0); auto. } 1:{ destruct (nl =? 0); auto. } 1:{ lia. } 1:{ lia. } 1:{ exact ER'. }
  intros ms2 (mx' & mn' & cnt' & nl' & ptr' & pl' & y28 & y30 & b' & m2 & -> & MU2 & WM2 & MI2 & ARR2 & LNB2 & ERb).
  subst dlT s1. subst mc. apply evt_done. unfold tfb_scan1A_post. do 9 eexists.
  split; [reflexivity|]. split; [| split; [exact (wmono_trans _ _ _ _ WM1 WM2)| split; [exact MI2|]]].
  { eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB1 MU1)| exact (munch_weaken _ _ _ _ SUB2 MU2)]. }
  rewrite <- ER, ERb.
  split; [unfold dlt, u16arr| unfold dbt, u16arr; exact ARR2].
  exact (u8arr_transport asegs _ m1 m2 _ _ ARR1 MU2 WM2 ltac:(rewrite avct_zlength by lia; cbn [disjoint_from]; lia)).
Qed.

Definition tfb_scan2A_post (s : deflate_state)
    (x1 sp gp tp x8 x9 x18 x20 x21 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists mx mn cnt nl ptr pl x28 x30 m',
    ms' = MS (scAR2 L mx mn cnt nl ptr pl 0 x1 sp gp tp x8 x9 x18 (wz (dl_As L + 2506)) x20 x21 x24 x25 x26 x27 x28 x30) F (wz SC2_EXIT) fc None m' (seg_rom asegs)
    /\ munch (Wsc2 L) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ ddt asegs m' L (scan_tree s TD (ds_d_max_code s)) /\ dbt asegs m' L (scan_tree s TD (ds_d_max_code s)).

Lemma tfb_scan2A : forall (s : deflate_state) (hB1 hB2 hB3 : list byte)
    (x1 sp gp tp x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  ddt asegs m L s -> dbt asegs m L s -> rw_cells asegs m (dl_As L + 2904) (dsB_cells haG L s hB1 hB2 hB3) ->
  arr_len (ds_dyn_dtree_dl s) = 61 -> arr_len (ds_bl_tree_fc s) = 39 -> mem_inv asegs m ->
  (forall m', munch (Wsc2 L) m m' -> wmono asegs m m' -> ART RT Σ m') ->
  0 <= ds_d_max_code s -> ds_d_max_code s + 1 < 61 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_dl s) i < 65536) -> (forall i, 0 <= i <= ds_d_max_code s -> 0 <= arr_get (ds_dyn_dtree_dl s) i <= 15) ->
  evt asegs (tfb_scan2A_post s x1 sp gp tp x18 (wz (dl_As L)) x9 x20 x21 (wz (dl_As L + 2047)) x25 x26 x27 F fc m)
      (MS (mkR x1 sp gp tp x5 x6 x7 x18 (wz (dl_As L)) (wz (dl_As L + 2812)) (wz (dl_As L + 2820)) (wz (dl_As L + 2816)) x13 x14 x15 x16 x17 x9 (wz (dl_As L + 2506)) x20 x21 x22 (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31)
          F (wz SC1_EXIT) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY.
  intros until m. intros Gdt Gbt GB LND LNB MI AM Rmc1 Rmc2 HDL HLEN.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  unfold ddt, u16arr in Gdt. unfold dbt, u16arr in Gbt.
  pose proof (avct_zlength (ds_bl_tree_fc s) (ds_bl_tree_dl s) 39 ltac:(lia)) as LCTb.
  remember (ds_d_max_code s) as mc eqn:Emc.
  destruct (guard_dl_facts (ds_dyn_dtree_dl s) 61 mc LND Rmc1 Rmc2 HDL HLEN) as (HDL' & HLEN' & E0).
  assert (SUB1 : sub_fp [(dl_As L + 2504, dl_As L + 2748)] (Wsc2 L)) by (intros xx Hxx; cbn [outside] in *; lia).
  assert (SUB2 : sub_fp (Wbt L) (Wsc2 L)) by (intros xx Hxx; cbn [outside] in *; lia).
  eapply evt_cut; [eapply (sc_pre2A RT AF Σ L LAY INs INb s mc hB1 hB2 hB3);
    [exact Gdt| exact LND| exact GB| exact MI| intros m' MU' WM'; exact (AM m' (munch_weaken _ _ _ _ SUB1 MU') WM')| exact Emc| exact Rmc1| exact Rmc2| apply HDL; lia]|].
  intros ms' (m1 & -> & MU1 & WM1 & MI1 & ARR1).
  pose proof (u8arr_transport asegs _ m m1 _ _ Gbt MU1 WM1 ltac:(rewrite avct_zlength by lia; cbn [disjoint_from]; lia)) as Gbt1.
  set (nl := arr_get (ds_dyn_dtree_dl s) 0) in *.
  set (dlT := arr_set (ds_dyn_dtree_dl s) (mc + 1) (wrap16 65535)) in *.
  set (s1 := set_Len s TD (mc + 1) 65535).
  pose proof (avct_zlength (ds_dyn_dtree_fc s) dlT 61 ltac:(lia)) as LCTl.
  remember (scan_tree s TD mc) as R eqn:ER.
  destruct (Z.to_nat (mc + 1)) as [|f] eqn:Ef; [lia|].
  assert (ER' : R = scan_tree_loop (S f) (set_bl_tree_fc s1 (ds_bl_tree_fc s)) TD mc 0 (-1) nl 0 (if nl =? 0 then 138 else 7) (if nl =? 0 then 3 else 4)).
  { rewrite ER. unfold scan_tree. change (Len s TD 0) with nl. rewrite Ef. change (set_Len s TD (mc + 1) 65535) with s1.
    change (ds_bl_tree_fc s) with (ds_bl_tree_fc s1). rewrite (sbf_self s1). destruct (nl =? 0); reflexivity. }
  pose proof (ct_readable_rw (Wbt L) m1 (dl_As L + 2504) (ds_dyn_dtree_fc s) dlT 61 61 ARR1 ltac:(lia) ltac:(lia) ltac:(cbn [disjoint_from]; lia)) as RDT.
  assert (AM1 : forall m', munch (Wbt L) m1 m' -> wmono asegs m1 m' -> ART RT Σ m').
  { intros m' MU' WM'. apply AM; [| exact (wmono_trans _ _ _ _ WM1 WM')]. eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB1 MU1)| exact (munch_weaken _ _ _ _ SUB2 MU')]. }
  eapply evt_cut; [eapply (scA2_loop RT AF Σ L LAY INs INb f s1 TD (dl_As L + 2504) 61 mc (ds_dyn_dtree_fc s) dlT (ds_bl_tree_dl s) R m1 0 (ds_bl_tree_fc s) (-1) nl 0
                                        (if nl =? 0 then 138 else 7) (if nl =? 0 then 3 else 4))|].
  1:{ exact Gbt1. } 1:{ exact LNB. } 1:{ exact MI1. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM1. } 1:{ exact RDT. }
  1:{ lia. } 1:{ lia. } 1:{ intros i. reflexivity. } 1:{ exact HDL'. } 1:{ exact HLEN'. } 1:{ lia. } 1:{ subst dlT. rewrite E0. reflexivity. }
  1:{ destruct (nl =? 0); lia. } 1:{ destruct (nl =? 0); auto. } 1:{ destruct (nl =? 0); auto. } 1:{ lia. } 1:{ lia. } 1:{ exact ER'. }
  intros ms2 (mx' & mn' & cnt' & nl' & ptr' & pl' & y28 & y30 & b' & m2 & -> & MU2 & WM2 & MI2 & ARR2 & LNB2 & ERb).
  subst dlT s1. subst mc. apply evt_done. unfold tfb_scan2A_post. do 9 eexists.
  split; [reflexivity|]. split; [| split; [exact (wmono_trans _ _ _ _ WM1 WM2)| split; [exact MI2|]]].
  { eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB1 MU1)| exact (munch_weaken _ _ _ _ SUB2 MU2)]. }
  rewrite <- ER, ERb.
  split; [unfold ddt, u16arr| unfold dbt, u16arr; exact ARR2].
  exact (u8arr_transport asegs _ m1 m2 _ _ ARR1 MU2 WM2 ltac:(rewrite avct_zlength by lia; cbn [disjoint_from]; lia)).
Qed.
End SCAN.

Section STAGE.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : tfb_ctxA RT Σ0 L wsG hsG lbG buf len last lo r me.

Lemma DST_scanLA : forall (m : mem) X mc X',
  X' = scan_tree X TL mc ->
  dsA asegs m L X -> dsB haG asegs m L X -> dsC asegs m L X -> dsD asegs m L X -> ddt asegs m L X -> dblc asegs m L X ->
    dheap asegs m L X -> ddep asegs m L X ->
  dwinGs asegs m L X wsG -> dprevGs asegs m L X wsG -> dheadGs asegs m L X hsG -> dpendGs asegs m L X lbG -> dlensAG X
    -> dlay_okAG haG L wsG hsG lbG -> geoAG X -> dszAG X wsG hsG lbG ->
  dlt asegs m L X' -> dbt asegs m L X' -> DSTAGs haG asegs m L X' wsG hsG lbG.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros m X mc X' E GA GB GC GD Gdt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY GEOx SZx Glt Gbt.
  destruct (P.Z_tr_fbpure.scan_tree_flat X TL mc) as (b' & EF & Lb). rewrite <- E in EF. clear E.
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
  constructor; [rewrite EF; exact GA| rewrite EF; exact GB| rewrite EF; exact GC| rewrite EF; exact GD| exact Glt| rewrite EF; exact Gdt| exact Gbt| rewrite EF; exact Gblc
    | rewrite EF; exact Gheap| rewrite EF; exact Gdep| rewrite EF; exact Gwin| rewrite EF; exact Gprev| rewrite EF; exact Ghead| rewrite EF; exact Gpend| | exact LAY| rewrite EF; exact GEOx| rewrite EF; exact SZx].
  rewrite EF; constructor; unfold set_Len, set_Dad, set_tree_dl, tree_dl; dsred; rewrite ?arr_len_set; first [assumption | lia].
Qed.
Lemma DST_scanDA : forall (m : mem) X mc X',
  X' = scan_tree X TD mc ->
  dsA asegs m L X -> dsB haG asegs m L X -> dsC asegs m L X -> dsD asegs m L X -> dlt asegs m L X -> dblc asegs m L X ->
    dheap asegs m L X -> ddep asegs m L X ->
  dwinGs asegs m L X wsG -> dprevGs asegs m L X wsG -> dheadGs asegs m L X hsG -> dpendGs asegs m L X lbG -> dlensAG X
    -> dlay_okAG haG L wsG hsG lbG -> geoAG X -> dszAG X wsG hsG lbG ->
  ddt asegs m L X' -> dbt asegs m L X' -> DSTAGs haG asegs m L X' wsG hsG lbG.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros m X mc X' E GA GB GC GD Glt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY GEOx SZx Gdt Gbt.
  destruct (P.Z_tr_fbpure.scan_tree_flat X TD mc) as (b' & EF & Lb). rewrite <- E in EF. clear E.
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
  constructor; [rewrite EF; exact GA| rewrite EF; exact GB| rewrite EF; exact GC| rewrite EF; exact GD| rewrite EF; exact Glt| exact Gdt| exact Gbt| rewrite EF; exact Gblc
    | rewrite EF; exact Gheap| rewrite EF; exact Gdep| rewrite EF; exact Gwin| rewrite EF; exact Gprev| rewrite EF; exact Ghead| rewrite EF; exact Gpend| | exact LAY| rewrite EF; exact GEOx| rewrite EF; exact SZx].
  rewrite EF; constructor; unfold set_Len, set_Dad, set_tree_dl, tree_dl; dsred; rewrite ?arr_len_set; first [assumption | lia].
Qed.

Lemma tfb_scanA : forall Σ c Q X2 X3 X4,
  (0 <= ds_l_max_code X2 /\ ds_l_max_code X2 + 1 < 573) -> (forall i, 0 <= i <= ds_l_max_code X2 -> 0 <= Len X2 TL i <= 15) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (tree_dl X2 TL) i < 65536) -> (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X2) i < 65536) ->
  (0 <= ds_d_max_code X3 /\ ds_d_max_code X3 + 1 < 61) -> (forall i, 0 <= i <= ds_d_max_code X3 -> 0 <= Len X3 TD i <= 15) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (tree_dl X3 TD) i < 65536) -> (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X3) i < 65536) ->
  X3 = scan_tree X2 TL (ds_l_max_code X2) -> X4 = scan_tree X3 TD (ds_d_max_code X3) ->
  TK_BT RT Σ0 L wsG hsG lbG buf len last lo r me TB TFB_R3 Σ c Q X4 -> TK_R RT Σ0 L wsG hsG lbG buf len last lo r me TFB_R2 Σ c Q X2.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X2 X3 X4 (Rlm0 & Rlm1) RLl RLn RBf2 (Rdm0 & Rdm1) RDl RDn RBf3 E3 E4 K. unfold TK_R. intros F fc. intros until j. intros m TI0.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof CTX as [_ _ _ _ _ BEL' _ _ LV _ _ _ _ BOK RL RLA]. below_openAG BEL'.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (rewrite LVe; apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (rewrite LVe; apply LV; left; reflexivity).
  destruct DR as [DZ ST]. lay_openAG LAY. pose proof (lag_Ss _ _ _ _ _ LAY) as SPs. unfold apart in SPs.
  open_DSTAGs ST.
  assert (SUB1 : sub_fp (Wsc1 L) (tfW L wsG hsG lbG lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (SUB2 : sub_fp (Wsc2 L) (tfW L wsG hsG lbG lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (AM1 : forall m', munch (Wsc1 L) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. exact (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X2 j m TI0 m' (munch_weaken _ _ _ _ SUB1 MU') WM'). }
  pose proof GB as (hB1 & hB2 & hB3 & GBr).
  change (wz TFB_R2) with (wz TFB_SC).
  eapply evt_cut; [eapply (tfb_scan1A RT AF Σ L LAY0 INs INb X2 hB1 hB2 hB3);
    [exact Glt| exact Gbt| exact GBr| apply (lnag_ltd _ LENS)| apply (lnag_btf _ LENS)| exact (deg_mi _ _ _ _ _ _ _ _ _ ENV)| exact AM1| exact Rlm0| exact Rlm1| exact RLn| exact RLl]|].
  intros ms1 (mx1 & mn1 & cnt1 & nl1 & ptr1 & pl1 & y28 & y30 & m1 & -> & MU1 & WM1 & MI1 & Glt1 & Gbt1).
  clear Glt Gbt GBr. rewrite <- E3 in Glt1, Gbt1. tr_groupsAGs MU1.
  pose proof (DST_scanLA m1 X2 (ds_l_max_code X2) X3 E3 GA GB GC GD Gdt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0 GEO SZ Glt1 Gbt1) as ST3.
  clear GA GB GC GD Gdt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS Glt1 Gbt1.
  destruct ST3 as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _ GEO3 SZ3].
  assert (AM2 : forall m', munch (Wsc2 L) m1 m' -> wmono asegs m1 m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X2 j m TI0 m'); [| exact (wmono_trans _ _ _ _ WM1 WM')].
    eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB1 MU1)| exact (munch_weaken _ _ _ _ SUB2 MU')]. }
  pose proof GB as (hC1 & hC2 & hC3 & GBr).
  unfold scAR1.
  eapply evt_cut; [eapply (tfb_scan2A RT AF Σ L LAY0 INs INb X3 hC1 hC2 hC3);
    [exact Gdt| exact Gbt| exact GBr| apply (lnag_dtd _ LENS)| apply (lnag_btf _ LENS)| exact MI1| exact AM2| exact Rdm0| exact Rdm1| exact RDn| exact RDl]|].
  intros ms2 (mx2 & mn2 & cnt2 & nl2 & ptr2 & pl2 & z28 & z30 & m2 & -> & MU2 & WM2 & MI2 & Gdt2 & Gbt2).
  clear Gdt Gbt GBr. rewrite <- E4 in Gdt2, Gbt2. tr_groupsAGs MU2.
  pose proof (DST_scanDA m2 X3 (ds_d_max_code X3) X4 E4 GA GB GC GD Glt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0 GEO3 SZ3 Gdt2 Gbt2) as ST4.
  clear GA GB GC GD Glt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS Gdt2 Gbt2.
  unfold scAR2, SC2_EXIT. zstep. zstep. zstep.
  change (wz (dl_As L + 2952)) with (wz (dl_As L + bt_desc TB)). unfold TFB_R3 in K. eapply K.
  apply (tinvA_silent RT Σ0 L buf len last lo r me AF CTX Σ c X2 j m m2 X4 j TI0).
  - eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB1 MU1)| exact (munch_weaken _ _ _ _ SUB2 MU2)].
  - exact (wmono_trans _ _ _ _ WM1 WM2).
  - exact MI2.
  - exact (stk_wmono' m m2 _ _ (deg_stk _ _ _ _ _ _ _ _ _ ENV) (wmono_trans _ _ _ _ WM1 WM2)).
  - split; [| exact ST4].
    rewrite E4, (k_scan_tree _ _ _ keeps_strm), E3, (k_scan_tree _ _ _ keeps_strm). exact DZ.
  - eapply rw_cells_transport; [eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| cbn [cells_size csize Nat.add disjoint_from]; lia]| exact MU2| exact WM2| cbn [cells_size csize Nat.add disjoint_from]; lia].
Qed.
End STAGE.
