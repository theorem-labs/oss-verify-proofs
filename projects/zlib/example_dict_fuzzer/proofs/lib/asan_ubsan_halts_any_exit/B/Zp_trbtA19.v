(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zp_tr_bt16 Zp_tr_bt17.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 GenBitlenModel GenCodesModel SendModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Zp_dimgA ZAp_trkit ZA_trrod ZAp_tremit Zp_trcbA1 Zp_trcbA4 Zp_trbtA_iface Zp_trbtA1 Zp_trbtA2 Zp_trbtA7 Zp_trbtA9 Zp_trbtA11 Zp_trbtA_mid Z_trbtA_pbk Zp_trbtA14 Zp_trbtA16 Zp_trbtA17 Zp_trbtA18 Zp_bkit Zp_bkit2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep ZGp_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_bt segs m m' MU WM.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.StoreFast.disjoint_goal ::=
  cbv [disjoint_from fst snd]; simpl_sizes_goal; repeat match goal with |- _ /\ _ => split end; first [exact I | tlia].
Local Ltac solve_load ::= first [ solve_load_base_lean | solve_load_image | solve_load_shzo | solve_load_base ].
Ltac shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.
Import Zp_tr_bt16 (ncl, ncl_length, ncl_zlength, ncl_nth, upd_comm).
Import Zp_tr_bt17 (eqm, eqm_refl, eqm_add, eqm_addc, eqm_mul2, eqm_shl1, eqm_mod64, eqm_uwz, eqm_sx16, eqm_zx16, NC_get, le2_eqm_NC, le2_of_bytes, zseq_16).

Definition NC_ENTRY : Z := 0x99ecc.
Definition NC_DONE : Z := 0x9a0c4.

Lemma eqm_swrap16 : forall a a', eqm a a' -> eqm (bv_swrap 16 a) a'.
Proof. unfold eqm. intros a a' H. rewrite (swrap_mod 16 a 16) by (cbn; lia). exact H. Qed.
Ltac eqm_go := first
  [ apply eqm_refl
  | apply eqm_mod64; eqm_go
  | apply eqm_shl1; eqm_go
  | apply eqm_mul2; eqm_go
  | apply eqm_sx16; eqm_go
  | apply eqm_zx16; eqm_go
  | apply eqm_swrap16; eqm_go
  | apply eqm_uwz; eqm_go
  | apply eqm_add; eqm_go
  | apply eqm_addc; eqm_go ].
Ltac eqmk := cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm_go.
Lemma eqm_base : forall f, eqm (f 0 * 2) (gcode f 1).
Proof. intros f. cbn [gcode]. apply eqm_mul2, eqm_refl. Qed.
Lemma eqm_step : forall f k X y, eqm X (gcode f k) -> f (Z.of_nat k) = y -> eqm ((X + y) * 2) (gcode f (S k)).
Proof. intros f k X y H <-. rewrite gcode_S. apply eqm_mul2. apply eqm_addc; [exact H| apply eqm_refl]. Qed.
Ltac hc_pf f t :=
  lazymatch t with
  | Z.mul (Z.add ?X ?y) 2 => let p := hc_pf f X in constr:(eqm_step f _ X y p eq_refl)
  | Z.mul _ 2 => constr:(eqm_base f)
  end.
Ltac nth_c2 l k := lazymatch k with O => lazymatch l with C2 ?r :: _ => r end | S ?k' => lazymatch l with _ :: ?t => nth_c2 t k' end end.
Ltac nc_eq BC k E :=
  lazymatch goal with FRf : rw_cells bsegs ?mm (_ + 32) (CB 2 _ :: _) |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of FRf with rw_cells _ _ _ ?l =>
      let r := nth_c2 l k in
      assert (E : eqm (bv_unsigned r) (gcode (arr_get BC) k))
        by first [ lazymatch r with wz ?t => let p := hc_pf (arr_get BC) t in exact (eqm_uwz _ _ p) end
                 | abstract eqmk ] end end.

Lemma ancl_intro : forall (m : mem) A j0 blc (r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 : word),
  rw_cells bsegs m A [CB 2 j0; C2 r1; C2 r2; C2 r3; C2 r4; C2 r5; C2 r6; C2 r7; C2 r8; C2 r9; C2 r10; C2 r11; C2 r12; C2 r13; C2 r14; C2 r15] ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get blc i < 65536) ->
  eqm (bv_unsigned r1) (gcode (arr_get blc) 1) -> eqm (bv_unsigned r2) (gcode (arr_get blc) 2) -> eqm (bv_unsigned r3) (gcode (arr_get blc) 3) ->
  eqm (bv_unsigned r4) (gcode (arr_get blc) 4) -> eqm (bv_unsigned r5) (gcode (arr_get blc) 5) -> eqm (bv_unsigned r6) (gcode (arr_get blc) 6) ->
  eqm (bv_unsigned r7) (gcode (arr_get blc) 7) -> eqm (bv_unsigned r8) (gcode (arr_get blc) 8) -> eqm (bv_unsigned r9) (gcode (arr_get blc) 9) ->
  eqm (bv_unsigned r10) (gcode (arr_get blc) 10) -> eqm (bv_unsigned r11) (gcode (arr_get blc) 11) -> eqm (bv_unsigned r12) (gcode (arr_get blc) 12) ->
  eqm (bv_unsigned r13) (gcode (arr_get blc) 13) -> eqm (bv_unsigned r14) (gcode (arr_get blc) 14) -> eqm (bv_unsigned r15) (gcode (arr_get blc) 15) ->
  exists w0, u8arr bsegs m A (u16s (ncl w0 (NC blc))).
Proof.
  intros until r15. intros FR RB E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15.
  destruct FR as [[WF BY] WR]. cbn [cells_wf cell_wf] in WF. destruct WF as [Lj _].
  destruct (le2_of_bytes j0 Lj) as [w0 Ew]. exists w0.
  cbn [cells_bytes cbytes app] in BY. cbn [cells_size csize Nat.add] in WR.
  unfold ncl, av16. rewrite zseq_16. cbn [map upd u16s].
  rewrite Ew.
  rewrite <- (le2_eqm_NC blc r1 1 RB ltac:(lia) E1), <- (le2_eqm_NC blc r2 2 RB ltac:(lia) E2), <- (le2_eqm_NC blc r3 3 RB ltac:(lia) E3),
          <- (le2_eqm_NC blc r4 4 RB ltac:(lia) E4), <- (le2_eqm_NC blc r5 5 RB ltac:(lia) E5), <- (le2_eqm_NC blc r6 6 RB ltac:(lia) E6),
          <- (le2_eqm_NC blc r7 7 RB ltac:(lia) E7), <- (le2_eqm_NC blc r8 8 RB ltac:(lia) E8), <- (le2_eqm_NC blc r9 9 RB ltac:(lia) E9),
          <- (le2_eqm_NC blc r10 10 RB ltac:(lia) E10), <- (le2_eqm_NC blc r11 11 RB ltac:(lia) E11), <- (le2_eqm_NC blc r12 12 RB ltac:(lia) E12),
          <- (le2_eqm_NC blc r13 13 RB ltac:(lia) E13), <- (le2_eqm_NC blc r14 14 RB ltac:(lia) E14), <- (le2_eqm_NC blc r15 15 RB ltac:(lia) E15).
  split.
  - destruct j0 as [|x [|y [|z l]]]; try discriminate. cbn [app] in BY |- *. exact BY.
  - rewrite !length_app, !length_le2, Lj. cbn [Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. exact WR.
Qed.

Definition btF_sh1 (js : list byte) : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); CB 4 js].

Lemma zsh_of_sh1 : forall (m : mem) Fr js, Fr mod 64 = 0 -> 0 <= Fr -> rw_cells bsegs m (Z.shiftr Fr 3 + SHB) (btF_sh1 js) -> zsh bsegs m (Fr + 32) 4.
Proof.
  intros m Fr js F64 F0 H. unfold zsh.
  replace (shad (Fr + 32)) with (Z.shiftr Fr 3 + SHB + Z.of_nat (cells_size [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15))]))
    by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; cbn [cells_size csize Nat.add]; Z.div_mod_to_equations; lia).
  unfold btF_sh1 in H.
  lazymatch type of H with rw_cells _ _ ?A (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?rest) =>
    pose proof (proj1 (rw_cells_app m A [c0; c1; c2; c3] (c4 :: c5 :: c6 :: c7 :: rest)) H) as [_ H2];
    pose proof (proj1 (rw_cells_app m _ [c4; c5; c6; c7] rest) H2) as [H3 _] end.
  destruct H3 as [[_ BY] _]. cbn [cells_bytes cbytes app] in BY. exact BY.
Qed.

Lemma ancl_cb32 : forall (m : mem) A w0 nc, u8arr bsegs m A (u16s (ncl w0 nc)) -> rw_cells bsegs m A [CB 32 (u16s (ncl w0 nc))].
Proof. intros m A w0 nc H. apply rw_cells_of_u8arr in H. rewrite u16s_length, ncl_length in H. exact H. Qed.

Definition shl (a : Z) : Z := Z.shiftr a 3 + SHB.
Definition btB_slots (L : dlay) (T Fr stp mc : Z) (j352 : list byte) : list cell :=
  let B := dl_As L + 2976 in
  [C8 (wz (Z.land (dl_As L + 5304) 7 + 3));
   C8 (wz (shl (B + 28))); C8 (wz (shl (B + 26))); C8 (wz (shl (B + 24))); C8 (wz (B + 28)); C8 (wz (shl (B + 22))); C8 (wz (B + 26)); C8 (wz (shl (B + 20))); C8 (wz (B + 24));
   C8 (wz (shl (B + 18))); C8 (wz (B + 22)); C8 (wz (shl (B + 16))); C8 (wz (B + 20)); C8 (wz (shl (B + 14))); C8 (wz (B + 18)); C8 (wz (shl (B + 12))); C8 (wz (B + 16));
   C8 (wz (shl (B + 10))); C8 (wz (B + 14)); C8 (wz (shl (B + 8))); C8 (wz (Fr + 32)); C8 (wz mc); C8 (wz Fr); C8 (wz (shl Fr)); C8 (wz (B + 12)); C8 (wz (shl (B + 6)));
   C8 (wz B); C8 (wz (B + 10)); C8 (wz (shl (B + 4))); C8 (wz (B + 8)); C8 (wz Fr); C8 (wz (shl (B + 2))); C8 (wz 0); C8 (wz (B + 6)); C8 (wz (ONES - T)); C8 (wz (shl B));
   C8 (wz (dl_As L + 5912)); C8 (wz (B + 4)); C8 (wz T); C8 (wz (dl_As L + 5304)); C8 (wz (B + 2)); C8 (wz (ONES - (dl_As L + 3008))); C8 (wz stp); C8 (wz (shl (dl_As L + 5304)));
   CB 16 j352; C8 (wz Fr)].

Definition ancR (L : dlay) (x10 x11 x28 x29 x30 x31 : word) (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 gp tp : word) :=
  mkR x1 x9 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (dl_As L + 2976)) x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31.

Definition ncA_phase_post (L : dlay) (T Fr mc : Z) (BC : arr) (js : list byte)
    (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x11 w0 m',
    ms' = MS (ancR L x10 x11 (wz (Z.shiftr Fr 3 + SHB)) (wz T) (wz mc) (wz (Fr + 32)) x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 gp tp) F (wz NC_DONE) fc None m' (seg_rom bsegs)
    /\ munch [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ u8arr bsegs m' (Fr + 32) (u16s (ncl w0 (NC BC))) /\ rw_cells bsegs m' (Z.shiftr Fr 3 + SHB) (btF_sh1 js) /\ zsh bsegs m' (Fr + 32) 4.

Section NC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma ncA_phase : forall (T Fr mc stp : Z) (BC : arr) (js junk j352 : list byte) (x10 x11 x28 x29 x30 x31 : word)
    (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr bsegs m (dl_As L + 2976) (u16s (av16 BC 16)) -> rw_cells bsegs m (Fr + 32) [CB 32 junk] -> rw_cells bsegs m (Z.shiftr Fr 3 + SHB) (btF_sh0 js) ->
  rw_cells bsegs m (bv_unsigned x9) (btB_slots L T Fr stp mc j352) ->
  mem_inv bsegs m ->
  (forall m', munch [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m m' -> wmono bsegs m m' -> ART RT Σ m') ->
  arr_len BC = 16 -> (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) ->
  0 < Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 -> 0xc1000 <= Z.shiftr Fr 3 + SHB ->
  (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) -> (dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) ->
  (Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> Fr + 128 <= bv_unsigned x9 -> Z.shiftr Fr 3 + SHB + 16 <= bv_unsigned x9 ->
  evt bsegs (ncA_phase_post L T Fr mc BC js x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 gp tp F fc m)
      (MS (ancR L x10 x11 x28 x29 x30 x31 x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 gp tp) F (wz NC_ENTRY) fc None m (seg_rom bsegs)).
Proof using AF INs LAY.
  intros until m. intros BLC NCJ SHF FRS MI AM LBC RBC F0 F64 FH SH0 SEPfs SEPsA SEPfA SP9 SPH SEPf9 SEPs9.
  pose proof (munch_refl [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (RBC 0 ltac:(lia)) as R0. pose proof (RBC 1 ltac:(lia)) as R1. pose proof (RBC 2 ltac:(lia)) as R2. pose proof (RBC 3 ltac:(lia)) as R3.
  pose proof (RBC 4 ltac:(lia)) as R4. pose proof (RBC 5 ltac:(lia)) as R5. pose proof (RBC 6 ltac:(lia)) as R6. pose proof (RBC 7 ltac:(lia)) as R7.
  pose proof (RBC 8 ltac:(lia)) as R8. pose proof (RBC 9 ltac:(lia)) as R9. pose proof (RBC 10 ltac:(lia)) as R10. pose proof (RBC 11 ltac:(lia)) as R11.
  pose proof (RBC 12 ltac:(lia)) as R12. pose proof (RBC 13 ltac:(lia)) as R13. pose proof (RBC 14 ltac:(lia)) as R14.
  apply u16arr_to_cells in BLC. unfold av16 in BLC. rewrite zseq_16 in BLC. cbn [map c2s] in BLC.
  unfold btF_sh0 in SHF. unfold btB_slots, shl in FRS. cbv zeta in FRS. unfold ancR, NC_ENTRY.
  pose proof (conj BLC NCJ) as PK. clear BLC NCJ.
  pose proof (munch_refl [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8)] m) as MUs.

  zstep. sbz. sbz. sbz. sbz.
  destruct PK as [BLC NCJ].
  lazymatch type of MUs with munch ?W ?ma ?mb =>
    apply (rw_cells_transport bsegs W ma mb) in BLC; [| exact MUs| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPsA Rs; lia];
    apply (rw_cells_transport bsegs W ma mb) in NCJ; [| exact MUs| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPfs F0; lia] end.
  clear MUs.
  match goal with H : rw_cells bsegs ?mm (Z.shiftr Fr 3 + SHB) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (conj H I) as SHFp; clear H; pose proof (munch_refl [(Fr + 32, Fr + 64)] mm) as MUn; pose proof (wmono_refl bsegs mm) as WMn end.
  hide SEPfs. hide SEPsA.
  all: zstep; zstep; sl; zs2; rewrite zx16_small by lia; zs2; shl_norm; zstep; zstep.

  all: zstep; zstep; zstep; zstep; sl; zstep; zs2; rewrite zx16_small by lia; zstep; zs2; shl_norm; zstep.

  all: do 2 (zstep; zstep; sl; zstep; zs2; rewrite zx16_small by lia; zstep; zs2; shl_norm; zstep). all: do 2 (zstep; zstep; sl; zstep; zs2; rewrite zx16_small by lia; zstep; zs2; shl_norm; zstep). all: do 2 (zstep; zstep; sl; zstep; zs2; rewrite zx16_small by lia; zstep; zs2; shl_norm; zstep). all: do 2 (zstep; zstep; sl; zstep; zs2; rewrite zx16_small by lia; zstep; zs2; shl_norm; zstep). all: do 2 (zstep; zstep; sl; zstep; zs2; rewrite zx16_small by lia; zstep; zs2; shl_norm; zstep).

  all: do 1 (zstep; zstep; sl; zstep; zs2; zstep; zs2; shl_norm; zstep). all: do 1 (zstep; zstep; sl; zstep; zs2; zstep; zs2; shl_norm; zstep). all: do 1 (zstep; zstep; sl; zstep; zs2; zstep; zs2; shl_norm; zstep).
  all: destruct SHFp as [SHF _].
  all: lazymatch type of MUn with munch ?W ?ma ?mb =>
    apply (rw_cells_transport bsegs W ma mb) in SHF; [| exact MUn| exact WMn| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPfs F0; unfold hideP in *; lia] end.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (zsh_of_sh1 mm Fr js F64 ltac:(lia) SHF) as ZS end.
  nc_eq BC 1%nat E1. nc_eq BC 2%nat E2. nc_eq BC 3%nat E3. nc_eq BC 4%nat E4. nc_eq BC 5%nat E5.
  nc_eq BC 6%nat E6. nc_eq BC 7%nat E7. nc_eq BC 8%nat E8. nc_eq BC 9%nat E9. nc_eq BC 10%nat E10.
  nc_eq BC 11%nat E11. nc_eq BC 12%nat E12. nc_eq BC 13%nat E13. nc_eq BC 14%nat E14. nc_eq BC 15%nat E15.
  match goal with FRf : rw_cells bsegs ?mm (?f + 32) (CB 2 _ :: _) |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (ancl_intro _ _ _ BC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRf RBC E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15) as [w0 NCA] end.
  all: apply evt_done; unfold ncA_phase_post, ancR, NC_DONE; do 2 eexists; exists w0; eexists;
       split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact NCA|]; split; [exact SHF| exact ZS].
Qed.
End NC.
