(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA19.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trbtA19.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 6e9b2da59a52ba02e7105df42240e8be *)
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
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_tr_bt16 Asan.P.Z_tr_bt17.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreeModel ubsan_halts.Z.BuildTreeModel
  ubsan_halts.Z.RefBuildTree1 ubsan_halts.Z.GenBitlenModel ubsan_halts.Z.GenCodesModel ubsan_halts.Z.SendModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA9.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA11.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_mid.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_trbtA_pbk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA16.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA17.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA18.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.disjoint_goal ::=
  cbv [disjoint_from fst snd]; simpl_sizes_goal; repeat match goal with |- _ /\ _ => split end; first [exact I | tlia].
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Import Z_tr_bt16 (ncl, ncl_length, ncl_zlength, ncl_nth, upd_comm).
Import Z_tr_bt17 (eqm, eqm_refl, eqm_add, eqm_addc, eqm_mul2, eqm_shl1, eqm_mod64, eqm_uwz, eqm_sx16, eqm_zx16, NC_get, le2_eqm_NC, le2_of_bytes, zseq_16).

Definition NC_ENTRY : Z := (symaddr (Symbols.Asan.s_build_tree + 0x1624)%Z).
Definition NC_DONE : Z := (symaddr (Symbols.Asan.s_build_tree + 0x1850)%Z).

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

Lemma ancl_intro : forall (m : mem) A j0 blc (r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 : word),
  rw_cells asegs m A [CB 2 j0; C2 r1; C2 r2; C2 r3; C2 r4; C2 r5; C2 r6; C2 r7; C2 r8; C2 r9; C2 r10; C2 r11; C2 r12; C2 r13; C2 r14; C2 r15] ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get blc i < 65536) ->
  eqm (bv_unsigned r1) (gcode (arr_get blc) 1) -> eqm (bv_unsigned r2) (gcode (arr_get blc) 2) -> eqm (bv_unsigned r3) (gcode (arr_get blc) 3) ->
  eqm (bv_unsigned r4) (gcode (arr_get blc) 4) -> eqm (bv_unsigned r5) (gcode (arr_get blc) 5) -> eqm (bv_unsigned r6) (gcode (arr_get blc) 6) ->
  eqm (bv_unsigned r7) (gcode (arr_get blc) 7) -> eqm (bv_unsigned r8) (gcode (arr_get blc) 8) -> eqm (bv_unsigned r9) (gcode (arr_get blc) 9) ->
  eqm (bv_unsigned r10) (gcode (arr_get blc) 10) -> eqm (bv_unsigned r11) (gcode (arr_get blc) 11) -> eqm (bv_unsigned r12) (gcode (arr_get blc) 12) ->
  eqm (bv_unsigned r13) (gcode (arr_get blc) 13) -> eqm (bv_unsigned r14) (gcode (arr_get blc) 14) -> eqm (bv_unsigned r15) (gcode (arr_get blc) 15) ->
  exists w0, u8arr asegs m A (u16s (ncl w0 (NC blc))).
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

Lemma zsh_of_sh1 : forall (m : mem) Fr js, Fr mod 64 = 0 -> 0 <= Fr -> rw_cells asegs m (Z.shiftr Fr 3 + SHB) (btF_sh1 js) -> zsh asegs m (Fr + 32) 4.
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

Definition ancR (L : dlay) (T Fr : Z) (x6 x7 x10 x11 x12 : word) (x1 sp x5 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x28 x29 x30 x31 gp tp : word) :=
  mkR x1 sp gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz T) x19 x20 x21 x22 x23 (wz (dl_As L + 2976)) x25 (wz SHB) (wz Fr) x28 x29 x30 x31.

Definition ncA_phase_post (L : dlay) (T Fr : Z) (BC : arr) (js : list byte)
    (x1 sp x5 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x11 x12 w0 m',
    ms' = MS (ancR L T Fr (wz (Z.shiftr Fr 3 + SHB)) (wz (Fr + 32)) x10 x11 x12 x1 sp x5 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x28 x29 x30 x31 gp tp) F (wz NC_DONE) fc None m' (seg_rom asegs)
    /\ munch [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ u8arr asegs m' (Fr + 32) (u16s (ncl w0 (NC BC))) /\ rw_cells asegs m' (Z.shiftr Fr 3 + SHB) (btF_sh1 js) /\ zsh asegs m' (Fr + 32) 4.

Section NC.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma ncA_phase : forall (T Fr mc : Z) (BC : arr) (js junk : list byte) (w32 x6 x7 x10 x11 x12 : word)
    (x1 sp x5 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m (dl_As L + 2976) (u16s (av16 BC 16)) -> rw_cells asegs m (Fr + 32) [CB 32 junk] -> rw_cells asegs m (Z.shiftr Fr 3 + SHB) (btF_sh0 js) ->
  rw_cells asegs m (bv_unsigned x9 + 32) [C8 w32; C8 (wz (Fr + 32)); C8 (wz mc)] -> rw_cells asegs m (bv_unsigned x9 + 56) [C8 (wz (Z.shiftr Fr 3 + SHB)); C8 (wz Fr)] ->
  mem_inv asegs m ->
  (forall m', munch [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m m' -> wmono asegs m m' -> ART RT Σ m') ->
  arr_len BC = 16 -> (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) ->
  0 < Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 -> (symaddr (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x1a80)%Z) <= Z.shiftr Fr 3 + SHB ->
  (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) -> (dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) ->
  (Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 -> Fr + 128 <= bv_unsigned x9 -> Z.shiftr Fr 3 + SHB + 16 <= bv_unsigned x9 ->
  evt asegs (ncA_phase_post L T Fr BC js x1 sp x5 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x28 x29 x30 x31 gp tp F fc m)
      (MS (ancR L T Fr x6 x7 x10 x11 x12 x1 sp x5 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x28 x29 x30 x31 gp tp) F (wz NC_ENTRY) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros BLC NCJ SHF S32 S56 MI AM LBC RBC F0 F64 FH SH0 SEPfs SEPsA SEPfA SP9 SPH SEPf9 SEPs9.
  pose proof (munch_refl [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (RBC 0 ltac:(lia)) as R0. pose proof (RBC 1 ltac:(lia)) as R1. pose proof (RBC 2 ltac:(lia)) as R2. pose proof (RBC 3 ltac:(lia)) as R3.
  pose proof (RBC 4 ltac:(lia)) as R4. pose proof (RBC 5 ltac:(lia)) as R5. pose proof (RBC 6 ltac:(lia)) as R6. pose proof (RBC 7 ltac:(lia)) as R7.
  pose proof (RBC 8 ltac:(lia)) as R8. pose proof (RBC 9 ltac:(lia)) as R9. pose proof (RBC 10 ltac:(lia)) as R10. pose proof (RBC 11 ltac:(lia)) as R11.
  pose proof (RBC 12 ltac:(lia)) as R12. pose proof (RBC 13 ltac:(lia)) as R13. pose proof (RBC 14 ltac:(lia)) as R14.
  apply u16arr_to_cells in BLC. unfold av16 in BLC. rewrite zseq_16 in BLC. cbn [map c2s] in BLC.
  unfold btF_sh0 in SHF. unfold ancR, NC_ENTRY.

  pose proof (conj BLC NCJ) as PK. clear BLC NCJ.
  pose proof (munch_refl [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8)] m) as MUs.

  zstep. sbz. sbz. sbz. sbz.
  destruct PK as [BLC NCJ].
  lazymatch type of MUs with munch ?W ?ma ?mb =>
    apply (rw_cells_transport asegs W ma mb) in BLC; [| exact MUs| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPsA Rs; lia];
    apply (rw_cells_transport asegs W ma mb) in NCJ; [| exact MUs| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPfs F0; lia] end.
  clear MUs.
  match goal with H : rw_cells asegs ?mm (Z.shiftr Fr 3 + SHB) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (conj H I) as SHFp; clear H; pose proof (munch_refl [(Fr + 32, Fr + 64)] mm) as MUn; pose proof (wmono_refl asegs mm) as WMn end.
  hide SEPfs. hide SEPsA.
  destruct SEPfA as [SEPfA|SEPfA].
  all: ck3; sl; zs2; rewrite zx16_small by lia; zstep; zstep; zs2; shl_norm; zstep; zstep.

  all: do 11 (zstep; zstep; sl; zs2; rewrite zx16_small by lia; zstep; zstep; zstep; zs2; shl_norm; zstep).
  all: do 2 (zstep; zstep; sl; zs2; zstep; zstep; zstep; zs2; shl_norm; zstep).

  all: zstep; zstep; sl; zs2; zstep; zs2; shl_norm; zstep.
  all: destruct SHFp as [SHF _].
  all: lazymatch type of MUn with munch ?W ?ma ?mb =>
    apply (rw_cells_transport asegs W ma mb) in SHF; [| exact MUn| exact WMn| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPfs F0; unfold hideP in *; lia] end.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (zsh_of_sh1 mm Fr js F64 ltac:(lia) SHF) as ZS end.
  all: match goal with FRf : rw_cells asegs ?mm (?f + 32) (CB 2 _ :: _) |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (ancl_intro _ _ _ BC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRf RBC ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk)
                ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk)) as [w0 NCA] end.
  all: apply evt_done; unfold ncA_phase_post, ancR, NC_DONE; do 3 eexists; exists w0; eexists;
       split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact NCA|]; split; [exact SHF| exact ZS].
Qed.

Lemma ancl_cb32 : forall (m : mem) A w0 nc, u8arr asegs m A (u16s (ncl w0 nc)) -> rw_cells asegs m A [CB 32 (u16s (ncl w0 nc))].
Proof. intros m A w0 nc H. apply rw_cells_of_u8arr in H. rewrite u16s_length, ncl_length in H. exact H. Qed.

Definition gcsA_post (s : deflate_state) (t : tree_id) (L : dlay) (T N mc Fr : Z) (DL HP : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z) (R : deflate_state) (js : list byte) (w32 : word)
    (x1 sp x8 x9 x19 x20 x21 x22 x23 x25 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x10 x11 x12 x13 x14 x15 x16 x17 FC' junk' m',
    ms' = MS (mkR x1 sp gp tp x5 (wz (Z.shiftr Fr 3 + SHB)) (wz (Fr + 32)) x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz T) x19 x20 x21 x22 x23 (wz (dl_As L + 2976)) x25 (wz SHB) (wz Fr) x28 x29 x30 x31)
             F (wz GC_EXIT) fc None m' (seg_rom asegs)
    /\ munch [(T, T + 4 * N); (Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC' DL N)) /\ rw_cells asegs m' (Fr + 32) [CB 32 junk'] /\ rw_cells asegs m' (Z.shiftr Fr 3 + SHB) (btF_sh1 js)
    /\ rw_cells asegs m' (bv_unsigned x9 + 32) [C8 w32; C8 (wz (Fr + 32)); C8 (wz mc)] /\ rw_cells asegs m' (bv_unsigned x9 + 56) [C8 (wz (Z.shiftr Fr 3 + SHB)); C8 (wz Fr)]
    /\ R = bt_upd s t FC' DL HP HL HM DP BC OL SL MC /\ arr_len FC' = N /\ (forall i, 0 <= i < N -> 0 <= arr_get FC' i < 65536).

Notation WgcsA T N Fr := [(T%Z, (T + 4 * N)%Z); ((Z.shiftr Fr 3 + SHB + 4)%Z, (Z.shiftr Fr 3 + SHB + 8)%Z); ((Fr + 32)%Z, (Fr + 64)%Z)] (only parsing).

Lemma gcsA_phase : forall (s : deflate_state) (t : tree_id) (T N mc Fr : Z) (FC DL HP : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z) (R : deflate_state)
    (js junk : list byte) (w32 x6 x7 x10 x11 x12 : word)
    (x1 sp x5 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u8arr asegs m (dl_As L + 2976) (u16s (av16 BC 16)) -> rw_cells asegs m (Fr + 32) [CB 32 junk] ->
  rw_cells asegs m (Z.shiftr Fr 3 + SHB) (btF_sh0 js) ->
  rw_cells asegs m (bv_unsigned x9 + 32) [C8 w32; C8 (wz (Fr + 32)); C8 (wz mc)] -> rw_cells asegs m (bv_unsigned x9 + 56) [C8 (wz (Z.shiftr Fr 3 + SHB)); C8 (wz Fr)] ->
  mem_inv asegs m ->
  (forall m', munch (WgcsA T N Fr) m m' -> wmono asegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> 0 <= N <= 573 -> arr_len FC = N -> arr_len DL = N ->
  arr_len BC = 16 -> (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) ->
  0 < Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 -> (symaddr (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x1a80)%Z) <= Z.shiftr Fr 3 + SHB ->
  (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) -> (dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) ->
  (Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 -> Fr + 128 <= bv_unsigned x9 -> Z.shiftr Fr 3 + SHB + 16 <= bv_unsigned x9 ->
  -1 <= mc < N -> (forall i, 0 <= i <= mc -> 0 <= arr_get DL i <= 15) ->
  R = gen_codes (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t mc ->
  evt asegs (gcsA_post s t L T N mc Fr DL HP HL HM DP BC OL SL MC R js w32 x1 sp x8 x9 x19 x20 x21 x22 x23 x25 x28 x29 x30 x31 gp tp F fc m)
      (MS (ancR L T Fr x6 x7 x10 x11 x12 x1 sp x5 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x28 x29 x30 x31 gp tp) F (wz NC_ENTRY) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR BLC NCJ SHF S32 S56 MI AM RT1 RT2 RN LFC LDL LBC RBC RFC F0 F64 FH SH0 SEPfs SEPsA SEPfA SP9 SPH SEPf9 SEPs9 Rmc RDL ER.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (av16_zlength BC 16 ltac:(lia)) as L16.
  unfold gen_codes in ER. rewrite bt_bl_count in ER. change (gen_codes_loop1 16 BC (arr_make (MAX_BITS + 1) 0) 0 1) with (NC BC) in ER.
  pose proof (munch_refl (WgcsA T N Fr) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (SUBn : sub_fp [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] (WgcsA T N Fr)) by sub_fp_tac.
  assert (SUBg : sub_fp (WgcA T N Fr) (WgcsA T N Fr)) by sub_fp_tac.

  pose proof (munch_refl [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m) as MUa.
  pose proof (conj ARR I) as ARRp. clear ARR.
  callx (ncA_phase T Fr mc BC js junk w32 x6 x7 x10 x11 x12) drop NCJ SHF.
  1:{ exact BLC. } 1:{ exact NCJ. } 1:{ exact SHF. } 1:{ exact S32. } 1:{ exact S56. } 1:{ exact MI. } 1:{ exact (AM_shift RT Σ _ _ _ _ SUBn MU WM AM). }
  1:{ exact LBC. } 1:{ exact RBC. } 1:{ exact F0. } 1:{ exact F64. } 1:{ exact FH. } 1:{ exact SH0. } 1:{ exact SEPfs. } 1:{ exact SEPsA. } 1:{ exact SEPfA. }
  1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SEPf9. } 1:{ exact SEPs9. }
  destruct ARRp as [ARR _].
  lazymatch type of MUa with munch ?W ?ma ?mb =>
    apply (u8arr_transport asegs W ma mb) in ARR; [| exact MUa| exact WM| cbn [disjoint_from]; clear - LCT SEPsA SEPfA RT1 RT2 RN Rs; lia] end.
  clear MUa.
  unfold ancR. zstep. zstep. br_cases K.
  -
    replace (mc + 1) with 0 in ER by lia. cbn [Z.to_nat] in ER. rewrite loop2_0 in ER.
    apply evt_done. unfold gcsA_post, GC_EXIT. do 9 eexists. exists FC. do 2 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [exact ARR|]. split; [apply ancl_cb32; eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [exact ER|]. split; [exact LFC| exact RFC].
  - zstep. zs2. zstep. zstep. rewrite (Z.mod_small (mc + 1) 4294967296) by lia. zstep. zstep.
    destruct (NC_spec BC RBC) as [LNC _].

    lazymatch goal with H1 : rw_cells asegs ?mm (Z.shiftr Fr 3 + SHB) _, H2 : rw_cells asegs ?mm (bv_unsigned x9 + 32) _, H3 : rw_cells asegs ?mm (bv_unsigned x9 + 56) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (conj H1 (conj H2 H3)) as PK; clear H1 H2 H3; pose proof (munch_refl (WgcA T N Fr) mm) as MUg; pose proof (wmono_refl asegs mm) as WMg end.
    lazymatch goal with HN : u8arr asegs ?mm (Fr + 32) (u16s (ncl ?w0 (NC BC))), HZ : zsh asegs ?mm (Fr + 32) 4 |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      callx (gcA_loop RT AF Σ L LAY INs (Z.to_nat (mc + 1)) s t T N 0 mc Fr w0 FC DL (NC BC) HP HL HM DP BC OL SL MC R mm) drop HN HZ ARR end.
    1:{ exact ARR. } 1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
    1:{ match goal with MUx : munch _ m ?mm, WMx : wmono asegs m ?mm |- _ => exact (AM_shift RT Σ _ _ _ _ SUBg MUx WMx AM) end. }
    1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LNC. }
    1:{ exact F0. } 1:{ exact F64. } 1:{ exact FH. } 1:{ exact SEPfs. } 1:{ exact SEPsA. } 1:{ exact SEPfA. }
    1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact RDL. } 1:{ intros k Hk. apply NC_range; [exact RBC| exact Hk]. } 1:{ exact RFC. }
    1:{ exact ER. }
    destruct PK as (SHF1 & S32' & S56').
    lazymatch type of MUg with munch ?W ?ma ?mb =>
      apply (rw_cells_transport asegs W ma mb) in SHF1; [| exact MUg| exact WMg| cbn [btF_sh1 disjoint_from cells_size csize Nat.add length]; clear - SEPsA SEPfs RT1 RT2 RN F0 Rs; lia];
      apply (rw_cells_transport asegs W ma mb) in S32'; [| exact MUg| exact WMg| cbn [disjoint_from cells_size csize Nat.add length]; clear - SP9 SEPf9 RT1 RT2 RN Rs; lia];
      apply (rw_cells_transport asegs W ma mb) in S56'; [| exact MUg| exact WMg| cbn [disjoint_from cells_size csize Nat.add length]; clear - SP9 SEPf9 RT1 RT2 RN Rs; lia] end.
    clear MUg WMg.
    unfold agcR. apply evt_done. unfold gcsA_post. do 9 eexists.
    match goal with HT : u8arr asegs ?mm T (u16s (avct ?fc' DL N)) |- _ => exists fc' end. do 2 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [eassumption|]. split; [apply ancl_cb32; eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [assumption|]. split; assumption.
Qed.
End NC.
