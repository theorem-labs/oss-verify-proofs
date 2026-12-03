(* W5BD clone (                         ,                       ): W5BR/G/Z_trbtA19.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA19.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA19.v from live:BOBB/Z_trbtA19.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 368be5144a35b8afa0e7ba7128ca850a *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_tr_bt16.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_tr_bt17.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BuildTreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefBuildTree1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.GenBitlenModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.GenCodesModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_trrod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA9.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA11.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_mid.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_trbtA_pbk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA16.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA17.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA18.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.disjoint_goal ::=
  cbv [disjoint_from fst snd]; simpl_sizes_goal; repeat match goal with |- _ /\ _ => split end; first [exact I | tlia].
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.
Import Z_tr_bt16 (ncl, ncl_length, ncl_zlength, ncl_nth, upd_comm).
Import Z_tr_bt17 (eqm, eqm_refl, eqm_add, eqm_addc, eqm_mul2, eqm_shl1, eqm_mod64, eqm_uwz, eqm_sx16, eqm_zx16, NC_get, le2_eqm_NC, le2_of_bytes, zseq_16).

Definition NC_ENTRY : Z := 0x9b744.
Definition NC_DONE : Z := 0x9b93c.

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
  rw_cells bosegs m A [CB 2 j0; C2 r1; C2 r2; C2 r3; C2 r4; C2 r5; C2 r6; C2 r7; C2 r8; C2 r9; C2 r10; C2 r11; C2 r12; C2 r13; C2 r14; C2 r15] ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get blc i < 65536) ->
  eqm (bv_unsigned r1) (gcode (arr_get blc) 1) -> eqm (bv_unsigned r2) (gcode (arr_get blc) 2) -> eqm (bv_unsigned r3) (gcode (arr_get blc) 3) ->
  eqm (bv_unsigned r4) (gcode (arr_get blc) 4) -> eqm (bv_unsigned r5) (gcode (arr_get blc) 5) -> eqm (bv_unsigned r6) (gcode (arr_get blc) 6) ->
  eqm (bv_unsigned r7) (gcode (arr_get blc) 7) -> eqm (bv_unsigned r8) (gcode (arr_get blc) 8) -> eqm (bv_unsigned r9) (gcode (arr_get blc) 9) ->
  eqm (bv_unsigned r10) (gcode (arr_get blc) 10) -> eqm (bv_unsigned r11) (gcode (arr_get blc) 11) -> eqm (bv_unsigned r12) (gcode (arr_get blc) 12) ->
  eqm (bv_unsigned r13) (gcode (arr_get blc) 13) -> eqm (bv_unsigned r14) (gcode (arr_get blc) 14) -> eqm (bv_unsigned r15) (gcode (arr_get blc) 15) ->
  exists w0, u8arr bosegs m A (u16s (ncl w0 (NC blc))).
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

Lemma zsh_of_sh1 : forall (m : mem) Fr js, Fr mod 64 = 0 -> 0 <= Fr -> rw_cells bosegs m (Z.shiftr Fr 3 + SHB) (btF_sh1 js) -> zsh bosegs m (Fr + 32) 4.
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

Lemma ancl_cb32 : forall (m : mem) A w0 nc, u8arr bosegs m A (u16s (ncl w0 nc)) -> rw_cells bosegs m A [CB 32 (u16s (ncl w0 nc))].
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
    (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x11 w0 m',
    ms' = MS (ancR L x10 x11 (wz (Z.shiftr Fr 3 + SHB)) (wz T) (wz mc) (wz (Fr + 32)) x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 gp tp) F (wz NC_DONE) fc None m' (seg_rom bosegs)
    /\ munch [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' (Fr + 32) (u16s (ncl w0 (NC BC))) /\ rw_cells bosegs m' (Z.shiftr Fr 3 + SHB) (btF_sh1 js) /\ zsh bosegs m' (Fr + 32) 4.

Section NC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma ncA_phase : forall (T Fr mc stp : Z) (BC : arr) (js junk j352 : list byte) (x10 x11 x28 x29 x30 x31 : word)
    (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m (dl_As L + 2976) (u16s (av16 BC 16)) -> rw_cells bosegs m (Fr + 32) [CB 32 junk] -> rw_cells bosegs m (Z.shiftr Fr 3 + SHB) (btF_sh0 js) ->
  rw_cells bosegs m (bv_unsigned x9) (btB_slots L T Fr stp mc j352) ->
  mem_inv bosegs m ->
  (forall m', munch [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  arr_len BC = 16 -> (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) ->
  0 < Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 -> 0xc3928 <= Z.shiftr Fr 3 + SHB ->
  (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) -> (dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) ->
  (Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> Fr + 128 <= bv_unsigned x9 -> Z.shiftr Fr 3 + SHB + 16 <= bv_unsigned x9 ->
  evt bosegs (ncA_phase_post L T Fr mc BC js x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 gp tp F fc m)
      (MS (ancR L x10 x11 x28 x29 x30 x31 x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 gp tp) F (wz NC_ENTRY) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros BLC NCJ SHF FRS MI AM LBC RBC F0 F64 FH SH0 SEPfs SEPsA SEPfA SP9 SPH SEPf9 SEPs9.
  pose proof (munch_refl [(Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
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
    apply (rw_cells_transport bosegs W ma mb) in BLC; [| exact MUs| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPsA Rs; lia];
    apply (rw_cells_transport bosegs W ma mb) in NCJ; [| exact MUs| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPfs F0; lia] end.
  clear MUs.
  match goal with H : rw_cells bosegs ?mm (Z.shiftr Fr 3 + SHB) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (conj H I) as SHFp; clear H; pose proof (munch_refl [(Fr + 32, Fr + 64)] mm) as MUn; pose proof (wmono_refl bosegs mm) as WMn end.
  hide SEPfs. hide SEPsA.
  destruct SEPfA as [SEPfA|SEPfA].

  all: zstep; zstep; sl; zs2; rewrite zx16_small by lia; zs2; shl_norm; zstep; zstep.

  all: zstep; zstep; zstep; zstep; sl; zstep; zs2; rewrite zx16_small by lia; zstep; zs2; shl_norm; zstep.

  all: do 10 (zstep; zstep; sl; zstep; zs2; rewrite zx16_small by lia; zstep; zs2; shl_norm; zstep).

  all: do 3 (zstep; zstep; sl; zstep; zs2; zstep; zs2; shl_norm; zstep).
  all: destruct SHFp as [SHF _].
  all: lazymatch type of MUn with munch ?W ?ma ?mb =>
    apply (rw_cells_transport bosegs W ma mb) in SHF; [| exact MUn| exact WMn| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPfs F0; unfold hideP in *; lia] end.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (zsh_of_sh1 mm Fr js F64 ltac:(lia) SHF) as ZS end.
  all: match goal with FRf : rw_cells bosegs ?mm (?f + 32) (CB 2 _ :: _) |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (ancl_intro _ _ _ BC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRf RBC ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk)
                ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk) ltac:(eqmk)) as [w0 NCA] end.
  all: apply evt_done; unfold ncA_phase_post, ancR, NC_DONE; exn_2; exists w0; eexists;
       split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact NCA|]; split; [exact SHF| exact ZS].
Qed.
End NC.
