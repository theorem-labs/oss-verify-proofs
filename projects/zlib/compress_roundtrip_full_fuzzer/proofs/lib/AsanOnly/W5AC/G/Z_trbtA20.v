(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ASan 1.4 (       ,           ,           s3: the build_tree bD_cells family): bD_cells takes 1.4's dsD tail
   (P/Z_drep.dsD_cells: bi_valid, then bi_used h3 + a zero pad, high_water at 5952, slid h4 + a zero pad; the state is
   5968 bytes), so its junk lists are five (h0 .. h4), as         cured ZA_tremit's eD_cells; every binder, exists and
   match over them takes the two new ones. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA20.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trbtA20.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta d582b63e2fabf64b8420580065f035ca *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA10.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA11.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_mid.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_trbtA_pbk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA15.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA16.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA17.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA18.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA19.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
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

Definition GB_MSRET : Z := (symaddr (Symbols.Asan.s_build_tree + 0xff4)%Z).

Definition btB_slots (L : dlay) (Fr dsc mc v128 : Z) (w16 w24 w32 : word) (j160 : list byte) : list cell :=
  [C8 w16; C8 w24; C8 w32; C8 (wz (Fr + 32)); C8 (wz mc); C8 (wz (Z.shiftr Fr 3 + SHB)); C8 (wz Fr); C8 (wz (Z.shiftr (dsc + 8) 3 + SHB)); C8 (wz (dsc + 8));
   C8 (wz (Z.shiftr dsc 3 + SHB)); C8 (wz (Z.shiftr (dsc + 16) 3 + SHB)); C8 (wz (dsc + 16)); C8 (wz Fr); C8 (wz (dl_As L + 2047)); C8 (wz v128); C8 (wz (dl_As L + 2976));
   C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920)); CB 16 j160; C8 (wz Fr)].

Lemma btA_slots_eq : forall L Fr dsc mc w16 w24 w32 j160, btA_slots L Fr dsc mc w16 w24 w32 j160 = btB_slots L Fr dsc mc dsc w16 w24 w32 j160.
Proof. intros. reflexivity. Qed.

Section PB.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Notation Wp1 L x9 := [(dl_As L + 3008, dl_As L + 5308); (bv_unsigned x9 + 16, bv_unsigned x9 + 184)] (only parsing).

Definition gbA_pre1_post (L : dlay) (t : tree_id) (T N HM dsc mc Fr : Z) (HP' : arr) (hh : list byte) (w16 w24 w32 : word) (j160 : list byte)
    (x8 x9 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 m',
    ms' = MS (mkR (wz GB_MSRET) x9 gp tp x5 x6 x7 x8 x9 (wz (dl_As L + 2976)) (wz 0) (wz 32) (wz (dsc + 8)) (wz (XP_A t)) x15 x16 x17
                  (wz T) (wz (sd_extra_base t)) (wz (dl_As L + 5912)) (wz (STP_A t)) (wz (sd_max_length t)) (wz T) (wz (dl_As L + 5304)) (wz mc)
                  (wz SHB) (wz (dl_As L + 3008)) x28 x29 x30 x31) F (wz e_asan_memset) fc None m' (seg_rom asegs)
    /\ munch (Wp1 L x9) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ u32arr asegs m' (dl_As L + 3008) (av32 HP' 573) /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz 1); C4 (wz (HM - 1))]
    /\ rw_cells asegs m' (bv_unsigned x9 + 16) (btB_slots L Fr dsc mc (XP_A t) w16 w24 w32 j160).

Lemma gbA_pre1 : forall (t : tree_id) (T N HM dsc mc Fr node : Z) (HP DP : arr) (hh : list byte) (w16 w24 w32 : word) (j160 : list byte)
    (x1 x5 x8 x9 x10 x14 x16 x17 x19 x21 x22 x23 x25 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> u8arr asegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells asegs m (dl_As L + 5300) [C4 (wz 1); C4 (wz HM)] ->
  rw_cells asegs m dsc [C8 (wz T); C4 (wz mc); CB 4 hh; C8 (wz (SDA_A t))] -> ro_cells asegs m (SDA_A t) (sdA_cells t) ->
  rw_cells asegs m (bv_unsigned x9 + 16) (btA_slots L Fr dsc mc w16 w24 w32 j160) ->
  mem_inv asegs m -> (forall m', munch (Wp1 L x9) m m' -> wmono asegs m m' -> ART RT Σ m') ->
  arr_len HP = 573 -> arr_len DP = 573 -> 1 <= HM <= 571 -> 0 <= arr_get HP 1 < N -> N <= 573 -> -1 <= mc < 2^31 ->
  dsc = dl_As L + bt_desc t -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 -> 0x5fc000 <= Fr -> Fr + 128 <= bv_unsigned x9 ->
  (dl_As L + 5968 <= SDA_A t \/ SDA_A t + 32 <= dl_As L) ->
  evt asegs (gbA_pre1_post L t T N HM dsc mc Fr (arr_set HP (HM - 1) (arr_get HP 1)) hh w16 w24 w32 j160 x8 x9 gp tp F fc m)
      (MS (al4R L T 1 node x1 x9 x5 x8 x9 x10 x14 x16 x17 x19 (wz (dl_As L + 5912)) x21 x22 x23 (wz (dl_As L + 5304)) x25
                (wz (Z.shiftr (dl_As L + 5304) 3 + SHB)) x31 gp tp) F (wz ZA_BT_PARTB) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros HPA DPA GC Gdsc SD SL MI AM LHP LDP RHM Rn1 RN Rmc Edsc RT1 RT2 SP9 SPH F0 SEPf9 SEPsd.
  pose proof (munch_refl (Wp1 L x9) m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (bt_desc_facts t) as (Rdsc & Rd8). pose proof (SDA_A_range t) as RSDA. pose proof (STP_A_range t) as RSTP. pose proof (XP_A_range t) as RXP.
  pose proof (sd_ml_range t) as RML. pose proof (RefBuildTree1.elems_range t) as RE.
  pose proof (shz_or_sdesc RT AF Σ t) as ORsd.
  pose proof (av32_zlength HP 573 ltac:(lia)) as L32. pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  pose proof (u32arr_read asegs m _ (av32 HP 573) 1 _ (wa (dl_As L + 3012)) HPA (av32_nth HP 573 1 ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RD1.
  unfold sdA_cells in SD. rewrite btA_slots_eq in SL. unfold btB_slots in SL. unfold al4R, ZA_BT_PARTB.
  zstep. sl. zstep. zs2. zstep. sl.
  zs2. zstep. zs2. shl_norm. zstep.
  zstep. zstep. reg_as (dl_As L + 3008 + HM * 4 + -4) (dl_As L + 3008 + 4 * (HM - 1)). ck3. sl.
  h32_store HPA HP 573 (dl_As L + 3008) (HM - 1) (arr_get HP 1) ltac:(reflexivity).
  zstep. zstep. if_true.
  zstep. zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. if_true.
  zstep. zstep. ck3. zstep. if_true.
  zstep. ck3. zstep. if_true.
  zs2. zstep. ck3. zstep. zstep. sl. zstep.
  zstep. ck3. zs2. sl. zs2.
  zstep. zstep. zstep. zstep.
  reg_as (HM + -1) (HM - 1).
  apply evt_done. unfold gbA_pre1_post, GB_MSRET, btB_slots.
  do 11 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact HPA|]. split; [eassumption| eassumption].
Qed.

Definition gbA_pre2_post (L : dlay) (t : tree_id) (T N HM mc Fr : Z) (FC DL' : arr) (w16 w24 w32 : word) (j160 : list byte) (dsc : Z)
    (x8 x9 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x7 x11 x12 x13 x28 x29 x30 x31 m',
    ms' = MS (agbR L T HM 0 (sd_extra_base t) mc (sd_max_length t) (STP_A t) (XP_A t) Fr x9 x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp) F (wz GB_HEAD) fc None m' (seg_rom asegs)
    /\ munch [(T, T + 4 * N)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC DL' N)) /\ rw_cells asegs m' (bv_unsigned x9 + 16) (btB_slots L Fr dsc mc (XP_A t) w16 w24 w32 j160).

Lemma gbA_pre2 : forall (t : tree_id) (T N HM dsc mc Fr n1 : Z) (FC DL HP : arr) (w16 w24 w32 : word) (j160 : list byte)
    (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> rw_cells asegs m (dl_As L + 5300) [C4 (wz 1); C4 (wz (HM - 1))] ->
  rw_cells asegs m (bv_unsigned x9 + 16) (btB_slots L Fr dsc mc (XP_A t) w16 w24 w32 j160) ->
  mem_inv asegs m -> (forall m', munch [(T, T + 4 * N)] m m' -> wmono asegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 ->
  1 <= HM <= 571 -> n1 = arr_get HP (HM - 1) -> 0 <= n1 < N -> -1 <= mc < 2^31 ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 ->
  evt asegs (gbA_pre2_post L t T N HM mc Fr FC (arr_set DL n1 (wrap16 0)) w16 w24 w32 j160 dsc x8 x9 gp tp F fc m)
      (MS (mkR x1 x9 gp tp x5 x6 x7 x8 x9 (wz (dl_As L + 2976)) x11 x12 x13 x14 x15 x16 x17
               (wz T) (wz (sd_extra_base t)) (wz (dl_As L + 5912)) (wz (STP_A t)) (wz (sd_max_length t)) (wz T) (wz (dl_As L + 5304)) (wz mc)
               (wz SHB) (wz (dl_As L + 3008)) x28 x29 x30 x31) F (wz GB_MSRET) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR HPA GC SL MI AM RT1 RT2 RN LFC LDL LHP RHM En1 Rn1 Rmc SP9 SPH.
  pose proof (munch_refl [(T, T + 4 * N)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (sd_ml_range t) as RML. pose proof (RefBuildTree1.elems_range t) as RE. pose proof (STP_A_range t) as RSTP. pose proof (XP_A_range t) as RXP.
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (av32_zlength HP 573 ltac:(lia)) as L32.
  pose proof (u32arr_read asegs m _ (av32 HP 573) (HM - 1) _ (wa (dl_As L + 3008 + (HM - 1) * 4)) HPA (av32_nth HP 573 (HM - 1) ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDh.
  rewrite <- En1 in RDh.
  unfold btB_slots in SL. unfold GB_MSRET.
  zs2. zs2. shl_norm. zstep. reg_as (dl_As L + 3008 + (HM + -1) * 4) (dl_As L + 3008 + (HM - 1) * 4). ck3. sl.
  zs2. zs2. shl_norm. zstep. zstep. ck3. zstep. zstep. if_false.
  ct_store_dl ARR FC DL N T n1 (wrap16 0) ltac:(reflexivity).
  zs2. zstep. zstep. zstep. zstep. br_cases K; [exfalso; lia|].
  zstep. zstep. zstep. zs2. zstep. zs2. zs2. shl_norm. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  reg_as (HM + -1 + 2) (HM + 1). reg_as ((HM + -1) * 4 + (dl_As L + 2976) + 36) (dl_As L + 3008 + 4 * HM).
  apply evt_done. unfold gbA_pre2_post, agbR, GB_HEAD, btB_slots. do 9 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR| eassumption].
Qed.

Definition gb_tail (t : tree_id) (mc : Z) (R1 : deflate_state * Z) : deflate_state :=
  let (X10, ovf) := R1 in
  if ovf =? 0 then X10
  else gen_bitlen_loop3 (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 X10 (sd_max_length t) ovf) t mc (sd_max_length t) HEAP_SIZE.
Lemma gb_tail_0 : forall t mc X, gb_tail t mc (X, 0) = X.
Proof. intros. reflexivity. Qed.
Lemma gb_tail_nz : forall t mc X ovf, ovf <> 0 ->
  gb_tail t mc (X, ovf) = gen_bitlen_loop3 (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 X (sd_max_length t) ovf) t mc (sd_max_length t) 573.
Proof. intros t mc X ovf H. unfold gb_tail. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.
Lemma gen_bitlen_flat : forall s t FC DL HP HL hm DP BC OL SL mc,
  gen_bitlen (bt_upd s t FC DL HP HL hm DP BC OL SL mc) t
  = gb_tail t mc (gen_bitlen_loop1 573 (bt_upd s t FC (arr_set DL (arr_get HP hm) (wrap16 0)) HP HL hm DP (arr_fill BC 0 16 0) OL SL mc) t mc
                    (sd_extra_base t) (sd_max_length t) (hm + 1) 0).
Proof.
  intros. unfold gen_bitlen, gb_tail. rewrite bt_max_code, bt_bl_count, bt_set_bl_count, bt_heap_max, bt_heap_get, bt_set_Len, bt_heap_max.
  change (MAX_BITS + 1) with 16.
  destruct (gen_bitlen_loop1 573 _ t mc _ _ (hm + 1) 0) as [X10 ovf]. reflexivity.
Qed.

Definition gbA_main_post (L : dlay) (s : deflate_state) (t : tree_id) (T N hm mc Fr : Z) (FC HP : arr) (HL : Z) (DP : arr) (R : deflate_state) (v120 : Z)
    (sp x8 x9 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x28 x29 x30 x31 : word) DL' BC' OL' SL' g0 g1 g2 g3 g4 m',
    ms' = MS (mkR x1 sp gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz T) x19 x20 x21 x22 x23 (wz (dl_As L + 2976)) x25 (wz SHB) (wz Fr) x28 x29 x30 x31)
             F (wz GC_ENTRY) fc None m' (seg_rom asegs)
    /\ munch (Wgb L T N) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC DL' N)) /\ u8arr asegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ rw_cells asegs m' (dl_As L + 5881) (bD_cells L s OL' SL' g0 g1 g2 g3 g4)
    /\ rw_cells asegs m' (bv_unsigned x9 + 144) [C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))] /\ rw_cells asegs m' (bv_unsigned x9 + 120) [C8 (wz (dl_As L + 2047)); C8 (wz v120)]
    /\ R = bt_upd s t FC DL' HP HL hm DP BC' OL' SL' mc
    /\ arr_len DL' = N /\ arr_len BC' = 16 /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC' i < 65536) /\ (forall i, 0 <= i < N -> 0 <= arr_get DL' i < 65536)
    /\ 0 <= OL' < 2^64 /\ 0 <= SL' < 2^64.

Lemma gbA_main : forall (s : deflate_state) (t : tree_id) (T N hm mc Fr OL SL v120 : Z) (FC DL HP : arr) (HL : Z) (DP BC : arr) (h0 h1 h2 h3 h4 : list byte)
    (R1 : deflate_state * Z) (R : deflate_state)
    (sp x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> u8arr asegs m (dl_As L + 2976) (u16s (av16 BC 16)) ->
  rw_cells asegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  rw_cells asegs m (bv_unsigned x9 + 144) [C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))] -> rw_cells asegs m (bv_unsigned x9 + 120) [C8 (wz (dl_As L + 2047)); C8 (wz v120)] ->
  mem_inv asegs m -> (forall m', munch (Wgb L T N) m m' -> wmono asegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N = tsize t -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 -> arr_len BC = 16 ->
  0 <= hm <= 570 -> -1 <= mc < sd_elems t -> (forall k, hm + 1 <= k < 573 -> 0 <= arr_get HP k < N) ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) ->
  (forall i, 0 <= i < N -> 0 <= arr_get DL i < 65536) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> 0 <= OL < 2^64 -> 0 <= SL < 2^64 ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 ->
  R1 = gen_bitlen_loop1 573 (bt_upd s t FC DL HP HL hm DP BC OL SL mc) t mc (sd_extra_base t) (sd_max_length t) (hm + 1) 0 ->
  gb1_ok t mc 573 (bt_upd s t FC DL HP HL hm DP BC OL SL mc) (hm + 1) 0 ->
  (forall X10 ovf, R1 = (X10, ovf) -> ovf <> 0 ->
     gb2_ok (sd_max_length t) 573 X10 ovf /\ gb3_ok t mc (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 X10 (sd_max_length t) ovf) (sd_max_length t) 573) ->
  R = gb_tail t mc R1 ->
  evt asegs (gbA_main_post L s t T N hm mc Fr FC HP HL DP R v120 sp x8 x9 gp tp F fc m)
      (MS (agbR L T (hm + 1) 0 (sd_extra_base t) mc (sd_max_length t) (STP_A t) (XP_A t) Fr sp x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp) F (wz GB_HEAD) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR HPA BLC GD S144 S120 MI AM RT1 RT2 EN LFC LDL LHP LBC Rhm Rmc RHP RBC RDL RFC ROL RSL SP9 SPH ER1 OK1 OK23 ER.
  pose proof (munch_refl (Wgb L T N) m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  assert (RE : sd_extra_base t <= 257 /\ 0 <= sd_extra_base t /\ 19 <= sd_elems t <= 286 /\ 7 <= sd_max_length t <= 15 /\ N = 2 * sd_elems t + 1)
    by (subst N; destruct t; cbn [sd_extra_base sd_elems sd_max_length tsize]; unfold LITERALS, L_CODES, D_CODES, BL_CODES, MAX_BITS, MAX_BL_BITS; lia).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (av32_zlength HP 573 ltac:(lia)) as L32. pose proof (av16_zlength BC 16 ltac:(lia)) as L16.
  pose proof (bt_sub_fp_refl (Wgb L T N)) as SUBr.
  assert (SUB2 : sub_fp (Wg2 L) (Wgb L T N)) by sub_fp_tac.
  assert (SUB3 : sub_fp (Wg3 L T N) (Wgb L T N)) by sub_fp_tac.
  assert (SUB0 : sub_fp [] (Wgb L T N)) by (intros xx Hxx; exact I).
  unfold bD_cells in GD.
  callx (gbA_loop RT AF Σ L LAY INs 573 s t T N (hm + 1) 0 mc (STP_A t) (XP_A t) Fr OL SL FC DL HP HL hm DP BC h0 h1 h2 h3 h4 R1 m) drop ARR BLC GD.
  1:{ exact ARR. } 1:{ exact HPA. } 1:{ exact BLC. } 1:{ unfold bD_cells; exact GD. } 1:{ exact S144. } 1:{ exact MI. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM. }
  1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact EN. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LHP. } 1:{ exact LBC. }
  1:{ exact (xbits_viewA_of RT AF Σ t). } 1:{ exact (stree_viewnA_of RT AF Σ t). }
  1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact Rmc. } 1:{ exact RHP. } 1:{ exact RBC. } 1:{ exact RDL. } 1:{ exact RFC. } 1:{ exact ROL. } 1:{ exact RSL. }
  1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact ER1. } 1:{ exact OK1. }
  match goal with H : R1 = (bt_upd _ _ _ ?dl' _ _ _ _ ?bc' ?ol' ?sl' _, ?ovf') |- _ => rename H into ER1'; clear ER1 end.
  unfold agbR, GB_EXIT. zstep. br_cases K.
  -
    lazymatch type of ER1' with R1 = (?X, ?o) => rewrite ER1' in ER; replace o with 0 in ER by lia; rewrite gb_tail_0 in ER end.
    apply evt_done. unfold gbA_main_post, GC_ENTRY. do 22 eexists.
    match goal with HT : u8arr asegs ?mm T (u16s (avct FC ?dl' N)), HB : u8arr asegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)),
                     HG : rw_cells asegs ?mm (dl_As L + 5881) (bD_cells L s ?ol' ?sl' ?g0 ?g1 ?g2 ?g3 ?g4) |- _ =>
      exists dl', bc', ol', sl', g0, g1, g2, g3, g4; eexists;
      split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact HT|]; split; [exact HB|]; split; [exact HG|];
      split; [eassumption|]; split; [eassumption|]; split; [exact ER|] end.
    repeat (split; [assumption|]). assumption.
  -
    lazymatch type of ER1' with R1 = (?X, ?o) => destruct (OK23 X o ER1' ltac:(lia)) as [OK2 OK3]; rewrite ER1' in ER; rewrite (gb_tail_nz t mc X o) in ER by lia end.
    unfold GL2_SETUP.
    lazymatch type of ER1' with R1 = (?X, ?o) => name_term R2 ER2 (gen_bitlen_loop2 573 X (sd_max_length t) o) end.
    match goal with HB : u8arr asegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)), HT : u8arr asegs ?mm T (u16s (avct FC ?dl' N)) |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (av16_zlength bc' 16 ltac:(lia)) as L16'; pose proof (avct_zlength FC dl' N ltac:(lia)) as LCT' end.
    reg_as (dl_As L + 5300) (dl_As L + 3008 + 4 * 573). reg_as 574 (573 + 1).
    lazymatch type of ER1' with R1 = (_, ?o) =>
      callx (gl2A_setup L LAY T o (sd_extra_base t) mc (sd_max_length t) (STP_A t) (XP_A t) Fr) drop SUB0 end.
    1:{ eassumption. } 1:{ eassumption. } 1:{ lia. } 1:{ exact SP9. } 1:{ exact SPH. }
    lazymatch type of ER1' with R1 = (bt_upd _ _ _ ?dl' _ _ _ _ ?bc' ?ol' ?sl' _, ?o) =>
    lazymatch goal with HB : u8arr asegs ?mm (dl_As L + 2976) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      callx (gl2A_loop RT AF Σ L LAY INs 573 s t T o mc (sd_max_length t) (STP_A t) (XP_A t) Fr FC dl' HP HL hm DP bc' ol' sl' R2 mm) drop HB end end.
    1:{ eassumption. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
    1:{ match goal with MUx : munch _ m ?mm, WMx : wmono asegs m ?mm |- _ => exact (AM_shift RT Σ _ _ _ _ SUB2 MUx WMx AM) end. }
    1:{ assumption. } 1:{ assumption. } 1:{ reflexivity. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact ER2. } 1:{ exact OK2. }
    match goal with H : R2 = bt_upd _ _ _ _ _ _ _ _ _ _ _ _ |- _ => rewrite H in ER, OK3; clear H ER2 end.
    match goal with HB : u8arr asegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)) |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (av16_zlength bc' 16 ltac:(lia)) as L16'' end.
    lazymatch type of ER1' with R1 = (_, ?o) =>
      callx (g3A_setup L LAY T _ mc (sd_max_length t) (STP_A t) (XP_A t) Fr v120) drop SUB2 end.
    1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ lia. } 1:{ exact SP9. } 1:{ exact SPH. }
    lazymatch type of ER1' with R1 = (bt_upd _ _ _ ?dl' _ _ _ _ _ ?ol' ?sl' _, _) =>
    lazymatch goal with HB : u8arr asegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)), HG : rw_cells asegs ?mm' (dl_As L + 5881) (bD_cells L s _ _ ?g0 ?g1 ?g2 ?g3 ?g4),
      HT : u8arr asegs ?mm'' T _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      callx (g3A_loop RT AF Σ L LAY INs (Z.to_nat (sd_max_length t)) s t T N (sd_max_length t) 573 mc ol' sl' (STP_A t) (XP_A t) Fr FC dl' HP HL hm DP bc' g0 g1 g2 g3 g4 R mm) drop HT HG end end.
    1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
    1:{ match goal with MUx : munch _ m ?mm, WMx : wmono asegs m ?mm |- _ => exact (AM_shift RT Σ _ _ _ _ SUB3 MUx WMx AM) end. }
    1:{ exact RT1. } 1:{ exact RT2. } 1:{ lia. } 1:{ exact LFC. } 1:{ assumption. } 1:{ exact LHP. } 1:{ assumption. }
    1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ assumption. } 1:{ assumption. } 1:{ exact RFC. } 1:{ assumption. } 1:{ exact ER. } 1:{ exact OK3. }
    unfold ag3oR. apply evt_done. unfold gbA_main_post. do 22 eexists.
    match goal with HT : u8arr asegs ?mm T (u16s (avct FC ?dl'' N)), HB : u8arr asegs ?mm (dl_As L + 2976) (u16s (av16 ?bc'' 16)),
                     HG : rw_cells asegs ?mm (dl_As L + 5881) (bD_cells L s ?ol'' ?sl'' ?g0 ?g1 ?g2 ?g3 ?g4) |- _ =>
      exists dl'', bc'', ol'', sl'', g0, g1, g2, g3, g4; eexists;
      split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact HT|]; split; [exact HB|]; split; [exact HG|];
      split; [eassumption|]; split; [eassumption|]; split; [assumption|] end.
    repeat (split; [assumption|]). all: lia.
Qed.

Lemma blc_zero_range : forall BC i, arr_len BC = 16 -> 0 <= i < 16 -> 0 <= arr_get (arr_fill BC 0 16 0) i < 65536.
Proof.
  intros BC i LBC Hi. rewrite arr_get_fill. unfold arr_inb. rewrite LBC.
  replace ((0 <=? i) && (i <? 0 + Z.max 0 16) && ((0 <=? i) && (i <? 16))) with true; [lia|].
  symmetry. rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
Qed.

Lemma btB_slots_split : forall (m : mem) A Fr dsc mc v128 w16 w24 w32 j160,
  rw_cells asegs m A (btB_slots L Fr dsc mc v128 w16 w24 w32 j160) ->
  rw_cells asegs m A [C8 w16; C8 w24] /\ rw_cells asegs m (A + 16) [C8 w32; C8 (wz (Fr + 32)); C8 (wz mc)] /\ rw_cells asegs m (A + 40) [C8 (wz (Z.shiftr Fr 3 + SHB)); C8 (wz Fr)]
  /\ rw_cells asegs m (A + 56) [C8 (wz (Z.shiftr (dsc + 8) 3 + SHB)); C8 (wz (dsc + 8)); C8 (wz (Z.shiftr dsc 3 + SHB)); C8 (wz (Z.shiftr (dsc + 16) 3 + SHB)); C8 (wz (dsc + 16)); C8 (wz Fr)]
  /\ rw_cells asegs m (A + 104) [C8 (wz (dl_As L + 2047)); C8 (wz v128)] /\ rw_cells asegs m (A + 120) [C8 (wz (dl_As L + 2976))]
  /\ rw_cells asegs m (A + 128) [C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))] /\ rw_cells asegs m (A + 144) [CB 16 j160; C8 (wz Fr)].
Proof.
  intros until j160. intros H. unfold btB_slots in H.
  Ltac tk H A k l r P := pose proof (proj1 (rw_cells_app _ A l r) H) as [P H']; clear H; cbn [app cells_size csize Nat.add] in H'; rename H' into H.
  lazymatch type of H with rw_cells _ _ _ (?a :: ?b :: ?rest) => pose proof (proj1 (rw_cells_app m A [a; b] rest) H) as [P1 H1] end. clear H. cbn [app cells_size csize Nat.add] in H1.
  lazymatch type of H1 with rw_cells _ _ ?B (?a :: ?b :: ?c :: ?rest) => pose proof (proj1 (rw_cells_app m B [a; b; c] rest) H1) as [P2 H2] end. clear H1. cbn [app cells_size csize Nat.add] in H2.
  lazymatch type of H2 with rw_cells _ _ ?B (?a :: ?b :: ?rest) => pose proof (proj1 (rw_cells_app m B [a; b] rest) H2) as [P3 H3] end. clear H2. cbn [app cells_size csize Nat.add] in H3.
  lazymatch type of H3 with rw_cells _ _ ?B (?a :: ?b :: ?c :: ?d :: ?e :: ?f :: ?rest) => pose proof (proj1 (rw_cells_app m B [a; b; c; d; e; f] rest) H3) as [P4 H4] end. clear H3. cbn [app cells_size csize Nat.add] in H4.
  lazymatch type of H4 with rw_cells _ _ ?B (?a :: ?b :: ?rest) => pose proof (proj1 (rw_cells_app m B [a; b] rest) H4) as [P5 H5] end. clear H4. cbn [app cells_size csize Nat.add] in H5.
  lazymatch type of H5 with rw_cells _ _ ?B (?a :: ?rest) => pose proof (proj1 (rw_cells_app m B [a] rest) H5) as [P6 H6] end. clear H5. cbn [app cells_size csize Nat.add] in H6.
  lazymatch type of H6 with rw_cells _ _ ?B (?a :: ?b :: ?rest) => pose proof (proj1 (rw_cells_app m B [a; b] rest) H6) as [P7 H7] end. clear H6. cbn [app cells_size csize Nat.add] in H7.
  replace (A + 16 + 24) with (A + 40) in P3 by lia. replace (A + 16 + 24 + 16) with (A + 56) in P4 by lia. replace (A + 16 + 24 + 16 + 48) with (A + 104) in P5 by lia.
  replace (A + 16 + 24 + 16 + 48 + 16) with (A + 120) in P6 by lia. replace (A + 16 + 24 + 16 + 48 + 16 + 8) with (A + 128) in P7 by lia.
  replace (A + 16 + 24 + 16 + 48 + 16 + 8 + 16) with (A + 144) in H7 by lia.
  repeat (split; [assumption|]). exact H7.
Qed.

Lemma btB_slots_join : forall (m : mem) A Fr dsc mc v128 w16 w24 w32 j160,
  rw_cells asegs m A [C8 w16; C8 w24] -> rw_cells asegs m (A + 16) [C8 w32; C8 (wz (Fr + 32)); C8 (wz mc)] -> rw_cells asegs m (A + 40) [C8 (wz (Z.shiftr Fr 3 + SHB)); C8 (wz Fr)] ->
  rw_cells asegs m (A + 56) [C8 (wz (Z.shiftr (dsc + 8) 3 + SHB)); C8 (wz (dsc + 8)); C8 (wz (Z.shiftr dsc 3 + SHB)); C8 (wz (Z.shiftr (dsc + 16) 3 + SHB)); C8 (wz (dsc + 16)); C8 (wz Fr)] ->
  rw_cells asegs m (A + 104) [C8 (wz (dl_As L + 2047)); C8 (wz v128)] -> rw_cells asegs m (A + 120) [C8 (wz (dl_As L + 2976))] ->
  rw_cells asegs m (A + 128) [C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))] -> rw_cells asegs m (A + 144) [CB 16 j160; C8 (wz Fr)] ->
  rw_cells asegs m A (btB_slots L Fr dsc mc v128 w16 w24 w32 j160).
Proof.
  intros until j160. intros P1 P2 P3 P4 P5 P6 P7 P8. unfold btB_slots.
  Ltac jn P Q B := apply (proj2 (rw_cells_app _ _ _ _)); split; [exact P| cbn [app cells_size csize Nat.add]].
  apply (proj2 (rw_cells_app m A [C8 w16; C8 w24] _)). split; [exact P1|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia.
  apply (proj2 (rw_cells_app m _ [C8 w32; C8 (wz (Fr + 32)); C8 (wz mc)] _)). split; [exact P2|]. cbn [cells_size csize Nat.add]. replace (A + 16 + Z.of_nat 24) with (A + 40) by lia.
  apply (proj2 (rw_cells_app m _ [C8 (wz (Z.shiftr Fr 3 + SHB)); C8 (wz Fr)] _)). split; [exact P3|]. cbn [cells_size csize Nat.add]. replace (A + 40 + Z.of_nat 16) with (A + 56) by lia.
  apply (proj2 (rw_cells_app m _ [C8 (wz (Z.shiftr (dsc + 8) 3 + SHB)); C8 (wz (dsc + 8)); C8 (wz (Z.shiftr dsc 3 + SHB)); C8 (wz (Z.shiftr (dsc + 16) 3 + SHB)); C8 (wz (dsc + 16)); C8 (wz Fr)] _)).
  split; [exact P4|]. cbn [cells_size csize Nat.add]. replace (A + 56 + Z.of_nat 48) with (A + 104) by lia.
  apply (proj2 (rw_cells_app m _ [C8 (wz (dl_As L + 2047)); C8 (wz v128)] _)). split; [exact P5|]. cbn [cells_size csize Nat.add]. replace (A + 104 + Z.of_nat 16) with (A + 120) by lia.
  apply (proj2 (rw_cells_app m _ [C8 (wz (dl_As L + 2976))] _)). split; [exact P6|]. cbn [cells_size csize Nat.add]. replace (A + 120 + Z.of_nat 8) with (A + 128) by lia.
  apply (proj2 (rw_cells_app m _ [C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))] _)). split; [exact P7|]. cbn [cells_size csize Nat.add]. replace (A + 128 + Z.of_nat 16) with (A + 144) by lia.
  exact P8.
Qed.

Notation WgcsA T N Fr := [(T%Z, (T + 4 * N)%Z); ((Z.shiftr Fr 3 + SHB + 4)%Z, (Z.shiftr Fr 3 + SHB + 8)%Z); ((Fr + 32)%Z, (Fr + 64)%Z)] (only parsing).
Notation WpB2 L T N Fr := [(T%Z, (T + 4 * N)%Z); (dl_As L + 2976, dl_As L + 3008); (dl_As L + 5881, dl_As L + 5968);
                           ((Z.shiftr Fr 3 + SHB + 4)%Z, (Z.shiftr Fr 3 + SHB + 8)%Z); ((Fr + 32)%Z, (Fr + 64)%Z)] (only parsing).

Definition bt_partB2A_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HM dsc mc Fr : Z) (HP7 DP : arr) (R : deflate_state) (js : list byte)
    (w16 w24 w32 : word) (j160 : list byte) (x8 x9 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x28 x29 x30 x31 : word) FC' DL' BC' OL' SL' g0 g1 g2 g3 g4 junk' m',
    ms' = MS (mkR x1 x9 gp tp x5 (wz (Z.shiftr Fr 3 + SHB)) (wz (Fr + 32)) x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz T) x19 x20 x21 x22 x23 (wz (dl_As L + 2976)) x25 (wz SHB) (wz Fr) x28 x29 x30 x31)
             F (wz GC_EXIT) fc None m' (seg_rom asegs)
    /\ munch (WpB2 L T N Fr) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC' DL' N)) /\ u32arr asegs m' (dl_As L + 3008) (av32 HP7 573) /\ u8arr asegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz 1); C4 (wz (HM - 1))] /\ rw_cells asegs m' (dl_As L + 5881) (bD_cells L s OL' SL' g0 g1 g2 g3 g4)
    /\ rw_cells asegs m' (bv_unsigned x9 + 16) (btB_slots L Fr dsc mc (XP_A t) w16 w24 w32 j160)
    /\ rw_cells asegs m' (Fr + 32) [CB 32 junk'] /\ rw_cells asegs m' (Z.shiftr Fr 3 + SHB) (btF_sh1 js)
    /\ R = bt_upd s t FC' DL' HP7 1 (HM - 1) DP BC' OL' SL' mc /\ arr_len FC' = N /\ arr_len DL' = N /\ arr_len BC' = 16.

Lemma bt_partB2A : forall (s : deflate_state) (t : tree_id) (T N HM dsc mc Fr OL SL : Z) (FC DL HP DP BC : arr) (h0 h1 h2 h3 h4 js junk : list byte)
    (w16 w24 w32 : word) (j160 : list byte) (R : deflate_state)
    (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  let HP7 := arr_set HP (HM - 1) (arr_get HP 1) in
  let X7 := bt_upd s t FC DL HP7 1 (HM - 1) DP BC OL SL mc in
  let X9 := bt_upd s t FC (arr_set DL (arr_get HP 1) (wrap16 0)) HP7 1 (HM - 1) DP (arr_fill BC 0 16 0) OL SL mc in
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP7 573) -> u8arr asegs m (dl_As L + 2976) (u16s (av16 (arr_fill BC 0 16 0) 16)) ->
  rw_cells asegs m (dl_As L + 5300) [C4 (wz 1); C4 (wz (HM - 1))] -> rw_cells asegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  rw_cells asegs m (bv_unsigned x9 + 16) (btB_slots L Fr dsc mc (XP_A t) w16 w24 w32 j160) ->
  rw_cells asegs m (Fr + 32) [CB 32 junk] -> rw_cells asegs m (Z.shiftr Fr 3 + SHB) (btF_sh0 js) ->
  mem_inv asegs m -> (forall m', munch (WpB2 L T N Fr) m m' -> wmono asegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N = tsize t -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 -> arr_len BC = 16 ->
  1 <= HM <= 571 -> 0 <= arr_get HP 1 < N -> -1 <= mc < sd_elems t ->
  (forall k, HM - 1 + 1 <= k < 573 -> 0 <= arr_get HP7 k < N) ->
  (forall i, 0 <= i < N -> 0 <= arr_get DL i < 65536) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> 0 <= OL < 2^64 -> 0 <= SL < 2^64 ->
  0x5fc000 <= Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 -> (symaddr (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x1a80)%Z) <= Z.shiftr Fr 3 + SHB ->
  (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) -> (dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) ->
  (Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 -> Fr + 128 <= bv_unsigned x9 -> Z.shiftr Fr 3 + SHB + 16 <= bv_unsigned x9 ->
  gb1_ok t mc 573 X9 (HM - 1 + 1) 0 ->
  (forall X10 ovf, gen_bitlen_loop1 573 X9 t mc (sd_extra_base t) (sd_max_length t) (HM - 1 + 1) 0 = (X10, ovf) -> ovf <> 0 ->
     gb2_ok (sd_max_length t) 573 X10 ovf /\ gb3_ok t mc (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 X10 (sd_max_length t) ovf) (sd_max_length t) 573) ->
  (forall i, 0 <= i <= mc -> 0 <= Len (gen_bitlen X7 t) t i <= 15) ->
  R = gen_codes (gen_bitlen X7 t) t mc ->
  evt asegs (bt_partB2A_post L s t T N HM dsc mc Fr HP7 DP R js w16 w24 w32 j160 x8 x9 gp tp F fc m)
      (MS (mkR x1 x9 gp tp x5 x6 x7 x8 x9 (wz (dl_As L + 2976)) x11 x12 x13 x14 x15 x16 x17
               (wz T) (wz (sd_extra_base t)) (wz (dl_As L + 5912)) (wz (STP_A t)) (wz (sd_max_length t)) (wz T) (wz (dl_As L + 5304)) (wz mc)
               (wz SHB) (wz (dl_As L + 3008)) x28 x29 x30 x31) F (wz GB_MSRET) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros HP7 X7 X9 ARR HPA BLC GC GD SLT NCJ SHF MI AM RT1 RT2 EN LFC LDL LHP LBC RHM Rh1 Rmc RHP RDL RFC ROL RSL F0 F64 FH SH0 SEPfs SEPsA SEPfA SP9 SPH SEPf9 SEPs9
    OK1 OK23 LEN ER. subst X7 X9.
  pose proof (munch_refl (WpB2 L T N Fr) m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  assert (RE : sd_extra_base t <= 257 /\ 0 <= sd_extra_base t /\ 19 <= sd_elems t <= 286 /\ 7 <= sd_max_length t <= 15 /\ N = 2 * sd_elems t + 1)
    by (subst N; destruct t; cbn [sd_extra_base sd_elems sd_max_length tsize]; unfold LITERALS, L_CODES, D_CODES, BL_CODES, MAX_BITS, MAX_BL_BITS; lia).
  assert (LHP7 : arr_len HP7 = 573) by (subst HP7; rewrite arr_len_set; exact LHP).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (av32_zlength HP7 573 ltac:(lia)) as L32. pose proof (av16_zlength (arr_fill BC 0 16 0) 16 ltac:(lia)) as L16.

  rewrite (gen_bitlen_flat s t FC DL HP7 1 (HM - 1) DP BC OL SL mc) in ER, LEN.
  assert (EH1 : arr_get HP7 (HM - 1) = arr_get HP 1) by (subst HP7; apply arr_get_set_same; lia). rewrite EH1 in ER, LEN.
  name_term R1 ER1 (gen_bitlen_loop1 573 (bt_upd s t FC (arr_set DL (arr_get HP 1) (wrap16 0)) HP7 1 (HM - 1) DP (arr_fill BC 0 16 0) OL SL mc) t mc
                       (sd_extra_base t) (sd_max_length t) (HM - 1 + 1) 0).
  name_term RB ERB (gb_tail t mc R1).
  assert (SUBp2 : sub_fp [(T, T + 4 * N)] (WpB2 L T N Fr)) by sub_fp_tac.
  assert (SUBm : sub_fp (Wgb L T N) (WpB2 L T N Fr)) by sub_fp_tac.
  assert (SUBg : sub_fp (WgcsA T N Fr) (WpB2 L T N Fr)) by sub_fp_tac.
  hide SEPfs. hide SEPsA. hide SEPfA.
  unfold bD_cells in GD. unfold btF_sh0 in SHF.

  pose proof (conj NCJ SHF) as PKF. clear NCJ SHF. pose proof (munch_refl (Wgb L T N) m) as MUf.
  callx (gbA_pre2 t T N HM dsc mc Fr (arr_get HP 1) FC DL HP7 w16 w24 w32 j160) drop ARR SLT.
  1:{ exact ARR. } 1:{ exact HPA. } 1:{ exact GC. } 1:{ exact SLT. } 1:{ exact MI. } 1:{ exact (AM_shift RT Σ _ _ _ _ SUBp2 MU WM AM). }
  1:{ exact RT1. } 1:{ exact RT2. } 1:{ qlia. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LHP7. }
  1:{ exact RHM. } 1:{ symmetry; exact EH1. } 1:{ exact Rh1. } 1:{ qlia. } 1:{ exact SP9. } 1:{ exact SPH. }
  match goal with H : rw_cells asegs ?mm (bv_unsigned x9 + 16) (btB_slots _ _ _ _ _ _ _ _ _) |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (btB_slots_split mm _ _ _ _ _ _ _ _ _ H) as (Q16 & Q32 & Q56 & Q72 & Q120 & Q136 & Q144 & Q160); clear H end.
  replace (bv_unsigned x9 + 16 + 16) with (bv_unsigned x9 + 32) in Q32 by lia. replace (bv_unsigned x9 + 16 + 40) with (bv_unsigned x9 + 56) in Q56 by lia.
  replace (bv_unsigned x9 + 16 + 56) with (bv_unsigned x9 + 72) in Q72 by lia. replace (bv_unsigned x9 + 16 + 104) with (bv_unsigned x9 + 120) in Q120 by lia.
  replace (bv_unsigned x9 + 16 + 120) with (bv_unsigned x9 + 136) in Q136 by lia. replace (bv_unsigned x9 + 16 + 128) with (bv_unsigned x9 + 144) in Q144 by lia.
  replace (bv_unsigned x9 + 16 + 144) with (bv_unsigned x9 + 160) in Q160 by lia.
  pose proof (avct_zlength FC (arr_set DL (arr_get HP 1) (wrap16 0)) N ltac:(qlia)) as LCT'.
  unfold agbR. reg_as HM (HM - 1 + 1). reg_as (dl_As L + 3008 + 4 * HM) (dl_As L + 3008 + 4 * (HM - 1 + 1)). reg_as (HM + 1) (HM - 1 + 1 + 1).
  lazymatch goal with HT : u8arr asegs ?mm T _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    callx (gbA_main s t T N (HM - 1) mc Fr OL SL (XP_A t) FC (arr_set DL (arr_get HP 1) (wrap16 0)) HP7 1 DP (arr_fill BC 0 16 0) h0 h1 h2 h3 h4 R1 RB) drop HT BLC GD Q144 Q120 end.
  1:{ eassumption. } 1:{ eassumption. } 1:{ exact BLC. } 1:{ unfold bD_cells; exact GD. } 1:{ exact Q144. } 1:{ exact Q120. } 1:{ eassumption. }
  1:{ match goal with MUx : munch _ m ?mm, WMx : wmono asegs m ?mm |- _ => exact (AM_shift RT Σ _ _ _ _ SUBm MUx WMx AM) end. }
  1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact EN. } 1:{ exact LFC. } 1:{ rewrite arr_len_set; exact LDL. } 1:{ exact LHP7. } 1:{ rewrite arr_len_fill; exact LBC. }
  1:{ qlia. } 1:{ exact Rmc. } 1:{ exact RHP. } 1:{ intros i Hi; apply blc_zero_range; [exact LBC| exact Hi]. }
  1:{ apply arr_set_range16; exact RDL. } 1:{ exact RFC. } 1:{ exact ROL. } 1:{ exact RSL. } 1:{ exact SP9. } 1:{ exact SPH. }
  1:{ exact ER1. } 1:{ exact OK1. } 1:{ exact OK23. } 1:{ exact ERB. }
  match goal with H : RB = bt_upd _ _ _ ?dl' _ _ _ _ ?bc' _ _ _ |- _ => rewrite H in ER, LEN; clear H ERB;
    pose proof (avct_zlength FC dl' N ltac:(qlia)) as LCT''; pose proof (av16_zlength bc' 16 ltac:(qlia)) as L16'' end.
  match goal with HG : rw_cells asegs _ (dl_As L + 5881) (bD_cells _ _ _ _ _ _ _ _ _) |- _ => unfold bD_cells in HG end.
  destruct PKF as [NCJ SHF].
  lazymatch type of MUf with munch ?W ?ma ?mb =>
    apply (rw_cells_transport asegs W ma mb) in NCJ; [| exact MUf| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPfA RT1 RT2 RE Rs; unfold hideP in *; lia];
    apply (rw_cells_transport asegs W ma mb) in SHF; [| exact MUf| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPsA RT1 RT2 RE Rs; unfold hideP in *; lia] end.
  clear MUf.

  lazymatch goal with HB : u8arr asegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)), HG : rw_cells asegs ?mm (dl_As L + 5881) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (av16_zlength bc' 16 ltac:(qlia)) as L16g;
    pose proof (conj HPA (conj GC (conj HG HB))) as PKS; clear HPA GC HG; pose proof (munch_refl (WgcsA T N Fr) mm) as MUg; pose proof (wmono_refl asegs mm) as WMg end.
  lazymatch goal with HT : u8arr asegs ?mm T (u16s (avct FC ?dl' N)), HN : rw_cells asegs ?mm (Fr + 32) _, HS : rw_cells asegs ?mm (Z.shiftr Fr 3 + SHB) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
  lazymatch type of PKS with _ /\ _ /\ _ /\ u8arr asegs _ _ (u16s (av16 ?bc' 16)) =>
  lazymatch type of ER with R = gen_codes (bt_upd _ _ _ _ _ _ _ _ _ ?ol' ?sl' _) _ _ =>
    callx (gcsA_phase RT AF Σ L LAY INs s t T N mc Fr FC dl' HP7 1 (HM - 1) DP bc' ol' sl' mc R js junk w32) drop HT HN HS end end end.
  1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ unfold btF_sh0; eassumption. } 1:{ exact Q32. } 1:{ exact Q56. } 1:{ eassumption. }
  1:{ match goal with MUx : munch _ m ?mm, WMx : wmono asegs m ?mm |- _ => exact (AM_shift RT Σ _ _ _ _ SUBg MUx WMx AM) end. }
  1:{ exact RT1. } 1:{ exact RT2. } 1:{ qlia. } 1:{ exact LFC. } 1:{ assumption. } 1:{ assumption. } 1:{ assumption. } 1:{ exact RFC. }
  1:{ qlia. } 1:{ exact F64. } 1:{ exact FH. } 1:{ exact SH0. } 1:{ exact SEPfs. } 1:{ exact SEPsA. } 1:{ exact SEPfA. }
  1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SEPf9. } 1:{ exact SEPs9. } 1:{ qlia. }
  1:{ intros i Hi. specialize (LEN i Hi). rewrite bt_Len in LEN. exact LEN. } 1:{ exact ER. }
  destruct PKS as (HPA & GC & GD2 & BLC2).
  lazymatch type of MUg with munch ?W ?ma ?mb =>
    apply (u32arr_transport asegs W ma mb) in HPA; [| exact MUg| exact WMg| cbn [disjoint_from]; clear - L32 SEPfA SEPsA RT1 RT2 RE Rs F0; unfold hideP in *; lia];
    apply (rw_cells_transport asegs W ma mb) in GC; [| exact MUg| exact WMg| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPfA SEPsA RT1 RT2 RE Rs F0; unfold hideP in *; lia];
    apply (rw_cells_transport asegs W ma mb) in GD2; [| exact MUg| exact WMg| cbn [disjoint_from cells_size csize Nat.add length]; clear - SEPfA SEPsA RT1 RT2 RE Rs F0; unfold hideP in *; lia];
    apply (u8arr_transport asegs W ma mb) in BLC2; [| exact MUg| exact WMg| cbn [disjoint_from]; clear - L16g SEPfA SEPsA RT1 RT2 RE Rs F0; unfold hideP in *; lia] end.
  clear MUg WMg.

  match goal with H1 : rw_cells asegs ?mm (bv_unsigned x9 + 16) _, H2 : rw_cells asegs ?mm (bv_unsigned x9 + 32) _, H3 : rw_cells asegs ?mm (bv_unsigned x9 + 56) _,
                   H4 : rw_cells asegs ?mm (bv_unsigned x9 + 72) _, H5 : rw_cells asegs ?mm (bv_unsigned x9 + 120) _, H6 : rw_cells asegs ?mm (bv_unsigned x9 + 136) _,
                   H7 : rw_cells asegs ?mm (bv_unsigned x9 + 144) _, H8 : rw_cells asegs ?mm (bv_unsigned x9 + 160) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (btB_slots_join mm (bv_unsigned x9 + 16) Fr dsc mc (XP_A t) w16 w24 w32 j160 H1
                  ltac:(replace (bv_unsigned x9 + 16 + 16) with (bv_unsigned x9 + 32) by lia; exact H2)
                  ltac:(replace (bv_unsigned x9 + 16 + 40) with (bv_unsigned x9 + 56) by lia; exact H3)
                  ltac:(replace (bv_unsigned x9 + 16 + 56) with (bv_unsigned x9 + 72) by lia; exact H4)
                  ltac:(replace (bv_unsigned x9 + 16 + 104) with (bv_unsigned x9 + 120) by lia; exact H5)
                  ltac:(replace (bv_unsigned x9 + 16 + 120) with (bv_unsigned x9 + 136) by lia; exact H6)
                  ltac:(replace (bv_unsigned x9 + 16 + 128) with (bv_unsigned x9 + 144) by lia; exact H7)
                  ltac:(replace (bv_unsigned x9 + 16 + 144) with (bv_unsigned x9 + 160) by lia; exact H8)) as SLJ;
    clear H1 H2 H3 H4 H5 H6 H7 H8 end.
  apply evt_done. unfold bt_partB2A_post. do 20 eexists.
  match goal with HT : u8arr asegs ?mm T (u16s (avct ?fc' ?dl' N)), HB : u8arr asegs ?mm (dl_As L + 2976) (u16s (av16 ?bc' 16)),
                   HG : rw_cells asegs ?mm (dl_As L + 5881) [CB 7 ?g0; _; _; _; _; CB 4 ?g1; _; _; _; _; _; CB 2 ?g2; _; CB 4 ?g3; _; _; CB 4 ?g4; _], HN : rw_cells asegs ?mm (Fr + 32) [CB 32 ?jk],
                   E : R = bt_upd _ _ _ _ _ _ _ _ _ ?ol' ?sl' _ |- _ =>
    exists fc', dl', bc', ol', sl', g0, g1, g2, g3, g4, jk; eexists;
    split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact HT|]; split; [eassumption|]; split; [exact HB|];
    split; [eassumption|]; split; [unfold bD_cells; exact HG|]; split; [exact SLJ|]; split; [exact HN|]; split; [eassumption|]; split; [exact E|] end.
  repeat (split; [first [assumption | rewrite arr_len_set; assumption]|]). assumption.
Qed.
End PB.
