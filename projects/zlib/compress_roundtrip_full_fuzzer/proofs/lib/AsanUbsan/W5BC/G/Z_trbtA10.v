(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA10.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA10.v from live:BOBB/Z_trbtA10.v, source md5                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.TreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.BuildTreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefBuildTree1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefBuildTree3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trcbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trcbA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.

Section GLUE.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Definition g216_slots (Fr dsc : Z) : list cell :=
  [C8 (wz (Z.shiftr dsc 3 + SHB)); C8 (wz (Z.shiftr (dsc + 16) 3 + SHB)); C8 (wz (dsc + 16)); C8 (wz Fr); C8 (wz dsc)].

Lemma bt_glue23 : forall (T HL stp mc dsc mcd sda Fr : Z) (hh j160 j192 j200 j296 : list byte)
    (x5 x6 x7 x8 x9 x10 x12 x14 x15 x16 x17 x18 x19 x22 x24 x25 x26 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells bosegs m (bv_unsigned x9 + 160) [CB 8 j160] -> rw_cells bosegs m (bv_unsigned x9 + 192) [CB 8 j192; CB 8 j200] ->
  rw_cells bosegs m (bv_unsigned x9 + 216) (g216_slots Fr dsc) -> rw_cells bosegs m (bv_unsigned x9 + 280) (bt2_slotsP L T j296) ->
  rw_cells bosegs m dsc [C8 (wz T); C4 (wz mcd); CB 4 hh; C8 (wz sda)] ->
  mem_inv bosegs m -> (forall m', munch [(dsc + 8, dsc + 12); (bv_unsigned x9 + 160, bv_unsigned x9 + 168); (bv_unsigned x9 + 192, bv_unsigned x9 + 208)] m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  dl_As L + 2904 <= dsc -> dsc + 24 <= dl_As L + 2976 -> dsc mod 8 = 0 -> dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> bv_unsigned x9 mod 8 = 0 ->
  0 < Fr -> Fr + 128 <= 2^47 -> 0 <= HL < 2^31 -> -1 <= mc < 2^31 ->
  evt bosegs (fun ms' => exists x12' x14' x16' x17' m',
      ms' = MS (al3R L T (Z.shiftr HL 1) x5 x6 x7 x8 x9 (wz HL) x12' (wz (dsc + 8)) x14' x15 x16' x17' x18 (wz (dl_As L + 2047)) (wz (dl_As L + 2976)) (wz mc) x24 x25 x26 x28 x29 x30 x31 gp tp)
               F (wz BT_L3) fc None m' (seg_rom bosegs)
      /\ munch [(dsc + 8, dsc + 12); (bv_unsigned x9 + 160, bv_unsigned x9 + 168); (bv_unsigned x9 + 192, bv_unsigned x9 + 208)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
      /\ rw_cells bosegs m' (bv_unsigned x9 + 160) [C8 (wz (Fr + 32))]
      /\ rw_cells bosegs m' (bv_unsigned x9 + 192) [C8 (wz (Z.shiftr (dsc + 8) 3 + SHB)); C8 (wz (dsc + 8))]
      /\ rw_cells bosegs m' dsc [C8 (wz T); C4 (wz mc); CB 4 hh; C8 (wz sda)])
    (MS (mkR (wz T) x9 gp tp x5 x6 x7 x8 x9 x10 (wz HL) x12 (wz stp) x14 x15 x16 x17 x18 x19 (wz (dl_As L + 2047)) (wz (dl_As L + 5300)) x22 (wz mc) x24 x25 x26
             (wz SHB) x28 x29 x30 x31) F (wz BT_L2J) fc None m (seg_rom bosegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros S160 S192 S216 S280 DSC MI AM D1 D2 D8 SP9 SPH SP8 F1 F2 RHL Rmc. unfold BT_L2J, g216_slots, bt2_slotsP in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (munch_refl [(dsc + 8, dsc + 12); (bv_unsigned x9 + 160, bv_unsigned x9 + 168); (bv_unsigned x9 + 192, bv_unsigned x9 + 208)] m) as MU. pose proof (wmono_refl bosegs m) as WM.

  zstep. zstep. zstep. zstep. zs.
  zstep. gTi.
  zstep. reg_as (dl_As L + 2047 + 929) (dl_As L + 2976).
  zstep. zstep. zs. zs. zs.
  zs2. zstep. zstep.
  replace (bv_swrap 32 (Z.shiftr (bv_wrap 32 HL) 1)) with (Z.shiftr HL 1).
  2:{ unfold bv_wrap, bv_modulus. replace (HL mod 2 ^ Z.of_N 32) with HL by (symmetry; apply Z.mod_small; change (2 ^ Z.of_N 32) with 4294967296; lia).
      symmetry. apply ZG_dkit.bv_swrap32_id. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. lia. }
  apply evt_done. unfold al3R, BT_L3. exn_5.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_cells S160|]. split; [close_cells S192| close_cells DSC].
Qed.

Definition g34_slots_in (L : dlay) (T E : Z) (j296 j328 : list byte) : list cell :=
  [C8 (wz 0); C8 (wz E); C8 (wz (ONES - T)); C8 (wz (dl_As L)); C8 (wz (dl_As L + 5912)); CB 8 j296; C8 (wz T);
   C8 (wz (dl_As L + 5304)); C8 (wz (dl_As L + 5300)); CB 8 j328; C8 (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)); C8 (wz (Z.shiftr (dl_As L + 5304) 3 + SHB))].

Lemma bt_glue34 : forall (T HL HM E mc : Z) (j0 j144 j152 j168 j208 j296 j328 : list byte)
    (x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x24 x26 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells bosegs m (bv_unsigned x9) [CB 8 j0] -> rw_cells bosegs m (bv_unsigned x9 + 144) [CB 8 j144; CB 8 j152] -> rw_cells bosegs m (bv_unsigned x9 + 168) [CB 8 j168] ->
  rw_cells bosegs m (bv_unsigned x9 + 208) [CB 8 j208] -> rw_cells bosegs m (bv_unsigned x9 + 256) (g34_slots_in L T E j296 j328) ->
  rw_cells bosegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  mem_inv bosegs m ->
  (forall m', munch [(bv_unsigned x9, bv_unsigned x9 + 8); (bv_unsigned x9 + 144, bv_unsigned x9 + 160); (bv_unsigned x9 + 168, bv_unsigned x9 + 176); (bv_unsigned x9 + 208, bv_unsigned x9 + 216);
                     (bv_unsigned x9 + 256, bv_unsigned x9 + 352)] m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * E <= dl_As L + 2904 -> 0 <= E < 2^31 ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> bv_unsigned x9 mod 8 = 0 -> 0 <= HL < 2^31 ->
  evt bosegs (fun ms' => exists x10' m',
      ms' = MS (al4R L T HL E x5 x6 x7 x8 x9 x10' (wz 5308) (wz (Z.land (dl_As L + 5304) 7 + 3)) (wz (Z.land (dl_As L + 3012) 7 + 3)) x16 x17 (wz mc) x28 x29 x30 x31 gp tp) F (wz BT_L4) fc None m' (seg_rom bosegs)
      /\ munch [(bv_unsigned x9, bv_unsigned x9 + 8); (bv_unsigned x9 + 144, bv_unsigned x9 + 160); (bv_unsigned x9 + 168, bv_unsigned x9 + 176); (bv_unsigned x9 + 208, bv_unsigned x9 + 216);
                (bv_unsigned x9 + 256, bv_unsigned x9 + 352)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
      /\ rw_cells bosegs m' (bv_unsigned x9) [C8 (wz (Z.land (dl_As L + 5304) 7 + 3))]
      /\ rw_cells bosegs m' (bv_unsigned x9 + 144) [C8 (wz (Z.land (dl_As L + 5300) 7 + 3)); C8 (wz (Z.land (dl_As L + 3012) 7 + 3))]
      /\ rw_cells bosegs m' (bv_unsigned x9 + 168) [C8 (wz mc)]
      /\ rw_cells bosegs m' (bv_unsigned x9 + 208) [C8 (wz (dl_As L + 2976))]
      /\ rw_cells bosegs m' (bv_unsigned x9 + 256) (bt4_slots L T E))
    (MS (al3R L T 0 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 (wz 1) (wz (dl_As L + 2047)) (wz (dl_As L + 2976)) (wz mc) x24 (wz (Z.land (dl_As L + 5300) 7)) x26 x28 x29 x30 x31 gp tp) F (wz BT_L3X) fc None m (seg_rom bosegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros S0 S144 S168 S208 S256 GC MI AM RT1 RT2 RE SP9 SPH SP8 RHL. unfold BT_L3X, al3R, g34_slots_in in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (munch_refl [(bv_unsigned x9, bv_unsigned x9 + 8); (bv_unsigned x9 + 144, bv_unsigned x9 + 160); (bv_unsigned x9 + 168, bv_unsigned x9 + 176); (bv_unsigned x9 + 208, bv_unsigned x9 + 216);
                          (bv_unsigned x9 + 256, bv_unsigned x9 + 352)] m) as MU. pose proof (wmono_refl bosegs m) as WM.

  zs.
  zstep. zstep. gTi.
  zstep. reg_as (dl_As L + 2047 + 961) (dl_As L + 3008).
  zs.
  zstep. reg_as (dl_As L + 2976 + 36) (dl_As L + 3012).
  zstep. zstep. zs2. zstep. zstep. shl_norm. zstep. zs. zstep. zstep. zstep.
  zstep. rewrite (zb_lxor_ones (dl_As L + 3008)) by lia. zs.

  zs2. try reg_as (4096 + 1212) 5308. zstep. zstep. zstep. zstep. zstep. try reg_as (dl_As L + (4096 + 1212)) (dl_As L + 5308). zstep. zstep. zs.
  zstep. try reg_as (dl_As L + 5308 + 0) (dl_As L + 5308).
  zstep. rewrite (zb_lxor_ones (dl_As L + 5308)) by lia. zs.
  zstep. zs.
  zstep. try reg_as (T + E * 4 + 0) (T + E * 4). zstep. try reg_as (E + 0) E.
  apply evt_done. unfold al4R, BT_L4, bt4_slots. exn_2.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_cells S0|]. split; [close_cells S144|]. split; [close_cells S168|]. split; [close_cells S208| close_cells S256].
Qed.
End GLUE.
