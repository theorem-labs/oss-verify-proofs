(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Z_trbtA10.v md5                                 ; global table               (3 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA10.v md5                                  *)
(* w5a-carry (            ): A/Z_trbtA10.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 RefBuildTree3 GenBitlenModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.ZA_trrod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trcbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trcbA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trbtA7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).

Section GLUE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Definition g23_slots_in (L : dlay) (Fr dsc : Z) (j32 j40 j48 j72 j80 j112 j136 : list byte) : list cell :=
  [CB 8 j32; CB 8 j40; CB 8 j48; C8 (wz (Z.shiftr Fr 3 + SHB)); C8 (wz Fr); CB 8 j72; CB 8 j80; C8 (wz (Z.shiftr dsc 3 + SHB)); C8 (wz (Z.shiftr (dsc + 16) 3 + SHB)); C8 (wz (dsc + 16));
   CB 8 j112; C8 (wz (dl_As L + 2047)); C8 (wz dsc); CB 8 j136; C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))].
Definition g23_slots_out (L : dlay) (Fr dsc mc : Z) (w32 : word) : list cell :=
  [C8 w32; C8 (wz (Fr + 32)); C8 (wz mc); C8 (wz (Z.shiftr Fr 3 + SHB)); C8 (wz Fr); C8 (wz (Z.shiftr (dsc + 8) 3 + SHB)); C8 (wz (dsc + 8)); C8 (wz (Z.shiftr dsc 3 + SHB)); C8 (wz (Z.shiftr (dsc + 16) 3 + SHB)); C8 (wz (dsc + 16));
   C8 (wz Fr); C8 (wz (dl_As L + 2047)); C8 (wz dsc); C8 (wz (dl_As L + 2976)); C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))].

Lemma bt_glue23 : forall (T HL stp mc dsc mcd sda Fr : Z) (hh j32 j40 j48 j72 j80 j112 j136 : list byte)
    (x1 sp x5 x6 x7 x8 x9 x10 x13 x14 x15 x17 x19 x21 x22 x23 x24 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells asegs m (bv_unsigned x9 + 32) (g23_slots_in L Fr dsc j32 j40 j48 j72 j80 j112 j136) ->
  rw_cells asegs m dsc [C8 (wz T); C4 (wz mcd); CB 4 hh; C8 (wz sda)] ->
  mem_inv asegs m -> (forall m', munch [(dsc + 8, dsc + 12); (bv_unsigned x9 + 32, bv_unsigned x9 + 160)] m m' -> wmono asegs m m' -> ART RT Σ m') ->
  dl_As L + 2904 <= dsc -> dsc + 24 <= dl_As L + 2976 -> dsc mod 8 = 0 -> dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 -> bv_unsigned x9 mod 8 = 0 ->
  0 < Fr -> Fr + 128 <= 2^47 -> 0 <= HL < 2^31 -> -1 <= mc < 2^31 ->
  evt asegs (fun ms' => exists x13' x14' x15' w32 m',
      ms' = MS (al3R L T (Z.shiftr HL 1) x1 sp x6 x7 x8 x9 x13' x14' x15' (wz stp) x17 x19 (wz (dl_As L + 5912)) x21 x22 x23 x24 (wz Fr) x29 x30 x31 gp tp) F (wz BT_L3) fc None m' (seg_rom asegs)
      /\ munch [(dsc + 8, dsc + 12); (bv_unsigned x9 + 32, bv_unsigned x9 + 160)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (bv_unsigned x9 + 32) (g23_slots_out L Fr dsc mc w32)
      /\ rw_cells asegs m' dsc [C8 (wz T); C4 (wz mc); CB 4 hh; C8 (wz sda)])
    (MS (mkR x1 sp gp tp x5 x6 x7 x8 x9 x10 (wz (dl_As L + 5300)) (wz HL) x13 x14 x15 (wz stp) x17 (wz T) x19 (wz (dl_As L + 5912)) x21 x22 x23 x24 (wz Fr)
             (wz SHB) (wz mc) (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)) x29 x30 x31) F (wz BT_L2X) fc None m (seg_rom asegs)).
Proof using AF INs LAY.
  intros until m. intros FRS DSC MI AM D1 D2 D8 SP9 SPH SP8 F1 F2 RHL Rmc. unfold BT_L2X, g23_slots_in in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (munch_refl [(dsc + 8, dsc + 12); (bv_unsigned x9 + 32, bv_unsigned x9 + 160)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. zstep. zstep. zs.
  zstep. zstep. if_true.
  zstep. zstep. zs. zs. zstep. zs. zs. zs.
  zs.
  zstep. zstep. zs2. zstep. zs. zs2. zstep. zstep. zstep.
  replace (bv_swrap 32 (Z.shiftr (bv_wrap 32 HL) 1)) with (Z.shiftr HL 1).
  2:{ unfold bv_wrap, bv_modulus. replace (HL mod 2 ^ Z.of_N 32) with HL by (symmetry; apply Z.mod_small; change (2 ^ Z.of_N 32) with 4294967296; lia).
      symmetry. apply ZG_dkit.bv_swrap32_id. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. lia. }
  apply evt_done. unfold al3R, BT_L3, g23_slots_out. do 5 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_cells FRS| close_cells DSC].
Qed.

Definition g34_slots_in (L : dlay) (Fr dsc mc : Z) (w32 : word) (j16 j24 : list byte) : list cell :=
  [CB 8 j16; CB 8 j24] ++ g23_slots_out L Fr dsc mc w32.
Definition g34_slots_out (L : dlay) (Fr dsc mc : Z) (w32 w16 w24 : word) : list cell :=
  [C8 w16; C8 w24] ++ g23_slots_out L Fr dsc mc w32.

Lemma bt_glue34 : forall (T HL Fr dsc mc node : Z) (w32 : word) (j16 j24 : list byte)
    (x1 sp x6 x7 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells asegs m (bv_unsigned x9 + 16) (g34_slots_in L Fr dsc mc w32 j16 j24) ->
  mem_inv asegs m -> (forall m', munch [(bv_unsigned x9 + 16, bv_unsigned x9 + 32)] m m' -> wmono asegs m m' -> ART RT Σ m') ->
  forall (HM : Z), rw_cells asegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 -> bv_unsigned x9 mod 8 = 0 -> 0 <= HL < 2^31 ->
  evt asegs (fun ms' => exists x5' x10' x17' w16 w24 m',
      ms' = MS (al4R L T HL node x1 sp x5' x8 x9 x10' x14 x16 x17' x19 x20 x21 x22 x23 (wz (dl_As L + 5304)) x25 (wz (Z.shiftr (dl_As L + 5304) 3 + SHB)) x31 gp tp) F (wz BT_L4) fc None m' (seg_rom asegs)
      /\ munch [(bv_unsigned x9 + 16, bv_unsigned x9 + 32)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (bv_unsigned x9 + 16) (g34_slots_out L Fr dsc mc w32 w16 w24)
      /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)])
    (MS (al3R L T 0 x1 sp x6 x7 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 (wz (dl_As L + 5304)) x25 (wz node) (wz (Z.shiftr (dl_As L + 5304) 3 + SHB)) x31 gp tp) F (wz BT_L3X) fc None m (seg_rom asegs)).
Proof using AF INs LAY.
  intros until m. intros FRS MI AM HM GC SP9 SPH SP8 RHL. unfold BT_L3X, al3R, g34_slots_in, g23_slots_out in *. cbn [app] in FRS.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (munch_refl [(bv_unsigned x9 + 16, bv_unsigned x9 + 32)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. if_true.
  zstep. zstep. zstep. zs2. zstep. zs. zs2. zstep. zstep. zstep. zstep. zstep. zstep. zs. zstep.
  apply evt_done. unfold al4R, BT_L4, g34_slots_out, g23_slots_out. cbn [app]. do 6 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_cells FRS| exact GC].
Qed.
End GLUE.
