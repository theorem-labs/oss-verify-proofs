(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 Z_trfbA11 1.4: registers permuted; shz_sc also sees the hidden room premise; source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trfbA11.v md5                                  *)
(* w5a-carry (            ): A/Z_trfbA11.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 3478aa65e6ba33ff1c338b6845abb9ad *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreesTab ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel
  ubsan_halts.Z.FlushBlockModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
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

Lemma land16_range : forall V, 0 <= Z.land V 65535 < 65536.
Proof.
  intros V. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. change 65536 with (2 ^ 16). apply Z.mod_pos_bound. lia.
Qed.
Lemma wrap16_land16 : forall V, wrap16 (Z.land V 65535) = wrap16 V.
Proof.
  intros V. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. rewrite !wrap16_mod. apply Z.mod_mod. lia.
Qed.

Section SITES.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Definition tfb_d1A_post (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x20 x21 x24 x25 x26 x27 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x10 x12 x13 x28 x29 wbb m',
    ms' = MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 (wz BV) x12 x13 (wz (last + 4)) (wz mb) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4)
                  (wz last) (wz (dl_As L + 2506)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x99674) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_d1A : forall (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x10 x11 x12 x14 x17 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 <= last <= 1 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= 4 * lbG) ->
  evt asegs (tfb_d1A_post s last mb (sbF_PB PB PD BB BV (last + 4) 3) (sbF_PD PD BV 3) (sbF_BB BB BV (last + 4) 3) (sbF_BV BV 3)
                x1 sp gp tp x20 x21 x24 x25 x26 x27 x30 x31 F fc m0)
      (MS (mkR x1 sp gp tp x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 (wz BV) x14 (wz mb) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
               (wz last) (wz (dl_As L + 2506)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz TFB_DYN) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HBB MI MU WM AM Rl RBV RPD ROOM. unfold TFB_DYN.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  assert (E17 : Z.land (dl_As L + 5940) 7 = 4).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  open_EM EMH.
  assert (EV : Z.land (last + 4) 65535 = last + 4) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  zstep. zstep. zstep. zstep. zstep. zstep. rewrite E17. zstep. br_cases K.
  -
    zstep. ck3. sl. zs2. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zs.
    apply evt_done. unfold tfb_d1A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 9 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    zstep. ck3. sl. zs2. zstep. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs. zstep. zstep. sl.
    zstep. ck3. sl.
    zs. zs. zs. zs. zs.
    ck3. sl.
    pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (last + 4)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (last + 4)) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (last + 4))) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zstep. rewrite EV. zstep.
    zs2. zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (last + 4) (16 - BV) ltac:(lia)) as RSH.
    zs. zs2. zstep.
    zstep. sl. reg_as (BV + -13) (BV + 3 - 16). zs.
    apply evt_done. unfold tfb_d1A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 9 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition tfb_d2A_post (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x20 x21 x24 x25 x26 x27 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x7 x10 x13 x14 x28 x29 wbb m',
    ms' = MS (mkR x1 sp gp tp (wz 65535) (wz (ds_l_max_code s + 65280)) x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 (wz BV) (wz (ds_l_max_code s)) x13 x14 (wz mb)
                  (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4)
                  (wz last) (wz (ds_d_max_code s)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x997ac) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_d2A : forall (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (hB1 hB2 hB3 : list byte) (m0 : mem)
    (x1 sp gp tp x6 x7 x10 x12 x13 x14 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  rw_cells asegs m (dl_As L + 2904) (dsB_cells haG L s hB1 hB2 hB3) ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 16 -> 0 <= PD -> (11 < BV -> PD + 2 <= 4 * lbG) ->
  evt asegs (tfb_d2A_post s last mb (sbF_PB PB PD BB BV (ds_l_max_code s + 65280) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_l_max_code s + 65280) 5) (sbF_BV BV 5)
                x1 sp gp tp x20 x21 x24 x25 x26 x27 x30 x31 F fc m0)
      (MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 (wz BV) x12 x13 x14 (wz mb) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4)
               (wz last) (wz (dl_As L + 2506)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x99674) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HBB MI GB MU WM AM Rlm Rdm RBV RPD ROOM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH. unfold dsB_cells in GB.
  set (V := ds_l_max_code s + 65280). pose proof (land16_range V) as RV.
  zstep. ck3. sl. zstep. ck3. zs. sl. zs. zstep. zstep. zstep. reg_as (65535 + ds_l_max_code s + -255) V. zstep. zstep. br_cases K.
  -
    ck3. sl. zs2. zstep. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zs.
    apply evt_done. unfold tfb_d2A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    ck3. sl. zs2. zstep. zstep. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs. zstep. zstep. sl.
    zstep. ck3. sl.
    zs. zs. zs. zs. zs.
    ck3. sl.
    pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zstep. zstep.
    zs2. zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (Z.land V 65535) (16 - BV) ltac:(lia)) as RSH.
    zs. zs2. zstep.
    zstep. sl. reg_as (BV + -11) (BV + 5 - 16). zs.
    apply evt_done. unfold tfb_d2A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. rewrite <- (wrap16_land16 V). do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition tfb_d3A_post (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x20 x21 x24 x26 x27 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x10 x11 x13 x14 x28 x29 wbb m',
    ms' = MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 (wz (ds_l_max_code s)) x13 x14 (wz mb)
                  (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4)
                  (wz last) (wz (ds_d_max_code s)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 (wz BV) x26 x27 x28 x29 x30 x31) F (wz 0x998ac) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_d3A : forall (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 sp gp tp x6 x7 x10 x13 x14 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 16 -> 0 <= PD -> (11 < BV -> PD + 2 <= 4 * lbG) ->
  evt asegs (tfb_d3A_post s last mb (sbF_PB PB PD BB BV (ds_d_max_code s) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_d_max_code s) 5) (sbF_BV BV 5)
                x1 sp gp tp x20 x21 x24 x26 x27 x30 x31 F fc m0)
      (MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 (wz BV) (wz (ds_l_max_code s)) x13 x14 (wz mb) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4)
               (wz last) (wz (ds_d_max_code s)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x997ac) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HBB MI MU WM AM Rlm Rdm RBV RPD ROOM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  set (V := ds_d_max_code s) in *.
  assert (EV : Z.land V 65535 = V) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  zstep. zstep. zstep. br_cases K.
  -
    zstep. ck3. sl. zs2. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zs.
    apply evt_done. unfold tfb_d3A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    zstep. ck3. sl. zs2. zstep. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs. zstep. zstep. sl.
    zstep. ck3. sl.
    zs. zs. zs. zs. zs.
    ck3. sl.
    pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zstep. rewrite EV. zstep.
    zs2. zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs. zs2. zstep.
    zstep. sl. reg_as (BV + -11) (BV + 5 - 16). zs.
    apply evt_done. unfold tfb_d3A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition tfb_d4A_post (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x20 x21 x24 x26 x27 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x10 x11 x13 x14 x28 x29 wbb m',
    ms' = MS (mkR x1 sp gp tp (wz (mb + 1)) x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 (wz (ds_l_max_code s)) x13 x14 (wz mb)
                  (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4)
                  (wz last) (wz (ds_d_max_code s)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 (wz BV) x26 x27 x28 x29 x30 x31) F (wz 0x999b8) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_d4A : forall (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 sp gp tp x6 x7 x10 x11 x13 x14 x20 x21 x24 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= mb <= 18 -> 0 <= BV <= 16 -> 0 <= PD -> (12 < BV -> PD + 2 <= 4 * lbG) ->
  evt asegs (tfb_d4A_post s last mb (sbF_PB PB PD BB BV (mb + 65533) 4) (sbF_PD PD BV 4) (sbF_BB BB BV (mb + 65533) 4) (sbF_BV BV 4)
                x1 sp gp tp x20 x21 x24 x26 x27 x30 x31 F fc m0)
      (MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 (wz (ds_l_max_code s)) x13 x14 (wz mb) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4)
               (wz last) (wz (ds_d_max_code s)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 (wz BV) x26 x27 x28 x29 x30 x31) F (wz 0x998ac) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HBB MI MU WM AM Rlm Rdm Rmb RBV RPD ROOM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  set (V := mb + 65533). pose proof (land16_range V) as RV.
  zstep. zstep. reg_as (65535 + mb + -2) V. zstep. zstep. zstep. br_cases K.
  -
    zstep. ck3. sl. zs2. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zstep. zs.
    apply evt_done. unfold tfb_d4A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    zstep. ck3. sl. zs2. zstep. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs. zstep. zstep. sl.
    zstep. ck3. sl.
    zs. zs. zs. zs. zs.
    ck3. sl.
    pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zstep. zstep.
    zs2. zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (Z.land V 65535) (16 - BV) ltac:(lia)) as RSH.
    zs. zs2. zstep.
    zstep. sl. zstep. reg_as (BV + -12) (BV + 4 - 16). zs.
    apply evt_done. unfold tfb_d4A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. rewrite <- (wrap16_land16 V). do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.
End SITES.
Arguments tfb_d1A_post : clear implicits.
Arguments tfb_d2A_post : clear implicits.
Arguments tfb_d3A_post : clear implicits.
Arguments tfb_d4A_post : clear implicits.
