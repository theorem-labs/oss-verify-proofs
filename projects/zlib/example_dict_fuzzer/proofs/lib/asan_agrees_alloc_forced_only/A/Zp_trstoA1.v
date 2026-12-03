(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep Zp_slow_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel FlushBlockModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZGp_drep ZA_kit Zp_dimgA ZGp_dkit ZAp_env ZAp_trkit ZA_trrod ZAp_tremit Zp_trees_iface Zp_trbtA_iface Zp_trfbA1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Ltac shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma sb_nb_nbv : forall s v, BitsModel2.sb_nb s v = nbv (ds_bi_buf s) (ds_bi_valid s) v.
Proof. reflexivity. Qed.

Lemma lxor16_range : forall len, 0 <= len <= 65536 -> 0 <= Z.lxor len 65535 < 2^31.
Proof.
  intros len H. split; [apply Z.lxor_nonneg; lia|].
  destruct (Z.eq_dec (Z.lxor len 65535) 0) as [->|NZ]; [lia|].
  assert (P0 : 0 <= Z.lxor len 65535) by (apply Z.lxor_nonneg; lia).
  apply Z.log2_lt_pow2; [lia|].
  eapply Z.le_lt_trans; [apply Z.log2_lxor; lia|].
  apply Z.max_lub_lt; [| reflexivity].
  destruct (Z.eq_dec len 0) as [->|]; [cbn; lia|]. apply Z.log2_lt_pow2; lia.
Qed.

Lemma srliw8 : forall x, 0 <= x < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 x) 8) = Z.shiftr x 8.
Proof.
  intros x Hx. assert (E : bv_wrap 32 x = x) by (apply bv_wrap_small; unfold bv_modulus; cbn; lia). rewrite E.
  apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 `div` 2) with 2147483648. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256.
  pose proof (Z.div_pos x 256 ltac:(lia) ltac:(lia)). pose proof (Z.div_le_upper_bound x 256 x ltac:(lia) ltac:(lia)). lia.
Qed.

Section TSB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, (dl_lb L * 4)) (rt_live RT Σ).

Definition tsR (len bufp g6 : Z) (x1 sp gp tp x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 sp gp tp (wz 65535) (wz g6) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz len) (wz (dl_As L + 40)) (wz (dl_As L + 16)) (wz bufp) (wz (dl_As L))
      x13 x14 (wz (dl_As L + 5936)) x16 (wz SHB) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.

Definition tsbA_w_post (s : deflate_state) (len bufp : Z) (PB : arr) (PD : Z)
    (x1 sp gp tp x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x13 x14 x16 x28 x29 x30 m',
    ms' = MS (tsR len bufp (Z.shiftr (dl_As L + 5936) 3 + SHB) x1 sp gp tp x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x96424) fc None m' (seg_rom asegs)
    /\ munch (Wem L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L s PB PD (wz 0) (wz 0).

Lemma tsbA_zero : forall (s : deflate_state) (len bufp : Z) (PB : arr) (PD : Z) (wbb wbv : word) (m0 : mem)
    (x1 sp gp tp x13 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb wbv -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  evt asegs (tsbA_w_post s len bufp PB PD x1 sp gp tp x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x31 F fc m0)
      (MS (tsR len bufp (Z.shiftr (dl_As L + 5936) 3) x1 sp gp tp x13 (wz (dl_As L + 5940)) x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x963e0) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH MI MU WM AM. unfold tsR.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  zstep. sl. zstep. zstep. zstep. zstep. zs. sl. zstep. zstep. zstep. zs. zstep. zstep. sl. zs. zs.
  apply evt_done. unfold tsbA_w_post, tsR. do 7 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EM GA GD Gpend.
Qed.

Lemma tsbA_wu1 : forall (s : deflate_state) (len bufp vb : Z) (PB : arr) (PD : Z) (wbb wbv : word) (m0 : mem)
    (x1 sp gp tp x13 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb wbv -> bv_unsigned (zx16 wbb) mod 2^8 = wrap8 vb mod 2^8 -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 <= PD -> PD + 1 <= dl_lb L * 4 ->
  evt asegs (tsbA_w_post s len bufp (arr_set PB PD (wrap8 vb)) (PD + 1) x1 sp gp tp x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x31 F fc m0)
      (MS (tsR len bufp (Z.shiftr (dl_As L + 5936) 3) x1 sp gp tp x13 (wz (dl_As L + 5940)) x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x96388) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH HB MI MU WM AM RPD ROOM. unfold tsR.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  zstep. zstep. sl. ck3. sl. ck3. sl.
  zs. zs. zs. zs. zs.
  zstep. zstep. zstep. zs2. zstep. if_false.
  pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 vb) ltac:(exact HB).
  eapply (tsbA_zero s len bufp _ _ _ _ m0); [close_EM GA GD Gpend| eassumption| exact MU| exact WM| exact AM].
Qed.

Lemma tsbA_wu2 : forall (s : deflate_state) (len bufp NB : Z) (PB : arr) (PD : Z) (wbb wbv : word) (m0 : mem)
    (x1 sp gp tp x13 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb wbv -> bv_unsigned wbb mod 2^16 = NB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 <= PD -> PD + 2 <= dl_lb L * 4 ->
  evt asegs (tsbA_w_post s len bufp (arr_set (arr_set PB PD (wrap8 (Z.land NB 255))) (PD + 1) (wrap8 (Z.shiftr (wrap16 NB) 8))) (PD + 1 + 1)
                x1 sp gp tp x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x31 F fc m0)
      (MS (tsR len bufp (Z.shiftr (dl_As L + 5936) 3) x1 sp gp tp x13 (wz (dl_As L + 5940)) x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x962f4) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH LO MI MU WM AM RPD ROOM. unfold tsR.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  zstep. zstep. sl. ck3. sl. ck3. sl.
  zs. zs. zs. zs. zs.
  ck3. zs2. sl.
  pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land NB 255)) ltac:(apply lo8_wrap8_land; rewrite lo16_zx16; exact LO).
  zs. zs. zs. zs. zs.
  ck3. rd_c2 GD 55%nat 1. zsb. zstep. if_true.
  pb_store Gpend (arr_set PB PD (wrap8 (Z.land NB 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 NB) 8)) ltac:(apply hi8_lo16; exact LO).
  eapply (tsbA_zero s len bufp _ _ _ _ m0); [close_EM GA GD Gpend| eassumption| exact MU| exact WM| exact AM].
Qed.

Lemma tsbA_head : forall (s : deflate_state) (len bufp last : Z) (m0 : mem)
    (x1 sp gp tp x5 x6 x9 x15 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s (ds_pending_buf s) (ds_pending s) (wz (ds_bi_buf s)) (wz (ds_bi_valid s)) -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  BINV (DS_PEND L) s -> tsb_hP s <= dl_lb L * 4 -> 0 <= last <= 1 ->
  evt asegs (tsbA_w_post s len bufp (tsb_hA s last) (tsb_hP s) x1 sp gp tp x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x31 F fc m0)
      (MS (mkR x1 sp gp tp x5 x6 (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz len) x9 (wz 4096) (wz bufp) (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) x15 x16 (wz SHB)
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x961e4) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH MI MU WM AM BI ROOM Rl.
  pose proof BI as (RBV & RBB & RPD). pose proof (tsb_hP_range s) as RHP.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  assert (EV : Z.land last 65535 = last) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  open_EM EMH.
  zs2. zstep. zs. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. br_cases K.
  -
    zstep. zstep. sl. zs2. zs2.
    sb_or w LO (ds_bi_buf s) ltac:(rewrite lo16_sx16; apply lo16_unsigned_wz).
    zs. zs2. zstep. sl. zstep. zs. zstep. br_cases K2.
    +
      zstep. br_false.
      unfold tsb_hA, tsb_hP. rewrite !(proj2 (Z.leb_le _ 5)) by lia. cbv zeta. rewrite sb_nb_nbv.
      unfold tsb_hP in ROOM. rewrite (proj2 (Z.leb_le _ 5)) in ROOM by lia.
      eapply (tsbA_wu1 s len bufp _ _ _ _ _ m0); [close_EM GA GD Gpend| apply lo8_wrap8; rewrite lo16_zx16; exact LO| eassumption| exact MU| exact WM| exact AM| lia| lia].
    +
      unfold tsb_hA, tsb_hP. rewrite !(proj2 (Z.leb_gt _ 5)), !(proj2 (Z.leb_le _ 13)) by lia. cbv zeta. rewrite sb_nb_nbv.
      unfold tsb_hP in ROOM. rewrite (proj2 (Z.leb_gt _ 5)), (proj2 (Z.leb_le _ 13)) in ROOM by lia.
      eapply (tsbA_wu2 s len bufp _ _ _ _ _ m0); [close_EM GA GD Gpend| exact LO| eassumption| exact MU| exact WM| exact AM| lia| lia].
  -
    unfold tsb_hP in ROOM. rewrite (proj2 (Z.leb_gt _ 5)), (proj2 (Z.leb_gt _ 13)) in ROOM by lia.
    zstep. zstep. sl. zs2. zs2.
    sb_or w LO (ds_bi_buf s) ltac:(rewrite lo16_sx16; apply lo16_unsigned_wz).
    zstep. zs. zstep. zstep. sl.
    ck3. sl.
    zs. zs. zs. zs. zs.
    ck3. sl.
    pb_store Gpend (ds_pending_buf s) (dl_lb L * 4) (dl_Ab L) (ds_pending s) (wrap8 (Z.land (nbv (ds_bi_buf s) (ds_bi_valid s) last) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.
    pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (nbv (ds_bi_buf s) (ds_bi_valid s) last) 255))) (dl_lb L * 4) (dl_Ab L) (ds_pending s + 1)
             (wrap8 (Z.shiftr (wrap16 (nbv (ds_bi_buf s) (ds_bi_valid s) last)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zstep. rewrite EV. zstep.
    zs2. zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range last (16 - ds_bi_valid s) ltac:(lia)) as RSH.
    zs. zs2. zstep. zstep. sl. zstep. zs. zstep. br_true. zstep. br_false.
    unfold tsb_hA, tsb_hP. rewrite !(proj2 (Z.leb_gt _ 5)), !(proj2 (Z.leb_gt _ 13)) by lia. cbv zeta. rewrite sb_nb_nbv. unfold Buf_size.
    eapply (tsbA_wu1 s len bufp _ _ _ _ _ m0); [close_EM GA GD Gpend| rewrite (zx16_small _) by lia; apply lo8_wz_wrap8; lia| eassumption| exact MU| exact WM| exact AM| lia| lia].
Qed.

Definition tsbA_len_post (s : deflate_state) (len bufp : Z) (PB : arr) (PD : Z)
    (x1 sp gp tp x19 x20 x21 x22 x23 x24 x25 x26 x27 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x12 x14 x15 x16 x28 x29 x30 m',
    ms' = MS (mkR x1 sp gp tp (wz 65535) (wz (Z.shiftr (dl_As L + 5936) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz len) (wz (dl_As L + 40)) (wz (dl_As L + 16)) (wz bufp) x12
                  (wz (Z.shiftr (dl_As L + 16) 3 + SHB)) x14 x15 x16 (wz SHB) (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz 0x964f0) fc None m' (seg_rom asegs)
    /\ munch (Wem L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L s (tsb_lenA PB PD len) (PD + 1 + 1 + 1 + 1) (wz 0) (wz 0).

Lemma tsbA_len : forall (s : deflate_state) (len bufp : Z) (PB : arr) (PD : Z) (m0 : mem)
    (x1 sp gp tp x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD (wz 0) (wz 0) -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 <= len <= 65536 -> 0 <= PD -> PD + 4 <= dl_lb L * 4 ->
  evt asegs (tsbA_len_post s len bufp PB PD x1 sp gp tp x19 x20 x21 x22 x23 x24 x25 x26 x27 x31 F fc m0)
      (MS (tsR len bufp (Z.shiftr (dl_As L + 5936) 3 + SHB) x1 sp gp tp x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x96424) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH MI MU WM AM Rlen RPD ROOM. unfold tsR.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  pose proof (lxor16_range len Rlen) as RX.
  open_EM EMH.
  ck3. sl. ck3. sl.
  zs. zs. zs. zs. zs. ck3. sl.
  pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land (wrap16 len) 255)) ltac:(apply lenb0).
  zs. zs. zs. zs. zs. ck3. sl. zstep.
  pb_store Gpend (arr_set PB PD (wrap8 (Z.land (wrap16 len) 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8)) ltac:(apply lenb1).
  zs. zs. zs. zs. zs. ck3. sl. zstep.
  pb_store Gpend (arr_set (arr_set PB PD (wrap8 (Z.land (wrap16 len) 255))) (PD + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8))) (dl_lb L * 4) (dl_Ab L) (PD + 1 + 1)
           (wrap8 (Z.land (wrap16 (Z.lnot len)) 255)) ltac:(apply lenb2).
  zs. zs. zs. zs. zs. ck3. sl. zs2. rewrite srliw8 by lia.
  pb_store Gpend (arr_set (arr_set (arr_set PB PD (wrap8 (Z.land (wrap16 len) 255))) (PD + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8))) (PD + 1 + 1)
                    (wrap8 (Z.land (wrap16 (Z.lnot len)) 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1 + 1 + 1)
           (wrap8 (Z.shiftr (wrap16 (wrap16 (Z.lnot len))) 8)) ltac:(apply lenb3).
  apply evt_done. unfold tsbA_len_post, tsb_lenA. do 8 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EM GA GD Gpend.
Qed.

Definition tsbA_pro_post (len bufp last lo : Z) (ra sp gp tp s0 s1 s2 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x9 x15 x16 m',
    ms' = MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp x5 x6 (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz len) x9 (wz 4096) (wz bufp) (wz (dl_As L)) (wz last) (wz (dl_As L + 5940))
                  x15 x16 (wz SHB) s2 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x961e4) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)] m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] /\ stk asegs m' lo (bv_unsigned sp + -32).

Lemma tsbA_pro : forall (len bufp last lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv asegs m -> client_consts m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  stk asegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  evt asegs (tsbA_pro_post len bufp last lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) (wz bufp) (wz len) (wz last) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x961a0) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros MI CC HA LOW STK LO TOP. unfold USTACK_TOP in TOP.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks). pose proof (af_sp0_win RT AF Σ m HA) as SPW. unfold STACK_WIN in *.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia| apply wclient_nil]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  carve_frame 32%nat STK.
  do 5 zstep. zstep. zstep. zstep. zstep. clear G1. zstep. zstep. clear G2. zstep. zstep.
  ck3. sl.
  apply evt_done. unfold tsbA_pro_post. do 6 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact FR| exact STK].
Qed.

Definition tsbA_tail_post (s : deflate_state) (len : Z) (PB : arr) (PD lo : Z) (ra sp gp tp s0 s1 s2 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 m',
    ms' = MS (mkR ra sp gp tp x5 x6 x7 s0 s1 x10 x11 x12 x13 x14 x15 x16 x17 s2 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch ((bv_unsigned sp - 32, bv_unsigned sp) :: Wem L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L s PB (PD + len) (wz 0) (wz 0) /\ stk asegs m' lo (bv_unsigned sp).

Lemma tsbA_tail : forall (s : deflate_state) (len lo : Z) (PB : arr) (PD : Z) (m0 : mem)
    (ra sp gp tp s0 s1 s2 x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD (wz 0) (wz 0) -> mem_inv asegs m ->
  munch ((bv_unsigned sp - 32, bv_unsigned sp) :: Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch ((bv_unsigned sp - 32, bv_unsigned sp) :: Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  rw_cells asegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk asegs m lo (bv_unsigned sp + -32) ->
  0 <= PD -> 0 <= len -> PD + len < 2^63 -> dl_As L + 5968 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  evt asegs (tsbA_tail_post s len PB PD lo ra sp gp tp s0 s1 s2 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc m0)
      (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp x5 x6 x7 (wz len) (wz (dl_As L + 40)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (Z.shiftr (dl_As L + 40) 3 + SHB))
               x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x96518) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH MI MU WM AM FR STK RPD Rlen Rpl Bs LO TOP. unfold USTACK_TOP in TOP.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
  open_EM EMH.
  zstep. sl. zs. zstep. zs.
  zstep. zstep. zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep. zstep.
  apply evt_done. unfold tsbA_tail_post. do 16 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact STK].
Qed.

Lemma tsbA_nocopy : forall (s : deflate_state) (bufp lo : Z) (PB : arr) (PD : Z) (m0 : mem)
    (ra sp gp tp s0 s1 s2 x1 x12 x14 x15 x16 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD (wz 0) (wz 0) -> mem_inv asegs m ->
  munch ((bv_unsigned sp - 32, bv_unsigned sp) :: Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch ((bv_unsigned sp - 32, bv_unsigned sp) :: Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  rw_cells asegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk asegs m lo (bv_unsigned sp + -32) ->
  0 <= PD < 2^62 -> dl_As L + 5968 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  evt asegs (tsbA_tail_post s 0 PB PD lo ra sp gp tp s0 s1 s2 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc m0)
      (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp (wz 65535) (wz (Z.shiftr (dl_As L + 5936) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 0) (wz (dl_As L + 40)) (wz (dl_As L + 16)) (wz bufp) x12
                  (wz (Z.shiftr (dl_As L + 16) 3 + SHB)) x14 x15 x16 (wz SHB) (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz 0x964f0) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH MI MU WM AM FR STK RPD Bs LO TOP.
  zstep.
  eapply (tsbA_tail s 0 lo PB PD m0); try eassumption; lia.
Qed.

Definition tsbA_tocopy_post (s : deflate_state) (len bufp : Z) (PB : arr) (PD : Z)
    (sp gp tp x19 x20 x21 x22 x23 x24 x25 x26 x27 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x13 x14 x15 x16 x28 x29 x30,
    ms' = MS (mkR (wz 0x96518) sp gp tp (wz 65535) (wz (Z.shiftr (dl_As L + 5936) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz len) (wz (dl_As L + 40))
                  (wz (dl_Ab L + PD)) (wz bufp) (wz len) x13 x14 x15 x16 (wz SHB) (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz e_asan_memcpy) fc None m (seg_rom asegs).

Lemma tsbA_tocopy : forall (s : deflate_state) (len bufp : Z) (PB : arr) (PD : Z) (m0 : mem)
    (x1 sp gp tp x12 x14 x15 x16 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD (wz 0) (wz 0) -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 < len < 2^62 -> 0 <= PD < 2^62 ->
  evt asegs (tsbA_tocopy_post s len bufp PB PD sp gp tp x19 x20 x21 x22 x23 x24 x25 x26 x27 x31 F fc m)
      (MS (mkR x1 sp gp tp (wz 65535) (wz (Z.shiftr (dl_As L + 5936) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz len) (wz (dl_As L + 40)) (wz (dl_As L + 16)) (wz bufp) x12
                  (wz (Z.shiftr (dl_As L + 16) 3 + SHB)) x14 x15 x16 (wz SHB) (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz 0x964f0) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH MI MU WM AM Rlen RPD.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  open_EM EMH.
  zstep. br_false. zstep. sl. zstep. sl. zs. zs. zstep. zstep. zstep.
  apply evt_done. unfold tsbA_tocopy_post. do 7 eexists. reflexivity.
Qed.
End TSB.
