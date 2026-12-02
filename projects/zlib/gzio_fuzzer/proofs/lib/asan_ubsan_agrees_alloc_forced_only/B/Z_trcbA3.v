(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_cb3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 165 of its 217 lines of code are new or changed and 103 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trcbA3.v of this fuzz target, with its module paths changed. *)
                                                  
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel CompressModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit ZA_trrod ZA_tremit Z_bkit Z_trcbA1 Z_trcbA2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Definition bcba3_hideP (P : Prop) : Prop := P.
Local Ltac hidec H := lazymatch type of H with ?T => change T with (bcba3_hideP T) in H end.

Definition CB_S5 : Z := 0xaebf4.

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac bstep := ustep CB_TRAP; try (lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => if_false end).
Ltac bwalk X := let x := eval cbv in X in
  repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 x) _ _ _ _) => fail | _ => bstep end).

Section CB3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 65536) (rt_live RT Σ).
Hypothesis ORdc : shz_or RT Σ Z_DIST_CODE 512.
Hypothesis ORxd : shz_or RT Σ Z_EXTRA_DBITS 120.
Hypothesis ORbd : shz_or RT Σ Z_BASE_DIST 120.

Definition cbA_S4_post (L : dlay) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV : Z) (dist dcode : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x7 x9 x10 x14 x18 x20 x21 x28 w m',
    ms' = MS (acbR L LT DT sx x1 (wz Z_EXTRA_DBITS) x7 x9 x10 x14 x18 x20 x21 (wz dcode) (wz BV) (wz (dcode * 4)) (wz (dist - 1)) x28 sp gp tp)
             F (wz CB_S5) fc None m' (seg_rom bsegs)
    /\ munch (Wem L) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ EM m' L s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16
    /\ cb_frame L m' sp.

Lemma cbA_S4 : forall (s : deflate_state) (dfc ddl : arr) (LT DT sx dist dcode V l pD nD : Z) (PB : arr) (PD BB BV : Z) (w : word) (m0 : mem)
    (x1 x6 x7 x9 x10 x14 x18 x20 x21 x24 x25 x27 x28 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  dcode = d_code (dist - 1) -> V = arr_get dfc dcode -> l = arr_get ddl dcode ->
  EM m L s PB PD w (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  cb_frame L m sp -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 65536 <= bv_unsigned sp -> bv_unsigned sp + 144 <= 2^47 ->
  ct_readable (Wem L) m DT dfc ddl 30 -> 1 <= dist <= 32768 -> 0 < DT -> DT + 4 * 30 < 2^63 -> DT mod 2 = 0 ->
  shz_or RT Σ pD nD -> pD <= DT -> DT + 4 * 30 <= pD + nD ->
  0 <= V < 32768 -> 0 <= l <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 65536) ->
  evt bsegs (cbA_S4_post L s LT DT sx (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) dist dcode sp gp tp F fc m0)
      (MS (acbR L LT DT sx x1 x6 x7 x9 x10 x14 x18 x20 x21 x24 x25 (wz dist) x27 x28 sp gp tp) F (wz CB_S4) fc None m (seg_rom bsegs)).
Proof using AF INs INb LAY ORdc.
  intros until m. intros Edc EV El EMH HW MI MU WM AM FRS SPs SPb SPH RDL Rdist RDT1 RDT2 ADT ORD RD1 RD2 RV Rl RBV RPD ROOM. unfold acbR, gsh, CB_S4, cb_frame in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). clear Rw Rp Rh RS.
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  pose proof (dist_base_le (dist - 1) ltac:(lia)) as (Rdc & _). rewrite <- Edc in Rdc.
  open_EM EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI dcode ltac:(lia)) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  set (didx := if dist - 1 <? 256 then dist - 1 else Z.shiftr (dist - 1) 7 + 256).
  assert (Edi : dcode = arr_get dist_code_a didx).
  { rewrite Edc; unfold d_code, didx; destruct (dist - 1 <? 256); [reflexivity|]. f_equal. lia. }
  assert (Rdi : 0 <= didx < 512).
  { unfold didx. destruct (Z.ltb_spec (dist - 1) 256); [lia|]. rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128.
    pose proof (Z.div_pos (dist - 1) 128 ltac:(lia) ltac:(lia)). pose proof (Z.div_lt_upper_bound (dist - 1) 128 256 ltac:(lia) ltac:(lia)). lia. }
  assert (RSH7 : 0 <= Z.shiftr (dist + -1) 7 < 256).
  { rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }

  zstep. zstep. zstep. zstep.
  eapply (evt_cut bsegs (fun ms' => exists x14', ms' = MS (acbR L LT DT sx x1 (wz Z_DIST_CODE) x7 x9 (wz didx) x14' x18 x20 x21 x24 x25 (wz dist) (wz (dist - 1)) x28 sp gp tp)
                                                  F (wz 0xae9f4) fc None m (seg_rom bsegs))).
  { unfold acbR, gsh, Z_DIST_CODE. zstep. br_cases K.
    -   zstep. gF. zs2. rewrite srliw7 by lia. zstep. zstep. bstep. apply evt_done. eexists.
      state_eq ltac:(unfold didx; rewrite ?(proj2 (Z.ltb_ge _ _)) by lia; try replace (dist + -1) with (dist - 1) by lia; lia).
    -   zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
        replace c with true; [cbv iota| symmetry; apply Bool.negb_true_iff; unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia] end.
      apply evt_done. eexists.
      state_eq ltac:(unfold didx; rewrite ?(proj2 (Z.ltb_lt _ _)) by lia; lia). }
  intros ms' (x14' & ->). clearbody didx. unfold acbR, gsh.
  pose proof (u8ro_read bsegs m Z_DIST_CODE (av8 dist_code_a 512) didx _ (wa (Z_DIST_CODE + didx)) (rod_dist_code m MI)
                (av8_nth dist_code_a 512 didx ltac:(lia)) ltac:(lia) eq_refl) as RDdc. rewrite <- Edi in RDdc.
  pose proof ORdc as ORdc'. unfold Z_DIST_CODE in *.
  zstep.
  ck3. sl. zsb. rewrite (bv8_small dcode) by lia.
  zs2. shl_norm. zstep.
  gF. zstep. zstep. zstep. bstep. gF. zs2. bstep. zstep.
  ck3. sl. zstep. zs. rewrite (zx16_small l) by lia. sl.
  ck3. zs. sl. zs. rewrite (zx16_small V) by lia.
  clear Edc EV El Edi.
  zstep. zs2. zs2. zs2. shl_g0. zs2. zs2. shl_g1.
  zstep. br_cases K.
  -
    gF. ck3. sl. zs. zs. zstep.
    sb_or w1 LO BB ltac:(rewrite lo16_sx16; exact HW).
    zs. zstep.
    zstep. sl. zstep. zstep. zstep. reg_as (BV + l) (BV + l). zs. bstep.
    apply evt_done. unfold cbA_S4_post, acbR, gsh, CB_S5, cb_frame, Z_EXTRA_DBITS, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 11 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend|]. split; [exact LO| assumption].
  -
    gF. ck3. sl. zs. zs. zstep. zstep.
    sb_or w1 LO BB ltac:(rewrite lo16_sx16; exact HW).
    zs. zstep. zstep. sl. ck3. sl.
    zstep. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. bstep. gF.
    first [ assert (RPD2 : PD + 2 <= 65536) by (apply ROOM; lia) | assert (RPD2 : PD + 2 <= 65536) by (apply ROOM; [reflexivity| lia]) | idtac ].
    ck3. sl.
    try hidec HW. try hidec HBB. try hidec LO.
    pb_store Gpend PB 65536 (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zstep. sl. zstep. sl.
    zstep. zstep. rd_c2 GD 55%nat 1. zsb. zstep. zstep. zs.
    gF. zstep. zstep. zstep. bstep. gF.
    ck3. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs.
    zstep. zs2. gF. zs2. zstep. gF.
    zstep. sl.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zstep. zstep. zs2. zs. zstep. if_true.
    zstep. sl. zstep. zstep. zstep. reg_as (l + BV + -16) (BV + l - 16). zs. bstep.
    apply evt_done. unfold cbA_S4_post, acbR, gsh, CB_S5, cb_frame, Z_EXTRA_DBITS, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 11 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend|]. split; [apply lo16_unsigned_wz| assumption].
Qed.

Lemma cbA_S5 : forall (s : deflate_state) (LT DT sx dist dcode V l : Z) (X : bool) (PB : arr) (PD BB BV : Z) (w : word) (m0 : mem)
    (x1 x7 x9 x10 x14 x18 x20 x21 x28 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  dcode = d_code (dist - 1) -> V = dist - 1 - arr_get base_dist_a dcode -> l = arr_get extra_dbits_a dcode -> X = (4 <=? dcode) ->
  EM m L s PB PD w (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  cb_frame L m sp -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 65536 <= bv_unsigned sp -> bv_unsigned sp + 144 <= 2^47 ->
  1 <= dist <= 32768 ->
  0 <= BV <= 16 -> 0 <= PD -> (X = true -> 16 - l < BV -> PD + 2 <= 65536) ->
  evt bsegs (acb_post2 L s LT DT sx (if X then sbF_PB PB PD BB BV V l else PB) (if X then sbF_PD PD BV l else PD)
                (if X then sbF_BB BB BV V l else BB) (if X then sbF_BV BV l else BV) sp gp tp F fc m0)
      (MS (acbR L LT DT sx x1 (wz Z_EXTRA_DBITS) x7 x9 x10 x14 x18 x20 x21 (wz dcode) (wz BV) (wz (dcode * 4)) (wz (dist - 1)) x28 sp gp tp)
          F (wz CB_S5) fc None m (seg_rom bsegs)).
Proof using AF INs INb LAY ORxd ORbd.
  intros until m. intros Edc EV El EX EMH HW MI MU WM AM FRS SPs SPb SPH Rdist RBV RPD ROOM. unfold acbR, gsh, CB_S5, cb_frame in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). clear Rw Rp Rh RS.
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  pose proof (dist_base_le (dist - 1) ltac:(lia)) as (Rdc & RVlo). rewrite <- Edc in Rdc, RVlo.
  pose proof (extra_dbits_facts dcode Rdc) as (Rex & Rbase & EXD). rewrite <- El in Rex.
  open_EM EMH.
  pose proof (u32ro_read m Z_BASE_DIST (av32 base_dist_a 30) dcode _ (wa (Z_BASE_DIST + 4 * dcode)) (rod_base_dist m MI)
              (av32_nth base_dist_a 30 dcode ltac:(lia)) ltac:(lia) eq_refl) as RDb.
  pose proof (u32ro_read m Z_EXTRA_DBITS (av32 extra_dbits_a 30) dcode _ (wa (Z_EXTRA_DBITS + 4 * dcode)) (rod_extra_dbits m MI)
              (av32_nth extra_dbits_a 30 dcode ltac:(lia)) ltac:(lia) eq_refl) as RDe.
  rewrite <- El in RDe. pose proof ORxd as ORxd'. pose proof ORbd as ORbd'. unfold Z_BASE_DIST, Z_EXTRA_DBITS in *.
  zstep. ck3. sl. zstep.
  zstep. br_cases K.
  -
    replace X with false by (rewrite EX; symmetry; apply Z.leb_gt; lia). cbv iota.
    apply evt_done. unfold acb_post2, acbR, gsh, CB_LATCH2, cb_frame. do 16 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend|]. split; [exact HW| assumption].
  -
    replace X with true in ROOM |- * by (rewrite EX; symmetry; apply Z.leb_le; lia). cbv iota.
    zstep. zstep. zstep. bstep. zstep.
    ck3. zs. sl.
    zstep. zs2. gF. zs.
    assert (RV : 0 <= V < 2^16) by lia.
    zs2. zs2. reg_as (BV + 0) BV. zs2. zs2.
    reg_as (dist - 1 + - arr_get base_dist_a dcode) V.
    zstep. zstep. rewrite (land16_small V) by lia.
    zs2. zs2. shl_g0. zs2. zs2. shl_g1.
    clear Edc EV El.
    zstep. br_cases K2.
    +
      gF. ck3. sl. zs. zs. zstep.
      sb_or w1 LO BB ltac:(rewrite lo16_sx16; exact HW).
      zstep. zs2. zs. gF.
      zstep. sl. reg_as (BV + l) (BV + l). zs.
      apply evt_done. unfold acb_post2, acbR, gsh, CB_LATCH2, cb_frame, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 16 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EM GA GD Gpend|]. split; [exact LO| assumption].
    +
      gF. ck3. sl. zs. zs. zstep. zstep.
      sb_or w1 LO BB ltac:(rewrite lo16_sx16; exact HW).
      zs. zstep. zstep. sl. ck3. sl.
      zstep. zstep. zstep. zstep. zs.
      gF. zstep. zstep. zstep. bstep. gF.
      first [ assert (RPD2 : PD + 2 <= 65536) by (apply ROOM; lia) | assert (RPD2 : PD + 2 <= 65536) by (apply ROOM; [reflexivity| lia]) | idtac ].
      ck3. sl.
      try hidec HW. try hidec HBB. try hidec LO.
      pb_store Gpend PB 65536 (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
      zstep. sl. zstep. sl. zstep. sl.
      zstep. zstep. rd_c2 GD 55%nat 1. zsb. zstep. zstep. zs.
      gF. zstep. zstep. zstep. bstep. gF.
      ck3. sl.
      pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
      zstep. sl. zs.
      zstep. zs2. gF. zs2. zstep. gF.
      zstep. sl.
      zs2. rewrite srlw_val16 by lia.
      pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
      zs2. zs. bstep. zstep. zs2. rewrite swrap32_add_mod64, ?wz_add_mod64. strip32. zstep. if_true.
      zstep. sl. reg_as (BV + (l + -16)) (BV + l - 16). zs.
      apply evt_done. unfold acb_post2, acbR, gsh, CB_LATCH2, cb_frame, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 16 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EM GA GD Gpend|]. split; [apply lo16_unsigned_wz| assumption].
Qed.
End CB3.
