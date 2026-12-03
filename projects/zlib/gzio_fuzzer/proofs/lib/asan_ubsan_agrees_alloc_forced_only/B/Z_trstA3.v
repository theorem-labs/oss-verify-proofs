(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_st7.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 168 of its 206 lines of code are new or changed and 899 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trstA3.v of this fuzz target, with its module paths changed. *)
                                                  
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit ZA_trrod ZA_tremit Z_bkit Z_bkit2 Z_trcbA1 Z_trcbA4 Z_trstA1 Z_trstA2.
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

Local Notation wz := (Z_to_bv 64).
Local Notation G_BV L := (wz (Z.shiftr (dl_As L + 5940) 3)) (only parsing).
Local Notation G_BB L := (wz (Z.shiftr (dl_As L + 5936) 3)) (only parsing).
Local Notation G_PD L := (wz (Z.shiftr (dl_As L + 40) 3)) (only parsing).
Local Notation G_PB L := (wz (Z.shiftr (dl_As L + 16) 3)) (only parsing).
Local Notation H_BV L := (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (only parsing).
Local Notation H_BB L := (wz (Z.shiftr (dl_As L + 5936) 3 + SHB)) (only parsing).

Definition ST_X36 : Z := 0xb0a98.

Lemma land16_x : forall x, 0 <= x < 65536 -> Z.land (65535 + (x + 3) + -2) 65535 = x.
Proof.
  intros x Hx. change 65535 with (Z.ones 16) at 2. rewrite Z.land_ones by lia. change (2 ^ 16) with 65536.
  replace (65535 + (x + 3) + -2) with (x + 1 * 65536) by lia. rewrite Z.mod_add by lia. apply Z.mod_small. exact Hx.
Qed.
Lemma land16_c36 : forall cnt, 3 <= cnt < 65539 -> Z.land (65535 + cnt + -2) 65535 = cnt - 3.
Proof. intros cnt H. replace (65535 + cnt + -2) with (65535 + (cnt - 3 + 3) + -2) by lia. apply land16_x. lia. Qed.
Lemma cnt36_eqm : forall cnt, (65535 + cnt + -2) mod 2^16 = (cnt - 3) mod 2^16.
Proof. intros. replace (65535 + cnt + -2) with (cnt - 3 + 1 * 2^16) by lia. apply Z.mod_add. lia. Qed.
Lemma wrap16_eqm16 : forall V V', V' mod 2^16 = V mod 2^16 -> wrap16 V' = wrap16 V.
Proof. intros V V' H. rewrite !wrap16_mod. exact H. Qed.
Lemma nbv_eqm : forall BB k V V', V' mod 2^16 = V mod 2^16 -> nbv BB k V' = nbv BB k V.
Proof. intros BB k V V' H. unfold nbv. rewrite (wrap16_eqm16 V V' H). reflexivity. Qed.

Definition astT_post (L : dlay) (s : deflate_state) (n1 nextlen curlen : Z) (PB : arr) (PD BB BV : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x6 x7 x8 x10 x12 x16 x17 x18 x19 x22 x24 x25 x28 x29 x30 x31 wbb m',
    ms' = MS (astR L x1 x5 x6 x7 x8 (wz n1) x10 x12 x16 x17 x18 x19 (wz curlen) x22 x24 x25 (wz nextlen) x28 x29 x30 x31 sp gp tp) F (wz ST_TAILZ) fc None m' (seg_rom bsegs)
    /\ munch (Wem L) m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Section STC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 65536) (rt_live RT Σ).

Definition astC36_post (L : dlay) (s : deflate_state) (n1 nextlen curlen cnt : Z) (PB : arr) (PD BB BV : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x8 x12 x19 x22 x24 x25 x28 w m',
    ms' = MS (astR L (G_BV L) x5 x6 x7 x8 (wz n1) (wz BV) x12 (G_PD L) (G_BB L) (G_PB L) x19 (wz curlen) x22 x24 x25 (wz nextlen) x28 (wz BV) (H_BV L) (wz cnt) sp gp tp)
             F (wz ST_X36) fc None m' (seg_rom bsegs)
    /\ munch (Wem L) m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m'
    /\ EM m' L s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Lemma astC36 : forall (s : deflate_state) (bfc bdl : arr) (T mc n1 nextlen curlen cnt V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x5 x6 x7 x8 x10 x12 x19 x22 x24 x25 x28 x29 x30 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get bfc 16 -> l = arr_get bdl 16 ->
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  rw_cells bsegs m0 (bv_unsigned sp) (ast_slots L T mc) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 65536 <= bv_unsigned sp -> bv_unsigned sp + 192 <= 2^47 ->
  ct_readable (Wem L) m0 (dl_As L + 2748) bfc bdl 39 ->
  0 <= V < 32768 -> 0 <= l <= 16 -> 0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 65536) ->
  evt bsegs (astC36_post L s n1 nextlen curlen cnt (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) sp gp tp F fc m0)
      (MS (astR L (G_BV L) x5 x6 x7 x8 (wz n1) x10 x12 (G_PD L) (G_BB L) (G_PB L) x19 (wz curlen) x22 x24 x25 (wz nextlen) x28 x29 x30 (wz cnt) sp gp tp)
          F (wz ST_C36) fc None m (seg_rom bsegs)).
Proof using AF INs INb LAY.
  intros until m. intros EV El EMH HBB MI MU WM AM FRS SPs SPb SPH RDB RV Rl RBV RPD ROOM. unfold astR, ST_C36.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  apply (rw_cells_transport bsegs _ _ _ _ _ FRS) in MU as FR; [| exact WM| cbn [disjoint_from cells_size csize Nat.add ast_slots]; lia]. unfold ast_slots in FR.
  open_EM EMH.
  destruct (RDB m MU WM MI 16 ltac:(lia)) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  clear EV El.

  zstep. zstep. gN. zstep.
  ck3. sl.
  zstep. zstep. zs. rewrite (zx16_small l) by lia. zstep. sl.
  ck3. zs2. sl.
  zs. rewrite (zx16_small V) by lia.
  zstep. zs2. zs2. zs2. shl_g0. zs2. zs2. shl_g1.
  zstep. br_cases K.
  -
    gF. zstep. zstep. sl. zs. zs. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zstep.

    zstep. sl. zs2. try reg_as (BV + l + 0) (BV + l). reg_as (BV + l) (BV + l). zs.
    apply evt_done. unfold astC36_post, astR, ST_X36, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 12 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| exact LO].
  -
    gF. zstep. zstep. sl. zs. zs. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs.
    zstep. zstep. sl. zstep. zstep. sl.
    zstep. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. gX. gF.
    ck3. sl.
    pb_store Gpend PB 65536 (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zstep. sl. zstep. sl.
    zstep. zstep. rd_c2 GD 55%nat 1. zsb. zstep. zstep. zs.
    gF. zstep. zstep. zstep. gX. gF.
    ck3. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs.
    zstep. zs2. gF. zs2. gF.
    zstep. sl.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zstep. zstep. zs2. zs. gTi.

    zstep. sl. zs2. try reg_as (l + BV + -16 + 0) (BV + l - 16). reg_as (l + BV + -16) (BV + l - 16). zs.
    apply evt_done. unfold astC36_post, astR, ST_X36, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 12 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Lemma astX36 : forall (s : deflate_state) (T mc n1 nextlen curlen cnt : Z) (PB : arr) (PD BB BV : Z) (w : word) (m0 : mem)
    (x5 x6 x7 x8 x12 x19 x22 x24 x25 x28 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD w (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  rw_cells bsegs m0 (bv_unsigned sp) (ast_slots L T mc) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 65536 <= bv_unsigned sp -> bv_unsigned sp + 192 <= 2^47 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - 2 < BV -> PD + 2 <= 65536) -> 3 <= cnt < 32768 ->
  evt bsegs (astT_post L s n1 nextlen curlen (sbF_PB PB PD BB BV (cnt - 3) 2) (sbF_PD PD BV 2) (sbF_BB BB BV (cnt - 3) 2) (sbF_BV BV 2) sp gp tp F fc m0)
      (MS (astR L (G_BV L) x5 x6 x7 x8 (wz n1) (wz BV) x12 (G_PD L) (G_BB L) (G_PB L) x19 (wz curlen) x22 x24 x25 (wz nextlen) x28 (wz BV) (H_BV L) (wz cnt) sp gp tp)
          F (wz ST_X36) fc None m (seg_rom bsegs)).
Proof using AF INs INb LAY.
  intros until m. intros EMH HW MI MU WM AM FRS SPs SPb SPH RBV RPD ROOM Rcnt. unfold astR, ST_X36.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  apply (rw_cells_transport bsegs _ _ _ _ _ FRS) in MU as FR; [| exact WM| cbn [disjoint_from cells_size csize Nat.add ast_slots]; lia]. unfold ast_slots in FR.
  open_EM EMH.
  zstep.
  zstep. br_cases K.
  -
    gF. zstep. zstep. sl. zs. zstep. zstep. zstep. zs. zstep.
    sb_or w1 LO BB ltac:(rewrite lo16_sx16; exact HW). rewrite (nbv_eqm BB BV (cnt - 3) (65535 + cnt + -2) (cnt36_eqm cnt)) in LO.
    zs. zstep. zstep.

    zstep. zstep. sl. zs.
    apply evt_done. unfold astT_post, astR, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - 2) BV)) by lia. do 20 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| exact LO].
  -
    gF. zstep. zstep. zstep. zs2. rewrite (land16_c36 cnt) by lia.
    zs2. zs2. shl_g0. gF.
    zstep. zstep. sl. zs. zs. zstep.
    sb_or w1 LO BB ltac:(rewrite lo16_sx16; exact HW). rewrite (nbv_eqm BB BV (cnt - 3) (65535 + cnt + -2) (cnt36_eqm cnt)) in LO.
    zs.
    zstep. zstep. sl. zstep. zstep. sl.
    zstep. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. gX. gF.
    ck3. sl.
    pb_store Gpend PB 65536 (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (cnt - 3)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zstep. sl. zstep. sl.
    zstep. zstep. rd_c2 GD 55%nat 1. zsb. zstep. zstep. zs.
    gF. zstep. zstep. zstep. gX. gF.
    ck3. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (cnt - 3)) 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (cnt - 3))) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs.
    zstep. zs2. gF. zs2. gF.
    zstep. sl.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (cnt - 3) (16 - BV) ltac:(lia)) as RSH.
    zs2. zstep.

    zs. gF.
    zstep. zstep. sl. reg_as (BV + -14) (BV + 2 - 16). zs.
    apply evt_done. unfold astT_post, astR, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - 2) BV)) by lia. do 20 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Lemma astR36 : forall (s : deflate_state) (bfc bdl : arr) (T mc n1 nextlen curlen cnt V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x5 x6 x7 x8 x10 x12 x19 x22 x24 x25 x28 x29 x30 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get bfc 16 -> l = arr_get bdl 16 ->
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  rw_cells bsegs m0 (bv_unsigned sp) (ast_slots L T mc) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 65536 <= bv_unsigned sp -> bv_unsigned sp + 192 <= 2^47 ->
  ct_readable (Wem L) m0 (dl_As L + 2748) bfc bdl 39 ->
  0 <= V < 32768 -> 0 <= BV <= 16 -> 0 <= PD -> 3 <= cnt < 32768 ->
  sbs_ok 65536 (upd4 s PB PD BB BV) [(V, l); (cnt - 3, 2)] ->
  evt bsegs (astT_post L s n1 nextlen curlen
               (sbF_PB (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) (cnt - 3) 2) (sbF_PD (sbF_PD PD BV l) (sbF_BV BV l) 2)
               (sbF_BB (sbF_BB BB BV V l) (sbF_BV BV l) (cnt - 3) 2) (sbF_BV (sbF_BV BV l) 2) sp gp tp F fc m0)
      (MS (astR L (G_BV L) x5 x6 x7 x8 (wz n1) x10 x12 (G_PD L) (G_BB L) (G_PB L) x19 (wz curlen) x22 x24 x25 (wz nextlen) x28 x29 x30 (wz cnt) sp gp tp)
          F (wz ST_C36) fc None m (seg_rom bsegs)).
Proof using AF INs INb LAY.
  intros until m. intros EV El EMH HBB MI MU WM AM FRS SPs SPb SPH RDB RV RBV RPD Rcnt HSB.
  apply sbs_ok_cons_flat in HSB. destruct HSB as (Rl & ROOM & HSB2). apply sbs_ok_cons_flat in HSB2. destruct HSB2 as (_ & ROOM2 & _).
  pose proof (sbF_BV_range BV l RBV Rl) as RBV1. pose proof (sbF_PD_range PD BV l RPD) as RPD1.
  callA (astC36 s bfc bdl T mc n1 nextlen curlen cnt V l PB PD BB BV wbb m0).
  1:{ exact EV. } 1:{ exact El. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
  1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. } 1:{ exact RDB. } 1:{ exact RV. } 1:{ exact Rl. }
  1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. }
  clear MU WM MI EMH HBB.
  eapply (astX36 s T mc n1 nextlen curlen cnt); try eassumption; lia.
Qed.
End STC.
