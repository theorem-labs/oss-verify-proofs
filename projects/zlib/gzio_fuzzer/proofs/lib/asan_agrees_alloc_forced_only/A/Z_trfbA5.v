(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_fb2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 122 of its 150 lines of code are new or changed and 92 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_trfbA5.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_tr_cb3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel CompressModel FlushBlockModel RefFlushBlk13.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env ZA_trkit ZA_trrod ZA_tremit Z_trcbA1 Z_trcbA4 Z_trcbA5 Z_trinitA Z_trees_iface Z_trbtA_iface Z_trfbA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section SITE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 65536) (rt_live RT Σ).

Definition tfb_ssiteA_post (s : deflate_state) (last : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x6 x7 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x10 x11 x12 x13 x14 x15 x17 wbb m',
    ms' = MS (mkR x1 sp gp tp x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 x13 x14 x15 (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
                  (wz last) x19 x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x9d9f4) fc None m' (seg_rom asegs)
    /\ munch (Wem L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_ssiteA : forall (s : deflate_state) (last : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x10 x11 x12 x14 x15 x17 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 <= last <= 1 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= 65536) ->
  evt asegs (tfb_ssiteA_post s last (sbF_PB PB PD BB BV (2 + last) 3) (sbF_PD PD BV 3) (sbF_BB BB BV (2 + last) 3) (sbF_BV BV 3)
                x1 sp gp tp x6 x7 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 F fc m0)
      (MS (mkR x1 sp gp tp x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 (wz BV) x14 x15 (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
               (wz last) x19 x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz TFB_STA) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY.
  intros until m. intros EMH HBB MI MU WM AM Rl RBV RPD ROOM. unfold TFB_STA.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  zs2. zs2. reg_as (last + 2) (2 + last). zstep. zstep. br_cases K.
  -
    zstep. ck3. sl. zs2. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zstep.
    zstep. sl. zs.
    apply evt_done. unfold tfb_ssiteA_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    zstep. ck3. sl. zs2. zstep. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs. zstep. zstep. sl.
    zstep. ck3. sl.
    zs. zs. zs. zs. zs.
    ck3. sl.
    pb_store Gpend PB 65536 (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (2 + last)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (2 + last)) 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (2 + last))) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zs. zs. zs. rewrite ?(Z.mod_small (2 + last) 65536) by lia.
    zs2. zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (2 + last) (16 - BV) ltac:(lia)) as RSH.
    zs. zstep. zstep.
    zstep. sl. reg_as (BV + -13) (BV + 3 - 16). zs.
    apply evt_done. unfold tfb_ssiteA_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.
End SITE.

Section STAGE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : tfb_ctxA RT Σ0 L buf len last lo r me.

Lemma send_bits_flat : forall X V l, send_bits X V l = upd4 X (sbF_PB (ds_pending_buf X) (ds_pending X) (ds_bi_buf X) (ds_bi_valid X) V l) (sbF_PD (ds_pending X) (ds_bi_valid X) l)
                                                        (sbF_BB (ds_bi_buf X) (ds_bi_valid X) V l) (sbF_BV (ds_bi_valid X) l).
Proof using. intros. rewrite <- (upd4_self X) at 1. apply send_bits_sbF. Qed.

Lemma tfb_staA : forall Σ c Q X Y,
  RefFlushBlk13.stat_ok 65536 last X -> BINV 65536 X ->
  Y = compress_block (send_bits X (2 + last) 3) static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl ->
  TK_IB RT Σ0 L buf len last lo r me TFB_RI2 Σ c Q Y -> TK_STA RT Σ0 L buf len last lo r me Σ c Q X.
Proof using AF CTX.
  intros Σ c Q X Y (ROOM & CBOK & Rsn & Rlb) BI EY K. unfold TK_STA. intros F fc. intros until j. intros m TI0. unfold TFB_STA.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof CTX as [_ _ _ _ _ BEL' _ _ LV _ _ _ _ BOK RL RLA]. below_openA BEL'.
  assert (LV' : forall cc, In cc (dchunks L) -> In cc (rt_live RT Σ)) by (intros cc Hcc; rewrite LVe; exact (LV cc Hcc)).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV'; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LV'; left; reflexivity).
  destruct DR as [DZ ST]. pose proof BI as (RBV & RBB & RPD). lay_openA LAY.
  pose proof (la_Ss _ _ LAY) as SPs. pose proof (la_Sb _ _ LAY) as SPb. unfold apart in SPs, SPb.
  open_DST ST. pose proof (ln_pend _ LENS) as LNP.
  pose proof (EM_of_groups _ _ _ GA GD Gpend LNP) as EMH.
  assert (SUB : sub_fp (Wem L) (tfW L lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (SUB2 : sub_fp [(lo, bv_unsigned (r_sp r) + -112); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] (tfW L lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (AM : forall m', munch (Wem L) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. exact (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m' (munch_weaken _ _ _ _ SUB MU') WM'). }
  unfold sb_room, Buf_size in ROOM.
  eapply evt_cut; [eapply (tfb_ssiteA RT AF Σ L LAY INs INb X last _ _ _ _ (wz (ds_bi_buf X)) m);
    [exact EMH| apply lo16_unsigned_wz| exact (de_mi _ _ _ _ _ _ ENV)| apply munch_refl| apply wmono_refl| exact AM| exact RLA| exact RBV| lia| intros; apply ROOM; lia]|].
  intros ms' (y5 & y10 & y11 & y12 & y13 & y14 & y15 & y17 & wbb & m1 & -> & MU1 & WM1 & MI1 & EMf & HBB).
  destruct (EM_to_groups _ _ _ _ _ _ _ _ _ EMf (le2_wz_mod _ _ HBB) eq_refl) as (HA & HD & HP). clear GA GD Gpend EMH.
  tr_groupsA MU1.
  assert (ST1 : DST haI asegs m1 L (send_bits X (2 + last) 3)).
  { rewrite send_bits_flat. cb_closeA HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS LAY0. close_lens_sbF LENS. }
  clear HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead EMf.
  pose proof (AM m1 MU1 WM1) as HA1.
  assert (STK1 : stk asegs m1 lo (bv_unsigned (r_sp r) + -112)) by exact (stk_wmono' m m1 _ _ (de_stk _ _ _ _ _ _ ENV) WM1).
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply evt_cut; [eapply (compress_block_specA RT AF Σ L (send_bits X (2 + last) 3) static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl
                             Z_STATIC_LTREE Z_STATIC_DTREE Z_STATIC_LTREE 1152 Z_STATIC_DTREE 120 lo)|].
  1:{ exact ST1. } 1:{ exact MI1. } 1:{ exact (af_client_consts RT AF Σ m1 HA1). } 1:{ exact HA1. } 1:{ exact (de_low _ _ _ _ _ _ ENV). } 1:{ exact LV'. }
  1:{ rewrite EU. exact STK1. } 1:{ rewrite EU. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ eapply ct_readable_ro; [apply rod_static_ltree| lia]. } 1:{ eapply ct_readable_ro; [apply rod_static_dtree| lia]. }
  1:{ unfold Z_STATIC_LTREE; lia. } 1:{ unfold Z_STATIC_LTREE; lia. } 1:{ unfold Z_STATIC_DTREE; lia. } 1:{ unfold Z_STATIC_DTREE; lia. }
  1:{ reflexivity. } 1:{ reflexivity. }
  1:{ exact (shz_or_lits RT AF Σ _ _ 1152 acc_lits_static_ltree ltac:(unfold Z_STATIC_LTREE; lia) eq_refl eq_refl ltac:(lia)). } 1:{ lia. } 1:{ lia. }
  1:{ exact (shz_or_lits RT AF Σ _ _ 120 acc_lits_static_dtree ltac:(unfold Z_STATIC_DTREE; lia) eq_refl eq_refl ltac:(lia)). } 1:{ lia. } 1:{ lia. }
  1:{ intros i _. pose proof (TreesTab.static_ltree_fc_bound i). lia. } 1:{ intros i _. pose proof (TreesTab.static_dtree_fc_bound i). lia. }
  1:{ exact CBOK. } 1:{ rewrite send_bits_flat, P.Z_tr_cb3.upd4_lit_bufsize. lia. } 1:{ rewrite send_bits_flat, P.Z_tr_cb3.upd4_sym_next. lia. } 1:{ rewrite send_bits_flat, P.Z_tr_cb3.upd4_sym_next. lia. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  intros ms2 (u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & ST2).
  rewrite (ret_pc_even TFB_RC1) by (unfold TFB_RC1; lia). unfold TFB_RC1. rewrite EU in MU2, STK2.
  zstep. zstep.
  rewrite <- EY in ST2. eapply K.
  apply (tinvA_silent RT Σ0 L buf len last lo r me AF CTX Σ c X j m m2 Y j TI0).
  - eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB MU1)| exact (munch_weaken _ _ _ _ SUB2 MU2)].
  - exact (wmono_trans _ _ _ _ WM1 WM2).
  - exact MI2.
  - exact STK2.
  - split; [| exact ST2]. rewrite EY, (k_compress_block _ _ _ keeps_strm eq_refl), (k_send_bits _ _ _ keeps_strm eq_refl).
    eapply dzs_munch; [exact DZ| exact MU2| cbn [disjoint_from]; lia].
  - eapply rw_cells_transport; [eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| cbn [cells_size csize Nat.add disjoint_from]; lia]| exact MU2| exact WM2| cbn [cells_size csize Nat.add disjoint_from]; lia].
Qed.
End STAGE.
