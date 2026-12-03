(* reloc-zl14c eaa12985eaa34bb2910de5cdc71e554b *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Frame.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_c_tab Zg_infl_defs Zg_infl_iface Zg_inffast_defs Zg_inffast_exit Zg_inffast_copy Zg_inffast_win Zg_inffast_dist Zg_inffast_len.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem RefInffast17 RefInffast_run RefInflateOkb.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_bkit ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Zg_infl_defsA Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_inffastA_defs Zg_inffastA_dkit Zg_inffastA_brk Zg_inffastA_lit Zg_inffastA_len Zg_inffastA_head.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV,
                        ffL, ffL_step, ffL_le0, loop_ok_step, loop_ok_le0, ff_loop_ffL, ff_ok_loop_ok).
Import Z_infl_c_pure.

Ltac fnorm := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop].

Section LOOP.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : bv 32).
Local Notation xx := (ffx_of s c r).
Hypothesis DLOOK : dlookB_stmt RT X Σ s c r sv F fc.
Hypothesis DREF : drefB_stmt RT X Σ s c r sv F fc.
Hypothesis IM28 : imsg_ptr haII MSG_ff_invalid_literal_length_code = 0x24ca0.

Definition loop_postB (me : mem) (res : ffs * option (Z * option Z)) : machine_state -> Prop :=
  fun ms' => let '(f', mm) := res in
    exists x1 x5 x7 x8 x9 x10 x11 x14 x15 x17 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31 m',
      ms' = FFXB X s c r F fc f' x1 x5 x7 x8 x9 x10 x11 x14 x15 x17 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31 m'
      /\ munch (ffWbB X) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m'
      /\ FFMBg X s c r sv (brk_s s mm) (brk_c c mm) f' m' /\ FINV (ixP X) s c f' /\ exit_ok f' = true.

Lemma ff_loopB : forall k n f (x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 : word) (m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f -> FFMB X s c r sv f m ->
  n <= Z.of_nat k ->
  loop_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) n f = true ->
  evt bsegs (loop_postB m (ffL xx s n f)) (FFLB X s c r F fc f PB_FF_LOOP (wz 14) x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 m).
Proof.
  intros k; induction k as [|k IH]; intros n f x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 m XO HSg HA HRS HT FI HM Hn LOK.
  { rewrite loop_ok_le0 in LOK by lia. discriminate LOK. }
  destruct (Z.le_gt_cases n 0) as [Hle|Hgt]; [rewrite loop_ok_le0 in LOK by lia; discriminate LOK|].
  rewrite loop_ok_step in LOK by lia. rewrite ffL_step by lia.
  destruct (trip_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) f) eqn:TOK; [|discriminate LOK].
  destruct (FFMB_split X s c r sv f m HM) as (HSM & OUT & MI).
  pose proof HT as HT'.
  destruct HT' as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas).
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pin, Pout, Whas.
  pose proof HRS as HRS0. pose proof HT as HT0. Zg_inffast_defs.ffx_pose HRS0 HT0. clear HRS0 HT0.
  ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). pose proof HRS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  destruct XLay as (S0 & S8 & SLO & STOP & XLay). apply (id : _ -> hide _) in XLay. apply (id : _ -> hide _) in XFr. apply (id : _ -> hide _) in XAs.
  apply (id : _ -> hide _) in Rhold. apply (id : _ -> hide _) in Bin. apply (id : _ -> hide _) in Bout. apply (id : _ -> hide _) in Bwin.
  apply (id : _ -> hide _) in Wnone. apply (id : _ -> hide _) in Wz. apply (id : _ -> hide _) in HM.
  zhide.
  eapply evt_cut; [eapply (ff_headB RT AF X Σ s c r sv F fc DLOOK DREF IM28 f x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 m m
                            XO HSg HA HRS HT FI HSM (munch_refl _ _) (wmono_refl _ _) OUT MI TOK)|].
  intros ms' TP. destruct (fast_trip xx s f) as [f'|f' md g].
  -
    destruct TP as (y5 & y7 & y10 & y11 & y14 & y15 & y19 & y24 & y28 & y29 & y30 & m' & -> & MU & WM & MI' & HM' & FI').
    pose proof FI' as (Gb & Gh & Gin & Gout & Gob & Gbytes).
    cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Gin, Gout.
    pose proof (ART_of_ffWbB RT AF X Σ m m' XO HSg HA MU WM) as HA'.
    apply (id : _ -> hide _) in Gh. apply (id : _ -> hide _) in Gbytes. apply (id : _ -> hide _) in HM'. apply (id : _ -> hide _) in IH.
    unfold FFCB, ff_spB, PB_FF_COND. zs. zs. br_cases Kin.
    +
      replace (f_in f' <? x_last xx) with false in LOK |- * by (symmetry; apply Z.ltb_ge; lia). cbn [andb] in LOK |- *.
      unfold hide in *.
      apply evt_done. unfold loop_postB. do 21 eexists. split; [eapply FFXB_intro; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact HM'|]. split; [exact FI'| exact LOK].
    + replace (f_in f' <? x_last xx) with true in LOK |- * by (symmetry; apply Z.ltb_lt; lia). cbn [andb] in LOK |- *.
      zs. zs. br_cases Kout.
      *
        replace (f_out f' <? x_end xx) with true in LOK |- * by (symmetry; apply Z.ltb_lt; lia).
        unfold hide in *.
        eapply evt_mono.
        -- eapply evt_eq; [| eapply (IH (n - 1) f' _ _ _ _ _ _ _ _ _ _ m'); first [eassumption | lia] ].
           eapply FFLB_intro; fnorm; unfold ff_spB; Zg_inffast_defs.ffreg.
        -- intros ms2 LP. unfold loop_postB in LP |- *. destruct (ffL xx s (n - 1) f') as [f2 mm].
           destruct LP as (z1 & z5 & z7 & z8 & z9 & z10 & z11 & z14 & z15 & z17 & z19 & z21 & z22 & z23 & z24 & z27 & z28 & z29 & z30 & z31 & m2 & -> & MU2 & WM2 & MI2 & HM2 & FI2 & XOK).
           do 21 eexists. split; [reflexivity|].
           split; [eapply munch_trans; [exact MU| exact MU2]|]. split; [eapply wmono_trans; [exact WM| exact WM2]|].
           split; [exact MI2|]. split; [exact HM2|]. split; [exact FI2| exact XOK].
      *
        replace (f_out f' <? x_end xx) with false in LOK |- * by (symmetry; apply Z.ltb_ge; lia).
        zs.
        unfold hide in *.
        apply evt_done. unfold loop_postB. do 21 eexists. split; [eapply FFXB_intro; reflexivity|].
        split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact HM'|]. split; [exact FI'| exact LOK].
  -
    destruct TP as (y1 & y5 & y7 & y8 & y9 & y10 & y11 & y14 & y15 & y17 & y19 & y21 & y22 & y23 & y24 & y27 & y28 & y29 & y30 & y31 & m' & -> & MU & WM & MI' & HM' & FI').
    apply evt_done. unfold loop_postB. do 21 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact HM'|]. split; [exact FI'| exact LOK].
Qed.
End LOOP.
