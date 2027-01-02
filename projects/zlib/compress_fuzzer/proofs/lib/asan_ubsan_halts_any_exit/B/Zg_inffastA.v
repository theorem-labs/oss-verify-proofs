(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_inffast.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 75 of its 99 lines of code are new or changed and 30 lines of the source are left out. *)

(* Modified by Theorem Labs, 2026-12. Use the shared inflate_fast return contract. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded; comments are brought up to
   date. *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.Contracts.Stream Require FastEvent.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Frame.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_c_tab Zg_infl_defs Zg_infl_iface Zg_inffast_defs Zg_inffast_exit Zg_inffast_copy Zg_inffast_win Zg_inffast_dist Zg_inffast_len.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem RefInffast17 RefInffast_run RefInflateOkb RefInflateA_DIST1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Zg_infl_defsA Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zg_inffastA_defs Zg_inffastA_dkit Zg_inffastA_pro Zg_inffastA_exit Zg_inffastA_brk Zg_inffastA_lit Zg_inffastA_len Zg_inffastA_head Zg_inffastA_dodist Zg_inffastA_loop.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Import asan_ubsan_halts_any_exit.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV,
                        ffL, ffL_step, ffL_le0, loop_ok_step, loop_ok_le0, ff_loop_ffL, ff_ok_loop_ok).

Section TOP.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Let IM28 : imsg_ptr haII MSG_ff_invalid_literal_length_code = 0x24ce0 := eq_refl.   (* IMSGS[18] of Z_iimgA *)

Let DLOOK : forall X Σ s c r sv F fc, dlookB_stmt RT X Σ s c r sv F fc :=
  fun X Σ s c r sv F fc => ffB_dlook_ok RT AF X Σ s c r sv F fc.
Let DREF : forall X Σ s c r sv F fc, drefB_stmt RT X Σ s c r sv F fc :=
  fun X Σ s c r sv F fc => ffB_dref_ok RT AF X Σ s c r sv F fc.

Lemma CP_agree_ffWA : forall X Σ (m0 m m' : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> agree_on (CP X) m0 m -> munch (ffWA X) m m' ->
  agree_on (CP X) m0 m'.
Proof.
  intros X Σ m0 m m' XO HS HA AG MU. apply (CP_agree RT AF X Σ m0 m m' (ffWA X) XO HS HA AG MU).
  pose proof (xo_stack _ XO) as XSt. unfold ffWA, ix_W. intros lo hi x [E|[E|[E|[E|[]]]]] R; injection E as <- <-.
  - left. lia.
  - right. cbn [outside]. intros (H & _). apply H. lia.
  - right. cbn [outside]. intros (_ & H & _). apply H. lia.
  - right. cbn [outside]. intros (_ & _ & H & _). apply H. lia.
Qed.

Theorem inflate_fast_proofA : inflate_fast_specA RT.
Proof.
  intros X Σ s c r ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m HMEM HA XO HS HRS HT FOK.
  pose proof HMEM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CPA & WM0). cbn [w_s w_c w_r] in CPA, WM0.
  pose proof HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas).
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pin, Pout, Bout.
  pose proof HRS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6). ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8).
  pose proof HRS as HRS0. pose proof HT as HT0. Zg_inffast_defs.ffx_pose HRS0 HT0. clear HRS0 HT0.
  set (sv := mkFS ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).

  assert (FI0 : FINV (ixP X) s c (ff0_of s c)).
  { unfold FINV, ff0_of. cbn [f_bits f_hold f_in f_out f_ob ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush].
    rewrite <- Q5, <- Q6 in *. rewrite Q3 in *. repeat (split; [lia|]). exact Bout. }
  set (N := 8 * ic_avail_in c + ic_avail_out c + 80).
  assert (LOK : loop_ok (ffx_of s c r) s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) N (ff0_of s c) = true)
    by (rewrite <- ff_ok_loop_ok; exact FOK).
  assert (Hct : 0 < ctab_size (is_lencode s)).
  { pose proof LOK as L1. rewrite loop_ok_step in L1 by lia.
    destruct (trip_ok (ffx_of s c r) s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) (ff0_of s c)) eqn:TOK; [| discriminate L1].
    unfold trip_ok in TOK. apply andb_prop in TOK. destruct TOK as [_ TOK]. cbv zeta in TOK. apply andb_prop in TOK. destruct TOK as [TI _].
    apply Z.ltb_lt in TI. rewrite ctab_size_len.
    assert (HL : 0 <= Z.land (f_hold (fpull2_if (ffx_of s c r) (ff0_of s c))) (x_lmask (ffx_of s c r)))
      by (first [apply Z.land_nonneg; right; lia | rewrite Z.land_comm; apply Z.land_nonneg; lia]). lia. }

  eapply evt_cut; [eapply (ff_prologueB RT AF X Σ s c r); eassumption|].
  intros ms1 (y6 & y7 & y10 & y11 & y14 & y15 & y24 & y28 & y29 & y30 & m1 & -> & MU1 & WM1 & MI1 & HM1 & ST1). fold sv in HM1.
  assert (SUB1 : sub_fp [(ff_spB X, ff_spB X + 272)] (ffWA X)).
  { unfold sub_fp, ffWA, ff_spB. cbn [outside]. intros x (O1 & _). split; [lia| exact I]. }
  pose proof (ART_ffWA RT AF X Σ m m1 XO HS HA (munch_weaken _ _ _ _ SUB1 MU1) WM1) as HA1.

  eapply evt_cut; [eapply (ff_loopB RT AF X Σ s c r sv F fc (DLOOK X Σ s c r sv F fc) (DREF X Σ s c r sv F fc) IM28 (Z.to_nat N) N (ff0_of s c) _ _ _ _ _ _ _ _ _ _ m1 XO HS HA1 HRS HT FI0 HM1 ltac:(lia) LOK)|].
  intros ms2 LP. unfold loop_postB in LP.
  destruct (ffL (ffx_of s c r) s N (ff0_of s c)) as [f' mm] eqn:EL.
  destruct LP as (z1 & z5 & z7 & z8 & z9 & z10 & z11 & z14 & z15 & z17 & z19 & z21 & z22 & z23 & z24 & z27 & z28 & z29 & z30 & z31 & m2 & -> & MU2 & WM2 & MI2 & HM2 & FI2 & XOK).
  pose proof (ART_of_ffWbB RT AF X Σ m1 m2 XO HS HA1 MU2 WM2) as HA2.
  pose proof (FSTATB_munch RT AF X Σ s r m1 m2 XO HS HA1 ST1 MU2 WM2) as ST2.
  assert (SUB2 : sub_fp (ffWbB X) (ffWA X)) by apply ffWbB_sub_WA.
  assert (MU02 : munch (ffWA X) m m2).
  { eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB1 MU1)| exact (munch_weaken _ _ _ _ SUB2 MU2)]. }
  pose proof (CP_agree_ffWA X Σ (ix_m0 X) m m2 XO HS HA CPA MU02) as CPA2.
  assert (WM02 : wmono bsegs (ix_m0 X) m2) by (eapply wmono_trans; [eapply wmono_trans; [exact WM0| exact WM1]| exact WM2]).

  eapply evt_mono; [eapply (ff_exitB RT AF X Σ s c r sv f' mm); first [eassumption]|].
  intros ms3 (w5 & w6 & w7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w28 & w29 & w30 & w31 & m3 & -> & MU3 & WM3 & MI3 & HIM).

  assert (SUB3 : sub_fp [(il_S (ix_L X), il_S (ix_L X) + 40); (il_As (ix_L X) + 96, il_As (ix_L X) + 108)] (ffWA X)).
  { unfold sub_fp, ffWA. cbn [outside]. intros x (_ & O2 & O3 & _). split; [lia| split; [lia| exact I]]. }
  unfold inflate_fast_postA. subst sv. cbn [fs_ra fs_x8 fs_x9 fs_x18 fs_x19 fs_x20 fs_x21 fs_x22 fs_x23 fs_x24 fs_x25 fs_x26 fs_x27].
  do 18 eexists. split; [reflexivity|].
  assert (EIF : inflate_fast (mkW s c r) = ff_post s c r (ffx_of s c r) (ff_fin f') mm).
  { rewrite inflate_fast_eq. rewrite ff_loop_ffL. fold N. rewrite EL. reflexivity. }
  rewrite EIF. split; [exact HIM|].
  split; [exact (ART_ffWA RT AF X Σ m2 m3 XO HS HA2 (munch_weaken _ _ _ _ SUB3 MU3) WM3)|].
  split; [eapply munch_trans; [exact MU02| exact (munch_weaken _ _ _ _ SUB3 MU3)]|].
  split; [eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]|].
  destruct FI2 as (Gb & Gh & Gin & Gout & Gob & Gbytes).
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Gin, Gout, Gob, Gbytes.
  cbv beta iota zeta delta [FastEvent.shadow FastEvent.observe FastEvent.progress].
  unfold ff_post, ff_fin; destruct mm as [[md [g|]]|];
    cbn [w_c ic_input ic_outbuf ic_next_out icset_outbuf icset_next_in icset_next_out icset_avail_in icset_avail_out icset_msg
         f_ob f_out f_in f_bits f_hold fset_in fset_bits fset_hold];
    (split; [reflexivity|]); (split; [exact Gob|]); (split; [lia|]); exact Gbytes.
Qed.
End TOP.
