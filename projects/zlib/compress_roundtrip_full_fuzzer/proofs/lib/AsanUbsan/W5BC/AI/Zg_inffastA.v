(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                       md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(*                           (          s1b): this text's conflict blocks resolved by                        (B steps kept, A's n = 0 lines placed; block 1 = OURS), for hand-back to               *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* [N4a]                     c14
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inffastA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (14) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inffastA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (14) *)
(* w5b-carry P4 (          ):
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inffastA.v from
  cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inffastA.v, source md5
  , moved md5                                  *)
(* reloc-p4cfb 9b2fe494e98f7535f8da7d3baa349725 *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5B.SliaPin.S_P_Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.FastEvent.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_tab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_win.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_dist.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_len.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastCtx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInffast17.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInffast_run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateOkb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_tabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inffastA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inffastA_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inffastA_pro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inffastA_exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inffastA_brk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inffastA_lit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inffastA_len.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inffastA_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inffastA_dodist.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_inffastA_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5B.SliaPin.S_P_Z_dkit.slia_P_Z_dkit. (* slia pin (
  applier): winner P/Z_dkit.v *)
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV,
                        ffL, ffL_step, ffL_le0, loop_ok_step, loop_ok_le0, ff_loop_ffL, ff_ok_loop_ok).

Section TOP.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Let IM28 : imsg_ptr haII MSG_ff_invalid_literal_length_code = (symaddr (Symbols.AsanUbsan.Sec.s_rodata + 0x14ba0)) :=
  eq_refl.

Let DLOOK : forall X Σ s c r sv F (fc : fcsr0), out_live X -> dlookB_stmt RT X Σ s c r sv F fc :=
  fun X Σ s c r sv F fc OLV => ffB_dlook_ok RT AF X Σ s c r sv F fc OLV.
Let DREF : forall X Σ s c r sv F (fc : fcsr0), out_live X -> drefB_stmt RT X Σ s c r sv F fc :=
  fun X Σ s c r sv F fc OLV => ffB_dref_ok RT AF X Σ s c r sv F fc OLV.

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
  intros X Σ s c r ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m HMEM HA XO HS OLV HRS HT FOK HAV6.   (* [N4a]         P4: HAV6 = the have >= 6 premise, consumed by ff_prologueB via eassumption *)
  pose proof HMEM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CPA & WM0). cbn [w_s w_c w_r] in CPA, WM0.
  pose proof HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb).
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

  eapply evt_cut; [eapply (ff_loopB (ALLOC := ALLOC) RT AF X Σ s c r sv F fc (DLOOK X Σ s c r sv F fc OLV) (DREF X Σ s c
    r sv F fc OLV) IM28 OLV (Z.to_nat N) N (ff0_of s c) _ _ _ _ _ _ _ _ _ _ m1 XO HS HA1 HRS HT FI0 HM1 ltac:(lia)
    LOK)|].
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

