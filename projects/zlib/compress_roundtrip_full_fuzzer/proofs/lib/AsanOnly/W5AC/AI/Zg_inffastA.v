(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Use the shared inflate_fast return contract. *)
(* [K504]                         (          s3): over a16's pre-pin LAYA copy         , inflate_fast is proved
   generic in the caller's frame slot 504 ([inflate_fast_proofAv]: pre IMEMg (iframeKv v504), post IMEMg (iframeFv v504),
   by the same script over the generic prologue / exit and [FSTATv_munch] of the NEW Zg_inffastA_dkitv).  Its two instances:
   [inflate_fast_proofA] (Zg_infl_ifaceA's spec, the K frame: v504 := (As + 56) >> 3) and [inflate_fast_proofA504]
   (       's Zg_infl_iface504A spec, the 504-only frame of g-residue's Zg_infl_t_kitA: v504 open, 488 at home). *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (14) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA.v,
  source md5                                 , mover md5                                  *)
(* reloc-w5rta 6cb0ad460430ae4fa9c6f971eb37cafb *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.FastEvent.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.InflateFast
  ubsan_halts.Z.InffastModel ubsan_halts.Z.InffastCtx ubsan_halts.Z.InffastSafe ubsan_halts.Z.InffastMem
  ubsan_halts.Z.RefInffast17 ubsan_halts.Z.RefInffast_run ubsan_halts.Z.RefInflateOkb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_tabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_pro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_brk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_lit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_len.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_dlook.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_t_kitA.   (*
  [K504] iframeK504 / IMEMK504 *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_dkitv.   (*
  [K504] FSTATv_munch *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_iface504A.   (*
  [K504] inflate_fast_specA504 *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dkit.slia_P_Z_dkit. (* slia pin (        applier):
  winner P/Z_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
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

Let IM28 : imsg_ptr haII MSG_ff_invalid_literal_length_code = 0x24e80 := eq_refl.
Let IM29 : imsg_ptr haII MSG_ff_invalid_distance_code = 0x24e40 := eq_refl.
Let IM30 : imsg_ptr haII MSG_ff_invalid_distance_too_far_back = 0x24e00 := eq_refl.

Let DLOOK : forall X Σ s c r sv F (fc : fcsr0), out_live X -> dlookA_stmt RT X Σ s c r sv F fc :=
  fun X Σ s c r sv F fc OLV => ff_dlookA RT AF X Σ s c r sv F fc IM29 IM30 OLV.

(* [K504] Zg_infl_ifaceA's inflate_fast_postA with the post's frame generic in slot 504 *)
Definition inflate_fast_postAv (v504 : word) (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs)
    (ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F' (fc' : fcsr0) m',
    ms' = MS (mkR ra (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F' (ret_pc ra) fc' None m' (seg_rom asegs)
    /\ FastEvent.post
       (FastEvent.shadow (IMEMg (iframeFv v504) X) m (outside (ffWA X))
         (ART RT Σ) (wmono asegs m))
       LOAD w_c (FastEvent.progress ic_input ic_outbuf ic_next_out arr_len arr_get)
       c (inflate_fast (mkW s c r)) m'.

(* [K504] inflate_fast at any value of the caller's slot 504 (inffast never touches the caller's frame) *)
Theorem inflate_fast_proofAv : forall (v504 : word) (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs)
         (ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem),
    IMEMg (iframeKv v504) X (mkW s c r) m -> ART RT Σ m -> ix_ok X -> IΣ RT X Σ ->
    out_live X ->
    ff_restored s c r -> ff_typed (ixP X) s c r -> ff_ok s c r = true ->
    evt asegs (inflate_fast_postAv v504 X Σ s c r ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 m)
      (MS (mkR ra (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 (wz (il_S (ix_L X))) (wz (ir_out r)) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz ZA_INFFAST) fc None m (seg_rom asegs)).
Proof.
  intros v504 X Σ s c r ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m HMEM HA XO HS OLV HRS HT FOK.
  pose proof HMEM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CPA & WM0). cbn [w_s w_c w_r] in CPA, WM0.
  pose proof HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb).
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pin, Pout, Bout.
  pose proof HRS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6). ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8).
  set (sv := mkFS ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).

  eapply evt_cut; [eapply (ff_prologueAv RT AF v504 X Σ s c r); eassumption|].   (* [K504] *)
  intros ms1 (y1 & y6 & y10 & y11 & y13 & y15 & y16 & y21 & m1 & -> & MU1 & WM1 & MI1 & HM1 & ST1). fold sv in HM1.
  assert (SUB1 : sub_fp [(ff_spA X, ff_spA X + 240)] (ffWA X)).
  { unfold sub_fp, ffWA, ff_spA. cbn [outside]. intros x (O1 & _). split; [lia| exact I]. }
  pose proof (ART_ffWA RT AF X Σ m m1 XO HS HA (munch_weaken _ _ _ _ SUB1 MU1) WM1) as HA1.

  assert (FI0 : FINV (ixP X) s c (ff0_of s c)).
  { unfold FINV, ff0_of. cbn [f_bits f_hold f_in f_out f_ob ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush].
    rewrite <- Q5, <- Q6 in *. rewrite Q3 in *. repeat (split; [lia|]). exact Bout. }
  set (N := 8 * ic_avail_in c + ic_avail_out c + 80).
  assert (LOK : loop_ok (ffx_of s c r) s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) N (ff0_of s c) = true)
    by (rewrite <- ff_ok_loop_ok; exact FOK).
  eapply evt_cut; [eapply (ff_loopA (ALLOC := ALLOC) RT AF X Σ s c r sv F fc (DLOOK X Σ s c r sv F fc OLV) IM28 OLV
    (Z.to_nat N) N (ff0_of s c) _ _ _ _ _ _ _ _ m1 XO HS HA1 HRS HT FI0 HM1 ltac:(lia) LOK)|].
  intros ms2 LP. unfold loop_postA in LP.
  destruct (ffL (ffx_of s c r) s N (ff0_of s c)) as [f' mm] eqn:EL.
  destruct LP as (z1 & z5 & z6 & z9 & z10 & z11 & z13 & z15 & z16 & z19 & z20 & z21 & z24 & z25 & z31 & m2 & -> & MU2 & WM2 & MI2 & HM2 & FI2 & XOK).
  pose proof (ART_of_ffWbA RT AF X Σ m1 m2 XO HS HA1 MU2 WM2) as HA2.
  pose proof (FSTATv_munch RT AF v504 X Σ s r m1 m2 XO HS HA1 ST1 MU2 WM2) as ST2.   (* [K504] Zg_inffastA_dkitv *)
  assert (SUB2 : sub_fp (ffWbA X) (ffWA X)) by (apply ffWbA_sub_WA; unfold ff_spA; lia).
  assert (MU02 : munch (ffWA X) m m2).
  { eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB1 MU1)| exact (munch_weaken _ _ _ _ SUB2 MU2)]. }
  pose proof (CP_agree_ffWA RT AF X Σ (ix_m0 X) m m2 XO HS HA CPA MU02) as CPA2.
  assert (WM02 : wmono asegs (ix_m0 X) m2) by (eapply wmono_trans; [eapply wmono_trans; [exact WM0| exact WM1]| exact WM2]).

  eapply evt_mono; [eapply (ff_exitAv RT AF v504 X Σ s c r sv f' mm); first [eassumption]|].   (* [K504] *)
  intros ms3 (w5 & w6 & w7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w28 & w29 & w30 & w31 & m3 & -> & MU3 & WM3 & MI3 & HIM).

  assert (SUB3 : sub_fp [(il_S (ix_L X), il_S (ix_L X) + 40); (il_As (ix_L X) + 96, il_As (ix_L X) + 108)] (ffWA X)).
  { unfold sub_fp, ffWA. cbn [outside]. intros x (_ & O2 & O3 & _). split; [lia| split; [lia| exact I]]. }
  unfold inflate_fast_postAv. subst sv.   (* [K504] *) cbn [fs_ra fs_x8 fs_x9 fs_x18 fs_x19 fs_x20 fs_x21 fs_x22 fs_x23 fs_x24 fs_x25 fs_x26 fs_x27].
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

(* [K504] the K frame (Zg_infl_ifaceA): v504 := (As + 56) >> 3, where iframeKv / iframeFv are iframeK / iframeF *)
Theorem inflate_fast_proofA : inflate_fast_specA RT.
Proof.
  intros X Σ s c r ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m HMEM HA XO HS OLV HRS HT FOK.
  eapply evt_mono; [exact (inflate_fast_proofAv (v504_home X) X Σ s c r ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m
                             (IMEMK_v X _ m HMEM) HA XO HS OLV HRS HT FOK)|].
  intros ms (x5' & x6' & x7' & x10 & x11 & x12' & x13' & x14' & x15' & x16' & x17' & x28' & x29' & x30' & x31' & F' & fc' & m' & E & HM & R).
  exists x5', x6', x7', x10, x11, x12', x13', x14', x15', x16', x17', x28', x29', x30', x31', F', fc', m'.
  split; [exact E|]. split; [exact (IMEMFv_home X _ m' HM)| exact R].
Qed.

(* [K504] the 504-only frame (       's Zg_infl_iface504A over g-residue's iframeK504): v504 is the caller's own *)
Theorem inflate_fast_proofA504 : inflate_fast_specA504 RT.
Proof.
  intros X Σ s c r ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m HMEM HA XO HS OLV HRS HT FOK.
  destruct HMEM as (HF & HR). destruct HF as (r0 & v504 & j0 & j112 & j512 & j520 & EQ & HF).
  assert (HMv : IMEMg (iframeKv v504) X (mkW s c r) m).
  { split; [| exact HR]. exists r0, j0, j112, j512, j520. split; [exact EQ| exact HF]. }
  eapply evt_mono; [exact (inflate_fast_proofAv v504 X Σ s c r ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m
                             HMv HA XO HS OLV HRS HT FOK)|].
  intros ms (x5' & x6' & x7' & x10 & x11 & x12' & x13' & x14' & x15' & x16' & x17' & x28' & x29' & x30' & x31' & F' & fc' & m' & E & HM & R).
  exists x5', x6', x7', x10, x11, x12', x13', x14', x15', x16', x17', x28', x29', x30', x31', F', fc', m'.
  split; [exact E|]. split; [| exact R].
  destruct HM as (HF' & HR'). split; [| exact HR'].
  destruct HF' as (r1 & k0 & k112 & k512 & k520 & EQ' & HF'). exists r1, v504, k0, k112, k512, k520. split; [exact EQ'| exact HF'].
Qed.
End TOP.
