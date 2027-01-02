(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_loop.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (14) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_loop.v, source md5
  , mover md5                                  *)
(* reloc-w5rta f5e9d3c3149848727125abdebc13a8d4 *)
(* [comment removed for export] *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV,
                        ffL, ffL_step, ffL_le0, loop_ok_step, loop_ok_le0, ff_loop_ffL, ff_ok_loop_ok).
Import Z_infl_c_pure.

Ltac fnorm := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop].

Section LOOP.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).
Local Notation xx := (ffx_of s c r).
Hypothesis DLOOK : dlookA_stmt RT X Σ s c r sv F fc.
Hypothesis IM28 : imsg_ptr haII MSG_ff_invalid_literal_length_code = 0x24e80.
(* n = 0: inflate_fast's room is a live chunk (for ff_headA's literal store) *)
Hypothesis OLV : out_live X.

Definition loop_postA (me : mem) (res : ffs * option (Z * option Z)) : machine_state -> Prop :=
  fun ms' => let '(f', mm) := res in
    exists x1 x5 x6 x9 x10 x11 x13 x15 x16 x19 x20 x21 x24 x25 x31 m',
      ms' = FFXA X s c r F fc f' x1 x5 x6 x9 x10 x11 x13 x15 x16 x19 x20 x21 x24 x25 x31 m'
      /\ munch (ffWbA X) me m' /\ wmono asegs me m' /\ mem_inv asegs m'
      /\ FFMAg X s c r sv (brk_s s mm) (brk_c c mm) f' m' /\ FINV (ixP X) s c f' /\ exit_ok f' = true.

Lemma ff_loopA : forall k n f (x1 x6 x10 x11 x13 x15 x16 x21 : word) (m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f -> FFMA X s c r sv f m ->
  n <= Z.of_nat k ->
  loop_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) n f = true ->
  evt asegs (loop_postA m (ffL xx s n f)) (FFLA X s c r F fc f PA_FF_LOOP x1 x6 x10 x11 x13 x15 x16 x21 m).
Proof.
  intros k; induction k as [|k IH]; intros n f x1 x6 x10 x11 x13 x15 x16 x21 m XO HSg HA HRS HT FI HM Hn LOK.
  { rewrite loop_ok_le0 in LOK by lia. discriminate LOK. }
  destruct (Z.le_gt_cases n 0) as [Hle|Hgt]; [rewrite loop_ok_le0 in LOK by lia; discriminate LOK|].
  rewrite loop_ok_step in LOK by lia. rewrite ffL_step by lia.
  destruct (trip_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) f) eqn:TOK; [|discriminate LOK].
  destruct (FFMA_split X s c r sv f m HM) as (HSM & (v0 & v24 & v48 & v56 & FR) & OUT & MI).
  pose proof HT as HT'.
  destruct HT' as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb).
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pin, Pout, Whas.
  pose proof HRS as HRS0. pose proof HT as HT0. Zg_inffast_defs.ffx_pose HRS0 HT0. clear HRS0 HT0.
  ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). pose proof HRS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.

  destruct XLay as (S0 & S8 & SLO & STOP & XLay). apply (id : _ -> hide _) in XLay. apply (id : _ -> hide _) in XFr. apply (id : _ -> hide _) in XAs.
  apply (id : _ -> hide _) in Rhold. apply (id : _ -> hide _) in Bin. apply (id : _ -> hide _) in Bout. apply (id : _ -> hide _) in Bwin.
  apply (id : _ -> hide _) in Wnone. apply (id : _ -> hide _) in Wz. apply (id : _ -> hide _) in HM.
  zhide.
  eapply evt_cut; [eapply (ff_headA RT AF X Σ s c r sv F fc DLOOK IM28 OLV f v0 v24 v48 v56 x1 x6 x10 x11 x13 x15 x16 x21 m m
                            XO HSg HA HRS HT FI HSM (munch_refl _ _) (wmono_refl _ _) FR OUT MI TOK)|].
  intros ms' TP. destruct (fast_trip xx s f) as [f'|f' md g].
  -
    destruct TP as (y1 & y6 & y10 & y11 & y13 & y15 & y16 & y21 & m' & -> & MU & WM & MI' & HM' & FI').
    pose proof FI' as (Gb & Gh & Gin & Gout & Gob & Gbytes).
    cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Gin, Gout.
    pose proof (ART_of_ffWbA RT AF X Σ m m' XO HSg HA MU WM) as HA'.
    apply (id : _ -> hide _) in Gh. apply (id : _ -> hide _) in Gbytes. apply (id : _ -> hide _) in HM'. apply (id : _ -> hide _) in IH.
    unfold FFLA, ff_spA, PA_FF_COND. zs. br_cases Kin.
    +
      replace (f_in f' <? x_last xx) with false in LOK |- * by (symmetry; apply Z.ltb_ge; lia). cbn [andb] in LOK |- *.
      unfold hide in *.
      apply evt_done. unfold loop_postA. do 16 eexists. split; [eapply FFXA_intro2; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact HM'|]. split; [exact FI'| exact LOK].
    + replace (f_in f' <? x_last xx) with true in LOK |- * by (symmetry; apply Z.ltb_lt; lia). cbn [andb] in LOK |- *.
      zs. br_cases Kout.
      *
        replace (f_out f' <? x_end xx) with true in LOK |- * by (symmetry; apply Z.ltb_lt; lia).
        unfold hide in *.
        eapply evt_mono.
        -- eapply evt_eq; [| eapply (IH (n - 1) f' _ _ _ _ _ _ _ _ m'); first [eassumption | lia] ].
           eapply FFLA_intro2; fnorm; unfold ff_spA; Zg_inffast_defs.ffreg.
        -- intros ms2 LP. unfold loop_postA in LP |- *. destruct (ffL xx s (n - 1) f') as [f2 mm].
           destruct LP as (z1 & z5 & z6 & z9 & z10 & z11 & z13 & z15 & z16 & z19 & z20 & z21 & z24 & z25 & z31 & m2 & -> & MU2 & WM2 & MI2 & HM2 & FI2 & XOK).
           do 16 eexists. split; [reflexivity|].
           split; [eapply munch_trans; [exact MU| exact MU2]|]. split; [eapply wmono_trans; [exact WM| exact WM2]|].
           split; [exact MI2|]. split; [exact HM2|]. split; [exact FI2| exact XOK].
      *
        replace (f_out f' <? x_end xx) with false in LOK |- * by (symmetry; apply Z.ltb_ge; lia).
        zs.
        unfold hide in *.
        apply evt_done. unfold loop_postA. do 16 eexists. split; [eapply FFXA_intro2; reflexivity|].
        split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact HM'|]. split; [exact FI'| exact LOK].
  -
    destruct TP as (y1 & y5 & y6 & y9 & y10 & y11 & y13 & y15 & y16 & y19 & y20 & y21 & y24 & y25 & y31 & m' & -> & MU & WM & MI' & HM' & FI').
    apply evt_done. unfold loop_postA. do 16 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact HM'|]. split; [exact FI'| exact LOK].
Qed.
End LOOP.

