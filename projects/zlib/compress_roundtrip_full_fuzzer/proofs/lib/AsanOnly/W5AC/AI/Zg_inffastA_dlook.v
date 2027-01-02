(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_dlook.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (13) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_dlook.v, source md5
  , mover md5                                  *)
(* reloc-w5rta 54b83c34439524d7366a04f83bec07b0 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Zg_inffast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_win.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_dist.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateOkb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST1.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_copy2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_copy3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_win.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_tabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_dist.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_brk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_dodist.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27).
Import Zg_inffast_copy (srcn, srcn_succ, srcn_le, OBT, obt_step, icset_outbuf_twice, ic_outbuf_set).
Import Z_infl_c_pure.
Import Zg_inffast_model (w3_shape, copy_op_shape, cblit_len2).
Import Zg_inffast_win (ff_place, ff_place_eq, pl_out, pl_leg1, pl_leg2a, pl_leg2b, pl_leg1_shape, pl_leg2a_shape, pl_leg2b_shape).

Import Zg_inffast_defs (FINV).
Import Zg_inffast_dist (dodist_S, dodist_ok_S, ff_dlres, ff_dlok, finv_pull2, lor16_small).

Local Ltac ffregA :=
  first [ reflexivity | f_equal; lia
        | f_equal; rewrite ?ffromA_add, ?ffromA_succ, ?Z2Nat.id by lia; lia
        | f_equal; unfold ffromA; cbn [faddr]; lia
        | Zg_inffast_defs.ffreg ].
Ltac fnorm := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop].
Tactic Notation "fnorm" "in" hyp(H) := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop] in H.
Local Ltac bfact H := first [apply Z.leb_le in H | apply Z.ltb_lt in H | apply Z.ltb_ge in H | apply Z.leb_gt in H].

Section RTS.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Section DLOOK.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).
Local Notation xx := (ffx_of s c r).
Hypothesis IM29 : imsg_ptr haII MSG_ff_invalid_distance_code = 0x24e40.
Hypothesis IM30 : imsg_ptr haII MSG_ff_invalid_distance_too_far_back = 0x24e00.
(* n = 0: inflate_fast's room is a live chunk (for ff_dodistA's copies) *)
Hypothesis OLV : out_live X.

Local Ltac dl_open HSg HRS HT FI HSM XO :=
  ix_openk XO; pose proof HSg as (LV & FRS & SP0); Zg_inffast_defs.ffx_pose HRS HT;
  pose proof FI as (Fb & Fh & Fin & Fout & Fob & Fbytes);
  pose proof HRS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6);
  pose proof HT as (Pin & Pout & Rn & Rhv & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin' & Rbb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas' & Fwb');
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush Z_infl_defs.ix_wb] in Pin, Pout, Whas', Fwb';
  pose proof HSM as (GA & GT & ZS & Gc & Gwin & IN & ARR & LAY & ZSH).
Local Ltac cg0_chk HA3 INs CPD xv o i2 :=
  lazymatch xv with Z_to_bv 64 ?E => lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    let RS := fresh "RS" in
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_tabA.code_granule0
      (ALLOC := ltac:(typeclasses eauto)) RT AF Σ mm (ix_L X) (is_distcode s) i2 o E HA3 INs ltac:(lia) CPD ltac:(lia)
      ltac:(lia) ltac:(lia)) as RS;
    zs; zs; zs; clear RS end end.
Local Ltac cg0_x6 HA3 INs CPD o i2 :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_kitA.with_regs ltac:(fun x1 x2 x3
  x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 => cg0_chk
  HA3 INs CPD x6 o i2).
Local Ltac cg0_x11 HA3 INs CPD o i2 :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_kitA.with_regs ltac:(fun x1 x2 x3
  x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 => cg0_chk
  HA3 INs CPD x11 o i2).

Lemma ff_dlookA : forall f v0 v24 (x1 x6 x10 x11 x13 x15 x16 x21 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f -> FFMsA X s c me ->
  munch (ffWl X) me m -> wmono asegs me m ->
  FRMA X s c r sv v0 v24 (wz (Z.shiftr (il_S (ix_L X) + 32) 3 + SHB)) (wz (il_S (ix_L X) + 24)) m -> FOUT X c (f_ob f) (f_out f) m -> mem_inv asegs m ->
  ff_dlok s c r f = true -> 0 <= f_len f < 2^32 ->
  evt asegs (TPOSTA X s c r sv F fc me (ff_dlres s c r f))
    (FFDA X s c r F fc f PA_FF_DLOOK x1 x6 (wz (f_len f)) x10 x11 x13 x15 x16 (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) x21 m).
Proof.
  intros f v0 v24 x1 x6 x10 x11 x13 x15 x16 x21 me m XO HSg HA HRS HT FI HSM MU WM FR OUT MI DOK Rlen.
  dl_open HSg HRS HT FI HSM XO.
  assert (RH64 : 0 <= f_hold f < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 Fh)|]; apply Z.pow_le_mono_r; lia).
  unfold ff_dlres. unfold ff_dlok, pull2_ok in DOK. cbv zeta in DOK. unfold fpull2_if in DOK |- *.
  assert (EDM : x_dmask xx = zmask (is_distbits s)) by reflexivity.
  unfold FFDA, PA_FF_DLOOK, FRMA, ff_frame_cellsA, FOUT in *. unfold ff_spA in *.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ffWl X) me m' -> wmono asegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_of_ffWl RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (icodes_now X s c me m XO HSM MU) as Gc'.
  pose proof (xo_is _ XO) as XIS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XIS.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  unfold ffWl, ff_spA in MU, AM.
  pose proof (AM _ MU WM) as HA3.

  assert (TAIL : forall f2 (y10 y11 y13 y15 : word), FINV (ixP X) s c f2 -> f_out f2 = f_out f -> f_ob f2 = f_ob f -> f_len f2 = f_len f ->
    (Z.land (f_hold f2) (x_dmask xx) <? ctab_len (is_distcode s)) &&
      dodist_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) 4
        (code_at s (is_distcode s) (Z.land (f_hold f2) (x_dmask xx))) f2 = true ->
    evt asegs (TPOSTA X s c r sv F fc me (dodist 4 xx s (code_at s (is_distcode s) (Z.land (f_hold f2) (x_dmask xx))) f2))
      (FFDA X s c r F fc f2 0xa6718 x1 x6 (wz (f_len f)) y10 y11 y13 y15 x16 (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) x21 m)).
  { intros f2 y10 y11 y13 y15 FI2 Eo Eob Elen D2. unfold FFDA, ff_spA.
    pose proof FI2 as (Gb & Gh & Gin & Gout & Gob & Gbytes).
    assert (GH64 : 0 <= f_hold f2 < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 Gh)|]; apply Z.pow_le_mono_r; lia).
    apply andb_prop in D2. destruct D2 as [DI D2]. bfact DI.
    rewrite EDM in DI, D2 |- *.
    set (i := Z.land (f_hold f2) (zmask (is_distbits s))) in *.
    assert (Ri : 0 <= i) by (subst i; apply Z.land_nonneg; left; lia).
    rewrite <- ctab_size_len in DI.
    pose proof (code_bits_range (code_at s (is_distcode s) i)) as RB. pose proof (code_op_range (code_at s (is_distcode s) i)) as ROP.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_tabA.cp_addr_bnd
      (ALLOC := ALLOC) (ix_L X) (is_distcode s) i CPD ltac:(lia) ltac:(lia)) as CPB. cbn [haII ii_lenfix ii_distfix] in
      CPB.
    zs. rewrite EDM. zs. fold i. zs. zs. rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
    zs. cg0_x6 HA3 INs CPD 1 i. zs. if_false.
    cg0_x11 HA3 INs CPD 0 i.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_tabA.code_rd_bitsA
      (ALLOC := ALLOC) m (ix_L X) s (is_distcode s) i (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) (is_distcode s) + 4
      * i + 1)) MI Gc' CPD ltac:(lia) eq_refl) as RD.
    zs. cbv beta. rewrite (bv8_small (code_bits (code_at s (is_distcode s) i))) by exact RB. clear RD.
    zs. if_false.
    eapply evt_eq; [| eapply (ff_dodistA RT AF X Σ s c r sv F fc IM29 IM30 OLV 3 i f2 v0 v24 _ _ _ _ _ _ me m) ].
    1: eapply FFDA_intro2; fnorm; rewrite ?Eo, ?Elen; ffregA.
    all: fnorm; rewrite ?Eo, ?Eob; first [eassumption | reflexivity | lia | unfold FRMA, ff_frame_cellsA, ff_spA; exact FR | unfold FOUT; exact OUT | exact D2]. }
  zs. zs. br_cases K15.
  -
    replace (f_bits f <? 15) with false in DOK |- * by (symmetry; apply Z.ltb_ge; lia). cbn [andb] in DOK.
    apply (TAIL f); [exact FI | reflexivity | reflexivity | reflexivity | exact DOK].
  - replace (f_bits f <? 15) with true in DOK |- * by (symmetry; apply Z.ltb_lt; lia).
    apply andb_prop in DOK. destruct DOK as [DP DOK]. bfact DP.
    destruct (finv_pull2 (ixP X) s c r f FI HT ltac:(lia) ltac:(lia)) as [FI2 EP]. rewrite EP in FI2, DOK |- *.
    match goal with |- context [dodist 4 xx s _ ?FF] => set (f2 := FF) in * end.

    pose proof (in_acc1 RT AF X Σ _ (f_in f) XO HSg HA3 ltac:(rewrite <- Pin; lia)) as ACC.
    sh_fact ACC (il_NI (ix_L X) + f_in f) RS OK BB. clear ACC.
    sh_load RS. sh_br OK BB 11 0xa66e0.

    zs.
    pose proof (in_acc1 RT AF X Σ _ (f_in f + 1) XO HSg HA3 ltac:(rewrite <- Pin; lia)) as ACC.
    sh_fact ACC (il_NI (ix_L X) + f_in f + 1) RS OK BB. clear ACC.
    sh_load RS.
    destruct (ff_in_readA (ALLOC := ALLOC) X s c r (f_in f) me m (wa (il_NI (ix_L X) + f_in f)) XO HT HSM MU ltac:(lia)
      eq_refl) as [RD RV0].
    zs. cbv beta. rewrite (bv8_small _ RV0). clear RD.
    sh_br OK BB 15 0xa66f8.
    set (iby0 := arr_get (ic_input c) (f_in f)) in *.
    zs. rewrite (land63_small (f_bits f)) by lia. rewrite (Z.shiftl_mul_pow2 iby0 (f_bits f)) by lia.
    destruct (ff_in_readA (ALLOC := ALLOC) X s c r (f_in f + 1) me m (wa (il_NI (ix_L X) + f_in f + 1)) XO HT HSM MU
      ltac:(lia) ltac:(unfold wa; f_equal; lia)) as [RD RV1].
    zs. cbv beta. rewrite (bv8_small _ RV1). clear RD.
    set (iby1 := arr_get (ic_input c) (f_in f + 1)) in *.
    zs. zs. zs. zs. rewrite (land63_small (f_bits f + 8)) by lia. rewrite (Z.shiftl_mul_pow2 iby1 (f_bits f + 8)) by lia.
    zs. zs. rewrite lor16_small by lia.
    eapply evt_eq; [| eapply (TAIL f2); subst f2; fnorm; first [exact FI2 | reflexivity | exact DOK] ].
    subst f2. eapply FFDA_intro2; fnorm; ffregA.
Qed.
End DLOOK.
End RTS.
