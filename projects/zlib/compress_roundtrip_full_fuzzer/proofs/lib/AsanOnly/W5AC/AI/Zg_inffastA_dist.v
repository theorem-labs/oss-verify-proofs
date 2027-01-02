(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_dist.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (13) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_dist.v, source md5
  , mover md5                                  *)
(* reloc-w5rta 7b72dae4fc07fffea10f9ffd1797cc51 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.InflateFast
  ubsan_halts.Z.InffastModel ubsan_halts.Z.InffastCtx ubsan_halts.Z.InffastSafe ubsan_halts.Z.InffastMem
  ubsan_halts.Z.RefInffast17 ubsan_halts.Z.RefInflateOkb.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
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
Import Zg_inffast_dist (ff_dres2, ff_distres, ff_dok2, ff_distok).
Import Zg_inffast_model (w3_shape, do3_shape, copy_op_shape, cblit_len2).
Import Zg_inffast_win (ff_winres).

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
Section DIST.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).
Local Notation xx := (ffx_of s c r).

Local Ltac w3_open HS HSg XO :=
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb & OLV); ix_openk XO; pose proof HSg as (LV & FRS & SP0).

Definition brk3_preA (g : ffs) (me : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x6 x10 x11 x13 x15 x16 x18 x21 sv0 m',
    ms' = FFCA X s c r F fc (f_in g) (f_hold g) (f_bits g) PA_FF_BRK3 x1 x6 (wz (il_S (ix_L X) + 8)) (wz (f_len g)) x10 x11 x13 x15 x16
            (wz (il_NO (ix_L X) + f_out g)) x18 x21 (wz (il_S (ix_L X) + 32)) (wz (il_S (ix_L X) + 24)) (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m'
    /\ munch (ffWl X) me m' /\ wmono asegs me m' /\ mem_inv asegs m' /\ FRMC X s c r sv sv0 m' /\ OUTA X c (f_ob g) (f_out g) m'.

Definition dres_postA (res : fstep) (me : mem) : machine_state -> Prop :=
  match res with FCont g => w3g_postA X s c r sv F fc g me | FBreak g _ _ => brk3_preA g me end.

Lemma in_acc1 : forall (m : mem) j, ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> 0 <= j < arr_len (ix_input X) -> acc asegs m (il_NI (ix_L X) + j) 1.
Proof.
  intros m j XO (LV & _) HA Hj. destruct (xo_nich _ XO) as (p & k & INp & P1 & P2 & _). rewrite <- LV in INp.
  apply (acc_sub asegs m p k); [exact (proj2 (af_acc_live RT AF Σ m p k HA INp))| lia| lia].
Qed.
Lemma in_readA : forall j (me m : mem) a, ix_ok X -> ff_typed (ixP X) s c r -> iin me X -> munch (ffWl X) me m ->
  0 <= j < arr_len (ic_input c) -> a = wa (il_NI (ix_L X) + j) ->
  ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 (arr_get (ic_input c) j)] /\ 0 <= arr_get (ic_input c) j < 256.
Proof.
  intros j me m a XO HT IN MU Hj ->.
  destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & _).
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0] in Pin, Pout.
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_ni _ XO) as XNi. pose proof (xo_no _ XO) as XNo. pose proof (xo_io _
    XO) as XIO. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XIO.
  unfold iin in IN. unfold ffWl, ff_spA in MU.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  assert (Hj' : 0 <= j < arr_len (ix_input X)) by (rewrite <- Pin; exact Hj).
  eapply u8ro_transport in IN; [| exact MU| cbn [disjoint_from]; rewrite av8_length; lia].
  split; [| apply Bin]. rewrite Pin.
  apply (u8ro_read asegs m (il_NI (ix_L X)) (av8 (ix_input X) (arr_len (ix_input X))) j); [exact IN| apply av8_nth; exact Hj'| lia| reflexivity].
Qed.

Local Ltac dist_open HS HSg HRS HT FI XO :=
  w3_open HS HSg XO; Zg_inffast_defs.ffx_pose HRS HT;
  pose proof FI as (Fb & Fh & Fin & Fout & Fob & Fbytes);
  pose proof HRS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6);
  pose proof HT as (Pin & Pout & Rn & Rhv & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin' & Rbb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas' & Fwb');
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pin, Pout, Whas'.

Lemma ff_dtailA : forall i f2 sv0 (x1 x6 x10 x16 x21 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMC X s c r sv sv0 m -> OUTA X c (f_ob f2) (f_out f2) m -> mem_inv asegs m -> isT asegs me (ix_L X) s ->
  ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f2 ->
  0 <= i < ctab_size (is_distcode s) -> f_dist f2 = code_val (code_at s (is_distcode s) i) ->
  0 <= Z.land (code_op (code_at s (is_distcode s) i)) 15 <= f_bits f2 ->
  ff_dok2 xx (arr_len (ic_outbuf c)) (arr_len (is_window s)) (Z.land (code_op (code_at s (is_distcode s) i)) 15) f2 = true ->
  evt asegs (dres_postA (ff_dres2 xx (Z.land (code_op (code_at s (is_distcode s) i)) 15) f2) me)
    (FFCA X s c r F fc (f_in f2) (f_hold f2) (f_bits f2) PA_FF_DTAIL x1 x6 (wz (il_S (ix_L X) + 8)) (wz (f_len f2)) x10 (wz (il_As (ix_L X) + 7160))
          (wz (Z.land (code_op (code_at s (is_distcode s) i)) 15)) (wz (il_NO (ix_L X) + x_beg xx)) x16 (wz (il_NO (ix_L X) + f_out f2)) (wz (f_dist f2)) x21
          (wz (il_S (ix_L X) + 32)) (wz (il_S (ix_L X) + 24)) (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m).
Proof.
  intros i f2 sv0 x1 x6 x10 x16 x21 me m HS HSg HA Gwin MU WM FRM OUT MI GT HRS HT FI Hi Edist He DOK.
  dist_open HS HSg HRS HT FI XO.
  assert (RH64 : 0 <= f_hold f2 < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 Fh)|]; apply Z.pow_le_mono_r; lia).
  assert (Re : 0 <= Z.land (code_op (code_at s (is_distcode s) i)) 15 <= 15).
  { pose proof (land_ones_range (code_op (code_at s (is_distcode s) i)) 4 ltac:(lia)) as HH. change (2^4 - 1) with 15 in HH. change (2^4) with 16 in HH. lia. }
  set (e := Z.land (code_op (code_at s (is_distcode s) i)) 15) in *. pose proof (Z_infl_c_tab.ones_range15 e Re) as ROe.
  pose proof (code_val_range (code_at s (is_distcode s) i)) as Rval.

  unfold ff_dok2 in DOK. cbn [f_bits f_dist f_hold f_out f_len f_op fset_dist fdrop fset_op fset_hold fset_bits] in DOK.
  change (x_whave xx) with (is_whave s) in DOK. change (x_sane xx) with (is_sane s) in DOK.
  apply andb_prop in DOK. destruct DOK as [D1 DOK]. apply andb_prop in DOK. destruct DOK as [DOK DW].
  apply andb_prop in DOK. destruct DOK as [DOK D4]. apply andb_prop in DOK. destruct DOK as [D2 D3]. bfact D1. bfact D2. bfact D3. bfact D4.
  unfold dres_postA, ff_dres2, ff_winres. cbn [f_bits f_dist f_hold f_out f_len f_op f_in f_ob f_from fset_dist fdrop fset_op fset_hold fset_bits fset_from].
  change (x_whave xx) with (is_whave s). change (x_sane xx) with (is_sane s).
  rewrite land_wrap32_zmask in D2, DW |- * by lia.
  pose proof (Z.mod_pos_bound (f_hold f2) (2 ^ e) ltac:(apply Z.pow_pos_nonneg; lia)) as Rmod.
  assert (Rpe : 2 ^ e <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2 ^ 15) with 32768 in Rpe.
  rewrite (wrap32_id (f_dist f2 + f_hold f2 mod 2 ^ e)) in D2, DW |- * by lia.
  set (dist := f_dist f2 + f_hold f2 mod 2 ^ e) in *.
  rewrite (wrap32_id (f_out f2 - x_beg xx)) in DW |- * by lia.

  pose proof (Zg_inffast_dist.finv_drop (ixP X) s c f2 (fdrop (fset_dist f2 dist) e) e FI ltac:(lia) eq_refl eq_refl eq_refl eq_refl eq_refl) as FI3.
  pose proof FI3 as (Fb3 & Fh3 & Fin3 & Fout3 & Fob3 & Fbytes3). fnorm in Fb3. fnorm in Fh3.
  assert (RH3 : 0 <= Z.shiftr (f_hold f2) e < 2^64).
  { rewrite wrap32_id in Fb3, Fh3 by lia. split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 Fh3)|]. apply Z.pow_le_mono_r; lia. }
  unfold FFCA, PA_FF_DTAIL, FRMC, ffc_cells, ff_frame_cellsA, OUTA in *. unfold ff_spA in *.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f2)) (f_out f2) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ffWl X) me m' -> wmono asegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_ffWl RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS.
  apply (isT_munch asegs me m (ix_L X) s (ffWl X)) in GT; [| exact MU | unfold ffWl, ff_spA; cbn [disjoint_from]; lia ].
  unfold ffWl, ff_spA in MU, AM.

  zs. zs. rewrite clang_mask32 by lia. zs. rewrite (Z.land_ones (f_hold f2) e) by lia.
  zs. rewrite (land63_small e) by lia. zs.
  replace (f_hold f2 mod 2 ^ e + f_dist f2) with dist by lia.
  zs. replace (bv_swrap 32 (il_NO (ix_L X) + f_out f2 - (il_NO (ix_L X) + x_beg xx))) with (f_out f2 - x_beg xx) by (rewrite bv_swrap32_id by lia; lia).
  zs.
  zs. br_cases K.
  -
    replace (f_out f2 - x_beg xx <? dist) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota. unfold w3g_postA.
    match goal with |- context [copy_tail xx (copy_do3 xx ?G)] =>
      destruct (do3_shape xx G ltac:(fnorm; lia)) as (E1 & E2 & E3 & E4 & E5); cbn [x_window xx ffx_of] in E5; rewrite E1, E2, E3, E4, E5 end.
    fnorm.
    eapply evt_eq; [| eapply (ffA_do3 RT AF X Σ s c r sv F fc (f_ob f2) (f_out f2) (f_len f2) dist _ _ (f_in f2) _ _ sv0 _ _ _ _ _ _ _ _ _ me) ].
    1: eapply FFCA_intro; fnorm; ffregA.
    all: first [assumption | reflexivity | lia | intros j Hj; apply Fbytes; exact Hj | rewrite <- Pin; lia].
  -
    replace (f_out f2 - x_beg xx <? dist) with true in DW |- * by (symmetry; apply Z.ltb_lt; lia). cbv iota in DW. cbv iota.
    rewrite (wrap32_id (dist - (f_out f2 - x_beg xx))) in DW |- * by lia.
    set (opw := dist - (f_out f2 - x_beg xx)) in *.
    zs. zs. zs. zs. br_cases K2.
    +
      replace (is_whave s <? opw) with false in DW |- * by (symmetry; apply Z.ltb_ge; lia). cbn [andb] in DW |- *. unfold w3g_postA.
      eapply evt_eq; [| eapply (ffA_place RT AF X Σ s c r sv F fc (fset_op (fdrop (fset_dist f2 dist) e) opw) sv0 _ _ _ _ _ _ _ _ me m) ].
      1: eapply FFCA_intro; fnorm; ffregA.
      all: fnorm; first [assumption | reflexivity | lia | intros j Hj; apply Fbytes; exact Hj | rewrite <- Pin; lia | rewrite ?Fob; lia].
    +
      replace (is_whave s <? opw) with true in DW |- * by (symmetry; apply Z.ltb_lt; lia). cbn [andb] in DW |- *.
      destruct GT as [padT GT]. unfold isT_cells in GT.
      zs. zs. zs. zs. zs. if_false. zs. zs. br_cases Ks.
      *
        replace (is_sane s =? 0) with false in DW |- * by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in DW |- *.
        apply evt_done. unfold brk3_preA. do 11 eexists.
        split; [eapply FFCA_intro; fnorm; ffregA|].
        split; [exact MU|]. split; [exact WM|]. split; [assumption|].
        split; [unfold FRMC, ffc_cells, ff_frame_cellsA, ff_spA; exact FRM|]. unfold OUTA. fnorm. exact OUT.
      *
        replace (is_sane s =? 0) with true in DW |- * by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in DW |- *. unfold w3g_postA.
        eapply evt_eq; [| eapply (ffA_place RT AF X Σ s c r sv F fc (fset_op (fdrop (fset_dist f2 dist) e) opw) sv0 _ _ _ _ _ _ _ _ me m) ].
        1: eapply FFCA_intro; fnorm; ffregA.
        all: fnorm; first [assumption | reflexivity | lia | intros j Hj; apply Fbytes; exact Hj | rewrite <- Pin; lia | rewrite ?Fob; lia].
Qed.

Lemma ff_distA : forall i f sv0 v24 (x1 x6 x10 x15 x16 x21 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  rw_cells asegs m (ff_spA X) (ff_frame_cellsA X s c r sv sv0 v24 (wz (Z.shiftr (il_S (ix_L X) + 32) 3 + SHB)) (wz (il_S (ix_L X) + 24))) ->
  OUTA X c (f_ob f) (f_out f) m -> mem_inv asegs m -> isT asegs me (ix_L X) s -> icodes asegs me (ix_L X) s -> iin me X ->
  ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  0 <= i < ctab_size (is_distcode s) ->
  ff_distok xx (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) (code_at s (is_distcode s) i) f = true ->
  evt asegs (dres_postA (ff_distres xx (code_at s (is_distcode s) i) f) me)
    (FFCA X s c r F fc (f_in f) (f_hold f) (f_bits f) PA_FF_DIST x1 x6 (wz (il_S (ix_L X) + 8)) (wz (f_len f)) x10 (wz (cp_addr haII (ix_L X) (is_distcode s) + 4 * i))
          (wz (code_op (code_at s (is_distcode s) i))) x15 x16 (wz (il_NO (ix_L X) + f_out f)) (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) x21
          (wz (il_S (ix_L X) + 32)) (wz (il_S (ix_L X) + 24)) (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m).
Proof.
  intros i f sv0 v24 x1 x6 x10 x15 x16 x21 me m HS HSg HA Gwin MU WM FRM OUT MI GT Gc IN HRS HT FI Hi DOK.
  dist_open HS HSg HRS HT FI XO.
  assert (RH64 : 0 <= f_hold f < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 Fh)|]; apply Z.pow_le_mono_r; lia).
  pose proof (code_op_range (code_at s (is_distcode s) i)) as ROP.
  assert (Re : 0 <= Z.land (code_op (code_at s (is_distcode s) i)) 15 <= 15).
  { pose proof (land_ones_range (code_op (code_at s (is_distcode s) i)) 4 ltac:(lia)) as HH. change (2^4 - 1) with 15 in HH. change (2^4) with 16 in HH. lia. }
  pose proof (code_val_range (code_at s (is_distcode s) i)) as Rval.
  unfold ff_distres. unfold ff_distok in DOK. cbv zeta in DOK. cbn [f_bits f_in fset_dist] in DOK.
  set (e := Z.land (code_op (code_at s (is_distcode s) i)) 15) in *.
  apply andb_prop in DOK. destruct DOK as [DP DOK].
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_tabA.cp_addr_bnd (ALLOC
    := ALLOC) (ix_L X) (is_distcode s) i CPD Hi ltac:(lia)) as CPB. cbn [haII ii_lenfix ii_distfix] in CPB.
  unfold FFCA, PA_FF_DIST, OUTA, ff_frame_cellsA in *. unfold ff_spA in *.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ffWl X) me m' -> wmono asegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_ffWl RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  unfold ffWl, ff_spA in MU, AM.

  zs. zs.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_tabA.code_granule0
    (ALLOC := ALLOC) RT AF Σ _ (ix_L X) (is_distcode s) i 2 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) (is_distcode s) +
    4 * i + 2) (AM _ MU WM) INs ltac:(lia) CPD Hi ltac:(lia) eq_refl) as RS.
  zs. zs. zs. clear RS. zs. if_false.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof Gc as Gc'; eapply (icodes_munch asegs me mm (ix_L X) s) in Gc'; [| exact MU | cbn [disjoint_from]; lia ];
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_tabA.code_rd_valA
      (ALLOC := ALLOC) mm (ix_L X) s (is_distcode s) i (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) (is_distcode s) + 4
      * i + 2)) ltac:(assumption) Gc' CPD Hi eq_refl) as RD;
    clear Gc' end.
  zs. rewrite (zx16_small (code_val (code_at s (is_distcode s) i))) by exact Rval. clear RD.
  zs. change (Z.land (code_op (code_at s (is_distcode s) i)) 15) with e.
  zs. br_cases K0.
  -
    replace (f_bits f <? e) with false in DOK |- * by (symmetry; apply Z.ltb_ge; lia). cbv iota in DOK. cbv iota.
    zs. zs. zs.
    eapply evt_eq; [| eapply (ff_dtailA i (fset_dist f (code_val (code_at s (is_distcode s) i))) sv0 _ _ _ _ _ me) ].
    1: eapply FFCA_intro; fnorm; ffregA.
    all: fnorm; first [assumption | reflexivity | lia | unfold FRMC, ffc_cells, ff_frame_cellsA, ff_spA; assumption].
  - replace (f_bits f <? e) with true in DP, DOK |- * by (symmetry; apply Z.ltb_lt; lia). cbv iota in DOK. cbv iota.
    apply andb_prop in DP. destruct DP as [DP1 DP2]. bfact DP1.
    destruct (Zg_inffast_dist.finv_pull (ixP X) s c r (fset_dist f (code_val (code_at s (is_distcode s) i))) ltac:(exact FI) HT ltac:(fnorm; lia) ltac:(fnorm; lia)) as [FI2 EP].
    fnorm in EP. rewrite EP in FI2. rewrite EP in DOK. rewrite ?EP in DP2. rewrite EP.
    fnorm in DP2. fnorm in DOK. fnorm.

    pose proof (in_acc1 _ (f_in f) XO HSg (AM _ MU WM) ltac:(rewrite <- Pin; lia)) as ACC.
    sh_fact ACC (il_NI (ix_L X) + f_in f) RS OK BB. clear ACC.
    sh_load RS. zs. sh_br OK BB 11 0xa6828.
    destruct (in_readA (f_in f) me _ (wa (il_NI (ix_L X) + f_in f)) XO HT IN MU ltac:(lia) eq_refl) as [RD RV].
    zs. cbv beta. rewrite (bv8_small _ RV). clear RD.
    set (iby0 := arr_get (ic_input c) (f_in f)) in *.
    zs. zs. rewrite (land63_small (f_bits f)) by lia. rewrite (Z.shiftl_mul_pow2 iby0 (f_bits f)) by lia.
    zs. zs. zs. br_cases K1.
    +
      replace (f_bits f + 8 <? e) with false in DOK by (symmetry; apply Z.ltb_ge; lia).
      replace (f_bits f + 8 <? e) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota in DOK. cbv iota.
      zs. zs. zs.
      eapply evt_eq; [| eapply (ff_dtailA i _ sv0 _ _ _ _ _ me) ].
      1: eapply FFCA_intro; fnorm; ffregA.
      all: fnorm; first [eassumption | reflexivity | lia | unfold FRMC, ffc_cells, ff_frame_cellsA, ff_spA; assumption].
    +
      replace (f_bits f + 8 <? e) with true in DP2 by (symmetry; apply Z.ltb_lt; lia). bfact DP2.
      replace (f_bits f + 8 <? e) with true in DOK by (symmetry; apply Z.ltb_lt; lia).
      replace (f_bits f + 8 <? e) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota in DOK. cbv iota.
      match goal with |- context [fpull xx ?FF] =>
        destruct (Zg_inffast_dist.finv_pull (ixP X) s c r FF FI2 HT ltac:(fnorm; lia) ltac:(fnorm; lia)) as [FI3 EP2] end.
      fnorm in EP2. rewrite EP2 in FI3. rewrite EP2 in DOK. rewrite EP2. fnorm in DOK. fnorm.
      match goal with |- context [ff_dres2 xx e ?FF] => set (f2 := FF) in * end.
      pose proof (in_acc1 _ (f_in f + 1) XO HSg (AM _ MU WM) ltac:(rewrite <- Pin; lia)) as ACC.
      sh_fact ACC (il_NI (ix_L X) + f_in f + 1) RS OK BB. clear ACC.
      sh_load RS. sh_br OK BB 16 0xa6850.
      destruct (in_readA (f_in f + 1) me _ (wa (il_NI (ix_L X) + f_in f + 1)) XO HT IN MU ltac:(lia) ltac:(unfold wa; f_equal; lia)) as [RD RV1].
      zs. cbv beta. rewrite (bv8_small _ RV1). clear RD.
      set (iby1 := arr_get (ic_input c) (f_in f + 1)) in *.
      zs. zs. rewrite (land63_small (f_bits f + 8)) by lia. rewrite (Z.shiftl_mul_pow2 iby1 (f_bits f + 8)) by lia.
      zs. zs.
      zs. zs. zs.
      eapply evt_eq; [| eapply (ff_dtailA i f2 sv0 _ _ _ _ _ me) ].
      1: subst f2; eapply FFCA_intro; fnorm; ffregA.
      all: subst f2; fnorm; first [eassumption | reflexivity | lia | unfold FRMC, ffc_cells, ff_frame_cellsA, ff_spA; assumption].
Qed.
End DIST.
End RTS.
