(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_win.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (11) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_win.v, source md5
  , mover md5                                  *)
(* reloc-w5rta cf0137ebf30faf6fe08301b88904f40e *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.InflateFast
  ubsan_halts.Z.InffastModel ubsan_halts.Z.InffastCtx ubsan_halts.Z.InffastSafe ubsan_halts.Z.InffastMem.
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
Section WIN.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).
Let xx := ffx_of s c r.

Local Ltac w3_open HS HSg XO :=
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb & OLV); ix_openk XO; pose proof HSg as (LV & FRS & SP0).

Definition w3g_postA (g : ffs) (me : mem) : machine_state -> Prop :=
  w3_postA X s c r sv F fc (f_hold g) (f_bits g) (f_in g) (f_ob g) (f_out g) me.

Lemma ffA_w3_tp : forall fP pc sv0 (x10 x11 x13 x15 x16 x17 x21 x29 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMC X s c r sv sv0 m -> OUTA X c (f_ob fP) (f_out fP) m -> mem_inv asegs m ->
  OBT (f_ob fP) (f_out fP) -> arr_len (f_ob fP) = Z.of_nat (length (ix_rest0 X)) ->
  0 <= f_hold fP < 2^64 -> 0 <= f_bits fP < 2^64 -> 0 <= f_in fP <= arr_len (ix_input X) -> 0 <= f_out fP ->
  srcn s (f_out fP) (f_from fP) (f_len fP) -> 0 <= f_len fP -> f_out fP + f_len fP <= Z.of_nat (length (ix_rest0 X)) ->
  (pc = PA_FF_W3 /\ 3 <= f_len fP) \/ (pc = 0xa6c5c /\ f_len fP <= 2) ->
  evt asegs (w3g_postA (copy_tail xx (copy_while3 xx fP)) me)
    (FFCA X s c r F fc (f_in fP) (f_hold fP) (f_bits fP) pc (wz (il_S (ix_L X) + 8)) (wz (ffromA X (f_from fP))) (wz (il_NO (ix_L X) + f_out fP)) (wz (f_len fP))
          x10 x11 x13 x15 x16 x17 (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) x21 (wz (il_S (ix_L X) + 32)) x29 (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m).
Proof.
  intros fP pc sv0 x10 x11 x13 x15 x16 x17 x21 x29 me m HS HSg HA Gwin MU WM FRM OUT MI HOBT Lob Rh Rb Rfin Ro SR Rlen Rol Hpc.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb & OLV).
  destruct (w3_shape xx fP ltac:(lia)) as (E1 & E2 & E3 & E4 & E5). cbn [x_window xx ffx_of] in E5.
  unfold w3g_postA. rewrite E1, E2, E3, E4, E5.
  destruct Hpc as [[-> H3]|[-> H2]].
  - eapply (ffA_w3L RT AF X Σ s c r sv F fc (f_from fP) (f_ob fP) (f_out fP) (f_len fP));
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact FRM | exact OUT | exact MI | exact HOBT | exact SR | reflexivity | lia].
  - eapply (ffA_w3s RT AF X Σ s c r sv F fc (f_from fP) (f_ob fP) (f_out fP) (f_len fP));
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact FRM | exact OUT | exact MI | exact HOBT | exact SR | reflexivity | lia].
Qed.

Lemma ffA_place : forall f1 sv0 (x1 x6 x10 x11 x15 x16 x21 x29 : word) (me m : mem),
  CPSA X s -> IΣ RT X Σ -> ART RT Σ me -> iwin asegs me (ix_L X) s -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMC X s c r sv sv0 m -> OUTA X c (f_ob f1) (f_out f1) m -> mem_inv asegs m ->
  ff_typed (ixP X) s c r ->
  OBT (f_ob f1) (f_out f1) -> arr_len (f_ob f1) = Z.of_nat (length (ix_rest0 X)) ->
  0 <= f_hold f1 < 2^64 -> 0 <= f_bits f1 < 2^64 -> 0 <= f_in f1 <= arr_len (ix_input X) -> 0 <= f_out f1 ->
  window_ok xx (arr_len (ic_outbuf c)) (arr_len (is_window s)) f1 = true ->
  1 <= f_op f1 <= f_dist f1 -> f_dist f1 <= f_out f1 + f_op f1 -> f_dist f1 < 2^31 -> 3 <= f_len f1 ->
  evt asegs (w3g_postA (copy_tail xx (copy_while3 xx (ff_place xx f1))) me)
    (FFCA X s c r F fc (f_in f1) (f_hold f1) (f_bits f1) PA_FF_WIN x1 x6 (wz (il_S (ix_L X) + 8)) (wz (f_len f1)) x10 x11 (wz (f_op f1)) x15 x16
          (wz (il_NO (ix_L X) + f_out f1)) (wz (f_dist f1)) x21 (wz (il_S (ix_L X) + 32)) x29 (wz (Z.shiftr (il_S (ix_L X) + 8) 3 + SHB)) m).
Proof.
  intros f1 sv0 x1 x6 x10 x11 x15 x16 x21 x29 me m HS HSg HA Gwin MU WM FRM OUT MI HT HOBT Lob Rh Rb Rfin Ro WOK Rop Rdo Rd31 Rlen.
  w3_open HS HSg XO.
  destruct HT as (Pin & Pout & Rn & Rhv & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin' & Rbb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas' & Fwb').
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pin, Pout, Whas'.
  unfold window_ok in WOK. cbn [x_wnext x_wsize x_whave xx ffx_of f_op f_len f_out fset_op] in WOK.
  apply andb_prop in WOK. destruct WOK as [WL WOK]. apply Z.leb_le in WL. rewrite Pout in WL.
  assert (Wsum : is_wnext s < f_op f1 -> f_op f1 <= is_wsize s + is_wnext s).
  { intros Hlt. destruct (Z.eq_dec (is_wnext s) 0) as [E0|E0].
    - replace (is_wnext s =? 0) with true in WOK by (symmetry; apply Z.eqb_eq; lia).
      apply andb_prop in WOK. destruct WOK as [W1 _]. apply Z.leb_le in W1. lia.
    - replace (is_wnext s =? 0) with false in WOK by (symmetry; apply Z.eqb_neq; lia).
      replace (is_wnext s <? f_op f1) with true in WOK by (symmetry; apply Z.ltb_lt; lia).
      apply andb_prop in WOK. destruct WOK as [W1 _]. apply Z.leb_le in W1. lia. }
  rewrite ff_place_eq by (cbn [x_wnext x_wsize xx ffx_of]; first [ lia | exact Wsum ]).
  cbn [x_wnext x_wsize xx ffx_of].
  unfold FFCA, PA_FF_WIN, FRMC, ffc_cells, ff_frame_cellsA, OUTA in *. unfold ff_spA in *.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f1)) (f_out f1) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWl, ff_spA in MU.
  zs. zs. br_cases Kw.
  -
    replace (is_wnext s =? 0) with true in WOK |- * by (symmetry; apply Z.eqb_eq; lia).
    apply andb_prop in WOK. destruct WOK as [W1 WOK]. apply Z.leb_le in W1.
    assert (NWB : is_window_blk s <> None) by (intros E; pose proof (Wnone E); lia).
    assert (EWA : win_addr (ix_L X) (is_window_blk s) = il_Aw (ix_L X)) by (destruct (is_window_blk s); [reflexivity| exfalso; apply NWB; reflexivity]).
    pose proof (xo_win _ XO (Whas NWB)) as XW. pose proof (Wlen NWB) as WN. rewrite WN in WOK.
    zs. zs. zs. zs. zs. rewrite (land_u32_small (is_wsize s - f_op f1)) by lia. zs. rewrite EWA. zs.
    zs. br_cases K1.
    +
      replace (f_op f1 <? f_len f1) with false in WOK |- * by (symmetry; apply Z.ltb_ge; lia). bfact WOK.
      zs. zs. zs. zs. br_cases K2; [| exfalso; clear - K2 Rlen; lia].
      eapply evt_eq; [| eapply (ffA_w3_tp (fset_from f1 (FWin (is_wsize s - f_op f1))) _ sv0 _ _ _ _ _ _ _ _ me) ].
      1: eapply FFCA_intro; fnorm; ffregA.
      all: fnorm; first [assumption | reflexivity | lia | left; split; [reflexivity| lia] | cbn [srcn]; split; [exact NWB| lia] ].
    +
      replace (f_op f1 <? f_len f1) with true in WOK |- * by (symmetry; apply Z.ltb_lt; lia). bfact WOK.
      destruct (pl_leg1_shape xx f1 (is_wsize s - f_op f1) ltac:(lia)) as (G1 & G2 & G3 & G4 & G5 & G7 & G9). cbn [x_window xx ffx_of] in G9.
      set (g := pl_leg1 xx f1 (is_wsize s - f_op f1)) in *.
      zs. zs. zs.
      eapply evt_cut.
      { eapply evt_eq; [| eapply (ffA_opcA RT AF X Σ s c r sv F fc (Z.to_nat (f_op f1)) (FWin (is_wsize s - f_op f1)) (f_ob f1) (f_out f1) (f_op f1) (f_len f1) (f_op f1) (f_hold f1) (f_bits f1) (f_in f1) _ _ _ sv0
                                   (wz (il_S (ix_L X) + 8)) _ _ _ (wz (f_dist f1)) _ me) ].
        1: eapply FFCA_intro; ffregA.
        all: first [ assumption | reflexivity | lia | cbn [srcn]; split; [exact NWB| lia] ]. }
      intros ms' (y10 & y16 & y21 & m' & -> & MU' & WM' & MI' & FRM' & OUT' & OBT').
      unfold FFCA, FRMC, ffc_cells, ff_frame_cellsA, OUTA in FRM', OUT' |- *. unfold ff_spA in FRM' |- *.
      unfold ffWl, ff_spA in MU'.
      zs. zs. zs. zs. zs. br_cases K3.
      * eapply evt_eq; [| eapply (ffA_w3_tp (pl_out g) _ sv0 _ _ _ _ _ _ _ _ me m') ].
        1: eapply FFCA_intro; unfold pl_out; fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7; ffregA.
        all: unfold pl_out; fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7, ?G9; first [assumption | reflexivity | rewrite ?cblit_len2; lia | right; split; [reflexivity| lia] | cbn [srcn]; lia ].
      * eapply evt_eq; [| eapply (ffA_w3_tp (pl_out g) _ sv0 _ _ _ _ _ _ _ _ me m') ].
        1: eapply FFCA_intro; unfold pl_out; fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7; ffregA.
        all: unfold pl_out; fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7, ?G9; first [assumption | reflexivity | rewrite ?cblit_len2; lia | left; split; [reflexivity| lia] | cbn [srcn]; lia ].
  -
    replace (is_wnext s =? 0) with false in WOK |- * by (symmetry; apply Z.eqb_neq; lia).
    assert (NWB : is_window_blk s <> None) by (intros E; pose proof (Wnone E) as E0; destruct (Wz E0); lia).
    assert (EWA : win_addr (ix_L X) (is_window_blk s) = il_Aw (ix_L X)) by (destruct (is_window_blk s); [reflexivity| exfalso; apply NWB; reflexivity]).
    pose proof (xo_win _ XO (Whas NWB)) as XW. pose proof (Wlen NWB) as WN. rewrite WN in WOK.
    zs. zs. br_cases K3.
    +
      replace (is_wnext s <? f_op f1) with false in WOK |- * by (symmetry; apply Z.ltb_ge; lia).
      zs. zs. zs. rewrite (land_u32_small (is_wnext s - f_op f1)) by lia. zs. rewrite EWA. zs.
      zs. br_cases K1.
      * replace (f_op f1 <? f_len f1) with false in WOK |- * by (symmetry; apply Z.ltb_ge; lia). bfact WOK.
        zs. zs. zs. zs. br_cases K2; [| exfalso; clear - K2 Rlen; lia].
        eapply evt_eq; [| eapply (ffA_w3_tp (fset_from f1 (FWin (is_wnext s - f_op f1))) _ sv0 _ _ _ _ _ _ _ _ me) ].
        1: eapply FFCA_intro; fnorm; ffregA.
        all: fnorm; first [assumption | reflexivity | lia | left; split; [reflexivity| lia] | cbn [srcn]; split; [exact NWB| lia] ].
      * replace (f_op f1 <? f_len f1) with true in WOK |- * by (symmetry; apply Z.ltb_lt; lia). bfact WOK.
        destruct (pl_leg1_shape xx f1 (is_wnext s - f_op f1) ltac:(lia)) as (G1 & G2 & G3 & G4 & G5 & G7 & G9). cbn [x_window xx ffx_of] in G9.
        set (g := pl_leg1 xx f1 (is_wnext s - f_op f1)) in *.
        zs. zs. zs.
        eapply evt_cut.
        { eapply evt_eq; [| eapply (ffA_opcB RT AF X Σ s c r sv F fc (Z.to_nat (f_op f1)) (FWin (is_wnext s - f_op f1)) (f_ob f1) (f_out f1) (f_op f1) (f_len f1) (f_op f1) (f_hold f1) (f_bits f1) (f_in f1) _ _ _ sv0
                                     (wz (il_S (ix_L X) + 8)) _ _ _ (wz (f_dist f1)) _ me) ].
          1: eapply FFCA_intro; ffregA.
          all: first [ assumption | reflexivity | lia | cbn [srcn]; split; [exact NWB| lia] ]. }
        intros ms' (y10 & y16 & y21 & m' & -> & MU' & WM' & MI' & FRM' & OUT' & OBT').
        unfold FFCA, FRMC, ffc_cells, ff_frame_cellsA, OUTA in FRM', OUT' |- *. unfold ff_spA in FRM' |- *.
        unfold ffWl, ff_spA in MU'.
        zs. zs. zs. zs. zs. br_cases K4.
        -- eapply evt_eq; [| eapply (ffA_w3_tp (pl_out g) _ sv0 _ _ _ _ _ _ _ _ me m') ].
           1: eapply FFCA_intro; unfold pl_out; fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7; ffregA.
           all: unfold pl_out; fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7, ?G9; first [assumption | reflexivity | rewrite ?cblit_len2; lia | right; split; [reflexivity| lia] | cbn [srcn]; lia ].
        -- eapply evt_eq; [| eapply (ffA_w3_tp (pl_out g) _ sv0 _ _ _ _ _ _ _ _ me m') ].
           1: eapply FFCA_intro; unfold pl_out; fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7; ffregA.
           all: unfold pl_out; fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7, ?G9; first [assumption | reflexivity | rewrite ?cblit_len2; lia | left; split; [reflexivity| lia] | cbn [srcn]; lia ].
    +
      replace (is_wnext s <? f_op f1) with true in WOK |- * by (symmetry; apply Z.ltb_lt; lia).
      apply andb_prop in WOK. destruct WOK as [W1 WOK]. apply Z.leb_le in W1.
      zs. zs. zs. zs. rewrite (land_u32_small (is_wnext s + is_wsize s - f_op f1)) by lia.
      replace (is_wnext s + is_wsize s - f_op f1) with (is_wsize s + is_wnext s - f_op f1) by lia.
      zs. zs. rewrite EWA. zs.
      zs. br_cases K1.
      *
        replace (f_op f1 - is_wnext s <? f_len f1) with false in WOK |- * by (symmetry; apply Z.ltb_ge; lia). bfact WOK.
        zs. zs. zs. zs. br_cases K2; [| exfalso; clear - K2 Rlen; lia].
        eapply evt_eq; [| eapply (ffA_w3_tp (fset_op (fset_from f1 (FWin (is_wsize s + is_wnext s - f_op f1))) (f_op f1 - is_wnext s)) _ sv0 _ _ _ _ _ _ _ _ me) ].
        1: eapply FFCA_intro; fnorm; ffregA.
        all: fnorm; first [assumption | reflexivity | lia | left; split; [reflexivity| lia] | cbn [srcn]; split; [exact NWB| lia] ].
      *
        replace (f_op f1 - is_wnext s <? f_len f1) with true in WOK |- * by (symmetry; apply Z.ltb_lt; lia).
        apply andb_prop in WOK. destruct WOK as [W2 WOK]. apply Z.leb_le in W2.
        destruct (pl_leg2a_shape xx f1 ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia)) as (G1 & G2 & G3 & G4 & G5 & G7 & G9). cbn [x_window x_wsize x_wnext xx ffx_of] in G4, G7, G9.
        set (g := pl_leg2a xx f1) in *.
        zs. zs. zs. zs.
        eapply evt_cut.
        { eapply evt_eq; [| eapply (ffA_opcC RT AF X Σ s c r sv F fc (Z.to_nat (f_op f1 - is_wnext s)) (FWin (is_wsize s + is_wnext s - f_op f1)) (f_ob f1) (f_out f1) (f_op f1 - is_wnext s) (f_len f1) (f_op f1 - is_wnext s)
                                     (f_hold f1) (f_bits f1) (f_in f1) _ _ _ sv0 (wz (il_S (ix_L X) + 8)) _ _ (wz (f_dist f1)) _ me) ].
          1: eapply FFCA_intro; ffregA.
          all: first [ assumption | reflexivity | lia | cbn [srcn]; split; [exact NWB| lia] ]. }
        intros ms' (y21 & m' & -> & MU' & WM' & MI' & FRM' & OUT' & OBT').
        unfold FFCA, FRMC, ffc_cells, ff_frame_cellsA, OUTA in FRM', OUT' |- *. unfold ff_spA in FRM' |- *.
        unfold ffWl, ff_spA in MU'.
        zs. zs. zs. br_cases K2.
        --
           replace (is_wnext s <? f_len f1 - (f_op f1 - is_wnext s)) with false in WOK |- * by (symmetry; apply Z.ltb_ge; lia). bfact WOK.
           zs. zs. rewrite EWA. zs. zs. zs. br_cases K5.
           ++ eapply evt_eq; [| eapply (ffA_w3_tp (fset_from g (FWin 0)) _ sv0 _ _ _ _ _ _ _ _ me m') ].
              1: eapply FFCA_intro; fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7; ffregA.
              all: fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7, ?G9; first [assumption | reflexivity | rewrite ?cblit_len2; lia | right; split; [reflexivity| lia] | cbn [srcn]; split; [exact NWB| lia] ].
           ++ zs. eapply evt_eq; [| eapply (ffA_w3_tp (fset_from g (FWin 0)) _ sv0 _ _ _ _ _ _ _ _ me m') ].
              1: eapply FFCA_intro; fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7; ffregA.
              all: fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7, ?G9; first [assumption | reflexivity | rewrite ?cblit_len2; lia | left; split; [reflexivity| lia] | cbn [srcn]; split; [exact NWB| lia] ].
        --
           replace (is_wnext s <? f_len f1 - (f_op f1 - is_wnext s)) with true in WOK |- * by (symmetry; apply Z.ltb_lt; lia). bfact WOK.
           destruct (pl_leg2b_shape xx g ltac:(cbn; lia)) as (H1 & H2 & H3 & H4 & H5 & H7 & H9). cbn [x_window x_wnext xx ffx_of] in H4, H7, H9.
           rewrite G1 in H1. rewrite G2 in H2. rewrite G3 in H3. rewrite G4 in H4. rewrite G5 in H5. rewrite G7 in H7. rewrite G9, G7 in H9.
           set (h := pl_leg2b xx g) in *.
           zs. rewrite EWA. zs.
           eapply evt_cut.
           { eapply evt_eq; [| eapply (ffA_opcD RT AF X Σ s c r sv F fc (Z.to_nat (is_wnext s)) (FWin 0) (f_ob g) (f_out g) (is_wnext s) (f_len f1 - (f_op f1 - is_wnext s))
                                        (f_hold f1) (f_bits f1) (f_in f1) _ _ _ sv0 (wz (il_S (ix_L X) + 8)) _ _ _ (wz (f_dist f1)) _ _ me m') ].
             1: eapply FFCA_intro; rewrite ?G7; ffregA.
             all: rewrite ?G7, ?G9; first [ assumption | reflexivity | rewrite ?cblit_len2; lia | cbn [srcn]; split; [exact NWB| lia] ]. }
           intros ms2 (z6 & z11 & z21 & m2 & -> & MU2 & WM2 & MI2 & FRM2 & OUT2 & OBT2).
           unfold FFCA, FRMC, ffc_cells, ff_frame_cellsA, OUTA in FRM2, OUT2 |- *. unfold ff_spA in FRM2 |- *.
           unfold ffWl, ff_spA in MU2.
           zs. zs. zs. zs. zs. zs. br_cases K6.
           ++ eapply evt_eq; [| eapply (ffA_w3_tp (pl_out h) _ sv0 _ _ _ _ _ _ _ _ me m2) ].
              1: eapply FFCA_intro; unfold pl_out; fnorm; rewrite ?H1, ?H2, ?H3, ?H4, ?H5, ?H7; ffregA.
              all: unfold pl_out; fnorm; rewrite ?H1, ?H2, ?H3, ?H4, ?H5, ?H7, ?H9; first [assumption | reflexivity | rewrite ?cblit_len2, ?G9, ?cblit_len2; lia | left; split; [reflexivity| lia] | cbn [srcn]; lia ].
           ++ zs. eapply evt_eq; [| eapply (ffA_w3_tp (pl_out h) _ sv0 _ _ _ _ _ _ _ _ me m2) ].
              1: eapply FFCA_intro; unfold pl_out; fnorm; rewrite ?H1, ?H2, ?H3, ?H4, ?H5, ?H7; ffregA.
              all: unfold pl_out; fnorm; rewrite ?H1, ?H2, ?H3, ?H4, ?H5, ?H7, ?H9; first [assumption | reflexivity | rewrite ?cblit_len2, ?G9, ?cblit_len2; lia | right; split; [reflexivity| lia] | cbn [srcn]; lia ].
Qed.
End WIN.
End RTS.
