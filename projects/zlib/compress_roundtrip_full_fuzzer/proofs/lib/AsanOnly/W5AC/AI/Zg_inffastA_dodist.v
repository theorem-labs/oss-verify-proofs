(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_dodist.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (13) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_dodist.v, source md5
  , mover md5                                  *)
(* reloc-w5rta d149211bd7288d3923c9f722045c20a3 *)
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
Import Zg_inffast_dist (ff_dres2, ff_distres, ff_dok2, ff_distok, dodist_S, dodist_ok_S, ff_dlres, ff_dlok, finv_pull2, lor16_small).
Import Zg_inffast_model (w3_shape, do3_shape, copy_op_shape, cblit_len2).
Import Zg_inffast_win (ff_place, ff_place_eq, pl_out, pl_leg1, pl_leg2a, pl_leg2b, pl_leg1_shape, pl_leg2a_shape, pl_leg2b_shape, ff_winres).

Local Ltac ffregA :=
  first [ reflexivity | f_equal; lia
        | f_equal; rewrite ?ffromA_add, ?ffromA_succ, ?Z2Nat.id by lia; lia
        | f_equal; unfold ffromA; cbn [faddr]; lia
        | Zg_inffast_defs.ffreg ].
Ltac fnorm := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop].
Tactic Notation "fnorm" "in" hyp(H) := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop] in H.
Local Ltac bfact H := first [apply Z.leb_le in H | apply Z.ltb_lt in H | apply Z.ltb_ge in H | apply Z.leb_gt in H].

Lemma place_w3_shape : forall x f1, 0 <= x_wnext x -> 1 <= f_op f1 < 2^31 -> 0 <= f_len f1 < 2^31 ->
  (x_wnext x < f_op f1 -> f_op f1 <= x_wsize x + x_wnext x) ->
  let g := copy_tail x (copy_while3 x (ff_place x f1)) in
  f_in g = f_in f1 /\ f_hold g = f_hold f1 /\ f_bits g = f_bits f1 /\ f_out g = f_out f1 + f_len f1 /\ arr_len (f_ob g) = arr_len (f_ob f1).
Proof.
  intros x f1 Hw Hop Hlen Hcase. cbv zeta. rewrite ff_place_eq by assumption.
  assert (W3 : forall h, 0 <= f_len h < 2^32 -> let g := copy_tail x (copy_while3 x h) in
          f_in g = f_in h /\ f_hold g = f_hold h /\ f_bits g = f_bits h /\ f_out g = f_out h + f_len h /\ arr_len (f_ob g) = arr_len (f_ob h)).
  { intros h Hh. destruct (w3_shape x h Hh) as (E1 & E2 & E3 & E4 & E5). cbv zeta. rewrite E1, E2, E3, E4, E5, cblit_len2. repeat split; reflexivity. }
  destruct (Z.eqb_spec (x_wnext x) 0) as [E0|E0].
  - destruct (Z.ltb_spec (f_op f1) (f_len f1)) as [C|C].
    + destruct (pl_leg1_shape x f1 (x_wsize x - f_op f1) ltac:(lia)) as (G1 & G2 & G3 & G4 & G5 & G7 & G9).
      destruct (W3 (pl_out (pl_leg1 x f1 (x_wsize x - f_op f1))) ltac:(unfold pl_out; fnorm; lia)) as (E1 & E2 & E3 & E4 & E5).
      rewrite E1, E2, E3, E4, E5. unfold pl_out. fnorm. rewrite G1, G2, G3, G4, G7, G9, cblit_len2. repeat split; try reflexivity. lia.
    + destruct (W3 (fset_from f1 (FWin (x_wsize x - f_op f1))) ltac:(fnorm; lia)) as (E1 & E2 & E3 & E4 & E5).
      rewrite E1, E2, E3, E4, E5. fnorm. repeat split; reflexivity.
  - destruct (Z.ltb_spec (x_wnext x) (f_op f1)) as [C2|C3].
    + destruct (Z.ltb_spec (f_op f1 - x_wnext x) (f_len f1)) as [C|C].
      * destruct (pl_leg2a_shape x f1 ltac:(lia) ltac:(lia) ltac:(lia)) as (G1 & G2 & G3 & G4 & G5 & G7 & G9).
        destruct (Z.ltb_spec (x_wnext x) (f_len f1 - (f_op f1 - x_wnext x))) as [C4|C4].
        -- destruct (pl_leg2b_shape x (pl_leg2a x f1) ltac:(lia)) as (H1 & H2 & H3 & H4 & H5 & H7 & H9).
           destruct (W3 (pl_out (pl_leg2b x (pl_leg2a x f1))) ltac:(unfold pl_out; fnorm; lia)) as (E1 & E2 & E3 & E4 & E5).
           rewrite E1, E2, E3, E4, E5. unfold pl_out. fnorm. rewrite H1, H2, H3, H4, H7, H9, G1, G2, G3, G4, G7, G9, !cblit_len2. repeat split; try reflexivity. lia.
        -- destruct (W3 (fset_from (pl_leg2a x f1) (FWin 0)) ltac:(fnorm; lia)) as (E1 & E2 & E3 & E4 & E5).
           rewrite E1, E2, E3, E4, E5. fnorm. rewrite G1, G2, G3, G4, G7, G9, cblit_len2. repeat split; try reflexivity. lia.
      * destruct (W3 (fset_op (fset_from f1 (FWin (x_wsize x + x_wnext x - f_op f1))) (f_op f1 - x_wnext x)) ltac:(fnorm; lia)) as (E1 & E2 & E3 & E4 & E5).
        rewrite E1, E2, E3, E4, E5. fnorm. repeat split; reflexivity.
    + destruct (Z.ltb_spec (f_op f1) (f_len f1)) as [C|C].
      * destruct (pl_leg1_shape x f1 (x_wnext x - f_op f1) ltac:(lia)) as (G1 & G2 & G3 & G4 & G5 & G7 & G9).
        destruct (W3 (pl_out (pl_leg1 x f1 (x_wnext x - f_op f1))) ltac:(unfold pl_out; fnorm; lia)) as (E1 & E2 & E3 & E4 & E5).
        rewrite E1, E2, E3, E4, E5. unfold pl_out. fnorm. rewrite G1, G2, G3, G4, G7, G9, cblit_len2. repeat split; try reflexivity. lia.
      * destruct (W3 (fset_from f1 (FWin (x_wnext x - f_op f1))) ltac:(fnorm; lia)) as (E1 & E2 & E3 & E4 & E5).
        rewrite E1, E2, E3, E4, E5. fnorm. repeat split; reflexivity.
Qed.

Section RTS.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Section DLOOK.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).
Local Notation xx := (ffx_of s c r).

Hypothesis IM29 : imsg_ptr haII MSG_ff_invalid_distance_code = 0x24e40.
Hypothesis IM30 : imsg_ptr haII MSG_ff_invalid_distance_too_far_back = 0x24e00.
(* n = 0: inflate_fast's room is a live chunk (the caller's 258 bytes of room; a frame-slot room is shorter) *)
Hypothesis OLV : out_live X.

Local Ltac w3_open HS HSg XO :=
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb & _); ix_openk XO; pose proof HSg as (LV & FRS & SP0).
Local Ltac dl_open HSg HRS HT FI HSM XO :=
  ix_openk XO; pose proof HSg as (LV & FRS & SP0); Zg_inffast_defs.ffx_pose HRS HT;
  pose proof FI as (Fb & Fh & Fin & Fout & Fob & Fbytes);
  pose proof HRS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6);
  pose proof HT as (Pin & Pout & Rn & Rhv & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin' & Rbb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas' & Fwb');
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush Z_infl_defs.ix_wb] in Pin, Pout, Whas', Fwb';
  pose proof HSM as (GA & GT & ZS & Gc & Gwin & IN & ARR & LAY & ZSH).

Lemma CPSA_of : ix_ok X -> ff_typed (ixP X) s c r -> iarrs s -> CPSA X s.
Proof.
  intros XO HT ARRS.
  destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb).
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pin, Pout, Whas.
  destruct ARRS as (_ & _ & _ & AW).
  split; [exact XO|]. split; [exact Whas|]. split; [exact AW|]. split; [exact Bwin|]. split; [lia| split; [exact Fwb| exact OLV]].   (* [N4a] *)
Qed.

Lemma dres2_tpostA : forall e f2 (me : mem) ms',
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f2 -> FFMsA X s c me ->
  0 <= e <= f_bits f2 -> e <= 15 -> 0 <= f_dist f2 < 65536 ->
  ff_dok2 xx (arr_len (ic_outbuf c)) (arr_len (is_window s)) e f2 = true ->
  dres_postA X s c r sv F fc (ff_dres2 xx e f2) me ms' -> evt asegs (TPOSTA X s c r sv F fc me (ff_dres2 xx e f2)) ms'.
Proof.
  intros e f2 me ms' XO HSg HA HRS HT FI HSM He He15 Rval DOK PO.
  dl_open HSg HRS HT FI HSM XO.
  pose proof (Z_infl_c_tab.ones_range15 e ltac:(lia)) as ROe.
  unfold ff_dok2 in DOK. cbn [f_bits f_dist f_hold f_out f_len f_op fset_dist fdrop fset_op fset_hold fset_bits] in DOK.
  change (x_whave xx) with (is_whave s) in DOK. change (x_sane xx) with (is_sane s) in DOK.
  apply andb_prop in DOK. destruct DOK as [D1 DOK]. apply andb_prop in DOK. destruct DOK as [DOK DW].
  apply andb_prop in DOK. destruct DOK as [DOK D4]. apply andb_prop in DOK. destruct DOK as [D2 D3]. bfact D1. bfact D2. bfact D3. bfact D4.
  unfold dres_postA, ff_dres2, ff_winres in PO |- *. cbn [f_bits f_dist f_hold f_out f_len f_op f_in f_ob f_from fset_dist fdrop fset_op fset_hold fset_bits fset_from] in PO |- *.
  change (x_whave xx) with (is_whave s) in PO |- *. change (x_sane xx) with (is_sane s) in PO |- *.
  rewrite land_wrap32_zmask in D2, DW, PO |- * by lia.
  pose proof (Z.mod_pos_bound (f_hold f2) (2 ^ e) ltac:(apply Z.pow_pos_nonneg; lia)) as Rmod.
  assert (Rpe : 2 ^ e <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2 ^ 15) with 32768 in Rpe.
  rewrite (wrap32_id (f_dist f2 + f_hold f2 mod 2 ^ e)) in D2, DW, PO |- * by lia.
  set (dist := f_dist f2 + f_hold f2 mod 2 ^ e) in *.
  rewrite (wrap32_id (f_out f2 - x_beg xx)) in DW, PO |- * by lia.
  pose proof (Zg_inffast_dist.finv_drop (ixP X) s c f2 (fdrop (fset_dist f2 dist) e) e FI ltac:(lia) eq_refl eq_refl eq_refl eq_refl eq_refl) as FI3.
  pose proof FI3 as (Fb3 & Fh3 & _). fnorm in Fb3. fnorm in Fh3. rewrite wrap32_id in Fb3, Fh3 by lia.
  destruct ARR as (AW1 & AW2 & AW3 & AW).
  destruct (Z.ltb_spec (f_out f2 - x_beg xx) dist) as [K|K].
  -
    cbv iota in DW, PO |- *.
    rewrite (wrap32_id (dist - (f_out f2 - x_beg xx))) in DW, PO |- * by lia.
    set (opw := dist - (f_out f2 - x_beg xx)) in *.
    destruct ((is_whave s <? opw) && negb (is_sane s =? 0)) eqn:KB.
    +
      destruct PO as (y1 & y6 & y10 & y11 & y13 & y15 & y16 & y18 & y21 & sv0 & m' & -> & MU' & WM' & MI' & FRM' & OUT').
      pose proof (FFMsA_transport RT AF X s c Σ me m' XO HSg HA Whas' Fwb' HSM MU' WM') as HSM'.
      pose proof (ART_of_ffWl RT AF X Σ me m' XO HSg HA MU' WM') as HA'.
      eapply evt_mono.
      * eapply evt_eq; [| eapply (ff_brk3A RT AF X Σ s c r sv F fc (fset_op (fdrop (fset_dist f2 dist) e) opw) MSG_ff_invalid_distance_too_far_back sv0 _ _ _ _ _ _ _ _ _ _ m');
          first [exact XO | exact HSg | exact HA' | exact HRS | exact HT | exact HSM' | exact MI' | exact IM30
                | unfold FRMA; unfold FRMC, ffc_cells in FRM'; exact FRM' | unfold FOUT; unfold OUTA in OUT'; fnorm; exact OUT'
                | unfold FINV in FI3 |- *; fnorm; fnorm in FI3; exact FI3 ] ].
        unfold FFCA, FFDA. fnorm. reflexivity.
      * intros ms2 PO2. eapply (tpostA_of_brk X s c r sv F fc); [exact PO2 | unfold FINV in FI3 |- *; fnorm; fnorm in FI3; exact FI3 | exact MU' | exact WM'].
    +
      destruct PO as (y1 & y6 & y10 & y11 & y13 & y15 & y16 & y21 & sv0 & m' & -> & MU' & WM' & MI' & FRM' & OUT' & OBT').
      pose proof DW as WOK.
      unfold window_ok in WOK. cbn [x_wnext x_wsize xx ffx_of f_op f_len f_out fset_op fdrop fset_dist] in WOK.
      apply andb_prop in WOK. destruct WOK as [WL WOK]. apply Z.leb_le in WL.
      assert (Wsum : is_wnext s < opw -> opw <= is_wsize s + is_wnext s).
      { intros Hlt. destruct (Z.eq_dec (is_wnext s) 0) as [E0|E0].
        - replace (is_wnext s =? 0) with true in WOK by (symmetry; apply Z.eqb_eq; lia). apply andb_prop in WOK. destruct WOK as [W1 _]. apply Z.leb_le in W1. lia.
        - replace (is_wnext s =? 0) with false in WOK by (symmetry; apply Z.eqb_neq; lia). replace (is_wnext s <? opw) with true in WOK by (symmetry; apply Z.ltb_lt; lia).
          apply andb_prop in WOK. destruct WOK as [W1 _]. apply Z.leb_le in W1. lia. }
      match goal with |- evt _ (TPOSTA _ _ _ _ _ _ _ _ (FCont ?G)) _ =>
        destruct (place_w3_shape xx (fset_op (fdrop (fset_dist f2 dist) e) opw) ltac:(cbn; lia) ltac:(fnorm; lia) ltac:(fnorm; lia) ltac:(cbn [x_wnext x_wsize xx ffx_of]; fnorm; exact Wsum))
          as (E1 & E2 & E3 & E4 & E5); fnorm in E1; fnorm in E2; fnorm in E3; fnorm in E4; fnorm in E5;
        apply evt_done;
        apply (tpostA_of_copy RT AF X s c r sv F fc G sv0 (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) (wz (Z.shiftr (il_S (ix_L X) + 32) 3 + SHB)) (wz (il_S (ix_L X) + 24)) me m' _ _ _ _ _ _ _ _ Σ);
          first [exact XO | exact HSg | exact HA | exact Whas' | exact Fwb' | exact HSM | exact MU' | exact WM' | exact MI'
                | unfold FRMA; unfold FRMC, ffc_cells in FRM'; exact FRM' | unfold FOUT; unfold OUTA in OUT'; exact OUT'
                | unfold FINV; rewrite E1, E2, E3, E5; fnorm; rewrite (wrap32_id (f_bits f2 - e)) by lia; repeat (split; [rewrite ?E4; lia|]); exact OBT' ] end.
  -
    cbv iota in PO |- *.
    destruct PO as (y1 & y6 & y10 & y11 & y13 & y15 & y16 & y21 & sv0 & m' & -> & MU' & WM' & MI' & FRM' & OUT' & OBT').
    match goal with |- evt _ (TPOSTA _ _ _ _ _ _ _ _ (FCont ?G)) _ =>
      destruct (do3_shape xx (fset_from (fdrop (fset_dist f2 dist) e) (FOut (f_out f2 - dist))) ltac:(fnorm; lia)) as (E1 & E2 & E3 & E4 & E5);
      fnorm in E1; fnorm in E2; fnorm in E3; fnorm in E4; fnorm in E5;
      apply evt_done;
      apply (tpostA_of_copy RT AF X s c r sv F fc G sv0 (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) (wz (Z.shiftr (il_S (ix_L X) + 32) 3 + SHB)) (wz (il_S (ix_L X) + 24)) me m' _ _ _ _ _ _ _ _ Σ);
        first [exact XO | exact HSg | exact HA | exact Whas' | exact Fwb' | exact HSM | exact MU' | exact WM' | exact MI'
              | unfold FRMA; unfold FRMC, ffc_cells in FRM'; exact FRM' | unfold FOUT; unfold OUTA in OUT'; exact OUT'
              | unfold FINV; rewrite E1, E2, E3; fnorm; rewrite (wrap32_id (f_bits f2 - e)) by lia; repeat (split; [first [rewrite ?E4; lia | rewrite E5, cblit_len2; lia] |]); exact OBT' ] end.
Qed.

Lemma ff_distA_tp : forall i f v0 v24 (x1 x6 x10 x15 x16 x21 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f -> FFMsA X s c me ->
  munch (ffWl X) me m -> wmono asegs me m ->
  FRMA X s c r sv v0 v24 (wz (Z.shiftr (il_S (ix_L X) + 32) 3 + SHB)) (wz (il_S (ix_L X) + 24)) m -> FOUT X c (f_ob f) (f_out f) m -> mem_inv asegs m ->
  0 <= i < ctab_size (is_distcode s) ->
  ff_distok xx (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) (code_at s (is_distcode s) i) f = true ->
  evt asegs (TPOSTA X s c r sv F fc me (ff_distres xx (code_at s (is_distcode s) i) f))
    (FFDA X s c r F fc f PA_FF_DIST x1 x6 (wz (f_len f)) x10 (wz (cp_addr haII (ix_L X) (is_distcode s) + 4 * i))
          (wz (code_op (code_at s (is_distcode s) i))) x15 x16 (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) x21 m).
Proof.
  intros i f v0 v24 x1 x6 x10 x15 x16 x21 me m XO HSg HA HRS HT FI HSM MU WM FR OUT MI Hi DOK.
  dl_open HSg HRS HT FI HSM XO.
  pose proof (CPSA_of XO HT ARR) as HS.
  eapply evt_cut.
  { eapply (ff_distA RT AF X Σ s c r sv F fc i f v0 v24 x1 x6 x10 x15 x16 x21 me m);
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | unfold FRMA in FR; exact FR | unfold OUTA; unfold FOUT in OUT; exact OUT
            | exact MI | exact GT | exact Gc | exact IN | exact HRS | exact HT | exact FI | exact Hi | exact DOK]. }
  intros ms' PO.
  pose proof (code_op_range (code_at s (is_distcode s) i)) as ROP. pose proof (code_val_range (code_at s (is_distcode s) i)) as Rval.
  assert (Re : 0 <= Z.land (code_op (code_at s (is_distcode s) i)) 15 <= 15).
  { pose proof (land_ones_range (code_op (code_at s (is_distcode s) i)) 4 ltac:(lia)) as HH. change (2^4 - 1) with 15 in HH. change (2^4) with 16 in HH. lia. }
  unfold ff_distres in PO |- *. unfold ff_distok in DOK. cbv zeta in DOK. cbn [f_bits f_in fset_dist] in DOK, PO |- *.
  set (e := Z.land (code_op (code_at s (is_distcode s) i)) 15) in *.
  apply andb_prop in DOK. destruct DOK as [DP DOK].
  destruct (Z.ltb_spec (f_bits f) e) as [K0|K0].
  - apply andb_prop in DP. destruct DP as [DP1 DP2]. bfact DP1.
    destruct (Zg_inffast_dist.finv_pull (ixP X) s c r (fset_dist f (code_val (code_at s (is_distcode s) i))) ltac:(exact FI) HT ltac:(fnorm; lia) ltac:(fnorm; lia)) as [FI2 EP].
    fnorm in EP. rewrite EP in FI2. rewrite EP in DOK, PO |- *. rewrite ?EP in DP2. fnorm in DP2. fnorm in DOK. cbn [f_bits] in PO |- *.
    destruct (Z.ltb_spec (f_bits f + 8) e) as [K1|K1].
    + bfact DP2.
      match goal with |- context [fpull xx ?FF] =>
        destruct (Zg_inffast_dist.finv_pull (ixP X) s c r FF FI2 HT ltac:(fnorm; lia) ltac:(fnorm; lia)) as [FI3 EP2] end.
      fnorm in EP2. rewrite EP2 in FI3. rewrite EP2 in DOK, PO |- *. fnorm in DOK.
      eapply (dres2_tpostA e _ me ms'); first [exact XO | exact HSg | exact HA | exact HRS | exact HT | exact FI3 | exact HSM | exact DOK | exact PO | fnorm; lia].
    + eapply (dres2_tpostA e _ me ms'); first [exact XO | exact HSg | exact HA | exact HRS | exact HT | exact FI2 | exact HSM | exact DOK | exact PO | fnorm; lia].
  - eapply (dres2_tpostA e _ me ms'); first [exact XO | exact HSg | exact HA | exact HRS | exact HT | exact HSM | exact DOK | exact PO | fnorm; lia
            | unfold FINV in FI |- *; fnorm; exact FI].
Qed.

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

Lemma ff_dodistA : forall k i f v0 v24 (x1 x6 x13 x15 x16 x21 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f -> FFMsA X s c me ->
  munch (ffWl X) me m -> wmono asegs me m ->
  FRMA X s c r sv v0 v24 (wz (Z.shiftr (il_S (ix_L X) + 32) 3 + SHB)) (wz (il_S (ix_L X) + 24)) m -> FOUT X c (f_ob f) (f_out f) m -> mem_inv asegs m ->
  0 <= i < ctab_size (is_distcode s) ->
  dodist_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) (S k) (code_at s (is_distcode s) i) f = true ->
  evt asegs (TPOSTA X s c r sv F fc me (dodist (S k) xx s (code_at s (is_distcode s) i) f))
    (FFDA X s c r F fc f PA_FF_DODIST x1 x6 (wz (f_len f)) (wz (code_bits (code_at s (is_distcode s) i))) (wz (cp_addr haII (ix_L X) (is_distcode s) + 4 * i))
          x13 x15 x16 (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) x21 m).
Proof.
  intros k; induction k as [|k IH]; intros i f v0 v24 x1 x6 x13 x15 x16 x21 me m XO HSg HA HRS HT FI HSM MU WM FR OUT MI Hi DOK;
    dl_open HSg HRS HT FI HSM XO;
    assert (RH64 : 0 <= f_hold f < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 Fh)|]; apply Z.pow_le_mono_r; lia);
    pose proof (code_op_range (code_at s (is_distcode s) i)) as ROP; pose proof (code_val_range (code_at s (is_distcode s) i)) as RVAL;
    pose proof (code_bits_range (code_at s (is_distcode s) i)) as RB;
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_tabA.cp_addr_bnd
      (ALLOC := ALLOC) (ix_L X) (is_distcode s) i CPD Hi ltac:(lia)) as CPB; cbn [haII ii_lenfix ii_distfix] in CPB;
    rewrite dodist_S; rewrite dodist_ok_S in DOK; cbv zeta in DOK; cbv zeta;
    apply andb_prop in DOK; destruct DOK as [DB DOK]; bfact DB;
    pose proof (Zg_inffast_dist.finv_drop (ixP X) s c f (fdrop f (code_bits (code_at s (is_distcode s) i))) (code_bits (code_at s (is_distcode s) i)) FI ltac:(lia) eq_refl eq_refl eq_refl eq_refl eq_refl) as FI2;
    unfold FFDA, PA_FF_DODIST, FRMA, ff_frame_cellsA, FOUT in *; unfold ff_spA in *;
    pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f) ltac:(lia)) as LOB; apply (f_equal Z.of_nat) in LOB;
    pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0; unfold SHB, K_HIGH_SHADOW_hi in SR0;
    pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA; unfold SHB, K_HIGH_SHADOW_hi in SRA;
    assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs))));
    assert (AM : forall m', munch (ffWl X) me m' -> wmono asegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_of_ffWl RT AF X Σ me m' XO HSg HA MU' WM'));
    pose proof (icodes_now X s c me m XO HSM MU) as Gc';
    unfold ffWl, ff_spA in MU, AM;

    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_tabA.code_rd_opA m
      (ix_L X) s (is_distcode s) i (wa (cp_addr haII (ix_L X) (is_distcode s) + 4 * i)) MI Gc' CPD Hi eq_refl) as RD;
    zs; cbv beta; rewrite (bv8_small (code_op (code_at s (is_distcode s) i))) by exact ROP; clear RD;
    zs; rewrite (land63_small (code_bits (code_at s (is_distcode s) i))) by lia;
    zs; zs; zs; br_cases K16.
  1,3:
       replace (Z.land (code_op (code_at s (is_distcode s) i)) 16 =? 0) with false in DOK |- * by (symmetry; apply Z.eqb_neq; lia); cbn [negb] in DOK |- *;
       eapply evt_eq; [| eapply (ff_distA_tp i (fdrop f (code_bits (code_at s (is_distcode s) i))) v0 v24 _ _ _ _ _ _ me m) ];
       [ eapply FFDA_intro2; fnorm; ffregA
       | fnorm; first [eassumption | reflexivity | lia | unfold FRMA, ff_frame_cellsA, ff_spA; exact FR | unfold FOUT; exact OUT] .. ].
  all: replace (Z.land (code_op (code_at s (is_distcode s) i)) 16 =? 0) with true in DOK |- * by (symmetry; apply Z.eqb_eq; lia); cbn [negb] in DOK |- *;
       zs; zs; br_cases K64.
  1,3:
       replace (Z.land (code_op (code_at s (is_distcode s) i)) 64 =? 0) with false in DOK |- * by (symmetry; apply Z.eqb_neq; lia);
       eapply evt_mono;
       [ eapply evt_eq; [| eapply (ff_brk2A RT AF X Σ s c r sv F fc (fdrop f (code_bits (code_at s (is_distcode s) i))) MSG_ff_invalid_distance_code v0 v24 _ _ _ _ _ _ _ _ _ m) ];
         [ eapply FFDA_intro2; fnorm; ffregA
         | fnorm; first [ eassumption | exact (AM _ MU WM) | exact (FFMsA_transport RT AF X s c Σ me m XO HSg HA Whas' Fwb' HSM MU WM)
                        | unfold FRMA, ff_frame_cellsA, ff_spA; exact FR | unfold FOUT; exact OUT | exact IM29 ] .. ]
       | intros ms' PO; eapply (tpostA_of_brk X s c r sv F fc); [exact PO| exact FI2| exact MU| exact WM] ].
  all: replace (Z.land (code_op (code_at s (is_distcode s) i)) 64 =? 0) with true in DOK |- * by (symmetry; apply Z.eqb_eq; lia).
  -
    exfalso. apply andb_prop in DOK. destruct DOK as [_ DOK]. apply andb_prop in DOK. destruct DOK as [_ DOK]. cbn [dodist_ok] in DOK. discriminate DOK.
  -
    apply andb_prop in DOK. destruct DOK as [D16 DOK]. apply andb_prop in DOK. destruct DOK as [DI DOK]. bfact D16. bfact DI.
    rewrite <- ctab_size_len in DI.
    set (op := code_op (code_at s (is_distcode s) i)) in *.
    pose proof (Z_infl_c_tab.ones_range15 op ltac:(lia)) as ROo.
    fnorm in DI. fnorm in DOK. fnorm.
    rewrite (land_zmask (Z.shiftr (f_hold f) (code_bits (code_at s (is_distcode s) i))) op) in DI, DOK |- * by lia.
    pose proof (Z.mod_pos_bound (Z.shiftr (f_hold f) (code_bits (code_at s (is_distcode s) i))) (2 ^ op) ltac:(apply Z.pow_pos_nonneg; lia)) as Rmod.
    set (i2 := code_val (code_at s (is_distcode s) i) + Z.shiftr (f_hold f) (code_bits (code_at s (is_distcode s) i)) mod 2 ^ op) in *.
    pose proof (code_bits_range (code_at s (is_distcode s) i2)) as RB2. pose proof (code_op_range (code_at s (is_distcode s) i2)) as ROP2.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_tabA.cp_addr_bnd
      (ALLOC := ALLOC) (ix_L X) (is_distcode s) i2 CPD ltac:(lia) ltac:(lia)) as CPB2. cbn [haII ii_lenfix ii_distfix]
      in CPB2.
    assert (RH2 : 0 <= Z.shiftr (f_hold f) (code_bits (code_at s (is_distcode s) i)) < 2^64).
    { rewrite Z.shiftr_div_pow2 by lia.
      pose proof (Z.pow_pos_nonneg 2 (code_bits (code_at s (is_distcode s) i)) ltac:(lia) ltac:(lia)) as PWc.
      split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. clear - RH64 PWc. nia. }
    pose proof (AM _ MU WM) as HA3.
    zs. cg0_x11 HA3 INs CPD 2 i. zs. if_false.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_tabA.code_rd_valA m
      (ix_L X) s (is_distcode s) i (wa (cp_addr haII (ix_L X) (is_distcode s) + 4 * i + 2)) MI Gc' CPD Hi eq_refl) as
      RD.
    zs. rewrite (zx16_small (code_val (code_at s (is_distcode s) i))) by exact RVAL. clear RD.
    zs. zs. rewrite clang_mask32 by lia. zs. rewrite (Z.land_ones (Z.shiftr (f_hold f) (code_bits (code_at s (is_distcode s) i))) op) by lia.
    zs. zs. zs. zs. rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
    zs. cg0_x6 HA3 INs CPD 1 i2. zs. if_false.
    cg0_x11 HA3 INs CPD 0 i2.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_tabA.code_rd_bitsA
      (ALLOC := ALLOC) m (ix_L X) s (is_distcode s) i2 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) (is_distcode s) + 4
      * i2 + 1)) MI Gc' CPD ltac:(lia) eq_refl) as RD.
    zs. cbv beta. rewrite (bv8_small (code_bits (code_at s (is_distcode s) i2))) by exact RB2. clear RD.
    zs. if_true.
    eapply evt_eq; [| eapply (IH i2 (fdrop f (code_bits (code_at s (is_distcode s) i))) v0 v24 _ _ _ _ _ _ me m) ].
    1: eapply FFDA_intro2; fnorm; ffregA.
    all: fnorm; first [eassumption | reflexivity | lia | unfold FRMA, ff_frame_cellsA, ff_spA; exact FR | unfold FOUT; exact OUT | exact DOK].
Qed.
End DLOOK.
End RTS.
