(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                           md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(*                           (          s1b): this text's conflict blocks resolved by                        (B steps kept, A's n = 0 lines placed; block 1 = OURS), for hand-back to               *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                         md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_win.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (11) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_win.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (11) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_win.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_win.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 77f35b33a02bbf610c73ec2a120ca6cb *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_tab.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_copy.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_inffast_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_win.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastCtx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_ienv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zg_adler32_kitA.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27).
Import Zg_inffast_copy (srcn, srcn_succ, srcn_le, OBT, obt_step, icset_outbuf_twice, ic_outbuf_set).
Import Z_infl_c_pure.

Import Zg_inffast_defs (FINV).
Import Zg_inffast_model (w3_shape, do3_shape, copy_op_shape, cblit_len2).
Import Zg_inffast_win (ff_place, ff_place_eq, pl_out, pl_leg1, pl_leg2a, pl_leg2b, pl_leg1_shape, pl_leg2a_shape, pl_leg2b_shape).
Tactic Notation "fnorm" "in" hyp(H) := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop] in H.
Local Ltac bfact H := first [apply Z.leb_le in H | apply Z.ltb_lt in H | apply Z.ltb_ge in H | apply Z.leb_gt in H].

Section RTS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Section WIN.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).
(* n = 0: inflate_fast's room is a live chunk (out_live; the caller's 258 bytes of room) *)
Hypothesis OLV : out_live X.
Let xx := ffx_of s c r.

(* [N4a]         P4 resolve: BOTH (the both lineage replaced this region; r9b's Cwb / asegs edits sit in text the both side dropped) *)
Lemma CPSB_of : ix_ok X -> ff_typed (ixP X) s c r -> iarrs s -> out_live X -> CPSB X s.
Proof.
  intros XO HT ARRS OL0.
  destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Cwb).
  destruct ARRS as (_ & _ & _ & AW).
  split; [exact XO|]. split; [exact Whas|]. split; [exact AW|]. split; [exact Bwin|].
  cbn [ixP Z_infl_defs.ix_rest0] in Pout. pose proof (xo_no _ XO). split; [lia| split; [exact Cwb| exact OL0]].   (* [N4a]         P4: CPSB's 6th conjunct, r9b's step *)
Qed.

Lemma tpostB_of_w3 : forall f g fin hold bits obF outF (me mc : mem) ms',
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> (is_window_blk s <> None -> ix_hasw X = true) ->
  is_wbits s = ix_wb X ->   (* [N4a]         P4: tpostB_of_copy's Fwb *)
  w3_postB X s c r F fc hold bits fin obF outF mc ms' ->
  FFMsB X s c r sv me -> munch (ffWlB X) me mc -> wmono bsegs me mc ->
  f_in g = fin -> f_hold g = hold -> f_bits g = bits -> f_out g = outF -> f_ob g = obF ->
  FINV (ixP X) s c f -> f_in f = fin -> f_hold f = hold -> f_bits f = bits -> f_out f <= outF <= arr_len (ic_outbuf c) -> arr_len obF = arr_len (f_ob f) ->
  TPOSTB X s c r sv F fc me (FCont g) ms'.
Proof.
  intros f g fin hold bits obF outF me mc ms' XO HSg HA Whas Fwb (x5 & x7 & x10 & x11 & x14 & x15 & x19 & x24 & x28 & x29 & x30 & m' & -> & MU & WM & MI & OUT & HOBT)
         HS MU0 WM0 E1 E2 E3 E4 E5 FI F1 F2 F3 Ro Rl.
  replace (FFCB X s c r F fc (mkF fin outF hold bits 0 0 0 (FOut 0) obF) x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 m')
    with (FFCB X s c r F fc g x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 m') by (unfold FFCB; fnorm; rewrite E1, E2, E3, E4; reflexivity).
  eapply (tpostB_of_copy RT AF X s c r sv F fc g me m' x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 Σ);
    [exact XO| exact HSg| exact HA| exact Whas| exact Fwb| exact HS| eapply munch_trans; [exact MU0| exact MU]| eapply wmono_trans; [exact WM0| exact WM]| exact MI
    | rewrite E4, E5; exact OUT|].
  eapply (finv_after_copyB X s c f g); [exact FI| congruence| congruence| congruence| rewrite E4; exact Ro| rewrite E5; exact Rl| rewrite E4, E5; exact HOBT].
Qed.

Local Ltac tp_open XO HRS HT FI HS :=
  pose proof HRS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6);
  lazymatch type of HS with FFMsB ?X ?s ?c ?r ?sv ?me =>
    pose proof HS as (FR & GA & GT & ZS & Gc & Gwin & IN & ARRS & LAY & ZSH);
    pose proof (CPSB_of XO HT ARRS OLV) as CP
  end;
  lazymatch type of FI with FINV _ _ _ ?fP =>
    pose proof FI as (Fb & Fh & Fin & Fout & Fob & Fbytes);
    pose proof HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
                 & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb);   (* [N4a]         P4: ff_typed's 29th conjunct, r9b's wbits *)
    cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pin, Pout, Whas, Bin, Bout;
    assert (RH64 : 0 <= f_hold fP < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 Fh)|]; apply Z.pow_le_mono_r; lia)
  end.
Local Ltac w3tp_close XO HSg HA Whas Fwb PO HS FI E1 E2 E3 E4 E5 :=
  eapply (tpostB_of_w3 _ _ _ _ _ _ _ _ _ _ XO HSg HA Whas Fwb PO HS);
    first [ apply munch_refl | apply wmono_refl | exact E1 | exact E2 | exact E3 | exact E4 | exact E5 | exact FI | reflexivity | assumption
          | rewrite cblit_len2; lia | lia ].

Lemma ffB_w3a_tp : forall fP (x5 x6 x7 x10 x11 x14 x28 x29 x30 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c fP ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m -> FOUTB X c (f_ob fP) (f_out fP) m -> mem_inv bsegs m ->
  srcn s (f_out fP) (f_from fP) (f_len fP) -> 0 <= f_len fP < 2^31 -> f_out fP + f_len fP <= arr_len (ic_outbuf c) ->
  evt bsegs (TPOSTB X s c r sv F fc me (FCont (copy_tail xx (copy_while3 xx fP))))
    (FFCC X s c r F fc (f_in fP) (f_hold fP) (f_bits fP) 0xa981c x5 x6 x7 x10 x11 x14 (wz (f_len fP)) (wz (il_NO (ix_L X) + f_out fP))
          (wz (ffromB X (f_from fP))) x28 x29 x30 m).
Proof.
  intros fP x5 x6 x7 x10 x11 x14 x28 x29 x30 me m XO HSg HA HRS HT FI HS MU0 WM0 OUT MI SR Rlen Rol. tp_open XO HRS HT FI HS.
  destruct (w3_shape xx fP ltac:(lia)) as (E1 & E2 & E3 & E4 & E5). cbn [x_window xx ffx_of] in E5.
  pose proof (xo_stack' _ XO) as XSt.
  unfold FFCC. unfold ff_spB. zs.
  eapply evt_mono.
  - eapply evt_eq; [| eapply (ffB_w3eA RT AF X Σ s c r F fc (f_from fP) (f_ob fP) (f_out fP) (f_len fP) (f_hold fP) (f_bits fP) (f_in fP) _ _ _ _ _ _ _ _ _ _ _ me m);
      first [ exact CP | exact HSg | exact HA | exact Gwin | exact MU0 | exact WM0 | exact OUT | exact MI | reflexivity | intros _; exact SR
            | intros i Hi; apply Fbytes; exact Hi | rewrite <- Pin; lia | lia ] ].
    eapply FFCC_intro; unfold ff_spB; ffregB.
  - intros ms' PO. w3tp_close XO HSg HA Whas Fwb PO HS FI E1 E2 E3 E4 E5.
Qed.

Lemma ffB_do3_tp : forall fP (x5 x6 x7 x10 x11 x14 x24 x28 x29 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c fP ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m -> FOUTB X c (f_ob fP) (f_out fP) m -> mem_inv bsegs m ->
  f_from fP = FOut (f_out fP - f_dist fP) -> 1 <= f_dist fP <= f_out fP -> f_dist fP < 2^32 ->
  3 <= f_len fP < 2^31 -> f_out fP + f_len fP <= arr_len (ic_outbuf c) ->
  evt bsegs (TPOSTB X s c r sv F fc me (FCont (copy_tail xx (copy_do3 xx fP))))
    (FFCC X s c r F fc (f_in fP) (f_hold fP) (f_bits fP) PB_FF_OUT x5 x6 x7 x10 x11 x14 (wz (f_len fP)) (wz (il_NO (ix_L X) + f_out fP)) x24 x28 x29 (wz (f_dist fP)) m).
Proof.
  intros fP x5 x6 x7 x10 x11 x14 x24 x28 x29 me m XO HSg HA HRS HT FI HS MU0 WM0 OUT MI Efr Rd Rd32 Rlen Rol. tp_open XO HRS HT FI HS.
  destruct (do3_shape xx fP ltac:(lia)) as (E1 & E2 & E3 & E4 & E5). cbn [x_window xx ffx_of] in E5. rewrite Efr in E5.
  eapply evt_mono.
  - eapply (ffB_do3 RT AF X Σ s c r F fc (f_ob fP) (f_out fP) (f_len fP) (f_dist fP) (f_hold fP) (f_bits fP) (f_in fP) _ _ _ _ _ _ _ _ _ _ _ me m);
      first [ exact CP | exact HSg | exact HA | exact Gwin | exact MU0 | exact WM0 | exact OUT | exact MI | reflexivity
            | intros i Hi; apply Fbytes; exact Hi | rewrite <- Pin; lia | lia ].
  - intros ms' PO. w3tp_close XO HSg HA Whas Fwb PO HS FI E1 E2 E3 E4 E5.
Qed.

Lemma ffB_w3c_tp : forall fP (x5 x10 x11 x14 x19 x24 x28 x29 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c fP ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m -> FOUTB X c (f_ob fP) (f_out fP) m -> mem_inv bsegs m ->
  f_from fP = FOut (f_out fP - f_dist fP) -> 1 <= f_dist fP <= f_out fP -> f_dist fP < 2^32 ->
  0 <= f_len fP < 2^31 -> f_out fP + f_len fP <= arr_len (ic_outbuf c) ->
  evt bsegs (TPOSTB X s c r sv F fc me (FCont (copy_tail xx (copy_while3 xx fP))))
    (FFCC X s c r F fc (f_in fP) (f_hold fP) (f_bits fP) 0xa982c x5 (wz (il_NO (ix_L X) + f_out fP)) (wz (il_NO (ix_L X) + f_out fP)) x10 x11 x14 (wz (f_len fP)) x19
          x24 x28 x29 (wz (f_dist fP)) m).
Proof.
  intros fP x5 x10 x11 x14 x19 x24 x28 x29 me m XO HSg HA HRS HT FI HS MU0 WM0 OUT MI Efr Rd Rd32 Rlen Rol. tp_open XO HRS HT FI HS.
  destruct (w3_shape xx fP ltac:(lia)) as (E1 & E2 & E3 & E4 & E5). cbn [x_window xx ffx_of] in E5.
  assert (SR : srcn s (f_out fP) (f_from fP) (f_len fP)) by (rewrite Efr; cbn; lia).
  ix_openk XO.
  unfold FFCC. unfold ff_spB. ustep 0xa9c90. zs.
  eapply evt_mono.
  - eapply evt_eq; [| eapply (ffB_w3eB RT AF X Σ s c r F fc (f_from fP) (f_ob fP) (f_out fP) (f_len fP) (f_hold fP) (f_bits fP) (f_in fP) _ _ _ _ _ _ _ _ _ _ _ me m);
      first [ exact CP | exact HSg | exact HA | exact Gwin | exact MU0 | exact WM0 | exact OUT | exact MI | reflexivity | intros _; exact SR
            | intros i Hi; apply Fbytes; exact Hi | rewrite <- Pin; lia | lia ] ].
    eapply FFCC_intro; unfold ff_spB; rewrite ?Efr; ffregB.
  - intros ms' PO. w3tp_close XO HSg HA Whas Fwb PO HS FI E1 E2 E3 E4 E5.
Qed.

Lemma ffB_w3d_tp : forall fP (x5 x7 x10 x11 x14 x19 x24 x28 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c fP ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m -> FOUTB X c (f_ob fP) (f_out fP) m -> mem_inv bsegs m ->
  f_from fP = FOut (f_out fP - f_dist fP) -> 1 <= f_dist fP <= f_out fP -> f_dist fP < 2^32 ->
  0 <= f_len fP < 2^31 -> f_out fP + f_len fP <= arr_len (ic_outbuf c) ->
  evt bsegs (TPOSTB X s c r sv F fc me (FCont (copy_tail xx (copy_while3 xx fP))))
    (FFCC X s c r F fc (f_in fP) (f_hold fP) (f_bits fP) 0xa9a64 x5 (wz (il_NO (ix_L X) + f_out fP)) x7 x10 x11 x14 (wz (f_len fP)) x19
          x24 x28 (wz (il_NO (ix_L X) + f_out fP)) (wz (f_dist fP)) m).
Proof.
  intros fP x5 x7 x10 x11 x14 x19 x24 x28 me m XO HSg HA HRS HT FI HS MU0 WM0 OUT MI Efr Rd Rd32 Rlen Rol. tp_open XO HRS HT FI HS.
  destruct (w3_shape xx fP ltac:(lia)) as (E1 & E2 & E3 & E4 & E5). cbn [x_window xx ffx_of] in E5.
  assert (SR : srcn s (f_out fP) (f_from fP) (f_len fP)) by (rewrite Efr; cbn; lia).
  ix_openk XO.
  unfold FFCC. unfold ff_spB. zs. br_true. zs.
  eapply evt_mono.
  - eapply evt_eq; [| eapply (ffB_w3eB RT AF X Σ s c r F fc (f_from fP) (f_ob fP) (f_out fP) (f_len fP) (f_hold fP) (f_bits fP) (f_in fP) _ _ _ _ _ _ _ _ _ _ _ me m);
      first [ exact CP | exact HSg | exact HA | exact Gwin | exact MU0 | exact WM0 | exact OUT | exact MI | reflexivity | intros _; exact SR
            | intros i Hi; apply Fbytes; exact Hi | rewrite <- Pin; lia | lia ] ].
    eapply FFCC_intro; unfold ff_spB; rewrite ?Efr; ffregB.
  - intros ms' PO. w3tp_close XO HSg HA Whas Fwb PO HS FI E1 E2 E3 E4 E5.
Qed.

Lemma ffB_w3x_tp : forall fP (x6 x7 x10 x11 x14 x19 x24 x28 x29 x30 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c fP ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m -> FOUTB X c (f_ob fP) (f_out fP) m -> mem_inv bsegs m ->
  f_from fP = FWin 0 -> is_window_blk s <> None -> 0 <= f_len fP <= iwsz s ->   (* [N4a]         P4: r9b's window size, srcn's bound *) f_out fP + f_len fP <= arr_len (ic_outbuf c) ->
  evt bsegs (TPOSTB X s c r sv F fc me (FCont (copy_tail xx (copy_while3 xx fP))))
    (FFCC X s c r F fc (f_in fP) (f_hold fP) (f_bits fP) 0xa9a50 (wz (il_NO (ix_L X) + f_out fP)) x6 x7 x10 x11 x14 (wz (f_len fP)) x19 x24 x28 x29 x30 m).
Proof.
  intros fP x6 x7 x10 x11 x14 x19 x24 x28 x29 x30 me m XO HSg HA HRS HT FI HS MU0 WM0 OUT MI Efr NWB Rlen Rol. tp_open XO HRS HT FI HS.
  assert (EWA : win_addr (ix_L X) (is_window_blk s) = il_Aw (ix_L X)) by (destruct (is_window_blk s); [reflexivity| exfalso; apply NWB; reflexivity]).
  pose proof (xo_win _ XO (Whas NWB)) as XW.
  assert (SR : srcn s (f_out fP) (f_from fP) (f_len fP)) by (rewrite Efr; cbn; split; [exact NWB| lia]).
  destruct (w3_shape xx fP ltac:(lia)) as (E1 & E2 & E3 & E4 & E5). cbn [x_window xx ffx_of] in E5.
  pose proof (frame_nowB X s c r sv me m XO HS MU0 WM0) as FRm. unfold ff_frame_cellsB, ff_spB in FRm. rewrite EWA in FRm.
  ix_openk XO.
  unfold FFCC. unfold ff_spB. zs. zs.
  eapply evt_mono.
  - eapply evt_eq; [| eapply (ffB_w3eC RT AF X Σ s c r F fc (f_from fP) (f_ob fP) (f_out fP) (f_len fP) (f_hold fP) (f_bits fP) (f_in fP) _ _ _ _ _ _ _ _ _ _ _ me m);
      first [ exact CP | exact HSg | exact HA | exact Gwin | exact MU0 | exact WM0 | exact OUT | exact MI | reflexivity | intros _; exact SR
            | intros i Hi; apply Fbytes; exact Hi | rewrite <- Pin; lia | lia ] ].
    eapply FFCC_intro; unfold ff_spB; rewrite ?Efr; ffregB.
  - intros ms' PO. w3tp_close XO HSg HA Whas Fwb PO HS FI E1 E2 E3 E4 E5.
Qed.

Lemma ffB_place : forall f1 (x5 x6 x7 x10 x11 x24 x29 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f1 ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m -> FOUTB X c (f_ob f1) (f_out f1) m -> mem_inv bsegs m ->
  window_ok xx (arr_len (ic_outbuf c)) (arr_len (is_window s)) f1 = true ->
  1 <= f_op f1 <= f_dist f1 -> f_dist f1 <= f_out f1 + f_op f1 -> f_dist f1 < 2^31 -> 3 <= f_len f1 ->
  evt bsegs (TPOSTB X s c r sv F fc me (FCont (copy_tail xx (copy_while3 xx (ff_place xx f1)))))
    (FFCC X s c r F fc (f_in f1) (f_hold f1) (f_bits f1) PB_FF_WIN x5 x6 x7 x10 x11 (wz (is_wnext s)) (wz (f_len f1)) (wz (il_NO (ix_L X) + f_out f1))
          x24 (wz (f_op f1)) x29 (wz (f_dist f1)) m).
Proof.
  (* [N4a]         P4 resolve: BOTH (the both lineage's tp_open; r9b only named Fwb' in an HT destruct the both side does not have) *)
  intros f1 x5 x6 x7 x10 x11 x24 x29 me m XO HSg HA HRS HT FI HS MU0 WM0 OUT MI WOK Rop Rdo Rd31 Rlen. tp_open XO HRS HT FI HS.
  pose proof HRS as HRS0. pose proof HT as HT0. Zg_inffast_defs.ffx_pose HRS0 HT0. clear HRS0 HT0.
  unfold window_ok in WOK. cbn [x_wnext x_wsize x_whave xx ffx_of f_op f_len f_out fset_op] in WOK.
  apply andb_prop in WOK. destruct WOK as [WL WOK]. apply Z.leb_le in WL.
  destruct ARRS as (AW1 & AW2 & AW3 & AW).
  assert (Wsum : is_wnext s < f_op f1 -> f_op f1 <= is_wsize s + is_wnext s).
  { intros Hlt. destruct (Z.eq_dec (is_wnext s) 0) as [E0|E0].
    - replace (is_wnext s =? 0) with true in WOK by (symmetry; apply Z.eqb_eq; lia).
      apply andb_prop in WOK. destruct WOK as [W1 _]. apply Z.leb_le in W1. lia.
    - replace (is_wnext s =? 0) with false in WOK by (symmetry; apply Z.eqb_neq; lia).
      replace (is_wnext s <? f_op f1) with true in WOK by (symmetry; apply Z.ltb_lt; lia).
      apply andb_prop in WOK. destruct WOK as [W1 _]. apply Z.leb_le in W1. lia. }
  rewrite ff_place_eq by (cbn [x_wnext x_wsize xx ffx_of]; first [ lia | exact Wsum ]).
  cbn [x_wnext x_wsize xx ffx_of].

  pose proof (frame_nowB X s c r sv me m XO HS MU0 WM0) as FRm. unfold ff_frame_cellsB, ff_spB in FRm.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f1)) (f_out f1) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  ix_openk XO.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold FFCC, PB_FF_WIN. unfold ff_spB.
  zs. br_cases Kw.
  -
    replace (is_wnext s =? 0) with true in WOK |- * by (symmetry; apply Z.eqb_eq; lia).
    apply andb_prop in WOK. destruct WOK as [W1 WOK]. apply Z.leb_le in W1.
    assert (NWB : is_window_blk s <> None) by (intros E; pose proof (Wnone E); lia).
    assert (EWA : win_addr (ix_L X) (is_window_blk s) = il_Aw (ix_L X)) by (destruct (is_window_blk s); [reflexivity| exfalso; apply NWB; reflexivity]).
    pose proof (xo_win _ XO (Whas NWB)) as XW. pose proof (AW NWB) as WN. rewrite WN in WOK. rewrite EWA in FRm.
    do 4 zs. rewrite ?Zg_inffast_defs.zext32_swrap, ?Zg_inffast_defs.zext32_land. rewrite ?(wrap32_id (is_wsize s - f_op f1)) by lia.
    rewrite ?(land_u32_small (is_wsize s - f_op f1)) by lia.

    zs. zs. ustep 0xa9c90. do 4 zs. ustep 0xa9c90.
    zs. br_cases K1.
    +
      replace (f_op f1 <? f_len f1) with false in WOK |- * by (symmetry; apply Z.ltb_ge; lia). bfact WOK.
      eapply evt_eq; [| eapply (ffB_w3a_tp (fset_from f1 (FWin (is_wsize s - f_op f1))) _ _ _ _ _ _ _ _ _ me m); fnorm;
        first [assumption | cbn [srcn]; split; [exact NWB| lia] | lia] ].
      eapply FFCC_intro; fnorm; ffregB.
    +
      replace (f_op f1 <? f_len f1) with true in WOK |- * by (symmetry; apply Z.ltb_lt; lia). bfact WOK.
      destruct (pl_leg1_shape xx f1 (is_wsize s - f_op f1) ltac:(lia)) as (G1 & G2 & G3 & G4 & G5 & G7 & G9). cbn [x_window xx ffx_of] in G9.
      set (g := pl_leg1 xx f1 (is_wsize s - f_op f1)) in *.
      zs. rewrite ?ZG_dkit.bv_swrap32_id by lia. zs. zs.
      eapply evt_cut.
      { eapply evt_eq; [| eapply (ffB_opcd RT AF X Σ s c r F fc 0xa96f8 (Z.to_nat (f_op f1)) (FWin (is_wsize s - f_op f1)) (f_ob f1) (f_out f1) (f_op f1) (f_hold f1) (f_bits f1) (f_in f1) _ _ _ _ _ _ _ (wz (f_len f1 - f_op f1)) _ (wz (f_dist f1)) me m);
          first [ left; reflexivity | exact CP | exact HSg | exact HA | exact Gwin | exact MU0 | exact WM0 | exact OUT | exact MI | reflexivity
                | cbn [srcn]; split; [exact NWB| lia] | intros i Hi; apply Fbytes; exact Hi | rewrite <- Pin; lia | lia ] ].
        eapply FFCC_intro; fnorm; ffregB. }
      intros ms' (y10 & y14 & y29 & m' & -> & MU & WM & MI' & OUT' & OBT').
      eapply evt_eq; [| eapply (ffB_w3c_tp (pl_out g) _ _ _ _ _ _ _ _ me m'); unfold pl_out; fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7, ?G9;
        first [ assumption | reflexivity | lia
              | eapply finv_after_copyB; [exact FI| fnorm; rewrite ?G1, ?G2, ?G3, ?G7, ?G9, ?cblit_len2; first [reflexivity | assumption | lia] ..] ] ].
      eapply FFCC_intro; unfold pl_out; fnorm; rewrite ?G2, ?G3, ?G1, ?G5, ?G7; ffregB.
  -
    replace (is_wnext s =? 0) with false in WOK |- * by (symmetry; apply Z.eqb_neq; lia).
    assert (NWB : is_window_blk s <> None) by (intros E; pose proof (Wnone E) as E0; destruct (Wz E0); lia).
    assert (EWA : win_addr (ix_L X) (is_window_blk s) = il_Aw (ix_L X)) by (destruct (is_window_blk s); [reflexivity| exfalso; apply NWB; reflexivity]).
    pose proof (xo_win _ XO (Whas NWB)) as XW. pose proof (AW NWB) as WN. rewrite WN in WOK. rewrite EWA in FRm.
    zs. br_cases K3.
    +
      replace (is_wnext s <? f_op f1) with false in WOK |- * by (symmetry; apply Z.ltb_ge; lia).
      do 3 zs. rewrite ?Zg_inffast_defs.zext32_swrap, ?Zg_inffast_defs.zext32_land. rewrite ?(wrap32_id (is_wnext s - f_op f1)) by lia.
      rewrite ?(land_u32_small (is_wnext s - f_op f1)) by lia.
      zs. zs. ustep 0xa9c90. do 4 zs. ustep 0xa9c90.
      zs. br_cases K1.
      * replace (f_op f1 <? f_len f1) with false in WOK |- * by (symmetry; apply Z.ltb_ge; lia). bfact WOK.
        eapply evt_eq; [| eapply (ffB_w3a_tp (fset_from f1 (FWin (is_wnext s - f_op f1))) _ _ _ _ _ _ _ _ _ me m); fnorm;
          first [assumption | cbn [srcn]; split; [exact NWB| lia] | lia] ].
        eapply FFCC_intro; fnorm; ffregB.
      * replace (f_op f1 <? f_len f1) with true in WOK |- * by (symmetry; apply Z.ltb_lt; lia). bfact WOK.
        destruct (pl_leg1_shape xx f1 (is_wnext s - f_op f1) ltac:(lia)) as (G1 & G2 & G3 & G4 & G5 & G7 & G9). cbn [x_window xx ffx_of] in G9.
        set (g := pl_leg1 xx f1 (is_wnext s - f_op f1)) in *.
        zs. rewrite ?ZG_dkit.bv_swrap32_id by lia. zs. zs.
        eapply evt_cut.
        { eapply evt_eq; [| eapply (ffB_opcd RT AF X Σ s c r F fc 0xa97ac (Z.to_nat (f_op f1)) (FWin (is_wnext s - f_op f1)) (f_ob f1) (f_out f1) (f_op f1) (f_hold f1) (f_bits f1) (f_in f1) _ _ _ _ _ _ _ (wz (f_len f1 - f_op f1)) _ (wz (f_dist f1)) me m);
            first [ right; reflexivity | exact CP | exact HSg | exact HA | exact Gwin | exact MU0 | exact WM0 | exact OUT | exact MI | reflexivity
                  | cbn [srcn]; split; [exact NWB| lia] | intros i Hi; apply Fbytes; exact Hi | rewrite <- Pin; lia | lia ] ].
          eapply FFCC_intro; fnorm; ffregB. }
        intros ms' (y10 & y14 & y29 & m' & -> & MU & WM & MI' & OUT' & OBT').
        eapply evt_eq; [| eapply (ffB_w3c_tp (pl_out g) _ _ _ _ _ _ _ _ me m'); unfold pl_out; fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7, ?G9;
          first [ assumption | reflexivity | lia
                | eapply finv_after_copyB; [exact FI| fnorm; rewrite ?G1, ?G2, ?G3, ?G7, ?G9, ?cblit_len2; first [reflexivity | assumption | lia] ..] ] ].
        eapply FFCC_intro; unfold pl_out; fnorm; rewrite ?G2, ?G3, ?G1, ?G5, ?G7; ffregB.
    +
      replace (is_wnext s <? f_op f1) with true in WOK |- * by (symmetry; apply Z.ltb_lt; lia).
      apply andb_prop in WOK. destruct WOK as [W1 WOK]. apply Z.leb_le in W1.
      do 4 zs. rewrite ?Zg_inffast_defs.zext32_swrap, ?Zg_inffast_defs.zext32_land. rewrite ?(wrap32_id (is_wsize s + is_wnext s - f_op f1)) by lia.
      rewrite ?(land_u32_small (is_wsize s + is_wnext s - f_op f1)) by lia.
      zs. zs. ustep 0xa9c90. do 4 zs. ustep 0xa9c90.

      zs. zs. rewrite ?ZG_dkit.bv_swrap32_id by lia.
      zs. br_cases K1.
      *
        replace (f_op f1 - is_wnext s <? f_len f1) with false in WOK |- * by (symmetry; apply Z.ltb_ge; lia). bfact WOK.
        eapply evt_eq; [| eapply (ffB_w3a_tp (fset_op (fset_from f1 (FWin (is_wsize s + is_wnext s - f_op f1))) (f_op f1 - is_wnext s)) _ _ _ _ _ _ _ _ _ me m); fnorm;
          first [assumption | cbn [srcn]; split; [exact NWB| lia] | lia] ].
        eapply FFCC_intro; fnorm; ffregB.
      *
        replace (f_op f1 - is_wnext s <? f_len f1) with true in WOK |- * by (symmetry; apply Z.ltb_lt; lia).
        apply andb_prop in WOK. destruct WOK as [W2 WOK]. apply Z.leb_le in W2.
        destruct (pl_leg2a_shape xx f1 ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia)) as (G1 & G2 & G3 & G4 & G5 & G7 & G9). cbn [x_window x_wsize x_wnext xx ffx_of] in G4, G7, G9.
        set (g := pl_leg2a xx f1) in *.
        zs. rewrite ?ZG_dkit.bv_swrap32_id by lia. zs. zs. zs.
        eapply evt_cut.
        { eapply evt_eq; [| eapply (ffB_opa RT AF X Σ s c r F fc (Z.to_nat (f_op f1 - is_wnext s)) (FWin (is_wsize s + is_wnext s - f_op f1)) (f_ob f1) (f_out f1) (f_op f1 - is_wnext s) (f_hold f1) (f_bits f1) (f_in f1) _ _ _ _ _ _ (wz (f_len f1 - (f_op f1 - is_wnext s))) _ (wz (f_dist f1)) me m);
            first [ exact CP | exact HSg | exact HA | exact Gwin | exact MU0 | exact WM0 | exact OUT | exact MI | reflexivity
                  | cbn [srcn]; split; [exact NWB| lia] | intros i Hi; apply Fbytes; exact Hi | rewrite <- Pin; lia | lia ] ].
          eapply FFCC_intro; fnorm; ffregB. }
        intros ms' (y14 & m' & -> & MU & WM & MI' & OUT' & OBT').
        assert (FI1 : FINV (ixP X) s c g).
        { eapply finv_after_copyB; [exact FI| ..]; rewrite ?G1, ?G2, ?G3, ?G7, ?G9, ?cblit_len2; first [reflexivity | exact OBT' | lia]. }

        pose proof (frame_nowB X s c r sv me m' XO HS MU WM) as FRm'. unfold ff_frame_cellsB, ff_spB in FRm'. rewrite EWA in FRm'.
        unfold FFCC, ff_spB. zs. zs. br_cases K2.
        --
          replace (is_wnext s <? f_len f1 - (f_op f1 - is_wnext s)) with false in WOK |- * by (symmetry; apply Z.ltb_ge; lia). bfact WOK.
          eapply evt_eq; [| eapply (ffB_w3x_tp (fset_from g (FWin 0)) _ _ _ _ _ _ _ _ _ _ me m'); fnorm; rewrite ?G1, ?G2, ?G3, ?G4, ?G5, ?G7, ?G9;
            first [ assumption | reflexivity | lia ] ].
          eapply FFCC_intro; fnorm; rewrite ?G2, ?G3, ?G1, ?G4, ?G7; ffregB.
        --
          replace (is_wnext s <? f_len f1 - (f_op f1 - is_wnext s)) with true in WOK |- * by (symmetry; apply Z.ltb_lt; lia). bfact WOK.
          destruct (pl_leg2b_shape xx g ltac:(cbn; lia)) as (H1 & H2 & H3 & H4 & H5 & H7 & H9). cbn [x_window x_wnext xx ffx_of] in H4, H7, H9.
          rewrite G1 in H1. rewrite G2 in H2. rewrite G3 in H3. rewrite G4 in H4. rewrite G5 in H5. rewrite G7 in H7. rewrite G9, G7 in H9.
          set (h := pl_leg2b xx g) in *.
          zs. rewrite ?ZG_dkit.bv_swrap32_id by lia. zs. zs.
          eapply evt_cut.
          { eapply evt_eq; [| eapply (ffB_opb RT AF X Σ s c r F fc (Z.to_nat (is_wnext s)) (FWin 0) (f_ob g) (f_out g) (is_wnext s) (f_hold f1) (f_bits f1) (f_in f1) _ _ _ _ _ (wz (f_len g - is_wnext s)) _ _ _ (wz (f_dist f1)) me m');
              rewrite ?G7, ?G9; first [ exact CP | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact OUT' | exact MI' | reflexivity
                    | cbn [srcn]; split; [exact NWB| lia] | exact OBT' | rewrite ?cblit_len2; lia | rewrite <- Pin; lia | lia ] ].
            eapply FFCC_intro; fnorm; rewrite ?G7, ?G4; ffregB. }
          intros ms2 (y28 & m2 & -> & MU2 & WM2 & MI2 & OUT2 & OBT2).
          unfold FFCC, ff_spB.
          eapply evt_eq; [| eapply (ffB_w3d_tp (pl_out h) _ _ _ _ _ _ _ _ me m2); unfold pl_out; fnorm; rewrite ?H1, ?H2, ?H3, ?H4, ?H5, ?H7, ?H9;
            first [ assumption | reflexivity | lia
                  | eapply finv_after_copyB; [exact FI1| fnorm; rewrite ?H1, ?H2, ?H3, ?H7, ?H9, ?G1, ?G2, ?G3, ?G7, ?G9, ?cblit_len2; first [reflexivity | assumption | lia] ..] ] ].
          eapply FFCC_intro; unfold pl_out; fnorm; rewrite ?H2, ?H3, ?H1, ?H4, ?H5, ?H7; ffregB.
Qed.
End WIN. End RTS.
