(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                            md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(*                           (          s1b): this text's conflict blocks resolved by                        (B steps kept, A's n = 0 lines placed; block 1 = OURS), for hand-back to               *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                          md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dist.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (13) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dist.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (13) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dist.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dist.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 4fd439b1f27d2b7cc810ce746eb375e4 *)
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_dist.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_exit.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInffast17.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateOkb.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_win.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_brk.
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
Import Zg_inffast_win (ff_place, ff_winres).
Import Zg_inffast_dist (ff_dres2, ff_distres, ff_dok2, ff_distok).
Tactic Notation "fnorm" "in" hyp(H) := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop] in H.
Local Ltac bfact H := first [apply Z.leb_le in H | apply Z.ltb_lt in H | apply Z.ltb_ge in H | apply Z.leb_gt in H].

Section RTS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Section DIST.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).
(* n = 0: inflate_fast's room is a live chunk (out_live; the caller's 258 bytes of room) *)
Hypothesis OLV : out_live X.
Local Notation xx := (ffx_of s c r).

Local Ltac tp_open XO HRS HT FI HS :=
  pose proof HRS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6);
  lazymatch type of HS with FFMsB ?X ?s ?c ?r ?sv ?me =>
    pose proof HS as (FR & GA & GT & ZS & Gc & Gwin & IN & ARRS & LAY & ZSH);
    pose proof (CPSB_of X s c r XO HT ARRS OLV) as CP
  end;
  lazymatch type of FI with FINV _ _ _ ?fP =>
    pose proof FI as (Fb & Fh & Fin & Fout & Fob & Fbytes);
    pose proof HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
                 & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Cwb);
    cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pin, Pout, Whas, Bin, Bout;
    assert (RH64 : 0 <= f_hold fP < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 Fh)|]; apply Z.pow_le_mono_r; lia)
  end.

Lemma ffB_win : forall f (x5 x6 x7 x10 x14 x24 x28 x29 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m -> FOUTB X c (f_ob f) (f_out f) m -> mem_inv bsegs m ->
  wrap32 (f_out f - x_beg xx) < f_dist f -> 1 <= f_dist f < 2^31 -> 3 <= f_len f ->
  (let opw := wrap32 (f_dist f - wrap32 (f_out f - x_beg xx)) in
   if (is_whave s <? opw) && negb (is_sane s =? 0) then true
   else window_ok xx (arr_len (ic_outbuf c)) (arr_len (is_window s)) (fset_op f opw)) = true ->
  evt bsegs (TPOSTB X s c r sv F fc me (ff_winres xx f))
    (FFCC X s c r F fc (f_in f) (f_hold f) (f_bits f) 0xa9410 x5 x6 x7 x10 (wz (il_NO (ix_L X) + x_beg xx)) x14 (wz (f_len f)) (wz (il_NO (ix_L X) + f_out f))
          x24 x28 x29 (wz (f_dist f)) m).
Proof.
  intros f x5 x6 x7 x10 x14 x24 x28 x29 me m XO HSg HA HRS HT FI HS MU0 WM0 OUT MI Hbr Rd Rlen WOK. tp_open XO HRS HT FI HS.
  pose proof HRS as HRS0. pose proof HT as HT0. Zg_inffast_defs.ffx_pose HRS0 HT0. clear HRS0 HT0.
  cbv zeta in WOK. unfold ff_winres.
  rewrite (wrap32_id (f_out f - x_beg xx)) in Hbr, WOK |- * by lia.
  rewrite (wrap32_id (f_dist f - (f_out f - x_beg xx))) in WOK |- * by lia.
  set (opw := f_dist f - (f_out f - x_beg xx)) in *.
  change (x_whave xx) with (is_whave s). change (x_sane xx) with (is_sane s).

  pose proof (frame_nowB X s c r sv me m XO HS MU0 WM0) as FRm. unfold ff_frame_cellsB, ff_spB in FRm.
  pose proof GT as GTm. unfold ffWlB in MU0.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS.
  apply (isT_munch bsegs me m (ix_L X) s (ffWlB X)) in GTm; [| exact MU0 | unfold ffWlB; cbn [disjoint_from]; lia ].
  ix_openk XO. pose proof HSg as (LV & FRS & SP0).
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (ART_of_ffWlB RT AF X Σ me m XO HSg HA MU0 WM0) as HAm.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SR0, SRA.
  unfold FFCC. unfold ff_spB.

  (* [N4a]         P4 resolve: BOTH (r9b: renames only in the text the both side replaced) *)
  zs. zs.
  reg_num 28 ltac:(fun a => replace (wz a) with (wz opw) by (f_equal; rewrite ?ZG_dkit.bv_swrap32_id by lia; lia)).

  zs. zs. zs. zs. br_cases K.
  -
    replace (is_whave s <? opw) with false in WOK |- * by (symmetry; apply Z.ltb_ge; lia). cbn [andb] in WOK |- *.
    eapply evt_eq; [| eapply (ffB_place RT AF X Σ s c r sv F fc OLV (fset_op f opw) _ _ _ _ _ _ _ me m); fnorm; first [assumption | lia] ].
    eapply FFCC_intro; fnorm; ffregB.
  -
    replace (is_whave s <? opw) with true in WOK |- * by (symmetry; apply Z.ltb_lt; lia). cbn [andb] in WOK |- *.
    destruct GTm as [padT GTm]. unfold isT_cells in GTm.
    zs. zs. zs. zs. if_false. zs. zs. br_cases Ks.
    +
      replace (is_sane s =? 0) with false in WOK |- * by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in WOK |- *.
      eapply evt_mono.
      * eapply evt_eq; [| eapply (ff_brk3B RT AF X Σ s c r sv F fc (fset_op f opw) MSG_ff_invalid_distance_too_far_back _ _ _ _ _ _ _ _ _ _ _ m);
          first [ exact XO | exact HSg | exact HAm | exact HRS | exact HT | unfold FINV; fnorm; exact FI
                | eapply (FFMsB_transport RT AF X s c r sv Σ); [exact XO| exact HSg| exact HA| exact Whas| (eapply ff_typed_wbB; exact HT)| exact HS| exact MU0| exact WM0]
                | unfold FOUTB; fnorm; unfold FOUTB in OUT; exact OUT | exact MI | reflexivity | vm_compute; reflexivity ] ].
        unfold PB_FF_BRK3. eapply FFLB_intro; fnorm; unfold ff_spB; ffregB.
      * intros ms' PO. eapply tpostB_of_brk; [exact PO| unfold FINV; fnorm; exact FI| exact MU0| exact WM0].
    +
      replace (is_sane s =? 0) with true in WOK |- * by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in WOK |- *.
      eapply evt_eq; [| eapply (ffB_place RT AF X Σ s c r sv F fc OLV (fset_op f opw) _ _ _ _ _ _ _ me m); fnorm; first [assumption | lia] ].
      eapply FFCC_intro; fnorm; ffregB.
Qed.

(* [N4a]         P4 resolve: BOTH (r9b: renames + Fwb' in an HT destruct the both side does not have) *)
Lemma ffB_dtail : forall f2 e (x6 x7 x10 x11 x14 x24 x28 x29 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f2 ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m -> FOUTB X c (f_ob f2) (f_out f2) m -> mem_inv bsegs m ->
  0 <= f_dist f2 < 65536 -> 0 <= e <= 15 -> e <= f_bits f2 ->
  ff_dok2 xx (arr_len (ic_outbuf c)) (arr_len (is_window s)) e f2 = true ->
  evt bsegs (TPOSTB X s c r sv F fc me (ff_dres2 xx e f2))
    (FFCC X s c r F fc (f_in f2) (f_hold f2) (f_bits f2) PB_FF_DTAIL (wz e) x6 x7 x10 x11 x14 (wz (f_len f2)) (wz (il_NO (ix_L X) + f_out f2))
          x24 x28 x29 (wz (f_dist f2)) m).
Proof.
  intros f2 e x6 x7 x10 x11 x14 x24 x28 x29 me m XO HSg HA HRS HT FI HS MU0 WM0 OUT MI Rval Re He DOK. tp_open XO HRS HT FI HS.
  pose proof HRS as HRS0. pose proof HT as HT0. Zg_inffast_defs.ffx_pose HRS0 HT0. clear HRS0 HT0.
  pose proof (Z_infl_c_tab.ones_range15 e Re) as ROe.

  unfold ff_dok2 in DOK. cbn [f_bits f_dist f_hold f_out f_len f_op fset_dist fdrop fset_op fset_hold fset_bits] in DOK.
  change (x_whave xx) with (is_whave s) in DOK. change (x_sane xx) with (is_sane s) in DOK.
  apply andb_prop in DOK. destruct DOK as [D1 DOK]. apply andb_prop in DOK. destruct DOK as [DOK DW].
  apply andb_prop in DOK. destruct DOK as [DOK D4]. apply andb_prop in DOK. destruct DOK as [D2 D3]. bfact D1. bfact D2. bfact D3. bfact D4.
  unfold ff_dres2. cbn [f_bits f_dist f_hold f_out f_len f_op f_in f_ob f_from fset_dist fdrop fset_op fset_hold fset_bits fset_from].
  rewrite land_wrap32_zmask in D2, DW |- * by lia.
  pose proof (Z.mod_pos_bound (f_hold f2) (2 ^ e) ltac:(apply Z.pow_pos_nonneg; lia)) as Rmod.
  assert (Rpe : 2 ^ e <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2 ^ 15) with 32768 in Rpe.
  rewrite (wrap32_id (f_dist f2 + f_hold f2 mod 2 ^ e)) in D2, DW |- * by lia.
  set (dist := f_dist f2 + f_hold f2 mod 2 ^ e) in *.

  pose proof (frame_nowB X s c r sv me m XO HS MU0 WM0) as FRm. unfold ff_frame_cellsB, ff_spB in FRm.
  ix_openk XO.
  assert (FI3 : FINV (ixP X) s c (fdrop (fset_dist f2 dist) e)) by (eapply (Zg_inffast_dist.finv_drop (ixP X) s c f2 _ e FI); [lia| reflexivity ..]).
  unfold FFCC, PB_FF_DTAIL. unfold ff_spB.

  zs. zs. zs. rewrite clang_mask32 by lia. zs. rewrite (Z.land_ones (f_hold f2) e) by lia.
  zs. rewrite (land63_small e) by lia.
  zs. replace (f_hold f2 mod 2 ^ e + f_dist f2) with dist by lia.
  zs. reg_num 10 ltac:(fun a => replace (wz a) with (wz (f_out f2 - x_beg xx)) by (f_equal; rewrite ?ZG_dkit.bv_swrap32_id by lia; lia)).
  zs. rewrite ?ZG_dkit.bv_swrap32_id by lia.
  rewrite (wrap32_id (f_out f2 - x_beg xx)) in DW |- * by lia.
  zs. br_cases K.
  -
    replace (f_out f2 - x_beg xx <? dist) with false by (symmetry; apply Z.ltb_ge; lia).
    eapply evt_eq; [| eapply (ffB_do3_tp RT AF X Σ s c r sv F fc OLV (fset_from (fdrop (fset_dist f2 dist) e) (FOut (f_out f2 - dist))) _ _ _ _ _ _ _ _ _ me m); fnorm;
      first [ assumption | reflexivity | lia ] ].
    unfold PB_FF_OUT. eapply FFCC_intro; fnorm; ffregB.
  -
    replace (f_out f2 - x_beg xx <? dist) with true in DW |- * by (symmetry; apply Z.ltb_lt; lia).
    eapply evt_eq; [| eapply (ffB_win (fdrop (fset_dist f2 dist) e) _ _ _ _ _ _ _ _ me m); fnorm;
      first [ assumption | rewrite wrap32_id by lia; lia | lia
            | rewrite (wrap32_id (f_out f2 - x_beg xx)) by lia; exact DW ] ].
    eapply FFCC_intro; fnorm; ffregB.
Qed.

Lemma ffB_dist : forall p i f (x5 x6 x7 x10 x24 x28 x29 x30 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m -> FOUTB X c (f_ob f) (f_out f) m -> mem_inv bsegs m ->
  p = is_distcode s -> 0 <= i < ctab_size p ->
  ff_distok xx (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) (code_at s (is_distcode s) i) f = true ->
  evt bsegs (TPOSTB X s c r sv F fc me (ff_distres xx (code_at s (is_distcode s) i) f))
    (FFCC X s c r F fc (f_in f) (f_hold f) (f_bits f) PB_FF_DIST x5 x6 x7 x10 (wz (cp_addr haII (ix_L X) (is_distcode s) + 4 * i))
          (wz (code_op (code_at s (is_distcode s) i))) (wz (f_len f)) (wz (il_NO (ix_L X) + f_out f)) x24 x28 x29 x30 m).
Proof.
  intros p i f x5 x6 x7 x10 x24 x28 x29 x30 me m XO HSg HA HRS HT FI HS MU0 WM0 OUT MI Ep Hi DOK. subst p. tp_open XO HRS HT FI HS.
  pose proof HRS as HRS0. pose proof HT as HT0. Zg_inffast_defs.ffx_pose HRS0 HT0. clear HRS0 HT0.
  pose proof (code_op_range (code_at s (is_distcode s) i)) as ROP. pose proof (code_val_range (code_at s (is_distcode s) i)) as Rval.
  assert (Re : 0 <= Z.land (code_op (code_at s (is_distcode s) i)) 15 <= 15).
  { pose proof (land_ones_range (code_op (code_at s (is_distcode s) i)) 4 ltac:(lia)) as HH. change (2^4 - 1) with 15 in HH. change (2^4) with 16 in HH. lia. }
  unfold ff_distres. unfold ff_distok in DOK. cbv zeta in DOK. cbn [f_bits f_in fset_dist] in DOK.
  set (e := Z.land (code_op (code_at s (is_distcode s) i)) 15) in *.
  apply andb_prop in DOK. destruct DOK as [DP DOK].
  ix_openk XO. pose proof HSg as (LV & FRS & SP0).
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  (* [N4a]         P4 resolve: BOTH (r9b: renames only) *)
  pose proof (ART_of_ffWlB RT AF X Σ me m XO HSg HA MU0 WM0) as HAm.
  pose proof (icodes_nowB X s c r sv me m XO HS MU0) as Gcm.
  pose proof (cp_addr_bnd (ix_L X) (is_distcode s) i CPD Hi ltac:(lia)) as CPB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SR0, SRA.
  unfold ffWlB in MU0.
  unfold FFCC, PB_FF_DIST. unfold ff_spB.

  zs.
  pose proof (code_granule0 RT AF Σ m (ix_L X) (is_distcode s) i 2 _ HAm INs ltac:(lia) CPD Hi ltac:(lia) eq_refl) as RS.
  fs. fs. fs. clear RS. fs.
  pose proof (code_rd_valA m (ix_L X) s (is_distcode s) i (wa (cp_addr haII (ix_L X) (is_distcode s) + 4 * i + 2)) MI Gcm CPD Hi eq_refl) as RD.
  zs. rewrite (zx16_small (code_val (code_at s (is_distcode s) i))) by exact Rval. clear RD.
  zs. change (Z.land (code_op (code_at s (is_distcode s) i)) 15) with e.
  zs. br_cases K0.
  -
    replace (f_bits f <? e) with false in DOK |- * by (symmetry; apply Z.ltb_ge; lia). cbv iota in DOK. cbv iota.
    eapply evt_eq; [| eapply (ffB_dtail (fset_dist f (code_val (code_at s (is_distcode s) i))) e _ _ _ _ _ _ _ _ me m); fnorm;
      first [assumption | lia] ].
    eapply FFCC_intro; fnorm; ffregB.
  - replace (f_bits f <? e) with true in DP, DOK |- * by (symmetry; apply Z.ltb_lt; lia). cbv iota in DOK. cbv iota.
    apply andb_prop in DP. destruct DP as [DP1 DP2]. bfact DP1.
    destruct (Zg_inffast_dist.finv_pull (ixP X) s c r (fset_dist f (code_val (code_at s (is_distcode s) i))) ltac:(exact FI) HT ltac:(fnorm; lia) ltac:(fnorm; lia)) as [FI2 EP].
    cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input] in EP. fnorm in EP. rewrite EP in FI2. rewrite EP in DOK. rewrite ?EP in DP2. rewrite EP.
    fnorm in DP2. fnorm in DOK. fnorm.

    assert (XNiP : 0 < il_NI (ix_L X)) by (destruct (xo_ni _ XO) as [[XN|[_ XN1]] _]; [exact XN| rewrite <- ?Pin in *; lia]).   (* [N4a]         P4: r9b's NULL next_in; DP1 gives a nonempty input *)
    zs. ustep 0xa9c90.
    pose proof (in_acc1B RT AF X Σ m (f_in f) XO HSg HAm ltac:(rewrite <- Pin; lia)) as ACC.
    sh_reg 13 ACC RS OK BB. clear ACC. sh_load RS. sh_brh OK BB 14.
    destruct (ff_in_readB X s c r sv (f_in f) me m (wa (il_NI (ix_L X) + f_in f)) XO HT HS MU0 ltac:(lia) eq_refl) as [RD RV].
    zs. cbv beta. rewrite (bv8_small _ RV). clear RD.
    set (iv0 := arr_get (ic_input c) (f_in f)) in *.
    zs. rewrite (land63_small (f_bits f)) by lia. rewrite (Z.shiftl_mul_pow2 iv0 (f_bits f)) by lia.
    zs. rewrite ?ZG_dkit.bv_swrap32_id by lia. zs. zs. br_cases K1.
    +
      replace (f_bits f + 8 <? e) with false in DOK by (symmetry; apply Z.ltb_ge; lia).
      replace (f_bits f + 8 <? e) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota in DOK. cbv iota.
      zs. zs.
      eapply evt_eq; [| eapply (ffB_dtail _ e _ _ _ _ _ _ _ _ me m); fnorm; first [eassumption | lia] ].
      unfold PB_FF_DTAIL. eapply FFCC_intro; fnorm; ffregB.
    +
      replace (f_bits f + 8 <? e) with true in DP2 by (symmetry; apply Z.ltb_lt; lia). bfact DP2.
      replace (f_bits f + 8 <? e) with true in DOK by (symmetry; apply Z.ltb_lt; lia).
      replace (f_bits f + 8 <? e) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota in DOK. cbv iota.
      match goal with |- context [fpull xx ?G] =>
        destruct (Zg_inffast_dist.finv_pull (ixP X) s c r G FI2 HT ltac:(fnorm; lia) ltac:(fnorm; lia)) as [FI3 EP2] end.
      cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input] in EP2. fnorm in EP2. rewrite EP2 in FI3. rewrite EP2 in DOK. rewrite EP2. fnorm in DOK. fnorm.
      match goal with |- context [ff_dres2 xx e ?G] => set (f2 := G) in * end.

      ustep 0xa9c90.
      pose proof (in_acc1B RT AF X Σ m (f_in f + 1) XO HSg HAm ltac:(rewrite <- Pin; lia)) as ACC.
      sh_reg 11 ACC RS OK BB. clear ACC. sh_load RS. sh_brh OK BB 6.
      destruct (ff_in_readB X s c r sv (f_in f + 1) me m (wa (il_NI (ix_L X) + f_in f + 1)) XO HT HS MU0 ltac:(lia) ltac:(unfold wa; f_equal; lia)) as [RD RV1].
      zs. cbv beta. rewrite (bv8_small _ RV1). clear RD.
      set (iv1 := arr_get (ic_input c) (f_in f + 1)) in *.
      zs. zs. rewrite (land63_small (f_bits f + 8)) by lia. rewrite (Z.shiftl_mul_pow2 iv1 (f_bits f + 8)) by lia.
      zs. zs. zs.
      eapply evt_eq; [| eapply (ffB_dtail f2 e _ _ _ _ _ _ _ _ me m); subst f2; fnorm; first [eassumption | lia] ].
      unfold PB_FF_DTAIL. eapply FFCC_intro; subst f2; fnorm; ffregB.
Qed.
End DIST. End RTS.
