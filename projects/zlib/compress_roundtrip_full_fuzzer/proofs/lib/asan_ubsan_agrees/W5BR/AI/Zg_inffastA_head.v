(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                            md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(*                           (          s1b): this text's conflict blocks resolved by                        (B steps kept, A's n = 0 lines placed; block 1 = OURS), for hand-back to               *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                          md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_head.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (14) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_head.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (14) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_head.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_head.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 7b3d7b1a6215548223e2b8d748078321 *)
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_exit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_copy.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_win.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_dist.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_len.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST1.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_brk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_lit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_len.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV).
Import Z_infl_c_pure.

Ltac fs := zs; try (first [if_true | if_false]).
Ltac fnorm := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop].
Tactic Notation "fnorm" "in" hyp(H) := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop] in H.
Local Ltac bfact H := first [apply Z.leb_le in H | apply Z.ltb_lt in H | apply Z.ltb_ge in H | apply Z.leb_gt in H].

Lemma cp_addr_al4 : forall L p, il_As L mod 16 = 0 -> Z_infl_c_tab.cp_ofs_ok p -> cp_addr haII L p mod 4 = 0.
Proof.
  intros L p HA HP. destruct p as [ofs| |]; cbn [cp_addr haII ii_lenfix ii_distfix ZA_LENFIX ZA_DISTFIX Z_infl_c_tab.cp_ofs_ok] in *;
    [Z.div_mod_to_equations; lia| reflexivity| reflexivity].
Qed.

Section HEAD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).
Local Notation xx := (ffx_of s c r).
Hypothesis DLOOK : dlookB_stmt RT X Σ s c r sv F fc.
Hypothesis DREF : drefB_stmt RT X Σ s c r sv F fc.
Hypothesis IM28 : imsg_ptr haII MSG_ff_invalid_literal_length_code = (symaddr (Symbols.Plain.s_printf_core + 0xb20)%Z).
(* n = 0: inflate_fast's room is a live chunk (for ff_litA's store) *)
Hypothesis OLV : out_live X.

Local Ltac hd_open XO HSg HA HRS HT FI f XAs XFr :=
  pose proof HRS as HRS0; pose proof HT as HT0; Zg_inffast_defs.ffx_pose HRS0 HT0; clear HRS0 HT0;
  pose proof HRS as (E1 & E2 & E3 & E4 & E5 & E6);
  pose proof HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb);
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *;
  rewrite <- E1, <- E2, <- E3, <- E4 in *; clear E1 E2 E3 E4;
  pose proof FI as (Fb & Fh & Fin & Fout & Fob & Fbytes);
  assert (RH64 : 0 <= f_hold f < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 Fh)|]; apply Z.pow_le_mono_r; lia);
  pose proof HSg as (LV & FRS & SP0);
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN;
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f) ltac:(cbn [ic_outbuf icset_outbuf]; lia)) as LOB;
  apply (f_equal Z.of_nat) in LOB;
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs))));
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR; pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA; unfold SHB, K_HIGH_SHADOW_hi in SR, SRA;
  apply (id : _ -> hide _) in XFr; apply (id : _ -> hide _) in Rhold; apply (id : _ -> hide _) in Fh;
  apply (id : _ -> hide _) in Bin; apply (id : _ -> hide _) in Bout; apply (id : _ -> hide _) in Bwin; apply (id : _ -> hide _) in Fbytes;
  apply (id : _ -> hide _) in Wnone; apply (id : _ -> hide _) in Wz; apply (id : _ -> hide _) in LV; apply (id : _ -> hide _) in FRS;
  apply (id : _ -> hide _) in FI;
  zhide.

Lemma ff_dolenB : forall k p i f (x5 x6 x10 x11 x14 x15 x24 x28 x29 x30 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m ->
  FOUTB X c (f_ob f) (f_out f) m -> mem_inv bsegs m ->
  p = is_lencode s -> 0 <= i < ctab_size p ->
  dolen_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) (S k) (code_at s p i) f = true ->
  evt bsegs (TPOSTB X s c r sv F fc me (dolen (S k) xx s (code_at s p i) f))
    (FFLB X s c r F fc f PB_FF_RECHK x5 x6 (wz (cp_addr haII (ix_L X) p + 4 * i)) x10 x11 x14 x15 x24 x28 x29 x30 m).
Proof.
  intros k; induction k as [|k IH];
    intros p i f x5 x6 x10 x11 x14 x15 x24 x28 x29 x30 me m XO HSg HA HRS HT FI HSM MU WM OUT MI Ep Hi LOK; subst p;
    ix_open XO; hd_open XO HSg HA HRS HT FI f XAs XFr; destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8);
    pose proof (ART_of_ffWlB RT AF X Σ me m XO HSg HA MU WM) as HAm;
    pose proof (icodes_nowB X s c r sv me m XO HSM MU) as Gc;
    pose proof (cp_addr_bnd (ix_L X) (is_lencode s) i CPL Hi ltac:(lia)) as CPB;
    pose proof (cp_addr_al4 (ix_L X) (is_lencode s) ltac:(lia) CPL) as CPA4;
    destruct XLay as (S0 & S8 & SLO & STOP & XLay); apply (id : _ -> hide _) in XLay;
    pose proof (code_op_range (code_at s (is_lencode s) i)) as ROP; pose proof (code_bits_range (code_at s (is_lencode s) i)) as RB;
    pose proof (code_val_range (code_at s (is_lencode s) i)) as RVAL;
    rewrite Zg_inffast_len.dolen_ok_S in LOK; cbv zeta in LOK; apply andb_prop in LOK; destruct LOK as [DB LOK]; bfact DB;
    rewrite Zg_inffast_len.dolen_S; cbv zeta;
    assert (FI2 : FINV (ixP X) s c (fdrop f (code_bits (code_at s (is_lencode s) i))))
      by (eapply (Zg_inffast_dist.finv_drop (ixP X) s c f _ (code_bits (code_at s (is_lencode s) i))); [unfold hide in FI; exact FI| lia| reflexivity ..]);
    apply (id : _ -> hide _) in FI2; apply (id : _ -> hide _) in HSM; apply (id : _ -> hide _) in CPA4;
    unfold FOUTB in OUT; unfold ffWlB in MU;
    unfold FFLB, PB_FF_RECHK, ff_spB in *;

    zs;
    pose proof (code_granule0 RT AF Σ m (ix_L X) (is_lencode s) i 1 _ HAm INs ltac:(lia) CPL Hi ltac:(lia) eq_refl) as RS;
    fs; fs; fs; clear RS; fs;
    pose proof (code_rd_bitsA m (ix_L X) s (is_lencode s) i (wa (cp_addr haII (ix_L X) (is_lencode s) + 4 * i + 1)) MI Gc CPL Hi eq_refl) as RD;
    zs; cbv beta; rewrite (bv8_small (code_bits (code_at s (is_lencode s) i))) by exact RB; clear RD;
    ustep 0xa9c90;

    pose proof (code_granule0 RT AF Σ m (ix_L X) (is_lencode s) i 0 (cp_addr haII (ix_L X) (is_lencode s) + 4 * i) HAm INs ltac:(lia) CPL Hi ltac:(lia) ltac:(lia)) as RS;
    fs; fs; fs; clear RS; fs;
    pose proof (code_rd_opA m (ix_L X) s (is_lencode s) i (wa (cp_addr haII (ix_L X) (is_lencode s) + 4 * i)) MI Gc CPL Hi eq_refl) as RD;
    zs; cbv beta; rewrite (bv8_small (code_op (code_at s (is_lencode s) i))) by exact ROP; clear RD;
    zs; rewrite (land63_small (code_bits (code_at s (is_lencode s) i))) by lia;
    zs;

    zs; br_cases Kop.
  1,3:
    replace (code_op (code_at s (is_lencode s) i) =? 0) with true in LOK |- * by (symmetry; apply Z.eqb_eq; lia); bfact LOK; fnorm in LOK;
    unfold hide in *;
    (eapply evt_eq; [| eapply (ff_litB RT AF X Σ s c r sv F fc OLV (is_lencode s) i (fdrop f (code_bits (code_at s (is_lencode s) i))) _ _ _ _ _ _ _ _ _ _ me m); fnorm;
      first [ eassumption | reflexivity | unfold FOUTB; eassumption | lia ] ]);
    unfold PB_FF_LIT; eapply FFLB_intro; fnorm; unfold ff_spB; Zg_inffast_defs.ffreg.
  all: replace (code_op (code_at s (is_lencode s) i) =? 0) with false in LOK |- * by (symmetry; apply Z.eqb_neq; lia);
       unfold Zg_inffast_len.ff_l2res; unfold Zg_inffast_len.ff_l2ok in LOK;

       zs; zs; br_cases K16.
  1,3:
    replace (Z.land (code_op (code_at s (is_lencode s) i)) 16 =? 0) with false in LOK |- * by (symmetry; apply Z.eqb_neq; lia); cbn [negb] in LOK |- *;
    unfold hide in *;
    (eapply evt_eq; [| eapply (ff_lenB RT AF X Σ s c r sv F fc DLOOK DREF (is_lencode s) i (fdrop f (code_bits (code_at s (is_lencode s) i))) _ _ _ _ _ _ _ _ _ me m); fnorm;
      first [ eassumption | reflexivity | unfold FOUTB; eassumption | lia ] ]);
    unfold PB_FF_LEN; eapply FFLB_intro; fnorm; unfold ff_spB; Zg_inffast_defs.ffreg.
  all: replace (Z.land (code_op (code_at s (is_lencode s) i)) 16 =? 0) with true in LOK |- * by (symmetry; apply Z.eqb_eq; lia); cbn [negb] in LOK |- *;

       zs; zs; br_cases K64.
  1,3:
    replace (Z.land (code_op (code_at s (is_lencode s) i)) 64 =? 0) with false in LOK |- * by (symmetry; apply Z.eqb_neq; lia);
    unfold hide in *;
    (eapply evt_mono;
     [ eapply evt_eq; [| eapply (ff_brk1B RT AF X Σ s c r sv F fc (fdrop f (code_bits (code_at s (is_lencode s) i))) (code_at s (is_lencode s) i) MSG_ff_invalid_literal_length_code
                                 _ _ _ _ _ _ _ _ _ _ m);
         first [ exact XO | exact HSg | exact HAm | exact HRS | exact HT | exact FI2
               | eapply (FFMsB_transport RT AF X s c r sv Σ); [exact XO| exact HSg| exact HA| exact Whas| exact Fwb| exact HSM| exact MU| exact WM]
               | unfold FOUTB; fnorm; eassumption | assumption | exact IM28 ] ];
       unfold PB_FF_BRK1; eapply FFLB_intro; fnorm; unfold ff_spB; Zg_inffast_defs.ffreg
     | intros ms' PO; destruct (Z.eq_dec (Z.land (code_op (code_at s (is_lencode s) i)) 32) 0) as [E32|E32];
       [ replace (Z.land (code_op (code_at s (is_lencode s) i)) 32 =? 0) with true in PO |- * by (symmetry; apply Z.eqb_eq; lia)
       | replace (Z.land (code_op (code_at s (is_lencode s) i)) 32 =? 0) with false in PO |- * by (symmetry; apply Z.eqb_neq; lia) ];
       (cbn [negb] in PO |- *; eapply tpostB_of_brk; [exact PO| exact FI2| exact MU| exact WM]) ]).
  all: replace (Z.land (code_op (code_at s (is_lencode s) i)) 64 =? 0) with true in LOK |- * by (symmetry; apply Z.eqb_eq; lia).
  -
    exfalso. apply andb_prop in LOK. destruct LOK as [_ LOK]. apply andb_prop in LOK. destruct LOK as [_ LOK]. cbn [dolen_ok] in LOK. discriminate LOK.
  -
    apply andb_prop in LOK. destruct LOK as [D16 LOK]. apply andb_prop in LOK. destruct LOK as [DI LOK]. bfact D16. bfact DI.
    set (op := code_op (code_at s (is_lencode s) i)) in *.
    pose proof (Z_infl_c_tab.ones_range15 op ltac:(lia)) as ROo.
    rewrite (land_zmask (Z.shiftr (f_hold f) (code_bits (code_at s (is_lencode s) i))) op) in DI, LOK |- * by lia.
    fnorm in DI. fnorm in LOK. fnorm.
    set (h1 := Z.shiftr (f_hold f) (code_bits (code_at s (is_lencode s) i))) in *.
    assert (Rh1 : 0 <= h1 < 2^64) by (subst h1; rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.pow_pos_nonneg 2 (code_bits (code_at s (is_lencode s) i)) ltac:(lia) ltac:(lia)); split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; [lia| nia]]).
    pose proof (Z.mod_pos_bound h1 (2 ^ op) ltac:(apply Z.pow_pos_nonneg; lia)) as Rmod.
    assert (Rpo : 2 ^ op <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2 ^ 15) with 32768 in Rpo.
    set (i2 := code_val (code_at s (is_lencode s) i) + h1 mod 2 ^ op) in *.
    rewrite ctab_size_len in Hi.
    assert (Hi2 : 0 <= i2 < ctab_size (is_lencode s)) by (rewrite ctab_size_len; lia).
    pose proof (cp_addr_bnd (ix_L X) (is_lencode s) i2 CPL Hi2 ltac:(lia)) as CPB2.
    apply (id : _ -> hide _) in LOK.

    zs.
    pose proof (code_granule0 RT AF Σ m (ix_L X) (is_lencode s) i 2 _ HAm INs ltac:(lia) CPL ltac:(rewrite ctab_size_len; lia) ltac:(lia) eq_refl) as RS.
    fs. fs. fs. clear RS. fs.
    pose proof (code_rd_valA m (ix_L X) s (is_lencode s) i (wa (cp_addr haII (ix_L X) (is_lencode s) + 4 * i + 2)) MI Gc CPL ltac:(rewrite ctab_size_len; lia) eq_refl) as RD.
    zs. rewrite (zx16_small (code_val (code_at s (is_lencode s) i))) by exact RVAL. clear RD.
    zs. rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.

    ustep 0xa9c90. ustep 0xa9c90.

    zs.
    do 3 zs. rewrite clang_mask32 by lia. rewrite (Z.land_ones h1 op) by lia.
    zs. rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
    zs. rewrite ZBridge.zb_lxor_ones by lia.
    ustep 0xa9c90.
    zs.
    zs. rewrite (Z_bkit.land1_mod2 _) by (unfold hide in CPA4; Z.div_mod_to_equations; lia).
    zs. br_true.

    unfold hide in *.
    eapply evt_eq; [| eapply (IH (is_lencode s) i2 (fdrop f (code_bits (code_at s (is_lencode s) i))) _ _ _ _ _ _ _ _ _ _ me m); fnorm;
      first [ eassumption | reflexivity | unfold FOUTB; eassumption | exact LOK | lia ] ].
    eapply FFLB_intro; fnorm; unfold ff_spB; subst h1 i2 op; Zg_inffast_defs.ffreg.
Qed.

Lemma ff_headB : forall f (x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m ->
  FOUTB X c (f_ob f) (f_out f) m -> mem_inv bsegs m ->
  trip_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) f = true ->
  evt bsegs (TPOSTB X s c r sv F fc me (fast_trip xx s f))
    (FFLB X s c r F fc f PB_FF_LOOP (wz 14) x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 m).
Proof.
  intros f x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 me m XO HSg HA HRS HT FI HSM MU WM OUT MI TOK.
  ix_open XO. hd_open XO HSg HA HRS HT FI f XAs XFr. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8).
  pose proof (ART_of_ffWlB RT AF X Σ me m XO HSg HA MU WM) as HAm.
  pose proof (icodes_nowB X s c r sv me m XO HSM MU) as Gc.
  pose proof (frame_nowB X s c r sv me m XO HSM MU WM) as FR.
  pose proof (cp_addr_al4 (ix_L X) (is_lencode s) ltac:(lia) CPL) as CPA4.
  destruct XLay as (S0 & S8 & SLO & STOP & XLay). apply (id : _ -> hide _) in XLay. apply (id : _ -> hide _) in CPA4.
  unfold fast_trip. unfold trip_ok, pull2_ok in TOK. cbv zeta in TOK. unfold fpull2_if in TOK |- *.
  assert (ELM : x_lmask xx = zmask (is_lenbits s)) by reflexivity.
  unfold ff_frame_cellsB in FR. unfold FOUTB in OUT. unfold ffWlB in MU.
  unfold FFLB, PB_FF_LOOP, ff_spB in *.

  assert (TAIL : forall f2 (y10 y11 y14 y15 : word), FINV (ixP X) s c f2 -> f_out f2 = f_out f -> f_ob f2 = f_ob f ->
    (Z.land (f_hold f2) (x_lmask xx) <? ctab_len (is_lencode s)) &&
      dolen_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) 4
        (code_at s (is_lencode s) (Z.land (f_hold f2) (x_lmask xx))) f2 = true ->
    evt bsegs (TPOSTB X s c r sv F fc me (dolen 4 xx s (code_at s (is_lencode s) (Z.land (f_hold f2) (x_lmask xx))) f2))
      (FFLB X s c r F fc f2 0xa9074 (wz 14) x6 x7 y10 y11 y14 y15 x24 x28 x29 x30 m)).
  { intros f2 y10 y11 y14 y15 FI2 Eo Eob D2.
    pose proof FI2 as (Gb & Gh & Gin & Gout & Gob & Gbytes).
    cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Gin, Gout.
    assert (GH64 : 0 <= f_hold f2 < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 Gh)|]; apply Z.pow_le_mono_r; lia).
    apply andb_prop in D2. destruct D2 as [DI D2]. bfact DI.
    unfold FFLB, ff_spB. fnorm. rewrite ELM in DI, D2 |- *.
    set (j := Z.land (f_hold f2) (zmask (is_lenbits s))) in *.
    assert (Rj : 0 <= j) by (subst j; apply Z.land_nonneg; left; lia).
    assert (Hj : 0 <= j < ctab_size (is_lencode s)) by (rewrite ctab_size_len; lia).
    pose proof (cp_addr_bnd (ix_L X) (is_lencode s) j CPL Hj ltac:(lia)) as CPB.
    apply (id : _ -> hide _) in Gh. apply (id : _ -> hide _) in Gbytes. apply (id : _ -> hide _) in D2.

    zs. zs. zs. rewrite ?ELM. rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4. fold j.
    zs.
    ustep 0xa9c90.
    zs. zs. zs. ustep 0xa9c90.
    zs. rewrite (Z_bkit.land1_mod2 _) by (unfold hide in CPA4; Z.div_mod_to_equations; lia). ustep 0xa9c90.
    ustep 0xa9c90.
    unfold hide in *.
    eapply evt_eq; [| eapply (ff_dolenB 3 (is_lencode s) j f2 _ _ _ _ _ _ _ _ _ _ me m); fnorm; rewrite ?Eo, ?Eob;
      first [ eassumption | reflexivity | unfold FOUTB; eassumption | exact D2 | lia ] ].
    unfold PB_FF_RECHK. eapply FFLB_intro; fnorm; unfold ff_spB; rewrite ?Eo; Zg_inffast_defs.ffreg. }

  zs. br_cases K15.
  -
    replace (f_bits f <? 15) with false in TOK |- * by (symmetry; apply Z.ltb_ge; lia). cbn [andb] in TOK.
    unfold hide in FI. apply (TAIL f); [exact FI | reflexivity | reflexivity | exact TOK].
  - replace (f_bits f <? 15) with true in TOK |- * by (symmetry; apply Z.ltb_lt; lia).
    apply andb_prop in TOK. destruct TOK as [DP TOK]. bfact DP.
    destruct (Zg_inffast_dist.finv_pull2 (ixP X) s c r f ltac:(unfold hide in FI; exact FI) HT ltac:(lia) ltac:(cbn [ixP Z_infl_defs.ix_input]; lia)) as [FI2 EP].
    cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in FI2, EP.
    rewrite EP in FI2, TOK |- *.
    match goal with |- context [dolen 4 xx s _ ?Fx] => set (f2 := Fx) in * end.
    apply (id : _ -> hide _) in TOK. apply (id : _ -> hide _) in FI2.
    set (b0 := arr_get (ic_input c) (f_in f)) in *. set (b1 := arr_get (ic_input c) (f_in f + 1)) in *.

    assert (XNiP : 0 < il_NI (ix_L X)) by (destruct XNi as [[XN|[_ XN1]] _]; [exact XN| rewrite <- ?Pin in *; lia]).   (* [N4a]         P4: r9b's NULL next_in; DP gives a nonempty input *)
    ustep 0xa9c90. ustep 0xa9c90. ustep 0xa9c90.

    pose proof (in_acc1B RT AF X Σ m (f_in f) XO HSg HAm ltac:(rewrite <- Pin; lia)) as ACC.
    sh_fact ACC (il_NI (ix_L X) + f_in f) RS OK BB. clear ACC.
    sh_load RS.
    sh_br OK BB 14 0xa9040.

    pose proof (in_acc1B RT AF X Σ m (f_in f + 1) XO HSg HAm ltac:(rewrite <- Pin; lia)) as ACC.
    replace (il_NI (ix_L X) + (f_in f + 1)) with (il_NI (ix_L X) + f_in f + 1) in ACC by lia.
    sh_fact ACC (il_NI (ix_L X) + f_in f + 1) RS OK BB. clear ACC.
    zs. zs. zs. clear RS. rewrite (sxb_small _) by lia.
    destruct (ff_in_readB X s c r sv (f_in f) me m (wa (il_NI (ix_L X) + f_in f)) XO HT HSM MU ltac:(lia) eq_refl) as [RD RV0].
    zs. cbv beta. rewrite (bv8_small _ RV0). clear RD. fold b0.
    sh_br OK BB 15 0xa9054.

    zs.
    destruct (ff_in_readB X s c r sv (f_in f + 1) me m (wa (il_NI (ix_L X) + f_in f + 1)) XO HT HSM MU ltac:(lia) ltac:(unfold wa; f_equal; lia)) as [RD RV1].
    zs. cbv beta. rewrite (bv8_small _ RV1). clear RD. fold b1.
    zs.
    zs. rewrite (land63_small (f_bits f)) by lia. rewrite (Z.shiftl_mul_pow2 b0 (f_bits f)) by lia.
    zs.
    zs. rewrite (land63_small (f_bits f + 8)) by lia. rewrite (Z.shiftl_mul_pow2 b1 (f_bits f + 8)) by lia.
    zs. zs. rewrite Zg_inffast_dist.lor16_small by lia.
    unfold hide in *.
    eapply evt_eq; [| eapply (TAIL f2); subst f2; fnorm; first [exact FI2 | reflexivity | exact TOK] ].
    eapply FFLB_intro; subst f2; fnorm; unfold ff_spB; Zg_inffast_defs.ffreg.
Qed.
End HEAD.
