(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                              md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(*                           (          s1b): this text's conflict blocks resolved by                        (B steps kept, A's n = 0 lines placed; block 1 = OURS), for hand-back to               *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                            md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dodist.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (14) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dodist.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (13) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dodist.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dodist.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb b0a69b7e4ef89dfd89a8c0b648bb85d7 *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_win.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_brk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_len.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy2.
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
Import Zg_inffast_dist (ff_distres, ff_distok, dodist_S, dodist_ok_S, ff_dlres, ff_dlok).
Tactic Notation "fnorm" "in" hyp(H) := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop] in H.
Local Ltac bfact H := first [apply Z.leb_le in H | apply Z.ltb_lt in H | apply Z.ltb_ge in H | apply Z.leb_gt in H].

Section RTS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Section DODIST.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).
Local Notation xx := (ffx_of s c r).

(* n = 0: inflate_fast's room is a live chunk (out_live; the caller's 258 bytes of room) *)
Hypothesis OLV : out_live X.
Local Ltac dd_open XO HSg HA HRS HT FI HS f XAs :=
  pose proof HRS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6);
  pose proof HRS as HRS0; pose proof HT as HT0; Zg_inffast_defs.ffx_pose HRS0 HT0; clear HRS0 HT0;
  pose proof HS as (FR & GA & GT & ZS & Gc & Gwin & IN & ARRS & LAY & ZSH);
  pose proof FI as (Fb & Fh & Fin & Fout & Fob & Fbytes);
  pose proof HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb);   (* [N4a]         P4: ff_typed's 29th conjunct, r9b's wbits *)
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pin, Pout, Whas, Bin, Bout;
  assert (RH64 : 0 <= f_hold f < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 Fh)|]; apply Z.pow_le_mono_r; lia);
  pose proof HSg as (LV & FRS & SP0);
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN;
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs))));
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0; pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA; unfold SHB, K_HIGH_SHADOW_hi in SR0, SRA.

(* [N4a]         P4 resolve: BOTH *)
Lemma ffB_dodist : forall k p i f (x5 x6 x7 x10 x14 x24 x28 x29 x30 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m -> FOUTB X c (f_ob f) (f_out f) m -> mem_inv bsegs m ->
  p = is_distcode s -> 0 <= i < ctab_size p ->
  dodist_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) (S k) (code_at s p i) f = true ->
  evt bsegs (TPOSTB X s c r sv F fc me (dodist (S k) xx s (code_at s p i) f))
    (FFLB X s c r F fc f PB_FF_DRECHK x5 x6 x7 x10 (wz (cp_addr haII (ix_L X) p + 4 * i)) x14 (wz (f_len f)) x24 x28 x29 x30 m).
Proof.
  intros k; induction k as [|k IH];
    intros p i f x5 x6 x7 x10 x14 x24 x28 x29 x30 me m XO HSg HA HRS HT FI HS MU0 WM0 OUT MI Ep Hi DOK; subst p;
    ix_openk XO; dd_open XO HSg HA HRS HT FI HS f XAs;
    pose proof (ART_of_ffWlB RT AF X Σ me m XO HSg HA MU0 WM0) as HAm;
    pose proof (icodes_nowB X s c r sv me m XO HS MU0) as Gcm;
    pose proof (cp_addr_bnd (ix_L X) (is_distcode s) i CPD Hi ltac:(lia)) as CPB;
    pose proof (cp_addr_al4 (ix_L X) (is_distcode s) ltac:(lia) CPD) as CPA4;
    pose proof (code_op_range (code_at s (is_distcode s) i)) as ROP; pose proof (code_bits_range (code_at s (is_distcode s) i)) as RB;
    pose proof (code_val_range (code_at s (is_distcode s) i)) as RVAL;
    rewrite dodist_ok_S in DOK; cbv zeta in DOK; apply andb_prop in DOK; destruct DOK as [DB DOK]; bfact DB;
    rewrite dodist_S; cbv zeta;
    assert (FI2 : FINV (ixP X) s c (fdrop f (code_bits (code_at s (is_distcode s) i))))
      by (eapply (Zg_inffast_dist.finv_drop (ixP X) s c f _ (code_bits (code_at s (is_distcode s) i))); [exact FI| lia| reflexivity ..]);
    unfold ffWlB in MU0;
    unfold FFLB, PB_FF_DRECHK, ff_spB;

    (* [N4a]         P4 resolve: BOTH *)
    zs;
    pose proof (code_granule0 RT AF Σ m (ix_L X) (is_distcode s) i 1 _ HAm INs ltac:(lia) CPD Hi ltac:(lia) eq_refl) as RS;
    fs; fs; fs; clear RS; fs;
    pose proof (code_rd_bitsA m (ix_L X) s (is_distcode s) i (wa (cp_addr haII (ix_L X) (is_distcode s) + 4 * i + 1)) MI Gcm CPD Hi eq_refl) as RD;
    zs; cbv beta; rewrite (bv8_small (code_bits (code_at s (is_distcode s) i))) by exact RB; clear RD;
    ustep 0xa9c90;

    (* [N4a]         P4 resolve: BOTH (r9b's 149 lines are the RT-A FFMsA chain the both side replaced; its Fwb' goes to FFMsB_transport's callers) *)
    pose proof (code_granule0 RT AF Σ m (ix_L X) (is_distcode s) i 0 (cp_addr haII (ix_L X) (is_distcode s) + 4 * i) HAm INs ltac:(lia) CPD Hi ltac:(lia) ltac:(lia)) as RS;
    fs; fs; fs; clear RS; fs;
    pose proof (code_rd_opA m (ix_L X) s (is_distcode s) i (wa (cp_addr haII (ix_L X) (is_distcode s) + 4 * i)) MI Gcm CPD Hi eq_refl) as RD;
    zs; cbv beta; rewrite (bv8_small (code_op (code_at s (is_distcode s) i))) by exact ROP; clear RD;
    zs; rewrite (land63_small (code_bits (code_at s (is_distcode s) i))) by lia;
    zs; zs; rewrite ?ZG_dkit.bv_swrap32_id by lia;

    zs; br_cases K16.
  1,3:
    replace (Z.land (code_op (code_at s (is_distcode s) i)) 16 =? 0) with false in DOK |- * by (symmetry; apply Z.eqb_neq; lia); cbn [negb] in DOK |- *;
    (eapply evt_eq; [| eapply (ffB_dist RT AF X Σ s c r sv F fc OLV (is_distcode s) i (fdrop f (code_bits (code_at s (is_distcode s) i))) _ _ _ _ _ _ _ _ me m); fnorm;
      first [ eassumption | reflexivity | unfold FOUTB; eassumption | lia | exact DOK ] ]);
    unfold PB_FF_DIST; eapply FFCC_intro; fnorm; unfold ff_spB; ffregB.
  all: replace (Z.land (code_op (code_at s (is_distcode s) i)) 16 =? 0) with true in DOK |- * by (symmetry; apply Z.eqb_eq; lia); cbn [negb] in DOK |- *;

       zs; zs; br_cases K64.
  1,3:
    replace (Z.land (code_op (code_at s (is_distcode s) i)) 64 =? 0) with false in DOK |- * by (symmetry; apply Z.eqb_neq; lia);
    (* [N4a]         P4 resolve: BOTH *)
    (eapply evt_mono;
     [ eapply evt_eq; [| eapply (ff_brk2B RT AF X Σ s c r sv F fc (fdrop f (code_bits (code_at s (is_distcode s) i))) MSG_ff_invalid_distance_code _ _ _ _ _ _ _ _ _ _ _ m);
         first [ exact XO | exact HSg | exact HAm | exact HRS | exact HT | exact FI2
               | eapply (FFMsB_transport RT AF X s c r sv Σ); [exact XO| exact HSg| exact HA| exact Whas| (eapply ff_typed_wbB; exact HT)| exact HS| exact MU0| exact WM0]
               | unfold FOUTB; fnorm; unfold FOUTB in OUT; exact OUT | assumption | reflexivity | vm_compute; reflexivity ] ];
       unfold PB_FF_BRK2; eapply FFLB_intro; fnorm; unfold ff_spB; Zg_inffast_defs.ffreg
     | intros ms' PO; eapply tpostB_of_brk; [exact PO| exact FI2| exact MU0| exact WM0] ]).
  all: replace (Z.land (code_op (code_at s (is_distcode s) i)) 64 =? 0) with true in DOK |- * by (symmetry; apply Z.eqb_eq; lia).
  -
    exfalso. apply andb_prop in DOK. destruct DOK as [_ DOK]. apply andb_prop in DOK. destruct DOK as [_ DOK]. cbn [dodist_ok] in DOK. discriminate DOK.
  -
    apply andb_prop in DOK. destruct DOK as [D16 DOK]. apply andb_prop in DOK. destruct DOK as [DI DOK]. bfact D16. bfact DI.
    set (op := code_op (code_at s (is_distcode s) i)) in *.
    pose proof (Z_infl_c_tab.ones_range15 op ltac:(lia)) as ROo.
    rewrite (land_zmask (Z.shiftr (f_hold f) (code_bits (code_at s (is_distcode s) i))) op) in DI, DOK |- * by lia.
    fnorm in DI. fnorm in DOK. fnorm.
    set (h1 := Z.shiftr (f_hold f) (code_bits (code_at s (is_distcode s) i))) in *.
    assert (Rh1 : 0 <= h1 < 2^64) by (subst h1; rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.pow_pos_nonneg 2 (code_bits (code_at s (is_distcode s) i)) ltac:(lia) ltac:(lia)); split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; [lia| nia]]).
    pose proof (Z.mod_pos_bound h1 (2 ^ op) ltac:(apply Z.pow_pos_nonneg; lia)) as Rmod.
    assert (Rpo : 2 ^ op <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2 ^ 15) with 32768 in Rpo.
    set (i2 := code_val (code_at s (is_distcode s) i) + h1 mod 2 ^ op) in *.
    rewrite ctab_size_len in Hi.
    assert (Hi2 : 0 <= i2 < ctab_size (is_distcode s)) by (rewrite ctab_size_len; lia).
    pose proof (cp_addr_bnd (ix_L X) (is_distcode s) i2 CPD Hi2 ltac:(lia)) as CPB2.

    zs.
    pose proof (code_granule0 RT AF Σ m (ix_L X) (is_distcode s) i 2 _ HAm INs ltac:(lia) CPD ltac:(rewrite ctab_size_len; lia) ltac:(lia) eq_refl) as RS.
    fs. fs. fs. clear RS. fs.
    pose proof (code_rd_valA m (ix_L X) s (is_distcode s) i (wa (cp_addr haII (ix_L X) (is_distcode s) + 4 * i + 2)) MI Gcm CPD ltac:(rewrite ctab_size_len; lia) eq_refl) as RD.
    zs. rewrite (zx16_small (code_val (code_at s (is_distcode s) i))) by exact RVAL. clear RD.
    zs. rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.

    ustep 0xa9c90. ustep 0xa9c90.

    zs.
    do 3 zs. rewrite clang_mask32 by lia. rewrite (Z.land_ones h1 op) by lia.
    zs. rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
    zs. rewrite ZBridge.zb_lxor_ones by lia.
    ustep 0xa9c90.
    zs.
    zs. rewrite (Z_bkit.land1_mod2 _) by (Z.div_mod_to_equations; lia).
    zs. br_true.

    eapply evt_eq; [| eapply (IH (is_distcode s) i2 (fdrop f (code_bits (code_at s (is_distcode s) i))) _ _ _ _ _ _ _ _ _ me m); fnorm;
      first [ eassumption | reflexivity | unfold FOUTB; eassumption | exact DOK | lia ] ].
    eapply FFLB_intro; fnorm; unfold ff_spB; subst h1 i2 op; Zg_inffast_defs.ffreg.
Qed.

Lemma ffB_dlook2 : forall f2 (x5 x6 x7 x10 x11 x14 x24 x28 x29 x30 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f2 ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m -> FOUTB X c (f_ob f2) (f_out f2) m -> mem_inv bsegs m ->
  (Z.land (f_hold f2) (x_dmask xx) <? ctab_len (is_distcode s)) &&
    dodist_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) 4
      (code_at s (is_distcode s) (Z.land (f_hold f2) (x_dmask xx))) f2 = true ->
  evt bsegs (TPOSTB X s c r sv F fc me (dodist 4 xx s (code_at s (is_distcode s) (Z.land (f_hold f2) (x_dmask xx))) f2))
    (FFLB X s c r F fc f2 PB_FF_DLOOK x5 x6 x7 x10 x11 x14 (wz (f_len f2)) x24 x28 x29 x30 m).
Proof.
  intros f2 x5 x6 x7 x10 x11 x14 x24 x28 x29 x30 me m XO HSg HA HRS HT FI HS MU0 WM0 OUT MI D2.
  ix_openk XO. dd_open XO HSg HA HRS HT FI HS f2 XAs.
  apply andb_prop in D2. destruct D2 as [DI D2]. bfact DI.
  assert (EDM : x_dmask xx = zmask (is_distbits s)) by reflexivity. rewrite EDM in DI, D2 |- *.
  set (i := Z.land (f_hold f2) (zmask (is_distbits s))) in *.
  assert (Ri : 0 <= i) by (subst i; apply Z.land_nonneg; left; lia).
  assert (Hi : 0 <= i < ctab_size (is_distcode s)) by (rewrite ctab_size_len; lia).
  pose proof (cp_addr_bnd (ix_L X) (is_distcode s) i CPD Hi ltac:(lia)) as CPB.
  pose proof (cp_addr_al4 (ix_L X) (is_distcode s) ltac:(lia) CPD) as CPA4.

  pose proof (frame_nowB X s c r sv me m XO HS MU0 WM0) as FRm. unfold ff_frame_cellsB, ff_spB in FRm. rewrite EDM in FRm.
  unfold ffWlB in MU0.
  unfold FFLB, PB_FF_DLOOK, ff_spB.
  do 3 zs. rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4. fold i.
  zs. ustep 0xa9c90. do 3 zs. ustep 0xa9c90. zs. ustep 0xa9c90. ustep 0xa9c90.
  eapply evt_eq; [| eapply (ffB_dodist 3 (is_distcode s) i f2 _ _ _ _ _ _ _ _ _ me m);
    first [ eassumption | reflexivity | exact Hi | exact D2 ] ].
  unfold PB_FF_DRECHK. eapply FFLB_intro; fnorm; unfold ff_spB; Zg_inffast_defs.ffreg.
Qed.

Lemma ffB_dlook_ok : dlookB_stmt RT X Σ s c r sv F fc.
Proof.
  unfold dlookB_stmt. intros f x5 x6 x7 x10 x11 x14 x24 x28 x29 x30 me m XO HSg HA HRS HT FI HS MU0 WM0 OUT MI DOK Rlen Hb.
  unfold ff_dlres. unfold ff_dlok, pull2_ok in DOK. cbv zeta in DOK. unfold fpull2_if in DOK |- *.
  replace (f_bits f <? 15) with false in DOK |- * by (symmetry; apply Z.ltb_ge; lia). cbn [andb] in DOK.
  eapply (ffB_dlook2 f); eassumption.
Qed.

Lemma ffB_dref_ok : drefB_stmt RT X Σ s c r sv F fc.
Proof.
  unfold drefB_stmt. intros f x5 x6 x7 x10 x11 x14 x24 x28 x29 x30 me m XO HSg HA HRS HT FI HS MU0 WM0 OUT MI DOK Rlen Hb.
  ix_openk XO. dd_open XO HSg HA HRS HT FI HS f XAs.
  unfold ff_dlres. unfold ff_dlok, pull2_ok in DOK. cbv zeta in DOK. unfold fpull2_if in DOK |- *.
  replace (f_bits f <? 15) with true in DOK |- * by (symmetry; apply Z.ltb_lt; lia).
  apply andb_prop in DOK. destruct DOK as [DP DOK]. bfact DP.
  destruct (Zg_inffast_dist.finv_pull2 (ixP X) s c r f FI HT ltac:(lia) ltac:(cbn [ixP Z_infl_defs.ix_input]; lia)) as [FI2 EP].
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input] in EP. rewrite EP in FI2, DOK |- *.
  match goal with |- context [dodist 4 xx s _ ?G] => set (f2 := G) in * end.
  pose proof (ART_of_ffWlB RT AF X Σ me m XO HSg HA MU0 WM0) as HAm.
  unfold ffWlB in MU0.
  unfold FFLB, PB_FF_DREF, ff_spB.

  assert (XNiP : 0 < il_NI (ix_L X)) by (clear - XO DP Pin Fin Rn Q1 Q2 Q3 Q4 Q5 Q6; destruct (xo_ni _ XO) as [[XN|[_ XN1]] _]; [exact XN| rewrite <- Pin in XN1; lia]).   (* [N4a]         P4: r9b's NULL next_in; DP gives a nonempty input *)
  zs. ustep 0xa9c90. ustep 0xa9c90.

  pose proof (in_acc1B RT AF X Σ m (f_in f) XO HSg HAm ltac:(rewrite <- Pin; lia)) as ACC.
  sh_reg 13 ACC RS OK BB. clear ACC. sh_load RS. sh_brh OK BB 14.

  pose proof (in_acc1B RT AF X Σ m (f_in f + 1) XO HSg HAm ltac:(rewrite <- Pin; lia)) as ACC.
  sh_reg 11 ACC RS OK BB. clear ACC. sh_load RS.
  destruct (ff_in_readB X s c r sv (f_in f) me m (wa (il_NI (ix_L X) + f_in f)) XO HT HS MU0 ltac:(lia) eq_refl) as [RD RV0].
  zs. cbv beta. rewrite (bv8_small _ RV0). clear RD.
  sh_brh OK BB 5.

  zs.
  destruct (ff_in_readB X s c r sv (f_in f + 1) me m (wa (il_NI (ix_L X) + f_in f + 1)) XO HT HS MU0 ltac:(lia) ltac:(unfold wa; f_equal; lia)) as [RD RV1].
  zs. cbv beta. rewrite (bv8_small _ RV1). clear RD.
  set (iv0 := arr_get (ic_input c) (f_in f)) in *. set (iv1 := arr_get (ic_input c) (f_in f + 1)) in *.
  zs.
  zs. rewrite (land63_small (f_bits f)) by lia. rewrite (Z.shiftl_mul_pow2 iv0 (f_bits f)) by lia.
  zs.
  zs. rewrite (land63_small (f_bits f + 8)) by lia. rewrite (Z.shiftl_mul_pow2 iv1 (f_bits f + 8)) by lia.
  zs.
  zs. rewrite Zg_inffast_dist.lor16_small by lia.
  eapply evt_eq; [| eapply (ffB_dlook2 f2 _ _ _ _ _ _ _ _ _ _ me m); subst f2; fnorm; first [eassumption | exact DOK] ].
  unfold PB_FF_DLOOK. eapply FFLB_intro; subst f2; fnorm; unfold ff_spB; Zg_inffast_defs.ffreg.
Qed.
End DODIST. End RTS.
