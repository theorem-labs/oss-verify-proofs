(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_lit.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (12) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_lit.v, source md5
  , mover md5                                  *)
(* reloc-w5rta c5408cb29b15b1622dea30f0921de3bc *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.InflateFast
  ubsan_halts.Z.InffastModel ubsan_halts.Z.InffastCtx ubsan_halts.Z.InffastSafe ubsan_halts.Z.InffastMem
  ubsan_halts.Z.RefInflateOkb.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_copy.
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
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV).
Import Zg_inffast_copy (obt_step, icset_outbuf_twice, ic_outbuf_set).
Import Z_infl_c_pure.

Ltac fs := zs; try (first [if_true | if_false]).
Ltac fnorm := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop].

Lemma le1_wz_wrap8 : forall v, 0 <= v -> le1 (wz v) = [Z_to_bv 8 (wrap8 v)].
Proof.
  intros v H. rewrite <- (le1_wz_byte (wrap8 v)) by (rewrite wrap8_mod; pose proof (Z.mod_pos_bound v (2^8)); lia).
  unfold le1. rewrite !Z_to_bv_unsigned. cbn [Z_to_le_bytes]. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned.
  rewrite wrap8_mod. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (72057594037927936 * 256). change (2 ^ Z.of_N 8) with 256. change (2^8) with 256.
  pose proof (Z.mod_pos_bound v 256). pose proof (Z.div_mod v 256).
  set (q := v mod 256) in *. set (d := v / 256) in *.
  replace v with (256 * d + q) by lia.
  Z.div_mod_to_equations. nia.
Qed.

Section LIT.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).
(* n = 0: inflate_fast's room is a live chunk (the caller's 258 bytes of room; a frame-slot room is shorter) *)
Hypothesis OLV : out_live X.

Lemma ff_litA : forall p i f v0 v24 v48 v56 (x1 x6 x10 x13 x15 x16 x21 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsA X s c me -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMA X s c r sv v0 v24 v48 v56 m -> FOUT X c (f_ob f) (f_out f) m -> mem_inv asegs m ->
  p = is_lencode s -> 0 <= i < ctab_size p -> f_out f < arr_len (ic_outbuf c) ->
  evt asegs (TPOSTA X s c r sv F fc me (FCont (fset_out (fset_ob f (arr_set (f_ob f) (f_out f) (wrap8 (code_val (code_at s p i))))) (f_out f + 1))))
    (FFLA X s c r F fc f PA_FF_LIT x1 x6 x10 (wz (cp_addr haII (ix_L X) p + 4 * i)) x13 x15 x16 x21 m).
Proof.
  intros p i f v0 v24 v48 v56 x1 x6 x10 x13 x15 x16 x21 me m XO HSg HA HRS HT FI HSM MU WM FR OUT MI Ep Hi Ron. subst p.
  pose proof HRS as HRS0. pose proof HT as HT0. Zg_inffast_defs.ffx_pose HRS0 HT0. clear HRS0 HT0.
  destruct HRS as (E1 & E2 & E3 & E4 & E5 & E6).
  pose proof HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb).
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite <- E1, <- E2, <- E3, <- E4 in *. clear E1 E2 E3 E4.
  pose proof FI as (Fb & Fh & Fin & Fout & Fob & Fbytes).
  ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). pose proof HSg as (LV & FRS & SP0).
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f) ltac:(cbn [ic_outbuf icset_outbuf]; lia)) as LOB.
  apply (f_equal Z.of_nat) in LOB.
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (ART_of_ffWl RT AF X Σ me m XO HSg HA MU WM) as HAm.
  pose proof (icodes_now X s c me m XO HSM MU) as Gc.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SR, SRA.
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) (is_lencode s) i CPL Hi ltac:(lia)) as CPB.
  destruct XLay as (S0 & S8 & SLO & STOP & XLay).
  pose proof (code_val_range (code_at s (is_lencode s) i)) as RVAL.
  set (val := code_val (code_at s (is_lencode s) i)) in *.
  set (v := wrap8 val). assert (RV : 0 <= v < 256) by (subst v; rewrite wrap8_mod; pose proof (Z.mod_pos_bound val (2^8)); change (2^8) with 256 in *; lia).

  apply (id : _ -> hide _) in XLay. apply (id : _ -> hide _) in XFr. apply (id : _ -> hide _) in Rhold. apply (id : _ -> hide _) in Fh.
  apply (id : _ -> hide _) in Bin. apply (id : _ -> hide _) in Bout. apply (id : _ -> hide _) in Bwin. apply (id : _ -> hide _) in Fbytes.
  apply (id : _ -> hide _) in Wnone. apply (id : _ -> hide _) in Wz. apply (id : _ -> hide _) in Whas. apply (id : _ -> hide _) in LV. apply (id : _ -> hide _) in FRS.
  apply (id : _ -> hide _) in HSM. apply (id : _ -> hide _) in FI.
  zhide.
  unfold FRMA, ff_frame_cellsA in FR. unfold FOUT in OUT. unfold ffWl in MU.
  unfold FFLA, PA_FF_LIT, ff_spA in *.

  zs.
  pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) (is_lencode s) i 2 _ HAm INs ltac:(lia) CPL Hi
    ltac:(lia) eq_refl) as RS.
  fs. fs. fs. clear RS. fs.

  pose proof (out_acc1A RT AF X Σ m (f_out f) OLV HSg HAm ltac:(lia)) as ACC.
  sh_fact ACC (il_NO (ix_L X) + f_out f) RS OK BB. clear ACC.
  sh_load RS.
  pose proof (code_rd_valA m (ix_L X) s (is_lencode s) i (wa (cp_addr haII (ix_L X) (is_lencode s) + 4 * i + 2)) MI Gc CPL Hi eq_refl) as RD.
  zs. rewrite (zx16_small (code_val (code_at s (is_lencode s) i))) by exact RVAL. clear RD. fold val.
  sh_br OK BB 11 0xa6648.

  zs.
  pose proof (u8arr_store_ok asegs m (il_NO (ix_L X)) _ (f_out f) (wa (il_NO (ix_L X) + f_out f)) OUT ltac:(rewrite LOB; lia) eq_refl) as SOK.
  zs. rewrite (le1_wz_wrap8 val) by lia. fold v.
  out_write OUT LOB (f_ob f) (f_out f) v. try clear SOK.
  zs.
  pose proof (obt_step (f_ob f) (f_out f) v ltac:(unfold hide in Fbytes; exact Fbytes) ltac:(lia) RV) as OBT1.
  unfold hide in *.
  apply evt_done. cbn [TPOSTA]. do 9 eexists.
  split; [eapply FFLA_intro2; fnorm; unfold ff_spA; Zg_inffast_defs.ffreg|].
  split; [apply munch_Wl_WbA; exact MU|]. split; [exact WM|]. split; [assumption|].
  split.
  - eapply ffma_of_parts.
    + eapply (FFMsA_transport RT AF X s c Σ); [exact XO| exact HSg| exact HA| exact Whas| exact Fwb| exact HSM| exact MU| exact WM].
    + unfold FRMA, ff_frame_cellsA, ff_spA. exact FR.
    + unfold FOUT. fnorm. exact OUT.
    + assumption.
  - unfold FINV. fnorm. rewrite arr_len_set. destruct FI as (Gb & Gh & Gin & Gout & Gob & Gbytes). repeat (split; [lia|]). exact OBT1.
Qed.
End LIT.
