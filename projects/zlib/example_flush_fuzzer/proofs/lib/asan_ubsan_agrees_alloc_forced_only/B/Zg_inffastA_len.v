(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded; comments that say nothing
   about the proof are taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Frame.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_c_tab Zg_infl_defs Zg_infl_iface Zg_inffast_defs Zg_inffast_exit Zg_inffast_copy Zg_inffast_win Zg_inffast_dist Zg_inffast_len.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem RefInffast17 RefInflateOkb.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_bkit ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Zg_infl_defsA Zg_infl_ifaceA Zg_inffastA_defs Zg_inffastA_dkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_ubsan_agrees_alloc_forced_only.Lib.WalkMem.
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
Local Ltac OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV).
Import Z_infl_c_pure.

Ltac fs := zs; try (first [if_true | if_false]).
Ltac fnorm := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop].
Tactic Notation "fnorm" "in" hyp(H) := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop] in H.
Local Ltac bfact H := first [apply Z.leb_le in H | apply Z.ltb_lt in H | apply Z.ltb_ge in H | apply Z.leb_gt in H].

Section LEN.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : bv 32).

Definition dlookB_stmt : Prop :=
  forall f (x5 x6 x7 x10 x11 x14 x24 x28 x29 x30 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m -> FOUTB X c (f_ob f) (f_out f) m -> mem_inv bsegs m ->
  Zg_inffast_dist.ff_dlok s c r f = true -> 0 <= f_len f < 2^32 -> 15 <= f_bits f ->
  evt bsegs (TPOSTB X s c r sv F fc me (Zg_inffast_dist.ff_dlres s c r f))
    (FFLB X s c r F fc f PB_FF_DLOOK x5 x6 x7 x10 x11 x14 (wz (f_len f)) x24 x28 x29 x30 m).
Definition drefB_stmt : Prop :=
  forall f (x5 x6 x7 x10 x11 x14 x24 x28 x29 x30 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m -> FOUTB X c (f_ob f) (f_out f) m -> mem_inv bsegs m ->
  Zg_inffast_dist.ff_dlok s c r f = true -> 0 <= f_len f < 2^32 -> f_bits f <= 14 ->
  evt bsegs (TPOSTB X s c r sv F fc me (Zg_inffast_dist.ff_dlres s c r f))
    (FFLB X s c r F fc f PB_FF_DREF x5 x6 x7 x10 x11 x14 (wz (f_len f)) x24 x28 x29 x30 m).
Hypothesis DLOOK : dlookB_stmt.
Hypothesis DREF : drefB_stmt.

Local Ltac go_dl DL f2 me m :=
  eapply evt_eq; [| eapply (DL f2 _ _ _ _ _ _ _ _ _ _ me m); subst f2; fnorm;
    first [ eassumption | unfold FOUTB; eassumption | rewrite ?wrap32_id by lia; lia ] ];
  unfold PB_FF_DLOOK, PB_FF_DREF; eapply FFLB_intro; subst f2; fnorm; unfold ff_spB; Zg_inffast_defs.ffreg.

Lemma ff_lenB : forall p i f (x5 x6 x10 x14 x15 x24 x28 x29 x30 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsB X s c r sv me -> munch (ffWlB X) me m -> wmono bsegs me m ->
  FOUTB X c (f_ob f) (f_out f) m -> mem_inv bsegs m ->
  p = is_lencode s -> 0 <= i < ctab_size p -> Zg_inffast_len.ff_lenok s c r (code_at s p i) f = true ->
  evt bsegs (TPOSTB X s c r sv F fc me (Zg_inffast_len.ff_lenres s c r (code_at s p i) f))
    (FFLB X s c r F fc f PB_FF_LEN x5 x6 (wz (cp_addr haII (ix_L X) p + 4 * i)) x10 (wz (code_op (code_at s p i))) x14 x15 x24 x28 x29 x30 m).
Proof.
  intros p i f x5 x6 x10 x14 x15 x24 x28 x29 x30 me m XO HSg HA HRS HT FI HSM MU WM OUT MI Ep Hi LOK. subst p.
  pose proof HRS as HRS0. pose proof HT as HT0. Zg_inffast_defs.ffx_pose HRS0 HT0. clear HRS0 HT0.
  pose proof HRS as (E1 & E2 & E3 & E4 & E5 & E6).
  pose proof HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas).
  cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite <- E1, <- E2, <- E3, <- E4 in *. clear E1 E2 E3 E4.
  pose proof FI as (Fb & Fh & Fin & Fout & Fob & Fbytes).
  assert (RH64 : 0 <= f_hold f < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 Fh)|]. apply Z.pow_le_mono_r; lia. }
  ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). pose proof HSg as (LV & FRS & SP0).
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f) ltac:(cbn [ic_outbuf icset_outbuf]; lia)) as LOB.
  apply (f_equal Z.of_nat) in LOB.
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SR, SRA.
  pose proof (cp_addr_bnd (ix_L X) (is_lencode s) i CPL Hi ltac:(lia)) as CPB.
  pose proof (ART_of_ffWlB RT AF X Σ me m XO HSg HA MU WM) as HAm.
  pose proof (icodes_nowB X s c r sv me m XO HSM MU) as Gc.
  destruct XLay as (S0 & S8 & SLO & STOP & XLay).
  pose proof (code_op_range (code_at s (is_lencode s) i)) as ROP. pose proof (code_val_range (code_at s (is_lencode s) i)) as RVAL.
  assert (Re : 0 <= Z.land (code_op (code_at s (is_lencode s) i)) 15 <= 15).
  { pose proof (land_ones_range (code_op (code_at s (is_lencode s) i)) 4 ltac:(lia)) as HH. change (2^4 - 1) with 15 in HH. change (2^4) with 16 in HH. lia. }
  set (e := Z.land (code_op (code_at s (is_lencode s) i)) 15) in *. pose proof (Z_infl_c_tab.ones_range15 e Re) as ROe.
  set (val := code_val (code_at s (is_lencode s) i)) in *.
  unfold Zg_inffast_len.ff_lenres. unfold Zg_inffast_len.ff_lenok in LOK. cbv zeta in LOK. fold e in LOK |- *. fold val in LOK |- *.
  cbn [f_bits f_in f_len f_hold fset_len] in LOK.
  apply andb_prop in LOK. destruct LOK as [LP LOK].

  apply (id : _ -> hide _) in XLay. apply (id : _ -> hide _) in XFr. apply (id : _ -> hide _) in Rhold. apply (id : _ -> hide _) in Fh.
  apply (id : _ -> hide _) in Bin. apply (id : _ -> hide _) in Bout. apply (id : _ -> hide _) in Bwin. apply (id : _ -> hide _) in Fbytes.
  apply (id : _ -> hide _) in Wnone. apply (id : _ -> hide _) in Wz. apply (id : _ -> hide _) in Whas. apply (id : _ -> hide _) in LV. apply (id : _ -> hide _) in FRS.
  apply (id : _ -> hide _) in HSM. apply (id : _ -> hide _) in FI. apply (id : _ -> hide _) in LP. apply (id : _ -> hide _) in LOK.
  zhide.
  unfold FOUTB in OUT. unfold ffWlB in MU.
  unfold FFLB, PB_FF_LEN, ff_spB in *.

  zs.
  pose proof (code_granule0 RT AF Σ m (ix_L X) (is_lencode s) i 2 _ HAm INs ltac:(lia) CPL Hi ltac:(lia) eq_refl) as RS.
  fs. fs. fs. clear RS. fs.
  pose proof (code_rd_valA m (ix_L X) s (is_lencode s) i (wa (cp_addr haII (ix_L X) (is_lencode s) + 4 * i + 2)) MI Gc CPL Hi eq_refl) as RD.
  zs. rewrite (zx16_small (code_val (code_at s (is_lencode s) i))) by exact RVAL. clear RD. fold val.

  zs. change (Z.land (code_op (code_at s (is_lencode s) i)) 15) with e.
  unfold hide in LP, LOK.
  zs. br_cases K0.
  -
    replace (e =? 0) with true in LOK |- * by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in LOK |- *.
    set (f2 := fset_len f val) in *.
    zs. zs. br_cases Kb; unfold hide in *.
    + go_dl DLOOK f2 me m.
    + go_dl DREF f2 me m.
  - replace (e =? 0) with false in LP, LOK |- * by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in LP, LOK |- *.
    pose proof (Z.mod_pos_bound (f_hold f) (2 ^ e) ltac:(apply Z.pow_pos_nonneg; lia)) as Rmod0.
    assert (Rpe : 2 ^ e <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2 ^ 15) with 32768 in Rpe.
    zs. br_cases K1.
    +
      replace (f_bits f <? e) with false in LOK |- * by (symmetry; apply Z.ltb_ge; lia).
      fnorm. rewrite (land_wrap32_zmask (f_hold f) e) by lia. rewrite (wrap32_id (val + f_hold f mod 2 ^ e)) by lia.
      fnorm in LOK. rewrite (land_wrap32_zmask (f_hold f) e) in LOK by lia. rewrite (wrap32_id (val + f_hold f mod 2 ^ e)) in LOK by lia.
      match goal with |- context [Zg_inffast_dist.ff_dlres s c r ?Fx] => set (f2 := Fx) in * end.
      assert (FI2 : FINV (ixP X) s c f2) by (eapply (Zg_inffast_dist.finv_drop (ixP X) s c f _ e); [unfold hide in FI; exact FI| lia| subst f2; reflexivity ..]).
      apply (id : _ -> hide _) in LOK.
      zs. do 3 zs. rewrite clang_mask32 by lia. rewrite (Z.land_ones (f_hold f) e) by lia.
      zs. rewrite (land63_small e) by lia. do 2 zs.
      zs. br_cases K2; unfold hide in *.
      * go_dl DREF f2 me m.
      * zs. go_dl DLOOK f2 me m.
    +
      replace (f_bits f <? e) with true in LP, LOK |- * by (symmetry; apply Z.ltb_lt; lia).
      apply andb_prop in LP. destruct LP as [LP1 LP2]. bfact LP1. bfact LP2.
      destruct (Zg_inffast_dist.finv_pull (ixP X) s c r (fset_len f val) ltac:(unfold hide in FI; exact FI) HT ltac:(fnorm; lia) ltac:(fnorm; lia)) as [FIp EP]. fnorm in EP.
      cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in EP, FIp.
      rewrite EP in LOK |- *. fnorm in LOK. fnorm.
      set (b0 := arr_get (ic_input c) (f_in f)) in *.
      pose proof (proj1 (proj2 (proj1 (Zg_inffast_dist.finv_pull (ixP X) s c r (fset_len f val) ltac:(unfold hide in FI; exact FI) HT ltac:(fnorm; lia) ltac:(fnorm; lia))))) as Rh1.
      cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Rh1.
      rewrite EP in Rh1. fnorm in Rh1. fold b0 in Rh1.
      assert (RH64' : 0 <= b0 * 2 ^ f_bits f + f_hold f < 2 ^ 64).
      { rewrite Z.add_comm. split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 Rh1)|]. apply Z.pow_le_mono_r; lia. }
      pose proof (Z.mod_pos_bound (f_hold f + b0 * 2 ^ f_bits f) (2 ^ e) ltac:(apply Z.pow_pos_nonneg; lia)) as Rmod1.
      rewrite (land_wrap32_zmask (f_hold f + b0 * 2 ^ f_bits f) e) in LOK |- * by lia.
      rewrite (wrap32_id (val + (f_hold f + b0 * 2 ^ f_bits f) mod 2 ^ e)) in LOK |- * by lia.
      match goal with |- context [Zg_inffast_dist.ff_dlres s c r ?Fx] => set (f2 := Fx) in * end.
      assert (FI2 : FINV (ixP X) s c f2).
      { eapply (Zg_inffast_dist.finv_drop (ixP X) s c _ _ e); [rewrite EP in FIp; exact FIp| fnorm; lia| subst f2; fnorm; reflexivity ..]. }
      apply (id : _ -> hide _) in LOK. apply (id : _ -> hide _) in Rh1. apply (id : _ -> hide _) in FIp. apply (id : _ -> hide _) in FI2. apply (id : _ -> hide _) in EP.

      ustep 0xa7138. ustep 0xa7138.

      pose proof (in_acc1B RT AF X Σ m (f_in f) XO HSg HAm ltac:(rewrite <- Pin; lia)) as ACC.
      sh_fact ACC (il_NI (ix_L X) + f_in f) RS OK BB. clear ACC.
      sh_load RS.
      sh_br OK BB 5 0xa6694.

      destruct (ff_in_readB X s c r sv (f_in f) me m (wa (il_NI (ix_L X) + f_in f)) XO HT ltac:(unfold hide in HSM; exact HSM) MU ltac:(lia) eq_refl) as [RD RV].
      zs. cbv beta. rewrite (bv8_small _ RV). clear RD. fold b0.
      zs. zs. rewrite (land63_small (f_bits f)) by lia. rewrite (Z.shiftl_mul_pow2 b0 (f_bits f)) by lia.
      zs. zs.
      zs. do 3 zs. rewrite clang_mask32 by lia. rewrite (Z.land_ones (b0 * 2 ^ f_bits f + f_hold f) e) by lia.
      zs. rewrite (land63_small e) by lia. do 2 zs.
      replace (b0 * 2 ^ f_bits f + f_hold f) with (f_hold f + b0 * 2 ^ f_bits f) by lia.
      zs. br_cases K2; unfold hide in *.
      * go_dl DREF f2 me m.
      * zs. go_dl DLOOK f2 me m.
Qed.
End LEN.
