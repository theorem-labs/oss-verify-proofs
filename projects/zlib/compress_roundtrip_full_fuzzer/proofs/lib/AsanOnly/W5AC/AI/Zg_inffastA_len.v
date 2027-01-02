(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_len.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (14) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_len.v, source md5
  , mover md5                                  *)
(* reloc-w5rta e3c951e270b4bb7e8d558c7851327750 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_dist.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_len.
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
Import Z_infl_c_pure.

Ltac fs := zs; try (first [if_true | if_false]).
Ltac fnorm := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop].
Tactic Notation "fnorm" "in" hyp(H) := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop] in H.
Local Ltac bfact H := first [apply Z.leb_le in H | apply Z.ltb_lt in H | apply Z.ltb_ge in H | apply Z.leb_gt in H].

Section LEN.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).

Definition dlookA_stmt : Prop :=
  forall f v0 v24 (x1 x6 x10 x11 x13 x15 x16 x21 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsA X s c me -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMA X s c r sv v0 v24 (wz (Z.shiftr (il_S (ix_L X) + 32) 3 + SHB)) (wz (il_S (ix_L X) + 24)) m ->
  FOUT X c (f_ob f) (f_out f) m -> mem_inv asegs m ->
  Zg_inffast_dist.ff_dlok s c r f = true -> 0 <= f_len f < 2^32 ->
  evt asegs (TPOSTA X s c r sv F fc me (Zg_inffast_dist.ff_dlres s c r f))
    (FFDA X s c r F fc f PA_FF_DLOOK x1 x6 (wz (f_len f)) x10 x11 x13 x15 x16 (wz (Z.shiftr (il_S (ix_L X)) 3 + SHB)) x21 m).
Hypothesis DLOOK : dlookA_stmt.

Lemma ff_lenA : forall p i f v0 v24 v48 v56 (x1 x6 x10 x15 x16 x21 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsA X s c me -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMA X s c r sv v0 v24 v48 v56 m -> FOUT X c (f_ob f) (f_out f) m -> mem_inv asegs m ->
  p = is_lencode s -> 0 <= i < ctab_size p -> Zg_inffast_len.ff_lenok s c r (code_at s p i) f = true ->
  evt asegs (TPOSTA X s c r sv F fc me (Zg_inffast_len.ff_lenres s c r (code_at s p i) f))
    (FFLA X s c r F fc f PA_FF_LEN x1 x6 x10 (wz (cp_addr haII (ix_L X) p + 4 * i)) (wz (code_op (code_at s p i))) x15 x16 x21 m).
Proof.
  intros p i f v0 v24 v48 v56 x1 x6 x10 x15 x16 x21 me m XO HSg HA HRS HT FI HSM MU WM FR OUT MI Ep Hi LOK. subst p.
  pose proof HRS as HRS0. pose proof HT as HT0. Zg_inffast_defs.ffx_pose HRS0 HT0. clear HRS0 HT0.
  pose proof HRS as (E1 & E2 & E3 & E4 & E5 & E6).
  pose proof HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb).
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
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) (is_lencode s) i CPL Hi ltac:(lia)) as CPB.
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
  unfold FRMA, ff_frame_cellsA in FR. unfold FOUT in OUT. unfold ffWl in MU.
  unfold FFLA, PA_FF_LEN, ff_spA in *.

  zs. zs.
  pose proof (ART_of_ffWl RT AF X Σ me _ XO HSg HA MU WM) as HAm.
  pose proof (icodes_now (ALLOC := ALLOC) X s c me _ XO ltac:(unfold hide in HSM; exact HSM) MU) as Gc.

  zs.
  pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ _ (ix_L X) (is_lencode s) i 2 _ HAm INs ltac:(lia) CPL Hi
    ltac:(lia) eq_refl) as RS.
  fs. fs. fs. clear RS. fs.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
    pose proof (code_rd_valA (ALLOC := ALLOC) m1 (ix_L X) s (is_lencode s) i (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L
      X) (is_lencode s) + 4 * i + 2)) ltac:(assumption) Gc CPL Hi eq_refl) as RD end.
  zs. rewrite (zx16_small (code_val (code_at s (is_lencode s) i))) by exact RVAL. clear RD. fold val.

  zs. change (Z.land (code_op (code_at s (is_lencode s) i)) 15) with e.
  unfold hide in LP, LOK.
  zs. br_cases K0.
  -
    replace (e =? 0) with true in LOK |- * by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in LOK |- *.
    unfold hide in *.
    eapply evt_eq; [| eapply (DLOOK (fset_len f val) _ _ _ _ _ _ _ _ _ _ me); fnorm;
      first [ eassumption | unfold FRMA, ff_frame_cellsA, ff_spA; eassumption | unfold FOUT; eassumption | lia ] ].
    unfold PA_FF_DLOOK. eapply FFDA_intro2; fnorm; unfold ff_spA; Zg_inffast_defs.ffreg.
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
      do 3 zs. rewrite clang_mask32 by lia. rewrite (Z.land_ones (f_hold f) e) by lia.
      zs. rewrite (land63_small e) by lia. do 2 zs.
      unfold hide in *.
      eapply evt_eq; [| eapply (DLOOK f2 _ _ _ _ _ _ _ _ _ _ me); subst f2; fnorm;
        first [ eassumption | unfold FRMA, ff_frame_cellsA, ff_spA; eassumption | unfold FOUT; eassumption | rewrite ?wrap32_id by lia; lia ] ].
      unfold PA_FF_DLOOK. eapply FFDA_intro2; subst f2; fnorm; unfold ff_spA; Zg_inffast_defs.ffreg.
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

      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
        pose proof (in_acc1 RT AF X Σ m1 (f_in f) XO HSg HAm ltac:(rewrite <- Pin; lia)) as ACC end.
      sh_fact ACC (il_NI (ix_L X) + f_in f) RS OK BB. clear ACC.
      sh_load RS.
      sh_br OK BB 13 0xa669c.

      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
        destruct (ff_in_readA (ALLOC := ALLOC) X s c r (f_in f) me m1 (wa (il_NI (ix_L X) + f_in f)) XO HT ltac:(unfold
          hide in HSM; exact HSM) MU ltac:(lia) eq_refl) as [RD RV] end.
      zs. cbv beta. rewrite (bv8_small _ RV). clear RD. fold b0.
      zs. zs. rewrite (land63_small (f_bits f)) by lia. rewrite (Z.shiftl_mul_pow2 b0 (f_bits f)) by lia.
      zs. zs.
      do 3 zs. rewrite clang_mask32 by lia. rewrite (Z.land_ones (b0 * 2 ^ f_bits f + f_hold f) e) by lia.
      zs. rewrite (land63_small e) by lia. do 2 zs.
      replace (b0 * 2 ^ f_bits f + f_hold f) with (f_hold f + b0 * 2 ^ f_bits f) by lia.
      unfold hide in *.
      eapply evt_eq; [| eapply (DLOOK f2 _ _ _ _ _ _ _ _ _ _ me); subst f2; fnorm;
        first [ eassumption | unfold FRMA, ff_frame_cellsA, ff_spA; eassumption | unfold FOUT; eassumption | rewrite ?wrap32_id by lia; lia ] ].
      unfold PA_FF_DLOOK. eapply FFDA_intro2; subst f2; fnorm; unfold ff_spA; Zg_inffast_defs.ffreg.
Qed.
End LEN.
