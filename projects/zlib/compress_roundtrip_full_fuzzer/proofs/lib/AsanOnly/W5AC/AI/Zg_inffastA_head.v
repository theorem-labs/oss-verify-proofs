(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_head.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (14) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_head.v, source md5
  , mover md5                                  *)
(* reloc-w5rta a5163c4357203f6ebece4fd4f39b209c *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_tabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_brk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_lit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_len.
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

Section HEAD.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).
Local Notation xx := (ffx_of s c r).

Hypothesis DLOOK : dlookA_stmt RT X Σ s c r sv F fc.

Hypothesis IM28 : imsg_ptr haII MSG_ff_invalid_literal_length_code = 0x24e80.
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

Lemma ff_dolenA : forall k p i f v0 v24 v48 v56 (x1 x6 x10 x15 x16 x21 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsA X s c me -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMA X s c r sv v0 v24 v48 v56 m -> FOUT X c (f_ob f) (f_out f) m -> mem_inv asegs m ->
  p = is_lencode s -> 0 <= i < ctab_size p ->
  dolen_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) (S k) (code_at s p i) f = true ->
  evt asegs (TPOSTA X s c r sv F fc me (dolen (S k) xx s (code_at s p i) f))
    (FFLA X s c r F fc f PA_FF_DOLEN x1 x6 x10 (wz (cp_addr haII (ix_L X) p + 4 * i)) (wz (code_bits (code_at s p i))) x15 x16 x21 m).
Proof.
  intros k; induction k as [|k IH];
    intros p i f v0 v24 v48 v56 x1 x6 x10 x15 x16 x21 me m XO HSg HA HRS HT FI HSM MU WM FR OUT MI Ep Hi LOK; subst p;
    ix_open XO; hd_open XO HSg HA HRS HT FI f XAs XFr; destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8);
    pose proof (ART_of_ffWl RT AF X Σ me m XO HSg HA MU WM) as HAm;
    pose proof (icodes_now X s c me m XO HSM MU) as Gc;
    pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) (is_lencode s) i CPL Hi ltac:(lia)) as CPB;
    destruct XLay as (S0 & S8 & SLO & STOP & XLay); apply (id : _ -> hide _) in XLay;
    pose proof (code_op_range (code_at s (is_lencode s) i)) as ROP; pose proof (code_bits_range (code_at s (is_lencode s) i)) as RB;
    pose proof (code_val_range (code_at s (is_lencode s) i)) as RVAL;
    rewrite Zg_inffast_len.dolen_ok_S in LOK; cbv zeta in LOK; apply andb_prop in LOK; destruct LOK as [DB LOK]; bfact DB;
    rewrite Zg_inffast_len.dolen_S; cbv zeta;
    assert (FI2 : FINV (ixP X) s c (fdrop f (code_bits (code_at s (is_lencode s) i))))
      by (eapply (Zg_inffast_dist.finv_drop (ixP X) s c f _ (code_bits (code_at s (is_lencode s) i))); [unfold hide in FI; exact FI| lia| reflexivity ..]);
    apply (id : _ -> hide _) in FI2; apply (id : _ -> hide _) in HSM;
    unfold FRMA, ff_frame_cellsA in FR; unfold FOUT in OUT; unfold ffWl in MU;
    unfold FFLA, PA_FF_DOLEN, ff_spA in *;

    pose proof (code_rd_opA m (ix_L X) s (is_lencode s) i (wa (cp_addr haII (ix_L X) (is_lencode s) + 4 * i)) MI Gc CPL Hi eq_refl) as RD;
    zs; cbv beta; rewrite (bv8_small (code_op (code_at s (is_lencode s) i))) by exact ROP; clear RD;
    zs; rewrite (land63_small (code_bits (code_at s (is_lencode s) i))) by lia;
    zs;

    zs; br_cases Kop.
  1,3:
    replace (code_op (code_at s (is_lencode s) i) =? 0) with true in LOK |- * by (symmetry; apply Z.eqb_eq; lia); bfact LOK; fnorm in LOK;
    unfold hide in *;
    (eapply evt_eq; [| eapply (ff_litA RT AF X Σ s c r sv F fc OLV (is_lencode s) i (fdrop f (code_bits (code_at s (is_lencode s) i))) _ _ _ _ _ _ _ _ _ _ _ me m); fnorm;
      first [ eassumption | reflexivity | unfold FRMA, ff_frame_cellsA, ff_spA; eassumption | unfold FOUT; eassumption | lia ] ]);
    unfold PA_FF_LIT; eapply FFLA_intro2; fnorm; unfold ff_spA; Zg_inffast_defs.ffreg.
  all: replace (code_op (code_at s (is_lencode s) i) =? 0) with false in LOK |- * by (symmetry; apply Z.eqb_neq; lia);
       unfold Zg_inffast_len.ff_l2res; unfold Zg_inffast_len.ff_l2ok in LOK;

       zs; zs; zs; rewrite ?Zg_inffast_len.land255_op; br_cases K16.
  1,3:
    replace (Z.land (code_op (code_at s (is_lencode s) i)) 16 =? 0) with false in LOK |- * by (symmetry; apply Z.eqb_neq; lia); cbn [negb] in LOK |- *;
    unfold hide in *;
    (eapply evt_eq; [| eapply (ff_lenA RT AF X Σ s c r sv F fc DLOOK (is_lencode s) i (fdrop f (code_bits (code_at s (is_lencode s) i))) _ _ _ _ _ _ _ _ _ _ me m); fnorm;
      first [ eassumption | reflexivity | unfold FRMA, ff_frame_cellsA, ff_spA; eassumption | unfold FOUT; eassumption | lia ] ]);
    unfold PA_FF_LEN; eapply FFLA_intro2; fnorm; unfold ff_spA; Zg_inffast_defs.ffreg.
  all: replace (Z.land (code_op (code_at s (is_lencode s) i)) 16 =? 0) with true in LOK |- * by (symmetry; apply Z.eqb_eq; lia); cbn [negb] in LOK |- *;

       zs; zs; br_cases K64.
  1,3:
    replace (Z.land (code_op (code_at s (is_lencode s) i)) 64 =? 0) with false in LOK |- * by (symmetry; apply Z.eqb_neq; lia);
    unfold hide in *;
    (eapply evt_mono;
     [ eapply evt_eq; [| eapply (ff_brk1A RT AF X Σ s c r sv F fc (fdrop f (code_bits (code_at s (is_lencode s) i))) (code_at s (is_lencode s) i) MSG_ff_invalid_literal_length_code
                                 _ _ _ _ _ _ _ _ _ _ _ m);
         first [ exact XO | exact HSg | exact HAm | exact HRS | exact HT | exact FI2
               | eapply (FFMsA_transport RT AF X s c Σ); [exact XO| exact HSg| exact HA| exact Whas| exact Fwb| exact HSM| exact MU| exact WM]
               | unfold FRMA, ff_frame_cellsA, ff_spA; eassumption | unfold FOUT; fnorm; eassumption | assumption | exact IM28 ] ];
       unfold PA_FF_BRK1; eapply FFLA_intro2; fnorm; unfold ff_spA; Zg_inffast_defs.ffreg
     | intros ms' PO; destruct (Z.eq_dec (Z.land (code_op (code_at s (is_lencode s) i)) 32) 0) as [E32|E32];
       [ replace (Z.land (code_op (code_at s (is_lencode s) i)) 32 =? 0) with true in PO |- * by (symmetry; apply Z.eqb_eq; lia)
       | replace (Z.land (code_op (code_at s (is_lencode s) i)) 32 =? 0) with false in PO |- * by (symmetry; apply Z.eqb_neq; lia) ];
       (cbn [negb] in PO |- *; eapply tpostA_of_brk; [exact PO| exact FI2| exact MU| exact WM]) ]).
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
    assert (Rh1 : 0 <= h1 < 2^64).
    { subst h1. rewrite Z.shiftr_div_pow2 by lia.
      pose proof (Z.pow_pos_nonneg 2 (code_bits (code_at s (is_lencode s) i)) ltac:(lia) ltac:(lia)) as PWc.
      split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. clear - RH64 PWc. nia. }
    pose proof (Z.mod_pos_bound h1 (2 ^ op) ltac:(apply Z.pow_pos_nonneg; lia)) as Rmod.
    assert (Rpo : 2 ^ op <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2 ^ 15) with 32768 in Rpo.
    set (i2 := code_val (code_at s (is_lencode s) i) + h1 mod 2 ^ op) in *.
    rewrite ctab_size_len in Hi.
    assert (Hi2 : 0 <= i2 < ctab_size (is_lencode s)) by (rewrite ctab_size_len; lia).
    pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) (is_lencode s) i2 CPL Hi2 ltac:(lia)) as CPB2.
    pose proof (code_bits_range (code_at s (is_lencode s) i2)) as RB2.
    apply (id : _ -> hide _) in LOK.

    zs.
    pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) (is_lencode s) i 2 _ HAm INs ltac:(lia) CPL
      ltac:(rewrite ctab_size_len; lia) ltac:(lia) eq_refl) as RS.
    fs. fs. fs. clear RS. fs.
    pose proof (code_rd_valA (ALLOC := ALLOC) m (ix_L X) s (is_lencode s) i (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L
      X) (is_lencode s) + 4 * i + 2)) MI Gc CPL ltac:(rewrite ctab_size_len; lia) eq_refl) as RD.
    zs. rewrite (zx16_small (code_val (code_at s (is_lencode s) i))) by exact RVAL. clear RD.

    do 2 zs. rewrite clang_mask32 by lia. zs. rewrite (Z.land_ones h1 op) by lia.
    do 4 zs. rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.

    zs.
    pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) (is_lencode s) i2 1
                  (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) (is_lencode s) + h1 mod 2 ^ op * 4 + code_val (code_at s
                    (is_lencode s) i) * 4 + 1)
                  HAm INs ltac:(lia) CPL Hi2 ltac:(lia) ltac:(subst i2; lia)) as RS.
    fs. fs. fs. clear RS. fs.
    pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) (is_lencode s) i2 0
                  (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) (is_lencode s) + h1 mod 2 ^ op * 4 + code_val (code_at s
                    (is_lencode s) i) * 4)
                  HAm INs ltac:(lia) CPL Hi2 ltac:(lia) ltac:(subst i2; lia)) as RS.
    fs. fs. fs. clear RS.
    pose proof (code_rd_bitsA m (ix_L X) s (is_lencode s) i2 (wa (cp_addr haII (ix_L X) (is_lencode s) + 4 * i2 + 1)) MI Gc CPL Hi2 eq_refl) as RD.
    zs. cbv beta. rewrite (bv8_small (code_bits (code_at s (is_lencode s) i2))) by exact RB2. clear RD.
    fs.

    unfold hide in *.
    eapply evt_eq; [| eapply (IH (is_lencode s) i2 (fdrop f (code_bits (code_at s (is_lencode s) i))) _ _ _ _ _ _ _ _ _ _ me m); fnorm;
      first [ eassumption | reflexivity | unfold FRMA, ff_frame_cellsA, ff_spA; eassumption | unfold FOUT; eassumption | exact LOK | lia ] ].
    eapply FFLA_intro2; fnorm; unfold ff_spA; subst h1 i2 op; Zg_inffast_defs.ffreg.
Qed.

Lemma ff_headA : forall f v0 v24 v48 v56 (x1 x6 x10 x11 x13 x15 x16 x21 : word) (me m : mem),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> ff_restored s c r -> ff_typed (ixP X) s c r -> FINV (ixP X) s c f ->
  FFMsA X s c me -> munch (ffWl X) me m -> wmono asegs me m ->
  FRMA X s c r sv v0 v24 v48 v56 m -> FOUT X c (f_ob f) (f_out f) m -> mem_inv asegs m ->
  trip_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) f = true ->
  evt asegs (TPOSTA X s c r sv F fc me (fast_trip xx s f))
    (FFLA X s c r F fc f PA_FF_LOOP x1 x6 x10 x11 x13 x15 x16 x21 m).
Proof.
  intros f v0 v24 v48 v56 x1 x6 x10 x11 x13 x15 x16 x21 me m XO HSg HA HRS HT FI HSM MU WM FR OUT MI TOK.
  ix_open XO. hd_open XO HSg HA HRS HT FI f XAs XFr. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8).
  pose proof (ART_of_ffWl RT AF X Σ me m XO HSg HA MU WM) as HAm.
  pose proof (icodes_now X s c me m XO HSM MU) as Gc.
  destruct XLay as (S0 & S8 & SLO & STOP & XLay). apply (id : _ -> hide _) in XLay.
  unfold fast_trip. unfold trip_ok, pull2_ok in TOK. cbv zeta in TOK. unfold fpull2_if in TOK |- *.
  assert (ELM : x_lmask xx = zmask (is_lenbits s)) by reflexivity.
  unfold FRMA, ff_frame_cellsA in FR. unfold FOUT in OUT. unfold ffWl in MU.
  unfold FFLA, PA_FF_LOOP, ff_spA.

  assert (TAIL : forall f2 (y6 y10 y11 y13 y15 : word), FINV (ixP X) s c f2 -> f_out f2 = f_out f -> f_ob f2 = f_ob f ->
    (Z.land (f_hold f2) (x_lmask xx) <? ctab_len (is_lencode s)) &&
      dolen_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) 4
        (code_at s (is_lencode s) (Z.land (f_hold f2) (x_lmask xx))) f2 = true ->
    evt asegs (TPOSTA X s c r sv F fc me (dolen 4 xx s (code_at s (is_lencode s) (Z.land (f_hold f2) (x_lmask xx))) f2))
      (FFLA X s c r F fc f2 0xa6544 x1 y6 y10 y11 y13 y15 x16 x21 m)).
  { intros f2 y6 y10 y11 y13 y15 FI2 Eo Eob D2.
    pose proof FI2 as (Gb & Gh & Gin & Gout & Gob & Gbytes).
    cbn [ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Gin, Gout.
    assert (GH64 : 0 <= f_hold f2 < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 Gh)|]; apply Z.pow_le_mono_r; lia).
    apply andb_prop in D2. destruct D2 as [DI D2]. bfact DI.
    unfold FFLA, ff_spA. fnorm. rewrite ELM in DI, D2 |- *.
    set (j := Z.land (f_hold f2) (zmask (is_lenbits s))) in *.
    assert (Rj : 0 <= j) by (subst j; apply Z.land_nonneg; left; lia).
    assert (Hj : 0 <= j < ctab_size (is_lencode s)) by (rewrite ctab_size_len; lia).
    pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) (is_lencode s) j CPL Hj ltac:(lia)) as CPB.
    pose proof (code_bits_range (code_at s (is_lencode s) j)) as RB.
    apply (id : _ -> hide _) in Gh. apply (id : _ -> hide _) in Gbytes. apply (id : _ -> hide _) in D2.
    do 3 zs. rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4. fold j.

    zs.
    pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) (is_lencode s) j 1 (cp_addr (haII (ALLOC := ALLOC))
      (ix_L X) (is_lencode s) + j * 4 + 1)
                  HAm INs ltac:(lia) CPL Hj ltac:(lia) ltac:(lia)) as RS.
    fs. fs. fs. clear RS. fs.
    pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) (is_lencode s) j 0 (cp_addr (haII (ALLOC := ALLOC))
      (ix_L X) (is_lencode s) + j * 4)
                  HAm INs ltac:(lia) CPL Hj ltac:(lia) ltac:(lia)) as RS.
    fs. fs. fs. clear RS.
    pose proof (code_rd_bitsA m (ix_L X) s (is_lencode s) j (wa (cp_addr haII (ix_L X) (is_lencode s) + 4 * j + 1)) MI Gc CPL Hj eq_refl) as RD.
    zs. cbv beta. rewrite (bv8_small (code_bits (code_at s (is_lencode s) j))) by exact RB. clear RD.
    fs.
    unfold hide in *.
    eapply evt_eq; [| eapply (ff_dolenA 3 (is_lencode s) j f2 _ _ _ _ _ _ _ _ _ _ me m); fnorm; rewrite ?Eo, ?Eob;
      first [ eassumption | reflexivity | unfold FRMA, ff_frame_cellsA, ff_spA; eassumption | unfold FOUT; eassumption | exact D2 | lia ] ].
    unfold PA_FF_DOLEN. eapply FFLA_intro2; fnorm; unfold ff_spA; rewrite ?Eo; Zg_inffast_defs.ffreg. }

  zs. zs. br_cases K15.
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

    pose proof (in_acc1 RT AF X Σ m (f_in f) XO HSg HAm ltac:(rewrite <- Pin; lia)) as ACC.
    sh_fact ACC (il_NI (ix_L X) + f_in f) RS OK BB. clear ACC.
    sh_load RS.
    sh_br OK BB 11 0xa650c.

    zs.
    pose proof (in_acc1 RT AF X Σ m (f_in f + 1) XO HSg HAm ltac:(rewrite <- Pin; lia)) as ACC.
    replace (il_NI (ix_L X) + (f_in f + 1)) with (il_NI (ix_L X) + f_in f + 1) in ACC by lia.
    sh_fact ACC (il_NI (ix_L X) + f_in f + 1) RS OK BB. clear ACC.
    zs. zs. zs. clear RS. rewrite (sxb_small _) by lia.
    destruct (ff_in_readA (ALLOC := ALLOC) X s c r (f_in f) me m (wa (il_NI (ix_L X) + f_in f)) XO HT HSM MU ltac:(lia)
      eq_refl) as [RD RV0].
    zs. cbv beta. rewrite (bv8_small _ RV0). clear RD. fold b0.
    sh_br OK BB 15 0xa6524.

    zs. rewrite (land63_small (f_bits f)) by lia. rewrite (Z.shiftl_mul_pow2 b0 (f_bits f)) by lia.
    destruct (ff_in_readA (ALLOC := ALLOC) X s c r (f_in f + 1) me m (wa (il_NI (ix_L X) + f_in f + 1)) XO HT HSM MU
      ltac:(lia) ltac:(unfold wa; f_equal; lia)) as [RD RV1].
    zs. cbv beta. rewrite (bv8_small _ RV1). clear RD. fold b1.
    zs. zs. zs.
    zs. rewrite (land63_small (f_bits f + 8)) by lia. rewrite (Z.shiftl_mul_pow2 b1 (f_bits f + 8)) by lia.
    zs. zs. rewrite Zg_inffast_dist.lor16_small by lia.
    unfold hide in *.
    eapply evt_eq; [| eapply (TAIL f2); subst f2; fnorm; first [exact FI2 | reflexivity | exact TOK] ].
    eapply FFLA_intro2; subst f2; fnorm; unfold ff_spA; Zg_inffast_defs.ffreg.
Qed.
End HEAD.
