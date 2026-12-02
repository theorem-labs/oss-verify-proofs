(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_qcbrec_S.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 244 of its 260 lines of code are new or changed and 512 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trfbA13.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_tr_fb5 Z_tr_fbpure Z_tr_cb3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel TreeModel CompressModel FlushBlockModel RefSendTree4 RefCompressBlk1 RefFlushBlk12 RefFlushBlk13.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env ZA_trkit ZA_trrod ZA_tremit Z_bkit Z_bkit2 Z_trcbA1 Z_trcbA4 Z_trcbA5 Z_trstA1 Z_trstA8 Z_trinitA Z_trees_iface Z_trbtA_iface Z_trfbA1 Z_trfbA11 Z_trfbA12.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma ct_readable_n : forall W (m : mem) T fc dl N n, ct_readable W m T fc dl N -> n <= N -> ct_readable W m T fc dl n.
Proof. intros W m T fc dl N n H Hn m' MU WM MI i Hi. apply (H m' MU WM MI). lia. Qed.

Definition tfd_hideP (P : Prop) : Prop := P.
Local Ltac hide H := lazymatch type of H with ?T => change T with (tfd_hideP T) in H end.
Local Ltac gside GEO S1 S2 :=
  let G1 := fresh "GS" in let G2 := fresh "GS" in
  pose proof S1 as G1; pose proof S2 as G2; unfold tfd_hideP in G1, G2; clear - G1 G2 GEO; cbn [disjoint_from]; slia.

Local Ltac tr_groupsB MUf GEO Ssw Ssp Ssh Ssb Swb Spb Shb SZs SZb :=
  lazymatch type of MUf with
  | munch ?W ?ma ?mb =>
      repeat match goal with
      | H : dsA ?sg ma ?L ?s |- _ => apply (dsA_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dsB ?I ?sg ma ?L ?s |- _ => apply (dsB_munch I sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dsC ?sg ma ?L ?s |- _ => apply (dsC_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dsD ?sg ma ?L ?s |- _ => apply (dsD_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dlt ?sg ma ?L ?s |- _ => apply (dlt_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : ddt ?sg ma ?L ?s |- _ => apply (ddt_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dbt ?sg ma ?L ?s |- _ => apply (dbt_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dblc ?sg ma ?L ?s |- _ => apply (dblc_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dheap ?sg ma ?L ?s |- _ => apply (dheap_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : ddep ?sg ma ?L ?s |- _ => apply (ddep_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dwin ?sg ma ?L ?s |- _ => apply (dwin_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssw Swb ]
      | H : dprev ?sg ma ?L ?s |- _ => apply (dprev_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssp Spb ]
      | H : dhead ?sg ma ?L ?s |- _ => apply (dhead_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssh Shb ]
      | H : dpend ?sg ma ?L ?s |- _ => apply (dpend_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dzs ?I ?sg ma ?L ?c |- _ => apply (dzs_munch I sg ma mb L W c) in H; [ | exact MUf | gside GEO SZs SZb ]
      end
  end.

Section STAGE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : tfb_ctxA RT Σ0 L buf len last lo r me.

Lemma tfb_dynA : forall Σ c Q X mb Y,
  RefFlushBlk12.dyn_ok 65536 last X mb -> BINV 65536 X -> 0 <= mb <= 18 ->
  3 <= mb -> 256 <= ds_l_max_code X ->
  (forall i, 0 <= i < 286 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 32768) ->
  (forall i, 0 <= i < 30 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 32768) ->
  (forall i, 0 <= i < 19 -> 0 <= arr_get (ds_bl_tree_fc X) i < 32768) ->
  Y = tfb_emit 1 X mb buf len last ->
  TK_IB RT Σ0 L buf len last lo r me TFB_RI3 Σ c Q Y -> TK_DYN RT Σ0 L buf len last lo r me Σ c Q mb X.
Proof using AF CTX.
  intros Σ c Q X mb Y DOK BI Rmb Rmb3 Rlm256 RLf15 RDf15 RBf15 EY K. unfold TK_DYN. intros F fc. intros until j. intros m TI0. unfold TFB_DYN.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof CTX as [_ SP16 _ _ _ BEL' _ _ LV _ _ _ _ BOK RL RLA]. below_openA BEL'.
  assert (LV' : forall cc, In cc (dchunks L) -> In cc (rt_live RT Σ)) by (intros cc Hcc; rewrite LVe; exact (LV cc Hcc)).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV'; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LV'; left; reflexivity).
  destruct DR as [DZ ST]. pose proof BI as (RBV & RBB & RPD). lay_openA LAY.
  pose proof (la_Ss _ _ LAY) as SPs. pose proof (la_Sb _ _ LAY) as SPb. pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SPs, SPb, SEPb.
  pose proof (la_sw _ _ LAY) as SEPsw. pose proof (la_sp _ _ LAY) as SEPsp. pose proof (la_sh _ _ LAY) as SEPsh. unfold apart in SEPsw, SEPsp, SEPsh.
  pose proof (la_wb _ _ LAY) as SEPwb. pose proof (la_pb _ _ LAY) as SEPpb. pose proof (la_hb _ _ LAY) as SEPhb. unfold apart in SEPwb, SEPpb, SEPhb.
  assert (GEO : dl_As L + 5968 <= lo /\ dl_Aw L + 65536 <= lo /\ dl_Ap L + 65536 <= lo /\ dl_Ah L + 65536 <= lo /\ dl_Ab L + 65536 <= lo /\ dl_S L + 112 <= lo
                /\ lo + 66560 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0 < dl_As L /\ 0 < dl_Aw L /\ 0 < dl_Ap L /\ 0 < dl_Ah L /\ 0 < dl_Ab L /\ 0 < dl_S L /\ 0 <= lo) by lia.
  hide SEPsw. hide SEPsp. hide SEPsh. hide SEPwb. hide SEPpb. hide SEPhb.
  destruct DOK as (_ & HSB & (Rlm0 & Rlm1) & (Rdm0 & Rdm1) & (RBd & RBn) & RBf & RLl & RLn & RDl & RDn & STS1 & STS2 & CBOK & RLf & RDf & _ & Rsn & Rlb).
  open_DST ST. pose proof (ln_pend _ LENS) as LNP.
  pose proof (EM_of_groups _ _ _ GA GD Gpend LNP) as EMH.
  assert (SUB : sub_fp (Wem L) (tfW L lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (SUB2 : sub_fp [(lo, bv_unsigned (r_sp r) + -128); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] (tfW L lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (SUB3 : sub_fp ((bv_unsigned (r_sp r) + -128 + 16, bv_unsigned (r_sp r) + -128 + 24) :: Wem L) (tfW L lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).

  assert (SUBD : sub_fp ((bv_unsigned (r_sp r) + -128 + 8, bv_unsigned (r_sp r) + -128 + 24) :: Wem L) (tfW L lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (SUBa : sub_fp (Wem L) ((bv_unsigned (r_sp r) + -128 + 8, bv_unsigned (r_sp r) + -128 + 24) :: Wem L)) by (intros xx Hxx; cbn [outside] in *; lia).
  assert (SUBb : sub_fp ((bv_unsigned (r_sp r) + -128 + 16, bv_unsigned (r_sp r) + -128 + 24) :: Wem L) ((bv_unsigned (r_sp r) + -128 + 8, bv_unsigned (r_sp r) + -128 + 24) :: Wem L)) by (intros xx Hxx; cbn [outside] in *; lia).
  assert (SUBc : sub_fp [(bv_unsigned (r_sp r) + -128 + 8, bv_unsigned (r_sp r) + -128 + 16)] ((bv_unsigned (r_sp r) + -128 + 8, bv_unsigned (r_sp r) + -128 + 24) :: Wem L)) by (intros xx Hxx; cbn [outside] in *; lia).
  assert (AM : forall m', munch (Wem L) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. exact (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m' (munch_weaken _ _ _ _ SUB MU') WM'). }

  pose proof (rw_cells_split_CB bsegs m _ [] 24 j (tfA_saved r) [8; 8; 8]%nat FR eq_refl) as FRs.
  destruct (proj1 (rw_cells_app _ _ (mk_CB_cells [8; 8; 8]%nat j) (tfA_saved r)) FRs) as [FJ FSV]. clear FRs.
  cbn [mk_CB_cells] in FJ.
  match type of FSV with rw_cells _ _ ?a _ => replace a with (bv_unsigned (r_sp r) + -104) in FSV by (cbn; lia) end.

  pose proof HSB as HSB0.
  rewrite <- (upd4_self X) in HSB at 1. unfold RefFlushBlk12.hd_calls in HSB.
  apply sbs_ok_cons_flat in HSB. destruct HSB as (_ & ROOM1 & HSB).
  apply sbs_ok_cons_flat in HSB. destruct HSB as (_ & ROOM2 & HSB).
  apply sbs_ok_cons_flat in HSB. destruct HSB as (_ & ROOM3 & HSB).
  apply sbs_ok_cons_flat in HSB. destruct HSB as (_ & ROOM4 & HSB).

  eapply evt_cut; [eapply (tfb_d1A RT AF Σ L LAY0 INs INb X last mb _ _ _ _ (wz (ds_bi_buf X)) m);
    [exact EMH| apply lo16_unsigned_wz| exact (de_mi _ _ _ _ _ _ ENV)| apply munch_refl| apply wmono_refl| exact AM| exact RLA| exact RBV| lia| intros; apply ROOM1; lia]|].
  intros ms1 (a6 & a7 & a14 & a17 & a20 & a28 & a30 & a31 & wbb1 & m1 & -> & MU1 & WM1 & MI1 & EM1 & HBB1). clear EMH.
  replace (last + 4) with (4 + last) in EM1 by lia. replace (last + 4) with (4 + last) in HBB1 by lia.

  pose proof GB as GB0. destruct GB0 as (hB1 & hB2 & hB3 & GBr).
  assert (D72 : disjoint_from (Wem L) (dl_As L + 2904) 72) by (cbn [disjoint_from]; lia).
  pose proof (rw_cells_transport bsegs _ m m1 _ _ GBr MU1 WM1 D72) as GBr1. clear GBr.
  eapply evt_cut; [eapply (tfb_d2A RT AF Σ L LAY0 INs INb X last mb _ _ _ _ wbb1 hB1 hB2 hB3 m);
    [exact EM1| exact HBB1| exact MI1| exact GBr1| exact MU1| exact WM1| exact AM| lia| lia| apply sbF_BV_range; lia| pose proof (sbF_PD_range (ds_pending X) (ds_bi_valid X) 3 (proj1 RPD)); lia| intros; apply ROOM2; lia]|].
  intros ms2 (b7 & b14 & b19 & b20 & b21 & b28 & b30 & b31 & wbb2 & m2 & -> & MU2 & WM2 & MI2 & EM2 & HBB2). clear EM1 HBB1 GBr1.

  pose proof (rw_cells_transport bsegs _ m m2 _ _ FJ MU2 WM2 ltac:(cbn [cells_size csize Nat.add disjoint_from]; lia)) as FJ2.
  assert (AM2 : forall m', munch ((bv_unsigned (r_sp r) + -128 + 16, bv_unsigned (r_sp r) + -128 + 24) :: Wem L) m2 m' -> wmono bsegs m2 m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m'); [| exact (wmono_trans _ _ _ _ WM2 WM')].
    eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB MU2)| exact (munch_weaken _ _ _ _ SUB3 MU')]. }
  eapply evt_cut; [eapply (tfb_d3A RT AF Σ L LAY0 INs INb X last mb (bv_unsigned (r_sp r) + -128) _ _ _ _ wbb2 _ _ _ m2);
    [exact EM2| exact HBB2| exact MI2| exact FJ2| lia| lia| clear - SP16; Z.div_mod_to_equations; lia| lia| lia| apply munch_refl| apply wmono_refl| exact AM2| lia| lia
    | apply sbF_BV_range; [apply sbF_BV_range; lia| lia]
    | pose proof (sbF_PD_range (ds_pending X) (ds_bi_valid X) 3 (proj1 RPD)) as Q1; pose proof (sbF_PD_range (sbF_PD (ds_pending X) (ds_bi_valid X) 3) (sbF_BV (ds_bi_valid X) 3) 5 ltac:(lia)); lia
    | intros; apply ROOM3; lia]|].
  intros ms3 (c6 & c7 & c14 & c21 & c24 & c28 & c30 & c31 & wbb3 & m3 & -> & MU3 & WM3 & MI3 & EM3 & HBB3 & FJ3). clear EM2 HBB2 FJ2.
  pose proof (AM2 m3 MU3 WM3) as ART3.
  assert (AM3 : forall m', munch (Wem L) m3 m' -> wmono bsegs m3 m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m'); [| exact (wmono_trans _ _ _ _ WM2 (wmono_trans _ _ _ _ WM3 WM'))].
    eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB MU2)| eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB3 MU3)| exact (munch_weaken _ _ _ _ SUB MU')]]. }

  eapply evt_cut; [eapply (tfb_d4A RT AF Σ L LAY0 INs INb X last mb _ _ _ _ wbb3 m3);
    [exact EM3| exact HBB3| exact MI3| apply munch_refl| apply wmono_refl| exact AM3| lia| lia| lia
    | apply sbF_BV_range; [apply sbF_BV_range; [apply sbF_BV_range; lia| lia]| lia]
    | pose proof (sbF_PD_range (ds_pending X) (ds_bi_valid X) 3 (proj1 RPD)) as Q1; pose proof (sbF_PD_range (sbF_PD (ds_pending X) (ds_bi_valid X) 3) (sbF_BV (ds_bi_valid X) 3) 5 ltac:(lia)) as Q2; pose proof (sbF_PD_range (sbF_PD (sbF_PD (ds_pending X) (ds_bi_valid X) 3) (sbF_BV (ds_bi_valid X) 3) 5) (sbF_BV (sbF_BV (ds_bi_valid X) 3) 5) 5 ltac:(lia)); lia
    | intros; apply ROOM4; lia]|].
  intros ms4 (d6 & d7 & d14 & d21 & d28 & d29 & d30 & d31 & wbb4 & m4 & -> & MU4 & WM4 & MI4 & EM4 & HBB4). clear EM3 HBB3.

  lazymatch type of EM4 with EM _ _ _ _ ?pd _ (wz ?bv) =>
    assert (RBV4 : 0 <= bv <= 16) by (repeat (apply sbF_BV_range; [|lia]); lia);
    assert (RPD4 : 0 <= pd) by
     (pose proof (sbF_PD_range (ds_pending X) (ds_bi_valid X) 3 (proj1 RPD)) as Q1;
      pose proof (sbF_PD_range (sbF_PD (ds_pending X) (ds_bi_valid X) 3) (sbF_BV (ds_bi_valid X) 3) 5 ltac:(lia)) as Q2;
      pose proof (sbF_PD_range (sbF_PD (sbF_PD (ds_pending X) (ds_bi_valid X) 3) (sbF_BV (ds_bi_valid X) 3) 5) (sbF_BV (sbF_BV (ds_bi_valid X) 3) 5) 5 ltac:(lia)) as Q3;
      pose proof (sbF_PD_range (sbF_PD (sbF_PD (sbF_PD (ds_pending X) (ds_bi_valid X) 3) (sbF_BV (ds_bi_valid X) 3) 5) (sbF_BV (sbF_BV (ds_bi_valid X) 3) 5) 5) (sbF_BV (sbF_BV (sbF_BV (ds_bi_valid X) 3) 5) 5) 4 ltac:(lia)); lia)
  end.

  pose proof (rw_cells_transport bsegs _ m3 m4 _ _ FJ3 MU4 WM4 ltac:(cbn [cells_size csize Nat.add disjoint_from]; lia)) as FJ4. clear FJ3.
  eapply evt_cut; [eapply (tfb_bloA_init L LAY0 X last (ds_l_max_code X + 1) (ds_d_max_code X) mb _ (bv_unsigned (r_sp r) + -128) _ _ wbb4 _ _ (C8 (wz 0)));
    [exact EM4| exact MI4| exact FJ4| reflexivity| lia| lia| lia| lia]|].
  intros ms5 (m5 & -> & MU5 & WM5 & MI5 & EM5 & FJ5). clear FJ4.

  pose proof (munch_trans _ _ _ _ (munch_weaken _ _ _ _ SUBa MU2) (munch_trans _ _ _ _ (munch_weaken _ _ _ _ SUBb MU3)
               (munch_trans _ _ _ _ (munch_weaken _ _ _ _ SUBa MU4) (munch_weaken _ _ _ _ SUBc MU5)))) as MUc5.
  pose proof (wmono_trans _ _ _ _ WM2 (wmono_trans _ _ _ _ WM3 (wmono_trans _ _ _ _ WM4 WM5))) as WMc5.
  assert (AM5 : forall m', munch (Wem L) m5 m' -> wmono bsegs m5 m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m'); [| exact (wmono_trans _ _ _ _ WMc5 WM')].
    eapply munch_trans; [exact (munch_weaken _ _ _ _ SUBD MUc5)| exact (munch_weaken _ _ _ _ SUB MU')]. }
  pose proof Gbt as Gbt5. apply (dbt_munch bsegs m m5 L X ((bv_unsigned (r_sp r) + -128 + 8, bv_unsigned (r_sp r) + -128 + 24) :: Wem L)) in Gbt5; [| exact MUc5| gside GEO SEPb SEPb].
  destruct (Z.to_nat (mb + 1)) as [|k] eqn:Ek; [lia|].
  set (R11 := sbs_run X (RefFlushBlk12.hd_calls last X mb)).
  assert (E11 : R11 = sbs_run (upd4 X (ds_pending_buf X) (ds_pending X) (ds_bi_buf X) (ds_bi_valid X)) (RefFlushBlk12.hd_calls last X mb)) by (rewrite upd4_self; reflexivity).
  unfold RefFlushBlk12.hd_calls in E11. rewrite 4 sbs_run_cons_flat in E11. rewrite ?Ek in E11.
  assert (RDB : ct_readable (Wem L) m5 (dl_As L + 2748) (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39).
  { eapply ct_readable_rw; [exact Gbt5| lia| lia| cbn [disjoint_from]; lia]. }
  replace (mb + 1) with (Z.of_nat (S k)) by lia.
  eapply evt_cut; [eapply (tfb_bloA_loop RT AF Σ L LAY0 INs INb k X (ds_bl_tree_fc X) (ds_bl_tree_dl X) last (ds_l_max_code X + 1) (ds_d_max_code X) 0 (bv_unsigned (r_sp r) + -128) R11 m5 _ _ _ _ wbb4);
    [reflexivity| exact EM5| exact HBB4| exact MI5| apply munch_refl| apply wmono_refl| exact AM5| exact RDB| lia| lia| lia| exact RBd| exact RBV4| exact RPD4| rewrite ?Ek in HSB; exact HSB| exact E11]|].
  intros ms6 (e1 & e15 & e18 & e20 & e27 & r' & wbb5 & PB5 & PD5 & BB5 & BV5 & m6 & -> & MU6 & WM6 & MI6 & EM6 & HBB5 & ER5 & RBV5 & RPD5). clear EM5 HBB4 EM4.

  destruct (EM_to_groups _ _ _ _ _ _ _ _ _ EM6 (le2_wz_mod _ _ HBB5) eq_refl) as (HA & HD & HP). pose proof (proj2 (proj2 (proj2 EM6))) as LPB6.
  clear GA GD Gpend Gbt5 RDB.
  pose proof (munch_trans _ _ _ _ MUc5 (munch_weaken _ _ _ _ SUBa MU6)) as MUc6. pose proof (wmono_trans _ _ _ _ WMc5 WM6) as WMc6.
  tr_groupsB MUc6 GEO SEPsw SEPsp SEPsh SEPb SEPwb SEPpb SEPhb SPs SPb.
  assert (E8 : trees8 R11 = trees8 X) by (subst R11; apply trees8_sbs_run).
  destruct (RefFlushBlk12.trees8_facts X R11 E8) as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8).
  assert (ST11 : DST haI bsegs m6 L R11).
  { rewrite ER5. cb_closeA HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS LAY0.
    destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]. constructor; unfold upd4; dsred; first [assumption| exact LPB6]. }
  clear HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead.
  assert (BI11 : BINV 65536 R11) by (subst R11; apply sbs_BINV; [exact BI| exact HSB0]).
  pose proof (AM5 m6 MU6 WM6) as HA6.
  assert (STK6 : stk bsegs m6 lo (bv_unsigned (r_sp r) + -128)) by exact (stk_wmono' m m6 _ _ (de_stk _ _ _ _ _ _ ENV) WMc6).
  pose proof (rw_cells_transport bsegs _ m5 m6 _ _ FJ5 MU6 WM6 ltac:(cbn [cells_size csize Nat.add disjoint_from]; lia)) as FJ6. clear FJ5.
  pose proof (rw_cells_transport bsegs _ m m6 _ _ FSV MUc6 WMc6 ltac:(cbn [cells_size csize Nat.add disjoint_from]; unfold tfA_saved; cbn [cells_size csize Nat.add]; lia)) as FSV6.

  unfold bloR. zs2. reg_as (ds_l_max_code X + 1 + -1) (ds_l_max_code X). gF.
  zstep. zstep. zstep. zstep.

  eapply evt_cut; [eapply (send_tree_specA RT AF Σ L R11 TL (ds_l_max_code X) lo)|].
  1:{ exact ST11. } 1:{ exact MI6. } 1:{ exact (af_client_consts RT AF Σ m6 HA6). } 1:{ exact HA6. } 1:{ exact (de_low _ _ _ _ _ _ ENV). } 1:{ exact LV'. }
  1:{ rewrite EU. exact STK6. } 1:{ rewrite EU. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ lia. } 1:{ cbn [tsize]. lia. }
  1:{ rewrite T5. exact RBf15. } 1:{ intros i Hi. unfold Len. cbn [tree_dl]. rewrite T2. apply RLl. lia. } 1:{ intros i Hi. cbn [tree_dl]. rewrite T2. apply RLn. cbn [tsize] in Hi. lia. }
  1:{ exact BI11. } 1:{ exact STS1. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  intros ms7 (f0 & f1 & f2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & f3 & f4 & f5 & f6 & m7 & -> & MU7 & WM7 & MI7 & STK7 & ST12).
  rewrite (ret_pc_even TFB_RT1) by (unfold TFB_RT1; lia). unfold TFB_RT1. rewrite EU in MU7, STK7.
  set (R12 := send_tree R11 TL (ds_l_max_code X)) in *.
  assert (E8b : trees8 R12 = trees8 X) by (subst R12; rewrite trees8_send_tree; exact E8).
  destruct (RefFlushBlk12.trees8_facts X R12 E8b) as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8).
  assert (BI12 : BINV 65536 R12) by (subst R12; apply P.Z_tr_fbpure.send_tree_BINV; [exact BI11| exact STS1]).
  assert (AM7 : ART RT Σ m7).
  { apply (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m7); [| exact (wmono_trans _ _ _ _ WMc6 WM7)].
    eapply munch_trans; [exact (munch_weaken _ _ _ _ SUBD MUc6)| exact (munch_weaken _ _ _ _ SUB2 MU7)]. }
  pose proof (rw_cells_transport bsegs _ m6 m7 _ _ FJ6 MU7 WM7 ltac:(cbn [cells_size csize Nat.add disjoint_from]; lia)) as FJ7. clear FJ6.
  pose proof (rw_cells_transport bsegs _ m6 m7 _ _ FSV6 MU7 WM7 ltac:(cbn [cells_size csize Nat.add disjoint_from]; unfold tfA_saved; cbn [cells_size csize Nat.add]; lia)) as FSV7. clear FSV6.

  zstep. gF. zstep. try reg_as (dl_As L + 2047 + 457) (dl_As L + 2504). zstep. zstep. zstep. zstep.

  eapply evt_cut; [eapply (send_tree_specA RT AF Σ L R12 TD (ds_d_max_code X) lo)|].
  1:{ exact ST12. } 1:{ exact MI7. } 1:{ exact (af_client_consts RT AF Σ m7 AM7). } 1:{ exact AM7. } 1:{ exact (de_low _ _ _ _ _ _ ENV). } 1:{ exact LV'. }
  1:{ rewrite EU. exact STK7. } 1:{ rewrite EU. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ lia. } 1:{ cbn [tsize]. lia. }
  1:{ rewrite U5. exact RBf15. } 1:{ intros i Hi. unfold Len. cbn [tree_dl]. rewrite U4. apply RDl. lia. } 1:{ intros i Hi. cbn [tree_dl]. rewrite U4. apply RDn. cbn [tsize] in Hi. lia. }
  1:{ exact BI12. } 1:{ exact STS2. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  intros ms8 (h0' & h1' & h2' & i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & h3' & h4' & h5' & h6' & m8 & -> & MU8 & WM8 & MI8 & STK8 & ST13).
  rewrite (ret_pc_even TFB_RT2) by (unfold TFB_RT2; lia). unfold TFB_RT2. rewrite EU in MU8, STK8.
  set (R13 := send_tree R12 TD (ds_d_max_code X)) in *.
  assert (E8c : trees8 R13 = trees8 X) by (subst R13; rewrite trees8_send_tree; exact E8b).
  destruct (RefFlushBlk12.trees8_facts X R13 E8c) as (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8).
  assert (AM8 : ART RT Σ m8).
  { apply (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m8); [| exact (wmono_trans _ _ _ _ WMc6 (wmono_trans _ _ _ _ WM7 WM8))].
    eapply munch_trans; [exact (munch_weaken _ _ _ _ SUBD MUc6)| eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB2 MU7)| exact (munch_weaken _ _ _ _ SUB2 MU8)]]. }
  pose proof (rw_cells_transport bsegs _ m7 m8 _ _ FJ7 MU8 WM8 ltac:(cbn [cells_size csize Nat.add disjoint_from]; lia)) as FJ8. clear FJ7.
  pose proof (rw_cells_transport bsegs _ m7 m8 _ _ FSV7 MU8 WM8 ltac:(cbn [cells_size csize Nat.add disjoint_from]; unfold tfA_saved; cbn [cells_size csize Nat.add]; lia)) as FSV8. clear FSV7.
  zstep. zstep. zstep. zstep.

  pose proof ST13 as ST13'. destruct ST13' as [_ _ _ _ Glt3 Gdt3 Gbt3 _ _ _ _ _ _ _ _ _].
  assert (ORs : shz_or RT Σ (dl_As L) 5968) by (apply (shz_or_live RT AF Σ); [intros mm _; exact INs| lia| reflexivity]).
  eapply evt_cut; [eapply (compress_block_specA RT AF Σ L R13 (ds_dyn_ltree_fc R13) (ds_dyn_ltree_dl R13) (ds_dyn_dtree_fc R13) (ds_dyn_dtree_dl R13)
                             (dl_As L + 212) (dl_As L + 2504) (dl_As L) 5968 (dl_As L) 5968 lo)|].
  1:{ exact ST13. } 1:{ exact MI8. } 1:{ exact (af_client_consts RT AF Σ m8 AM8). } 1:{ exact AM8. } 1:{ exact (de_low _ _ _ _ _ _ ENV). } 1:{ exact LV'. }
  1:{ rewrite EU. exact STK8. } 1:{ rewrite EU. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ eapply ct_readable_n; [eapply (tree_readable _ m8 L R13 TL); [exact Glt3| exact Gdt3| exact Gbt3| cbn [disjoint_from]; rewrite ?EU; lia]| cbn [tsize]; lia]. }
  1:{ eapply ct_readable_n; [eapply (tree_readable _ m8 L R13 TD); [exact Glt3| exact Gdt3| exact Gbt3| cbn [disjoint_from]; rewrite ?EU; lia]| cbn [tsize]; lia]. }
  1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ Z.div_mod_to_equations; lia. } 1:{ Z.div_mod_to_equations; lia. }
  1:{ exact ORs. } 1:{ lia. } 1:{ lia. } 1:{ exact ORs. } 1:{ lia. } 1:{ lia. }
  1:{ intros i Hi. rewrite V1. apply RLf15. exact Hi. } 1:{ intros i Hi. rewrite V3. apply RDf15. exact Hi. }
  1:{ rewrite V1, V2, V3, V4. exact CBOK. }
  1:{ subst R13 R12 R11. rewrite !(k_send_tree _ _ _ keeps_lit_bufsize eq_refl), (k_sbs_run _ _ _ keeps_lit_bufsize eq_refl). lia. }
  1:{ subst R13 R12 R11. rewrite !(k_send_tree _ _ _ keeps_sym_next eq_refl), (k_sbs_run _ _ _ keeps_sym_next eq_refl). lia. }
  1:{ subst R13 R12 R11. rewrite !(k_send_tree _ _ _ keeps_sym_next eq_refl), (k_sbs_run _ _ _ keeps_sym_next eq_refl). lia. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  intros ms9 (j0' & j1 & j2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & j3 & j4 & j5 & j6 & m9 & -> & MU9 & WM9 & MI9 & STK9 & STY).
  rewrite (ret_pc_even TFB_RC2) by (unfold TFB_RC2; lia). unfold TFB_RC2. rewrite EU in MU9, STK9.
  pose proof (rw_cells_transport bsegs _ m8 m9 _ _ FJ8 MU9 WM9 ltac:(cbn [cells_size csize Nat.add disjoint_from]; lia)) as FJ9. clear FJ8.
  pose proof (rw_cells_transport bsegs _ m8 m9 _ _ FSV8 MU9 WM9 ltac:(cbn [cells_size csize Nat.add disjoint_from]; unfold tfA_saved; cbn [cells_size csize Nat.add]; lia)) as FSV9. clear FSV8.
  zstep. zstep.

  assert (EY' : Y = compress_block R13 (ds_dyn_ltree_fc R13) (ds_dyn_ltree_dl R13) (ds_dyn_dtree_fc R13) (ds_dyn_dtree_dl R13)).
  { rewrite EY. subst R13 R12 R11. exact (RefFlushBlk13.tfb_emit_1 buf len last X mb Rmb). }
  rewrite <- EY' in STY. unfold TFB_RI3 in K. eapply K.

  lazymatch type of FJ9 with rw_cells _ _ _ ?mid =>
    match type of FSV9 with rw_cells _ _ ?a _ => replace a with (bv_unsigned (r_sp r) + -128 + Z.of_nat (cells_size mid)) in FSV9 by (cbn; lia) end;
    pose proof (rw_cells_merge bsegs m9 (bv_unsigned (r_sp r) + -128) [] mid (tfA_saved r) (proj2 (rw_cells_app _ _ mid (tfA_saved r)) (conj FJ9 FSV9))) as FR9
  end.
  cbn [app cells_size csize Nat.add] in FR9.
  apply (tinvA_silent RT Σ0 L buf len last lo r me AF CTX Σ c X j m m9 Y _ TI0).
  - eapply munch_trans; [exact (munch_weaken _ _ _ _ SUBD MUc6)|]. eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB2 MU7)|].
    eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB2 MU8)| exact (munch_weaken _ _ _ _ SUB2 MU9)].
  - exact (wmono_trans _ _ _ _ WMc6 (wmono_trans _ _ _ _ WM7 (wmono_trans _ _ _ _ WM8 WM9))).
  - exact MI9.
  - exact STK9.
  - split; [| exact STY]. rewrite EY', (k_compress_block _ _ _ keeps_strm eq_refl). subst R13 R12 R11.
    rewrite !(k_send_tree _ _ _ keeps_strm eq_refl), (k_sbs_run _ _ _ keeps_strm eq_refl).
    eapply dzs_munch; [eapply dzs_munch; [eapply dzs_munch; [exact DZ| exact MU7| cbn [disjoint_from]; lia]| exact MU8| cbn [disjoint_from]; lia]| exact MU9| cbn [disjoint_from]; lia].
  - exact FR9.
Qed.
End STAGE.
