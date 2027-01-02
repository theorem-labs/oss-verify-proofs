(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trfbA13.v md5                                  *)
(* w5a-carry (            ): A/Z_trfbA13.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_tr_fbpure Asan.P.Z_tr_cb3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreesTab ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel
  ubsan_halts.Z.TreeModel ubsan_halts.Z.CompressModel ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.RefSendTree4
  ubsan_halts.Z.RefCompressBlk1 ubsan_halts.Z.RefFlushBlk12 ubsan_halts.Z.RefFlushBlk13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trstA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trstA8.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trinitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA11.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA12.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma wrap16_eqm16 : forall V V', V' mod 2^16 = V mod 2^16 -> wrap16 V' = wrap16 V.
Proof. intros V V' H. rewrite !wrap16_mod. exact H. Qed.
Lemma nbv_eqm : forall BB k V V', V' mod 2^16 = V mod 2^16 -> nbv BB k V' = nbv BB k V.
Proof. intros BB k V V' H. unfold nbv. rewrite (wrap16_eqm16 V V' H). reflexivity. Qed.
Lemma sbF_PB_eqm : forall PB PD BB BV V V' l, V' mod 2^16 = V mod 2^16 -> sbF_PB PB PD BB BV V' l = sbF_PB PB PD BB BV V l.
Proof. intros. unfold sbF_PB. rewrite (nbv_eqm BB BV V V' H). reflexivity. Qed.
Lemma sbF_BB_eqm : forall BB BV V V' l, V' mod 2^16 = V mod 2^16 -> sbF_BB BB BV V' l = sbF_BB BB BV V l.
Proof. intros. unfold sbF_BB. rewrite (nbv_eqm BB BV V V' H), (wrap16_eqm16 V V' H). reflexivity. Qed.

Lemma ct_readable_n : forall W (m : mem) T fc dl N n, ct_readable W m T fc dl N -> n <= N -> ct_readable W m T fc dl n.
Proof. intros W m T fc dl N n H Hn m' MU WM MI i Hi. apply (H m' MU WM MI). lia. Qed.

Section STAGE.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : tfb_ctxA RT Σ0 L wsG hsG lbG buf len last lo r me.

Lemma tfb_dynA : forall Σ c Q X mb Y,
  RefFlushBlk12.dyn_ok (4 * lbG) last X mb -> BINV (4 * lbG) X -> 0 <= mb <= 18 -> Y = tfb_emit 1 X mb buf len last ->
  TK_IB RT Σ0 L wsG hsG lbG buf len last lo r me TFB_RI3 Σ c Q Y -> TK_DYN RT Σ0 L wsG hsG lbG buf len last lo r me Σ c Q mb X.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X mb Y DOK BI Rmb EY K. unfold TK_DYN. intros F fc. intros until j. intros m TI0. unfold TFB_DYN.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof CTX as [_ _ _ _ _ BEL' _ _ LV _ _ _ _ BOK RL RLA]. below_openAG BEL'.
  assert (LV' : forall cc, In cc (dchunksAG L wsG hsG lbG) -> In cc (rt_live RT Σ)) by (intros cc Hcc; rewrite LVe; exact (LV cc Hcc)).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV'; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LV'; left; reflexivity).
  destruct DR as [DZ ST]. pose proof BI as (RBV & RBB & RPD). lay_openAG LAY.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SPs. pose proof (lag_Sb _ _ _ _ _ LAY) as SPb. pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SPs, SPb, SEPb.
  destruct DOK as (_ & HSB & (Rlm0 & Rlm1) & (Rdm0 & Rdm1) & (RBd & RBn) & RBf & RLl & RLn & RDl & RDn & STS1 & STS2 & CBOK & RLf & RDf & _ & Rsn & Rlb).
  open_DSTAGs ST. pose proof (lnag_pend _ LENS) as LNP.
  pose proof (@EM_of_groups wsG hsG lbG _ _ _ GA GD Gpend ltac:(geo_facts; lia)) as EMH.
  assert (SUB : sub_fp (Wem L lbG) (tfW L wsG hsG lbG lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (SUB2 : sub_fp [(lo, bv_unsigned (r_sp r) + -112); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] (tfW L wsG hsG lbG lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (AM : forall m', munch (Wem L lbG) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. exact (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m' (munch_weaken _ _ _ _ SUB MU') WM'). }

  pose proof HSB as HSB0.
  rewrite <- (upd4_self X) in HSB at 1. unfold RefFlushBlk12.hd_calls in HSB.
  apply sbs_ok_cons_flat in HSB. destruct HSB as (_ & ROOM1 & HSB).
  apply sbs_ok_cons_flat in HSB. destruct HSB as (_ & ROOM2 & HSB).
  apply sbs_ok_cons_flat in HSB. destruct HSB as (_ & ROOM3 & HSB).
  apply sbs_ok_cons_flat in HSB. destruct HSB as (_ & ROOM4 & HSB).

  eapply evt_cut; [eapply (tfb_d1A RT AF Σ L LAY0 INs INb X last mb _ _ _ _ (wz (ds_bi_buf X)) m);
    [exact EMH| apply lo16_unsigned_wz| exact (deg_mi _ _ _ _ _ _ _ _ _ ENV)| apply munch_refl| apply wmono_refl| exact AM| exact RLA| exact RBV| lia| intros; apply ROOM1; lia]|].
  intros ms1 (a6 & a7 & a10 & a12 & a13 & a28 & a29 & wbb1 & m1 & -> & MU1 & WM1 & MI1 & EM1 & HBB1). clear EMH.
  replace (last + 4) with (4 + last) in EM1 by lia. replace (last + 4) with (4 + last) in HBB1 by lia.

  pose proof GB as GB0. destruct GB0 as (hB1 & hB2 & hB3 & GBr).
  assert (D72 : disjoint_from (Wem L lbG) (dl_As L + 2904) 72) by (cbn [disjoint_from]; lia).
  pose proof (rw_cells_transport asegs _ m m1 _ _ GBr MU1 WM1 D72) as GBr1. clear GBr.
  eapply evt_cut; [eapply (tfb_d2A RT AF Σ L LAY0 INs INb X last mb _ _ _ _ wbb1 hB1 hB2 hB3 m);
    [exact EM1| exact HBB1| exact MI1| exact GBr1| exact MU1| exact WM1| exact AM| lia| lia| apply sbF_BV_range; lia| pose proof (sbF_PD_range (ds_pending X) (ds_bi_valid X) 3 (proj1 RPD)); lia| intros; apply ROOM2; lia]|].
  intros ms2 (b7 & b10 & b13 & b14 & b28 & b29 & wbb2 & m2 & -> & MU2 & WM2 & MI2 & EM2 & HBB2). clear EM1 HBB1 GBr1.
  rewrite (sbF_PB_eqm _ _ _ _ (ds_l_max_code X - 256) (ds_l_max_code X + 65280) 5) in EM2 by (replace (ds_l_max_code X + 65280) with (ds_l_max_code X - 256 + 1 * 2^16) by lia; apply Z.mod_add; lia).
  rewrite (sbF_BB_eqm _ _ (ds_l_max_code X - 256) (ds_l_max_code X + 65280) 5) in HBB2 by (replace (ds_l_max_code X + 65280) with (ds_l_max_code X - 256 + 1 * 2^16) by lia; apply Z.mod_add; lia).

  eapply evt_cut; [eapply (tfb_d3A RT AF Σ L LAY0 INs INb X last mb _ _ _ _ wbb2 m);
    [exact EM2| exact HBB2| exact MI2| exact MU2| exact WM2| exact AM| lia| lia| apply sbF_BV_range; [apply sbF_BV_range; lia| lia]| pose proof (sbF_PD_range (ds_pending X) (ds_bi_valid X) 3 (proj1 RPD)) as Q1; pose proof (sbF_PD_range (sbF_PD (ds_pending X) (ds_bi_valid X) 3) (sbF_BV (ds_bi_valid X) 3) 5 ltac:(lia)); lia| intros; apply ROOM3; lia]|].
  intros ms3 (c6 & c7 & c10 & c11 & c13 & c14 & c28 & c29 & wbb3 & m3 & -> & MU3 & WM3 & MI3 & EM3 & HBB3). clear EM2 HBB2.

  eapply evt_cut; [eapply (tfb_d4A RT AF Σ L LAY0 INs INb X last mb _ _ _ _ wbb3 m);
    [exact EM3| exact HBB3| exact MI3| exact MU3| exact WM3| exact AM| lia| lia| exact Rmb| apply sbF_BV_range; [apply sbF_BV_range; [apply sbF_BV_range; lia| lia]| lia]| pose proof (sbF_PD_range (ds_pending X) (ds_bi_valid X) 3 (proj1 RPD)) as Q1; pose proof (sbF_PD_range (sbF_PD (ds_pending X) (ds_bi_valid X) 3) (sbF_BV (ds_bi_valid X) 3) 5 ltac:(lia)) as Q2; pose proof (sbF_PD_range (sbF_PD (sbF_PD (ds_pending X) (ds_bi_valid X) 3) (sbF_BV (ds_bi_valid X) 3) 5) (sbF_BV (sbF_BV (ds_bi_valid X) 3) 5) 5 ltac:(lia)); lia| intros; apply ROOM4; lia]|].
  intros ms4 (d6 & d7 & d10 & d11 & d13 & d14 & d28 & d29 & wbb4 & m4 & -> & MU4 & WM4 & MI4 & EM4 & HBB4). clear EM3 HBB3.
  rewrite (sbF_PB_eqm _ _ _ _ (mb - 3) (mb + 65533) 4) in EM4 by (replace (mb + 65533) with (mb - 3 + 1 * 2^16) by lia; apply Z.mod_add; lia).
  rewrite (sbF_BB_eqm _ _ (mb - 3) (mb + 65533) 4) in HBB4 by (replace (mb + 65533) with (mb - 3 + 1 * 2^16) by lia; apply Z.mod_add; lia).

  lazymatch type of EM4 with EM _ _ _ _ _ _ _ ?pd _ (wz ?bv) =>
    assert (RBV4 : 0 <= bv <= 16) by (repeat (apply sbF_BV_range; [|lia]); lia);
    assert (RPD4 : 0 <= pd) by
     (pose proof (sbF_PD_range (ds_pending X) (ds_bi_valid X) 3 (proj1 RPD)) as Q1;
      pose proof (sbF_PD_range (sbF_PD (ds_pending X) (ds_bi_valid X) 3) (sbF_BV (ds_bi_valid X) 3) 5 ltac:(lia)) as Q2;
      pose proof (sbF_PD_range (sbF_PD (sbF_PD (ds_pending X) (ds_bi_valid X) 3) (sbF_BV (ds_bi_valid X) 3) 5) (sbF_BV (sbF_BV (ds_bi_valid X) 3) 5) 5 ltac:(lia)) as Q3;
      pose proof (sbF_PD_range (sbF_PD (sbF_PD (sbF_PD (ds_pending X) (ds_bi_valid X) 3) (sbF_BV (ds_bi_valid X) 3) 5) (sbF_BV (sbF_BV (ds_bi_valid X) 3) 5) 5) (sbF_BV (sbF_BV (sbF_BV (ds_bi_valid X) 3) 5) 5) 4 ltac:(lia)); lia)
  end.
  apply (tfb_bloA_init L LAY0).
  destruct (Z.to_nat (mb + 1)) as [|k] eqn:Ek; [lia|].
  set (R11 := sbs_run X (RefFlushBlk12.hd_calls last X mb)).
  assert (E11 : R11 = sbs_run (upd4 X (ds_pending_buf X) (ds_pending X) (ds_bi_buf X) (ds_bi_valid X)) (RefFlushBlk12.hd_calls last X mb)) by (rewrite upd4_self; reflexivity).
  unfold RefFlushBlk12.hd_calls in E11. rewrite 4 sbs_run_cons_flat in E11. rewrite ?Ek in E11.
  assert (RDB : ct_readable (Wem L lbG) m (dl_As L + 2748) (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39).
  { eapply ct_readable_rw; [exact Gbt| lia| lia| cbn [disjoint_from]; lia]. }
  replace (mb + 1) with (Z.of_nat (S k)) by lia.
  eapply evt_cut; [eapply (tfb_bloA_loop RT AF Σ L LAY0 INs INb k X (ds_bl_tree_fc X) (ds_bl_tree_dl X) last (ds_l_max_code X) (ds_d_max_code X) 0 R11 m _ _ _ _ wbb4);
    [reflexivity| exact EM4| exact HBB4| exact MI4| exact MU4| exact WM4| exact AM| exact RDB| lia| lia| exact RBn| exact RBV4| exact RPD4| rewrite ?Ek in HSB; exact HSB| exact E11]|].
  intros ms5 (e1 & e15 & e26 & e27 & r' & wbb5 & PB5 & PD5 & BB5 & BV5 & m5 & -> & MU5 & WM5 & MI5 & EM5 & HBB5 & ER5 & RBV5 & RPD5). clear EM4 HBB4.

  destruct (EM_to_groups _ _ _ _ _ _ _ _ _ EM5 (le2_wz_mod _ _ HBB5) eq_refl) as (HA & HD & HP). pose proof (proj2 (proj2 (proj2 EM5))) as LPB5.
  clear GA GD Gpend. tr_groupsAGs MU5.
  assert (E8 : trees8 R11 = trees8 X) by (subst R11; apply trees8_sbs_run).
  destruct (RefFlushBlk12.trees8_facts X R11 E8) as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8).
  assert (ST11 : DSTAGs haG asegs m5 L R11 wsG hsG lbG).
  { rewrite ER5. cb_closeA HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS LAY0.
    destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]. constructor; unfold upd4; dsred; first [assumption| exact LPB5| lia| solve [geo_facts; lia]]. }
  clear HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead.
  assert (BI11 : BINV (4 * lbG) R11) by (subst R11; apply sbs_BINV; [exact BI| exact HSB0]).
  pose proof (AM m5 MU5 WM5) as HA5.
  assert (STK5 : stk asegs m5 lo (bv_unsigned (r_sp r) + -112)) by exact (stk_wmono' m m5 _ _ (deg_stk _ _ _ _ _ _ _ _ _ ENV) WM5).
  unfold bloR. zstep. zstep. zstep. zstep.

  eapply evt_cut; [eapply (send_tree_specA RT AF Σ L R11 TL (ds_l_max_code X) lo)|].
  1:{ exact ST11. } 1:{ exact MI5. } 1:{ exact (af_client_consts RT AF Σ m5 HA5). } 1:{ exact HA5. } 1:{ exact (deg_low _ _ _ _ _ _ _ _ _ ENV). } 1:{ exact LV'. }
  1:{ rewrite EU. exact STK5. } 1:{ rewrite EU. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ lia. } 1:{ cbn [tsize]. lia. }
  1:{ rewrite T5. exact RBf. } 1:{ intros i Hi. unfold Len. cbn [tree_dl]. rewrite T2. apply RLl. lia. } 1:{ intros i Hi. cbn [tree_dl]. rewrite T2. apply RLn. cbn [tsize] in Hi. lia. }
  1:{ exact BI11. } 1:{ exact STS1. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  intros ms6 (f0 & f1 & f2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & f3 & f4 & f5 & f6 & m6 & -> & MU6 & WM6 & MI6 & STK6 & ST12).
  rewrite (ret_pc_even TFB_RT1) by (unfold TFB_RT1; lia). unfold TFB_RT1. rewrite EU in MU6, STK6.
  set (R12 := send_tree R11 TL (ds_l_max_code X)) in *.
  assert (E8b : trees8 R12 = trees8 X) by (subst R12; rewrite trees8_send_tree; exact E8).
  destruct (RefFlushBlk12.trees8_facts X R12 E8b) as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8).
  assert (BI12 : BINV (4 * lbG) R12) by (subst R12; apply P.Z_tr_fbpure.send_tree_BINV; [exact BI11| exact STS1]).
  assert (AM6 : ART RT Σ m6).
  { apply (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m6); [| exact (wmono_trans _ _ _ _ WM5 WM6)].
    eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB MU5)| exact (munch_weaken _ _ _ _ SUB2 MU6)]. }
  zstep. zstep. zstep. zstep. zstep.

  eapply evt_cut; [eapply (send_tree_specA RT AF Σ L R12 TD (ds_d_max_code X) lo)|].
  1:{ exact ST12. } 1:{ exact MI6. } 1:{ exact (af_client_consts RT AF Σ m6 AM6). } 1:{ exact AM6. } 1:{ exact (deg_low _ _ _ _ _ _ _ _ _ ENV). } 1:{ exact LV'. }
  1:{ rewrite EU. exact STK6. } 1:{ rewrite EU. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ lia. } 1:{ cbn [tsize]. lia. }
  1:{ rewrite U5. exact RBf. } 1:{ intros i Hi. unfold Len. cbn [tree_dl]. rewrite U4. apply RDl. lia. } 1:{ intros i Hi. cbn [tree_dl]. rewrite U4. apply RDn. cbn [tsize] in Hi. lia. }
  1:{ exact BI12. } 1:{ exact STS2. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  intros ms7 (h0' & h1' & h2' & i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & h3' & h4' & h5' & h6' & m7 & -> & MU7 & WM7 & MI7 & STK7 & ST13).
  rewrite (ret_pc_even TFB_RT2) by (unfold TFB_RT2; lia). unfold TFB_RT2. rewrite EU in MU7, STK7.
  set (R13 := send_tree R12 TD (ds_d_max_code X)) in *.
  assert (E8c : trees8 R13 = trees8 X) by (subst R13; rewrite trees8_send_tree; exact E8b).
  destruct (RefFlushBlk12.trees8_facts X R13 E8c) as (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8).
  assert (AM7 : ART RT Σ m7).
  { apply (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m7); [| exact (wmono_trans _ _ _ _ WM5 (wmono_trans _ _ _ _ WM6 WM7))].
    eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB MU5)| eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB2 MU6)| exact (munch_weaken _ _ _ _ SUB2 MU7)]]. }
  zstep. zstep. zstep. zstep.

  pose proof ST13 as ST13'. destruct ST13' as [_ _ _ _ Glt3 Gdt3 Gbt3 _ _ _ _ _ _ _ _ _].
  assert (ORs : shz_or RT Σ (dl_As L) 5968) by (apply (shz_or_live RT AF Σ); [intros mm _; exact INs| lia| reflexivity]).
  eapply evt_cut; [eapply (compress_block_specA RT AF Σ L R13 (ds_dyn_ltree_fc R13) (ds_dyn_ltree_dl R13) (ds_dyn_dtree_fc R13) (ds_dyn_dtree_dl R13)
                             (dl_As L + 212) (dl_As L + 2504) (dl_As L) 5968 (dl_As L) 5968 lo)|].
  1:{ exact ST13. } 1:{ exact MI7. } 1:{ exact (af_client_consts RT AF Σ m7 AM7). } 1:{ exact AM7. } 1:{ exact (deg_low _ _ _ _ _ _ _ _ _ ENV). } 1:{ exact LV'. }
  1:{ rewrite EU. exact STK7. } 1:{ rewrite EU. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ eapply ct_readable_n; [eapply (tree_readable _ m7 L R13 TL); [exact Glt3| exact Gdt3| exact Gbt3| cbn [disjoint_from]; rewrite ?EU; lia]| cbn [tsize]; lia]. }
  1:{ eapply ct_readable_n; [eapply (tree_readable _ m7 L R13 TD); [exact Glt3| exact Gdt3| exact Gbt3| cbn [disjoint_from]; rewrite ?EU; lia]| cbn [tsize]; lia]. }
  1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ Z.div_mod_to_equations; lia. } 1:{ Z.div_mod_to_equations; lia. }
  1:{ exact ORs. } 1:{ lia. } 1:{ lia. } 1:{ exact ORs. } 1:{ lia. } 1:{ lia. }
  1:{ rewrite V1. exact RLf. } 1:{ rewrite V3. exact RDf. }
  1:{ rewrite V1, V2, V3, V4. exact CBOK. }
  1:{ subst R13 R12 R11. rewrite !(k_send_tree _ _ _ keeps_lit_bufsize eq_refl), (k_sbs_run _ _ _ keeps_lit_bufsize eq_refl). lia. }
  1:{ subst R13 R12 R11. rewrite !(k_send_tree _ _ _ keeps_sym_next eq_refl), (k_sbs_run _ _ _ keeps_sym_next eq_refl). lia. }
  1:{ subst R13 R12 R11. rewrite !(k_send_tree _ _ _ keeps_sym_next eq_refl), (k_sbs_run _ _ _ keeps_sym_next eq_refl). lia. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  intros ms8 (j0 & j1 & j2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & j3 & j4 & j5 & j6 & m8 & -> & MU8 & WM8 & MI8 & STK8 & STY).
  rewrite (ret_pc_even TFB_RC2) by (unfold TFB_RC2; lia). unfold TFB_RC2. rewrite EU in MU8, STK8.
  zstep. zstep.

  assert (EY' : Y = compress_block R13 (ds_dyn_ltree_fc R13) (ds_dyn_ltree_dl R13) (ds_dyn_dtree_fc R13) (ds_dyn_dtree_dl R13)).
  { rewrite EY. subst R13 R12 R11. exact (RefFlushBlk13.tfb_emit_1 buf len last X mb Rmb). }
  rewrite <- EY' in STY. unfold TFB_RI3 in K. eapply K.
  apply (tinvA_silent RT Σ0 L buf len last lo r me AF CTX Σ c X j m m8 Y j TI0).
  - eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB MU5)|]. eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB2 MU6)|].
    eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB2 MU7)| exact (munch_weaken _ _ _ _ SUB2 MU8)].
  - exact (wmono_trans _ _ _ _ WM5 (wmono_trans _ _ _ _ WM6 (wmono_trans _ _ _ _ WM7 WM8))).
  - exact MI8.
  - exact STK8.
  - split; [| exact STY]. rewrite EY', (k_compress_block _ _ _ keeps_strm eq_refl). subst R13 R12 R11.
    rewrite !(k_send_tree _ _ _ keeps_strm eq_refl), (k_sbs_run _ _ _ keeps_strm eq_refl).
    eapply dzs_munch; [eapply dzs_munch; [eapply dzs_munch; [exact DZ| exact MU6| cbn [disjoint_from]; lia]| exact MU7| cbn [disjoint_from]; lia]| exact MU8| cbn [disjoint_from]; lia].
  - eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact FR| exact MU5| exact WM5| cbn [cells_size csize Nat.add disjoint_from]; lia]
      | exact MU6| exact WM6| cbn [cells_size csize Nat.add disjoint_from]; lia]| exact MU7| exact WM7| cbn [cells_size csize Nat.add disjoint_from]; lia]| exact MU8| exact WM8| cbn [cells_size csize Nat.add disjoint_from]; lia].
Qed.
End STAGE.
