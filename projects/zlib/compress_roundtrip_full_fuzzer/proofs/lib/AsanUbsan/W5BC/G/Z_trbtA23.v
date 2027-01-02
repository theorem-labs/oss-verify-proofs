(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                   , combined (B) 1.4 DEV prep (                         +                        ) of        's
   d5 stage copy: the build_tree bD_cells family's 1.4 model edits, as my ASan        twin: deflate_state 5968,
   dsD tail with bi_used h3 + pad and slid h4 + pad, five junk lists h0 .. h4. Hand items follow the build. *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA23.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA23.v from live:BOBb/Z_trbtA23.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.TreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.BuildTreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefBuildTree1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.GenCodesModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA_mid.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA22.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)

































Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Section BTP.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM1 : stack_malloc_contractV RT 1.

Local Ltac ul := unfold ZA_BT_STACK in *; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Lemma dsB_cells_splitA : forall L s h1 h2 h3,
  dsB_cells haG L s h1 h2 h3
  = [C8 (wz (dl_As L + 212)); C4 (wz (ds_l_max_code s)); CB 4 h1; C8 (wz (di_sl haG))]
    ++ [C8 (wz (dl_As L + 2504)); C4 (wz (ds_d_max_code s)); CB 4 h2; C8 (wz (di_sd haG))]
    ++ [C8 (wz (dl_As L + 2748)); C4 (wz (ds_bl_max_code s)); CB 4 h3; C8 (wz (di_sbl haG))].
Proof. intros. reflexivity. Qed.

Ltac agc AG IN Bs LOW LOR := apply AG; [intros x Hx; split; [right; right; left; apply (in_live_of _ _ _ _ IN); lia| cbn [outside]; unfold ZA_BT_STACK, RT_STACK, STACK_WIN in *; lia]| lia| lia].

Theorem build_tree_proofA : build_tree_cpsA RT.
Proof using AF SM1.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L wsG hsG lbG s t lo FDO MST ETP EA0 EA1 ST ENV LOR CRED SAFE.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY ?GEOd ?SZd]; geo_facts.
  destruct GB as (h1 & h2 & h3 & GB). destruct GD as (g0 & g1 & g2 & g3 & g4 & GD).
  rewrite dsB_cells_splitA in GB.
  destruct (proj1 (W5B.A.Zh_kit.rw_cells_app _ _ _ _) GB) as [GBl GB23]. destruct (proj1 (W5B.A.Zh_kit.rw_cells_app _ _
    _ _) GB23) as [GBd GBb]. clear GB GB23.
  cbn [cells_size csize Nat.add] in GBd, GBb. change (Z.of_nat 24) with 24 in GBd, GBb.
  replace (dl_As L + 2904 + 24 + 24) with (dl_As L + 2952) in GBb by lia. replace (dl_As L + 2904 + 24) with (dl_As L + 2928) in GBd by lia.
  unfold dsC, dsC_cells in GC. change (dsD_cells L s g0 g1 g2 g3 g4) with (bD_cells L s (ds_opt_len s) (ds_static_len s) g0 g1 g2 g3 g4) in GD.
  unfold dblc, u16arr in Gblc. unfold dheap in Gheap. unfold ddep in Gdep.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm].
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LV; left; reflexivity).
  assert (INh : In (dl_Ah L, 2 * hsG) (rt_live RT Σ)) by (apply LV; right; left; reflexivity).
  assert (INp : In (dl_Ap L, 2 * wsG) (rt_live RT Σ)) by (apply LV; do 2 right; left; reflexivity).
  assert (INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ)) by (apply LV; do 3 right; left; reflexivity).
  pose proof (lag_sw _ _ _ _ _ LAY) as SEPw. pose proof (lag_sp _ _ _ _ _ LAY) as SEPp. pose proof (lag_sh _ _ _ _ _ LAY) as SEPh. pose proof (lag_sb _ _ _ _ _ LAY) as SEPb.
  unfold apart in SEPw, SEPp, SEPh, SEPb.
  pose proof (bv_unsigned_in_range 64 sp) as USPR. unfold bv_modulus in USPR. change (2 ^ Z.of_N 64) with (2^64) in USPR.
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  pose proof (af_live_range RT AF Σ m _ _ HA INw) as (_ & Bw & _). pose proof (af_live_range RT AF Σ m _ _ HA INp) as (_ & Bp & _).
  pose proof (af_live_range RT AF Σ m _ _ HA INh) as (_ & Bh & _). pose proof (af_live_range RT AF Σ m _ _ HA INb) as (_ & Bb & _).
  destruct t.
  -
    unfold dlt, u16arr in Glt.
    eapply (cps_conseq bosegs).
    { eapply (bt_bodyA RT AF SM1 Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s TL lo h1 g0 g1 g2 g3 g4
                FDO MST ETP EA0 EA1); cbn [toff tsize bt_desc tree_fc tree_dl max_code SDA_A].
      1:{ exact Glt. } 1:{ exact Gheap. } 1:{ exact Gdep. } 1:{ exact GC. } 1:{ exact GD. } 1:{ exact GBl. } 1:{ exact Gblc. }
      1:{ exact (lnag_ltf _ LENS). } 1:{ exact (lnag_ltd _ LENS). } 1:{ exact (lnag_heap _ LENS). } 1:{ exact (lnag_dep _ LENS). } 1:{ exact (lnag_blc _ LENS). }
      1:{ exact ENV. } 1:{ exact LAY. } 1:{ exact LOR. } 1:{ exact CRED. } exact SAFE. }
    { intros cx Hx; exact Hx. }
    intros c' (Σ' & HQ & SAME). exists Σ'. split; [| exact SAME].
    eapply ASTA_conseq; [exact HQ|]. cbn [toff tsize bt_desc SDA_A]. intros ms (v & m' & RSm & AFT & PRES & LIB' & BP). exists v, m'.
    split; [exact RSm|]. split; [exact AFT|]. split.
    { intros a Ha Ho. apply (PRES a Ha). cbn [outside] in Ho |- *. lia. }
    destruct BP as (FC' & DL' & HP' & DP' & BC' & HL' & HM' & OL' & SL' & mc' & hh' & k0 & k1 & k2 & k3 & k4 & ARR' & HPA' & DPA' & GC' & GD' & Gdsc' & BLC' & EBT & LFC' & LDL' & LHP' & LDP' & LBC').
    assert (AG : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x
                                     /\ outside [(lo, bv_unsigned sp); (dl_As L + 212, dl_As L + 212 + 4 * 573); (dl_As L + 2904 + 8, dl_As L + 2904 + 12); (dl_As L + 2976, dl_As L + 5968)] x) ->
                 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m m').
    { intros lo' hi' H Hl Hh. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x
               /\ outside [(lo, bv_unsigned sp); (dl_As L + 212, dl_As L + 212 + 4 * 573); (dl_As L + 2904 + 8, dl_As L + 2904 + 12); (dl_As L + 2976, dl_As L + 5968)] x) m m');
        [intros a [Ha Ho]; exact (PRES a Ha Ho)| exact Hl| exact Hh| exact H]. }
    rewrite EBT. constructor.
    + apply (dsA_agree bosegs m m' L s GA). agc AG INs Bs LOW LOR.
    + exists hh', h2, h3. rewrite dsB_cells_splitA. cbn -[Z.add rw_cells app wz].
      apply (proj2 (W5B.A.Zh_kit.rw_cells_app m' _ _ _)). split; [exact Gdsc'|]. cbn [cells_size csize Nat.add]. replace
        (dl_As L + 2904 + Z.of_nat 24) with (dl_As L + 2928) by lia.
      apply (proj2 (W5B.A.Zh_kit.rw_cells_app m' _ _ _)). split; [apply (rw_cells_agree_nw bosegs m m' _ _ GBd); intros
        a Ha; apply PRES; [right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha;
        lia| cbn [outside cells_size csize Nat.add] in Ha |- *; unfold ZA_BT_STACK, RT_STACK, STACK_WIN in *; lia]|].
        cbn [cells_size csize Nat.add]. replace (dl_As L + 2928 + Z.of_nat 24) with (dl_As L + 2952) by lia.
      apply (rw_cells_agree_nw bosegs m m' _ _ GBb); intros a Ha; apply PRES; [right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha; lia| cbn [outside cells_size csize Nat.add] in Ha |- *; unfold ZA_BT_STACK, RT_STACK, STACK_WIN in *; lia].
    + exact GC'.
    + exists k0, k1, k2, k3, k4. exact GD'.
    + exact ARR'.
    + apply (ddt_agree bosegs m m' L s Gdt); agc AG INs Bs LOW LOR.
    + apply (dbt_agree bosegs m m' L s Gbt); agc AG INs Bs LOW LOR.
    + exact BLC'.
    + exact HPA'.
    + exact DPA'.
    + apply (dwinGs_agree bosegs m m' L s Gwin); [agc AG INw Bs LOW LOR| first [lia | geo_facts; lia]].
    + apply (dprevGs_agree bosegs m m' L s Gprev); [agc AG INp Bs LOW LOR| first [lia | geo_facts; lia]].
    + apply (dheadGs_agree bosegs m m' L s Ghead); [agc AG INh Bs LOW LOR| first [lia | geo_facts; lia]].
    + apply (dpendGs_agree bosegs m m' L s Gpend); [agc AG INb Bs LOW LOR| first [lia | geo_facts; lia]].
    + destruct LENS; constructor; cbn -[arr_len Z.add]; assumption.
    + exact LAY.
    + assumption.
    + assumption.
  -
    unfold ddt, u16arr in Gdt.
    eapply (cps_conseq bosegs).
    { eapply (bt_bodyA RT AF SM1 Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s TD lo h2 g0 g1 g2 g3 g4
                FDO MST ETP EA0 EA1); cbn [toff tsize bt_desc tree_fc tree_dl max_code SDA_A].
      1:{ exact Gdt. } 1:{ exact Gheap. } 1:{ exact Gdep. } 1:{ exact GC. } 1:{ exact GD. } 1:{ exact GBd. } 1:{ exact Gblc. }
      1:{ exact (lnag_dtf _ LENS). } 1:{ exact (lnag_dtd _ LENS). } 1:{ exact (lnag_heap _ LENS). } 1:{ exact (lnag_dep _ LENS). } 1:{ exact (lnag_blc _ LENS). }
      1:{ exact ENV. } 1:{ exact LAY. } 1:{ exact LOR. } 1:{ exact CRED. } exact SAFE. }
    { intros cx Hx; exact Hx. }
    intros c' (Σ' & HQ & SAME). exists Σ'. split; [| exact SAME].
    eapply ASTA_conseq; [exact HQ|]. cbn [toff tsize bt_desc SDA_A]. intros ms (v & m' & RSm & AFT & PRES & LIB' & BP). exists v, m'.
    split; [exact RSm|]. split; [exact AFT|]. split.
    { intros a Ha Ho. apply (PRES a Ha). cbn [outside] in Ho |- *. lia. }
    destruct BP as (FC' & DL' & HP' & DP' & BC' & HL' & HM' & OL' & SL' & mc' & hh' & k0 & k1 & k2 & k3 & k4 & ARR' & HPA' & DPA' & GC' & GD' & Gdsc' & BLC' & EBT & LFC' & LDL' & LHP' & LDP' & LBC').
    assert (AG : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x
                                     /\ outside [(lo, bv_unsigned sp); (dl_As L + 2504, dl_As L + 2504 + 4 * 61); (dl_As L + 2928 + 8, dl_As L + 2928 + 12); (dl_As L + 2976, dl_As L + 5968)] x) ->
                 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m m').
    { intros lo' hi' H Hl Hh. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x
               /\ outside [(lo, bv_unsigned sp); (dl_As L + 2504, dl_As L + 2504 + 4 * 61); (dl_As L + 2928 + 8, dl_As L + 2928 + 12); (dl_As L + 2976, dl_As L + 5968)] x) m m');
        [intros a [Ha Ho]; exact (PRES a Ha Ho)| exact Hl| exact Hh| exact H]. }
    rewrite EBT. constructor.
    + apply (dsA_agree bosegs m m' L s GA). agc AG INs Bs LOW LOR.
    + exists h1, hh', h3. rewrite dsB_cells_splitA. cbn -[Z.add rw_cells app wz].
      apply (proj2 (W5B.A.Zh_kit.rw_cells_app m' _ _ _)). split; [apply (rw_cells_agree_nw bosegs m m' _ _ GBl); intros
        a Ha; apply PRES; [right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha;
        lia| cbn [outside cells_size csize Nat.add] in Ha |- *; unfold ZA_BT_STACK, RT_STACK, STACK_WIN in *; lia]|].
        cbn [cells_size csize Nat.add]. replace (dl_As L + 2904 + Z.of_nat 24) with (dl_As L + 2928) by lia.
      apply (proj2 (W5B.A.Zh_kit.rw_cells_app m' _ _ _)). split; [exact Gdsc'|]. cbn [cells_size csize Nat.add]. replace
        (dl_As L + 2928 + Z.of_nat 24) with (dl_As L + 2952) by lia.
      apply (rw_cells_agree_nw bosegs m m' _ _ GBb); intros a Ha; apply PRES; [right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha; lia| cbn [outside cells_size csize Nat.add] in Ha |- *; unfold ZA_BT_STACK, RT_STACK, STACK_WIN in *; lia].
    + exact GC'.
    + exists k0, k1, k2, k3, k4. exact GD'.
    + apply (dlt_agree bosegs m m' L s Glt); agc AG INs Bs LOW LOR.
    + exact ARR'.
    + apply (dbt_agree bosegs m m' L s Gbt); agc AG INs Bs LOW LOR.
    + exact BLC'.
    + exact HPA'.
    + exact DPA'.
    + apply (dwinGs_agree bosegs m m' L s Gwin); [agc AG INw Bs LOW LOR| first [lia | geo_facts; lia]].
    + apply (dprevGs_agree bosegs m m' L s Gprev); [agc AG INp Bs LOW LOR| first [lia | geo_facts; lia]].
    + apply (dheadGs_agree bosegs m m' L s Ghead); [agc AG INh Bs LOW LOR| first [lia | geo_facts; lia]].
    + apply (dpendGs_agree bosegs m m' L s Gpend); [agc AG INb Bs LOW LOR| first [lia | geo_facts; lia]].
    + destruct LENS; constructor; cbn -[arr_len Z.add]; assumption.
    + exact LAY.
    + assumption.
    + assumption.
  -
    unfold dbt, u16arr in Gbt.
    eapply (cps_conseq bosegs).
    { eapply (bt_bodyA RT AF SM1 Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s TB lo h3 g0 g1 g2 g3 g4
                FDO MST ETP EA0 EA1); cbn [toff tsize bt_desc tree_fc tree_dl max_code SDA_A].
      1:{ exact Gbt. } 1:{ exact Gheap. } 1:{ exact Gdep. } 1:{ exact GC. } 1:{ exact GD. } 1:{ exact GBb. } 1:{ exact Gblc. }
      1:{ exact (lnag_btf _ LENS). } 1:{ exact (lnag_btd _ LENS). } 1:{ exact (lnag_heap _ LENS). } 1:{ exact (lnag_dep _ LENS). } 1:{ exact (lnag_blc _ LENS). }
      1:{ exact ENV. } 1:{ exact LAY. } 1:{ exact LOR. } 1:{ exact CRED. } exact SAFE. }
    { intros cx Hx; exact Hx. }
    intros c' (Σ' & HQ & SAME). exists Σ'. split; [| exact SAME].
    eapply ASTA_conseq; [exact HQ|]. cbn [toff tsize bt_desc SDA_A]. intros ms (v & m' & RSm & AFT & PRES & LIB' & BP). exists v, m'.
    split; [exact RSm|]. split; [exact AFT|]. split.
    { intros a Ha Ho. apply (PRES a Ha). cbn [outside] in Ho |- *. lia. }
    destruct BP as (FC' & DL' & HP' & DP' & BC' & HL' & HM' & OL' & SL' & mc' & hh' & k0 & k1 & k2 & k3 & k4 & ARR' & HPA' & DPA' & GC' & GD' & Gdsc' & BLC' & EBT & LFC' & LDL' & LHP' & LDP' & LBC').
    assert (AG : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x
                                     /\ outside [(lo, bv_unsigned sp); (dl_As L + 2748, dl_As L + 2748 + 4 * 39); (dl_As L + 2952 + 8, dl_As L + 2952 + 12); (dl_As L + 2976, dl_As L + 5968)] x) ->
                 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m m').
    { intros lo' hi' H Hl Hh. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x
               /\ outside [(lo, bv_unsigned sp); (dl_As L + 2748, dl_As L + 2748 + 4 * 39); (dl_As L + 2952 + 8, dl_As L + 2952 + 12); (dl_As L + 2976, dl_As L + 5968)] x) m m');
        [intros a [Ha Ho]; exact (PRES a Ha Ho)| exact Hl| exact Hh| exact H]. }
    rewrite EBT. constructor.
    + apply (dsA_agree bosegs m m' L s GA). agc AG INs Bs LOW LOR.
    + exists h1, h2, hh'. rewrite dsB_cells_splitA. cbn -[Z.add rw_cells app wz].
      apply (proj2 (W5B.A.Zh_kit.rw_cells_app m' _ _ _)). split; [apply (rw_cells_agree_nw bosegs m m' _ _ GBl); intros
        a Ha; apply PRES; [right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha;
        lia| cbn [outside cells_size csize Nat.add] in Ha |- *; unfold ZA_BT_STACK, RT_STACK, STACK_WIN in *; lia]|].
        cbn [cells_size csize Nat.add]. replace (dl_As L + 2904 + Z.of_nat 24) with (dl_As L + 2928) by lia.
      apply (proj2 (W5B.A.Zh_kit.rw_cells_app m' _ _ _)). split; [apply (rw_cells_agree_nw bosegs m m' _ _ GBd); intros
        a Ha; apply PRES; [right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha;
        lia| cbn [outside cells_size csize Nat.add] in Ha |- *; unfold ZA_BT_STACK, RT_STACK, STACK_WIN in *; lia]|].
        cbn [cells_size csize Nat.add]. replace (dl_As L + 2928 + Z.of_nat 24) with (dl_As L + 2952) by lia.
      exact Gdsc'.
    + exact GC'.
    + exists k0, k1, k2, k3, k4. exact GD'.
    + apply (dlt_agree bosegs m m' L s Glt); agc AG INs Bs LOW LOR.
    + apply (ddt_agree bosegs m m' L s Gdt); agc AG INs Bs LOW LOR.
    + exact ARR'.
    + exact BLC'.
    + exact HPA'.
    + exact DPA'.
    + apply (dwinGs_agree bosegs m m' L s Gwin); [agc AG INw Bs LOW LOR| first [lia | geo_facts; lia]].
    + apply (dprevGs_agree bosegs m m' L s Gprev); [agc AG INp Bs LOW LOR| first [lia | geo_facts; lia]].
    + apply (dheadGs_agree bosegs m m' L s Ghead); [agc AG INh Bs LOW LOR| first [lia | geo_facts; lia]].
    + apply (dpendGs_agree bosegs m m' L s Gpend); [agc AG INb Bs LOW LOR| first [lia | geo_facts; lia]].
    + destruct LENS; constructor; cbn -[arr_len Z.add]; assumption.
    + exact LAY.
    + assumption.
    + assumption.
Qed.
End BTP.
