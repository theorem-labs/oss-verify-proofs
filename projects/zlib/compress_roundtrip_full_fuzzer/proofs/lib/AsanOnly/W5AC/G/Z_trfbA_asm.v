(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 _tr_flush_block 1.4: registers permuted in the BT / IB / TSB applies (                       , heads BT:2,IB:2,TSB:2) and in the TK_FIN free-register list of exit_postA; source md5                                  (a16 view w14a18prw) *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trfbA_asm.v md5                                  *)
(* w5a-carry (            ): A/Z_trfbA_asm.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_tr_fb10 Asan.P.Z_tr_fb11
  Asan.P.Z_tr_fb8 Core.P.Z_tr_fbpure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.TreeModel
  ubsan_halts.Z.GenBitlenModel ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.RefFlushBlk12 ubsan_halts.Z.RefFlushBlk13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trinitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA23.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA10.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation tfb_SL := P.Z_tr_fb8.tfb_SL.
Notation tfb_OL := P.Z_tr_fb8.tfb_OL.
Notation hi_body := P.Z_tr_fb10.hi_body.

Definition ZA_TSB_STACK : Z := 32 + RT_STACK.

Section ASM.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Definition tr_stored_block_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (buf : option Z) (len last lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> tp = wz TP_A ->
  a0 = wz (dl_As L) -> a1 = wz (buf_ptrA L buf) -> a2 = wz len -> a3 = wz last ->
  DSTAGs haG asegs m L s wsG hsG lbG -> denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_TSB_STACK <=
    bv_unsigned sp ->
  BINV (4 * lbG) s -> ds_pending (tr_stored_block s buf len last) <= 4 * lbG -> (len <> 0 -> buf <> None) ->
  fb_buf_okG wsG buf len -> 0 <= len < 2^64 -> 0 <= last <= 1 ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_TR_STORED_BLOCK m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
            [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG))] 0 m
            (fun _ m' => DSTAGs haG asegs m' L (tr_stored_block s buf len last) wsG hsG lbG)).

Hypothesis AF : art_facts RT.
Hypothesis SM1 : stack_malloc_contractV RT 1.
Hypothesis MSET : memset_icontractV RT e_asan_memset.
Hypothesis TSB : tr_stored_block_cpsA.
Let BT : build_tree_cpsA RT := build_tree_proofA RT AF SM1 MSET.
Let IB : init_block_cpsA RT := init_block_proofA RT AF MSET.

Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : tfb_ctxA RT Σ0 L wsG hsG lbG buf len last lo r me.
Variable POST : config -> Prop.
Let TI := TINVA RT Σ0 L wsG hsG lbG lo r me.
Local Notation spw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -112)).

Definition CK (Σ : rts RT) : machine_state -> Prop := fun ms => cps asegs (ASTA RT Σ PMc (eq ms)) POST.

Lemma CK_evt : forall Σ ms, evt asegs (CK Σ) ms -> CK Σ ms.
Proof. intros Σ ms W. unfold CK. exact (cps_of_evtK RT AF Σ PMc POST ms MST W). Qed.

Local Ltac ctx0 := pose proof CTX as [LO SP16 TOP LOS LAY BEL LOW SP0 LV FRM FRS CR TP BOK RL RLA];
                   unfold ZA_TRFB_STACK, RT_STACK in LO; unfold ZA_TRFB_COST in CR; unfold USTACK_TOP in TOP.

Lemma dzs_pres : forall Σ c (m m' : mem) X Wc j,
  TI Σ c X j m -> rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -112) Wc m m' ->
  (forall x, dl_S L <= x < dl_S L + 112 -> outside Wc x) -> dzs haG asegs m' L (ds_strm X).
Proof using CTX.
  intros Σ c m m' X Wc j (DR & _ & ENV & _ & _ & ZS) PR HW. ctx0.
  destruct ZS as (LVe & FRe & _). pose proof FRM as HOME. pose proof (dlayAG_ranges haG L _ _ _ LAY) as (_ & _ & _ & _ &
    _ & RS).
  pose proof BEL as B0. below_openAG B0.
  apply (dzs_agree haG asegs m m' L (ds_strm X) (proj1 DR)).
  apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -112) x /\ outside Wc x) m m');
    [intros a (H1 & H2); exact (PR a H1 H2)| lia| lia|].
  intros x Hx. split; [| apply HW; exact Hx]. home_ac.
Qed.

Lemma cut_btA : forall t rret Σ c X,
  0 <= rret < 2^64 -> rret mod 2 = 0 -> c + ZA_BT_COST <= ZA_TRFB_COST -> bt_safe X t ->
  (forall Σ', TK_R RT Σ0 L wsG hsG lbG buf len last lo r me rret Σ' (c + ZA_BT_COST) (CK Σ') (build_tree X t)) ->
  TK_BT RT Σ0 L wsG hsG lbG buf len last lo r me t rret Σ c (CK Σ) X.
Proof using AF SM1 MSET TSB FDO MST CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros t rret Σ c X RR0 RR2 HC BTS K. unfold TK_BT. intros F fc. intros until j. intros m TI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk. ctx0.
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned spw = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
  apply (BT Σ PMc (wz rret) spw (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) (wz (dl_As L)) (wz (dl_As L + bt_desc t)) x12 x13 x14 x15 x16 x17
            (wz last) (wz (dl_As L + 2506)) (wz len) (wz (buf_ptrA L buf)) x22 (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31
            F fc m L wsG hsG lbG X t lo FDO MST TP eq_refl eq_refl).
  - exact (proj2 DR).
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_BT_STACK, RT_STACK. lia.
  - unfold ZA_BT_COST, ZA_TRFB_COST in *. lia.
  - exact BTS.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & DST1) & Hc1'). clear Hc1.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even rret) in Hc1' by lia.
    pose proof BEL as BEL'. below_openAG BEL'. pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & _ & _ & _ & _ & RS).
    assert (TI1 : TI Σ' (c + ZA_BT_COST) (build_tree X t) j m1).
    { apply (tinvA_call RT Σ0 L buf len last lo r me AF CTX Σ Σ' c ZA_BT_COST X j m m1 (build_tree X t) _ TI0 RA ZS' PRES).
      + intros x Hx. unfold tfW in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _).
        refine (conj _ (conj _ I)); [clear - GRw GRh GRl GRwa GRha GRla H1; lia| clear - GRw GRh GRl GRwa GRha GRla H3; lia].
      + intros x Hx. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx LO Bs. repeat split; lia.
      + split; [| exact DST1]. rewrite (k_build_tree _ _ _ keeps_strm).
        apply (dzs_pres Σ c m m1 X _ j TI0 PRES). intros x Hx. cbn [outside]. pose proof (lag_Ss _ _ _ _ _ LAY) as SP. unfold apart in SP. clear - GRw GRh GRl GRwa GRha GRla Hx SP BS LO. repeat split; lia. }
    exact (CK_evt Σ' _ (K Σ' F1 fc1 u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 x22 x25 x26 x27 u3 u4 u5 u6 j m1 TI1) T c1 Hc1' Hk).
Qed.

Lemma cut_ibA : forall rret Σ c X,
  0 <= rret < 2^64 -> rret mod 2 = 0 ->
  (forall Σ', TK_RI RT Σ0 L wsG hsG lbG buf len last lo r me rret Σ' c (CK Σ') (init_block X)) ->
  TK_IB RT Σ0 L wsG hsG lbG buf len last lo r me rret Σ c (CK Σ) X.
Proof using AF SM1 MSET TSB FDO MST CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros rret Σ c X RR0 RR2 K. unfold TK_IB. intros F fc. intros until j. intros m TI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk. ctx0.
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned spw = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
  apply (IB Σ PMc (wz rret) spw (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) (wz (dl_As L)) x11 x12 x13 x14 x15 x16 x17
            (wz last) x19 x20 x21 (wz (dl_As L + 5940)) (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31
            F fc m L wsG hsG lbG X lo FDO MST eq_refl TP).
  - exact (proj2 DR).
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_TRINIT_STACK, RT_STACK. lia.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & DST1) & Hc1'). clear Hc1.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even rret) in Hc1' by lia.
    pose proof BEL as BEL'. below_openAG BEL'. pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & _ & _ & _ & _ & RS).
    assert (TI1 : TI Σ' c (init_block X) j m1).
    { replace c with (c + 0) by lia.
      apply (tinvA_call RT Σ0 L buf len last lo r me AF CTX Σ Σ' c 0 X j m m1 (init_block X) _ TI0 RA ZS' PRES).
      + intros x Hx. unfold tfW in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _).
        refine (conj _ (conj H3 I)). clear - GRw GRh GRl GRwa GRha GRla H1; lia.
      + intros x Hx. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx LO Bs. repeat split; lia.
      + split; [| exact DST1]. rewrite (k_init_block _ _ _ keeps_strm eq_refl).
        apply (dzs_pres Σ c m m1 X _ j TI0 PRES). intros x Hx. cbn [outside]. pose proof (lag_Ss _ _ _ _ _ LAY) as SP. unfold apart in SP. clear - GRw GRh GRl GRwa GRha GRla Hx SP BS LO. repeat split; lia. }
    exact (CK_evt Σ' _ (K Σ' F1 fc1 u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 x19 x20 x21 x25 x26 x27 u3 u4 u5 u6 j m1 TI1) T c1 Hc1' Hk).
Qed.

Lemma cut_tsbA : forall Σ c X,
  BINV (4 * lbG) X -> ds_pending (tr_stored_block X buf len last) <= 4 * lbG -> (len <> 0 -> buf <> None) ->
  (forall Σ', TK_RS RT Σ0 L wsG hsG lbG buf len last lo r me Σ' c (CK Σ') (tr_stored_block X buf len last)) ->
  TK_TSB RT Σ0 L wsG hsG lbG buf len last lo r me Σ c (CK Σ) X.
Proof using AF SM1 MSET TSB FDO MST CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X BI ROOM NZ K. unfold TK_TSB. intros F fc. intros until j. intros m TI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk. ctx0.
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned spw = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
  apply (TSB Σ PMc (wz TFB_RS) spw (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) (wz (dl_As L)) (wz (buf_ptrA L buf)) (wz len) (wz last) x14 x15 x16 x17
            (wz last) (wz (dl_As L + 2506)) (wz len) (wz (buf_ptrA L buf)) (wz (dl_As L + 5940)) (wz SHB) (wz (dl_As L + 2047)) x25 x26 x27 x28 x29 x30 x31
            F fc m L wsG hsG lbG X buf len last lo FDO MST TP eq_refl eq_refl eq_refl eq_refl).
  - exact (proj2 DR).
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_TSB_STACK, RT_STACK. lia.
  - exact BI.
  - exact ROOM.
  - exact NZ.
  - exact BOK.
  - exact RL.
  - exact RLA.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & DST1) & Hc1'). clear Hc1.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even TFB_RS) in Hc1' by (unfold TFB_RS; lia).
    pose proof BEL as BEL'. below_openAG BEL'. pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & _ & _ & _ & Rb & RS).
    assert (TI1 : TI Σ' c (tr_stored_block X buf len last) j m1).
    { replace c with (c + 0) by lia.
      apply (tinvA_call RT Σ0 L buf len last lo r me AF CTX Σ Σ' c 0 X j m m1 (tr_stored_block X buf len last) _ TI0 RA ZS' PRES).
      + intros x Hx. unfold tfW in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _).
        refine (conj _ (conj H3 (conj H4 I))). clear - GRw GRh GRl GRwa GRha GRla H1; lia.
      + intros x Hx. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx LO Bs Bb. repeat split; lia.
      + split; [| exact DST1]. rewrite (k_tr_stored_block _ _ _ keeps_strm eq_refl).
        apply (dzs_pres Σ c m m1 X _ j TI0 PRES). intros x Hx. cbn [outside].
        pose proof (lag_Ss _ _ _ _ _ LAY) as SP. pose proof (lag_Sb _ _ _ _ _ LAY) as SP2. unfold apart in SP, SP2. clear - GRw GRh GRl GRwa GRha GRla Hx SP SP2 BS LO. repeat split; lia. }
    exact (CK_evt Σ' _ (K Σ' F1 fc1 u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 x25 x26 x27 u3 u4 u5 u6 j m1 TI1) T c1 Hc1' Hk).
Qed.

Local Notation TKDET := (TK_DET RT Σ0 L wsG hsG lbG buf len last lo r me).
Local Notation TKBT := (TK_BT RT Σ0 L wsG hsG lbG buf len last lo r me).
Local Notation TKR := (TK_R RT Σ0 L wsG hsG lbG buf len last lo r me).
Local Notation TKDEC := (TK_DEC RT Σ0 L wsG hsG lbG buf len last lo r me).
Local Notation TKSTA := (TK_STA RT Σ0 L wsG hsG lbG buf len last lo r me).
Local Notation TKDYN := (TK_DYN RT Σ0 L wsG hsG lbG buf len last lo r me).
Local Notation TKTSB := (TK_TSB RT Σ0 L wsG hsG lbG buf len last lo r me).
Local Notation TKRS := (TK_RS RT Σ0 L wsG hsG lbG buf len last lo r me).
Local Notation TKIB := (TK_IB RT Σ0 L wsG hsG lbG buf len last lo r me).
Local Notation TKRI := (TK_RI RT Σ0 L wsG hsG lbG buf len last lo r me).
Local Notation TKFIN := (TK_FIN RT Σ0 L wsG hsG lbG buf len last lo r me).

Let S_DET := tfb_detA RT AF Σ0 L buf len last lo r me CTX.
Let S_B12 := tfb_b12A RT Σ0 L buf len last lo r me CTX.
Let S_SCAN := tfb_scanA RT AF Σ0 L buf len last lo r me CTX.
Let S_MB := tfb_mbA RT AF Σ0 L buf len last lo r me CTX.
Let S_DEC := tfb_decA RT AF Σ0 L buf len last lo r me CTX.
Let S_STA := tfb_staA RT AF Σ0 L buf len last lo r me CTX.
Let S_DYN := tfb_dynA RT AF Σ0 L buf len last lo r me CTX.
Let S_RS := tfb_rsA RT Σ0 L buf len last lo r me CTX.
Let S_RI := tfb_riA RT Σ0 L buf len last lo r me CTX.
Let S_WIND := tfb_windA RT AF Σ0 L buf len last lo r me CTX.

Variable Rfin : deflate_state.
Hypothesis EXIT : forall Σ c, c <= ZA_TRFB_COST -> TKFIN TFB_EPI Σ c (CK Σ) Rfin.

Lemma BINV_init_block : forall P Y, BINV P Y -> BINV P (init_block Y).
Proof. intros P Y H. eapply BINV_bits4; [|exact H]. apply (k_init_block _ _ _ keeps_bits4 eq_refl). Qed.

Lemma asm_fin : forall rret Σ c PRE,
  (rret = TFB_RI1 \/ rret = TFB_RI2 \/ rret = TFB_RI3) -> c <= ZA_TRFB_COST ->
  RefFlushBlk13.post_ok (4 * lbG) last PRE -> Rfin = tfb_fin last PRE ->
  TKIB rret Σ c (CK Σ) PRE.
Proof using AF SM1 MSET TSB FDO MST CTX EXIT GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros rret Σ c PRE HR HC (BIY & ROOMY) ER. ctx0.
  assert (EV : 0 <= rret < 2^64 /\ rret mod 2 = 0) by (destruct HR as [-> |[-> | ->]]; unfold TFB_RI1, TFB_RI2, TFB_RI3; split; try lia; reflexivity).
  apply (cut_ibA rret Σ c PRE (proj1 EV) (proj2 EV)). intros Σ'.
  assert (KW : last <> 0 -> TKFIN TFB_WIND Σ' c (CK Σ') (init_block PRE)).
  { intros NZ. apply S_WIND; [apply BINV_init_block; exact BIY| exact (ROOMY NZ)|].
    replace (bi_windup (init_block PRE)) with Rfin; [apply EXIT; exact HC| rewrite ER; unfold tfb_fin; rewrite (proj2 (Z.eqb_neq _ _) NZ); reflexivity]. }
  assert (KE : last = 0 -> TKFIN TFB_EPI Σ' c (CK Σ') (init_block PRE)).
  { intros ZE. replace (init_block PRE) with Rfin; [apply EXIT; exact HC| rewrite ER; unfold tfb_fin; rewrite (proj2 (Z.eqb_eq _ _) ZE); reflexivity]. }
  exact (S_RI rret Σ' c (CK Σ') (init_block PRE) HR KW KE).
Qed.

Lemma asm_dec : forall Σ c X6 mb SL OL d,
  c <= ZA_TRFB_COST -> 0 <= mb <= 18 -> 0 <= SL < 2^64 -> 0 <= OL < 2^64 -> BINV (4 * lbG) X6 ->
  d = (if (wrap64 (len + 4) <=? OL) && is_some buf then 2 else if SL =? OL then 0 else 1) ->
  match d with 0 => RefFlushBlk13.stat_ok (4 * lbG) last X6 | 1 => RefFlushBlk12.dyn_ok (4 * lbG) last X6 mb | _ => RefFlushBlk13.sto_ok (4 * lbG) X6 buf len last end ->
  RefFlushBlk13.post_ok (4 * lbG) last (tfb_emit d X6 mb buf len last) ->
  Rfin = tfb_fin last (tfb_emit d X6 mb buf len last) ->
  TKDEC Σ c (CK Σ) mb SL OL X6.
Proof using AF SM1 MSET TSB FDO MST CTX EXIT GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X6 mb SL OL d HC Rmb RSL ROL BI6 Ed SAFE POK ER.
  apply (S_DEC Σ c (CK Σ) X6 mb SL OL d Rmb RSL ROL BI6 Ed).
  - intros ->. cbv iota in SAFE. rewrite tfb_emit_2 in POK, ER. destruct SAFE as [ROOM NN].
    apply (cut_tsbA Σ c X6 BI6 ROOM NN). intros Σ'. apply S_RS. apply (asm_fin TFB_RI1 Σ' c _ ltac:(left; reflexivity) HC POK ER).
  - intros ->. cbv iota in SAFE. rewrite tfb_emit_0 in POK, ER.
    apply (S_STA Σ c (CK Σ) X6 _ SAFE BI6 eq_refl). apply (asm_fin TFB_RI2 Σ c _ ltac:(right; left; reflexivity) HC POK ER).
  - intros ->. cbv iota in SAFE.
    apply (S_DYN Σ c (CK Σ) X6 mb _ SAFE BI6 Rmb eq_refl). apply (asm_fin TFB_RI3 Σ c _ ltac:(right; right; reflexivity) HC POK ER).
Qed.

Lemma asm_hi : forall X X0 X1 X2 X3 X4 X5 X6 mb d,
  0 < ds_level X -> - 2^31 <= cs_data_type (ds_strm X) < 2^31 -> (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  X0 = tfb_X0 X -> X1 = build_tree X0 TL -> X2 = build_tree X1 TD -> X3 = scan_tree X2 TL (ds_l_max_code X2) -> X4 = scan_tree X3 TD (ds_d_max_code X3) ->
  X5 = build_tree X4 TB -> mb = tfb_mb X5 -> X6 = tfb_X6 X5 mb -> d = tfb_branch X6 buf len ->
  hi_body (4 * lbG) X0 X1 X2 X3 X4 X5 X6 mb d buf len last -> BINV (4 * lbG) X6 ->
  RefFlushBlk13.post_ok (4 * lbG) last (tfb_emit d X6 mb buf len last) ->
  Rfin = tfb_fin last (tfb_emit d X6 mb buf len last) ->
  TKDET Σ0 0 (CK Σ0) X.
Proof using AF SM1 MSET TSB FDO MST CTX EXIT GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros X X0 X1 X2 X3 X4 X5 X6 mb d Hlev Rdt RF E0 E1 E2 E3 E4 E5 Emb E6 Ed HI BI6 POK ER.
  destruct HI as (BTS0 & BTS1 & Rlm & RLl & RLn & RBf2 & Rdm & RDl & RDn & RBf3 & BTS4 & (RBd & RBn) & Rol & Rsl & Rst & SAFE).
  apply (S_DET Σ0 0 (CK Σ0) X X0 Hlev Rdt RF E0).
  apply (cut_btA TL TFB_R1 Σ0 0 X0); [unfold TFB_R1; lia| reflexivity| unfold ZA_BT_COST, ZA_TRFB_COST; lia| exact BTS0|]. intros Σ1. rewrite <- E1.
  apply S_B12.
  apply (cut_btA TD TFB_R2 Σ1 _ X1); [unfold TFB_R2; lia| reflexivity| unfold ZA_BT_COST, ZA_TRFB_COST; lia| exact BTS1|]. intros Σ2. rewrite <- E2.
  apply (S_SCAN Σ2 _ (CK Σ2) X2 X3 X4 Rlm RLl RLn RBf2 Rdm RDl RDn RBf3 E3 E4).
  apply (cut_btA TB TFB_R3 Σ2 _ X4); [unfold TFB_R3; lia| reflexivity| unfold ZA_BT_COST, ZA_TRFB_COST; lia| exact BTS4|]. intros Σ3. rewrite <- E5.
  apply (S_MB Σ3 _ (CK Σ3) X5 X6 mb RBd RBn Rol Rsl Rst Emb E6).
  apply (asm_dec Σ3 _ X6 mb (tfb_SL X6) (tfb_OL X6) d); [unfold ZA_BT_COST, ZA_TRFB_COST; lia| | apply P.Z_tr_fb10.tfb_SL_range| apply P.Z_tr_fb10.tfb_OL_range| exact BI6
    | rewrite Ed; apply P.Z_tr_fb10.tfb_branch_eq| exact SAFE| exact POK| exact ER].
  rewrite Emb. unfold tfb_mb. pose proof (build_bl_tree_loop_range 17 X5 18 ltac:(lia)). lia.
Qed.

End ASM.

Section TOP.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM1 : stack_malloc_contractV RT 1.
Hypothesis MSET : memset_icontractV RT e_asan_memset.
Hypothesis TSB : tr_stored_block_cpsA RT.

Lemma exit_postA : forall {wsG hsG lbG : Z} {GR : geoR wsG hsG lbG} Σ0 PMc L buf len last lo r me (s : deflate_state),
  mat_stable PMc -> tfb_ctxA RT Σ0 L wsG hsG lbG buf len last lo r me ->
  forall Σ c, c <= ZA_TRFB_COST ->
  TK_FIN RT Σ0 L wsG hsG lbG buf len last lo r me TFB_EPI Σ c
    (CK RT PMc
        (dpostA RT Σ0 PMc (r_ra r) (r_sp r) (r_gp r) (r_tp r) (r_s0 r) (r_s1 r) (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) lo
                (tfW L wsG hsG lbG lo r) ZA_TRFB_COST me (fun _ m' => DREPAGs haG asegs m' L (tr_flush_block s buf len
                  last) wsG hsG lbG)) Σ)
    (tr_flush_block s buf len last).
Proof using AF.
  intros until s. intros MST CTX Σ c HC. pose proof (tfb_epiA RT Σ0 L buf len last lo r me AF CTX Σ c (tr_flush_block s buf len last)) as E.
  unfold TK_FIN in E |- *. intros F0 fc0. intros until j. intros m TI0.
  eapply evt_mono; [exact (E F0 fc0 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 j m TI0)|].
  intros ms' (u0 & u1 & u2 & a0 & a1 & a2 & a3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m' & -> & RA & PR & ZS & DR).
  unfold CK. intros T cfg Hc Hk. apply Hk. unfold dpostA. exists Σ. split.
  - eapply ASTA_conseq; [exact Hc|]. intros ms <-. exists a0, m'. split; [| split; [exact RA| split; [exact PR| exact DR]]].
    unfold ret_stF. do 16 eexists. reflexivity.
  - destruct ZS as (Z1 & Z2 & Z3 & Z5 & Z4 & Z6). unfold za_same. repeat split; try assumption. lia.
Qed.

Theorem tr_flush_block_proofA : tr_flush_block_cpsA RT.
Proof using AF SM1 MSET TSB.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L wsG hsG lbG s buf len last lo.
  intros FDO MST ETP -> -> -> -> DR ENV LOR CR BI FBS BOK Rlen Rl.
  set (rr := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (denvAG_geom RT AF Σ m L _ _ _ (bv_unsigned sp) lo ENV) as (LOS & BS & Bs & Bw & Bp & Bh & Bb & SPH).
  pose proof ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZSH FRS LB].
  assert (LAY : dlay_okAG haG L wsG hsG lbG) by (destruct DR as [_ ST]; destruct ST; assumption).
  assert (CTX : tfb_ctxA RT Σ L wsG hsG lbG buf len last lo rr m).
  { constructor; cbn [r_sp r_tp rr]; try assumption; first [exact ETP| unfold USTACK_TOP in *; lia| unfold dlay_belowAG; unfold ZA_TRFB_STACK, RT_STACK in LOR; unfold USTACK_TOP in *; repeat split; lia]. }
  pose proof (stg_lens _ _ _ _ _ _ _ _ _ (proj2 DR)) as LENS.
  unfold RefFlushBlk13.fb_safe in FBS. cbv zeta in FBS. rewrite (lnag_pend _ LENS) in FBS. rewrite (proj2 (proj2 (stg_sz _ _ _ _ _ _ _ _ _ (proj2 DR)))) in FBS.
  pose proof (geoR_of_rep _ _ _ _ _ _ _ _ DR) as [GRw0 GRh0 GRl0 GRwa0 GRha0 GRla0].
  destruct FBS as (Rlev & Rdt & _ & RF & POK & HILO).
  set (POST := dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (tfW L wsG hsG lbG lo rr)
    ZA_TRFB_COST m (fun _ m' => DREPAGs haG asegs m' L (tr_flush_block s buf len last) wsG hsG lbG)).
  change (cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) (wz (buf_ptrA L buf)) (wz len) (wz last) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_TR_FLUSH_BLOCK m))) POST).
  pose proof (exit_postA Σ PMc L buf len last lo rr m s MST CTX) as EXIT. cbn [r_ra r_sp r_gp r_tp r_s0 r_s1 r_s2 r_s3 r_s4 r_s5 r_s6 r_s7 r_s8 r_s9 r_s10 r_s11 rr] in EXIT. fold rr in EXIT. fold POST in EXIT.
  apply (cps_of_evtK RT AF Σ PMc POST _ MST).
  apply (tfb_proA (ALLOC := ALLOC) RT AF Σ L buf len last lo rr m CTX s (CK RT PMc POST Σ) t0 t1 t2 a4 a5 a6 a7 t3 t4 t5
    t6 F fc DR ENV ltac:(lia)).
  -
    intros Hlev. rewrite (proj2 (Z.ltb_lt _ _) Hlev) in HILO.
    destruct (P.Z_tr_fb11.tfb_pre_hi s buf len last Hlev) as (X0 & X1 & X2 & X3 & X4 & X5 & X6 & mb & d & E0 & E1 & E2 & E3 & E4 & E5 & Emb & E6 & Ed & EPRE & HIB & B6).
    rewrite EPRE in POK.
    apply (asm_hi (ALLOC := ALLOC) RT AF SM1 MSET TSB Σ PMc L buf len last lo rr m FDO MST CTX POST (tr_flush_block s
      buf len last) EXIT s X0 X1 X2 X3 X4 X5 X6 mb d
             Hlev Rdt RF E0 E1 E2 E3 E4 E5 Emb E6 Ed
             ltac:(clear - HILO E0 E1 E2 E3 E4 E5 Emb E6 Ed; subst; exact HILO)
             (BINV_bits4 _ _ _ B6 BI) POK).
    rewrite tr_flush_block_eq, EPRE. reflexivity.
  -
    intros Hlev. rewrite (proj2 (Z.ltb_ge _ _)) in HILO by lia. unfold tfb_pre in POK. rewrite (proj2 (Z.ltb_ge 0 (ds_level s))) in POK by lia.
    apply (asm_dec RT AF SM1 MSET TSB Σ PMc L buf len last lo rr m FDO MST CTX POST (tr_flush_block s buf len last) EXIT Σ 0 s 0 (wrap64 (len + 5)) (wrap64 (len + 5))
             (if (wrap64 (len + 4) <=? wrap64 (len + 5)) && is_some buf then 2 else 0));
      [unfold ZA_TRFB_COST; lia| lia| apply wrap64_range| apply wrap64_range| exact BI| rewrite Z.eqb_refl; reflexivity| | exact POK|].
    + unfold RefFlushBlk13.lo_ok in HILO. destruct buf as [off|]; cbn [is_some].
      * destruct BOK as [Ro1 Ro2]. rewrite !wrap64_id by lia. rewrite (proj2 (Z.leb_le _ _)) by lia. cbn [andb]. exact HILO.
      * rewrite Bool.andb_false_r. exact HILO.
    + rewrite tr_flush_block_eq. unfold tfb_pre. rewrite (proj2 (Z.ltb_ge 0 (ds_level s))) by lia. reflexivity.
Qed.
End TOP.
