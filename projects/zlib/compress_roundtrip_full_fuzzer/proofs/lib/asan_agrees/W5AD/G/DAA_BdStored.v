(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/DAA_BdStored.v md5                                 ; global table               (3 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* unit-d            a14 empty stored block call (gzio route) 1.4: frame 336, the 1.4 call / return posts; source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_BdStored.v md5                                  *)
(* w5a-carry (            ): GzDAA/DAA_BdStored.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta ce4a21bcde72d2700cfb3d6167b46adc *)
(** * GzDAA.DAA_BdStored: deflate()'s empty stored block in the block_done arm on gzio's ASan image (gzio P2a)

    From [DAA_Bstate.DKTSBG] (the call of _tr_stored_block(s, NULL, 0, 0) at        ): [cut_tsbG] runs the call
    through tier 1's [A.Zg_defl_ifaceA.tr_stored_block_cpsAg] and resumes at         ([DKTSRG]) on
    [tr_stored_block X None 0 0]; [defl_tsbretG] then goes to flush_pending's call ([A.Zg_defl_blocksA.DKFP3G])
    unless the flush is Z_FULL_FLUSH, where it reaches CLEAR_HASH at         (tier 1's [DKG] at that pc).  The
    plain twin is [GzDA.DA_Bstate.defl_bstate4]'s stored-block case. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel
  FlushBlockModel DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_defl_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_armsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_blocksA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_deflA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_Kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_Bstate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_HfModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_RlModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma tsb_strm0 : forall s, ds_strm (tr_stored_block s None 0 0) = ds_strm s.
Proof. intros s. exact (k_tr_stored_block _ _ _ keeps_strm eq_refl s None 0 0). Qed.

Section RET.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

(** back from the empty stored block at         (the callee kept s0..s11) *)
Definition DKTSRG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word)
         (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10
                         y11 y12 y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Asan.s_deflate + 0x264c)%Z)) fc None m (seg_rom asegs)).
End RET.
Arguments DKTSRG : clear implicits.

Section TSBRET.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

(**         ..        : on to flush_pending, or (Z_FULL_FLUSH) CLEAR_HASH at         *)
Lemma defl_tsbretG : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  (flush <> 3 -> DKFP3G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X) ->
  (flush = 3 -> forall x10, DKG RT Σ0 L wsG hsG lbG flush rest0 lo r me (symaddr (Symbols.Asan.s_deflate + 0x265c)%Z) Σ c Q x10 X) ->
  DKTSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X KFP KFULL. unfold DKTSRG. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_BLOCK in HFL.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. zstep. zstep. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  - zstep. zstep. unfold DKFP3G in KFP. eapply (KFP ltac:(lia)). exact DI0.
  - replace (wz 3) with (wz flush) by (f_equal; lia).
    unfold DKG in KFULL. eapply (KFULL ltac:(lia)). exact DI0.
Qed.
End TSBRET.

Section TSBCALL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HTSB : tr_stored_block_cpsAg RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Variable B : Z.
Hypothesis CRB : B <= rt_credit RT Σ0.
Variable POST : config -> Prop.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -336)).
Local Notation CK' := (CK RT PMc POST).

(** the call at        : _tr_stored_block(s, NULL, 0, 0), back at         *)
Lemma cut_tsbG : forall Σ c X,
  BINV (4 * lbG) X -> ds_pending (tr_stored_block X None 0 0) <= 4 * lbG -> c <= B ->
  (forall Σ', DKTSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK' Σ') (tr_stored_block X None 0 0)) ->
  DKTSBG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X BI RP HC KR. unfold DKTSBG. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof DR as [ZSc ST].
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  apply (HTSB Σ PMc (wz (symaddr (Symbols.Asan.s_deflate + 0x264c)%Z)) fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L)) (wz 0) (wz 0) (wz 0) y14 y15 y16 y17
           (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31 F fc m L wsG hsG lbG X None 0 0 lo
           FDO MST TP eq_refl eq_refl eq_refl eq_refl).
  - exact ST.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_TSB_STACK_G, RT_STACK. lia.
  - exact BI.
  - exact RP.
  - intros C. exfalso. apply C. reflexivity.
  - cbn [fb_buf_okG]. first [exact I | lia | reflexivity | constructor].
  - lia.
  - lia.
  - exact Hc.
  - intros c2 (Σ' & Hc2 & SAME'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m1 & RST & RA & PRESc & ST1) & Hc2'). clear Hc2.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRESc. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflate + 0x264c)%Z)) in Hc2' by lia.
    pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
    pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
    pose proof ENV as [HAe _ _ LOWe _ _ _ LVf HOME _ _ _].
    pose proof (shome_range RT AF Σ m _ _ HAe HOME) as (FR0 & FRr1).
    assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
    assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
    pose proof (lag_Ss _ _ _ _ _ LAY) as SEPfs. pose proof (lag_Sb _ _ _ _ _ LAY) as SEPfb. unfold apart in SEPfs, SEPfb.
    pose proof (dinvG_tcall RT AF Σ0 L flush inp rest0 lo r me CTX Σ Σ' c 0 X _ m m1 (tr_stored_block X None 0 0)
                  [(lo, bv_unsigned (r_sp r) + -336); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG))]
                  DI0 eq_refl RA SAME' PRESc) as DI1.
    rewrite Z.add_0_r in DI1.
    specialize (DI1 ltac:(intros x Hx; unfold deflA_W, slow_W in Hx; cbn [outside] in Hx |- *;
                          destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & _); refine (conj _ (conj H3 (conj H7 I))); clear - GRw GRh GRl GRwa GRha GRla H1; lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; clear - GRw GRh GRl GRwa GRha GRla Hx LO Bs Bb BS IOo; repeat split; lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; unfold STACK_WIN in *; clear - GRw GRh GRl GRwa GRha GRla Hx FRr1 LOWe SEPfs SEPfb; repeat split; lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0; pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos;
                          pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob; unfold apart in SEPos, SEPob;
                          clear - GRw GRh GRl GRwa GRha GRla Hx NO0 LO SEPos SEPob; repeat split; lia)).
    specialize (DI1 ST1 (tsb_strm0 X)).
    pose proof (KR Σ' F1 fc1 (wz (symaddr (Symbols.Asan.s_deflate + 0x264c)%Z)) u0 u1 u2 y8 y9 v b1 b2 b3 b4 b5 b6 b7 y19 y20 y22 y23 y24 y25 u3 u4 u5 u6 j0 j128 j136 j152 m1 DI1) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c2 Hc2' Hk).
Qed.
End TSBCALL.
