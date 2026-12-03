(* SPDX-License-Identifier: MIT *)
(** * GzDAB.DAB_BdFull2: Z_FULL_FLUSH's CLEAR_HASH memset call on gzio's both image, the B twin of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_BdFull2.v

    From [DAB_BdFull1.DKMSG] (the call memset(head, 0, 65534) at 0xa0840, after head[hash_size - 1] = NIL):
    [cut_msetG] runs the call through the runtime's [B.RT_iface.memset_icontract] (it returns the caller's own fc)
    and resumes at 0xa0844 ([DKMSRG]) on [DeflateLz.clear_hash X].  [DST_CH] rebuilds the state's [DST] after the
    memset: the head is zero ([ZG_dinit_kit.head_cleared]), everything else is untouched. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_bkit Zg_defl_ifaceA Z_defl_kitA Zg_defl_kitA Zg_defl_armsA Zg_defl_pendA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZG_dinit_kit Zg_defl_blocksA Zg_deflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require ZA_trkit D_rlkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Kit DAB_BdFull1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** the head before the memset: its first 65534 bytes are writable and its last entry is NIL *)
Lemma head_split_lastB : forall (m : mem) A (a : arr),
  arr_len a = 32768 -> u16arr bsegs m A (av16 (arr_set a 32767 0) 32768) ->
  wr_at bsegs m A 65534 /\ rw_cells bsegs m (A + 65534) [C2 (wz 0)].
Proof.
  intros m A a LA H.
  pose proof (av16_nth (arr_set a 32767 0) 32768 32767 ltac:(lia)) as NT.
  rewrite arr_get_set_same in NT by lia.
  destruct (u16s_split _ _ _ NT) as (pre & post & EW & LP & _ & LU).
  assert (EP : post = []).
  { pose proof (av16_length (arr_set a 32767 0) 32768) as LL. rewrite EW, length_app in LL. cbn [length] in LL.
    destruct post as [|p post]; [reflexivity| cbn [length] in LL; lia]. }
  subst post.
  unfold u16arr in H. rewrite EW, u16s_app in H. apply u8arr_app in H. destruct H as [[_ H1] H2].
  rewrite LU in H1, H2. replace (Z.of_nat (2 * Z.to_nat 32767)) with 65534 in H1, H2 by lia.
  split; [exact H1|].
  exact (ZA_trkit.u16arr_to_cells m (A + 65534) [wz 0] H2).
Qed.

(** the bytes of the state that CLEAR_HASH's memset leaves alone *)
Definition ch_keepB (L : dlay) (x : Z) : Prop :=
  dl_As L <= x < dl_As L + DS_SIZE \/ dl_Aw L <= x < dl_Aw L + DS_WIN \/ dl_Ap L <= x < dl_Ap L + 2 * DS_NPREV
  \/ dl_Ab L <= x < dl_Ab L + DS_PEND.

Lemma DST_CHB : forall (m m' : mem) L X h,
  DST haI bsegs m L (set_head X h) -> arr_len (ds_head X) = 32768 -> ds_hash_size X = 32768 ->
  (forall x, ch_keepB L x -> m' (wa x) = m (wa x)) ->
  u8arr bsegs m' (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat 65534)) -> rw_cells bsegs m' (dl_Ah L + 65534) [C2 (wz 0)] ->
  DST haI bsegs m' L (clear_hash X).
Proof.
  intros m m' L X h ST LHX EHX AG HZ HC. open_DST ST.
  assert (G : forall lo hi, (forall x, lo <= x < hi -> ch_keepB L x) -> agree_iv lo hi m m') by (intros lo hi H a Ha; apply AG, H, Ha).
  constructor.
  - apply (dsA_agree bsegs m m' L); [exact GA| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dsB_agree haI bsegs m m' L); [exact GB| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dsC_agree bsegs m m' L); [exact GC| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dsD_agree bsegs m m' L); [exact GD| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dlt_agree bsegs m m' L); [exact Glt| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (ddt_agree bsegs m m' L); [exact Gdt| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dbt_agree bsegs m m' L); [exact Gbt| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dblc_agree bsegs m m' L); [exact Gblc| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dheap_agree bsegs m m' L); [exact Gheap| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (ddep_agree bsegs m m' L); [exact Gdep| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dwin_agree bsegs m m' L); [exact Gwin| apply G; intros x Hx; unfold ch_keepB; lia].
  - apply (dprev_agree bsegs m m' L); [exact Gprev| apply G; intros x Hx; unfold ch_keepB; lia].
  - unfold dhead, clear_hash. dsred. rewrite EHX. apply head_cleared; [exact HZ| exact HC| exact LHX].
  - apply (dpend_agree bsegs m m' L); [exact Gpend| apply G; intros x Hx; unfold ch_keepB; lia].
  - unfold clear_hash. destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
    constructor; dsred; rewrite ?arr_len_fill, ?arr_len_set;
      [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact LHX| exact l13].
  - exact LAY.
Qed.

Section RET.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Let DI := DINVA RT Σ0 L rest0 lo r me.

(** back from CLEAR_HASH's memset at 0xa0844 (the callee kept s0..s11; s2 = s + 5932) *)
Definition DKMSRG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y25 y26 y27 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt bsegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 y10
                         y11 y12 y13 y14 y15 y16 y17 (wz (dl_As L + 5932))
                         (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz 0xa0804) fc None m (seg_rom bsegs)).
End RET.

Section MSCALL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Variable POST : config -> Prop.
Let DI := DINVA RT Σ0 L rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -256)).
Local Notation CK' := (CK RT PMc POST).

(** the call at 0xa0840: memset(head, 0, (hash_size - 1) * 2), back at 0xa0844 on [clear_hash X] *)
Lemma cut_msetG : forall Σ c X,
  ds_hash_size X = 32768 ->
  (forall Σ', DKMSRG RT Σ0 L flush rest0 lo r me Σ' c (CK' Σ') (clear_hash X)) ->
  DKMSG RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) (set_head X (arr_set (ds_head X) 32767 0)).
Proof using MSET FDO MST CTX AF.
  intros Σ c X EHX KR. unfold DKMSG. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof DR as [ZSc ST].
  pose proof ENV as [HAe MIe STKe LOWe TOPe ALe _ LVf _ _ _ _].
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  pose proof BEL as BEL'. below_openA BEL'.
  assert (INh : In (dl_Ah L, 65536) (rt_live RT Σ)) by (apply LVf; right; left; reflexivity).
  assert (LHX : arr_len (ds_head X) = 32768).
  { pose proof (ln_head _ (st_lens _ _ _ _ _ _ ST)) as LN. change (arr_len (arr_set (ds_head X) 32767 0) = 32768) in LN.
    rewrite arr_len_set in LN. exact LN. }
  assert (GH : u16arr bsegs m (dl_Ah L) (av16 (arr_set (ds_head X) 32767 0) 32768)) by exact (st_head _ _ _ _ _ _ ST).
  destruct (head_split_lastB m (dl_Ah L) (ds_head X) LHX GH) as (WRH & HC0).
  apply (MSET Σ PMc (wz 0xa0804) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_Ah L)) (wz 0) (wz 65534) y13 y14 y15 y16 y17
           (wz (dl_As L + 5932)) (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31 F fc m
           (dl_Ah L) 65534 (Z_to_bv 8 0) lo FDO MST).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - lia.
  - lia.
  - exact (D_rlkit.checked_dst_live RT AF Σ m fbw (dl_Ah L) 65536 (dl_Ah L) 65534 HAe INh ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact HAe.
  - exact MIe.
  - unfold call_ok. rewrite EU. split; [exact STKe|]. split; [exact LOWe|]. unfold RT_STACK, USTACK_TOP in *.
    split; [lia|]. split; [lia|]. exact ALe.
  - exact Hc.
  - intros c4 Hc4. clear Hc.
    destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (m4 & RS4 & RA4 & PRES4 & BZ4) & Hc4'). clear Hc4.
    destruct RS4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & ->).
    rewrite EU in RA4, PRES4. rewrite (ret_pc_even 0xa0804) in Hc4' by lia.
    assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) x
                                           /\ ~ (dl_Ah L <= x < dl_Ah L + 65534)) (bv_unsigned a) -> m4 a = m a)
      by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
    assert (HZ4 : u8arr bsegs m4 (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat 65534))).
    { split; [exact BZ4|]. rewrite repeat_length. replace (Z.of_nat (Z.to_nat 65534)) with 65534 by lia.
      destruct RA4 as (_ & _ & WM4 & _). exact (wr_at_transport bsegs m m4 _ _ WRH WM4). }
    assert (HC4 : rw_cells bsegs m4 (dl_Ah L + 65534) [C2 (wz 0)]).
    { apply (rw_cells_agree bsegs m m4 _ _ HC0). apply (agree_iv_of_pw _ m m4 _ _ PW4); [lia| cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists (dl_Ah L), 65536; split; [exact INh| lia]| lia]. }
    assert (KEEP : forall x, ch_keepB L x -> m4 (wa x) = m (wa x)).
    { intros x Hx. unfold ch_keepB in Hx.
      pose proof (la_sh _ _ LAY) as A1. pose proof (la_wh _ _ LAY) as A2. pose proof (la_ph _ _ LAY) as A3. pose proof (la_hb _ _ LAY) as A4.
      unfold apart in A1, A2, A3, A4.
      assert (EX : bv_unsigned (wa x) = x) by (unfold wa; apply unsigned_lit; lia).
      apply PW4. rewrite EX. split; [| lia]. right; right; left.
      destruct Hx as [Hx|[Hx|[Hx|Hx]]].
      - exists (dl_As L), 5968. split; [apply LVf; do 4 right; left; reflexivity| lia].
      - exists (dl_Aw L), 65536. split; [apply LVf; do 3 right; left; reflexivity| lia].
      - exists (dl_Ap L), 65536. split; [apply LVf; do 2 right; left; reflexivity| lia].
      - exists (dl_Ab L), 65536. split; [apply LVf; left; reflexivity| lia]. }
    pose proof (DST_CHB m m4 L X (arr_set (ds_head X) 32767 0) ST LHX EHX KEEP HZ4 HC4) as DST4.
    pose proof (dinvG_tcall RT AF Σ0 L flush inp rest0 lo r me CTX Σ Σ c 0 _ _ m m4 (clear_hash X)
                  [(dl_Ah L, dl_Ah L + 65534)] DI0 eq_refl RA4 ltac:(unfold za_same; repeat split; lia)
                  ltac:(intros a Ha Ho; apply PRES4; [exact Ha| cbn [outside] in Ho; lia])) as DI1.
    rewrite Z.add_0_r in DI1.
    specialize (DI1 ltac:(intros x Hx; unfold deflA_W, slow_W in Hx; cbn [outside] in Hx |- *;
                          destruct Hx as (_ & _ & _ & _ & _ & H6 & _); refine (conj _ I); lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; refine (conj _ I); clear - Hx LO Bh; lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; pose proof (la_Sh _ _ LAY) as QSh; unfold apart in QSh;
                          refine (conj _ I); clear - Hx QSh; lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; pose proof (io_oh _ _ _ _ _ _ IO) as SEPoh; unfold apart in SEPoh;
                          refine (conj _ I); clear - Hx SEPoh; lia)).
    specialize (DI1 DST4 eq_refl).
    pose proof (KR Σ F4 fc (wz 0xa0804) w0 w1 w2 y9 (wz (dl_Ah L)) d1 d2 d3 d4 d5 d6 d7 y25 y26 y27 w3 w4 w5 w6
                   j0 j128 m4 DI1) as W.
    exact (cps_of_evtK RT AF Σ PMc POST _ MST W T c4 Hc4' Hk).
Qed.
End MSCALL.
