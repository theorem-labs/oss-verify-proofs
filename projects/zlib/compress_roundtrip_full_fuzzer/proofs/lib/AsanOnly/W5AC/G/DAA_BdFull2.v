(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 CLEAR_HASH's memset call (gzio route) 1.4: frame 336, return         (the stage's         was a mispair), s0 = As+76 and s1 = As+5932 across the call; source md5                                  *)
(*         HAND twin (          ,                         over the mover's output) of the W5AR geo mover's                         md5                                  *)
(* w5a-carry (            ): GzDAA/DAA_BdFull2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 5ce44300c9c9e930208fdeb525e9a5ac *)
(** * GzDAA.DAA_BdFull2: Z_FULL_FLUSH's CLEAR_HASH memset call, on gzio's ASan image (gzio P2a)

    From [DAA_BdFull1.DKMSG] (the call memset(head, 0, 65534) at        , after head[hash_size - 1] = NIL):
    [cut_msetG] runs the call through the runtime's [memset_icontract] and resumes at         ([DKMSRG]) on
    [DeflateLz.clear_hash X].  [DST_CH] rebuilds the state's [DST] after the memset: the head is zero
    ([ZG_dinit_kit.head_cleared]), everything else is untouched.  The plain twin is
    [GzDA.DA_BdFull.bd_full]'s memset call. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_blocksA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_deflA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_BdFull1.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_HfModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_RlModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_daaKitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** the head before the memset: its first 2 * hsG - 2 bytes are writable and its last entry is NIL *)
Lemma head_split_last : forall (m : mem) A (a : arr) n, 1 <= n ->
  arr_len a = n -> u16arr asegs m A (av16 (arr_set a (n - 1) 0) n) ->
  wr_at asegs m A (2 * n - 2) /\ rw_cells asegs m (A + (2 * n - 2)) [C2 (wz 0)].
Proof.
  intros m A a n Hn LA H.
  pose proof (av16_nth (arr_set a (n - 1) 0) n (n - 1) ltac:(lia)) as NT.
  rewrite arr_get_set_same in NT by lia.
  destruct (u16s_split _ _ _ NT) as (pre & post & EW & LP & _ & LU).
  assert (EP : post = []).
  { pose proof (av16_length (arr_set a (n - 1) 0) n) as LL. rewrite EW, length_app in LL. cbn [length] in LL.
    destruct post as [|p post]; [reflexivity| cbn [length] in LL; lia]. }
  subst post.
  unfold u16arr in H. rewrite EW, u16s_app in H. apply u8arr_app in H. destruct H as [[_ H1] H2].
  rewrite LU in H1, H2. replace (Z.of_nat (2 * Z.to_nat (n - 1))) with (2 * n - 2) in H1, H2 by lia.
  split; [exact H1|].
  exact (ZA_trkit.u16arr_to_cells m (A + (2 * n - 2)) [wz 0] H2).
Qed.

(** the bytes of the state that CLEAR_HASH's memset leaves alone *)
Definition ch_keep (L : dlay) (wsG hsG lbG : Z) (x : Z) : Prop :=
  dl_As L <= x < dl_As L + DS_SIZE \/ dl_Aw L <= x < dl_Aw L + (2 * wsG) \/ dl_Ap L <= x < dl_Ap L + (2 * wsG)
  \/ dl_Ab L <= x < dl_Ab L + (4 * lbG).

Lemma DST_CH {ALLOC : allocator} : forall {wsG hsG lbG : Z} (m m' : mem) L X h,
  DSTAGs haG asegs m L (set_head X h) wsG hsG lbG -> arr_len (ds_head X) = ds_hash_size X -> ds_hash_size X = hsG ->
  1 <= hsG ->
  (forall x, ch_keep L wsG hsG lbG x -> m' (wa x) = m (wa x)) ->
  u8arr asegs m' (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat (2 * hsG - 2))) -> rw_cells asegs m' (dl_Ah L + (2 * hsG - 2)) [C2 (wz 0)] ->
  DSTAGs haG asegs m' L (clear_hash X) wsG hsG lbG.
Proof.
  intros wsG hsG lbG m m' L X h ST LHX EHX H1 AG HZ HC. open_DSTAGs ST.
  assert (G : forall lo hi, (forall x, lo <= x < hi -> ch_keep L wsG hsG lbG x) -> agree_iv lo hi m m') by (intros lo hi H a Ha; apply AG, H, Ha).
  constructor.
  - apply (dsA_agree asegs m m' L); [exact GA| apply G; intros x Hx; unfold ch_keep; lia].
  - apply (dsB_agree haG asegs m m' L); [exact GB| apply G; intros x Hx; unfold ch_keep; lia].
  - apply (dsC_agree asegs m m' L); [exact GC| apply G; intros x Hx; unfold ch_keep; lia].
  - apply (dsD_agree asegs m m' L); [exact GD| apply G; intros x Hx; unfold ch_keep; lia].
  - apply (dlt_agree asegs m m' L); [exact Glt| apply G; intros x Hx; unfold ch_keep; lia].
  - apply (ddt_agree asegs m m' L); [exact Gdt| apply G; intros x Hx; unfold ch_keep; lia].
  - apply (dbt_agree asegs m m' L); [exact Gbt| apply G; intros x Hx; unfold ch_keep; lia].
  - apply (dblc_agree asegs m m' L); [exact Gblc| apply G; intros x Hx; unfold ch_keep; lia].
  - apply (dheap_agree asegs m m' L); [exact Gheap| apply G; intros x Hx; unfold ch_keep; lia].
  - apply (ddep_agree asegs m m' L); [exact Gdep| apply G; intros x Hx; unfold ch_keep; lia].
  - apply (dwinGs_agree asegs m m' L); [exact Gwin| apply G; intros x Hx; unfold ch_keep; lia| first [lia | geo_facts; lia]].
  - apply (dprevGs_agree asegs m m' L); [exact Gprev| apply G; intros x Hx; unfold ch_keep; lia| first [lia | geo_facts; lia]].
  - unfold dheadGs, clear_hash. dsred. rewrite EHX. apply (head_clearedG asegs); [exact H1| exact HZ| exact HC| rewrite LHX; exact EHX].
  - apply (dpendGs_agree asegs m m' L); [exact Gpend| apply G; intros x Hx; unfold ch_keep; lia| first [lia | geo_facts; lia]].
  - unfold clear_hash. destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
    constructor; dsred; rewrite ?arr_len_fill, ?arr_len_set;
      [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact LHX| exact l13].
  - exact LAY.
  - assumption.
  - assumption.
Qed.

Section RET.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

(** back from CLEAR_HASH's memset at         (the callee kept s0..s11) *)
Definition DKMSRG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word)
         (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 76)) (wz (dl_As L + 5932)) y10
                         y11 y12 y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Asan.s_deflate + 0x26dc)%Z)) fc None m (seg_rom asegs)).
End RET.
Arguments DKMSRG : clear implicits. Arguments DKMSRG {ALLOC}.

Section MSCALL.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MSET : memset_icontractV RT e_asan_memset.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Variable POST : config -> Prop.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -336)).
Local Notation CK' := (CK RT PMc POST).

(** the call at        : memset(head, 0, (hash_size - 1) * 2), back at         on [clear_hash X] *)
Lemma cut_msetG : forall Σ c X,
  ds_hash_size X = hsG ->
  (forall Σ', DKMSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK' Σ') (clear_hash X)) ->
  DKMSG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) (set_head X (arr_set (ds_head X) (hsG - 1) 0)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X EHX KR. unfold DKMSG. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof DR as [ZSc ST].
  pose proof ENV as [HAe MIe STKe LOWe TOPe ALe _ LVf _ _ _ _].
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). cbn [di_top haG] in RS. unfold ZA_SEGTOP
    in RS.
  pose proof BEL as BEL'. below_openAG BEL'.
  assert (INh : In (dl_Ah L, 2 * hsG) (rt_live RT Σ)) by (apply LVf; right; left; reflexivity).
  assert (LHX : arr_len (ds_head X) = ds_hash_size X).
  { pose proof (lnag_head _ (stg_lens _ _ _ _ _ _ _ _ _ ST)) as LN. change (arr_len (arr_set (ds_head X) (hsG - 1) 0) = ds_hash_size X) in LN.
    rewrite arr_len_set in LN. exact LN. }
  assert (GH : u16arr asegs m (dl_Ah L) (av16 (arr_set (ds_head X) (hsG - 1) 0) hsG)) by exact (stg_head _ _ _ _ _ _ _ _ _ ST).
  destruct (head_split_last m (dl_Ah L) (ds_head X) hsG ltac:(lia) (eq_trans LHX EHX) GH) as (WRH & HC0).
  apply (MSET Σ PMc (wz (symaddr (Symbols.Asan.s_deflate + 0x26dc)%Z)) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 76)) (wz (dl_As L + 5932)) (wz (dl_Ah L)) (wz 0) (wz (2 * hsG - 2)) y13 y14 y15 y16 y17
           (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31 F fc m
           (dl_Ah L) (2 * hsG - 2) (Z_to_bv 8 0) lo FDO MST).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - lia.
  - lia.
  - exact (D_rlkit.checked_dst_live RT AF Σ m fbw (dl_Ah L) (2 * hsG) (dl_Ah L) (2 * hsG - 2) HAe INh ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact HAe.
  - exact MIe.
  - unfold call_ok. rewrite EU. split; [exact STKe|]. split; [exact LOWe|]. unfold RT_STACK, USTACK_TOP in *.
    split; [lia|]. split; [lia|]. exact ALe.
  - exact Hc.
  - intros c4 Hc4. clear Hc.
    destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (m4 & RS4 & RA4 & PRES4 & BZ4) & Hc4'). clear Hc4.
    destruct RS4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & ->).
    rewrite EU in RA4, PRES4. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflate + 0x26dc)%Z)) in Hc4' by lia.
    assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -336) x
                                           /\ ~ (dl_Ah L <= x < dl_Ah L + (2 * hsG - 2))) (bv_unsigned a) -> m4 a = m a)
      by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
    assert (HZ4 : u8arr asegs m4 (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat (2 * hsG - 2)))).
    { split; [exact BZ4|]. rewrite repeat_length. replace (Z.of_nat (Z.to_nat (2 * hsG - 2))) with (2 * hsG - 2) by lia.
      destruct RA4 as (_ & _ & WM4 & _). exact (wr_at_transport asegs m m4 _ _ WRH WM4). }
    assert (HC4 : rw_cells asegs m4 (dl_Ah L + (2 * hsG - 2)) [C2 (wz 0)]).
    { apply (rw_cells_agree asegs m m4 _ _ HC0). apply (agree_iv_of_pw _ m m4 _ _ PW4); [lia| cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists (dl_Ah L), (2 * hsG); split; [exact INh| lia]| lia]. }
    assert (KEEP : forall x, ch_keep L wsG hsG lbG x -> m4 (wa x) = m (wa x)).
    { intros x Hx. unfold ch_keep in Hx.
      pose proof (lag_sh _ _ _ _ _ LAY) as A1. pose proof (lag_wh _ _ _ _ _ LAY) as A2. pose proof (lag_ph _ _ _ _ _ LAY) as A3. pose proof (lag_hb _ _ _ _ _ LAY) as A4.
      unfold apart in A1, A2, A3, A4.
      assert (EX : bv_unsigned (wa x) = x) by (unfold wa; apply unsigned_lit; lia).
      apply PW4. rewrite EX. split; [| lia]. right; right; left.
      destruct Hx as [Hx|[Hx|[Hx|Hx]]].
      - exists (dl_As L), 5968. split; [apply LVf; do 4 right; left; reflexivity| lia].
      - exists (dl_Aw L), (2 * wsG). split; [apply LVf; do 3 right; left; reflexivity| lia].
      - exists (dl_Ap L), (2 * wsG). split; [apply LVf; do 2 right; left; reflexivity| lia].
      - exists (dl_Ab L), (4 * lbG). split; [apply LVf; left; reflexivity| lia]. }
    pose proof (DST_CH (ALLOC := ALLOC) m m4 L X (arr_set (ds_head X) (hsG - 1) 0) ST LHX EHX ltac:(lia) KEEP HZ4 HC4)
      as DST4.
    pose proof (dinvG_tcall (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo r me CTX Σ Σ c 0 _ _ m m4 (clear_hash X)
                  [(dl_Ah L, dl_Ah L + (2 * hsG - 2))] DI0 eq_refl RA4 ltac:(unfold za_same; repeat split; first [exact (fun _ h => h) | lia])
                  ltac:(intros a Ha Ho; apply PRES4; [exact Ha| cbn [outside] in Ho; lia])) as DI1.
    rewrite Z.add_0_r in DI1.
    specialize (DI1 ltac:(intros x Hx; unfold deflA_W, slow_W in Hx; cbn [outside] in Hx |- *;
                          destruct Hx as (_ & _ & _ & _ & _ & H6 & _); refine (conj _ I); lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; refine (conj _ I); clear - GRw GRh GRl GRwa GRha GRla Hx LO Bh; lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; pose proof (lag_Sh _ _ _ _ _ LAY) as QSh; unfold apart in QSh;
                          refine (conj _ I); clear - GRw GRh GRl GRwa GRha GRla Hx QSh; lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; pose proof (iog_oh _ _ _ _ _ _ _ _ _ IO) as SEPoh; unfold apart in SEPoh;
                          refine (conj _ I); clear - GRw GRh GRl GRwa GRha GRla Hx SEPoh; lia)).
    specialize (DI1 DST4 eq_refl).
    pose proof (KR Σ F4 fc (wz (symaddr (Symbols.Asan.s_deflate + 0x26dc)%Z)) w0 w1 w2 (wz (dl_Ah L)) d1 d2 d3 d4 d5 d6 d7 y19 y20 y22 y23 y24 y25 w3 w4 w5 w6
                   j0 j128 j136 j152 m4 DI1) as W.
    exact (cps_of_evtK RT AF Σ PMc POST _ MST W T c4 Hc4' Hk).
Qed.
End MSCALL.
