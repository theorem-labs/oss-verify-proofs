(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdParamsA13.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows: the 11-15 image's shadow range literal (declines_a1) -> rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo), the form of the published ZdParamsA2; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(* reloc14 aed9530e2d6c47babed0bf2b473a00a6 *)
(*              (ASan deflateParams, part 13,           ): the whole switch over the representation, U's
   ZdParamsU.dp_sw110 / dp_sw_srep / dp_same_sw on this image: [dp_swA] + 0x1e8 (ZdParamsA3.apa_levA's four exits:
   the level unchanged, ZdParamsA10.dp_tail0A; the row, dp_tailA; slide_hash, ZdParamsA11.dp_slideA; CLEAR_HASH,
   ZdParamsA12.dp_clearA) to the return, the state at DeflateParams.deflateParams_switch (ZdParamsModelU.dp_switch_eq). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateParams.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DS6a RtCellsA DeflPremA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA ZdStmtA A_ckitF ZdReset2A1 ZdParamsA1 ZdParamsA3 ZdParamsA10 ZdParamsA11 ZdParamsA12.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdParamsModelU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

Section Walk.
Context {rc : runConstT}.

(** + 0x1e8 with the state represented: the switch, the strategy, the return *)
Lemma dp_swA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z Y S p gh
    (lo sp nl st : Z) (j : list byte) (Q : machine_state -> Prop)
    (x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f : word)
    (x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z Y S p gh ->
  lo + 96 + 4096 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= lo ->
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) -> rng RNG lo (sp - lo) ->
  rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  ZdStmtA.slice_okA RNG m (p_head p) (2 * arr_len (ds_head Y)) ->
  ZdStmtA.slice_okA RNG m (p_prev p) (2 * arr_len (ds_prev Y)) ->
  (S + 5968 <= lo \/ sp <= S) -> (p_head p + 2 * arr_len (ds_head Y) <= lo \/ sp <= p_head p) ->
  (p_prev p + 2 * arr_len (ds_prev Y) <= lo \/ sp <= p_prev p) ->
  (pv + 112 <= lo \/ sp <= pv) -> (p_window p + arr_len (ds_window Y) <= lo \/ sp <= p_window p) ->
  (p_pending_buf p + arr_len (ds_pending_buf Y) <= lo \/ sp <= p_pending_buf p) ->
  stk psegs m lo (sp - 96) -> stk_shz0 psegs m (sp - 96) Callee6a.AM_STK -> mem_inv psegs m -> RtCellsA.rt_cellsA m ->
  ZdParamsA1.apaA_frame sp m j x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f -> DeflPremA.dcfg_okA m ->
  0 <= nl <= 9 -> -2 ^ 31 <= st < 2 ^ 31 ->
  (forall i, 0 <= i < arr_len (ds_head Y) -> 0 <= arr_get (ds_head Y) i < 65536) ->
  (forall i, 0 <= i < arr_len (ds_prev Y) -> 0 <= arr_get (ds_prev Y) i < 65536) ->
  0 <= ds_matches Y <= 2 ->
  (forall (m' : mem) (y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     (*                  , zlib 1.4: slide_hash and CLEAR_HASH also store s->slid, the cell (S + 5960, S + 5964) *)
     munch [(p_head p, p_head p + 2 * ds_hash_size Y); (p_prev p, p_prev p + 2 * ds_w_size Y);
            (S + 5960, S + 5964); (S + 5928, S + 5932); (S + 152, S + 212); (lo, sp)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' ->
     stk psegs m' lo sp ->
     ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (DeflateParams.deflateParams_switch Y nl st) S p gh ->
     Q (MS (mkR x1f (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8f x9f (Z_to_bv 64 0) y11 (Z_to_bv 64 st) y13 y14 y15 y16 y17
               x18f x19f x20f x21f x22f x23f x24f x25f x26 x27 y28 y29 y30 y31) F (ret_pc x1f) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 (sp - 96)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) (Z_to_bv 64 S) x10 (Z_to_bv 64 nl)
             (Z_to_bv 64 st) x13 x14 x15 x16 x17 (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880)
             (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 (Z.shiftr (S + 196) 3)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrA.f_deflateParams + 0x1e8)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z Y S p gh lo sp nl st j Q x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
    x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x26 x27 x28 x29 x30 x31
    SA LO SP16 SPH LOH RIMG RCS RSTK RS RSS SLH SLP SSTK HSTK PSTK VSTK WSTK BSTK ST SSK MI RT FR DCF NLR STR RH RP MTR K.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & LVR & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & SAM & _).
  change ZdRepA.DS_SIZE_A with 5968 in S47, SAM.
  pose proof DZ as (_ & HBr & _ & _ & EHS & _).
  destruct WR as (WRS & _). change ZdRepA.DS_SIZE_A with 5968 in WRS.
  pose proof SH as (_ & SZS & _). change ZdRepA.DS_SIZE_A with 5968 in SZS.
  assert (HS1 : 1 <= ds_hash_size Y)
    by (rewrite EHS; assert (1 = 2 ^ 0) as -> by reflexivity; apply Z.pow_le_mono_r; lia).
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  pose proof (ZdReset2A1.drA_ms_rwA m S p Y gh SC MS ltac:(clear - S0; lia) ltac:(clear - S47; lia)) as CMS.
  assert (CMT : rw_cells psegs m (S + 5928) [C4 (Z_to_bv 64 (ds_matches Y))]).
  { apply A_ckitF.rw_of_cell4; [exact (ZdParamsA10.ds6a_matchesA m S p _ SC)
                              | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                              | clear - S0; lia | clear - S47; lia]. }
  pose proof (rng_sub RNG lo (sp - lo) (sp - 96) 96 RSTK ltac:(clear - LO; lia) ltac:(clear - LO; lia)) as RFR.
  rewrite ZdParamsModelU.dp_switch_eq in K.
  apply (ZdParamsA3.apa_levA RNG F fc S nl st (ds_level Y) (ds_matches Y) Q m _ _ _ _ _ _ _ _ _ _ _ _ _
           x1 (Z_to_bv 64 (sp - 96)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) x10 x13 x14 x15 x16 x17 x19
           (Z_to_bv 64 (shadow_of (S + 200))) x23 x24 x25 x26 x27 x28 x29 x30 x31
           RIMG RS RSS S0 S8 S47 CMS CMT SZS ltac:(clear - LVR; lia) ltac:(clear - MTR; lia) NLR).
  - (* the level unchanged: + 0x44c *)
    intros EL. rewrite (proj2 (Z.eqb_eq _ _) EL) in K.
    apply (ZdParamsA10.dp_tail0A RNG F fc za zf hdr m L HA pv z Y S p gh lo sp st j Q
             x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
             x1 x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 (ds_level Y)) (Z_to_bv 64 nl) x13 x14 x15 x16 x17
             (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 196))) x23 x24 x25
             x26 x27 x28 x29 x30 x31
             SA ltac:(clear - LO; lia) SP16 SPH ltac:(clear - LO LOH; lia) RIMG RFR RS RSS SSTK ST MI FR STR).
    intros m' MU WM MI' ST' SA'.
    apply (K m' x5 x6 x7 (Z_to_bv 64 nl) x13 x14 x15 x16 x17 x28 x29 x30 x31);
      [| exact WM | exact MI' | exact ST' | exact SA'].
    eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (_ & _ & _ & _ & H5 & _). exact (conj H5 I).
  - (* the row: + 0x394 at 1.4 *)
    intros y10 y19 y23 NE HN. rewrite (proj2 (Z.eqb_neq _ _) NE) in K.
    replace ((ds_level Y =? 0) && negb (ds_matches Y =? 0)) with false in K
      by (destruct HN as [HN|HN]; [rewrite (proj2 (Z.eqb_neq _ _) HN); reflexivity
                                  | rewrite HN; cbn [Z.eqb negb]; destruct (ds_level Y =? 0); reflexivity]).
    apply (ZdParamsA10.dp_tailA RNG F fc za zf hdr m L HA pv z Y S p gh lo sp nl st j Q
             x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
             x1 x3 x4 x5 x6 x7 y10 x13 x14 x15 x16 x17 y19 y23 x24 x25 x26 x27 x28 x29 x30 x31
             SA ltac:(clear - LO; lia) SP16 SPH ltac:(clear - LO LOH; lia) RIMG RFR RS RSS RCS SSTK ST MI FR DCF NLR STR).
    intros m' y11 y13 y14 MU WM MI' ST' SA'.
    apply (K m' x5 x6 x7 y11 y13 y14 x15 x16 x17 x28 x29 x30 x31); [| exact WM | exact MI' | exact ST' | exact SA'].
    eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (_ & _ & _ & _ & H5 & _). exact (conj H5 I).
  - (* matches 1: slide_hash *)
    intros NE L0 M1. rewrite (proj2 (Z.eqb_neq _ _) NE) in K. rewrite L0, M1 in K.
    apply (ZdParamsA11.dp_slideA RNG F fc za zf hdr m L HA pv z Y S p gh lo sp nl st j Q
             x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
             x3 x4 x5 x6 x7 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31
             SA ltac:(clear - LO; lia) SP16 SPH LOH RIMG RCS RSTK RS RSS SLH SLP SSTK HSTK PSTK VSTK WSTK BSTK
             ST MI RT FR DCF NLR STR RH RP).
    intros m' y11 y13 y14 y15 y16 y17 MU WM MI' ST' SA'.
    apply (K m' x5 x6 x7 y11 y13 y14 y15 y16 y17 x28 x29 x30 x31); [| exact WM | exact MI' | exact ST' | exact SA'].
    eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & _).
    split; [exact H1|]. split; [exact H2|]. split; [clear - H6 LO; lia|]. split; [exact H3|]. split; [exact H4|].
    split; [exact H5 | exact I].
  - (* CLEAR_HASH *)
    intros NE L0 M0 M1. rewrite (proj2 (Z.eqb_neq _ _) NE) in K. rewrite L0 in K.
    rewrite (proj2 (Z.eqb_neq _ _) M0), (proj2 (Z.eqb_neq _ _) M1) in K.
    apply (ZdParamsA12.dp_clearA RNG F fc za zf hdr m L HA pv z Y S p gh lo sp nl st j Q
             x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f
             x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (ds_matches Y)) (Z_to_bv 64 1) x14 x15 x16 x17 x24 x25 x26 x27
             x28 x29 x30 x31
             SA LO SP16 SPH LOH RIMG RCS RSTK RS RSS SLH SSTK HSTK PSTK VSTK WSTK BSTK ST SSK MI RT FR DCF NLR STR).
    intros m' y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU WM MI' ST' SA'.
    apply (K m' y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31); [| exact WM | exact MI' | exact ST' | exact SA'].
    eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & _).
    split; [clear - H1 HS1; lia|]. split; [clear - H1 HS1; lia|]. split; [clear - H6 LO; lia|].
    split; [exact H3|]. split; [exact H4|]. split; [exact H5 | exact I].
Qed.

End Walk.
