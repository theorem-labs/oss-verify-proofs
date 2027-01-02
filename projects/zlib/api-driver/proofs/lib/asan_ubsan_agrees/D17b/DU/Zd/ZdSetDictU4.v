(*         (ZD2_U, deflateSetDictionary,           ): + 0x100 (after adler32) .. the return, on srep_at: wrap := 0
   (ZdSetDictRawU.sd_pre1, ZdSetDictSrU.srep_set_wrap0), then the model's sd_cut (       's ZdDeqDictU4) as the code
   runs it: a short dictionary straight to + 0x1b4; a long one with wrap <> 0 through the tail (sd_tail); a long one with
   wrap = 0 through CLEAR_HASH (sd_clear, memset, ZdParamsU.srep_clear) and the zeroed insert / block_start / strstart
   (sd_mret, ZdSetDictSrU.srep_set_szero), then the tail. Each ends in ZdSetDictU3.sd_from_1b4. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU F_memset.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u FillWin6uA SetDict6uD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdCellsU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdUpdU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSmallU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdFrameU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdParamsRawU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdParamsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdReset2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDictU4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictRawU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictSrU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictU3.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation sdf := SetDict6uD.sdf.

(** a disjunction kept out of lia's sight; [unfold sdh] to use it *)
Definition sdh (P : Prop) : Prop := P.
Local Ltac sdh_disj := repeat match goal with H : ?A \/ ?B |- _ => change (sdh (A \/ B)) in H end.

Lemma zlength_zskipn : forall (l : list Z) k, 0 <= k <= zlength l -> zlength (zskipn k l) = zlength l - k.
Proof. intros l k Hk. unfold zlength, zskipn in *. rewrite length_skipn. lia. Qed.

Lemma tail_bytes : forall (m : mem) dp (d : list Z) k, 0 <= k <= zlength d ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> bytes_at psegs m (dp + k) (Stdio.to_bytes (zskipn k d)).
Proof.
  intros m dp d k Hk H. unfold Stdio.to_bytes, zskipn in *.
  rewrite <- (firstn_skipn (Z.to_nat k) d) in H. rewrite map_app in H.
  apply (bytes_at_app psegs) in H as [_ H]. rewrite length_map, length_firstn in H.
  assert (E : Z.of_nat (Nat.min (Z.to_nat k) (length d)) = k) by (unfold zlength in Hk; lia).
  rewrite E in H. exact H.
Qed.

Lemma Forall_zskipn : forall (P : Z -> Prop) (l : list Z) k, Forall P l -> Forall P (zskipn k l).
Proof. intros P l k H. rewrite Forall_forall in *. intros x Hx. apply H. exact (ZdDeqDictU4.In_zskipn l k x Hx). Qed.

(** write sets inside the state struct or head[] lie inside the stream's intervals *)
Lemma sub_strm : forall L pv X S p lo (sp : word) (Is : list (Z * Z)),
  ZdRepU.dsk_blocks L X S p ->
  Forall (fun iv => (S <= fst iv /\ snd iv <= S + 5968)
                    \/ (DSLayout.p_head p <= fst iv /\ snd iv <= DSLayout.p_head p + 2 * arr_len (ds_head X))) Is ->
  sub_fp Is ((bv_unsigned sp + -80, bv_unsigned sp) :: (ZdStmt2DU.strm_ivls L pv X ++ [(lo, bv_unsigned sp + -80)])).
Proof.
  intros L pv X S p lo sp Is BLK HI x Hx.
  cbn [outside] in Hx. destruct Hx as (_ & Hx). apply ZdParamsU.outside_app_l in Hx.
  unfold ZdStmt2DU.strm_ivls in Hx. cbn [outside] in Hx. destruct Hx as (_ & Hx).
  pose proof (ZdParamsU.outside_blks L _ x Hx) as NB. clear Hx.
  induction Is as [|[l h] Is IH]; cbn [outside]; [exact I|].
  apply Forall_cons_iff in HI as [H1 H2]. cbn [fst snd] in H1.
  split; [| exact (IH H2)].
  intros Hin. apply NB. apply (ZdParamsU.blk_pts L X S p x BLK). lia.
Qed.

(** ... and apart from a range whose footprint (with the byte below) misses the stream's blocks *)
Lemma disj_blk : forall L X S p dp n (Is : list (Z * Z)), ZdRepU.dsk_blocks L X S p -> 0 <= n ->
  (forall a, dp - 1 <= a < dp + n -> ~ LibRepP.fp_blks L (LibInvD.def_blks X) a) ->
  Forall (fun iv => fst iv < snd iv /\ ((S <= fst iv /\ snd iv <= S + 5968)
                    \/ (DSLayout.p_head p <= fst iv /\ snd iv <= DSLayout.p_head p + 2 * arr_len (ds_head X)))) Is ->
  disjoint_from Is dp n.
Proof.
  intros L X S p dp n Is BLK Hn HF HI.
  induction Is as [|[l h] Is IH]; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in HI as [H1 H2]. cbn [fst snd] in H1. destruct H1 as [Hlh H1].
  split; [| exact (IH H2)].
  apply (ZdSetDictU3.fp_disj (LibRepP.fp_blks L (LibInvD.def_blks X)) l h dp n Hn HF); [| exact Hlh].
  intros x Hx. apply (ZdParamsU.blk_pts L X S p x BLK). lia.
Qed.

Section Env.
Context {rc : runConstT}.

(** + 0x1c0 (zlib 1.4; + 0x19c at 1.3.1, whence the name; a long dictionary, after the stores of its path): the tail,
    then sd_from_1b4. s1 = &s->insert from sd_pre1 on *)
Lemma sd_from_19c : forall (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) L HA pv z1 X1 S p gh (d : list Z) dp lo
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 a4 a5 a6 a7 s2x s5x s6x s7x t3 t4 t5 t6 : word) (j : list byte) (w : Z),
  ZdRepU.srep_at m L HA pv z1 X1 S p gh ->
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 608 <= bv_unsigned sp -> ATOP <= lo ->
  rw_cells psegs m (bv_unsigned sp + -80) (ZdSetDictRawU.sd_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  munch ((bv_unsigned sp + -80, bv_unsigned sp) :: (ZdStmt2DU.strm_ivls L pv X1 ++ [(lo, bv_unsigned sp + -80)])) m0 m ->
  wmono psegs m0 m ->
  ZdStmt2DU.stk_apart L pv X1 lo sp ->
  (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
  0 < dp -> dp + zlength d <= lo ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks X1) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun x => 0 <= x < 256) d -> zlength d < 2^32 ->
  ds_wrap X1 = 0 -> ds_lookahead X1 = 0 ->
  (forall i, 0 <= i < ds_w_size X1 -> 0 <= arr_get (ds_prev X1) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X1 -> 0 <= arr_get (ds_head X1) i < 65536) ->
  FillWin6uA.BSI X1 -> ds_strstart X1 - ds_block_start X1 + ds_w_size X1 <= 2 ^ 62 ->
  -2 <= w <= 2 -> 0 < ds_w_size X1 -> ds_w_size X1 <= zlength d ->
  let d' := zskipn (zlength d - ds_w_size X1) d in
  let Y := setdict_outer (Z.to_nat (zlength d' + 2)) (fill_window (set_strm X1 (cstrm_of_call (mkZCall d' 0 z1)))) in
  evt psegs
    (ZdSetDictRawU.sdr_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo 0
       (ZdStmt2DU.strm_ivls L pv X1 ++ [(lo, bv_unsigned sp + -80)]) m0
       (fun m' => ZdRepU.srep_at m' L HA pv (zstrm_of_cs (ds_strm Y)) (set_gzhead (sdf Y w) (ds_gzhead X1)) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 (S + 5932))
             (Z_to_bv 64 (ds_w_size X1))
             (Z_to_bv 64 dp) (Z_to_bv 64 (zlength d)) (Z_to_bv 64 pv) a4 a5 a6 a7 s2x (Z_to_bv 64 w) (Z_to_bv 64 pv) s5x s6x
             s7x s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x1c0))) fc None m (seg_rom psegs)).
Proof.
  intros F fc m0 m L HA pv z1 X1 S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         ra' t0 t1 t2 a4 a5 a6 a7 s2x s5x s6x s7x t3 t4 t5 t6 j w
         SA MI ST SPL ATL FR MU0 WM0 SAP PVI DP0 DPL DFP SP63 PV63 BI DB DL W0 L0 PB HB BS0 RM WRg WS0 WSL d' Y.
  pose proof (zlength_nonneg d) as DL0.
  eapply (ZdSetDictRawU.sd_tail _ m F fc ra' gp tp t0 t1 t2 (Z_to_bv 64 (S + 5932)) (Z_to_bv 64 pv) a4 a5 a6 a7 s2x
            (Z_to_bv 64 w) (Z_to_bv 64 pv)
            s5x s6x s7x s8 s9 s10 s11 t3 t4 t5 t6 (bv_unsigned sp + -80) S dp (zlength d) (ds_w_size X1)
            WS0 WSL DL DP0 ltac:(clear - DPL SP63 SPL; lia)).
  intros a4'.
  assert (ELd : zlength d' = ds_w_size X1) by (unfold d'; rewrite zlength_zskipn by lia; lia).
  replace (Z_to_bv 64 (ds_w_size X1)) with (Z_to_bv 64 (zlength d')) by (rewrite ELd; reflexivity).
  apply (ZdSetDictU3.sd_from_1b4 F fc m0 m L HA pv z1 X1 S p gh d' (dp + (zlength d - ds_w_size X1)) lo
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra' t0 t1 t2 (Z_to_bv 64 (zlength d - ds_w_size X1)) a4' a5 a6 a7
           s2x s5x s6x s7x t3 t4 t5 t6 j w SA MI ST SPL ATL FR MU0 WM0 SAP PVI).
  - lia.
  - rewrite ELd. lia.
  - intros a Ha. apply DFP. rewrite ELd in Ha. lia.
  - exact SP63.
  - exact PV63.
  - exact (tail_bytes m dp d (zlength d - ds_w_size X1) ltac:(lia) BI).
  - exact (Forall_zskipn _ d _ DB).
  - rewrite ELd. lia.
  - exact W0.
  - exact L0.
  - exact PB.
  - exact HB.
  - exact BS0.
  - rewrite ELd. exact RM.
  - exact WRg.
Qed.

(** + 0x154 (zlib 1.4; + 0x12c at 1.3.1, whence the name; a long dictionary, wrap = 0): CLEAR_HASH (head[hash_size - 1]
    = 0, memset of the rest; 1.4: its `slid = 0` store comes after the memset, with the next three), insert =
    block_start = strstart = 0, then sd_from_19c *)
Lemma sd_from_12c : forall (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) L HA pv z1 X S p gh (d : list Z) dp lo
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 a4 a5 a6 a7 s2x s5x s6x s7x t3 t4 t5 t6 : word) (j : list byte),
  ZdRepU.srep_at m L HA pv z1 X S p gh ->
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 608 <= bv_unsigned sp -> ATOP <= lo ->
  rw_cells psegs m (bv_unsigned sp + -80) (ZdSetDictRawU.sd_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  munch ((bv_unsigned sp + -80, bv_unsigned sp) :: (ZdStmt2DU.strm_ivls L pv X ++ [(lo, bv_unsigned sp + -80)])) m0 m ->
  wmono psegs m0 m ->
  ZdStmt2DU.stk_apart L pv X lo sp ->
  (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
  0 < dp -> dp + zlength d <= lo ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks X) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun x => 0 <= x < 256) d -> zlength d < 2^32 ->
  ds_wrap X = 0 -> ds_lookahead X = 0 ->
  (forall i, 0 <= i < ds_w_size X -> 0 <= arr_get (ds_prev X) i < 65536) ->
  ds_w_size X <= zlength d ->
  let X1 := set_insert (set_block_start (set_strstart (clear_hash X) 0) 0) 0 in
  let d' := zskipn (zlength d - ds_w_size X1) d in
  let Y := setdict_outer (Z.to_nat (zlength d' + 2)) (fill_window (set_strm X1 (cstrm_of_call (mkZCall d' 0 z1)))) in
  evt psegs
    (ZdSetDictRawU.sdr_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo 0
       (ZdStmt2DU.strm_ivls L pv X ++ [(lo, bv_unsigned sp + -80)]) m0
       (fun m' => ZdRepU.srep_at m' L HA pv (zstrm_of_cs (ds_strm Y)) (set_gzhead (sdf Y 0) (ds_gzhead X1)) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 (S + 5932))
             (Z_to_bv 64 (ds_w_size X))
             (Z_to_bv 64 dp) (Z_to_bv 64 (zlength d)) (Z_to_bv 64 pv) a4 a5 a6 a7 s2x (Z_to_bv 64 0) (Z_to_bv 64 pv) s5x s6x
             s7x s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x154))) fc None m (seg_rom psegs)).
Proof.
  intros F fc m0 m L HA pv z1 X S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         ra' t0 t1 t2 a4 a5 a6 a7 s2x s5x s6x s7x t3 t4 t5 t6 j
         SA MI ST SPL ATL FR MU0 WM0 SAP PVI DP0 DPL DFP SP63 PV63 BI DB DL W0 L0 PB WSL X1 d' Y.
  unfold ZdSetDictRawU.sd_frame in FR.
  pose proof (zlength_nonneg d) as DL0.
  pose proof (proj1 ST) as LO0.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP0 & DI).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HM2 & IS & _ & _ & _ & _ & _ & IH & HU & _).
  destruct WR as (WS1 & _ & _ & WH1 & _).
  pose proof (ZdUpdU.stk_apart_ranges L pv X S p lo sp BL SAP) as (_ & SS & _ & _ & HS0 & _).
  assert (WSR : 2^9 <= ds_w_size X <= 2^15) by (rewrite EWS; split; apply Z.pow_le_mono_r; clear - WBR; lia).
  assert (HSR : 2^8 <= ds_hash_size X <= 2^16) by (rewrite EHS; split; apply Z.pow_le_mono_r; clear - HBR; lia).
  unfold DS6u.ds6u_SIZE in *.
  rewrite EHL in WH1, HS0, IH, HU.
  assert (PH0 : 0 < DSLayout.p_head p) by (clear - IH; lia).
  clear IH.
  sdh_disj.
  (* the cells CLEAR_HASH reads and writes *)
  pose proof (DS6u.ds6u_hash_size _ _ _ _ SC) as CH. pose proof (DS6u.ds6u_head _ _ _ _ SC) as CHD.
  change (ds_hash_size (set_gzhead X gh)) with (ds_hash_size X) in CH.
  unfold Segs6u.s6u_segs in CH, CHD.
  apply CellBridge.cell_ro_cells_C4 in CH; [| lia | lia]. apply CellBridge.cell_ro_cells_C8 in CHD; [| lia | lia].
  assert (HC : MemRel.cells psegs m (DSLayout.p_head p) 2 2 (ds_hash_size X) (arr_get (ds_head X))).
  { unfold DS6u.ds6u_headA, Segs6u.s6u_segs in HD. rewrite <- EHL. exact HD. }
  assert (CLH : rw_cells psegs m (DSLayout.p_head p + 2 * (ds_hash_size X - 1))
                  [C2 (Z_to_bv 64 (arr_get (ds_head X) (ds_hash_size X - 1)))]).
  { eapply ZdParamsRawU.cell_rw_C2_inP; [apply HC; lia | exact WH1 | lia | lia | lia]. }
  eapply (ZdSetDictRawU.sd_clear _ m F fc ra' gp tp t0 t1 t2 (Z_to_bv 64 (S + 5932)) a4 a5 a6 a7 s2x s5x s6x s7x s8 s9 s10 s11
            t3 t4 t5 t6
            (Z_to_bv 64 (arr_get (ds_head X) (ds_hash_size X - 1))) (bv_unsigned sp + -80) S dp (zlength d) pv
            (ds_w_size X) (ds_hash_size X) (DSLayout.p_head p) MI S0 SH CH ltac:(lia) CHD PH0 HM2 ltac:(lia) CLH).
  intros m1 a4' a5' MI1 MU1 WM1 CL1.
  (* memset(head, 0, 2 * (hash_size - 1)) *)
  assert (HDP : MemRel.cells psegs m1 (DSLayout.p_head p) 2 2 (ds_hash_size X - 1) (arr_get (ds_head X))).
  { intros i Hi. eapply ZdFrameU.cell_munch; [apply HC; lia | exact MU1 | lia | lia |].
    cbn [disjoint_from]. split; [lia | exact I]. }
  assert (HCB : rw_cells psegs m1 (bv_unsigned (Z_to_bv 64 (DSLayout.p_head p)))
                  [CB (Z.to_nat (bv_unsigned (Z_to_bv 64 (2 * (ds_hash_size X - 1)))))
                      (u16_bytes (arr_get (ds_head X)) (Z.to_nat (ds_hash_size X - 1)))]).
  { rewrite !unsigned_lit by lia. apply cells2_CB; [exact HDP | lia | lia | lia |].
    eapply ZdFrameU.wr_at_sub; [eapply wr_at_transport; [exact WH1 | exact WM1] | lia ..]. }
  eapply evt_cut; [eapply F_memset.memset_spec; [exact HCB | exact MI1] |].
  intros ms3 (t0' & t1' & t2' & d1 & d2 & d3 & d4 & d5 & d6 & d7 & t3' & t4' & t5' & t6' & m3 & E3 & MU3 & WM3 & MI3 & CB3).
  subst ms3. rewrite !unsigned_lit in MU3, CB3 by lia. change (0 mod 256) with 0 in CB3.
  rewrite ret_pc_even by (first [lia | reflexivity]).
  assert (MU13 : munch [(DSLayout.p_head p + 2 * (ds_hash_size X - 1), DSLayout.p_head p + 2 * ds_hash_size X);
                        (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size X - 1))] m m3).
  { apply (munch_trans _ m m1 m3).
    - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. tauto.
    - eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
  pose proof (wmono_trans psegs m m1 m3 WM1 WM3) as WM13.
  pose proof (rw_cells_transport psegs _ m1 m3 _ _ CL1 MU3 WM3
                ltac:(cbn [disjoint_from]; simpl_sizes; split; [lia | exact I])) as CL3.
  pose proof (CB0_cells2 m3 (DSLayout.p_head p) (ds_hash_size X - 1) CB3 ltac:(lia)) as Z3.
  pose proof (ZdSetDictSrU.srep_clear_head m m3 L HA pv z1 X S p gh SA MU13 WM13 (rw_C2z_cell m3 _ CL3) Z3) as SA3.
  (* + 0x1a0: insert = slid = block_start = strstart = 0 *)
  pose proof SA3 as SA3'.
  destruct SA3' as (_ & _ & _ & _ & _ & _ & SC3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (WS3 & _) & _ & _).
  (* zlib 1.4: slid's 4 bytes at S + 5960 as bytes (sd_mret's `sw zero,28(s1)` takes them) *)
  assert (WSL3 : wr_at psegs m3 (S + 5960) 4)
    by (eapply ZdFrameU.wr_at_sub; [exact WS3 | unfold DS6u.ds6u_SIZE; clear - S0 SH; lia ..]).
  destruct (ZdReset2U.junk_CB4 m3 (S + 5960) WSL3 ltac:(unfold sdh in IS; clear - IS; lia)) as (jsl & CSL3).
  pose proof (DS6u.ds6u_w_size _ _ _ _ SC3) as CW3. pose proof (DS6u.ds6u_insert _ _ _ _ SC3) as CI3.
  pose proof (DS6u.ds6u_block_start _ _ _ _ SC3) as CB3s. pose proof (DS6u.ds6u_strstart _ _ _ _ SC3) as CS3.
  unfold Segs6u.s6u_segs in CW3, CI3, CB3s, CS3.
  apply CellBridge.cell_ro_cells_C4 in CW3; [| lia | lia].
  apply ZdSmallU.cell_rw_C4 with (S := S) in CI3; [| exact WS3 | lia | unfold DS6u.ds6u_SIZE; lia | lia].
  apply ZdUpdU.cell_rw_C8 with (S := S) in CB3s; [| exact WS3 | lia | unfold DS6u.ds6u_SIZE; lia | lia].
  apply ZdSmallU.cell_rw_C4 with (S := S) in CS3; [| exact WS3 | lia | unfold DS6u.ds6u_SIZE; lia | lia].
  eapply (ZdSetDictRawU.sd_mret _ m3 F fc (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x1a0))) gp tp t0' t1' t2'
            (Z_to_bv 64 (DSLayout.p_head p)) d1 d2 d3 d4 d5 d6 d7 s6x s7x s8 s9 s10 s11 t3' t4' t5' t6'
            _ _ _ jsl (bv_unsigned sp + -80) S dp (zlength d) pv 0 (ds_w_size X) MI3 S0 SH ltac:(lia) CW3 CI3 CSL3 CB3s CS3).
  intros m4 a2'' MI4 MU4 WM4 CI4 CSL4 CB4 CS4.
  pose proof (ZdSetDictSrU.srep_set_szero14 m3 m4 L HA pv z1 (ZdSetDictSrU.clear_head X) S p gh SA3 MU4 WM4 CI4 CSL4 CB4 CS4)
    as SA4.
  pose proof (wmono_trans psegs m m3 m4 WM13 WM4) as WM14.
  (* the frame, the stack, the dictionary and the write set at m4 *)
  assert (FR4 : rw_cells psegs m4 (bv_unsigned sp + -80)
                  [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { eapply rw_cells_transport; [| exact MU4 | exact WM4 |].
    - eapply rw_cells_transport; [exact FR | exact MU13 | exact WM13 |].
      cbn [disjoint_from cells_size csize]. unfold sdh in HS0. clear - HS0 SPL HSR. repeat split; lia.
    - cbn [disjoint_from cells_size csize]. unfold sdh in SS. clear - SS SPL. repeat split; lia. }
  assert (ST4 : stk psegs m4 lo (bv_unsigned sp + -80)).
  { eapply stk_transport_disjoint; [| exact MU4 | exact WM4 |].
    - eapply stk_transport_disjoint; [exact ST | exact MU13 | exact WM13 |].
      cbn [disjoint_from]. unfold sdh in HS0. clear - HS0 SPL HSR. repeat split; lia.
    - cbn [disjoint_from]. unfold sdh in SS. clear - SS SPL. repeat split; lia. }
  assert (LBI : Z.of_nat (length (Stdio.to_bytes d)) = zlength d) by (unfold Stdio.to_bytes; rewrite length_map; reflexivity).
  assert (BI4 : bytes_at psegs m4 dp (Stdio.to_bytes d)).
  { eapply bytes_at_transport; [| exact MU4 |].
    - eapply bytes_at_transport; [exact BI | exact MU13 |]. rewrite LBI.
      apply (disj_blk L X S p dp (zlength d) _ BL DL0 (fun a Ha => proj2 (DFP a Ha))).
      apply Forall_cons; [cbn [fst snd]; split; [lia | right; lia] |].
      apply Forall_cons; [cbn [fst snd]; split; [lia | right; lia] |]. apply Forall_nil.
    - rewrite LBI. apply (disj_blk L X S p dp (zlength d) _ BL DL0 (fun a Ha => proj2 (DFP a Ha))).
      apply Forall_cons; [cbn [fst snd]; split; [lia | left; lia] |].
      apply Forall_cons; [cbn [fst snd]; split; [lia | left; lia] |].
      apply Forall_cons; [cbn [fst snd]; split; [lia | left; lia] |].
      apply Forall_cons; [cbn [fst snd]; split; [lia | left; lia] |]. apply Forall_nil. }
  assert (MU04 : munch ((bv_unsigned sp + -80, bv_unsigned sp) :: (ZdStmt2DU.strm_ivls L pv X ++ [(lo, bv_unsigned sp + -80)]))
                   m0 m4).
  { apply (munch_trans _ m0 m m4); [exact MU0|]. apply (munch_trans _ m m3 m4).
    - eapply munch_weaken; [| exact MU13]. apply (sub_strm L pv X S p lo sp _ BL).
      apply Forall_cons; [cbn [fst snd]; right; lia |].
      apply Forall_cons; [cbn [fst snd]; right; lia |]. apply Forall_nil.
    - eapply munch_weaken; [| exact MU4]. apply (sub_strm L pv X S p lo sp _ BL).
      apply Forall_cons; [cbn [fst snd]; left; lia |].
      apply Forall_cons; [cbn [fst snd]; left; lia |].
      apply Forall_cons; [cbn [fst snd]; left; lia |].
      apply Forall_cons; [cbn [fst snd]; left; lia |]. apply Forall_nil. }
  (* + 0x1c0 *)
  apply (sd_from_19c F fc m0 m4 L HA pv z1 X1 S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x1a0))) t0' t1' t2' d4 d5 d6 d7 (Z_to_bv 64 (zlength d))
           (Z_to_bv 64 dp) s6x s7x t3' t4' t5' t6' j 0 SA4 MI4 ST4 SPL ATL FR4 MU04 (wmono_trans psegs m0 m m4 WM0 WM14)
           SAP PVI DP0 DPL DFP SP63 PV63 BI4 DB DL W0 L0 PB).
  - intros i Hi. change (0 <= i < ds_hash_size X) in Hi.
    change (0 <= arr_get (arr_fill (arr_set (ds_head X) (ds_hash_size X - 1) NIL) 0 (ds_hash_size X - 1) 0) i < 65536).
    rewrite (ZdReset2U.clear_head_get (ds_head X) (ds_hash_size X) i) by lia. lia.
  - unfold FillWin6uA.BSI. change (0 - 2 ^ 62 <= 0 < 2 ^ 62). lia.
  - change (0 - 0 + ds_w_size X <= 2 ^ 62). lia.
  - lia.
  - change (0 < ds_w_size X). lia.
  - exact WSL.
Qed.

(** + 0x130 (zlib 1.4; + 0x100 at 1.3.1, whence the name): wrap := 0 (and s1 := &s->insert), the three paths of
    sd_cut, the return *)
Lemma sd_from_100 : forall (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) L HA pv z1 X0 S p gh (d : list Z) dp lo
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 s1x a0x a4 a5 a6 a7 s2x s5x s6x s7x t3 t4 t5 t6 : word) (j : list byte) (w : Z),
  ZdRepU.srep_at m L HA pv z1 X0 S p gh ->
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 608 <= bv_unsigned sp -> ATOP <= lo ->
  rw_cells psegs m (bv_unsigned sp + -80) (ZdSetDictRawU.sd_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  munch ((bv_unsigned sp + -80, bv_unsigned sp) :: (ZdStmt2DU.strm_ivls L pv X0 ++ [(lo, bv_unsigned sp + -80)])) m0 m ->
  wmono psegs m0 m ->
  ZdStmt2DU.stk_apart L pv X0 lo sp ->
  (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
  0 < dp -> dp + zlength d <= lo ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks X0) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun x => 0 <= x < 256) d -> zlength d < 2^32 ->
  ds_wrap X0 = w -> ds_lookahead X0 = 0 ->
  (forall i, 0 <= i < ds_w_size X0 -> 0 <= arr_get (ds_prev X0) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X0 -> 0 <= arr_get (ds_head X0) i < 65536) ->
  ds_block_start X0 <= ds_strstart X0 -> ds_strstart X0 - ds_block_start X0 <= 2 ^ 61 ->
  let c := ZdDeqDictU4.sd_cut (set_wrap X0 0) w d in
  let Y := setdict_outer (Z.to_nat (zlength (snd c) + 2))
             (fill_window (set_strm (fst c) (cstrm_of_call (mkZCall (snd c) 0 z1)))) in
  evt psegs
    (ZdSetDictRawU.sdr_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo 0
       (ZdStmt2DU.strm_ivls L pv X0 ++ [(lo, bv_unsigned sp + -80)]) m0
       (fun m' => ZdRepU.srep_at m' L HA pv (zstrm_of_cs (ds_strm Y)) (set_gzhead (sdf Y w) (ds_gzhead (fst c))) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1x a0x (Z_to_bv 64 dp)
             (Z_to_bv 64 (zlength d)) (Z_to_bv 64 pv) a4 a5 a6 a7 s2x (Z_to_bv 64 w) (Z_to_bv 64 pv) s5x s6x
             s7x s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x130))) fc None m (seg_rom psegs)).
Proof.
  intros F fc m0 m L HA pv z1 X0 S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         ra' t0 t1 t2 s1x a0x a4 a5 a6 a7 s2x s5x s6x s7x t3 t4 t5 t6 j w
         SA MI ST SPL ATL FR MU0 WM0 SAP PVI DP0 DPL DFP SP63 PV63 BI DB DL EW L0 PB HB BSS BSR.
  unfold ZdSetDictRawU.sd_frame in FR.
  cbv zeta.
  pose proof (zlength_nonneg d) as DL0.
  pose proof (proj1 ST) as LO0.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP0 & DI).
  pose proof DZ as (WBR & HBR & EWS & _).
  pose proof DI as (WRR & _).
  pose proof RG as (_ & _ & _ & _ & SSR & _).
  destruct WR as (WS1 & _).
  pose proof (ZdUpdU.stk_apart_ranges L pv X0 S p lo sp BL SAP) as (_ & SS & _).
  assert (WSR : 2^9 <= ds_w_size X0 <= 2^15) by (rewrite EWS; split; apply Z.pow_le_mono_r; clear - WBR; lia).
  assert (WRg : -2 <= w <= 2) by (rewrite <- EW; exact WRR).
  assert (BSI0 : FillWin6uA.BSI (set_wrap X0 0)).
  { unfold FillWin6uA.BSI. change (ds_strstart X0 - 2 ^ 62 <= ds_block_start X0 < 2 ^ 62). clear - BSS BSR SSR. lia. }
  unfold DS6u.ds6u_SIZE in *.
  sdh_disj.
  (* + 0x100: lw w_size ; sw zero, wrap ; the length test *)
  pose proof (DS6u.ds6u_w_size _ _ _ _ SC) as CW. pose proof (DS6u.ds6u_wrap _ _ _ _ SC) as CWR.
  change (ds_w_size (set_gzhead X0 gh)) with (ds_w_size X0) in CW.
  change (ds_wrap (set_gzhead X0 gh)) with (ds_wrap X0) in CWR. rewrite EW in CWR.
  unfold Segs6u.s6u_segs in CW, CWR.
  apply CellBridge.cell_ro_cells_C4 in CW; [| lia | lia].
  apply ZdSmallU.cell_rw_C4 with (S := S) in CWR; [| exact WS1 | lia | unfold DS6u.ds6u_SIZE; lia | lia].
  eapply (ZdSetDictRawU.sd_pre1 _ m F fc ra' gp tp t0 t1 t2 s1x a0x a4 a5 a6 a7 s2x s5x s6x s7x s8 s9 s10 s11 t3 t4 t5 t6
            (Z_to_bv 64 w) (bv_unsigned sp + -80) S dp (zlength d) pv w (ds_w_size X0) MI S0 SH ltac:(lia) ltac:(lia)
            ltac:(lia) CW CWR).
  intros m1 MI1 MU1 WM1 CWR1.
  pose proof (ZdSetDictSrU.srep_set_wrap0 m m1 L HA pv z1 X0 S p gh SA MU1 WM1 CWR1) as SA1.
  assert (FR1 : rw_cells psegs m1 (bv_unsigned sp + -80)
                  [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { eapply rw_cells_transport; [exact FR | exact MU1 | exact WM1 |].
    cbn [disjoint_from cells_size csize]. unfold sdh in SS. clear - SS SPL. repeat split; lia. }
  assert (ST1 : stk psegs m1 lo (bv_unsigned sp + -80)).
  { eapply stk_transport_disjoint; [exact ST | exact MU1 | exact WM1 |].
    cbn [disjoint_from]. unfold sdh in SS. clear - SS SPL. repeat split; lia. }
  assert (BI1 : bytes_at psegs m1 dp (Stdio.to_bytes d)).
  { eapply bytes_at_transport; [exact BI | exact MU1 |].
    replace (Z.of_nat (length (Stdio.to_bytes d))) with (zlength d)
      by (unfold Stdio.to_bytes; rewrite length_map; reflexivity).
    apply (disj_blk L X0 S p dp (zlength d) _ BL DL0 (fun a Ha => proj2 (DFP a Ha))).
    apply Forall_cons; [cbn [fst snd]; split; [lia | left; lia] |]. apply Forall_nil. }
  assert (MU01 : munch ((bv_unsigned sp + -80, bv_unsigned sp) :: (ZdStmt2DU.strm_ivls L pv X0 ++ [(lo, bv_unsigned sp + -80)]))
                   m0 m1).
  { apply (munch_trans _ m0 m m1); [exact MU0|].
    eapply munch_weaken; [| exact MU1]. apply (sub_strm L pv X0 S p lo sp _ BL).
    apply Forall_cons; [cbn [fst snd]; left; lia |]. apply Forall_nil. }
  pose proof (wmono_trans psegs m0 m m1 WM0 WM1) as WM01.
  split; [| split].
  - (* a short dictionary: + 0x1d8 *)
    intros LT a4'.
    assert (EC : ZdDeqDictU4.sd_cut (set_wrap X0 0) w d = (set_wrap X0 0, d)).
    { unfold ZdDeqDictU4.sd_cut. rewrite (proj2 (Z.leb_gt (ds_w_size (set_wrap X0 0)) (zlength d)) LT). reflexivity. }
    rewrite EC. cbn [fst snd].
    exact (ZdSetDictU3.sd_from_1b4 F fc m0 m1 L HA pv z1 (set_wrap X0 0) S p gh d dp lo
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra' t0 t1 t2 (Z_to_bv 64 (zlength d)) a4' a5 a6 a7
             s2x s5x s6x s7x t3 t4 t5 t6 j w SA1 MI1 ST1 SPL ATL FR1 MU01 WM01 SAP PVI DP0 DPL DFP SP63 PV63 BI1 DB DL eq_refl L0
             PB HB BSI0 ltac:(change (ds_strstart X0 - ds_block_start X0 + zlength d <= 2 ^ 62); clear - BSR DL; lia) WRg).
  - (* a long dictionary, wrap <> 0: + 0x1c0 *)
    intros GE W0n a4'.
    assert (EC : ZdDeqDictU4.sd_cut (set_wrap X0 0) w d
                 = (set_wrap X0 0, zskipn (zlength d - ds_w_size (set_wrap X0 0)) d)).
    { unfold ZdDeqDictU4.sd_cut. rewrite (proj2 (Z.leb_le (ds_w_size (set_wrap X0 0)) (zlength d)) GE).
      rewrite (proj2 (Z.eqb_neq w 0) W0n). reflexivity. }
    rewrite EC. cbn [fst snd].
    exact (sd_from_19c F fc m0 m1 L HA pv z1 (set_wrap X0 0) S p gh d dp lo
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra' t0 t1 t2 a4' a5 a6 a7 s2x s5x s6x s7x t3 t4 t5 t6 j w
             SA1 MI1 ST1 SPL ATL FR1 MU01 WM01 SAP PVI DP0 DPL DFP SP63 PV63 BI1 DB DL eq_refl L0 PB HB BSI0
             ltac:(change (ds_strstart X0 - ds_block_start X0 + ds_w_size X0 <= 2 ^ 62); clear - BSR WSR; lia) WRg
             ltac:(change (0 < ds_w_size X0); clear - WSR; lia) GE).
  - (* a long dictionary, wrap = 0: + 0x154 *)
    intros GE W00 a4'. rewrite W00.
    assert (EC : ZdDeqDictU4.sd_cut (set_wrap X0 0) 0 d =
                 (set_insert (set_block_start (set_strstart (clear_hash (set_wrap X0 0)) 0) 0) 0,
                  zskipn (zlength d - ds_w_size (set_insert (set_block_start (set_strstart (clear_hash (set_wrap X0 0)) 0) 0) 0)) d)).
    { unfold ZdDeqDictU4.sd_cut. rewrite (proj2 (Z.leb_le (ds_w_size (set_wrap X0 0)) (zlength d)) GE). reflexivity. }
    rewrite EC. cbn [fst snd].
    exact (sd_from_12c F fc m0 m1 L HA pv z1 (set_wrap X0 0) S p gh d dp lo
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra' t0 t1 t2 a4' a5 a6 a7 s2x s5x s6x s7x t3 t4 t5 t6 j
             SA1 MI1 ST1 SPL ATL FR1 MU01 WM01 SAP PVI DP0 DPL DFP SP63 PV63 BI1 DB DL eq_refl L0 PB GE).
Qed.

End Env.
