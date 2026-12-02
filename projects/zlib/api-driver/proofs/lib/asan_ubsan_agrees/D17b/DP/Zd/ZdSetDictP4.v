(*         (ZD2_P, deflateSetDictionary,           ): the P twin of                  , on ZdRepP's srep_at, from
   either wrap path to the return. wrap <> 1 (+ 0x114): wrap := 0 (ZdSetDictRawP.sd_pre0, ZdSetDictSrP.srep_set_wrap0),
   then the model's sd_cut (       's ZdDeqDictU4) as the code runs it: a short dictionary straight to + 0x194; a long
   one with wrap <> 0 through the tail (+ 0x180); a long one with wrap = 0 through CLEAR_HASH (+ 0x124: sd_clear,
   memset, ZdParamsP.srep_clear) and the zeroed insert / block_start / strstart (sd_mret, srep_set_szero), then the
   tail. wrap = 1 (+ 0xe4, after adler32): strm->adler := the checksum (sd_adst, ZdSetDictSrP.zsrep_adler / srep_zs),
   wrap := 0 (sd_pre1w), then the short or tail path (P skips CLEAR_HASH there). Each ends in ZdSetDictP3.sd_from_194.
   NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP F_memset.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p FillWin6Ap SetDict6pD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdCellsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDictU4.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdUpdP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSmallP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdFrameP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdParamsRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdParamsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdReset2P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictSrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictP3.
Import ListNotations.
(*      (             ): qualified LibRepP.x written D17b.DP.Tr2.LibRepP.x in full, because a same-named twin is loaded later through another import; nothing else changed *)
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation sdf := SetDict6pD.sdf.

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
  ZdRepP.dsk_blocks L X S p ->
  Forall (fun iv => (S <= fst iv /\ snd iv <= S + 5968)
                    \/ (DSLayout.p_head p <= fst iv /\ snd iv <= DSLayout.p_head p + 2 * arr_len (ds_head X))) Is ->
  sub_fp Is ((bv_unsigned sp + -64, bv_unsigned sp) :: (ZdStmt2DP.strm_ivls L pv X ++ [(lo, bv_unsigned sp + -64)])).
Proof.
  intros L pv X S p lo sp Is BLK HI x Hx.
  cbn [outside] in Hx. destruct Hx as (_ & Hx). apply ZdParamsP.outside_app_l in Hx.
  unfold ZdStmt2DP.strm_ivls in Hx. cbn [outside] in Hx. destruct Hx as (_ & Hx).
  pose proof (ZdParamsP.outside_blks L _ x Hx) as NB. clear Hx.
  induction Is as [|[l h] Is IH]; cbn [outside]; [exact I|].
  apply Forall_cons_iff in HI as [H1 H2]. cbn [fst snd] in H1.
  split; [| exact (IH H2)].
  intros Hin. apply NB. apply (ZdParamsP.blk_pts L X S p x BLK). lia.
Qed.

(** ... and apart from a range whose footprint (with the byte below) misses the stream's blocks *)
Lemma disj_blk : forall L X S p dp n (Is : list (Z * Z)), ZdRepP.dsk_blocks L X S p -> 0 <= n ->
  (forall a, dp - 1 <= a < dp + n -> ~ D17b.DP.Tr2.LibRepP.fp_blks L (LibInvD.def_blks X) a) ->
  Forall (fun iv => fst iv < snd iv /\ ((S <= fst iv /\ snd iv <= S + 5968)
                    \/ (DSLayout.p_head p <= fst iv /\ snd iv <= DSLayout.p_head p + 2 * arr_len (ds_head X)))) Is ->
  disjoint_from Is dp n.
Proof.
  intros L X S p dp n Is BLK Hn HF HI.
  induction Is as [|[l h] Is IH]; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in HI as [H1 H2]. cbn [fst snd] in H1. destruct H1 as [Hlh H1].
  split; [| exact (IH H2)].
  apply (ZdSetDictP3.fp_disj (D17b.DP.Tr2.LibRepP.fp_blks L (LibInvD.def_blks X)) l h dp n Hn HF); [| exact Hlh].
  intros x Hx. apply (ZdParamsP.blk_pts L X S p x BLK). lia.
Qed.

Section Env.
Context {rc : runConstT}.

(** + 0x12c (zlib 1.4; + 0x180 at 1.3.1, whence the name; a long dictionary, after the stores of its path): the
    tail, then sd_from_194. 1.4: a3 = w_size, s4 = &s->insert, the frame is s6 .. s0, ra *)
Lemma sd_from_180 : forall (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) L HA pv z1 X1 S p gh (d : list Z) dp lo
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 s1x a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6 : word) (w : Z),
  ZdRepP.srep_at m L HA pv z1 X1 S p gh ->
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 592 <= bv_unsigned sp -> ATOP <= lo ->
  rw_cells psegs m (bv_unsigned sp + -64) (ZdSetDictRawP.sd_frame ra s0 s1 s2 s3 s4 s5 s6) ->
  munch ((bv_unsigned sp + -64, bv_unsigned sp) :: (ZdStmt2DP.strm_ivls L pv X1 ++ [(lo, bv_unsigned sp + -64)])) m0 m ->
  wmono psegs m0 m ->
  ZdStmt2DP.stk_apart L pv X1 lo sp ->
  (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
  0 < dp -> dp + zlength d <= lo ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ D17b.DP.Tr2.LibRepP.fp_strm pv a /\ ~ D17b.DP.Tr2.LibRepP.fp_blks L (LibInvD.def_blks X1) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun x => 0 <= x < 256) d -> zlength d < 2^32 ->
  ds_wrap X1 = 0 -> ds_lookahead X1 = 0 ->
  (forall i, 0 <= i < ds_w_size X1 -> 0 <= arr_get (ds_prev X1) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X1 -> 0 <= arr_get (ds_head X1) i < 65536) ->
  -2 <= w <= 2 -> 0 < ds_w_size X1 -> ds_w_size X1 <= zlength d ->
  let d' := zskipn (zlength d - ds_w_size X1) d in
  let Y := setdict_outer (Z.to_nat (zlength d' + 2)) (fill_window (set_strm X1 (cstrm_of_call (mkZCall d' 0 z1)))) in
  evt psegs
    (ZdSetDictRawP.sdr_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo 0
       (ZdStmt2DP.strm_ivls L pv X1 ++ [(lo, bv_unsigned sp + -64)]) m0
       (fun m' => ZdRepP.srep_at m' L HA pv (zstrm_of_cs (ds_strm Y)) (set_gzhead (sdf Y w) (ds_gzhead X1)) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1x (Z_to_bv 64 pv) (Z_to_bv 64 dp)
             (Z_to_bv 64 (zlength d)) (Z_to_bv 64 (ds_w_size X1)) a4 a5 a6 a7 s2x (Z_to_bv 64 w) (Z_to_bv 64 (S + 5932))
             s5x s6x s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x12c))) fc None m (seg_rom psegs)).
Proof.
  intros F fc m0 m L HA pv z1 X1 S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         ra' t0 t1 t2 s1x a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6 w
         SA MI ST SPL ATL FR MU0 WM0 SAP PVI DP0 DPL DFP SP63 PV63 BI DB DL W0 L0 PB HB WRg WS0 WSL d' Y.
  pose proof (zlength_nonneg d) as DL0.
  eapply (ZdSetDictRawP.sd_tail _ m F fc ra' gp tp t0 t1 t2 (Z_to_bv 64 S) s1x (Z_to_bv 64 pv) a4 a5 a6 a7 s2x
            (Z_to_bv 64 w) (Z_to_bv 64 (S + 5932)) s5x s6x s7 s8 s9 s10 s11 t3 t4 t5 t6 (bv_unsigned sp + -64) dp (zlength d)
            (ds_w_size X1) WS0 WSL DL DP0 ltac:(clear - DPL SP63 SPL; lia)).
  assert (ELd : zlength d' = ds_w_size X1) by (unfold d'; rewrite zlength_zskipn by lia; lia).
  replace (Z_to_bv 64 (ds_w_size X1)) with (Z_to_bv 64 (zlength d')) by (rewrite ELd; reflexivity).
  apply (ZdSetDictP3.sd_from_194 F fc m0 m L HA pv z1 X1 S p gh d' (dp + (zlength d - ds_w_size X1)) lo
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra' t0 t1 t2 s1x (Z_to_bv 64 (zlength d')) a4 a5 a6 a7
           s2x s5x s6x t3 t4 t5 t6 w SA MI ST SPL ATL FR MU0 WM0 SAP PVI).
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
  - exact WRg.
Qed.

(** + 0x258 (zlib 1.4; + 0x124 at 1.3.1, whence the name; a long dictionary, wrap = 0): CLEAR_HASH (head[hash_size -
    1] = 0, memset of the rest; 1.4: its `slid = 0` store comes after the memset, with the next three), insert =
    block_start = strstart = 0, then sd_from_180 *)
Lemma sd_from_124 : forall (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) L HA pv z1 X S p gh (d : list Z) dp lo
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6 : word),
  ZdRepP.srep_at m L HA pv z1 X S p gh ->
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 592 <= bv_unsigned sp -> ATOP <= lo ->
  rw_cells psegs m (bv_unsigned sp + -64) (ZdSetDictRawP.sd_frame ra s0 s1 s2 s3 s4 s5 s6) ->
  munch ((bv_unsigned sp + -64, bv_unsigned sp) :: (ZdStmt2DP.strm_ivls L pv X ++ [(lo, bv_unsigned sp + -64)])) m0 m ->
  wmono psegs m0 m ->
  ZdStmt2DP.stk_apart L pv X lo sp ->
  (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
  0 < dp -> dp + zlength d <= lo ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ D17b.DP.Tr2.LibRepP.fp_strm pv a /\ ~ D17b.DP.Tr2.LibRepP.fp_blks L (LibInvD.def_blks X) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun x => 0 <= x < 256) d -> zlength d < 2^32 ->
  ds_wrap X = 0 -> ds_lookahead X = 0 ->
  (forall i, 0 <= i < ds_w_size X -> 0 <= arr_get (ds_prev X) i < 65536) ->
  ds_w_size X <= zlength d ->
  let X1 := set_insert (set_block_start (set_strstart (clear_hash X) 0) 0) 0 in
  let d' := zskipn (zlength d - ds_w_size X1) d in
  let Y := setdict_outer (Z.to_nat (zlength d' + 2)) (fill_window (set_strm X1 (cstrm_of_call (mkZCall d' 0 z1)))) in
  evt psegs
    (ZdSetDictRawP.sdr_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo 0
       (ZdStmt2DP.strm_ivls L pv X ++ [(lo, bv_unsigned sp + -64)]) m0
       (fun m' => ZdRepP.srep_at m' L HA pv (zstrm_of_cs (ds_strm Y)) (set_gzhead (sdf Y 0) (ds_gzhead X1)) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1x (Z_to_bv 64 pv) (Z_to_bv 64 dp)
             (Z_to_bv 64 (zlength d)) a3 a4 a5 a6 a7 s2x (Z_to_bv 64 0) (Z_to_bv 64 (S + 5932)) s5x s6x s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x258))) fc None m (seg_rom psegs)).
Proof.
  intros F fc m0 m L HA pv z1 X S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6
         SA MI ST SPL ATL FR MU0 WM0 SAP PVI DP0 DPL DFP SP63 PV63 BI DB DL W0 L0 PB WSL X1 d' Y.
  unfold ZdSetDictRawP.sd_frame in FR.
  pose proof (zlength_nonneg d) as DL0.
  pose proof (proj1 ST) as LO0.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP0 & DI).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HM2 & IS & _ & _ & _ & _ & _ & IH & HU & _).
  destruct WR as (WS1 & _ & _ & WH1 & _).
  pose proof (ZdUpdP.stk_apart_ranges L pv X S p lo sp BL SAP) as (_ & SS & _ & _ & HS0 & _).
  assert (WSR : 2^9 <= ds_w_size X <= 2^15) by (rewrite EWS; split; apply Z.pow_le_mono_r; clear - WBR; lia).
  assert (HSR : 2^8 <= ds_hash_size X <= 2^16) by (rewrite EHS; split; apply Z.pow_le_mono_r; clear - HBR; lia).
  unfold DS6p.ds6p_SIZE in *.
  rewrite EHL in WH1, HS0, IH, HU.
  assert (PH0 : 0 < DSLayout.p_head p) by (clear - IH; lia).
  clear IH.
  sdh_disj.
  (* the cells CLEAR_HASH reads and writes *)
  pose proof (DS6p.ds6p_hash_size _ _ _ _ SC) as CH. pose proof (DS6p.ds6p_head _ _ _ _ SC) as CHD.
  change (ds_hash_size (set_gzhead X gh)) with (ds_hash_size X) in CH.
  apply CellBridge.cell_ro_cells_C4 in CH; [| lia | lia]. apply CellBridge.cell_ro_cells_C8 in CHD; [| lia | lia].
  assert (HC : MemRel.cells psegs m (DSLayout.p_head p) 2 2 (ds_hash_size X) (arr_get (ds_head X))).
  { unfold DS6p.ds6p_headA in HD. rewrite <- EHL. exact HD. }
  assert (CLH : rw_cells psegs m (DSLayout.p_head p + 2 * (ds_hash_size X - 1))
                  [C2 (Z_to_bv 64 (arr_get (ds_head X) (ds_hash_size X - 1)))]).
  { eapply ZdParamsRawP.cell_rw_C2_inPP; [apply HC; lia | exact WH1 | lia | lia | lia]. }
  eapply (ZdSetDictRawP.sd_clear _ m F fc ra' gp tp t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x (Z_to_bv 64 0) (Z_to_bv 64 (S + 5932))
            s5x s6x s7 s8 s9 s10 s11
            t3 t4 t5 t6 (Z_to_bv 64 (arr_get (ds_head X) (ds_hash_size X - 1))) (bv_unsigned sp + -64) S dp (zlength d) pv
            (ds_hash_size X) (DSLayout.p_head p) MI S0 SH CH ltac:(lia) CHD PH0 ltac:(lia) CLH).
  intros m1 MI1 MU1 WM1 CL1.
  (* memset(head, 0, 2 * (hash_size - 1)) *)
  assert (HDP : MemRel.cells psegs m1 (DSLayout.p_head p) 2 2 (ds_hash_size X - 1) (arr_get (ds_head X))).
  { intros i Hi. eapply ZdFrameP.cell_munch; [apply HC; lia | exact MU1 | lia | lia |].
    cbn [disjoint_from]. split; [lia | exact I]. }
  assert (HCB : rw_cells psegs m1 (bv_unsigned (Z_to_bv 64 (DSLayout.p_head p)))
                  [CB (Z.to_nat (bv_unsigned (Z_to_bv 64 (2 * (ds_hash_size X - 1)))))
                      (u16_bytes (arr_get (ds_head X)) (Z.to_nat (ds_hash_size X - 1)))]).
  { rewrite !unsigned_lit by lia. apply cells2_CB; [exact HDP | lia | lia | lia |].
    eapply ZdFrameP.wr_at_sub; [eapply wr_at_transport; [exact WH1 | exact WM1] | lia ..]. }
  eapply evt_cut; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.F_memset.memset_spec; [exact HCB | exact MI1] |].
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
  pose proof (ZdSetDictSrP.srep_clear_head m m3 L HA pv z1 X S p gh SA MU13 WM13 (rw_C2z_cell m3 _ CL3) Z3) as SA3.
  (* + 0x290: insert = slid = block_start = strstart = 0 *)
  pose proof SA3 as SA3'.
  destruct SA3' as (_ & _ & _ & _ & _ & _ & SC3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (WS3 & _) & _ & _).
  (* zlib 1.4: slid's 4 bytes at S + 5960 as bytes (sd_mret's `sw zero,28(s4)` takes them) *)
  assert (WSL3 : wr_at psegs m3 (S + 5960) 4)
    by (eapply ZdFrameP.wr_at_sub; [exact WS3 | unfold DS6p.ds6p_SIZE; clear - S0 SH; lia ..]).
  destruct (ZdReset2P.junk_CB4 m3 (S + 5960) WSL3 ltac:(unfold sdh in IS; clear - IS; lia)) as (jsl & CSL3).
  pose proof (DS6p.ds6p_w_size _ _ _ _ SC3) as CW3. pose proof (DS6p.ds6p_insert _ _ _ _ SC3) as CI3.
  pose proof (DS6p.ds6p_block_start _ _ _ _ SC3) as CB3s. pose proof (DS6p.ds6p_strstart _ _ _ _ SC3) as CS3.
  apply CellBridge.cell_ro_cells_C4 in CW3; [| lia | lia].
  apply ZdSmallP.cell_rw_C4 with (S := S) in CI3; [| exact WS3 | lia | unfold DS6p.ds6p_SIZE; lia | lia].
  apply ZdUpdP.cell_rw_C8 with (S := S) in CB3s; [| exact WS3 | lia | unfold DS6p.ds6p_SIZE; lia | lia].
  apply ZdSmallP.cell_rw_C4 with (S := S) in CS3; [| exact WS3 | lia | unfold DS6p.ds6p_SIZE; lia | lia].
  eapply (ZdSetDictRawP.sd_mret _ m3 F fc (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x290))) gp tp t0' t1' t2'
            (Z_to_bv 64 (DSLayout.p_head p)) d1 d2 d3 d4 d5 d6 d7 (Z_to_bv 64 0) s6x s7 s8 s9 s10 s11 t3' t4' t5' t6'
            _ _ _ jsl (bv_unsigned sp + -64) S dp (zlength d) pv (ds_w_size X) MI3 S0 SH ltac:(lia) CW3 CI3 CSL3 CB3s CS3).
  intros m4 MI4 MU4 WM4 CI4 CSL4 CB4 CS4.
  pose proof (ZdSetDictSrP.srep_set_szero14 m3 m4 L HA pv z1 (ZdSetDictSrP.clear_head X) S p gh SA3 MU4 WM4 CI4 CSL4 CB4 CS4)
    as SA4.
  pose proof (wmono_trans psegs m m3 m4 WM13 WM4) as WM14.
  (* the frame, the stack, the dictionary and the write set at m4 *)
  assert (FR4 : rw_cells psegs m4 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { eapply rw_cells_transport; [| exact MU4 | exact WM4 |].
    - eapply rw_cells_transport; [exact FR | exact MU13 | exact WM13 |].
      cbn [disjoint_from cells_size csize]. unfold sdh in HS0. clear - HS0 SPL HSR. repeat split; lia.
    - cbn [disjoint_from cells_size csize]. unfold sdh in SS. clear - SS SPL. repeat split; lia. }
  assert (ST4 : stk psegs m4 lo (bv_unsigned sp + -64)).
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
  assert (MU04 : munch ((bv_unsigned sp + -64, bv_unsigned sp) :: (ZdStmt2DP.strm_ivls L pv X ++ [(lo, bv_unsigned sp + -64)]))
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
  (* + 0x12c *)
  apply (sd_from_180 F fc m0 m4 L HA pv z1 X1 S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x290))) t0' t1' t2' (Z_to_bv 64 pv) d4 d5 d6 d7
           (Z_to_bv 64 dp) (Z_to_bv 64 (zlength d)) s6x t3' t4' t5' t6' 0 SA4 MI4 ST4 SPL ATL FR4 MU04
           (wmono_trans psegs m0 m m4 WM0 WM14) SAP PVI DP0 DPL DFP SP63 PV63 BI4 DB DL W0 L0 PB).
  - intros i Hi. change (0 <= i < ds_hash_size X) in Hi.
    change (0 <= arr_get (arr_fill (arr_set (ds_head X) (ds_hash_size X - 1) NIL) 0 (ds_hash_size X - 1) 0) i < 65536).
    rewrite (ZdReset2P.clear_head_get (ds_head X) (ds_hash_size X) i) by lia. lia.
  - lia.
  - change (0 < ds_w_size X). lia.
  - exact WSL.
Qed.

(** zlib 1.4's P code has TWO copies of "lw w_size ; wrap := 0 ; the length test": at + 0x120 for wrap <> 0 (after
    adler32 when wrap = 1) and at + 0x24c for wrap = 0. sd_from_120 and sd_from_24c replace 1.3.1's sd_from_114 /
    sd_from_e4. *)

(** + 0x120 (wrap <> 0): wrap := 0, the two paths of sd_cut without CLEAR_HASH, the return *)
Lemma sd_from_120 : forall (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) L HA pv z1 X0 S p gh (d : list Z) dp lo
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6 : word) (w : Z),
  ZdRepP.srep_at m L HA pv z1 X0 S p gh ->
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 592 <= bv_unsigned sp -> ATOP <= lo ->
  rw_cells psegs m (bv_unsigned sp + -64) (ZdSetDictRawP.sd_frame ra s0 s1 s2 s3 s4 s5 s6) ->
  munch ((bv_unsigned sp + -64, bv_unsigned sp) :: (ZdStmt2DP.strm_ivls L pv X0 ++ [(lo, bv_unsigned sp + -64)])) m0 m ->
  wmono psegs m0 m ->
  ZdStmt2DP.stk_apart L pv X0 lo sp ->
  (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
  0 < dp -> dp + zlength d <= lo ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ D17b.DP.Tr2.LibRepP.fp_strm pv a /\ ~ D17b.DP.Tr2.LibRepP.fp_blks L (LibInvD.def_blks X0) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun x => 0 <= x < 256) d -> zlength d < 2^32 ->
  ds_wrap X0 = w -> ds_lookahead X0 = 0 ->
  (forall i, 0 <= i < ds_w_size X0 -> 0 <= arr_get (ds_prev X0) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X0 -> 0 <= arr_get (ds_head X0) i < 65536) ->
  w <> 0 ->
  let c := ZdDeqDictU4.sd_cut (set_wrap X0 0) w d in
  let Y := setdict_outer (Z.to_nat (zlength (snd c) + 2))
             (fill_window (set_strm (fst c) (cstrm_of_call (mkZCall (snd c) 0 z1)))) in
  evt psegs
    (ZdSetDictRawP.sdr_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo 0
       (ZdStmt2DP.strm_ivls L pv X0 ++ [(lo, bv_unsigned sp + -64)]) m0
       (fun m' => ZdRepP.srep_at m' L HA pv (zstrm_of_cs (ds_strm Y)) (set_gzhead (sdf Y w) (ds_gzhead (fst c))) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1x (Z_to_bv 64 pv) (Z_to_bv 64 dp)
             (Z_to_bv 64 (zlength d)) a3 a4 a5 a6 a7 s2x (Z_to_bv 64 w) (Z_to_bv 64 (S + 5932)) s5x s6x s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x120))) fc None m (seg_rom psegs)).
Proof.
  intros F fc m0 m L HA pv z1 X0 S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6 w
         SA MI ST SPL ATL FR MU0 WM0 SAP PVI DP0 DPL DFP SP63 PV63 BI DB DL EW L0 PB HB W0n.
  unfold ZdSetDictRawP.sd_frame in FR.
  cbv zeta.
  pose proof (zlength_nonneg d) as DL0.
  pose proof (proj1 ST) as LO0.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP0 & DI).
  pose proof DZ as (WBR & HBR & EWS & _).
  pose proof DI as (WRR & _).
  destruct WR as (WS1 & _).
  pose proof (ZdUpdP.stk_apart_ranges L pv X0 S p lo sp BL SAP) as (_ & SS & _).
  assert (WSR : 2^9 <= ds_w_size X0 <= 2^15) by (rewrite EWS; split; apply Z.pow_le_mono_r; clear - WBR; lia).
  assert (WRg : -2 <= w <= 2) by (rewrite <- EW; exact WRR).
  unfold DS6p.ds6p_SIZE in *.
  sdh_disj.
  (* + 0x120: lw w_size ; sw zero, wrap ; the length test *)
  pose proof (DS6p.ds6p_w_size _ _ _ _ SC) as CW. pose proof (DS6p.ds6p_wrap _ _ _ _ SC) as CWR.
  change (ds_w_size (set_gzhead X0 gh)) with (ds_w_size X0) in CW.
  change (ds_wrap (set_gzhead X0 gh)) with (ds_wrap X0) in CWR. rewrite EW in CWR.
  apply CellBridge.cell_ro_cells_C4 in CW; [| lia | lia].
  apply ZdSmallP.cell_rw_C4 with (S := S) in CWR; [| exact WS1 | lia | unfold DS6p.ds6p_SIZE; lia | lia].
  eapply (ZdSetDictRawP.sd_pren _ m F fc ra' gp tp t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x (Z_to_bv 64 w) (Z_to_bv 64 (S + 5932))
            s5x s6x s7 s8 s9 s10 s11 t3 t4 t5 t6
            (Z_to_bv 64 w) (bv_unsigned sp + -64) S dp (zlength d) pv (ds_w_size X0) MI S0 SH ltac:(lia) ltac:(lia) CW CWR).
  intros m1 MI1 MU1 WM1 CWR1.
  pose proof (ZdSetDictSrP.srep_set_wrap0 m m1 L HA pv z1 X0 S p gh SA MU1 WM1 CWR1) as SA1.
  assert (FR1 : rw_cells psegs m1 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { eapply rw_cells_transport; [exact FR | exact MU1 | exact WM1 |].
    cbn [disjoint_from cells_size csize]. unfold sdh in SS. clear - SS SPL. repeat split; lia. }
  assert (ST1 : stk psegs m1 lo (bv_unsigned sp + -64)).
  { eapply stk_transport_disjoint; [exact ST | exact MU1 | exact WM1 |].
    cbn [disjoint_from]. unfold sdh in SS. clear - SS SPL. repeat split; lia. }
  assert (BI1 : bytes_at psegs m1 dp (Stdio.to_bytes d)).
  { eapply bytes_at_transport; [exact BI | exact MU1 |].
    replace (Z.of_nat (length (Stdio.to_bytes d))) with (zlength d)
      by (unfold Stdio.to_bytes; rewrite length_map; reflexivity).
    apply (disj_blk L X0 S p dp (zlength d) _ BL DL0 (fun a Ha => proj2 (DFP a Ha))).
    apply Forall_cons; [cbn [fst snd]; split; [lia | left; lia] |]. apply Forall_nil. }
  assert (MU01 : munch ((bv_unsigned sp + -64, bv_unsigned sp) :: (ZdStmt2DP.strm_ivls L pv X0 ++ [(lo, bv_unsigned sp + -64)]))
                   m0 m1).
  { apply (munch_trans _ m0 m m1); [exact MU0|].
    eapply munch_weaken; [| exact MU1]. apply (sub_strm L pv X0 S p lo sp _ BL).
    apply Forall_cons; [cbn [fst snd]; left; lia |]. apply Forall_nil. }
  pose proof (wmono_trans psegs m0 m m1 WM0 WM1) as WM01.
  split.
  - (* a short dictionary: + 0x140 *)
    intros LT.
    assert (EC : ZdDeqDictU4.sd_cut (set_wrap X0 0) w d = (set_wrap X0 0, d)).
    { unfold ZdDeqDictU4.sd_cut. rewrite (proj2 (Z.leb_gt (ds_w_size (set_wrap X0 0)) (zlength d)) LT). reflexivity. }
    rewrite EC. cbn [fst snd].
    exact (ZdSetDictP3.sd_from_194 F fc m0 m1 L HA pv z1 (set_wrap X0 0) S p gh d dp lo
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra' t0 t1 t2 s1x (Z_to_bv 64 (ds_w_size X0)) a4 a5 a6 a7
             s2x s5x s6x t3 t4 t5 t6 w SA1 MI1 ST1 SPL ATL FR1 MU01 WM01 SAP PVI DP0 DPL DFP SP63 PV63 BI1 DB DL eq_refl L0
             PB HB WRg).
  - (* a long dictionary: the tail at + 0x12c *)
    intros GE.
    assert (EC : ZdDeqDictU4.sd_cut (set_wrap X0 0) w d
                 = (set_wrap X0 0, zskipn (zlength d - ds_w_size (set_wrap X0 0)) d)).
    { unfold ZdDeqDictU4.sd_cut. rewrite (proj2 (Z.leb_le (ds_w_size (set_wrap X0 0)) (zlength d)) GE).
      rewrite (proj2 (Z.eqb_neq w 0) W0n). reflexivity. }
    rewrite EC. cbn [fst snd].
    exact (sd_from_180 F fc m0 m1 L HA pv z1 (set_wrap X0 0) S p gh d dp lo
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra' t0 t1 t2 s1x a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6 w
             SA1 MI1 ST1 SPL ATL FR1 MU01 WM01 SAP PVI DP0 DPL DFP SP63 PV63 BI1 DB DL eq_refl L0 PB HB WRg
             ltac:(change (0 < ds_w_size X0); clear - WSR; lia) GE).
Qed.

(** + 0x24c (wrap = 0, block_start = strstart): wrap := 0, a short dictionary to + 0x140, a long one through
    CLEAR_HASH (sd_from_124), the return *)
Lemma sd_from_24c : forall (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) L HA pv z1 X0 S p gh (d : list Z) dp lo
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6 : word),
  ZdRepP.srep_at m L HA pv z1 X0 S p gh ->
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 592 <= bv_unsigned sp -> ATOP <= lo ->
  rw_cells psegs m (bv_unsigned sp + -64) (ZdSetDictRawP.sd_frame ra s0 s1 s2 s3 s4 s5 s6) ->
  munch ((bv_unsigned sp + -64, bv_unsigned sp) :: (ZdStmt2DP.strm_ivls L pv X0 ++ [(lo, bv_unsigned sp + -64)])) m0 m ->
  wmono psegs m0 m ->
  ZdStmt2DP.stk_apart L pv X0 lo sp ->
  (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
  0 < dp -> dp + zlength d <= lo ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ D17b.DP.Tr2.LibRepP.fp_strm pv a /\ ~ D17b.DP.Tr2.LibRepP.fp_blks L (LibInvD.def_blks X0) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun x => 0 <= x < 256) d -> zlength d < 2^32 ->
  ds_wrap X0 = 0 -> ds_lookahead X0 = 0 ->
  (forall i, 0 <= i < ds_w_size X0 -> 0 <= arr_get (ds_prev X0) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X0 -> 0 <= arr_get (ds_head X0) i < 65536) ->
  let c := ZdDeqDictU4.sd_cut (set_wrap X0 0) 0 d in
  let Y := setdict_outer (Z.to_nat (zlength (snd c) + 2))
             (fill_window (set_strm (fst c) (cstrm_of_call (mkZCall (snd c) 0 z1)))) in
  evt psegs
    (ZdSetDictRawP.sdr_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo 0
       (ZdStmt2DP.strm_ivls L pv X0 ++ [(lo, bv_unsigned sp + -64)]) m0
       (fun m' => ZdRepP.srep_at m' L HA pv (zstrm_of_cs (ds_strm Y)) (set_gzhead (sdf Y 0) (ds_gzhead (fst c))) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1x (Z_to_bv 64 pv) (Z_to_bv 64 dp)
             (Z_to_bv 64 (zlength d)) a3 a4 a5 a6 a7 s2x (Z_to_bv 64 0) (Z_to_bv 64 (S + 5932)) s5x s6x s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x24c))) fc None m (seg_rom psegs)).
Proof.
  intros F fc m0 m L HA pv z1 X0 S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6
         SA MI ST SPL ATL FR MU0 WM0 SAP PVI DP0 DPL DFP SP63 PV63 BI DB DL EW L0 PB HB.
  unfold ZdSetDictRawP.sd_frame in FR.
  cbv zeta.
  pose proof (zlength_nonneg d) as DL0.
  pose proof (proj1 ST) as LO0.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP0 & DI).
  pose proof DZ as (WBR & HBR & EWS & _).
  destruct WR as (WS1 & _).
  pose proof (ZdUpdP.stk_apart_ranges L pv X0 S p lo sp BL SAP) as (_ & SS & _).
  assert (WSR : 2^9 <= ds_w_size X0 <= 2^15) by (rewrite EWS; split; apply Z.pow_le_mono_r; clear - WBR; lia).
  unfold DS6p.ds6p_SIZE in *.
  sdh_disj.
  (* + 0x24c: lw w_size ; sw zero, wrap ; the length test *)
  pose proof (DS6p.ds6p_w_size _ _ _ _ SC) as CW. pose proof (DS6p.ds6p_wrap _ _ _ _ SC) as CWR.
  change (ds_w_size (set_gzhead X0 gh)) with (ds_w_size X0) in CW.
  change (ds_wrap (set_gzhead X0 gh)) with (ds_wrap X0) in CWR. rewrite EW in CWR.
  apply CellBridge.cell_ro_cells_C4 in CW; [| lia | lia].
  apply ZdSmallP.cell_rw_C4 with (S := S) in CWR; [| exact WS1 | lia | unfold DS6p.ds6p_SIZE; lia | lia].
  eapply (ZdSetDictRawP.sd_pre0 _ m F fc ra' gp tp t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x (Z_to_bv 64 0) (Z_to_bv 64 (S + 5932))
            s5x s6x s7 s8 s9 s10 s11 t3 t4 t5 t6
            (Z_to_bv 64 0) (bv_unsigned sp + -64) S dp (zlength d) pv (ds_w_size X0) MI S0 SH ltac:(lia) ltac:(lia) CW CWR).
  intros m1 MI1 MU1 WM1 CWR1.
  pose proof (ZdSetDictSrP.srep_set_wrap0 m m1 L HA pv z1 X0 S p gh SA MU1 WM1 CWR1) as SA1.
  assert (FR1 : rw_cells psegs m1 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { eapply rw_cells_transport; [exact FR | exact MU1 | exact WM1 |].
    cbn [disjoint_from cells_size csize]. unfold sdh in SS. clear - SS SPL. repeat split; lia. }
  assert (ST1 : stk psegs m1 lo (bv_unsigned sp + -64)).
  { eapply stk_transport_disjoint; [exact ST | exact MU1 | exact WM1 |].
    cbn [disjoint_from]. unfold sdh in SS. clear - SS SPL. repeat split; lia. }
  assert (BI1 : bytes_at psegs m1 dp (Stdio.to_bytes d)).
  { eapply bytes_at_transport; [exact BI | exact MU1 |].
    replace (Z.of_nat (length (Stdio.to_bytes d))) with (zlength d)
      by (unfold Stdio.to_bytes; rewrite length_map; reflexivity).
    apply (disj_blk L X0 S p dp (zlength d) _ BL DL0 (fun a Ha => proj2 (DFP a Ha))).
    apply Forall_cons; [cbn [fst snd]; split; [lia | left; lia] |]. apply Forall_nil. }
  assert (MU01 : munch ((bv_unsigned sp + -64, bv_unsigned sp) :: (ZdStmt2DP.strm_ivls L pv X0 ++ [(lo, bv_unsigned sp + -64)]))
                   m0 m1).
  { apply (munch_trans _ m0 m m1); [exact MU0|].
    eapply munch_weaken; [| exact MU1]. apply (sub_strm L pv X0 S p lo sp _ BL).
    apply Forall_cons; [cbn [fst snd]; left; lia |]. apply Forall_nil. }
  pose proof (wmono_trans psegs m0 m m1 WM0 WM1) as WM01.
  split.
  - (* a short dictionary: + 0x140 *)
    intros LT.
    assert (EC : ZdDeqDictU4.sd_cut (set_wrap X0 0) 0 d = (set_wrap X0 0, d)).
    { unfold ZdDeqDictU4.sd_cut. rewrite (proj2 (Z.leb_gt (ds_w_size (set_wrap X0 0)) (zlength d)) LT). reflexivity. }
    rewrite EC. cbn [fst snd].
    exact (ZdSetDictP3.sd_from_194 F fc m0 m1 L HA pv z1 (set_wrap X0 0) S p gh d dp lo
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra' t0 t1 t2 s1x (Z_to_bv 64 (ds_w_size X0)) a4 a5 a6 a7
             s2x s5x s6x t3 t4 t5 t6 0 SA1 MI1 ST1 SPL ATL FR1 MU01 WM01 SAP PVI DP0 DPL DFP SP63 PV63 BI1 DB DL eq_refl L0
             PB HB ltac:(lia)).
  - (* a long dictionary: CLEAR_HASH at + 0x258 *)
    intros GE.
    assert (EC : ZdDeqDictU4.sd_cut (set_wrap X0 0) 0 d =
                 (set_insert (set_block_start (set_strstart (clear_hash (set_wrap X0 0)) 0) 0) 0,
                  zskipn (zlength d - ds_w_size (set_insert (set_block_start (set_strstart (clear_hash (set_wrap X0 0)) 0) 0) 0)) d)).
    { unfold ZdDeqDictU4.sd_cut. rewrite (proj2 (Z.leb_le (ds_w_size (set_wrap X0 0)) (zlength d)) GE). reflexivity. }
    rewrite EC. cbn [fst snd].
    exact (sd_from_124 F fc m0 m1 L HA pv z1 (set_wrap X0 0) S p gh d dp lo
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra' t0 t1 t2 s1x (Z_to_bv 64 (ds_w_size X0)) a4 a5 a6 a7 s2x
             s5x s6x t3 t4 t5 t6 SA1 MI1 ST1 SPL ATL FR1 MU01 WM01 SAP PVI DP0 DPL DFP SP63 PV63 BI1 DB DL eq_refl L0 PB GE).
Qed.


End Env.
