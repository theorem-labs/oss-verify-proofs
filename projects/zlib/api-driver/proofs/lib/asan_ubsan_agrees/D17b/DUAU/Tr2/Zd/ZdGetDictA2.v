(*                      (                                         ; owner             ;                   ,              ):
   AU                                = relabel_au r14 (                 , TOOLS         ) of the placed DUA r2
   D17b/DUA/Tr2/Zd/ZdGetDictA2.v (        , replay 0; walk-free: no zstep, no deflateGetDictionary pc), 0 REVIEW lines.
   Theorem deflateGetDictionary_stmtA2_ok : ZdStmt2GDA.deflateGetDictionary_stmtA2 (the placed AU contract, word for word)
   and deflateGetDictionary_stmtA_ok : ZdStmt2A.deflateGetDictionary_stmtA, as in the DUA text. BY HAND: the walk's runtime
   bound. The DUA text turns the contract's dictionary / dictLength disjunction (img_hi or dsl.c's statics band) into
   A_igdStmt.AGD_RT_HI <= dp / lp; on AU that is AddrAU.seg3_hi, above the band, so here it is my AU ZdGetDictA1's bound
   (AddrAU.d__ZN6__asan11kHighMemEndE + 24, the end of A_hclearA.rt_cellsA_munch's window, below the band; the same bound
   as             's Zi/A_igdStmt2.AGD_RT_HI2 and AU A_dkitF.rt_cellsA_hi), at l.157-159 / 321 / 335 of the DUA text. *)
(*                          (                      ,                   /       ; C5 group A09, GETD; api r2         
   ASAN, pin         , lps         ): D17b/DUA/Tr2/Zd/ZdGetDictA2.v = the r2 port of         D17b/DUA/Zd/ZdGetDictA2.v
   (replay 0). Base:           's               then              (                   );                 no row. r2
   changes, for           's GETD band edition (D17b/DUA/Tr2/Zd/ZdStmt2GDA         , the     's       ):
   agd_twinA's dp / lp premises are ZdStmt2GDA's band disjunctions (above the image OR inside dsl.c's statics band),
   turned at once into the AGD_RT_HI bounds the walk uses (no new disjunction for lia); NEW Theorem
   deflateGetDictionary_stmtA2_ok : ZdStmt2GDA.deflateGetDictionary_stmtA2 (the a1 proof of the 11-15 statement, whose
   premises are the same but those two); the 11-15 name deflateGetDictionary_stmtA_ok : ZdStmt2A.deflateGetDictionary_stmtA
   kept, now by ZdStmt2GDA.deflateGetDictionary_stmtA2_to. Symbol plus offset only. *)
(*              (ASan deflate, deflateGetDictionary's whole call, part 2,           ): GETDICT,
   ZdStmt2A.deflateGetDictionary_stmtA (r2) for srep_defA (U's ZdDictU and ZdLiftU.deflateGetDictionary_lift, on this
   image). agd_twinA: the call on the twin at its witnesses (ZdGetDictA1.agd_walkA; the window's bytes from the
   representation's window cells; the copy's stack-window shadow dropped from the write set, zero before and after,
   ZdLiftKitA.munch_drop_shA; the representation kept, ZdLiftKitA.srep_keepA); the lift with        's
   ZdDeqSmallU.deq_getdict_ok under patch 13x's guard. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a DS6a RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt A_igdF A_igdStmt A_rkKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA ShadowKitA A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdRepLawsA ZdDeflRepA ZdStmtA ZdStmt2A A_ckitF A_dkitF ZdPendingA2 ZdGetDictA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmt2GDA.   (* r2: the GETD band edition (          ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqSmallU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*         (zlib 1.4): a model text on the new Require path (spec/zmodel/DeflateDeq's #[global] Opaque) leaves
   arr_slice opaque; agd_twinA unfolds the dictionary's slice *)
#[local] Transparent arr_slice.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

(* ===================================================================== *)
(** ** the model and the window's bytes (U's ZdDictU, on this image) *)

Lemma gdm_okA : forall ds, deflateStateCheck ds = false ->
  deflateGetDictionary_m ds
  = (Z_OK, arr_slice (ds_window ds) (ds_strstart ds + ds_lookahead ds - Z.min (ds_strstart ds + ds_lookahead ds) (ds_w_size ds))
                     (Z.min (ds_strstart ds + ds_lookahead ds) (ds_w_size ds))).
Proof. intros ds C. unfold deflateGetDictionary_m. rewrite C. reflexivity. Qed.

(** a one-byte E1 cell as a byte block *)
Lemma byte_of_cellA : forall (m : mem) a v, MemRel.cell psegs m a 1 v -> 0 <= a -> a + 1 <= 2^64 ->
  bytes_at psegs m a [Z_to_bv 8 v].
Proof.
  intros m a v C H0 H1. apply CellBridge.cell_ov in C.
  apply (CellBridge.ov_bytes_at psegs m [Z_to_bv 8 v] a H0 ltac:(cbn; lia)). exact C.
Qed.

(** a slice of the window's byte cells as one byte block *)
Lemma win_bytesA : forall (m : mem) P (w : arr) n off,
  (forall i, 0 <= i < arr_len w -> MemRel.cell psegs m (P + 1 * i) 1 (arr_get w i)) ->
  0 <= off -> off + Z.of_nat n <= arr_len w -> 0 <= P -> P + arr_len w <= 2^64 ->
  bytes_at psegs m (P + off) (Stdio.to_bytes (arr_slice_nat w off n)).
Proof.
  intros m P w n. induction n as [|n IH]; intros off C H0 H1 HP HPw.
  - cbn. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [arr_slice_nat]. unfold Stdio.to_bytes. cbn [map].
    change (Z_to_bv 8 (arr_get w off) :: map (Z_to_bv 8) (arr_slice_nat w (off + 1) n))
      with ([Z_to_bv 8 (arr_get w off)] ++ map (Z_to_bv 8) (arr_slice_nat w (off + 1) n)).
    apply (proj2 (bytes_at_app psegs m (P + off) _ _)). split.
    + apply byte_of_cellA; [replace (P + off) with (P + 1 * off) by lia; apply C; lia | lia | lia].
    + cbn [length]. replace (P + off + Z.of_nat 1) with (P + (off + 1)) by lia. apply IH; [exact C | lia | lia | lia | lia].
Qed.

Lemma slice_bytesA : forall (w : arr) n off, (forall i, off <= i < off + Z.of_nat n -> 0 <= arr_get w i < 256) ->
  Forall (fun b => 0 <= b < 256) (arr_slice_nat w off n).
Proof.
  intros w n. induction n as [|n IH]; intros off H; cbn [arr_slice_nat]; constructor.
  - apply H. lia.
  - apply IH. intros i Hi. apply H. lia.
Qed.

Lemma rw_CB_joinA : forall (m : mem) a n1 n2 l1 l2,
  rw_cells psegs m a [CB n1 l1] -> rw_cells psegs m (a + Z.of_nat n1) [CB n2 l2] -> rw_cells psegs m a [CB n1 l1; CB n2 l2].
Proof.
  intros m a n1 n2 l1 l2 ((WF1 & B1) & W1) ((WF2 & B2) & W2).
  cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in WF1, B1, W1, WF2, B2, W2.
  rewrite app_nil_r in B1, B2. rewrite Nat.add_0_r in W1, W2. destruct WF1 as (L1 & _). destruct WF2 as (L2 & _).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact L1|]. split; [exact L2 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply (proj2 (bytes_at_app psegs m a _ _)). rewrite L1. split; assumption.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. pose proof W1 as (A0 & A1 & WA1). pose proof W2 as (B0 & B1' & WB2).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_ge_dec i (Z.of_nat n1)) as [Hl|Hg]; [apply WA1; lia|].
    replace (a + i) with (a + Z.of_nat n1 + (i - Z.of_nat n1)) by lia. apply WB2. lia.
Qed.

Lemma rw_CB0A : forall (m : mem) a, 0 <= a <= 2^64 -> rw_cells psegs m a [CB 0 []].
Proof.
  intros m a H. split; [split|].
  - cbn. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [cells_size csize]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

Section GD.
Context {rc : runConstT}.

(** deflateGetDictionary on the twin [X] at its witnesses *)
Theorem agd_twinA : forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv dp lp dcap : Z) (z : zstrm) (X : deflate_state) (junk : list byte) (jl : word) za zf hdr S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  ZdStmtA.zd_preA m lo sp ra fc ZdStmt2A.GETDICT_STACK_A -> ZdStmtA.stk_apartA L pv X lo sp ->
  ZdStmtA.zd_fpA RNG m L pv X sp ZdStmt2A.GETDICT_STACK_A ->
  rw_cells psegs m dp [CB (Z.to_nat dcap) junk] -> 32768 <= dcap < 2^32 -> 0 < dp ->
  rw_cells psegs m lp [C4 jl] -> lp mod 4 = 0 ->
  (AddrAU.img_hi <= dp \/ (AddrAU.d_fa_n <= dp /\ dp + dcap <= AddrAU.d_environ)) ->   (* r2: ZdStmt2GDA's GETD band *)
  (AddrAU.img_hi <= lp \/ (AddrAU.d_fa_n <= lp /\ lp + 4 <= AddrAU.d_environ)) ->
  (dp + dcap <= lo \/ bv_unsigned sp <= dp) -> (lp + 4 <= lo \/ bv_unsigned sp <= lp) ->
  (forall a, (dp <= a < dp + dcap \/ lp <= a < lp + 4) ->
             ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA X) a) ->
  (lp + 4 <= dp \/ dp + dcap <= lp) ->
  ZdStmtA.slice_okA RNG m dp dcap -> ZdStmtA.slice_okA RNG m lp 4 ->
  ds_strstart X + ds_lookahead X <= ds_high_water X -> deflateStateCheck X = false ->
  evtF psegs RNG
    (fun ms' => let '(rcv, d) := deflateGetDictionary_m X in
       ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
         [(dp, dp + dcap); (lp, lp + 4)] ZdStmt2A.GETDICT_STACK_A m rcv
         (fun m' => ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z X S p gh
                    /\ rw_cells psegs m' lp [C4 (if rcv =? Z_OK then Z_to_bv 64 (zlength d) else jl)]
                    /\ zlength d <= dcap /\ Forall (fun b => 0 <= b < 256) d
                    /\ exists junk', rw_cells psegs m' dp [CB (length d) (Stdio.to_bytes d);
                                                          CB (Z.to_nat (dcap - zlength d)) junk']) ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ZdStmt2A.A_DEFLATEGETDICTIONARY) fc None m (seg_rom psegs)).
Proof.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv dp lp dcap z X junk jl za zf hdr S p gh SA H0 ZA ZF (MI & RTC & ST & SPL & LIH & LHM & SP47 & SP16 & SSH & RA2 & FRM)
    SAP (RI & RS & RF & RV & RB) DST DCR DP0 CLP LP4 DPI LPI DPS LPS IAP LDP SLD SLL GD CHK.
  unfold ZdStmtA.stk_apartA in SAP.
  unfold ZdStmt2A.GETDICT_STACK_A in SPL, SSH, RF.
  (* r2 (ZdStmt2GDA's band): above the image OR in dsl.c's statics band; both lie above the runtime-data pages, which is
     all the walk uses (ZdGetDictA1: A_igdStmt.AGD_RT_HI), so DPI / LPI become that one bound (no new disjunction) *)
  assert (DPIr : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__ZN6__asan11kHighMemEndE + 24) <= dp) by (clear - DPI; lia).   (* AU: the walk's literal bound *)
  assert (LPIr : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__ZN6__asan11kHighMemEndE + 24) <= lp) by (clear - LPI; lia).
  clear DPI LPI. rename DPIr into DPI, LPIr into LPI.
  (* every disjunction hidden from lia (it case-splits each visible one); unhidden only where needed *)
  hide DPS. hide LPS. hide LDP.
  set (spz := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (proj1 (ZdModelU.deflateStateCheck_false X) CHK) as SOK.
  (* the representation's parts *)
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof ZS as ZS0. destruct ZS0 as (CST & CZA & CZF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof DI as DI0.
  destruct DI0 as (_ & _ & _ & _ & _ & _ & SS0 & LA0 & _ & _ & SIH & S47 & SAM & _ & WIH & W47 & WAM & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & STI & STA & HW0 & _).
  rewrite PS in STI, STA.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof DZ as (WB & HBr & EWS & _ & EHS & _ & _ & ELB & EWSz & LW & LP & LH & LB & _).
  assert (WSR : 512 <= ds_w_size X <= 32768).
  { rewrite EWS. split; [change 512 with (2 ^ 9) | change 32768 with (2 ^ 15)]; apply Z.pow_le_mono_r; lia. }
  assert (HS8 : 256 <= ds_hash_size X) by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; clear - HBr; lia).
  assert (LB0 : 0 < ds_lit_bufsize X) by (rewrite ELB; apply Z.pow_pos_nonneg; clear - HBr; lia).
  assert (SLR : ds_strstart X + ds_lookahead X <= 2 * ds_w_size X) by (clear - GD HW0 EWSz; lia).
  set (ss := ds_strstart X) in *. set (la := ds_lookahead X) in *. set (ws := ds_w_size X) in *.
  set (len := Z.min (ss + la) ws) in *.
  assert (LENR : 0 <= len <= ws /\ len <= ss + la) by (unfold len; clear - SS0 LA0 WSR; lia).
  pose proof BL as BL0. destruct BL0 as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0.
  change ZdRepA.DS_SIZE_A with 5968 in GS, AP0.
  cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & _).
  apply Forall_cons_iff in AV as [AVS _]. cbn [fst snd] in AVS.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IS GS) as KS.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IW GW) as KW.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IP GP) as KP.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IH GH) as KH.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IB GB) as KB.
  assert (KV : pv >= spz \/ pv + 112 <= lo).
  { unfold ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [SV _]. cbn [fst snd] in SV. exact SV. }
  hide KS. hide KW. hide KP. hide KH. hide KB. hide KV. hide AVS.
  (* the dictionary and dictLength against the stream, the struct and every block *)
  assert (AXW : forall c k b Y n, 0 < k -> (forall a, c <= a < c + k -> ~ LibRepA.fp_blksA L (LibRepA.def_blksA X) a) ->
                  In b (LibRepA.def_blksA X) -> ZRepA.grant_atA hdr L b Y n -> 0 < n -> c + k <= Y \/ Y + n <= c).
  { intros c k b Y n Hk HF Hb G Hn. apply ZdPendingA2.apart_ivA; [exact Hk | exact Hn |]. intros x Hx Hy. apply (HF x Hx).
    exact (ZdLiftKit2A.grant_fpA hdr L _ b Y n x H0 Hb G Hy). }
  assert (AXV : forall c k, 0 < k -> (forall a, c <= a < c + k -> ~ LibRepA.fp_strmA pv a) -> c + k <= pv \/ pv + 112 <= c).
  { intros c k Hk HF. apply ZdPendingA2.apart_ivA; [exact Hk | clear; lia |]. intros x Hx Hv. apply (HF x Hx). exact Hv. }
  assert (NS : 0 < 5968) by (clear; lia).
  assert (NW : 0 < arr_len (ds_window X)) by (clear - LW WSR; lia).
  assert (NP : 0 < 2 * arr_len (ds_prev X)) by (clear - LP WSR; lia).
  assert (NH : 0 < 2 * arr_len (ds_head X)) by (clear - LH HS8; lia).
  assert (NB : 0 < arr_len (ds_pending_buf X)) by (clear - LB LB0; lia).
  assert (ND : 0 < dcap) by (clear - DCR; lia). assert (N4 : 0 < 4) by (clear; lia).
  pose proof (AXW dp dcap _ _ _ ND (fun a Ha => proj2 (IAP a (or_introl Ha))) IS GS NS) as DPS'.
  pose proof (AXW dp dcap _ _ _ ND (fun a Ha => proj2 (IAP a (or_introl Ha))) IW GW NW) as DPW.
  pose proof (AXW dp dcap _ _ _ ND (fun a Ha => proj2 (IAP a (or_introl Ha))) IP GP NP) as DPP.
  pose proof (AXW dp dcap _ _ _ ND (fun a Ha => proj2 (IAP a (or_introl Ha))) IH GH NH) as DPH.
  pose proof (AXW dp dcap _ _ _ ND (fun a Ha => proj2 (IAP a (or_introl Ha))) IB GB NB) as DPB.
  pose proof (AXV dp dcap ND (fun a Ha => proj1 (IAP a (or_introl Ha)))) as DPV.
  pose proof (AXW lp 4 _ _ _ N4 (fun a Ha => proj2 (IAP a (or_intror Ha))) IS GS NS) as LPS'.
  pose proof (AXW lp 4 _ _ _ N4 (fun a Ha => proj2 (IAP a (or_intror Ha))) IW GW NW) as LPW.
  pose proof (AXW lp 4 _ _ _ N4 (fun a Ha => proj2 (IAP a (or_intror Ha))) IP GP NP) as LPP.
  pose proof (AXW lp 4 _ _ _ N4 (fun a Ha => proj2 (IAP a (or_intror Ha))) IH GH NH) as LPH.
  pose proof (AXW lp 4 _ _ _ N4 (fun a Ha => proj2 (IAP a (or_intror Ha))) IB GB NB) as LPB.
  pose proof (AXV lp 4 N4 (fun a Ha => proj1 (IAP a (or_intror Ha)))) as LPV.
  clear AXW AXV.
  hide DPS'. hide DPW. hide DPP. hide DPH. hide DPB. hide DPV. hide LPS'. hide LPW. hide LPP. hide LPH. hide LPB. hide LPV.
  (* the slices *)
  pose proof (ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ S _ H0 GS IS RB) as SLS.
  pose proof (ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ _ _ H0 GW IW RB) as SLW.
  destruct (ZdLiftKit2A.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
  destruct (ZdLiftKit2A.slice_atA RNG m pv 112 RV ltac:(clear; lia)) as (_ & _ & RgV & WsV).
  destruct (ZdLiftKit2A.slice_atA RNG m lp 4 SLL ltac:(clear; lia)) as (ZLP & (LPM & _) & RgLP & WsLP).
  destruct (ZdLiftKit2A.slice_atA RNG m dp dcap SLD ltac:(clear - DCR; lia)) as (_ & (DPM & _) & _ & _).
  destruct WR as (WRS & _ & _ & _ & _ & _).
  change ZdRepA.DS_SIZE_A with 5968 in WRS.
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAM; unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  (* the walk's cells *)
  assert (ZSc : rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]).
  { apply A_ckitF.rw_cons; [exact CST|]. cbn [csize].
    apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact CZA]; clear; lia|]. cbn [csize].
    eapply A_ckitF.rw_at_eq; [| exact CZF]; clear; lia. }
  pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8s.
  pose proof (DS6a.ds6a_w_size _ _ _ _ SC) as C80. pose proof (DS6a.ds6a_window _ _ _ _ SC) as C96.
  pose proof (DS6a.ds6a_strstart _ _ _ _ SC) as C172. pose proof (DS6a.ds6a_lookahead _ _ _ _ SC) as C180.
  cbn [ds_w_size ds_strstart ds_lookahead set_gzhead] in C80, C172, C180.
  rewrite PS in C0.
  assert (SCc : rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (ds_status X))]).
  { apply A_ckitF.rw_cons.
    - rewrite <- (Z.add_0_r S) at 1.
      apply A_ckitF.rw_of_cell8; [exact C0 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                | clear - S0; lia | clear - SB0; lia].
    - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
        [exact C8s | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
        clear; lia. }
  assert (C80c : rw_cells psegs m (S + 80) [C4 (Z_to_bv 64 ws)])
    by (apply A_ckitF.rw_of_cell4; [exact C80 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]).
  assert (C96c : rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 (p_window p))])
    by (apply A_ckitF.rw_of_cell8; [exact C96 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]).
  assert (C172c : rw_cells psegs m (S + 172) [C4 (Z_to_bv 64 ss)])
    by (apply A_ckitF.rw_of_cell4; [exact C172 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]).
  assert (C180c : rw_cells psegs m (S + 180) [C4 (Z_to_bv 64 la)])
    by (apply A_ckitF.rw_of_cell4; [exact C180 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]).
  clear C0 C8s C80 C96 C172 C180.
  pose proof SH as (SHZ & SHS & _). rewrite PS in SHZ. change ZdRepA.DS_SIZE_A with 5968 in SHS.
  (* the window's bytes: the copy's source *)
  pose proof WA as WA0. unfold DS6a.ds6a_windowA, MemRel.cells in WA0.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in WA0.
  set (W := p_window p) in *.
  set (src := Stdio.to_bytes (arr_slice_nat (ds_window X) (ss + la - len) (Z.to_nat len))).
  assert (SRC : bytes_at psegs m (W + (ss + la) - len) src).
  { pose proof (win_bytesA m W (ds_window X) (Z.to_nat len) (ss + la - len) WA0 ltac:(clear - LENR; lia)
                  ltac:(clear - LENR LW SLR; lia) ltac:(clear - WIH; lia)
                  ltac:(clear - W47; lia)) as B.
    replace (W + (ss + la - len)) with (W + (ss + la) - len) in B by lia. exact B. }
  assert (LSRC : length src = Z.to_nat len) by (unfold src, Stdio.to_bytes; rewrite length_map, arr_slice_nat_length; reflexivity).
  (* the dictionary: its first len bytes, the rest *)
  assert (LJ : length junk = Z.to_nat dcap) by (destruct DST as ((WF & _) & _); cbn in WF; tauto).
  rewrite <- LJ in DST.
  destruct (A_igdF.cb_split2 m dp junk (Z.to_nat len) ltac:(clear - LJ LENR DCR WSR; lia) DST) as [DA DB].
  rewrite LJ in DB. replace (Z.to_nat dcap - Z.to_nat len)%nat with (Z.to_nat (dcap - len)) in DB by lia.
  rewrite Z2Nat.id in DB by lia.
  (* the stack window's shadow below the frame *)
  assert (SZ0 : stk_shz0 psegs m (spz - 32) 4096).
  { unfold stk_shz0 in *. apply (ShadowKitA.shz0_sub psegs m (spz - (32 + 4096)) (32 + 4096)); try lia.
    exact SSH. }
  (* the walk's premises *)
  assert (GEO : ZdGetDictA1.agdA_geo spz lo pv S lp).
  { unfold ZdGetDictA1.agdA_geo. pose proof STA as STAu. pose proof LPM as LPMu. pose proof SAM as SAMu.
    unfold amem_rng, SHB in SAMu, STAu, LPMu |- *. unfold HIGHMEM_LO in *.
    unhide KV. unhide KS. unhide AVS. unhide LPS. unhide LPV. unhide LPS'.
    split; [clear - SPL; lia|]. split; [exact SP16|]. split; [exact SP47|]. split; [clear - SPL LHM; lia|].
    split; [exact PV0|]. split; [exact PV8|]. split; [exact STAu|]. split; [clear - KV; lia|].
    split; [exact S0|]. split; [exact S8|]. split; [exact SAMu|]. split; [clear - KS; lia|].
    split; [clear - AVS; lia|]. split; [exact SIH|]. split; [exact STI|]. split; [exact LIH|].
    split; [exact LPI|]. split; [exact LP4|]. split; [clear - LPMu; lia|]. split; [clear - LPS; lia|].
    split; [clear - LPV; lia | clear - LPS'; lia]. }
  assert (FP : ZdGetDictA1.agdA_fp RNG spz pv S lp).
  { unfold ZdGetDictA1.agdA_fp.
    assert (N1 : Z.of_nat (nshz lp 4) = 1).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - LP4 LPI. Z.div_mod_to_equations. lia. }
    split; [exact RI|]. split; [eapply rng_sub; [exact RF| clear; lia| clear; lia]|]. split; [exact RgV|].
    split; [exact (ZdLiftKitA.wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl)|].
    split; [exact RgS|].
    split; [exact (ZdLiftKitA.wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl)|].
    split; [exact RgLP|].
    rewrite <- N1. exact (ZdLiftKitA.wsr_nshzA RNG lp 4 WsLP ltac:(clear - LPI; lia) ltac:(clear; lia)). }
  assert (CPY : 0 < ZdGetDictA1.gd_len ss la ws ->
                ZdGetDictA1.agdA_copy RNG m spz lp dp (W + (ss + la) - ZdGetDictA1.gd_len ss la ws)
                  (ZdGetDictA1.gd_len ss la ws) src (firstn (Z.to_nat len) junk)).
  { intros LP0. change (ZdGetDictA1.gd_len ss la ws) with len in *. unfold ZdGetDictA1.agdA_copy.
    pose proof WAM as WAMu. pose proof DPM as DPMu. unfold amem_rng, SHB, HIGHMEM_LO in WAMu, DPMu |- *.
    destruct (SLW (W + (ss + la) - len) len ltac:(clear - LENR; lia) ltac:(clear - LENR LW SLR; lia) LP0)
      as (ZSr & AWs & RGs & WSs).
    destruct (SLD dp len ltac:(clear; lia) ltac:(clear - LENR DCR WSR; lia) LP0) as (ZDp & AWd & RGd & WSd).
    unhide DPW. unhide DPS. unhide KW. unhide LDP.
    split; [exact SRC|]. split; [exact LSRC|]. split; [exact DA|].
    split; [clear - WIH LENR; lia|]. split; [clear - WAMu LW LENR SLR; lia|].
    split; [clear - DPI; lia|]. split; [clear - DPMu LENR DCR WSR; lia|].
    split; [clear - DPW LW LENR SLR DCR WSR; lia|].
    split; [clear - DPS SPL LENR DCR WSR; lia|].
    split; [clear - KW SPL LW LENR SLR; lia|].
    split; [clear - LDP LENR DCR WSR; lia|].
    split; [exact ZSr|]. split; [exact ZDp|]. split; [exact AWs|]. split; [exact AWd|].
    split; [exact RGs|]. split; [exact RGd|]. split; [exact WSs | exact WSd]. }
  (* the model: a legal stream *)
  rewrite (gdm_okA X CHK).
  match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
  apply (ZdGetDictA1.agd_walkA RNG F fc spz lo pv S lp dp W QQ m za zf (ds_status X) ws ss la src
           (firstn (Z.to_nat len) junk) jl ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 GEO FP ST MI RTC SZ0 ZSc SCc C80c C96c C172c C180c CLP SHZ ltac:(exact SHS) ZLP ZA ZF SOK
           SS0 ltac:(clear - LA0; lia) ltac:(clear - SLR WSR; lia) ltac:(clear - WSR; lia)
           ltac:(pose proof DPM as DPMu; unfold amem_rng, SHB, HIGHMEM_LO in DPMu;
                 clear - DPI DPMu DCR; lia)
           ltac:(clear - WIH W47 LW WSR; lia) CPY).
  intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU WM MI' RT' ST' SZ' DC' LPC'.
  change (ZdGetDictA1.gd_len ss la ws) with len in *.
  unfold QQ. rewrite <- ESP. cbv beta iota.
  change (ds_strstart X) with ss. change (ds_lookahead X) with la. change (ds_w_size X) with ws.
  change (Z.min (ss + la) ws) with len.
  set (d := arr_slice (ds_window X) (ss + la - len) len) in *.
  assert (DL : zlength d = len) by (unfold d; rewrite arr_slice_length; clear - LENR; lia).
  assert (DLn : length d = Z.to_nat len) by (unfold zlength in DL; lia).
  unfold ZdStmtA.zd_retA.
  exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, fc, m'.
  change (bv_unsigned sp) with spz.
  split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; clear; lia|].
  (* the write set without the copy's stack-window shadow (zero before and after) *)
  destruct (A_rkKitA.shStkF 32 spz ltac:(clear; lia) ltac:(clear; lia) SP16
              ltac:(clear - SPL LHM; unfold HIGHMEM_LO in LHM; lia) SP47) as (NSTK & _ & _ & _).
  assert (MUb : munch [(spz - 32 - 4096, spz); (dp, dp + len); (lp, lp + 4)] m m').
  { apply (ZdLiftKitA.munch_drop_shA _ m m' (spz - 32 - 4096) 4096);
      [| unfold stk_shz0 in SZ0; exact SZ0 | unfold stk_shz0 in SZ'; exact SZ'
       | clear - SPL LHM; unfold HIGHMEM_LO in LHM; lia | clear - SP47; lia | clear; lia].
    eapply munch_weaken; [| exact MU]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [Hx1 Hx2].
    unfold ZdLiftKitA.sh_ivl in Hx2. rewrite NSTK in Hx2. cbn [outside] in Hx1, Hx2 |- *.
    destruct Hx1 as (H1 & H2 & H3 & _). destruct Hx2 as (H4 & _). repeat split; try exact I; assumption. }
  split.
  { eapply munch_weaken; [| exact MUb]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [Hx1 Hx2].
    cbn [outside] in Hx1, Hx2 |- *. destruct Hx1 as (Hd & Hl & _). destruct Hx2 as (Hs & _).
    clear - Hd Hl Hs SPL LENR DCR WSR. repeat split; try exact I; lia. }
  split; [exact WM|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
  assert (BANDW : forall x, SHB <= x < HIGHMEM_LO -> outside [(spz - 32 - 4096, spz); (dp, dp + len); (lp, lp + 4)] x).
  { intros x Hx. pose proof DPM as DPMu. pose proof LPM as LPMu. unfold amem_rng in DPMu, LPMu. cbn [outside].
    clear - Hx LHM SPL DPMu LPMu LENR DCR WSR. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
  split.
  { unfold stk_shz0 in *.
    exact (A_u32.shz0_munch psegs _ m m' (spz - (32 + 4096)) (32 + 4096)
             ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear - SP47; lia) ltac:(clear; lia)
             BANDW SSH MUb). }
  split.
  { apply (ZdLiftKitA.srep_keepA za zf hdr m m' L HA pv z X S p gh _ SA MUb WM);
      [..| exact (ZdLiftKitA.dsk_shA_munchA m m' _ X X S p SH MUb BANDW DI DZ eq_refl eq_refl eq_refl eq_refl)];
      cbn [disjoint_from];
      first [ (unhide KV; unhide DPV; unhide LPV; clear - KV DPV LPV SPL LENR DCR WSR; repeat split; lia)
            | (unhide KS; unhide DPS'; unhide LPS'; clear - KS DPS' LPS' SPL LENR DCR WSR; repeat split; lia)
            | (unhide KW; unhide DPW; unhide LPW; clear - KW DPW LPW SPL LENR DCR WSR LW; repeat split; lia)
            | (unhide KP; unhide DPP; unhide LPP; clear - KP DPP LPP SPL LENR DCR WSR LP; repeat split; lia)
            | (unhide KH; unhide DPH; unhide LPH; clear - KH DPH LPH SPL LENR DCR WSR LH HS8; repeat split; lia)
            | (unhide KB; unhide DPB; unhide LPB; clear - KB DPB LPB SPL LENR DCR WSR LB LB0; repeat split; lia) ]. }
  rewrite Z.eqb_refl, DL.
  split; [exact LPC'|].
  split; [clear - LENR DCR WSR; lia|].
  split.
  { unfold d, arr_slice. apply slice_bytesA. intros i Hi. destruct BY as (BYW & _). apply BYW.
    rewrite Z2Nat.id in Hi by lia. clear - Hi LENR SLR LW. lia. }
  exists (skipn (Z.to_nat len) junk). rewrite DLn.
  apply rw_CB_joinA.
  - destruct (Z.eq_dec len 0) as [L0|L0].
    + assert (EB : Stdio.to_bytes d = []) by (unfold d, arr_slice; rewrite L0; reflexivity).
      rewrite EB, L0. apply rw_CB0A. clear - DPI DPM DCR. unfold amem_rng, SHB, HIGHMEM_LO in DPM. lia.
    + change (Stdio.to_bytes d) with src. exact (DC' ltac:(lia)).
  - rewrite Z2Nat.id by lia.
    eapply rw_cells_transport; [exact DB | exact MUb | exact WM |].
    cbn [disjoint_from cells_size csize]. rewrite ?Nat.add_0_r. rewrite Z2Nat.id by lia.
    unhide DPS. unhide LDP. clear - DPS LDP SPL LENR DCR WSR. repeat split; lia.
Qed.

(** the statement for srep_defA; r2: its GETD band edition (          's ZdStmt2GDA, the lead's ruling), dp / lp above
    the image or inside dsl.c's statics band *)
Theorem deflateGetDictionary_stmtA2_ok : ZdStmt2GDA.deflateGetDictionary_stmtA2.
Proof.
  unfold ZdStmt2GDA.deflateGetDictionary_stmtA2.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv dp lp dcap z ds junk jl SR ZP SAP FPA DST DCR DP0 CLP LP4 DPI LPI DPS LPS IAP LDP SLD SLL GD.
  destruct SR as (ds2 & DQ & (S & p & gh & SAt) & R4).
  pose proof R4 as (_ & (CHK & _) & _).
  rewrite (ZdDeqSmallU.deq_getdict_ok ds ds2 GD DQ).
  assert (EST : ds_status ds2 = ds_status ds) by ZdTwinU.deq_eq DQ.
  assert (E1 : ds_strstart ds2 = ds_strstart ds) by ZdTwinU.deq_eq DQ.
  assert (E2 : ds_lookahead ds2 = ds_lookahead ds) by ZdTwinU.deq_eq DQ.
  assert (E3 : ds_high_water ds2 = ds_high_water ds) by ZdTwinU.deq_eq DQ.
  assert (GD2 : ds_strstart ds2 + ds_lookahead ds2 <= ds_high_water ds2) by (rewrite E1, E2, E3; exact GD).
  assert (EDB : LibRepA.def_blksA ds2 = LibRepA.def_blksA ds) by exact (ZdLiftKitA.def_blksA_deq _ _ DQ).
  assert (EIV : ZdStmtA.strm_ivlsA L pv ds2 = ZdStmtA.strm_ivlsA L pv ds)
    by (unfold ZdStmtA.strm_ivlsA; rewrite EDB; reflexivity).
  assert (SAPX : ZdStmtA.stk_apartA L pv ds2 lo sp) by (unfold ZdStmtA.stk_apartA in *; rewrite EIV; exact SAP).
  assert (FPX : ZdStmtA.zd_fpA RNG m L pv ds2 sp ZdStmt2A.GETDICT_STACK_A)
    by (unfold ZdStmtA.zd_fpA in *; rewrite EDB; exact FPA).
  assert (CHKX : deflateStateCheck ds2 = false) by (unfold deflateStateCheck; rewrite EST; exact CHK).
  assert (IAPX : forall a, (dp <= a < dp + dcap \/ lp <= a < lp + 4) ->
                   ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds2) a) by (rewrite EDB; exact IAP).
  assert (H0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbn; unfold A_hookStmt.HOOK_HDR_A; lia).
  assert (ZA : 0 < ZRepA.hka_za ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZALLOC; lia).
  assert (ZF : 0 < ZRepA.hka_zf ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZFREE; lia).
  eapply evtF_mono.
  { exact (agd_twinA RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 lo pv dp lp dcap z ds2 junk jl _ _ _ S p gh SAt H0 ZA ZF ZP SAPX FPX DST DCR DP0 CLP LP4 DPI LPI
             DPS LPS IAPX LDP SLD SLL GD2 CHKX). }
  intros ms' H. cbv beta in H.
  destruct (deflateGetDictionary_m ds2) as [rcv d].
  eapply ZdLiftKitA.zd_retA_mono; [exact H |]. intros m' (SAm & REST).
  split; [| exact REST].
  exists ds2. split; [exact DQ|]. split; [exists S, p, gh; exact SAm | exact R4].
Qed.

(** the 11-15 name and statement, from the wider edition (ZdStmt2GDA.deflateGetDictionary_stmtA2_to) *)
Theorem deflateGetDictionary_stmtA_ok : ZdStmt2A.deflateGetDictionary_stmtA.
Proof. exact (ZdStmt2GDA.deflateGetDictionary_stmtA2_to deflateGetDictionary_stmtA2_ok). Qed.

End GD.
