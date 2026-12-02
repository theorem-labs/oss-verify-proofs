(*                        (              ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Zd/ZdSetDictA14.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Zd/ZdSetDictA14.v (0 replay lines;
   BYTECMP: the zlib functions of api-driver.asan are RELOC-UB, same size as 11-15), then            's substall
   hand rows (declines_a1's real rows),            and           ; the 11-15 AddrA sums are kept as written.
   No hand rows (declines_a1: none). Same names. *)
(*              (ASan deflate): SETDICT, ZdStmtA.deflateSetDictionary_stmtA for srep_defA (U's ZdSetDictU
   deflateSetDictionary_stmtU_ok on this image): memory represents a twin of the model state; the call runs on the twin
   with prev[] normalised to u16 (ZdParamsModelU.twin16, srep_twin16A; head[] is u16 through DREL: ZdParamsModelU.head16), as
   ZdSetDictA13.sd_twinA says, and deq_setdict_okA moves the result to the model state. srep_defA's model-side facts of
   the result (dsk_ranges4A / dsk_legalA / dsk_symA) from the model's (kz keeps all their fields but match_available
   and block_start:        's kz_setdict / sd_ma_bs).
   Section hypotheses (deflateSetDictionary_stmtA_ok takes them as arguments), U's RDI conjuncts on srep_defA:
   - BS_ROOM_SDA: strstart - block_start <= 2^61 on represented states;
   - ADLER_SDA: the stream's adler is canonical when wrap = 1.
   W4c (       ,           ): srep_defA r1's dsk_rdi conjunct of the result from SetDictionary's RDI row, a third
   Section hypothesis RDI_SDA (ZdRdiSdStmtU.RDI_SETDICT; the proof is ZdRdiSdU.rdi_setdict, closed): U's rider.
   zlib 1.4 (                  ): the statement and sd_twinA are over Api14.deflateSetDictionary14_m; the result
   splits on the row's first test as U's ZdSetDictU does (sd14_bad / sd14_ok). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdStmtA ZdSetDictA10 ZdSetDictA11 ZdSetDictA13.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdParamsModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdSetDictU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiSdStmtU.   (* W4c: the RDI row (statement only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiStrmU.   (* zlib 1.4: the refused raw stream's RDI *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(** srep_defA's model-side facts of a state that kz-agrees with one that has them (U's R4_kz) *)
Lemma R4_kzA : forall s r, ZdRepA.dsk_ranges4A s /\ ZdRepA.dsk_legalA s /\ ZdRepA.dsk_symA s -> kz r = kz s ->
  (ds_match_available r = ds_match_available s \/ ds_match_available r = 0) -> -2^63 <= ds_block_start r ->
  ZdRepA.dsk_ranges4A r /\ ZdRepA.dsk_legalA r /\ ZdRepA.dsk_symA r.
Proof.
  intros s r ((R1 & R2 & R3 & R5) & (L1 & L2 & L3 & L8 & L9) & (Y1 & Y2)) KZ MA BS.   (* r16: dsk_legalA has 5 *)
  assert (E1 : ds_strategy r = ds_strategy s) by exact (f_equal ds_strategy KZ).
  assert (E2 : ds_last_flush r = ds_last_flush s) by exact (f_equal ds_last_flush KZ).
  assert (E3 : ds_nice_match r = ds_nice_match s) by exact (f_equal ds_nice_match KZ).
  assert (E4 : ds_status r = ds_status s) by exact (f_equal ds_status KZ).
  assert (E5 : ds_matches r = ds_matches s) by exact (f_equal ds_matches KZ).
  assert (E6 : ds_bi_valid r = ds_bi_valid s) by exact (f_equal ds_bi_valid KZ).
  assert (E7 : ds_sym_next r = ds_sym_next s) by exact (f_equal ds_sym_next KZ).
  assert (E8 : ds_lit_bufsize r = ds_lit_bufsize s) by exact (f_equal ds_lit_bufsize KZ).
  assert (E9 : ds_pending_buf_size r = ds_pending_buf_size s) by exact (f_equal ds_pending_buf_size KZ).
  unfold ZdRepA.dsk_ranges4A, ZdRepA.dsk_legalA, ZdRepA.dsk_symA, Deflate.deflateStateCheck in *.
  rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9.
  split; [split; [exact R1 | split; [exact R2 | split; [exact R3 | destruct MA as [E|E]; rewrite E; lia]]]|].
  split; [| exact (conj Y1 Y2)].
  exact (conj L1 (conj L2 (conj L3 (conj BS L9)))).
Qed.

Lemma zd_retA_mono : forall F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W STK (m : mem) rcv (P P' : mem -> Prop) ms,
  ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W STK m rcv P ms -> (forall m', P m' -> P' m') ->
  ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W STK m rcv P' ms.
Proof.
  intros until ms.
  intros (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & fc' & m' & E & FR & RR & MU & WM & MI
          & RT & ST & SZ & HP) H.
  exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', fc', m'.
  split; [exact E|]. split; [exact FR|]. split; [exact RR|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact RT|]. split; [exact ST|]. split; [exact SZ | exact (H _ HP)].
Qed.

Lemma def_blksA_deq : forall s1 s2, DEQs s1 s2 -> LibRepA.def_blksA s2 = LibRepA.def_blksA s1.
Proof.
  intros s1 s2 DQ. unfold LibRepA.def_blksA.
  assert (E1 : ds_self_blk s2 = ds_self_blk s1) by ZdTwinU.deq_eq DQ.
  assert (E2 : ds_window_blk s2 = ds_window_blk s1) by ZdTwinU.deq_eq DQ.
  assert (E3 : ds_prev_blk s2 = ds_prev_blk s1) by ZdTwinU.deq_eq DQ.
  assert (E4 : ds_head_blk s2 = ds_head_blk s1) by ZdTwinU.deq_eq DQ.
  assert (E5 : ds_pending_buf_blk s2 = ds_pending_buf_blk s1) by ZdTwinU.deq_eq DQ.
  rewrite E1, E2, E3, E4, E5. reflexivity.
Qed.

Section SD.
  Context {rc : runConstT}.

  Hypothesis BS_ROOM_SDA : forall (m : word -> option byte) L HA pv z ds, ZdRepA.srep_defA m L HA pv z ds ->
    ds_strstart ds - ds_block_start ds <= 2^61.

  Hypothesis ADLER_SDA : forall (m : word -> option byte) L HA pv z ds, ZdRepA.srep_defA m L HA pv z ds ->
    ds_wrap ds = 1 -> AdlerModel.adler_canon (zs_adler z).

  (** W4c: the result's dsk_rdi *)
  Hypothesis RDI_SDA : ZdRdiSdStmtU.RDI_SETDICT.

  Theorem deflateSetDictionary_stmtA_ok : ZdStmtA.deflateSetDictionary_stmtA.
  Proof.
    unfold ZdStmtA.deflateSetDictionary_stmtA.
    intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv dp
      d z ds SR ZP SAP FPA CKT BI DB DL DP0 DIL IAP RD.
    pose proof (BS_ROOM_SDA m L HA pv z ds SR) as BSR0.
    pose proof (ADLER_SDA m L HA pv z ds SR) as ADC0.
    destruct SR as (ds2 & DQ & (S & p & gh & SAt) & R4a & R4b & R4c & RDX).   (* W4c: and dsk_rdi *)
    pose proof (conj R4a (conj R4b R4c)) as R4.
    pose proof SAt as (ZS0 & _). pose proof ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI0 & _).
    pose proof R4 as (_ & (CHK & _ & _ & BSL & _) & _).   (* r16: dsk_legalA has 5 *)
    pose proof DQ as (_ & _ & _ & BSS0 & _).
    pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZ2 & _).
    assert (EWZ : ds_w_size ds2 = ds_w_size ds) by ZdTwinU.deq_eq DQ.
    assert (WP : 0 < ds_w_size ds).
    { rewrite <- EWZ. destruct DZ2 as (WB & _ & EWS & _). rewrite EWS. apply Z.pow_pos_nonneg; lia. }
    pose proof (ZdParamsModelU.deqs_twin16 ds ds2 DQ WP) as DQY.
    pose proof (ZdSetDictA10.srep_twin16A _ _ _ m L HA pv z ds2 S p gh SAt) as SAtY.
    pose proof (ZdParamsModelU.head16 _ _ DQY) as HBY.
    set (X := ZdParamsModelU.twin16 ds2) in *.
    assert (EST : ds_status X = ds_status ds) by ZdTwinU.deq_eq DQY.
    assert (ESS : ds_strstart X = ds_strstart ds) by ZdTwinU.deq_eq DQY.
    assert (EBS : ds_block_start X = ds_block_start ds) by ZdTwinU.deq_eq DQY.
    assert (EWR : ds_wrap X = ds_wrap ds) by ZdTwinU.deq_eq DQY.
    assert (EDB : LibRepA.def_blksA X = LibRepA.def_blksA ds) by exact (def_blksA_deq _ _ DQY).
    assert (DBL : forall x, In x d -> 0 <= x < 256) by (rewrite Forall_forall in DB; exact DB).
    pose proof SAtY as (_ & _ & _ & _ & _ & _ & _ & _ & TLY & _ & DZY & _ & _ & _ & _ & _ & _ & _ & _ & DIY & _).
    destruct (ZdSetDictA11.deq_setdict_okA ds X (mkZCall [] 0 z) d S p DBL DZY DIY DQY) as (ERC & DQF).
    assert (EIV : ZdStmtA.strm_ivlsA L pv X = ZdStmtA.strm_ivlsA L pv ds)
      by (unfold ZdStmtA.strm_ivlsA; rewrite EDB; reflexivity).
    assert (SAPX : ZdStmtA.stk_apartA L pv X lo sp) by (unfold ZdStmtA.stk_apartA in *; rewrite EIV; exact SAP).
    assert (FPX : ZdStmtA.zd_fpA RNG m L pv X sp ZdStmtA.SD_STACK_A)
      by (unfold ZdStmtA.zd_fpA in *; rewrite EDB; exact FPA).
    assert (IAPX : forall a, dp - 1 <= a < dp + zlength d ->
                     ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA X) a) by (rewrite EDB; exact IAP).
    assert (CHKX : deflateStateCheck X = false) by (unfold deflateStateCheck; rewrite EST; exact CHK).
    assert (H0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbn; unfold A_hookStmt.HOOK_HDR_A; lia).
    assert (ZA : 0 < ZRepA.hka_za ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZALLOC; lia).
    assert (ZF : 0 < ZRepA.hka_zf ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZFREE; lia).
    eapply evtF_mono.
    { exact (ZdSetDictA13.sd_twinA RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 lo pv dp d z X _ _ _ S p gh SAtY H0 ZA ZF ZP SAPX FPX CKT BI DB DL DP0 DIL IAPX RD CHKX
               (fun i _ => ZdParamsModelU.twin16_range ds2 i) HBY
               ltac:(rewrite EBS, ESS; exact BSS0) ltac:(rewrite EBS, ESS; exact BSR0)
               ltac:(intros W1; apply ADC0; rewrite <- EWR; exact W1)). }
    intros ms' H. cbv beta in H.
    (* zlib 1.4's row (Api14.deflateSetDictionary14_m): one more Z_STREAM_ERROR test in front of 1.3.1's row (U's
       ZdSetDictU does the same); the test reads wrap, strstart and block_start, which the twin shares *)
    destruct ((ds_wrap ds =? 0) && negb (ds_strstart ds =? ds_block_start ds)) eqn:G14.
    { assert (GX : (ds_wrap X =? 0) && negb (ds_strstart X =? ds_block_start X) = true)
        by (rewrite EWR, ESS, EBS; exact G14).
      rewrite (ZdSetDictU.sd14_bad X (mkZCall [] 0 z) d GX) in H. rewrite (ZdSetDictU.sd14_bad ds (mkZCall [] 0 z) d G14).
      cbv beta iota in H |- *. rewrite EIV in H.
      eapply zd_retA_mono; [exact H |]. intros m' SAm.
      cbn [zr_strm zret_of_cs] in SAm |- *. rewrite ZdParamsModelU.zs_call_oc in SAm |- *.
      exists (set_strm X (cstrm_of_call (mkZCall [] 0 z))).
      split; [exact (ZdParamsModelU.deqs_set_strm _ _ _ DQY)|]. split; [exists S, p, gh; exact SAm|].
      destruct (R4_kzA ds (set_strm ds (cstrm_of_call (mkZCall [] 0 z))) R4 (kz_set_strm ds _) (or_introl eq_refl) BSL)
        as (Q1 & Q2 & Q3).
      exact (conj Q1 (conj Q2 (conj Q3 (ZdRdiStrmU.rdi_set_strm ds z _ RDX)))). }
    assert (GX : (ds_wrap X =? 0) && negb (ds_strstart X =? ds_block_start X) = false)
      by (rewrite EWR, ESS, EBS; exact G14).
    rewrite (ZdSetDictU.sd14_ok X (mkZCall [] 0 z) d GX) in H. rewrite (ZdSetDictU.sd14_ok ds (mkZCall [] 0 z) d G14).
    rewrite (surjective_pairing (Deflate.deflateSetDictionary_m X (mkZCall [] 0 z) d)) in H.
    rewrite (surjective_pairing (Deflate.deflateSetDictionary_m ds (mkZCall [] 0 z) d)).
    cbv beta iota in H |- *.
    rewrite EIV in H. rewrite ERC.
    pose proof (ZdSetDictU.kz_setdict ds (mkZCall [] 0 z) d) as KZ.
    pose proof (ZdSetDictU.sd_ma_bs ds (mkZCall [] 0 z) d) as MABS.
    eapply zd_retA_mono; [exact H |]. intros m' SAm.
    exists (fst (Deflate.deflateSetDictionary_m X (mkZCall [] 0 z) d)).
    split; [exact DQF|]. split; [exists S, p, gh; exact SAm|].
    (* W4c: the result's dsk_rdi from the RDI row, at the twin call's stream *)
    pose proof (RDI_SDA ds z d R4 RDX DB TI0) as RD'. cbv zeta in RD'. rewrite ERC in RD'.
    enough (Q : ZdRepA.dsk_ranges4A (fst (Deflate.deflateSetDictionary_m ds (mkZCall [] 0 z) d))
                /\ ZdRepA.dsk_legalA (fst (Deflate.deflateSetDictionary_m ds (mkZCall [] 0 z) d))
                /\ ZdRepA.dsk_symA (fst (Deflate.deflateSetDictionary_m ds (mkZCall [] 0 z) d)))
      by (destruct Q as (Q1 & Q2 & Q3); exact (conj Q1 (conj Q2 (conj Q3 RD')))).
    apply (R4_kzA ds _ R4 KZ); [destruct MABS as [(E & _)|(E & _)]; [left | right]; exact E|].
    destruct MABS as [(_ & E)|(_ & E)]; rewrite E; [exact BSL|].
    assert (EX : ds_strstart (fst (Deflate.deflateSetDictionary_m X (mkZCall [] 0 z) d))
                 = ds_strstart (fst (Deflate.deflateSetDictionary_m ds (mkZCall [] 0 z) d))) by ZdTwinU.deq_eq DQF.
    pose proof SAm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & SSR & _) & _).
    rewrite <- EX. lia.
  Qed.
End SD.
