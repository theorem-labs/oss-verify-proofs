(*         (ZD2_P, deflateSetDictionary,           ): SETDICT P, ZdStmt2DP.deflateSetDictionary_stmtP for srep_def
   (ZdRepP), the P twin of                 , directly over the twin form: memory represents a twin of the model state;
   the call runs on the twin with prev[] normalised to u16 (ZdParamsP.twin16; head[] is u16 through DREL:
   ZdParamsP.head16), as ZdSetDictP6.sd_twin says, and        's ZdDeqDictU.deq_setdict_core moves the result to the
   model state (its shape premise from ZdRepP's dsk_inv: sds_twinP, ZdDeqDictU.sds_twin's proof). srep_def's
   model-side facts of the result (dsk_ranges4 / dsk_legal / dsk_sym) from the model's (kz keeps all their fields but
   match_available and block_start).
   Section hypothesis (deflateSetDictionary_stmtP_ok takes it as an argument), an RDI conjunct:
   - ADLER_SD: the stream's adler is canonical when wrap = 1 (                   ;             's DADLER).
   P's code has no UBSan block_start check, so U's BS_ROOM_SD is not needed here. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDictU4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeqDictU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdParamsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictP6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiSdStmtU.   (* r17 rider (       ): the RDI row of SetDictionary (statement only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.   (* zlib 1.4: deflateSetDictionary14_m *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStrmU.    (* zlib 1.4 (image free): dsk_rdi across set_strm, for the new error return *)
Import ListNotations.
(*      (             ): qualified LibRepP.x written D17b.DP.Tr2.LibRepP.x in full, because a same-named twin is loaded later through another import; nothing else changed *)
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** what deflateSetDictionary_m keeps (kz). The equalities between the let-nested setters (sd_fin1, sdf, ..) are
    checked by vm_compute on abstract states: the elaborator's conversion on them does not end in useful time *)

Lemma kz_pre : forall s w (d : list Z), kz (ZdDeqDictU4.sd_pre s w d) = kz s.
Proof. intros s w d. unfold ZdDeqDictU4.sd_pre. destruct (w =? 1); vm_compute; reflexivity. Qed.

Lemma kz_cut : forall s w (d : list Z), kz (fst (ZdDeqDictU4.sd_cut s w d)) = kz s.
Proof.
  intros s w d. unfold ZdDeqDictU4.sd_cut.
  destruct (ds_w_size s <=? zlength d); [destruct (w =? 0)|]; vm_compute; reflexivity.
Qed.

Lemma kz_load : forall c (d : list Z), kz (ZdDeqDictU4.sd_load c d) = kz c.
Proof. intros c d. vm_compute. reflexivity. Qed.

Lemma kz_fin : forall Y st w, kz (ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w) = kz Y.
Proof. intros Y st w. vm_compute. reflexivity. Qed.

Lemma ma_fin : forall Y st w, ds_match_available (ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w) = 0.
Proof. intros Y st w. vm_compute. reflexivity. Qed.

Lemma bs_fin : forall Y st w, ds_block_start (ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w)
                              = ds_strstart (ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w).
Proof. intros Y st w. vm_compute. reflexivity. Qed.

Lemma kz_setdict : forall s zc (d : list Z), kz (fst (Deflate.deflateSetDictionary_m s zc d)) = kz s.
Proof.
  intros s zc d. rewrite ZdDeqDictU4.sdm_eq. cbv zeta.
  destruct (deflateStateCheck (set_strm s (cstrm_of_call zc))); [cbn [fst]; apply kz_set_strm|].
  match goal with |- kz (fst (if ?b then _ else _)) = _ => destruct b end; [cbn [fst]; apply kz_set_strm|].
  rewrite ZdDeqDictU4.sd_mainp_eq. cbn [fst].
  rewrite kz_fin, kz_outer, kz_fill_window, kz_load, kz_cut, kz_pre. apply kz_set_strm.
Qed.

(** match_available and block_start: kept on the error returns, 0 and strstart on success *)
Lemma sd_ma_bs : forall s zc (d : list Z),
  (ds_match_available (fst (Deflate.deflateSetDictionary_m s zc d)) = ds_match_available s
   /\ ds_block_start (fst (Deflate.deflateSetDictionary_m s zc d)) = ds_block_start s)
  \/ (ds_match_available (fst (Deflate.deflateSetDictionary_m s zc d)) = 0
      /\ ds_block_start (fst (Deflate.deflateSetDictionary_m s zc d)) = ds_strstart (fst (Deflate.deflateSetDictionary_m s zc d))).
Proof.
  intros s zc d. rewrite ZdDeqDictU4.sdm_eq. cbv zeta.
  destruct (deflateStateCheck (set_strm s (cstrm_of_call zc))); [left; split; reflexivity|].
  match goal with |- context [if ?b then _ else _] => destruct b end; [left; split; reflexivity|].
  rewrite ZdDeqDictU4.sd_mainp_eq. cbn [fst]. right. split; [apply ma_fin | apply bs_fin].
Qed.

(** srep_def's model-side facts of a state that kz-agrees with one that has them *)
Lemma R4_kz : forall s r, ZdRepP.dsk_ranges4 s /\ ZdRepP.dsk_legal s /\ ZdRepP.dsk_sym s -> kz r = kz s ->
  (ds_match_available r = ds_match_available s \/ ds_match_available r = 0) -> -2^63 <= ds_block_start r ->
  ZdRepP.dsk_ranges4 r /\ ZdRepP.dsk_legal r /\ ZdRepP.dsk_sym r.
Proof.
  (* r16 (            ): dsk_legal has five conjuncts (di_live dropped) *)
  intros s r ((R1 & R2 & R3 & R5) & (L1 & L2 & L3 & L4 & L5) & (Y1 & Y2)) KZ MA BS.
  assert (E1 : ds_strategy r = ds_strategy s) by exact (f_equal ds_strategy KZ).
  assert (E2 : ds_last_flush r = ds_last_flush s) by exact (f_equal ds_last_flush KZ).
  assert (E3 : ds_nice_match r = ds_nice_match s) by exact (f_equal ds_nice_match KZ).
  assert (E4 : ds_status r = ds_status s) by exact (f_equal ds_status KZ).
  assert (E5 : ds_matches r = ds_matches s) by exact (f_equal ds_matches KZ).
  assert (E6 : ds_bi_valid r = ds_bi_valid s) by exact (f_equal ds_bi_valid KZ).
  assert (E7 : ds_sym_next r = ds_sym_next s) by exact (f_equal ds_sym_next KZ).
  assert (E8 : ds_lit_bufsize r = ds_lit_bufsize s) by exact (f_equal ds_lit_bufsize KZ).
  assert (E9 : ds_pending_buf_size r = ds_pending_buf_size s) by exact (f_equal ds_pending_buf_size KZ).
  unfold ZdRepP.dsk_ranges4, ZdRepP.dsk_legal, ZdRepP.dsk_sym, Deflate.deflateStateCheck in *.
  rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9.
  split; [split; [exact R1 | split; [exact R2 | split; [exact R3 | destruct MA as [E|E]; rewrite E; lia]]]|].
  split; [| exact (conj Y1 Y2)].
  exact (conj L1 (conj L2 (conj L3 (conj BS L5)))).
Qed.

(** zlib 1.4's row on either side of its extra test (wrap = 0 with block_start <> strstart) *)
Lemma sd14_bad : forall s zc (d : list Z), (ds_wrap s =? 0) && negb (ds_strstart s =? ds_block_start s) = true ->
  Api14.deflateSetDictionary14_m s zc d = (set_strm s (cstrm_of_call zc), zret_of_cs (cstrm_of_call zc) Z_STREAM_ERROR).
Proof. intros s zc d G. unfold Api14.deflateSetDictionary14_m. rewrite G. reflexivity. Qed.

Lemma sd14_ok : forall s zc (d : list Z), (ds_wrap s =? 0) && negb (ds_strstart s =? ds_block_start s) = false ->
  Api14.deflateSetDictionary14_m s zc d = Deflate.deflateSetDictionary_m s zc d.
Proof. intros s zc d G. unfold Api14.deflateSetDictionary14_m. rewrite G. reflexivity. Qed.

Lemma zd_ret_mono : forall F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W (m : mem) rcv (P P' : mem -> Prop) ms,
  ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m rcv P ms -> (forall m', P m' -> P' m') ->
  ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m rcv P' ms.
Proof.
  intros until ms.
  intros (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & fc' & m' & E & FR & RR & MU & WM & MI & ST & HP)
    H.
  exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', fc', m'.
  split; [exact E|]. split; [exact FR|]. split; [exact RR|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST | exact (H _ HP)].
Qed.

(* ===================================================================== *)
(** **        's DEQ row for setdict, its shape premise from ZdRepP's dsk_inv *)

(** ZdDeqDictU.sds_twin with the P image's dsizesP / dsk_inv (the same conjuncts, by position) *)
Lemma sds_twinP : forall ds1 ds2, DEQs ds1 ds2 -> ZdRepP.dsizesP ds2 -> (exists S p, ZdRepP.dsk_inv ds2 S p) ->
  ds_lookahead ds1 = 0 -> ZdDeqDictU4.SDS (ds_w_size ds1) (ds_hash_size ds1) ds1.
Proof.
  intros ds1 ds2 DQ SZ (S & p & IV) L0.
  pose proof DQ as (DR & _ & _ & _ & _ & DC & _).
  destruct SZ as (Wb & Hb & Ws & Wm & Hs & Hm & _ & _ & Wsz & Wl & Pl & Hl & _ & _).
  destruct IV as (_ & _ & _ & _ & _ & _ & Ss & La & Sl & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hw & Ins2).
  assert (P9 : 2 ^ 9 <= 2 ^ ds_w_bits ds2 <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (P8 : 2 ^ 8 <= 2 ^ ds_hash_bits ds2) by (apply Z.pow_le_mono_r; lia).
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  destruct DR as (_ & _ & _ & (Lw & Lp & Lh & _) & _).
  assert (E1 : ds_w_size ds1 = 2 ^ ds_w_bits ds2) by congruence.
  assert (E2 : ds_hash_size ds1 = 2 ^ ds_hash_bits ds2) by congruence.
  constructor.
  - constructor; try reflexivity; try congruence.
    + exists (ds_w_bits ds2). split; [lia | exact E1].
    + lia.
  - lia.
  - congruence.
  - congruence.
  - lia.
  - lia.
  - assert (ds_strstart ds2 <= ds_window_size ds2) by exact Sl. lia.
  - assert (0 <= ds_insert ds2 <= ds_strstart ds2) by exact Ins2. lia.
  - assert (0 <= ds_high_water ds2 <= ds_window_size ds2) by exact Hw. lia.
  - exact DC.
Qed.

Theorem deq_setdict_okP : forall ds1 ds2 zc dict,
  (forall x, In x dict -> 0 <= x < 256) ->
  ZdRepP.dsizesP ds2 -> (exists S p, ZdRepP.dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
  snd (deflateSetDictionary_m ds1 zc dict) = snd (deflateSetDictionary_m ds2 zc dict)
  /\ DEQs (fst (deflateSetDictionary_m ds1 zc dict)) (fst (deflateSetDictionary_m ds2 zc dict)).
Proof.
  intros ds1 ds2 zc dict DB SZ IV DQ.
  exact (ZdDeqDictU.deq_setdict_core ds1 ds2 zc dict _ _ DQ (sds_twinP ds1 ds2 DQ SZ IV) DB).
Qed.

(* ===================================================================== *)
(** ** deflateSetDictionary_stmtP *)

Section SD.
  Context {rc : runConstT}.

  (** RDI conjunct (iv), DADLER: the stream's adler is canonical when wrap = 1 (                   ) *)
  Hypothesis ADLER_SD : forall (m : word -> option byte) L HA pv z ds, ZdRepP.srep_def m L HA pv z ds ->
    ds_wrap ds = 1 -> AdlerModel.adler_canon (zs_adler z).

  (** r17 rider (       ,           ): srep_def r17's dsk_rdi of the result, from SetDictionary's RDI row (its proof
      is ZdRdiSdU.rdi_setdict, closed; the top passes it) *)
  Hypothesis RDI_SD : ZdRdiSdStmtU.RDI_SETDICT.

  Theorem deflateSetDictionary_stmtP_ok : ZdStmt2DP.deflateSetDictionary_stmtP ZdRepP.srep_def.
  Proof.
    unfold ZdStmt2DP.deflateSetDictionary_stmtP, ZdStmt2DP.P_DEFLATESETDICTIONARY.
    intros L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv dp d z ds
      SR ZP SAP ATL PVI SPH PVH2 BI DB DL DP0 DPL DFP.
    pose proof (ADLER_SD m L HA pv z ds SR) as ADC0.
    destruct SR as (ds2 & DQ & (S & p & gh & SAt) & R4a & R4b & R4c & RD).   (* r17: and dsk_rdi *)
    pose proof (conj R4a (conj R4b R4c)) as R4.
    pose proof SAt as (ZS0 & _). pose proof ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI0 & _).
    pose proof R4 as (_ & (CHK & _ & _ & BSL & _) & _).
    pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZ2 & _).
    assert (EWZ : ds_w_size ds2 = ds_w_size ds) by ZdTwinU.deq_eq DQ.
    assert (WP : 0 < ds_w_size ds).
    { rewrite <- EWZ. destruct DZ2 as (WB & _ & EWS & _). rewrite EWS. apply Z.pow_pos_nonneg; lia. }
    pose proof (ZdParamsP.deqs_twin16 ds ds2 DQ WP) as DQY.
    pose proof (ZdParamsP.srep_twin16 m L HA pv z ds2 S p gh SAt) as SAtY.
    pose proof (ZdParamsP.head16 _ _ DQY) as HBY.
    set (X := ZdParamsP.twin16 ds2) in *.
    assert (EST : ds_status X = ds_status ds) by ZdTwinU.deq_eq DQY.
    assert (EWR : ds_wrap X = ds_wrap ds) by ZdTwinU.deq_eq DQY.
    assert (EDB : LibInvD.def_blks X = LibInvD.def_blks ds) by exact (ZdTwinU.DEQs_def_blks _ _ DQY).
    assert (DBL : forall x, In x d -> 0 <= x < 256) by (rewrite Forall_forall in DB; exact DB).
    pose proof SAtY as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZY & _ & _ & _ & _ & _ & _ & _ & _ & DIY).
    destruct (deq_setdict_okP ds X (mkZCall [] 0 z) d DBL DZY (ex_intro _ S (ex_intro _ p DIY)) DQY) as (ERC & DQF).
    assert (SAPX : ZdStmt2DP.stk_apart L pv X lo sp).
    { unfold ZdStmt2DP.stk_apart, ZdStmt2DP.strm_ivls in *. rewrite EDB. exact SAP. }
    assert (DFPX : forall a, dp - 1 <= a < dp + zlength d ->
                     ~ D17b.DP.Tr2.LibRepP.fp_strm pv a /\ ~ D17b.DP.Tr2.LibRepP.fp_blks L (LibInvD.def_blks X) a).
    { rewrite EDB. exact DFP. }
    assert (EIV : ZdStmt2DP.strm_ivls L pv X = ZdStmt2DP.strm_ivls L pv ds)
      by (unfold ZdStmt2DP.strm_ivls; rewrite EDB; reflexivity).
    assert (CHKX : deflateStateCheck X = false) by (unfold deflateStateCheck; rewrite EST; exact CHK).
    (* zlib 1.4: the row's extra test reads strstart and block_start; the walk loads block_start as a long *)
    assert (ESS : ds_strstart X = ds_strstart ds) by ZdTwinU.deq_eq DQY.
    assert (EBS : ds_block_start X = ds_block_start ds) by ZdTwinU.deq_eq DQY.
    pose proof DQ as (_ & _ & _ & BSS0 & _).
    pose proof SAtY as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & SSRX & _) & _).
    assert (BSRX : -2^63 <= ds_block_start X < 2^63) by (rewrite EBS; clear - BSL BSS0 SSRX ESS; lia).
    eapply evt_mono.
    { exact (ZdSetDictP6.sd_twin L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 lo pv dp d z X S p gh SAtY ZP SAPX ATL PVI SPH PVH2 BI DB DL DP0 DPL DFPX CHKX
               (fun i _ => ZdParamsP.twin16_range ds2 i) HBY BSRX
               ltac:(intros W1; apply ADC0; rewrite <- EWR; exact W1)). }
    intros ms' H. cbv beta in H.
    (* zlib 1.4's row (Api14.deflateSetDictionary14_m): one more Z_STREAM_ERROR test in front of 1.3.1's row; the
       test reads wrap, strstart and block_start, which the twin shares *)
    destruct ((ds_wrap ds =? 0) && negb (ds_strstart ds =? ds_block_start ds)) eqn:G.
    { assert (GX : (ds_wrap X =? 0) && negb (ds_strstart X =? ds_block_start X) = true)
        by (rewrite EWR, ESS, EBS; exact G).
      rewrite (sd14_bad X (mkZCall [] 0 z) d GX) in H. rewrite (sd14_bad ds (mkZCall [] 0 z) d G).
      cbv beta iota in H |- *. rewrite EIV in H.
      eapply zd_ret_mono; [exact H |]. intros m' SAm.
      cbn [zr_strm zret_of_cs] in SAm |- *. rewrite ZdParamsP.zs_call_oc in SAm |- *.
      exists (set_strm X (cstrm_of_call (mkZCall [] 0 z))).
      split; [exact (ZdParamsP.deqs_set_strm _ _ _ DQY)|]. split; [exists S, p, gh; exact SAm|].
      destruct (ZdParamsP.R4_strm ds (cstrm_of_call (mkZCall [] 0 z)) R4) as (Q1 & Q2 & Q3).
      exact (conj Q1 (conj Q2 (conj Q3 (ZdRdiStrmU.rdi_set_strm ds z _ RD)))). }
    assert (GX : (ds_wrap X =? 0) && negb (ds_strstart X =? ds_block_start X) = false)
      by (rewrite EWR, ESS, EBS; exact G).
    rewrite (sd14_ok X (mkZCall [] 0 z) d GX) in H. rewrite (sd14_ok ds (mkZCall [] 0 z) d G).
    rewrite (surjective_pairing (Deflate.deflateSetDictionary_m X (mkZCall [] 0 z) d)) in H.
    rewrite (surjective_pairing (Deflate.deflateSetDictionary_m ds (mkZCall [] 0 z) d)).
    cbv beta iota in H |- *.
    rewrite EIV in H. rewrite ERC.
    pose proof (kz_setdict ds (mkZCall [] 0 z) d) as KZ.
    pose proof (sd_ma_bs ds (mkZCall [] 0 z) d) as MABS.
    eapply zd_ret_mono; [exact H |]. intros m' SAm.
    exists (fst (Deflate.deflateSetDictionary_m X (mkZCall [] 0 z) d)).
    split; [exact DQF|]. split; [exists S, p, gh; exact SAm|].
    (* r17 rider: the result's dsk_rdi from the RDI row *)
    pose proof (RDI_SD ds z d R4 RD DB TI0) as RD'. cbv zeta in RD'. rewrite ERC in RD'.   (* the result's stream: the twin call's *)
    enough (Q : ZdRepP.dsk_ranges4 (fst (Deflate.deflateSetDictionary_m ds (mkZCall [] 0 z) d))
                /\ ZdRepP.dsk_legal (fst (Deflate.deflateSetDictionary_m ds (mkZCall [] 0 z) d))
                /\ ZdRepP.dsk_sym (fst (Deflate.deflateSetDictionary_m ds (mkZCall [] 0 z) d)))
      by (destruct Q as (Q1 & Q2 & Q3); exact (conj Q1 (conj Q2 (conj Q3 RD')))).
    apply (R4_kz ds _ R4 KZ); [destruct MABS as [(E & _)|(E & _)]; [left | right]; exact E|].
    destruct MABS as [(_ & E)|(_ & E)]; rewrite E; [exact BSL|].
    assert (EX : ds_strstart (fst (Deflate.deflateSetDictionary_m X (mkZCall [] 0 z) d))
                 = ds_strstart (fst (Deflate.deflateSetDictionary_m ds (mkZCall [] 0 z) d))) by ZdTwinU.deq_eq DQF.
    pose proof SAm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & SSR & _) & _).
    rewrite <- EX. lia.
  Qed.
End SD.
