(*                      (                  helper line;                          ): D17b/DUAU/Tr2/Zd/ZdResetA5.v, the AU port by the 11-15 Both route: the Both text D17b/Both/DUA/Zd/ZdResetA5.v (             , unreplayed, five-pattern guard OK) by the shared bundle                                       +                , then                +                 (byte-identical, 0 REVIEW),            read by hand; built over                     Names and statements kept. Hand changes: none. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zd/ZdResetA5.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none.
   BOTH image (b5,           ): ONE NUMBER of the statement drk_dropA differs from the template's: deflateResetKeep's
   frame is 32 (both listing l.98218; the laid both A_drkStmt's write set of adrkA_enter); the ASan text had 48. Its
   proof takes the laid A_drk2F.win_nshz (stated at a 48-byte frame) at sp + 16. drk_entryA KEEPS 4160 as the room
   it asks of its caller: a sufficient bound (the both call needs 32 + 4096), as the laid ZdInitRsA1.drk_entryI. *)
(*              (ASan deflate, deflateResetKeep's whole call, part 5): the entry's kit. drk_entryA: adrkA_enter's
   geometry, footprint and cells from the representation, the free stack and the footprint the whole-call statement
   gives (ZdSetDictA4.sd_entryA's shape); drk_dropA: adrkA_enter's write set without the stack window's shadow, zero
   before and after (ZdLiftKitA.munch_drop_shA); the DS6a facts across set_gzhead (U's ZdResetU.arrays_gz /
   pendA_gz). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanMemset6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_drk2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(** ** the DS6a facts do not read gzhead's id *)

Lemma arrays_gzA : forall (m : mem) S X gh, DS6a.ds6a_arrays m S (set_gzhead X gh) -> DS6a.ds6a_arrays m S X.
Proof. intros m S X gh H. exact H. Qed.
Lemma pendA_gzA : forall (m : mem) p X gh, DS6a.ds6a_pendA m p (set_gzhead X gh) -> DS6a.ds6a_pendA m p X.
Proof. intros m p X gh H. exact H. Qed.

(** ** adrkA_enter's write set without the stack window's shadow *)

(* zlib 1.4 (                 ): the write set has the gzhead cell (S + 56, S + 64) too *)
Lemma drk_dropA : forall (m m1 : mem) sp pv S,
  munch [(sp - 32 - Callee6a.AM_STK, sp); (shadow_of (sp - 32 - Callee6a.AM_STK), shadow_of (sp - 32));
         (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 104); (S + 8, S + 12); (S + 32, S + 52);
         (S + 76, S + 80); (S + 56, S + 64)] m m1 ->
  shz0 psegs m (sp - 32 - 4096) 4096 -> shz0 psegs m1 (sp - 32 - 4096) 4096 ->
  sp mod 16 = 0 -> HIGHMEM_LO <= sp - 32 - 4096 -> sp <= 2 ^ 47 ->
  munch [(sp - 32 - 4096, sp); (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 104); (S + 8, S + 12);
         (S + 32, S + 52); (S + 76, S + 80); (S + 56, S + 64)] m m1.
Proof.
  intros m m1 sp pv S MU Z0 Z1 H16 HL H47. unfold Callee6a.AM_STK in MU.
  assert (H0 : 0 <= sp - 32 - 4096) by (unfold HIGHMEM_LO in HL; lia).
  (* BOTH: the laid window lemma is stated at a 48-byte frame: taken at sp + 16 *)
  destruct (A_drk2F.win_nshz (sp + 16) ltac:(clear - H16; Z.div_mod_to_equations; lia) ltac:(clear - H0; lia))
    as (NW & EW).
  replace (sp + 16 - 48 - 4096) with (sp - 32 - 4096) in NW, EW by lia.
  replace (sp + 16 - 48) with (sp - 32) in EW by lia.
  apply (ZdLiftKitA.munch_drop_shA _ m m1 (sp - 32 - 4096) 4096); [| exact Z0 | exact Z1 | exact H0 | lia | lia].
  eapply munch_weaken; [| exact MU]. intros x Hx.
  unfold ZdLiftKitA.sh_ivl in Hx. rewrite NW in Hx. rewrite EW.
  cbn [app outside] in Hx |- *.
  destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & _).
  repeat split; assumption.
Qed.

(** ** the entry's kit *)

Lemma drk_entryA : forall RNG za zf hdr (m : mem) L HA pv z X S p gh lo sp,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr ->
  lo + 4160 <= sp -> AddrAU.img_hi <= lo -> HIGHMEM_LO <= lo -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv X) ->
  rng RNG Ck6aStmtF.IMG6A_RLO Ck6aStmtF.IMG6A_RLEN -> rng RNG (sp - 4160) 4160 -> ZdStmtA.slice_okA RNG m pv 112 ->
  (forall b blk, In b (LibRepA.def_blksA X) -> L b = Some blk -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  drkA_geo sp lo pv S /\ drkA_fp RNG sp pv S
  /\ (exists tin tom dt adl, drk_strm m pv S tin tom za zf dt adl)
  /\ drk_state m pv S (ds_status X) (p_pending_buf p) (Z_to_bv 64 (p_pending_buf p + ds_pending_out X))
       (Z_to_bv 64 (ds_pending X)) (ds_wrap X) (Z_to_bv 64 (ds_last_flush X))
  /\ shz0 psegs m pv 112 /\ shz0 psegs m S 5968 /\ Callee6a.asan_win m (pv + 40) 16
  /\ 0 <= p_pending_buf p < 2 ^ 64 /\ -2 ^ 31 < ds_wrap X < 2 ^ 31
  (* zlib 1.4 (                 ): the whole struct's footprint and shadow (adrkA_enter's 1.4 form), the gzhead /
     level / matches cells the 1.4 code reads or clears before _tr_init, and level's range *)
  /\ drk_state14 m S (Z_to_bv 64 gh) (ds_level X) (ds_matches X) /\ -2 ^ 31 <= ds_level X < 2 ^ 31.
Proof.
  intros RNG za zf hdr m L HA pv z X S p gh lo sp SA H0 SPL LIH LHM SP47 SP16 SAP RI RF RV RB.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  destruct ZS as (CST & CZA & CZF & _ & CTI & _ & CDT & CAD & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof DI as DI0.
  destruct DI0 as (WRR & _ & _ & _ & _ & _ & _ & _ & _ & S16 & SIH & S47 & SAM & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & BIH & B47 & _ & STI & STA & _ & _).
  rewrite PS in STI, STA.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof DZ as (_ & HBr & _ & _ & _ & _ & _ & ELB & _ & _ & _ & _ & DLB & _).
  assert (LB0 : 0 < ds_lit_bufsize X) by (rewrite ELB; apply Z.pow_pos_nonneg; lia).
  destruct BL as (GS & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & _).
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IS GS) as KS.
  change ZdRepA.DS_SIZE_A with 5968 in KS.
  assert (KV : pv >= sp \/ pv + 112 <= lo).
  { unfold ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [SV _]. cbn [fst snd] in SV. exact SV. }
  unfold ZdRepA.dsk_apartA in AP. cbn [ZdRepA.all_apartA] in AP. destruct AP as (AV & _).
  apply Forall_cons_iff in AV as [AVS _]. cbn [fst snd] in AVS. change ZdRepA.DS_SIZE_A with 5968 in AVS.
  pose proof (ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ S _ H0 GS IS RB) as SLS.
  change ZdRepA.DS_SIZE_A with 5968 in SLS.
  destruct (ZdLiftKit2A.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
  destruct (ZdLiftKit2A.slice_atA RNG m pv 112 RV ltac:(clear; lia)) as (_ & _ & RgV & WsV).
  destruct (RV (pv + 40) 16 ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia)) as (_ & AW40 & _ & Ws40).
  destruct WR as (WRS & _ & _ & _ & _ & WRV).
  change ZdRepA.DS_SIZE_A with 5968 in WRS. rewrite PS in WRV.
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (MV : MemRel.mapped m pv 112) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRV | right; exact STI]).
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAM; unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  assert (VB0 : 0 <= pv /\ pv + 112 <= 2 ^ 47) by (clear - STA; unfold amem_rng, SHB, HIGHMEM_LO in STA; lia).
  split.
  { unfold drkA_geo, Callee6a.AM_STK. unfold amem_rng, SHB in SAM, STA |- *.
    split; [clear - SPL; lia|]. split; [exact SP16|]. split; [exact SP47|]. split; [clear - SPL LHM; lia|].
    split; [exact PV0|]. split; [exact PV8|]. split; [exact STA|]. split; [clear - KV; lia|].
    split; [exact S0|]. split; [exact S8|]. split; [clear - SAM; lia|]. split; [clear - KS; lia|].
    split; [clear - AVS; lia|]. split; [exact SIH|]. split; [exact STI | exact LIH]. }
  split.
  { unfold drkA_fp, Callee6a.AM_STK.
    split; [exact RI|].
    split; [apply (rng_sub RNG (sp - 4160) 4160); [exact RF | clear; lia | clear; lia]|].
    split; [exact RgV|].
    split; [exact (ZdLiftKitA.wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl)|].
    split; [exact RgS|].
    split; [exact (ZdLiftKitA.wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl)|].
    exact Ws40. }
  split.
  { destruct (AsanMemset6a.am_rwc_of_mapped m (pv + 40) 16
                ltac:(eapply A_ckitF.mapped_sub'; [exact MV | clear; lia | clear; lia])
                ltac:(clear - VB0; lia) ltac:(clear; lia) ltac:(clear - VB0; lia)) as (tom & TOM).
    exists (Z_to_bv 64 (zs_total_in z)), tom, (Z_to_bv 64 (zs_data_type z)), (Z_to_bv 64 (zs_adler z)).
    unfold drk_strm.
    split; [exact CTI|]. split; [exact TOM|].
    split.
    { apply A_ckitF.rw_cons; [exact CST|]. cbn [csize].
      apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact CZA]; clear; lia|]. cbn [csize].
      eapply A_ckitF.rw_at_eq; [| exact CZF]; clear; lia. }
    split; [exact CDT | exact CAD]. }
  pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8s.
  pose proof (DS6a.ds6a_pending_buf _ _ _ _ SC) as C16. pose proof (DS6a.ds6a_pending_out _ _ _ _ SC) as C32.
  pose proof (DS6a.ds6a_pending _ _ _ _ SC) as C40. pose proof (DS6a.ds6a_wrap _ _ _ _ SC) as C48.
  pose proof (DS6a.ds6a_last_flush _ _ _ _ SC) as C76.
  rewrite PS in C0.
  split.
  { unfold drk_state.
    split.
    { apply A_ckitF.rw_cons.
      - rewrite <- (Z.add_0_r S) at 1.
        apply A_ckitF.rw_of_cell8; [exact C0 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                  | clear - S0; lia | clear - SB0; lia].
      - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
          [exact C8s | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
          clear; lia. }
    split; [apply A_ckitF.rw_of_cell8; [exact C16 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                     | clear - S0; lia | clear - SB0; lia]|].
    split.
    { apply A_ckitF.rw_cons;
        [apply A_ckitF.rw_of_cell8; [exact C32 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]|].
      cbn [csize]. apply A_ckitF.rw_cons.
      - eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell8;
          [exact C40 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
          clear; lia.
      - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
          [exact C48 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
          clear; lia. }
    apply A_ckitF.rw_of_cell4; [exact C76 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                              | clear - S0; lia | clear - SB0; lia]. }
  destruct SH as (SHZ & SHS & _). rewrite PS in SHZ. change ZdRepA.DS_SIZE_A with 5968 in SHS.
  split; [exact SHZ|].
  split; [exact SHS|].
  split; [exact AW40|].
  split; [clear - BIH B47 DLB LB0; lia|]. split; [clear - WRR; lia|].
  (* zlib 1.4: gzhead (field 7 at 56), level (196), matches (field 54 at 5928) *)
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 7 56 8%nat _ SC eq_refl eq_refl) as C56.
  pose proof (DS6a.ds6a_level _ _ _ _ SC) as C196.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 54 5928 4%nat _ SC eq_refl eq_refl) as C5928.
  cbn [ds_gzhead ds_level ds_matches set_gzhead] in C56, C196, C5928.
  split.
  { unfold drk_state14.
    split; [apply A_ckitF.rw_of_cell8; [exact C56 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                     | clear - S0; lia | clear - SB0; lia]|].
    split; [apply A_ckitF.rw_of_cell4; [exact C196 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                     | clear - S0; lia | clear - SB0; lia]|].
    apply A_ckitF.rw_of_cell4; [exact C5928 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                              | clear - S0; lia | clear - SB0; lia]. }
  destruct RG as (_ & _ & _ & _ & _ & _ & _ & LVR). exact LVR.
Qed.
