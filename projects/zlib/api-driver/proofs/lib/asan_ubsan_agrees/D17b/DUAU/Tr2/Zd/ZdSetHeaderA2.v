(*                      (                     writer;                      (                   /        /       ; AU_A08 Section hypothesis ZdStmt2A.deflateSetHeader_stmtA)): D17b/DUAU/Tr2/Zd/ZdSetHeaderA2.v =
   relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text                                 md5                                   paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU by name. One proof-only     edit: each of the 2 `do 30 (destruct k ..)` sentences as two `do 15` with the same body (1.36-1.89 s u across rounds sh1-sh3). REVIEW decisions: none (r14 printed no REVIEW line). It cites ZdSetHeaderA1, whose AU twin comes by the Both route with the SAME 7 declared names (   ). Literal scans (                   , self-tested): no complement of an old image address, no LAYOUT literal (old symbol distance / segment size that moves on AU). This text walks no zlib code and names no deflateSetHeader address (deflateSetHeader is NOT byte-equal ASan vs AU: AddrA fz 396, AddrAU fz 428). *)
(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdSetHeaderA2.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows:      speed (                  ): in the fields_updA loop the munch alternative is tried first and the do 60 loop is two do 30 sentences (a64 2.6 s); BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(*              (ASan deflate, deflateSetHeader's whole call, part 2): the entry's kit (ash_entryA: ZdSetHeaderA1's
   geometry, footprint and cells from the representation, the free stack and the footprint the whole-call statement
   gives; ZdResetA5.drk_entryA's shape) and the representation after the store state->gzhead := head (srep_ghA: the
   gzhead id becomes [hid], its address [hp]; every other part kept across a write set that misses the struct's other
   bytes and the arrays; U's deflateSetHeader_stmtU0_holds, good branch). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdRepLawsA ZdDeflRepA ZdStmtA A_ckitF ZdSetHeaderA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SL := AddrAU.d_static_l_desc.
#[local] Abbreviation SD := AddrAU.d_static_d_desc.
#[local] Abbreviation SB := AddrAU.d_static_bl_desc.

(** ** the entry's kit *)

Lemma ash_entryA : forall RNG za zf hdr (m : mem) L HA pv z X S p gh lo sp,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr ->
  lo + 16 <= sp -> AddrAU.img_hi <= lo -> HIGHMEM_LO <= lo -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv X) ->
  rng RNG Ck6aStmtF.IMG6A_RLO Ck6aStmtF.IMG6A_RLEN -> rng RNG (sp - 16) 16 -> ZdStmtA.slice_okA RNG m pv 112 ->
  (forall b blk, In b (LibRepA.def_blksA X) -> L b = Some blk -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  ZdSetHeaderA1.ashA_geo sp lo pv S /\ ZdSetHeaderA1.ashA_fp RNG sp pv S
  /\ rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]
  /\ rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (ds_status X))]
  /\ rw_cells psegs m (S + 48) [C4 (Z_to_bv 64 (ds_wrap X))] /\ rw_cells psegs m (S + 56) [C8 (Z_to_bv 64 gh)]
  /\ shz0 psegs m pv 112 /\ shz0 psegs m S 80 /\ -2 ^ 31 <= ds_wrap X < 2 ^ 31.
Proof.
  intros RNG za zf hdr m L HA pv z X S p gh lo sp SA H0 SPL LIH LHM SP47 SP16 SAP RI RF RV RB.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  destruct ZS as (CST & CZA & CZF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof DI as DI0.
  destruct DI0 as (WRR & _ & _ & _ & _ & _ & _ & _ & _ & S16 & SIH & S47 & SAM & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & STI & STA & _ & _).
  rewrite PS in STI, STA.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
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
  destruct (SLS S 80 ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia)) as (_ & _ & RgS & WsS).
  destruct (ZdLiftKit2A.slice_atA RNG m pv 112 RV ltac:(clear; lia)) as (_ & _ & RgV & WsV).
  destruct WR as (WRS & _ & _ & _ & _ & _).
  change ZdRepA.DS_SIZE_A with 5968 in WRS.
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAM; unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  split.
  { unfold ZdSetHeaderA1.ashA_geo. unfold amem_rng, SHB in SAM, STA |- *.
    split; [clear - SPL; lia|]. split; [exact SP16|]. split; [exact SP47|]. split; [clear - SPL LHM; lia|].
    split; [exact PV0|]. split; [exact PV8|]. split; [exact STA|]. split; [clear - KV; lia|].
    split; [exact S0|]. split; [exact S8|]. split; [clear - SAM; lia|]. split; [clear - KS; lia|].
    split; [clear - AVS; lia|]. split; [exact SIH|]. split; [exact STI | exact LIH]. }
  split.
  { unfold ZdSetHeaderA1.ashA_fp.
    split; [exact RI|]. split; [exact RF|]. split; [exact RgV|].
    split; [exact (ZdLiftKitA.wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl)|].
    split; [exact RgS|].
    exact (ZdLiftKitA.wsr_shadowA RNG S 80 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl). }
  split.
  { apply A_ckitF.rw_cons; [exact CST|]. cbn [csize].
    apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact CZA]; clear; lia|]. cbn [csize].
    eapply A_ckitF.rw_at_eq; [| exact CZF]; clear; lia. }
  pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8s.
  pose proof (DS6a.ds6a_wrap _ _ _ _ SC) as C48.
  pose proof (MemRel.fields_nth _ _ _ _ _ 7 56 8%nat _ SC eq_refl eq_refl) as C56.
  cbn [ds_gzhead set_gzhead] in C56.
  rewrite PS in C0.
  split.
  { apply A_ckitF.rw_cons.
    - rewrite <- (Z.add_0_r S) at 1.
      apply A_ckitF.rw_of_cell8; [exact C0 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                | clear - S0; lia | clear - SB0; lia].
    - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
        [exact C8s | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
        clear; lia. }
  split; [apply A_ckitF.rw_of_cell4; [exact C48 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                    | clear - S0; lia | clear - SB0; lia]|].
  split; [apply A_ckitF.rw_of_cell8; [exact C56 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                    | clear - S0; lia | clear - SB0; lia]|].
  destruct SH as (SHZ & SHS & _). rewrite PS in SHZ. change ZdRepA.DS_SIZE_A with 5968 in SHS.
  split; [exact SHZ|].
  split; [apply (ShadowKitA.shz0_sub psegs m S 5968);
            [clear - S0; lia | clear; lia | clear; lia | clear; lia | clear - SB0; lia | exact SHS]|].
  clear - WRR; lia.
Qed.

(** ** the representation after state->gzhead := head *)

Lemma srep_ghA : forall za zf hdr (m m' : mem) L HA pv z X S p gh hid hp W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 -> disjoint_from W S 56 -> disjoint_from W (S + 64) 5904 ->
  disjoint_from W (p_window p) (arr_len (ds_window X)) -> disjoint_from W (p_prev p) (2 * arr_len (ds_prev X)) ->
  disjoint_from W (p_head p) (2 * arr_len (ds_head X)) -> disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf X)) ->
  ZdRepA.dsk_shA m' X S p -> rw_cells psegs m' (S + 56) [C8 (Z_to_bv 64 hp)] -> ZRepA.gzh_addrA HA hid hp ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (set_gzhead X hid) S p hp.
Proof.
  intros za zf hdr m m' L HA pv z X S p gh hid hp W SA MU WM DV D1 D2 DW DP DH DB SH' C56 GZ'.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & _ & _ & WIH & W47 & _ & _ & PIH & P47 & _
                    & _ & HIH & H47 & _ & _ & BIH & B47 & _ & _ & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  apply ZdDeflRepA.rw8_cellA in C56.
  unfold ZdRepA.srep_defA_at_hz.
  split; [exact (ZdLiftKitA.zsrep_munchA _ za zf W m m' pv S z ZS MU WM DV)|].
  split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact S13|].
  split; [exact GZ'|].
  split.
  { change (dsl_scalars Segs6a.s6a_segs SL SD SB m S p (set_gzhead X gh)) in SC.
    change (dsl_scalars Segs6a.s6a_segs SL SD SB m' S p (set_gzhead (set_gzhead X hid) hp)).
    unfold dsl_scalars in *.
    eapply ZdLiftKitA.fields_updA; [exact SC | reflexivity |].
    intros k o wd v v' HL HV HV' C.
    (*           (   , proof only): one do 30 as two do 15, same body *)
    do 15 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ (apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                     [ first [ (apply (ZdLiftKitA.disj_subA W S 56 _ _ D1); cbn; clear; lia)
                             | (apply (ZdLiftKitA.disj_subA W (S + 64) 5904 _ _ D2); cbn; clear; lia) ]
                     | clear - S0; lia | clear - S0 S47; cbn; lia ])
                   | exact C56 ]
           | ]).
    do 15 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ (apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                     [ first [ (apply (ZdLiftKitA.disj_subA W S 56 _ _ D1); cbn; clear; lia)
                             | (apply (ZdLiftKitA.disj_subA W (S + 64) 5904 _ _ D2); cbn; clear; lia) ]
                     | clear - S0; lia | clear - S0 S47; cbn; lia ])
                   | exact C56 ]
           | ]).
    (*           (   , proof only): one do 30 as two do 15, same body *)
    do 15 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ (apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                     [ first [ (apply (ZdLiftKitA.disj_subA W S 56 _ _ D1); cbn; clear; lia)
                             | (apply (ZdLiftKitA.disj_subA W (S + 64) 5904 _ _ D2); cbn; clear; lia) ]
                     | clear - S0; lia | clear - S0 S47; cbn; lia ])
                   | exact C56 ]
           | ]).
    do 15 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ (apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                     [ first [ (apply (ZdLiftKitA.disj_subA W S 56 _ _ D1); cbn; clear; lia)
                             | (apply (ZdLiftKitA.disj_subA W (S + 64) 5904 _ _ D2); cbn; clear; lia) ]
                     | clear - S0; lia | clear - S0 S47; cbn; lia ])
                   | exact C56 ]
           | ]).
    destruct k; cbn in HL; discriminate. }
  split; [exact (ZdLiftKitA.arrays_agreeA _ m m' S X AR (ZdLiftKitA.munch_agreeA W m m' MU)
                   (ZdLiftKitA.disj_frA W (S + 212) 5669
                      (ZdLiftKitA.disj_subA W (S + 64) 5904 (S + 212) 5669 D2 ltac:(clear; lia) ltac:(clear; lia)))
                   ltac:(clear - S0; lia) ltac:(clear - S47; lia))|].
  split; [exact TL|]. split; [exact RG|]. split; [exact DZ|]. split; [exact BY|].
  split.
  { unfold DS6a.ds6a_windowA in *. change (ds_window (set_gzhead X hid)) with (ds_window X).
    eapply ZdLiftKitA.cells_munchA; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | clear; lia | clear - WIH; lia
                                     | clear - W47; lia]. }
  split.
  { unfold DS6a.ds6a_prevA in *. change (ds_prev (set_gzhead X hid)) with (ds_prev X).
    eapply ZdLiftKitA.cells_munchA; [exact PA | exact MU | exact DP | clear; lia | clear - PIH; lia | clear - P47; lia]. }
  split.
  { unfold DS6a.ds6a_headA in *. change (ds_head (set_gzhead X hid)) with (ds_head X).
    eapply ZdLiftKitA.cells_munchA; [exact HD | exact MU | exact DH | clear; lia | clear - HIH; lia | clear - H47; lia]. }
  split.
  { unfold DS6a.ds6a_pendA in *. change (ds_pending_buf (set_gzhead X hid)) with (ds_pending_buf X).
    eapply ZdLiftKitA.cells_munchA; [exact PB | exact MU | rewrite Z.mul_1_l; exact DB | clear; lia | clear - BIH; lia
                                     | clear - B47; lia]. }
  split; [exact BL|].
  split.
  { destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [exact (wr_at_transport psegs m m' _ _ W1 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W2 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W3 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W4 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W5 WM)| exact (wr_at_transport psegs m m' _ _ W6 WM)]. }
  split; [exact AP|].
  split; [exact DI | exact SH'].
Qed.
