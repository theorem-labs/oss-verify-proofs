From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require SetDict6uD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictBrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_sd2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDictU4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictU3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictU4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictU5.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation sdf := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uD.sdf.

Definition sd_cutX (X : deflate_state) (z1 : zstrm) (w : Z) (d : list Z) : deflate_state * list Z :=
  ZdDeqDictU4.sd_cut (set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z1))) 0) w d.

Definition sd_FxA (X : deflate_state) (z1 : zstrm) (w : Z) (d : list Z) : deflate_state :=
  let c := sd_cutX X z1 w d in
  ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 (setdict_outer (Z.to_nat (zlength (snd c) + 2))
    (fill_window (ZdDeqDictU4.sd_load (fst c) (snd c))))) (ds_strm (fst c)) w.

Lemma fin_srepA : forall za zf hdr (m : mem) L HA pv S p gh (Y c1 : deflate_state) w st,
  kz Y = kz c1 ->
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv (zstrm_of_cs (ds_strm Y)) (set_gzhead (sdf Y w) (ds_gzhead c1)) S p gh ->
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv (zstrm_of_cs (ds_strm (ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w)))
                 (ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w) S p gh.
Proof.
  intros za zf hdr m L HA pv S p gh Y c1 w st KZ H.
  assert (EG : ds_gzhead c1 = ds_gzhead Y) by exact (eq_sym (f_equal ds_gzhead KZ)).
  rewrite EG in H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSetDictU5.fin_zs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSetDictU5.fin_eq.
  exact (ZdSetDictA3.srep_set_strmA _ _ _ _ _ _ _ _ _ _ _ _ _ H).
Qed.

Lemma cut_keepA : forall X z1 w (d : list Z), (zlength d < ds_w_size X \/ w <> 0) ->
  sd_cutX X z1 w d = (set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z1))) 0,
                      if ds_w_size X <=? zlength d then zskipn (zlength d - ds_w_size X) d else d).
Proof.
  intros X z1 w d H. unfold sd_cutX, ZdDeqDictU4.sd_cut.
  change (ds_w_size (set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z1))) 0)) with (ds_w_size X).
  destruct (ds_w_size X <=? zlength d) eqn:E; [| reflexivity].
  destruct (w =? 0) eqn:E2; [| reflexivity].
  apply Z.leb_le in E. apply Z.eqb_eq in E2. exfalso. lia.
Qed.

Lemma load_callA : forall X z1 (inb : list Z),
  ZdDeqDictU4.sd_load (set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z1))) 0) inb
  = set_strm (set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z1))) 0) (cstrm_of_call (mkZCall inb 0 z1)).
Proof. intros X z1 inb. reflexivity. Qed.

Lemma wsr_shadowA : forall RNG P n, CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> P mod 8 = 0 -> 0 < n -> n mod 8 = 0 ->
  rng RNG (shadow_of P) (n / 8).
Proof.
  intros RNG P n H P0 P8 N0 N8. unfold CalleeF6a.win_shad_rng in H.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in H.
  unfold shadow_of, SHB.
  eapply rng_sub; [exact H| |]; rewrite !Z.shiftr_div_pow2 by (try lia; Z.div_mod_to_equations; lia);
    change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

Lemma rw_c4_eqmA : forall (m : mem) a (v : word) x, bv_unsigned v mod 2 ^ 32 = x mod 2 ^ 32 ->
  rw_cells psegs m a [C4 v] -> rw_cells psegs m a [C4 (Z_to_bv 64 x)].
Proof.
  intros m a v x E ((WF & B) & W). split; [split; [exact WF|] | exact W].
  cbn [cells_bytes cbytes] in B |- *.
  rewrite CellBridge.le4_Z_to_bv. rewrite <- (Z_to_bv_bv_unsigned v) in B. rewrite CellBridge.le4_Z_to_bv in B.
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.Z_to_le_bytes_eqm 4 x (bv_unsigned v)); [exact B|].
  change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). symmetry. exact E.
Qed.

Lemma c4_signedA : forall (m : mem) a (v : word), rw_cells psegs m a [C4 v] ->
  exists ai, -2^31 <= ai < 2^31 /\ rw_cells psegs m a [C4 (Z_to_bv 64 ai)].
Proof.
  intros m a v H. exists ((bv_unsigned v + 2^31) mod 2^32 - 2^31).
  split; [pose proof (Z.mod_pos_bound (bv_unsigned v + 2^31) (2^32) ltac:(lia)); lia|].
  apply (rw_c4_eqmA m a v); [| exact H].
  rewrite Zminus_mod_idemp_l. replace (bv_unsigned v + 2 ^ 31 - 2 ^ 31) with (bv_unsigned v) by ring. reflexivity.
Qed.

Section Entry.
Context {rc : runConstT}.

Lemma sd_entryA : forall RNG za zf hdr (m : mem) L HA pv z X S p gh lo sp,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr ->
  lo + 4704 <= sp -> AddrAU.img_hi <= lo -> HIGHMEM_LO <= lo -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv X) ->
  rng RNG Ck6aStmtF.IMG6A_RLO Ck6aStmtF.IMG6A_RLEN -> rng RNG (sp - 4704) 4704 -> ZdStmtA.slice_okA RNG m pv 112 ->
  (forall b blk, In b (LibRepA.def_blksA X) -> L b = Some blk -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  asdA_geo sp lo pv S /\ asdA_fp RNG sp pv S
  /\ rw_cells psegs m (pv + 56) (asd_strm S za zf)
  /\ rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (ds_status X))]
  /\ rw_cells psegs m (S + 48) [C4 (Z_to_bv 64 (ds_wrap X))]
  /\ rw_cells psegs m (S + 80) [C4 (Z_to_bv 64 (ds_w_size X))]
  /\ rw_cells psegs m (S + 180) [C4 (Z_to_bv 64 (ds_lookahead X))]
  /\ shz0 psegs m pv 112 /\ shz0 psegs m S 5968
  /\ (exists nxt avl outp cap, 0 <= nxt < 2 ^ 64 /\ -2 ^ 31 <= avl < 2 ^ 31
        /\ rw_cells psegs m pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)]
        /\ rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 outp)] /\ rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 cap)]).
Proof using .
  intros RNG za zf hdr m L HA pv z X S p gh lo sp SA H0 SPL LIH LHM SP47 SP16 SAP RI RF RV RB.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof ZS as ZS0.
  destruct ZS0 as (CST & CZA & CZF & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & CNI & CAI & CNO & CAO & _)
                   & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof DI as DI0.
  destruct DI0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & S16 & SIH & S47 & SAM & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & STI & STA & _ & _).
  rewrite PS in STI, STA.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  destruct BL as (GS & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & _).
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IS GS) as KS.
  change ZdRepA.DS_SIZE_A with 5968 in KS.
  assert (KV : pv >= sp \/ pv + 112 <= lo).
  { unfold ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [SV _]. cbn [fst snd] in SV. exact SV. }
  unfold ZdRepA.dsk_apartA in AP. cbn [ZdRepA.all_apartA] in AP. destruct AP as (AV & _).
  apply Forall_cons_iff in AV as [AVS _]. cbn [fst snd] in AVS. change ZdRepA.DS_SIZE_A with 5968 in AVS.
  pose proof (ZdSetDictBrA.grant_sliceA RNG m hdr L _ _ S _ H0 GS IS RB) as SLS.
  change ZdRepA.DS_SIZE_A with 5968 in SLS.
  destruct (ZdSetDictBrA.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
  destruct (ZdSetDictBrA.slice_atA RNG m pv 112 RV ltac:(clear; lia)) as (_ & _ & RgV & WsV).
  destruct WR as (WRS & _).
  change ZdRepA.DS_SIZE_A with 5968 in WRS.
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAM; unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  split.
  { unfold asdA_geo. unfold amem_rng, SHB in SAM, STA |- *.
    split; [clear - SPL; lia|]. split; [exact SP16|]. split; [exact SP47|]. split; [clear - SPL LHM; lia|].
    split; [exact PV0|]. split; [exact PV8|]. split; [exact STA|]. split; [clear - KV; lia|].
    split; [exact S0|]. split; [exact S8|]. split; [exact SAM|]. split; [clear - KS; lia|].
    split; [exact AVS|]. split; [exact SIH|]. split; [exact STI | exact LIH]. }
  split.
  { unfold asdA_fp.
    split; [exact RI|]. split; [apply (rng_sub RNG (sp - 4704) 4704); [exact RF | clear; lia | clear; lia]|].
    split; [exact RgV|].
    split; [exact (wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl)|].
    split; [exact RgS|].
    exact (wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl). }
  split.
  { unfold asd_strm.
    apply A_ckitF.rw_cons; [exact CST|]. cbn [csize].
    apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact CZA]; clear; lia|]. cbn [csize].
    eapply A_ckitF.rw_at_eq; [| exact CZF]; clear; lia. }
  pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8s.
  pose proof (DS6a.ds6a_wrap _ _ _ _ SC) as C48. pose proof (DS6a.ds6a_w_size _ _ _ _ SC) as C80.
  pose proof (DS6a.ds6a_lookahead _ _ _ _ SC) as C180.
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
  split; [apply A_ckitF.rw_of_cell4; [exact C80 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                    | clear - S0; lia | clear - SB0; lia]|].
  split; [apply A_ckitF.rw_of_cell4; [exact C180 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                     | clear - S0; lia | clear - SB0; lia]|].
  destruct SH as (SHZ & SHS & _). rewrite PS in SHZ. change ZdRepA.DS_SIZE_A with 5968 in SHS.
  split; [exact SHZ|]. split; [exact SHS|].
  destruct (c4_signedA m _ ai CAI) as (avl & AVR & CA).
  exists (bv_unsigned ni), avl, (bv_unsigned no), (bv_unsigned ao).
  split; [pose proof (bv_unsigned_in_range 64 ni) as R; unfold bv_modulus in R; exact R|].
  split; [exact AVR|].
  split.
  { apply A_ckitF.rw_cons; [rewrite Z_to_bv_bv_unsigned; rewrite Z.add_0_r in CNI; exact CNI|].
    cbn [csize]. eapply A_ckitF.rw_at_eq; [| exact CA]; clear; lia. }
  split; [rewrite Z_to_bv_bv_unsigned; exact CNO | rewrite Z_to_bv_bv_unsigned; exact CAO].
Qed.

End Entry.
