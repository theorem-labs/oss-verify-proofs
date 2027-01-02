(*                      (                     writer;                      (                   /        /       ; AU_A08 Section hypothesis ZdStmt2A.deflateSetHeader_stmtA)): D17b/DUAU/Tr2/Zd/ZdLiftKitA.v =
   relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text                              md5                                   paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU by name. REVIEW decisions: none (r14 printed no REVIEW line). Literal scans (                   , self-tested): no complement of an old image address, no LAYOUT literal (old symbol distance / segment size that moves on AU). This text walks no zlib code and names no deflateSetHeader address (deflateSetHeader is NOT byte-equal ASan vs AU: AddrA fz 396, AddrAU fz 428). *)
(*                      (claim                    ,             ;           ; api r2         , ASan pin         , lps         ): the r2
   port of         D17b/DUA/Zd/ZdLiftKitA.v (md5                                 , replay-free by grep -c) at D17b/DUA/Tr2 (       path rule):            tools/
                 (no literal to map) +              (the imports at their r2 paths); no other change. *)
(*        (          ; NEW): the lift kit of the ASan deflate API: the general lemmas the deflateSetDictionary lift texts
   (DUA/Zd/ZdSetDictA1 .. A14) hold beside their own steps, copied word for word into a text that does not need
   deflateSetDictionary's fill_window walk. The other functions' lifts cite these (a munch as agreement, cells and
   fields across a munch, the representation kept or updated across a write set, the shadow windows' footprint,
   zd_retA_mono, def_blksA_deq, ..) and no longer wait behind that walk's closure. The setdict texts keep their
   copies. Each block names its source.                     wrote it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require AdlerModel TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill FillWinMem SymEx2Tac SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a DS6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA ShadowKitA A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdRepLawsA ZdDeflRepA ZdStmtA A_ckitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require ZdEnvA.   (*         the Ltac environment (load-time `Ltac X ::=` settings) *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation SL := AddrAU.d_static_l_desc.
#[local] Abbreviation SD := AddrAU.d_static_d_desc.
#[local] Abbreviation SB := AddrAU.d_static_bl_desc.

(* ---- from ZdSetDictA1 ---- *)

Lemma fields_updA : forall segs (m m' : mem) A L vs vs',
  MemRel.fields segs m A L vs -> length vs' = length vs ->
  (forall k o w v v', nth_error L k = Some (o, w) -> nth_error vs k = Some v -> nth_error vs' k = Some v' ->
     MemRel.cell segs m (A + o) w v -> MemRel.cell segs m' (A + o) w v') ->
  MemRel.fields segs m' A L vs'.
Proof.
  intros segs m m' A L. induction L as [|[o w] L IH]; intros vs vs' HF HLen H.
  - destruct vs; [|contradiction]. destruct vs'; [exact I| discriminate].
  - destruct vs as [|v vs]; [contradiction|]. destruct vs' as [|v' vs']; [discriminate|].
    destruct HF as [C HF]. split.
    + exact (H 0%nat o w v v' eq_refl eq_refl eq_refl C).
    + apply (IH vs vs' HF); [cbn in HLen; lia|]. intros k o' w' x x' E1 E2 E3 C'. exact (H (Datatypes.S k) o' w' x x' E1 E2 E3 C').
Qed.

Lemma cell_eqmodA : forall (m : mem) a (w : nat) v v',
  MemRel.cell Segs6a.s6a_segs m a w v -> v mod 2 ^ (8 * Z.of_nat w) = v' mod 2 ^ (8 * Z.of_nat w) ->
  MemRel.cell Segs6a.s6a_segs m a w v'.
Proof.
  intros m a w v v' C E. unfold MemRel.cell in *. rewrite (FillWinMem.Z_to_le_bytes_eqm w v' v) by (symmetry; exact E). exact C.
Qed.

Lemma arrays_agreeA : forall F (m m' : mem) S A,
  DS6a.ds6a_arrays m S A -> MemRel.agree_out F m m' -> MemRel.disj_franges F (S + 212) 5669 ->
  0 <= S -> S + 5881 <= 2 ^ 64 -> DS6a.ds6a_arrays m' S A.
Proof.
  intros F m m' S A H AG D H0 H1.
  assert (SUB : forall P n, S + 212 <= P -> P + n <= S + 5881 -> MemRel.disj_franges F P n).
  { intros P n Ha Hb x Hx. apply D. lia. }
  unfold DS6a.ds6a_arrays, dsl_arrays in *.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  repeat split; (eapply MemRel.cells_agree_out; [exact AG | apply SUB; lia | cbn; lia | lia | lia | eassumption]).
Qed.

Lemma pend_agreeA : forall F (m m' : mem) p A S,
  DS6a.ds6a_pendA m p A -> MemRel.agree_out F m m' ->
  MemRel.disj_franges F (p_pending_buf p) (arr_len (ds_pending_buf A)) ->
  ZdRepA.dsk_invA A S p -> DS6a.ds6a_pendA m' p A.
Proof.
  intros F m m' p A S H AG D IV.
  destruct IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & B16 & BI & B47 & _).
  unfold DS6a.ds6a_pendA in *.
  eapply MemRel.cells_agree_out; [exact AG | rewrite Z.mul_1_l; exact D | cbn; lia | | | exact H]; lia.
Qed.

(* ---- from ZdSetDictA2 ---- *)

Local Ltac fix_at H a := lazymatch type of H with rw_cells _ _ ?b _ => replace b with a in H by (cbn; lia) end.

Fixpoint fr_of (W : list (Z * Z)) : MemRel.franges :=
  match W with [] => [] | (lo, hi) :: W' => (lo, hi - lo) :: fr_of W' end.

Lemma munch_agreeA : forall W (m m' : mem), munch W m m' -> MemRel.agree_out (fr_of W) m m'.
Proof.
  intros W m m' MU x Hx. apply MU. clear MU.
  induction W as [|[lo hi] W IH]; cbn [outside fr_of MemRel.in_franges] in *; [exact I|].
  split; [intros H; apply Hx; left; lia | apply IH; intros H; apply Hx; right; exact H].
Qed.

Lemma outside_appA : forall A B x, outside (A ++ B) x -> outside A x /\ outside B x.
Proof.
  induction A as [|[lo hi] A IH]; intros B x H; cbn [app outside] in *; [split; [exact I | exact H]|].
  destruct H as [H1 H2]. destruct (IH B x H2) as [H3 H4]. split; [split; [exact H1 | exact H3] | exact H4].
Qed.

Lemma outside_app_introA : forall A B x, outside A x -> outside B x -> outside (A ++ B) x.
Proof.
  induction A as [|[lo hi] A IH]; intros B x H1 H2; cbn [app outside] in *; [exact H2|].
  destruct H1 as [H1 H3]. split; [exact H1 | exact (IH B x H3 H2)].
Qed.

Lemma outside_inA : forall W x a b, outside W x -> In (a, b) W -> ~ (a <= x < b).
Proof.
  induction W as [|[lo hi] W IH]; intros x a b H Hin; [destruct Hin|].
  cbn [outside] in H. destruct H as [H1 H2]. destruct Hin as [E|Hin]; [injection E as <- <-; exact H1|].
  exact (IH x a b H2 Hin).
Qed.

Lemma outside_bandA : forall RNG (m : mem) L pv ds lo sp x,
  amem_rng pv 112 -> HIGHMEM_LO <= lo ->
  (forall b blk, In b (LibRepA.def_blksA ds) -> L b = Some blk -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  SHB <= x < HIGHMEM_LO -> outside (ZdStmtA.strm_ivlsA L pv ds ++ [(lo, sp)]) x.
Proof.
  intros RNG m L pv ds lo sp x PVA LHM RB Hx.
  unfold ZdStmtA.strm_ivlsA. cbn [app outside]. split; [unfold amem_rng in PVA; lia|].
  apply outside_app_introA; [| cbn [outside]; split; [lia | exact I]].
  assert (HB : forall ids, (forall b, In b ids -> In b (LibRepA.def_blksA ds)) -> outside (ZdDeflRepA.blk_ivlsA L ids) x).
  { induction ids as [|b ids IH]; intros Hin; [exact I|]. unfold ZdDeflRepA.blk_ivlsA in *. cbn [flat_map].
    apply outside_app_introA; [| apply IH; intros b' Hb'; apply Hin; right; exact Hb'].
    destruct (L b) as [blk|] eqn:E; cbn [outside]; [|exact I]. split; [|exact I].
    intros Hxb. pose proof (RB b blk (Hin b (or_introl eq_refl)) E) as SL.
    destruct (SL (snd (fst blk)) (snd blk) ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & (AM & _) & _).
    unfold amem_rng in AM. lia. }
  exact (HB _ (fun b H => H)).
Qed.

Lemma dsk_shA_munchA : forall (m m' : mem) W ds ds' S p,
  ZdRepA.dsk_shA m ds S p -> munch W m m' -> (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
  ZdRepA.dsk_invA ds S p -> ZdRepA.dsizesA ds ->
  arr_len (ds_window ds') = arr_len (ds_window ds) -> arr_len (ds_prev ds') = arr_len (ds_prev ds) ->
  arr_len (ds_head ds') = arr_len (ds_head ds) -> arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ZdRepA.dsk_shA m' ds' S p.
Proof.
  intros m m' W ds ds' S p (H1 & H2 & H3 & H4 & H5 & H6) MU HW IV DZ LW LP LH LB.
  destruct IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S47 & SAM & _ & _ & W47 & WAM & _ & _ & P47 & PAM
                  & _ & _ & H47 & HAM & _ & _ & B47 & BAM & _ & STA & _ & _).
  destruct DZ as (WB & HBr & EWS & _ & EHS & _ & _ & ELB & _ & DLW & DLP & DLH & DLB & _).
  assert (WS9 : 512 <= ds_w_size ds) by (rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia).
  assert (HS8 : 256 <= ds_hash_size ds) by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; lia).
  assert (LB0 : 0 < ds_lit_bufsize ds) by (rewrite ELB; apply Z.pow_pos_nonneg; lia).
  unfold ZdRepA.dsk_shA, ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in *. rewrite LW, LP, LH, LB.
  unfold amem_rng, SHB, HIGHMEM_LO in SAM, WAM, PAM, HAM, BAM, STA.
  split; [apply (A_u32.shz0_munch psegs W m m'); [lia | lia | lia | exact HW | exact H1 | exact MU]|].
  split; [apply (A_u32.shz0_munch psegs W m m'); [lia | lia | lia | exact HW | exact H2 | exact MU]|].
  split; [apply (A_u32.shz0_munch psegs W m m'); [lia | lia | lia | exact HW | exact H3 | exact MU]|].
  split; [apply (A_u32.shz0_munch psegs W m m'); [lia | lia | lia | exact HW | exact H4 | exact MU]|].
  split; [apply (A_u32.shz0_munch psegs W m m'); [lia | lia | lia | exact HW | exact H5 | exact MU]|].
  apply (A_u32.shz0_munch psegs W m m'); [lia | lia | lia | exact HW | exact H6 | exact MU].
Qed.

Lemma slice_munchA : forall RNG (m m' : mem) W A k,
  ZdStmtA.slice_okA RNG m A k -> munch W m m' -> wmono psegs m m' ->
  (forall x, SHB <= x < HIGHMEM_LO -> outside W x) -> ZdStmtA.slice_okA RNG m' A k.
Proof.
  intros RNG m m' W A k H MU WM HW P n H1 H2 H3.
  destruct (H P n H1 H2 H3) as (SZ & (AM & NB & RLO & RHI & R1 & R2 & R3 & R4 & SW) & RG & WS).
  assert (PB : 0 <= P /\ P + n <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AM; lia).
  split; [exact (A_u32.shz_munch psegs W m m' P n ltac:(lia) ltac:(lia) H3 HW SZ MU)|].
  split; [| exact (conj RG WS)].
  split; [exact AM|]. split; [exact NB|]. exists RLO, RHI. split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
  split; [exact R4|]. unfold ShadowWrA.shw in *. exact (wr_at_transport psegs m m' _ _ SW WM).
Qed.

(* ---- from ZdSetDictA3 ---- *)

Lemma disj_frA : forall W a n, disjoint_from W a n -> MemRel.disj_franges (fr_of W) a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n H x Hx Hin; cbn [fr_of MemRel.in_franges disjoint_from] in *;
    [exact Hin|].
  destruct H as [H1 H2]. destruct Hin as [Hin|Hin]; [lia | exact (IH a n H2 x Hx Hin)].
Qed.

Lemma disj_subA : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; intros a n a' n' H H1 H2; cbn [disjoint_from] in *; [exact I|].
  destruct H as [H3 H4]. split; [lia | exact (IH a n a' n' H4 H1 H2)].
Qed.

Lemma cell_munchA : forall segs W (m m' : mem) a w v,
  MemRel.cell segs m a w v -> munch W m m' -> disjoint_from W a (Z.of_nat w) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  MemRel.cell segs m' a w v.
Proof.
  intros segs W m m' a w v C MU D H0 H1.
  exact (MemRel.cell_agree_out segs _ m m' a w v (munch_agreeA W m m' MU) (disj_frA W a _ D) H0 H1 C).
Qed.

Lemma cells_munchA : forall segs W (m m' : mem) P st w n f,
  MemRel.cells segs m P st w n f -> munch W m m' -> disjoint_from W P (st * n) -> Z.of_nat w <= st -> 0 <= P ->
  P + st * n <= 2 ^ 64 -> MemRel.cells segs m' P st w n f.
Proof.
  intros segs W m m' P st w n f C MU D Hw H0 H1.
  exact (MemRel.cells_agree_out segs _ m m' P st w n f (munch_agreeA W m m' MU) (disj_frA W P _ D) Hw H0 H1 C).
Qed.

Lemma srep_set_strmA : forall za zf hdr (m : mem) L HA pv z X S p gh c,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh ->
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z (set_strm X c) S p gh.
Proof. intros za zf hdr m L HA pv z X S p gh c H. exact H. Qed.

Lemma srep_updA : forall za zf hdr (m m' : mem) L HA pv z z' ds ds' S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  disjoint_from W (S + 212) 5669 ->
  ZdRepA.dsk_shA m' ds' S p ->
  ZRepA.zsrepA ZdRepA.zmsg_defA za zf m' pv S z' -> DS6a.ds6a_scalars m' S p (set_gzhead ds' gh) ->
  DS6a.ds6a_headA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds ->
  ds_pending_buf ds' = ds_pending_buf ds -> arr_len (ds_head ds') = arr_len (ds_head ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  (forall mm, DS6a.ds6a_arrays mm S ds -> DS6a.ds6a_arrays mm S ds') ->
  TreeModel.tree_lens ds' -> ZdRepA.dsk_rangesA ds' -> ZdRepA.dsizesA ds' -> ZdRepA.dsk_bytesA ds' ->
  ZdRepA.dsk_invA ds' S p ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z' ds' S p gh.
Proof.
  intros za zf hdr m m' L HA pv z z' ds ds' S p gh W SA MU WM DW DP DB DT SH' ZS' SC' HD' EG EW EP EB EH
         ES EWB EPB EHB EBB ARC TL' RG' DZ' BY' DI'.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & _ & _ & WIH & W47 & _ & _ & PIH & P47 & _
                    & _ & _ & _ & _ & _ & BIH & B47 & _ & _ & _ & _ & _).
  unfold ZdRepA.srep_defA_at_hz.
  split; [exact ZS'|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact S13|].
  split; [rewrite EG; exact GZ|].
  split; [exact SC'|].
  split; [apply ARC; exact (arrays_agreeA _ m m' S ds AR (munch_agreeA W m m' MU)
                              (disj_frA W _ _ DT) ltac:(clear - S0; lia) ltac:(clear - S47; unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47; lia))|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact BY'|].
  split.
  { unfold DS6a.ds6a_windowA in *. rewrite EW.
    eapply cells_munchA; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | clear; lia | clear - WIH; lia
                         | clear - W47; lia]. }
  split.
  { unfold DS6a.ds6a_prevA in *. rewrite EP.
    eapply cells_munchA; [exact PA | exact MU | exact DP | clear; lia | clear - PIH; lia | clear - P47; lia]. }
  split; [exact HD'|].
  split.
  { unfold DS6a.ds6a_pendA in *. rewrite EB.
    eapply cells_munchA; [exact PB | exact MU | rewrite Z.mul_1_l; exact DB | clear; lia | clear - BIH; lia
                         | clear - B47; lia]. }
  split.
  { unfold ZdRepA.dsk_blocksA, ZdRepA.dsk_boutA, LibRepA.def_blksA in *.
    rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EB, EH. exact BL. }
  split.
  { unfold ZdRepA.dsk_wrA in *. rewrite EW, EP, EB, EH. destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [exact (wr_at_transport psegs m m' _ _ W1 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W2 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W3 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W4 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W5 WM)| exact (wr_at_transport psegs m m' _ _ W6 WM)]. }
  split; [unfold ZdRepA.dsk_apartA in *; rewrite EW, EP, EB, EH; exact AP|].
  split; [exact DI' | exact SH'].
Qed.

(* ---- from ZdSetDictA4 ---- *)

Lemma wsr_shadowA : forall RNG P n, CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> P mod 8 = 0 -> 0 < n -> n mod 8 = 0 ->
  rng RNG (shadow_of P) (n / 8).
Proof.
  intros RNG P n H P0 P8 N0 N8. unfold CalleeF6a.win_shad_rng in H.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in H.
  unfold shadow_of, SHB.
  eapply rng_sub; [exact H| |]; rewrite !Z.shiftr_div_pow2 by (try lia; Z.div_mod_to_equations; lia);
    change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

(* ---- from ZdSetDictA6 ---- *)

Definition sh_ivl (a n : Z) : Z * Z := (shadow_of a, shadow_of a + Z.of_nat (nshz a n)).

Lemma munch_drop_shA : forall W (m m' : mem) a n,
  munch (W ++ [sh_ivl a n]) m m' -> shz0 psegs m a n -> shz0 psegs m' a n -> 0 <= a -> a + n <= 2 ^ 47 -> 0 < n ->
  munch W m m'.
Proof.
  intros W m m' a n MU H H' A0 A1 N0 x Hx.
  assert (Z0 : forall mm, shz0 psegs mm a n -> shadow_of a <= bv_unsigned x < shadow_of a + Z.of_nat (nshz a n) ->
                 mm x = Some (Z_to_bv 8 0)).
  { intros mm (_ & _ & HR) Hin. unfold shadow_of in *.
    assert (SB : SHB <= Z.shiftr a 3 + SHB) by (rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.div_pos a (2 ^ 3) A0 ltac:(lia)); lia).
    set (i := Z.to_nat (bv_unsigned x - (Z.shiftr a 3 + SHB))).
    rewrite repeat_length in HR.
    specialize (HR i ltac:(subst i; lia)). rewrite nth_error_repeat in HR by (subst i; lia).
    replace (Mem.wa (Z.shiftr a 3 + SHB + Z.of_nat i)) with x in HR
      by (subst i; unfold Mem.wa; rewrite Z2Nat.id by lia; replace (Z.shiftr a 3 + SHB + (bv_unsigned x - (Z.shiftr a 3 + SHB)))
            with (bv_unsigned x) by lia; rewrite Z_to_bv_bv_unsigned; reflexivity).
    unfold Mem.mrd in HR. destruct (mm x) as [b|] eqn:E; [exact HR|].
    rewrite ref_seg_rom_none in HR; [discriminate|]. right. unfold SHB in SB, Hin. clear - SB Hin. lia. }
  destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of a)) as [L|L];
    [| destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of a + Z.of_nat (nshz a n))) as [R|R]].
  - apply MU. apply outside_app_introA; [exact Hx|]. unfold sh_ivl. cbn [outside]. split; [lia | exact I].
  - rewrite (Z0 m' H' ltac:(lia)), (Z0 m H ltac:(lia)). reflexivity.
  - apply MU. apply outside_app_introA; [exact Hx|]. unfold sh_ivl. cbn [outside]. split; [lia | exact I].
Qed.

Lemma fields_munchA : forall segs W (m m' : mem) A L vs size,
  MemRel.fields segs m A L vs -> MemRel.layout_within L size = true -> munch W m m' -> disjoint_from W A size ->
  0 <= A -> A + size <= 2 ^ 64 -> MemRel.fields segs m' A L vs.
Proof.
  intros segs W m m' A L. induction L as [|[o w] L' IH]; intros vs size Hf HL MU D HA HAs.
  - destruct vs; [exact I | destruct Hf].
  - destruct vs as [|v vs']; [destruct Hf|]. destruct Hf as [Hc Hf'].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs' size Hf' HL' MU D HA HAs)].
    eapply cell_munchA; [exact Hc | exact MU | | lia | lia]. eapply disj_subA; [exact D | lia | lia].
Qed.

Lemma zsrep_munchA : forall mok za zf W (m m' : mem) pv S z,
  ZRepA.zsrepA mok za zf m pv S z -> munch W m m' -> wmono psegs m m' -> disjoint_from W pv 112 ->
  ZRepA.zsrepA mok za zf m' pv S z.
Proof.
  intros mok za zf W m m' pv S z ZS MU WM D. unfold ZRepA.zsrepA in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2. eapply rw_cells_transport; [exact H | exact MU | exact WM |].
    apply (disj_subA W pv 112); first [exact D | lia]. }
  split; [apply T; [exact C1| lia| cbn; lia]|].
  split; [apply T; [exact C2| lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia]|].
  split; [apply T; [exact C4| lia| cbn; lia]|].
  split; [apply T; [exact C5| lia| cbn; lia]|].
  split; [apply T; [exact C6| lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia]|].
  split; [apply T; [exact C8| lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end; apply T;
          first [eassumption | lia | cbn; lia]|].
  exact R.
Qed.

Lemma srep_keepA : forall za zf hdr (m m' : mem) L HA pv z ds S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 -> disjoint_from W S 5968 -> disjoint_from W (p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (p_prev p) (2 * arr_len (ds_prev ds)) -> disjoint_from W (p_head p) (2 * arr_len (ds_head ds)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf ds)) -> ZdRepA.dsk_shA m' ds S p ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z ds S p gh.
Proof.
  intros za zf hdr m m' L HA pv z ds S p gh W SA MU WM DV DS DW DP DH DB SH'.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SL).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S47 & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & _ & HIH & H47 & _ & _ & _ & _ & _ & _ & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  apply (srep_updA za zf hdr m m' L HA pv z z ds ds S p gh W SA MU WM DW DP DB
           ltac:(apply (disj_subA W S 5968 _ _ DS); clear; lia) SH').
  - exact (zsrep_munchA _ za zf W m m' pv S z ZS MU WM DV).
  - unfold DS6a.ds6a_scalars in *.
    exact (fields_munchA _ W m m' S _ _ 5968 SC DS6a.ds6a_layout_within MU DS ltac:(clear - S0; lia) ltac:(clear - S47; lia)).
  - unfold DS6a.ds6a_headA in *.
    eapply cells_munchA; [exact HD | exact MU | exact DH | clear; lia | clear - HIH; lia | clear - H47; lia].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros mm H. exact H.
  - exact TL.
  - exact RG.
  - exact DZ.
  - exact BY.
  - exact DI.
Qed.

(* ---- from ZdSetDictA7 ---- *)

Lemma wsr_nshzA : forall RNG P n, CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> 0 < n ->
  rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros RNG P n H P0 N0. unfold CalleeF6a.win_shad_rng in H.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in H.
  unfold shadow_of, nshz, SHB.
  eapply rng_sub; [exact H| |]; rewrite !Z.shiftr_div_pow2 by (try lia; Z.div_mod_to_equations; lia);
    change (2 ^ 3) with 8; rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia.
Qed.

(* ---- from ZdSetDictA8 ---- *)

Lemma rw_of_cell2A : forall (m : mem) a v, MemRel.cell Segs6a.s6a_segs m a 2 v -> MemRel.mapped m a 2 -> 0 <= a ->
  a + 2 <= 2 ^ 64 -> rw_cells psegs m a [C2 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1. split; [exact (CellBridge.cell_ro_cells_C2 psegs m a v H H0 H1)|].
  cbn [cells_size csize]. apply A_ckitF.wr_at_of_mapped; [exact M | lia | lia].
Qed.

Lemma cell_of_rw2A : forall (m : mem) a v, rw_cells psegs m a [C2 (Z_to_bv 64 v)] -> MemRel.cell Segs6a.s6a_segs m a 2 v.
Proof.
  intros m a v ((_ & B) & _). cbn [cells_bytes cbytes] in B. rewrite app_nil_r, CellBridge.le2_Z_to_bv in B.
  unfold MemRel.cell. pose proof (bytes_at_rdn psegs m a (Z_to_le_bytes 2 v) 0 2 B ltac:(rewrite length_Z_to_le_bytes; lia))
    as R.
  change (Z.of_nat 0) with 0 in R. rewrite Z.add_0_r, skipn_O in R.
  rewrite firstn_all2 in R by (rewrite length_Z_to_le_bytes; lia). exact R.
Qed.

Lemma fs_repeatA : forall (b : byte) j N, (j + 2 <= N)%nat -> firstn 2 (skipn j (repeat b N)) = [b; b].
Proof.
  intros b j. induction j as [|j IH]; intros N H.
  - destruct N as [|[|N]]; [lia | lia | reflexivity].
  - destruct N as [|N]; [lia|]. cbn [repeat skipn]. apply IH. lia.
Qed.

Lemma cells_zeroA : forall (m : mem) D k, 0 <= k -> 0 <= D -> D + 2 * k <= 2 ^ 64 ->
  rw_cells psegs m D [CB (Z.to_nat (2 * k)) (repeat (MemFill.ms_bb 0) (Z.to_nat (2 * k)))] ->
  MemRel.cells Segs6a.s6a_segs m D 2 2 k (fun _ => 0).
Proof.
  intros m D k K0 D0 D1 ((_ & B) & _) i Hi. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  unfold MemRel.cell.
  pose proof (bytes_at_rdn psegs m D _ (Z.to_nat (2 * i)) 2 B ltac:(rewrite repeat_length; lia)) as R.
  rewrite Z2Nat.id in R by lia.
  rewrite fs_repeatA in R by lia.
  replace [MemFill.ms_bb 0; MemFill.ms_bb 0] with (Z_to_le_bytes 2 0) in R
    by (cbn; repeat first [reflexivity | (apply bv_eq; reflexivity) | f_equal]).
  exact R.
Qed.

(* (ZdSetDictA10.srep_twin16A stays where it is: it names U's ZdParamsU.twin16, and only deflateParams' lift cites it) *)

(* ---- from ZdSetDictA14 ---- *)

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
