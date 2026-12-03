(*                      (                         ;                            LOCAL RESTATES,            row Zc/ZcSdKitA
   MINE): the 15 image-free declarations of the SDICT chain that my AU C2 CurA and ZcDeflA1K use (directly or through
   each other), restated WORD FOR WORD under distinct names zcsd_<name>, so that those texts need no ZdSetDict* text.
   Route: port_r4 +             of the 11-15       Both texts (unreplayed copies, 0 replay lines), then retarget_r5 +
               (no change: 0 image literals). Requires: the sources' own, minus every ZdSetDict* text and every module
   not placed in        Sources (file, Both md5, name):
   - D17b/Both/DUA/Zd/ZdSetDictA2.v dc411ba8 fr_of -> zcsd_fr_of
   - D17b/Both/DUA/Zd/ZdSetDictA2.v dc411ba8 munch_agreeA -> zcsd_munch_agreeA
   - D17b/Both/DUA/Zd/ZdSetDictA2.v dc411ba8 dsk_shA_munchA -> zcsd_dsk_shA_munchA
   - D17b/Both/DUA/Zd/ZdSetDictA1.v 8807472c arrays_agreeA -> zcsd_arrays_agreeA
   - D17b/Both/DUA/Zd/ZdSetDictA3.v 221c7367 disj_frA -> zcsd_disj_frA
   - D17b/Both/DUA/Zd/ZdSetDictA3.v 221c7367 disj_subA -> zcsd_disj_subA
   - D17b/Both/DUA/Zd/ZdSetDictA3.v 221c7367 cell_munchA -> zcsd_cell_munchA
   - D17b/Both/DUA/Zd/ZdSetDictA3.v 221c7367 cells_munchA -> zcsd_cells_munchA
   - D17b/Both/DUA/Zd/ZdSetDictA3.v 221c7367 srep_updA -> zcsd_srep_updA
   - D17b/Both/DUA/Zd/ZdSetDictA6.v 38a4b2fb fields_munchA -> zcsd_fields_munchA
   - D17b/Both/DUA/Zd/ZdSetDictA6.v 38a4b2fb zsrep_munchA -> zcsd_zsrep_munchA
   - D17b/Both/DUA/Zd/ZdSetDictA6.v 38a4b2fb srep_keepA -> zcsd_srep_keepA
   - D17b/Both/DUA/Zd/ZdSetDictBrA.v 6d7e15f9 shw_subA -> zcsd_shw_subA
   - D17b/Both/DUA/Zd/ZdSetDictBrA.v 6d7e15f9 rwin_of_winA -> zcsd_rwin_of_winA
   - D17b/Both/DUA/Zd/ZdSetDictBrA.v 6d7e15f9 wsr_subA -> zcsd_wsr_subA *)
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Image.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require SetDict6uD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SetDict6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdtStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdbStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require TreeModel.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require SetDict6uM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWin6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SL := AddrAU.d_static_l_desc.

Fixpoint zcsd_fr_of (W : list (Z * Z)) : MemRel.franges :=
  match W with [] => [] | (lo, hi) :: W' => (lo, hi - lo) :: zcsd_fr_of W' end.

Lemma zcsd_munch_agreeA : forall W (m m' : mem), munch W m m' -> MemRel.agree_out (zcsd_fr_of W) m m'.
Proof.
  intros W m m' MU x Hx. apply MU. clear MU.
  induction W as [|[lo hi] W IH]; cbn [outside zcsd_fr_of MemRel.in_franges] in *; [exact I|].
  split; [intros H; apply Hx; left; lia | apply IH; intros H; apply Hx; right; exact H].
Qed.

(** the zero shadow of the state's six ranges, across a write set that misses the shadow band *)
Lemma zcsd_dsk_shA_munchA : forall (m m' : mem) W ds ds' S p,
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

(** the struct's tree arrays (S + 212 .. S + 5881) survive a write set apart from them *)
Lemma zcsd_arrays_agreeA : forall F (m m' : mem) S A,
  DS6a.ds6a_arrays m S A -> MemRel.agree_out F m m' -> MemRel.disj_franges F (S + 212) 5669 ->  (* 5669 = 5881 - 212: the length of                       ' span (placed AU DS6a.ds6a_arrays) *)
  0 <= S -> S + 5881 <= 2 ^ 64 -> DS6a.ds6a_arrays m' S A.  (* 212 .. 5881:                       ' span = DS6a.ds6a_arrays (placed AU): dyn_ltree at S + 212 .. depth's 573 cells at S + 5308 *)
Proof.
  intros F m m' S A H AG D H0 H1.
  assert (SUB : forall P n, S + 212 <= P -> P + n <= S + 5881 -> MemRel.disj_franges F P n).  (* 212 .. 5881:                       ' span = DS6a.ds6a_arrays (placed AU): dyn_ltree at S + 212 .. depth's 573 cells at S + 5308 *)
  { intros P n Ha Hb x Hx. apply D. lia. }
  unfold DS6a.ds6a_arrays, dsl_arrays in *.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  repeat split; (eapply MemRel.cells_agree_out; [exact AG | apply SUB; lia | cbn; lia | lia | lia | eassumption]).
Qed.

Lemma zcsd_disj_frA : forall W a n, disjoint_from W a n -> MemRel.disj_franges (zcsd_fr_of W) a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n H x Hx Hin; cbn [zcsd_fr_of MemRel.in_franges disjoint_from] in *;
    [exact Hin|].
  destruct H as [H1 H2]. destruct Hin as [Hin|Hin]; [lia | exact (IH a n H2 x Hx Hin)].
Qed.

Lemma zcsd_disj_subA : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; intros a n a' n' H H1 H2; cbn [disjoint_from] in *; [exact I|].
  destruct H as [H3 H4]. split; [lia | exact (IH a n a' n' H4 H1 H2)].
Qed.

Lemma zcsd_cell_munchA : forall segs W (m m' : mem) a w v,
  MemRel.cell segs m a w v -> munch W m m' -> disjoint_from W a (Z.of_nat w) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  MemRel.cell segs m' a w v.
Proof.
  intros segs W m m' a w v C MU D H0 H1.
  exact (MemRel.cell_agree_out segs _ m m' a w v (zcsd_munch_agreeA W m m' MU) (zcsd_disj_frA W a _ D) H0 H1 C).
Qed.

Lemma zcsd_cells_munchA : forall segs W (m m' : mem) P st w n f,
  MemRel.cells segs m P st w n f -> munch W m m' -> disjoint_from W P (st * n) -> Z.of_nat w <= st -> 0 <= P ->
  P + st * n <= 2 ^ 64 -> MemRel.cells segs m' P st w n f.
Proof.
  intros segs W m m' P st w n f C MU D Hw H0 H1.
  exact (MemRel.cells_agree_out segs _ m m' P st w n f (zcsd_munch_agreeA W m m' MU) (zcsd_disj_frA W P _ D) Hw H0 H1 C).
Qed.

Lemma zcsd_srep_updA : forall za zf hdr (m m' : mem) L HA pv z z' ds ds' S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  disjoint_from W (S + 212) 5669 ->  (* 5669 = 5881 - 212: the length of                       ' span (placed AU DS6a.ds6a_arrays) *)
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
  split; [apply ARC; exact (zcsd_arrays_agreeA _ m m' S ds AR (zcsd_munch_agreeA W m m' MU)
                              (zcsd_disj_frA W _ _ DT) ltac:(clear - S0; lia) ltac:(clear - S47; unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47; lia))|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact BY'|].
  split.
  { unfold DS6a.ds6a_windowA in *. rewrite EW.
    eapply zcsd_cells_munchA; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | clear; lia | clear - WIH; lia
                         | clear - W47; lia]. }
  split.
  { unfold DS6a.ds6a_prevA in *. rewrite EP.
    eapply zcsd_cells_munchA; [exact PA | exact MU | exact DP | clear; lia | clear - PIH; lia | clear - P47; lia]. }
  split; [exact HD'|].
  split.
  { unfold DS6a.ds6a_pendA in *. rewrite EB.
    eapply zcsd_cells_munchA; [exact PB | exact MU | rewrite Z.mul_1_l; exact DB | clear; lia | clear - BIH; lia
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

Lemma zcsd_fields_munchA : forall segs W (m m' : mem) A L vs size,
  MemRel.fields segs m A L vs -> MemRel.layout_within L size = true -> munch W m m' -> disjoint_from W A size ->
  0 <= A -> A + size <= 2 ^ 64 -> MemRel.fields segs m' A L vs.
Proof.
  intros segs W m m' A L. induction L as [|[o w] L' IH]; intros vs size Hf HL MU D HA HAs.
  - destruct vs; [exact I | destruct Hf].
  - destruct vs as [|v vs']; [destruct Hf|]. destruct Hf as [Hc Hf'].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs' size Hf' HL' MU D HA HAs)].
    eapply zcsd_cell_munchA; [exact Hc | exact MU | | lia | lia]. eapply zcsd_disj_subA; [exact D | lia | lia].
Qed.

Lemma zcsd_zsrep_munchA : forall mok za zf W (m m' : mem) pv S z,
  ZRepA.zsrepA mok za zf m pv S z -> munch W m m' -> wmono psegs m m' -> disjoint_from W pv 112 ->
  ZRepA.zsrepA mok za zf m' pv S z.
Proof.
  intros mok za zf W m m' pv S z ZS MU WM D. unfold ZRepA.zsrepA in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2. eapply rw_cells_transport; [exact H | exact MU | exact WM |].
    apply (zcsd_disj_subA W pv 112); first [exact D | lia]. }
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

Lemma zcsd_srep_keepA : forall za zf hdr (m m' : mem) L HA pv z ds S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 -> disjoint_from W S 5968 -> disjoint_from W (p_window p) (arr_len (ds_window ds)) ->  (*                                                                                 *)
  disjoint_from W (p_prev p) (2 * arr_len (ds_prev ds)) -> disjoint_from W (p_head p) (2 * arr_len (ds_head ds)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf ds)) -> ZdRepA.dsk_shA m' ds S p ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z ds S p gh.
Proof.
  intros za zf hdr m m' L HA pv z ds S p gh W SA MU WM DV DS DW DP DH DB SH'.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SL).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S47 & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & _ & HIH & H47 & _ & _ & _ & _ & _ & _ & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  apply (zcsd_srep_updA za zf hdr m m' L HA pv z z ds ds S p gh W SA MU WM DW DP DB
           ltac:(apply (zcsd_disj_subA W S 5968 _ _ DS); clear; lia) SH').  (*                                                                                 *)
  - exact (zcsd_zsrep_munchA _ za zf W m m' pv S z ZS MU WM DV).
  - unfold DS6a.ds6a_scalars in *.
    exact (zcsd_fields_munchA _ W m m' S _ _ 5968 SC DS6a.ds6a_layout_within MU DS ltac:(clear - S0; lia) ltac:(clear - S47; lia)).  (*                                                                                 *)
  - unfold DS6a.ds6a_headA in *.
    eapply zcsd_cells_munchA; [exact HD | exact MU | exact DH | clear; lia | clear - HIH; lia | clear - H47; lia].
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

(** a writable shadow window restricts to any sub-window (ShadowKitA.shw_sub without its 0 <= P) *)
Lemma zcsd_shw_subA : forall (m : mem) P len P' len',
  P <= P' -> 0 < len' -> P' + len' <= P + len ->
  ShadowWrA.shw Segs6a.s6a_segs m P len -> ShadowWrA.shw Segs6a.s6a_segs m P' len'.
Proof.
  intros m P len P' len' HPP HL' HE H.
  unfold ShadowWrA.shw, Mem.wr_at, shadow_of, nshz in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  destruct H as (H0 & H1 & H).
  rewrite Z2Nat.id in H1, H by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi. specialize (H (P' / 8 - P / 8 + i) ltac:(Z.div_mod_to_equations; lia)).
  replace (P' / 8 + SHB + i) with (P / 8 + SHB + (P' / 8 - P / 8 + i)) by lia. exact H.
Qed.

(** fill_window's runtime window (rwin: inside [0, 2^47), nonempty) from asan_win over a nonempty slice covering it *)
Lemma zcsd_rwin_of_winA : forall (m : mem) P k n, Callee6a.asan_win m P k -> 0 < k -> 0 <= n <= k ->
  DeflKitA6a.rwin m P n.
Proof.
  intros m P k n (HA & HK & RLO & RHI & H1 & H2 & H3 & H4 & H5) Hk Hn.
  assert (P0 : 0 <= P /\ P + k + 8 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in HA; lia).
  split; [unfold amem_rng in *; lia|].
  apply Z.mod_divide in H1; [|lia]. apply Z.mod_divide in H2; [|lia].
  destruct H1 as (qL & EL). destruct H2 as (qH & EH).
  assert (A1 : qL <= P / 64) by (apply Z.div_le_lower_bound; lia).
  assert (A2 : (P + k + 63) / 64 < qH + 1) by (apply Z.div_lt_upper_bound; lia).
  exists (64 * (P / 64)), (64 * ((P + k + 63) / 64)).
  split; [rewrite Z.mul_comm; apply Z_mod_mult|]. split; [rewrite Z.mul_comm; apply Z_mod_mult|].
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  split; [Z.div_mod_to_equations; lia|].
  apply (zcsd_shw_subA m RLO (RHI - RLO)); [Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia
                                      | Z.div_mod_to_equations; lia | exact H5].
Qed.

(** the shadow windows' footprint of a sub-slice (A_uwbodyF.win_shad_rng_sub) *)
Lemma zcsd_wsr_subA : forall RNG P n P' n', CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  CalleeF6a.win_shad_rng RNG P' n'.
Proof.
  intros RNG P n P' n' H P0 L1 L2 L3. unfold CalleeF6a.win_shad_rng in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in *.
  eapply rng_sub; [exact H| |]; rewrite !Z.shiftr_div_pow2 by (try lia; Z.div_mod_to_equations; lia); change (2 ^ 3) with 8.
  - assert (64 * (P / 64) <= 64 * (P' / 64)) by (apply Z.mul_le_mono_nonneg_l; [lia| apply Z.div_le_mono; lia]).
    assert (64 * (P / 64) / 8 <= 64 * (P' / 64) / 8) by (apply Z.div_le_mono; lia). lia.
  - assert (64 * ((P' + n' + 63) / 64) <= 64 * ((P + n + 63) / 64)) by (apply Z.mul_le_mono_nonneg_l; [lia| apply Z.div_le_mono; lia]).
    assert (64 * ((P' + n' + 63) / 64) / 8 <= 64 * ((P + n + 63) / 64) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.
