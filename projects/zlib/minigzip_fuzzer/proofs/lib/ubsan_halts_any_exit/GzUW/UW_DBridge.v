(** * GzUW.UW_DBridge — the deflate side's call contracts from the U machine theorems: deflateReset (U-B2 row 16,
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
    learnings-courier, 2026-10-22)

    The U twin of GzW.DBridge.  pc-deflate's [Gz.GzDeflCalls] states each zlib call the write path makes as a
    [GzContracts.call_contract] over the instance ([GzUW.UW_DInstance], t1-uncompress); here they come from the U
    machine theorems on the patched UBSan link:
    - [dreset_call]: deflateReset (0x1ef6c) from t1-uncompress's [UW_DReset.deflateReset_anyU], closed here with U's
      [Z_tr_init.tr_init_spec] and [UCrc_top.crc32_null_specU] ([deflateReset_gU]).
    The generic steps (the stream relation in, the post out, the context facts) are the plain file's, at [usegs];
    UW_DBridgeD and the dparams bridge reuse them.  Two pieces of plain GzW/DReset that UW_DReset does not restate
    are here: the model's deflateReset at any wrap ([deflateReset_eq_anyU]) and [DST_DSTiU].  The image is
    [0x10000, 0x43000) (the plain bounds 0x10000 / 0x3f000 become 0x10000 / 0x43000, as the kit ref's [dimg_S] and
    [dlay_below] have them); deflateReset's stack budget is UW_DReset's 192. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Cells Step Arr Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zlib_iface Z_dview Z_drep Z_dkit Z_trees_iface Z_dinit_kit Z_tr_init.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UCrc_kit UCrc_top UW_DReset UW_DInit2c UW_DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* deflateReset, closed                                                      *)
(* ------------------------------------------------------------------------- *)

(** the model's deflateReset at any wrap (plain GzW/DReset's) *)
Lemma deflateReset_eq_anyU : forall s, deflateStateCheck s = false ->
  deflateReset s = (LM (tr_init (RK0 (rk_wrap s))), Z_OK).
Proof.
  intros s Hc. unfold rk_wrap. cbv beta zeta delta [deflateReset deflateResetKeep RK0]. rewrite Hc.
  destruct (Z.ltb_spec (ds_wrap s) 0) as [Hw|Hw].
  - replace (ds_wrap (set_pending_out (set_pending (DeflateState.set_strm s (cset_data_type (cset_msg (cset_total_out (cset_total_in (ds_strm s) 0) 0) MSG_NULL) Z_UNKNOWN)) 0) 0) <? 0)
      with true by (symmetry; apply Z.ltb_lt; destruct s; cbn; exact Hw).
    cbv beta iota. change (Z_OK =? 0) with true. cbv beta iota. rewrite lm_init_LM. destruct s. reflexivity.
  - replace (ds_wrap (set_pending_out (set_pending (DeflateState.set_strm s (cset_data_type (cset_msg (cset_total_out (cset_total_in (ds_strm s) 0) 0) MSG_NULL) Z_UNKNOWN)) 0) 0) <? 0)
      with false by (symmetry; apply Z.ltb_ge; destruct s; cbn; exact Hw).
    cbv beta iota. change (Z_OK =? 0) with true. cbv beta iota. rewrite lm_init_LM. reflexivity.
Qed.

(** a running stream's representation is a reset's input representation (plain GzW/DReset's) *)
Lemma DST_DSTiU : forall m L s, DST m L s -> DSTi m L s.
Proof.
  intros m L s [A B C D Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend LENS LAY].
  constructor; try assumption.
  destruct B as (h1 & h2 & h3 & HB).
  exists (wz (dl_As L + 212)), (wz Z_SL_DESC), (wz (dl_As L + 2504)), (wz Z_SD_DESC), (wz (dl_As L + 2748)), (wz Z_SBL_DESC),
    h1, h2, h3.
  exact HB.
Qed.

(** deflateReset at any wrap, closed: _tr_init and crc32(0, Z_NULL, 0) by their U proofs *)
Definition deflateReset_gU := deflateReset_anyU tr_init_spec crc32_null_specU.

(* ------------------------------------------------------------------------- *)
(* Footprints                                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma outside_in : forall W x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi).
Proof.
  induction W as [|[a b] W IH]; intros x lo hi O I; cbn in *; [contradiction|].
  destruct O as [N O]. destruct I as [E|I]; [inversion E; subst; exact N| exact (IH x lo hi O I)].
Qed.

(** Each interval of [W] inside one of [W']: a write in [W] is a write in [W']. *)
Lemma sub_fp_of_in : forall W W', Forall (fun iv => exists jv, In jv W' /\ fst jv <= fst iv /\ snd iv <= snd jv) W ->
  sub_fp W W'.
Proof.
  unfold sub_fp. induction W as [|[a b] W IH]; intros W' HF x Hx; cbn; [exact I|].
  apply Forall_cons_iff in HF. destruct HF as [([l h] & Hin & H1 & H2) HF]. cbn in H1, H2.
  split; [| exact (IH W' HF x Hx)]. intros Hab. apply (outside_in W' x l h Hx Hin). lia.
Qed.

Section Bridge.
Context {St ptr IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr (dstate ptr) IS.
Variable addr : ptr -> Z.
Variable dinv : deflate_state -> Prop.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Hypothesis GRET : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_relro : forall c s m O sp tp lo, env c s m O sp tp lo -> relro_clean m.
(** [law_heap_img] at 0x10000 / 0x43000: an owned block lies below 0x10000 or above the U image *)
Hypothesis L_img : forall c s m O sp tp lo, env c s m O sp tp lo ->
  Forall (fun iv => snd iv <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= fst iv) (fp_of addr O).
(** the free stack lies above the U image, and no owned block starts at 0 *)
Hypothesis L_loimg : forall c s m O sp tp lo, env c s m O sp tp lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis L_pos : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of addr O).
Hypothesis L_sp : forall c s m O sp tp lo, env c s m O sp tp lo -> bv_unsigned sp < 2 ^ 62.
(** the state invariant's facts (gz-deflate-arms' dinv) *)
Hypothesis DINV_OK : forall x, dinv x ->
  deflateStateCheck x = false /\ - 2 <= ds_wrap x <= 2 /\ 0 <= ds_level x <= 9 /\ ds_w_size x = 32768 /\ ds_hash_size x = 32768.
Hypothesis DINV_RESET : forall x, dinv x -> dinv (fst (deflateReset x)).
(** 1.4 (as plain GzW/DBridge): deflateResetKeep clears s->gzhead, which the model keeps, so deflateReset's contract
    asks gzhead = 0; gzio never sets a header (the kit's dwf: df_gzhead) *)
Hypothesis DINV_GZ : forall x, dinv x -> ds_gzhead x = 0.
(** deflateReset's state is not finished (gz-deflate-arms' DA_PathBr.dreset_live) *)
Hypothesis DINV_LIVE : forall x, dinv x -> ds_status (fst (deflateReset x)) <> FINISH_STATE.

(** The intervals of [W] lie off address 0 and below [lo] when the gz layer owns them. *)
Lemma owned_in_bounds : forall c s m O sp tp lo W, env c s m O sp tp lo -> owned_in addr O W ->
  Forall (fun iv => 0 < fst iv /\ snd iv <= lo) W.
Proof.
  intros c s m O sp tp lo W E OW. pose proof (L_heap _ _ _ _ _ _ _ E) as HB. pose proof (L_pos _ _ _ _ _ _ _ E) as HP.
  rewrite Forall_forall in HB, HP. unfold owned_in in OW. refine (Forall_impl _ _ OW).
  intros iv (lo' & hi' & Hin & H1 & H2). specialize (HB _ Hin). specialize (HP _ Hin). cbn in HB, HP. lia.
Qed.

(** An owned interval lies below 0x10000 or above the U image. *)
Lemma owned_in_img : forall c s m O sp tp lo a b W, env c s m O sp tp lo -> owned_in addr O ((a, b) :: W) ->
  b <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= a.
Proof.
  intros c s m O sp tp lo a b W E OW. pose proof (L_img _ _ _ _ _ _ _ E) as HI. rewrite Forall_forall in HI.
  unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) _].
  specialize (HI _ Hin). cbn in H1, H2, HI. lia.
Qed.

(** Writes in the free stack and in owned intervals are writes the gz layer may make. *)
Lemma owned_sub_fp : forall O lo hi W, owned_in addr O W -> sub_fp ((lo, hi) :: W) ((lo, hi) :: fp_of addr O).
Proof.
  intros O lo hi W OW. apply sub_fp_of_in. constructor.
  - exists (lo, hi). split; [left; reflexivity| cbn; lia].
  - unfold owned_in in OW. refine (Forall_impl _ _ OW). intros iv (lo' & hi' & Hin & H1 & H2).
    exists (lo', hi'). split; [right; exact Hin| cbn; lia].
Qed.

(** Kept intervals inside owned allocations or above sp miss the free stack. *)
Lemma kept_off_stack : forall c s m O sp tp lo Kx, env c s m O sp tp lo ->
  Forall (fun iv => owned_in addr O [iv] \/ bv_unsigned sp <= fst iv) Kx ->
  Forall (fun iv => snd iv <= lo \/ bv_unsigned sp <= fst iv) Kx.
Proof.
  intros c s m O sp tp lo Kx E HK. pose proof (L_sep _ _ _ _ _ _ _ E) as SEP. rewrite Forall_forall in SEP.
  refine (Forall_impl _ _ HK). intros [a b] [OW|H]; cbn in *; [| lia].
  unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) _]. cbn in H1, H2.
  specialize (SEP _ Hin). cbn in SEP. lia.
Qed.

(** The stream relation at the call: zrd's cells with the public part give the kit's stream cells. *)
Lemma zs_raw_of_zrd : forall m S d ni ai ti no ao to p1 p2, rw_cells usegs m S (zs_head ni ai ti no ao to p1 p2) ->
  (exists p3 resv, rw_cells usegs m (S + 48) (zs_priv_cells (dlay_of addr S 0 0 d) (cs_msg (ds_strm (dd_x d)))
                                                 (cs_data_type (ds_strm (dd_x d))) (cs_adler (ds_strm (dd_x d))) p3 resv)) ->
  exists p3 resv, rw_cells usegs m S (zs_rawU (addr (dd_s d)) ni ai ti no ao to p1 p2 (wz (msg_ptr (cs_msg (ds_strm (dd_x d))))) (wz 0)
                                       (wz (cs_data_type (ds_strm (dd_x d)))) p3 (wz (cs_adler (ds_strm (dd_x d)))) resv).
Proof.
  intros m S d ni ai ti no ao to p1 p2 ZH (p3 & resv & PR). exists p3, resv.
  unfold zs_rawU. apply (proj2 (rw_cells_appU usegs m S _ _)). split; [exact ZH|].
  cbn [cells_size csize zs_pub Nat.add]. change (Z.of_nat 48) with 48. exact PR.
Qed.

Lemma ds_strm_LM : forall s, ds_strm (LM s) = ds_strm s.
Proof. intros s. destruct s. reflexivity. Qed.
Lemma ds_strm_tr_init : forall s, ds_strm (tr_init s) = ds_strm s.
Proof. intros s. destruct s. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* deflateReset                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma dreset_call : forall (O : list (ptr * Z)) (S ni ai no ao : Z) (d : dstate ptr) (p1 p2 : list byte) (Kx : list (Z * Z))
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z),
  disj_all ((S, S + ZSTREAM_PUB) :: (S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) Kx ->
  owned_in addr O ((S, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) ->
  Forall (fun iv => owned_in addr O [iv] \/ bv_unsigned sp <= fst iv) Kx ->
  env c s m O sp tp lo ->
  rw_cells usegs m S (zs_head ni ai (d_tin d) no ao (d_tout d) p1 p2) -> zrd addr dinv m S d ->
  lo <= bv_unsigned sp - Z_DRESET_STACKU -> frm0 fc ->
  implM usegs (mret (gd_reset_of d)) s
    (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] Kx (fun _ => O)
       (fun d' _ m' a0' => a0' = gzw Z_OK /\ dblocks d' = dblocks d /\ d_tin d' = 0 /\ d_tout d' = 0
          /\ (exists p1' p2', rw_cells usegs m' S (zs_head ni ai 0 no ao 0 p1' p2')) /\ zrd addr dinv m' S d'
          /\ ds_status (dd_x d') <> FINISH_STATE))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_DRESETU) fc None m (seg_rom usegs)).
Proof.
  intros until lo. intros DJ OW KO ENV ZH ZRD LOSP FRM.
  destruct ZRD as (PR & DS & INV). destruct (DINV_OK _ INV) as (CHK & WR & LV & WS & HS).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI. pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK.
  pose proof (L_relro _ _ _ _ _ _ _ ENV) as RC. pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB.
  pose proof (owned_in_bounds _ _ _ _ _ _ _ _ ENV OW) as BND. unfold dblocks, fp_of in BND. cbn [map fst snd] in BND.
  apply Forall_cons_iff in BND. destruct BND as [(BS1 & BS2) BND]. cbn [fst snd] in BS1, BS2.
  apply Forall_cons_iff in BND. destruct BND as [(Bs1 & Bs2) BND]. cbn [fst snd] in Bs1, Bs2.
  apply Forall_cons_iff in BND. destruct BND as [(Bw1 & Bw2) BND]. cbn [fst snd] in Bw1, Bw2.
  apply Forall_cons_iff in BND. destruct BND as [(Bp1 & Bp2) BND]. cbn [fst snd] in Bp1, Bp2.
  apply Forall_cons_iff in BND. destruct BND as [(Bh1 & Bh2) BND]. cbn [fst snd] in Bh1, Bh2.
  apply Forall_cons_iff in BND. destruct BND as [(Bb1 & Bb2) _]. cbn [fst snd] in Bb1, Bb2.
  unfold ZSTREAM_SIZE in *. unfold ZSTREAM_PUB in *.
  destruct (zs_raw_of_zrd m S d ni ai (d_tin d) no ao (d_tout d) p1 p2 ZH PR) as (p3 & resv & ZS).
  set (x := dd_x d) in *. set (L := dlay_of addr S 0 0 d) in *.
  assert (BEL : dlay_below L lo (bv_unsigned sp)).
  { pose proof (L_loimg _ _ _ _ _ _ _ ENV) as LOI.
    assert (SIMG : dimg_S L) by (subst L; unfold dimg_S, dlay_of; cbn [dl_S]; pose proof (owned_in_img _ _ _ _ _ _ _ _ _ _ ENV OW) as OIm; lia).
    unfold dlay_below, dbel_S, dbel_NI. repeat split; first [exact SIMG| subst L; unfold dlay_of; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NI]; lia]. }
  apply implM_ret.
  eapply evt_mono.
  { eapply (deflateReset_gU L x ni ai (d_tin d) no ao (d_tout d) p1 p2 _ _ _ p3 _ resv lo).
    - apply DST_DSTiU. exact DS.
    - subst L. unfold dlay_of. cbn [dl_S dl_As]. exact ZS.
    - exact RC.
    - exact CHK.
    - exact WR.
    - exact LV.
    - exact WS.
    - exact HS.
    - exact (DINV_GZ _ INV). (* 1.4: deflateReset_gU's gzhead premise *)
    - exact STK.
    - exact BEL.
    - exact LOSP.
    - exact MI.
    - subst L. reflexivity. }
  intros ms' POST. cbv beta.
  destruct POST as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & STK' & EA0 & ZS' & ST').
  subst L. unfold dlay_of in MU', ZS', ST'. cbn [dl_S dl_As dl_Ah] in MU', ZS'.
  replace (LM (tr_init (RK0 (rk_wrap x)))) with (fst (deflateReset x)) in ST' by (rewrite (deflateReset_eq_anyU x CHK); reflexivity).
  unfold gz_post. do 15 eexists. exists F, fc, m'.
  split; [reflexivity|]. split; [exact FRM|].
  assert (MUO : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m').
  { eapply munch_weaken; [| exact MU']. intros y Hy.
    apply (sub_fp_of_in _ ((lo, bv_unsigned sp) :: (S, S + 112) :: fp_of addr (dblocks d))).
    - unfold dblocks, fp_of. cbn [map fst snd].
      apply Forall_cons; [exists (lo, bv_unsigned sp); split; [left; reflexivity| cbn; lia]|].
      apply Forall_cons; [exists (S, S + 112); split; [right; left; reflexivity| cbn; lia]|].
      apply Forall_cons; [exists (addr (dd_s d), addr (dd_s d) + 5968); split; [right; right; left; reflexivity| cbn; lia]|].
      apply Forall_cons; [exists (addr (dd_h d), addr (dd_h d) + 65536); split; [do 5 right; left; reflexivity| cbn; lia]| apply Forall_nil].
    - apply (owned_sub_fp O lo (bv_unsigned sp) _ OW). exact Hy. }
  destruct (L_own _ _ _ _ _ _ _ _ ENV MUO WM' MI') as [ENV' FR'].
  split; [exact ENV'|]. split; [exact FR'|].
  split.
  { assert (MU2 : munch [(lo, bv_unsigned sp); (S, S + 48); (S + 48, S + 112); (addr (dd_s d), addr (dd_s d) + 5968);
                         (addr (dd_h d), addr (dd_h d) + 65536)] m m').
    { eapply munch_weaken; [| exact MU']. intros y Hy. cbn [outside] in Hy |- *. lia. }
    apply (GzCall.disj_all_keeps usegs _ Kx m m' MU2 WM').
    pose proof (kept_off_stack _ _ _ _ _ _ _ Kx ENV KO) as KS.
    unfold disj_all in DJ |- *. rewrite Forall_forall in DJ, KS |- *. intros [a b] Hin.
    specialize (DJ _ Hin). specialize (KS _ Hin). unfold dblocks, fp_of in DJ. cbn [map fst snd disjoint_from] in DJ, KS |- *.
    lia. }
  assert (EST : ds_strm (fst (deflateReset x)) = ds_strm (RK0 (rk_wrap x))).
  { rewrite (deflateReset_eq_anyU x CHK). cbn [fst]. rewrite ds_strm_LM, ds_strm_tr_init. reflexivity. }
  split; [rewrite EA0; unfold gzw; reflexivity|].
  split; [reflexivity|].
  split; [unfold d_tin, gd_reset_of, set_dx; cbn [dd_x]; fold x; rewrite EST; unfold RK0, rk_wrap; destruct (ds_wrap x <? 0); reflexivity|].
  split; [unfold d_tout, gd_reset_of, set_dx; cbn [dd_x]; fold x; rewrite EST; unfold RK0, rk_wrap; destruct (ds_wrap x <? 0); reflexivity|].
  unfold zs_rawU in ZS'. apply rw_cells_appU in ZS'. destruct ZS' as [ZP' ZQ'].
  cbn [cells_size csize zs_pub Nat.add] in ZQ'. change (Z.of_nat 48) with 48 in ZQ'.
  split; [exists p1, p2; exact ZP'|].
  split; [| unfold gd_reset_of, set_dx; cbn [dd_x]; exact (DINV_LIVE x INV)].
  unfold zrd, gd_reset_of, set_dx. cbn [dd_x dd_s dd_w dd_p dd_h dd_b]. fold x.
  split; [| split; [unfold dlay_of; exact ST'| apply DINV_RESET; exact INV]].
  exists p3, resv. rewrite EST. unfold zs_priv_cells, dlay_of. cbn [dl_As].
  unfold rk_adler, RK0, rk_wrap in *. destruct (ds_wrap x <? 0); cbn in ZQ' |- *; exact ZQ'.
Qed.

End Bridge.
