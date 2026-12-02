(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzD Require Import EmitM1 DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MHandle MApi MDriver MSafeFO MApiS MHarness MHarnessInst
  MLib MOpen MRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzMW Require Import MWCompTop MWApi MWInst MWInstG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzMW Require MWRowsG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUD Require Import UModels.
Import ListNotations.
Local Open Scope Z_scope.

(** The U inflate state's invariant: none is needed (IInstance's inflateEnd frees the block unconditionally). *)
#[global] Instance um_isinv : ISInv UIS := { isinv _ := True }.

(** MRead's [I_RESET_BLK] / [I_RESET_INV]: the light inflateReset is the identity. *)
Lemma um_i_reset_blk : forall i, um_iblocks (um_i_reset i) = um_iblocks i.
Proof. reflexivity. Qed.

Lemma um_i_reset_inv : forall i : UIS, isinv i -> isinv (um_i_reset i).
Proof. intros i H. exact H. Qed.

(** The write cap's bounds (MWRowsG's, at the U state types). *)
Theorem um_ob_seek2 : forall (g : gzst gptr UDS UIS) k j,
  0 <= k -> 0 <= j <= k + (if g_seek g =? 0 then 0 else g_skip g) ->
  MWCompTop.obound mi_dbud 23 105 (set_skip j (set_seek 1 g))
  <= MWCompTop.obound mi_dbud 23 105 g + MWCompTop.wcost 5 23 105 k.
Proof. exact (ob_seek2 O mi_dbud 12 ltac:(lia) 5 ltac:(lia) 23 105 ltac:(lia) ltac:(lia)). Qed.

Theorem um_ob0 : forall g : gzst gptr UDS UIS, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 ->
  MWCompTop.obound mi_dbud 23 105 g <= 138.
Proof.
  intros g Hs Ha Hse. unfold MWCompTop.obound, MWCompTop.rbud, skp. rewrite Hs, Ha, Hse. change (0 =? 0) with true.
  cbv iota.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia.
Qed.

Section InstK.
Context {CE__ : Ceiling}.

(** MRead's [I_INIT_K] at the light inflateInit2 (with the trivial [isinv]). *)
Theorem um_i_init2_k : forall X F FS, mspec (own_k X F FS) um_i_init2
  (fun r => match r with
            | inl i => fun s mo => own_k (iblk um_iblocks i ++ X) F FS s mo /\ isinv i
            | inr _ => own_k X F FS
            end).
Proof.
  intros X F FS. unfold um_i_init2, IInstance.gi_init2_of.
  eapply mspec_bind; [apply g_malloc_spec_k; unfold IInstance.GI_STATE_SIZE; lia|].
  intros [p|]; apply mspec_ret; intros s mo H; [split; [exact H| exact I]| exact H].
Qed.

(** MRead's [I_END_K] at the light inflateEnd. *)
Theorem um_i_end_k : forall X F FS i, isinv i ->
  mspec (own_k (iblk um_iblocks i ++ X) F FS) (um_i_end i) (fun _ => own_k X F FS).
Proof.
  intros X F FS i _. unfold um_i_end, IInstance.gi_end_of.
  eapply mspec_seq; [apply (g_free_spec_k X i F FS)|]. intros _. apply mspec_ret. intros s mo Hk. exact Hk.
Qed.

End InstK.

Section Rows.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.

Local Notation DSINV := (hd_dsinv mi_dsinv mi_dlive mi_dbud).
Local Notation OBOUND := (MWCompTop.obound mi_dbud 23 105).
Local Notation WCOST := (MWCompTop.wcost 5 23 105).

Theorem um_ob_laws : @ob_laws UDS UIS OBOUND WCOST.
Proof. exact (ob_laws_inst gfuel mi_dbud 12 ltac:(lia) 5 ltac:(lia) GFUEL 23 105 ltac:(lia) ltac:(lia)). Qed.

(** A premise of a write row (MWRowsG's [rows_g]) or a read row (MRowsInst's [inst_hyp]) at UModels' functions. *)
Local Ltac um_hyp :=
  first [ exact gm_HDEF | exact gm_HQUIET | exact gm_HRESET | exact gm_DINIT | exact gm_DEND | exact gm_HPARAMS
        | exact GFUEL | exact um_ob_seek2 | exact um_i_init2_k | exact um_i_end_k | exact um_i_reset_blk
        | exact um_i_reset_inv | exact um_ob_laws | lia ].

Theorem um_api_rows : api_rows um_dblocks um_iblocks DSINV OBOUND WCOST um_strerror vsnprintf um_d_init2 um_d_deflate
  um_d_reset um_d_params um_d_end um_i_init2 um_i_inflate um_i_reset um_i_end gfuel.
Proof.
  constructor.
  - (* gzputc *) apply gzputc_m with (DK := 12); um_hyp.
  - (* gzputs *) apply gzputs_m with (DK := 12); um_hyp.
  - (* gzfwrite *) apply gzfwrite_m with (DK := 12); um_hyp.
  - (* gzread *) eapply gzread_row; um_hyp.
  - (* gzfread *) eapply gzfread_row; um_hyp.
  - (* gzgetc *) eapply gzgetc_m; um_hyp.
  - (* gzungetc *) eapply gzungetc_m; um_hyp.
  - (* gzgets *) eapply gzgets_row; um_hyp.
  - (* gzseek *) eapply gzseek_m with (gfuel := gfuel); um_hyp.
  - (* gzsetparams *) apply gzsetparams_m with (DK := 12); um_hyp.
  - (* gzflush *) apply gzflush_m with (DK := 12); um_hyp.
  - (* gzprintf *) apply gzprintf_m with (DK := 12); um_hyp.
  - (* gzoffset *) first [eapply gzoffset_m with (gfuel := gfuel) | eapply gzoffset_m]; um_hyp.
  - (* gzrewind *) eapply gzrewind_m; um_hyp.
  - (* gzdirect *) eapply gzdirect_m; um_hyp.
  - (* gzbuffer *) first [eapply gzbuffer_m with (gfuel := gfuel) | eapply gzbuffer_m]; um_hyp.
  - (* gzclearerr *) first [eapply gzclearerr_m with (gfuel := gfuel) | eapply gzclearerr_m]; um_hyp.
  - (* gzopen *) apply gzopen_m.
  - (* gzclose *)
    apply gzclose_m;
      [first [eapply gzclose_r_m with (gfuel := gfuel) | eapply gzclose_r_m]; um_hyp
      | apply gzclose_w_m with (DK := 12); um_hyp].
Qed.

(** projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzHalts's HRUN at UModels' functions, at this ceiling (MRowsInst.gm_hrun's proof at the U models). *)
Theorem um_hrun : pf80 vsnprintf ->
  forall X cfg payload FS, gzio_name_ok FS /\ gzio_name_canon FS -> Forall (fun b => 0 <= b < 256) payload ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s)
    (run_g (ggops um_strerror vsnprintf um_d_init2 um_d_deflate um_d_reset um_d_params um_d_end um_i_init2 um_i_inflate
              um_i_reset um_i_end) ghops gfuel cfg payload)
    (fun _ => lownA own_w X).
Proof.
  intros PF.
  exact (gz_hrun_inst um_strerror vsnprintf um_d_init2 um_d_deflate um_d_reset um_d_params um_d_end um_i_init2
           um_i_inflate um_i_reset um_i_end gfuel um_dblocks um_iblocks DSINV OBOUND WCOST 138 (105 * KMAX + 114) CE__
           um_api_rows PF um_ob0 MWRowsG.gm_wc ltac:(unfold KMAX; lia) MWRowsG.gm_cap).
Qed.

End Rows.
