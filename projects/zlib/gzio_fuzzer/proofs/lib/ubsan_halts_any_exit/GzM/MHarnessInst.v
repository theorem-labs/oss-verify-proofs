(* SPDX-License-Identifier: MIT *)
(** * GzM.MHarnessInst — the harness's spec at gzio's instance: projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzHalts's HRUN from the API rows

    [gz_hrun_inst]: HRUN's statement at the instance's [ggops] / [ghops] (GzD/DrvGzDefs), from GzM/MHarness's
    [gz_hrun], with its line hypothesis discharged: the adapter's emit_printf of "0\n" or "-1\n" ([emit_out_ok])
    keeps [MOwn.own_k] (the source's stdout on the [PState] inside, [MStdio.stdout_vprintf_R]).  What is left
    open is MHarness's: the gz API's rows ([api_rows]), the harness's gzprintf texts at most 80 bytes at
    the model's vsnprintf ([pf80], gzprintf_s's premise) and the write cap's bounds ([obound] and
    [wcost]). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Prog KInv KStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzD Require Import EmitM1 DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MStdio MOwn MDriver MSafeFO MApiS MHarness.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling}.

(** The adapter's line keeps the model side's assertion and the ghost, over [nstep] ([OUT] of projects/zlib/gzio_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/PlainE0/GzM/MHarnessMF.v and of projects/zlib/gzio_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/PlainE0/GzM/MTopMF.v:
    its nodes, writev and ioctl, are no file nodes). *)
Lemma emit_out_ok_mspec : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec (own_k X F FS) (emit_out l) (fun _ => own_k X F FS).
Proof.
  intros X F FS l Hl. unfold emit_out, own_k, own_g, ghost_is.
  apply (mspec_lift (emit_model l) (fun F' FS' p mo => OWN X (Gg F' FS') p mo /\ (F' = F /\ FS' = FS))
           (fun _ F' FS' p mo => OWN X (Gg F' FS') p mo /\ (F' = F /\ FS' = FS))).
  intros F' FS'. apply mspec_pure. intros HE.
  assert (Hpr : forall ps, Forall (fun p => zlength p < 2 ^ 62) ps ->
            mspec (OWN X (Gg F' FS')) (stdout_vprintf ps_so set_so_ps ps) (fun _ => OWN X (Gg F' FS'))).
  { intros ps Hps. apply (stdout_vprintf_R ps_so set_so_ps (OWN X (Gg F' FS'))); [| | reflexivity| exact Hps].
    - intros p mo H. exact (proj1 (OWN_G _ _ _ _ H)).
    - intros p mo v H Hv. destruct (OWN_G _ _ _ _ H) as (_ & E1 & E2).
      eapply OWN_other; [exact H| reflexivity| reflexivity|]. split; [exact Hv| split; assumption]. }
  unfold emit_model.
  eapply mspec_post; [| intros a p mo H; split; [exact H| exact HE]].
  destruct Hl as [-> | ->].
  - destruct (list_eq_dec Z.eq_dec [48; 10] [48; 10]) as [_|C]; [| exfalso; apply C; reflexivity].
    apply Hpr. repeat (constructor || (unfold zlength; cbn; lia)).
  - destruct (list_eq_dec Z.eq_dec [45; 49; 10] [48; 10]) as [E|_]; [discriminate E|].
    destruct (list_eq_dec Z.eq_dec [45; 49; 10] [45; 49; 10]) as [_|C]; [| exfalso; apply C; reflexivity].
    apply Hpr. repeat (constructor || (unfold zlength; cbn; lia)).
Qed.

(** The same at forced_only (MHarness' line hypothesis). *)
Lemma emit_out_ok : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec_fo (own_k X F FS) (emit_out l) (fun _ => own_k X F FS).
Proof. intros X F FS l Hl. apply mspec_fo_of. exact (emit_out_ok_mspec X F FS l Hl). Qed.

End WithCeiling.

Section Inst.
Context {DS IS : Type}.
Context {ISI__ : MHandle.ISInv IS}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z) (wcost : Z -> Z) (OB WMAX : Z).

(** projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzHalts's HRUN at one ceiling, from the rows at that ceiling and the write cap's bounds. *)
Theorem gz_hrun_inst : forall (CE__ : Ceiling),
  api_rows dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
    i_inflate i_reset i_end gfuel ->
  pf80 vsnprintf ->
  (forall g : gzst gptr DS IS, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= OB) ->
  (forall k, 0 <= k <= KMAX -> wcost k <= WMAX) -> 0 <= WMAX -> OB + 3 * WMAX < WFILE_MAX ->
  forall X cfg payload FS, gzio_name_ok FS /\ gzio_name_canon FS -> Forall (fun b => 0 <= b < 256) payload ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s)
    (run_g (ggops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end) ghops
       gfuel cfg payload)
    (fun _ => lownA own_w X).
Proof.
  intros CE__ ROWS PF OB0 WC WMAX_nn CAP X cfg payload FS Hfs Hd.
  unfold ghops. eapply (gz_hrun dblocks iblocks dsinv obound wcost) with (OB := OB) (WMAX := WMAX).
  all: first [exact ROWS | exact PF | exact emit_out_ok | exact OB0 | exact WC | exact WMAX_nn | exact CAP | exact Hfs
             | exact Hd].
Qed.

End Inst.
