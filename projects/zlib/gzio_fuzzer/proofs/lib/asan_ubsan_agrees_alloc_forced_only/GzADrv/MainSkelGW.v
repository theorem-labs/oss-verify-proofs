(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import A.MainSkel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import RzCPSI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzADrv Require Import DrvTW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section ShapeW.
Variable rc_of_w : list Z -> Fs -> list bool -> Z.
Variable fs_of_w : list Z -> Fs -> list bool -> Fs.

Lemma gzW_2 : forall argv fs ok ws, Z.of_nat (length argv) = 2 ->
  gz_ctrace_ofW rc_of_w fs_of_w argv fs ok ws
  = match (if ok then open_class (nth 1 argv []) fs else OCFail) with
    | OCFail => (mkCT 2 (msg_cannot_open (nth 1 argv [])) 2, fs)
    | OCDir => (mkCT 2 (msg_read_error (nth 1 argv [])) 2, fs)
    | OCFile data => gz_file_traceW rc_of_w fs_of_w (map bv_unsigned data) fs ws
    end.
Proof. intros argv fs ok ws H. unfold gz_ctrace_ofW. rewrite H. reflexivity. Qed.

Lemma gzW_usage : forall argv fs ok ws, Z.of_nat (length argv) <> 2 ->
  gz_ctrace_ofW rc_of_w fs_of_w argv fs ok ws = (mkCT 2 (msg_usage (nth 0 argv [])) 2, fs).
Proof. intros argv fs ok ws H. unfold gz_ctrace_ofW. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.

(** The run's shapes, one per open bit and list of words. *)
Definition T_skelW (argv : list (list Z)) (fs : Fs) : TSet :=
  t_alt (fun p : bool * list (list bool) =>
    ct_shape (snd (gz_ctrace_ofW rc_of_w fs_of_w argv fs (fst p) (snd p)))
             (fst (gz_ctrace_ofW rc_of_w fs_of_w argv fs (fst p) (snd p)))).

(** [T_gzW] is the prefix closure of those runs. *)
Lemma T_gzW_shape : forall argvb fs, t_eq (T_gzW rc_of_w fs_of_w argvb fs) (T_skelW (argv_Z argvb) fs).
Proof.
  intros argvb fs tr. unfold T_gzW, T_skelW, gz_eventsW, t_alt. split.
  - intros (ok & ws & H). exists (ok, ws). cbn [fst snd]. apply ct_shape_iff. exact H.
  - intros ([ok ws] & H). exists ok, ws. cbn [fst snd] in H. apply ct_shape_iff in H. exact H.
Qed.

End ShapeW.

Section SkelGW.
Variable segs : list Segment.
Variable rc_of_w : list Z -> Fs -> list bool -> Z.
Variable fs_of_w : list Z -> Fs -> list bool -> Fs.
Variable argv : list (list Z).
Variable fs : Fs.
Variables START OPEN FAILED OPENED : config -> Prop.
Variable EXIT : Fs -> Z -> config -> Prop.

Local Notation gftW d ws := (gz_file_traceW rc_of_w fs_of_w d fs ws).

Hypothesis H_exit : forall fs' code c, EXIT fs' code c ->
  rz segs c (t_exit (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255)) fs').
Hypothesis H_usage : Z.of_nat (length argv) <> 2 -> cpsE segs START (evw 2 (msg_usage (nth 0 argv []))) (EXIT fs 2).
Hypothesis H_to_open : Z.of_nat (length argv) = 2 -> cps segs START OPEN.
Hypothesis H_open_fail : Z.of_nat (length argv) = 2 -> open_class (nth 1 argv []) fs = OCFail -> cps segs OPEN FAILED.
Hypothesis H_open : Z.of_nat (length argv) = 2 -> open_class (nth 1 argv []) fs <> OCFail -> cps2 segs OPEN FAILED OPENED.
Hypothesis H_failed : Z.of_nat (length argv) = 2 -> cpsE segs FAILED (evw 2 (msg_cannot_open (nth 1 argv []))) (EXIT fs 2).
Hypothesis H_dir : Z.of_nat (length argv) = 2 -> open_class (nth 1 argv []) fs = OCDir ->
  cpsE segs OPENED (evw 2 (msg_read_error (nth 1 argv []))) (EXIT fs 2).
Hypothesis H_file : Z.of_nat (length argv) = 2 -> forall data, open_class (nth 1 argv []) fs = OCFile data ->
  cpsIE segs OPENED (fun ws => evws (ct_chunks (fst (gftW (map bv_unsigned data) ws))))
                    (fun ws => EXIT (snd (gftW (map bv_unsigned data) ws)) (ct_code (fst (gftW (map bv_unsigned data) ws)))).

Lemma exit_shape_gw : forall ct fs' c, ct_code ct = 0 \/ ct_code ct = 2 -> EXIT fs' (ct_code ct) c ->
  rz segs c (t_exit (Z_to_bv 64 (ct_code ct)) fs').
Proof.
  intros ct fs' c Hcode HE.
  replace (Z_to_bv 64 (ct_code ct)) with (bv_and (Z_to_bv 64 (ct_code ct)) (Z_to_bv 64 255)); [apply H_exit; exact HE|].
  destruct Hcode as [-> | ->]; apply bv_eq; vm_compute; reflexivity.
Qed.

Lemma cpsE_exit_shape_gw : forall P ct fs' c, ct_code ct = 0 \/ ct_code ct = 2 ->
  cpsE segs P (evws (ct_chunks ct)) (EXIT fs' (ct_code ct)) -> P c -> rz segs c (ct_shape fs' ct).
Proof. intros P ct fs' c Hcode H HP. apply (H _ c HP). intros c' HE. exact (exit_shape_gw ct fs' c' Hcode HE). Qed.

Lemma cpsIE_exit_shape_gw : forall {I} P (ct : I -> ctrace) (fs' : I -> Fs) c,
  (forall i, ct_code (ct i) = 0 \/ ct_code (ct i) = 2) ->
  cpsIE segs P (fun i => evws (ct_chunks (ct i))) (fun i => EXIT (fs' i) (ct_code (ct i))) -> P c ->
  rz segs c (t_alt (fun i => ct_shape (fs' i) (ct i))).
Proof. intros I P ct fs' c Hcode H HP. apply (H _ c HP). intros i c' HE. exact (exit_shape_gw (ct i) (fs' i) c' (Hcode i) HE). Qed.

Theorem main_realizes_gW : forall c, START c -> rz segs c (T_skelW rc_of_w fs_of_w argv fs).
Proof.
  intros c Hc. unfold T_skelW.
  destruct (Z.eq_dec (Z.of_nat (length argv)) 2) as [E2|NE2].
  - apply (H_to_open E2 _ c Hc). intros c1 Hopen.
    set (ctF := mkCT 2 (msg_cannot_open (nth 1 argv [])) 2).
    destruct (open_class (nth 1 argv []) fs) as [| |data] eqn:Hcl.
    + (* no file: cannot open, whether the open is refused or not *)
      apply (rz_conseq' segs c1 (ct_shape fs ctF)).
      * apply (H_open_fail E2 eq_refl _ c1 Hopen). intros c2 Hf.
        exact (cpsE_exit_shape_gw FAILED ctF fs c2 (or_intror eq_refl) (H_failed E2) Hf).
      * intros tr. split.
        -- intros Ht. exists (true, []). cbn [fst snd]. rewrite (gzW_2 rc_of_w fs_of_w argv fs true [] E2), Hcl. exact Ht.
        -- intros ([ok ws] & Ht). cbn [fst snd] in Ht. rewrite (gzW_2 rc_of_w fs_of_w argv fs ok ws E2) in Ht.
           destruct ok; [rewrite Hcl in Ht|]; exact Ht.
    + (* a directory: read error, or cannot open when the open is refused *)
      set (ctD := mkCT 2 (msg_read_error (nth 1 argv [])) 2).
      apply (rz_conseq' segs c1 (t_alt2 (ct_shape fs ctF) (ct_shape fs ctD))).
      * apply (H_open E2 ltac:(discriminate) _ _ c1 Hopen).
        -- intros c2 Hf. exact (cpsE_exit_shape_gw FAILED ctF fs c2 (or_intror eq_refl) (H_failed E2) Hf).
        -- intros c2 Ho. exact (cpsE_exit_shape_gw OPENED ctD fs c2 (or_intror eq_refl) (H_dir E2 eq_refl) Ho).
      * intros tr. split.
        -- intros [Ht|Ht].
           ++ exists (false, []). cbn [fst snd]. rewrite (gzW_2 rc_of_w fs_of_w argv fs false [] E2). exact Ht.
           ++ exists (true, []). cbn [fst snd]. rewrite (gzW_2 rc_of_w fs_of_w argv fs true [] E2), Hcl. exact Ht.
        -- intros ([ok ws] & Ht). cbn [fst snd] in Ht. rewrite (gzW_2 rc_of_w fs_of_w argv fs ok ws E2) in Ht.
           destruct ok; [rewrite Hcl in Ht; right| left]; exact Ht.
    + (* a file: its calls, or cannot open when the open is refused *)
      apply (rz_conseq' segs c1 (t_alt2 (ct_shape fs ctF)
                                 (t_alt (fun ws => ct_shape (snd (gftW (map bv_unsigned data) ws))
                                                            (fst (gftW (map bv_unsigned data) ws)))))).
      * apply (H_open E2 ltac:(discriminate) _ _ c1 Hopen).
        -- intros c2 Hf. exact (cpsE_exit_shape_gw FAILED ctF fs c2 (or_intror eq_refl) (H_failed E2) Hf).
        -- intros c2 Ho.
           exact (cpsIE_exit_shape_gw OPENED (fun ws => fst (gftW (map bv_unsigned data) ws))
                    (fun ws => snd (gftW (map bv_unsigned data) ws)) c2
                    (fun ws => gz_file_traceW_code rc_of_w fs_of_w (map bv_unsigned data) fs ws) (H_file E2 data eq_refl) Ho).
      * intros tr. split.
        -- intros [Ht|(ws & Ht)].
           ++ exists (false, []). cbn [fst snd]. rewrite (gzW_2 rc_of_w fs_of_w argv fs false [] E2). exact Ht.
           ++ exists (true, ws). cbn [fst snd]. rewrite (gzW_2 rc_of_w fs_of_w argv fs true ws E2), Hcl. exact Ht.
        -- intros ([ok ws] & Ht). cbn [fst snd] in Ht. rewrite (gzW_2 rc_of_w fs_of_w argv fs ok ws E2) in Ht.
           destruct ok; [rewrite Hcl in Ht; right; exists ws| left]; exact Ht.
  - set (ctU := mkCT 2 (msg_usage (nth 0 argv [])) 2).
    apply (rz_conseq' segs c (ct_shape fs ctU)).
    + exact (cpsE_exit_shape_gw START ctU fs c (or_intror eq_refl) (H_usage NE2) Hc).
    + intros tr. split.
      * intros Ht. exists (true, []). cbn [fst snd]. rewrite (gzW_usage rc_of_w fs_of_w argv fs true [] NE2). exact Ht.
      * intros ([ok ws] & Ht). cbn [fst snd] in Ht. rewrite (gzW_usage rc_of_w fs_of_w argv fs ok ws NE2) in Ht. exact Ht.
Qed.

End SkelGW.
