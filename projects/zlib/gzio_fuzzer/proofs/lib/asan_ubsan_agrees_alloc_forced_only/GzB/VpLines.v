(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_vpbridge.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 97 of its 187 lines of code are new or changed and 269 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzA/VpLines.v of this fuzz target, with its module paths changed; 1 of its 187 lines of code is new or changed and 1 line of the source is left out. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Canon PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Printf_stdio_iface Printf_pieces Printf_bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import X_bridge X_bridge2. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import I_vpbridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import SoLines.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(** printf's pieces for "%d\n" of -1 *)
Definition pieces_emit_m1 : list (list Z) := [[]; [45]; [49]; [10]].

Definition pieces_of (v : Z) : list (list Z) := if v =? 0 then pieces_emit_0 else pieces_emit_m1.
Definition pieces_r (v : Z) : Z := if v =? 0 then 2 else 3.

Lemma pieces_of_ok : forall v line, line_ok v line -> printf_pieces [37; 100; 10; 0] [PA_i v] = Some (pieces_of v, pieces_r v).
Proof. intros v line [(-> & _)|(-> & _)]; vm_compute; reflexivity. Qed.

Lemma concat_pieces_of : forall v line, line_ok v line -> concat (pieces_of v) = line.
Proof. intros v line [(-> & ->)|(-> & ->)]; reflexivity. Qed.

(** the model program printf runs for the pieces [ps] *)
Definition emit_prog_p (ps : list (list Z)) : @M stdout_st unit :=
  stdout_towrite vso_get vso_set ;;; outsk (OUT_stdout vso_get vso_set) ps (mret tt).


(* ---- every line from a buffered state ---- *)

Lemma outsk_buffered : forall ps L, zlength L + zlength (concat ps) <= 1024 ->
  Forall (fun p => zlength p <= OUT_MAX) ps ->
  outsk (OUT_stdout (fun so : stdout_st => so) (fun (so _ : stdout_st) => so)) ps
        (fun s : stdout_st => Ret (Ok (tt, s))) (so_lines_l L)
  = Ret (Ok (tt, so_lines_l (L ++ concat ps))).
Proof.
  induction ps as [|p ps IH]; intros L HL HF.
  - cbn [outsk concat]. rewrite app_nil_r. reflexivity.
  - inversion HF as [|p' ps' Hp HF' E]; subst p' ps'. cbn [outsk concat] in *. unfold mbind at 1.
    rewrite OUT_pure.
    + rewrite ebind_ret_ok. cbn [fst snd].
      change (so_buf (so_lines_l L)) with L. change (so_lbf_nl (so_lines_l L)) with false.
      change (so_first (so_lines_l L)) with false.
      change (mkStdout true (L ++ p) false false) with (so_lines_l (L ++ p)).
      rewrite IH; [rewrite app_assoc; reflexivity| |exact HF'].
      unfold zlength in *. rewrite length_app in *. lia.
    + reflexivity.
    + change (so_buf (so_lines_l L)) with L. unfold zlength in *. rewrite length_app in HL. lia.
    + left. reflexivity.
    + exact Hp.
Qed.

Lemma emit_p_lines : forall v line L, line_ok v line -> zlength L <= 1000 ->
  emit_prog_p (pieces_of v) (so_lines_l L) = Ret (Ok (tt, emit_next (so_lines_l L) line)).
Proof.
  intros v line L LO HL. unfold emit_prog_p, stdout_towrite, upd_so, mupd, mbind, mret. cbn [ebind bind fst snd].
  unfold vso_get, vso_set. change (so_active (so_lines_l L)) with true. cbv iota.
  rewrite outsk_buffered.
  - unfold emit_next. change (so_first (so_lines_l L)) with false. change (so_buf (so_lines_l L)) with L.
    cbv iota. rewrite (concat_pieces_of v line LO). reflexivity.
  - rewrite (concat_pieces_of v line LO). destruct LO as [(_ & ->)|(_ & ->)]; unfold zlength in *; cbn; lia.
  - destruct LO as [(-> & _)|(-> & _)]; cbn; repeat constructor; unfold OUT_MAX, zlength; cbn; lia.
Qed.

(* ---- the "-1\n" line from stdout_init: the first printf flushes at its "\n" piece ---- *)

Lemma TT_m1_init : forall (T : unit * stdout_st -> TSet), T (tt, so_lines_l []) [] ->
  t_eq (TT (emit_prog_p pieces_emit_m1 stdout_init) T) (t_emit (evw 1 [45; 49; 10]) (T (tt, so_lines_l []))).
Proof.
  intros T HT. unfold emit_prog_p, pieces_emit_m1. cbn [outsk].
  unfold stdout_towrite, upd_so, mupd, mbind, mret. rewrite ebind_ret_ok. cbn [fst snd].
  unfold stdout_init, vso_get, vso_set. cbn [so_active so_buf so_lbf_nl so_first].
  do 3 (rewrite OUT_pure;
    [ rewrite ebind_ret_ok; cbn [fst snd]
    | reflexivity
    | cbn [so_buf]; rewrite ?app_nil_r; unfold zlength; cbn [length app]; lia
    | right; reflexivity
    | unfold OUT_MAX, zlength; cbn; lia ]).
  rewrite (@TT_ebind (unit * stdout_st) (unit * stdout_st)). cbn [TT fst snd].
  set (so3 := {| so_active := _ ; so_buf := _ ; so_lbf_nl := _ ; so_first := _ |}).
  assert (E3 : so3 = mkStdout true [45; 49] true true) by reflexivity. rewrite E3. clear so3 E3.
  unfold OUT_stdout. replace (OUT_MAX <? zlength [10]) with false by reflexivity.
  unfold stdout_fwritex, stdout_towrite, upd_so, mupd, rd_so, mbind, mget, mret.
  rewrite !ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  change (STDOUT_BUFSIZ - zlength [45; 49] <? zlength [10]) with false. change (0 <? after_last_nl [10]) with true.
  cbv iota beta.
  change (firstn (Z.to_nat (after_last_nl [10])) [10]) with [10]. change (skipn (Z.to_nat (after_last_nl [10])) [10]) with (@nil Z).
  rewrite (@TT_ebind (unit * stdout_st) (unit * stdout_st)). cbn [TT fst snd].
  unfold stdout_writefn, upd_so, mupd, rd_so, mbind, mget, mret. rewrite !ebind_ret_ok.
  cbn [fst snd so_active so_buf so_lbf_nl so_first].
  rewrite ebind_ret_ok. cbn [fst snd].
  rewrite (@TT_ebind (unit * stdout_st) (unit * stdout_st)).
  rewrite (@TT_ebind (sret * stdout_st) (unit * stdout_st)).
  unfold msys, enode. cbn [TT].
  replace (dec_ioctl (efferr ENOTTY)) with (Some (SErr ENOTTY)) by (vm_compute; reflexivity).
  cbn [TT fst snd so_active so_buf so_lbf_nl so_first].
  unfold stdout_stdio_write, rd_so, upd_so, mupd, mbind, mget, mret. rewrite ebind_ret_ok.
  cbn [fst snd so_active so_buf so_lbf_nl so_first].
  rewrite ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  rewrite (@TT_ebind (unit * stdout_st) (unit * stdout_st)). cbn [TT fst snd so_active so_buf so_lbf_nl so_first app].
  unfold stdio_writev. change (iov_start [45; 49] [10]) with [[45; 49]; [10]].
  eapply t_eq_trans.
  { apply (TT_wv_loop (WV_FUEL [[45; 49]; [10]]) 1 [[45; 49]; [10]] (mkStdout true [45; 49] false false));
      [cbn; lia | unfold WV_FUEL, iov_total, zlength; cbn; lia | unfold iov_total, zlength; cbn; lia | ].
    exact HT. }
  apply t_eq_refl.
Qed.

Lemma tok_m1_init : tok [1] (emit_prog_p pieces_emit_m1 stdout_init).
Proof.
  unfold emit_prog_p, pieces_emit_m1. cbn [outsk].
  unfold stdout_towrite, upd_so, mupd, mbind, mret. rewrite ebind_ret_ok. cbn [fst snd].
  unfold stdout_init, vso_get, vso_set. cbn [so_active so_buf so_lbf_nl so_first].
  do 3 (rewrite OUT_pure;
    [ rewrite ebind_ret_ok; cbn [fst snd]
    | reflexivity
    | cbn [so_buf]; rewrite ?app_nil_r; unfold zlength; cbn [length app]; lia
    | right; reflexivity
    | unfold OUT_MAX, zlength; cbn; lia ]).
  apply tok_ebind; [| intros x; exact I].
  set (so3 := {| so_active := _ ; so_buf := _ ; so_lbf_nl := _ ; so_first := _ |}).
  assert (E3 : so3 = mkStdout true [45; 49] true true) by reflexivity. rewrite E3. clear so3 E3.
  unfold OUT_stdout. replace (OUT_MAX <? zlength [10]) with false by reflexivity.
  unfold stdout_fwritex, stdout_towrite, upd_so, mupd, rd_so, mbind, mget, mret.
  rewrite !ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  change (STDOUT_BUFSIZ - zlength [45; 49] <? zlength [10]) with false. change (0 <? after_last_nl [10]) with true.
  cbv iota beta.
  change (firstn (Z.to_nat (after_last_nl [10])) [10]) with [10].
  apply tok_ebind; [| intros x; exact I].
  unfold stdout_writefn, upd_so, mupd, rd_so, mbind, mget, mret. rewrite !ebind_ret_ok.
  cbn [fst snd so_active so_buf so_lbf_nl so_first].
  rewrite ebind_ret_ok. cbn [fst snd].
  unfold msys, enode. rewrite !ebind_vis. cbn [tok]. split; [left; reflexivity|].
  replace (dec_ioctl (efferr ENOTTY)) with (Some (SErr ENOTTY)) by (vm_compute; reflexivity).
  rewrite !ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  unfold stdout_stdio_write, rd_so, upd_so, mupd, mbind, mget, mret. rewrite !ebind_ret_ok.
  cbn [fst snd so_active so_buf so_lbf_nl so_first].
  apply tok_ebind; [| intros x; exact I].
  unfold stdio_writev. change (iov_start [45; 49] [10]) with [[45; 49]; [10]].
  apply tok_wv_loop; [left; reflexivity | cbn; lia | unfold WV_FUEL, iov_total, zlength; cbn; lia
                     | unfold iov_total, zlength; cbn; lia].
Qed.

Lemma leaves_m1_init : tforall (leaf_so (so_lines_l [])) (emit_prog_p pieces_emit_m1 stdout_init).
Proof.
  unfold emit_prog_p, pieces_emit_m1. cbn [outsk].
  unfold stdout_towrite, upd_so, mupd, mbind, mret. rewrite ebind_ret_ok. cbn [fst snd].
  unfold stdout_init, vso_get, vso_set. cbn [so_active so_buf so_lbf_nl so_first].
  do 3 (rewrite OUT_pure;
    [ rewrite ebind_ret_ok; cbn [fst snd]
    | reflexivity
    | cbn [so_buf]; rewrite ?app_nil_r; unfold zlength; cbn [length app]; lia
    | right; reflexivity
    | unfold OUT_MAX, zlength; cbn; lia ]).
  set (so3 := {| so_active := _ ; so_buf := _ ; so_lbf_nl := _ ; so_first := _ |}).
  assert (E3 : so3 = mkStdout true [45; 49] true true) by reflexivity. rewrite E3. clear so3 E3.
  unfold ebind at 1. eapply (tforall_bind (leaf_so (so_lines_l []))); [| intros [|[[] s']] H; cbn in *; [exact I| exact H]].
  unfold OUT_stdout. replace (OUT_MAX <? zlength [10]) with false by reflexivity.
  unfold stdout_fwritex, stdout_towrite, upd_so, mupd, rd_so, mbind, mget, mret.
  rewrite !ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  change (STDOUT_BUFSIZ - zlength [45; 49] <? zlength [10]) with false. change (0 <? after_last_nl [10]) with true.
  cbv iota beta.
  change (firstn (Z.to_nat (after_last_nl [10])) [10]) with [10]. change (skipn (Z.to_nat (after_last_nl [10])) [10]) with (@nil Z).
  unfold ebind at 1. eapply (tforall_bind (leaf_so (so_lines_l [])));
    [| intros [|[[] s']] H; cbn in *; [exact I| subst s'; reflexivity]].
  unfold stdout_writefn, upd_so, mupd, rd_so, mbind, mget, mret. rewrite !ebind_ret_ok.
  cbn [fst snd so_active so_buf so_lbf_nl so_first].
  rewrite ebind_ret_ok. cbn [fst snd].
  unfold ebind at 1. eapply (tforall_bind (leaf_so (mkStdout true [45; 49] false false))).
  - unfold msys, enode, ebind. cbn [ITree.bind tforall]. intros x.
    destruct (dec_ioctl x) as [[e|v]|]; cbn; [reflexivity | exact I | exact I].
  - intros [|[[] s']] H; [exact I|]. cbn [leaf_so fst snd] in H. subst s'.
    unfold stdout_stdio_write, rd_so, upd_so, mupd, mbind, mget, mret. rewrite !ebind_ret_ok.
    cbn [fst snd so_active so_buf so_lbf_nl so_first].
    unfold ebind at 1. eapply tforall_bind; [apply stdio_writev_leaves|].
    intros [|[[] s']] H; [exact I|]. cbn [leaf_so fst snd] in H. subst s'. reflexivity.
Qed.

(* ---- both lines from either shape ---- *)

Lemma TT_line : forall v line so (T : unit * stdout_st -> TSet), line_ok v line -> so_shape_l so ->
  T (tt, emit_next so line) [] ->
  t_eq (TT (emit_prog_p (pieces_of v) so) T) (t_emit (evw 1 (emit_out so line)) (T (tt, emit_next so line))).
Proof.
  intros v line so T LO [-> | (L & HL & ->)] HT.
  - destruct LO as [(-> & ->)|(-> & ->)].
    + exact (TT_emit_init T HT).
    + exact (TT_m1_init T HT).
  - rewrite (emit_p_lines v line L LO HL). cbn [TT]. unfold emit_out, so_lines_l. cbn [so_first evw map].
    apply t_eq_sym, t_emit_nil_eq. exact HT.
Qed.

Lemma tok_line : forall v line so, line_ok v line -> so_shape_l so -> tok [1] (emit_prog_p (pieces_of v) so).
Proof.
  intros v line so LO [-> | (L & HL & ->)].
  - destruct LO as [(-> & _)|(-> & _)]; [exact tok_emit_init| exact tok_m1_init].
  - rewrite (emit_p_lines v line L LO HL). cbn. exact I.
Qed.

Lemma leaves_line : forall v line so, line_ok v line -> so_shape_l so ->
  tforall (leaf_so (emit_next so line)) (emit_prog_p (pieces_of v) so).
Proof.
  intros v line so LO [-> | (L & HL & ->)].
  - destruct LO as [(-> & ->)|(-> & ->)]; [exact leaves_emit_init| exact leaves_m1_init].
  - rewrite (emit_p_lines v line L LO HL). cbn. reflexivity.
Qed.
