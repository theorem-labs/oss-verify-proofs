(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/LB_PDriver.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 11 of its 164 lines of code are new or changed and 158 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/ubsan_agrees_alloc_forced_only/PlainE0/Spec/LB_PDriver.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Stdio Driver Prog KStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import LB_Logic.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_LB_PDriver () := KReplay.lz_vm "##>`I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec6Driver8diag_msg00C:!t1m7PlainE0!t9$8LB_Logic6mspecLI47Corelib4Init9Datatypes4unit00C!ubz6s_diag!tM=list00!sF,7Numbers7BinNums1Z00C;!vDz:LB_P!tw&StdioL@stderr_fprintf_L!v7t5!t7$<pieces_usageK!z#~!z#%1!u=zB!u=&cannot_open!uC~!uC&2!uCzA!uC&read_error!uB~!uB&3!{B~!{B3?!{B'write_LC46Stdlib5Lists4List6concat!w$z:!w$&oom!vy~!vy&4!u;z>!u;&too_big!u?~!u?&5!u?z@!u?&short_hd!{U~!{U'6!#46~es_cfg_overru!#46~!#46%7".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

Section DriverL.
Context {St ptr : Type}.
Variable B : Z.
Variable io : IOStyle St.
Variable drv_malloc : Z -> Monad.M St (option ptr).
Variable drv_free : ptr -> Monad.M St unit.
Variable rstage : Z.
Variable alloc_init : Z -> Monad.M St unit.
Variable run : Z -> list Z -> Monad.M St Z.
Variable alloc_count : Monad.M St Z.

Variable own : list (ptr * Z) -> assn St.

Variable mal_ok : list (ptr * Z) -> Z -> Prop.

Hypothesis Hdm : forall X n, 0 <= n ->
  mspecL B (fun s mo => own X s mo /\ mal_ok X n) (drv_malloc n)
         (fun r s mo => match r with Some p => own ((p, n) :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hdf : forall X p n, mspecL B (own ((p, n) :: X)) (drv_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Hdiag : forall X d, mspecL B (own X) (io_diag io d) (fun _ => own X).
Hypothesis Hexit : forall X, mspecL B (own X) (io_exit io) (fun _ => own X).
Hypothesis Hinit : forall X bm, mspecL B (own X) (alloc_init bm) (fun _ => own X).
Hypothesis Hcount : forall X, mspecL B (own X) alloc_count (fun _ => own X).

Hypothesis Hrun : forall b cap cfg payload, 65536 <= cap <= MAX_INPUT -> zlength payload <= MAX_INPUT ->
  mspecL B (own [(b, cap)]) (run cfg payload) (fun _ s mo => exists Y, own (Y ++ [(b, cap)]) s mo).
Hypothesis Hown_minv : forall X s mo, own X s mo -> minv mo /\ m_halted mo = None.
Hypothesis Hown_fds : forall X s mo mo', own X s mo ->
  m_vmmaps mo' = m_vmmaps mo -> m_kernel mo' = m_kernel mo -> minv mo' -> m_halted mo' = None -> own X s mo'.
Hypothesis Hown_live : forall X s mo, own X s mo -> live mo <= B.

Hypothesis OK_first : mal_ok [] 65536.
Hypothesis OK_grow : forall b k, (k <= 9)%nat -> mal_ok [(b, 65536 * 2 ^ Z.of_nat k)] (65536 * 2 ^ Z.of_nat k * 2).

Lemma own_after_nodeL : forall X s mo n rsp mo' evs,
  own X s mo -> nstep n mo rsp mo' evs -> nsafe n mo -> m_vmmaps mo' = m_vmmaps mo -> m_kernel mo' = m_kernel mo ->
  own X s mo' /\ live mo' <= B.
Proof.
  intros X s mo n rsp mo' evs Ho Hst Hsafe Hvm Hk. destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved n mo rsp mo' evs Hmi Hh Hsafe Hst) as [Hh' Hmi'].
  assert (Ho' : own X s mo') by (eapply Hown_fds; eauto). split; [exact Ho'| exact (Hown_live _ _ _ Ho')].
Qed.

Definition rd_invL (st : rd_st) : assn St := fun s mo =>
  own [(rd_buf st, rd_cap st)] s mo
  /\ zlength (rd_content st) <= rd_cap st
  /\ (exists k, (k <= 10)%nat /\ rd_cap st = 65536 * 2 ^ (Z.of_nat k)).

Lemma zlength_app {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.
Lemma zlength_u8s : forall bs, zlength (u8s_of_bytes bs) = zlength bs.
Proof. intros. unfold u8s_of_bytes, zlength. rewrite length_map. reflexivity. Qed.
Lemma pow2_le_1024 : forall k, (k <= 10)%nat -> 2 ^ Z.of_nat k <= 1024.
Proof. intros k Hk. change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia. Qed.




Lemma exit_model_L : forall code,
  mspecL B (fun s mo => exists X, own X s mo) (exit_model io code) (fun _ _ _ => False).
Proof.
  intros code. unfold exit_model. eapply mspecL_seq with (R := fun s mo => exists X, own X s mo).
  - apply mspecL_exI. intros X. eapply mspecL_post; [apply Hexit|]. intros a s mo Ho. exists X. exact Ho.
  - intros _. apply mspecL_sys; [intros; exact Logic.I|]. intros s mo _. intros rsp mo' evs Hst. destruct (nstep_exit_none _ _ _ _ _ Hst).
Qed.
End DriverL.

Section NodeL.
Context {St : Type}.
Variable B : Z.
Variable I : assn St.
Hypothesis I_minv : forall s mo, I s mo -> minv mo /\ m_halted mo = None.
Hypothesis I_fds : forall s mo mo', I s mo -> m_vmmaps mo' = m_vmmaps mo -> m_kernel mo' = m_kernel mo -> minv mo' -> m_halted mo' = None -> I s mo'.
Hypothesis I_live : forall s mo, I s mo -> live mo <= B.

Lemma I_after_node : forall s mo n rsp mo' evs,
  I s mo -> nstep n mo rsp mo' evs -> nsafe n mo -> m_vmmaps mo' = m_vmmaps mo -> m_kernel mo' = m_kernel mo ->
  I s mo' /\ live mo' <= B.
Proof.
  intros s mo n rsp mo' evs Ho Hst Hsafe Hvm Hk. destruct (I_minv _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved n mo rsp mo' evs Hmi Hh Hsafe Hst) as [Hh' Hmi'].
  assert (Ho' : I s mo') by (eapply I_fds; eauto). split; [exact Ho'| exact (I_live _ _ Ho')].
Qed.

Lemma writev_L : forall fd bufs (dec : resp -> option Z), mspecL B I (msys (NWritev fd bufs) dec) (fun _ => I).
Proof.
  intros fd bufs dec. apply mspecL_sys; [intros; exact Logic.I|]. intros s mo Ho rsp mo' evs Hst.
  pose proof Hst as [-> _]. split; [exact (I_live _ _ Ho)|]. intros; exact Ho.
Qed.

Lemma ioctl_L : forall fd req, mspecL B I (msys (NIoctl fd req) dec_ioctl) (fun _ => I).
Proof.
  intros fd req. apply mspecL_sys; [intros; exact Logic.I|]. intros s mo Ho rsp mo' evs Hst.
  destruct Hst as (-> & -> & ->). split; [exact (I_live _ _ Ho)|]. intros; exact Ho.
Qed.
End NodeL.

Section StdioL.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Variable B : Z.
Variable I : assn St.
Hypothesis I_so : forall s mo v, I s mo -> I (set_so v s) mo.
Hypothesis Hwv : forall fd bufs (dec : resp -> option Z), mspecL B I (msys (NWritev fd bufs) dec) (fun _ => I).
Hypothesis Hio : forall fd req, mspecL B I (msys (NIoctl fd req) dec_ioctl) (fun _ => I).

Lemma upd_so_L : forall f, mspecL B I (upd_so get_so set_so f) (fun _ => I).
Proof. intros f. unfold upd_so. apply mspecL_upd'. intros s mo Ho. apply I_so. exact Ho. Qed.

Lemma rd_so_L : mspecL B I (rd_so get_so) (fun _ => I).
Proof. unfold rd_so. eapply mspecL_bind; [apply mspecL_get|]. intros s'. apply mspecL_ret. intros s mo [_ H]. exact H. Qed.

Lemma stdio_writev_L : forall fd buf s, mspecL B I (stdio_writev fd buf s) (fun _ => I).
Proof.
  intros fd buf s. unfold stdio_writev.
  apply (mspecL_loop B (wv_body fd) (fun _ => I) (fun _ => I)). intros x. unfold wv_body.
  eapply mspecL_seq; [apply Hwv|]. intros k. apply mspecL_if; intros _; apply mspecL_ret; auto.
Qed.

Lemma stdout_stdio_write_L : forall s, mspecL B I (stdout_stdio_write get_so set_so s) (fun _ => I).
Proof.
  intros s. unfold stdout_stdio_write. eapply mspecL_seq; [apply rd_so_L|]. intros so.
  eapply mspecL_seq; [apply stdio_writev_L|]. intros u. apply upd_so_L.
Qed.

Lemma stdout_writefn_L : forall s, mspecL B I (stdout_writefn get_so set_so s) (fun _ => I).
Proof.
  intros s. unfold stdout_writefn. eapply mspecL_seq; [apply rd_so_L|]. intros so.
  eapply mspecL_seq; [| intros u; apply stdout_stdio_write_L].
  apply mspecL_if; intros _; [| apply mspecL_ret; auto].
  eapply mspecL_seq; [apply upd_so_L|]. intros u.
  eapply mspecL_bind; [apply Hio|]. intros [e|v]; [apply upd_so_L| apply mspecL_munr].
Qed.

Lemma stdout_towrite_L : mspecL B I (stdout_towrite get_so set_so) (fun _ => I).
Proof. unfold stdout_towrite. apply upd_so_L. Qed.

Lemma stdout_fwritex_L : forall s, mspecL B I (stdout_fwritex get_so set_so s) (fun _ => I).
Proof.
  intros s. unfold stdout_fwritex. eapply mspecL_seq; [apply stdout_towrite_L|]. intros u.
  eapply mspecL_seq; [apply rd_so_L|]. intros so.
  apply mspecL_if; intros _; [apply stdout_writefn_L|].
  apply mspecL_if; intros _; [| apply upd_so_L].
  eapply mspecL_seq; [| intros u'; apply upd_so_L].
  apply mspecL_if; intros _; [apply stdout_writefn_L| apply mspecL_ret; auto].
Qed.

Lemma out_pieces_L : forall ps, mspecL B I (out_pieces get_so set_so ps) (fun _ => I).
Proof.
  induction ps as [|p ps IH]; cbn [out_pieces]; [apply mspecL_ret; auto|].
  eapply mspecL_seq; [apply stdout_fwritex_L| intros u; exact IH].
Qed.

Lemma stdout_vprintf_L : forall ps, mspecL B I (stdout_vprintf get_so set_so ps) (fun _ => I).
Proof. intros ps. unfold stdout_vprintf. eapply mspecL_seq; [apply stdout_towrite_L| intros u; apply out_pieces_L]. Qed.

Lemma stdout_exit_flush_L : mspecL B I (stdout_exit_flush get_so set_so) (fun _ => I).
Proof.
  unfold stdout_exit_flush. eapply mspecL_seq; [apply rd_so_L|]. intros so.
  apply mspecL_if; intros _; [apply stdout_writefn_L| apply mspecL_ret; auto].
Qed.

Lemma stderr_pieces_L : forall ps buf, mspecL B I (stderr_pieces (St:=St) buf ps) (fun _ => I).
Proof.
  induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [apply mspecL_ret; auto|].
  apply mspecL_if; intros _; [| apply IH].
  eapply mspecL_seq; [apply stdio_writev_L| intros u; apply IH].
Qed.

Lemma stderr_fprintf_L : forall ps, mspecL B I (stderr_fprintf (St:=St) ps) (fun _ => I).
Proof. intros ps. unfold stderr_fprintf. eapply mspecL_seq; [apply stderr_pieces_L|]. intros buf. apply stdio_writev_L. Qed.

Lemma stderr_fwrite_L : forall s, mspecL B I (stderr_fwrite (St:=St) s) (fun _ => I).
Proof. intros s. unfold stderr_fwrite. apply mspecL_if; intros _; [apply stdio_writev_L| apply mspecL_ret; auto]. Qed.

Lemma s_diag_L : forall d, mspecL B I (s_diag d) (fun _ => I).
Proof. ltac2:(KReplay.run1z (kr_t_LB_PDriver ()) [] "##-pp%1p'2g0000S10Q10g001SS11p,2Stp,1Bg003<S12p,1Ig003\S13!sC$f0O2Q!s>%pB0000O6f0g005;S14g005[S15O1g0069S16g0085f0O1O1Q!t,-!sh&Q!s{&g009Y!sL$!t&3ei205argv0pB0120f0O1Q14Q15O1Q!t,$;<!t,G<f!t,;14path!t+$1!t+5>I!t+G@2!t+9!s|,g00AUS17g00CPS18Q15g00CkO2!t&CEM!s~5!tj%G0!sbCHV!sb77Q!tN'J9!tNEKa!sjAMD!sjENn!w@721dn0112200071012010121!s'$0!s#&!v`$2o").
Qed.
End StdioL.

Section StartupL.
Variable B : Z.
Variable I : assn PState.
Hypothesis I_minv : forall s mo, I s mo -> minv mo /\ m_halted mo = None.
Hypothesis I_fds : forall s mo mo', I s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> I s mo'.
Hypothesis I_live : forall s mo, I s mo -> live mo <= B.


End StartupL.
