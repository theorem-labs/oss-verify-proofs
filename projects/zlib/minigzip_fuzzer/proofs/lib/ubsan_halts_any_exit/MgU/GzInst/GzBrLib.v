(** * GzInst.GzBrLib — what the instance's callee bridges share (lps-gzio-model, 2026-10-20)

    Reading a wrapper's machine spec ([impl_enode_inv], [dec_exact_Some]), errno's place ([genv_errno]), a
    one-syscall wrapper's post as a gz call's ([keeps_sys], [sys1_gz_post]), and byte facts, for GzBridgesF,
    GzBridgesO and GzBridgesStr.  The file imports none of the gz layer's statement files, so a bridge whose
    statement file builds does not wait on another's. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Z_dview.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzGhost.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** A node's [impl] with decoder [pl]: the node at the call's syscall, and the post on each decoded answer. *)
Lemma impl_enode_inv : forall {A} n (pl : resp -> option A) (Q : A -> machine_state -> Prop) ms,
  impl usegs (at_node usegs) (enode n pl) (epost Q) ms ->
  evt usegs (fun ms1 => at_node usegs n ms1 /\
                        forall rsp a, pl rsp = Some a -> evt usegs (Q a) (nret ms1 rsp)) ms.
Proof.
  intros A n pl Q ms H. cbn [impl enode] in H. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk].
  split; [exact Hat|]. intros rsp a E. specialize (Hk rsp). rewrite E in Hk. exact Hk.
Qed.

Lemma gzw_wz : forall v, gzw v = wz v.
Proof. intros v. unfold gzw. apply bv_eq. rewrite !unsigned_lit_wrap. apply Z.mod_mod. lia. Qed.

Lemma implM_get_bind : forall {A} (k : GSt -> M GSt A) s Q ms,
  implM usegs (k s) s Q ms -> implM usegs (mbind mget k) s Q ms.
Proof. intros A k s Q ms H. unfold implM, mbind, mget in *. cbn [ebind bind]. exact H. Qed.

Lemma dec_exact_Some : forall x rsp v, dec_exact x rsp = Some v -> dec_ret rsp = Some v /\ v = x.
Proof.
  intros x rsp v H. unfold dec_exact in H. destruct (dec_ret rsp) as [v'|]; [|discriminate].
  destruct (Z.eqb_spec v' x) as [E|E]; [|discriminate]. injection H as <-. split; [reflexivity| exact E].
Qed.

Lemma no_nul_bytes : forall path, Forall (fun c => 0 < c < 256) path -> ~ In (Z_to_bv 8 0) (bytes_of path).
Proof.
  intros path H Hin. unfold bytes_of in Hin. apply in_map_iff in Hin as (c & Hc & Hin).
  rewrite Forall_forall in H. specialize (H c Hin).
  apply (f_equal bv_unsigned) in Hc. rewrite !Z_to_bv_unsigned in Hc.
  assert (E1 : bv_wrap 8 c = c) by (apply bv_wrap_small; change (bv_modulus 8) with 256; lia).
  assert (E0 : bv_wrap 8 0 = 0) by reflexivity.
  rewrite E1, E0 in Hc. lia.
Qed.

Lemma gz_bytes_nul : forall path, gz_bytes (path ++ [0]) = bytes_of path ++ [Z_to_bv 8 0].
Proof. intros path. unfold gz_bytes, bytes_of. rewrite map_app. reflexivity. Qed.

Lemma rw_cells_agree_munch : forall m m' A cs W,
  rw_cells usegs m A cs -> munch W m m' -> wmono usegs m m' ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> outside W a) ->
  rw_cells usegs m' A cs.
Proof.
  intros m m' A cs W H MU WM OUT. pose proof H as [Hc _]. pose proof (cells_at_bound _ _ _ _ Hc) as B.
  eapply MgU.P.Z_dview.rw_cells_agree; [exact H|]. intros a Ha. split; [| apply WM].
  apply MU. rewrite wa_unsigned by lia. apply OUT. exact Ha.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** errno lies in the image's statics, below every stack frame. *)
Lemma genv_errno : forall c s m O sp tp lo, genv c s m O sp tp lo ->
  errno_addr tp = RERRNO /\ 164 <= bv_unsigned tp.
Proof.
  intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TP & _). subst tp.
  rewrite unsigned_lit by (unfold RATP; lia). unfold RATP, RERRNO. lia.
Qed.

(** What [genv] gives a wrapper: the memory invariant, the free stack, errno's cell. *)
Lemma genv_parts : forall c s m O sp tp lo, genv c s m O sp tp lo ->
  mem_inv usegs m /\ lo <= bv_unsigned sp /\ stk usegs m lo (bv_unsigned sp)
  /\ exists errv : word, rw_cells usegs m (errno_addr tp) [C4 errv].
Proof.
  intros c s m O sp tp lo E. unfold genv in E.
  repeat match type of E with ?A /\ ?B => let H := fresh "G" in destruct E as [H E] end.
  refine (conj _ (conj _ (conj _ _))); assumption.
Qed.

(** A wrapper that writes only its frame [sp - k, sp) and errno keeps what the gz layer owns. *)
Lemma keeps_sys : forall c s m m' O sp tp lo k,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - k ->
  munch [(bv_unsigned sp - k, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)] m m' -> wmono usegs m m' ->
  keeps usegs (fp_of gaddr O) m m'.
Proof.
  intros c s m m' O sp tp lo k E Hk MU WM x Hx. split; [|apply WM].
  apply MU. apply not_outside_in in Hx as (l & h & Hlh & Hx).
  destruct (fp_of_oblocks O (l, h) Hlh) as (b & Hb & Eb). injection Eb as -> ->.
  destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (B0 & B1 & B2 & B3).
  destruct (genv_errno c s m O sp tp lo E) as [TPv _].
  pose proof E as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & _).
  cbn [outside]. rewrite TPv. unfold RERRNO, GLOBALS_TOP in *. repeat split; lia.
Qed.

(** [MgU.GzH.MuslSys.sys1_post] as a gz call's post: [genv] and [gframe] again, the gz layer's allocations kept. *)
Lemma sys1_gz_post : forall {A} (r : A) (O : list (gptr * Z)) (X K : list (Z * Z)) (O' : A -> list (gptr * Z))
    (R : A -> GSt -> mem -> word -> Prop) c s s' m lo fr v
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - fr -> 0 <= fr -> frm0 fc -> X = [] -> O' r = O ->
  (K = [] \/ K = fp_of gaddr O) -> gs_p s' = gs_p s -> ghost_keep s s' ->
  sys1_post fr ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m v ms1 ->
  (forall m', R r s' m' (cret v)) ->
  gz_post usegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms1.
Proof.
  intros A r O X K O' R c s s' m lo fr v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1
    Henv Hlo Hfr Hfc -> HO HK Hp Hg POST HR.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                    -> & MU & WM & MI' & ST' & ERR').
  destruct (genv_sys c s s' m m' O sp tp lo fr Henv Hlo Hfr MU WM MI' ST' ltac:(eexists; exact ERR') Hp Hg)
    as [Henv' Hfr'].
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [rewrite HO; exact Henv'|].
  split; [exact Hfr'|]. split; [| apply HR].
  destruct HK as [-> | ->]; [apply keeps_nil| exact (keeps_sys c s m m' O sp tp lo fr Henv Hlo MU WM)].
Qed.

End WithCeiling.
