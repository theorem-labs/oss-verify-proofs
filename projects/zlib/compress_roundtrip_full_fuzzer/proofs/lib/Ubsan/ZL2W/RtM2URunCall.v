(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2URunCall — the UBSan twin (       ,           , renames only) of the run's core survives a call (          ,           ).  NEW.

    [rcore_c_call]: across a callee's frame, [rcore_c] holds again when the run's harness-visible bytes
    [R, R + RT_ES) are client memory at the callee's sp, apart from what the callee may write, and the run's blocks
    ([rown_c]: both streams' blocks, cbuf, obuf) are kept.  This is g-residue's [rcore_call] at RtM2Run's instance,
    in the form agreed at        ([client c s sp R RT_ES] in place of [sp <= R]).  [rcore_c] does not read the
    process state. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtM2UKit Ubsan.ZL2W.RtM2UMemDefs Ubsan.ZL2W.RtM2URun.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).

(** interval lists, pointwise *)
Lemma outside_all_rc : forall W x, outside W x -> forall lo hi, In (lo, hi) W -> ~ (lo <= x < hi).
Proof.
  induction W as [|[l h] W IH]; intros x Ho lo hi Hin; [destruct Hin|].
  cbn [outside] in Ho. destruct Ho as [H1 H2]. destruct Hin as [E|Hin].
  - inversion E; subst. exact H1.
  - exact (IH x H2 lo hi Hin).
Qed.

Lemma all_outside_rc : forall W x, (forall lo hi, In (lo, hi) W -> ~ (lo <= x < hi)) -> outside W x.
Proof.
  induction W as [|[l h] W IH]; intros x H; cbn [outside]; [exact I|].
  split; [apply H; left; reflexivity|]. apply IH. intros lo hi Hin. apply H. right. exact Hin.
Qed.

Lemma in_not_outside_rc : forall W lo hi x, In (lo, hi) W -> lo <= x < hi -> ~ outside W x.
Proof. intros W lo hi x Hin Hx Ho. exact (outside_all_rc W x Ho lo hi Hin Hx). Qed.

Lemma not_outside_incl_rc : forall W1 W2 x, incl W1 W2 -> ~ outside W1 x -> ~ outside W2 x.
Proof.
  intros W1 W2 x I H1 H2. apply H1. apply all_outside_rc. intros lo hi Hin.
  exact (outside_all_rc W2 x H2 lo hi (I _ Hin)).
Qed.

Lemma not_outside_cons_inv_rc : forall lo hi W x, ~ outside ((lo, hi) :: W) x -> lo <= x < hi \/ ~ outside W x.
Proof.
  intros lo hi W x H. destruct (Z_le_gt_dec lo x) as [L|L]; [destruct (Z_lt_ge_dec x hi) as [U|U]|].
  - left. lia.
  - right. intros Ho. apply H. cbn [outside]. split; [lia| exact Ho].
  - right. intros Ho. apply H. cbn [outside]. split; [lia| exact Ho].
Qed.

(** keeps, by sub-list and by an agreeing range *)
Lemma keeps_sub_rc : forall V V' (m m' : mem), keeps psegs V m m' -> (forall x, ~ outside V' x -> ~ outside V x) ->
  keeps psegs V' m m'.
Proof. intros V V' m m' K H x Hx. apply K, H, Hx. Qed.

Lemma keeps_cons_agree_rc : forall a n V (m m' : mem), agree_on m m' a n -> keeps psegs V m m' ->
  keeps psegs ((a, a + n) :: V) m m'.
Proof.
  intros a n V m m' AG K x Hx.
  destruct (not_outside_cons_inv_rc _ _ _ _ Hx) as [Hin|Hn]; [| exact (K x Hn)].
  pose proof (AG x Hin) as E. split; [exact E|]. intros W. unfold wview in *. rewrite E. exact W.
Qed.

Lemma bytes_keeps_rc : forall V (m m' : mem) A bs, keeps psegs V m m' -> bytes_at psegs m A bs ->
  (forall x, A <= x < A + Z.of_nat (length bs) -> ~ outside V x) -> bytes_at psegs m' A bs.
Proof.
  intros V m m' A bs K B H. eapply bytes_at_agree; [exact B|]. intros x Hx. exact (proj1 (K x (H _ Hx))).
Qed.

Lemma rwc_keeps_rc : forall V (m m' : mem) A cs, keeps psegs V m m' -> rw_cells psegs m A cs ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> ~ outside V x) -> rw_cells psegs m' A cs.
Proof.
  intros V m m' A cs K [[Hwf Hb] Hw] H. split; [split; [exact Hwf|]|].
  - eapply bytes_keeps_rc; [exact K| exact Hb|]. rewrite (cells_bytes_length cs Hwf). exact H.
  - destruct Hw as (Ha & Hn & Hw). split; [lia|]. split; [lia|]. intros i Hi.
    destruct (K (wa (A + i))) as [_ W]; [rewrite wa_unsigned by lia; apply H; lia|]. apply W. apply Hw. exact Hi.
Qed.

Section RunCall.
Context {St ptr Cl : Type}.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (ptr * Z).
Variable isown : zIS z -> list (ptr * Z).
(** a stream's private part reads only S + 48 .. S + 112 and its blocks (RtM2Run's DSR_K / ISR_K) *)
Hypothesis DSR_K : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' ->
  dsr ds m' S.
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (isown is)) m m' ->
  isr is m' S.
(** a frame keeps the client memory it does not name (GzEnvLaws' frame law, as RtM2DStep / RtM3 take it) *)
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.

Local Notation rcore := (rcore_c z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

(** the run's cells, when its bytes and its blocks are kept *)
Lemma rcells_keeps : forall r (m m' : mem) R PL, rcells z addr r m R PL ->
  keeps psegs ((R, R + RT_ES) :: fp_of addr (rown r)) m m' -> rcells z addr r m' R PL.
Proof.
  intros r m m' R PL (C0 & (n1 & o1 & a1 & p1 & q1 & C1) & (n2 & o2 & a2 & p2 & q2 & C2 & B2 & FB2 & LU2) & C3 & RD & RI
                      & BK & WCB & WOB) K.
  assert (HR : forall x, R <= x < R + 264 -> ~ outside ((R, R + RT_ES) :: fp_of addr (rown r)) x)
    by (intros x Hx; apply (in_not_outside_rc _ R (R + RT_ES)); [left; reflexivity| unfold RT_ES; lia]).
  split; [eapply rwc_keeps_rc; [exact K| exact C0| cbn [cells_size csize]; intros x Hx; apply HR; lia]|].
  split; [exists n1, o1, a1, p1, q1; eapply rwc_keeps_rc; [exact K| exact C1|];
          unfold zpub; cbn [cells_size csize]; intros x Hx; apply HR; lia|].
  split.
  { exists n2, o2, a2, p2, q2.
    split; [eapply rwc_keeps_rc; [exact K| exact C2|]; unfold zpub; cbn [cells_size csize]; intros x Hx; apply HR; lia|].
    split; [| split; [exact FB2| exact LU2]].
    destruct LU2 as [[E0 _]|[L2 U2]].
    - rewrite E0 in B2 |- *. destruct B2 as (B0 & B1 & _). split; [exact B0|]. split; [exact B1|].
      intros i Hi. cbn in Hi. lia.
    - eapply bytes_keeps_rc; [exact K| exact B2|]. unfold zbytes. rewrite length_map. intros x Hx.
      apply (in_not_outside_rc _ (addr (m_cbuf z r)) (addr (m_cbuf z r) + RT_PIECE_MAX)); [| unfold rlen in U2; lia].
      right. unfold fp_of. apply in_map_iff. exists (m_cbuf z r, RT_PIECE_MAX). split; [reflexivity|].
      unfold rown_c. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  split; [eapply rwc_keeps_rc; [exact K| exact C3| cbn [cells_size csize]; intros x Hx; apply HR; lia]|].
  split; [exact RD|]. split; [exact RI|]. split; [exact BK|].
  (* (R): cbuf and obuf are owned blocks of the run, so kept *)
  split.
  - apply (wr_at_keeps_r _ m m' _ _ (addr (m_cbuf z r)) (addr (m_cbuf z r) + RT_PIECE_MAX) K); [| lia| lia| exact WCB].
    right. unfold fp_of. apply in_map_iff. exists (m_cbuf z r, RT_PIECE_MAX). split; [reflexivity|].
    unfold rown_c. rewrite !in_app_iff. cbn [In]. tauto.
  - apply (wr_at_keeps_r _ m m' _ _ (addr (m_obuf z r)) (addr (m_obuf z r) + RT_PIECE_MAX) K); [| lia| lia| exact WOB].
    right. unfold fp_of. apply in_map_iff. exists (m_obuf z r, RT_PIECE_MAX). split; [reflexivity|].
    unfold rown_c. rewrite !in_app_iff. cbn [In]. tauto.
Qed.

(** g-residue's [rcore_call] at [rcore_c] *)
Lemma rcore_c_call : forall c r s s' m m' sp X R PL,
  rcore r s m R PL -> frame c s s' m m' sp X -> client c s sp R RT_ES ->
  disjoint_from X R RT_ES -> keeps psegs (fp_of addr (rown r)) m m' ->
  rcore r s' m' R PL.
Proof.
  intros c r s s' m m' sp X R PL (RC & DS & IS) FR CL DJ K.
  assert (OUT : forall x, R <= x < R + RT_ES -> outside X x)
    by (intros x Hx; eapply disjoint_outside; [exact DJ| exact Hx]).
  destruct (L_fclient c s s' m m' sp X R RT_ES FR CL OUT) as [AG _].
  pose proof (keeps_cons_agree_rc R RT_ES _ m m' AG K) as K2.
  split; [eapply rcells_keeps; [exact RC| exact K2]|].
  split.
  - eapply DSR_K; [exact DS|]. eapply keeps_sub_rc; [exact K2|]. intros x Hx.
    destruct (not_outside_cons_inv_rc _ _ _ _ Hx) as [Hin|Hn].
    + apply (in_not_outside_rc _ R (R + RT_ES)); [left; reflexivity| unfold RT_ES; lia].
    + apply (not_outside_incl_rc (fp_of addr (dsown (m_ds z r)))); [| exact Hn].
      intros iv Hiv. right. unfold rown_c. rewrite !fp_of_app. apply in_or_app. left. exact Hiv.
  - eapply ISR_K; [exact IS|]. eapply keeps_sub_rc; [exact K2|]. intros x Hx.
    destruct (not_outside_cons_inv_rc _ _ _ _ Hx) as [Hin|Hn].
    + apply (in_not_outside_rc _ R (R + RT_ES)); [left; reflexivity| unfold RT_ES; lia].
    + apply (not_outside_incl_rc (fp_of addr (isown (m_is z r)))); [| exact Hn].
      intros iv Hiv. right. unfold rown_c. rewrite !fp_of_app. apply in_or_app. right. apply in_or_app. left.
      exact Hiv.
Qed.

End RunCall.
