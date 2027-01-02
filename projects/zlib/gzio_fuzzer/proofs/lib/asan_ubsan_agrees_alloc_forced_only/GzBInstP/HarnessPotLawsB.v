(* SPDX-License-Identifier: MIT *)
(* twin of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzAInstP/HarnessPotLawsA.v on the combined image: names only (bsegs,
   GzBS.GzCloseContractsB, GzBH) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState Mem Cells ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBS Require Import GzCloseContractsB.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section PotLaws.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variables (C K : Z) (phi : DS -> Z).
Hypothesis HC : 0 <= C.
Hypothesis HK : 0 <= K.
Hypothesis Hphi : forall d, 0 <= phi d.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).

Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** A handle [gzf] relates has nonnegative pending input and skip ([gz_ok]). *)
Lemma gzf_pend_nonneg : forall {St : Type} (s : St) (m : mem) (file : Z) (r : option G),
  gzf s m file r -> forall g, r = Some g -> 0 <= s_ain (g_strm g) /\ 0 <= g_skip g.
Proof.
  intros St s m file r (_ & GOK) g Hg. destruct (GOK g Hg) as (OK & _).
  destruct OK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SK & _ & _ & AIN & _). lia.
Qed.

(** HPOT0 at the instance. *)
Lemma hpot0_potw : forall {St : Type} (s : St) (m : mem) (file : Z) (r : option G),
  gzf s m file r -> api_ok r -> 0 <= cr_potw C K phi r.
Proof using HC HK Hphi.
  intros St s m file r GZ _. exact (cr_potw_nonneg C K phi HC HK Hphi r (gzf_pend_nonneg s m file r GZ)).
Qed.

(** HPOT_BACK at the instance. *)
Lemma hpot_back_potw : forall {St : Type} (s : St) (m : mem) (file : Z) (f : option G),
  gzf s m file f -> api_ok f -> cr_potw C K phi f <= cr_backo C K phi f.
Proof using HC HK Hphi.
  intros St s m file f GZ _. exact (cr_potw_le_back C K phi HC HK Hphi f (gzf_pend_nonneg s m file f GZ)).
Qed.

(** CR_CLOSE_A at the instance, from the credit table's two close facts. *)
Lemma cr_close_A_table : forall (cr_of : gz_fn -> Z) (PHI0 : Z),
  0 <= cr_of FGz_init -> 0 <= PHI0 -> 0 <= cr_of FGzclose ->
  2 * (cr_of FGz_init + C * PHI0) + K + cr_of FGz_error <= cr_of FGzclose ->
  cr_of FGzclose_r <= cr_of FGzclose ->
  forall f : option G, gz_room f 0 -> mode_ok f -> api_ok f ->
  cr_close cr_of C K phi PHI0 f <= cr_potw C K phi f + cr_of FGzclose.
Proof using HC.
  intros cr_of PHI0 Ci P0 Cc TW TR [g|] _ MOK _; cbn [cr_close]; [| rewrite cr_potw_none; lia].
  destruct (Z.eqb_spec (g_mode g) GZ_READ) as [ER | NR].
  - rewrite (cr_potw_other C K phi g ltac:(rewrite ER; unfold GZ_READ, GZ_WRITE; lia)). lia.
  - destruct (MOK g eq_refl) as [ER | EW]; [contradiction|].
    rewrite (cr_potw_write C K phi g EW), (cr_flusho_write _ _ _ _ _ g EW). unfold cr_flusha, cr_alloc.
    assert (0 <= C * PHI0) by (apply Z.mul_nonneg_nonneg; lia).
    destruct (g_size g =? 0); lia.
Qed.

End PotLaws.
