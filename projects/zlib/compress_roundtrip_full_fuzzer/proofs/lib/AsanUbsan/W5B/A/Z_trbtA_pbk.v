(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA_pbk.v from live:BOA/Z_trbtA_pbk.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
(* w5b-carry P4: Require of GzBO.BOImage dropped *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition hideP (P : Prop) : Prop := P.
Ltac hide H := lazymatch type of H with ?T => change T with (hideP T) in H end.

Ltac qlia := sf_clear_big; lia3.
Ltac plia := sf_clear_big; zify_prune_plain; Zify.zify; xlia zchecker.

Fixpoint bt_cov (lo hi : Z) (W : list (Z * Z)) : Prop :=
  match W with [] => False | (a, b) :: W' => (a <= lo /\ hi <= b) \/ bt_cov lo hi W' end.
Fixpoint bt_allcov (W W' : list (Z * Z)) : Prop :=
  match W with [] => True | (lo, hi) :: W'' => bt_cov lo hi W' /\ bt_allcov W'' W' end.
Lemma bt_cov_outside : forall W lo hi x, bt_cov lo hi W -> outside W x -> ~ (lo <= x < hi).
Proof.
  induction W as [|[a b] W IH]; intros lo hi x Hc Ho; cbn in *; [contradiction|].
  destruct Ho as [Ho1 Ho2]. destruct Hc as [Hc|Hc]; [lia| eapply IH; eauto].
Qed.
Lemma bt_sub_fp_cov : forall W W', bt_allcov W W' -> sub_fp W W'.
Proof.
  induction W as [|[lo hi] W IH]; intros W' H x Hx; cbn in *; [exact I|].
  destruct H as [H1 H2]. split; [eapply bt_cov_outside; eauto| apply (IH W' H2 x Hx)].
Qed.
Lemma bt_sub_fp_refl : forall W, sub_fp W W.
Proof. intros W x H. exact H. Qed.
Ltac bt_cov_solve := first [ left; split; plia | right; bt_cov_solve ].
Ltac sub_fp_tac := first [ apply bt_sub_fp_refl | apply bt_sub_fp_cov; cbn [bt_allcov bt_cov]; repeat (split; [bt_cov_solve|]); exact I ].

Ltac transport_after_call_bt segs m m' MU WM :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  sf_hide_poison;
  (repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | disjoint_goal ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ assumption | sf_unhide; sub_fp_tac ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end);
  transport_call_extra segs W m m' MU WM;
  sf_unhide.
