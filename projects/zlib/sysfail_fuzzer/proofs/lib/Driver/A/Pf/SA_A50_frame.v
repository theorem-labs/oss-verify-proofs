(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval RunConst Tac Walk Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_cstrWA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgF" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

 
Definition out_mid50 (mid : list byte) (w : word) : list byte := cells_bytes [CB 8 (firstn 8 mid); C8 w].

 
Lemma out_cell50 : forall (F : actxA) (FB : Z) (lo mid : list byte) (sv : list word) (m : word -> option byte),
  dframeA F FB lo mid sv m ->
  rw_cells psegsAS m (ac_s1 F + 112) [C8 (le_bytes_to_word (firstn 8 (skipn 8 mid)))].
Proof.
  intros F FB lo mid sv m DF. apply A_cstrWA.rw_cells_CB8_C8A.
  pose proof (rw_cells_split_CB psegsAS m (ac_s1 F)
    [CB 88 lo; C8 (wz FB); C8 (wz FB)] 16 mid (map C8 sv) [8;8]%nat DF eq_refl) as H.
  apply (proj1 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F)
    [CB 88 lo; C8 (wz FB); C8 (wz FB); CB 8 (firstn 8 mid)]
    (CB 8 (firstn 8 (skipn 8 mid)) :: map C8 sv))) in H.
  destruct H as [_ H]. change (rw_cells psegsAS m (ac_s1 F + 112)
    (CB 8 (firstn 8 (skipn 8 mid)) :: map C8 sv)) in H.
  exact (proj1 (proj1 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F + 112)
    [CB 8 (firstn 8 (skipn 8 mid))] (map C8 sv)) H)).
Qed.



Lemma out_frame50 : forall (F : actxA) (FB : Z) (lo mid : list byte) (sv : list word) (m m' : word -> option byte)
    (W : list (Z * Z)) (w : word),
  length sv = 13%nat ->
  dframeA F FB lo mid sv m ->
  munch W m m' -> wmono psegsAS m m' ->
  disjoint_from W (ac_s1 F) 112 -> disjoint_from W (ac_s1 F + 120) 104 ->
  rw_cells psegsAS m' (ac_s1 F + 112) [C8 w] ->
  dframeA F FB lo (out_mid50 mid w) sv m'.
Proof.
  intros F FB lo mid sv m m' W w LSV DF MU WM DL DR C. set (p := [CB 88 lo; C8 (wz FB); C8 (wz FB)]).
  set (left := p ++ [CB 8 (firstn 8 mid)]).
  pose proof (rw_cells_split_CB psegsAS m (ac_s1 F) p 16 mid (map C8 sv) [8;8]%nat DF eq_refl) as H.
  pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F) left
    (CB 8 (firstn 8 (skipn 8 mid)) :: map C8 sv)) H)) as HL.
  pose proof (proj2 (proj1 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F)
    (p ++ [CB 16 mid]) (map C8 sv)) DF)) as HR.
  change (rw_cells psegsAS m (ac_s1 F + 120) (map C8 sv)) in HR.
  assert (L : rw_cells psegsAS m' (ac_s1 F) left).
  { eapply rw_cells_transport; [exact HL|exact MU|exact WM|].
    first [ exact DL | dbgF "OUTFRAME_L"; fail 1 ]. }
  assert (R : rw_cells psegsAS m' (ac_s1 F + 120) (map C8 sv)).
  { eapply rw_cells_transport; [exact HR|exact MU|exact WM|].
    assert (G : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat)
      by (induction l as [|x l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]).
    first [ exact DR
          | (rewrite G, LSV; exact DR)
          | dbgF "OUTFRAME_R"; fail 1 ]. }
  apply (rw_cells_merge psegsAS m' (ac_s1 F) p [CB 8 (firstn 8 mid); C8 w] (map C8 sv)).
  apply (proj2 (Startup_kit.rw_cells_app psegsAS m' (ac_s1 F) left (C8 w :: map C8 sv))).
  split; [exact L|].
  apply (proj2 (Startup_kit.rw_cells_app psegsAS m' (ac_s1 F + 112) [C8 w] (map C8 sv))).
  split; [exact C|]. change (rw_cells psegsAS m' (ac_s1 F + 112 + 8) (map C8 sv)).
  replace (ac_s1 F + 112 + 8) with (ac_s1 F + 120) by lia. exact R.
Qed.
