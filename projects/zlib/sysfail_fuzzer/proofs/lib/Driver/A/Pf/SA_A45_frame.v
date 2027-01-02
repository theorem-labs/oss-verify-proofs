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

Tactic Notation "dbg45f" string(tag) := idtac tag; match goal with |- ?G => idtac G end; fail 1.

Definition flag_lo45 (lo : list byte) (w : word) : list byte := cells_bytes [CB 80 (firstn 80 lo); C8 w].

Lemma flag_cell45 : forall (F : actxA) (FB : Z) (lo mid : list byte) (sv : list word) (m : word -> option byte),
  dframeA F FB lo mid sv m ->
  rw_cells psegsAS m (ac_s1 F + 80) [C8 (le_bytes_to_word (firstn 8 (skipn 80 lo)))].
Proof.
  intros F FB lo mid sv m DF. apply A_cstrWA.rw_cells_CB8_C8A.
  pose proof (rw_cells_split_CB psegsAS m (ac_s1 F)
    [] 88 lo (C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv) [80;8]%nat DF eq_refl) as H.
  apply (proj1 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F)
    [CB 80 (firstn 80 lo)]
    (CB 8 (firstn 8 (skipn 80 lo)) :: C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv))) in H.
  destruct H as [_ H]. change (rw_cells psegsAS m (ac_s1 F + 80)
    (CB 8 (firstn 8 (skipn 80 lo)) :: C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv)) in H.
  exact (proj1 (proj1 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F + 80)
    [CB 8 (firstn 8 (skipn 80 lo))] (C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv)) H)).
Qed.

Lemma flag_frame45 : forall (F : actxA) (FB : Z) (lo mid : list byte) (sv : list word) (m m' : word -> option byte)
    (W : list (Z * Z)) (w : word),
  length sv = 13%nat ->
  dframeA F FB lo mid sv m ->
  munch W m m' -> wmono psegsAS m m' ->
  disjoint_from W (ac_s1 F) 80 -> disjoint_from W (ac_s1 F + 88) 32 -> disjoint_from W (ac_s1 F + 120) 104 ->
  rw_cells psegsAS m' (ac_s1 F + 80) [C8 w] ->
  dframeA F FB (flag_lo45 lo w) mid sv m'.
Proof.
  intros F FB lo mid sv m m' W w LSV DF MU WM DL DM DR C.
  set (q := [C8 (wz FB); C8 (wz FB); CB 16 mid]).
  pose proof (rw_cells_split_CB psegsAS m (ac_s1 F) [] 88 lo (q ++ map C8 sv) [80;8]%nat DF eq_refl) as H.

  pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F) [CB 80 (firstn 80 lo)]
    (CB 8 (firstn 8 (skipn 80 lo)) :: q ++ map C8 sv)) H)) as HL.

  pose proof (proj2 (proj1 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F) [CB 88 lo] (q ++ map C8 sv)) DF)) as HQ.
  change (rw_cells psegsAS m (ac_s1 F + 88) (q ++ map C8 sv)) in HQ.
  pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F + 88) q (map C8 sv)) HQ)) as HM.
  pose proof (proj2 (proj1 (Startup_kit.rw_cells_app psegsAS m (ac_s1 F) (CB 88 lo :: q) (map C8 sv)) DF)) as HR.
  change (rw_cells psegsAS m (ac_s1 F + 120) (map C8 sv)) in HR.
  assert (L : rw_cells psegsAS m' (ac_s1 F) [CB 80 (firstn 80 lo)]).
  { eapply rw_cells_transport; [exact HL|exact MU|exact WM|].
    first [ exact DL ]. }
  assert (M : rw_cells psegsAS m' (ac_s1 F + 88) q).
  { eapply rw_cells_transport; [exact HM|exact MU|exact WM|].
    first [ exact DM ]. }
  assert (R : rw_cells psegsAS m' (ac_s1 F + 120) (map C8 sv)).
  { eapply rw_cells_transport; [exact HR|exact MU|exact WM|].
    assert (G : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat)
      by (induction l as [|x l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]).
    first [ exact DR
          | (rewrite G, LSV; exact DR) ]. }
  first [ apply (rw_cells_merge psegsAS m' (ac_s1 F) [] [CB 80 (firstn 80 lo); C8 w] (q ++ map C8 sv))
        | (unfold dframeA, flag_lo45;
           apply (rw_cells_merge psegsAS m' (ac_s1 F) [] [CB 80 (firstn 80 lo); C8 w] (q ++ map C8 sv))) ].
  apply (proj2 (Startup_kit.rw_cells_app psegsAS m' (ac_s1 F) [CB 80 (firstn 80 lo)] (C8 w :: q ++ map C8 sv))).
  split; [exact L|].
  change (rw_cells psegsAS m' (ac_s1 F + 80) (C8 w :: q ++ map C8 sv)).
  apply (proj2 (Startup_kit.rw_cells_app psegsAS m' (ac_s1 F + 80) [C8 w] (q ++ map C8 sv))).
  split; [exact C|]. change (rw_cells psegsAS m' (ac_s1 F + 80 + 8) (q ++ map C8 sv)).
  replace (ac_s1 F + 80 + 8) with (ac_s1 F + 88) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegsAS m' (ac_s1 F + 88) q (map C8 sv))).
  split; [exact M|]. change (rw_cells psegsAS m' (ac_s1 F + 88 + 32) (map C8 sv)).
  replace (ac_s1 F + 88 + 32) with (ac_s1 F + 120) by lia. exact R.
Qed.
