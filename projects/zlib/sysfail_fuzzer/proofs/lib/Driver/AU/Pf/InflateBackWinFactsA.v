(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ZtRepA ZtRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP LibRepA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
Lemma apart_idxA : forall rs i j r1 r2 x, ranges_apartA rs -> nth_error rs i = Some r1 -> nth_error rs j = Some r2 -> i <> j ->
  fst r1 <= x < fst r1 + snd r1 -> fst r2 <= x < fst r2 + snd r2 -> False.
Proof. intros rs i j r1 r2 x RA E1 E2 NE H1 H2. destruct (RA i j r1 r2 NE E1 E2); lia. Qed.

Lemma apart_app_midA : forall A B C r1 r2 x, ranges_apartA (A ++ B ++ C) -> In r1 B -> In r2 (A ++ C) ->
  fst r1 <= x < fst r1 + snd r1 -> fst r2 <= x < fst r2 + snd r2 -> False.
Proof.
  intros A B C r1 r2 x RA H1 H2 X1 X2.
  destruct (In_nth_error _ _ H1) as [k1 K1].
  assert (I1 : nth_error (A ++ B ++ C) (length A + k1) = Some r1).
  { rewrite nth_error_app2 by lia. replace (length A + k1 - length A)%nat with k1 by lia.
    rewrite nth_error_app1; [exact K1|]. apply nth_error_Some. congruence. }
  apply in_app_or in H2. destruct H2 as [H2|H2].
  - destruct (In_nth_error _ _ H2) as [k2 K2].
    assert (L2 : (k2 < length A)%nat) by (apply nth_error_Some; congruence).
    apply (apart_idxA _ (length A + k1) k2 r1 r2 x RA I1); [rewrite nth_error_app1 by lia; exact K2| lia| exact X1| exact X2].
  - destruct (In_nth_error _ _ H2) as [k2 K2].
    assert (LB : (k1 < length B)%nat) by (apply nth_error_Some; congruence).
    apply (apart_idxA _ (length A + k1) (length A + length B + k2) r1 r2 x RA I1); [| lia| exact X1| exact X2].
    rewrite nth_error_app2 by lia. rewrite nth_error_app2 by lia.
    replace (length A + length B + k2 - length A - length B)%nat with k2 by lia. exact K2.
Qed.

Lemma ihdr_cellsA_keep : forall (m m' : mem) h e n c emax nmax cmax pad,
    rw_cells psegsAUS m AddrAUS.d_ihdr
      [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 e); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 c);
       C4 (Z_to_bv 64 emax); C4 (Z_to_bv 64 nmax); C4 (Z_to_bv 64 cmax); CB 4 pad] ->
    (forall x, 0 <= x < 2^64 -> LibRepA.ihdr_rangeA x -> m' (Mem.wa x) = m (Mem.wa x)) ->
    rw_cells psegsAUS m' AddrAUS.d_ihdr
      [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 e); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 c);
       C4 (Z_to_bv 64 emax); C4 (Z_to_bv 64 nmax); C4 (Z_to_bv 64 cmax); CB 4 pad].
  Proof.
    intros m m' h e n c emax nmax cmax pad RW AG. eapply LibRepAP.rw_cells_keepA; [exact RW|]. intros x Hx0 Hx.
    cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
    apply AG; [exact Hx0| unfold LibRepA.ihdr_rangeA; lia].
  Qed.

Lemma view_repA_heads : forall m LA HA t t' e, DslZlibS.zt_heads t' = DslZlibS.zt_heads t ->
  view_repA m LA HA t e -> view_repA m LA HA t' e.
Proof. intros m LA HA t t' [i b] E H. unfold view_repA in *. rewrite E. exact H. Qed.
