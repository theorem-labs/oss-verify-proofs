(*                (J3 (d),           ): DUA/PairA's allocator pairs at DUA/OwnA (r4,          's j3r4), from side 1's
   Spec/PTotal raw_malloc_STOT / raw_free_STOT and side 2's (b) AFreeOwn.afreeD_STOT and (c) AMallocOwn.amallocD_STOT,
   the way DslSpec/EquivD proves its U / P pairs; the caps caps_okA the only premise. NEW. *)
From Stdlib Require Import ZArith List Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe Stdio StepB KEv RSim PTotal Malloc KLink
  AsanCtrl AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA PairA OwnA AFreeOwn AMallocOwn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Import ListNotations.
Open Scope Z_scope.

Lemma frame_ok_T : frame_ok (fun (_ : PState) (_ : Model) => True).
Proof. intros ? ? ? ? _ _ _ _; exact I. Qed.

Lemma size_overflows_REQMAXD : forall n, 0 <= n <= REQMAXD -> size_overflows n = false.
Proof. intros n Hn. unfold size_overflows, REQMAXD in *. apply Z.leb_gt. lia. Qed.

(** side 2's class bytes of the paired blocks are their class bytes as triples (RXcap_A's sum) *)
Lemma prim_qXA : forall (X : list (bptr * aptr * Z)),
  prim_sizesA (qXA X) = fold_right (fun b acc => prim_bytes (snd b) + acc) 0 X.
Proof. induction X as [|b X IH]; [reflexivity|]. cbn [qXA map fold_right] in *. unfold prim_sizesA in *. cbn. rewrite IH. reflexivity. Qed.

Lemma length_qXA : forall (X : list (bptr * aptr * Z)), length (qXA X) = length X.
Proof. intros X. unfold qXA. apply length_map. Qed.

Section PairAInstS. Context {rc : runConstT}.
Variable RESV : list (Z * Z).
Variables (PRIM_CAP ALLOC_CAP CNT_CAP : Z).
Hypothesis CAPS : caps_okA PRIM_CAP ALLOC_CAP CNT_CAP.

Theorem free_pair_A_inst : free_pair_A_stmt (OWN_A RESV PRIM_CAP ALLOC_CAP CNT_CAP).
Proof.
  intros X p q n. apply rsim_silent. intros s1 mo1 s2 mo2 (H1 & H2 & Hso & Hfd & Hfs) G1 G2.
  eexists _, _. split; [| split].
  - apply (raw_free_STOT (pXA X) (fun _ _ => True) p s1 mo1 frame_ok_T H1 G1).
  - apply (afreeD_STOT RESV PRIM_CAP ALLOC_CAP CNT_CAP (qXA X) q n s2 mo2 CAPS H2 G2).
  - intros a s1' mo1' b s2' mo2' (HO1 & Hso1 & _ & Hfd1 & Hfs1) (HO2 & Hso2 & Hfd2 & Hfs2).
    unfold RXP_A. split; [exact HO1|]. split; [exact HO2|]. split; [congruence|]. split; congruence.
Qed.

Theorem malloc_pairQ_A_inst :
  malloc_pairQ_A_stmt RESV (OWN_A RESV PRIM_CAP ALLOC_CAP CNT_CAP) (RXcap_A PRIM_CAP CNT_CAP).
Proof.
  intros X n Hn (HC & HQ & HN). apply rsim_silent. intros s1 mo1 s2 mo2 (H1 & H2 & Hso & Hfd & Hfs) G1 G2.
  eexists _, _. split; [| split].
  - apply (raw_malloc_STOT (pXA X) (fun _ _ => True) n s1 mo1 frame_ok_T H1 ltac:(lia) (size_overflows_REQMAXD n Hn) G1).
  - apply (amallocD_STOT RESV PRIM_CAP ALLOC_CAP CNT_CAP (qXA X) n s2 mo2 CAPS H2 HQ
             ltac:(rewrite prim_qXA; exact HC) ltac:(rewrite length_qXA; exact HN) G2).
  - intros a s1' mo1' b s2' mo2' (p & -> & HO1 & Hn63 & Hso1 & _ & Hfd1 & Hfs1) (q & -> & HO2 & Hso2 & Hfd2 & Hfs2).
    cbn [QM]. unfold RXP_A. cbn [pXA qXA map fst snd].
    split; [exact HO1|]. split; [exact HO2|]. split; [congruence|]. split; congruence.
Qed.
End PairAInstS.
