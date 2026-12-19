(*         2026-11-02 (HNE-2 plain P5, gzio; image-free): J6P's LXS4 (FL_ISAFE's third conjunct) from the carrier's LXN and
   BKm (smodS's LXSw = LXN /\ BKm, InflateCarInflate.lxsw_split) off SYNC (srepS_at's twin has mode <> SYNC). LXN
   allows SYNC in its wbits and flags clauses; LXS4 does not, and adds live_mode (not SYNC) and bk_ok (BKm). NEW. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateLxsFrame InflateCarDef InflateCarInflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require FlInf6p InflCtx6p.
Local Open Scope Z_scope.

Lemma lxs4_of_lxn : forall s, InflateLxsFrame.LXN s -> InflateCarDef.BKm s -> is_mode s <> SYNC -> FlInf6p.LXS4 s.
Proof.
  intros s (Hw & Hb & Hf & Hd & HF) (B1 & B2) NS. unfold FlInf6p.LXS4, InflCtx6p.live_mode, InflCtx6p.bk_ok.
  refine (conj Hw (conj _ (conj NS (conj _ (conj Hd (conj (conj B1 B2) HF)))))).
  - destruct Hb as [(H0 & [H|[H|H]])|H].
    + left. split; [exact H0| left; exact H].
    + left. split; [exact H0| right; exact H].
    + exfalso. exact (NS H).
    + right. exact H.
  - destruct Hf as [H|[(H0 & [H1|[H1|H1]])|[H|H]]].
    + left. exact H.
    + right. left. split; [exact H0| left; exact H1].
    + right. left. split; [exact H0| right; exact H1].
    + exfalso. exact (NS H1).
    + right. right. left. exact H.
    + right. right. right. exact H.
Qed.

Lemma lxs4_of_lxsw : forall s, InflateCarDef.LXSw s -> is_mode s <> SYNC -> FlInf6p.LXS4 s.
Proof.
  intros s X NS. destruct (proj1 (InflateCarInflate.lxsw_split s) X) as [LN BK]. exact (lxs4_of_lxn s LN BK NS).
Qed.
