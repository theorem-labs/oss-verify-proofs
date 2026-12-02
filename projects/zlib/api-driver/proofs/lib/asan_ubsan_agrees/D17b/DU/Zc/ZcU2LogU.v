(** * DU/Zc/ZcU2LogU: uncompress2's model runs do not read the ghost log (unit-d, ZC_U).

    ZcLift.zliftD_seq joins two zliftD's when the second part's run gives the same result from the empty log as from
    the first part's log. DslSpec/ZLogUncompress states its runs for every log, but with the result chosen per log.
    Here the same runs are UNIFORM: one result, one tick and one list of new events for every log [L], the events
    prepended to [L] ([unif]). The hooks only prepend to the log and never read it, so each proof is
    ZLogUncompress's case analysis with the witnesses fixed before [L] is introduced. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader
     InflateHead HarnessFacts InflateLeave DeflateState Deflate.
Import -(notations) ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader InflateHead HarnessFacts InflateLeave DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogUncompress.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation HK := (hooksD req_zc G0).

Section Unif.
  Variables (t sc : Z) (cf : list Z).
  #[local] Abbreviation GH := (gh t sc cf).
  #[local] Abbreviation GR := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gr t sc cf).
  #[local] Abbreviation EV := (ev t sc cf).

  (** one run for every log: the result, the tick index and the new events do not depend on the log *)
  Definition unif {A} (m : SM zghost A) (i : nat) : Prop :=
    exists a i' D, forall L, m (GH i L) = Prog.MRet (a, GH i' (D ++ L)).

  Lemma unif_sret : forall {A} (a : A) i, unif (sret a) i.
  Proof. intros A a i. exists a, i, []. intros L. reflexivity. Qed.

  Lemma unif_sbind : forall {A B} (m : SM zghost A) (f : A -> SM zghost B) i,
    unif m i -> (forall a j, unif (f a) j) -> unif (sbind m f) i.
  Proof.
    intros A B m f i (a & i1 & D1 & H1) H2. destruct (H2 a i1) as (b & i2 & D2 & H2').
    exists b, i2, (D2 ++ D1). intros L. rewrite (sbind_run _ _ _ _ _ (H1 L)). rewrite H2', app_assoc. reflexivity.
  Qed.

  (** the same, when the continuation is uniform only at the result and index the first part reaches *)
  Lemma unif_sbind1 : forall {A B} (m : SM zghost A) (f : A -> SM zghost B) i a i1 D1,
    (forall L, m (GH i L) = Prog.MRet (a, GH i1 (D1 ++ L))) -> unif (f a) i1 -> unif (sbind m f) i.
  Proof.
    intros A B m f i a i1 D1 H1 (b & i2 & D2 & H2). exists b, i2, (D2 ++ D1). intros L.
    rewrite (sbind_run _ _ _ _ _ (H1 L)). rewrite H2, app_assoc. reflexivity.
  Qed.

  (** a uniform run, read at one log *)
  Lemma unif_at : forall {A} (m : SM zghost A) i L, unif m i -> exists a i' D, m (GH i L) = Prog.MRet (a, GH i' (D ++ L))
    /\ m (GH i []) = Prog.MRet (a, GH i' D).
  Proof.
    intros A m i L (a & i' & D & H). exists a, i', D. split; [exact (H L)|]. rewrite (H []), app_nil_r. reflexivity.
  Qed.

  (** updatewindow: the window's zalloc, when the state has no window yet *)
  Lemma updatewindow_unif : forall s src e c i, unif (updatewindow HK s src e c) i.
  Proof.
    intros s src e c i. destruct (is_window_blk s) as [b|] eqn:W.
    - exists (Some (uw_core s src e c)), i, []. intros L. rewrite updatewindow_gh, W. reflexivity.
    - destruct (GR i) as [[b g]|] eqn:G.
      + exists (Some (uw_core (uw_fresh s b g) src e c)), (S i), [EV i (req_zc (shl32 1 (is_wbits s)) 1)]. intros L.
        rewrite updatewindow_gh, W, G. reflexivity.
      + exists None, (S i), [EV i (req_zc (shl32 1 (is_wbits s)) 1)]. intros L.
        rewrite updatewindow_gh, W, G. reflexivity.
  Qed.

  (** inflate's leave path *)
  Lemma inf_leave_h_unif : forall flush w i, unif (inf_leave_h HK flush w) i.
  Proof.
    intros flush w i. unfold inf_leave_h. cbv zeta.
    match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end; cbv beta iota.
    all: apply unif_sbind; [| intros [s'|] j; apply unif_sret].
    all: match goal with |- unif (if ?b then _ else _) _ => destruct b end; [apply updatewindow_unif| apply unif_sret].
  Qed.

  (** one inflate() call *)
  Lemma inflate_hm_unif : forall s zc flush hd i, unif (inflate_hm ivar_16 HK s zc flush hd) i.
  Proof.
    intros s zc flush hd i. unfold inflate_hm. destruct (inflateStateCheck s); [apply unif_sret|]. cbv zeta.
    match goal with |- context [inf_loop_h ivar_16 flush ?x] => destruct (inf_loop_h ivar_16 flush x) as [stop [w hd']] end.
    destruct stop as [|rc]; [| apply unif_sret].
    apply unif_sbind; [apply inf_leave_h_unif| intros a j; apply unif_sret].
  Qed.

  (** uncompress2's loop body and loop *)
  Lemma hbody_unif : forall source x i, unif (uncompress2_hbody ivar_16 HK source x) i.
  Proof.
    intros source x i. unfold uncompress2_hbody, inflate_h0.
    destruct (u2_avail_out x =? 0); destruct (u2_avail_in x =? 0); cbv beta iota zeta;
      (apply unif_sbind; [apply unif_sbind; [apply inflate_hm_unif| intros a j; apply unif_sret]| intros [s' zr] j; apply unif_sret]).
  Qed.

  Lemma hloop_unif : forall k source n x i, Z.to_nat n = k -> unif (uncompress2_hloop ivar_16 HK source n x) i.
  Proof.
    induction k as [|k IH]; intros source n x i Hn.
    - unfold uncompress2_hloop. rewrite sloopZ_le0 by lia. apply unif_sret.
    - unfold uncompress2_hloop. rewrite sloopZ_step by lia. fold (uncompress2_hloop ivar_16 HK source (n - 1)).
      apply unif_sbind; [apply unif_sbind; [apply hbody_unif| intros a j; apply unif_sret]|].
      intros [[|] x'] j; cbn [fst snd]; [apply (IH source (n - 1) x' j); lia| apply unif_sret].
  Qed.

  (** inflateEnd: its frees *)
  Lemma zfree_unif : forall b i, unif (zfree HK b) i.
  Proof. intros b i. exists tt, i, [ZF b]. intros L. reflexivity. Qed.

  Lemma inflateEnd_unif : forall s zc i, unif (inflateEnd_m HK s zc) i.
  Proof.
    intros s zc i. unfold inflateEnd_m. destruct (inflateStateCheck s); [apply unif_sret|].
    apply unif_sbind; [destruct (is_window_blk s); [apply zfree_unif| apply unif_sret]|].
    intros a j. apply unif_sbind; [apply zfree_unif| intros a' j'; apply unif_sret].
  Qed.
End Unif.
