(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtMFoC (unit-d,           ;                   the count-aware heap law, on COPIES, originals unedited).
    [14] rt14 twin of          's text (          s2): deflate_state's 5952 -> 1.4's 5968 in compress2's law.
      NEW. ZL2/RtMFo (              ) with ONE change of law: malloc succeeds while the live total stays within
      [BUDGET] AND the live blocks number fewer than [NLIVE] ([HM]). LB's quota reserve is per class, so only a law
      that counts blocks has a real instance at the round trip's budget (ZL2W/RtHeapInst2: 2^31 bytes, 64 blocks).
      Every lemma bounding [hsum X] gains its count sibling [Z.of_nat (length X) + k <= NLIVE], k the blocks the
      lemma holds live at once on top of X. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.MSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.MSafeFORt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.DhRt
  Core.ZL2.D5Compress2 Core.ZL2.RtMProg NoAsan.ZL2.RtMSpec.
Import ListNotations.
Local Open Scope Z_scope.

Section Fo.
Context {CE__ : Ceiling}.
Local Notation St := Prog.PState.
Local Notation bptr := gptr.

Variable H : list (bptr * Z) -> @assn St.
Variable BUDGET : Z.
Variable NLIVE : Z.

Definition hsum (X : list (bptr * Z)) : Z := fold_right (fun pn acc => snd pn + acc) 0 X.

(*                (          , unit-d       ): 1 <= n, not 0 <= n. At n = 0 the law asked a finite heap for
   unboundedly many zero-size live blocks under a fixed hsum, so no real allocator met it. Every caller allocates at
   least one byte. *)
Hypothesis HM : forall X n, 1 <= n -> hsum X + n <= BUDGET -> Z.of_nat (length X) < NLIVE ->
  mspec_fo (H X) (g_malloc_s n) (fun r s mo => exists p, r = Some p /\ H ((p, n) :: X) s mo).
Hypothesis HF : forall X p n, mspec_fo (H ((p, n) :: X)) (g_free_s p) (fun _ => H X).
Hypothesis HP : forall X Y s mo, Permutation X Y -> H X s mo -> H Y s mo.
Hypothesis HFD : forall X s mo fds, H X s mo -> H X s (with_fds fds mo).

Lemma hsum_cons : forall p n X, hsum ((p, n) :: X) = n + hsum X.
Proof. reflexivity. Qed.

Lemma hsum_perm : forall X Y, Permutation X Y -> hsum X = hsum Y.
Proof. intros X Y HPm. unfold hsum. induction HPm as [| x l l2 _ IH | x y l | l1 l2 l3 _ IH1 _ IH2]; simpl; lia. Qed.

(** malloc(n), in range: a block, now live *)
Lemma malloc_fo : forall X n (Q : option bptr -> @assn St),
  1 <= n -> hsum X + n <= BUDGET -> Z.of_nat (length X) < NLIVE ->
  (forall p s mo, H ((p, n) :: X) s mo -> Q (Some p) s mo) ->
  mspec_fo (H X) (g_malloc_s n) Q.
Proof.
  intros X n Q Hn Hb Hc HQ. eapply mspec_fo_post; [apply HM; assumption|].
  intros r s mo (p & -> & Hh). exact (HQ p s mo Hh).
Qed.

(** free of a live block, wherever it sits in the list *)
Lemma free_fo : forall X Y p n (Q : unit -> @assn St),
  Permutation X ((p, n) :: Y) -> (forall s mo, H Y s mo -> Q tt s mo) ->
  mspec_fo (H X) (g_free_s p) Q.
Proof using CE__ H HF HP.
  intros X Y p n Q HPm HQ.
  eapply mspec_fo_conseq; [apply (HF Y p n)| |].
  - intros s mo Hh. exact (HP X _ s mo HPm Hh).
  - intros [] s mo Hh. exact (HQ s mo Hh).
Qed.

Lemma bind_malloc : forall {A} X n (f : option bptr -> @Monad.M St A) Q,
  1 <= n -> hsum X + n <= BUDGET -> Z.of_nat (length X) < NLIVE ->
  (forall p, mspec_fo (H ((p, n) :: X)) (f (Some p)) Q) ->
  mspec_fo (H X) (Monad.mbind (g_malloc_s n) f) Q.
Proof using CE__ H BUDGET NLIVE HM.
  intros A X n f Q Hn Hb Hc Hf. eapply mspec_fo_bind; [apply HM; assumption|].
  intros a s mo (p & -> & Hh). exact (Hf p s mo Hh).
Qed.

Lemma bind_free : forall {A} X Y p n (f : unit -> @Monad.M St A) Q,
  Permutation X ((p, n) :: Y) -> mspec_fo (H Y) (f tt) Q ->
  mspec_fo (H X) (Monad.mbind (g_free_s p) f) Q.
Proof using CE__ H HF HP.
  intros A X Y p n f Q HPm Hf. eapply mspec_fo_bind; [apply (free_fo X Y p n (fun _ => H Y) HPm); auto|].
  intros [] s mo Hh. exact (Hf s mo Hh).
Qed.

Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation Zc := (rzc_spec cu u2win).

Definition C2PEAK : Z := SIZEOF_deflate_state + 4 * 65536.
Definition U2PEAK : Z := ubsan_halts.ZlibSpec.zmodel.InflateState.SIZEOF_inflate_state + 32768.

(** compress2 at the Spec instance: its five blocks come and go, the answer is DhRt's *)
Lemma compress2_fo : forall X src room lv (Q : (Z * list Z) -> @assn St),
  hsum X + C2PEAK <= BUDGET -> Z.of_nat (length X) + 5 <= NLIVE ->
  (forall s mo, H X s mo -> Q (rt_compress2 src room lv) s mo) ->
  mspec_fo (H X) (zc_compress2 Zc src room lv) Q.
Proof.
  intros X src room lv Q Hb Hc HQ. cbn [rzc_spec zc_compress2].
  destruct (negb (lv =? -1) && ((lv <? 0) || (9 <? lv))); [apply mspec_fo_ret; exact HQ|].
  unfold zcalloc_s. change (dsizes 15 8) with (5968, 65536, 65536, 65536, 65536). cbv beta iota zeta.   (* [14] 5968 *)
  unfold C2PEAK, SIZEOF_deflate_state in *.
  apply bind_malloc; [lia| lia| lia|]. intros p0.
  apply bind_malloc; [lia| rewrite hsum_cons; lia| cbn [length]; lia|]. intros p1.
  apply bind_malloc; [lia| rewrite !hsum_cons; lia| cbn [length]; lia|]. intros p2.
  apply bind_malloc; [lia| rewrite !hsum_cons; lia| cbn [length]; lia|]. intros p3.
  apply bind_malloc; [lia| rewrite !hsum_cons; lia| cbn [length]; lia|]. intros p4.
  cbv beta iota. unfold dfree_s. cbv beta iota zeta.
  eapply (mspec_fo_bind _ _ _ (fun _ => H X)).
  { eapply bind_free; [apply Permutation_refl|].
    eapply bind_free; [apply Permutation_refl|].
    eapply bind_free; [apply Permutation_refl|].
    eapply bind_free; [apply Permutation_refl|].
    apply (free_fo _ X p0 5968); [apply Permutation_refl| auto]. }   (* [14] 5968 *)
  intros []. apply mspec_fo_ret. exact HQ.
Qed.

(** uncompress2 at the Spec instance: its state block (and window, when u2win says so) come and go; the answer is cu *)
Lemma uncompress2_fo : forall X src room (Q : (Z * list Z * Z) -> @assn St),
  hsum X + U2PEAK <= BUDGET -> Z.of_nat (length X) + 2 <= NLIVE ->
  (forall s mo, H X s mo -> Q (cu src room) s mo) ->
  mspec_fo (H X) (zc_uncompress2 Zc src room) Q.
Proof.
  intros X src room Q Hb Hc HQ. cbn [rzc_spec zc_uncompress2].
  unfold zcalloc_s, U2PEAK, ubsan_halts.ZlibSpec.zmodel.InflateState.SIZEOF_inflate_state in *.
  apply bind_malloc; [lia| lia| lia|]. intros ps. cbv beta iota.
  destruct (u2win src room).
  - apply bind_malloc; [lia| rewrite hsum_cons; lia| cbn [length]; lia|]. intros pw. cbv beta iota.
    eapply bind_free; [apply Permutation_refl|].
    eapply bind_free; [apply Permutation_refl|].
    apply mspec_fo_ret. exact HQ.
  - eapply bind_free; [apply Permutation_refl|]. apply mspec_fo_ret. exact HQ.
Qed.

(** xmalloc at the Spec instance, in range: the block (abort is never reached) *)
Lemma bind_xmalloc : forall {A} X n (f : bptr -> @Monad.M St A) Q,
  0 <= n -> hsum X + (if n =? 0 then 1 else n) <= BUDGET -> Z.of_nat (length X) < NLIVE ->
  (forall p, mspec_fo (H ((p, if n =? 0 then 1 else n) :: X)) (f p) Q) ->
  mspec_fo (H X) (e_bind reff (xmalloc reff n) f) Q.
Proof using CE__ H BUDGET NLIVE HM.
  intros A X n f Q Hn Hb Hc Hf. unfold xmalloc. cbn [reff e_bind e_malloc e_ret e_abort].
  eapply (mspec_fo_bind _ _ _ (fun a s mo => H ((a, if n =? 0 then 1 else n) :: X) s mo)).
  - apply bind_malloc; [destruct (Z.eqb_spec n 0); lia| exact Hb| exact Hc|]. intros p. apply mspec_fo_ret.
    intros s mo Hh. exact Hh.
  - intros a. exact (Hf a).
Qed.

Lemma fo_eqpre : forall {A B} (f : A -> @Monad.M St B) a a0 (P : @assn St) Q,
  mspec_fo P (f a0) Q -> mspec_fo (fun s mo => a = a0 /\ P s mo) (f a) Q.
Proof. intros A B f a a0 P Q Hm s mo [-> HPr]. exact (Hm s mo HPr). Qed.

Lemma bind_ret_fo : forall {A B} (a : A) (f : A -> @Monad.M St B) (P : @assn St) Q,
  mspec_fo P (f a) Q -> mspec_fo P (Monad.mbind (Monad.mret a) f) Q.
Proof. intros A B a f P Q Hm s mo HPr. exact (Hm s mo HPr). Qed.

(** oneshot, the memory mode's whole-buffer round trip: where RtLoop answers ROk, every forced_only path of the Spec
    program returns, with the heap as it was *)
Lemma moneshot_fo : forall (zo : zops) pl data X (Q : unit -> @assn St),
  (forall n, c_bound zo n = rt_cbound n) ->
  (forall a b c, c_compress2 zo a b c = rt_compress2 a b c) ->
  (forall a b, c_uncompress2 zo a b = cu a b) ->
  oneshot zo pl data = ROk tt -> 0 <= rt_cbound (rlen data) ->
  hsum X + (rt_cbound (rlen data) + 1) + (rlen data + 1) + C2PEAK + U2PEAK <= BUDGET ->
  Z.of_nat (length X) + 6 <= NLIVE ->
  (forall s mo, H X s mo -> Q tt s mo) ->
  mspec_fo (H X) (moneshot reff Zc pl data) Q.
Proof using CE__ H BUDGET NLIVE HM HF HP cu u2win.
  intros zo pl data X Q EB EC EU HO Hb0 Hb Hc HQ.
  assert (Hn0 : 0 <= rlen data) by (unfold rlen; lia).
  assert (C2P : 0 <= C2PEAK) by (unfold C2PEAK, SIZEOF_deflate_state; lia).
  assert (U2P : 0 <= U2PEAK) by (unfold U2PEAK, ubsan_halts.ZlibSpec.zmodel.InflateState.SIZEOF_inflate_state; lia).
  unfold oneshot in HO. unfold moneshot. cbv zeta in HO |- *.
  destruct (RT_INPUT_CAP <? rlen data); [apply mspec_fo_ret; exact HQ|].
  rewrite EB, EC in HO. change (zc_bound Zc (rlen data)) with (rt_cbound (rlen data)).
  destruct (rt_compress2 data (rt_cbound (rlen data)) (s_level (p_set pl))) as [cret cb] eqn:C2.
  unfold chk in HO.
  destruct ((cret =? RZ_OK) || (cret =? RZ_OK) || (cret =? RZ_OK)) eqn:K1; cbn [rbind] in HO; [| discriminate HO].
  rewrite EU in HO.
  destruct (cu cb (rlen data)) as [[uret outb] slen] eqn:U2.
  destruct ((uret =? RZ_OK) || (uret =? RZ_OK) || (uret =? RZ_OK)) eqn:K2; cbn [rbind] in HO; [| discriminate HO].
  destruct (negb ((rlen outb =? rlen data) && (slen =? rlen cb))) eqn:K3; [discriminate HO|].
  destruct ((rlen data =? 0) || leqb outb data) eqn:K4; [| discriminate HO].
  set (bc := if rt_cbound (rlen data) =? 0 then 1 else rt_cbound (rlen data)).
  assert (Hbc : bc <= rt_cbound (rlen data) + 1) by (unfold bc; destruct (Z.eqb_spec (rt_cbound (rlen data)) 0); lia).
  apply bind_xmalloc; [lia| fold bc; lia| lia|]. intros pc. fold bc.
  eapply (mspec_fo_bind _ _ _ (fun r s mo => H ((pc, bc) :: X) s mo /\ r = (cret, cb))).
  { apply compress2_fo; [rewrite hsum_cons; lia| cbn [length]; lia|]. intros s mo Hh. rewrite C2. exact (conj Hh eq_refl). }
  intros r. apply mspec_fo_pure. intros ->. cbv beta iota.
  unfold mchk. cbn [reff e_bind e_ret e_abort]. rewrite K1. apply bind_ret_fo.
  set (bo := if rlen data =? 0 then 1 else rlen data).
  assert (Hbo : bo <= rlen data + 1) by (unfold bo; destruct (Z.eqb_spec (rlen data) 0); lia).
  apply bind_xmalloc; [lia| rewrite hsum_cons; fold bo; lia| cbn [length]; lia|]. intros po. fold bo.
  eapply (mspec_fo_bind _ _ _ (fun r s mo => H ((po, bo) :: (pc, bc) :: X) s mo /\ r = (uret, outb, slen))).
  { apply uncompress2_fo; [rewrite !hsum_cons; lia| cbn [length]; lia|]. intros s mo Hh. rewrite U2. exact (conj Hh eq_refl). }
  intros r2. apply mspec_fo_pure. intros ->. cbv beta iota.
  rewrite K2. apply bind_ret_fo. rewrite K3, K4. cbv beta iota.
  eapply bind_free; [apply Permutation_refl|].
  apply (free_fo _ X pc bc); [apply Permutation_refl| exact HQ].
Qed.

(** ** The relational judgment: the Spec program against the oracle instance of RT_TIE

    [rsim R ms mo Q]: from related states, whenever the oracle computation answers [ROk (b, o')], every forced_only
    path of the Spec computation ends [Ok] in a state related to [o'] by [Q] at the two answers.  The oracle side is
    deterministic, so its answer is fixed up front; RT_TIE then carries the oracle run to RtLoop. *)
Section Rsim.
Variable ptrO : Type.

Definition rsim {A B} (R : St -> Model -> ost -> Prop) (ms : @Monad.M St A) (mo_ : OM B)
    (Q : A -> B -> St -> Model -> ost -> Prop) : Prop :=
  forall s mo o b o', R s mo o -> mo_ o = ROk (b, o') ->
    etwf_fo (ms s) mo (fun res mo2 => Q (fst res) b (snd res) mo2 o').

Lemma rsim_ret : forall {A B} (a : A) (b : B) R Q,
  (forall s mo o, R s mo o -> Q a b s mo o) -> rsim R (Monad.mret a) (fun o => ROk (b, o)) Q.
Proof. intros A B a b R Q Hq s mo o b' o' HR E. injection E as <- <-. cbn. exact (Hq s mo o HR). Qed.

Lemma rsim_bind : forall {A B C D} (m1 : @Monad.M St A) (n1 : OM B) (f : A -> @Monad.M St C) (g : B -> OM D) R Q1 Q,
  rsim R m1 n1 Q1 -> (forall a b, rsim (Q1 a b) (f a) (g b) Q) -> rsim R (Monad.mbind m1 f) (om_bind n1 g) Q.
Proof.
  intros A B C D m1 n1 f g R Q1 Q H1 H2 s mo o d o' HR E. unfold om_bind in E.
  destruct (n1 o) as [[b1 o1]| |] eqn:E1; try discriminate E.
  unfold Monad.mbind. apply etwf_fo_ebind. eapply etwf_fo_mono; [exact (H1 s mo o b1 o1 HR E1)|].
  intros [a s1] mo1 HQ1. cbn [fst snd] in HQ1. exact (H2 a b1 s1 mo1 o1 d o' HQ1 E).
Qed.

(** a Spec step against an oracle step that answers [b] and keeps its state *)
Lemma rsim_pure : forall {A B} (ms : @Monad.M St A) (b : B) (P : @assn St) (K : ost -> Prop) Q',
  mspec_fo P ms Q' ->
  rsim (fun s mo o => P s mo /\ K o) ms (fun o => ROk (b, o)) (fun a b' s mo o => b' = b /\ Q' a s mo /\ K o).
Proof.
  intros A B ms b P K Q' Hm s mo o b' o' [HPr HK] E. injection E as <- <-.
  eapply etwf_fo_mono; [exact (Hm s mo HPr)|]. intros [a s1] mo1 HQ. cbn [fst snd]. exact (conj eq_refl (conj HQ HK)).
Qed.

Lemma rsim_conseq : forall {A B} (ms : @Monad.M St A) (mo_ : OM B) R R' Q Q',
  rsim R ms mo_ Q -> (forall s mo o, R' s mo o -> R s mo o) -> (forall a b s mo o, Q a b s mo o -> Q' a b s mo o) ->
  rsim R' ms mo_ Q'.
Proof.
  intros A B ms mo_ R R' Q Q' Hs HR HQ s mo o b o' HR' E.
  eapply etwf_fo_mono; [exact (Hs s mo o b o' (HR _ _ _ HR') E)|]. intros [a s1] mo1 Hq. exact (HQ _ _ _ _ _ Hq).
Qed.

End Rsim.

End Fo.
