(*                               (                  ,       's piece; RULING    ): D17b/DP/Tr2/Sp/ZtHrepP.v = the 11-15
   D17b/DP/ZtHrepP.v (w2 md5                                 ) over the r2 vocabulary: ONLY its imports retargeted (D17b/DslSpec
   LibRepP -> D17b/DP/Tr2; D17b/DP ZtRepP ->       's D17b/DP/Tr2/Sp/ZtRepP b7e237ef, also in the qualified name of zbytes);
   definitions, statements, proofs and names unchanged. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtHrepP. *)
(* mmap-port             the PLAIN twin of        's              (md5         ), ZiStmt2DP's gz_header record rep [hrep] / [hfp] for plain arm 18's inflateGetHeader, over unit-d's          
   (the same definitions over the plain image). Ported by                     only the imports change. NEW. *)
(*         (Part D,           ): the gz_header record representation ZiStmt2DU leaves open ([hrep] / [hfp], its Variables),
   instantiated from ZtRepU per             's        spec (team                      drafts,              fit-checks):
   - [hrep m HA id g]: the 80-byte struct at HA id and the three buffers at HA (hkey id k), as ZtRepU.head_rep has them,
     WITHOUT the arena placement (a library call never moves them);
   - [hfp HA id g a]: inside one of ZtRepU.head_ranges HA (id, g).
   The laws an arm needs around a library call that reads or rewrites a header (arm 18's inflateGetHeader, arm 20's
   inflate):
   - [hrep_of_head_rep]: the table's head_rep gives the call's PRE;
   - [head_rep_of_hrep]: the call's POST, with the buffers kept or cleared ([buf_kept]: inflate sets an absent field's
     pointer to Z_NULL, InflateHead's gzh_set_extra h None), gives head_rep back over the same arena;
   - [hfp_tfp]: a filed header's footprint lies in the table's; [hfp_kept]: a kept-or-cleared header's footprint shrinks. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** a buffer's bytes at HA's address: ZtRepU.obuf_cells without the arena placement *)
Definition obuf_cells0 (m : mem) (HA : Z -> option Z) (key : Z) (o : option (list Z)) : Prop :=
  match o with
  | None => True
  | Some l => exists p, HA key = Some p /\ rw_cells psegs m p [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.zbytes l]
                      /\ 0 < p /\ p + Z.of_nat (length l) < 2^64 /\ Z.of_nat (length l) < 2^16
                      /\ Forall (fun v => 0 <= v < 256) l   (* ZtRepU r3's byte range *)
  end.

(** ZiStmt2DP's [hrep] and [hfp] *)
Definition hrep (m : mem) (HA : Z -> option Z) (id : Z) (g : gz_header) : Prop :=
  0 < id /\ (exists s, HA id = Some s /\ gzh_cells m HA id s g)
  /\ obuf_cells0 m HA (hkey id 1) (gzh_extra g) /\ obuf_cells0 m HA (hkey id 2) (gzh_name g)
  /\ obuf_cells0 m HA (hkey id 3) (gzh_comment g).
Definition hfp (HA : Z -> option Z) (id : Z) (g : gz_header) (a : Z) : Prop :=
  exists r, In r (head_ranges HA (id, g)) /\ fst r <= a < fst r + snd r.

(** a buffer field after a call: cleared, or the same buffer (same length) with new bytes *)
Definition buf_kept (o o' : option (list Z)) : Prop :=
  match o' with None => True | Some l' => exists l, o = Some l /\ length l' = length l end.
Definition bufs_kept (g g' : gz_header) : Prop :=
  buf_kept (gzh_extra g) (gzh_extra g') /\ buf_kept (gzh_name g) (gzh_name g') /\ buf_kept (gzh_comment g) (gzh_comment g').

Lemma bufs_kept_refl : forall g g', gzh_extra g' = gzh_extra g -> gzh_name g' = gzh_name g -> gzh_comment g' = gzh_comment g ->
  bufs_kept g g'.
Proof.
  intros g g' E N C. unfold bufs_kept, buf_kept. rewrite E, N, C.
  split; [|split]; [destruct (gzh_extra g)| destruct (gzh_name g)| destruct (gzh_comment g)]; try exact I; eexists; split; reflexivity.
Qed.

Lemma obuf_cells0_of : forall m LA HA key o, obuf_cells m LA HA key o -> obuf_cells0 m HA key o.
Proof. intros m LA HA key [l|] H; [|exact I]. destruct H as (p & Hp & _ & RW & B1 & B2 & B3 & BF). exists p. auto 10. Qed.

Lemma hrep_of_head_rep : forall m LA HA id g, head_rep m LA HA (id, g) -> hrep m HA id g.
Proof.
  intros m LA HA id g (Hid & (s & Hs & _ & GC) & OE & ON & OC).
  split; [exact Hid|]. split; [exists s; auto|]. split; [|split]; eapply obuf_cells0_of; eassumption.
Qed.

Lemma obuf_cells_back : forall m m' LA HA key o o', obuf_cells m LA HA key o -> obuf_cells0 m' HA key o' -> buf_kept o o' ->
  obuf_cells m' LA HA key o'.
Proof.
  intros m m' LA HA key o [l'|] OC OC' BK; [|exact I]. destruct BK as (l & -> & EL).
  destruct OC as (p & Hp & IA & _). destruct OC' as (p' & Hp' & RW & B1 & B2 & B3 & BF). rewrite Hp in Hp'. injection Hp' as <-.
  exists p. rewrite EL. rewrite EL in B2, B3. auto 10.
Qed.

Lemma head_rep_of_hrep : forall m m' LA HA id g g', head_rep m LA HA (id, g) -> hrep m' HA id g' -> bufs_kept g g' ->
  head_rep m' LA HA (id, g').
Proof.
  intros m m' LA HA id g g' (Hid & (s & Hs & IA & _) & OE & ON & OC) (_ & (s' & Hs' & GC') & OE' & ON' & OC') (KE & KN & KC).
  rewrite Hs in Hs'. injection Hs' as <-.
  split; [exact Hid|]. split; [exists s; auto|]. split; [|split]; eapply obuf_cells_back; eassumption.
Qed.

Lemma hfp_tfp : forall t LA HA id g a, In (id, g) (DslZlib.zt_heads t) -> hfp HA id g a -> tfp t LA HA a.
Proof.
  intros t LA HA id g a He (r & Hr & Ha). right. exists r. split; [|exact Ha].
  unfold trep_ranges. apply in_or_app. right. apply in_or_app. right. apply in_flat_map. exists (id, g). auto.
Qed.

Lemma hfp_kept : forall HA id g g' a, bufs_kept g g' -> hfp HA id g' a -> hfp HA id g a.
Proof.
  intros HA id g g' a (KE & KN & KC) (r & Hr & Ha). exists r. split; [|exact Ha].
  unfold head_ranges in *. apply in_app_or in Hr. apply in_or_app.
  destruct Hr as [Hr|Hr]; [left; exact Hr| right].
  assert (OB : forall key o o', buf_kept o o' -> In r (obuf_range HA key o') -> In r (obuf_range HA key o)).
  { intros key o [l'|] BK Hin; [| cbn in Hin; destruct Hin]. destruct BK as (l & -> & EL).
    unfold obuf_range in *. destruct (HA key); [| destruct Hin]. rewrite <- EL. exact Hin. }
  apply in_app_or in Hr. apply in_or_app. destruct Hr as [Hr|Hr]; [left; exact (OB _ _ _ KE Hr)| right].
  apply in_app_or in Hr. apply in_or_app. destruct Hr as [Hr|Hr]; [left; exact (OB _ _ _ KN Hr)| right; exact (OB _ _ _ KC Hr)].
Qed.
