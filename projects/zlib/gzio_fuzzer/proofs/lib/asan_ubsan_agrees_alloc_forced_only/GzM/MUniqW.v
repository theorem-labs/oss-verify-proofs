(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHandle MOkP MOkPP MUniqA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWarm MWarmG MWarmU MWarmP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(** A warm state names its live slots by membership only. *)
Lemma warm_members : forall (S S' : list Malloc.cptr) cs, warm S cs -> (forall x, In x S <-> In x S') -> warm S' cs.
Proof.
  intros S S' cs (W1 & W2 & W3) E. split; [exact W1|]. split.
  - rewrite List.Forall_forall in W2 |- *. intros x Hx. apply W2. apply E. exact Hx.
  - intros sc g base i Hsc Hg Ha. apply E. exact (W3 sc g base i Hsc Hg Ha).
Qed.

(** Removing a slot that is in a list once. *)
Lemma remove_once : forall (l1 l2 : list Malloc.cptr) x, List.NoDup (l1 ++ x :: l2) ->
  remove cptr_eq_dec x (l1 ++ x :: l2) = l1 ++ l2.
Proof.
  intros l1 l2 x N. apply List.NoDup_remove_2 in N. rewrite remove_app. cbn [remove].
  destruct (cptr_eq_dec x x) as [_|C]; [| exfalso; apply C; reflexivity].
  rewrite !notin_remove; [reflexivity| |]; intros H; apply N; apply in_or_app; [right| left]; exact H.
Qed.

(** A node is guarded ([MOkPP.gnodeb]) by the action's tests in its branch: [fd_rangeb] and a whence 0 .. 2. *)
Ltac gnode_tac :=
  cbn [gnodeb]; cbv [fd_rangeb] in *;
  repeat match goal with H : andb _ _ = true |- _ => apply andb_prop in H; destruct H end;
  repeat match goal with
         | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
         | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
         end;
  repeat (apply andb_true_intro; split); first [apply Z.leb_le | apply Z.ltb_lt]; lia.

Ltac whence_tac := cbv [SEEK_SET SEEK_CUR SEEK_END]; lia.

(** An open's node (openat at a read word or a write-create word) is guarded. *)
Lemma gnodeb_open : forall p fl, gnodeb (open_node p fl) = true.
Proof. intros p fl. unfold open_node. match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity. Qed.

Section W.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Local Notation G := (gzst gptr DS IS).
Local Notation wh := (wh dblocks iblocks).
Local Notation wslots := (wslots dblocks iblocks).

Lemma wh_of : forall f (S : list Malloc.cptr) s, warm S (Prog.ps_m (gs_p s)) -> List.NoDup S ->
  (forall x, In x S <-> In x (wslots f)) -> length (wslots f) = length S -> wh f s.
Proof.
  intros f S s W N E L. split; [exact (warm_members S _ _ W E)|].
  eapply List.NoDup_incl_NoDup; [exact N| lia| intros x Hx; apply E; exact Hx].
Qed.

Lemma wslots_same : forall g g' : G, same_blk dblocks iblocks g g' -> wslots (Some g') = wslots (Some g).
Proof. intros g g' H. unfold MUniqA.wslots. rewrite (hblk_same dblocks iblocks g g' H). reflexivity. Qed.

Lemma wh_same : forall (g g' : G) s s', same_blk dblocks iblocks g g' -> gs_p s' = gs_p s -> wh (Some g) s ->
  wh (Some g') s'.
Proof. intros g g' s s' H Ep [W N]. unfold MUniqA.wh. rewrite (wslots_same g g' H), Ep. split; assumption. Qed.

(** The handle's slots, by its fields. *)
Lemma wslots_eq : forall g : G, wslots (Some g) =
  fst (fst (g_self g))
  :: map fst (if g_size g =? 0 then [] else oblk (b_ptr (g_in g)) ++ oblk (b_ptr (g_out g)))
  ++ fst (fst (fst (g_path g))) :: map fst (oblk (option_map fst (g_msg g))) ++ map fst (zblk dblocks iblocks (s_z (g_strm g))).
Proof. intros g. unfold MUniqA.wslots. rewrite (hblk_eq dblocks iblocks g). cbn [map]. rewrite !map_app. cbn [map]. rewrite ?map_app. reflexivity. Qed.

(** A handle holds at most 10 blocks once a stream holds at most 5. *)
Lemma hblk_len : (forall d, (length (dblocks d) <= 5)%nat) -> (forall i, (length (iblocks i) <= 5)%nat) ->
  forall g : G, (length (wslots (Some g)) <= 10)%nat.
Proof.
  intros HD HI g. unfold MUniqA.wslots. rewrite length_map, (hblk_eq dblocks iblocks g). cbn [length]. rewrite !length_app. cbn [length].
  assert (B1 : (length (if (g_size g =? 0)%Z then [] else oblk (b_ptr (g_in g)) ++ oblk (b_ptr (g_out g))) <= 2)%nat).
  { destruct (g_size g =? 0); [cbn; lia|]. rewrite length_app.
    destruct (b_ptr (g_in g)), (b_ptr (g_out g)); cbn; lia. }
  assert (B2 : (length (oblk (option_map fst (g_msg g))) <= 1)%nat) by (destruct (g_msg g) as [[]|]; cbn; lia).
  assert (B3 : (length (zblk dblocks iblocks (s_z (g_strm g))) <= 5)%nat).
  { destruct (s_z (g_strm g)); cbn [zblk]; unfold dblk, iblk; rewrite ?length_map; first [apply HD| apply HI| cbn; lia]. }
  rewrite ?length_app. destruct (g_size g =? 0); lia.
Qed.

(** The message's slot is the handle's. *)
Lemma wslots_msg_in : forall (g : G) p bs, g_msg g = Some (p, bs) -> In (fst (fst p)) (wslots (Some g)).
Proof.
  intros g p bs E. rewrite wslots_eq, E. cbn [option_map oblk map]. right. apply in_or_app. right. right. apply in_or_app. left. left. reflexivity.
Qed.

(** Dropping the message drops its slot. *)
Lemma wslots_drop_msg : forall (g : G) p bs, g_msg g = Some (p, bs) -> List.NoDup (wslots (Some g)) ->
  wslots (Some (set_msg None g)) = remove cptr_eq_dec (fst (fst p)) (wslots (Some g)).
Proof.
  intros g p bs E N. rewrite (wslots_eq (set_msg None g)), (wslots_eq g) in *. rewrite E in N |- *.
  cbn [g_self g_size g_in g_out g_path g_msg g_strm set_msg option_map oblk map] in N |- *.
  set (l1 := fst (fst (g_self g)) :: map fst (if g_size g =? 0 then [] else oblk (b_ptr (g_in g)) ++ oblk (b_ptr (g_out g)))
             ++ [fst (fst (fst (g_path g)))]).
  set (l2 := map fst (zblk dblocks iblocks (s_z (g_strm g)))).
  replace (fst (fst (g_self g)) :: map fst (if g_size g =? 0 then [] else oblk (b_ptr (g_in g)) ++ oblk (b_ptr (g_out g)))
           ++ fst (fst (fst (g_path g))) :: fst (fst p) :: l2) with (l1 ++ fst (fst p) :: l2) in N |- *
    by (unfold l1; cbn [app]; rewrite <- app_assoc; reflexivity).
  rewrite (remove_once l1 l2 _ N). unfold l1. cbn [app]. rewrite <- app_assoc. reflexivity.
Qed.

(** Dropping the message does not lengthen the list. *)
Lemma wslots_msg_none_len : forall g : G, (length (wslots (Some (set_msg None g))) <= length (wslots (Some g)))%nat.
Proof.
  intros g. rewrite !wslots_eq. cbn [g_self g_size g_in g_out g_path g_msg g_strm set_msg option_map oblk map].
  cbn [length]. rewrite !length_app. cbn [length].
  destruct (g_msg g) as [[p bs]|]; cbn [option_map oblk map length]; rewrite ?length_app; cbn [length]; destruct (g_size g =? 0); lia.
Qed.

(** Removing keeps a list free of repeats. *)
Lemma nodup_remove : forall (l : list Malloc.cptr) x, List.NoDup l -> List.NoDup (remove cptr_eq_dec x l).
Proof.
  induction l as [|a l IH]; intros x N; cbn [remove]; [constructor|].
  inversion N as [|? ? Na Nl]; subst.
  destruct (cptr_eq_dec x a); [apply IH; exact Nl|].
  constructor; [| apply IH; exact Nl]. intros Hin. apply Na. exact (proj1 (in_remove cptr_eq_dec l a x Hin)).
Qed.

(** Adding a message adds its slot. *)
Lemma wslots_add_msg : forall (g : G) q bs, g_msg g = None ->
  (forall x, In x (fst (fst q) :: wslots (Some g)) <-> In x (wslots (Some (set_msg (Some (q, bs)) g))))
  /\ length (wslots (Some (set_msg (Some (q, bs)) g))) = length (fst (fst q) :: wslots (Some g)).
Proof.
  intros g q bs E. rewrite (wslots_eq (set_msg (Some (q, bs)) g)), (wslots_eq g). rewrite E.
  cbn [g_self g_size g_in g_out g_path g_msg g_strm set_msg option_map oblk map app].
  split.
  - intros x. cbn [In]. rewrite !in_app_iff. cbn [In]. tauto.
  - cbn [length]. rewrite !length_app. cbn [length]. rewrite ?length_app. cbn [length]. rewrite ?Nat.add_succ_r. reflexivity.
Qed.

(** A free of a live block, at any node relation. *)
Lemma ok_free_w : forall (ns : node -> Model -> resp -> Model -> list event -> Prop) (S : list Malloc.cptr) s0 p,
  warm S (Prog.ps_m (gs_p s0)) -> In (fst (fst p)) S ->
  ospecP ns (fun s _ => s = s0) (g_free (Some p))
    (fun _ s _ => warm (remove cptr_eq_dec (fst (fst p)) S) (Prog.ps_m (gs_p s))
                  /\ gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).
Proof.
  intros ns S s0 p W Hin. destruct (warm_raw_free S (gs_p s0) (fst p) W Hin) as (cs' & Hr & W').
  assert (E0 : g_free (Some p) s0 = Ret (Ok (tt, set_p (Prog.set_m cs' (gs_p s0)) s0))).
  { unfold g_free, lift. cbn -[Prog.raw_free]. rewrite Hr. cbn. reflexivity. }
  split; [| intros s mo ->; rewrite E0; exact I].
  intros s mo tr a s' mo' -> Hp. rewrite E0 in Hp. cbn in Hp. destruct Hp as (E & -> & ->).
  injection E as _ <-. split; [exact W'| split; reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* Steps that leave the model state alone                                    *)
(* ------------------------------------------------------------------------- *)

Variable ns : node -> Model -> resp -> Model -> list event -> Prop.

(** [pspec] plus: [gs_p] is untouched along every Ok path, and every node reached is guarded (MOkPP's [ospecP]). *)
Definition pspecP {A} (m : Monad.M GSt A) (F : A -> Prop) : Prop :=
  forall p0, ospecP ns (fun s _ => gs_p s = p0) m (fun a s _ => F a /\ gs_p s = p0).

Lemma pspecP_pspec : forall {A} (m : Monad.M GSt A) F, pspecP m F -> pspec ns m F.
Proof. intros A m F H s mo tr a s' mo' _ Hp. exact (proj1 (proj1 (H (gs_p s)) s mo tr a s' mo' eq_refl Hp)). Qed.

(** ... and its progress, from any state. *)
Lemma pspecP_prog : forall {A} (m : Monad.M GSt A) F (P : GSt -> Model -> Prop), pspecP m F -> prog ns P m.
Proof. intros A m F P H s mo _. exact (proj2 (H (gs_p s)) s mo eq_refl). Qed.

Lemma pspecP_ret : forall {A} (a : A) (F : A -> Prop), F a -> pspecP (mret a) F.
Proof. intros A a F H p0. apply ospecP_ret. intros s mo E. exact (conj H E). Qed.

Lemma pspecP_unr : forall {A} (F : A -> Prop), pspecP munr F.
Proof. intros A F p0. apply ospecP_unr. Qed.

Lemma pspecP_bind : forall {A B} (m : Monad.M GSt A) (f : A -> Monad.M GSt B) (F1 : A -> Prop) (F : B -> Prop),
  pspecP m F1 -> (forall a, F1 a -> pspecP (f a) F) -> pspecP (mbind m f) F.
Proof.
  intros A B m f F1 F Hm Hf p0. eapply ospecP_bind; [exact (Hm p0)|]. intros a.
  apply ospecP_pointwise. intros s mo [H1 E]. eapply ospecP_pre; [exact (Hf a H1 p0)|]. intros s' mo' [-> _]. exact E.
Qed.

Lemma pspecP_mono : forall {A} (m : Monad.M GSt A) (F F' : A -> Prop), pspecP m F -> (forall a, F a -> F' a) ->
  pspecP m F'.
Proof. intros A m F F' H HF p0. eapply ospecP_post; [exact (H p0)|]. intros a s mo [H1 H2]. exact (conj (HF a H1) H2). Qed.

Lemma pspecP_get_bind : forall {B} (k : GSt -> Monad.M GSt B) (F : B -> Prop),
  (forall s, pspecP (k s) F) -> pspecP (mbind mget k) F.
Proof.
  intros B k F H p0. eapply ospecP_bind; [apply ospecP_get|]. intros s0.
  apply ospecP_pointwise. intros s mo [-> E]. eapply ospecP_pre; [exact (H s p0)|]. intros s' mo' [-> _]. exact E.
Qed.

Lemma pspecP_upd : forall (f : GSt -> GSt) (F : unit -> Prop), (forall s, gs_p (f s) = gs_p s) -> F tt ->
  pspecP (mupd f) F.
Proof. intros f F Hf H p0. apply ospecP_upd. intros s mo E. split; [exact H| rewrite Hf; exact E]. Qed.

Lemma pspecP_put : forall (s1 : GSt) (F : unit -> Prop) p0, gs_p s1 = p0 -> F tt ->
  ospecP ns (fun s _ => gs_p s = p0) (mput s1) (fun a s _ => F a /\ gs_p s = p0).
Proof. intros s1 F p0 E H. apply ospecP_put. intros s mo _. exact (conj H E). Qed.

(** A node: guarded (GzSt's file actions test [fd_rangeb] before theirs; [gnode_tac] reads the test off the
    action's branch hypotheses, [whence_tac] a whence of gzio's). *)
Lemma pspecP_sys : forall {A} (n : node) (dec : resp -> option A) (F : A -> Prop), gnodeb n = true ->
  (forall rsp a, dec rsp = Some a -> F a) -> pspecP (msys n dec) F.
Proof.
  intros A n dec F Hg H p0. apply ospecP_sys; [exact Hg|]. intros s mo rsp mo' evs a E _ Ha. exact (conj (H rsp a Ha) E).
Qed.

Lemma pspecP_pick : forall (n : Z) (F : list Z -> Prop), (forall bs, F (fit n bs)) -> pspecP (mpick n) F.
Proof. intros n F H p0. apply ospecP_pick. intros s mo bs E. exact (conj (H bs) E). Qed.

Lemma pspecP_true_pick : forall n, pspecP (mpick n) (fun _ => True).
Proof. intros n. apply pspecP_pick. intros; exact I. Qed.

Lemma pspecP_fresh : forall p n, pspecP (g_fresh p n) (fun _ => True).
Proof. intros p n. unfold g_fresh. eapply pspecP_bind; [apply pspecP_true_pick|]. intros bs _. apply pspecP_ret. exact I. Qed.

(* ------------------------------------------------------------------------- *)
(* The thread: the warm heap at the handle, with msg_ok and zok              *)
(* ------------------------------------------------------------------------- *)

(** What the thread carries with the warm heap: [msg_ok] (gz_error frees the old message unless the state is
    Z_MEM_ERROR) and [zok] (a handle with no buffers has no stream state, so gz_look's allocation adds them all). *)
Definition mok (f : option G) : Prop := match f with Some g => msg_ok g | None => True end.
Definition zok (f : option G) : Prop :=
  match f with Some g => g_size g = 0 -> s_z (g_strm g) = ZNone | None => True end.
Definition hw (f : option G) (s : GSt) : Prop := wh f s /\ mok f /\ zok f.

(** [f'] has [f]'s blocks and keeps its [mok] and [zok] (a field update that allocates and frees nothing). *)
Definition hle (f f' : option G) : Prop := wslots f' = wslots f /\ (mok f -> mok f') /\ (zok f -> zok f').

Lemma hle_refl : forall f, hle f f.
Proof. intros f. split; [reflexivity| split; intros H; exact H]. Qed.

(** From [same_blk], field by field (a conversion of the whole slot list can be too much for unification). *)
Lemma hle_of_same : forall g g' : G, same_blk dblocks iblocks g g' -> (msg_ok g -> msg_ok g') ->
  ((g_size g = 0 -> s_z (g_strm g) = ZNone) -> g_size g' = 0 -> s_z (g_strm g') = ZNone) -> hle (Some g) (Some g').
Proof. intros g g' H M Zk. split; [exact (wslots_same g g' H)| split; [exact M| exact Zk]]. Qed.

Lemma hle_trans : forall f1 f2 f3, hle f1 f2 -> hle f2 f3 -> hle f1 f3.
Proof. intros f1 f2 f3 (E1 & M1 & Z1) (E2 & M2 & Z2). split; [congruence| split; auto]. Qed.

Lemma hw_hle : forall f f' s s', hle f f' -> gs_p s' = gs_p s -> hw f s -> hw f' s'.
Proof.
  intros f f' s s' (E & M & Zk) Ep ((Wm & N) & Hm & Hz). split; [| split; auto].
  unfold MUniqA.wh. rewrite E, Ep. split; assumption.
Qed.

(** Every Ok path from a state warm at [f] ends in [F] and a state warm at [HD] of its result. *)
Definition hspec {A} (HD : A -> option G) (f : option G) (m : Monad.M GSt A) (F : A -> Prop) : Prop :=
  ospecP ns (fun s _ => hw f s) m (fun r s _ => F r /\ hw (HD r) s).

Lemma hspec_ret : forall {A} (HD : A -> option G) f (a : A) (F : A -> Prop), F a -> hle f (HD a) ->
  hspec HD f (mret a) F.
Proof. intros A HD f a F H L. apply ospecP_ret. intros s mo HW. exact (conj H (hw_hle f (HD a) s s L eq_refl HW)). Qed.

Lemma hspec_unr : forall {A} (HD : A -> option G) f (F : A -> Prop), hspec HD f munr F.
Proof. intros. apply ospecP_unr. Qed.

Lemma hspec_bind : forall {A B} (HD1 : A -> option G) (HD : B -> option G) f (m : Monad.M GSt A)
  (k : A -> Monad.M GSt B) (F1 : A -> Prop) (F : B -> Prop),
  hspec HD1 f m F1 -> (forall a, F1 a -> hspec HD (HD1 a) (k a) F) -> hspec HD f (mbind m k) F.
Proof.
  intros A B HD1 HD f m k F1 F Hm Hk. eapply ospecP_bind; [exact Hm|]. intros a.
  apply ospecP_pointwise. intros s mo [H1 HW]. eapply ospecP_pre; [exact (Hk a H1)|]. intros s' mo' [-> _]. exact HW.
Qed.

Lemma hspec_mono : forall {A} (HD : A -> option G) f m (F F' : A -> Prop), hspec HD f m F ->
  (forall a, F a -> F' a) -> hspec HD f m F'.
Proof. intros A HD f m F F' H HF. eapply ospecP_post; [exact H|]. intros a s mo [H1 H2]. exact (conj (HF a H1) H2). Qed.

(** A step that leaves [gs_p] alone and returns a handle with [f]'s blocks. *)
Lemma hspec_P : forall {A} (HD : A -> option G) f m (F : A -> Prop), pspecP m (fun a => F a /\ hle f (HD a)) ->
  hspec HD f m F.
Proof.
  intros A HD f m F H. split; [| exact (pspecP_prog m _ _ H)].
  intros s mo tr a s' mo' HW Hp. destruct (proj1 (H (gs_p s)) s mo tr a s' mo' eq_refl Hp) as ((Ha & L) & Ep).
  exact (conj Ha (hw_hle f (HD a) s s' L Ep HW)).
Qed.

(** A start handle with the same blocks. *)
Lemma hspec_hle : forall {A} (HD : A -> option G) f f' m (F : A -> Prop), hle f f' -> hspec HD f' m F ->
  hspec HD f m F.
Proof. intros A HD f f' m F L H. eapply ospecP_pre; [exact H|]. intros s mo HW. exact (hw_hle f f' s s L eq_refl HW). Qed.

Lemma hspec_get_bind : forall {B} (HD : B -> option G) f (k : GSt -> Monad.M GSt B) (F : B -> Prop),
  (forall s, hspec HD f (k s) F) -> hspec HD f (mbind mget k) F.
Proof.
  intros B HD f k F H. eapply ospecP_bind; [apply ospecP_get|]. intros s0.
  apply ospecP_pointwise. intros s mo [-> HW]. eapply ospecP_pre; [exact (H s)|]. intros s' mo' [-> _]. exact HW.
Qed.

(** gptr form (GzMW/MWarmP's [warm_u_malloc_wP], with the fresh slot) gives MUniqA's [u_malloc_w]. *)
Lemma u_malloc_w_of_gz :
  (forall (R : list gptr) s0 n, warm_gz R s0 -> Z.of_nat (length R) < WARM_L -> 1 <= n <= WARM_N ->
     ospecP ns (fun s _ => s = s0) (g_malloc n)
       (fun r s _ => exists p, r = Some p /\ ~ In (fst (fst p)) (map (fun q => fst (fst q)) R) /\ warm_gz (p :: R) s)) ->
  u_malloc_w ns.
Proof.
  intros H S s0 n W0 HL Hn.
  set (R := map (fun c : Malloc.cptr => ((c, 0), 0)) S).
  assert (ER : map (fun q : gptr => fst (fst q)) R = S) by (unfold R; rewrite map_map; cbn; apply map_id).
  eapply ospecP_post; [apply (H R s0 n)|].
  - unfold warm_gz. rewrite ER. exact W0.
  - unfold R. rewrite length_map. exact HL.
  - exact Hn.
  - intros r s mo (p & -> & Hni & Wp). exists p. split; [reflexivity|]. rewrite ER in Hni. split; [exact Hni|].
    unfold warm_gz in Wp. cbn [map] in Wp. rewrite ER in Wp. exact Wp.
Qed.

(** So MUniqA's [u_malloc_w] holds at every node relation (GzMW/MWarmU, and MWarmP). *)
Lemma u_malloc_w_all : u_malloc_w ns.
Proof. exact (u_malloc_w_of_gz (warm_u_malloc_wP ns)). Qed.

(* ------------------------------------------------------------------------- *)
(* gz_error with the warm heap                                               *)
(* ------------------------------------------------------------------------- *)

Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).

Hypothesis U_MALLOC_W : u_malloc_w ns.

Local Ltac gzr := cbn [gbind gret gunr gzops gmalloc gfree gfresh gsys_read gsys_lseek gi_init2 gi_end gstrerror] in *.

(** gz_error: the control fields as MUniqA's [u_error] says, the stream kept, [msg_ok] again, and the warm heap at the
    new handle (a message of at most [WARM_N] bytes). *)
Lemma ok_error_w : forall (g : G) e msg, msg_ok g -> (length (wslots (Some g)) <= 10)%nat ->
  (forall m, msg = Some m -> 1 <= zlen (snd (g_path g)) + zlen m + 3 <= WARM_N) ->
  ospecP ns (fun s _ => wh (Some g) s) (gz_error gops g e msg)
    (fun g' s _ => (alpha g' = u_error e (alpha g) /\ g_strm g' = g_strm g /\ msg_ok g') /\ wh (Some g') s).
Proof.
  intros g e msg Hok Hlen Hm. unfold gz_error. gzr.
  eapply ospecP_bind with
    (Q1 := fun g1 s _ => (alpha g1 = alpha g /\ g_strm g1 = g_strm g /\ g_path g1 = g_path g /\ g_msg g1 = None
                          /\ same_blk dblocks iblocks (set_msg None g) g1)
                         /\ wh (Some g1) s).
  - destruct (g_msg g) as [[p bs]|] eqn:Em.
    + destruct (Z.eqb_spec (g_err g) Z_MEM_ERROR) as [Ee|Ee].
      { exfalso. rewrite (Hok Ee) in Em. discriminate Em. }
      cbn [negb]. apply ospecP_pointwise. intros s mo [W N].
      eapply ospecP_bind;
        [eapply ospecP_pre; [exact (ok_free_w ns (wslots (Some g)) s p W (wslots_msg_in g p bs Em))| intros s' mo' [-> _]; reflexivity]|].
      intros u. apply ospecP_pointwise. intros s1 mo1 (W1 & _ & _). apply ospecP_ret. intros s2 mo2 [-> ->].
      split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| apply same_blk_refl]]]]|].
      unfold MUniqA.wh. rewrite (wslots_drop_msg g p bs Em N). split; [exact W1|].
      apply nodup_remove; exact N.
    + apply ospecP_ret. intros s mo H. split; [| exact H].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Em|].
      repeat split; cbn [set_msg g_msg]; rewrite ?Em; reflexivity.
  - intros g1. apply ospecP_pointwise. intros s1 mo1 ((A1 & S1 & P1 & M1 & B1) & W1). cbv zeta.
    (* 1.4 (O5): a fatal error no longer clears x.have *)
    set (g2 := g1).
    assert (B2 : same_blk dblocks iblocks g1 (set_err e g2)) by (unfold g2; repeat split; reflexivity).
    assert (Eg : alpha (set_err e g2) = u_error e (alpha g)) by (unfold u_error, g2; rewrite <- A1; reflexivity).
    assert (Es : g_strm (set_err e g2) = g_strm g) by (unfold g2; exact S1).
    assert (Ep : g_path (set_err e g2) = g_path g) by (unfold g2; exact P1).
    assert (Mn : g_msg (set_err e g2) = None) by (unfold g2; exact M1).
    assert (W2 : wh (Some (set_err e g2)) s1) by exact (wh_same g1 _ s1 s1 B2 eq_refl W1).
    destruct msg as [m|].
    2:{ apply ospecP_ret. intros s mo [-> ->]. split; [split; [exact Eg| split; [exact Es| intros _; exact Mn]]| exact W2]. }
    destruct (Z.eqb_spec e Z_MEM_ERROR) as [Emem|Emem].
    { apply ospecP_ret. intros s mo [-> ->]. split; [split; [exact Eg| split; [exact Es| intros _; exact Mn]]| exact W2]. }
    destruct W2 as [W2 N2].
    assert (L2 : Z.of_nat (length (wslots (Some (set_err e g2)))) < WARM_L).
    { rewrite (wslots_same g1 _ B2), (wslots_same _ _ B1). pose proof (wslots_msg_none_len g) as LL.
      unfold WARM_L. lia. }
    eapply ospecP_bind.
    { eapply ospecP_pre; [apply (U_MALLOC_W (wslots (Some (set_err e g2))) s1); [exact W2| exact L2|]|].
      - rewrite Ep. exact (Hm m eq_refl).
      - intros s mo [-> ->]. reflexivity. }
    intros r. apply ospecP_pointwise. intros s3 mo3 (q & -> & Fr & W3). cbv iota.
    apply ospecP_ret. intros s mo [-> ->]. split.
    + split; [exact Eg| split; [exact Es|]]. intros Ee. exfalso. apply Emem. exact Ee.
    + destruct (wslots_add_msg (set_err e g2) q (snd (g_path (set_err e g2)) ++ [58; 32] ++ m) Mn) as [Mem Len].
      apply (wh_of _ (fst (fst q) :: wslots (Some (set_err e g2)))); [exact W3| | exact Mem| exact Len].
      constructor; [exact Fr| exact N2].
Qed.

(** A stream holds at most 5 blocks (so a handle at most 10: [hblk_len]). *)
Hypothesis DB_LEN : forall d, (length (dblocks d) <= 5)%nat.
Hypothesis IB_LEN : forall i, (length (iblocks i) <= 5)%nat.

(** gz_error in the thread. *)
Lemma ok_error_h : forall (g : G) e msg,
  (forall m, msg = Some m -> 1 <= zlen (snd (g_path g)) + zlen m + 3 <= WARM_N) ->
  hspec (fun g' => Some g') (Some g) (gz_error gops g e msg)
    (fun g' => alpha g' = u_error e (alpha g) /\ g_strm g' = g_strm g).
Proof.
  intros g e msg Hm. split.
  2:{ intros s mo ((Wh & N) & Hok & Hz).
      exact (proj2 (ok_error_w g e msg Hok (hblk_len DB_LEN IB_LEN g) Hm) s mo (conj Wh N)). }
  intros s mo tr g' s' mo' ((Wh & N) & Hok & Hz) Hp.
  destruct (proj1 (ok_error_w g e msg Hok (hblk_len DB_LEN IB_LEN g) Hm) s mo tr g' s' mo' (conj Wh N) Hp)
    as ((A' & S' & M') & W').
  split; [exact (conj A' S')|]. split; [exact W'|]. split; [exact M'|].
  assert (Es : g_size g' = g_size g).
  { change (g_size g') with (c_size (alpha g')). rewrite A'. unfold u_error. reflexivity. }
  cbn [zok]. rewrite Es, S'. exact Hz.
Qed.

(** The same from a start handle with [g]'s blocks. *)
Lemma ok_error_hl : forall f (g : G) e msg, hle f (Some g) ->
  (forall m, msg = Some m -> 1 <= zlen (snd (g_path g)) + zlen m + 3 <= WARM_N) ->
  hspec (fun g' => Some g') f (gz_error gops g e msg)
    (fun g' => alpha g' = u_error e (alpha g) /\ g_strm g' = g_strm g).
Proof. intros f g e msg L Hm. exact (hspec_hle _ f (Some g) _ _ L (ok_error_h g e msg Hm)). Qed.

End W.
