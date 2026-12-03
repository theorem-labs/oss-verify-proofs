(*                        (             ,           's ONE-HOME                 ; api r2         , ASan pin         ,
   lps         ): D17b/DUA/Tr2/Sp/LibRepZiA.v = the ONE home in r2 of the nine zt-list / ztinv lemmas that LuSyncA and
   A_refileIP use: zi_hd_update_ids, zi_hd_update_ids_in, zi_hd_lookup_other, zi_ib_update_in, zi_ib_update_keys_in,
   zi_ib_update_keys_inv, ztinv_ibuf_put, zi_hd_lookup_same, ztinv_head_put, plus the two LibRepU helpers their proofs
   call (the Ltac zi_unfold and the lemma zi_view_head).     restatements: same names, same statements, same proofs, in
   the same order. 11-15 home:         D17b/DslSpec/LibRepU.v l.295-302 (the helpers) and l.375-517 (the nine lemmas;
   0 replay lines). Imports placed       texts only: DslZlib, DU ZtInvU, DU Zi ZiHdKept, with DState for the D-state
   record and Malloc ProgDeps for bptr, as LibRepU's DS abbreviation names them. One proof word differs: in
   ztinv_head_put's DEF_HDRP goal the sentence after `unfold ZtInvU.def_hdr_ok` is `cbn [zt_heads zt_set_heads]`
   (11-15: `cbn [zt_heads]`), since under r2's folded def_hdr_ok the earlier cbn leaves zt_set_heads unreduced. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.   (* bptr *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState.   (* LAST: dstate, d_h, d_t, sd_t *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

(** the unfolding every ztinv lemma below works under *)
Ltac zi_unfold := unfold ZtInvU.ztinv, ZtInvU.HDR_IDS_FRESH, ZtInvU.IBUF_IDS, ZtInvU.DEF_GZHEAD_NUL, ZtInvU.INF_HEAD_IDS,
  ZtInvU.IHDR_VIEW, ZtInvU.INF_HEAD_FIT, ZtInvU.DEF_GZHEAD_XLEN, ZtInvU.HEAD_ROLES, ZtInvU.INF_CAR, ZtInvU.WIN_BYTES, ZtInvU.DEF_HDRP in *.
(** a view key is a header id (IBUF_IDS), and no header id is 0 (HDR_IDS_FRESH) *)
Lemma zi_view_head : forall (t : zt), (forall id b, In (id, b) (zt_ibufs t) -> In id (map fst (zt_heads t))) ->
  forall x, In x (map fst (zt_ibufs t)) -> In x (map fst (zt_heads t)).
Proof. intros t IB x Hx. apply in_map_iff in Hx. destruct Hx as ([k v] & Ek & Hk). cbn [fst] in Ek. subst k. exact (IB x v Hk). Qed.

(** a new header (zt_new_head: id = the next id, appended by hd_update) keeps ztinv: the old ids stay below the new one *)
Lemma zi_hd_update_ids : forall l id h x, In x (map fst (hd_update l id h)) -> x = id \/ In x (map fst l).
Proof.
  induction l as [|[i g] l IH]; intros id h x H; cbn [hd_update map fst In] in *.
  - destruct H as [<-|[]]; left; reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; cbn [map fst In] in H.
    + destruct H as [<-|H]; [left; reflexivity| right; right; exact H].
    + destruct H as [<-|H]; [right; left; reflexivity|]. destruct (IH id h x H) as [E|E]; [left; exact E| right; right; exact E].
Qed.
Lemma zi_hd_update_ids_in : forall l id h x, In x (map fst l) -> In x (map fst (hd_update l id h)).
Proof.
  induction l as [|[i g] l IH]; intros id h x H; cbn [hd_update map fst In] in *; [destruct H|].
  destruct (Z.eqb_spec i id) as [->|NE]; cbn [map fst In]; destruct H as [E|H]; auto.
Qed.
Lemma zi_hd_lookup_other : forall l id h x, x <> id -> hd_lookup (hd_update l id h) x = hd_lookup l x.
Proof.
  induction l as [|[i g] l IH]; intros id h x NE; cbn [hd_update hd_lookup].
  - destruct (Z.eqb_spec id x) as [E|_]; [congruence| reflexivity].
  - destruct (Z.eqb_spec i id) as [->|NE2]; cbn [hd_lookup].
    + destruct (Z.eqb_spec id x) as [E|_]; [congruence| reflexivity].
    + destruct (Z.eqb_spec i x); [reflexivity| apply IH; exact NE].
Qed.
(** a driver view filed for a known header (ib_put) keeps ztinv *)
Lemma zi_ib_update_in : forall l id b k v, In (k, v) (ib_update l id b) -> (k = id /\ v = b) \/ In (k, v) l.
Proof.
  induction l as [|[i x] l IH]; intros id b k v H; cbn [ib_update In] in *.
  - destruct H as [E|[]]. injection E as -> ->. left. split; reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; cbn [In] in H.
    + destruct H as [E|H]; [injection E as -> ->; left; split; reflexivity| right; right; exact H].
    + destruct H as [E|H]; [right; left; exact E|]. destruct (IH id b k v H) as [E|E]; [left; exact E| right; right; exact E].
Qed.
Lemma zi_ib_update_keys_in : forall l id b x, In x (map fst l) -> In x (map fst (ib_update l id b)).
Proof.
  induction l as [|[i y] l IH]; intros id b x H; cbn [ib_update map fst In] in *; [destruct H|].
  destruct (Z.eqb_spec i id) as [->|NE]; cbn [map fst In]; destruct H as [E|H]; auto.
Qed.
Lemma zi_ib_update_keys_inv : forall l id b x, In x (map fst (ib_update l id b)) -> x = id \/ In x (map fst l).
Proof.
  intros l id b x Hx. apply in_map_iff in Hx. destruct Hx as ([k v] & Ek & Hk). cbn [fst] in Ek. subst k.
  destruct (zi_ib_update_in _ _ _ _ _ Hk) as [(-> & _)|Hk']; [left; reflexivity| right; apply in_map_iff; exists (x, v); split; [reflexivity| exact Hk']].
Qed.
(** a view filed for a known header that no deflate stream names (op_inf_header: a fresh id) keeps ztinv *)
Lemma ztinv_ibuf_put : forall (d : DS) id b, ZtInvU.ztinv d -> In id (map fst (zt_heads (d_t d))) ->
  (forall e z ds, In e (d_h d) -> h_p e = Some (ZO_def z ds) -> ds_gzhead ds <> id) ->
  ZtInvU.ztinv (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b))).
Proof.
  intros d id b (HF & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB) Hid ND. zi_unfold.
  cbn [sd_t d_t d_h zt_set_ibufs zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [exact HF|]. split.
  - intros k v Hk. destruct (zi_ib_update_in _ _ _ _ _ Hk) as [(-> & _)|Hk']; [exact Hid| exact (IB k v Hk')].
  - split; [exact DG|]. split; [exact IH|]. split; [intros Hn; apply zi_ib_update_keys_in; exact (IV Hn)|].
    split; [exact FT|]. split; [exact XL|]. split; [split| split; [| exact WB]].
    + intros e z ds Hin Hp C. destruct (zi_ib_update_keys_inv _ _ _ _ C) as [E|C']; [exact (ND e z ds Hin Hp E)| exact (RD e z ds Hin Hp C')].
    + intros e z st Hin Hp. destruct (RI e z st Hin Hp) as [G0|Gv]; [left; exact G0| right; apply zi_ib_update_keys_in; exact Gv].
    + exact IC.   (* revision 4: the slots are untouched *)
Qed.
Lemma zi_hd_lookup_same : forall l id g, hd_lookup (hd_update l id g) id = g.
Proof.
  induction l as [|[i x] l IH]; intros id g; cbn [hd_update hd_lookup].
  - rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; cbn [hd_lookup]; [rewrite Z.eqb_refl; reflexivity|].
    destruct (Z.eqb_spec i id) as [E|_]; [congruence| apply IH].
Qed.
(** an inflate head rewritten in place (inflateGetHeader's record, inflate's write-back) keeps ztinv when the new record
    still fits its caps: the id has a view, so no deflate stream names it (HEAD_ROLES) *)
Lemma ztinv_head_put : forall (d : DS) id g, ZtInvU.ztinv d -> In id (map fst (zt_ibufs (d_t d))) -> ZiHdKept.hfit g ->
  ZtInvU.ztinv (sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id g))).
Proof.
  intros d id g ((HF & N1) & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB & DH) Hv FG.
  pose proof (zi_view_head _ IB id Hv) as Hid.
  assert (KEYS : forall x, In x (map fst (hd_update (zt_heads (d_t d)) id g)) <-> In x (map fst (zt_heads (d_t d)))).
  { intros x; split; [intros Hx; destruct (zi_hd_update_ids _ _ _ _ Hx) as [->|H]; [exact Hid| exact H]| apply zi_hd_update_ids_in]. }
  assert (NDF : forall e z ds, In e (d_h d) -> h_p e = Some (ZO_def z ds) -> ds_gzhead ds <> id).
  { intros e z ds Hin Hp E. apply (RD e z ds Hin Hp). rewrite E. exact Hv. }
  zi_unfold.
  cbn [sd_t d_t d_h zt_set_heads zt_heads zt_ibufs zt_ihdr zt_next_hid].
  split; [split; [| exact N1]|].
  { apply Forall_forall. intros e He. assert (Hx : In (fst e) (map fst (hd_update (zt_heads (d_t d)) id g))) by (apply in_map; exact He).
    apply KEYS in Hx. apply in_map_iff in Hx. destruct Hx as (e' & Ee & He'). rewrite <- Ee. exact (proj1 (Forall_forall _ _) HF e' He'). }
  split; [intros k v Hk; apply KEYS; exact (IB k v Hk)|].
  split; [| split; [| split; [exact IV| split; [| split; [| split; [split; [exact RD| exact RI]| split; [exact IC| split; [exact WB|]]]]]]]].
  5: { (* revision 7: the rewritten id has a view, so it is no deflate stream's gzhead (HEAD_ROLES) *)
       intros e z ds Hin Hp. pose proof (DH e z ds Hin Hp) as D.
       unfold ZtInvU.def_hdr_ok in *. cbn [zt_heads zt_set_heads]. rewrite zi_hd_lookup_other by exact (NDF e z ds Hin Hp). exact D. }
  - intros e z ds Hin Hp. destruct (DG e z ds Hin Hp) as [G0|[Gin GN]]; [left; exact G0| right].
    split; [apply KEYS; exact Gin|]. rewrite zi_hd_lookup_other by exact (NDF e z ds Hin Hp). exact GN.
  - intros e z st Hin Hp. destruct (IH e z st Hin Hp) as [G0|Gin]; [left; exact G0| right; apply KEYS; exact Gin].
  - intros e z st Hin Hp NZ. destruct (Z.eq_dec (is_head st) id) as [E|NE].
    + rewrite E, zi_hd_lookup_same. exact FG.
    + rewrite zi_hd_lookup_other by exact NE. exact (FT e z st Hin Hp NZ).
  - intros e z ds Hin Hp NZ. rewrite zi_hd_lookup_other by exact (NDF e z ds Hin Hp). exact (XL e z ds Hin Hp NZ).
Qed.
