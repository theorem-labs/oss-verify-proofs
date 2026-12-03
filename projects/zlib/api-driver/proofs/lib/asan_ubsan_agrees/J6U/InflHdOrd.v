(* F3 (          , 10-30): the header loop's mode order, on the model only (image-free; for J6U and J6P). Inside one
   inflate call a header buffer is never written in one step and cleared in a later one:
   - hdph: HEAD 0 .. HCRC 8, every other mode 9;
   - a step that goes on (HRun) from FLAGS .. HCRC ends at phase >= 8: the header arms fall through to HCRC, which
     ends at TYPE, and go_bad ends at BAD (HOUT / HPK); from HEAD it ends at phase >= 1 with the three buffer fields
     unchanged; from any other mode at phase 9 (InflateTot's BP on the block modes; DICTID / DICT go on into TYPE;
     MEM / SYNC return);
   - a step from past a field's clearing arm (EXLEN for extra, NAME for name, COMMENT for comment) keeps the field.
   HORD g0 x: each field is the entry's, or cleared, or the run is past its clearing arm. HORD_step keeps it, and
   clear_entry says: a step that clears a field finds it equal to the entry's. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms GzHeader InflateHead InflateTot.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition hdph (m : Z) : Z :=
  if m =? HEAD then 0 else if m =? FLAGS then 1 else if m =? TIME then 2 else if m =? OS then 3
  else if m =? EXLEN then 4 else if m =? EXTRA then 5 else if m =? NAME then 6 else if m =? COMMENT then 7
  else if m =? HCRC then 8 else 9.

Definition hdmode (x : hw) : Z := is_mode (w_s (fst x)).
Definition hdres_x {A} (r : hres A) : hw := match r with HRun _ x => x | HLeave x => x | HRet _ x => x end.

Lemma blk_hdph : forall m, blk_mode m = true -> hdph m = 9.
Proof.
  intros m H. unfold hdph.
  repeat match goal with |- context [if m =? ?X then _ else _] =>
    let E := fresh "E" in destruct (m =? X) eqn:E; [apply Z.eqb_eq in E; subst m; vm_compute in H; discriminate H |] end.
  reflexivity.
Qed.

(* ---- plain actions that keep the mode ---- *)
Definition AMK {A} (m : AM A) : Prop :=
  forall w, match m w with ARun _ w' => is_mode (w_s w') = is_mode (w_s w) | _ => True end.

Lemma AMK_bind : forall {A B} (m : AM A) (f : A -> AM B), AMK m -> (forall a, AMK (f a)) -> AMK (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w).
  destruct (m w) as [a w'|w'|rc w']; [| exact I | exact I].
  specialize (Hf a w'). destruct (f a w'); [congruence | exact I | exact I].
Qed.
Lemma AMK_if : forall {A} (b : bool) (m1 m2 : AM A), AMK m1 -> AMK m2 -> AMK (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma AMK_ret : forall {A} (a : A), AMK (aret a). Proof. intros A a w. exact eq_refl. Qed.
Lemma AMK_gr : forall {A} (f : iregs -> A), AMK (gr f). Proof. intros A f w. exact eq_refl. Qed.
Lemma AMK_ur : forall f, AMK (ur f). Proof. intros f w. exact eq_refl. Qed.
Lemma AMK_uc : forall f, AMK (uc f). Proof. intros f w. exact eq_refl. Qed.
Lemma AMK_us : forall f, (forall s, is_mode (f s) = is_mode s) -> AMK (us f).
Proof. intros f E w. exact (E (w_s w)). Qed.
Lemma AMK_PULLBYTE : AMK PULLBYTE.
Proof. intros w. unfold PULLBYTE. cbv zeta. destruct (ir_have (w_r w) =? 0); [exact I | exact eq_refl]. Qed.
Lemma AMK_NEEDBITS_k : forall k n, AMK (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply AMK_ret|].
  apply AMK_bind; [apply AMK_gr| intros b]. apply AMK_if; [apply AMK_bind; [apply AMK_PULLBYTE| intros _; apply IH]| apply AMK_ret].
Qed.
Lemma AMK_NEEDBITS : forall n, AMK (NEEDBITS n). Proof. intros n. apply AMK_NEEDBITS_k. Qed.
Lemma AMK_HOLD : AMK HOLD. Proof. apply AMK_gr. Qed.
Lemma AMK_BITS : forall n, AMK (BITS n). Proof. intros n. apply AMK_gr. Qed.
Lemma AMK_INITBITS : AMK INITBITS. Proof. apply AMK_ur. Qed.
Lemma AMK_DROPBITS : forall n, AMK (DROPBITS n). Proof. intros n. apply AMK_ur. Qed.
Lemma AMK_crc_input : forall n, AMK (crc_input n). Proof. intros n w. exact eq_refl. Qed.
Lemma AMK_CRC2 : forall v, AMK (CRC2 v). Proof. intros v. apply AMK_us. intros s. exact eq_refl. Qed.
Lemma AMK_CRC4 : forall v, AMK (CRC4 v). Proof. intros v. apply AMK_us. intros s. exact eq_refl. Qed.
Lemma AMK_set_adler_check : forall v, AMK (set_adler_check v).
Proof. intros v. apply AMK_bind; [apply AMK_us; intros s; exact eq_refl | intros _; apply AMK_uc]. Qed.
Lemma AMK_aux : forall iv f, (forall s, is_mode (f s) = is_mode s) -> AMK (aux iv f).
Proof. intros iv f E. unfold aux. destruct (iv_aux iv); [apply AMK_us; exact E | apply AMK_ret]. Qed.

Ltac amk_t :=
  repeat first [ apply AMK_NEEDBITS | apply AMK_HOLD | apply AMK_BITS | apply AMK_INITBITS | apply AMK_DROPBITS
               | apply AMK_crc_input | apply AMK_CRC2 | apply AMK_CRC4 | apply AMK_set_adler_check
               | (apply AMK_aux; intros; exact eq_refl) | (apply AMK_us; intros; exact eq_refl)
               | apply AMK_ur | apply AMK_uc | apply AMK_gr | apply AMK_ret | apply AMK_bind | apply AMK_if | intros ].

(* ---- header actions: the phase stays at or above k (HPK), or a step ends at or above k (HOUT) ---- *)
Definition HPK (k : Z) {A} (m : AMH A) : Prop :=
  forall x, k <= hdph (hdmode x) -> match m x with HRun _ x' => k <= hdph (hdmode x') | _ => True end.
Definition HOUT (k : Z) {A} (m : AMH A) : Prop :=
  forall x, match m x with HRun _ x' => k <= hdph (hdmode x') | _ => True end.

Lemma HPK_bind : forall k {A B} (m : AMH A) (f : A -> AMH B), HPK k m -> (forall a, HPK k (f a)) -> HPK k (hbind m f).
Proof.
  intros k A B m f Hm Hf x P. unfold hbind. specialize (Hm x P).
  destruct (m x) as [a x'|x'|rc x']; [exact (Hf a x' Hm) | exact I | exact I].
Qed.
Lemma HPK_if : forall k {A} (b : bool) (m1 m2 : AMH A), HPK k m1 -> HPK k m2 -> HPK k (if b then m1 else m2).
Proof. intros k A [|] m1 m2 H1 H2; assumption. Qed.
Lemma HPK_ret : forall k {A} (a : A), HPK k (hret a). Proof. intros k A a x P. exact P. Qed.
Lemma HPK_leave : forall k {A}, HPK k (@hleave A). Proof. intros k A x P. exact I. Qed.
Lemma HPK_hgs : forall k {A} (f : inflate_state -> A), HPK k (hgs f). Proof. intros k A f x P. exact P. Qed.
Lemma HPK_hgr : forall k {A} (f : iregs -> A), HPK k (hgr f). Proof. intros k A f x P. exact P. Qed.
Lemma HPK_hgw : forall k, HPK k hgw. Proof. intros k x P. exact P. Qed.
Lemma HPK_hgh : forall k, HPK k hgh. Proof. intros k x P. exact P. Qed.
Lemma HPK_head_upd : forall k f, HPK k (head_upd f).
Proof. intros k f [w h] P. unfold head_upd; cbv beta iota. destruct (is_head (w_s w) =? 0); exact P. Qed.
Lemma HPK_lift : forall k {A} (m : AM A), AMK m -> HPK k (hlift m).
Proof.
  intros k A m Hm [w h] P. unfold hlift; cbv beta iota. specialize (Hm w).
  destruct (m w) as [a w'|w'|rc w']; [| exact I | exact I]. unfold hdmode in *. cbn [fst] in *. rewrite Hm. exact P.
Qed.
Lemma HPK_hus : forall k f, (forall s, is_mode (f s) = is_mode s) -> HPK k (hus f).
Proof. intros k f E. apply HPK_lift, AMK_us, E. Qed.
Lemma HPK_hur : forall k f, HPK k (hur f). Proof. intros k f. apply HPK_lift, AMK_ur. Qed.
Lemma HPK_set_mode : forall k M, k <= hdph M -> HPK k (hlift (set_mode M)).
Proof. intros k M HM [w h] P. exact HM. Qed.
Lemma HPK_go_bad : forall k msg, k <= 9 -> HPK k (hlift (go_bad msg)).
Proof. intros k msg Hk [w h] P. exact Hk. Qed.

Lemma HOUT_bind : forall k {A B} (m : AMH A) (f : A -> AMH B), (forall a, HOUT k (f a)) -> HOUT k (hbind m f).
Proof. intros k A B m f Hf x. unfold hbind. destruct (m x) as [a x'|x'|rc x']; [exact (Hf a x') | exact I | exact I]. Qed.
Lemma HOUT_if : forall k {A} (b : bool) (m1 m2 : AMH A), HOUT k m1 -> HOUT k m2 -> HOUT k (if b then m1 else m2).
Proof. intros k A [|] m1 m2 H1 H2; assumption. Qed.
Lemma HOUT_leave : forall k {A}, HOUT k (@hleave A). Proof. intros k A x. exact I. Qed.
Lemma HOUT_go_bad : forall k msg, k <= 9 -> HOUT k (hlift (go_bad msg)). Proof. intros k msg Hk [w h]. exact Hk. Qed.
Lemma HOUT_set_mode : forall k M, k <= hdph M -> HOUT k (hlift (set_mode M)). Proof. intros k M HM [w h]. exact HM. Qed.
Lemma HOUT_then : forall k {A} M (m : AMH A), k <= hdph M -> HPK k m -> HOUT k (hbind (hlift (set_mode M)) (fun _ => m)).
Proof. intros k A M m HM Hm [w h]. exact (Hm (wset_s w (iset_mode (w_s w) M), h) HM). Qed.

Ltac ph_t := first [ (match goal with |- _ /\ _ => split; ph_t end)
                   | (match goal with |- _ <= hdph (if ?c then _ else _) => destruct c; ph_t end)
                   | (vm_compute; intro; discriminate) | lia ].
Ltac hpk_t :=
  repeat first [ apply HPK_ret | apply HPK_leave | apply HPK_hgs | apply HPK_hgr | apply HPK_hgw | apply HPK_hgh
               | apply HPK_head_upd | (apply HPK_set_mode; ph_t) | (apply HPK_go_bad; lia)
               | (apply HPK_hus; intros; exact eq_refl) | apply HPK_hur | (apply HPK_lift; amk_t)
               | apply HPK_bind | apply HPK_if | intros ].

(* ---- header actions on one buffer field: kept present (HKN) or unchanged (HKE) ---- *)
Section Field.
  Variable sel : gz_header -> option (list Z).
  Definition HKN {A} (m : AMH A) : Prop := forall x, sel (snd x) <> None -> sel (snd (hdres_x (m x))) <> None.
  Definition HKE {A} (m : AMH A) : Prop := forall x, sel (snd (hdres_x (m x))) = sel (snd x).

  Lemma HKN_bind : forall {A B} (m : AMH A) (f : A -> AMH B), HKN m -> (forall a, HKN (f a)) -> HKN (hbind m f).
  Proof.
    intros A B m f Hm Hf x P. unfold hbind. specialize (Hm x P).
    destruct (m x) as [a x'|x'|rc x']; cbn [hdres_x] in *; [exact (Hf a x' Hm) | exact Hm | exact Hm].
  Qed.
  Lemma HKN_if : forall {A} (b : bool) (m1 m2 : AMH A), HKN m1 -> HKN m2 -> HKN (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
  Lemma HKN_ret : forall {A} (a : A), HKN (hret a). Proof. intros A a x P. exact P. Qed.
  Lemma HKN_leave : forall {A}, HKN (@hleave A). Proof. intros A x P. exact P. Qed.
  Lemma HKN_hgs : forall {A} (f : inflate_state -> A), HKN (hgs f). Proof. intros A f x P. exact P. Qed.
  Lemma HKN_hgr : forall {A} (f : iregs -> A), HKN (hgr f). Proof. intros A f x P. exact P. Qed.
  Lemma HKN_hgw : HKN hgw. Proof. intros x P. exact P. Qed.
  Lemma HKN_hgh : HKN hgh. Proof. intros x P. exact P. Qed.
  Lemma HKN_lift : forall {A} (m : AM A), HKN (hlift m).
  Proof. intros A m [w h] P. unfold hlift; cbv beta iota. destruct (m w); exact P. Qed.
  Lemma HKN_hus : forall f, HKN (hus f). Proof. intros f. apply HKN_lift. Qed.
  Lemma HKN_hur : forall f, HKN (hur f). Proof. intros f. apply HKN_lift. Qed.
  Lemma HKN_head_upd : forall f, (forall h, sel h <> None -> sel (f h) <> None) -> HKN (head_upd f).
  Proof. intros f Hf [w h] P. unfold head_upd; cbv beta iota. destruct (is_head (w_s w) =? 0); [exact P | exact (Hf h P)]. Qed.

  Lemma HKE_bind : forall {A B} (m : AMH A) (f : A -> AMH B), HKE m -> (forall a, HKE (f a)) -> HKE (hbind m f).
  Proof.
    intros A B m f Hm Hf x. unfold hbind. specialize (Hm x).
    destruct (m x) as [a x'|x'|rc x']; cbn [hdres_x] in *; [exact (eq_trans (Hf a x') Hm) | exact Hm | exact Hm].
  Qed.
  Lemma HKE_if : forall {A} (b : bool) (m1 m2 : AMH A), HKE m1 -> HKE m2 -> HKE (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
  Lemma HKE_ret : forall {A} (a : A), HKE (hret a). Proof. intros A a x. exact eq_refl. Qed.
  Lemma HKE_leave : forall {A}, HKE (@hleave A). Proof. intros A x. exact eq_refl. Qed.
  Lemma HKE_hgs : forall {A} (f : inflate_state -> A), HKE (hgs f). Proof. intros A f x. exact eq_refl. Qed.
  Lemma HKE_hgr : forall {A} (f : iregs -> A), HKE (hgr f). Proof. intros A f x. exact eq_refl. Qed.
  Lemma HKE_lift : forall {A} (m : AM A), HKE (hlift m).
  Proof. intros A m [w h]. unfold hlift; cbv beta iota. destruct (m w); exact eq_refl. Qed.
  Lemma HKE_hus : forall f, HKE (hus f). Proof. intros f. apply HKE_lift. Qed.
  Lemma HKE_hur : forall f, HKE (hur f). Proof. intros f. apply HKE_lift. Qed.
  Lemma HKE_head_upd : forall f, (forall h, sel (f h) = sel h) -> HKE (head_upd f).
  Proof. intros f Hf [w h]. unfold head_upd; cbv beta iota. destruct (is_head (w_s w) =? 0); [exact eq_refl | exact (Hf h)]. Qed.
End Field.

Ltac hkn_t :=
  repeat first [ apply HKN_ret | apply HKN_leave | apply HKN_hgs | apply HKN_hgr | apply HKN_hgw | apply HKN_hgh
               | apply HKN_hus | apply HKN_hur | apply HKN_lift
               | (apply HKN_head_upd; intros ? ?; first [ assumption | discriminate | (cbn; discriminate) ])
               | (match goal with |- context [scan_store ?a ?b ?c ?d ?e ?f ?g] =>
                    destruct (scan_store a b c d e f g) as [[[? ?] ?] ?] end)
               | (match goal with |- HKN _ (match ?o with Some _ => _ | None => _ end) => destruct o end)
               | apply HKN_bind | apply HKN_if | intros | progress cbv beta iota zeta ].
Ltac hke_t :=
  repeat first [ apply HKE_ret | apply HKE_leave | apply HKE_hgs | apply HKE_hgr | apply HKE_hus | apply HKE_hur
               | apply HKE_lift | (apply HKE_head_upd; intros ?; exact eq_refl)
               | apply HKE_bind | apply HKE_if | intros | progress cbv beta iota zeta ].
Ltac hout_peel := repeat (lazymatch goal with |- HOUT _ (hbind _ _) => apply HOUT_bind; intros ?; cbv beta end).

(* ---- plain actions whose continuing results are in a block mode ---- *)
Definition AOUT {A} (m : AM A) : Prop := forall w, match m w with ARun _ w' => Blk w' | _ => True end.
Lemma AOUT_bind : forall {A B} (m : AM A) (f : A -> AM B), (forall a, AOUT (f a)) -> AOUT (abind m f).
Proof. intros A B m f Hf w. unfold abind. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w') | exact I | exact I]. Qed.
Lemma AOUT_if : forall {A} (b : bool) (m1 m2 : AM A), AOUT m1 -> AOUT m2 -> AOUT (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma AOUT_areturn : forall {A} rc, AOUT (@areturn A rc). Proof. intros A rc w. exact I. Qed.
Lemma AOUT_then : forall {B} M (k : AM B), blk_mode M = true -> BP k -> AOUT (abind (set_mode M) (fun _ => k)).
Proof.
  intros B M k HM Hk w. unfold abind.
  change (set_mode M w) with (ARun tt (wset_s w (iset_mode (w_s w) M))). cbv beta iota.
  specialize (Hk (wset_s w (iset_mode (w_s w) M)) HM).
  destruct (k (wset_s w (iset_mode (w_s w) M))); [exact Hk | exact I | destruct Hk].
Qed.

Definition ANH (r : ares unit) : Prop := match r with ARun _ w' => 9 <= hdph (is_mode (w_s w')) | _ => True end.
Lemma ANH_blk : forall (A : AM unit) w, BP A -> Blk w -> ANH (A w).
Proof.
  intros A w H P. specialize (H w P). unfold ANH. destruct (A w); [| exact I | destruct H].
  unfold Blk in H. rewrite (blk_hdph _ H). lia.
Qed.
Lemma ANH_out : forall (A : AM unit) w, AOUT A -> ANH (A w).
Proof.
  intros A w H. specialize (H w). unfold ANH. destruct (A w); [| exact I | exact I].
  unfold Blk in H. rewrite (blk_hdph _ H). lia.
Qed.

Section Steps.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma aout_DICT : AOUT (arm_DICT iv flush).
  Proof.
    unfold arm_DICT. apply AOUT_bind; intros s. apply AOUT_if.
    - (* zlib 1.4 model (                 ): RESTORE, read the registers, total_in update, then the return *)
      apply AOUT_bind; intros _. apply AOUT_bind; intros r. apply AOUT_bind; intros _. apply AOUT_areturn.
    - apply AOUT_bind; intros _. apply AOUT_then; [reflexivity | apply bp_TYPE].
  Qed.
  Lemma aout_DICTID : AOUT (arm_DICTID iv flush).
  Proof.
    unfold arm_DICTID. apply AOUT_bind; intros _. apply AOUT_bind; intros hold. apply AOUT_bind; intros _.
    apply AOUT_bind; intros _. apply AOUT_bind; intros _. exact aout_DICT.
  Qed.

  (*           (G07,     speed,           ): the block arm's BP lemma picked by the arm's head constant. The former
     `first [apply bp_DONE | ... | apply bp_BAD]` let each failed apply unfold two arm bodies (Ltac profile: three failed
     applies of bp_TABLE / bp_DISTEXT at about 15 s each, 46 s for this proof). Same proof term; statement unchanged. *)
  Local Ltac bp_pick :=
    lazymatch goal with
    | |- BP arm_DONE => apply bp_DONE
    | |- BP arm_LENGTH => apply bp_LENGTH
    | |- BP arm_CHECK => apply bp_CHECK
    | |- BP arm_LIT => apply bp_LIT
    | |- BP (arm_MATCH _) => apply bp_MATCH
    | |- BP (arm_DISTEXT _) => apply bp_DISTEXT
    | |- BP (arm_DIST _) => apply bp_DIST
    | |- BP (arm_LENEXT _) => apply bp_LENEXT
    | |- BP (arm_LEN _) => apply bp_LEN
    | |- BP (arm_LEN_ _) => apply bp_LEN_
    | |- BP (arm_CODELENS _ _) => apply bp_CODELENS
    | |- BP (arm_LENLENS _ _) => apply bp_LENLENS
    | |- BP (arm_TABLE _ _) => apply bp_TABLE
    | |- BP arm_COPY => apply bp_COPY
    | |- BP arm_COPY_ => apply bp_COPY_
    | |- BP (arm_STORED _ _) => apply bp_STORED
    | |- BP (arm_TYPEDO _ _) => apply bp_TYPEDO
    | |- BP (arm_TYPE _ _) => apply bp_TYPE
    | |- BP arm_BAD => apply bp_BAD
    end.

  (** the plain dispatch from a non-header mode goes on only into a non-header mode *)
  Lemma dispatch_nh : forall w, 9 <= hdph (is_mode (w_s w)) -> ANH (dispatch iv flush w).
  Proof.
    intros w HP. unfold dispatch, abind, gs. cbv beta iota zeta.
    repeat match goal with
           | |- ANH ((if is_mode (w_s w) =? ?M then ?A else _) w) =>
               let E := fresh "E" in
               destruct (is_mode (w_s w) =? M) eqn:E; cbv beta iota;
               [ apply Z.eqb_eq in E;
                 first [ (exfalso; rewrite E in HP; vm_compute in HP; exact (HP eq_refl))
                       | (apply (ANH_blk A w);
                          [ solve [ bp_pick ]
                          | unfold Blk; rewrite E; reflexivity ])
                       | (apply (ANH_out A w); solve [ first [ exact aout_DICT | exact aout_DICTID ] ])
                       | exact I ]
               | ]
           end.
    exact I.
  Qed.

  (** the header arms' continuing results *)
  Lemma hpk_HCRC : HPK 8 harm_HCRC.
  Proof. unfold harm_HCRC. hpk_t. Qed.
  Lemma hout_COMMENT : HOUT 8 harm_COMMENT.
  Proof.
    unfold harm_COMMENT. apply HOUT_bind; intros ok; cbv beta.
    apply HOUT_if; [apply HOUT_then; [ph_t | exact hpk_HCRC] | apply HOUT_leave].
  Qed.
  Lemma hout_NAME : HOUT 8 harm_NAME.
  Proof.
    unfold harm_NAME. apply HOUT_bind; intros ok; cbv beta. apply HOUT_if; [| apply HOUT_leave].
    hout_peel. exact hout_COMMENT.
  Qed.
  Lemma hout_EXTRA : HOUT 8 harm_EXTRA.
  Proof.
    unfold harm_EXTRA. apply HOUT_bind; intros s; cbv beta. apply HOUT_bind; intros ok; cbv beta.
    apply HOUT_if; [| apply HOUT_leave]. hout_peel. exact hout_NAME.
  Qed.
  Lemma hout_EXLEN : HOUT 8 harm_EXLEN.
  Proof. unfold harm_EXLEN. hout_peel. exact hout_EXTRA. Qed.
  Lemma hout_OS : HOUT 8 harm_OS.
  Proof. unfold harm_OS. hout_peel. exact hout_EXLEN. Qed.
  Lemma hout_TIME : HOUT 8 harm_TIME.
  Proof. unfold harm_TIME. hout_peel. exact hout_OS. Qed.
  Lemma hout_FLAGS : HOUT 8 harm_FLAGS.
  Proof.
    unfold harm_FLAGS. hout_peel.
    apply HOUT_if; [apply HOUT_go_bad; lia|]. apply HOUT_if; [apply HOUT_go_bad; lia|].
    hout_peel. exact hout_TIME.
  Qed.
  Lemma hout_HEAD : HOUT 1 (harm_HEAD iv).
  Proof.
    unfold harm_HEAD.
    repeat first [ apply HOUT_leave | (apply HOUT_go_bad; lia) | (apply HOUT_set_mode; ph_t)
                 | (apply HOUT_then; [ph_t | apply HPK_lift; apply AMK_INITBITS])
                 | apply HOUT_if | apply HOUT_bind | intros ].
  Qed.

  (** the buffer fields across the header arms *)
  Lemma hke_HEAD_x : HKE gzh_extra (harm_HEAD iv). Proof. unfold harm_HEAD. hke_t. Qed.
  Lemma hke_HEAD_n : HKE gzh_name (harm_HEAD iv). Proof. unfold harm_HEAD. hke_t. Qed.
  Lemma hke_HEAD_c : HKE gzh_comment (harm_HEAD iv). Proof. unfold harm_HEAD. hke_t. Qed.
  Lemma hkn_x_HCRC : HKN gzh_extra harm_HCRC. Proof. unfold harm_HCRC. hkn_t. Qed.
  Lemma hkn_n_HCRC : HKN gzh_name harm_HCRC. Proof. unfold harm_HCRC. hkn_t. Qed.
  Lemma hkn_c_HCRC : HKN gzh_comment harm_HCRC. Proof. unfold harm_HCRC. hkn_t. Qed.
  Lemma hkn_x_COMMENT : HKN gzh_extra harm_COMMENT.
  Proof.
    unfold harm_COMMENT, hname_like. apply HKN_bind; [hkn_t|]. intros ok; cbv beta. apply HKN_if; [| apply HKN_leave].
    apply HKN_bind; [apply HKN_lift | intros _; exact hkn_x_HCRC].
  Qed.
  Lemma hkn_n_COMMENT : HKN gzh_name harm_COMMENT.
  Proof.
    unfold harm_COMMENT, hname_like. apply HKN_bind; [hkn_t|]. intros ok; cbv beta. apply HKN_if; [| apply HKN_leave].
    apply HKN_bind; [apply HKN_lift | intros _; exact hkn_n_HCRC].
  Qed.
  Lemma hkn_x_NAME : HKN gzh_extra harm_NAME.
  Proof.
    unfold harm_NAME, hname_like. apply HKN_bind; [hkn_t|]. intros ok; cbv beta. apply HKN_if; [| apply HKN_leave].
    apply HKN_bind; [apply HKN_hus | intros _]. apply HKN_bind; [apply HKN_lift | intros _; exact hkn_x_COMMENT].
  Qed.
  Lemma hkn_x_EXTRA : HKN gzh_extra harm_EXTRA.
  Proof.
    unfold harm_EXTRA. apply HKN_bind; [apply HKN_hgs | intros s; cbv beta]. apply HKN_bind; [hkn_t|].
    intros ok; cbv beta. apply HKN_if; [| apply HKN_leave].
    apply HKN_bind; [apply HKN_hus | intros _]. apply HKN_bind; [apply HKN_lift | intros _; exact hkn_x_NAME].
  Qed.

  (** one dispatch_h step, by the phase of its mode *)
  Definition HRK (k : Z) (r : hres unit) : Prop := match r with HRun _ x' => k <= hdph (hdmode x') | _ => True end.

  Lemma dh_cases : forall u g,
    (is_mode (w_s u) = HEAD /\ dispatch_h iv flush (u, g) = harm_HEAD iv (u, g))
    \/ (1 <= hdph (is_mode (w_s u)) <= 8 /\ HRK 8 (dispatch_h iv flush (u, g)))
    \/ (hdph (is_mode (w_s u)) = 9 /\ dispatch_h iv flush (u, g) = hlift (dispatch iv flush) (u, g)).
  Proof.
    intros u g. unfold dispatch_h, hbind, hgs. cbn [fst]. cbv beta iota zeta.
    destruct (is_mode (w_s u) =? HEAD) eqn:E1; [left; split; [apply Z.eqb_eq; exact E1 | reflexivity] |].
    destruct (is_mode (w_s u) =? FLAGS) eqn:E2;
      [right; left; apply Z.eqb_eq in E2; rewrite E2; split; [ph_t | exact (hout_FLAGS (u, g))] |].
    destruct (is_mode (w_s u) =? TIME) eqn:E3;
      [right; left; apply Z.eqb_eq in E3; rewrite E3; split; [ph_t | exact (hout_TIME (u, g))] |].
    destruct (is_mode (w_s u) =? OS) eqn:E4;
      [right; left; apply Z.eqb_eq in E4; rewrite E4; split; [ph_t | exact (hout_OS (u, g))] |].
    destruct (is_mode (w_s u) =? EXLEN) eqn:E5;
      [right; left; apply Z.eqb_eq in E5; rewrite E5; split; [ph_t | exact (hout_EXLEN (u, g))] |].
    destruct (is_mode (w_s u) =? EXTRA) eqn:E6;
      [right; left; apply Z.eqb_eq in E6; rewrite E6; split; [ph_t | exact (hout_EXTRA (u, g))] |].
    destruct (is_mode (w_s u) =? NAME) eqn:E7;
      [right; left; apply Z.eqb_eq in E7; rewrite E7; split; [ph_t | exact (hout_NAME (u, g))] |].
    destruct (is_mode (w_s u) =? COMMENT) eqn:E8;
      [right; left; apply Z.eqb_eq in E8; rewrite E8; split; [ph_t | exact (hout_COMMENT (u, g))] |].
    destruct (is_mode (w_s u) =? HCRC) eqn:E9.
    { right; left. apply Z.eqb_eq in E9. split; [rewrite E9; ph_t|].
      exact (hpk_HCRC (u, g) ltac:(unfold hdmode; cbn [fst]; rewrite E9; ph_t)). }
    right; right. split; [unfold hdph; rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9; reflexivity | reflexivity].
  Qed.

  (** the order invariant *)
  Definition hordf (o0 o : option (list Z)) (k m : Z) : Prop := o = o0 \/ o = None \/ k < hdph m.
  Definition HORD (g0 : gz_header) (x : hw) : Prop :=
    hordf (gzh_extra g0) (gzh_extra (snd x)) 4 (hdmode x) /\ hordf (gzh_name g0) (gzh_name (snd x)) 6 (hdmode x)
    /\ hordf (gzh_comment g0) (gzh_comment (snd x)) 7 (hdmode x).

  Lemma HORD_entry : forall g0 u, HORD g0 (u, g0).
  Proof. intros g0 u. unfold HORD, hordf. cbn [snd]. split; [left; reflexivity | split; left; reflexivity]. Qed.

  Lemma HORD_step : forall g0 x, HORD g0 x -> match dispatch_h iv flush x with HRun _ x' => HORD g0 x' | _ => True end.
  Proof.
    intros g0 [u g] O.
    destruct (dh_cases u g) as [(Eh & E) | [(Hr & K) | (H9 & E)]].
    - rewrite E.
      pose proof (hke_HEAD_x (u, g)) as Ex. pose proof (hke_HEAD_n (u, g)) as En. pose proof (hke_HEAD_c (u, g)) as Ec.
      destruct (harm_HEAD iv (u, g)) as [a x'|x'|rc x']; [| exact I | exact I]. cbn [hdres_x snd] in Ex, En, Ec.
      unfold HORD, hordf, hdmode in O |- *. cbn [fst snd] in O. rewrite Eh in O. rewrite Ex, En, Ec.
      destruct O as (Ox & On & Oc).
      split; [| split];
        [ destruct Ox as [X|[X|X]]; [left; exact X | right; left; exact X | exfalso; vm_compute in X; discriminate X]
        | destruct On as [X|[X|X]]; [left; exact X | right; left; exact X | exfalso; vm_compute in X; discriminate X]
        | destruct Oc as [X|[X|X]]; [left; exact X | right; left; exact X | exfalso; vm_compute in X; discriminate X] ].
    - unfold HRK in K. destruct (dispatch_h iv flush (u, g)) as [a x'|x'|rc x']; [| exact I | exact I].
      unfold HORD, hordf. split; [| split]; right; right; lia.
    - rewrite E. unfold hlift; cbv beta iota. pose proof (dispatch_nh u ltac:(lia)) as N. unfold ANH in N.
      destruct (dispatch iv flush u) as [a w'|w'|rc w']; [| exact I | exact I].
      unfold HORD, hordf, hdmode. cbn [fst snd]. split; [| split]; right; right; lia.
  Qed.

  (** a step from past a field's clearing arm keeps that field *)
  Lemma keep_step : forall x,
    (4 < hdph (hdmode x) -> gzh_extra (snd x) <> None -> gzh_extra (snd (hdres_x (dispatch_h iv flush x))) <> None)
    /\ (6 < hdph (hdmode x) -> gzh_name (snd x) <> None -> gzh_name (snd (hdres_x (dispatch_h iv flush x))) <> None)
    /\ (7 < hdph (hdmode x) -> gzh_comment (snd x) <> None -> gzh_comment (snd (hdres_x (dispatch_h iv flush x))) <> None).
  Proof.
    intros [u g]. unfold hdmode. cbn [fst].
    destruct (dh_cases u g) as [(Eh & _) | [(Hr & _) | (H9 & E)]].
    - rewrite Eh. split; [| split]; intros X; vm_compute in X; discriminate X.
    - unfold dispatch_h, hbind, hgs. cbn [fst]. cbv beta iota zeta.
      destruct (is_mode (w_s u) =? HEAD) eqn:E1;
        [apply Z.eqb_eq in E1; rewrite E1 in Hr; vm_compute in Hr; destruct Hr as [Hr _]; exfalso; exact (Hr eq_refl) |].
      destruct (is_mode (w_s u) =? FLAGS) eqn:E2;
        [apply Z.eqb_eq in E2; rewrite E2; split; [| split]; intros X; vm_compute in X; discriminate X |].
      destruct (is_mode (w_s u) =? TIME) eqn:E3;
        [apply Z.eqb_eq in E3; rewrite E3; split; [| split]; intros X; vm_compute in X; discriminate X |].
      destruct (is_mode (w_s u) =? OS) eqn:E4;
        [apply Z.eqb_eq in E4; rewrite E4; split; [| split]; intros X; vm_compute in X; discriminate X |].
      destruct (is_mode (w_s u) =? EXLEN) eqn:E5;
        [apply Z.eqb_eq in E5; rewrite E5; split; [| split]; intros X; vm_compute in X; discriminate X |].
      destruct (is_mode (w_s u) =? EXTRA) eqn:E6.
      { apply Z.eqb_eq in E6. rewrite E6. split; [intros _; exact (hkn_x_EXTRA (u, g)) |].
        split; intros X; vm_compute in X; discriminate X. }
      destruct (is_mode (w_s u) =? NAME) eqn:E7.
      { apply Z.eqb_eq in E7. rewrite E7. split; [intros _; exact (hkn_x_NAME (u, g)) |].
        split; intros X; vm_compute in X; discriminate X. }
      destruct (is_mode (w_s u) =? COMMENT) eqn:E8.
      { apply Z.eqb_eq in E8. rewrite E8. split; [intros _; exact (hkn_x_COMMENT (u, g)) |].
        split; [intros _; exact (hkn_n_COMMENT (u, g)) | intros X; vm_compute in X; discriminate X]. }
      destruct (is_mode (w_s u) =? HCRC) eqn:E9.
      { split; [intros _; exact (hkn_x_HCRC (u, g)) |].
        split; [intros _; exact (hkn_n_HCRC (u, g)) | intros _; exact (hkn_c_HCRC (u, g))]. }
      exfalso. unfold hdph in Hr. rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9 in Hr. cbn in Hr. lia.
    - rewrite E. unfold hlift; cbv beta iota. destruct (dispatch iv flush u); cbn [hdres_x snd];
        (split; [| split]); intros _ X; exact X.
  Qed.

  (** a step that clears a field finds it equal to the entry's *)
  Lemma clear_entry : forall g0 x, HORD g0 x ->
    (gzh_extra (snd x) <> None -> gzh_extra (snd (hdres_x (dispatch_h iv flush x))) = None -> gzh_extra (snd x) = gzh_extra g0)
    /\ (gzh_name (snd x) <> None -> gzh_name (snd (hdres_x (dispatch_h iv flush x))) = None -> gzh_name (snd x) = gzh_name g0)
    /\ (gzh_comment (snd x) <> None -> gzh_comment (snd (hdres_x (dispatch_h iv flush x))) = None
        -> gzh_comment (snd x) = gzh_comment g0).
  Proof.
    intros g0 x (Ox & On & Oc). destruct (keep_step x) as (Kx & Kn & Kc).
    split; [| split]; intros Hs Hc;
      [ destruct Ox as [X|[X|X]]; [exact X | contradiction | exfalso; exact (Kx X Hs Hc)]
      | destruct On as [X|[X|X]]; [exact X | contradiction | exfalso; exact (Kn X Hs Hc)]
      | destruct Oc as [X|[X|X]]; [exact X | contradiction | exfalso; exact (Kc X Hs Hc)] ].
  Qed.
End Steps.

(* ---- the header arms write no output: ir_put is kept (any result) ---- *)
Definition ares_iw {A} (r : ares A) : iw := match r with ARun _ w => w | ALeave w => w | ARet _ w => w end.
Definition APK {A} (m : AM A) : Prop := forall w, ir_put (w_r (ares_iw (m w))) = ir_put (w_r w).

Lemma APK_bind : forall {A B} (m : AM A) (f : A -> AM B), APK m -> (forall a, APK (f a)) -> APK (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w).
  destruct (m w) as [a w'|w'|rc w']; cbn [ares_iw] in *; [rewrite (Hf a w'); exact Hm | exact Hm | exact Hm].
Qed.
Lemma APK_if : forall {A} (b : bool) (m1 m2 : AM A), APK m1 -> APK m2 -> APK (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma APK_ret : forall {A} (a : A), APK (aret a). Proof. intros A a w. exact eq_refl. Qed.
Lemma APK_gr : forall {A} (f : iregs -> A), APK (gr f). Proof. intros A f w. exact eq_refl. Qed.
Lemma APK_us : forall f, APK (us f). Proof. intros f w. exact eq_refl. Qed.
Lemma APK_uc : forall f, APK (uc f). Proof. intros f w. exact eq_refl. Qed.
Lemma APK_ur : forall f, (forall r, ir_put (f r) = ir_put r) -> APK (ur f). Proof. intros f E w. exact (E (w_r w)). Qed.
Lemma APK_PULLBYTE : APK PULLBYTE.
Proof. intros w. unfold PULLBYTE. cbv zeta. destruct (ir_have (w_r w) =? 0); exact eq_refl. Qed.
Lemma APK_NEEDBITS_k : forall k n, APK (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply APK_ret|].
  apply APK_bind; [apply APK_gr| intros b]. apply APK_if; [apply APK_bind; [apply APK_PULLBYTE| intros _; apply IH]| apply APK_ret].
Qed.
Lemma APK_NEEDBITS : forall n, APK (NEEDBITS n). Proof. intros n. apply APK_NEEDBITS_k. Qed.
Lemma APK_crc_input : forall n, APK (crc_input n). Proof. intros n w. exact eq_refl. Qed.
Lemma APK_aux : forall iv f, APK (aux iv f).
Proof. intros iv f. unfold aux. destruct (iv_aux iv); [apply APK_us | apply APK_ret]. Qed.

Ltac apk_t :=
  repeat first [ apply APK_NEEDBITS | apply APK_crc_input | apply APK_aux | apply APK_us | apply APK_uc
               | (apply APK_ur; intros; exact eq_refl) | apply APK_gr | apply APK_ret | apply APK_bind | apply APK_if
               | intros
               | progress unfold HOLD, BITS, INITBITS, DROPBITS, CRC2, CRC4, set_adler_check, set_mode, go_bad, set_msg ].

Definition HKP {A} (m : AMH A) : Prop := forall x, ir_put (w_r (fst (hdres_x (m x)))) = ir_put (w_r (fst x)).
Lemma HKP_bind : forall {A B} (m : AMH A) (f : A -> AMH B), HKP m -> (forall a, HKP (f a)) -> HKP (hbind m f).
Proof.
  intros A B m f Hm Hf x. unfold hbind. specialize (Hm x).
  destruct (m x) as [a x'|x'|rc x']; cbn [hdres_x] in *; [rewrite (Hf a x'); exact Hm | exact Hm | exact Hm].
Qed.
Lemma HKP_if : forall {A} (b : bool) (m1 m2 : AMH A), HKP m1 -> HKP m2 -> HKP (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma HKP_ret : forall {A} (a : A), HKP (hret a). Proof. intros A a x. exact eq_refl. Qed.
Lemma HKP_leave : forall {A}, HKP (@hleave A). Proof. intros A x. exact eq_refl. Qed.
Lemma HKP_hgs : forall {A} (f : inflate_state -> A), HKP (hgs f). Proof. intros A f x. exact eq_refl. Qed.
Lemma HKP_hgr : forall {A} (f : iregs -> A), HKP (hgr f). Proof. intros A f x. exact eq_refl. Qed.
Lemma HKP_hgw : HKP hgw. Proof. intros x. exact eq_refl. Qed.
Lemma HKP_hgh : HKP hgh. Proof. intros x. exact eq_refl. Qed.
Lemma HKP_head_upd : forall f, HKP (head_upd f).
Proof. intros f [w h]. unfold head_upd; cbv beta iota. destruct (is_head (w_s w) =? 0); exact eq_refl. Qed.
Lemma HKP_lift : forall {A} (m : AM A), APK m -> HKP (hlift m).
Proof.
  intros A m Hm [w h]. unfold hlift; cbv beta iota. specialize (Hm w).
  destruct (m w); cbn [hdres_x ares_iw fst] in *; exact Hm.
Qed.
Lemma HKP_hus : forall f, HKP (hus f). Proof. intros f. apply HKP_lift, APK_us. Qed.
Lemma HKP_hur : forall f, (forall r, ir_put (f r) = ir_put r) -> HKP (hur f).
Proof. intros f E. apply HKP_lift, APK_ur, E. Qed.

Ltac hkp_t :=
  repeat first [ apply HKP_ret | apply HKP_leave | apply HKP_hgs | apply HKP_hgr | apply HKP_hgw | apply HKP_hgh
               | apply HKP_head_upd | apply HKP_hus | (apply HKP_hur; intros; exact eq_refl) | (apply HKP_lift; apk_t)
               | (match goal with |- context [scan_store ?a ?b ?c ?d ?e ?f ?g] =>
                    destruct (scan_store a b c d e f g) as [[[? ?] ?] ?] end)
               | (match goal with |- HKP (match ?o with Some _ => _ | None => _ end) => destruct o end)
               | apply HKP_bind | apply HKP_if | intros | progress cbv beta iota zeta ].

Lemma hkp_HCRC : HKP harm_HCRC. Proof. unfold harm_HCRC. hkp_t. Qed.
Lemma hkp_COMMENT : HKP harm_COMMENT.
Proof.
  unfold harm_COMMENT, hname_like. apply HKP_bind; [hkp_t|]. intros ok; cbv beta. apply HKP_if; [| apply HKP_leave].
  apply HKP_bind; [apply HKP_lift; apk_t | intros _; exact hkp_HCRC].
Qed.
Lemma hkp_NAME : HKP harm_NAME.
Proof.
  unfold harm_NAME, hname_like. apply HKP_bind; [hkp_t|]. intros ok; cbv beta. apply HKP_if; [| apply HKP_leave].
  apply HKP_bind; [apply HKP_hus | intros _]. apply HKP_bind; [apply HKP_lift; apk_t | intros _; exact hkp_COMMENT].
Qed.
Lemma hkp_EXTRA : HKP harm_EXTRA.
Proof.
  unfold harm_EXTRA. apply HKP_bind; [apply HKP_hgs | intros s; cbv beta]. apply HKP_bind; [hkp_t|].
  intros ok; cbv beta. apply HKP_if; [| apply HKP_leave].
  apply HKP_bind; [apply HKP_hus | intros _]. apply HKP_bind; [apply HKP_lift; apk_t | intros _; exact hkp_NAME].
Qed.

(* ---- NAME / COMMENT's scan keeps a present buffer present ---- *)
Lemma loopZ_inv : forall {A} (P : A -> Prop) (step : A -> bool * A),
  (forall a, P a -> P (snd (step a))) -> forall n a, P a -> P (loopZ n step a).
Proof.
  intros A P step Hs n. remember (Z.to_nat n) as k eqn:Ek. revert n Ek.
  induction k as [|k IH]; intros n Ek a Ha.
  - rewrite loopZ_le0 by lia. exact Ha.
  - rewrite loopZ_step by lia. pose proof (Hs a Ha) as H1. destruct (step a) as [c a']. cbn [snd] in H1.
    destruct c; [apply (IH (n - 1)); [lia | exact H1] | exact H1].
Qed.

Lemma scan_store_some : forall input next have ds len b mx, b <> None ->
  snd (scan_store input next have ds len b mx) <> None.
Proof.
  intros input next have ds len b mx Hb. unfold scan_store.
  apply (loopZ_inv (fun st : Z * Z * Z * option (list Z) => snd st <> None)); [| exact Hb].
  intros [[[copy x] length] buf] Hs. cbn [snd] in Hs. cbv beta iota zeta.
  destruct ds, buf as [l|]; [destruct (length <? mx) | | |]; cbn [snd]; first [discriminate | exact Hs].
Qed.
