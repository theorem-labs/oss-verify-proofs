(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(* pc-inflate            (INFLATE_HM_BRIDGE,          ; shape ruled by                     and       ): InflateHead.inflate_hm
   (any hooks, when it returns) against HarnessFacts.inflate_p with the hooks' window answer. Its state equals the plain
   one up to is_length, with is_length equal wherever InflateIeq.live_length holds (and a u32 otherwise); its return
   value is equal. One exception, the denied window grant: inf_leave_h (the binary's order) has stored totals / check /
   adler / data_type before updatewindow, inf_leave_p has not; both return Z_MEM_ERROR in mode MEM (lv_denied).
   - The only state difference in the loop comes from hname_like (NAME / COMMENT with a header buffer counts
     state->length); every other header arm differs in the header record only.
   - Final theorem inflate_hm_bridge takes InfcCall.postc's entry premises on the head-erased state; they give the plain
     exit's u32 out / left, where the two leaves' window tests agree (InflatePHead carries E9z's invariant past is_head).
   Proved by rewriting, never by one big conversion: a conversion through inflate_fast unfolds the static code tables,
   and one through a checksum update over literal bytes evaluates icrc32_upd. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms GzHeader InflateHead Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq InflatePHead InflateInv InflateInvApi InflateInvCall InflateInvC
  InflateInvW InflatePad InfcLoop InfcCall.
Local Open Scope Z_scope.

(** the state at length l *)
Definition wl (w : iw) (l : Z) : iw := mkW (iset_length (w_s w) l) (w_c w) (w_r w).

Definition rmap {A} (f : iw -> iw) (r : ares A) : ares A :=
  match r with
  | ARun a w => ARun a (f w)
  | ALeave w => ALeave (f w)
  | ARet rc w => ARet rc (f w)
  end.

(** a length-oblivious action: run at any length, it ends where it ends at the original length, with that length *)
Definition lob {A} (m : AM A) : Prop := forall w l, m (wl w l) = rmap (fun w' => wl w' l) (m w).

(** ** iterZ / iterK_nat are extensional in the step *)
Lemma iterK_nat_ext : forall {A B} n (f g : A -> A + B) a, (forall y, f y = g y) -> iterK_nat n f a = iterK_nat n g a.
Proof.
  intros A B n. induction n as [|n IH]; intros f g a E; [reflexivity|].
  cbn [iterK_nat]. rewrite E. destruct (g a); [apply IH; exact E| reflexivity].
Qed.

Lemma iterZ_ext : forall {A B} n (f g : A -> A + B) (d : A -> B) a, (forall y, f y = g y) -> iterZ n f d a = iterZ n g d a.
Proof. intros A B n f g d a E. rewrite !iterZ_nat. rewrite (iterK_nat_ext _ f g a E). reflexivity. Qed.

(** ** inflate_fast reads the state only through its code tables, window and bit buffer: never length *)
Lemma code_at_len : forall s l p i, code_at (iset_length s l) p i = code_at s p i.
Proof. intros s l [o| |] i; reflexivity. Qed.
Lemma lencode_len : forall s l, is_lencode (iset_length s l) = is_lencode s.
Proof. reflexivity. Qed.
Lemma distcode_len : forall s l, is_distcode (iset_length s l) = is_distcode s.
Proof. reflexivity. Qed.

(*      (         , BASE P2, the LET-CHAIN recipe): dodist's step (InflateFast l.101, text verbatim) as named stages, the
   table lookup and the recursive call as a continuation K. dodist_len / dodist_brk cbv-zeta'd the whole step (4.7 / 4.9 s u
   per sentence); they now work on hmb_dstep. *)
Definition hmb_dwin (x : ffx) (f : ffs) : ffs :=
  if x_wnext x =? 0 then
    let f := fset_from f (FWin (x_wsize x - f_op f)) in
    if f_op f <? f_len f then
      let f := fset_len f (wrap32 (f_len f - f_op f)) in
      let f := copy_op x f in
      fset_from f (FOut (f_out f - f_dist f))
    else f
  else if x_wnext x <? f_op f then
    let f := fset_from f (FWin (x_wsize x + x_wnext x - f_op f)) in
    let f := fset_op f (wrap32 (f_op f - x_wnext x)) in
    if f_op f <? f_len f then
      let f := fset_len f (wrap32 (f_len f - f_op f)) in
      let f := copy_op x f in
      let f := fset_from f (FWin 0) in
      if x_wnext x <? f_len f then
        let f := fset_op f (x_wnext x) in
        let f := fset_len f (wrap32 (f_len f - f_op f)) in
        let f := copy_op x f in
        fset_from f (FOut (f_out f - f_dist f))
      else f
    else f
  else
    let f := fset_from f (FWin (x_wnext x - f_op f)) in
    if f_op f <? f_len f then
      let f := fset_len f (wrap32 (f_len f - f_op f)) in
      let f := copy_op x f in
      fset_from f (FOut (f_out f - f_dist f))
    else f.
Definition hmb_dfar (x : ffx) (f : ffs) (op : Z) : fstep :=
  let op := wrap32 (f_dist f - op) in
  if (x_whave x <? op) && negb (x_sane x =? 0) then
    FBreak (fset_op f op) BAD (Some MSG_invalid_distance_too_far_back)
  else
  let f := fset_op f op in
  let f := hmb_dwin x f in
  let f := copy_while3 x f in
  FCont (copy_tail x f).
Definition hmb_dprep (x : ffx) (here : Z) (f : ffs) (op : Z) : ffs :=
  let f := fset_dist f (code_val here) in
  let op := Z.land op 15 in
  let f := if f_bits f <? op then
             let f := fpull x f in
             if f_bits f <? op then fpull x f else f
           else f in
  let f := fset_dist f (wrap32 (f_dist f + Z.land (wrap32 (f_hold f)) (zmask op))) in
  fdrop f op.
Definition hmb_dbig (x : ffx) (here : Z) (f : ffs) (op : Z) : fstep :=
  let f := hmb_dprep x here f op in
  let op := wrap32 (f_out f - x_beg x) in
  if op <? f_dist f then hmb_dfar x f op
  else
    let f := fset_from f (FOut (f_out f - f_dist f)) in
    let f := copy_do3 x f in
    FCont (copy_tail x f).
Definition hmb_dstep (x : ffx) (here : Z) (f : ffs) (K : Z -> ffs -> fstep) : fstep :=
  let op := code_bits here in
  let f := fdrop f op in
  let op := code_op here in
  if negb (Z.land op 16 =? 0) then hmb_dbig x here f op
  else if Z.land op 64 =? 0 then K (code_val here + Z.land (f_hold f) (zmask op)) f
  else FBreak f BAD (Some MSG_invalid_distance_code).
Local Strategy opaque [fdrop fset_dist fset_op fset_from fset_len fpull copy_op copy_while3 copy_tail copy_do3].
Lemma hmb_dodist_S : forall k x s here f,
  dodist (S k) x s here f = hmb_dstep x here f (fun i f' => dodist k x s (code_at s (is_distcode s) i) f').
Proof. intros. reflexivity. Qed.
Local Strategy transparent [fdrop fset_dist fset_op fset_from fset_len fpull copy_op copy_while3 copy_tail copy_do3].
Lemma hmb_dstep_ext : forall x here f (K1 K2 : Z -> ffs -> fstep), (forall i f', K1 i f' = K2 i f') ->
  hmb_dstep x here f K1 = hmb_dstep x here f K2.
Proof.
  intros x here f K1 K2 E. unfold hmb_dstep. cbv zeta.
  destruct (negb (Z.land (code_op here) 16 =? 0)); cbv beta iota; [reflexivity|].
  destruct (Z.land (code_op here) 64 =? 0); cbv beta iota; [apply E| reflexivity].
Qed.
Lemma hmb_dfar_brk : forall x f op f' m msg, hmb_dfar x f op = FBreak f' m msg -> m = BAD.
Proof.
  intros x f op f' m msg E. unfold hmb_dfar in E. cbv zeta in E.
  match type of E with (if ?b then _ else _) = _ => destruct b end; cbv beta iota in E;
    [injection E as _ <- _; reflexivity| discriminate E].
Qed.
Lemma hmb_dbig_brk : forall x here f op f' m msg, hmb_dbig x here f op = FBreak f' m msg -> m = BAD.
Proof.
  intros x here f op f' m msg E. unfold hmb_dbig in E. cbv zeta in E.
  match type of E with (if ?b then _ else _) = _ => destruct b end; cbv beta iota in E;
    [eapply hmb_dfar_brk; exact E| discriminate E].
Qed.
Lemma hmb_dstep_brk : forall x here f K f' m msg, hmb_dstep x here f K = FBreak f' m msg ->
  m = BAD \/ exists i f'', K i f'' = FBreak f' m msg.
Proof.
  intros x here f K f' m msg E. unfold hmb_dstep in E. cbv zeta in E.
  match type of E with (if ?b then _ else _) = _ => destruct b end; cbv beta iota in E.
  - left. eapply hmb_dbig_brk. exact E.
  - match type of E with (if ?b then _ else _) = _ => destruct b end; cbv beta iota in E.
    + right. eexists. eexists. exact E.
    + left. injection E as _ <- _. reflexivity.
Qed.

Lemma dodist_len : forall k x s l here f, dodist k x (iset_length s l) here f = dodist k x s here f.
Proof.
  induction k as [|k IH]; intros x s l here f; [reflexivity|].   (*      (         ): on hmb_dstep *)
  rewrite !hmb_dodist_S. apply hmb_dstep_ext. intros i f'. cbv beta. rewrite code_at_len, distcode_len, IH. reflexivity.
Qed.

Lemma dolen_len : forall k x s l here f, dolen k x (iset_length s l) here f = dolen k x s here f.
Proof.
  induction k as [|k IH]; intros x s l here f; [reflexivity|].
  cbn [dolen]. cbv zeta. rewrite ?code_at_len, ?lencode_len, ?distcode_len, ?dodist_len, ?IH. reflexivity.
Qed.

Lemma fast_trip_len : forall x s l f, fast_trip x (iset_length s l) f = fast_trip x s f.
Proof. intros x s l f. unfold fast_trip. cbv zeta. rewrite code_at_len, lencode_len, dolen_len. reflexivity. Qed.

Lemma lob_inflate_fast : forall w l, inflate_fast (wl w l) = wl (inflate_fast w) l.
Proof.
  intros [s c r] l. unfold inflate_fast, wl. cbn [w_s w_c w_r].
  erewrite iterZ_ext; [| intros y; rewrite fast_trip_len; reflexivity].
  destruct s. cbn [InflateState.iset_length InflateState.is_wsize InflateState.is_whave InflateState.is_wnext InflateState.is_window
                  InflateState.is_lenbits InflateState.is_distbits InflateState.is_sane InflateState.is_hold InflateState.is_bits].
  destruct (iterZ _ _ _ _) as [f [[mode [msg|]]|]]; reflexivity.
Qed.

(** ** The step framework.
    [dead w]: the mode is none of live_length's modes (EXTRA counted live whatever the flags), so live_length is false
    and stays false under a flags write; the two sides may disagree on length there.
    [lobP m]: from a dead state, m commutes with any length and stays dead (whatever it returns).
    [lokP m]: from a dead state, m either commutes with the length and ends dead, or its result does not depend on
    the starting length (it wrote length before anything read it). [lokP] is the per-step fact the loop needs. *)
Definition live_mode (m : Z) : bool :=
  (m =? COPY_) || (m =? COPY) || (m =? LIT) || (m =? LENEXT) || (m =? DIST) || (m =? DISTEXT) || (m =? MATCH) || (m =? EXTRA).
(* F1 (SEQ_HLEN,                    ): at head 0, NAME / COMMENT are not dead: the hooked scan stores nothing there, so
   the two sides keep one length, which SEQ now ties (InflateIeq.hlen_live) *)
Definition deads (s : inflate_state) : Prop :=
  live_mode (is_mode s) = false /\ (is_head s = 0 -> InflateIeq.hlen_live (is_mode s) = false).
Definition dead (w : iw) : Prop := deads (w_s w).

Lemma dead_live : forall s, live_mode (is_mode s) = false -> InflateIeq.live_length s = false.
Proof.
  intros s H. unfold live_mode in H. unfold InflateIeq.live_length. cbv zeta.
  destruct (is_mode s =? COPY_), (is_mode s =? COPY), (is_mode s =? LIT), (is_mode s =? LENEXT), (is_mode s =? DIST),
    (is_mode s =? DISTEXT), (is_mode s =? MATCH), (is_mode s =? EXTRA); try discriminate H; reflexivity.
Qed.
Definition rstate {A} (r : ares A) : iw := match r with ARun _ w | ALeave w | ARet _ w => w end.

Definition lobP {A} (m : AM A) : Prop :=
  forall w l, dead w -> m (wl w l) = rmap (fun w' => wl w' l) (m w) /\ dead (rstate (m w)).
Definition lokP {A} (m : AM A) : Prop :=
  forall w l, dead w -> (m (wl w l) = rmap (fun w' => wl w' l) (m w) /\ dead (rstate (m w))) \/ m (wl w l) = m w.

Lemma wl_wl : forall w l l', wl (wl w l) l' = wl w l'.
Proof. intros [s c r] l l'. destruct s. reflexivity. Qed.
Lemma dead_wl : forall w l, dead (wl w l) <-> dead w.
Proof. intros [s c r] l. destruct s. unfold dead, deads. reflexivity. Qed.

Lemma lobP_lokP : forall {A} (m : AM A), lobP m -> lokP m.
Proof. intros A m H w l D. left. exact (H w l D). Qed.

Lemma lobP_ret : forall {A} (a : A), lobP (aret a).
Proof. intros A a w l D. split; [reflexivity| exact D]. Qed.
Lemma lobP_leave : forall {A}, lobP (@aleave A).
Proof. intros A w l D. split; [reflexivity| exact D]. Qed.
Lemma lobP_return : forall {A} rc, lobP (@areturn A rc).
Proof. intros A rc w l D. split; [reflexivity| exact D]. Qed.

Lemma lobP_bind : forall {A B} (m : AM A) (k : A -> AM B), lobP m -> (forall a, lobP (k a)) -> lobP (abind m k).
Proof.
  intros A B m k Hm Hk w l D. unfold abind. destruct (Hm w l D) as [E Dm]. rewrite E.
  destruct (m w) as [a w'|w'|rc w']; cbn [rmap rstate] in *; [apply Hk; exact Dm| split; [reflexivity| exact Dm]..].
Qed.

Lemma lokP_bind : forall {A B} (m : AM A) (k : A -> AM B), lobP m -> (forall a, lokP (k a)) -> lokP (abind m k).
Proof.
  intros A B m k Hm Hk w l D. unfold abind. destruct (Hm w l D) as [E Dm]. rewrite E.
  destruct (m w) as [a w'|w'|rc w']; cbn [rmap rstate] in *; [apply Hk; exact Dm| left; split; [reflexivity| exact Dm]..].
Qed.

(** a length write: whatever the starting length, the same result *)
Definition lwr {A} (m : AM A) : Prop := forall w l, m (wl w l) = m w.
Lemma lokP_bind_lwr : forall {A B} (m : AM A) (k : A -> AM B), lwr m -> lokP (abind m k).
Proof. intros A B m k Hm w l D. right. unfold abind. rewrite Hm. reflexivity. Qed.
Lemma lokP_lwr : forall {A} (m : AM A), lwr m -> lokP m.
Proof. intros A m Hm w l D. right. apply Hm. Qed.

Lemma lobP_if : forall {A} (b : bool) (m1 m2 : AM A), lobP m1 -> lobP m2 -> lobP (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma lokP_if : forall {A} (b : bool) (m1 m2 : AM A), lokP m1 -> lokP m2 -> lokP (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.

(** reading the whole state: the continuation must not read length (checked by conversion, per arm) *)
Lemma lobP_gs_id : forall {B} (k : inflate_state -> AM B),
  (forall s l, k (iset_length s l) = k s) -> (forall s, lobP (k s)) -> lobP (abind (gs (fun s => s)) k).
Proof.
  intros B k Hk Hs [s c r] l D. unfold abind, gs. cbn [w_s wl]. rewrite Hk. exact (Hs s (mkW s c r) l D).
Qed.
Lemma lokP_gs_id : forall {B} (k : inflate_state -> AM B),
  (forall s l, k (iset_length s l) = k s) -> (forall s, lokP (k s)) -> lokP (abind (gs (fun s => s)) k).
Proof.
  intros B k Hk Hs [s c r] l D. unfold abind, gs. cbn [w_s wl]. rewrite Hk. exact (Hs s (mkW s c r) l D).
Qed.

(** register / icall actions, and state reads that miss length *)
Lemma lobP_gr : forall {A} (f : iregs -> A), lobP (gr f).
Proof. intros A f w l D. split; [reflexivity| exact D]. Qed.
Lemma lobP_ur : forall f, lobP (ur f).
Proof. intros f [s c r] l D. split; [reflexivity| exact D]. Qed.
Lemma lobP_uc : forall f, lobP (uc f).
Proof. intros f [s c r] l D. split; [reflexivity| exact D]. Qed.
Lemma lobP_gs : forall {A} (f : inflate_state -> A), (forall s l, f (iset_length s l) = f s) -> lobP (gs f).
Proof. intros A f Hf [s c r] l D. unfold gs. cbn [w_s wl rmap rstate]. rewrite Hf. split; [reflexivity| exact D]. Qed.
(** a state update that commutes with length and keeps the state dead *)
Lemma lobP_us : forall f, (forall s l, f (iset_length s l) = iset_length (f s) l) ->
  (forall s, deads s -> deads (f s)) -> lobP (us f).
Proof. intros f Hf Hd [s c r] l D. unfold us, wset_s. cbn [w_s w_c w_r wl rmap rstate]. rewrite Hf. split; [reflexivity| apply Hd; exact D]. Qed.
(** a length write *)
Lemma lwr_us : forall f, (forall s l, f (iset_length s l) = f s) -> lwr (us f).
Proof. intros f Hf [s c r] l. unfold us, wset_s. cbn [w_s w_c w_r wl]. rewrite Hf. reflexivity. Qed.

Lemma lobP_PULLBYTE : lobP PULLBYTE.
Proof. intros [s c r] l D. unfold PULLBYTE. cbn [w_r w_c wl]. destruct (ir_have r =? 0); split; try reflexivity; exact D. Qed.
Lemma lobP_NEEDBITS_k : forall k n, lobP (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply lobP_ret|].
  apply lobP_bind; [apply lobP_gr| intros b; apply lobP_if; [apply lobP_bind; [apply lobP_PULLBYTE| intros _; apply IH]| apply lobP_ret]].
Qed.

Lemma lobP_amodify : forall f, (forall w l, f (wl w l) = wl (f w) l) -> (forall w, dead w -> dead (f w)) -> lobP (amodify f).
Proof. intros f Hf Hd w l D. unfold amodify. cbn [rmap rstate]. rewrite Hf. split; [reflexivity| apply Hd; exact D]. Qed.
Lemma lob_RESTORE : forall w l, RESTORE (wl w l) = wl (RESTORE w) l.
Proof. intros [s c r] l. reflexivity. Qed.
Lemma lob_LOAD : forall w l, LOAD (wl w l) = wl (LOAD w) l.
Proof. intros [s c r] l. reflexivity. Qed.
Lemma dead_RESTORE : forall w, dead w -> dead (RESTORE w).
Proof. intros [s c r] D. exact D. Qed.
Lemma dead_LOAD : forall w, dead w -> dead (LOAD w).
Proof. intros [s c r] D. exact D. Qed.

Lemma lobP_crc_input : forall n, lobP (crc_input n).
Proof. intros n [s c r] l D. split; [reflexivity| exact D]. Qed.

(** a raw action reading only the registers / icall *)
Lemma lobP_raw : forall {A} (f : icall -> iregs -> A), lobP (fun w => ARun (f (w_c w) (w_r w)) w).
Proof. intros A f [s c r] l D. split; [reflexivity| exact D]. Qed.

Lemma lobP_DECODE_k : forall k p idx need, lobP (DECODE_k k p idx need).
Proof.
  induction k as [|k IH]; intros p idx need; cbn [DECODE_k].
  - apply lobP_bind; [apply lobP_gr| intros h; apply lobP_gs; intros s l; apply code_at_len].
  - apply lobP_bind; [apply lobP_gr| intros h]. apply lobP_bind; [apply lobP_gr| intros b].
    apply lobP_bind; [apply lobP_gs; intros s l; apply code_at_len| intros here].
    apply lobP_if; [apply lobP_ret| apply lobP_bind; [apply lobP_PULLBYTE| intros _; apply IH]].
Qed.

(** ** inflate_fast stops only in TYPE or BAD (or where it started), so a dead state stays dead *)
Lemma iterK_nat_inv : forall {A B} (P : B -> Prop) n (f : A -> A + B) a b,
  (forall a b, f a = inr b -> P b) -> iterK_nat n f a = inr b -> P b.
Proof.
  intros A B P n. induction n as [|n IH]; intros f a b Hf E; cbn [iterK_nat] in E; [discriminate|].
  destruct (f a) eqn:Ef; [eapply IH; eassumption| injection E as <-; exact (Hf _ _ Ef)].
Qed.
Lemma iterZ_inv : forall {A B} (P : B -> Prop) n (f : A -> A + B) d a,
  (forall a, P (d a)) -> (forall a b, f a = inr b -> P b) -> P (iterZ n f d a).
Proof.
  intros A B P n f d a Hd Hf. rewrite iterZ_nat. destruct (iterK_nat _ f a) eqn:E; [apply Hd| eapply iterK_nat_inv; eassumption].
Qed.

Lemma dodist_brk : forall k x s here f f' m msg, dodist k x s here f = FBreak f' m msg -> m = BAD.
Proof.
  induction k as [|k IH]; intros x s here f f' m msg E; [cbn [dodist] in E; discriminate|].                         
  rewrite hmb_dodist_S in E. destruct (hmb_dstep_brk _ _ _ _ _ _ _ E) as [B | (i & f'' & E')]; [exact B| exact (IH _ _ _ _ _ _ _ E')].
Qed.
Lemma dolen_brk : forall k x s here f f' m msg, dolen k x s here f = FBreak f' m msg -> m = TYPE \/ m = BAD.
Proof.
  induction k as [|k IH]; intros x s here f f' m msg E; cbn [dolen] in E; [discriminate|]. cbv zeta in E.
  repeat match type of E with context [if ?b then _ else _] => destruct b end;
    first [discriminate | (injection E as _ <- _; first [left; reflexivity| right; reflexivity])
          | (right; eapply dodist_brk; exact E) | (eapply IH; exact E)].
Qed.

Lemma fast_dead : forall w, dead w -> dead (inflate_fast w).
Proof.
  intros [s c r] D. unfold inflate_fast. cbn [w_s w_c w_r].
  destruct (iterZ _ _ _ _) as [f0 mm] eqn:EI.
  assert (INV : mm = None \/ exists mode msg, mm = Some (mode, msg) /\ (mode = TYPE \/ mode = BAD)).
  { change mm with (snd (f0, mm)). rewrite <- EI. apply iterZ_inv.
    - intros a. left. reflexivity.
    - intros a b E. destruct (fast_trip _ _ a) as [f'|f' mode msg] eqn:F.
      + destruct (_ && _); [discriminate| injection E as <-; left; reflexivity].
      + injection E as <-. right. exists mode, msg. split; [reflexivity|]. unfold fast_trip in F. eapply dolen_brk. exact F. }
  destruct INV as [->|(mode & msg & -> & [->| ->])]; [exact D| (destruct msg; (split; [reflexivity| intros _; reflexivity]))..].
Qed.

Lemma lobP_fast : lobP (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  apply lobP_amodify.
  - intros w l. rewrite lob_RESTORE, lob_inflate_fast, lob_LOAD. reflexivity.
  - intros w D. apply dead_LOAD, fast_dead, dead_RESTORE, D.
Qed.

(** state updates commute with the length setter: rebuild both records (through a pair destructuring if any) *)
(** A checksum update over a literal byte list (CRC2 / CRC4) commutes by rewriting, never by conversion: the kernel
    then evaluates icrc32_upd on the symbolic bytes and does not come back (Qed of a with_strategy-opaque reflexivity
    hung). *)
Lemma is_check_len : forall s l, is_check (iset_length s l) = is_check s.
Proof. reflexivity. Qed.
Lemma check_len : forall s l v, iset_check (iset_length s l) v = iset_length (iset_check s v) l.
Proof. reflexivity. Qed.
Ltac us_comm := let s := fresh "s" in let l := fresh "l" in intros s l;
  first [(cbv beta; rewrite is_check_len, check_len; reflexivity)
        | reflexivity
        | (destruct s; cbn -[loopZ iterZ icrc32_upd iadler32_upd]; cbv beta zeta;
           repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end; reflexivity)].
Ltac us_dead1 H1 H2 := split; [first [exact H1 | reflexivity] | first [exact H2 | intros _; reflexivity]].
Ltac us_dead := let s := fresh "s" in let H := fresh "H" in intros s H;
  first [ exact H
        | (let H1 := fresh "H1" in let H2 := fresh "H2" in destruct H as [H1 H2]; first [us_dead1 H1 H2 | (cbv beta zeta;
            repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
            repeat match goal with |- context [if ?b then _ else _] => destruct b end; us_dead1 H1 H2)]) ].

Ltac lob_t := first [assumption | lob_t0]
with lob_t0 :=
  lazymatch goal with
  | |- lobP (abind (gs (fun s => s)) _) => apply lobP_gs_id; [intros ? ?; reflexivity| intros ?; lob_t]
  | |- lobP (abind _ _) => apply lobP_bind; [lob_t| intros ?; lob_t]
  | |- lobP (if _ then _ else _) => apply lobP_if; lob_t
  | |- lobP (match ?e with pair _ _ => _ end) => destruct e; lob_t
  | |- lobP (match ?e with Some _ => _ | None => _ end) => destruct e; lob_t
  | |- lobP (aret _) => apply lobP_ret
  | |- lobP aleave => apply lobP_leave
  | |- lobP (areturn _) => apply lobP_return
  | |- lobP (gr _) => apply lobP_gr
  | |- lobP (ur _) => apply lobP_ur
  | |- lobP (uc _) => apply lobP_uc
  | |- lobP (gs _) => apply lobP_gs; intros ? ?; reflexivity
  | |- lobP (us _) => apply lobP_us; [us_comm| us_dead]
  | |- lobP PULLBYTE => apply lobP_PULLBYTE
  | |- lobP (NEEDBITS_k _ _) => apply lobP_NEEDBITS_k
  | |- lobP (DECODE_k _ _ _ _) => apply lobP_DECODE_k
  | |- lobP (crc_input _) => apply lobP_crc_input
  | |- lobP (amodify RESTORE) => apply lobP_amodify; [exact lob_RESTORE| exact dead_RESTORE]
  | |- lobP (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => exact lobP_fast
  | |- lobP (fun w => ARun _ w) => let l := fresh "l" in let D := fresh "D" in
                                   intros [? ? ?] l D; split; [reflexivity| exact D]
  | |- lobP _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                   set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; lob_t
  end.

Ltac lok_t := first [assumption | lok_t0]
with lok_t0 :=
  lazymatch goal with
  | |- lokP (abind (gs (fun s => s)) _) => apply lokP_gs_id; [intros ? ?; reflexivity| intros ?; lok_t]
  | |- lokP (abind (us _) _) => first [apply lokP_bind_lwr; apply lwr_us; intros ? ?; reflexivity
                                       | apply lokP_bind; [lob_t| intros ?; lok_t]]
  | |- lokP (abind _ _) => apply lokP_bind; [lob_t| intros ?; lok_t]
  | |- lokP (if _ then _ else _) => apply lokP_if; lok_t
  | |- lokP (match ?e with pair _ _ => _ end) => destruct e; lok_t
  | |- lokP (match ?e with Some _ => _ | None => _ end) => destruct e; lok_t
  | |- lokP (us _) => first [apply lokP_lwr; apply lwr_us; intros ? ?; reflexivity | apply lobP_lokP; lob_t]
  | |- lokP _ => first [apply lobP_lokP; lob_t
                       | progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                           set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; lok_t]
  end.

Section DeadArms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma lok_DONE : lokP arm_DONE.
  Proof. unfold arm_DONE. lok_t. Qed.
  Lemma lok_LENGTH : lokP arm_LENGTH.
  Proof. unfold arm_LENGTH, arm_DONE. lok_t. Qed.
  Lemma lok_CHECK : lokP arm_CHECK.
  Proof. unfold arm_CHECK, arm_LENGTH, arm_DONE. lok_t. Qed.
  Lemma lok_BAD : lokP arm_BAD.
  Proof. unfold arm_BAD. lok_t. Qed.
  Lemma lok_MEM : lokP arm_MEM.
  Proof. unfold arm_MEM. lok_t. Qed.
  Lemma lok_SYNC : lokP arm_SYNC.
  Proof. unfold arm_SYNC. lok_t. Qed.

  Lemma lob_TYPEDO : lobP (arm_TYPEDO iv flush).
  Proof. unfold arm_TYPEDO. lob_t. Qed.
  Lemma lok_TYPE : lokP (arm_TYPE iv flush).
  Proof. unfold arm_TYPE. apply lobP_lokP. apply lobP_if; [lob_t| exact lob_TYPEDO]. Qed.
  Lemma lok_DICT : lokP (arm_DICT iv flush).
  Proof.
    unfold arm_DICT. apply lobP_lokP. apply lobP_gs_id; [intros ? ?; reflexivity| intros s].
    apply lobP_if; [lob_t| apply lobP_bind; [lob_t| intros _; apply lobP_bind; [lob_t| intros _; unfold arm_TYPE; apply lobP_if; [lob_t| exact lob_TYPEDO]]]].
  Qed.
  Lemma lok_DICTID : lokP (arm_DICTID iv flush).
  Proof.
    unfold arm_DICTID. apply lokP_bind; [lob_t| intros _]. apply lokP_bind; [lob_t| intros h].
    apply lokP_bind; [lob_t| intros _]. apply lokP_bind; [lob_t| intros _]. apply lokP_bind; [lob_t| intros _]. exact lok_DICT.
  Qed.

  (** the stored path writes length before COPY_ reads it *)
  Lemma lok_STORED : lokP (arm_STORED iv flush).
  Proof. unfold arm_STORED. lok_t. Qed.

  (** the dynamic-table chain: TABLE -> LENLENS -> CODELENS -> LEN_ -> LEN; LEN writes length (or runs inflate_fast) *)
  Lemma lok_LEN : lokP (arm_LEN iv).
  Proof. unfold arm_LEN. lok_t. Qed.
  Lemma lok_LEN_ : lokP (arm_LEN_ iv).
  Proof. unfold arm_LEN_. apply lokP_bind; [lob_t| intros _; exact lok_LEN]. Qed.

  Lemma lob_lenlens_while1 : forall k, lobP (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; lob_t. Qed.
  Lemma lob_lenlens_while2 : forall k, lobP (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; lob_t. Qed.
  Lemma lob_codelens_body : lobP codelens_body.
  Proof. unfold codelens_body. lob_t. Qed.
  Lemma lob_codelens_while : forall k, lobP (codelens_while k).
  Proof. pose proof lob_codelens_body. induction k as [|k IH]; cbn [codelens_while]; lob_t. Qed.

  Lemma lok_CODELENS : lokP (arm_CODELENS iv flush).
  Proof. pose proof (lob_codelens_while 321) as W. pose proof lok_LEN_ as L. unfold arm_CODELENS. lok_t. Qed.
  Lemma lok_LENLENS : lokP (arm_LENLENS iv flush).
  Proof.
    pose proof (lob_lenlens_while1 19) as W1. pose proof (lob_lenlens_while2 19) as W2. pose proof lok_CODELENS as C.
    unfold arm_LENLENS. lok_t.
  Qed.
  Lemma lok_TABLE : lokP (arm_TABLE iv flush).
  Proof. pose proof lok_LENLENS as L. unfold arm_TABLE. lok_t. Qed.
End DeadArms.

(** ** Header arms: harm_X on (w1, hd) against arm_X on w2, where w1 is w2, or w2 at another (u32) length with w2 dead *)
Definition srel (w1 w2 : iw) : Prop := w1 = w2 \/ (exists l, w1 = wl w2 l /\ dead w2 /\ 0 <= l < 2 ^ 32).
Definition hrel {A} (rh : hres A) (rp : ares A) : Prop :=
  match rh, rp with
  | HRun a x, ARun a' w2 => a = a' /\ srel (fst x) w2
  | HLeave x, ALeave w2 => srel (fst x) w2
  | HRet rc x, ARet rc' w2 => rc = rc' /\ srel (fst x) w2
  | _, _ => False
  end.
Definition hsim {A} (mh : AMH A) (m : AM A) : Prop := forall w1 w2 hd, srel w1 w2 -> hrel (mh (w1, hd)) (m w2).

Lemma srel_refl : forall w, srel w w.
Proof. intros w. left. reflexivity. Qed.
Lemma srel_off : forall w l, dead w -> 0 <= l < 2 ^ 32 -> srel (wl w l) w.
Proof. intros w l D L. right. exists l. split; [reflexivity| split; assumption]. Qed.
Lemma wl_self : forall w, wl w (is_length (w_s w)) = w.
Proof. intros [[] c r]. reflexivity. Qed.
(** the header side at length L: L is the plain length (then the two are equal) or a u32 *)
Lemma srel_len_r : forall L w1 w, w1 = wl w L -> (L = is_length (w_s w) \/ 0 <= L < 2 ^ 32) -> dead w -> srel w1 w.
Proof. intros L w1 w -> [->| R] D; [rewrite wl_self; apply srel_refl| apply srel_off; assumption]. Qed.
Lemma hrel_refl : forall {A} (m : AM A) w hd,
  hrel (match m w with ARun a w' => HRun a (w', hd) | ALeave w' => HLeave (w', hd) | ARet rc w' => HRet rc (w', hd) end) (m w).
Proof. intros A m w hd. destruct (m w); cbn [hrel fst]; repeat split; apply srel_refl. Qed.

Lemma hsim_lift : forall {A} (m : AM A), lobP m -> hsim (hlift m) m.
Proof.
  intros A m H w1 w2 hd [<-|(l & -> & D & L)]; unfold hlift; [apply hrel_refl|].
  destruct (H w2 l D) as [E Dr]. rewrite E.
  destruct (m w2) as [a w'|w'|rc w']; cbn [rmap rstate hrel fst] in *; repeat split; apply srel_off; assumption.
Qed.
Lemma hsim_lift_lwr : forall {A} (m : AM A), lwr m -> hsim (hlift m) m.
Proof. intros A m H w1 w2 hd [<-|(l & -> & D)]; unfold hlift; [| rewrite H]; apply hrel_refl. Qed.

Lemma hsim_bind : forall {A B} (mh : AMH A) (m : AM A) (kh : A -> AMH B) (k : A -> AM B),
  hsim mh m -> (forall a, hsim (kh a) (k a)) -> hsim (hbind mh kh) (abind m k).
Proof.
  intros A B mh m kh k H K w1 w2 hd S. unfold hbind, abind. pose proof (H w1 w2 hd S) as R.
  destruct (mh (w1, hd)) as [a [w1' hd']|[w1' hd']|rc [w1' hd']]; destruct (m w2) as [a' w2'|w2'|rc' w2'];
    cbn [hrel fst] in R; try contradiction.
  - destruct R as [<- S']. apply K. exact S'.
  - exact R.
  - destruct R as [<- S']. split; [reflexivity| exact S'].
Qed.

Lemma hsim_head : forall {B} f (kh : AMH B) (k : AM B), hsim kh k -> hsim (hbind (head_upd f) (fun _ => kh)) k.
Proof. intros B f kh k H w1 w2 hd S. unfold hbind, head_upd. destruct (is_head (w_s w1) =? 0); apply H; exact S. Qed.
Lemma hsim_hgh : forall {B} (kh : gz_header -> AMH B) (k : AM B), (forall h, hsim (kh h) k) -> hsim (hbind hgh kh) k.
Proof. intros B kh k H w1 w2 hd S. unfold hbind, hgh. apply H. exact S. Qed.
Lemma hsim_ret : forall {A} (a : A), hsim (hret a) (aret a).
Proof. intros A a w1 w2 hd S. cbn. split; [reflexivity| exact S]. Qed.
Lemma hsim_leave : forall {A}, hsim (@hleave A) (@aleave A).
Proof. intros A w1 w2 hd S. exact S. Qed.
Lemma hsim_if : forall {A} (b : bool) mh1 mh2 (m1 m2 : AM A), hsim mh1 m1 -> hsim mh2 m2 ->
  hsim (if b then mh1 else mh2) (if b then m1 else m2).
Proof. intros A [|] mh1 mh2 m1 m2 H1 H2; assumption. Qed.

Lemma srel_s : forall w1 w2, srel w1 w2 -> w_s w1 = w_s w2 \/ exists l, w_s w1 = iset_length (w_s w2) l.
Proof. intros w1 w2 [<-|(l & -> & _)]; [left; reflexivity| right; exists l; reflexivity]. Qed.

Lemma hsim_hgs_id : forall {B} (kh : inflate_state -> AMH B) (k : inflate_state -> AM B),
  (forall s l, kh (iset_length s l) = kh s) -> (forall s, hsim (kh s) (k s)) ->
  hsim (hbind (hgs (fun s => s)) kh) (abind (gs (fun s => s)) k).
Proof.
  intros B kh k Hk H w1 w2 hd S. unfold hbind, abind, hgs, gs. cbn [fst].
  destruct (srel_s _ _ S) as [E|(l & E)]; rewrite E; [| rewrite Hk]; apply H; exact S.
Qed.
Lemma hsim_hgr : forall {B} (kh : iregs -> AMH B) (k : iregs -> AM B), (forall r, hsim (kh r) (k r)) ->
  hsim (hbind (hgr (fun r => r)) kh) (abind (gr (fun r => r)) k).
Proof.
  intros B kh k H w1 w2 hd S. unfold hbind, abind, hgr, gr. cbn [fst].
  destruct S as [<-|(l & -> & D)]; [apply H; left; reflexivity| apply H; right; exists l; split; [reflexivity| exact D]].
Qed.
(** (D above is dead /\ the range: the conjunction is rebuilt whole) *)
Lemma hsim_hgw : forall {B} (kh : iw -> AMH B) (k : iw -> AM B),
  (forall w l, kh (wl w l) = kh w) -> (forall w, hsim (kh w) (k w)) -> hsim (hbind hgw kh) (abind aget k).
Proof.
  intros B kh k Hk H w1 w2 hd S. unfold hbind, abind, hgw, aget. cbn [fst].
  destruct S as [<-|(l & -> & D)]; [apply H; left; reflexivity| rewrite Hk; apply H; right; exists l; split; [reflexivity| exact D]].
Qed.

(** header-side-only steps: reads of the state / world / header, and header stores *)
Lemma hsim_hgs_any : forall {A B} (f : inflate_state -> A) (kh : A -> AMH B) (k : AM B),
  (forall a, hsim (kh a) k) -> hsim (hbind (hgs f) kh) k.
Proof. intros A B f kh k H w1 w2 hd S. unfold hbind, hgs. apply H. exact S. Qed.
Lemma hsim_hgw_any : forall {B} (kh : iw -> AMH B) (k : AM B), (forall w, hsim (kh w) k) -> hsim (hbind hgw kh) k.
Proof. intros B kh k H w1 w2 hd S. unfold hbind, hgw. apply H. exact S. Qed.
Definition hnop (mh : AMH unit) : Prop := forall x, exists hd', mh x = HRun tt (fst x, hd').
Lemma hnop_ret : hnop (hret tt).
Proof. intros [w hd]. exists hd. reflexivity. Qed.
Lemma hnop_head : forall f, hnop (head_upd f).
Proof. intros f [w hd]. unfold head_upd. destruct (is_head (w_s w) =? 0); eexists; reflexivity. Qed.
Lemma hsim_hnop : forall {B} (mh : AMH unit) (kh : AMH B) (k : AM B), hnop mh -> hsim kh k -> hsim (hbind mh (fun _ => kh)) k.
Proof. intros B mh kh k N H w1 w2 hd S. unfold hbind. destruct (N (w1, hd)) as [hd' E]. rewrite E. apply H. exact S. Qed.
Lemma hnop_if : forall (b : bool) m1 m2, hnop m1 -> hnop m2 -> hnop (if b then m1 else m2).
Proof. intros [|] m1 m2 H1 H2; assumption. Qed.
Ltac hnop_t := first [exact hnop_ret | apply hnop_head
  | lazymatch goal with
    | |- hnop (if _ then _ else _) => apply hnop_if; hnop_t
    | |- hnop (match ?e with Some _ => _ | None => _ end) => destruct e; hnop_t
    | |- hnop _ => progress cbv zeta; hnop_t
    end].

(** the mode is known: after set_mode M, M dead *)
Definition hsimM {A} (M : Z) (mh : AMH A) (m : AM A) : Prop :=
  forall w1 w2 hd, srel w1 w2 -> is_mode (w_s w2) = M -> hrel (mh (w1, hd)) (m w2).
Lemma hsim_setmode : forall {B} M (kh : AMH B) (k : AM B),
  live_mode M = false -> InflateIeq.hlen_live M = false -> hsimM M kh k ->
  hsim (hbind (hlift (set_mode M)) (fun _ => kh)) (abind (set_mode M) (fun _ => k)).
Proof.
  intros B M kh k HM HL H w1 w2 hd S. unfold hbind, abind, hlift, set_mode, us, wset_s. cbn [w_s w_c w_r].
  destruct S as [<-|(l & -> & D & L)]; apply H; try reflexivity; [left; reflexivity|].
  right. exists l. split; [reflexivity| split; [split; [exact HM| intros _; exact HL]| exact L]].
Qed.

(** ** From EQUAL states: [heqv] (the results are equal too) and [hsimE] (the results are related) *)
Definition hrelE {A} (rh : hres A) (rp : ares A) : Prop :=
  match rh, rp with
  | HRun a x, ARun a' w2 => a = a' /\ fst x = w2
  | HLeave x, ALeave w2 => fst x = w2
  | HRet rc x, ARet rc' w2 => rc = rc' /\ fst x = w2
  | _, _ => False
  end.
Definition heqv {A} (mh : AMH A) (m : AM A) : Prop := forall w hd, hrelE (mh (w, hd)) (m w).
Definition hsimE {A} (mh : AMH A) (m : AM A) : Prop := forall w hd, hrel (mh (w, hd)) (m w).

Lemma hsim_at : forall {A} (mh : AMH A) (m : AM A) w1 w2 hd, hsim mh m -> srel w1 w2 -> hrel (mh (w1, hd)) (m w2).
Proof. intros A mh m w1 w2 hd H S. apply H. exact S. Qed.
Lemma hsimE_at : forall {A} (mh : AMH A) (m : AM A) w hd, hsimE mh m -> hrel (mh (w, hd)) (m w).
Proof. intros A mh m w hd H. apply H. Qed.
Lemma hsim_hsimE : forall {A} (mh : AMH A) (m : AM A), hsim mh m -> hsimE mh m.
Proof. intros A mh m H w hd. apply H. apply srel_refl. Qed.

Lemma heqv_lift : forall {A} (m : AM A), heqv (hlift m) m.
Proof. intros A m w hd. unfold hlift. destruct (m w); cbn [hrelE fst]; repeat split. Qed.
Lemma heqv_bind : forall {A B} (mh : AMH A) (m : AM A) (kh : A -> AMH B) (k : A -> AM B),
  heqv mh m -> (forall a, heqv (kh a) (k a)) -> heqv (hbind mh kh) (abind m k).
Proof.
  intros A B mh m kh k H K w hd. unfold hbind, abind. pose proof (H w hd) as R.
  destruct (mh (w, hd)) as [a [w1 hd1]|[w1 hd1]|rc [w1 hd1]]; destruct (m w) as [a' w2|w2|rc' w2];
    cbn [hrelE fst] in R |- *; try contradiction.
  - destruct R as [<- <-]. apply K.
  - exact R.
  - destruct R as [<- <-]. split; reflexivity.
Qed.
Lemma hsimE_bind : forall {A B} (mh : AMH A) (m : AM A) (kh : A -> AMH B) (k : A -> AM B),
  heqv mh m -> (forall a, hsimE (kh a) (k a)) -> hsimE (hbind mh kh) (abind m k).
Proof.
  intros A B mh m kh k H K w hd. unfold hbind, abind. pose proof (H w hd) as R.
  destruct (mh (w, hd)) as [a [w1 hd1]|[w1 hd1]|rc [w1 hd1]]; destruct (m w) as [a' w2|w2|rc' w2];
    cbn [hrelE hrel fst] in R |- *; try contradiction.
  - destruct R as [<- <-]. apply K.
  - subst. apply srel_refl.
  - destruct R as [<- <-]. split; [reflexivity| apply srel_refl].
Qed.
Lemma heqv_hgs : forall {A B} (f : inflate_state -> A) (kh : A -> AMH B) (k : A -> AM B),
  (forall a, heqv (kh a) (k a)) -> heqv (hbind (hgs f) kh) (abind (gs f) k).
Proof. intros A B f kh k H w hd. apply H. Qed.
Lemma heqv_hgr : forall {A B} (f : iregs -> A) (kh : A -> AMH B) (k : A -> AM B),
  (forall a, heqv (kh a) (k a)) -> heqv (hbind (hgr f) kh) (abind (gr f) k).
Proof. intros A B f kh k H w hd. apply H. Qed.
Lemma heqv_hgw : forall {B} (kh : iw -> AMH B) (k : iw -> AM B), (forall w, heqv (kh w) (k w)) -> heqv (hbind hgw kh) (abind aget k).
Proof. intros B kh k H w hd. apply H. Qed.
Lemma heqv_hgh : forall {B} (kh : gz_header -> AMH B) (k : AM B), (forall h, heqv (kh h) k) -> heqv (hbind hgh kh) k.
Proof. intros B kh k H w hd. apply H. Qed.
Lemma heqv_hgs_any : forall {A B} (f : inflate_state -> A) (kh : A -> AMH B) (k : AM B),
  (forall a, heqv (kh a) k) -> heqv (hbind (hgs f) kh) k.
Proof. intros A B f kh k H w hd. apply H. Qed.
Lemma heqv_hgw_any : forall {B} (kh : iw -> AMH B) (k : AM B), (forall w, heqv (kh w) k) -> heqv (hbind hgw kh) k.
Proof. intros B kh k H w hd. apply H. Qed.
Lemma heqv_hnop : forall {B} (mh : AMH unit) (kh : AMH B) (k : AM B), hnop mh -> heqv kh k -> heqv (hbind mh (fun _ => kh)) k.
Proof. intros B mh kh k N H w hd. unfold hbind. destruct (N (w, hd)) as [hd' E]. rewrite E. apply H. Qed.
Lemma hsimE_hnop : forall {B} (mh : AMH unit) (kh : AMH B) (k : AM B), hnop mh -> hsimE kh k -> hsimE (hbind mh (fun _ => kh)) k.
Proof. intros B mh kh k N H w hd. unfold hbind. destruct (N (w, hd)) as [hd' E]. rewrite E. apply H. Qed.
Lemma heqv_ret : forall {A} (a : A), heqv (hret a) (aret a).
Proof. intros A a w hd. split; reflexivity. Qed.
Lemma heqv_leave : forall {A}, heqv (@hleave A) (@aleave A).
Proof. intros A w hd. reflexivity. Qed.
Lemma heqv_if : forall {A} (b : bool) mh1 mh2 (m1 m2 : AM A), heqv mh1 m1 -> heqv mh2 m2 ->
  heqv (if b then mh1 else mh2) (if b then m1 else m2).
Proof. intros A [|] mh1 mh2 m1 m2 H1 H2; assumption. Qed.
Lemma hsimE_if : forall {A} (b : bool) mh1 mh2 (m1 m2 : AM A), hsimE mh1 m1 -> hsimE mh2 m2 ->
  hsimE (if b then mh1 else mh2) (if b then m1 else m2).
Proof. intros A [|] mh1 mh2 m1 m2 H1 H2; assumption. Qed.
Lemma hsimE_setmode : forall {B} M (kh : AMH B) (k : AM B), hsimM M kh k ->
  hsimE (hbind (hlift (set_mode M)) (fun _ => kh)) (abind (set_mode M) (fun _ => k)).
Proof.
  intros B M kh k H w hd. unfold hbind, abind, hlift, set_mode, us, wset_s. cbn [w_s w_c w_r].
  apply H; [apply srel_refl| reflexivity].
Qed.

(** monad associativity, one side at a time *)
Lemma hbind_assoc : forall {A B C} (mh : AMH A) (kh1 : A -> AMH B) (kh2 : B -> AMH C) x,
  hbind (hbind mh kh1) kh2 x = hbind mh (fun a => hbind (kh1 a) kh2) x.
Proof. intros A B C mh kh1 kh2 x. unfold hbind. destruct (mh x); reflexivity. Qed.
Lemma abind_assoc : forall {A B C} (m : AM A) (k1 : A -> AM B) (k2 : B -> AM C) w,
  abind (abind m k1) k2 w = abind m (fun a => abind (k1 a) k2) w.
Proof. intros A B C m k1 k2 w. unfold abind. destruct (m w); reflexivity. Qed.
Lemma hsim_assoc_l : forall {A B C} (mh : AMH A) (kh1 : A -> AMH B) (kh2 : B -> AMH C) (m : AM C),
  hsim (hbind mh (fun a => hbind (kh1 a) kh2)) m -> hsim (hbind (hbind mh kh1) kh2) m.
Proof. intros A B C mh kh1 kh2 m H w1 w2 hd S. rewrite hbind_assoc. apply H. exact S. Qed.
Lemma hsim_assoc_r : forall {A B C} (mh : AMH C) (m : AM A) (k1 : A -> AM B) (k2 : B -> AM C),
  hsim mh (abind m (fun a => abind (k1 a) k2)) -> hsim mh (abind (abind m k1) k2).
Proof. intros A B C mh m k1 k2 H w1 w2 hd S. rewrite abind_assoc. apply H. exact S. Qed.
Lemma hsimE_assoc_l : forall {A B C} (mh : AMH A) (kh1 : A -> AMH B) (kh2 : B -> AMH C) (m : AM C),
  hsimE (hbind mh (fun a => hbind (kh1 a) kh2)) m -> hsimE (hbind (hbind mh kh1) kh2) m.
Proof. intros A B C mh kh1 kh2 m H w hd. rewrite hbind_assoc. apply H. Qed.
Lemma hsimE_assoc_r : forall {A B C} (mh : AMH C) (m : AM A) (k1 : A -> AM B) (k2 : B -> AM C),
  hsimE mh (abind m (fun a => abind (k1 a) k2)) -> hsimE mh (abind (abind m k1) k2).
Proof. intros A B C mh m k1 k2 H w hd. rewrite abind_assoc. apply H. Qed.
Lemma hsimE_hgs : forall {A B} (f : inflate_state -> A) (kh : A -> AMH B) (k : A -> AM B),
  (forall a, hsimE (kh a) (k a)) -> hsimE (hbind (hgs f) kh) (abind (gs f) k).
Proof. intros A B f kh k H w hd. apply H. Qed.

(** a length write on both sides: whatever the offset, the states are equal after it *)
Lemma hrel_lwr_bind : forall {A B} (m : AM A) (kh : A -> AMH B) (k : A -> AM B) w l hd,
  lwr m -> (forall a, hsimE (kh a) (k a)) -> hrel (hbind (hlift m) kh (wl w l, hd)) (abind m k w).
Proof.
  intros A B m kh k w l hd L K. unfold hbind, abind, hlift. cbv beta iota. rewrite L.
  destruct (m w) as [a w'|w'|rc w']; cbn [hrel fst]; [apply K| apply srel_refl| split; [reflexivity| apply srel_refl]].
Qed.
Lemma hsim_lwr_bind : forall {A B} (m : AM A) (kh : A -> AMH B) (k : A -> AM B),
  lwr m -> (forall a, hsimE (kh a) (k a)) -> hsim (hbind (hlift m) kh) (abind m k).
Proof.
  intros A B m kh k L K w1 w2 hd [->|(l & -> & _)]; [| apply hrel_lwr_bind; assumption].
  unfold hbind, abind, hlift. cbv beta iota.
  destruct (m w2) as [a w'|w'|rc w']; cbn [hrel fst]; [apply K| apply srel_refl| split; [reflexivity| apply srel_refl]].
Qed.

Ltac heqv_t := first [assumption | heqv_t0]
with heqv_t0 :=
  lazymatch goal with
  | |- heqv (hbind (hgs ?f) _) (abind (gs ?f) _) => apply heqv_hgs; intros ?; heqv_t
  | |- heqv (hbind (hgs _) _) _ => apply heqv_hgs_any; intros ?; heqv_t
  | |- heqv (hbind (hgr ?f) _) (abind (gr ?f) _) => apply heqv_hgr; intros ?; heqv_t
  | |- heqv (hbind hgh _) _ => apply heqv_hgh; intros ?; heqv_t
  | |- heqv (hbind hgw _) (abind aget _) => apply heqv_hgw; intros ?; heqv_t
  | |- heqv (hbind hgw _) _ => apply heqv_hgw_any; intros ?; heqv_t
  | |- heqv (hbind ?mh (fun _ => _)) (abind _ _) => first [apply heqv_bind; [heqv_t| intros ?; heqv_t]
                                                          | apply heqv_hnop; [hnop_t| heqv_t]]
  | |- heqv (hbind ?mh (fun _ => _)) _ => apply heqv_hnop; [hnop_t| heqv_t]
  | |- heqv (hbind _ _) (abind _ _) => apply heqv_bind; [heqv_t| intros ?; heqv_t]
  | |- heqv (if _ then _ else _) (if _ then _ else _) => apply heqv_if; heqv_t
  | |- heqv (match ?e with pair _ _ => _ end) _ => destruct e; heqv_t
  | |- heqv _ (match ?e with pair _ _ => _ end) => destruct e; heqv_t
  | |- heqv (hret _) (aret _) => apply heqv_ret
  | |- heqv hleave aleave => apply heqv_leave
  | |- heqv (hlift _) _ => apply heqv_lift
  | |- heqv (hus _) _ => unfold hus; apply heqv_lift
  | |- heqv (hur _) _ => unfold hur; apply heqv_lift
  | |- heqv _ _ => progress cbv zeta; heqv_t
  end.

Ltac hlob := first [apply hsim_lift; lob_t | apply hsim_lift_lwr; apply lwr_us; intros ? ?; reflexivity].
Ltac hsim_t := first [assumption | hsim_t0]
with hsim_t0 :=
  lazymatch goal with
  | |- hsim (hbind (hbind _ _) _) _ => apply hsim_assoc_l; cbv beta; hsim_t
  | |- hsim _ (abind (abind _ _) _) => apply hsim_assoc_r; cbv beta; hsim_t
  | |- hsim (hbind (hgs (fun s => s)) _) (abind (gs (fun s => s)) _) => apply hsim_hgs_id; [intros ? ?; reflexivity| intros ?; hsim_t]
  | |- hsim (hbind (hgs _) _) (abind (gs _) _) => apply hsim_bind; [hlob| intros ?; hsim_t]
  | |- hsim (hbind (hgs _) _) _ => apply hsim_hgs_any; intros ?; hsim_t
  | |- hsim (hbind (hgr (fun r => r)) _) (abind (gr (fun r => r)) _) => apply hsim_hgr; intros ?; hsim_t
  | |- hsim (hbind hgh _) _ => apply hsim_hgh; intros ?; hsim_t
  | |- hsim (hbind hgw _) (abind aget _) => apply hsim_hgw; [intros ? ?; reflexivity| intros ?; hsim_t]
  | |- hsim (hbind hgw _) _ => apply hsim_hgw_any; intros ?; hsim_t
  | |- hsim (hbind (hlift (set_mode ?M)) (fun _ => _)) (abind (set_mode ?M) (fun _ => _)) =>
      first [apply hsim_bind; [hlob| intros ?; hsim_t] | apply hsim_setmode; [reflexivity| reflexivity| hsim_t]]
  | |- hsim (hbind (hus _) _) (abind (us _) _) =>
      first [apply hsim_bind; [hsim_t| intros ?; hsim_t]
            | unfold hus; apply hsim_lwr_bind; [apply lwr_us; intros ? ?; reflexivity| intros ?; hsimE_t]]
  | |- hsim (hbind ?mh (fun _ => _)) (abind _ _) => first [apply hsim_bind; [hsim_t| intros ?; hsim_t]
                                                          | apply hsim_hnop; [hnop_t| hsim_t]]
  | |- hsim (hbind ?mh (fun _ => _)) _ => apply hsim_hnop; [hnop_t| hsim_t]
  | |- hsim (hbind _ _) (abind _ _) => apply hsim_bind; [hsim_t| intros ?; hsim_t]
  | |- hsim (if _ then _ else _) (if _ then _ else _) => apply hsim_if; hsim_t
  | |- hsim (match ?e with pair _ _ => _ end) _ => destruct e; hsim_t
  | |- hsim _ (match ?e with pair _ _ => _ end) => destruct e; hsim_t
  | |- hsim (hret _) (aret _) => apply hsim_ret
  | |- hsim hleave aleave => apply hsim_leave
  | |- hsim (hlift _) _ => hlob
  | |- hsim (hus _) _ => unfold hus; hlob
  | |- hsim (hur _) _ => unfold hur; hlob
  end
with hsimE_t := first [assumption | hsimE_t0 | apply hsim_hsimE; hsim_t]
with hsimE_t0 :=
  lazymatch goal with
  | |- hsimE (hbind (hbind _ _) _) _ => apply hsimE_assoc_l; cbv beta; hsimE_t
  | |- hsimE _ (abind (abind _ _) _) => apply hsimE_assoc_r; cbv beta; hsimE_t
  | |- hsimE (hbind (hgs ?f) _) (abind (gs ?f) _) => apply hsimE_hgs; intros ?; hsimE_t
  | |- hsimE (hbind (hlift (set_mode ?M)) (fun _ => _)) (abind (set_mode ?M) (fun _ => _)) => apply hsimE_setmode; hsim_t
  | |- hsimE (hbind ?mh (fun _ => _)) (abind _ _) => first [apply hsimE_bind; [heqv_t| intros ?; hsimE_t]
                                                           | apply hsimE_hnop; [hnop_t| hsimE_t]]
  | |- hsimE (hbind ?mh (fun _ => _)) _ => apply hsimE_hnop; [hnop_t| hsimE_t]
  | |- hsimE (hbind _ _) (abind _ _) => apply hsimE_bind; [heqv_t| intros ?; hsimE_t]
  | |- hsimE (if _ then _ else _) (if _ then _ else _) => apply hsimE_if; hsimE_t
  end.

(** reads of the length-free fields through the length setter *)
Lemma is_flags_len : forall s l, is_flags (iset_length s l) = is_flags s.
Proof. reflexivity. Qed.
Lemma is_head_len : forall s l, is_head (iset_length s l) = is_head s.
Proof. reflexivity. Qed.
Lemma is_mode_len : forall s l, is_mode (iset_length s l) = is_mode s.
Proof. reflexivity. Qed.
Lemma is_length_len : forall s l, is_length (iset_length s l) = l.
Proof. reflexivity. Qed.
Lemma hcrc_on_len : forall s l, hcrc_on (iset_length s l) = hcrc_on s.
Proof. reflexivity. Qed.

(** in a dead state, the related header-side state is the plain one at some length *)
Lemma srel_dead : forall w1 w2, srel w1 w2 -> exists l, w1 = wl w2 l /\ (l = is_length (w_s w2) \/ 0 <= l < 2 ^ 32).
Proof.
  intros w1 w2 [->|(l & -> & _ & L)]; [| exists l; split; [reflexivity| right; exact L]].
  exists (is_length (w_s w2)). split; [symmetry; apply wl_self| left; reflexivity].
Qed.

(** scan_store's length is the one it started from, or a u32 it stored *)
Lemma loopZ_inv : forall {A} (P : A -> Prop) n (f : A -> bool * A) a,
  P a -> (forall a, P a -> P (snd (f a))) -> P (loopZ n f a).
Proof.
  intros A P n f a Pa Hf. unfold loopZ. rewrite iterZ_nat. revert a Pa.
  induction (Z.to_nat n) as [|k IH]; intros a Pa; cbn [iterK_nat]; [exact Pa|].
  specialize (Hf a Pa). destruct (f a) as [[|] a']; cbv beta iota; cbn [snd] in Hf; [apply IH|]; exact Hf.
Qed.
Lemma scan_store_len : forall input next have dostore length buf max,
  snd (fst (scan_store input next have dostore length buf max)) = length
  \/ 0 <= snd (fst (scan_store input next have dostore length buf max)) < 2 ^ 32.
Proof.
  intros input next have dostore length buf max. unfold scan_store.
  apply (loopZ_inv (fun st : Z * Z * Z * option (list Z) => snd (fst st) = length \/ 0 <= snd (fst st) < 2 ^ 32));
    [left; reflexivity|].
  intros [[[copy x] len0] buf0] H. cbn [fst snd] in H.
  destruct dostore, buf0 as [l0|]; try destruct (len0 <? max); cbn [fst snd]; first [exact H| right; apply wrap32_range].
Qed.

(** ** NAME / COMMENT: scan_store's (copy, len) is scan_zero's *)
Lemma iterK_nat_map : forall {A A' B B'} n (f : A -> A + B) (g : A' -> A' + B') (p : A -> A') (q : B -> B') a,
  (forall a, g (p a) = match f a with inl a' => inl (p a') | inr b => inr (q b) end) ->
  iterK_nat n g (p a) = match iterK_nat n f a with inl a' => inl (p a') | inr b => inr (q b) end.
Proof.
  intros A A' B B' n. induction n as [|n IH]; intros f g p q a H; [reflexivity|].
  cbn [iterK_nat]. rewrite H. destruct (f a) as [a'|b]; [apply IH; exact H| reflexivity].
Qed.

Lemma loopZ_map : forall {A A'} n (f : A -> bool * A) (g : A' -> bool * A') (p : A -> A') a,
  (forall a, g (p a) = (fst (f a), p (snd (f a)))) -> loopZ n g (p a) = p (loopZ n f a).
Proof.
  intros A A' n f g p a H. unfold loopZ. rewrite !iterZ_nat.
  rewrite (iterK_nat_map _ (fun a => let '(c, a') := f a in if c then inl a' else inr a')
                          (fun a => let '(c, a') := g a in if c then inl a' else inr a') p p a).
  - destruct (iterK_nat _ _ a); reflexivity.
  - intros a0. rewrite H. destruct (f a0) as [[|] a']; reflexivity.
Qed.

Lemma scan_store_proj : forall input next have dostore length buf max,
  fst (fst (scan_store input next have dostore length buf max)) = scan_zero input next have.
Proof.
  intros input next have dostore length buf max. unfold scan_store, scan_zero. symmetry.
  apply (loopZ_map have _ _ (fun st : Z * Z * Z * option (list Z) => fst (fst st)) (0, 0, length, buf)).
  intros [[[copy x] len0] buf0]. destruct dostore, buf0 as [l0|]; try destruct (len0 <? max); reflexivity.
Qed.

(** NAME / COMMENT's scan, in a mode where length is dead: hname_like may count length, name_like does not *)
Lemma hsimM_bind : forall {A B} M (mh : AMH A) (m : AM A) (kh : A -> AMH B) (k : A -> AM B),
  hsimM M mh m -> (forall a, hsim (kh a) (k a)) -> hsimM M (hbind mh kh) (abind m k).
Proof.
  intros A B M mh m kh k H K w1 w2 hd S EM. unfold hbind, abind. pose proof (H w1 w2 hd S EM) as R.
  destruct (mh (w1, hd)) as [a [w1' hd']|[w1' hd']|rc [w1' hd']]; destruct (m w2) as [a' w2'|w2'|rc' w2'];
    cbn [hrel fst] in R; try contradiction.
  - destruct R as [<- S']. apply K. exact S'.
  - exact R.
  - destruct R as [<- S']. split; [reflexivity| exact S'].
Qed.
Lemma hsim_hsimM : forall {A} M (mh : AMH A) (m : AM A), hsim mh m -> hsimM M mh m.
Proof. intros A M mh m H w1 w2 hd S _. apply H. exact S. Qed.

(** one-step evaluation of the monad plumbing (cbv: cbn refolds a constant whose unfolding is stuck on a match) *)
Ltac red_h := cbv beta iota zeta delta [hbind abind hgs gs hgr gr hgw aget hgh hret aret hleave aleave hlift hus hur
                                        us ur head_upd wset_s wset_r wl w_s w_c w_r fst snd crc_input]; cbn [negb andb orb].
(** close [hrel] of two results whose states differ in length only, the plain one dead (D) *)
(** R: the header-side length is the plain one or a u32 (Rl: after a store, the stored-to length is the start or a u32) *)
Ltac hfin R D := cbn [hrel fst]; first [refine (conj eq_refl _) | idtac];
  eapply srel_len_r; [reflexivity
                     | first [exact R | match goal with Rl : _ = _ \/ _ |- _ =>
                                          destruct Rl as [Rl|Rl]; [rewrite Rl; exact R| right; exact Rl] end]
                     | exact D].

Lemma name_like_dead : forall flag getb getmax setb w1 w2 hd, srel w1 w2 -> dead w2 ->
  hrel (hname_like flag getb getmax setb (w1, hd)) (name_like flag w2).
Proof.
  intros flag getb getmax setb w1 w2 hd S D.
  destruct (srel_dead _ _ S) as (l & -> & R). clear S.
  destruct w2 as [s c r]. unfold dead in D. cbn [w_s] in D, R.
  unfold hname_like, name_like. red_h. rewrite ?is_flags_len.
  destruct (negb (Z.land (is_flags s) flag =? 0)).
  2: { rewrite ?is_head_len. destruct (is_head s =? 0); red_h; cbn [hrel]; hfin R D. }
  destruct (ir_have r =? 0).
  1: { red_h. hfin R D. }
  rewrite ?is_head_len, ?is_length_len, ?hcrc_on_len.
  rewrite <- (scan_store_proj (ic_input c) (ir_next r) (ir_have r) (negb (is_head s =? 0)) l (getb hd) (getmax hd)).
  pose proof (scan_store_len (ic_input c) (ir_next r) (ir_have r) (negb (is_head s =? 0)) l (getb hd) (getmax hd)) as Rl.
  revert Rl. destruct (scan_store _ _ _ _ _ _ _) as [[[copy len] length'] buf']. intros Rl. cbn [fst snd] in Rl. red_h.
  destruct (is_head s =? 0) eqn:EH; red_h; rewrite ?is_head_len, ?EH, ?hcrc_on_len; red_h;
    destruct (hcrc_on s); red_h; destruct (negb (len =? 0)); red_h; cbn [hrel];
    hfin R D.
Qed.
(** F1: at head 0, from equal states, the hooked scan stores nothing (dostore false): the same state *)
Lemma name_like_h0 : forall flag getb getmax setb w hd, is_head (w_s w) = 0 ->
  hrel (hname_like flag getb getmax setb (w, hd)) (name_like flag w).
Proof.
  intros flag getb getmax setb [s c r] hd H0. cbn [w_s] in H0.
  unfold hname_like, name_like. red_h.
  destruct (negb (Z.land (is_flags s) flag =? 0)).
  2: { rewrite H0. red_h. cbn [hrel fst]. repeat split; apply srel_refl. }
  destruct (ir_have r =? 0).
  1: { red_h. cbn [hrel fst]. repeat split; apply srel_refl. }
  rewrite <- (scan_store_proj (ic_input c) (ir_next r) (ir_have r) (negb (is_head s =? 0)) (is_length s) (getb hd) (getmax hd)).
  destruct (scan_store _ _ _ _ _ _ _) as [[[copy len] length'] buf']. cbn [fst snd]. red_h.
  rewrite H0. cbn [Z.eqb negb]. red_h.
  destruct (hcrc_on s); red_h; destruct (negb (len =? 0)); red_h; cbn [hrel fst]; repeat split; apply srel_refl.
Qed.
Lemma hsimM_name_like : forall M flag getb getmax setb,
  live_mode M = false -> hsimM M (hname_like flag getb getmax setb) (name_like flag).
Proof.
  intros M flag getb getmax setb HM w1 w2 hd S EM.
  destruct (Z.eq_dec (is_head (w_s w2)) 0) as [H0|Hn].
  - destruct S as [<- | (l & E & D & L)].
    + exact (name_like_h0 flag getb getmax setb w1 hd H0).
    + apply name_like_dead; [right; exists l; split; [exact E| split; [exact D| exact L]]| exact D].
  - apply name_like_dead; [exact S|].
    split; [rewrite EM; exact HM| intros X; exfalso; exact (Hn X)].
Qed.

(** pointwise steps (all by conversion) *)
Lemma hrel_hgs : forall {B} (kh : inflate_state -> AMH B) (k : inflate_state -> AM B) w1 w2 hd,
  hrel (kh (w_s w1) (w1, hd)) (k (w_s w2) w2) -> hrel (hbind (hgs (fun s => s)) kh (w1, hd)) (abind (gs (fun s => s)) k w2).
Proof. intros B kh k w1 w2 hd H. exact H. Qed.
Lemma hrel_hret : forall {A B} (a : A) (kh : A -> AMH B) (k : A -> AM B) w1 w2 hd,
  hrel (kh a (w1, hd)) (k a w2) -> hrel (hbind (hret a) kh (w1, hd)) (abind (aret a) k w2).
Proof. intros A B a kh k w1 w2 hd H. exact H. Qed.
Lemma hrel_hnop_l : forall {B} (mh : AMH unit) (kh : AMH B) (r : ares B) w hd,
  hnop mh -> (forall hd', hrel (kh (w, hd')) r) -> hrel (hbind mh (fun _ => kh) (w, hd)) r.
Proof. intros B mh kh r w hd N H. unfold hbind. destruct (N (w, hd)) as [hd' E]. rewrite E. apply H. Qed.
Lemma hrel_aret_r : forall {A B} (rh : hres B) (a : A) (k : A -> AM B) w, hrel rh (k a w) -> hrel rh (abind (aret a) k w).
Proof. intros A B rh a k w H. exact H. Qed.
Lemma hrel_setmode_pt : forall {B} M (kh : AMH B) (k : AM B) w l hd,
  hrel (kh (wl (wset_s w (iset_mode (w_s w) M)) l, hd)) (k (wset_s w (iset_mode (w_s w) M))) ->
  hrel (hbind (hlift (set_mode M)) (fun _ => kh) (wl w l, hd)) (abind (set_mode M) (fun _ => k) w).
Proof. intros B M kh k w l hd H. exact H. Qed.

Section HeadArms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma hsim_HCRC : hsim harm_HCRC arm_HCRC.
  Proof. unfold harm_HCRC, arm_HCRC. hsim_t. Qed.

  Lemma hsimM_COMMENT : hsimM COMMENT harm_COMMENT arm_COMMENT.
  Proof.
    pose proof hsim_HCRC as HC. unfold harm_COMMENT, arm_COMMENT.
    apply hsimM_bind; [apply hsimM_name_like; reflexivity| intros ok; hsim_t].
  Qed.
  Lemma hsimM_NAME : hsimM NAME harm_NAME arm_NAME.
  Proof.
    pose proof hsimM_COMMENT as HC. unfold harm_NAME, arm_NAME.
    apply hsimM_bind; [apply hsimM_name_like; reflexivity| intros ok; hsim_t].
  Qed.

  (** EXTRA is a live mode, so the two states are equal there; the head store is header-side only *)
  Lemma hsimM_EXTRA : hsimM EXTRA harm_EXTRA arm_EXTRA.
  Proof.
    pose proof hsimM_NAME as HN.
    intros w1 w2 hd S EM. destruct S as [-> | (l & -> & D & _)]; [| destruct D as [D _]; rewrite EM in D; discriminate D].
    apply hsimE_at. unfold harm_EXTRA, arm_EXTRA.
    apply hsimE_hgs. intros s. apply hsimE_bind; [heqv_t| intros ok; hsimE_t].
  Qed.

  (** EXTRA entered from an offset state with FEXTRA clear: the arm writes length 0 before anything reads it *)
  Lemma hrel_EXTRA_clear : forall w l hd, Z.land (is_flags (w_s w)) 1024 = 0 ->
    hrel (harm_EXTRA (wl w l, hd)) (arm_EXTRA w).
  Proof.
    pose proof hsimM_NAME as HN.
    intros w l hd EF. unfold harm_EXTRA, arm_EXTRA. apply hrel_hgs. cbv beta.
    change (w_s (wl w l)) with (iset_length (w_s w) l). rewrite is_flags_len, EF. cbn [negb Z.eqb].
    apply hrel_hret. cbv beta iota. unfold hus. apply hrel_lwr_bind; [apply lwr_us; intros ? ?; reflexivity| intros ?; hsimE_t].
  Qed.

  Lemma hsimM_EXLEN : hsimM EXLEN harm_EXLEN arm_EXLEN.
  Proof.
    pose proof hsimM_EXTRA as HX.
    intros w1 w2 hd S EM. unfold harm_EXLEN, arm_EXLEN. apply hrel_hgs. cbv beta.
    assert (D : dead w2) by (split; [rewrite EM; reflexivity| intros _; rewrite EM; reflexivity]).
    destruct (srel_dead _ _ S) as (l & -> & R). clear S.
    change (w_s (wl w2 l)) with (iset_length (w_s w2) l). rewrite ?is_flags_len, ?hcrc_on_len.
    destruct (Z.land (is_flags (w_s w2)) 1024 =? 0) eqn:EF; cbn [negb].
    - apply hrel_hnop_l; [hnop_t| intros hd']. apply hrel_aret_r. apply hrel_setmode_pt.
      apply hrel_EXTRA_clear. cbn [w_s wset_s]. apply Z.eqb_eq. exact EF.
    - (* FEXTRA set: NEEDBITS and HOLD keep the offset, the length write ends it, the rest runs from equal states *)
      eapply hsim_at; [| eapply srel_len_r; [reflexivity| exact R| exact D]].
      apply hsim_assoc_l. cbv beta. apply hsim_assoc_r. cbv beta.
      apply hsim_bind; [hlob| intros _].
      apply hsim_assoc_l. cbv beta. apply hsim_assoc_r. cbv beta.
      apply hsim_bind; [hlob| intros hold].
      apply hsim_assoc_l. cbv beta. apply hsim_assoc_r. cbv beta.
      unfold hus at 1. apply hsim_lwr_bind; [apply lwr_us; intros ? ?; reflexivity| intros _].
      apply hsimE_assoc_l. cbv beta. apply hsimE_assoc_r. cbv beta.
      apply hsimE_hnop; [hnop_t|].
      apply hsimE_assoc_l. cbv beta.
      apply hsimE_bind; [apply heqv_if; [apply heqv_lift| apply heqv_ret]| intros _].
      apply hsimE_bind; [apply heqv_lift| intros _].
      apply hsimE_setmode. exact HX.
  Qed.

  Lemma hsim_OS : hsim harm_OS arm_OS.
  Proof. pose proof hsimM_EXLEN as HE. unfold harm_OS, arm_OS. hsim_t. Qed.
  Lemma hsim_TIME : hsim harm_TIME arm_TIME.
  Proof. pose proof hsim_OS as HO. unfold harm_TIME, arm_TIME. hsim_t. Qed.
  Lemma hsim_FLAGS : hsim harm_FLAGS arm_FLAGS.
  Proof. pose proof hsim_TIME as HT. unfold harm_FLAGS, arm_FLAGS. hsim_t. Qed.
  Lemma hsim_HEAD : hsim (harm_HEAD iv) (arm_HEAD iv).
  Proof. unfold harm_HEAD, arm_HEAD. hsim_t. Qed.
End HeadArms.

(* ======================================================================== *)
(** ** The step (dispatch_h against dispatch) and the loop *)
(* ======================================================================== *)

Definition is_hdr (m : Z) : bool :=
  (m =? HEAD) || (m =? FLAGS) || (m =? TIME) || (m =? OS) || (m =? EXLEN) || (m =? EXTRA) || (m =? NAME) || (m =? COMMENT)
  || (m =? HCRC).

(** a lokP-shaped step, lifted *)
Lemma hrel_lok : forall (m : AM unit) w l hd, 0 <= l < 2 ^ 32 ->
  ((m (wl w l) = rmap (fun w' => wl w' l) (m w) /\ dead (rstate (m w))) \/ m (wl w l) = m w) ->
  hrel (hlift m (wl w l, hd)) (m w).
Proof.
  intros m w l hd L [[E Dr]|E]; unfold hlift; cbv beta iota; rewrite E; [| apply hrel_refl].
  destruct (m w) as [a w'|w'|rc w']; cbn [rmap rstate hrel fst] in *; repeat split; apply srel_off; assumption.
Qed.

Section Step.
  Variable iv : ivariant.
  Variable flush : Z.

  Ltac lok_arm X D :=
    lazymatch X with
    | DICTID => apply lok_DICTID | DICT => apply lok_DICT | TYPE => apply lok_TYPE
    | TYPEDO => apply (lobP_lokP _ (lob_TYPEDO iv flush)) | STORED => apply lok_STORED | TABLE => apply lok_TABLE
    | LENLENS => apply lok_LENLENS | CODELENS => apply lok_CODELENS | LEN_ => apply lok_LEN_ | LEN => apply lok_LEN
    | CHECK => apply lok_CHECK | LENGTH => apply lok_LENGTH | DONE => apply lok_DONE | BAD => apply lok_BAD
    | MEM => apply lok_MEM
    end; exact D.

  (** a non-header mode where length is dead: InflateArms.dispatch is lokP there *)
  Lemma lok_dispatch : forall w l, dead w -> is_hdr (is_mode (w_s w)) = false ->
    (dispatch iv flush (wl w l) = rmap (fun w' => wl w' l) (dispatch iv flush w) /\ dead (rstate (dispatch iv flush w)))
    \/ dispatch iv flush (wl w l) = dispatch iv flush w.
  Proof.
    intros w l D Hh. unfold dispatch, abind, gs. cbv beta iota zeta.
    change (is_mode (w_s (wl w l))) with (is_mode (w_s w)).
    repeat (lazymatch goal with
            | |- context [if is_mode (w_s w) =? ?X then _ else _] =>
                let E := fresh "E" in destruct (is_mode (w_s w) =? X) eqn:E; cbv beta iota;
                [ apply Z.eqb_eq in E;
                  first [ exfalso; unfold is_hdr in Hh; rewrite E in Hh; discriminate Hh
                        | exfalso; destruct D as [D0 _]; rewrite E in D0; discriminate D0
                        | lok_arm X D ]
                | ]
            end).
    apply lok_SYNC. exact D.
  Qed.

  Ltac hdr_case X E S Hh w1 w2 hd :=
    lazymatch X with
    | HEAD => exact (hsim_HEAD iv w1 w2 hd S)
    | FLAGS => exact (hsim_FLAGS w1 w2 hd S)
    | TIME => exact (hsim_TIME w1 w2 hd S)
    | OS => exact (hsim_OS w1 w2 hd S)
    | EXLEN => exact (hsimM_EXLEN w1 w2 hd S E)
    | EXTRA => exact (hsimM_EXTRA w1 w2 hd S E)
    | NAME => exact (hsimM_NAME w1 w2 hd S E)
    | COMMENT => exact (hsimM_COMMENT w1 w2 hd S E)
    | HCRC => exact (hsim_HCRC w1 w2 hd S)
    | _ => exfalso; rewrite E in Hh; discriminate Hh
    end.

  Lemma hsim_dispatch : hsim (dispatch_h iv flush) (dispatch iv flush).
  Proof.
    intros w1 w2 hd S.
    assert (EM : is_mode (w_s w1) = is_mode (w_s w2)) by (destruct S as [->|(l & -> & _)]; reflexivity).
    destruct (is_hdr (is_mode (w_s w2))) eqn:Hh.
    - unfold dispatch_h. apply hrel_hgs. cbv beta zeta. rewrite EM.
      unfold dispatch, abind, gs. cbv beta iota zeta.
      repeat (lazymatch goal with
              | |- context [if is_mode (w_s w2) =? ?X then _ else _] =>
                  let E := fresh "E" in destruct (is_mode (w_s w2) =? X) eqn:E; cbv beta iota;
                  [ apply Z.eqb_eq in E; hdr_case X E S Hh w1 w2 hd | ]
              end).
      exfalso. unfold is_hdr in Hh.
      repeat (match goal with E : (_ =? _) = false |- _ => rewrite E in Hh; clear E end). discriminate Hh.
    - (* a non-header mode: dispatch_h is hlift dispatch; the p side stays folded *)
      assert (Eh : dispatch_h iv flush (w1, hd) = hlift (dispatch iv flush) (w1, hd)).
      { pose proof Hh as Hh0. unfold is_hdr in Hh0. repeat rewrite Bool.orb_false_iff in Hh0.
        destruct Hh0 as ((((((((E1 & E2) & E3) & E4) & E5) & E6) & E7) & E8) & E9).
        unfold dispatch_h, hbind, hgs. cbv beta iota zeta delta [fst snd]. rewrite EM.
        rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9. reflexivity. }
      rewrite Eh. destruct S as [-> | (l & -> & D & L)].
      + unfold hlift. cbv beta iota. apply hrel_refl.
      + apply hrel_lok; [exact L|]. apply lok_dispatch; assumption.
  Qed.
End Step.

(** iterZ relates two runs whose steps are related *)
Lemma iterK_nat_rel : forall {A A' B B'} (R : A -> A' -> Prop) (Q : B -> B' -> Prop) n (f : A -> A + B) (g : A' -> A' + B') a a',
  (forall a a', R a a' -> match f a, g a' with inl x, inl x' => R x x' | inr b, inr b' => Q b b' | _, _ => False end) ->
  R a a' -> match iterK_nat n f a, iterK_nat n g a' with inl x, inl x' => R x x' | inr b, inr b' => Q b b' | _, _ => False end.
Proof.
  intros A A' B B' R Q n. induction n as [|n IH]; intros f g a a' H Ra; cbn [iterK_nat]; [exact Ra|].
  pose proof (H a a' Ra) as Ha. destruct (f a), (g a'); try contradiction; [apply IH; assumption| exact Ha].
Qed.
Lemma iterZ_rel : forall {A A' B B'} (R : A -> A' -> Prop) (Q : B -> B' -> Prop) n (f : A -> A + B) (g : A' -> A' + B')
                         (d : A -> B) (d' : A' -> B') a a',
  (forall a a', R a a' -> match f a, g a' with inl x, inl x' => R x x' | inr b, inr b' => Q b b' | _, _ => False end) ->
  (forall a a', R a a' -> Q (d a) (d' a')) -> R a a' -> Q (iterZ n f d a) (iterZ n g d' a').
Proof.
  intros A A' B B' R Q n f g d d' a a' H Hd Ra. rewrite !iterZ_nat.
  pose proof (iterK_nat_rel R Q (Z.to_nat n) f g a a' H Ra) as X.
  destruct (iterK_nat _ f a), (iterK_nat _ g a'); try contradiction; [apply Hd; exact X| exact X].
Qed.

Definition lrel (r1 : istop * hw) (r2 : istop * iw) : Prop := fst r1 = fst r2 /\ srel (fst (snd r1)) (snd r2).

Lemma hsim_loop : forall iv flush w1 w2 hd, srel w1 w2 -> lrel (inf_loop_h iv flush (w1, hd)) (inf_loop iv flush w2).
Proof.
  intros iv flush w1 w2 hd S. unfold inf_loop_h, inf_loop. cbn [fst].
  assert (Ec : w_c w1 = w_c w2) by (destruct S as [->|(l & -> & _)]; reflexivity).
  rewrite Ec.
  apply (iterZ_rel (fun x w => srel (fst x) w) lrel); [| | exact S].
  - intros [x1 h1] x2 Sx. cbn [fst] in Sx. cbv beta. pose proof (hsim_dispatch iv flush x1 x2 h1 Sx) as R.
    destruct (dispatch_h iv flush (x1, h1)) as [a [y1 g1]|[y1 g1]|rc [y1 g1]];
      destruct (dispatch iv flush x2) as [a' y2|y2|rc' y2]; cbn [hrel fst snd lrel] in R |- *; try contradiction.
    + exact (proj2 R).
    + split; [reflexivity| exact R].
    + destruct R as [<- R]. split; [reflexivity| exact R].
  - intros x w Sx. split; [reflexivity| exact Sx].
Qed.

(* ======================================================================== *)
(** ** The leave: inf_leave_h (the binary's order: totals, check and data_type before updatewindow; any hooks) against
       HarnessFacts.inf_leave_p (zlib's source order) *)
(* ======================================================================== *)

(** iset_length moves out of the other setters, and the other fields read through it (all by conversion over
    abstract values; rewriting keeps the checksum terms syntactically equal, so no conversion evaluates them) *)
Lemma hold_len : forall s l v, iset_hold (iset_length s l) v = iset_length (iset_hold s v) l.
Proof. reflexivity. Qed.
Lemma bits_len : forall s l v, iset_bits (iset_length s l) v = iset_length (iset_bits s v) l.
Proof. reflexivity. Qed.
Lemma total_len : forall s l v, iset_total (iset_length s l) v = iset_length (iset_total s v) l.
Proof. reflexivity. Qed.
Lemma mode_len : forall s l v, iset_mode (iset_length s l) v = iset_length (iset_mode s v) l.
Proof. reflexivity. Qed.
Lemma is_total_len : forall s l, is_total (iset_length s l) = is_total s.
Proof. reflexivity. Qed.
Lemma is_wrap_len : forall s l, is_wrap (iset_length s l) = is_wrap s.
Proof. reflexivity. Qed.
Lemma is_bits_len : forall s l, is_bits (iset_length s l) = is_bits s.
Proof. reflexivity. Qed.
Lemma is_last_len : forall s l, is_last (iset_length s l) = is_last s.
Proof. reflexivity. Qed.
Lemma is_wsize_len : forall s l, is_wsize (iset_length s l) = is_wsize s.
Proof. reflexivity. Qed.
Lemma is_wbits_len : forall s l, is_wbits (iset_length s l) = is_wbits s.
Proof. reflexivity. Qed.
Lemma is_window_blk_len : forall s l, is_window_blk (iset_length s l) = is_window_blk s.
Proof. reflexivity. Qed.
Lemma ucb_len : forall s l, UPDATE_CHECK_bytes (iset_length s l) = UPDATE_CHECK_bytes s.
Proof. reflexivity. Qed.
Lemma uw_fresh_len : forall s l b g, uw_fresh (iset_length s l) b g = iset_length (uw_fresh s b g) l.
Proof. reflexivity. Qed.
Lemma wsize_len : forall s l v, iset_wsize (iset_length s l) v = iset_length (iset_wsize s v) l.
Proof. reflexivity. Qed.
Lemma whave_len : forall s l v, iset_whave (iset_length s l) v = iset_length (iset_whave s v) l.
Proof. reflexivity. Qed.
Lemma wnext_len : forall s l v, iset_wnext (iset_length s l) v = iset_length (iset_wnext s v) l.
Proof. reflexivity. Qed.
Lemma window_len : forall s l v, iset_window (iset_length s l) v = iset_length (iset_window s v) l.
Proof. reflexivity. Qed.
Lemma is_whave_len : forall s l, is_whave (iset_length s l) = is_whave s.
Proof. reflexivity. Qed.
Lemma is_wnext_len : forall s l, is_wnext (iset_length s l) = is_wnext s.
Proof. reflexivity. Qed.
Lemma is_window_len : forall s l, is_window (iset_length s l) = is_window s.
Proof. reflexivity. Qed.
#[local] Hint Rewrite hold_len bits_len total_len check_len mode_len wsize_len whave_len wnext_len window_len
  is_total_len is_wrap_len is_check_len is_flags_len is_bits_len is_last_len is_mode_len is_wsize_len is_whave_len
  is_wnext_len is_window_len is_wbits_len is_window_blk_len is_length_len ucb_len uw_fresh_len : lendb.
(** the window fields through the window setters (uw_core's reads) *)
Section WinFields.
  Variables (s : inflate_state) (v : Z) (a : arr).
  Lemma wsize_wsize : is_wsize (iset_wsize s v) = v. Proof. reflexivity. Qed.
  Lemma wsize_whave : is_wsize (iset_whave s v) = is_wsize s. Proof. reflexivity. Qed.
  Lemma wsize_wnext : is_wsize (iset_wnext s v) = is_wsize s. Proof. reflexivity. Qed.
  Lemma wsize_window : is_wsize (iset_window s a) = is_wsize s. Proof. reflexivity. Qed.
  Lemma whave_wsize : is_whave (iset_wsize s v) = is_whave s. Proof. reflexivity. Qed.
  Lemma whave_whave : is_whave (iset_whave s v) = v. Proof. reflexivity. Qed.
  Lemma whave_wnext : is_whave (iset_wnext s v) = is_whave s. Proof. reflexivity. Qed.
  Lemma whave_window : is_whave (iset_window s a) = is_whave s. Proof. reflexivity. Qed.
  Lemma wnext_wsize : is_wnext (iset_wsize s v) = is_wnext s. Proof. reflexivity. Qed.
  Lemma wnext_whave : is_wnext (iset_whave s v) = is_wnext s. Proof. reflexivity. Qed.
  Lemma wnext_wnext : is_wnext (iset_wnext s v) = v. Proof. reflexivity. Qed.
  Lemma wnext_window : is_wnext (iset_window s a) = is_wnext s. Proof. reflexivity. Qed.
  Lemma window_wsize : is_window (iset_wsize s v) = is_window s. Proof. reflexivity. Qed.
  Lemma window_whave : is_window (iset_whave s v) = is_window s. Proof. reflexivity. Qed.
  Lemma window_wnext : is_window (iset_wnext s v) = is_window s. Proof. reflexivity. Qed.
  Lemma window_window : is_window (iset_window s a) = a. Proof. reflexivity. Qed.
  Lemma wbits_wsize : is_wbits (iset_wsize s v) = is_wbits s. Proof. reflexivity. Qed.
  Lemma wbits_whave : is_wbits (iset_whave s v) = is_wbits s. Proof. reflexivity. Qed.
  Lemma wbits_wnext : is_wbits (iset_wnext s v) = is_wbits s. Proof. reflexivity. Qed.
  Lemma wbits_window : is_wbits (iset_window s a) = is_wbits s. Proof. reflexivity. Qed.
End WinFields.
#[local] Hint Rewrite wsize_wsize wsize_whave wsize_wnext wsize_window whave_wsize whave_whave whave_wnext whave_window
  wnext_wsize wnext_whave wnext_wnext wnext_window window_wsize window_whave window_wnext window_window wbits_wsize
  wbits_whave wbits_wnext wbits_window : lendb.
(*      (         , BASE P2, the LET-CHAIN recipe): uw_core's let chain as named stages (HarnessFacts l.174, text verbatim),
   one let-free unfolding lemma, and ONE commutation lemma for any setter g that commutes with the window setters and keeps
   the window getters; uw_core_len / uw_core_total / uw_core_check are its instances (they zeta-expanded uw_core and
   autorewrote the exponential goal: 7-8 s u per sentence). *)
Definition hmb_uwA (s : inflate_state) : inflate_state :=
  if is_wsize s =? 0 then iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0 else s.
Definition hmb_uwT (s : inflate_state) (src : arr) (end_ : Z) : inflate_state :=
  let s := iset_window s (arr_blit (is_window s) 0 src (end_ - is_wsize s) (is_wsize s)) in
  iset_whave (iset_wnext s 0) (is_wsize s).
Definition hmb_uwF (s : inflate_state) (src : arr) (end_ copy : Z) : inflate_state :=
  let dist := wrap32 (is_wsize s - is_wnext s) in
  let dist := if copy <? dist then copy else dist in
  let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (end_ - copy) dist) in
  let copy := wrap32 (copy - dist) in
  if negb (copy =? 0) then
    let s := iset_window s (arr_blit (is_window s) 0 src (end_ - copy) copy) in
    iset_whave (iset_wnext s copy) (is_wsize s)
  else
    let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
    let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
    let s := if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s in
    s.
Lemma hmb_uw_core_stages : forall s src e cp,
  uw_core s src e cp = (if is_wsize (hmb_uwA s) <=? cp then hmb_uwT (hmb_uwA s) src e else hmb_uwF (hmb_uwA s) src e cp).
Proof. intros. reflexivity. Qed.
(* the setter g: keeps the window getters and commutes with the window setters (explicit premises) *)
Local Ltac hmb_uw_push Gws Gwh Gwn Gwi Gwb Cws Cwh Cwn Cwi :=
  repeat progress (rewrite ?Gws, ?Gwh, ?Gwn, ?Gwi, ?Gwb, ?Cws, ?Cwh, ?Cwn, ?Cwi).
Lemma hmb_uwA_comm : forall (g : inflate_state -> inflate_state),
  (forall s, is_wsize (g s) = is_wsize s) -> (forall s, is_whave (g s) = is_whave s) ->
  (forall s, is_wnext (g s) = is_wnext s) -> (forall s, is_window (g s) = is_window s) ->
  (forall s, is_wbits (g s) = is_wbits s) ->
  (forall s v, iset_wsize (g s) v = g (iset_wsize s v)) -> (forall s v, iset_whave (g s) v = g (iset_whave s v)) ->
  (forall s v, iset_wnext (g s) v = g (iset_wnext s v)) -> (forall s a, iset_window (g s) a = g (iset_window s a)) ->
  forall s, hmb_uwA (g s) = g (hmb_uwA s).
Proof.
  intros g Gws Gwh Gwn Gwi Gwb Cws Cwh Cwn Cwi s. unfold hmb_uwA. rewrite Gws, Gwb.
  destruct (is_wsize s =? 0); hmb_uw_push Gws Gwh Gwn Gwi Gwb Cws Cwh Cwn Cwi; reflexivity.
Qed.
Lemma hmb_uwT_comm : forall (g : inflate_state -> inflate_state),
  (forall s, is_wsize (g s) = is_wsize s) -> (forall s, is_whave (g s) = is_whave s) ->
  (forall s, is_wnext (g s) = is_wnext s) -> (forall s, is_window (g s) = is_window s) ->
  (forall s, is_wbits (g s) = is_wbits s) ->
  (forall s v, iset_wsize (g s) v = g (iset_wsize s v)) -> (forall s v, iset_whave (g s) v = g (iset_whave s v)) ->
  (forall s v, iset_wnext (g s) v = g (iset_wnext s v)) -> (forall s a, iset_window (g s) a = g (iset_window s a)) ->
  forall s src e, hmb_uwT (g s) src e = g (hmb_uwT s src e).
Proof. intros g Gws Gwh Gwn Gwi Gwb Cws Cwh Cwn Cwi s src e. unfold hmb_uwT. cbv zeta. hmb_uw_push Gws Gwh Gwn Gwi Gwb Cws Cwh Cwn Cwi. reflexivity. Qed.
Lemma hmb_uwF_comm : forall (g : inflate_state -> inflate_state),
  (forall s, is_wsize (g s) = is_wsize s) -> (forall s, is_whave (g s) = is_whave s) ->
  (forall s, is_wnext (g s) = is_wnext s) -> (forall s, is_window (g s) = is_window s) ->
  (forall s, is_wbits (g s) = is_wbits s) ->
  (forall s v, iset_wsize (g s) v = g (iset_wsize s v)) -> (forall s v, iset_whave (g s) v = g (iset_whave s v)) ->
  (forall s v, iset_wnext (g s) v = g (iset_wnext s v)) -> (forall s a, iset_window (g s) a = g (iset_window s a)) ->
  forall s src e cp, hmb_uwF (g s) src e cp = g (hmb_uwF s src e cp).
Proof.
  intros g Gws Gwh Gwn Gwi Gwb Cws Cwh Cwn Cwi s src e cp. unfold hmb_uwF. cbv zeta. hmb_uw_push Gws Gwh Gwn Gwi Gwb Cws Cwh Cwn Cwi.
  repeat (match goal with |- context [if ?b then _ else _] =>
            lazymatch b with context [if _ then _ else _] => fail | _ => destruct b end end;
          cbv beta iota; hmb_uw_push Gws Gwh Gwn Gwi Gwb Cws Cwh Cwn Cwi).
  all: reflexivity.
Qed.
Lemma hmb_uw_core_comm : forall (g : inflate_state -> inflate_state),
  (forall s, is_wsize (g s) = is_wsize s) -> (forall s, is_whave (g s) = is_whave s) ->
  (forall s, is_wnext (g s) = is_wnext s) -> (forall s, is_window (g s) = is_window s) ->
  (forall s, is_wbits (g s) = is_wbits s) ->
  (forall s v, iset_wsize (g s) v = g (iset_wsize s v)) -> (forall s v, iset_whave (g s) v = g (iset_whave s v)) ->
  (forall s v, iset_wnext (g s) v = g (iset_wnext s v)) -> (forall s a, iset_window (g s) a = g (iset_window s a)) ->
  forall s src e cp, uw_core (g s) src e cp = g (uw_core s src e cp).
Proof.
  intros g Gws Gwh Gwn Gwi Gwb Cws Cwh Cwn Cwi s src e cp.
  rewrite !hmb_uw_core_stages, (hmb_uwA_comm g Gws Gwh Gwn Gwi Gwb Cws Cwh Cwn Cwi), Gws.
  destruct (is_wsize (hmb_uwA s) <=? cp);
    [apply (hmb_uwT_comm g Gws Gwh Gwn Gwi Gwb Cws Cwh Cwn Cwi) | apply (hmb_uwF_comm g Gws Gwh Gwn Gwi Gwb Cws Cwh Cwn Cwi)].
Qed.

Lemma uw_core_len : forall s l src e cp, uw_core (iset_length s l) src e cp = iset_length (uw_core s src e cp) l.
Proof.   (*      (         ): an instance of hmb_uw_core_comm *)
  intros s l. apply (hmb_uw_core_comm (fun s => iset_length s l)); intros; reflexivity.
Qed.
#[local] Hint Rewrite uw_core_len : lendb.

(** the leave's pieces, in inf_leave_h's text *)
Definition lv_in (w : iw) : Z := let w := RESTORE w in wrap32 (ir_in (w_r w) - ic_avail_in (w_c w)).
Definition lv_out (w : iw) : Z := let w := RESTORE w in wrap32 (ir_out (w_r w) - ic_avail_out (w_c w)).
Definition lv_pre (w : iw) : inflate_state * icall :=
  let w := RESTORE w in
  let s := w_s w in let c := w_c w in let r := w_r w in
  let in_ := wrap32 (ir_in r - ic_avail_in c) in
  let out := wrap32 (ir_out r - ic_avail_out c) in
  let c := icset_total_in c (wrap64 (ic_total_in c + in_)) in
  let c := icset_total_out c (wrap64 (ic_total_out c + out)) in
  let s := iset_total s (wrap64 (is_total s + out)) in
  let '(s, c) :=
    if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) then
      let v := UPDATE_CHECK_bytes s (is_check s)
                 (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
      (iset_check s v, icset_adler c v)
    else (s, c) in
  let c := icset_data_type c
             (is_bits s + (if negb (is_last s =? 0) then 64 else 0) +
              (if is_mode s =? TYPE then 128 else 0) +
              (if (is_mode s =? LEN_) || (is_mode s =? COPY_) then 256 else 0)) in
  (s, c).
Definition lv_need (flush : Z) (w : iw) : bool :=
  let s := fst (lv_pre w) in
  negb (is_wsize s =? 0) || (negb (lv_out w =? 0) && (is_mode s <? BAD) && ((is_mode s <? CHECK) || negb (flush =? Z_FINISH))).
Definition lv_ret (flush : Z) (w : iw) : Z :=
  if (((lv_in w =? 0) && (lv_out w =? 0)) || (flush =? Z_FINISH)) && (ir_ret (w_r w) =? Z_OK)
  then Z_BUF_ERROR else ir_ret (w_r w).
(** the window step, with [a] the hooks' zalloc answer (asked only when there is no window yet) *)
Definition lv_so (flush : Z) (w : iw) (a : option (blk * (Z -> Z))) : option inflate_state :=
  if lv_need flush w then
    match is_window_blk (fst (lv_pre w)) with
    | Some _ => Some (uw_core (fst (lv_pre w)) (ic_outbuf (snd (lv_pre w))) (ic_next_out (snd (lv_pre w))) (lv_out w))
    | None => match a with
              | Some (b, g) => Some (uw_core (uw_fresh (fst (lv_pre w)) b g) (ic_outbuf (snd (lv_pre w)))
                                             (ic_next_out (snd (lv_pre w))) (lv_out w))
              | None => None
              end
    end
  else Some (fst (lv_pre w)).
Definition lv_fin (flush : Z) (w : iw) (so : option inflate_state) : inflate_state * ZRet :=
  match so with
  | None => (iset_mode (fst (lv_pre w)) MEM, zret_of_icall (snd (lv_pre w)) Z_MEM_ERROR)
  | Some s' => (s', zret_of_icall (snd (lv_pre w)) (lv_ret flush w))
  end.

Lemma sbind_ret : forall {St A B} (m : SM St A) (k : A -> SM St B) st a st',
  m st = MRet (a, st') -> sbind m k st = k a st'.
Proof. intros St A B m k st a st' H. unfold sbind. rewrite H. reflexivity. Qed.

(** updatewindow under any hooks, when it returns *)
Lemma updatewindow_ret : forall {St} (hooks : zhooks St) s src e cp st x st',
  updatewindow hooks s src e cp st = MRet (x, st') ->
  exists a, x = match is_window_blk s with
                | Some _ => Some (uw_core s src e cp)
                | None => match a with
                          | Some (b, g) => Some (uw_core (uw_fresh s b g) src e cp)
                          | None => None
                          end
                end.
Proof.
  intros St hooks s src e cp st x st' H. destruct (is_window_blk s) as [b0|] eqn:W.
  - assert (E : updatewindow hooks s src e cp st = MRet (Some (uw_core s src e cp), st)).
    { unfold updatewindow. rewrite W. rewrite (sbind_ret _ _ st (Some s) st) by reflexivity. apply uw_core_run. }
    rewrite E in H. injection H as <- _. exists None. reflexivity.
  - destruct (zalloc hooks (shl32 1 (is_wbits s)) 1 st) as [[a st1]| bs k | code | k] eqn:Z.
    + exists a.
      assert (E : updatewindow hooks s src e cp st
                  = MRet (match a with Some (b, g) => Some (uw_core (uw_fresh s b g) src e cp) | None => None end, st1)).
      { unfold updatewindow. rewrite W.
        rewrite (sbind_ret _ _ st (match a with Some (b, g) => Some (uw_fresh s b g) | None => None end) st1).
        - destruct a as [[b g]|]; [apply uw_core_run| reflexivity].
        - unfold sbind. rewrite Z. reflexivity. }
      rewrite E in H. injection H as <- _. reflexivity.
    + exfalso. unfold updatewindow, sbind in H. rewrite W in H. cbn beta in H. rewrite Z in H. cbn [mbind] in H. discriminate H.
    + exfalso. unfold updatewindow, sbind in H. rewrite W in H. cbn beta in H. rewrite Z in H. cbn [mbind] in H. discriminate H.
    + exfalso. unfold updatewindow, sbind in H. rewrite W in H. cbn beta in H. rewrite Z in H. cbn [mbind] in H. discriminate H.
Qed.

(*      (         , BASE P2): inf_leave_h_ret destructed updatewindow with eqn: and cbn'd H over the zeta-expanded leave
   (10.4 s u of Qed); these two lemmas do that step on small terms. *)
Lemma hmb_sbind_ret_inv : forall {St A B} (m : SM St A) (k : A -> SM St B) st x st',
  sbind m k st = MRet (x, st') -> exists a st1, m st = MRet (a, st1) /\ k a st1 = MRet (x, st').
Proof.
  intros St A B m k st x st' H. unfold sbind in H.
  destruct (m st) as [[a st1]| bs k' | c | k'] eqn:E; cbn [mbind fst snd] in H; try discriminate H.
  exists a, st1. split; [reflexivity | exact H].
Qed.

Lemma hmb_leave_step : forall {St} (hooks : zhooks St) (s : inflate_state) src e cp (fN : inflate_state * ZRet)
    (fS : inflate_state -> inflate_state * ZRet) st x st',
  sbind (updatewindow hooks s src e cp) (fun so => match so with None => sret fN | Some s' => sret (fS s') end) st
    = MRet (x, st') ->
  exists a, x = match match is_window_blk s with
                      | Some _ => Some (uw_core s src e cp)
                      | None => match a with
                                | Some (b, g) => Some (uw_core (uw_fresh s b g) src e cp)
                                | None => None
                                end
                      end with
                | None => fN
                | Some s' => fS s'
                end.
Proof.
  intros St hooks s src e cp fN fS st x st' H.
  apply hmb_sbind_ret_inv in H. destruct H as [so [st1 [U H]]].
  destruct (updatewindow_ret _ _ _ _ _ _ _ _ U) as [a Ea]. exists a. rewrite <- Ea.
  destruct so; cbv beta iota delta [sret] in H; injection H as <- _; reflexivity.
Qed.

(** inf_leave_h, when it returns: its window step answered by the hooks' zalloc *)
Lemma inf_leave_h_ret : forall {St} (hooks : zhooks St) flush w st x st',
  inf_leave_h hooks flush w st = MRet (x, st') -> exists a, x = lv_fin flush w (lv_so flush w a).
Proof.
  intros St hooks flush w st x st' H. unfold inf_leave_h in H. unfold lv_fin, lv_so, lv_need, lv_ret, lv_out, lv_in, lv_pre.
  cbv zeta in H |- *.
  match type of H with context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd] in H |- *.
  all: match type of H with context [if ?b then updatewindow _ _ _ _ _ else _] => destruct b end.
  - eapply hmb_leave_step in H. destruct H as [a Ea]. exists a. exact Ea.   (*      (         ): the window step on small terms *)
  - exists None. unfold sbind, sret in H. cbn [mbind fst snd] in H. injection H as <- _. reflexivity.
  - eapply hmb_leave_step in H. destruct H as [a Ea]. exists a. exact Ea.   (*      (         ): the window step on small terms *)
  - exists None. unfold sbind, sret in H. cbn [mbind fst snd] in H. injection H as <- _. reflexivity.
Qed.

(** uw_core touches only the window fields: it commutes with the totals / check setters and keeps the other fields *)
Section TotChk.
  Variables (s : inflate_state) (t v : Z) (a : arr).
  Lemma wsize_tot : iset_wsize (iset_total s t) v = iset_total (iset_wsize s v) t. Proof. reflexivity. Qed.
  Lemma whave_tot : iset_whave (iset_total s t) v = iset_total (iset_whave s v) t. Proof. reflexivity. Qed.
  Lemma wnext_tot : iset_wnext (iset_total s t) v = iset_total (iset_wnext s v) t. Proof. reflexivity. Qed.
  Lemma window_tot : iset_window (iset_total s t) a = iset_total (iset_window s a) t. Proof. reflexivity. Qed.
  Lemma wsize_chk : iset_wsize (iset_check s t) v = iset_check (iset_wsize s v) t. Proof. reflexivity. Qed.
  Lemma whave_chk : iset_whave (iset_check s t) v = iset_check (iset_whave s v) t. Proof. reflexivity. Qed.
  Lemma wnext_chk : iset_wnext (iset_check s t) v = iset_check (iset_wnext s v) t. Proof. reflexivity. Qed.
  Lemma window_chk : iset_window (iset_check s t) a = iset_check (iset_window s a) t. Proof. reflexivity. Qed.
  Lemma is_wsize_tot : is_wsize (iset_total s t) = is_wsize s. Proof. reflexivity. Qed.
  Lemma is_whave_tot : is_whave (iset_total s t) = is_whave s. Proof. reflexivity. Qed.
  Lemma is_wnext_tot : is_wnext (iset_total s t) = is_wnext s. Proof. reflexivity. Qed.
  Lemma is_window_tot : is_window (iset_total s t) = is_window s. Proof. reflexivity. Qed.
  Lemma is_wbits_tot : is_wbits (iset_total s t) = is_wbits s. Proof. reflexivity. Qed.
  Lemma is_wsize_chk : is_wsize (iset_check s t) = is_wsize s. Proof. reflexivity. Qed.
  Lemma is_whave_chk : is_whave (iset_check s t) = is_whave s. Proof. reflexivity. Qed.
  Lemma is_wnext_chk : is_wnext (iset_check s t) = is_wnext s. Proof. reflexivity. Qed.
  Lemma is_window_chk : is_window (iset_check s t) = is_window s. Proof. reflexivity. Qed.
  Lemma is_wbits_chk : is_wbits (iset_check s t) = is_wbits s. Proof. reflexivity. Qed.
End TotChk.
#[local] Hint Rewrite wsize_tot whave_tot wnext_tot window_tot is_wsize_tot is_whave_tot is_wnext_tot is_window_tot
  is_wbits_tot wsize_wsize wsize_whave wsize_wnext wsize_window whave_wsize whave_whave whave_wnext whave_window
  wnext_wsize wnext_whave wnext_wnext wnext_window window_wsize window_whave window_wnext window_window wbits_wsize
  wbits_whave wbits_wnext wbits_window : totdb.
#[local] Hint Rewrite wsize_chk whave_chk wnext_chk window_chk is_wsize_chk is_whave_chk is_wnext_chk is_window_chk
  is_wbits_chk wsize_wsize wsize_whave wsize_wnext wsize_window whave_wsize whave_whave whave_wnext whave_window
  wnext_wsize wnext_whave wnext_wnext wnext_window window_wsize window_whave window_wnext window_window wbits_wsize
  wbits_whave wbits_wnext wbits_window : chkdb.

Lemma uw_core_total : forall s t src e cp, uw_core (iset_total s t) src e cp = iset_total (uw_core s src e cp) t.
Proof.   (*      (         ): an instance of hmb_uw_core_comm *)
  intros s t. apply (hmb_uw_core_comm (fun s => iset_total s t)); intros; reflexivity.
Qed.
Lemma uw_core_check : forall s t src e cp, uw_core (iset_check s t) src e cp = iset_check (uw_core s src e cp) t.
Proof.   (*      (         ): an instance of hmb_uw_core_comm *)
  intros s t. apply (hmb_uw_core_comm (fun s => iset_check s t)); intros; reflexivity.
Qed.
Lemma uw_core_fields : forall s src e cp,
  is_total (uw_core s src e cp) = is_total s /\ is_check (uw_core s src e cp) = is_check s
  /\ is_wrap (uw_core s src e cp) = is_wrap s /\ is_flags (uw_core s src e cp) = is_flags s
  /\ is_bits (uw_core s src e cp) = is_bits s /\ is_last (uw_core s src e cp) = is_last s
  /\ is_mode (uw_core s src e cp) = is_mode s /\ is_length (uw_core s src e cp) = is_length s.
Proof.
  intros s src e cp. unfold uw_core. cbv zeta.
  repeat (match goal with |- context [if ?b then _ else _] =>
            lazymatch b with context [if _ then _ else _] => fail | _ => destruct b end end; cbv beta iota).
  all: repeat split; reflexivity.
Qed.

(** zlib's leave tail over a state the window step U produced, against the binary's order (lv_pre first) *)
Section UCB.
  (* InflateInvKit (under the E9z modules required above) makes it Global Opaque *)
  Local Transparent UPDATE_CHECK_bytes.
  Lemma ucb_eq : forall s1 s2, is_flags s1 = is_flags s2 -> UPDATE_CHECK_bytes s1 = UPDATE_CHECK_bytes s2.
  Proof. intros s1 s2 E. unfold UPDATE_CHECK_bytes. rewrite E. reflexivity. Qed.
End UCB.
Lemma is_check_total : forall s t, is_check (iset_total s t) = is_check s.
Proof. reflexivity. Qed.

Lemma leave_tail_U : forall flush w (U : inflate_state -> inflate_state),
  (forall s t, U (iset_total s t) = iset_total (U s) t) -> (forall s t, U (iset_check s t) = iset_check (U s) t) ->
  (forall s, is_total (U s) = is_total s) -> (forall s, is_wrap (U s) = is_wrap s) ->
  (forall s, is_check (U s) = is_check s) -> (forall s, is_flags (U s) = is_flags s) ->
  (forall s, is_bits (U s) = is_bits s) -> (forall s, is_last (U s) = is_last s) -> (forall s, is_mode (U s) = is_mode s) ->
  leave_tail flush (U (w_s (RESTORE w))) (w_c (RESTORE w)) (w_r (RESTORE w))
  = (U (fst (lv_pre w)), zret_of_icall (snd (lv_pre w)) (lv_ret flush w)).
Proof.
  intros flush w U Ht Hc Pt Pw Pc Pf Pb Pl Pm. unfold leave_tail, lv_pre, lv_ret, lv_in, lv_out. cbv zeta.
  rewrite Pt, <- Ht, Pw.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd].
  - rewrite Pc, (ucb_eq _ _ (Pf _)), <- Hc, Pb, Pl, Pm. reflexivity.
  - rewrite Pb, Pl, Pm. reflexivity.
Qed.

(** the leave's fields that zlib's order reads, through lv_pre *)
Lemma lv_pre_fields : forall w,
  is_wsize (fst (lv_pre w)) = is_wsize (w_s (RESTORE w)) /\ is_mode (fst (lv_pre w)) = is_mode (w_s (RESTORE w))
  /\ is_window_blk (fst (lv_pre w)) = is_window_blk (w_s (RESTORE w)) /\ is_wbits (fst (lv_pre w)) = is_wbits (w_s (RESTORE w))
  /\ is_length (fst (lv_pre w)) = is_length (w_s (RESTORE w))
  /\ ic_outbuf (snd (lv_pre w)) = ic_outbuf (w_c (RESTORE w)) /\ ic_next_out (snd (lv_pre w)) = ic_next_out (w_c (RESTORE w)).
Proof.
  intros w. unfold lv_pre. cbv zeta.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd]; repeat split; reflexivity.
Qed.

(** the two window tests agree when the exit's out / left are u32 (the plain loop's RINV) *)
Definition RG (w : iw) : Prop := 0 <= ir_left (w_r w) /\ ir_left (w_r w) <= ir_out (w_r w) /\ ir_out (w_r w) < 2 ^ 32.

Lemma lv_out_eqb : forall w, RG w -> (lv_out w =? 0) = (ir_out (w_r (RESTORE w)) =? ic_avail_out (w_c (RESTORE w))).
Proof.
  intros w (L1 & L2 & L3). unfold lv_out. cbv zeta.
  change (ic_avail_out (w_c (RESTORE w))) with (ir_left (w_r w)). change (ir_out (w_r (RESTORE w))) with (ir_out (w_r w)).
  rewrite wrap32_id by lia.
  destruct (Z.eqb_spec (ir_out (w_r w) - ir_left (w_r w)) 0), (Z.eqb_spec (ir_out (w_r w)) (ir_left (w_r w)));
    try reflexivity; exfalso; lia.
Qed.
Lemma lv_need_eq : forall flush w, RG w ->
  lv_need flush w = leave_need flush (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w)).
Proof.
  intros flush w G. unfold lv_need, leave_need. destruct (lv_pre_fields w) as (E1 & E2 & _).
  rewrite E1, E2, (lv_out_eqb w G). reflexivity.
Qed.

(** leave_tail_U's side conditions for the window steps U = uw_core (uw_fresh? s) .. *)
Ltac uwU_t :=
  first [ rewrite <- uw_core_total; reflexivity
        | rewrite <- uw_core_check; reflexivity
        | let F1 := fresh in let F2 := fresh in let F3 := fresh in let F4 := fresh in
          let F5 := fresh in let F6 := fresh in let F7 := fresh in let F8 := fresh in
          edestruct uw_core_fields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8);
          first [rewrite F1 | rewrite F2 | rewrite F3 | rewrite F4 | rewrite F5 | rewrite F6 | rewrite F7 | rewrite F8];
          reflexivity ].

(** same exit state: the binary's leave is zlib's, except on the denied grant *)
Lemma leave_same : forall flush w a, RG w -> lv_so flush w a <> None ->
  lv_fin flush w (lv_so flush w a) = fst (inf_leave_p a flush w).
Proof.
  intros flush w a G NN. destruct (lv_pre_fields w) as (_ & _ & Ewbk & _ & _ & Eob & Eno).
  revert NN. unfold lv_so. rewrite (lv_need_eq flush w G), Ewbk, Eob, Eno.
  unfold inf_leave_p. cbv zeta.
  destruct (leave_need flush _ _ _); [| intros _; cbv beta iota delta [fst lv_fin]; symmetry;
                                        apply (leave_tail_U flush w (fun s => s)); intros; reflexivity].
  destruct (is_window_blk (w_s (RESTORE w))) as [bw|].
  - intros _. cbv beta iota delta [fst lv_fin]. symmetry.
    apply (leave_tail_U flush w (fun s => uw_core s (ic_outbuf (w_c (RESTORE w))) (ic_next_out (w_c (RESTORE w))) (lv_out w)));
      intros; uwU_t.
  - destruct a as [[b g]|]; [intros _| intros NN; exfalso; apply NN; reflexivity].
    cbv beta iota delta [fst lv_fin]. symmetry.
    apply (leave_tail_U flush w
             (fun s => uw_core (uw_fresh s b g) (ic_outbuf (w_c (RESTORE w))) (ic_next_out (w_c (RESTORE w))) (lv_out w)));
      intros; uwU_t.
Qed.

(** the denied grant: zlib's leave returns MEM over the restored exit, without the totals / check *)
Lemma leave_none : forall flush w a, RG w -> lv_so flush w a = None ->
  fst (inf_leave_p a flush w) = (iset_mode (w_s (RESTORE w)) MEM, zret_of_icall (w_c (RESTORE w)) Z_MEM_ERROR).
Proof.
  intros flush w a G. destruct (lv_pre_fields w) as (_ & _ & Ewbk & _).
  unfold lv_so. rewrite (lv_need_eq flush w G), Ewbk. unfold inf_leave_p. cbv zeta.
  destruct (leave_need flush _ _ _); [| intros N; discriminate N].
  destruct (is_window_blk (w_s (RESTORE w))); [intros N; discriminate N|].
  destruct a as [[b g]|]; [intros N; discriminate N| intros _; reflexivity].
Qed.

(** the binary's leave at another length: the same, at that length *)
(*      (         , BASE P2, the LET-CHAIN recipe): lv_pre's text as stages (verbatim) and one unfolding lemma, so that
   lv_pre_len rewrites small terms (it autorewrote the zeta-expanded leave: 3.2 + 3.2 s u); and lv_pre's parts at wl w l
   by rewriting, not by conversion through lv_pre's pair (lv_fin_len_some / lv_so_len: 2.0-2.2 s u). *)
Definition hmb_lvp_c1 (c : icall) (r : iregs) : icall :=
  let in_ := wrap32 (ir_in r - ic_avail_in c) in
  let out := wrap32 (ir_out r - ic_avail_out c) in
  let c := icset_total_in c (wrap64 (ic_total_in c + in_)) in
  icset_total_out c (wrap64 (ic_total_out c + out)).
Definition hmb_lvp_ck (s : inflate_state) (c : icall) (out : Z) : inflate_state * icall :=
  if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) then
    let v := UPDATE_CHECK_bytes s (is_check s)
               (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
    (iset_check s v, icset_adler c v)
  else (s, c).
Definition hmb_lvp_dt (s : inflate_state) (c : icall) : icall :=
  icset_data_type c
    (is_bits s + (if negb (is_last s =? 0) then 64 else 0) +
     (if is_mode s =? TYPE then 128 else 0) +
     (if (is_mode s =? LEN_) || (is_mode s =? COPY_) then 256 else 0)).
Local Strategy opaque [icset_total_in icset_total_out icset_adler icset_data_type iset_total iset_check].
Lemma hmb_lv_pre_st : forall w,
  lv_pre w = (let '(s, c) := hmb_lvp_ck (iset_total (w_s (RESTORE w)) (wrap64 (is_total (w_s (RESTORE w)) + lv_out w)))
                                    (hmb_lvp_c1 (w_c (RESTORE w)) (w_r (RESTORE w))) (lv_out w) in (s, hmb_lvp_dt s c)).
Proof. intros. reflexivity. Qed.
Local Strategy transparent [icset_total_in icset_total_out icset_adler icset_data_type iset_total iset_check].
Lemma hmb_lvp_ck_len : forall s c o l, hmb_lvp_ck (iset_length s l) c o = (iset_length (fst (hmb_lvp_ck s c o)) l, snd (hmb_lvp_ck s c o)).
Proof.
  intros s c o l. unfold hmb_lvp_ck. rewrite is_wrap_len.
  destruct (negb (Z.land (is_wrap s) 4 =? 0) && negb (o =? 0)); [| reflexivity].
  cbv zeta. rewrite ucb_len, is_check_len, check_len. reflexivity.
Qed.
Lemma hmb_lvp_dt_len : forall s c l, hmb_lvp_dt (iset_length s l) c = hmb_lvp_dt s c.
Proof. intros. reflexivity. Qed.
Lemma hmb_lv_out_len : forall w l, lv_out (wl w l) = lv_out w.
Proof. intros. reflexivity. Qed.
Lemma hmb_lv_in_len : forall w l, lv_in (wl w l) = lv_in w.
Proof. intros. reflexivity. Qed.
Lemma hmb_lv_ret_len : forall flush w l, lv_ret flush (wl w l) = lv_ret flush w.
Proof. intros. unfold lv_ret. rewrite hmb_lv_in_len, hmb_lv_out_len. reflexivity. Qed.
Lemma hmb_lvp_fst_pair : forall {A B} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.
Lemma hmb_lvp_snd_pair : forall {A B} (a : A) (b : B), snd (a, b) = b. Proof. reflexivity. Qed.

Lemma lv_pre_len : forall w l, lv_pre (wl w l) = (iset_length (fst (lv_pre w)) l, snd (lv_pre w)).
Proof.   (*      (         ): through hmb_lv_pre_st, on the stages *)
  intros w l. rewrite !hmb_lv_pre_st, hmb_lv_out_len, lob_RESTORE. cbn [wl w_s w_c w_r].
  rewrite is_total_len, total_len, hmb_lvp_ck_len.
  match goal with |- context [hmb_lvp_ck ?a ?b ?o] => destruct (hmb_lvp_ck a b o) as [s c] end.
  cbv beta iota delta [fst snd]. rewrite hmb_lvp_dt_len. reflexivity.
Qed.
Lemma hmb_lv_pre_len_fst : forall w l, fst (lv_pre (wl w l)) = iset_length (fst (lv_pre w)) l.
Proof. intros. rewrite lv_pre_len. apply hmb_lvp_fst_pair. Qed.
Lemma hmb_lv_pre_len_snd : forall w l, snd (lv_pre (wl w l)) = snd (lv_pre w).
Proof. intros. rewrite lv_pre_len. apply hmb_lvp_snd_pair. Qed.
Lemma lv_need_len : forall flush w l, lv_need flush (wl w l) = lv_need flush w.
Proof.
  intros flush w l. unfold lv_need. cbv zeta. rewrite lv_pre_len. cbn [fst]. rewrite is_wsize_len, is_mode_len. reflexivity.
Qed.
Lemma lv_so_len : forall flush w l a, lv_so flush (wl w l) a = option_map (fun s => iset_length s l) (lv_so flush w a).
Proof.
  intros flush w l a. unfold lv_so.   (*      (         ): lv_pre's parts by rewriting *)
  rewrite lv_need_len, hmb_lv_pre_len_fst, hmb_lv_pre_len_snd, hmb_lv_out_len, is_window_blk_len.
  destruct (lv_need flush w); [| reflexivity].
  destruct (is_window_blk (fst (lv_pre w))); [rewrite uw_core_len; reflexivity|].
  destruct a as [[b g]|]; [rewrite uw_fresh_len, uw_core_len; reflexivity| reflexivity].
Qed.
Lemma lv_fin_len_some : forall flush w l s',
  lv_fin flush (wl w l) (Some (iset_length s' l)) = (iset_length s' l, snd (lv_fin flush w (Some s'))).
Proof.   (*      (         ): lv_pre's snd and lv_ret at wl w l by rewriting *)
  intros flush w l s'. unfold lv_fin. rewrite hmb_lv_pre_len_snd, hmb_lv_ret_len. reflexivity.
Qed.
(*      (         ): lv_so_mode .. lv_so_head under `expand [lv_so]`: a case split on lv_need in an unfolded
   lv_so hypothesis made the kernel unfold lv_need and lv_pre before lv_so (1.5 s u per split) *)
Lemma hmb_uwf_mode : forall s b g, is_mode (uw_fresh s b g) = is_mode s.
Proof. intros. reflexivity. Qed.
Local Strategy expand [lv_so].
Lemma lv_so_mode : forall flush w a s', lv_so flush w a = Some s' -> is_mode s' = is_mode (w_s w).
Proof.
  intros flush w a s' E. destruct (lv_pre_fields w) as (_ & Em & _). unfold lv_so in E.
  destruct (lv_need flush w); [| injection E as <-; exact Em].
  destruct (is_window_blk (fst (lv_pre w))).
  - injection E as <-. edestruct uw_core_fields as (_ & _ & _ & _ & _ & _ & F7 & _). rewrite F7. exact Em.
  - destruct a as [[b g]|]; [| discriminate E]. injection E as <-.
    edestruct uw_core_fields as (_ & _ & _ & _ & _ & _ & F7 & _). rewrite F7, hmb_uwf_mode. exact Em.
Qed.

Lemma uw_core_head : forall s src e cp, is_head (uw_core s src e cp) = is_head s.
Proof.
  intros s src e cp. unfold uw_core. cbv zeta.
  repeat (match goal with |- context [if ?b then _ else _] =>
            lazymatch b with context [if _ then _ else _] => fail | _ => destruct b end end; cbv beta iota).
  all: reflexivity.
Qed.
Lemma lv_pre_head : forall w, is_head (fst (lv_pre w)) = is_head (w_s (RESTORE w)).
Proof.
  intros w. unfold lv_pre. cbv zeta.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd]; reflexivity.
Qed.
Lemma lv_so_head : forall flush w a s', lv_so flush w a = Some s' -> is_head s' = is_head (w_s w).
Proof.
  intros flush w a s' E. pose proof (lv_pre_head w) as Eh. unfold lv_so in E.
  destruct (lv_need flush w); [| injection E as <-; exact Eh].
  destruct (is_window_blk (fst (lv_pre w))).
  - injection E as <-. rewrite uw_core_head. exact Eh.
  - destruct a as [[b g]|]; [| discriminate E]. injection E as <-.
    rewrite uw_core_head. destruct (fst (lv_pre w)); exact Eh.
Qed.
Local Strategy transparent [lv_so].

(* ======================================================================== *)
(** ** The bridge *)
(* ======================================================================== *)

(** the ruled relation (                   ): equal up to is_length, length equal where live_length holds, return equal;
    and the header-side length is the plain one or a u32 *)
Definition brel (h p : inflate_state * ZRet) : Prop :=
  iset_length (fst h) 0 = iset_length (fst p) 0
  /\ (InflateIeq.live_length (fst p) = true -> is_length (fst h) = is_length (fst p))
  /\ (is_length (fst h) = is_length (fst p) \/ 0 <= is_length (fst h) < 2 ^ 32)
  /\ snd h = snd p.
Lemma brel_refl : forall x, brel x x.
Proof. intros x. split; [reflexivity| split; [intros _; reflexivity| split; [left; reflexivity| reflexivity]]]. Qed.
Lemma brel_len : forall s z l, (l = is_length s \/ (InflateIeq.live_length s = false /\ 0 <= l < 2 ^ 32)) ->
  brel (iset_length s l, z) (s, z).
Proof.
  intros s z l H. unfold brel. cbn [fst snd]. split; [reflexivity|].
  destruct H as [-> | [D L]].
  - split; [intros _; reflexivity| split; [left; reflexivity| reflexivity]].
  - split; [intros X; rewrite D in X; discriminate X| split; [right; exact L| reflexivity]].
Qed.

(** F1 (SEQ_HLEN,                    , form                       ): the head-0 length tie of a hooked result against
    the plain one at NAME / COMMENT, where the hooked scan stores nothing. Not part of brel: J6U relates head-erased
    states with brel, and there head 0 does not mean no header *)
Definition htie (h p : inflate_state * ZRet) : Prop :=
  is_head (fst p) = 0 -> InflateIeq.hlen_live (is_mode (fst p)) = true -> is_length (fst h) = is_length (fst p).
Lemma htie_refl : forall x, htie x x. Proof. intros x _ _. reflexivity. Qed.
Lemma htie_len : forall s z l, (l = is_length s \/ (is_head s = 0 -> InflateIeq.hlen_live (is_mode s) = false)) ->
  htie (iset_length s l, z) (s, z).
Proof. intros s z l [-> | H] H0 HH; cbn [fst] in *; [reflexivity| rewrite (H H0) in HH; discriminate HH]. Qed.

(** the denied window grant (the ruled second disjunct): inflate_hm's post is inf_leave_h's None branch over its exit
    wh, inflate_p's is inf_leave_p's over its exit wp *)
Definition lv_denied (flush : Z) (wh wp : iw) (a : option (blk * (Z -> Z))) (x : inflate_state * ZRet) : Prop :=
  lv_so flush wh a = None
  /\ x = (iset_mode (fst (lv_pre wh)) MEM, zret_of_icall (snd (lv_pre wh)) Z_MEM_ERROR)
  /\ fst (inf_leave_p a flush wp) = (iset_mode (w_s (RESTORE wp)) MEM, zret_of_icall (w_c (RESTORE wp)) Z_MEM_ERROR).

Lemma leave_bridge_t : forall {St} (hooks : zhooks St) flush wh wp st x st',
  srel wh wp -> RG wp -> inf_leave_h hooks flush wh st = MRet (x, st') ->
  exists a, (brel x (fst (inf_leave_p a flush wp)) /\ htie x (fst (inf_leave_p a flush wp))) \/ lv_denied flush wh wp a x.
Proof.
  intros St hooks flush wh wp st x st' S G H. destruct (inf_leave_h_ret hooks flush wh st x st' H) as [a ->]. exists a.
  unfold lv_denied. destruct S as [-> | (l & -> & D & L)].
  - destruct (lv_so flush wp a) as [s'|] eqn:SO.
    + left. rewrite <- (leave_same flush wp a G) by (rewrite SO; discriminate). rewrite SO.
      split; [apply brel_refl| apply htie_refl].
    + right. split; [reflexivity| split; [reflexivity| apply leave_none; assumption]].
  - rewrite (lv_so_len flush wp l a). destruct (lv_so flush wp a) as [s'|] eqn:SO; cbn [option_map].
    + left. rewrite lv_fin_len_some. rewrite <- (leave_same flush wp a G) by (rewrite SO; discriminate). rewrite SO.
      change (lv_fin flush wp (Some s')) with (s', snd (lv_fin flush wp (Some s'))).
      split; [apply brel_len; right; split; [apply dead_live; rewrite (lv_so_mode _ _ _ _ SO); exact (proj1 D)| exact L]|].
      apply htie_len. right. rewrite (lv_so_mode _ _ _ _ SO), (lv_so_head _ _ _ _ SO). exact (proj2 D).
    + right. split; [reflexivity| split; [reflexivity| apply leave_none; assumption]].
Qed.
Lemma leave_bridge : forall {St} (hooks : zhooks St) flush wh wp st x st',
  srel wh wp -> RG wp -> inf_leave_h hooks flush wh st = MRet (x, st') ->
  exists a, brel x (fst (inf_leave_p a flush wp)) \/ lv_denied flush wh wp a x.
Proof.
  intros St hooks flush wh wp st x st' S G H.
  destruct (leave_bridge_t hooks flush wh wp st x st' S G H) as [a [[B _]| Dn]]; exists a; [left; exact B| right; exact Dn].
Qed.

(** the call entry, as inflate_p and inflate_hm build it *)
Definition went (s : inflate_state) (zc : ZCall) : iw :=
  let c := icall_of_zcall zc in
  let s := if is_mode s =? TYPE then iset_mode s TYPEDO else s in
  let w := mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK) in
  let w := LOAD w in
  wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK).

Lemma inflate_p_went : forall iv ans s zc flush, inflateStateCheck s = false ->
  inflate_p iv ans s zc flush =
    let '(stop, w) := inf_loop iv flush (went s zc) in
    match stop with SRet rc => ((w_s w, zret_of_icall (w_c w) rc), None) | SLeave => inf_leave_p ans flush w end.
Proof. intros iv ans s zc flush Hc. unfold inflate_p. rewrite Hc. reflexivity. Qed.
Lemma inflate_hm_went : forall iv {St} (hooks : zhooks St) s zc flush hd, inflateStateCheck s = false ->
  inflate_hm iv hooks s zc flush hd =
    let '(stop, x) := inf_loop_h iv flush (went s zc, hd) in
    let '(w, hd) := x in
    match stop with
    | SRet rc => sret ((w_s w, zret_of_icall (w_c w) rc), hd)
    | SLeave => sbind (inf_leave_h hooks flush w) (fun r => sret (r, hd))
    end.
Proof. intros iv St hooks s zc flush hd Hc. unfold inflate_hm. rewrite Hc. reflexivity. Qed.

(** THE BRIDGE, given the plain exit's u32 out / left (RG): inflate_hm under any hooks, when it returns, against
    inflate_p with the hooks' window answer *)
Theorem inflate_hm_bridge_rg_t : forall iv {St} (hooks : zhooks St) s zc flush hd st x st',
  RG (snd (inf_loop iv flush (went s zc))) ->
  inflate_hm iv hooks s zc flush hd st = MRet (x, st') ->
  exists ans, (brel (fst x) (fst (inflate_p iv ans s zc flush)) /\ htie (fst x) (fst (inflate_p iv ans s zc flush)))
              \/ (exists wh wp, inf_loop iv flush (went s zc) = (SLeave, wp) /\ srel wh wp /\ lv_denied flush wh wp ans (fst x)).
Proof.
  intros iv St hooks s zc flush hd st x st' G H.
  destruct (inflateStateCheck s) eqn:Hc.
  - exists None. left. unfold inflate_hm in H. rewrite Hc in H. unfold sret in H. injection H as <- _.
    unfold inflate_p. rewrite Hc. split; [apply brel_refl| apply htie_refl].
  - rewrite (inflate_hm_went iv hooks s zc flush hd Hc) in H.
    pose proof (hsim_loop iv flush (went s zc) (went s zc) hd (srel_refl _)) as LR.
    revert G H LR. setoid_rewrite (inflate_p_went iv _ s zc flush Hc).
    destruct (inf_loop_h iv flush (went s zc, hd)) as [stop1 [wh hd1]].
    destruct (inf_loop iv flush (went s zc)) as [stop2 wp].
    intros G H [Est S]. cbn [fst snd] in Est, S, G. subst stop2. cbv beta iota in H |- *.
    destruct stop1 as [|rc].
    + unfold sbind in H. destruct (inf_leave_h hooks flush wh st) as [[r st1]| | |] eqn:EH; cbn [mbind] in H;
        try discriminate H.
      unfold sret in H. cbn [fst snd] in H. injection H as <- _. cbn [fst].
      destruct (leave_bridge_t hooks flush wh wp st r st1 S G EH) as [a [B | Dn]].
      * exists a. left. exact B.
      * exists a. right. exists wh, wp. split; [reflexivity| split; [exact S| exact Dn]].
    + unfold sret in H. injection H as <- _. exists None. left. cbn [fst].
      destruct S as [-> | (l & -> & D & L)]; [split; [apply brel_refl| apply htie_refl]|].
      split; [apply (brel_len (w_s wp) (zret_of_icall (w_c wp) rc) l); right; split; [apply dead_live; exact (proj1 D)| exact L]|].
      apply htie_len. right. exact (proj2 D).
Qed.
Theorem inflate_hm_bridge_rg : forall iv {St} (hooks : zhooks St) s zc flush hd st x st',
  RG (snd (inf_loop iv flush (went s zc))) ->
  inflate_hm iv hooks s zc flush hd st = MRet (x, st') ->
  exists ans, brel (fst x) (fst (inflate_p iv ans s zc flush))
              \/ (exists wh wp, inf_loop iv flush (went s zc) = (SLeave, wp) /\ srel wh wp /\ lv_denied flush wh wp ans (fst x)).
Proof.
  intros iv St hooks s zc flush hd st x st' G H.
  destruct (inflate_hm_bridge_rg_t iv hooks s zc flush hd st x st' G H) as [a [[B _]| Dn]]; exists a; [left; exact B| right; exact Dn].
Qed.

(** the plain exit's out / left are u32: E9z's loop invariant (InfcLoop.inf_loop_exit, as in InfcCall.postc) on the
    head-erased state, carried back by InflatePHead (the plain loop never reads the head) *)
Lemma went_W1M : forall s zc, went s zc = InflateInvApi.W1M s (icall_of_zcall zc).
Proof.
  intros s zc. unfold went, InflateInvApi.W1M, InflateInvApi.s_entryM, LOAD, wset_r. cbn.
  destruct (is_mode s =? TYPE); reflexivity.
Qed.

Lemma rg_exit : forall iv flush s zc,
  InflateInvC.UIc (iset_head s 0) -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s -> RG (snd (inf_loop iv flush (went s zc))).
Proof.
  intros iv flush s zc U ZC N4 WC.
  enough (G : RG (snd (inf_loop iv flush (went (iset_head s 0) zc)))).
  { change (went (iset_head s 0) zc)
      with (InflatePHead.wentry (InflatePHead.sent (iset_head s 0)) (icall_of_zcall zc)) in G.
    rewrite InflatePHead.inf_loop_entry_head in G. cbn [snd] in G. exact G. }
  pose proof (InflateInvCall.zcall_NI zc ZC) as HNI. pose proof (InflateInvCall.zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc (iset_head s 0) zc U ZC N4 WC) as PI.
  pose proof (InfcLoop.inf_loop_exit iv flush _ _ _ _ HNI4 HNO _ PI) as X.
  (* [14]                            InflatePad.inf_loop_pad_ex; only the registers are read *)
  match type of X with context [inf_loop iv flush (InflateInvC.wpad ?w0)] =>
    destruct (InflatePad.inf_loop_pad_ex iv flush w0) as (tq & EQ0 & _) end.
  rewrite EQ0 in X. cbv zeta in X. cbn [fst snd] in X.
  rewrite went_W1M.
  destruct (inf_loop iv flush (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc))) as [stop [s' c' r']].
  cbn [fst snd] in X |- *. rewrite InflatePad.tin_set_eq, InflatePad.wpad_eq in X. cbn [w_s w_c w_r] in X.
  destruct X as (LR & _). apply InflateInv.LRNGq_iff in LR. destruct LR as (_ & _ & RI & _).
  unfold InflateInv.RINV in RI. destruct RI as (_ & _ & _ & _ & Rlf & _ & _ & Rout & _).
  change (ir_left (InflatePad.padr r')) with (ir_left r') in Rlf, Rout.
  change (ir_out (InflatePad.padr r')) with (ir_out r') in Rout.
  unfold RG. cbn [w_r]. lia.
Qed.

(** THE BRIDGE (INFLATE_HM_BRIDGE, ruled by                     and       ), with postc's entry premises on the
    head-erased state: inflate_hm under any hooks, when it returns, against inflate_p with the hooks' window answer —
    the ruled triple (brel), or the denied window grant (inf_leave_h's None branch over its exit against inf_leave_p's
    over the plain exit, both Z_MEM_ERROR in mode MEM) *)
Theorem inflate_hm_bridge : forall iv {St} (hooks : zhooks St) s zc flush hd st x st',
  InflateInvC.UIc (iset_head s 0) -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s ->
  inflate_hm iv hooks s zc flush hd st = MRet (x, st') ->
  exists ans, brel (fst x) (fst (inflate_p iv ans s zc flush))
              \/ (exists wh wp, inf_loop iv flush (went s zc) = (SLeave, wp) /\ srel wh wp /\ lv_denied flush wh wp ans (fst x)).
Proof.
  intros iv St hooks s zc flush hd st x st' U ZC N4 WC H.
  exact (inflate_hm_bridge_rg iv hooks s zc flush hd st x st' (rg_exit iv flush s zc U ZC N4 WC) H).
Qed.
