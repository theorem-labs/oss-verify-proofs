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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms GzHeader InflateHead Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateIeq InflatePHead InflateInv InflateInvApi InflateInvCall InflateInvC
  InflateInvW InflatePad InfcLoop InfcCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflateHmBridge () := KReplay.lz_vm "##mpI:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00I47Corelib4Init5Logic2eq!s@/7Numbers7BinNums1Z00C!tfr8is_wsize!t#xhav!t#ynext!t#f6ZIface3arr!tus9is_window!uwxbits!t#s:iset!x|y!t%&!x~w!t%&!y$j!t%0;!t%%!x4%!}g78eq_ind_r!~,29Datatypes4bool00C!sF<negbC56Stdlib6ZArith6BinInt1Z3eqb!{Mm6wrap32!t<=su!tY>ltbK!#4I>1!twm8arr_blit!t\=addK!#6A:!tXg?!xv&HmBridge7hmb_uwF!#7^73and!#7Axtotal!wZ>e!y5n5shl32!xR@!sD>8positive03!v#wcheck!t#s7is_wrap!u#wflags!u#w!#8Hv7is_last!s~wmod!#8Bs9is_lengthK!}F<!~dg<HarnessFacts7uw_core!#DIr2iw!#D>3!#8o+6option!sH>4pro!#4,h4Prog3blk!#6?u2RG!#<173not!t=v5lv_soK!vtC2!tIv=lv_pre_fields!#>8;3fst!yas5icall!xzh!uL36!uL%!~$s3w_!#4|tRESTORE!s~s=!#II'_!|2i!#5&1c_outbuf!yI=snd!wGvc!szs;ic_next_ou!{Ig!#@-%4ZRet!{B|fin!#9#r;inf_leave_p!t&s:!s~%nee!y$wr!#67C1!wMzout!vIs8uw_freshK!#<0@1!vgs6ir!uFk!s}/<ic_avail!t'j!#Iu&mul32!zfztail!#6/tset!#E5w3MEM!#93szret_of_icall!w}m;Z_MEM_ERROR!#B?76eq_sym!}fzre!#CDv<!yL,_U!uL<i!#;Tt!#\;$!#S|$!uMu=!#J`%!t/l!u26!#S/j!u2<!t/{>!t/'!#G^7!xd%9False!xgj!#[%3lv!#<>j!t%3:!t%&_eq".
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
  ltac2:(KReplay.run1z (kr_t_InflateHmBridge ()) [] "#$^Dp%1p%2p%3p%4p%5p'2g0000S10Q10pB1000Q10g001PS11g001jS12g002HS13f1f0O1O1Q13!s/$3i201spB1120Q10Q11Q!sS$3aS14f2!sS'4!sS%!sN55:S15f3!sN'5!sN5g006SS16g007aS17f4!sS'7!s{;9;S18f5!sN'8!sN42!sQ$0g00:TS19f7f1O1f0O2f7Q19!uZ$2!uS%11v!s^$1!sd8;oS1:f8!sd+8Q1:!sd,!s_>=JS1;f9!s_+9Q1;!s_>6!s_+>eS1<f:!s_+:Q1<!t~/21a!s^$2!sd12!v7%@AS1=!s4$3f3O1!t`/@_S1>!s1%A?S1?g00A]S1@g00B:S1Ag00CKS1Bf1Q1>!st%ChS1Cf1Q1AQ1Bf0Q15f>f4O1O1S1DO2O1S1EO2f1Q1En010!s#$2!z&%F!sE%Gg00DES1HO2O1Q1:Q1;Q1<Q1<!so%g00DcS1I!tv$7!t',JQ1Df3Q1Bf2f1O2S1KQ1FO6O2S1LQ!sU'Q1LO1Q1H!sO&Q1GO!s'$!sM$M!s5&3Q1MO1O2!uJ$0Q1CQ14!s2'@Q15!t_$LQ!uu$F6S1N!s:$!t#$!u9$O2S1O!{t$Q1O!so%;Q1OQ1HO2Q1O!um-101S1PO1S1Q!sT$P!sT%:Q1P!v_$NQ1Q!s{+Q1P!sa1!s41f>!tr'?!tu$!wF$!w^&Q!wY,Q13f4!|d%4O1!w8%R!wW%R!wW3S!sE%T!u0$O1S1U!wU04!vu+!sx-f3Q1KQ1S!vq%V!w@-V!w@1TO2S1WQ1T!sP%X!s8&Y!v#$XO1S1Z!wIBV!vB'5!t'&!t~&[O2S1\!wG&\O1S1]O2S1^!s[$\!uC$S1_Q1\!wP3`O1S1a!s]$`!wP+`!t4'a!t/&O2Q1`!wP?O1S1bO3i231zpB0123Q!|o&5!|o0!wvO!~'%S1c!wq%c!wq3d!sE%eQ!|E;!wO'Jf0!wi&d!w?%f!wi-f!wi1eO!s'$!sM$g!s5&3Q1g!|'Df!w`-!sz$d!{~'h!w]&h!{~+h!{~&h!wT3iO1S1j!sT$i!wT+i!t$'j!s{+Q1i!wT?Q1bO3!wM-6Q17!wM%6!wM1U!vS;!#4t$!{B4k!vW-k!vW+!{8,l!{8$!u6$l!vPDk!vP-k!{2+O2S1m!vP&m!vP+m!vP&m!vP3nO1S1o!sT$n!vP+n!t$'o!z~-n!vPI2!vP$0f=Q1<f3!~M,!v]$!{3$f2!zu$f0O2S1p!z|,0!z|,!sS,!zb%qO2S1rf0Q1q!{+3sO6S1tO2S1uO1S1v!vB$!wj9f0!t],0!wD6w!wD,w!wDB!t{&N!#?P%!wB-x!wB&x!wB+x!wB&x!u13yO1S1z!sT$y!wB+y!t#'z!wB-y!wBDi241i!wG$4!wG-Q1u!z0-vO1S1{Q1H!wH&!#<_+s!w,%|O2S1}Q1|O6S1~O2S20O1S21!vr;f0!vP'f0!vOC>Q1VO1S22!zt,22!vX/2!xc$3Q23!vX'23!vX%23!zt224O1S25!sT$4!vX'24!t$&25!vX,24!sa36!wL0!zw-4!#6p&3Q2!xA$2!uj9>!vv$!#:D,!u=%!yb127O1!#:<$28f0O2Q!tF0!#3i52!vE$uO1S29!tI928!ti$7!~vC!w$'f0!vz-:!vz&:!vz+:!vz&:!v?3;O1S2<!sT$;!vz+;!vz'<!vz-;!#6BR!uW&=!#6F:!vz1f0!vt4>!vt&!tl$>!v$G[O2S2?!ut&?!ut+?!ut&?!ut3@O1S2A!sT$@!ut+@!ut'A!ut-@!sa3B!#5iE;!}K02=!}C&!}&%O2S2CQ!}<$2DO1S2E!}/8f0Q1ZO2Q!t?=4!t?0u!u4'9!~G'2FO2S2GO1S2H!t19>Q1YO1!t6$S2I!w';!#5Q$!~[+!~n$HO2f0!#5@12JO1S2K!vt$J!vt+J!tf'K!vt-J!uJ00!uXH2G!#C#$2LO!#4Y6!u6>>!#Cs$2MO1S2N!tn$MO1O2f0Q2M!#3/0S2OO1S2P!sK$O!u;+O!u;'P!u;-O!|#I!#3x-!wS$Q!~X6!u4;2Nf0O2f>Q1_O1S2R!u#1!zO$SO1S2T!t,$S!u#+S!u#'T!u#-S!~$O2Q15!u#&U!u#Mf0Q1]O2Q!tx8VO1S2W!tx$V!tx+!#Hz&2W!tx-V!txO!y6$:Q2D!t$$CO1S2XO2S2Y!y>7f0!u-7^!u#9ZO1S2[!s}$Z!u#+Z!u#'[!u#-Z!u#<!#9t2r!tB$>!#I_;!#5B$2f0f2!#A`+5!#A`$5O!#A`$2\!}13]!s>%^!#NO&2_f?Q!#F4-5!#AK+!ss,f4Q1Bf3f2O2S2`Q2]!#4L$a!#;<,a!#;<$!sO%Q2^O2Q2^!sM%b!s5%13Q2bO1O2S2cO1!};;!}x$a!#>T,aO1Q!u,%O2S2d!#7b%d!s5%ef?!sW$d!~Q&fO1f?!sD$!wi3gO1S2h!sb$g!wi+g!wi'h!t1+Q2g!yj?f?!t{&2_Q2c!u;62eQ2fQ2d!tN3iO1S2j!tN$!#KR'2!#KR&2j!tN-!#KR?O1O3f!#OX1f!x[&k!xC+l!yR5f0f@!xW06!xW,6!xW%6O1f5Q1Bf4f3O2S2mf3!x/%n!xV-n!xV%!sN%!tP&3f3!tF%oO2Q2o!s[%pQ!s5$13Q2p!ws%q!xdBn!xd-nO1!s{%O2S2r!xc&rO1S2sO2S2tf@!sY$r!xf&uO1S2vf@!sJ&w!{]3xO1S2y!sk$x!wD+x!wD'y!t9'Q2x!xk@@!vj'Q2q!xj7tQ2uQ2r!tL3zO1S2{!tL$z!tL+z!tL'{!tL,z!xiEg00FSS2|Q10!}pJ2`f2!wY%}!x6-}!}f0!#3Y%f2!x6%~O2Q2~!s[$30Q!s5$13Q30!#3]%3!u:$!yr$31Q31O3e!x5-}!x5-}O1!sz%O2S32!x5%3!s5&3!zc5!vl/f0fA!uS$;Q1<f7!uS,7!uS%7O1f6Q1Bf5f4O2S34f4!u#%5!tN,3!ux$!tN'6!yC%37O1S38fAQ36O1S39!wu23:O1S3;!ty$!#GG%:Q3:!s|&3;!sw'Q3!#GS1fA!u<7Q37Q36!t23<O1S3=!t2$<!t2+<!t2'=!t2,<!~^9!#>h'uO1S3>!#<g3!tP$38O1S3?f0!t-&8!t-'?!t-,8!t-00!u:2!vJ%@!tv$!s1$AO2S3B!st$7!st'@!w%,CQ37!sw1O1S3D!#>o24!u-&E!u-5f0Q3A!t~1f0!t/%S3F!u$3000Q!t,2!#5>%2!#Ff&3E!#4L%3GO2S3H!#>'43Bf0!s}>4Q1CQ3EQ3>O2S3I!zt5f0fB!}@'!zk$8!zk,8!zk%8O1f7Q1Bf6f5O2S3Jf5!zk%K!zk-KO1f5!vh'L!zk&M!sG'4Q3M!sG/NO1fB!s:$!x02B!z8,NQ3M!wU3!yV$!#3F$AQ3CO1S3O!~,,OQ3OO3e!sG%Q38!s@,8Q38O3ei251bn0112501!zR%pB2125!w;$vQ3GO2f9Q2u!s0$O6!x[$vO1S3Pf>!xe$O6!zw$!s:$Qf?!s:+!z}13PQ3Q!#6%%v!x9'P!#6%+v!ul2!#7A%Q3IQ3HQ2u!um5e!z<&2s!|<:9O1S3R!|<+9!tD'R!|<,9!|<A6O1S3S!|<$!s1$TO2S3U!st$6!st'S!|<,V!~w1!|<&W!|<6rO1S3X!|<9T!t~+!|-%!#4~1Q!sw2!|-'r!t_'X!|-'YO2S3Z!|-6Uf0!s}>!|-%XQ2sO2S3[!|-=3L!{2-L!{2/\!{2%L!{2?\Q3L!{2AVO1S3]!zp,]Q3]!{2-9!s@,9Q39O3e!{,<wQ3Y!{,%r!s0$!{,&wO1S3^f>!wV$!{,&!s:$_f?!s:+!{,2^Q3_!{,&w!w8'^!{,,w!{,;[Q3Z!#?10!{,'!u+9!{54!sn&3!#GH$32!#3V%`O1f?Q32!w10000S3aO1S3b!z{$a!#:1'!#HX&3b!#=^&Q3a!tc0!#G9+!tF1Q3`Q32!t33cO1S3d!t3$c!t3+c!t3'd!t3,c!t31!upI2lf>Q!#sgHf1!#7#$e!#AJ+3eO!#n{-2kO!s'$!sM$f!s5%13Q3f!zr%g!#FL@3e!#8$,eO!#Hs%O2S3!#o#%3h!s5%if>!sV$!#o+$S3jO1f>!sD$!vZ3kO1S3l!sb$k!vZ+!#le&3l!t0'Q3k!vZ1!wu2!#x4&2lQ3g!x%7iQ3jQ3h!tM3mO1S3n!tM$m!tM+m!tM'n!tM,m!tM?!#70%!#t`0R!#4/$o!#L/&3p!#3L7!#L/H2!tb%BQ13!s?-!s~%q!x<%r!xc-r!#L?6Q3q!sW%sO2Q3s!s\%tQ!s5$13Q3t!x&%u!xrBr!xr-rO1!s|&O2S3v!xs&vO1S3wO2S3x!#LA$3v!xv&yO1S3zf@!sJ&{!ve1S3|O1S3}!sk$|!wU+|!wU'}!t:+Q3|!x}@!#LB+3u!x|7xQ3yQ3v!tM3~O1S40!tM$~!tM+~!tM&40!tM-~!x}C!#7j'!#L>JQ2\!wX$4!#z2'7Q41!#L?6Q2\!x6$42O2Q4!#Lu$43Q!s5$13Q4!#sY&44!#8k'44Q44!#L@/41!x5,!t5$!s{%O2S4!tg$3Q45!s5%6!zu5!#LAT34!z~,!s?,!tu%7!u8%8!t_-8O1Q47!t_'9!yT%4:O1S4;fAQ49O1S4!#Jd1S4=O1S4>!u2$=!x,'4=!x,'>!sx+Q4=!yF2!#LS84:Q49!t33?O1S4@!t3$?!t3+?!t3'@!t3-?!y+8!#LT'!{s$4A!#C>84;O1S4B!#C>&4!#n[&4B!t/-;!u<@!vM%C!tx$!s1$DO2S4E!su$!#O_&4C!w,-FQ4!#Oc1O1S4G!#C@4!u0%H!#C@74D!u$1f0!t0&S4I!u&6Q!t-2!#5f%3!#xq&4H!#4d&4JO2S4K!#CP44Ef0!s~10!s~/4Q1CQ4HQ4AO2S4L!{35!#LXK3J!{&,!s?,!tk%M!{&%N!{&-NO1Q4M!v{'!$4V$S4!$40'4Q4P!sH0QO1fB!s;$!xE2!#D^+4QQ4P!#3r=AQ4FO1S4R!~W,RQ4R!#D^+4;!s@,;Q4;!#D^=3zQ4JO2f9Q3y!s0$!#D^$3zO1S4Sf>!xt$!#D^$!s:%Tf?!s:+!{614SQ4!#IG&!#[h&4S!#6L,z!#7e8Q4LQ4KQ3y!ui5!#Lf&3w!|N:<O1S4U!|N+!#W+&4U!|N-<!|NA9O1S4V!|N$!s1$WO2S4X!su$!#M]&4V!|N-Y!#343O1S4Z!|N6vO1S4[!|N9W!u$+!|?%!ts2Q!sw2!|?'!#P]&4[!|?+\O2S4]!|?6Xf0!s~10!s~/!|?%[Q3wO2S4^!|?=4O!{2-O!{20_!{2%O!{2?_Q4O!{2AYO1S4`!zp,`Q4`!{2-<!s@,<Q4<!{2?{Q4\!{2%v!s0$!{2&{O1S4af>!wX$!{2&!s:$bf?!s:+!{22aQ4b!{2&{!w:'a!{2-{!{2;^Q4]!#?Z3!#LkT46!#Lk$45!#3X%cO1f?Q45!#m534dO1S4e!{#$d!#:I'd!u''e!#>1'Q4!#lH1!#Ll746Q4cQ45!t43fO1S4g!t4$f!t4+!$:I&4g!t4-f!urW3p!#LmKQ1R!#7,$h!#Ay,hO!#Ln-3oO!s'$!sM$i!s5%13Q4i!zv%j!#Fz@4h!#8-,!t#$R!{X'k!#Ak%k!s5%l!#Lo$4!#n}$S4mO1f>!sD$!v]3nO1S4o!sb$!$9T'4!#mL&4o!t1+Q4!$9T?!#Lp'3pQ4j!x,7lQ4mQ4!#M]1S4pO1S4q!tN$p!tN+p!tN'q!tN-p!tN?!x;>:Q2EQ2XO2f6Q2D!s0$O6Q15Q2HO1f:Q2G!#Vw'HO1f<!s7+;Q2H!$&L$5!$%7&!s=%1vQ2F!s=$1u!s0$!s=$f=Q2CO1Q1|!sX%!$,>$O6Q1{f9Q1!#_x%5Q1v!tE$1!#`E+1!tE%0!s7%<Q1vQ1~O2f4Q1u!s0$!s=$f=!$<c$tO2f4f3!s/$O6Q17!s?%O1S4rf9!s1$6Q15!s<,sf:!s<'3!s<,tf<!s<'!~I/!#PS,!s:%!$>7/4tQ4!$-_$4uO2f0Q4!#aK-000S4v!sE%w!#Q-%!|J0!u8&!|'$4rQ4sf2Q1pQ4v!{w%x!|F-x!|F%!$;M%4wO2Q4w!sM%y!s5%13Q4!$='%!|A>x!|A-xO1Q!tn%O2S4z!|A&!#sE%;Q4z!u&$Q4!#>N1S4{O1S4|!sT${!zc+!#6}'|!s{+Q4{!|3@=!w+1|!vB'2Y!u:92UQ2QO2Q2LQ2G!tc3}O1S4~!tc$}!tc+!#s/&4~!$3P%O2Q4}!|HD!xr%g00FmS50!wn%f2f1f0O4f=Q50f3!s5'!sV$i262cppB0126i271e!s1$7i283src!s3$8!s+$0i293Cw!$A-$9i2:3Cwn!s3$:i2;3Cwh!s3$;i2<3Cws!s3$<i2=3Gwb!s3$=i2>3G!sg&>i2?3G!sg&?i2@3G!sg&@i2A3G!sg&Ai2B1g!s1$Bo").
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
  ltac2:(KReplay.run1z (kr_t_InflateHmBridge ()) [] "#&mHp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g006Sg001jS11Q11g00A]S12g002HS13f3O1g00DES14O2S15g00@_S16Q16g00HHS17g001PS18!se%HcS19Q16Q!t'$J<S1:Q13!s7%f0g00;oS1;g00=JS1<g00:TS1=f5g00JYS1>g00KiS1?g00LGS1@!tN$9;S1Af5O1O2O2Q14!s'&S1Bf5n010!s#$2!uJ%CO1S1Df!sO$;Q!t1$>eS1EQ1Cg00DcS1F!tx%7aS1GQ!sV%HQ14f4g00CKS1If3Q1DO2Q1DO6O2S1J!tA&3Q1JO1O2!uU+A?S1KQ!vM$B:S1LQ1If!sD%1g00ChS1Mf2Q!s>$Q1Dg005:S1N!tB&OO2O1S1PO2f2Q1P!u>3Q!sE%R!tJ$O1!uC%Q1E!s%$CQ!u<$Q1HQ1Of4Q1If3f2O2S1SQ1Q!u+%T!sJ'GQ1TO1!uX$!sO$Q1RO2Q1R!sM%U!s5&3Q1U!uS,Q1Mg003aS1V!s7'2Q1N!tQ$TQ1Lg00F6S1W!s:$!t+$!t~$O2S1XO1!st$X!st%<Q1X!v^&X!uZ-101S1YO1S1Z!sT$Y!sT%;Q1Y!vO$WQ1Z!s{+Q1Y!sa1!s4?S1[O1Q19!yF$3Q17Q!zZ'LlS1\Q!sE%\!sE5NES1]!sE&]!sE5O]S1^!sE&^!sE5Q6S1_!sE&_!sE5RNS1`!sE&`!sE5SfS1a!sE&a!sE'!sB&U>S1b!sB&b!sB%O2!s$/f0Q!|t&!y:%=f4Q1>Q1?Q1@O1Q1Af4!|I5cO1S1df!wy$e!xR$6!t_+Q!}y'f0!z6-!t''6!t'26!t'5f!z:-fO1S1gQ14f5Q1If4!tw$!s;$hO2Q1h!zE%i!|r,i!zE/K!z7$L!zw&6!s{$Mf3!|c'h!z?$!st$j!|?%kO2f3Q1k!|^3l!sE%m!|^8!t~+gQ1j!tv&f3O2S1nQ1l!tp%o!uJ-o!|^%!uG'mO2Q1m!sM%p!s5&3Q1p!|^0Q!|Y6o!{R'N!sz&l!|T'q!|T&q!|T+q!v@&q!{U3rO1S1s!sT$r!|T+r!t$'s!s{+Q1r!|TOt!|T%6!zi0Q1\Q!s@%\!s@4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@'!s=%b!s=&b!s=%!|13g00VXS1u!{H-!xp+B!xI-BO1S1v!#6+-3!s;&wO2Q1w!xT%x!zm,x!ww%yO!#3{+S1z!vP1!sC$!#3y%S1{!vS1!sC$!#3w%S1|!vV1!sC$!#3u%S1}!vY1!sC$!#3s%S1~!v\1!sC$!#3q%S20!v_1!sC$!#3o%S21!vb-!s@$!#3m%S22O2S23O2S24O2S25O2S26O2S27O2S28g00FSS29!vp%!s[$2S2:Q1uQ1{Q27Q!sA&\!sA';!sA$|Q26!sA']!sA'<!sA$}Q25!sA'^!sA'=!sA$~Q24!sA'_!sA'>Q1uQ20Q23!sA'`!sA'?!sA$1Q22!sA'a!sA'@!s8'b!s8'AO4!s$/!vL$zQ28O2eQ!#=\-w!}b$BO1S2BO2O1S2CO2S2D!#6@:!#4p/4!#4p$f0f4!sv'!#7[,7!#6V17!#6V32EO1Q1NQ2EO1S2F!tN%G!#5@12H!s>%I!#5@62E!{Q,!sl%JQ2Ff6Q1If5f!t2$KQ2H!{K$2L!sR-LO1Q14!sO&Q2IO2Q2I!sM%M!s5%13Q2M!#5HB2L!#5H+!sz$!t|%O2S2NO1!sj$N!#5H&2N!uq%2N!#4I12OO1S2P!sT$O!#5H&2O!t$&2P!s{+Q2O!#5:?2Q!}k%7!#5:3!s@%\!s@4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@'!}V'!s=%b!s=%!#>E4!#;u-f3!xw%!#Dq&S2S!#=~G!#>%,8!zQ28!zQ5!#E=,2TO1S2U!xJ$!s1$Vf7Q1If6f5O2S2Wf5!yG%X!sY-X!yn%!sN%!u0&5f5!t~%YO2S2ZQ2Y!s^%[Q2Y!z#&[!z#DX!z#-XO1!sy%O2S2\!y~&\O1S2]!z%&\!uD&^Q2\!y;3_O1S2`!sZ$_!z++_!z+'`!t$'Q2_!z'Aa!z'%8!z'5!s@$\!s@4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@'!z'+!s=$b!s=%!z'5!#<:7!#3j,!#3b&2Kf4!x0%b!xh-bO!#3X-!#5w%f!zh&cO2S2dQ2c!s^%eQ2c!xh&e!x4%fO!}p,S2g!vn1!sC$!}s&S2h!vq1!sC$!}v&S2i!vt1!sC$!}y&S2j!vw1!sC$!}|&S2k!vz1!sC$!~#&S2l!v}1!sC$!~&&S2m!w$-!s@$!~,&S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2t!#:T&!un%2S2uQ1uQ2hQ2s!#<X+!sA&v!sA$iQ2r!#<X+!sA&w!sA$jQ2q!#<X+!sA&x!sA$kQ2p!#<X+!sA&y!sA$lQ2o!#<X+!sA&z!sA$mQ2n!#<X+!sA&{!#<X+!s8&|!#<X42gQ2tO2e!}u-b!}u-bO1!y-%O2S2}O!}u%}!s5%~!#<g<!~u,f0!z\$!#L509!#5219!#52330!zm,30O1S31Q1N!s1&2f8Q1If7f6O2S33f6!zh$34!u-,34O1f6!u-&35!sz&6Q35!~x237O1S38Q13Q37!#3h&37!sp&38!sk'Q37!s`39!{m%9!#3Z3!s@%\!s@4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@'!{X'!s=%b!s=%!#3Z4!w{$2^O1S3:!xV$^!v]%;!#:YD!xM1:!xM2:!xM5<!xM-<O1S3=!w}$!s1$>f9Q1If8f7O2S3?f7!xM%@!xM-@O1f7!xM'A!sz&B!sG'VQ3B!sG,Q3B!x%3C!x%%:!x%5!s@$\!s@4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@'!x%+!s=$b!s=%!#8]B36!v$-6!{p/DO!zr,S3E!ur1!sC$!zu&S3F!uu1!sC$!zx&S3G!ux1!sC$!z{&S3H!u{1!sC$!z~&S3I!u~1!sC$!{%&S3J!v%1!sC$!{+&S3K!v+-!s@$!{/&S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3R!#7a+9!u|%SQ1uQ3FQ3Q!#7a+!sA&T!sA$GQ3P!#7a+!sA&U!sA$HQ3O!#7a+!sA&V!sA$IQ3N!#7a+!sA&W!sA$JQ3M!#7a+!sA&X!sA$KQ3L!#7a+!sA&Y!#7a+!s8&Z!#7a43EQ3RO2e!xm036!xQ0[!xQ16!xQ0\!xQ16!xQ0]!xQ16!xQ0^!xQ16!xQ0_!xQ16!xQ0`!xQ16!xQ0a!xQ-6!xQ0bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3hQ!xB&\Q3gQ!x3&]Q3fQ!w|&^Q3eQ!wm&_Q3dQ!w^&`Q3cQ!wO&aQ3bQ3YQ!w18[Q3hO2ei201bn0112001!#3T$pB21!#U9/!#;K&3;Q1;Q2^!#9B&:!#F++^!#4?2iO!#Ev9!s@%!#Ev6!s@%!#Ev6!s@%!#Ev6!s@%!#Ev6!s@%!#Ev6!s@%!#Ev3!s=%!#Ev7e!#9A&\O1S3jQ2]O2S3k!#9<@3A!#4b,A!#7d-A!vK3lO!#7d:!s@$!#7d7!s@$!#7d7!s@$!#7d7!s@$!#7d7!s@$!#7d7!s@$!#7d4!s=$!#7dJ5!v$-5!#7d-mO!~9/n!ur1!sC$!~9+o!uu1!sC$!~9+p!ux1!sC$!~9+q!u{1!sC$!~9+r!u~1!sC$!~9+s!v%1!sC$!~9+t!v+-!s@$!~9+uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{!~9'oQ3z!~9'pQ3y!~9'qQ3x!~9'rQ3w!~9'sQ3v!~9'tQ3u!~9<nQ3{!#6D35!w10|!w115!w10}!w115!w10~!w115!w1/40!w115!w1/41!w115!w1/42!w115!w1/4!z7/5!w1/44O2S45O2S46O2S47O2S48O2S49O2S4:!w1'}Q49!w1'~Q48!w1&40Q47!w1&41Q46!w1&42Q45!w1&43Q44!w1<|Q4:O2e!#6?JkQ1;Q2\!#6?&j!#6?+!#V#24;O!#6?9!s@%!#6?6!s@%!#6?6!s@%!#6?6!s@%!#6?6!s@%!#6?6!s@%!#6?3!s=%!#6?8!v?J!#Yt-2~Q1<Q2}!#`F%}!v?3<O1S4=Q13Q4<O!#LV%4<!vy&4=!#OK&Q4<!s`3>!vy%7!vy5!s@$!#`76!s@%!#`76!s@%!#`76!s@%!#`76!s@%!#`76!s@%!#`73!s=%!#`77!vyK2SQ!#tT@nf3O!|S$?!#L8+4?O!#tJ-2RO2S4@Q2!#~,$4A!s8$!wI$AO!#_&A4?!#L\+4?O1!#b/$O2S4BO1!si$B!si%<Q4B!xb%4!#LU24CO1S4D!sT$C!xb+C!xb'D!sz'Q4C!#^|?4E!xp%!#t=4!s@%!#t=6!s@%!#t=6!s@%!#t=6!s@%!#t=6!s@%!#t=6!s@%!#t=3!s=%!#t=7e!#zw2kO2O1S4F!#f%&4G!#RND!#_S$!#eV&2UQ2Vf7Q2W!s|%Q13Q2TO1Q2V!sx%!#lC$4I!yA-IO!#eS5Q4!#mW$4JO2Q4J!s\%KQ!s5$13Q4K!yMDI!yM-IO1!sw&O2S4L!yN&LO1S4M!yQ&L!#SA$4NQ4L!xd3OO1S4P!sZ$!#lX'4!#lX&4P!t%+Q4!#lX@4!#lX%!#7B5!#lX%!#7B5!#lX%!#7B5!#lX%!#7B5!#lX%!#7B5!#lX%!#7B5!#lX%!#7B2!#lX%!#7B5!#eSPQ2G!x3%R!xi-RO!#eT5Q2G!xi%SO2Q4S!s\%TQ!s5$13Q4T!x4%UO!#73+S4V!vm1!sC$!#eR&4W!vp1!sC$!#eR&4X!vs1!sC$!#eR&4Y!vv1!sC$!#eR&4Z!vy1!sC$!#eR&4[!v|1!sC$!#eR&4\!w#-!s@$!#eR&4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cQ!#eC$4WQ4bQ!#e4$4XQ4aQ!#d}$4YQ4`Q!#dn$4ZQ4_Q!#d_$4[Q4^Q!#dP$4\Q4]Q2{Q!#d264VQ4c!#d2/4R!|V-RO1!wd&O2S4dO!|V%d!s5%!$16;!#d3:!#c`'31Q32f8Q3!$/x'3Q30O1Q32!xx%f!xs%g!tY-gO1Q4f!tY'h!}t&iQ4h!}'3jO1S4k!tx$j!}t+j!}t'k!sl+Q4j!sa3!#Mv%9!}f5!#Mv%9!}f5!#Mv%9!}f5!#Mv%9!}f5!#Mv%9!}f5!#Mv%9!}f5!#Mv%9!}f2!#Mv%9O!#c_<4NO1S4m!v0$N!v^%n!#87D!wy%!#c4&3=Q3>f9Q3?!wy-<O1Q3>!wy%o!wy%p!wy-pO1Q4o!wy'!$2h$S4!$2B'VQ4r!sH-Q4!$2G1S4s!wU%!#RM4!s@%!#RM6!s@%!#RM6!s@%!#RM6!s@%!#RM6!s@%!#RM6!s@%!#RM3!s=%!#RMI4i!v%-i!{F0t!zG-S4u!us1t!zJ-S4v!uv1t!zM-S4w!uy1t!zP-S4x!u|1t!zS-S4y!v#1t!zV-S4z!v&1t!zY-S4{!v,-t!z\-S4|O2S4}O2S4~O2S50O2S51O2S52O2S53!#NC%4vQ52!#NC%4wQ51!#NC&xQ50!#NC&yQ4~!#NC&zQ4}!#NC&{Q4|!#NC:4uQ53!#RN24i!w1/54!w11i!w1/55!w11i!w1/56!w11i!w1/57!w11i!w1/58!w11i!w1/59!w11i!w1/5:!w1-i!w1/5;O2S5<O2S5=O2S5>O2S5?O2S5@O2S5A!w1&55Q5@!w1&56Q5?!w1&57Q5>!w1&58Q5=!w1&59Q5<!w1&5:Q5;!w1;54Q5A!#K:L4n!{v$N!#7K&m!#BA,!$0V25BO!#B39!s@%!#B36!s@%!#B36!s@%!#B36!s@%!#B36!s@%!#B36!s@%!#B33!s=%!#ah?4LO1S5CQ4MO2S5D!#7E@4q!#3?,q!#6B/!$BF25!#L0%!#6B4!s@%!#6B6!s@%!#6B6!s@%!#6B6!s@%!#6B6!s@%!#6B6!s@%!#6B3!s=%!#6BJh!v%-h!#6B-5FO!~7/G!us1!sC$!~7+H!uv1!sC$!~7+I!uy1!sC$!~7+J!u|1!sC$!~7+K!v#1!sC$!~7+L!v&1!sC$!~7+M!v,-!s@$!~7+NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5T!~7'HQ5S!~7'IQ5R!~7'JQ5Q!~7'KQ5P!~7'LQ5O!~7'MQ5N!~7<GQ5T!#6B3h!w10U!w10!sC%!w1+!#I/-]!sC&!w1+!#I/-^!sC&!w1+!#I/-_!sC&!w1+!#I/-`!sC&!w1+!#I/-a!sC&!w1+[!w1,!s@%!w1+\O2S5]O2S5^O2S5_O2S5`O2S5aO2S5b!w1'VQ5a!w1'WQ5`!w1'XQ5_!w1'YQ5^!w1'ZQ5]!w1'[Q5\!w1<UQ5b!#6BL5D!{v$!$@9&5C!#6B,!#R@25cO!#6B:!s@$!#6B7!s@$!#6B7!s@$!#6B7!s@$!#6B7!s@$!#6B7!s@$!#6B4!s=$!#akk4eQ1<Q4d!#\/%d!v?3dO1S5eQ13Q5d!#Jc&5d!vz'e!#M+'Q5!sa4!$83-!vz1!$80-!vz1!$8,-!vz1!$8&-!vz1!$8#-!vz1!$7|-!vz1!$7y-!vz-!$7v-!vzY4G!#alBQ1kO6O2S5g!#Ug+5gO!#am-4FO2Q4F!sM%h!s5%13Q5hO!#[CA5!#P8,!sz%k!#8T&iO1!sj$!$Z>%<Q5!$ZS%5i!x#3jO1S5k!sT$!#PG'5!#PG&5k!s{+Q5j!#[=?5!#PU%!#al4!s@%!#al6!s@%!#al6!s@%!#al6!s@%!#al6!s@%!#al6!s@%!#al3!s=%!#al8!|lK!#b:,!$gu%Q2Df2Q2!#e:-000S5mO2O1S5n!#bV%!yP1!$W}'vQ2Bf4Q1SQ5!$]<$5!$]c,5!$]c%!$X=%5nO2Q5n!sM%p!s5%13Q5!$]cC5!$]c,!sz$!tk%O2S5!$]c%5!$]c'5!$]c%5!#BC3rO1S5s!sT$!$]c'5!#RG&5s!s{+Q5!$]c?S5!#O^%5!yP5!#O[%5!yP5!#OX%5!yP5!#OU%5!yP5!#OR%5!yP5!#OO%5!yP5!#OL%5!yP2!#OI%5!yP^e!xp-c!xR,1cO1S5uQ14f3!yl&dO!s'$!xU$v!$;\%3Q5v!xU/!zF-1!zF&1Mf1!#W^&d!xh$!t%$w!zF%xO2f1Q5x!ze3y!sE%z!ze8!tv'5uQ5w!tn&f!yN${Q5y!tp%|!zn-|!zn%!u?&5zO!s'$!sM$}!s5%13Q5}!znD|!zn-|O1Q!tt%O2S5~!zn&~!zn+~!zn&~!y}260O1S6!sT$60!zn'60!t$&6!s{,Q60!zn?!s}3!vC$9f4!z|4!s@%\!s@4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@'!z|'!s=%b!s=%!z|2!$n]$f4O1!xF$6!$l8$!#p'@f6!xa+f6O!$k5/3f6!w1%!s/%6O2S64!{%+64!{%:!$mV6!sh$Q1N!sx%O1S65O2f3Q6!$yN266!sE%7!{%6!ty4!su$!#=A$6!$J6$68!{#,68!uE067O2Q6!$E6$69!s5%13Q69!{#C68!{#,!sz$6!$1[&6:!{#%6:!{#'6:!v>%6:!z$3;O1S6<!sT$;!{#+;!{#'<!s{+Q6;!{#J001S6=O!#=O9!s@%!#=O6!s@%!#=O6!s@%!#=O6!s@%!#=O6!s@%!#=O6!s@%!#=O3!s=%!$mT9Q!#qf6f5!xf,5O!$|P/3!$g~$!s/'!xJ$>!za,>!wm%?O!#:B+S6@!vF1!sC$!$mJ&6A!vI1!sC$!$mJ&6B!vL1!sC$!$mJ&6C!vO1!sC$!$mJ&6D!vR1!sC$!$mJ&6E!vU1!sC$!$mJ&6F!vX-!s@$!$mJ&6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MQ!$m6$6AQ6LQ!$m#$6BQ6KQ!$lp$6CQ6JQ!$la$6DQ6IQ!$lR$6EQ6HQ!$lC$6FQ6GQ2@Q!$k}66@Q6M!$k}2!wM$Q1N!w]%O1S6NO2S6O!#47:!$k}Cf7!sv%7!sv'!%'G26!%'G$6!%'G6f7!yO,!sn,!#x;$6!%'E$6S!#37,SO!#x;-6RO2Q6!$+>$6T!s5%13Q6T!#37CS!#37,SO1Q6!%';&6UO!#37$U!#37'U!#37%U!#372VO1S6W!sT$V!#37'V!#37&W!s{+Q6V!#;&@XO!#OD9!s@%!#OD6!s@%!#OD6!s@%!#OD6!s@%!#OD6!s@%!#OD6!s@%!#OD3!s=%!$kC:!$j}Jf!#8Z+f8!xl%8O1f7Q!$j@'6Y!xk-Y!xk%7Q!$j$+6Z!$j$'6Z!xdDY!xd-Y!$j$,6[!xc&[O1S6\!xf&[!#sc$6]Q6[!{93^O1S6_!sZ$^!xi+!$Jz&6_!$;a'6^!xhA`O!#Y&9!s@%!#Y&6!s@%!#Y&6!s@%!#Y&6!s@%!#Y&6!s@%!#Y&6!s@%!#Y&3!s=%!$'SQ!~E>!$j/%6a!xW-a!xW%6Q!$io+6b!$io'6b!w{%!#\^%!zA$S6d!v]1!#\a%!sC&e!v`1!#\d%!sC&f!vc1!#\g%!sC&g!vf1!#\j%!sC&h!vi1!#\m%!sC&i!vl1!#\p%!sC&j!vo-!#\s%!s@&kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6q!$'C%6eQ6p!$'C%6fQ6o!$'C%6gQ6n!$'C%6hQ6m!$'C%6iQ6l!$'C%6jQ6k!$'C:6dQ6q!$'C/6a!|D-a!$hO,6rO!|D%r!s5%s!#99<!$'B7f9!y',9!y'%9O1f8Q!$gj'6t!tI-t!$N:,6u!}R&vQ6u!}R3wO1S6x!th$w!}R+w!}R'x!$gj'6w!}D3!%-8%9!}D5!%-5%9!}D5!%-2%9!}D5!%-/%9!}D5!%-+%9!}D5!%-%%9!}D5!%,~%9!}D2!%,{%9O!$'1<6]O1S6z!v/$]!v]%{!#7FD!wh$:!wh,:!wh%:O1f9Q!$g,'6!#PI,6|!$g,,6!$Fy$S6~!sG'VQ6~!$VG,6!#PO00S70!wD%!#s\4!s@%!#s\6!s@%!#s\6!s@%!#s\6!s@%!#s\6!s@%!#s\6!s@%!#s\3!s=%!#s\I6v!v$-v!{3-71O!z5,S72!ur1!sC$!#oP&7!uu2!sC$!#oP&74!ux1!sC$!#oP&75!u{1!sC$!#oP&76!u~1!sC$!#oP&77!v%1!sC$!#oP&78!v+-!s@$!#oP&79O2S7:O2S7;O2S7<O2S7=O2S7>O2S7?!#oP%73Q7>!#oP%74Q7=!#oP%75Q7<!#oP%76Q7;!#oP%77Q7:!#oP%78Q79!#oP:72Q7?!#s[26v!w10!#K-1v!w10!#K-1v!w10!#K-1v!w10!#K-1v!w10!#K-1v!w10!#K-1v!w10!#K--v!w10GO2S7HO2S7IO2S7JO2S7KO2S7LO2S7M!w1'AQ7L!w1'BQ7K!w1'CQ7J!w1'DQ7I!w1'EQ7H!w1'FQ7G!w1<@Q7M!#`%L6{!{u$]!#78&z!#Ad+]!~r3NO!#AV9!s@%!#AV6!s@%!#AV6!s@%!#AV6!s@%!#AV6!s@%!#AV6!s@%!#AV3!s=%!$&v?6[O1S7OQ6\O2S7P!#72@6}!#3=,}!#6?-}!vK3!$IP%!#6?5!$IP%!#6?5!$IP%!#6?5!$IP%!#6?5!$IP%!#6?5!$IP%!#6?5!$IP%!#6?2!$IP%!#6?Hu!v$-u!#6?-RO!~4/S!ur1!sC$!~4+T!uu1!sC$!~4+U!ux1!sC$!~4+V!u{1!sC$!~4+W!u~1!sC$!~4+X!v%1!sC$!~4+Y!v+-!s@$!~4+ZO2S7[O2S7!y>$]O2S7^O2S7_O2S7`!~4'TQ7_!~4'UQ7^!~4'VQ7]!~4'WQ7\!~4'XQ7[!~4'YQ7Z!~4<SQ7`!#6?3u!w10a!w10!sC%!w1+b!w10!sC%!w1+c!w10!sC%!w1+!#IB-_!sC&!w1+!#IB-`!sC&!w1+!#IB-a!sC&!w1+g!w1,!s@%!w1+hO2S7iO2S7jO2S7kO2S7lO2S7mO2S7n!w1'bQ7m!w1'cQ7l!w1'dQ7k!w1'eQ7j!w1'fQ7i!w1'gQ7h!w1<aQ7n!#6?L7P!{u$[!{u&7O!#6?+[!~r3oO!#6?:!s@$!#6?7!s@$!#6?7!s@$!#6?7!s@$!#6?7!s@$!#6?7!s@$!#6?4!s=$!$&sk6sQ1<Q6r!#Zc%r!#JL17pO1S7qQ13Q7!#x#%;Q7!$JP&7q!$e`'7p!#JL17r!vy%!#ZT4!s@%!#ZT6!s@%!#ZT6!s@%!#ZT6!s@%!#ZT6!s@%!#ZT6!s@%!#ZT3!s=%!$e`m!#l^=!$eg%7s!#U-+7sO!#l]%!$e]+7t!$e]'7tO!#Z_A7s!#K4+7s!$e],7!~,$3Q7u!si%<Q7!#P0$Q7!#P,27vO1S7w!sT$v!x_+!#Hj&7w!$e]'7v!#ZY?7x!xm%!#lF4!s@%!#lF6!s@%!#lF6!s@%!#lF6!s@%!#lF6!s@%!#lF6!s@%!#lF3!s=%!$e]G6!%JV$7y!#f2%S7z!#PAD!#`aA!t'%Q13!s?-!t&%{!xy%!#zy,7!#zy%!$eg17{!sW%}O2Q7}!s\%~Q!s5$13Q7~!yWD!#Qe,!t1$!sw%O2S80!yX%80O1S8!y[&80!#Q{$82Q8!#zS1S83O1S84!sZ$3!y^'8!#vM$WQ84!t%+Q83!y_@8!$z{%!#7I4!s@%!#7I6!s@%!#7I6!s@%!#7I6!s@%!#7I6!s@%!#7I6!s@%!#7I3!s=%!#a:lQ6P!x:$8!#3U+Q8!#{1%!$en16P!xp$87O2Q8!#W&$88Q8!#xy%8!yi$S8!%CS%!#_9$8:!vt1!%CV%!sC&;!vw1!%CY%!sC&<!vz1!%C\%!sC&=!v}1!%C_%!sC&>!w$1!%Cb%!sC&?!w'1!%Ce%!sC&@!w--!%Ch%!s@&AO2S8BO2S8CO2S8DO2S8EO2S8FO2S8G!#aQ%8;Q8F!#aQ%8<Q8E!#aQ%8=Q8D!#aQ%8>Q8C!#aQ%8?Q8B!#aQ%8@Q8A!#aQ:8:Q8G!#aQ/8!%@$'N!wv%!wd%O2S8HO!|]%H!s5%I!#3D:!#aRT!#3M+!s?,!y&%!$qX$8K!tc-KO1Q8J!tc'!$pn%8MQ8!$ET28NO1S8O!u&$N!~,+!$US&8O!sl+Q8!$US28PO1!#am8!s@%!#am6!s@%!#am6!s@%!#am6!s@%!#am6!s@%!#am6!s@%!#am3!s=%!#am@8!vr$Q!v0$!v^&R!#8RD!#amA!x',!s?,!x'%!$pr$8T!x'-TO1Q8S!x''!#w,$S8!#v_&1VQ8V!sH-Q8!#vd1S8W!w_%!#Ro4!s@%!#Ro6!s@%!#Ro6!s@%!#Ro6!s@%!#Ro6!s@%!#Ro6!s@%!#Ro3!s=%!#RoI8M!v%-M!{P0!#yH%!#LM$8Y!us1!#yK%!sC&Z!uv1!#yN%!sC&[!uy1!#yQ%!sC&\!u|1!#yT%!sC&]!v#1!#yW%!sC&^!v&1!#yZ%!sC&_!v,-!#y]%!s@&`O2S8aO2S8bO2S8cO2S8dO2S8eO2S8f!#Ne%8ZQ8e!#Ne%8[Q8d!#Ne%8\Q8c!#Ne%8]Q8b!#Ne%8^Q8a!#Ne%8_Q8`!#Ne:8YQ8f!#Rp2!w?$!w1,!%^~0!sC%!w1+!%^~0!sC%!w1+!%^~0!sC%!w1+!%^~0!sC%!w1+!%^~0!sC%!w1+!%^~0!sC%!w1+!%^~,!s@%!w1+nO2S8oO2S8pO2S8qO2S8rO2S8sO2S8t!w1'hQ8s!w1'iQ8r!w1'jQ8q!w1'kQ8p!w1'lQ8o!w1'mQ8n!w1<gQ8t!#K\L8R!{v$2!#7U&Q!#B\,2!~t3!#Wi%!#BN5!#Wf%!#BN5!#Wc%!#BN5!#W`%!#BN5!#W]%!#BN5!#WZ%!#BN5!#WW%!#BN2!#WT%!#BN5!#b2&!#F6$vQ8!~]$w!#7O@8U!#3?,U!#6B/!$-c28!#LU%!#6B5!#LU%!#6B5!#LU%!#6B5!#LU%!#6B5!#LU%!#6B5!#LU%!#6B5!#LU%!#6B2!#LU%!#6BHL!v%-L!#6B/!#x\-S8!&#n08!#x_-S8!&#n08!#xb-S8!&#n08!#xe-S8!&#n08!#xh-S8!&#n08!#xk-S90!v&1!#xn-S9!&#n,8!#xq-S92O2S93O2S94O2S95O2S96O2S97O2S98!~7'{Q97!~7'|Q96!~7'}Q95!~7'~Q94!~7&90Q93!~7&91Q92!~7<zQ98!#6B3L!w1/99!w11L!w1/9:!w11L!w1/9;!w11L!w1/9<!w11L!w1/9=!w11L!w10>!w11L!w10?!w1-L!w10@O2S9AO2S9BO2S9CO2S9DO2S9EO2S9F!w1&9:Q9E!w1&9;Q9D!w1&9<Q9C!w1&9=Q9B!w1'>Q9A!w1'?Q9@!w1;99Q9F!#6BMw!{v$!$N0&8v!#6B,!#R[29GO!#6B9!s@%!#6B6!s@%!#6B6!s@%!#6B6!s@%!#6B6!s@%!#6B6!s@%!#6B3!s=%!#b5k8IQ1<Q8H!#\T$8H!v?3HO1S9IQ13Q9H!#Jm&9H!vz&9I!#M@'Q9!sa4J!vz%!#b64!s@%!#b66!s@%!#b66!s@%!#b66!s@%!#b66!s@%!#b66!s@%!#b63!s=%!#b6_7z!#b6IQ6!$=p$9K!#V&+9KO!$On-7yO2Q7!$X>$9L!s5%13Q9LO!#[eA9!#PI,!sz$6!$=x&9MO1!sj$!&0f%<Q9M!xi%9M!x-3NO1S9O!sT$!#PX'9!#PX&9O!s{+Q9N!#[_?9!#Pf%!#b@4!s@%!#b@6!s@%!#b@6!s@%!#b@6!s@%!#b@6!s@%!#b@6!s@%!#b@3!s=%!$f1s6Of2Q6!vL/000S9!$J6$9!$J67!$P_2Nf5O1!$f8$9!$J6$9!$J6,9!$J6%!$Q'%9RO2Q9!#ho$9T!s5%13Q9!$J6C9!$J6,!sz$9!$J6&9!$J6%9!$J6'9!$J6%9!#BQ29VO1S9W!sT$!$J6'9!#RU&9W!s{+Q9!$J6@9!#Ol%5!yW5!#Oi%5!yW5!#Of%5!yW5!#Oc%5!yW5!#O`%5!yW5!#O]%5!yW5!#OZ%5!yW2!#OW%5!yW]6!&=_'Ef4!xt,4O!$cr-!$_&$O!s/+!xX$Y!$VU'9Y!xX/!$f;A!sh$Q1N!&OB%1S9ZO2f1Q9Z!zo3[!sE%\!zo7!ty3!su$f3Q5{Q9[!tn%]!zo-]!uE09\O!s'$!sM$^!s5%13Q9^!zoD]!zo-]O1Q!tr%O2S9_!zo&_!zo+_!zo&!&6\1S9`O1S9a!sT$`!zo+`!zo'a!s{+Q9`!zo?!vM01S9b!z}%!$f94!s@%!$f96!s@%!$f96!s@%!$f96!s@%!$f96!s@%!$f96!s@%!$f93!s=%!$f98!#5VJ!&`4+Q15!y9'=f3!&&d13O!&&d1f3!z,3cO1S9df0!wW%!z$%9!$o2,!sG%eQ14f2!{C%9dO2Q9!$o2$9f!{u,f!{u:0!{u,!#Df$IQ9d!yb$!t%$g!{V%hO2f0Q9h!tn3i!sE%j!{u6!tv,9eQ9g!tn&!uA$9i!tm%k!u?-k!{t%!u<'jO2Q9j!sM%l!s5%13Q9l!{tDk!{t-kO1Q!tq%O2S9m!{t&m!{t+!&Wf$Q9m!{t3nO1S9o!sT$n!{t+n!{t'o!s{+Q9n!{tJ!s}$p!{t%3!{t5!s@$\!s@4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@'!{t+!s=$b!s=%!{t2!{`/g00W3f3f2!xP$4S9q!ua<q!ua<q!ua<q!ua<q!ua<q!ua<q!ua9q!ua=i212cppB0121i221e!s1$2i233src!s3$3i241s!s1$4o").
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
  ltac2:(KReplay.run1z (kr_t_InflateHmBridge ()) [] "#&Y-p%1p%2p%3p%4p%5p%6p'2g001jS10g00XKg00Y`S11g00ZBS12g00ZbS13Q10Q10pB1000O2S14O1g00[nf1!s/$]DS15g001PS16Q!se$00S17!sC%]S18f3f2f1O3g00_6S19Q17O1O3!sG$_Xf!s/%HHS1:Q16Q!t\$2HS1;g00a9S1<Q17g00aVS1=g00bnS1>f3O1O3S1?O1Q!sO$dHS1@g00e\S1A!sD$1S1BO1O3Q!s}-SfS1CQ!s\%CQ!sF11Q1!tX%g4S1D!sK&DQ!sk59;S1E!sF&E!sF6U>S1F!sF&F!sF0g006SS1Gg00hRS1Hg00ilS1IQ17Q1=Q!uM,JO1Q!sE$jIS1KQ!uH,L!ss%!t8&k]S1MQ!sT%MQ!sC%O2!s$,!td+Q1;Q!vf$!t5&4!t5%N!v\$Q1@Q1A!s:$1S1O!uE0!vE$N!vM&O!vM5!v@$N!s-&!sa3E!sA&E!sA5F!sA&F!sA2GQ1HQ!v//!tx&P!v/$Q!v&%!tx&Q!v&,!uu$P!u}&Q!u}1!sH$2!yZ%m9S1RO2S1Sg00nJS1Tf6f5Q18f6f5f4O3O3!vF$S!uV$0!x}$odS1Uf4f6f5O3O3O3f0!vs96!tF$!vp-6O1!s$$!vm2!sY-!{n$S1V!w#&!s\$7!uT%W!w3:V!s-&W!w35V!w3&W!w35V!w3&W!w3@!t]&X!w3/!t]&Y!w32X!w3&Y!w33!u`:8!t%%Z!u`/8!t%%[!u`:Z!s-&[!u`5Z!u`&[!u`5Z!u`&[!u`@!t]&\!u`/!t]&]!u`2\!u`&]!u`/!sF$SQ1Tf:f9Q18f:f9f8!yV5Q1Uf!sC$!yQ3!v<1:O!yQ&!v9':!yQ3!v6-!s^-;!u=%^!s@&!sa$;!u=%_!vT5^!vT&_!vT5^!vT&_!vT@!t=&`!vT/!t=&a!vT2`!vT&a!vT1!uC?<!t+%b!uC/<!t+%c!uC5b!uC&c!uC5b!uC&c!uC@!t=&d!uC/!t=&e!uC2d!uC&e!uC,!xo,>f=Q18f>f=f<!xo9<f>f=!xo0!uw9>!xt'!ut'>!#3G5E!sY0?!u;%f!v'&!s\$?!u;%g!v75f!v7&g!v7@!sz&h!v7/!sz&i!v72h!v7&i!v7/!ty:@!s}%j!ty/@!s}%k!ty5j!ty&k!ty@!sz&l!ty/!sz&m!ty2l!ty&m!ty'!x0,BfAQ18fBfAf@!x09@fBfA!}y3!uU1B!x''!uR'B!x'6F!sY0C!sY'F!sY&C!sY3!ug4!sY$S1n!ug/!s\$S1o!ug2n!ug&o!ug,!tV:D!tV3D!tVD!sY$S1p!tV/!s\$S1q!tV2p!tV&!s>$!w=/FfEQ18fFfEfD!w=9DfFfE!w=3!u21F!u23F!u2DG!u2%r!u2/G!u2%s!u22r!u2&s!u2'!sy:H!sy%t!sy/H!sy%u!sy2t!sy&!s>,!v'$JfIQ18fJfIfH!v'9HfJfI!v'0!tU4J!v''!tR'J!v',!tO+!sV-K!sV'M!sV&K!sV'g00@AS1vg00@_S1wg011@S1xfM!w,&L!uT%y!s_&!s5&zg012[S1{!s:+O4S1|Q1wQ15!tR$1Q17O1!s7$!s1%f0!#5e$!sA,!#5k0M!vy%}O1g013oS1~!#CQ$W3S20!sP0N!sP$21!v43!s>&2!u_%22O1S23g014QS24!sD$4O2S25!tP$4!tf+LQ12Q!#Ll0!u&/~Q17Q20g015kS26!tX0P!t@%7f1f0O3S28!ta3!sG&9!ta&9O1S2:Q24!s?$4O2i201pi211bi221gn2001120000120121122Q!#M^%i231an101123000210!sO$S2;i241x!s@%4!s@'10!u1'1}O2S2<n010!s#$20!sB$!#N[+!zZ,OfN!ww/1!ww521O1S2=!v4+!v+0O!uc%>!u{3!s>&?!u{&?O1S2@Q24!s?$!wY$A!wY2M!wYHQ!wT2Q!t6%B!wT'C!tW3!sG&D!tW&DO1S2EQ24!s?$4O2!wE?!w@7F!w;<21O2S2G!w;1!~K7MfOfNO3O3S2HO3i252NNpB1125pB0121Q1v!wL%!|?&yO1S2I!s9,!|{:Q1xfN!}x&M!}i$2J!}x&!s5&KQ!}s%M!}s&2L!x\1f0Q25Q2;!uY6!ycWQ1xfO!t_&N!tP%!#4:&!s5&N!t_&!s5&OO4S2P!tb21Q2AQ!w=8!w262HO3!vi%i261o!vn$6!vn$!#6N$zO1!s1$!va;!v03!{f$JO1S2Q!zA-!tc$3Q!#3g+!sU$!#3dRQ28f3Q!~y0!zKQ!wmk!w93!uk$MO1S2R!t{->f2Q!}y0!uk2!}vKCf4Q!}8^!xvS!xq$3!xq$!#;i$!xq$0!xqN!xi1Q1HQ2NO1S2Sf1!xqf!#=f+P!{k%TO1S2Uf3!y,~!y,Z!x}1!u/,O!u/%VO1S2Wf2!y9f!t&,Q!t&%XO1S2Yf4!yM~!yM1i271z!yR$7Q!#@r%!#@uM!vH22WQ1MQ!v?%Z!v=g2Y!sw$!v4$[!v2~!y?:PfO!#>rA!#8C$!y/&\O1S2]!u7-7Q2U!u7$!{R$^!{P-!v02N!#>RWR!#>1$_!#>R$!yb,R!t]%`O1S2a!tN$!s1$bQ24!sB$!v_g!tb&>O2!#>FB2!vN,!s9-!sG+O2S2c!w+$!sO4O2S2d!w<+2dQ2]g017DS2e!sz5!#C;'@!#3j,fQ2UQ2^g00B:S2gg00CKS2hg017dS2i!#=+%!sS&jO1g019;S2k!wx$O2O1S2l!wu%9!t`%4Q!tJ7!x:[@!wt-m!x4&2aQ2bQ2gQ2hQ!tp+!sJ&nO1Q2k!x=$!tk%o!x:Ci283ans!x/%8!xA-!tW$0g01:XS2pg00JYS2qg00KiS2rg00LGS2sO1Q1EQ2\O1O2Q2rQ2s!tH$2O4!y%41Q!w\=\!v`/!}/22e!yD01!{E$Sf1g01;hS2tfSf0Q2`Q2nO4S2u!sV$7Q1Rg01=CS2v!vd&!#6>%wg01>]S2xO2g01@1S2yQ2Xg01AOS2zO2O4S2{i292soi2:2s'!u>%9!u>':00f0O4i2;5asked!vz&4!vz'912;O3!#6;&f0Q2Q!z]%O!~{+!#^X/2>O!}S&!#6Q0!#D$1!y+,BQ2YQ!#5B/S2|!yx2O!#34WSO1O3!#312S!vU%}O1S2~Q1MQ!s1$30Q24!sB$!yu:S31!#34P!#6\6RfQ!v#22!u3-_!{p'!#4b'S3!#652P!v#XT!v#7T!v#$33O1S34Q1MQ!s1%5Q24!sB$!v#<6!v#O!#5tF2c!v4&2df2!|c>0Q2m!vB'oO4S37!#4VPP!#4VQ!v@$!vU&34Q35!#4S2!va&8!#4S$33!#4S$!vX=9!vX1!#4L4Q2pQ2q!#3~&Q1EQ2w!#482S3:!#4;;!#3]6Q2tfUf0Q33Q38O4S3;!#3X'Q!#3S'!{|%3<Q2xO2Q2yQ2}Q!#3D%3=!#388!#3/@i2<4Ewbk!s4$<f0!#3/57!xH&3f0O2!#3732|!|R/g01BeS3>Q1SQ2tfSQ37!#5y'3?!uG-0!xR$!{_%7!#>q%f1i2=1y!wZ3412=!}%2Q2y!#Va/RO1O3g01CAS3@fSfR!#8Y$g01D[S3AfSfR!yK%f0Q2~Q!#3L,S3Bi2>1spB012>!sx$0g01F;S3C!sY%g01FWS3D!yw$2S3E!yz'!}5&S3F!s]$6!zU&3Df2f1O2S3G!}{,U!w~%HO1S3I!}{$!s1$JQ24!sB$4f0O3i2?1i!tW$?g00FSS3KQ17Q3FO2Q3DQ20f1!tJ4Lf0O2g01H2S3Mf1f0!sH15O6i2@1t!s|$@!u[/Q!uV-ISS3N!uV'O!t24P!uV1N!uV'QQ3IQ!u:2!u5%Q!u0&PO2Q3NQ!tt+JnS3R!tt8!to2g01LOS3S!wv6T!#k/'g00HcS3UQ3BO1Q3Uf0O!#l~-g00LlS3V!sE&V!sE5NES3W!sE&W!sE5O]S3X!sE&X!sE5Q6S3Y!sE&Y!sE5RNS3Z!sE&Z!sE2Q1C!s@%1C!s@'!#kD&!s=%F!s=%!#x$&!s$%S3[!sh,3UQ3L!um%1O1O3S3\!sC-V!sC&Vf!#p213W!s@&W!s@4X!s@&X!s@4Y!s@&Y!s@4Z!s@&Z!s@31C!s@%1Cf1!uW2!s=$F!s=%!uU1]!uR,20f2!yu2S3^!uf%2O1!#np,!sS%!#;w,V!|z%_O1S3`!|z$!s1$aQ24!sB$4!sl%!$2&$3b!vT020f4!sp,W!sp%cO1S3d!sp$!s1$eQ24!sB$4S3f!w+%4!w+5!s@$W!s@4X!s@&X!s@4Y!s@&Y!s@4Z!s@&Z!s@31C!s@%1C!s@'!w++!#z'$!s=%!w+1g!uh35!uh,X!uh%hO1S3i!uh$!s1$jQ24!sB$4S3k!uh%5!v]%l!uk1!sC$W!sC%!uk1!s@$X!s@4Y!s@&Y!s@4Z!s@&Z!s@31C!s@%1C!s@'!uk+!s=$F!s=%!ui/m!yB06!uf,Y!uf%nO1S3o!uf$!s1$pQ24!sB$4S3q!yE%6!z31!vW$7!so,Z!so%rO1S3s!so$!s1$tQ24!sB$!z3$V!$1y%3u!vT020f!#\s,[!sp%vO1S3w!sp$!s1$xQ24!sB$4S3y!w+%8!w+5!s@$X!s@4Y!s@&Y!s@4Z!s@&Z!s@31C!s@%1C!s@'!w++!s=$F!s=%!w+/z!uL39!uL,\!uL%{O1S3|!uL$!s1$}Q24!sB$4S3~!uL%9!vA$40!uO1!sC$X!sC%!uO1!s@$Y!s@4Z!s@&Z!s@31C!s@%1C!s@'!uO+!s=$F!s=%!uM+41!yS0:!uJ,]!uJ$42O1S43Q1MQ!s1%4Q24!sB$4S45!yS%:!yS1!v;$;!so,^!so%6O1S47!so$!s1$8Q24!sB$!yS$W!$2>%49!v8020f<!sp,_!sp%:O1S4;!sp$!s1$<Q24!sB$4S4=!vh%<!vh4!s@%Y!s@4Z!s@&Z!s@31C!s@%1C!s@'!vh'!s=%F!s=%!vh,>!u03=!u0,`!u0%?O1S4@!u0$!s1$AQ24!sB$4S4!#<w%=!u}%C!u31!#<u%=!u35!#<p%=!u35!#<p%=!u32!#<p%=!u3,S4D!xs0!#eQ,a!u-%EO1S4F!u-$!s1$GQ24!sB$4S4H!xs%>!xs1!uw$?!so,b!so%IO1S4J!so$!s1$KQ24!sB$!xs$X!$2]%4L!ut020f@!sp,c!sp%MO1S4N!sp$!s1$OQ24!sB$4S4P!vL%@!vL5!s@$Z!s@31C!s@%1C!s@'!vL+!s=$F!s=%!vL'Q!tl3A!tl,d!tl%RO1S4S!tl$!s1$TQ24!sB$4S4U!tl%A!ua%V!to1!sC$Z!sC%!to1U!to%A!to2!s=$F!s=%!tm%W!x;0B!tj,e!tj%XO1S4Y!tj$!s1$ZQ24!sB$4S4[!x;%B!x;1!u[$!#jS,f!so%\O1S4]!so$!s1$^Q24!sB$!x;$Y!$36%4_!uX020fD!sp,g!sp%`O1S4a!sp$!s1$bQ24!sB$4S4c!v0%D!v05c!v0%D!v02!s=$F!$3_%!v0$d!tP3E!tP,h!tP%eO1S4f!tP$!s1$gQ24!sB$4S4h!tP%E!uE%i!tS1h!tS%E!tS2!s=$F!s=%O2S4j!w[0F!tN,i!tN%kO1S4l!tN$!s1$mQ24!sB$4S4n!w[%F!w[1!u?$!#NC,j!so%oO1S4p!so$!s1$qQ24!sB$!w[$Z!$4/%4r!u<020fH!sp,k!sp%sO1S4t!sp$!s1$uQ24!sB$4S4v!ul%H!ul2!s=$F!s=%O2S4w!t43I!t4,l!t4%xO1S4y!t4$!s1$zQ24!sB$4S4{!t4%I!u%%|!t7-!s@$F!s@'}!v{0J!t2,m!t2%~O1S50!t2$!s1$1Q24!sB$4S52!v{%J!v{0!t{%K!so,n!so$53O1S54Q1MQ!s1%5Q24!sB$4!tx%K!t^$56!tx,20fL!sm,o!sm%7O1S58!sm$!s1$9Q24!sB$!sm$FfL!sm%:!#yL%3UfMO!#yK$6Q10f!s8$NO1!#QF%7S5;Q3K!sP,O2S5<!v'&M!tK,p!tK%=O1S5>!tK$!s1$?Q24!sB$4S5@O1fIO6i2A2H!#Qk$Ai2B2H!#{+$!$/'$!#\D$!#gq$12!s/&i2C2H7!sL$Ci2D2H4!s2$D!sX=!sR'E2H!u=%E!sR+1!sR;F2H2!s2$F!sREG2H1!s2$G!sREH2H!s2%H!sREI1H!s1$I!sQ=i2J2a0pB212J!#UJ'Q3TQ!#R@$3\Q!#Or+WQ!#O^$W!#O^'3bQ!#L3$3lQ!#IQ+WQ!#Hy$W!#Hy'3uQ!#Ej$40Q!#CL+WQ!#Bt$W!#Bt'49Q!#@%$4CQ!#>#+WQ!#=O$W!#=O'4LQ!#:x$4VQ!#9:+WQ!#8b$W!#8b'4_Q!#6O$4iQ!#5,+WQ!#4U$W!#4U'4rQ!~^%4|Q!}X,WQ!}$%W!}$+56Q!{P,W!{P4W!{P1A!{P'W!{P'B!s{$@O1fA!#Y_%A!zlC!x:%!z`I!zZI!zTI!zNI!zHI!zCC!z=IV!z=&V!z=BV!z=&V!z=BV!z=&V!z=BV!z=&V!z=BV!z=&V!z=BV!z=&V!z=BV!z=&V!z=9V!z=4V!z=1C!z='V!z='D!s{$@O1fE!z=~!z=~!z=~!z=DX!z=&X!z=BX!z=&X!z=BX!z=&X!z=BX!z=&X!z=BX!z=&X!z=BX!z=&X!z=BX!z=&X!z=9X!z=4X!z=1E!z='X!z='F!s{$@O1f=!z=~!z=~!z=~!z=DY!z=&Y!z=BY!z=&Y!z=BY!z=&Y!z=BY!z=&Y!z=BY!z=&Y!z=BY!z=&Y!z=BY!z=&Y!z=9Y!z=4Y!z=1G!z='Y!z='H!s{$@O1f9!z=~!z=~!z=~!z=DZ!z=&Z!z=BZ!z=&Z!z=BZ!z=&Z!z=BZ!z=&Z!z=BZ!z=&Z!z=BZ!z=&Z!z=BZ!z=&Z!z=9Z!z=4Z!z=1I!z='Z!z='J!s{$@O1f5!z=~!z=~!z=~!z=C1C!z=%1C!z=A1C!z=%1C!z=A1C!z=%1C!z=A1C!z=%1C!z=A1C!z=%1C!z=A1C!z=%1C!z=A1C!z=%1C!z=81C!z=31C!z=1K!z=&!sP%O2S5L!s{$@O1f1!z=~!z=~!z=~!z=&O<O4!vp$SQ1TfSfRQ32O!$6L2!$2S03?!$5e+O3O3ei2K2_!#S|$K!s+$<i2L2bw!s2$Lf0O!zA%!$1K%2=!se$3O1O3!$69&!$=[3!$6M+0Q!$;Z>!$;H@!sl,1Q!$9G>!ugB!$5<&!sz5!$6i>2uQ2{!$5'4Q3:!vU%!$@y%N!sy$!$9$4!v10!u3,!u_1TfS!$9d=1!$=A;U!|o$1!$9j$!$$u/O2S5M!$4r21122!vBL!t]K@Q!$3`&!tW1!$;C0!sG$!$;@%H!$;@@Q3;Q!$9=6!$;;:3<!$HM4!$EZ/!wY@5M!wY0!$9''W!uV0!$+<$5!$3{$3Q3`Q3a!uY3!sJ&O!u\&_!u\'Q3_Q5OO4S5P!$9q/26!$9t2VO1f1!v13412=!tE1!$,W%!$9u2V!}@$3@fWfV!u|%Q3AfWfV!ws+f0f3f2O3S5QQ3dQ!$,Y-5R!#3N$Q!$7=0Q3DQ26f1f4f3O3S5Sf0O2Q3iQ!$'S-5TQ!$7A-26Q3G!%6$$Q3oQ!$%=,!$7A35T!$9K&Q5S!s}4U!t;%MQ5Sf0!sD1!$7R4!u+1NQ!ty:V!ty4Q!tyJV!$9<$!td'R!tdI3SQ!w36WQ!#p7+UQ5RO1!s-$!%:K%!sA+V!sA&V!sA5W!sA&W!sA5X!sA&X!sA5Y!sA&Y!sA5Z!sA&Z!sA41C!sA%1C!sA+!s>%F!s>&F!s>&!#}9&!#wf%5X!u\1U!u\&SO1O3S5Y!u_1U!u_&S!u_5U!u_&S!u_5U!u_&S!u_5!#xM$!sA5Z!sA&Z!sA41C!sA%1C!sA+!u_+!#xM$!s>&!u]1Z!uZ,!|t%2!yh8S5!#xC%!$9/5Q26f3!%>{$S5\Q3sQ!$1j1UQ5\!vU%]!vU0!sa%4f7f6O3S5^Q3wQ!$1[-5_!vu&^!vu5_!vu&^!vu5_!vu&^!vu5_!vu&^!vu5_!vu&^!vu5_!vu&^!vu2_!vu&^!vu5`!u_65f8f7O3S5aQ3|Q!$1n-5b!u_&a!vE%c!ub1b!ub&a!ub5b!ub&a!ub5b!ub&a!ub5b!ub&a!ub5b!ub&a!ub2!%9h%5!%;4/O2S5d!xy36!%>f$Q43Q!$1~-5eO!$8S:Q26f7!%?%$S5fQ47Q!$1n1VQ5f!v8%!$<g-!#;'%f8f;f:O3S5hQ4;Q!$1_-5i!vX&h!vX5i!vX&h!vX5i!vX&h!vX5i!vX&h!vX5i!vX&h!vX2i!vX&h!vX3j!uB69f<f;O3S5kQ4@Q!$1q-5l!uB&k!v$%m!uE1l!uE&k!uE5l!uE&k!uE5l!uE&k!uE5l!uE&k!uE2l!uE&k!uE/S5n!xu3:!%>l$Q4FQ!$2$-5oO!$7u:Q26f;!%?/$S5pQ4JQ!$1p1WQ5p!us%q!us0!sa%<f?f>O3S5rQ4NQ!$1a-5s!v;&r!v;5s!v;&r!v;5s!v;&r!v;5s!v;&r!v;2s!v;&r!v;1t!t}6=f@f?O3S5uQ4SQ!$1r-5v!t}&u!uc%w!u$1v!u$&u!u$5v!u$&u!u$5!$&j$!sA+!u$+!$&k$!s>&!t~'x!x;3>!%>w$Q4YQ!$2$-5yO!$7=:Q26f?!%?:$S5zQ4]Q!$1p1XQ5z!uV%{!uV0!sa%@fCfBO3S5|Q4aQ!$1a-5}!uv&|!uv5}!uv&|!uv5}!uv&|!uv2}!uv&|!uv/~!t`6AfDfCO3S60Q4fQ!$1q-61!t`%60!uF$62!tc0!sD%Z!sD&!tc0!sA$1C!sA+!tc'!s>%F!s>&!ta$63!wY3B!%?;$Q4lQ!$1~-6!$NY%!$6[5Q26fC!%?V$S65Q4pQ!$1n1YQ6!$KY$66!u90!sa%DfGfFO3S67Q4tQ!$1_-68!uY&7!uY58!uY&7!uY28!uY&7!uY,9!tC6EfHfGO3S6:Q4yQ!$1n-6;!tC&:!u%%<!tF1;!tF&:!tF2;!tF&!%QF$2S6=!vw3F!%@/$Q50Q!$1z-6>O!$5w:Q26fG!%@J$S6?Q54Q!$1j03ZQ6!$?Z$6@!tt0!sa%HfKfJO3S6AQ58Q!$1^,S6!$B<$Q6!$<~1!s>%F!s>&O2S6C!s~6IfLfKO3S6DQ5>Q!$19-6E!s~&!%Fc$6F!t%-E!t%&!sA&G!v=3JfMfLO!$V&,qO1O1S6HO1Q1MQ!s-$24!s<$4S6IO!$5O:Q26fKfNfMO3S6!$6L,r!su%K!su&K!su%r!vi&1CQ6!ss$S6L!u',!st%L!%9H$S6!$4=,s!st%N!st&N!st%s!st'FQ6!%B\$6O!$5]'Q26fMfPfOO3S6PO1Q5;Q!$5@&Q6P!t&,t!t&%Q!t&&Q!t&%t!uo%R!$5;$pB!#`~[!#_>>!#`~~!#`~~3!#Pj+5WQ!#Mz$5YQ!#KL+WQ!#K/$!$4X+5]Q!#Gt$5cQ!#EC+WQ!#D~$!$4X+5gQ!#B0$5mQ!#?t+WQ!#?W$!$4X+5qQ!#<~$5wQ!#;/+WQ!#:j$!$4X+5{Q!#8V$62Q!#6|+WQ!#6_$!$4X+66Q!#4h$6<Q!#3S+WQ!#36$!$4X+6@Q!}\%6FQ!|d,WQ!|1%!$4X+6LQ!zK,WQ!z@%AQ!$40$!ym$A!ym~!ym~!ym~!ymDV!ym&V!ymBV!ym&V!ymBV!ym&V!ymBV!ym&V!ymBV!ym&V!ymBV!ym&V!ymBV!ym&V!ym9V!ym&CQ!$3`$!ym$E!ym~!ym~!ym~!ymDX!ym&X!ymBX!ym&X!ymBX!ym&X!ymBX!ym&X!ymBX!ym&X!ymBX!ym&X!ymBX!ym&X!ym9X!ym&EQ!$38$!ym$=!ym~!ym~!ym~!ymDY!ym&Y!ymBY!ym&Y!ymBY!ym&Y!ymBY!ym&Y!ymBY!ym&Y!ymBY!ym&Y!ymBY!ym&Y!ym9Y!ym&GQ!$2h$!ym$9!ym~!ym~!ym~!ymDZ!ym&Z!ymBZ!ym&Z!ymBZ!ym&Z!ymBZ!ym&Z!ymBZ!ym&Z!ymBZ!ym&Z!ymBZ!ym&Z!ym9Z!ym&IQ!$2@$!ym$5!ym~!ym~!ym~!ymC1C!ym%!$2@,!ym81C!ym%!$2@,!ym81C!ym%!$2@,!ym81C!ym%!$2@,!ym81C!ym%!$2@,!ym81C!ym%!$2@,!ym81C!ym%!$2@,!ym/1C!ym&KQ!$1p$!ym$1!ym~!ym~!ym~!ym&!$1p0WfV!$+\;V!w3$!$#16O!$+EB5P!$&\:5N!$&\8e!tl$!$2f$!$aC$1!wz-1!x#$121!s%$!$bo$0!$3$$!$2b09!s-0!%=3%N!$/a,QfP!sD,!u:@!%?n-2f!%?b+T!%?b%!%AK;f!uX9f0Q3K!tx3O2O1O!uf%5!$-A$601021!uh%!s>$<!s>2101f?O1!xB$6!%?~2<!$,t8OQ2MQ2NQ2OO4S6S!uR,!$,$1N!$,$:!up$2Q3@fOfN!uJ%Q3A!%`I$7f!zE%!$&5'!%;M$E!uN&@!sC7O!sC5!$ia'0!v1+!s>/W!s>:V!s>:X!s>:Y!s>:Z!s>9!%:J%!s>&!|K1OfNQ2G!y]B6S!$;=1!sp$Kn0!x9%02010!x;%!%pq>!%Q&$!%`x,I!}m,1}Q1HQ2!#`N%2!#`N%M!}_%!sX$!$9s+K!%K+K2>!}6$3Q2WQ!%at/!$6B71!%Q4N!t4$!#3p-!$p#$6T!%]T2!{3/S6U!w@,NfM!%jZN2S!v8$NO1S6VQ!%j[e2UQ!%av/!v2d!%jH2O3S6W!%QSHwQ2d!ux,2dQ2Q!%Q]@MQ2SQ6V!$9F+2!$9:%2N!$9:&!%QqPL!ykMf!yk'!v_%l!v[I!%QBGJO!%^T`J!%^TUQ2tfQf0Q2TQ2j!vI&!#9&'\!#9&+V!#9&%!%QcVeQ!{`+!y%5UfL!#l@$O3S6X!sY,!&0c1!|o&YO1f0O6Q1HQ!s2$1O6Q1DQ6T!#V4$g01NPfMfLO2g01OkfMfLfJO3O!#9]218!sA$KO3!$E68!}U$8fN!#nw$O3Q!ti-fIO1i2M3En!%{m$Mi2N3Eob!s3$N!#C-AIi2O3_!$x|%O!sSEP3_!$x}%P!sSC!s+$<!#BHAIi2Q3_!$yL%Q!sSC!#88$!#BuA!$Mg$5i2R1G!s1$!$AP$3i2S1!$Ly$Si2T5flush!s5$To").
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
