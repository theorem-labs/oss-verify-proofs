(** * DU/Zc/ZcU2DtBlind2U: the header loop, the leave and one inflate call do not read the call's data_type (unit-d,
    the proof of ZcU2DtRunU.U2_DT; part 2 of ZcU2DtBlindU). Machine-free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader InflateHead HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePad InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2DtU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require Import ZcU2DtBlindU.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The header arms (InflateHead's AMH), on the same change *)
Definition dth (x : hw) (d : Z) : hw := (dtw (fst x) d, snd x).
Definition dthmap {A} (d : Z) (r : hres A) : hres A :=
  match r with HRun a x => HRun a (dth x d) | HLeave x => HLeave (dth x d) | HRet rc x => HRet rc (dth x d) end.
Definition dcomh {A} (m : AMH A) : Prop := forall x d, m (dth x d) = dthmap d (m x).

Lemma dh_bind : forall {A B} (m : AMH A) (f : A -> AMH B), dcomh m -> (forall a, dcomh (f a)) -> dcomh (hbind m f).
Proof.
  intros A B m f Hm Hf x d. unfold hbind. rewrite Hm.
  destruct (m x) as [a x'|x'|rc x']; cbn [dthmap]; [apply Hf| reflexivity| reflexivity].
Qed.
Lemma dh_ret : forall {A} (a : A), dcomh (hret a).          Proof. intros A a x d. reflexivity. Qed.
Lemma dh_leave : forall {A}, dcomh (@hleave A).             Proof. intros A x d. reflexivity. Qed.
Lemma dh_gs : forall {A} (f : inflate_state -> A), dcomh (hgs f). Proof. intros A f x d. reflexivity. Qed.
Lemma dh_gr : forall {A} (f : iregs -> A), dcomh (hgr f).   Proof. intros A f x d. reflexivity. Qed.
Lemma dh_gh : dcomh hgh.                                     Proof. intros x d. reflexivity. Qed.
Lemma dh_lift : forall {A} (m : AM A), dcom m -> dcomh (hlift m).
Proof.
  intros A m H [w h] d. unfold hlift, dth. cbn [fst snd]. rewrite H. destruct (m w); reflexivity.
Qed.
Lemma dh_head_upd : forall f, dcomh (head_upd f).
Proof.
  intros f [w h] d. unfold head_upd, dth. cbn [fst snd]. change (w_s (dtw w d)) with (w_s w).
  destruct (is_head (w_s w) =? 0); reflexivity.
Qed.
Lemma dh_hgw_bind : forall {B} (k : iw -> AMH B), (forall w d, k (dtw w d) = k w) -> (forall w, dcomh (k w)) ->
  dcomh (hbind hgw k).
Proof.
  intros B k H1 H2 [w h] d. change (hbind hgw k (dth (w, h) d)) with (k (dtw w d) (dth (w, h) d)).
  change (hbind hgw k (w, h)) with (k w (w, h)). rewrite H1. apply H2.
Qed.

Ltac dh_hyp := match goal with H : dcomh ?a |- dcomh ?b => constr_eq a b; exact H end.
Ltac dh_leaf :=
  lazymatch goal with
  | |- dcomh (hret _) => apply dh_ret
  | |- dcomh hleave => apply dh_leave
  | |- dcomh (hgs _) => apply dh_gs
  | |- dcomh (hgr _) => apply dh_gr
  | |- dcomh hgh => apply dh_gh
  | |- dcomh (head_upd _) => apply dh_head_upd
  | |- dcomh (hlift _) => apply dh_lift; dc_t
  | |- _ => dh_hyp
  end.
Ltac dh_t :=
  repeat first
    [ solve [dh_hyp]
    | match goal with |- dcomh (if ?b then _ else _) => destruct b end
    | match goal with |- dcomh (match ?t with _ => _ end) => destruct t end
    | match goal with |- dcomh (let _ := _ in _) => cbv zeta end
    | lazymatch goal with
      | |- dcomh (hbind hgw _) => apply dh_hgw_bind; [intros [? [? ? ? ? ? ? ? ? ? ? ?] ?] ?; reflexivity| intros ?]
      | |- dcomh (hbind _ _) => apply dh_bind; [| intros ?]
      end
    | solve [dh_leaf]
    | progress unfold hus, hur, hname_like ].

Section HeadDc.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma dh_HCRC : dcomh harm_HCRC.                Proof. unfold harm_HCRC. dh_t. Qed.
  Lemma dh_COMMENT : dcomh harm_COMMENT.          Proof. pose proof dh_HCRC. unfold harm_COMMENT. dh_t. Qed.
  Lemma dh_NAME : dcomh harm_NAME.                Proof. pose proof dh_COMMENT. unfold harm_NAME. dh_t. Qed.
  Lemma dh_EXTRA : dcomh harm_EXTRA.              Proof. pose proof dh_NAME. unfold harm_EXTRA. dh_t. Qed.
  Lemma dh_EXLEN : dcomh harm_EXLEN.              Proof. pose proof dh_EXTRA. unfold harm_EXLEN. dh_t. Qed.
  Lemma dh_OS : dcomh harm_OS.                    Proof. pose proof dh_EXLEN. unfold harm_OS. dh_t. Qed.
  Lemma dh_TIME : dcomh harm_TIME.                Proof. pose proof dh_OS. unfold harm_TIME. dh_t. Qed.
  Lemma dh_FLAGS : dcomh harm_FLAGS.              Proof. pose proof dh_TIME. unfold harm_FLAGS. dh_t. Qed.
  Lemma dh_HEAD : dcomh (harm_HEAD iv).           Proof. unfold harm_HEAD. dh_t. Qed.

  Lemma dh_dispatch : dcomh (dispatch_h iv flush).
  Proof.
    pose proof dh_HEAD. pose proof dh_FLAGS. pose proof dh_TIME. pose proof dh_OS. pose proof dh_EXLEN.
    pose proof dh_EXTRA. pose proof dh_NAME. pose proof dh_COMMENT. pose proof dh_HCRC.
    pose proof (dh_lift _ (dc_dispatch iv flush)).
    unfold dispatch_h. dh_t.
  Qed.
End HeadDc.

(** ** The header loop *)
Lemma iterK_nat_comm : forall {A B} n (f : A -> A + B) (p : A -> A) (q : B -> B) a,
  (forall y, f (p y) = match f y with inl y' => inl (p y') | inr b => inr (q b) end) ->
  iterK_nat n f (p a) = match iterK_nat n f a with inl y => inl (p y) | inr b => inr (q b) end.
Proof.
  intros A B n f p q. induction n as [|n IH]; intros a H; cbn [iterK_nat]; [reflexivity|].
  rewrite H. destruct (f a) as [y|b]; [apply IH; exact H| reflexivity].
Qed.

Lemma fuel_dth_in : forall x d, ic_avail_in (w_c (fst (dth x d))) = ic_avail_in (w_c (fst x)). Proof. reflexivity. Qed.
Lemma fuel_dth_out : forall x d, ic_avail_out (w_c (fst (dth x d))) = ic_avail_out (w_c (fst x)). Proof. reflexivity. Qed.

Lemma inf_loop_h_dt : forall iv flush x d,
  inf_loop_h iv flush (dth x d) = (fst (inf_loop_h iv flush x), dth (snd (inf_loop_h iv flush x)) d).
Proof.
  intros iv flush x d. unfold inf_loop_h. rewrite (fuel_dth_in x d), (fuel_dth_out x d), !iterZ_nat.
  (* (change on these terms runs out of memory: name the fuel and the step, and rewrite with the instantiated lemma) *)
  set (N := Z.to_nat _).
  set (F := fun x0 : hw => match dispatch_h iv flush x0 with
                           | HRun _ x' => inl x' | HLeave x' => inr (SLeave, x') | HRet rc x' => inr (SRet rc, x') end).
  assert (H : forall y, F (dth y d) = match F y with inl y' => inl (dth y' d) | inr b => inr (fst b, dth (snd b) d) end).
  { intros y. unfold F. rewrite (dh_dispatch iv flush y d). destruct (dispatch_h iv flush y); reflexivity. }
  pose proof (iterK_nat_comm N F (fun y => dth y d) (fun b => (fst b, dth (snd b) d)) x H) as C. cbv beta in C.
  rewrite C. destruct (iterK_nat N F x) as [y|[stop y]]; reflexivity.
Qed.

(** ** The leave writes data_type before anything reads the call *)
Lemma inf_leave_h_dt : forall {St} (hooks : zhooks St) flush w d, inf_leave_h hooks flush (dtw w d) = inf_leave_h hooks flush w.
Proof.
  intros St hooks flush [s [i ni ai ob no ao ti to ad dt m] r] d.
  (* by value, with every setter and projection: unfold alone copies the record at each setter of the chain *)
  cbv beta iota zeta delta [inf_leave_h RESTORE dtw w_s w_c w_r icset_data_type icset_next_out icset_avail_out
    icset_next_in icset_avail_in icset_total_in icset_total_out icset_adler ic_input ic_next_in ic_avail_in ic_outbuf
    ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

(** ** One inflate call *)
Definition went (s : inflate_state) (c : icall) : iw :=
  let s := if is_mode s =? TYPE then iset_mode s TYPEDO else s in
  let w := mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK) in
  let w := LOAD w in
  wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK).
Lemma went_dt : forall s c d, went s (icset_data_type c d) = dtw (went s c) d.
Proof. intros s c d. unfold went. destruct (is_mode s =? TYPE); reflexivity. Qed.

Lemma inflate_hm_eq : forall iv {St} (hooks : zhooks St) s zc flush hd, inflate_hm iv hooks s zc flush hd =
  if inflateStateCheck s then sret ((s, zret_of_icall (icall_of_zcall zc) Z_STREAM_ERROR), hd)
  else let '(stop, x) := inf_loop_h iv flush (went s (icall_of_zcall zc), hd) in
       let '(w, hd) := x in
       match stop with
       | SRet rc => sret ((w_s w, zret_of_icall (w_c w) rc), hd)
       | SLeave => sbind (inf_leave_h hooks flush w) (fun r => sret (r, hd))
       end.
Proof. reflexivity. Qed.

Lemma icall_of_zcall_dt : forall zc d, icall_of_zcall (InflateIeqApi.zc_dt zc d) = icset_data_type (icall_of_zcall zc) d.
Proof. reflexivity. Qed.
Lemma dth_pair : forall w h d, dth (w, h) d = (dtw w d, h).                   Proof. reflexivity. Qed.
Lemma w_s_dtw : forall w d, w_s (dtw w d) = w_s w.                           Proof. reflexivity. Qed.
Lemma w_c_dtw : forall w d, w_c (dtw w d) = icset_data_type (w_c w) d.       Proof. reflexivity. Qed.
Lemma zret_of_icall_dt : forall c rc d, zret_of_icall (icset_data_type c d) rc = ZcU2DtU.zr_dt (zret_of_icall c rc) d.
Proof. reflexivity. Qed.

(** THE CALL: a call whose stream's data_type is changed returns what the original returns, or, where the original
    returns at once (inflateStateCheck, or a return from inside the loop), that result with the changed data_type *)
Theorem inflate_hm_dt : forall iv {St} (hooks : zhooks St) s zc flush hd d,
  inflate_hm iv hooks s (InflateIeqApi.zc_dt zc d) flush hd = inflate_hm iv hooks s zc flush hd
  \/ exists s' zr hd', inflate_hm iv hooks s zc flush hd = sret ((s', zr), hd')
                      /\ inflate_hm iv hooks s (InflateIeqApi.zc_dt zc d) flush hd = sret ((s', ZcU2DtU.zr_dt zr d), hd').
Proof.
  intros iv St hooks s zc flush hd d. rewrite !inflate_hm_eq, icall_of_zcall_dt, went_dt.
  set (c := icall_of_zcall zc). destruct (inflateStateCheck s).
  - right. exists s, (zret_of_icall c Z_STREAM_ERROR), hd. split; [reflexivity|]. rewrite zret_of_icall_dt. reflexivity.
  - rewrite <- (dth_pair (went s c) hd d), inf_loop_h_dt.
    destruct (inf_loop_h iv flush (went s c, hd)) as [stop [w hd']]. cbn [fst snd]. rewrite dth_pair.
    destruct stop as [|rc].
    + left. rewrite inf_leave_h_dt. reflexivity.
    + right. exists (w_s w), (zret_of_icall (w_c w) rc), hd'. split; [reflexivity|].
      rewrite w_s_dtw, w_c_dtw, zret_of_icall_dt. reflexivity.
Qed.

(** ** uncompress2's loop (InflateHead.uncompress2_hloop), from a stream whose data_type is changed *)
Definition u2dt (x : u2st) (d : Z) : u2st :=
  mkU2 (u2_s x) (InflateIeqApi.zs_with_dt (u2_z x) d) (u2_len x) (u2_left x) (u2_in_pos x) (u2_avail_in x)
       (u2_avail_out x) (u2_out_rev x) (u2_err x).
Lemma zc_dt_mk : forall i a z d, InflateIeqApi.zc_dt (mkZCall i a z) d = mkZCall i a (InflateIeqApi.zs_with_dt z d).
Proof. reflexivity. Qed.
Lemma u2_err_dt : forall x d, u2_err (u2dt x d) = u2_err x.      Proof. reflexivity. Qed.

(** one pass: the same, or a pure step to the same state up to the data_type *)
Lemma hbody_dt : forall iv {St} (hk : zhooks St) source x d,
  uncompress2_hbody iv hk source (u2dt x d) = uncompress2_hbody iv hk source x
  \/ exists x', uncompress2_hbody iv hk source x = sret x' /\ uncompress2_hbody iv hk source (u2dt x d) = sret (u2dt x' d).
Proof.
  intros iv St hk source x d. unfold uncompress2_hbody, inflate_h0.
  cbn [u2dt u2_s u2_z u2_len u2_left u2_in_pos u2_avail_in u2_avail_out u2_out_rev u2_err].
  destruct (if u2_avail_out x =? 0 then _ else _) as [ao lft].
  destruct (if u2_avail_in x =? 0 then _ else _) as [ai len].
  rewrite <- zc_dt_mk. set (zc := mkZCall _ ao (u2_z x)).
  destruct (inflate_hm_dt iv hk (u2_s x) zc Z_NO_FLUSH gz_header_zero d) as [E | (s' & zr & hd' & E1 & E2)].
  - left. rewrite E. reflexivity.
  - right. exists (mkU2 s' (zr_strm zr) len lft (u2_in_pos x + zr_consumed zr) (wrap32 (ai - zr_consumed zr))
                   (wrap32 (ao - zlength (zr_output zr))) (List.rev_append (zr_output zr) (u2_out_rev x)) (zr_rc zr)).
    rewrite E1, E2. split; reflexivity.
Qed.

Definition smapS {St A} (f : A -> A) (m : SM St A) : SM St A := sbind m (fun a => sret (f a)).
(** two runs of the loop: the same, or the second is the first with its final stream's data_type changed *)
Definition RELU {St} (m2 m1 : SM St u2st) : Prop := m2 = m1 \/ exists d', m2 = smapS (fun y => u2dt y d') m1.

Lemma step_sret : forall {St B} (y : u2st) (K : bool * u2st -> SM St B),
  sbind (sbind (sret y) (fun x' => sret (u2_err x' =? Z_OK, x'))) K = K (u2_err y =? Z_OK, y).
Proof. reflexivity. Qed.

Lemma hloop_dt_nat : forall iv {St} (hk : zhooks St) source k n x d, n <= Z.of_nat k ->
  RELU (uncompress2_hloop iv hk source n (u2dt x d)) (uncompress2_hloop iv hk source n x).
Proof.
  intros iv St hk source k. induction k as [|k IH]; intros n x d Hn.
  - unfold uncompress2_hloop. rewrite !sloopZ_le0 by lia. right. exists d. reflexivity.
  - destruct (Z_le_gt_dec n 0) as [H0|H0].
    + unfold uncompress2_hloop. rewrite !sloopZ_le0 by lia. right. exists d. reflexivity.
    + unfold uncompress2_hloop. rewrite !sloopZ_step by lia. cbv beta.
      destruct (hbody_dt iv hk source x d) as [E | (x' & E1 & E2)].
      * left. rewrite E. reflexivity.
      * rewrite E1, E2, !step_sret. cbv beta. cbn [fst snd]. rewrite u2_err_dt.
        destruct (u2_err x' =? Z_OK).
        -- apply IH. lia.
        -- right. exists d. reflexivity.
Qed.

(** THE LOOP *)
Theorem hloop_dt : forall iv {St} (hk : zhooks St) source n x d,
  RELU (uncompress2_hloop iv hk source n (u2dt x d)) (uncompress2_hloop iv hk source n x).
Proof. intros iv St hk source n x d. apply (hloop_dt_nat iv hk source (Z.to_nat n)). lia. Qed.
