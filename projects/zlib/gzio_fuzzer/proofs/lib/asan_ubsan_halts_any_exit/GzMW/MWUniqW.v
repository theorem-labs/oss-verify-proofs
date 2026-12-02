(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3 Require Import GzVLists.   (* for the list lemmas *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MOwn MHandle MApiS MOkP MOkPP MUniqA MUniqW MUniqCW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzMW Require Import MWarm MWFrame MWMove MWLoops MWError MWInit MWComp MWCompTop
  MWZero MWWrite MWApi.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* this file holds the control-field algebra and gzprintf's last-byte test that the write rows use
   (both stated outside any Section here); both trees reach the write rows through MWRowsGUW,
   which Requires this file. *)

(* ------------------------------------------------------------------------- *)
(* The control fields' algebra                                               *)
(* ------------------------------------------------------------------------- *)

Lemma cs_pos_pos : forall a u v, cs_pos u (cs_pos v a) = cs_pos u a.
Proof. intros a u v. reflexivity. Qed.

Lemma cs_pos_same : forall a, cs_pos (c_pos a) a = a.
Proof. intros a. destruct a. reflexivity. Qed.

Lemma cs_pos_eq : forall a u, u = c_pos a -> cs_pos u a = a.
Proof. intros a u ->. apply cs_pos_same. Qed.

(* ------------------------------------------------------------------------- *)
(* gzprintf's last-byte test                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma lget_lput_in : forall l off bs i, 0 <= off -> off <= i < off + zlen bs -> off <= zlen l ->
  lget (lput l off bs) i = lget bs (i - off).
Proof.
  intros l off bs i H0 Hi Ho. assert (Hz : 0 <= zlen bs) by (unfold zlen; lia). unfold lput.
  rewrite lget_app_r_c3 by (rewrite zlen_firstn_c3 by lia; lia). rewrite zlen_firstn_c3 by lia.
  apply lget_app_l_c3. lia.
Qed.

Lemma lget_lput_hi : forall l off bs i, 0 <= off -> off + zlen bs <= i -> off + zlen bs <= zlen l ->
  lget (lput l off bs) i = lget l i.
Proof.
  intros l off bs i H0 Hi Ho. assert (Hz : 0 <= zlen bs) by (unfold zlen; lia). unfold lput.
  rewrite lget_app_r_c3 by (rewrite zlen_firstn_c3 by lia; lia). rewrite zlen_firstn_c3 by lia.
  rewrite lget_app_r_c3 by lia.
  replace (Z.to_nat off + length bs)%nat with (Z.to_nat (off + zlen bs)) by (unfold zlen; lia).
  rewrite lget_skipn_c3 by (unfold zlen in *; lia). f_equal. lia.
Qed.

(** When the text is shorter than [sz], the byte at [nx + sz - 1] is a NUL: the text's own when it is [sz - 1]
    bytes long, else the one gzvprintf put there first. *)
Lemma printf_last : forall (l out : list Z) nx sz, 0 <= nx -> 2 <= sz -> nx + sz <= zlen l -> 0 < zlen out < sz ->
  lget (lput (lset1 (lset1 l (nx + sz - 1) 0) nx 0) nx (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0]))
       (nx + sz - 1) = 0.
Proof.
  intros l out nx sz Hn Hs Hl Ho.
  set (X := firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out).
  assert (HX : zlen X = zlen out) by (unfold X; rewrite zlen_firstn_c3 by lia; lia).
  assert (L1 : zlen (lset1 l (nx + sz - 1) 0) = zlen l) by (apply zlen_lset1_c3; lia).
  assert (L2 : zlen (lset1 (lset1 l (nx + sz - 1) 0) nx 0) = zlen l) by (rewrite zlen_lset1_c3; [exact L1| lia]).
  assert (HX1 : zlen (X ++ [0]) = zlen out + 1) by (rewrite zlen_app_c3, HX; reflexivity).
  destruct (Z.eq_dec (zlen out) (sz - 1)) as [E|E].
  - rewrite lget_lput_in by lia. replace (nx + sz - 1 - nx) with (zlen X) by lia. apply lget_last_c3.
  - rewrite lget_lput_hi by lia. unfold lset1 at 1. rewrite lget_lput_hi by (change (zlen [0]) with 1; lia).
    unfold lset1. rewrite lget_lput_in by (change (zlen [0]) with 1; lia).
    replace (nx + sz - 1 - (nx + sz - 1)) with 0 by lia. reflexivity.
Qed.

Section TrackW.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Variable gfuel : nat.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Variable dvalid : Z -> Z -> bool.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).

Local Notation gops :=
  (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation G := (gzst gptr DS IS).

(** deflateInit2 from the warm heap; the stream's blocks kept by deflate's pure calls; at most 5 a stream; strerror's
    text short. *)
Hypothesis U_DINIT_W : u_dinit_w dblocks d_init2 ns dvalid.
Hypothesis DB_LEN : forall d, (length (dblocks d) <= 5)%nat.
Hypothesis IB_LEN : forall i, (length (iblocks i) <= 5)%nat.
Hypothesis DDEF_BLK : forall d inb ao fl, dblk dblocks (fst (fst (fst (d_deflate d inb ao fl)))) = dblk dblocks d.
Hypothesis DRES_BLK : forall d, dblk dblocks (d_reset d) = dblk dblocks d.
Hypothesis DPAR_BLK : forall d ao l st, dblk dblocks (fst (fst (d_params d ao l st))) = dblk dblocks d.
Hypothesis STRERR : forall e, zlen (strerror e) < 64.

Local Notation wslots := (MUniqA.wslots dblocks iblocks).
Local Notation wh := (MUniqA.wh dblocks iblocks).
Local Notation hw := (MUniqW.hw dblocks iblocks).
Local Notation hle := (MUniqW.hle dblocks iblocks).
Local Notation hspec := (MUniqW.hspec dblocks iblocks ns).
Local Notation pspecP := (MUniqW.pspecP ns).
Local Notation hle_refl := (MUniqW.hle_refl dblocks iblocks).
Local Notation hle_of_same := (MUniqW.hle_of_same dblocks iblocks).
Local Notation hle_trans := (MUniqW.hle_trans dblocks iblocks).
Local Notation hw_hle := (MUniqW.hw_hle dblocks iblocks).
Local Notation hspec_ret := (MUniqW.hspec_ret dblocks iblocks ns).
Local Notation hspec_unr := (MUniqW.hspec_unr dblocks iblocks ns).
Local Notation hspec_bind := (MUniqW.hspec_bind dblocks iblocks ns).
Local Notation hspec_mono := (MUniqW.hspec_mono dblocks iblocks ns).
Local Notation hspec_P := (MUniqW.hspec_P dblocks iblocks ns).
Local Notation hspec_hle := (MUniqW.hspec_hle dblocks iblocks ns).
Local Notation ok_error_hl := (MUniqW.ok_error_hl dblocks iblocks ns strerror vsnprintf d_init2 d_deflate d_reset
                                 d_params d_end i_init2 i_inflate i_reset i_end (u_malloc_w_all ns) DB_LEN IB_LEN).

Local Ltac gzr := cbn [gbind gret gunr gzops gmalloc gfree gfresh gsys_write gd_init2 gd_deflate gd_reset gd_params
                        gvsnprintf gstrerror] in *.

Local Ltac hle_tac :=
  first [ apply hle_refl
        | apply hle_of_same; [repeat split| let H := fresh "H" in intros H; exact H| let H := fresh "H" in intros H; exact H]
        | split; [reflexivity| split; let H := fresh "H" in intros H; exact H] ].

(** A handle before its first allocation: a direct one has no [out]; [want] in gz_ok's range. *)
Definition wfresh (g : G) : Prop :=
  g_size g = 0 -> (g_direct g <> 0 -> b_ptr (g_out g) = None) /\ 8 <= g_want g <= 32256.

(* ------------------------------------------------------------------------- *)
(* The steps that leave the model state alone                                *)
(* ------------------------------------------------------------------------- *)

Lemma ok_write_P : forall fd bs, pspecP (c_write gops fd bs) (fun _ => True).
Proof.
  intros fd bs p0. unfold c_write. gzr.
  eapply ospecP_bind with (Q1 := fun _ s _ => gs_p s = p0);
    [| intros r; apply ospecP_ret; intros s mo E; exact (conj I E)].
  unfold g_sys_write. eapply ospecP_bind; [apply ospecP_get|]. intros s1. apply ospecP_pointwise.
  intros s mo [E1 E]. subst s1.
  apply ospecP_if; intros Hg; [| apply ospecP_unr].
  eapply ospecP_bind with (Q1 := fun _ s' _ => s' = s);
    [apply ospecP_sys; [gnode_tac| intros s' mo' rsp mo'' evs a [-> _] _ _; reflexivity]|].
  intros v. eapply ospecP_bind with (Q1 := fun _ s' _ => gs_p s' = p0).
  { apply ospecP_upd. intros s' mo' ->. rewrite <- E. unfold write_ghost. cbv zeta.
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity. }
  intros u. apply ospecP_ret. intros s' mo' E'. exact E'.
Qed.

(** write in the thread: the handle and the heap kept. *)
Lemma ok_write_h : forall f fd bs, hspec (fun _ => f) f (c_write gops fd bs) (fun _ => True).
Proof.
  intros f fd bs. apply hspec_P. eapply pspecP_mono; [apply ok_write_P|]. intros r _. split; [exact I| apply hle_refl].
Qed.

Lemma ok_fresh_s : forall s1 p n, ospecP ns (fun s _ => s = s1) (g_fresh p n) (fun _ s _ => s = s1).
Proof.
  intros s1 p n. unfold g_fresh. eapply ospecP_bind with (Q1 := fun _ s _ => s = s1);
    [apply ospecP_pick; intros s mo bs E2; exact E2|].
  intros bs. apply ospecP_ret. intros s mo E2. exact E2.
Qed.

Lemma remove_head_notin : forall x (l : list Malloc.cptr), ~ In x l -> remove cptr_eq_dec x (x :: l) = l.
Proof.
  intros x l Hn. cbn [remove]. destruct (cptr_eq_dec x x) as [_|C]; [| contradiction]. apply notin_remove. exact Hn.
Qed.

(** A message of fewer than 64 bytes on a handle whose path is under 32 fits the warm heap. *)
Lemma msg_fits : forall (g : G) (m : list Z), zlen (snd (g_path g)) < 32 -> zlen m < 64 ->
  1 <= zlen (snd (g_path g)) + zlen m + 3 <= WARM_N.
Proof. intros g m H1 H2. unfold zlen in *. unfold WARM_N. lia. Qed.

(* ------------------------------------------------------------------------- *)
(* [again], gz_error, in_read                 *)
(* ------------------------------------------------------------------------- *)

(** 1.4's rows keep [again] at 0 (MUniqA's [urow_w]).  A write-out clears it, gz_error and the field updates keep it,
    so along a path that does not fail it stays 0 once it is 0: [ag g g']. *)
Definition ag (g g' : G) : Prop := g_again g = 0 -> g_again g' = 0.

Lemma ag_refl : forall g, ag g g.
Proof. intros g H. exact H. Qed.

Lemma ag_trans : forall g1 g2 g3, ag g1 g2 -> ag g2 g3 -> ag g1 g3.
Proof. intros g1 g2 g3 H1 H2 H. exact (H2 (H1 H)). Qed.

(** A field update that leaves [again] (it reads as [g]'s by conversion). *)
Local Ltac ag_tac := let H := fresh "H" in intros H; exact H.

Local Notation T := (fun (_ : GSt) (_ : Model) => True).

Lemma os_any {A} (P : GSt -> Model -> Prop) (m : M GSt A) : ospec ns P m (fun _ _ _ => True).
Proof. intros s mo tr a s' mo' _ _. exact I. Qed.

Lemma os_pure {A} (phi : Prop) (m : M GSt A) (Q : A -> GSt -> Model -> Prop) :
  (phi -> ospec ns T m Q) -> ospec ns (fun _ _ => phi) m Q.
Proof. intros H s mo tr a s' mo' Hp Hpath. exact (H Hp s mo tr a s' mo' I Hpath). Qed.

(** gz_error keeps [again] (MWApi's [ger_again] at its result). *)
Lemma ag_error : forall (g : G) err msg, ospec ns T (gz_error gops g err msg) (fun g' _ _ => g_again g' = g_again g).
Proof.
  intros g err msg. unfold gz_error. cbn [gbind gret gfree gmalloc gzops].
  eapply ospec_bind with (Q1 := fun (g1 : G) _ _ => g_again g1 = g_again g).
  { destruct (g_msg g) as [[p bs]|].
    - eapply ospec_bind; [apply os_any|]. intros ?. apply ospec_ret. intros _ _ _. reflexivity.
    - apply ospec_ret. intros _ _ _. reflexivity. }
  intros g1. cbv beta iota; apply os_pure. intros E1.
  destruct msg as [m|].
  - destruct (err =? Z_MEM_ERROR).
    + apply ospec_ret. intros _ _ _. exact E1.
    + cbv zeta. eapply ospec_bind; [apply os_any|]. intros [q|]; apply ospec_ret; intros _ _ _; exact E1.
  - apply ospec_ret. intros _ _ _. exact E1.
Qed.

(** MUniqW's [ok_error_hl] with [again] kept. *)
Lemma ok_error_hla : forall f (g : G) e msg, hle f (Some g) ->
  (forall m, msg = Some m -> 1 <= zlen (snd (g_path g)) + zlen m + 3 <= WARM_N) ->
  hspec (fun g' => Some g') f (gz_error gops g e msg)
    (fun g' => (alpha g' = u_error e (alpha g) /\ g_strm g' = g_strm g) /\ g_again g' = g_again g).
Proof.
  intros f g e msg L Hm. unfold MUniqW.hspec. eapply ospecP_post.
  - apply ospecP_conj_r; [eapply ospec_pre; [exact (ag_error g e msg)| intros s mo _; exact I]|].
    exact (ok_error_hl f g e msg L Hm).
  - intros g' s mo [Ha [HF HW]]. exact (conj (conj HF Ha) HW).
Qed.

(** The writers read their input through [GzWrite.in_read] (a pick when the caller's buffer is short): in the thread
    the pick leaves the state alone. *)
Lemma hs_in_read {A} (HD : A -> option G) (f : option G) (g : G) (k : list Z -> M GSt A) (F : A -> Prop) :
  (forall bs, hspec HD f (k bs) F) -> hspec HD f (in_read gops g k) F.
Proof.
  intros H. unfold in_read. destruct (in_short g); [| apply H]. gzr.
  eapply (hspec_bind (fun _ => f)); [| intros bs _; apply H].
  apply hspec_P. eapply pspecP_mono; [apply pspecP_fresh|]. intros a _. split; [exact I| apply hle_refl].
Qed.

(** The control fields of a handle whose x.pos (and skip, with its ghost seek) were set. *)
Lemma alpha_p : forall (g : G) w, alpha (set_pos w g) = cs_pos w (alpha g).
Proof. intros g w. reflexivity. Qed.

Lemma alpha_sp : forall (g : G) v w, alpha (set_skip14 v (set_pos w g)) = cs_skip14 v (cs_pos w (alpha g)).
Proof. intros g v w. reflexivity. Qed.

Lemma cs_sp_absorb : forall a v w v' w', cs_skip14 v (cs_pos w (cs_skip14 v' (cs_pos w' a))) = cs_skip14 v (cs_pos w a).
Proof. intros a v w v' w'. destruct a; reflexivity. Qed.

(** 1.4's write test at [again] 0 is MUniqA's [c_not_writing]. *)
Lemma nw_alpha : forall g : G, g_again g = 0 -> not_writing g = c_not_writing (alpha g).
Proof. intros g H. unfold not_writing, c_not_writing. rewrite H, andb_true_r. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* gz_init from the warm heap                                                *)
(* ------------------------------------------------------------------------- *)

Lemma wslots_init_len : forall g : G, g_size g = 0 -> s_z (g_strm g) = ZNone -> (length (wslots (Some g)) <= 3)%nat.
Proof.
  intros g E Zz. rewrite (wslots_eq dblocks iblocks g), E, Zz. cbn [Z.eqb map app zblk length].
  destruct (g_msg g) as [[]|]; cbn; lia.
Qed.

(** gz_init's handle after [in] (and [out] and the deflate state): its slots are the old ones and the new ones. *)
Lemma wslots_init_dir : forall (g : G) i inb, g_size g = 0 -> s_z (g_strm g) = ZNone -> b_ptr (g_out g) = None ->
  g_want g <> 0 ->
  let g' := set_size (g_want g) (set_in (mkBuf (Some i) inb) g) in
  (forall x, In x (fst (fst i) :: wslots (Some g)) <-> In x (wslots (Some g')))
  /\ length (wslots (Some g')) = length (fst (fst i) :: wslots (Some g)).
Proof.
  intros g i inb E Zz Eo Hw g'. unfold g'.
  rewrite !(wslots_eq dblocks iblocks).
  cbn [g_self g_size g_in g_out g_path g_msg g_strm s_z b_ptr set_size set_in].
  rewrite E, Zz, Eo. replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hw).
  cbn [Z.eqb oblk zblk map app].
  split.
  - intros x. cbn [In]. rewrite !in_app_iff. cbn [In]. tauto.
  - cbn [length]. rewrite !length_app. cbn [length]. lia.
Qed.

Lemma wslots_init_def : forall (g : G) i inb o outb d, g_size g = 0 -> s_z (g_strm g) = ZNone -> g_want g <> 0 ->
  let g3 := set_size (g_want g) (set_z (ZDef d) (set_out (mkBuf (Some o) outb) (set_in (mkBuf (Some i) inb) g))) in
  let g' := set_xnext 0 (set_nout 0 (set_aout (g_size g3) g3)) in
  (forall x, In x (map fst (dblk dblocks d) ++ fst (fst o) :: fst (fst i) :: wslots (Some g)) <-> In x (wslots (Some g')))
  /\ length (wslots (Some g')) = length (map fst (dblk dblocks d) ++ fst (fst o) :: fst (fst i) :: wslots (Some g)).
Proof.
  intros g i inb o outb d E Zz Hw g3 g'. unfold g', g3.
  rewrite !(wslots_eq dblocks iblocks).
  cbn [g_self g_size g_in g_out g_path g_msg g_strm s_z b_ptr set_size set_in set_out set_z set_strm set_xnext set_nout
       set_aout set_x g_x].
  rewrite E, Zz. replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hw).
  cbn [Z.eqb oblk zblk map app].
  split.
  - intros x. rewrite !in_app_iff. cbn [In]. rewrite !in_app_iff. cbn [In]. tauto.
  - rewrite !length_app. cbn [length]. rewrite !length_app. cbn [length]. lia.
Qed.

(** gz_init (nothing allocated yet): [in], [out] and the deflate state from the warm heap; the control fields are
    [u_init]'s. *)
Lemma a_init_w : forall g : G, g_size g = 0 -> wfresh g -> zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_init gops g)
    (fun p => (alpha (fst p), snd p) = u_init dvalid (alpha g) /\ ag g (fst p)).   (* zlib 1.4: + [again] *)
Proof.
  intros g E Hfr Hp. destruct (Hfr E) as [Hdo Hwant]. unfold gz_init. gzr.
  unfold MUniqW.hspec. apply ospecP_pointwise. intros s0 mo0 ((Wm & N) & Hok & Hz).
  pose proof (Hz E) as Zz. cbn [zok] in Zz.
  pose proof (wslots_init_len g E Zz) as L3.
  set (S := wslots (Some g)) in *.
  eapply ospecP_bind.
  { eapply ospecP_pre; [apply (u_malloc_w_all ns S s0 (g_want g * 2) Wm); [unfold WARM_L; lia| unfold WARM_N; lia]|].
    intros s mo [-> _]. reflexivity. }
  intros pin. apply ospecP_pointwise. intros s1 mo1 (i & -> & Ni & W1). cbv beta iota.
  eapply ospecP_bind; [eapply ospecP_pre; [apply ok_fresh_s| intros s mo [-> _]; reflexivity]|]. intros inb. cbv zeta.
  cbn [g_direct set_in]. unfold u_init. cbn [c_direct c_level c_strategy alpha].
  destruct (Z.eqb_spec (g_direct g) 0) as [Hd|Hd].
  - (* compressing: [out] and the deflate state *)
    cbn [g_want g_level g_strategy set_in set_out].
    eapply ospecP_bind.
    { apply (u_malloc_w_all ns (fst (fst i) :: S) s1 (g_want g) W1); [cbn [length]; unfold WARM_L; lia| unfold WARM_N; lia]. }
    intros pout. apply ospecP_pointwise. intros s2 mo2 (o & -> & No & W2). cbv beta iota.
    eapply ospecP_bind; [eapply ospecP_pre; [apply ok_fresh_s| intros s mo [-> _]; reflexivity]|]. intros outb. cbv zeta.
    assert (N2 : List.NoDup (fst (fst o) :: fst (fst i) :: S)) by (constructor; [exact No| constructor; [exact Ni| exact N]]).
    eapply ospecP_bind; [apply (U_DINIT_W (g_level g) (g_strategy g) (fst (fst o) :: fst (fst i) :: S) s2 W2 N2);
                        cbn [length]; lia|].
    intros [d|e]; apply ospecP_pointwise; intros s3 mo3 H3; cbv beta iota.
    + (* deflateInit2 succeeded *)
      destruct H3 as (Hv & N3 & W3).
      apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd]. rewrite Hv. cbn [andb negb].
      split; [split; [reflexivity| ag_tac]|].
      destruct (wslots_init_def g i inb o outb d E Zz ltac:(lia)) as [Mem Len].
      split; [exact (wh_of dblocks iblocks _ _ s3 W3 N3 Mem Len)|].
      split; [exact Hok|]. cbn [zok]. intros E'. exfalso. cbn in E'. lia.
    + (* deflateInit2 refused: [out] and [in] freed, Z_MEM_ERROR *)
      destruct H3 as (Hv & W3).
      eapply ospecP_bind.
      { eapply ospecP_pre; [apply (ok_free_w ns (fst (fst o) :: fst (fst i) :: S) s3 o W3); left; reflexivity|].
        intros s mo [-> _]. reflexivity. }
      intros u1. apply ospecP_pointwise. intros s4 mo4 (W4 & _ & _).
      rewrite (remove_head_notin _ _ No) in W4.
      eapply ospecP_bind.
      { eapply ospecP_pre; [apply (ok_free_w ns (fst (fst i) :: S) s4 i W4); left; reflexivity|].
        intros s mo [-> _]. reflexivity. }
      intros u2. apply ospecP_pointwise. intros s5 mo5 (W5 & _ & _).
      rewrite (remove_head_notin _ _ Ni) in W5.
      set (g2 := set_out (mkBuf (Some o) outb) (set_in (mkBuf (Some i) inb) g)).
      assert (EW2 : wslots (Some g2) = S).
      { unfold S, g2. rewrite !(wslots_eq dblocks iblocks).
        cbn [g_self g_size g_in g_out g_path g_msg g_strm set_out set_in]. rewrite E. reflexivity. }
      assert (HW2 : hw (Some g2) s5).
      { split; [unfold MUniqA.wh; rewrite EW2; split; [exact W5| exact N]|]. split; [exact Hok|]. intros _. exact Zz. }
      eapply ospecP_pre with (P := fun s _ => hw (Some g2) s); [| intros s mo [-> _]; exact HW2].
      eapply ospecP_bind.
      { exact (ok_error_hla (Some g2) g2 Z_MEM_ERROR (Some msg_out_of_memory) (hle_refl _)
                 (fun m Em => ltac:(injection Em as <-; apply msg_fits; [exact Hp| reflexivity]))). }
      intros g'. apply ospecP_ret. intros s mo [[[A' _] Ag'] HW']. cbn [fst snd]. split; [| exact HW'].
      split; [rewrite Hv; cbn [andb negb]; rewrite A'; reflexivity|]. intros H0. rewrite Ag'. exact H0.
  - (* direct: [in] only *)
    apply ospecP_ret. intros s mo ->. cbn [fst snd andb].
    split; [split; [reflexivity| ag_tac]|].
    destruct (wslots_init_dir g i inb E Zz (Hdo Hd) ltac:(lia)) as [Mem Len].
    split; [apply (wh_of dblocks iblocks _ _ s1 W1); [constructor; [exact Ni| exact N]| exact Mem| exact Len]|].
    split; [exact Hok|]. cbn [zok]. intros E'. exfalso. cbn in E'. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_comp, gz_zero and gz_write's loops in the thread                       *)
(* ------------------------------------------------------------------------- *)

(** A new deflate state with the old one's blocks keeps the handle's blocks. *)
Lemma hle_set_z : forall (g : G) d d', s_z (g_strm g) = ZDef d -> dblk dblocks d' = dblk dblocks d ->
  hle (Some g) (Some (set_z (ZDef d') g)).
Proof.
  intros g d d' Ez Ed. apply hle_of_same.
  - repeat split. cbn [set_z set_strm g_strm s_z zblk]. rewrite Ez. exact Ed.
  - intros H. exact H.
  - intros H Hs. rewrite Ez in H. discriminate (H Hs).
Qed.

(* each write-out clears [again] (a failed one sets it and fails), deflate and the
   direct path read their input through in_read, gz_comp's pending reset waits only at an empty input with no flush,
   gz_zero's loop compresses the skip's zeros, and the write loops answer [None] on success; every post also says
   [again] stays 0 along a path that does not fail ([ag]). *)
Lemma w_wloop : forall n (g : G), zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_wloop gops n g)
    (fun p => snd p <> -1 -> alpha (fst p) = alpha g /\ ag g (fst p)).
Proof.
  induction n as [|n IH]; intros g Hp; cbn [gz_wloop]; gzr; [apply hspec_unr|].
  cbv zeta. destruct (x_next (g_x g) <? s_nout (g_strm g)).
  - eapply (hspec_bind (fun _ => Some g)); [apply ok_write_h|]. intros [writ|e] _.
    + apply (hspec_hle _ (Some g) (Some (set_xnext (x_next (g_x g) + writ) (set_again 0 g)))); [hle_tac|].
      eapply hspec_mono; [exact (IH (set_xnext (x_next (g_x g) + writ) (set_again 0 g)) Hp)|].
      intros p H Hn. destruct (H Hn) as [Ha Hg]. split; [rewrite Ha; reflexivity| intros _; exact (Hg eq_refl)].
    + eapply (hspec_bind (fun g' => Some g'));
        [apply ok_error_hl; [hle_tac| intros m Em; injection Em as <-; exact (msg_fits g _ Hp (STRERR e))]|].
      intros g' _. apply hspec_ret; [intros Hn; exfalso; exact (Hn eq_refl)| apply hle_refl].
  - apply hspec_ret; [intros _; split; [reflexivity| apply ag_refl]| apply hle_refl].
Qed.

Lemma w_direct_loop : forall n (g : G), zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_direct_loop gops n g)
    (fun p => snd p <> -1 -> alpha (fst p) = alpha g /\ ag g (fst p)).
Proof.
  induction n as [|n IH]; intros g Hp; cbn [gz_direct_loop]; gzr; [apply hspec_unr|].
  cbv zeta. destruct (s_ain (g_strm g) =? 0).
  - apply hspec_ret; [intros _; split; [reflexivity| apply ag_refl]| apply hle_refl].
  - apply hs_in_read. intros bs. gzr.
    eapply (hspec_bind (fun _ => Some g)); [apply ok_write_h|]. intros [writ|e] _.
    + apply (hspec_hle _ (Some g) (Some (in_advance writ (set_again 0 g)))); [hle_tac|].
      eapply hspec_mono; [exact (IH (in_advance writ (set_again 0 g)) Hp)|].
      intros p H Hn. destruct (H Hn) as [Ha Hg]. split; [rewrite Ha; reflexivity| intros _; exact (Hg eq_refl)].
    + eapply (hspec_bind (fun g' => Some g'));
        [apply ok_error_hl; [hle_tac| intros m Em; injection Em as <-; exact (msg_fits g _ Hp (STRERR e))]|].
      intros g' _. apply hspec_ret; [intros Hn; exfalso; exact (Hn eq_refl)| apply hle_refl].
Qed.

Lemma w_dloop : forall n (g : G) flush prev, zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_dloop gops gfuel n g flush prev)
    (fun p => snd p <> -1 -> alpha (fst p) = alpha g /\ ag g (fst p)).
Proof.
  induction n as [|n IH]; intros g flush prev Hp; cbn [gz_dloop]; gzr; [apply hspec_unr|].
  cbv zeta.
  eapply (hspec_bind (fun p => Some (fst p)))
    with (F1 := fun p => snd p <> -1 -> alpha (fst p) = alpha g /\ ag g (fst p)).
  { destruct ((s_aout (g_strm g) =? 0)
              || negb (flush =? Z_NO_FLUSH) && (negb (flush =? Z_FINISH) || (prev =? Z_STREAM_END))).
    - eapply (hspec_bind (fun p => Some (fst p))); [exact (w_wloop gfuel g Hp)|].
      intros [g1 r1] H1. cbn [fst snd] in H1.
      destruct (Z.eqb_spec r1 (-1)) as [E|E].
      + apply hspec_ret; [intros Hn; exfalso; exact (Hn eq_refl)| apply hle_refl].
      + destruct (H1 E) as [H1a G1]. destruct (s_aout (g_strm g1) =? 0).
        * apply hspec_ret; [intros _; cbn [fst]; split; [rewrite <- H1a; reflexivity| exact G1]| hle_tac].
        * apply hspec_ret; [intros _; exact (conj H1a G1)| apply hle_refl].
    - apply hspec_ret; [intros _; split; [reflexivity| apply ag_refl]| apply hle_refl]. }
  intros [g2 r2] H2. cbn [fst snd] in H2.
  destruct (Z.eqb_spec r2 (-1)) as [E|E].
  - apply hspec_ret; [intros Hn; exfalso; exact (Hn eq_refl)| apply hle_refl].
  - destruct (H2 E) as [H2a G2].
    assert (Hp2 : zlen (snd (g_path g2)) < 32)
      by (change (zlen (snd (g_path g2))) with (c_plen (alpha g2)); rewrite H2a; exact Hp).
    destruct (s_z (g_strm g2)) as [|d|i] eqn:Ez; [apply hspec_unr| |apply hspec_unr].
    apply hs_in_read. intros inb. cbv zeta.
    destruct (d_deflate d inb (s_aout (g_strm g2)) flush) as [[[d' used] outb] rc] eqn:Ed.
    cbv beta iota zeta.
    assert (Ed' : dblk dblocks d' = dblk dblocks d).
    { pose proof (DDEF_BLK d inb (s_aout (g_strm g2)) flush) as K. rewrite Ed in K. exact K. }
    set (g3 := out_put outb (in_advance used (set_z (ZDef d') g2))).
    assert (L3 : hle (Some g2) (Some g3)).
    { apply (hle_trans _ (Some (set_z (ZDef d') g2))); [exact (hle_set_z g2 d d' Ez Ed')|]. unfold g3. hle_tac. }
    destruct (rc =? Z_STREAM_ERROR).
    + eapply (hspec_bind (fun g' => Some g'));
        [apply ok_error_hl; [exact L3| intros m Em; injection Em as <-; apply msg_fits; [exact Hp2| vm_compute; reflexivity]]|].
      intros g' _. apply hspec_ret; [intros Hn; exfalso; exact (Hn eq_refl)| apply hle_refl].
    + destruct (s_aout (g_strm g2) - s_aout (g_strm g3) =? 0).
      * apply hspec_ret; [intros _; cbn [fst]; split; [rewrite <- H2a; reflexivity| exact G2]| exact L3].
      * apply (hspec_hle _ (Some g2) (Some g3) _ _ L3). eapply hspec_mono; [exact (IH g3 flush rc Hp2)|].
        intros p H Hn. destruct (H Hn) as [Ha Hg]. split; [rewrite Ha, <- H2a; reflexivity|].
        intros H0. exact (Hg (G2 H0)).
Qed.

(** gz_comp past gz_init (size not 0). *)
Lemma w_comp_nz : forall (g : G) flush, g_size g <> 0 -> zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_comp gops gfuel g flush)
    (fun p => snd p <> -1 -> alpha (fst p) = alpha g /\ ag g (fst p)).
Proof.
  intros g flush Hs Hp. unfold gz_comp. rewrite (proj2 (Z.eqb_neq _ _) Hs). gzr.
  eapply (hspec_bind (fun p => Some (fst p))) with (F1 := fun p => p = (g, 0));
    [apply hspec_ret; [reflexivity| apply hle_refl]|].
  intros p ->. cbv beta iota. change (0 =? -1) with false. cbv iota.
  destruct (negb (g_direct g =? 0)); [exact (w_direct_loop gfuel g Hp)|].
  eapply (hspec_bind (fun p => Some (fst p)))
    with (F1 := fun p => alpha (fst p) = alpha g /\ g_again (fst p) = g_again g).
  { destruct (negb (g_reset g =? 0)).
    - (* zlib 1.4 (O2): a pending reset waits only at an empty input with no flush *)
      destruct ((s_ain (g_strm g) =? 0) && (flush =? Z_NO_FLUSH)); [apply hspec_ret; [split; reflexivity| apply hle_refl]|].
      destruct (s_z (g_strm g)) as [|d|i] eqn:Ez; [apply hspec_unr| |apply hspec_unr].
      apply hspec_ret; [split; reflexivity|].
      apply (hle_trans _ (Some (set_z (ZDef (d_reset d)) g))); [exact (hle_set_z g d (d_reset d) Ez (DRES_BLK d))|].
      hle_tac.
    - apply hspec_ret; [split; reflexivity| apply hle_refl]. }
  intros [g1 stop] [H1 G1]. cbn [fst] in H1, G1. destruct stop.
  - apply hspec_ret; [intros _; split; [exact H1| intros H0; rewrite G1; exact H0]| apply hle_refl].
  - assert (Hp1 : zlen (snd (g_path g1)) < 32)
      by (change (zlen (snd (g_path g1))) with (c_plen (alpha g1)); rewrite H1; exact Hp).
    eapply (hspec_bind (fun p => Some (fst p))); [exact (w_dloop gfuel g1 flush Z_OK Hp1)|].
    intros [g2 r2] H2. cbn [fst snd] in H2.
    destruct (Z.eqb_spec r2 (-1)) as [E|E].
    + apply hspec_ret; [intros Hn; exfalso; exact (Hn eq_refl)| apply hle_refl].
    + destruct (H2 E) as [H2a G2]. apply hspec_ret.
      * intros _. cbn [fst]. split.
        -- rewrite <- H1, <- H2a. destruct (flush =? Z_FINISH); reflexivity.
        -- intros H0. assert (Hg2 : g_again g2 = 0) by (apply G2; rewrite G1; exact H0).
           destruct (flush =? Z_FINISH); exact Hg2.
      * destruct (flush =? Z_FINISH); hle_tac.
Qed.

(** gz_zero's loop (size not 0): on success the control fields are [g]'s but for x.pos and the skip (with its ghost
    seek), which are the result's (MWZero's [zero_post] pins them). *)
Lemma w_zero_loop : forall n (g : G) first, g_size g <> 0 -> zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_zero_loop gops gfuel n g first)
    (fun p => snd p <> -1 -> alpha (fst p) = cs_skip14 (g_skip (fst p)) (cs_pos (x_pos (g_x (fst p))) (alpha g))
                             /\ ag g (fst p)).
Proof.
  induction n as [|n IH]; intros g first Hs Hp; cbn [gz_zero_loop]; gzr; [apply hspec_unr|].
  cbv zeta.
  set (k := if g_size g >? g_skip g then g_skip g else g_size g).
  set (g1 := if first then set_inb (lput (b_data (g_in g)) 0 (zrep k 0)) g else g).
  assert (Ha1 : alpha g1 = alpha g) by (unfold g1; destruct first; reflexivity).
  assert (Ga1 : g_again g1 = g_again g) by (unfold g1; destruct first; reflexivity).
  set (g2 := set_src (SrcIn 0) (set_ain k g1)).
  assert (Hs2 : g_size g2 <> 0) by (unfold g2, g1; destruct first; exact Hs).
  assert (Hp2 : zlen (snd (g_path g2)) < 32) by (unfold g2, g1; destruct first; exact Hp).
  assert (L2 : hle (Some g) (Some g2)) by (unfold g2, g1; destruct first; hle_tac).
  apply (hspec_hle _ (Some g) (Some g2) _ _ L2).
  eapply (hspec_bind (fun p => Some (fst p))); [exact (w_comp_nz g2 Z_NO_FLUSH Hs2 Hp2)|].
  intros [g3 r3] H3. cbn [fst snd] in H3.
  destruct (Z.eqb_spec r3 (-1)) as [E|E].
  - apply hspec_ret; [intros Hn; exfalso; exact (Hn eq_refl)| hle_tac].
  - destruct (H3 E) as [H3a G3].
    assert (Ea3 : alpha g3 = alpha g) by (rewrite H3a; change (alpha g2) with (alpha g1); exact Ha1).
    assert (Ag3 : ag g g3) by (intros H0; apply G3; change (g_again g1 = 0); rewrite Ga1; exact H0).
    match goal with |- context [gz_zero_loop _ _ n ?h false] => set (g4 := h) end.
    assert (Ea4 : alpha g4 = cs_skip14 (g_skip g4) (cs_pos (x_pos (g_x g4)) (alpha g))).
    { unfold g4. rewrite alpha_sp, Ea3. reflexivity. }
    assert (Ag4 : ag g g4) by exact Ag3.
    assert (L4 : hle (Some g3) (Some g4)) by (unfold g4; hle_tac).
    destruct (g_skip g4 =? 0).
    + apply hspec_ret; [intros _; cbn [fst]; exact (conj Ea4 Ag4)| exact L4].
    + assert (Hs4 : g_size g4 <> 0) by (change (g_size g4) with (c_size (alpha g4)); rewrite Ea4; exact Hs).
      assert (Hp4 : zlen (snd (g_path g4)) < 32)
        by (change (zlen (snd (g_path g4))) with (c_plen (alpha g4)); rewrite Ea4; exact Hp).
      apply (hspec_hle _ (Some g3) (Some g4) _ _ L4).
      eapply hspec_mono; [exact (IH g4 false Hs4 Hp4)|]. intros p H Hn. destruct (H Hn) as [Ha Hg].
      split; [rewrite Ha, Ea4; apply cs_sp_absorb| exact (ag_trans _ _ _ Ag4 Hg)].
Qed.

(** gz_write's loops (size not 0): x.pos moves by [len] unless one fails. *)
Lemma w_wbuf_loop : forall n (g : G) buf len, g_size g <> 0 -> zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_wbuf_loop gops gfuel n g buf len)
    (fun p => snd p = None -> alpha (fst p) = cs_pos (c_pos (alpha g) + len) (alpha g) /\ ag g (fst p)).
Proof.
  induction n as [|n IH]; intros g buf len Hs Hp; cbn [gz_wbuf_loop]; gzr; [apply hspec_unr|].
  cbv zeta.
  set (g1 := if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g).
  assert (Ha1 : alpha g1 = alpha g) by (unfold g1; destruct (s_ain (g_strm g) =? 0); reflexivity).
  assert (Ga1 : g_again g1 = g_again g) by (unfold g1; destruct (s_ain (g_strm g) =? 0); reflexivity).
  assert (Hs1 : g_size g1 = g_size g) by (unfold g1; destruct (s_ain (g_strm g) =? 0); reflexivity).
  assert (Hp1 : g_path g1 = g_path g) by (unfold g1; destruct (s_ain (g_strm g) =? 0); reflexivity).
  assert (L1 : hle (Some g) (Some g1)) by (unfold g1; destruct (s_ain (g_strm g) =? 0); hle_tac).
  set (copy := Z.min (g_size g1 - (in_off g1 + s_ain (g_strm g1))) len).
  set (g2 := set_pos (x_pos (g_x g1) + copy)
               (set_ain (s_ain (g_strm g1) + copy)
                  (set_inb (lput (b_data (g_in g1)) (in_off g1 + s_ain (g_strm g1)) (lsub buf 0 copy)) g1))).
  assert (Ea2 : alpha g2 = cs_pos (c_pos (alpha g) + copy) (alpha g)).
  { change (alpha g2) with (cs_pos (x_pos (g_x g1) + copy) (alpha g1)).
    change (x_pos (g_x g1)) with (c_pos (alpha g1)). rewrite Ha1. reflexivity. }
  assert (Ag2 : ag g g2) by (intros H0; change (g_again g1 = 0); rewrite Ga1; exact H0).
  assert (Hs2 : g_size g2 <> 0) by (change (g_size g2) with (g_size g1); rewrite Hs1; exact Hs).
  assert (Hp2 : zlen (snd (g_path g2)) < 32) by (change (g_path g2) with (g_path g1); rewrite Hp1; exact Hp).
  assert (L2 : hle (Some g) (Some g2)) by (apply (hle_trans _ (Some g1)); [exact L1| unfold g2; hle_tac]).
  apply (hspec_hle _ (Some g) (Some g2) _ _ L2).
  destruct (Z.eqb_spec (len - copy) 0) as [El|El].
  - apply hspec_ret; [| apply hle_refl]. intros _. cbn [fst]. split; [rewrite Ea2; f_equal; lia| exact Ag2].
  - eapply (hspec_bind (fun p => Some (fst p))); [exact (w_comp_nz g2 Z_NO_FLUSH Hs2 Hp2)|].
    intros [g3 r3] H3. cbn [fst snd] in H3.
    destruct (Z.eqb_spec r3 (-1)) as [E|E].
    + apply hspec_ret; [intros Hn; discriminate Hn| apply hle_refl].
    + destruct (H3 E) as [H3a G3]. rewrite Ea2 in H3a.
      assert (Hs3 : g_size g3 <> 0) by (change (g_size g3) with (c_size (alpha g3)); rewrite H3a; exact Hs).
      assert (Hp3 : zlen (snd (g_path g3)) < 32)
        by (change (zlen (snd (g_path g3))) with (c_plen (alpha g3)); rewrite H3a; exact Hp).
      eapply hspec_mono; [exact (IH g3 (skipn (Z.to_nat copy) buf) (len - copy) Hs3 Hp3)|].
      intros p H Hf. destruct (H Hf) as [Ha Hg]. split.
      * rewrite Ha, H3a, cs_pos_pos. f_equal. unfold cs_pos. cbn [c_pos]. lia.
      * exact (ag_trans _ _ _ (ag_trans _ _ _ Ag2 G3) Hg).
Qed.

Lemma w_wdir_loop : forall n (g : G) len, g_size g <> 0 -> zlen (snd (g_path g)) < 32 ->
  hspec (fun p => Some (fst p)) (Some g) (gz_wdir_loop gops gfuel n g len)
    (fun p => snd p = None -> alpha (fst p) = cs_pos (c_pos (alpha g) + len) (alpha g) /\ ag g (fst p)).
Proof.
  induction n as [|n IH]; intros g len Hs Hp; cbn [gz_wdir_loop]; gzr; [apply hspec_unr|].
  cbv zeta.
  set (k := Z.min len UINT_MAX).
  assert (L1 : hle (Some g) (Some (set_ain k g))) by hle_tac.
  apply (hspec_hle _ (Some g) (Some (set_ain k g)) _ _ L1).
  eapply (hspec_bind (fun p => Some (fst p))); [exact (w_comp_nz (set_ain k g) Z_NO_FLUSH Hs Hp)|].
  intros [g2 r2] H2. cbn [fst snd] in H2.
  destruct (Z.eqb_spec r2 (-1)) as [E|E].
  - apply hspec_ret; [intros Hn; discriminate Hn| hle_tac].
  - (* zlib 1.4: x.pos moves by what gz_comp consumed *)
    destruct (H2 E) as [H2a G2]. change (alpha (set_ain k g)) with (alpha g) in H2a.
    assert (Ep2 : x_pos (g_x g2) = c_pos (alpha g))
      by (change (x_pos (g_x g2)) with (c_pos (alpha g2)); rewrite H2a; reflexivity).
    match goal with |- context [if len - ?kk =? 0 then _ else _] => set (k' := kk) end.
    assert (Ea3 : alpha (set_pos (x_pos (g_x g2) + k') g2) = cs_pos (c_pos (alpha g) + k') (alpha g))
      by (rewrite alpha_p, H2a, Ep2; reflexivity).
    assert (Ag3 : ag g (set_pos (x_pos (g_x g2) + k') g2)) by exact G2.
    assert (L3 : hle (Some g2) (Some (set_pos (x_pos (g_x g2) + k') g2))) by hle_tac.
    destruct (Z.eqb_spec (len - k') 0) as [El|El].
    + apply hspec_ret; [| exact L3]. intros _. cbn [fst]. split; [rewrite Ea3; f_equal; lia| exact Ag3].
    + assert (Hs3 : g_size (set_pos (x_pos (g_x g2) + k') g2) <> 0)
        by (change (g_size (set_pos (x_pos (g_x g2) + k') g2)) with (c_size (alpha (set_pos (x_pos (g_x g2) + k') g2)));
            rewrite Ea3; exact Hs).
      assert (Hp3 : zlen (snd (g_path (set_pos (x_pos (g_x g2) + k') g2))) < 32)
        by (change (zlen (snd (g_path (set_pos (x_pos (g_x g2) + k') g2))))
              with (c_plen (alpha (set_pos (x_pos (g_x g2) + k') g2))); rewrite Ea3; exact Hp).
      apply (hspec_hle _ (Some g2) _ _ _ L3).
      eapply hspec_mono; [exact (IH _ (len - k') Hs3 Hp3)|].
      intros p H Hf. destruct (H Hf) as [Ha Hg]. split.
      * rewrite Ha, Ea3, cs_pos_pos. f_equal. unfold cs_pos. cbn [c_pos]. lia.
      * exact (ag_trans _ _ _ Ag3 Hg).
Qed.

(* ------------------------------------------------------------------------- *)
(* With the D facts: past gz_init nothing fails                              *)
(* ------------------------------------------------------------------------- *)

Hypothesis NS : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep n mo rsp mo' evs.

Local Notation hblk := (MHandle.hblk dblocks iblocks).
Variable dsinv : DS -> Prop.
Variable dlive : DS -> bool.
Variable dbud : DS -> Z.
Variable DK : Z.
Hypothesis DK_pos : 1 <= DK.
Variable FK : Z.
Hypothesis FK_rng : 0 <= FK <= 5.
Hypothesis HDEF : forall d inb ao fl,
  dsinv d -> (dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> defl_post dblocks dsinv dlive dbud DK FK d inb ao fl (d_deflate d inb ao fl).
Hypothesis HQUIET : forall d inb ao fl,
  dsinv d -> (dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> (fl = 1 \/ fl = 2 \/ fl = 3) ->
  let '(d1, used, outb, rc) := d_deflate d inb ao fl in 0 < zlen outb < ao -> quiet d_deflate d1 fl.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Variable HB0 : Z.
Variable DW : Z.
Hypothesis HB0_nn : 0 <= HB0.
Hypothesis DW_ge : 3 * (HB0 + DK) <= DW.
Hypothesis HRESET : forall d, dsinv d ->
  dsinv (d_reset d) /\ dlive (d_reset d) = true /\ 0 <= dbud (d_reset d) <= HB0
  /\ dblk dblocks (d_reset d) = dblk dblocks d.
Hypothesis DINIT : forall X lv st (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g X s mo /\ R s) (d_init2 lv st)
  (fun r s mo => (match r with
                  | inl d => own_g (dblk dblocks d ++ X) s mo /\ (dsinv d /\ dlive d = true /\ 0 <= dbud d <= HB0)
                  | inr _ => own_g X s mo
                  end) /\ R s).

Local Notation obound := (obound dbud HB0 DW).
Local Notation wc_ok := (wc_ok dsinv dlive dbud).
Local Notation comp_post := (comp_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation init_post := (init_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation zero_post := (zero_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation seek_post := (seek_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation write_post := (write_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation mw_init_step :=
  (mw_init_step dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                i_reset i_end gfuel dsinv dlive dbud HB0 DW DINIT).
Local Notation mw_gz_comp :=
  (mw_gz_comp dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
              i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge HRESET DINIT).
Local Notation mw_zero_loop :=
  (mw_zero_loop dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
                HRESET DINIT).
Local Notation mw_gz_zero :=
  (mw_gz_zero dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
              i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
              HRESET DINIT).
Local Notation mw_seek_pending :=
  (mw_seek_pending dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                   i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
                   HRESET DINIT).
(* MWApi's seek with the source kept ([wsrc], for 1.4's [seek_wa]) and gz_vacate (gzprintf) *)
Local Notation mw_seek_pending_s :=
  (mw_seek_pending_s dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                     i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
                     HRESET DINIT).
Local Notation mw_vacate :=
  (mw_vacate dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
             i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
             HRESET DINIT).
Local Notation mw_gz_write :=
  (mw_gz_write dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
               i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
               HRESET DINIT).
Local Notation mw_wbuf_loop :=
  (mw_wbuf_loop dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
                HRESET DINIT).
Local Notation mw_wdir :=
  (mw_wdir dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
           i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
           HRESET DINIT).

(** The D precondition with the warm heap at the handle. *)
Local Notation DPREW g s0 Y := (fun s mo => (s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) /\ hw (Some g) s)
  (only parsing).

Lemma os_mspec {A} (P : GSt -> Model -> Prop) (m : M GSt A) (Q : A -> GSt -> Model -> Prop) :
  mspec P m Q -> ospec ns P m Q.
Proof. intros H. eapply ospec_of_mspec; [exact NS| exact H]. Qed.

(** A fact from a precondition and a characterization in the thread hold together. *)
Lemma os_h_conj {A} (P : GSt -> Model -> Prop) (f : option G) (m : M GSt A) (Q : A -> GSt -> Model -> Prop)
    (HD : A -> option G) (F : A -> Prop) :
  ospec ns P m Q -> hspec HD f m F ->
  ospecP ns (fun s mo => P s mo /\ hw f s) m (fun r s mo => (Q r s mo /\ F r) /\ hw (HD r) s).
Proof.
  intros H1 H2. eapply ospecP_post.
  - apply ospecP_conj_r; [eapply ospec_pre; [exact H1| intros s mo [HP _]; exact HP]|].
    eapply ospecP_pre; [exact H2| intros s mo [_ HW]; exact HW].
  - intros r s mo [HQ [HF HW]]. exact (conj (conj HQ HF) HW).
Qed.

(** A D fact beside a fact that also needs the warm heap (the progress is the second fact's). *)
Lemma os_join {A} (P H : GSt -> Model -> Prop) (m : M GSt A) (Q R S : A -> GSt -> Model -> Prop) :
  ospec ns P m Q -> ospecP ns (fun s mo => P s mo /\ H s mo) m (fun r s mo => R r s mo /\ S r s mo) ->
  ospecP ns (fun s mo => P s mo /\ H s mo) m (fun r s mo => (Q r s mo /\ R r s mo) /\ S r s mo).
Proof.
  intros H1 H2. eapply ospecP_post.
  - apply ospecP_conj_r; [eapply ospec_pre; [exact H1| intros s mo [HP _]; exact HP]| exact H2].
  - intros r s mo [HQ [HR HS]]. exact (conj (conj HQ HR) HS).
Qed.

Lemma wc_path : forall g : G, wc_ok g -> zlen (snd (g_path g)) < 32.
Proof.
  intros g (_ & Hok & _).
  destruct Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O25 & ?Hag).
  exact O25.
Qed.

Lemma wc_fresh : forall g : G, wc_ok g -> wfresh g.
Proof.
  intros g (_ & Hok & Hfr & _) _. destruct Hok as (_ & _ & _ & _ & _ & _ & O7 & _).
  split; [intros Hd; exact (proj1 (proj2 Hfr Hd))| exact O7].
Qed.

(** A write handle's facts give the thread's [msg_ok] and [zok]. *)
Lemma hw_of_wc : forall (g : G) s, wc_ok g -> wh (Some g) s -> hw (Some g) s.
Proof.
  intros g s (_ & _ & Hfr & Hmsg & _) Wh. split; [exact Wh|]. split; [exact Hmsg|].
  intros E. exact (proj2 (proj1 Hfr E)).
Qed.

(** The init step: [init_post], [u_init0]'s result and control fields, and the warm heap at its handle. *)
Lemma cw_init_step_w : forall Y (g : G) s0, wc_ok g -> wr_roomb s0 (g_fd g) 0 = true ->
  ospecP ns (DPREW g s0 Y) (if g_size g =? 0 then gz_init gops g else gret gops (g, 0))
    (fun p s mo => (init_post Y g s0 p s mo /\ ((alpha (fst p), snd p) = u_init0 dvalid (alpha g) /\ ag g (fst p)))
                   /\ hw (Some (fst p)) s).
Proof.
  intros Y g s0 Hw H0. apply os_h_conj; [exact (os_mspec _ _ _ (mw_init_step Y g s0 Hw H0))|].
  unfold u_init0. change (c_size (alpha g)) with (g_size g).
  destruct (Z.eqb_spec (g_size g) 0) as [E|E].
  - exact (a_init_w g E (wc_fresh g Hw) (wc_path g Hw)).
  - cbn [gret gzops]. apply hspec_ret; [split; [reflexivity| apply ag_refl]| apply hle_refl].
Qed.

(** gz_comp: [comp_post], [u_comp]'s result and control fields, and the warm heap.  zlib 1.4: + a Z_FINISH's reserve
    for the next member ([rsv], MWCompTop). *)
Lemma cw_comp_w : forall Y (g : G) s0 C flush,
  wc_ok g -> 0 <= flush <= Z_BLOCK -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g + 9 * fcost FK flush + rsv HB0 flush <= C ->
  C < WFILE_MAX ->
  ospecP ns (DPREW g s0 Y) (gz_comp gops gfuel g flush)
    (fun r s mo => (comp_post Y g s0 C r s mo /\ ((alpha (fst r), snd r) = u_comp dvalid (alpha g) /\ ag g (fst r)))
                   /\ hw (Some (fst r)) s).
Proof.
  intros Y g s0 C flush Hw Hfl Ha31 H0 HC HW.
  pose proof (os_mspec _ _ _ (mw_gz_comp Y g s0 C flush Hw Hfl Ha31 H0 HC HW)) as D.
  apply os_join; [exact D|]. unfold u_comp.
  destruct (Z.eqb_spec (g_size g) 0) as [Es|Ns].
  2:{ (* past gz_init *)
    eapply ospecP_post; [exact (os_h_conj _ _ _ _ _ _ D (w_comp_nz g flush Ns (wc_path g Hw)))|].
    intros r s mo [[(_ & _ & _ & _ & _ & Hr & _ & Hf & _) Ha] HW']. split; [| exact HW'].
    unfold u_init0. change (c_size (alpha g)) with (g_size g).
    replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ns).
    destruct Hr as [Er|Er]; [|exfalso; exact (Ns (Hf Er))].
    destruct (Ha ltac:(rewrite Er; discriminate)) as [Ea Ga]. rewrite Ea, Er. split; [reflexivity| exact Ga]. }
  (* gz_init first *)
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (fcost_rng FK FK_rng flush) as Hfc.
  unfold gz_comp. cbn [gbind gret gunr gzops].
  eapply ospecP_bind; [exact (cw_init_step_w Y g s0 Hw H0)|].
  intros [g0 r0]. apply ospecP_pointwise.
  intros s1 mo1 [[(Ho1 & Hw0 & Hk0 & Hob0 & H01 & Hl1 & Hr0 & Hs0 & Ha0 & Hsi0 & Hm0) [Hu0 Gu0]] HH0]. cbn [fst snd] in *.
  destruct Hr0 as [Er|Er]; subst r0.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->]. exact (conj (conj Hu0 Gu0) HH0). }
  change (0 =? -1) with false. cbv iota.
  destruct (Hs0 eq_refl) as [Hsz0 Ea0].
  pose proof Hk0 as (_ & _ & Efd0 & _).
  assert (Hfl1 : flen s1 (g_fd g0) + obound g0 + 9 * fcost FK flush + rsv HB0 flush <= C) by (rewrite Efd0; lia).
  pose proof (os_mspec _ _ _ (mw_gz_comp Y g0 s1 C flush Hw0 Hfl ltac:(lia) ltac:(rewrite Efd0; exact H01) Hfl1 HW))
    as D0.
  pose proof (os_h_conj _ _ _ _ _ _ D0 (w_comp_nz g0 flush Hsz0 (wc_path g0 Hw0))) as H.
  unfold gz_comp in H. rewrite (proj2 (Z.eqb_neq _ _) Hsz0) in H. cbn [gbind gret gunr gzops] in H.
  eapply ospecP_conseq; [exact H| intros s mo [-> ->]; split; [split; [reflexivity| exact Ho1]| exact HH0]|].
  intros r s mo [[(_ & _ & _ & _ & _ & Hr & _ & Hf & _) Ha] HW']. split; [| exact HW'].
  destruct Hr as [Er|Er]; [|exfalso; exact (Hsz0 (Hf Er))].
  destruct (Ha ltac:(rewrite Er; discriminate)) as [Ea Ga]. rewrite Ea, Er.
  split; [exact Hu0| exact (ag_trans _ _ _ Gu0 Ga)].
Qed.

(** gz_zero: [zero_post], [u_zero]'s result and control fields, and the warm heap.  zlib 1.4: gz_zero takes no length; it compresses the pending skip's zeros (MWZero's [mw_gz_zero] /
    [mw_zero_loop] at 1.4), and [obound] already counts them. *)
Lemma cw_zero_w : forall Y (g : G) s0 C,
  wc_ok g -> x_pos (g_x g) + g_skip g <= POS_MAX -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  ospecP ns (DPREW g s0 Y) (gz_zero gops gfuel g)
    (fun r s mo => (zero_post Y g s0 C r s mo /\ ((alpha (fst r), snd r) = u_zero dvalid (alpha g) /\ ag g (fst r)))
                   /\ hw (Some (fst r)) s).
Proof.
  intros Y g s0 C Hw Hp Ha31 H0 HC HW.
  apply os_join; [exact (os_mspec _ _ _ (mw_gz_zero Y g s0 C Hw Hp Ha31 H0 HC HW))|].
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  unfold gz_zero, u_zero. cbn [gbind gret gunr gzops].
  eapply ospecP_bind; [exact (cw_init_step_w Y g s0 Hw H0)|].
  intros [g0 r0]. apply ospecP_pointwise.
  intros s1 mo1 [[(Ho1 & Hw0 & Hk0 & Hob0 & H01 & Hl1 & Hr0 & Hs0 & Ha0 & Hsi0 & Hm0) [Hu0 Gu0]] HH0]. cbn [fst snd] in *.
  pose proof Hk0 as (_ & _ & Efd0 & _ & _ & _ & _ & _ & Esk0 & Ese0 & Ep0 & _).
  rewrite <- Hu0.
  destruct Hr0 as [Er|Er]; subst r0.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->].
      split; [split; [reflexivity| exact Gu0]| exact HH0]. }
  change (0 =? -1) with false. cbv iota.
  destruct (Hs0 eq_refl) as [Hsz0 Ea0].
  eapply ospecP_bind with (Q1 := fun p s mo =>
      (snd p = 0 /\ alpha (fst p) = alpha g0 /\ ag g (fst p) /\ own_g (hblk (Some (fst p)) ++ Y) s mo /\ wc_ok (fst p)
       /\ comp_keep g (fst p) /\ g_size (fst p) <> 0 /\ s_ain (g_strm (fst p)) = 0 /\ wr_roomb s (g_fd g) 0 = true
       /\ flen s (g_fd g) + obound (fst p) <= C) /\ hw (Some (fst p)) s).
  { destruct (Z.eqb_spec (s_ain (g_strm g0)) 0) as [Ea|Na].
    - cbn [negb]. apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd]. split; [| exact HH0].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Gu0|]. split; [exact Ho1|]. split; [exact Hw0|].
      split; [exact Hk0|]. split; [exact Hsz0|]. split; [exact Ea|]. split; [exact H01| lia].
    - cbn [negb]. eapply ospecP_conseq.
      { apply (cw_comp_w Y g0 s1 C Z_NO_FLUSH Hw0 ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia) ltac:(lia)).
        - rewrite Efd0. exact H01.
        - rewrite Efd0. change (fcost FK Z_NO_FLUSH) with 0. change (rsv HB0 Z_NO_FLUSH) with 0. lia.
        - exact HW. }
      + intros s mo [-> ->]. split; [split; [reflexivity | exact Ho1]| exact HH0].
      + intros [g1 r1] s mo [[(Ho & Hw1 & Hk1 & H0' & HC' & Hr1 & Ha1 & Hf1 & Hsc1 & Hm1) [Hu1 Gu1]] HH1].
        cbn [fst snd] in *. split; [| exact HH1].
        rewrite Efd0 in H0', HC'.
        unfold u_comp, u_init0 in Hu1. change (c_size (alpha g0)) with (g_size g0) in Hu1.
        rewrite (proj2 (Z.eqb_neq _ _) Hsz0) in Hu1.
        pose proof (f_equal fst Hu1) as Ea1. pose proof (f_equal snd Hu1) as Er1. cbn [fst snd] in Ea1, Er1.
        pose proof Hk1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ep1 & Es1).
        split; [exact Er1|]. split; [exact Ea1|]. split; [exact (ag_trans _ _ _ Gu0 Gu1)|]. split; [exact Ho|].
        split; [exact Hw1|]. split; [exact (comp_keep_trans g g0 g1 Hk0 Hk1)|].
        split; [rewrite (Es1 Hsz0); exact Hsz0|]. split; [exact Ha1|]. split; [exact H0'| exact HC']. }
  intros [g1 r1]. apply ospecP_pointwise.
  intros s2 mo2 [(Er1 & Ea1 & Ga1 & Ho2 & Hw1 & Hk1 & Hsz1 & Ha1 & H02 & HC2) HH1]. cbn [fst snd] in *. subst r1.
  change (0 =? -1) with false. cbv iota.
  pose proof Hk1 as (_ & _ & Efd1 & _ & _ & _ & _ & _ & Esk1 & Ese1 & Ep1 & _).
  pose proof Hw1 as (_ & Hok1 & _).
  pose proof (skp_law g1 Hok1) as Hskp1.
  assert (Hsk1 : x_pos (g_x g1) + g_skip g1 <= POS_MAX) by (rewrite Ep1, Esk1; exact Hp).
  assert (Hxp1 : - POS_MAX <= x_pos (g_x g1)) by (destruct Hok1 as (_ & _ & O3 & _); lia).
  assert (Hfu : g_skip g1 + 8 <= 8 * Z.of_nat gfuel)
    by (pose proof GFUEL as HG; pose proof (skp_nn gfuel g1 Hok1) as Hs; rewrite Hskp1 in Hs; unfold POS_MAX in *; lia).
  eapply ospecP_conseq.
  { exact (os_h_conj _ _ _ _ _ _
             (os_mspec _ _ _ (mw_zero_loop gfuel Y g1 s2 C true Hw1 Hsz1 Ha1 Hsk1 Hfu
                                ltac:(rewrite Efd1; exact H02) ltac:(rewrite Efd1; exact HC2) HW))
             (w_zero_loop gfuel g1 true Hsz1 (wc_path g1 Hw1))). }
  - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH1].
  - intros r s mo [[[Hzp Hr] Ha] HW']. split; [| exact HW']. pose proof Hzp as (_ & _ & _ & _ & _ & _ & _ & Hx & _).
    destruct (Hx Hr) as (Exp & Esk & _).
    destruct (Ha ltac:(rewrite Hr; discriminate)) as [Hal Gal].
    split; [| exact (ag_trans _ _ _ Ga1 Gal)].
    rewrite Hal, Hr, Exp, Esk, Ea1, Hskp1.
    change (x_pos (g_x g1)) with (c_pos (alpha g1)). change (g_skip g1) with (c_skip (alpha g1)). rewrite Ea1.
    reflexivity.
Qed.

(** gz_seek_pending: [seek_post], [u_seekp]'s result and control fields, and the warm heap.  zlib 1.4: it tests the
    skip and calls gz_zero as it stands. *)
Lemma cw_seek_w : forall Y (g : G) s0 C,
  wc_ok g -> x_pos (g_x g) + skp g <= POS_MAX -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  ospecP ns (DPREW g s0 Y) (gz_seek_pending gops gfuel g)
    (fun r s mo => ((seek_post Y g s0 C r s mo /\ (wsrc g -> wsrc (fst r)))
                    /\ ((alpha (fst r), snd r) = u_seekp dvalid (alpha g) /\ ag g (fst r)))
                   /\ hw (Some (fst r)) s).
Proof.
  intros Y g s0 C Hw Hp Ha31 H0 HC HW.
  apply os_join; [exact (os_mspec _ _ _ (mw_seek_pending_s Y g s0 C Hw Hp Ha31 H0 HC HW))|].
  pose proof Hw as (Hm & Hok & _).
  pose proof (skp_law g Hok) as Hsk.
  unfold gz_seek_pending, u_seekp. change (c_skip (alpha g)) with (g_skip g).
  destruct (Z.eqb_spec (g_skip g) 0) as [Es|Ns]; cbn [negb].
  - cbn [gret gzops]. apply ospecP_ret. intros s mo [_ HH]. split; [split; [reflexivity| apply ag_refl]| exact HH].
  - eapply ospecP_post; [apply (cw_zero_w Y g s0 C Hw ltac:(rewrite <- Hsk; exact Hp) Ha31 H0 HC HW)|].
    intros r s mo [[_ Hu] HW']. exact (conj Hu HW').
Qed.

(** gz_write: [write_post], [u_write]'s result and control fields, and the warm heap. *)
Lemma cw_write_w : forall Y (g : G) s0 C buf len,
  wc_ok g -> src_ok g -> room_ok g -> 0 <= len < 2 ^ 31 -> len <= zlen buf ->
  x_pos (g_x g) + skp g + len <= POS_MAX ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g + DW * len <= C -> C < WFILE_MAX ->
  ospecP ns (DPREW g s0 Y) (gz_write gops gfuel g buf len)
    (fun r s mo => (write_post Y g s0 len C r s mo
                    /\ ((alpha (fst r), snd r) = u_write dvalid (alpha g) len /\ ag g (fst r)))
                   /\ hw (Some (fst r)) s).
Proof.
  intros Y g s0 C buf len Hw Hso Hro Hl Hb Hp H0 HC HW.
  apply os_join; [exact (os_mspec _ _ _ (mw_gz_write Y g s0 C buf len Hw Hso Hro Hl Hb Hp H0 HC HW))|].
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g Hok) as Hsk.
  assert (HDW : 1 <= DW) by lia.
  assert (HDl : 0 <= DW * len) by nia.
  assert (Ha31 : s_ain (g_strm g) < 2 ^ 31).
  { destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E]; [lia|].
    assert (Hs : g_size g <> 0) by (intros Z0; exact (E (proj1 (proj1 Hfr Z0)))).
    pose proof (Hro Hs E). pose proof (proj1 Hsr). lia. }
  unfold gz_write, u_write. cbn [gbind gret gunr gzops].
  destruct (Z.eqb_spec len 0) as [El|Nl].
  { apply ospecP_ret. intros s mo [_ HH]. split; [split; [reflexivity| apply ag_refl]| exact HH]. }
  eapply ospecP_bind; [exact (cw_init_step_w Y g s0 Hw H0)|].
  intros [g0 r0]. apply ospecP_pointwise.
  intros s1 mo1 [[(Ho1 & Hw0 & Hk0 & Hob0 & H01 & Hl1 & Hr0 & Hs0 & Ha0 & Hsi0 & Hm0) [Hu0 Gu0]] HH0]. cbn [fst snd] in *.
  pose proof Hk0 as (_ & _ & Efd0 & _ & _ & _ & _ & _ & Esk0 & Ese0 & Ep0 & Esz0).
  assert (Hskp0 : skp g0 = skp g) by (unfold skp; rewrite Esk0, Ese0; reflexivity).
  rewrite <- Hu0.
  destruct Hr0 as [Er|Er]; subst r0.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->].
      split; [split; [reflexivity| exact Gu0]| exact HH0]. }
  change (0 =? -1) with false. cbv iota.
  destruct (Hs0 eq_refl) as [Hsz0 Ea0].
  destruct (room_src_keep g g0 Hfr Hso Hro Hsi0 Ea0 Esz0) as [Hso0 Hro0].
  (* the pending seek *)
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_seek_w Y g0 s1 (C - DW * len) Hw0 ltac:(lia) ltac:(lia)).
      + rewrite Efd0. exact H01.
      + rewrite Efd0. lia.
      + lia.
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho1]| exact HH0]. }
  intros [g1 r1]. apply ospecP_pointwise.
  intros s2 mo2 [[[(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) _] [Hu1 Gu1]] HH1].
  cbn [fst snd] in *.
  pose proof (ag_trans _ _ _ Gu0 Gu1) as G01.
  rewrite Efd0 in H02, HC2, Hm1.
  pose proof Hk1 as (_ & _ & Efd1 & _ & _ & _ & _ & _ & Esz1).
  rewrite Efd0 in Efd1.
  assert (Hsz1 : g_size g1 <> 0) by (rewrite (Esz1 Hsz0); exact Hsz0).
  assert (Hsr1 : src_ok g1 /\ room_ok g1).
  { destruct Hain1 as [E|E]; [split; [intros N; exfalso; exact (N E) | intros _ N; exfalso; exact (N E)]|].
    rewrite E. exact (conj Hso0 Hro0). }
  pose proof (skp_nn gfuel g1 (proj1 (proj2 Hw1))) as Hsk1.
  rewrite <- Hu1.
  destruct Hr1 as [Er1|Er1]; subst r1.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->].
      split; [split; [reflexivity| exact G01]| exact HH1]. }
  change (0 =? -1) with false. cbv iota.
  destruct (Z.ltb_spec len (g_size g1)) as [Hlt|Hge].
  - (* small: into [in] *)
    eapply ospecP_bind.
    { eapply ospecP_pre.
      - apply os_h_conj.
        + apply os_mspec.
          apply (mw_wbuf_loop gfuel Y g1 s2 C buf len Hw1 Hsz1 (proj1 Hsr1) (proj2 Hsr1) ltac:(lia) ltac:(lia)).
          * assert (0 <= (if s_ain (g_strm g1) =? 0 then 0 else 1) <= 1)
              by (destruct (s_ain (g_strm g1) =? 0); cbv iota; lia).
            lia.
          * rewrite Efd1. exact H02.
          * rewrite Efd1. lia.
          * exact HW.
        + exact (w_wbuf_loop gfuel g1 buf len Hsz1 (wc_path g1 Hw1)).
      - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH1]. }
    intros [g2 f2]. apply ospecP_pointwise.
    intros s3 mo3 [[(Ho3 & Hw2 & Hk2 & H03 & HC3 & Ef & _) Ha2] HH2]. cbn [fst snd] in *. subst f2.
    cbv iota. apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd]. split; [| exact HH2].
    destruct (Ha2 eq_refl) as [Ha2a G2]. split; [rewrite Ha2a; reflexivity| exact (ag_trans _ _ _ G01 G2)].
  - (* large: the pending input, then straight from the caller's buffer *)
    eapply ospecP_bind with (Q1 := fun p s mo =>
        (snd p = 0 /\ alpha (fst p) = alpha g1 /\ ag g1 (fst p) /\ own_g (hblk (Some (fst p)) ++ Y) s mo
         /\ wc_ok (fst p) /\ wkeep g1 (fst p) /\ g_size (fst p) <> 0 /\ s_ain (g_strm (fst p)) = 0
         /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound (fst p) + DW * len <= C
         /\ x_pos (g_x (fst p)) = x_pos (g_x g1))
        /\ hw (Some (fst p)) s).
    { destruct (Z.eqb_spec (s_ain (g_strm g1)) 0) as [Ea|Na]; cbn [negb].
      - apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd]. split; [| exact HH1].
        split; [reflexivity|]. split; [reflexivity|]. split; [apply ag_refl|]. split; [exact Ho2|].
        split; [exact Hw1|]. split; [apply wkeep_refl|]. split; [exact Hsz1|]. split; [exact Ea|].
        split; [exact H02|]. split; [lia | reflexivity].
      - eapply ospecP_conseq.
        { apply (cw_comp_w Y g1 s2 (C - DW * len) Z_NO_FLUSH Hw1 ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia)).
          - destruct Hw1 as (_ & Hok1 & _ & _ & _ & _ & Hsr1' & _). destruct Hok1 as (_ & _ & _ & _ & _ & H6 & _).
            pose proof ((proj2 Hsr1) Hsz1 Na). pose proof (proj1 Hsr1'). lia.
          - rewrite Efd1. exact H02.
          - rewrite Efd1. change (fcost FK Z_NO_FLUSH) with 0. change (rsv HB0 Z_NO_FLUSH) with 0. lia.
          - lia. }
        + intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH1].
        + intros [g2 r2] s mo [[(Ho & Hw2 & Hk2 & H0' & HC' & Hr2 & Ha2 & Hf2 & Hsc2 & Hmc) [Hu2 Gu2]] HH2].
          cbn [fst snd] in *. split; [| exact HH2].
          rewrite Efd1 in H0', HC'.
          unfold u_comp, u_init0 in Hu2. change (c_size (alpha g1)) with (g_size g1) in Hu2.
          rewrite (proj2 (Z.eqb_neq _ _) Hsz1) in Hu2.
          pose proof (f_equal fst Hu2) as Eb2. pose proof (f_equal snd Hu2) as Er2. cbn [fst snd] in Eb2, Er2.
          pose proof Hk2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ep2 & Es2).
          split; [exact Er2|]. split; [exact Eb2|]. split; [exact Gu2|]. split; [exact Ho|]. split; [exact Hw2|].
          split; [exact (wkeep_comp g1 g2 Hk2)|]. split; [rewrite (Es2 Hsz1); exact Hsz1|].
          split; [exact Ha2|]. split; [exact H0'|]. split; [lia | exact Ep2]. }
    intros [g2 r2]. apply ospecP_pointwise.
    intros s3 mo3 [(Er2 & Eb2 & Gb2 & Ho3 & Hw2 & Hk2 & Hsz2 & Ha2 & H03 & HC3 & Hp2) HH2]. cbn [fst snd] in *.
    subst r2.
    change (0 =? -1) with false. cbv iota.
    destruct (wc_set_user dblocks iblocks dsinv dlive dbud HB0 DW g2 buf Hw2 Ha2) as (Hwu & Hobu & Hbu & Hku).
    eapply ospecP_bind.
    { eapply ospecP_pre.
      - apply os_h_conj.
        + apply os_mspec.
          apply (mw_wdir gfuel Y (set_src (SrcUser buf 0) g2) s3 C buf 0 len ltac:(lia) Hwu ltac:(exact Hsz2)
                   ltac:(exact Ha2) eq_refl ltac:(lia) ltac:(lia) ltac:(lia)).
          * change (x_pos (g_x g2) + len <= POS_MAX). lia.
          * change (wr_roomb s3 (g_fd g2) 0 = true). destruct Hk2 as (_ & _ & E & _). rewrite E, Efd1. exact H03.
          * rewrite Hobu. change (flen s3 (g_fd g2) + obound g2 + DW * len <= C).
            destruct Hk2 as (_ & _ & E & _). rewrite E, Efd1. exact HC3.
          * exact HW.
        + exact (w_wdir_loop gfuel (set_src (SrcUser buf 0) g2) len Hsz2 (wc_path g2 Hw2)).
      - intros s mo [-> ->]. split; [split; [reflexivity| rewrite Hbu; exact Ho3]|].
        apply (hw_hle (Some g2) (Some (set_src (SrcUser buf 0) g2)) s3 s3); [hle_tac| reflexivity| exact HH2]. }
    intros [g3 f3]. apply ospecP_pointwise.
    intros s4 mo4 [[(Ho4 & Hw3 & Hk3 & H04 & HC4 & Ef & _) Ha3] HH3]. cbn [fst snd] in *. subst f3.
    cbv iota. apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd].
    destruct (Ha3 eq_refl) as [Ha3a G3].
    split.
    + split.
      * (* zlib 1.4: next_in points back at [in] after the direct loop *)
        change (alpha (set_src (SrcIn 0) g3)) with (alpha g3). rewrite Ha3a.
        change (alpha (set_src (SrcUser buf 0) g2)) with (alpha g2). rewrite Eb2. reflexivity.
      * intros H. change (g_again g3 = 0). apply G3. change (g_again g2 = 0). exact (Gb2 (G01 H)).
    + apply (hw_hle (Some g3) (Some (set_src (SrcIn 0) g3)) s4 s4); [hle_tac| reflexivity| exact HH3].
Qed.

(* ------------------------------------------------------------------------- *)
(* The write rows with the warm heap                                         *)
(* ------------------------------------------------------------------------- *)

Local Notation wcost := (MWCompTop.wcost FK HB0 DW).   (* zlib 1.4: wcost takes HB0 (the Z_FINISH reserve) *)
Local Notation hown := (MHandle.h_own dblocks iblocks (hd_dsinv dsinv dlive dbud) obound).

(** zlib 1.4's gz_vacate (gzprintf): MWApi's [mw_vacate], with the control fields and [again] kept and the warm heap
    at its handle (its gz_comp, past gz_init, never fails and drains the input). *)
Lemma cw_vacate_w : forall Y (g : G) s0 C,
  wc_ok g -> g_size g <> 0 -> wsrc g -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  ospecP ns (DPREW g s0 Y) (gz_vacate gops gfuel g)
    (fun r s mo => ((own_g (hblk (Some (fst r)) ++ Y) s mo /\ wc_ok (fst r) /\ wkeep g (fst r)
                     /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound (fst r) <= C
                     /\ snd r = false /\ wsrc (fst r) /\ in_off (fst r) + s_ain (g_strm (fst r)) <= g_size g
                     /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ g_size (fst r) = g_size g /\ wmove (g_fd g) s0 s
                     /\ (wflat g -> wflat (fst r)))
                    /\ (alpha (fst r) = alpha g /\ ag g (fst r)))
                   /\ hw (Some (fst r)) s).
Proof.
  intros Y g s0 C Hw Hs Hws Ha31 H0 HC HW.
  apply os_join; [exact (os_mspec _ _ _ (mw_vacate Y g s0 C Hw Hs Hws Ha31 H0 HC HW))|].
  unfold gz_vacate. cbn [gbind gret gzops].
  destruct (Z.leb_spec (in_off g + s_ain (g_strm g)) (g_size g)) as [Hle|Hgt].
  - apply ospecP_ret. intros s mo [_ HH]. split; [split; [reflexivity| apply ag_refl]| exact HH].
  - eapply ospecP_bind.
    { apply (cw_comp_w Y g s0 C Z_NO_FLUSH Hw ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia) Ha31 H0
               ltac:(change (fcost FK Z_NO_FLUSH) with 0; change (rsv HB0 Z_NO_FLUSH) with 0; lia) HW). }
    intros [g1 r1]. apply ospecP_pointwise.
    intros s1 mo1 [[(Ho1 & Hw1 & Hk1 & H01 & HC1 & Hr1 & Ha1 & Hf1 & Hsc1 & Hm1) [Hu1 Gu1]] HH1]. cbn [fst snd] in *.
    unfold u_comp, u_init0 in Hu1. change (c_size (alpha g)) with (g_size g) in Hu1.
    rewrite (proj2 (Z.eqb_neq _ _) Hs) in Hu1.
    pose proof (f_equal fst Hu1) as Ea1. cbn [fst] in Ea1.
    rewrite Ha1. change (0 =? 0) with true. cbv beta iota.
    apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd].
    split; [split; [exact Ea1| exact Gu1]|].
    apply (hw_hle (Some g1) (Some (set_src (SrcIn 0) g1)) s1 s1); [hle_tac| reflexivity| exact HH1].
Qed.

(** A pinned result and handle, the warm heap at it and [again] 0, are a [urow_eq_w] post. *)
Lemma fin_row_w : forall (g' : G) (res : Z) (U : ctl * Z) s, (alpha g', res) = U -> wh (Some g') s ->
  g_again g' = 0 ->
  exists g'', Some g' = Some g'' /\ res = snd U /\ (True -> alpha g'' = fst U) /\ wh (Some g'') s
              /\ g_again g'' = 0.
Proof.
  intros g' res U s <- W A. exists g'. split; [reflexivity|]. split; [reflexivity|].
  split; [intros _; reflexivity|]. split; [exact W| exact A].
Qed.

Lemma not_writing_mode_w : forall (g : G), not_writing g = false -> g_mode g = GZ_WRITE.
Proof.
  intros g Enw. unfold not_writing in Enw. apply orb_false_iff in Enw as [E1 _].
  apply negb_false_iff, Z.eqb_eq in E1. exact E1.
Qed.

(** Past gz_init, with no seek pending, a write of [len] bytes moves x.pos by [len] (1.4: u_seekp tests the skip). *)
Lemma u_write_nz_w : forall a len, len <> 0 -> c_size a <> 0 -> c_skip a = 0 ->
  u_write dvalid a len = (cs_pos (c_pos a + len) a, len).
Proof.
  intros a len Hl Hs Hk. unfold u_write, u_init0, u_seekp.
  rewrite (proj2 (Z.eqb_neq _ _) Hl), (proj2 (Z.eqb_neq _ _) Hs), Hk. reflexivity.
Qed.

(** gz_init and the pending seek keep the error when they succeed (gzprintf's error test after its vacate). *)
Lemma u_init0_err : forall a a' r, u_init0 dvalid a = (a', r) -> r <> -1 -> c_err a' = c_err a.
Proof.
  intros a a' r E Hr. unfold u_init0, u_init in E.
  destruct (c_size a =? 0); [destruct ((c_direct a =? 0) && negb (dvalid (c_level a) (c_strategy a)))|];
    injection E as E1 E2; subst; [exfalso; apply Hr; reflexivity| reflexivity| reflexivity].
Qed.

Lemma u_seekp_err : forall a a' r, u_seekp dvalid a = (a', r) -> r <> -1 -> c_err a' = c_err a.
Proof.
  intros a a' r E Hr. unfold u_seekp in E. destruct (c_skip a =? 0).
  - injection E as E1 E2. subst. reflexivity.
  - unfold u_zero in E. revert E. destruct (u_init0 dvalid a) as [a0 r0] eqn:E0. cbv beta iota.
    destruct (Z.eqb_spec r0 (-1)) as [Er|Er]; intros E; injection E as E1 E2; subst.
    + exfalso. apply Hr. reflexivity.
    + rewrite <- (u_init0_err a a0 r0 E0 Er). reflexivity.
Qed.

(** The warm heap at a handle with the blocks of one the thread holds. *)
Local Ltac wh_by HH := refine (proj1 (hw_hle _ _ _ _ _ eq_refl HH)).

(** every write entry past its test first calls
    gz_error(state, Z_OK, NULL), which frees an old message and clears the error (again kept); a row proved from the
    cleared handle (its facts, the warm heap at it, [again] 0 and its control fields [u_error Z_OK]'s) is the row
    from the handle. *)
Lemma row_lift_w : forall {A} Y C (g : G) p s0 mo0 k (B : G -> M GSt (option G * A))
    (Post : option G * A -> GSt -> Prop),
  g_mode g = GZ_WRITE -> 0 <= k -> hown Y C (Some g) s0 mo0 ->
  gz_room (Some g) k -> gz_low1 (Some g) -> fd_on s0 (g_fd g) p -> w_cap obound wcost s0 (Some g) k C ->
  wh (Some g) s0 -> g_again g = 0 ->
  (forall (g1 : G) s1 mo1, g_mode g1 = GZ_WRITE -> hown Y C (Some g1) s1 mo1 -> gz_room (Some g1) k ->
     gz_low1 (Some g1) -> fd_on s1 (g_fd g1) p -> w_cap obound wcost s1 (Some g1) k C -> wh (Some g1) s1 ->
     g_again g1 = 0 -> alpha g1 = u_error Z_OK (alpha g) ->
     ospecP ns (fun s mo => s = s1 /\ mo = mo1) (B g1) (fun r s _ => Post r s)) ->
  ospecP ns (fun s mo => s = s0 /\ mo = mo0) (mbind (gz_error gops g Z_OK None) B) (fun r s _ => Post r s).
Proof.
  intros A Y C g p s0 mo0 k B Post Hm Hk Hown Hroom Hlow Hon Hcap Wh0 Hag0 HB.
  destruct (row_pre dblocks iblocks gfuel dsinv dlive dbud FK HB0 DW Y C g p s0 mo0 k Hm Hk Hroom
              (fun g0 E => ltac:(injection E as <-; exact Hon)) Hcap Hown) as (Ho & Hwa & H0 & _ & Hp & HC & HW).
  pose proof (hw_of_wc g s0 (proj1 Hwa) Wh0) as HH0.
  set (R := fun s => gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).
  assert (HR : ghost_only R) by (intros s q H; exact H).
  pose proof (os_h_conj _ _ _ _ _ _
                (os_mspec _ _ _ (mw_gz_error dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params
                                   d_end i_init2 i_inflate i_reset i_end Y g Z_OK None R HR
                                   (proj1 (proj2 (proj2 (proj2 (proj1 Hwa)))))))
                (ok_error_hla (Some g) g Z_OK None (hle_refl _) (fun m E => ltac:(discriminate E)))) as HE.
  eapply ospecP_bind.
  { eapply ospecP_pre; [exact HE|]. intros s mo [-> ->]. split; [split; [exact Ho| split; reflexivity]| exact HH0]. }
  intros g'. apply ospecP_pointwise. intros s1 mo1 [[(((q & ->) & Ho') & (Ed & Ef)) [[Ea' _] Ag']] HH1].
  destruct (wa_gz_error gfuel dsinv dlive dbud HB0 DW g Z_OK None q Hwa ltac:(unfold Z_OK; lia))
    as (Hwa' & Hob' & Hsk' & Hx' & Hskp' & Hfd').
  set (g1 := gz_error_res g Z_OK None q) in *.
  destruct (ghost_eq_wr s0 s1 (g_fd g) 0 Ed Ef) as [Er Efl].
  pose proof Hsk' as (_ & Em1 & _).
  assert (Hm1 : g_mode g1 = GZ_WRITE) by (rewrite Em1; exact Hm).
  pose proof (wcost_ge gfuel DK DK_pos FK FK_rng HB0 DW HB0_nn DW_ge k Hk) as [_ Hwc0].
  apply (HB g1 s1 mo1 Hm1).
  - split; [exact Ho'|]. apply (wa_h_ok dsinv dlive dbud HB0 DW s1 g1 C Hwa');
      [rewrite Hfd', Er; exact H0| rewrite Hfd', Efl, Hob'; lia| exact HW].
  - intros g0 E. injection E as <-. change (x_pos (g_x g1) + skp g1 + k <= POS_MAX). rewrite Hx', Hskp'. exact Hp.
  - intros g0 E. injection E as <-. rewrite Hx'. exact (Hlow g eq_refl).
  - rewrite Hfd'. exact (proj2 (wmove_same (g_fd g) s0 s1 Ed Ef p Hon)).
  - intros g0 E _. injection E as <-. rewrite Hfd', Efl, Hob'. exact (Hcap g eq_refl Hm).
  - exact (proj1 HH1).
  - rewrite Ag'. exact Hag0.
  - exact Ea'.
Qed.

Theorem uw_putc_w_ok : uw_putc_w dblocks iblocks (hd_dsinv dsinv dlive dbud) obound wcost strerror vsnprintf d_init2
  d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid.
Proof.
  unfold uw_putc_w, urow_eq_w, urow_w. intros c Y C g p s0 Hroom Hlow Hon Hcap Wh0 Hag0.
  assert (Hk : 0 <= 1) by lia.
  unfold gzputc, u_putc. cbn [gbind gret gzops]. rewrite <- (nw_alpha g Hag0).
  destruct (not_writing g) eqn:Enw.
  { apply ospecP_ret. intros s mo [-> _]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  pose proof (not_writing_mode_w g Enw) as Hm.
  apply ospecP_pointwise. intros s1 mo1 [-> Hown0]. cbv beta iota.
  (* zlib 1.4: gz_error(state, Z_OK, NULL) first ([row_lift_w]); the rest from the cleared handle *)
  apply (row_lift_w Y C g p s0 mo1 1 _ _ Hm Hk Hown0 Hroom Hlow Hon Hcap Wh0 Hag0).
  intros g1 s1 mo1' Hm1 Hown Hroom1 Hlow1 Hon1 Hcap1 Wh1 Hag1 Ea1.
  cbv beta zeta. rewrite <- Ea1. clear Ea1 Hown0 Enw.
  clear dependent g. clear dependent s0. clear mo1.
  rename g1 into g, s1 into s0, mo1' into mo1, Hm1 into Hm, Hroom1 into Hroom, Hlow1 into Hlow, Hon1 into Hon,
    Hcap1 into Hcap, Wh1 into Wh0, Hag1 into Hag0.
  destruct (row_pre dblocks iblocks gfuel dsinv dlive dbud FK HB0 DW Y C g p s0 mo1 1 Hm Hk Hroom
              ltac:(intros g0 E; injection E as <-; exact Hon) Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (hw_of_wc g s0 (proj1 Hwa) Wh0) as HH0.
  pose proof (wcost_ge gfuel DK DK_pos FK FK_rng HB0 DW HB0_nn DW_ge 1 Hk) as [Hwc Hwc0].
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g (proj1 (proj2 (proj1 Hwa)))) as Hsk.
  set (C1 := flen s0 (g_fd g) + obound g).
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_seek_w Y g s0 C1 (proj1 Hwa) ltac:(lia) (wa_ain31 gfuel dsinv dlive dbud g Hwa) H0
               ltac:(unfold C1; lia) ltac:(unfold C1; lia)).
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho]| exact HH0]. }
  intros [g1 r1]. apply ospecP_pointwise.
  intros s2 mo2 [[[(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1] [Hu1 Gu1]] HH1].
  cbn [fst snd] in *.
  pose proof (seek_wa gfuel dsinv dlive dbud g g1 Hwa Hp1 Hw1 Hain1 Hws1) as Hwa1.
  pose proof Hk1 as (_ & _ & Efd1 & _).
  pose proof (Gu1 Hag0) as Hag1.
  rewrite <- Hu1.
  destruct Hr1 as [Er1|Er1]; subst r1.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->].
      apply fin_row_w; [reflexivity| exact (proj1 HH1)| exact Hag1]. }
  change (0 =? -1) with false. cbv iota. cbv zeta.
  (* the slow path: gz_write of the byte *)
  assert (Hslow : ospecP ns (fun s mo => s = s2 /\ mo = mo2)
            (mbind (gz_write gops gfuel g1 [Z.land c 255] 1)
               (fun x => match x with (g2, put) => mret (Some g2, if put =? 1 then Z.land c 255 else -1) end))
            (fun r s _ => exists g2 put, r = (Some g2, if put =? 1 then Z.land c 255 else -1)
                                         /\ (alpha g2, put) = u_write dvalid (alpha g1) 1 /\ wh (Some g2) s
                                         /\ g_again g2 = 0)).
  { eapply ospecP_bind.
    { eapply ospecP_pre.
      - apply (cw_write_w Y g1 s2 (C1 + DW) [Z.land c 255] 1 Hw1 (wsrc_src g1 (proj1 (proj2 Hwa1)))
                 (proj1 (proj2 (proj2 Hwa1)))
                 ltac:(lia) ltac:(unfold zlen; cbn; lia) ltac:(lia) ltac:(rewrite Efd1; exact H02)
                 ltac:(rewrite Efd1; unfold C1 in *; lia) ltac:(unfold C1; lia)).
      - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH1]. }
    intros [g2 put]. cbv beta iota. apply ospecP_ret. intros s mo [[_ [Hu Gu]] HH2]. exists g2, put.
    split; [reflexivity|]. split; [exact Hu|]. split; [exact (proj1 HH2)| exact (Gu Hag1)]. }
  assert (Hslow' : ospecP ns (fun s mo => s = s2 /\ mo = mo2)
            (mbind (gz_write gops gfuel g1 [Z.land c 255] 1)
               (fun x => match x with (g2, put) => mret (Some g2, if put =? 1 then Z.land c 255 else -1) end))
            (fun r s _ => exists g', fst r = Some g'
               /\ snd r = snd (let '(a2, put) := u_write dvalid (alpha g1) 1 in
                               (a2, if put =? 1 then Z.land c 255 else -1))
               /\ (True -> alpha g' = fst (let '(a2, put) := u_write dvalid (alpha g1) 1 in
                                            (a2, if put =? 1 then Z.land c 255 else -1)))
               /\ wh (Some g') s /\ g_again g' = 0)).
  { eapply ospecP_post; [exact Hslow|]. intros r s mo (g2 & put & -> & Hu & W2 & A2). rewrite <- Hu.
    apply fin_row_w; [reflexivity| exact W2| exact A2]. }
  destruct (Z.eqb_spec (g_size g1) 0) as [Es1|Ns1]; cbn [negb].
  { exact Hslow'. }
  set (g3 := if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1).
  assert (Ha3 : alpha g3 = alpha g1) by (unfold g3; destruct (s_ain (g_strm g1) =? 0); reflexivity).
  assert (Ag3 : g_again g3 = g_again g1) by (unfold g3; destruct (s_ain (g_strm g1) =? 0); reflexivity).
  assert (L3 : hle (Some g1) (Some g3)) by (unfold g3; destruct (s_ain (g_strm g1) =? 0); hle_tac).
  destruct (in_off g3 + s_ain (g_strm g3) <? g_size g3); cbv iota.
  2:{ exact Hslow'. }
  (* the fast path: the byte at the end of the pending input *)
  apply ospecP_ret. intros s mo [-> ->]. apply fin_row_w.
  - rewrite (u_write_nz_w (alpha g1) 1 ltac:(lia) Ns1 (proj2 (Hse1 eq_refl))). cbn [Z.eqb Pos.eqb].
    change (alpha (set_pos (x_pos (g_x g3) + 1) (set_ain (s_ain (g_strm g3) + 1)
              (set_inb (lset1 (b_data (g_in g3)) (in_off g3 + s_ain (g_strm g3)) (Z.land c 255)) g3))))
      with (cs_pos (c_pos (alpha g3) + 1) (alpha g3)).
    rewrite Ha3. reflexivity.
  - wh_by HH1. apply (hle_trans _ (Some g3)); [exact L3| hle_tac].
  - change (g_again g3 = 0). rewrite Ag3. exact Hag1.
Qed.

Theorem uw_puts_w_ok : uw_puts_w dblocks iblocks (hd_dsinv dsinv dlive dbud) obound wcost strerror vsnprintf d_init2
  d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid.
Proof.
  unfold uw_puts_w, urow_eq_w, urow_w. intros str Y C g p s0 Hroom Hlow Hon Hcap Wh0 Hag0.
  assert (Hk : 0 <= zlen str) by (unfold zlen; lia).
  unfold gzputs, u_puts. cbn [gbind gret gzops]. rewrite <- (nw_alpha g Hag0).
  destruct (not_writing g) eqn:Enw.
  { apply ospecP_ret. intros s mo [-> _]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  pose proof (not_writing_mode_w g Enw) as Hm.
  apply ospecP_pointwise. intros s1 mo1 [-> Hown0]. cbv beta iota.
  apply (row_lift_w Y C g p s0 mo1 (zlen str) _ _ Hm Hk Hown0 Hroom Hlow Hon Hcap Wh0 Hag0).
  intros g1 s1 mo1' Hm1 Hown Hroom1 Hlow1 Hon1 Hcap1 Wh1 Hag1 Ea1.
  cbv beta zeta. rewrite <- Ea1. clear Ea1 Hown0 Enw.
  clear dependent g. clear dependent s0. clear mo1.
  rename g1 into g, s1 into s0, mo1' into mo1, Hm1 into Hm, Hroom1 into Hroom, Hlow1 into Hlow, Hon1 into Hon,
    Hcap1 into Hcap, Wh1 into Wh0, Hag1 into Hag0.
  destruct (row_pre dblocks iblocks gfuel dsinv dlive dbud FK HB0 DW Y C g p s0 mo1 (zlen str) Hm Hk Hroom
              ltac:(intros g0 E; injection E as <-; exact Hon) Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (hw_of_wc g s0 (proj1 Hwa) Wh0) as HH0.
  destruct (Z.gtb_spec (zlen str) INT_MAX) as [Hbig|Hsmall].
  - pose proof (wc_path g (proj1 Hwa)) as Hpl.
    eapply ospecP_bind.
    { eapply ospecP_pre;
        [apply ok_error_hla;
           [apply hle_refl| intros m Em; injection Em as <-; apply msg_fits; [exact Hpl| vm_compute; reflexivity]]|].
      intros s mo [-> ->]. exact HH0. }
    intros g'. apply ospecP_ret. intros s mo [[[A' _] Ag'] HH'].
    apply fin_row_w; [rewrite A'; reflexivity| exact (proj1 HH')| rewrite Ag'; exact Hag0].
  - pose proof (wcost_ge gfuel DK DK_pos FK FK_rng HB0 DW HB0_nn DW_ge (zlen str) Hk) as [Hwc Hwc0].
    pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
    eapply ospecP_bind.
    { eapply ospecP_pre.
      - apply (cw_write_w Y g s0 (flen s0 (g_fd g) + obound g + wcost (zlen str)) str (zlen str)
                 (proj1 Hwa) (wsrc_src g (proj1 (proj2 Hwa))) (proj1 (proj2 (proj2 Hwa)))
                 ltac:(unfold INT_MAX in Hsmall; lia) ltac:(lia) Hp H0 ltac:(lia) ltac:(lia)).
      - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho]| exact HH0]. }
    intros [g' put]. cbv beta iota. apply ospecP_ret. intros s mo [[_ [Hu Gu]] HH'].
    apply fin_row_w; [rewrite <- Hu; reflexivity| exact (proj1 HH')| exact (Gu Hag0)].
Qed.

Theorem uw_fwrite_w_ok : uw_fwrite_w dblocks iblocks (hd_dsinv dsinv dlive dbud) obound wcost strerror vsnprintf
  d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid.
Proof.
  unfold uw_fwrite_w, urow_eq_w, urow_w. intros buf sz n Hsz Hn Hb Hb31 Y C g p s0 Hroom Hlow Hon Hcap Wh0 Hag0.
  assert (Hk : 0 <= sz * n) by nia.
  unfold gzfwrite, u_fwrite. cbn [gbind gret gzops]. rewrite <- (nw_alpha g Hag0).
  destruct (not_writing g) eqn:Enw.
  { apply ospecP_ret. intros s mo [-> _]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  pose proof (not_writing_mode_w g Enw) as Hm.
  apply ospecP_pointwise. intros s1 mo1 [-> Hown0]. cbv beta iota.
  apply (row_lift_w Y C g p s0 mo1 (sz * n) _ _ Hm Hk Hown0 Hroom Hlow Hon Hcap Wh0 Hag0).
  intros g1 s1 mo1' Hm1 Hown Hroom1 Hlow1 Hon1 Hcap1 Wh1 Hag1 Ea1.
  cbv beta zeta. rewrite <- Ea1. clear Ea1 Hown0 Enw.
  clear dependent g. clear dependent s0. clear mo1.
  rename g1 into g, s1 into s0, mo1' into mo1, Hm1 into Hm, Hroom1 into Hroom, Hlow1 into Hlow, Hon1 into Hon,
    Hcap1 into Hcap, Wh1 into Wh0, Hag1 into Hag0.
  replace ((n * sz) mod 2 ^ 64) with (sz * n) by (rewrite Z.mod_small by lia; lia).
  replace (negb (sz =? 0) && negb (sz * n / sz =? n)) with false.
  2:{ destruct (Z.eqb_spec sz 0) as [E|E]; [reflexivity|].
      replace (sz * n / sz) with n by (rewrite Z.mul_comm, Z.div_mul by exact E; reflexivity).
      rewrite Z.eqb_refl. reflexivity. }
  cbv iota.
  destruct (Z.eqb_spec (sz * n) 0) as [E0|N0].
  { apply ospecP_ret. intros s mo [-> ->]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  destruct (row_pre dblocks iblocks gfuel dsinv dlive dbud FK HB0 DW Y C g p s0 mo1 (sz * n) Hm Hk Hroom
              ltac:(intros g0 E; injection E as <-; exact Hon) Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (hw_of_wc g s0 (proj1 Hwa) Wh0) as HH0.
  pose proof (wcost_ge gfuel DK DK_pos FK FK_rng HB0 DW HB0_nn DW_ge (sz * n) Hk) as [Hwc Hwc0].
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_write_w Y g s0 (flen s0 (g_fd g) + obound g + wcost (sz * n)) buf (sz * n)
               (proj1 Hwa) (wsrc_src g (proj1 (proj2 Hwa))) (proj1 (proj2 (proj2 Hwa))) ltac:(lia) Hb Hp H0
               ltac:(lia) ltac:(lia)).
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho]| exact HH0]. }
  intros [g' put]. cbv beta iota. apply ospecP_ret. intros s mo [[_ [Hu Gu]] HH'].
  apply fin_row_w; [rewrite <- Hu; reflexivity| exact (proj1 HH')| exact (Gu Hag0)].
Qed.

Theorem uw_flush_w_ok : uw_flush_w dblocks iblocks (hd_dsinv dsinv dlive dbud) obound wcost strerror vsnprintf
  d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid.
Proof.
  unfold uw_flush_w, urow_eq_w, urow_w. intros fl Y C g p s0 Hroom Hlow Hon Hcap Wh0 Hag0.
  assert (Hk : 0 <= 0) by lia.
  unfold gzflush, u_flush. cbn [gbind gret gzops]. rewrite <- (nw_alpha g Hag0).
  destruct (not_writing g) eqn:Enw.
  { apply ospecP_ret. intros s mo [-> _]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  pose proof (not_writing_mode_w g Enw) as Hm.
  apply ospecP_pointwise. intros s1 mo1 [-> Hown0]. cbv beta iota.
  apply (row_lift_w Y C g p s0 mo1 0 _ _ Hm Hk Hown0 Hroom Hlow Hon Hcap Wh0 Hag0).
  intros g1 s1 mo1' Hm1 Hown Hroom1 Hlow1 Hon1 Hcap1 Wh1 Hag1 Ea1.
  cbv beta zeta. rewrite <- Ea1. clear Ea1 Hown0 Enw.
  clear dependent g. clear dependent s0. clear mo1.
  rename g1 into g, s1 into s0, mo1' into mo1, Hm1 into Hm, Hroom1 into Hroom, Hlow1 into Hlow, Hon1 into Hon,
    Hcap1 into Hcap, Wh1 into Wh0, Hag1 into Hag0.
  destruct ((fl <? 0) || (fl >? Z_FINISH)) eqn:Efl.
  { apply ospecP_ret. intros s mo [-> ->]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  assert (Hfl : 0 <= fl <= Z_FINISH)
    by (apply orb_false_iff in Efl as [E1 E2]; rewrite Z.gtb_ltb in E2; apply Z.ltb_ge in E1, E2; lia).
  destruct (row_pre dblocks iblocks gfuel dsinv dlive dbud FK HB0 DW Y C g p s0 mo1 0 Hm Hk Hroom
              ltac:(intros g0 E; injection E as <-; exact Hon) Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (hw_of_wc g s0 (proj1 Hwa) Wh0) as HH0.
  (* zlib 1.4: wcost carries a Z_FINISH's reserve ([rsv]: 3 * HB0) *)
  assert (Hw0 : wcost 0 = 9 * FK + 3 * HB0) by (unfold MWCompTop.wcost; lia).
  assert (Hrs : 0 <= rsv HB0 fl <= 3 * HB0) by (unfold rsv; destruct (fl =? Z_FINISH); lia).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g (proj1 (proj2 (proj1 Hwa)))) as Hsk.
  pose proof (fcost_rng FK FK_rng fl) as Hfc.
  set (C1 := flen s0 (g_fd g) + obound g).
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_seek_w Y g s0 C1 (proj1 Hwa) ltac:(lia) (wa_ain31 gfuel dsinv dlive dbud g Hwa) H0
               ltac:(unfold C1; lia) ltac:(unfold C1; lia)).
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho]| exact HH0]. }
  intros [g1 r1]. apply ospecP_pointwise.
  intros s2 mo2 [[[(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1] [Hu1 Gu1]] HH1].
  cbn [fst snd] in *.
  pose proof (seek_wa gfuel dsinv dlive dbud g g1 Hwa Hp1 Hw1 Hain1 Hws1) as Hwa1.
  pose proof Hk1 as (_ & _ & Efd1 & _).
  pose proof (Gu1 Hag0) as Hag1.
  rewrite <- Hu1.
  destruct Hr1 as [Er1|Er1]; subst r1.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->].
      apply fin_row_w; [reflexivity| exact (proj1 HH1)| exact Hag1]. }
  change (0 =? -1) with false. cbv iota.
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_comp_w Y g1 s2 (C1 + 9 * FK + 3 * HB0) fl Hw1 ltac:(unfold Z_FINISH, Z_BLOCK in *; lia)
               (wa_ain31 gfuel dsinv dlive dbud g1 Hwa1)).
      + rewrite Efd1. exact H02.
      + rewrite Efd1. lia.
      + unfold C1. lia.
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH1]. }
  intros [g2 r2]. cbv beta iota. apply ospecP_ret. intros s mo [[_ [Hu Gu]] HH2].
  apply fin_row_w; [rewrite <- Hu; reflexivity| exact (proj1 HH2)| exact (Gu Hag1)].
Qed.

Theorem uw_setparams_w_ok : uw_setparams_w dblocks iblocks (hd_dsinv dsinv dlive dbud) obound wcost strerror vsnprintf
  d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid.
Proof.
  unfold uw_setparams_w, urow_eq_w, urow_w. intros lv st Hlv Hst Y C g p s0 Hroom Hlow Hon Hcap Wh0 Hag0.
  assert (Hk : 0 <= 0) by lia.
  unfold gzsetparams, u_setparams. cbn [gbind gret gunr gd_params gzops].
  rewrite <- (nw_alpha g Hag0). change (c_direct (alpha g)) with (g_direct g).
  destruct (not_writing g || negb (g_direct g =? 0)) eqn:Enw.
  { apply ospecP_ret. intros s mo [-> _]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  apply orb_false_iff in Enw as [Enw Ed]. apply negb_false_iff, Z.eqb_eq in Ed.
  pose proof (not_writing_mode_w g Enw) as Hm.
  apply ospecP_pointwise. intros s1 mo1 [-> Hown0]. cbv beta iota.
  apply (row_lift_w Y C g p s0 mo1 0 _ _ Hm Hk Hown0 Hroom Hlow Hon Hcap Wh0 Hag0).
  intros g1 s1 mo1' Hm1 Hown Hroom1 Hlow1 Hon1 Hcap1 Wh1 Hag1 Ea1.
  cbv beta zeta. rewrite <- Ea1. clear Ea1 Hown0 Enw Ed.
  clear dependent g. clear dependent s0. clear mo1.
  rename g1 into g, s1 into s0, mo1' into mo1, Hm1 into Hm, Hroom1 into Hroom, Hlow1 into Hlow, Hon1 into Hon,
    Hcap1 into Hcap, Wh1 into Wh0, Hag1 into Hag0.
  change (c_level (alpha g)) with (g_level g). change (c_strategy (alpha g)) with (g_strategy g).
  destruct ((lv =? g_level g) && (st =? g_strategy g)) eqn:Eq.
  { apply ospecP_ret. intros s mo [-> ->]. apply fin_row_w; [reflexivity| exact Wh0| exact Hag0]. }
  destruct (row_pre dblocks iblocks gfuel dsinv dlive dbud FK HB0 DW Y C g p s0 mo1 0 Hm Hk Hroom
              ltac:(intros g0 E; injection E as <-; exact Hon) Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (hw_of_wc g s0 (proj1 Hwa) Wh0) as HH0.
  pose proof (wcost_ge gfuel DK DK_pos FK FK_rng HB0 DW HB0_nn DW_ge 0 Hk) as [Hwc Hwc0].
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g (proj1 (proj2 (proj1 Hwa)))) as Hsk.
  set (C1 := flen s0 (g_fd g) + obound g).
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_seek_w Y g s0 C1 (proj1 Hwa) ltac:(lia) (wa_ain31 gfuel dsinv dlive dbud g Hwa) H0
               ltac:(unfold C1; lia) ltac:(unfold C1; lia)).
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho]| exact HH0]. }
  intros [g1 r1]. apply ospecP_pointwise.
  intros s2 mo2 [[[(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1] [Hu1 Gu1]] HH1].
  cbn [fst snd] in *.
  pose proof (seek_wa gfuel dsinv dlive dbud g g1 Hwa Hp1 Hw1 Hain1 Hws1) as Hwa1.
  pose proof Hk1 as (_ & _ & Efd1 & _).
  pose proof (Gu1 Hag0) as Hag1.
  rewrite <- Hu1.
  destruct Hr1 as [Er1|Er1]; subst r1.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->].
      apply fin_row_w; [reflexivity| exact (proj1 HH1)| exact Hag1]. }
  change (0 =? -1) with false. cbv iota.
  eapply ospecP_bind with (Q1 := fun p s _ => (snd p = 0 /\ alpha (fst p) = alpha g1 /\ ag g1 (fst p))
                                               /\ hw (Some (fst p)) s).
  { destruct (Z.eqb_spec (g_size g1) 0) as [Es1|Ns1]; cbn [negb].
    - apply ospecP_ret. intros s mo [-> ->].
      split; [split; [reflexivity| split; [reflexivity| apply ag_refl]]| exact HH1].
    - eapply ospecP_bind with (Q1 := fun p s _ => (snd p = 0 /\ alpha (fst p) = alpha g1 /\ ag g1 (fst p))
                                                   /\ hw (Some (fst p)) s).
      { destruct (Z.eqb_spec (s_ain (g_strm g1)) 0) as [Ea|Na]; cbn [negb].
        - apply ospecP_ret. intros s mo [-> ->].
          split; [split; [reflexivity| split; [reflexivity| apply ag_refl]]| exact HH1].
        - eapply ospecP_conseq.
          { apply (cw_comp_w Y g1 s2 C1 Z_BLOCK Hw1 ltac:(unfold Z_BLOCK; lia) (wa_ain31 gfuel dsinv dlive dbud g1 Hwa1)).
            - rewrite Efd1. exact H02.
            - rewrite Efd1. change (fcost FK Z_BLOCK) with 0. change (rsv HB0 Z_BLOCK) with 0. lia.
            - unfold C1. lia. }
          + intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH1].
          + intros [ga ra] s mo [[_ [Hu Gu]] HHa]. split; [| exact HHa].
            unfold u_comp, u_init0 in Hu. change (c_size (alpha g1)) with (g_size g1) in Hu.
            rewrite (proj2 (Z.eqb_neq _ _) Ns1) in Hu.
            pose proof (f_equal fst Hu) as E1. pose proof (f_equal snd Hu) as E2. cbn [fst snd] in *.
            split; [exact E2| split; [exact E1| exact Gu]]. }
      intros [ga ra]. apply ospecP_pointwise. intros s3 mo3 [[Era [Eaa Gaa]] HHa].
      cbn [fst snd] in Era, Eaa, Gaa. subst ra.
      change (0 =? -1) with false. cbv iota.
      destruct (s_z (g_strm ga)) as [|d|i] eqn:Ez; [apply ospecP_unr| |apply ospecP_unr].
      destruct (d_params d (s_aout (g_strm ga)) lv st) as [[d' outb] rc] eqn:Ep. cbv beta iota zeta.
      apply ospecP_ret. intros s mo [-> ->].
      split; [split; [reflexivity| split; [cbn [fst]; rewrite <- Eaa; reflexivity| exact Gaa]]|].
      apply (hw_hle (Some ga) (Some (out_put outb (set_z (ZDef d') ga))) s3 s3); [| reflexivity| exact HHa].
      apply (hle_trans _ (Some (set_z (ZDef d') ga))); [| hle_tac].
      apply (hle_set_z ga d d' Ez). pose proof (DPAR_BLK d (s_aout (g_strm ga)) lv st) as K. rewrite Ep in K. exact K. }
  intros [g2 r2]. apply ospecP_pointwise. intros s4 mo4 [[Er2 [Ea2 Ga2]] HH2].
  cbn [fst snd] in Er2, Ea2, Ga2. subst r2.
  change (0 =? -1) with false. cbv iota.
  apply ospecP_ret. intros s mo [-> ->]. apply fin_row_w.
  - change (alpha (set_strategy st (set_level lv g2))) with (cs_strategy st (cs_level lv (alpha g2))).
    rewrite Ea2. reflexivity.
  - wh_by HH2. hle_tac.
  - exact (Ga2 Hag1).
Qed.

Theorem uw_printf_w_ok : uw_printf_w dblocks iblocks (hd_dsinv dsinv dlive dbud) obound wcost strerror vsnprintf
  d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid.
Proof.
  unfold uw_printf_w, urow_w. intros fmt args Hv Y C g p s0 Hroom Hlow Hon Hcap Wh0 Hag0.
  assert (Hk : 0 <= 80) by lia.
  unfold gzprintf, gzvprintf, u_printf. cbn [gbind gret gvsnprintf gzops].
  rewrite <- (nw_alpha g Hag0).
  destruct (not_writing g) eqn:Enw.
  { apply ospecP_ret. intros s mo [-> _]. exists g. split; [reflexivity|]. split; [exact I|].
    split; [intros _; reflexivity|]. split; [exact Wh0| exact Hag0]. }
  pose proof (not_writing_mode_w g Enw) as Hm.
  apply ospecP_pointwise. intros s1 mo1 [-> Hown0]. cbv beta iota.
  apply (row_lift_w Y C g p s0 mo1 80 _ _ Hm Hk Hown0 Hroom Hlow Hon Hcap Wh0 Hag0).
  intros g1 s1 mo1' Hm1 Hown Hroom1 Hlow1 Hon1 Hcap1 Wh1 Hag1 Ea1.
  assert (Herr : g_err g1 = Z_OK) by (change (c_err (alpha g1) = Z_OK); rewrite Ea1; reflexivity).
  cbv beta zeta. rewrite <- Ea1. clear Ea1 Hown0 Enw.
  clear dependent g. clear dependent s0. clear mo1.
  rename g1 into g, s1 into s0, mo1' into mo0, Hm1 into Hm, Hroom1 into Hroom, Hlow1 into Hlow, Hon1 into Hon,
    Hcap1 into Hcap, Wh1 into Wh0, Hag1 into Hag0.
  destruct (row_pre dblocks iblocks gfuel dsinv dlive dbud FK HB0 DW Y C g p s0 mo0 80 Hm Hk Hroom
              ltac:(intros g0 E; injection E as <-; exact Hon) Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (hw_of_wc g s0 (proj1 Hwa) Wh0) as HH0.
  pose proof Hwa as (Hw & Hso & Hro & Hxp0 & Hfl).
  pose proof Hw as (_ & Hok & Hfr & _).
  pose proof (wcost_ge gfuel DK DK_pos FK FK_rng HB0 DW HB0_nn DW_ge 80 Hk) as [Hwc Hwc0].
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g Hok) as Hsk.
  set (C1 := flen s0 (g_fd g) + obound g).
  (* gz_init on a fresh handle *)
  eapply ospecP_bind.
  { eapply ospecP_pre; [apply (cw_init_step_w Y g s0 Hw H0)|].
    intros s mo [-> ->]. split; [split; [reflexivity | exact Ho]| exact HH0]. }
  intros [g0 r0]. apply ospecP_pointwise.
  intros s1 mo1 [[(Ho1 & Hw0 & Hk0 & Hob0 & H01 & Hl1 & Hr0 & Hs0 & Ha0 & Hsi0 & Hm0) [Hu0 Gu0]] HH1].
  cbn [fst snd] in *.
  pose proof Hk0 as (_ & _ & Efd0 & _ & _ & _ & _ & _ & Esk0 & Ese0 & Ep0 & Esz0).
  assert (Hskp0 : skp g0 = skp g) by (unfold skp; rewrite Esk0, Ese0; reflexivity).
  pose proof (Gu0 Hag0) as Hag0'.
  rewrite <- Hu0.
  destruct Hr0 as [Er|Er]; subst r0.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->].
      exists g0. split; [reflexivity|]. split; [exact I|]. split; [intros _; reflexivity|].
      split; [exact (proj1 HH1)| exact Hag0']. }
  change (0 =? -1) with false. cbv iota.
  pose proof (u_init0_err (alpha g) (alpha g0) 0 (eq_sym Hu0) ltac:(lia)) as Herr0.
  destruct (Hs0 eq_refl) as [Hsz0 Ea0].
  destruct (room_src_keep g g0 Hfr (wsrc_src g Hso) Hro Hsi0 Ea0 Esz0) as [Hso0 Hro0].
  assert (Hflat0 : s_ain (g_strm g0) <> 0 -> in_off g0 = 0).
  { intros N. unfold in_off. rewrite Hsi0. change (in_off g = 0). apply Hfl. rewrite <- Ea0. exact N. }
  assert (Hwa0 : wa_ok dsinv dlive dbud g0)
    by (split; [exact Hw0|]; split; [exact (wsrc_eq g g0 Hsi0 Hso)|]; split; [exact Hro0|];
        split; [lia | exact Hflat0]).
  (* the pending seek *)
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_seek_w Y g0 s1 C1 Hw0 ltac:(rewrite Ep0, Hskp0; lia) (wa_ain31 gfuel dsinv dlive dbud g0 Hwa0)).
      + rewrite Efd0. exact H01.
      + rewrite Efd0, Hl1. unfold C1. lia.
      + unfold C1. lia.
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho1]| exact HH1]. }
  intros [g1 r1]. apply ospecP_pointwise.
  intros s2 mo2 [[[(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1] [Hu1 Gu1]] HH2].
  cbn [fst snd] in *.
  rewrite Efd0 in H02, HC2, Hm1.
  pose proof (seek_wa gfuel dsinv dlive dbud g0 g1 Hwa0 Hp1 Hw1 Hain1 Hws1) as Hwa1.
  pose proof Hk1 as (_ & _ & Efd1 & _ & _ & _ & _ & _ & Esz1).
  rewrite Efd0 in Efd1. pose proof (skp_nn gfuel g1 (proj1 (proj2 Hw1))) as Hsk1.
  pose proof (Gu1 Hag0') as Hag1.
  rewrite <- Hu1.
  destruct Hr1 as [Er1|Er1]; subst r1.
  2:{ change (-1 =? -1) with true. cbv iota. apply ospecP_ret. intros s mo [-> ->].
      exists g1. split; [reflexivity|]. split; [exact I|]. split; [intros _; reflexivity|].
      split; [exact (proj1 HH2)| exact Hag1]. }
  change (0 =? -1) with false. cbv iota.
  pose proof (u_seekp_err (alpha g0) (alpha g1) 0 (eq_sym Hu1) ltac:(lia)) as Herr1.
  assert (Herr1' : g_err g1 = Z_OK) by (change (c_err (alpha g1) = Z_OK); rewrite Herr1, Herr0; exact Herr).
  assert (Hsz1 : g_size g1 <> 0) by (rewrite (Esz1 Hsz0); exact Hsz0).
  assert (Hflat1 : s_ain (g_strm g1) <> 0 -> in_off g1 = 0)
    by (intros N; destruct Hain1 as [E|E]; [exfalso; exact (N E) | subst g1; exact (Hflat0 N)]).
  (* zlib 1.4: gz_vacate before formatting *)
  eapply ospecP_bind.
  { eapply ospecP_pre;
      [apply (cw_vacate_w Y g1 s2 C1 Hw1 Hsz1 (proj1 (proj2 Hwa1)) (wa_ain31 gfuel dsinv dlive dbud g1 Hwa1)
                ltac:(rewrite Efd1; exact H02) ltac:(rewrite Efd1; unfold C1 in *; lia) ltac:(unfold C1; lia))|].
    intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH2]. }
  intros [gv vr]. apply ospecP_pointwise.
  intros s3 mo3 [[(Ho3 & Hwv & Hkv & H03 & HC3 & Evr & Hwsv & Hbv & Hpv & Hszv & Hmv & Hflv) [Eav Gv]] HHv].
  cbn [fst snd] in *. subst vr. rewrite Efd1 in H03, HC3, Hmv.
  pose proof (Gv Hag1) as Hagv.
  assert (Herrv : g_err gv = Z_OK) by (change (c_err (alpha gv) = Z_OK); rewrite Eav; exact Herr1').
  pose proof Hkv as (_ & _ & Efdv & _).
  assert (Hszv0 : g_size gv <> 0) by (rewrite Hszv; exact Hsz1).
  assert (Hrov : room_ok gv) by (intros _ _; rewrite Hszv; exact Hbv).
  assert (Hflatv : s_ain (g_strm gv) <> 0 -> in_off gv = 0) by exact (Hflv Hflat1).
  rewrite andb_false_r. cbn [andb]. rewrite Herrv. change (negb (Z_OK =? Z_OK)) with false. cbn [andb]. cbv iota.
  (* next_in back at [in] when nothing is pending *)
  destruct (wc_wbuf_src dblocks iblocks gfuel dsinv dlive dbud HB0 DW gv Hwv Hszv0 (wsrc_src gv Hwsv) Hrov)
    as (Hw2 & Hob2 & Hb2 & Hk2 & Hp2 & Ha2 & Hs2 & Hsrc2 & Hhave & _).
  set (g2 := if s_ain (g_strm gv) =? 0 then set_src (SrcIn 0) gv else gv) in *.
  assert (L2 : hle (Some gv) (Some g2)) by (unfold g2; destruct (s_ain (g_strm gv) =? 0); hle_tac).
  assert (Eal2 : alpha g2 = alpha g1) by (unfold g2; destruct (s_ain (g_strm gv) =? 0); exact Eav).
  assert (Ag2 : g_again g2 = 0) by (unfold g2; destruct (s_ain (g_strm gv) =? 0); exact Hagv).
  assert (Eo2 : in_off g2 = 0)
    by (unfold g2; destruct (Z.eqb_spec (s_ain (g_strm gv)) 0) as [E|N]; [reflexivity | exact (Hflatv N)]).
  assert (Hsz2 : g_size g2 <> 0) by (rewrite Hs2; exact Hszv0).
  pose proof (wc_inlen gfuel dsinv dlive dbud g2 Hw2 Hsz2) as (Hl0 & Hsz31 & Ha2nn & Hoff2).
  change (c_size (alpha g1)) with (g_size g1). rewrite <- Hszv, <- Hs2. cbv zeta.
  destruct (vsnprintf fmt args) as [out|] eqn:Ev; cbv beta iota.
  2:{ (* vsnprintf failed: nothing kept *)
      change (-1 <? 0) with true. rewrite !orb_true_r, !orb_true_l. cbv iota.
      apply ospecP_ret. intros s mo [-> ->]. eexists. split; [reflexivity|]. split; [exact I|].
      split; [intros _; unfold set_inb; change (alpha (set_in _ g2)) with (alpha g2); exact Eal2|].
      split; [wh_by HHv; apply (hle_trans _ (Some g2)); [exact L2| hle_tac]| exact Ag2]. }
  pose proof (Hv out eq_refl) as Hv80.
  destruct ((zlen out =? 0) || (zlen out <? 0) || (zlen out >=? g_size g2)) eqn:Et.
  { (* an empty, failed or truncated text: nothing kept *)
    cbn [orb]. apply ospecP_ret. intros s mo [-> ->]. eexists. split; [reflexivity|]. split; [exact I|].
    split; [intros _; unfold set_inb; change (alpha (set_in _ g2)) with (alpha g2); exact Eal2|].
    split; [wh_by HHv; apply (hle_trans _ (Some g2)); [exact L2| hle_tac]| exact Ag2]. }
  apply orb_false_iff in Et as [Et Eg]. apply orb_false_iff in Et as [Ez El].
  apply Z.eqb_neq in Ez. apply Z.ltb_ge in El. rewrite Z.geb_leb in Eg. apply Z.leb_gt in Eg.
  assert (Hnx : 0 <= in_off g2 + s_ain (g_strm g2) <= g_size g2) by (rewrite Hs2; lia).
  rewrite (printf_last (b_data (g_in g2)) out (in_off g2 + s_ain (g_strm g2)) (g_size g2) ltac:(lia) ltac:(lia)
             ltac:(lia) ltac:(lia)).
  change (negb (0 =? 0)) with false. cbn [orb].
  match goal with |- context [set_inb ?ib g2] => set (inb2 := ib) in * end.
  assert (Hl2 : zlen inb2 = zlen (b_data (g_in g2))) by (unfold inb2; apply printf_inb2_len; lia).
  destruct (wc_inb dblocks iblocks gfuel dsinv dlive dbud HB0 DW g2 inb2 Hw2 Hl2)
    as (Hw3 & Hob3 & Hb3 & Hk3 & Hp3 & Ha3 & Hs3 & Hsr3).
  set (g3 := set_inb inb2 g2) in *.
  assert (L3 : hle (Some gv) (Some g3)) by (apply (hle_trans _ (Some g2)); [exact L2| unfold g3; hle_tac]).
  assert (Eal3 : alpha g3 = alpha g1) by exact Eal2.
  assert (Eo3 : in_off g3 = 0) by exact Eo2.
  assert (Hsrc3 : exists off, s_src (g_strm g3) = SrcIn off) by (rewrite Hsr3; exact Hsrc2).
  assert (Hdl : DW * zlen out <= DW * 80) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (Hwnt : g_size g2 <= 32256).
  { pose proof Hw2 as (_ & Hok2 & _ & _ & _ & _ & _ & _ & Hsw2). destruct Hok2 as (_ & _ & _ & _ & _ & _ & O7 & _).
    destruct Hsw2 as [E|E]; lia. }
  (* the text kept: then gz_vacate again *)
  destruct (wc_addin2 dblocks iblocks gfuel dsinv dlive dbud DK DK_pos HB0 DW HB0_nn DW_ge g3 (zlen out)
              (s_ain (g_strm g3) + zlen out) Hw3 ltac:(rewrite Hs3; exact Hsz2) Hsrc3
              ltac:(rewrite Eo3, Hs3, Ha3; lia) ltac:(lia) ltac:(lia) ltac:(rewrite Hp3, Hp2; lia))
    as (Hw4 & Hob4 & Hb4 & Hk4 & Hp4 & Ha4 & Hs4).
  set (g4 := set_pos (x_pos (g_x g3) + zlen out) (set_ain (s_ain (g_strm g3) + zlen out) g3)) in *.
  assert (Efd4 : g_fd g4 = g_fd g)
    by (destruct Hk4 as (_ & _ & A & _); destruct Hk3 as (_ & _ & B & _); destruct Hk2 as (_ & _ & D & _);
        rewrite A, B, D, Efdv, Efd1; reflexivity).
  rewrite Z.mul_add_distr_l in Hob4.
  set (C3 := flen s3 (g_fd g) + obound gv + DW * zlen out).
  assert (Ea4 : alpha g4 = cs_pos (c_pos (alpha g1) + zlen out) (alpha g1)).
  { change (alpha g4) with (cs_pos (c_pos (alpha g3) + zlen out) (alpha g3)). rewrite Eal3. reflexivity. }
  assert (L4 : hle (Some gv) (Some g4)) by (apply (hle_trans _ (Some g3)); [exact L3| unfold g4; hle_tac]).
  eapply ospecP_bind.
  { eapply ospecP_pre;
      [apply (cw_vacate_w Y g4 s3 C3 Hw4 ltac:(rewrite Hs4, Hs3; exact Hsz2) ltac:(exact Hsrc3)
                ltac:(rewrite Ha4, Ha3; lia) ltac:(rewrite Efd4; exact H03)
                ltac:(rewrite Efd4; unfold C3; lia) ltac:(unfold C3, C1 in *; lia))|].
    intros s mo [-> ->]. split; [split; [reflexivity|]; rewrite Hb4, Hb3, Hb2; exact Ho3|].
    exact (hw_hle (Some gv) (Some g4) s3 s3 L4 eq_refl HHv). }
  intros [g5 vr5]. apply ospecP_pointwise.
  intros s5 mo5 [[(Ho5 & Hw5 & Hk5 & H05 & HC5 & Evr5 & _) [Ea5 G5]] HH5]. cbn [fst snd] in *.
  subst vr5. cbv beta iota.
  destruct (negb (g_err g5 =? Z_OK) && (g_again g5 =? 0)); apply ospecP_ret; intros s mo [-> ->];
    (eexists; split; [reflexivity|]; split; [exact I|];
     split; [intros _; rewrite Ea5; exact Ea4|];
     split; [exact (proj1 HH5)| apply G5; exact Ag2]).
Qed.

(* ------------------------------------------------------------------------- *)
(* gzclose_w's progress from the warm heap (PROG_G's UC_CLOSE_W) *)
(* ------------------------------------------------------------------------- *)

(** gzclose_w: its pending seek and its Z_FINISH flush ([cw_seek_w], [cw_comp_w], as gzflush's row), then
    deflateEnd, the buffers and the tail from the warm heap at the handle the flush returns (GzM/MUniqCW's
    [prog_wbuf_tail], given deflateEnd's [u_dend_w]).  zlib 1.4: the flush's Z_FINISH takes
    the reserve [rsv] (3 * HB0) and no flush markers, so the room premise is [3 * HB0] (1.3.1: [9 * FK]). *)
Lemma prog_gzclose_w_w : u_dend_w dblocks d_end ns -> forall Y (g : G) s0,
  g_mode g = GZ_WRITE -> wa_ok dsinv dlive dbud g -> wr_roomb s0 (g_fd g) 0 = true ->
  x_pos (g_x g) + skp g <= POS_MAX -> flen s0 (g_fd g) + obound g + 3 * HB0 < WFILE_MAX ->
  prog ns (DPREW g s0 Y) (gzclose_w gops gfuel (Some g)).
Proof.
  intros UD Y g s0 Hm Hwa H0 Hpos Hcap.
  unfold gzclose_w. cbn [gbind gret gzops]. rewrite Hm, Z.eqb_refl. cbn [negb].
  apply (ospecP_prog ns _ _ (fun _ _ _ => True)).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g (proj1 (proj2 (proj1 Hwa)))) as Hsk.
  set (C1 := flen s0 (g_fd g) + obound g).
  eapply ospecP_bind.
  { apply (cw_seek_w Y g s0 C1 (proj1 Hwa) ltac:(lia) (wa_ain31 gfuel dsinv dlive dbud g Hwa) H0
             ltac:(unfold C1; lia) ltac:(unfold C1; lia)). }
  intros [g1 r1]. apply ospecP_pointwise.
  intros s2 mo2 [[[(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1] Hu1] HH1].
  cbn [fst snd] in *.
  pose proof (seek_wa gfuel dsinv dlive dbud g g1 Hwa Hp1 Hw1 Hain1 Hws1) as Hwa1.
  pose proof Hk1 as (_ & _ & Efd1 & _).
  cbv zeta.
  eapply ospecP_bind.
  { eapply ospecP_pre.
    - apply (cw_comp_w Y g1 s2 (C1 + 3 * HB0) Z_FINISH Hw1 ltac:(unfold Z_FINISH, Z_BLOCK in *; lia)
               (wa_ain31 gfuel dsinv dlive dbud g1 Hwa1)).
      + rewrite Efd1. exact H02.
      + rewrite Efd1. change (fcost FK Z_FINISH) with 0. change (rsv HB0 Z_FINISH) with (3 * HB0). lia.
      + unfold C1. lia.
    - intros s mo [-> ->]. split; [split; [reflexivity | exact Ho2]| exact HH1]. }
  intros [g2 r2]. apply ospecP_pointwise. intros s3 mo3 [_ HH2]. cbn [fst snd] in HH2. cbv zeta.
  apply ospecP_of; [apply ospec_true|]. intros s mo [-> _].
  refine (prog_wbuf_tail dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
            i_reset i_end ns UD g2 s3 _ (proj1 HH2) _ s3 mo eq_refl).
  intros g3 rc s' mo' _. exact I.
Qed.

End TrackW.
