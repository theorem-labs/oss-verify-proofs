(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzM Require Import MOwn.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The write room                                                            *)
(* ------------------------------------------------------------------------- *)

Section Room.
Context {CE__ : Ceiling}.

(** A write fd with room for [n] bytes is a write fd, and has room for fewer. *)
Lemma wr_roomb_wfd : forall s fd n, wr_roomb s fd n = true -> is_wfd s fd = true.
Proof.
  intros s fd n H. unfold wr_roomb, is_wfd in *.
  destruct (gfd s fd) as [e|]; [| discriminate].
  destruct e as [ch|p off|p off|p off|p off| |sk|pi pw|rd wr| |si ss st|ctx|fam|ai af]; try discriminate; reflexivity.
Qed.

Lemma wr_roomb_mono : forall s fd n k, wr_roomb s fd n = true -> k <= n -> wr_roomb s fd k = true.
Proof.
  intros s fd n k H Hk. unfold wr_roomb in *.
  destruct (gfd s fd) as [e|]; [| discriminate].
  destruct e as [ch|p off|p off|p off|p off| |sk|pi pw|rd wr| |si ss st|ctx|fam|ai af]; try discriminate;
    (destruct (fs_lookup (gs_fs s) p) as [data|]; [| discriminate]);
    apply andb_true_iff in H as [H Ho]; apply andb_true_iff in H as [H1 H2]; apply Z.ltb_lt in H2;
    (apply andb_true_iff; split; [apply andb_true_iff; split; [exact H1| apply Z.ltb_lt; lia]| exact Ho]).
Qed.

(** A write of [bs] spends [length bs] of the room ([GzGhost.ghost_keep_write]'s computation, with room left). *)
Lemma wr_roomb_write : forall fd bs s n, wr_roomb s fd n = true -> Z.of_nat (length bs) <= n ->
  wr_roomb (write_ghost fd bs s) fd (n - Z.of_nat (length bs)) = true.
Proof.
  intros fd bs s n G Hn. unfold write_ghost. change (fd_lookup (gs_fds s) (wz fd)) with (gfd s fd).
  unfold wr_roomb in G.
  destruct (gfd s fd) as [e|] eqn:Ee; [| discriminate].
  destruct e as [ch|p off|p off|p off|p off| |sk|pi pw|rd wr| |si ss st|ctx|fam|ai af]; try discriminate;
    (destruct (fs_lookup (gs_fs s) p) as [data|] eqn:Efs; [| discriminate]);
    apply andb_true_iff in G as [G Go]; apply andb_true_iff in G as [Goff Gn];
    apply Z.ltb_lt in Gn; [apply Z.eqb_eq in Goff| apply Z.leb_le in Goff].
  all: unfold only_fd in Go.
  all: unfold wr_roomb, gfd, only_fd; cbn [set_ghost gs_fs gs_fds];
    rewrite fd_lookup_insert, bv_eqb_refl64, remove_insert_same; cbn beta iota;
    rewrite fs_lookup_set, path_eqb_refl; cbn beta iota; rewrite Go, andb_true_r; unfold WFILE_MAX in *.
  - rewrite file_write_end by (unfold word_to_nat; rewrite Goff; apply Nat2Z.id).
    rewrite length_app, unsigned_add_len by lia. rewrite Goff.
    apply andb_true_iff. split; [apply Z.eqb_eq; lia| apply Z.ltb_lt; lia].
  - rewrite file_write_end by (apply word_to_nat_len; lia). rewrite length_app.
    apply andb_true_iff. split.
    + apply Z.leb_le. unfold append_new_pos. destruct bs as [|b bs'].
      * cbn [length]. lia.
      * rewrite bv_add_unsigned. unfold len_word. rewrite !unsigned_lit by lia.
        rewrite bv_wrap_small by (unfold bv_modulus; lia). lia.
    + apply Z.ltb_lt. lia.
Qed.

(** The same for the model's write ([GzSt.g_sys_write] writes [bytes_of bs]). *)
Lemma wr_roomb_write_z : forall fd bs s n, wr_roomb s fd n = true -> zlen bs <= n ->
  wr_roomb (write_ghost fd (bytes_of bs) s) fd (n - zlen bs) = true.
Proof.
  intros fd bs s n G Hn.
  assert (L : Z.of_nat (length (bytes_of bs)) = zlen bs) by (unfold bytes_of, zlen; rewrite length_map; reflexivity).
  rewrite <- L. apply wr_roomb_write; [exact G| lia].
Qed.

(** The length of the file a write fd writes (0 for any other fd). *)
Definition flen (s : GSt) (fd : Z) : Z :=
  match gfd s fd with
  | Some (FdFileW p _) | Some (FdFileA p _) =>
      match fs_lookup (gs_fs s) p with Some data => Z.of_nat (length data) | None => 0 end
  | _ => 0
  end.

(** A proper write fd whose file leaves room under [WFILE_MAX]. *)
Lemma wr_roomb_flen : forall s fd k, wr_roomb s fd 0 = true -> flen s fd + k < WFILE_MAX -> wr_roomb s fd k = true.
Proof.
  intros s fd k H Hk. unfold wr_roomb, flen in *.
  destruct (gfd s fd) as [e|]; [| discriminate].
  destruct e as [ch|p off|p off|p off|p off| |sk|pi pw|rd wr| |si ss st|ctx|fam|ai af]; try discriminate;
    (destruct (fs_lookup (gs_fs s) p) as [data|]; [| discriminate]); cbn beta iota in Hk |- *;
    apply andb_true_iff in H as [H Ho]; apply andb_true_iff in H as [H1 H2];
    (apply andb_true_iff; split; [apply andb_true_iff; split; [exact H1| apply Z.ltb_lt; lia]| exact Ho]).
Qed.

(** A write of [bs] adds its length to the file. *)
Lemma flen_write : forall fd bs s, wr_roomb s fd (Z.of_nat (length bs)) = true ->
  flen (write_ghost fd bs s) fd = flen s fd + Z.of_nat (length bs).
Proof.
  intros fd bs s G. unfold write_ghost. change (fd_lookup (gs_fds s) (wz fd)) with (gfd s fd).
  unfold wr_roomb in G. unfold flen at 2.
  destruct (gfd s fd) as [e|] eqn:Ee; [| discriminate].
  destruct e as [ch|p off|p off|p off|p off| |sk|pi pw|rd wr| |si ss st|ctx|fam|ai af]; try discriminate;
    (destruct (fs_lookup (gs_fs s) p) as [data|] eqn:Efs; [| discriminate]);
    apply andb_true_iff in G as [G Go]; apply andb_true_iff in G as [Goff Gn];
    apply Z.ltb_lt in Gn; [apply Z.eqb_eq in Goff| apply Z.leb_le in Goff].
  all: unfold flen, gfd; cbn [set_ghost gs_fs gs_fds];
    rewrite fd_lookup_insert, bv_eqb_refl64; cbn beta iota;
    rewrite fs_lookup_set, path_eqb_refl; cbn beta iota; unfold WFILE_MAX in *.
  - rewrite file_write_end by (unfold word_to_nat; rewrite Goff; apply Nat2Z.id). rewrite length_app. lia.
  - rewrite file_write_end by (apply word_to_nat_len; lia). rewrite length_app. lia.
Qed.

(** The model's write on a write fd within the cap: the guard's room, and the fd stays proper with the file
    [zlen bs] longer. *)
Lemma wr_cap_write : forall fd bs s C, wr_roomb s fd 0 = true -> flen s fd + zlen bs <= C -> C < WFILE_MAX ->
  wr_roomb s fd (zlen bs) = true
  /\ wr_roomb (write_ghost fd (bytes_of bs) s) fd 0 = true
  /\ flen (write_ghost fd (bytes_of bs) s) fd = flen s fd + zlen bs.
Proof.
  intros fd bs s C H0 HC HW.
  assert (L : Z.of_nat (length (bytes_of bs)) = zlen bs) by (unfold bytes_of, zlen; rewrite length_map; reflexivity).
  assert (Hz : 0 <= zlen bs) by (unfold zlen; lia).
  assert (Hk : wr_roomb s fd (zlen bs) = true) by (apply wr_roomb_flen; [exact H0| lia]).
  split; [exact Hk|]. split.
  - replace 0 with (zlen bs - zlen bs) by lia. apply wr_roomb_write_z; [exact Hk| lia].
  - rewrite flen_write by (rewrite L; exact Hk). rewrite L. reflexivity.
Qed.

End Room.

(** the inflate state invariant a read handle's stream carries,
    beside [dsinv].  At 1.4 the instance's inflate is IRealS's, whose inflateEnd frees nothing on a state that fails
    inflateStateCheck, so "inflateEnd frees the state's blocks" holds only of a valid state.  On the instance
    [isinv i] is [inflateStateCheck = false]: inflateInit2 gives it, inflateReset and inflate keep it, so every state
    a handle reaches satisfies it (an invariant, not a narrowing).  A class, one instance per model, so that the D
    lemmas' positional arguments ([h_ok dsinv obound], [h_own dblocks iblocks dsinv obound], ...) stay as they were. *)
Class ISInv (IS : Type) : Type := { isinv : IS -> Prop }.

Section Handle.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Local Notation G := (gzst gptr DS IS).

(* ------------------------------------------------------------------------- *)
(* What a handle owns                                                        *)
(* ------------------------------------------------------------------------- *)

(** The block of an allocation, as [own_g] counts it. *)
Definition ablk (pn : gptr * Z) : bptr := fst (fst pn).

Definition dblk (d : DS) : list bptr := map ablk (dblocks d).
Definition iblk (i : IS) : list bptr := map ablk (iblocks i).

(** The stream state's blocks. *)
Definition zblk (z : gz_z DS IS) : list bptr :=
  match z with ZDef d => dblk d | ZInf i => iblk i | ZNone => [] end.

(** A buffer's or the message's block, if allocated. *)
Definition oblk (o : option gptr) : list bptr := match o with Some p => [fst p] | None => [] end.

(** The handle's blocks. *)
Definition hblk (f : option G) : list bptr := map ablk (owned dblocks iblocks f).

Lemma hblk_None : hblk None = [].
Proof. reflexivity. Qed.

Lemma hblk_eq : forall g, hblk (Some g) =
  fst (g_self g)
  :: (if g_size g =? 0 then [] else oblk (b_ptr (g_in g)) ++ oblk (b_ptr (g_out g)))
  ++ fst (fst (g_path g)) :: oblk (option_map fst (g_msg g)) ++ zblk (s_z (g_strm g)).
Proof.
  intros g. unfold hblk, owned, gz_allocs, gz_owned, z_allocs, buf_allocs, oblk, zblk, dblk, iblk.
  destruct (g_size g =? 0); destruct (b_ptr (g_in g)); destruct (b_ptr (g_out g));
    destruct (g_msg g) as [[p bs]|]; destruct (s_z (g_strm g));
    cbn [map app option_map fst]; rewrite ?map_app; reflexivity.
Qed.

(** What a field update that allocates and frees nothing keeps. *)
Definition same_blk (g g' : G) : Prop :=
  g_self g' = g_self g /\ (g_size g' =? 0) = (g_size g =? 0)
  /\ b_ptr (g_in g') = b_ptr (g_in g) /\ b_ptr (g_out g') = b_ptr (g_out g)
  /\ fst (g_path g') = fst (g_path g) /\ option_map fst (g_msg g') = option_map fst (g_msg g)
  /\ zblk (s_z (g_strm g')) = zblk (s_z (g_strm g)).

Lemma hblk_same : forall g g', same_blk g g' -> hblk (Some g') = hblk (Some g).
Proof.
  intros g g' (E1 & E2 & E3 & E4 & E5 & E6 & E7). rewrite !hblk_eq. rewrite E1, E2, E3, E4, E5, E6, E7.
  reflexivity.
Qed.

Lemma same_blk_refl : forall g, same_blk g g.
Proof. intros g. repeat split. Qed.

(* ------------------------------------------------------------------------- *)
(* The handle invariant                                                      *)
(* ------------------------------------------------------------------------- *)

(** The deflate state invariant the handle carries, with the "live" flag (no reset pending): on the instance
    [dsinv b d := dinvq (dd_x d) /\ (b = true -> ds_status (dd_x d) <> FINISH_STATE)] (' dinvq,
    which deflate, deflateReset and deflateParams keep, and which E1 / E2 and deflate_core_all_in assume; the
    flag is the B1 twin, which gz_comp's deflate loop needs for B3's return codes). *)
Variable dsinv : bool -> DS -> Prop.

Context {ISI__ : ISInv IS}.

Definition z_ok (g : G) : Prop :=
  (comp_live g -> exists d, s_z (g_strm g) = ZDef d)
  /\ (forall d, s_z (g_strm g) = ZDef d -> dsinv (g_reset g =? 0) d)
  /\ 0 <= in_off g
  /\ (g_size g = 0 \/ g_size g = g_want g)
  /\ (g_mode g = GZ_WRITE -> 0 <= x_pos (g_x g))
  /\ (g_mode g = GZ_READ -> forall i, s_z (g_strm g) = ZInf i -> isinv i).

(** A bound on what a write handle may still write with no new input (from E1's dbudget). *)
Variable obound : G -> Z.

(** R1: a read fd's offset stays below 2^62, so a read of at most
    0x7ffff000 bytes there is off lps's -EINVAL position ([rw_verify_area]'s test). *)
Definition rd_offb (s : GSt) (fd : Z) : bool :=
  match gfd s fd with Some (FdFile _ off) => bv_unsigned off <? 2 ^ 62 | _ => true end.

(** The ghost's facts about the handle's fd, under the cap [C]. R1: a read handle's fd also has [rd_offb], and its
    [g_start] (where gzrewind lseeks back to) is below 2^62. *)
Definition h_file (s : GSt) (g : G) (C : Z) : Prop :=
  fd_rangeb (g_fd g) = true
  /\ (g_mode g = GZ_WRITE ->
        wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound g <= C /\ C < WFILE_MAX)
  /\ (g_mode g = GZ_READ -> rd_emptyb s (g_fd g) = true /\ rd_offb s (g_fd g) = true /\ g_start g < 2 ^ 62).

Definition h_ok (s : GSt) (f : option G) (C : Z) : Prop :=
  api_ok f /\ mode_ok f /\ forall g, f = Some g -> gz_ok g /\ z_ok g /\ h_file s g C.

(** The model side's assertion with a handle: [own_g] of its blocks and [Y], and [h_ok]. *)
Definition h_own (Y : list bptr) (C : Z) (f : option G) : @assn GSt :=
  fun s mo => own_g (hblk f ++ Y) s mo /\ h_ok s f C.

Lemma h_ok_None : forall s C, h_ok s None C.
Proof.
  intros s C. split; [intros g E; discriminate E|]. split; [intros g E; discriminate E|]. intros g E. discriminate E.
Qed.

Lemma h_own_None : forall Y C s mo, h_own Y C None s mo <-> own_g Y s mo.
Proof.
  intros Y C s mo. unfold h_own. rewrite hblk_None. cbn [app]. split; [intros [H _]; exact H|].
  intros H. split; [exact H| apply h_ok_None].
Qed.

(** A handle's facts, one at a time. *)
Lemma h_ok_Some : forall s g C, h_ok s (Some g) C ->
  src_ok g /\ wr_api g /\ er_api g /\ (g_mode g = GZ_READ \/ g_mode g = GZ_WRITE)
  /\ gz_ok g /\ z_ok g /\ h_file s g C.
Proof.
  intros s g C (HA & HM & HG). destruct (HA g eq_refl) as (H1 & H2 & H3). destruct (HG g eq_refl) as (H5 & H6 & H7).
  exact (conj H1 (conj H2 (conj H3 (conj (HM g eq_refl) (conj H5 (conj H6 H7)))))).
Qed.

Lemma h_ok_intro : forall s g C,
  src_ok g -> wr_api g -> er_api g -> (g_mode g = GZ_READ \/ g_mode g = GZ_WRITE) ->
  gz_ok g -> z_ok g -> h_file s g C -> h_ok s (Some g) C.
Proof.
  intros s g C H1 H2 H3 H4 H5 H6 H7. unfold h_ok. split; [|split].
  - intros g' E. injection E as E'. subst g'. exact (conj H1 (conj H2 H3)).
  - intros g' E. injection E as E'. subst g'. exact H4.
  - intros g' E. injection E as E'. subst g'. exact (conj H5 (conj H6 H7)).
Qed.

(* ------------------------------------------------------------------------- *)
(* The stream functions' model facts                                         *)
(* ------------------------------------------------------------------------- *)

(** deflateInit2: the stream's blocks are owned on success. *)
Definition d_init2_ok (d_init2 : Z -> Z -> Monad.M GSt (DS + Z)) : Prop :=
  forall X lv st, mspec (own_g X) (d_init2 lv st)
    (fun r s mo => match r with inl d => own_g (dblk d ++ X) s mo | inr _ => own_g X s mo end).

(** deflateEnd frees them. *)
Definition d_end_ok (d_end : DS -> Monad.M GSt Z) : Prop :=
  forall X d, mspec (own_g (dblk d ++ X)) (d_end d) (fun _ => own_g X).

(** deflate, deflateReset and deflateParams allocate nothing. *)
Definition d_pure_ok (d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z)) (d_reset : DS -> DS)
    (d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z)) : Prop :=
  (forall d inb ao fl, dblk (fst (fst (fst (d_deflate d inb ao fl)))) = dblk d)
  /\ (forall d, dblk (d_reset d) = dblk d)
  /\ (forall d ao lv st, dblk (fst (fst (d_params d ao lv st))) = dblk d).

Definition i_init2_ok (i_init2 : Monad.M GSt (IS + Z)) : Prop :=
  forall X, mspec (own_g X) i_init2
    (fun r s mo => match r with inl i => own_g (iblk i ++ X) s mo | inr _ => own_g X s mo end).

Definition i_end_ok (i_end : IS -> Monad.M GSt Z) : Prop :=
  forall X i, mspec (own_g (iblk i ++ X)) (i_end i) (fun _ => own_g X).

(** inflate owns what its result state owns (it may allocate its window); inflateReset allocates nothing. *)
Definition i_pure_ok (i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)))
    (i_reset : IS -> IS) : Prop :=
  (forall X i inb ao, mspec (own_g (iblk i ++ X)) (i_inflate i inb ao)
                        (fun r => own_g (iblk (fst (fst (fst (fst r)))) ++ X)))
  /\ (forall i, iblk (i_reset i) = iblk i).

End Handle.
