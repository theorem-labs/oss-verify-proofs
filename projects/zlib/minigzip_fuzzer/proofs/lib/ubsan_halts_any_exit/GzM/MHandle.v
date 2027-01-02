(** * GzM.MHandle — what a gz handle owns, and the handle invariant of the model side's API lemmas (owner pc-inflate)

    The model side's API lemmas (piece D: port-design the write half, pc-inflate the read half) are [mspec]
    statements over [h_own Y C f]: the gz layer and the driver own the handle's blocks [hblk f] and [Y]
    ([MOwn.own_g]), and [h_ok s f C] holds of the handle.  The shape of one (port-design's 18:28Z form):
<<
      gz_room f k -> mspec (fun s mo => h_own Y C f s mo /\ <the call's room: flen + obound g + DK * k <= C>)
                           (gzputc gzops gfuel f c)
                           (fun r s mo => h_own Y C (fst r) s mo /\ gz_step f (fst r) k /\ ...)
>>
    and gzclose's post is [own_g Y] with the fd gone from the ghost.
    - [hblk f]: the blocks of pc-deflate's [GzContracts.owned] (= [GzRel.gz_allocs]: the state block, [in] and
      [out] once [size <> 0], the path, the message, the stream's blocks), as [own_g] counts them ([hblk_eq]
      spells it out; [hblk_same] is what a field update that allocates and frees nothing keeps).
    - [h_ok s f C]: pc-deflate's [gz_ok], [api_ok] and [mode_ok]; [z_ok], the stream facts the model needs
      beyond them (a compressing write past gz_init holds its deflate state, GzWrite's four [ZDef] matches,
      and every deflate state satisfies [dsinv (g_reset g =? 0)]: on the instance gz-deflate-arms' [dinvq],
      which deflate, deflateReset and deflateParams keep and E1 / E2 assume, and with the flag the stream live
      (not FINISH_STATE), pc-deflate's B1 twin (port-design 19:16Z); next_in's offset not negative; the buffers
      unallocated or of the size asked for; the read side's [ZInf] fact is [er_api]'s); and
      [h_file], the ghost's facts about the handle's fd: one lps's file nodes take ([fd_rangeb]); for a write
      handle the file's only proper write fd, at its end ([GzSt.wr_roomb] at 0), whose file and pending output
      fit the cap: [flen s fd + obound g <= C < WFILE_MAX]; for a read handle an empty file ([GzSt.rd_emptyb]).
    - [obound g] bounds what a write handle may still write with no new input (its deflate state's budget, E1's
      dbudget, plus DK times the pending input; write-side, port-design's); the cap [C] stays fixed along the
      harness (piece F: DK times the harness's total input, plus slack).
    - The stream functions' model facts ([d_init2_ok] .. [i_end_ok]) are stated here for the D lemmas to take as
      hypotheses (gz_init, gz_look, gzclose_w, gzclose_r call them); [GzM.MStream] discharges them on the
      instance.
    The harness has one handle at a time (GzH.GzioHarness.fuzz_one), so no fact relates two handles. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The write room                                                            *)
(* ------------------------------------------------------------------------- *)

Section Room.
Context {CE__ : Ceiling}.

(** A write fd with room for [n] bytes is a write fd, and has room for fewer.  #2049 (         p6g4): the room is
    the inode's ([Fs.fs_ino_data]); FdEntry has 13 kinds. *)
Lemma wr_roomb_wfd : forall s fd n, wr_roomb s fd n = true -> is_wfd s fd = true.
Proof.
  intros s fd n H. unfold wr_roomb, is_wfd in *.
  destruct (gfd s fd) as [e|]; [| discriminate].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|pi pw|rd wr|ur uw|si ss st|ctx|fam]; try discriminate; reflexivity.
Qed.

Lemma wr_roomb_mono : forall s fd n k, wr_roomb s fd n = true -> k <= n -> wr_roomb s fd k = true.
Proof.
  intros s fd n k H Hk. unfold wr_roomb in *.
  destruct (gfd s fd) as [e|]; [| discriminate].
  (*          e3: [wr_roomb] has two conjuncts (no [only_fd]) *)
  destruct e as [ch|p off|p off|p off|p off|dp|sk|pi pw|rd wr|ur uw|si ss st|ctx|fam]; try discriminate;
    apply andb_true_iff in H as [H1 H2]; apply Z.ltb_lt in H2;
    (apply andb_true_iff; split; [exact H1| apply Z.ltb_lt; lia]).
Qed.

(** A write of [bs] spends [length bs] of the room ([GzGhost.ghost_keep_write]'s computation, with room left). *)
Lemma wr_roomb_write : forall fd bs s n, wr_roomb s fd n = true -> Z.of_nat (length bs) <= n ->
  wr_roomb (write_ghost fd bs s) fd (n - Z.of_nat (length bs)) = true.
Proof.
  intros fd bs s n G Hn. unfold write_ghost. change (fd_lookup (gs_fds s) (wz fd)) with (gfd s fd).
  unfold wr_roomb in G.
  destruct (gfd s fd) as [e|] eqn:Ee; [| discriminate].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|pi pw|rd wr|ur uw|si ss st|ctx|fam]; try discriminate;
    set (data := fs_ino_data (gs_fs s) p) in *;
    apply andb_true_iff in G as [Goff Gn];
    apply Z.ltb_lt in Gn; [apply Z.eqb_eq in Goff| apply Z.leb_le in Goff].
  (*          e3: [wr_roomb] has two conjuncts (no [only_fd]) *)
  all: unfold wr_roomb, gfd; cbn [set_ghost gs_fs gs_fds];
    rewrite fd_lookup_insert, bv_eqb_refl64; cbn beta iota;
    rewrite !ino_data_set, Z.eqb_refl; fold data; unfold WFILE_MAX in *.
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

(** The length of the file a write fd writes (0 for any other fd): its inode's bytes. *)
Definition flen (s : GSt) (fd : Z) : Z :=
  match gfd s fd with
  | Some (FdFileW p _) | Some (FdFileA p _) => Z.of_nat (length (fs_ino_data (gs_fs s) p))
  | _ => 0
  end.

(** A proper write fd whose file leaves room under [WFILE_MAX]. *)
Lemma wr_roomb_flen : forall s fd k, wr_roomb s fd 0 = true -> flen s fd + k < WFILE_MAX -> wr_roomb s fd k = true.
Proof.
  intros s fd k H Hk. unfold wr_roomb, flen in *.
  destruct (gfd s fd) as [e|]; [| discriminate].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|pi pw|rd wr|ur uw|si ss st|ctx|fam]; try discriminate;
    cbn beta iota in Hk |- *;
    apply andb_true_iff in H as [H1 H2];
    (apply andb_true_iff; split; [exact H1| apply Z.ltb_lt; lia]).
Qed.

(** A write of [bs] adds its length to the file. *)
Lemma flen_write : forall fd bs s, wr_roomb s fd (Z.of_nat (length bs)) = true ->
  flen (write_ghost fd bs s) fd = flen s fd + Z.of_nat (length bs).
Proof.
  intros fd bs s G. unfold write_ghost. change (fd_lookup (gs_fds s) (wz fd)) with (gfd s fd).
  unfold wr_roomb in G. unfold flen at 2.
  destruct (gfd s fd) as [e|] eqn:Ee; [| discriminate].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|pi pw|rd wr|ur uw|si ss st|ctx|fam]; try discriminate;
    set (data := fs_ino_data (gs_fs s) p) in *;
    apply andb_true_iff in G as [Goff Gn];
    apply Z.ltb_lt in Gn; [apply Z.eqb_eq in Goff| apply Z.leb_le in Goff].
  all: unfold flen, gfd; cbn [set_ghost gs_fs gs_fds];
    rewrite fd_lookup_insert, bv_eqb_refl64; cbn beta iota;
    rewrite !ino_data_set, Z.eqb_refl; fold data; unfold WFILE_MAX in *.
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

(** zlib 1.4 (        2026-11-08, TL 02:18Z ruling (i)): the inflate state invariant a read handle's stream carries,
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
    [dsinv b d := dinvq (dd_x d) /\ (b = true -> ds_status (dd_x d) <> FINISH_STATE)] (gz-deflate-arms' dinvq,
    which deflate, deflateReset and deflateParams keep, and which E1 / E2 and deflate_core_all_in assume; the
    flag is pc-deflate's B1 twin, which gz_comp's deflate loop needs for B3's return codes). *)
Variable dsinv : bool -> DS -> Prop.

(** The inflate state invariant (zlib 1.4, ruling (i)): implicit, found by class resolution. *)
Context {ISI__ : ISInv IS}.

(** The stream facts the model needs beyond [api_ok]: a compressing write past gz_init holds its deflate state
    (GzWrite: gz_dloop, gz_comp's pending reset, gzsetparams, gzclose_w), every deflate state the handle holds
    satisfies [dsinv (g_reset g =? 0)], next_in's offset into [in] is not negative (gz_comp hands deflate
    [in_avail g]: port-design 19:50Z), and the buffers are unallocated or of the size asked for (gz_init sets
    size = want, at least 8: gz-deflate-arms' E1 at flush 1-3, port-design 20:37Z; [er_api] says the same of a
    read handle), and a write handle's position is not negative (only gzungetc lowers x.pos, and only on a read
    handle; gzseek's SEEK_SET on a write handle schedules [offset - x.pos] zeros).  The read side's ([size <> 0]
    holds [ZInf]) is [er_api]'s.  zlib 1.4 (ruling (i)): every inflate state a read handle holds satisfies [isinv]
    (the last conjunct, so that the destructs of the first five stay as they were; stated for read handles, the
    only ones that hold an inflate state, so the write side's facts need not exclude one). *)
Definition z_ok (g : G) : Prop :=
  (comp_live g -> exists d, s_z (g_strm g) = ZDef d)
  /\ (forall d, s_z (g_strm g) = ZDef d -> dsinv (g_reset g =? 0) d)
  /\ 0 <= in_off g
  /\ (g_size g = 0 \/ g_size g = g_want g)
  /\ (g_mode g = GZ_WRITE -> 0 <= x_pos (g_x g))
  /\ (g_mode g = GZ_READ -> forall i, s_z (g_strm g) = ZInf i -> isinv i).

(** A bound on what a write handle may still write with no new input (port-design's, from E1's dbudget). *)
Variable obound : G -> Z.

(** R1 (       's vendored lps;         2026-11-06, L3): a read fd's offset stays below 2^62, so a read of at most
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

(** inflateInit2 and inflateEnd.  These three are the light 1.3.1 instance's facts ([GzM.MStream] discharges them on
    GzI/IInstance, whose inflateEnd frees unconditionally); at 1.4 the read rows take MRead's [I_INIT_K] / [I_END_K]
    / [I_RESET_INV] instead, which carry [isinv] (ruling (i)). *)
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
