(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWLoops — gz_comp's write-out loops on the instance (gzio model side, D's write half)

    [GzWrite.gz_wloop] (write [out] between x.next and next_out) and [GzWrite.gz_direct_loop] (write the pending
    input, direct mode) on [GzInst.GzSt.gzops], as [Spec.MSafe.mspec] facts over [GzM.MOwn.own_g]: on a proper
    write fd whose file stays under the cap with what they write ([GzM.MHandle.wr_cap_write]), and with fuel for
    their rounds, neither reaches [unr] nor the write error branch (the instance's write writes every byte), and
    the file grows by exactly what they wrote.  The deflate calls and strerror / vsnprintf are the record's
    parameters; the loops use none of them. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState ITree Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MFile MHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWMove.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Loops.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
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

Local Notation gops :=
  (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation G := (gzst gptr DS IS).

(** musl's write over the instance's, within the cap: all of [bs] written, the fd still proper, the file longer
    by [bs]. *)
Lemma mw_c_write : forall X fd bs s0 C,
  1 <= zlen bs -> fd_rangeb fd = true -> wr_roomb s0 fd 0 = true -> flen s0 fd + zlen bs <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (c_write gops fd bs)
        (fun r s mo => own_g X s mo /\ r = inl (zlen bs) /\ wr_roomb s fd 0 = true
                       /\ flen s fd = flen s0 fd + zlen bs /\ wmove fd s0 s).
Proof.
  intros X fd bs s0 C Hb Hr H0 HC HW. destruct (wr_cap_write fd bs s0 C H0 HC HW) as (Hroom & H1 & Hl).
  unfold c_write. cbn [gbind gret gsys_write gzops].
  eapply mspec_bind.
  { eapply mspec_pre; [apply (g_sys_write_spec X fd bs s0)|].
    intros s mo [-> Ho]. split; [reflexivity|]. split; [exact Ho|]. split; [exact Hr|]. split; [lia | exact Hroom]. }
  intros r. apply mspec_ret. intros s mo (Ho & -> & ->). split; [exact Ho|].
  split; [|split; [exact H1 | split; [exact Hl | apply wmove_write]]].
  unfold sys_failed. replace (zlen bs <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite andb_false_r. reflexivity.
Qed.

Lemma mw_set_xnext_same : forall (g : G), set_xnext (x_next (g_x g)) g = g.
Proof. intros [self [h n p] mode fd path size want inb outb direct junk how again start eof past level strategy reset
            skip seek err msg strm]. reflexivity. Qed.

Lemma mw_set_xnext_twice : forall (g : G) a b, set_xnext a (set_xnext b g) = set_xnext a g.
Proof. intros [self [h n p] mode fd path size want inb outb direct junk how again start eof past level strategy reset
            skip seek err msg strm] a b. reflexivity. Qed.

(** 1.4: each write attempt first clears [again]; the loops' results say so ([wl_again]: unchanged when nothing
    was written). *)
Definition wl_again (d : Z) (g : G) : Z := if d =? 0 then g_again g else 0.

Lemma mw_set_again_same : forall (g : G), set_again (g_again g) g = g.
Proof. intros [self [h n p] mode fd path size want inb outb direct junk how again start eof past level strategy reset
            skip seek err msg strm]. reflexivity. Qed.

Lemma mw_wloop_res : forall (g : G) a b d1,
  set_xnext a (set_again (wl_again d1 (set_xnext b (set_again 0 g))) (set_xnext b (set_again 0 g)))
  = set_xnext a (set_again 0 g).
Proof.
  intros [self [h n p] mode fd path size want inb outb direct junk how again start eof past level strategy reset
          skip seek err msg strm] a b d1. unfold wl_again. destruct (d1 =? 0); reflexivity.
Qed.

Lemma mw_in_advance_again : forall (g : G) k v, in_advance k (set_again v g) = set_again v (in_advance k g).
Proof.
  intros [self x mode fd path size want inb outb direct junk how again start eof past level strategy reset skip seek
          err msg [src ain nout aout z]] k v.
  unfold in_advance. cbn. destruct src; reflexivity.
Qed.

Lemma mw_set_again_twice : forall (g : G) u v, set_again u (set_again v g) = set_again u g.
Proof. intros g u v. reflexivity. Qed.

Lemma mw_zlen_lsub : forall l off n, 0 <= off -> 0 <= n -> off + n <= zlen l -> zlen (lsub l off n) = n.
Proof.
  intros l off n Ho Hn Hl. unfold lsub, zlen in *. rewrite length_firstn, length_skipn. lia.
Qed.

(** [gz_wloop]: [d] bytes of [out] from x.next written; x.next ends at next_out. *)
Lemma mw_wloop : forall (n : nat) X (g : G) s0 C,
  let d := s_nout (g_strm g) - x_next (g_x g) in
  fd_rangeb (g_fd g) = true -> 0 <= x_next (g_x g) -> 0 <= d -> d + GZ_MAXPUT <= Z.of_nat n * GZ_MAXPUT ->
  s_nout (g_strm g) <= zlen (b_data (g_out g)) ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + d <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (gz_wloop gops n g)
        (fun r s mo => own_g X s mo /\ r = (set_xnext (s_nout (g_strm g)) (set_again (wl_again d g) g), 0)
                       /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) = flen s0 (g_fd g) + d
                       /\ wmove (g_fd g) s0 s).
Proof.
  induction n as [|n IH]; intros X g s0 C d Hfd Hxn Hd Hn Hlen H0 HC HW.
  { exfalso. cbn in Hn. unfold GZ_MAXPUT in Hn. lia. }
  cbn [gz_wloop]. cbv zeta.
  destruct (Z.ltb_spec (x_next (g_x g)) (s_nout (g_strm g))) as [Hlt|Hge].
  2:{ apply mspec_ret. intros s mo [-> Ho]. split; [exact Ho|].
      assert (Ed : d = 0) by (unfold d; lia).
      assert (Ew : wl_again d g = g_again g) by (unfold wl_again; rewrite Ed; reflexivity).
      split; [rewrite Ew, mw_set_again_same;
              replace (s_nout (g_strm g)) with (x_next (g_x g)) by (unfold d in Ed; lia);
              rewrite mw_set_xnext_same; reflexivity|].
      split; [exact H0|]. split; [lia | apply wmove_refl]. }
  set (put := Z.min (s_nout (g_strm g) - x_next (g_x g)) GZ_MAXPUT).
  assert (Hput : 1 <= put <= d) by (unfold put, d, GZ_MAXPUT in *; lia).
  set (bs := lsub (b_data (g_out g)) (x_next (g_x g)) put).
  assert (Hbs : zlen bs = put) by (apply mw_zlen_lsub; unfold d in *; lia).
  cbn [gbind gzops].
  change (g_fd (set_again 0 g)) with (g_fd g). change (b_data (g_out (set_again 0 g))) with (b_data (g_out g)).
  eapply mspec_bind; [apply (mw_c_write X (g_fd g) bs s0 C); [lia | exact Hfd | exact H0 | lia | exact HW]|].
  intros r. cbv beta.
  apply mspec_pointwise. intros s1 mo1 (Ho1 & -> & H1 & Hl1 & Hm1). rewrite Hbs.
  set (g1 := set_xnext (x_next (g_x g) + put) (set_again 0 g)).
  pose proof (IH X g1 s1 C) as IH1. cbv zeta in IH1.
  change (g_fd g1) with (g_fd g) in IH1.
  change (s_nout (g_strm g1)) with (s_nout (g_strm g)) in IH1.
  change (x_next (g_x g1)) with (x_next (g_x g) + put) in IH1.
  change (b_data (g_out g1)) with (b_data (g_out g)) in IH1.
  eapply mspec_conseq.
  { apply IH1; [exact Hfd | lia | unfold d in *; lia | unfold d, put, GZ_MAXPUT in *; lia | exact Hlen | exact H1
               | rewrite Hl1, Hbs; unfold d in *; lia | exact HW]. }
  - intros s mo [-> ->]. split; [reflexivity | exact Ho1].
  - intros r s mo (Ho & -> & Ha & Hl & Hm). split; [exact Ho|].
    assert (Ew : wl_again d g = 0)
      by (unfold wl_again; replace (d =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    split; [rewrite Ew; unfold g1; rewrite mw_wloop_res; reflexivity|]. split; [exact Ha|].
    split; [rewrite Hl, Hl1, Hbs; unfold d; lia | exact (wmove_trans _ _ _ _ Hm1 Hm)].
Qed.

(** The pending input lies inside its buffer. *)
Definition src_room (g : G) : Prop :=
  match s_src (g_strm g) with
  | SrcIn off => 0 <= off /\ off + s_ain (g_strm g) <= zlen (b_data (g_in g))
  | SrcUser bs off => 0 <= off /\ off + s_ain (g_strm g) <= zlen bs
  end.

Lemma mw_in_avail_len : forall (g : G), 0 <= s_ain (g_strm g) -> src_room g -> zlen (in_avail g) = s_ain (g_strm g).
Proof.
  intros g Ha Hr. unfold src_room, in_avail in *. destruct (s_src (g_strm g)) as [off|bs off];
    apply mw_zlen_lsub; lia.
Qed.

(** A handle whose pending input lies inside its buffer is not stale, so its reads pick nothing. *)
Lemma mw_src_room_long : forall (g : G), src_room g -> in_short g = false.
Proof.
  intros g Hr. unfold src_room, in_short in *. destruct (s_src (g_strm g)) as [off|bs off]; [reflexivity|].
  destruct (s_ain (g_strm g) =? 0); [reflexivity|]. cbn [negb andb]. apply Z.ltb_ge. lia.
Qed.

Lemma mw_src_room_advance : forall (g : G) k, 0 <= k <= s_ain (g_strm g) -> src_room g -> src_room (in_advance k g).
Proof.
  intros [self x mode fd path size want inb outb direct junk how again start eof past level strategy reset skip seek err msg
          [src ain nout aout z]] k Hk Hr.
  unfold src_room, in_advance in *. cbn in *. destruct src as [off|bs off]; cbn; lia.
Qed.

Lemma mw_in_advance_twice : forall (g : G) a b, in_advance a (in_advance b g) = in_advance (b + a) g.
Proof.
  intros [self x mode fd path size want inb outb direct junk how again start eof past level strategy reset skip seek err msg
          [src ain nout aout z]] a b.
  unfold in_advance. cbn. replace (ain - b - a) with (ain - (b + a)) by lia.
  destruct src as [off|bs off]; cbn; replace (off + b + a) with (off + (b + a)) by lia; reflexivity.
Qed.

Lemma mw_in_advance_fd : forall (g : G) k, g_fd (in_advance k g) = g_fd g.
Proof. intros g k. reflexivity. Qed.

Lemma mw_zlen_firstn : forall (l : list Z) n, 0 <= n <= zlen l -> zlen (firstn (Z.to_nat n) l) = n.
Proof. intros l n Hn. unfold zlen in *. rewrite length_firstn. lia. Qed.

(** [gz_direct_loop]: all [avail_in] bytes written; the input ends consumed. *)
Lemma mw_direct_loop : forall (n : nat) X (g : G) s0 C,
  let a := s_ain (g_strm g) in
  fd_rangeb (g_fd g) = true -> 0 <= a -> a + GZ_MAXPUT <= Z.of_nat n * GZ_MAXPUT -> src_room g ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + a <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (gz_direct_loop gops n g)
        (fun r s mo => own_g X s mo /\ r = (in_advance a (set_again (wl_again a g) g), 0)
                       /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) = flen s0 (g_fd g) + a
                       /\ wmove (g_fd g) s0 s).
Proof.
  induction n as [|n IH]; intros X g s0 C a Hfd Ha Hn Hr H0 HC HW.
  { exfalso. cbn in Hn. unfold GZ_MAXPUT in Hn. lia. }
  cbn [gz_direct_loop]. cbv zeta.
  destruct (Z.eqb_spec (s_ain (g_strm g)) 0) as [E0|N0].
  { apply mspec_ret. intros s mo [-> Ho]. split; [exact Ho|].
    split; [|split; [exact H0 | split; [unfold a; lia | apply wmove_refl]]].
    f_equal. assert (Ew : wl_again a g = g_again g) by (unfold wl_again, a; rewrite E0; reflexivity).
    rewrite Ew, mw_set_again_same. unfold a. rewrite E0.
    destruct g as [self x mode fd path size want inb outb direct junk how again start eof past level strategy reset
                   skip seek err msg [src ain nout aout z]].
    cbn in E0 |- *. subst ain. unfold in_advance. cbn.
    destruct src as [off|bs off]; cbn; rewrite ?Z.add_0_r, ?Z.sub_0_r; reflexivity. }
  set (put := Z.min (s_ain (g_strm g)) GZ_MAXPUT).
  assert (Hput : 1 <= put <= a) by (unfold put, a, GZ_MAXPUT in *; lia).
  assert (Hr0 : src_room (set_again 0 g)) by exact Hr.
  rewrite (in_read_long gops _ (set_again 0 g) _ (mw_src_room_long (set_again 0 g) Hr0)). cbv beta.
  change (in_avail (set_again 0 g)) with (in_avail g). change (g_fd (set_again 0 g)) with (g_fd g).
  set (bs := firstn (Z.to_nat put) (in_avail g)).
  assert (Hbs : zlen bs = put).
  { apply mw_zlen_firstn. rewrite mw_in_avail_len by (unfold a in *; lia || exact Hr). lia. }
  cbn [gbind gzops].
  eapply mspec_bind; [apply (mw_c_write X (g_fd g) bs s0 C); [lia | exact Hfd | exact H0 | lia | exact HW]|].
  intros r. cbv beta.
  apply mspec_pointwise. intros s1 mo1 (Ho1 & -> & H1 & Hl1 & Hm1). rewrite Hbs.
  pose proof (IH X (in_advance put (set_again 0 g)) s1 C) as IH1. cbv zeta in IH1.
  rewrite mw_in_advance_fd in IH1. change (g_fd (set_again 0 g)) with (g_fd g) in IH1.
  assert (Ea1 : s_ain (g_strm (in_advance put (set_again 0 g))) = a - put) by reflexivity.
  rewrite Ea1 in IH1.
  eapply mspec_conseq.
  { apply IH1; [exact Hfd | lia | unfold a, put, GZ_MAXPUT in *; lia
               | apply mw_src_room_advance; [change (s_ain (g_strm (set_again 0 g))) with a; lia | exact Hr0]
               | exact H1 | rewrite Hl1, Hbs; lia | exact HW]. }
  - intros s mo [-> ->]. split; [reflexivity | exact Ho1].
  - intros r s mo (Ho & -> & Hat & Hl & Hm). split; [exact Ho|].
    assert (Ew : wl_again a g = 0)
      by (unfold wl_again; replace (a =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    assert (Ew1 : set_again (wl_again (a - put) (in_advance put (set_again 0 g))) (in_advance put (set_again 0 g))
                  = in_advance put (set_again 0 g))
      by (unfold wl_again; destruct (a - put =? 0); rewrite mw_in_advance_again; reflexivity).
    split; [rewrite Ew, Ew1, mw_in_advance_twice; f_equal; f_equal; lia|]. split; [exact Hat|].
    split; [rewrite Hl, Hl1, Hbs; lia | exact (wmove_trans _ _ _ _ Hm1 Hm)].
Qed.

End Loops.
