(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWWrite — gz_write on the instance (gzio model side, D's write half)

    [GzWrite.gz_write g buf len]: gz_init on a fresh handle, the pending seek's zeros, then small writes copied into
    [in] after the pending input ([gz_wbuf_loop]: compressing whenever [in] fills) or large ones compressed straight
    from the caller's buffer ([gz_wdir_loop], after the pending input).  [mw_gz_write]: over own_g of the handle's
    blocks, with [wc_ok], no caller buffer pending ([src_ok], [room_ok]), [len] below 2^31 and within [buf], room
    for the seek and [len] on x.pos, and the cap [flen + obound g + DW * len <= C], nothing reaches [unr]; the result
    is [len] or 0, [wc_ok], [src_ok] and [room_ok] hold again, and the file plus [obound] of the result is under the
    cap; x.pos is not lowered and x.pos plus the pending skip grows by at most [len]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState ITree Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzMW Require Import MWFrame MWMove MWLoops MWError MWInit MWComp MWCompTop
  MWZero.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma src_room_in : forall {DS IS : Type} (g : gzst gptr DS IS) off, s_src (g_strm g) = SrcIn off ->
  (src_room g <-> 0 <= off /\ off + s_ain (g_strm g) <= zlen (b_data (g_in g))).
Proof. intros DS IS g off E. unfold src_room. rewrite E. reflexivity. Qed.

Lemma src_room_user : forall {DS IS : Type} (g : gzst gptr DS IS) bs off, s_src (g_strm g) = SrcUser bs off ->
  (src_room g <-> 0 <= off /\ off + s_ain (g_strm g) <= zlen bs).
Proof. intros DS IS g bs off E. unfold src_room. rewrite E. reflexivity. Qed.

Lemma zlen_lsub_le : forall l off n, 0 <= n -> zlen (lsub l off n) <= n.
Proof. intros l off n Hn. unfold zlen, lsub. rewrite length_firstn. lia. Qed.

(** Pending input starts at [in] (the flat clause, wr_api's G1). *)
Definition wflat {DS IS : Type} (g : gzst gptr DS IS) : Prop := s_ain (g_strm g) <> 0 -> in_off g = 0.

Section Write.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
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

Local Notation gops :=
  (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation hblk := (hblk dblocks iblocks).
Local Notation dblk := (dblk dblocks).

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
  dsinv (d_reset d) /\ dlive (d_reset d) = true /\ 0 <= dbud (d_reset d) <= HB0 /\ dblk (d_reset d) = dblk d.
Hypothesis DINIT : forall X lv st (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g X s mo /\ R s) (d_init2 lv st)
  (fun r s mo => (match r with
                  | inl d => own_g (dblk d ++ X) s mo /\ (dsinv d /\ dlive d = true /\ 0 <= dbud d <= HB0)
                  | inr _ => own_g X s mo
                  end) /\ R s).

Local Notation obound := (obound dbud HB0 DW).
Local Notation wc_ok := (wc_ok dsinv dlive dbud).
Local Notation comp_post := (comp_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation init_post := (init_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation seek_post := (seek_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation mw_gz_comp :=
  (mw_gz_comp dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
              i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge HRESET DINIT).
Local Notation mw_seek_pending :=
  (mw_seek_pending dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                   i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
                   HRESET DINIT).
Local Notation mw_seek_pending_s :=
  (mw_seek_pending_s dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                   i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
                   HRESET DINIT).
Local Notation mw_init_step :=
  (mw_init_step dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                i_reset i_end gfuel dsinv dlive dbud HB0 DW DINIT).

Lemma DW_pos1 : 1 <= DW.
Proof. lia. Qed.

(* ------------------------------------------------------------------------- *)
(* Small writes: copied into [in]                                            *)
(* ------------------------------------------------------------------------- *)

(** [c] bytes copied into [in] after the pending input (at most [c] of them from the caller's list). *)
Lemma wc_wcopy : forall (g : G) bs c,
  wc_ok g -> g_size g <> 0 -> (exists off, s_src (g_strm g) = SrcIn off) ->
  in_off g + s_ain (g_strm g) + c <= g_size g -> 0 <= c -> zlen bs <= c -> x_pos (g_x g) + c <= POS_MAX ->
  let g2 := set_pos (x_pos (g_x g) + c) (set_ain (s_ain (g_strm g) + c)
              (set_inb (lput (b_data (g_in g)) (in_off g + s_ain (g_strm g)) bs) g)) in
  wc_ok g2 /\ obound g2 <= obound g + DW * c /\ hblk (Some g2) = hblk (Some g) /\ wkeep g g2
  /\ x_pos (g_x g2) = x_pos (g_x g) + c /\ s_ain (g_strm g2) = s_ain (g_strm g) + c /\ g_size g2 = g_size g
  /\ src_ok g2 /\ room_ok g2.
Proof.
  intros g bs c Hw Hs [off Hsrc] Hroom Hc Hbs Hp g2.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  pose proof (O22 Hs) as Hin. rewrite Hm in Hin. cbn in Hin.
  assert (Eo : in_off g = off) by (unfold in_off; rewrite Hsrc; reflexivity).
  pose proof (proj1 Hsr) as Hio.
  assert (Hlen : zlen (lput (b_data (g_in g)) (in_off g + s_ain (g_strm g)) bs) = zlen (b_data (g_in g)))
    by (apply (mw_lput_len gfuel); lia).
  assert (Hin' : g_size g <> 0 -> zlen (lput (b_data (g_in g)) (in_off g + s_ain (g_strm g)) bs)
                                   = (if g_mode g =? GZ_READ then 1 else 2) * g_size g)
    by (intros E; rewrite Hlen; exact (O22 E)).
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int in *; unfold g2; cbn -[POS_MAX]; repeat split; try assumption; lia|].
    split; [split; [intros E; exfalso; exact (Hs E) | exact (proj2 Hfr)]|].
    split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hz|].
    split.
    { split; [exact Hio|]. intros _. apply (proj2 (src_room_in g2 off Hsrc)).
      change (0 <= off
              /\ off + (s_ain (g_strm g) + c) <= zlen (lput (b_data (g_in g)) (in_off g + s_ain (g_strm g)) bs)).
      rewrite Hlen. lia. }
    split; [exact Hfd | exact Hsw].
  - split.
    { assert (E2 : obound g2
                   = (if g_direct g =? 0 then
                        (if g_size g =? 0 then 3 * HB0
                         else pend g + 3 * zbud dbud g) + rbud HB0 g
                        + DW * (s_ain (g_strm g) + c)
                      else s_ain (g_strm g) + c) + DW * skp g) by reflexivity.
      assert (E0 : obound g
                   = (if g_direct g =? 0 then
                        (if g_size g =? 0 then 3 * HB0
                         else pend g + 3 * zbud dbud g) + rbud HB0 g + DW * s_ain (g_strm g)
                      else s_ain (g_strm g)) + DW * skp g) by reflexivity.
      rewrite E2, E0. pose proof DW_pos1. destruct (g_direct g =? 0); cbv iota; nia. }
    split; [apply hblk_same; repeat split|].
    split; [unfold g2; repeat split; auto|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; exists off; exact Hsrc | intros _ _; change (in_off g + (s_ain (g_strm g) + c) <= g_size g); lia].
Qed.

(** A round's source: next_in back at [in]'s start when nothing is pending, else as it is (in [in]). *)
Lemma wc_wbuf_src : forall (g : G), wc_ok g -> g_size g <> 0 -> src_ok g -> room_ok g ->
  let g1 := if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g in
  wc_ok g1 /\ obound g1 = obound g /\ hblk (Some g1) = hblk (Some g) /\ wkeep g g1
  /\ x_pos (g_x g1) = x_pos (g_x g) /\ s_ain (g_strm g1) = s_ain (g_strm g) /\ g_size g1 = g_size g
  /\ (exists off, s_src (g_strm g1) = SrcIn off) /\ in_off g1 + s_ain (g_strm g1) <= g_size g
  /\ (in_off g1 + s_ain (g_strm g1) = g_size g -> s_ain (g_strm g) <> 0).
Proof.
  intros g Hw Hs Hso Hro g1. unfold g1.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  assert (Hsz : 0 <= g_size g) by (destruct Hok as (_ & _ & _ & _ & _ & H6 & _); lia).
  destruct (Z.eqb_spec (s_ain (g_strm g)) 0) as [Ea|Na]; cbv iota.
  - split.
    { split; [exact Hm|]. split; [exact Hok|]. split; [exact Hfr|]. split; [exact Hmsg|]. split; [exact Hout|].
      split; [exact Hz|]. split; [split; [exact (Z.le_refl 0) | intros E; exfalso; exact (E Ea)]|].
      split; [exact Hfd | exact Hsw]. }
    split; [reflexivity|]. split; [apply hblk_same; repeat split|]. split; [repeat split; auto|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exists 0; reflexivity|].
    change (in_off (set_src (SrcIn 0) g)) with 0.
    change (s_ain (g_strm (set_src (SrcIn 0) g))) with (s_ain (g_strm g)).
    split; [lia | intros E; lia].
  - split; [exact Hw|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply wkeep_refl|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact (Hso Na)|].
    split; [exact (Hro Hs Na) | intros _; exact Na].
Qed.

(** gz_wbuf_loop's post: no caller buffer pending, the whole of [len] gone into [in] or the file. *)
Definition wbuf_post (Y : list bptr) (g : G) (s0 : GSt) (len C : Z) (r : G * option Z) (s : GSt) (mo : Model)
    : Prop :=
  own_g (hblk (Some (fst r)) ++ Y) s mo /\ wc_ok (fst r) /\ wkeep g (fst r)
  /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound (fst r) <= C
  /\ snd r = None /\ src_ok (fst r) /\ room_ok (fst r)
  /\ x_pos (g_x (fst r)) = x_pos (g_x g) + len /\ wmove (g_fd g) s0 s /\ (wflat g -> wflat (fst r)).

(** the small writes' loop leaves next_in in [in] ([wsrc]). *)
Lemma mw_wbuf_loop_s : forall (n : nat) Y (g : G) s0 C buf len,
  wc_ok g -> g_size g <> 0 -> src_ok g -> room_ok g -> 0 < len -> x_pos (g_x g) + len <= POS_MAX ->
  2 * len + (if s_ain (g_strm g) =? 0 then 0 else 1) < Z.of_nat n ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g + DW * len <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_wbuf_loop gops gfuel n g buf len)
        (fun r s mo => wbuf_post Y g s0 len C r s mo /\ wsrc (fst r)).
Proof.
  induction n as [|n IH]; intros Y g s0 C buf len Hw Hs Hso Hro Hl Hp Hn H0 HC HW.
  { exfalso. cbn in Hn.
    assert (0 <= (if s_ain (g_strm g) =? 0 then 0 else 1)) by (destruct (s_ain (g_strm g) =? 0); cbv iota; lia).
    lia. }
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  pose proof DW_pos1 as HDW.
  assert (Hind : (s_ain (g_strm g) = 0 /\ (if s_ain (g_strm g) =? 0 then 0 else 1) = 0)
                 \/ (s_ain (g_strm g) <> 0 /\ (if s_ain (g_strm g) =? 0 then 0 else 1) = 1))
    by (destruct (Z.eqb_spec (s_ain (g_strm g)) 0); [left | right]; split; auto).
  destruct (wc_wbuf_src g Hw Hs Hso Hro) as (Hw1 & Hob1 & Hb1 & Hk1 & Hp1 & Ha1 & Hs1 & Hsrc1 & Hhave & Hfull).
  cbn [gz_wbuf_loop]. cbv zeta. cbn [gbind gret gunr gzops].
  set (g1 := if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g) in *.
  pose proof Hw1 as (_ & _ & _ & _ & _ & _ & [Hio1 _] & _).
  set (copy := Z.min (g_size g1 - (in_off g1 + s_ain (g_strm g1))) len).
  assert (Hcp : 0 <= copy <= len /\ in_off g1 + s_ain (g_strm g1) + copy <= g_size g1
                /\ (copy = 0 -> in_off g1 + s_ain (g_strm g1) = g_size g)) by (unfold copy; lia).
  destruct (wc_wcopy g1 (lsub buf 0 copy) copy Hw1 ltac:(lia) Hsrc1 ltac:(lia) ltac:(lia)
              ltac:(apply zlen_lsub_le; lia) ltac:(lia))
    as (Hw2 & Hob2 & Hb2 & Hk2 & Hp2 & Ha2 & Hs2 & Hso2 & Hro2).
  set (g2 := set_pos (x_pos (g_x g1) + copy) (set_ain (s_ain (g_strm g1) + copy)
               (set_inb (lput (b_data (g_in g1)) (in_off g1 + s_ain (g_strm g1)) (lsub buf 0 copy)) g1))) in *.
  assert (Hfd2 : g_fd g2 = g_fd g)
    by (destruct Hk1 as (_ & _ & A & _); destruct Hk2 as (_ & _ & B & _); congruence).
  destruct (Z.eqb_spec (len - copy) 0) as [El|Nl]; cbv iota.
  - (* all copied: nothing to compress yet *)
    apply mspec_ret. intros s mo [-> Ho]. cbn [fst snd]. split; [| exact Hsrc1].
    unfold wbuf_post. cbn [fst snd].
    replace copy with len in Hob2, Hp2 by lia.
    split; [rewrite Hb2, Hb1; exact Ho|]. split; [exact Hw2|]. split; [exact (wkeep_trans g g1 g2 Hk1 Hk2)|].
    split; [exact H0|]. split; [lia|]. split; [reflexivity|]. split; [exact Hso2|].
    split; [exact Hro2|]. split; [lia|]. split; [apply wmove_refl|].
    intros Hf _. change (in_off g1 = 0). unfold g1.
    destruct (Z.eqb_spec (s_ain (g_strm g)) 0) as [E|N]; [reflexivity | exact (Hf N)].
  - (* in is full: compress it, then the rest *)
    eapply mspec_bind.
    { eapply mspec_pre.
      - apply (mw_gz_comp Y g2 s0 (C - DW * (len - copy)) Z_NO_FLUSH Hw2 ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia)
                 ltac:(lia)).
        + rewrite Hfd2. exact H0.
        + rewrite Hfd2. change (fcost FK Z_NO_FLUSH) with 0. change (rsv HB0 Z_NO_FLUSH) with 0. lia.
        + nia.
      - intros s mo [-> Ho]. split; [reflexivity|]. rewrite Hb2, Hb1. exact Ho. }
    intros [g3 r3]. apply mspec_pointwise.
    intros s1 mo1 (Ho3 & Hw3 & Hk3 & H03 & HC3 & Hr3 & Ha3 & Hf3 & Hsc3 & Hm3). cbn [fst snd] in *.
    rewrite Hfd2 in H03, HC3, Hm3.
    pose proof Hk3 as (_ & _ & Efd3 & _ & _ & _ & _ & _ & _ & _ & Ep3 & Es3).
    rewrite Hfd2 in Efd3.
    assert (Hk13 : wkeep g g3) by exact (wkeep_trans g g2 g3 (wkeep_trans g g1 g2 Hk1 Hk2) (wkeep_comp g2 g3 Hk3)).
    destruct Hr3 as [Er|Er]; [|exfalso; specialize (Hf3 Er); lia]. subst r3.
    change (0 =? -1) with false. cbv iota.
    eapply mspec_conseq.
    { apply (IH Y g3 s1 C (skipn (Z.to_nat copy) buf) (len - copy) Hw3).
      - rewrite (Es3 ltac:(lia)). lia.
      - intros E. exfalso. exact (E Ha3).
      - intros _ E. exfalso. exact (E Ha3).
      - lia.
      - rewrite Ep3. lia.
      - rewrite Ha3. change (0 =? 0) with true. cbv iota. lia.
      - rewrite Efd3. exact H03.
      - rewrite Efd3. lia.
      - exact HW. }
    + intros s mo [-> ->]. split; [reflexivity | exact Ho3].
    + intros r s mo [(Ho & Hwr & Hkr & H0r & HCr & Hfr' & Hsor & Hror & Hpr & Hmr & Hflr) Hwsr].
      rewrite Efd3 in H0r, HCr, Hmr.
      split; [| exact Hwsr].
      split; [exact Ho|]. split; [exact Hwr|]. split; [exact (wkeep_trans g g3 _ Hk13 Hkr)|].
      split; [exact H0r|]. split; [exact HCr|]. split; [exact Hfr'|]. split; [exact Hsor|].
      split; [exact Hror|]. split; [rewrite Hpr, Ep3; lia|]. split; [exact (wmove_trans _ _ _ _ Hm3 Hmr)|].
      intros _. apply Hflr. intros N. exfalso. exact (N Ha3).
Qed.

Lemma mw_wbuf_loop : forall (n : nat) Y (g : G) s0 C buf len,
  wc_ok g -> g_size g <> 0 -> src_ok g -> room_ok g -> 0 < len -> x_pos (g_x g) + len <= POS_MAX ->
  2 * len + (if s_ain (g_strm g) =? 0 then 0 else 1) < Z.of_nat n ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g + DW * len <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_wbuf_loop gops gfuel n g buf len)
        (wbuf_post Y g s0 len C).
Proof.
  intros n Y g s0 C buf len Hw Hs Hso Hro Hl Hp Hn H0 HC HW.
  eapply mspec_conseq; [apply (mw_wbuf_loop_s n Y g s0 C buf len Hw Hs Hso Hro Hl Hp Hn H0 HC HW)|
                        intros s mo H; exact H|].
  intros r s mo [H _]. exact H.
Qed.

(* ------------------------------------------------------------------------- *)
(* Large writes: compressed from the caller's buffer                         *)
(* ------------------------------------------------------------------------- *)

(** The caller's buffer as the stream's source, nothing pending. *)
Lemma wc_set_user : forall (g : G) bs, wc_ok g -> s_ain (g_strm g) = 0 ->
  wc_ok (set_src (SrcUser bs 0) g) /\ obound (set_src (SrcUser bs 0) g) = obound g
  /\ hblk (Some (set_src (SrcUser bs 0) g)) = hblk (Some g) /\ wkeep g (set_src (SrcUser bs 0) g).
Proof.
  intros g bs Hw Ha. pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  split.
  - split; [exact Hm|]. split; [exact Hok|]. split; [exact Hfr|]. split; [exact Hmsg|]. split; [exact Hout|].
    split; [exact Hz|]. split; [split; [exact (Z.le_refl 0) | intros E; exfalso; exact (E Ha)]|].
    split; [exact Hfd | exact Hsw].
  - split; [reflexivity|]. split; [apply hblk_same; repeat split | repeat split; auto].
Qed.

(** 1.4: next_in back at [in] with nothing pending (after the direct loop). *)
Lemma wc_set_in0 : forall (g : G), wc_ok g -> s_ain (g_strm g) = 0 ->
  wc_ok (set_src (SrcIn 0) g) /\ obound (set_src (SrcIn 0) g) = obound g
  /\ hblk (Some (set_src (SrcIn 0) g)) = hblk (Some g) /\ wkeep g (set_src (SrcIn 0) g).
Proof.
  intros g Hw Ha. pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  split.
  - split; [exact Hm|]. split; [exact Hok|]. split; [exact Hfr|]. split; [exact Hmsg|]. split; [exact Hout|].
    split; [exact Hz|]. split; [split; [exact (Z.le_refl 0) | intros E; exfalso; exact (E Ha)]|].
    split; [exact Hfd | exact Hsw].
  - split; [reflexivity|]. split; [apply hblk_same; repeat split | repeat split; auto].
Qed.

(** A chunk of the caller's buffer pending (1.4: x.pos moves only by what gz_comp consumed, after it). *)
Lemma wc_dstep : forall (g : G) bs off k, wc_ok g -> g_size g <> 0 -> s_ain (g_strm g) = 0 ->
  s_src (g_strm g) = SrcUser bs off -> 0 <= off -> off + k <= zlen bs -> 0 < k < 2 ^ 31 ->
  let g2 := set_ain k g in
  wc_ok g2 /\ obound g2 <= obound g + DW * k /\ hblk (Some g2) = hblk (Some g) /\ wkeep g g2
  /\ x_pos (g_x g2) = x_pos (g_x g) /\ s_ain (g_strm g2) = k /\ g_size g2 = g_size g.
Proof.
  intros g bs off k Hw Hs Ha Hsrc Ho Hb Hk g2.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int in *; unfold g2; cbn -[POS_MAX]; repeat split; try assumption; lia|].
    split; [split; [intros E; exfalso; exact (Hs E) | exact (proj2 Hfr)]|].
    split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hz|].
    split; [split; [exact (proj1 Hsr) | intros _; apply (proj2 (src_room_user g2 bs off Hsrc)); cbn; lia]|].
    split; [exact Hfd | exact Hsw].
  - split.
    { assert (E2 : obound g2
                   = (if g_direct g =? 0 then
                        (if g_size g =? 0 then 3 * HB0
                         else pend g + 3 * zbud dbud g) + rbud HB0 g + DW * k
                      else k) + DW * skp g) by reflexivity.
      assert (E0 : obound g
                   = (if g_direct g =? 0 then
                        (if g_size g =? 0 then 3 * HB0
                         else pend g + 3 * zbud dbud g) + rbud HB0 g + DW * 0
                      else 0) + DW * skp g) by (unfold MWCompTop.obound; rewrite Ha; reflexivity).
      rewrite E2, E0. pose proof DW_pos1. destruct (g_direct g =? 0); cbv iota; nia. }
    split; [apply hblk_same; repeat split|].
    split; [unfold g2; repeat split; auto|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** 1.4: after the chunk's gz_comp, x.pos moves by the bytes it consumed (all of them). *)
Lemma wc_dpos : forall (g : G) k, wc_ok g -> 0 <= k -> x_pos (g_x g) + k <= POS_MAX ->
  let g4 := set_pos (x_pos (g_x g) + k) g in
  wc_ok g4 /\ obound g4 = obound g /\ hblk (Some g4) = hblk (Some g) /\ wkeep g g4
  /\ x_pos (g_x g4) = x_pos (g_x g) + k /\ s_ain (g_strm g4) = s_ain (g_strm g) /\ g_size g4 = g_size g.
Proof.
  intros g k Hw Hk Hp g4.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int, POS_MAX in *; unfold g4; cbn; repeat split; try assumption; lia|].
    split; [exact Hfr|]. split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hz|].
    split; [exact Hsr|]. split; [exact Hfd | exact Hsw].
  - split; [reflexivity|]. split; [apply hblk_same; repeat split|].
    split; [unfold g4; repeat split; auto|]. split; [reflexivity|]. split; reflexivity.
Qed.

Definition wdir_post (Y : list bptr) (g : G) (s0 : GSt) (len C : Z) (r : G * option Z) (s : GSt) (mo : Model)
    : Prop :=
  own_g (hblk (Some (fst r)) ++ Y) s mo /\ wc_ok (fst r) /\ wkeep g (fst r)
  /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound (fst r) <= C
  /\ snd r = None /\ s_ain (g_strm (fst r)) = 0
  /\ x_pos (g_x (fst r)) = x_pos (g_x g) + len /\ wmove (g_fd g) s0 s.

(** Below 2^31 bytes the loop runs once ([min len UINT_MAX = len]). *)
Lemma mw_wdir : forall (m : nat) Y (g : G) s0 C bs off len, (0 < m)%nat ->
  wc_ok g -> g_size g <> 0 -> s_ain (g_strm g) = 0 -> s_src (g_strm g) = SrcUser bs off -> 0 <= off ->
  off + len <= zlen bs -> 0 < len < 2 ^ 31 -> x_pos (g_x g) + len <= POS_MAX ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g + DW * len <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_wdir_loop gops gfuel m g len)
        (wdir_post Y g s0 len C).
Proof.
  intros m Y g s0 C bs off len Hm0 Hw Hs Ha Hsrc Ho Hb Hl Hp H0 HC HW.
  destruct m as [|n]; [lia|].
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  cbn [gz_wdir_loop]. cbv zeta. cbn [gbind gret gunr gzops].
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  destruct (wc_dstep g bs off len Hw Hs Ha Hsrc Ho Hb Hl) as (Hw2 & Hob2 & Hb2 & Hk2 & Hp2 & Ha2 & Hs2).
  set (g2 := set_ain len g) in *.
  assert (Hfd2 : g_fd g2 = g_fd g) by reflexivity.
  eapply mspec_bind.
  { eapply mspec_pre.
    - apply (mw_gz_comp Y g2 s0 C Z_NO_FLUSH Hw2 ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia) ltac:(lia)).
      + rewrite Hfd2. exact H0.
      + rewrite Hfd2. change (fcost FK Z_NO_FLUSH) with 0. change (rsv HB0 Z_NO_FLUSH) with 0. lia.
      + exact HW.
    - intros s mo [-> Hown]. split; [reflexivity|]. rewrite Hb2. exact Hown. }
  intros [g3 r3]. apply mspec_pointwise.
  intros s1 mo1 (Ho3 & Hw3 & Hk3 & H03 & HC3 & Hr3 & Ha3 & Hf3 & Hsc3 & Hm3). cbn [fst snd] in *.
  rewrite Hfd2 in H03, HC3, Hm3.
  pose proof Hk3 as (_ & _ & Efd3 & _ & _ & _ & _ & _ & _ & _ & Ep3 & _).
  destruct Hr3 as [Er|Er]; [|exfalso; specialize (Hf3 Er); lia]. subst r3.
  (* 1.4: the bytes gz_comp consumed (all: avail_in = 0) go to x.pos after it *)
  rewrite Ha3, Z.sub_0_r.
  change (0 =? -1) with false. cbv iota. replace (len - len =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
  cbv iota.
  destruct (wc_dpos g3 len Hw3 ltac:(lia) ltac:(rewrite Ep3, Hp2; exact Hp)) as (Hw4 & Hob4 & Hb4 & Hk4 & Hp4 & Ha4 & _).
  apply mspec_ret. intros s mo [-> ->]. unfold wdir_post. cbn [fst snd].
  split; [rewrite Hb4; exact Ho3|]. split; [exact Hw4|].
  split; [exact (wkeep_trans g g3 _ (wkeep_trans g g2 g3 Hk2 (wkeep_comp g2 g3 Hk3)) Hk4)|].
  split; [exact H03|]. split; [rewrite Hob4; exact HC3|]. split; [reflexivity|].
  split; [rewrite Ha4; exact Ha3|].
  split; [rewrite Hp4, Ep3, Hp2; reflexivity | exact Hm3].
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_write                                                                  *)
(* ------------------------------------------------------------------------- *)

(** No caller buffer pending carries over a step that keeps the source and the pending input (and the size, once
    allocated). *)
Lemma room_src_keep : forall (g g' : G), fresh_ok g -> src_ok g -> room_ok g ->
  s_src (g_strm g') = s_src (g_strm g) -> s_ain (g_strm g') = s_ain (g_strm g) ->
  (g_size g <> 0 -> g_size g' = g_size g) -> src_ok g' /\ room_ok g'.
Proof.
  intros g g' Hfr Hso Hro Es Ea Ez. split.
  - intros E. rewrite Es. apply Hso. rewrite <- Ea. exact E.
  - intros Hs' E. assert (Hs : g_size g <> 0) by (intros Z0; rewrite Ea in E; exact (E (proj1 (proj1 Hfr Z0)))).
    unfold in_off. rewrite Es, Ea, (Ez Hs). exact (Hro Hs ltac:(rewrite <- Ea; exact E)).
Qed.

(** gz_write's post: the call's [len] or 0, no caller buffer pending, x.pos not lowered, x.pos plus the pending skip
    grown by at most [len]. *)
Definition write_post (Y : list bptr) (g : G) (s0 : GSt) (len C : Z) (r : G * Z) (s : GSt) (mo : Model) : Prop :=
  own_g (hblk (Some (fst r)) ++ Y) s mo /\ wc_ok (fst r) /\ skeep g (fst r)
  /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound (fst r) <= C
  /\ (snd r = 0 \/ snd r = len) /\ src_ok (fst r) /\ room_ok (fst r)
  /\ x_pos (g_x g) <= x_pos (g_x (fst r)) /\ x_pos (g_x (fst r)) + skp (fst r) <= x_pos (g_x g) + skp g + len
  /\ wmove (g_fd g) s0 s /\ (wflat g -> wflat (fst r)).

Lemma skeep_refl : forall (g : G), skeep g g.
Proof. intros g. repeat split; auto. Qed.

Lemma skeep_trans : forall (g1 g2 g3 : G), skeep g1 g2 -> skeep g2 g3 -> skeep g1 g3.
Proof.
  intros g1 g2 g3 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9) (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  repeat split; try congruence. intros E. rewrite B9, A9; [reflexivity | exact E | rewrite A9; exact E].
Qed.

Lemma skeep_w : forall (g g' : G), wkeep g g' -> skeep g g'.
Proof. intros g g' (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11). repeat split; auto. Qed.

Lemma skp_w : forall (g g' : G), wkeep g g' -> skp g' = skp g.
Proof. intros g g' (_ & _ & _ & _ & _ & _ & _ & _ & K9 & K10 & _). unfold skp. rewrite K9, K10. reflexivity. Qed.

(** next_in in [in] before gz_write, so after (1.4 points it back at [in] after
    the direct loop). *)
Lemma mw_gz_write_s : forall Y (g : G) s0 C buf len,
  wc_ok g -> src_ok g -> room_ok g -> 0 <= len < 2 ^ 31 -> len <= zlen buf ->
  x_pos (g_x g) + skp g + len <= POS_MAX ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g + DW * len <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_write gops gfuel g buf len)
        (fun r s mo => write_post Y g s0 len C r s mo /\ (wsrc g -> wsrc (fst r))).
Proof.
  intros Y g s0 C buf len Hw Hso Hro Hl Hb Hp H0 HC HW.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g Hok) as Hsk.
  pose proof DW_pos1 as HDW.
  assert (HDl : 0 <= DW * len) by nia.
  assert (Ha31 : s_ain (g_strm g) < 2 ^ 31).
  { destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E]; [lia|].
    assert (Hs : g_size g <> 0) by (intros Z0; exact (E (proj1 (proj1 Hfr Z0)))).
    pose proof (Hro Hs E). pose proof (proj1 Hsr). lia. }
  unfold gz_write. cbn [gbind gret gunr gzops].
  destruct (Z.eqb_spec len 0) as [El|Nl].
  { subst len. apply mspec_ret. intros s mo [-> Ho]. cbn [fst snd]. split; [| exact (fun H => H)].
    unfold write_post. cbn [fst snd].
    split; [exact Ho|]. split; [exact Hw|]. split; [apply skeep_refl|]. split; [exact H0|]. split; [lia|].
    split; [left; reflexivity|]. split; [exact Hso|]. split; [exact Hro|]. split; [lia|].
    split; [lia|]. split; [apply wmove_refl | exact (fun H => H)]. }
  eapply mspec_bind; [apply (mw_init_step Y g s0 Hw H0)|].
  intros [g0 r0]. apply mspec_pointwise.
  intros s1 mo1 (Ho1 & Hw0 & Hk0 & Hob0 & H01 & Hl1 & Hr0 & Hs0 & Ha0 & Hsi0 & Hm0). cbn [fst snd] in *.
  pose proof Hk0 as (_ & _ & Efd0 & _ & _ & _ & _ & _ & Esk0 & Ese0 & Ep0 & Esz0).
  assert (Hskp0 : skp g0 = skp g) by (unfold skp; rewrite Esk0, Ese0; reflexivity).
  assert (Hsk0 : skeep g g0) by (destruct Hk0 as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & _ & _ & _ & K12);
                                  repeat split; auto).
  destruct Hr0 as [Er|Er]; subst r0.
  2:{ change (-1 =? -1) with true. cbv iota. apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [| exact (wsrc_eq g g0 Hsi0)].
      unfold write_post. cbn [fst snd].
      specialize (Ha0 eq_refl).
      split; [exact Ho1|]. split; [exact Hw0|]. split; [exact Hsk0|]. split; [exact H01|]. split; [lia|].
      split; [left; reflexivity|]. split; [intros E; exfalso; exact (E Ha0)|].
      split; [intros _ E; exfalso; exact (E Ha0)|]. split; [lia|]. split; [lia|].
      split; [exact Hm0 | intros _ N; exfalso; exact (N Ha0)]. }
  change (0 =? -1) with false. cbv iota.
  destruct (Hs0 eq_refl) as [Hsz0 Ea0].
  destruct (room_src_keep g g0 Hfr Hso Hro Hsi0 Ea0 Esz0) as [Hso0 Hro0].
  (* the pending seek *)
  eapply mspec_bind.
  { eapply mspec_pre.
    - apply (mw_seek_pending_s Y g0 s1 (C - DW * len) Hw0 ltac:(lia) ltac:(lia)).
      + rewrite Efd0. exact H01.
      + rewrite Efd0. lia.
      + lia.
    - intros s mo [-> ->]. split; [reflexivity | exact Ho1]. }
  intros [g1 r1]. apply mspec_pointwise.
  intros s2 mo2 [(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1]. cbn [fst snd] in *.
  assert (Hwsg1 : wsrc g -> wsrc g1) by (intros H; exact (Hws1 (wsrc_eq g g0 Hsi0 H))).
  rewrite Efd0 in H02, HC2, Hm1.
  assert (Hm01 : wmove (g_fd g) s0 s2) by exact (wmove_trans _ _ _ _ Hm0 Hm1).
  pose proof Hk1 as (_ & _ & Efd1 & _ & _ & _ & _ & _ & Esz1).
  rewrite Efd0 in Efd1.
  assert (Hsz1 : g_size g1 <> 0) by (rewrite (Esz1 Hsz0); exact Hsz0).
  assert (Hsr1 : src_ok g1 /\ room_ok g1).
  { destruct Hain1 as [E|E]; [split; [intros N; exfalso; exact (N E) | intros _ N; exfalso; exact (N E)]|].
    rewrite E. exact (conj Hso0 Hro0). }
  pose proof (skp_nn gfuel g1 (proj1 (proj2 Hw1))) as Hsk1.
  assert (Hfl1 : wflat g -> wflat g1).
  { intros Hf N. destruct Hain1 as [E|E]; [exfalso; exact (N E)|]. subst g1. unfold in_off. rewrite Hsi0.
    change (in_off g = 0). apply Hf. rewrite <- Ea0. exact N. }
  destruct Hr1 as [Er1|Er1]; subst r1.
  2:{ change (-1 =? -1) with true. cbv iota. apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [| exact Hwsg1].
      unfold write_post. cbn [fst snd].
      split; [exact Ho2|]. split; [exact Hw1|]. split; [exact (skeep_trans g g0 g1 Hsk0 Hk1)|]. split; [exact H02|].
      split; [lia|]. split; [left; reflexivity|]. split; [exact (proj1 Hsr1)|]. split; [exact (proj2 Hsr1)|].
      split; [lia|]. split; [lia|]. split; [exact Hm01 | exact Hfl1]. }
  change (0 =? -1) with false. cbv iota.
  destruct (Z.ltb_spec len (g_size g1)) as [Hlt|Hge].
  - (* small: into [in] *)
    eapply mspec_bind.
    { eapply mspec_pre.
      - apply (mw_wbuf_loop_s gfuel Y g1 s2 C buf len Hw1 Hsz1 (proj1 Hsr1) (proj2 Hsr1) ltac:(lia) ltac:(lia)).
        + assert (0 <= (if s_ain (g_strm g1) =? 0 then 0 else 1) <= 1)
            by (destruct (s_ain (g_strm g1) =? 0); cbv iota; lia).
          lia.
        + rewrite Efd1. exact H02.
        + rewrite Efd1. lia.
        + exact HW.
      - intros s mo [-> ->]. split; [reflexivity | exact Ho2]. }
    intros [g2 f2]. apply mspec_pointwise.
    intros s3 mo3 [(Ho3 & Hw2 & Hk2 & H03 & HC3 & Ef & Hso2 & Hro2 & Hp2 & Hm2 & Hfl2) Hws2]. cbn [fst snd] in *.
    subst f2.
    rewrite Efd1 in H03, HC3, Hm2. cbv iota.
    apply mspec_ret. intros s mo [-> ->]. cbn [fst snd]. split; [| intros _; exact Hws2].
    unfold write_post. cbn [fst snd].
    pose proof (skp_w g1 g2 Hk2) as Hskp2.
    split; [exact Ho3|]. split; [exact Hw2|].
    split; [exact (skeep_trans g g1 g2 (skeep_trans g g0 g1 Hsk0 Hk1) (skeep_w g1 g2 Hk2))|].
    split; [exact H03|]. split; [exact HC3|]. split; [right; reflexivity|]. split; [exact Hso2|].
    split; [exact Hro2|]. split; [lia|]. split; [lia|].
    split; [exact (wmove_trans _ _ _ _ Hm01 Hm2) | intros Hf; exact (Hfl2 (Hfl1 Hf))].
  - (* large: the pending input, then straight from the caller's buffer *)
    eapply mspec_bind with (Q1 := fun p s mo =>
        snd p = 0 /\ own_g (hblk (Some (fst p)) ++ Y) s mo /\ wc_ok (fst p) /\ wkeep g1 (fst p)
        /\ g_size (fst p) <> 0 /\ s_ain (g_strm (fst p)) = 0 /\ wr_roomb s (g_fd g) 0 = true
        /\ flen s (g_fd g) + obound (fst p) + DW * len <= C /\ x_pos (g_x (fst p)) = x_pos (g_x g1)
        /\ wmove (g_fd g) s0 s).
    { destruct (Z.eqb_spec (s_ain (g_strm g1)) 0) as [Ea|Na]; cbn [negb].
      - apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
        split; [reflexivity|]. split; [exact Ho2|]. split; [exact Hw1|]. split; [apply wkeep_refl|].
        split; [exact Hsz1|]. split; [exact Ea|]. split; [exact H02|]. split; [lia|]. split; [reflexivity | exact Hm01].
      - eapply mspec_conseq.
        { apply (mw_gz_comp Y g1 s2 (C - DW * len) Z_NO_FLUSH Hw1 ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia)).
          - destruct Hw1 as (_ & Hok1 & _ & _ & _ & _ & Hsr1' & _). destruct Hok1 as (_ & _ & _ & _ & _ & H6 & _).
            pose proof ((proj2 Hsr1) Hsz1 Na). pose proof (proj1 Hsr1'). lia.
          - rewrite Efd1. exact H02.
          - rewrite Efd1. change (fcost FK Z_NO_FLUSH) with 0. change (rsv HB0 Z_NO_FLUSH) with 0. lia.
          - lia. }
        + intros s mo [-> ->]. split; [reflexivity | exact Ho2].
        + intros [g2 r2] s mo (Ho & Hw2 & Hk2 & H0' & HC' & Hr2 & Ha2 & Hf2 & Hsc2 & Hmc). cbn [fst snd] in *.
          rewrite Efd1 in H0', HC', Hmc.
          destruct Hr2 as [Er2|Er2]; [|exfalso; specialize (Hf2 Er2); lia]. subst r2.
          pose proof Hk2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ep2 & Es2).
          split; [reflexivity|]. split; [exact Ho|]. split; [exact Hw2|]. split; [exact (wkeep_comp g1 g2 Hk2)|].
          split; [rewrite (Es2 Hsz1); exact Hsz1|]. split; [exact Ha2|]. split; [exact H0'|]. split; [lia|].
          split; [exact Ep2 | exact (wmove_trans _ _ _ _ Hm01 Hmc)]. }
    intros [g2 r2]. apply mspec_pointwise.
    intros s3 mo3 (Er2 & Ho3 & Hw2 & Hk2 & Hsz2 & Ha2 & H03 & HC3 & Hp2 & Hm2). cbn [fst snd] in *. subst r2.
    change (0 =? -1) with false. cbv iota.
    destruct (wc_set_user g2 buf Hw2 Ha2) as (Hwu & Hobu & Hbu & Hku).
    eapply mspec_bind.
    { eapply mspec_pre.
      - apply (mw_wdir gfuel Y (set_src (SrcUser buf 0) g2) s3 C buf 0 len ltac:(lia) Hwu ltac:(exact Hsz2)
                 ltac:(exact Ha2) eq_refl ltac:(lia) ltac:(lia) ltac:(lia)).
        + change (x_pos (g_x g2) + len <= POS_MAX). lia.
        + change (wr_roomb s3 (g_fd g2) 0 = true). destruct Hk2 as (_ & _ & E & _). rewrite E, Efd1. exact H03.
        + rewrite Hobu. change (flen s3 (g_fd g2) + obound g2 + DW * len <= C).
          destruct Hk2 as (_ & _ & E & _). rewrite E, Efd1. exact HC3.
        + exact HW.
      - intros s mo [-> ->]. split; [reflexivity|]. rewrite Hbu. exact Ho3. }
    intros [g3 f3]. apply mspec_pointwise.
    intros s4 mo4 (Ho4 & Hw3 & Hk3 & H04 & HC4 & Ef & Ha3 & Hp3 & Hm3). cbn [fst snd] in *. subst f3.
    cbv iota. apply mspec_ret. intros s mo [-> ->]. cbn [fst snd]. split; [| intros _; exists 0; reflexivity].
    unfold write_post. cbn [fst snd].
    (* 1.4: next_in back at [in] after the direct loop *)
    destruct (wc_set_in0 g3 Hw3 Ha3) as (Hw3' & Hob3' & Hb3' & Hk3').
    assert (Hk23 : wkeep g1 (set_src (SrcIn 0) g3))
      by exact (wkeep_trans g1 g3 _ (wkeep_trans g1 g2 g3 Hk2 (wkeep_trans g2 _ g3 Hku Hk3)) Hk3').
    assert (Efd3 : g_fd (set_src (SrcUser buf 0) g2) = g_fd g)
      by (destruct Hk2 as (_ & _ & E & _); cbn; rewrite E; exact Efd1).
    rewrite Efd3 in H04, HC4, Hm3.
    pose proof (skp_w g1 _ Hk23) as Hskp3.
    change (x_pos (g_x (set_src (SrcUser buf 0) g2))) with (x_pos (g_x g2)) in Hp3.
    change (x_pos (g_x (set_src (SrcIn 0) g3))) with (x_pos (g_x g3)).
    split; [rewrite Hb3'; exact Ho4|]. split; [exact Hw3'|].
    split; [exact (skeep_trans g g1 _ (skeep_trans g g0 g1 Hsk0 Hk1) (skeep_w g1 _ Hk23))|].
    split; [exact H04|]. split; [rewrite Hob3'; exact HC4|]. split; [right; reflexivity|].
    split; [intros E; exfalso; exact (E Ha3)|]. split; [intros _ E; exfalso; exact (E Ha3)|]. split; [lia|].
    split; [lia|]. split; [exact (wmove_trans _ _ _ _ Hm2 Hm3) | intros _ N; exfalso; exact (N Ha3)].
Qed.

Lemma mw_gz_write : forall Y (g : G) s0 C buf len,
  wc_ok g -> src_ok g -> room_ok g -> 0 <= len < 2 ^ 31 -> len <= zlen buf ->
  x_pos (g_x g) + skp g + len <= POS_MAX ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g + DW * len <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_write gops gfuel g buf len)
        (write_post Y g s0 len C).
Proof.
  intros Y g s0 C buf len Hw Hso Hro Hl Hb Hp H0 HC HW.
  eapply mspec_conseq; [apply (mw_gz_write_s Y g s0 C buf len Hw Hso Hro Hl Hb Hp H0 HC HW)| intros s mo H; exact H|].
  intros r s mo [H _]. exact H.
Qed.

End Write.
