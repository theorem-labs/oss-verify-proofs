(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWZero — gz_zero and a pending seek on the instance

    [GzWrite.gz_zero g] (1.4: no length; it compresses the pending skip's zeros, gz_init first when nothing is
    allocated), its loop [gz_zero_loop], and [gz_seek_pending] (a pending skip's zeros, before a write, a flush or a
    close).  1.4's loop hands gz_comp [min(skip, size)] zeros, then counts the zeros it consumed (all of them: gz_comp
    leaves avail_in = 0) in x.pos and takes them off the skip (the ghost seek follows, set_skip14).
    - [mw_gz_zero]: over own_g of the handle's blocks, with [wc_ok], the position's room for the skip and the cap
      [flen + obound g <= C] ([obound] already counts the skip's zeros), nothing reaches [unr]; the result is 0 (no
      input pending, x.pos grown by the skip, no skip left) or -1 (gz_init failed, nothing moved), [wc_ok] again, and
      the file plus [obound] of the result under the cap.
    - [mw_seek_pending]: the same when a skip is pending, else nothing; x.pos plus the pending skip does not grow.
    Each round's zeros are counted twice for a moment (as input and as skip): gz_comp gets the cap [C + DW * k],
    whose writes stay below [C] ([MWCompTop.mw_gz_comp_sk]). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import MState ITree Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzMW Require Import MWFrame MWMove MWLoops MWError MWInit MWComp MWCompTop.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** What a write call keeps of the handle besides x.pos (gz_comp's [comp_keep] without it). *)
Definition wkeep {ptr DS IS : Type} (g g' : gzst ptr DS IS) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g
  /\ g_want g' = g_want g /\ g_direct g' = g_direct g /\ g_level g' = g_level g /\ g_strategy g' = g_strategy g
  /\ g_skip g' = g_skip g /\ g_seek g' = g_seek g /\ (g_size g <> 0 -> g_size g' = g_size g).

Lemma wkeep_refl : forall {ptr DS IS : Type} (g : gzst ptr DS IS), wkeep g g.
Proof. intros. repeat split; auto. Qed.

Lemma wkeep_trans : forall {ptr DS IS : Type} (g1 g2 g3 : gzst ptr DS IS), wkeep g1 g2 -> wkeep g2 g3 -> wkeep g1 g3.
Proof.
  intros ptr DS IS g1 g2 g3 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11)
         (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  repeat split; try congruence. intros E. rewrite B11, A11; [reflexivity | exact E | rewrite A11; exact E].
Qed.

Lemma wkeep_comp : forall {DS IS : Type} (g g' : gzst gptr DS IS), comp_keep g g' -> wkeep g g'.
Proof.
  intros DS IS g g' (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12). repeat split; auto.
Qed.

Lemma zlen_zrep : forall k c, 0 <= k -> zlen (zrep k c) = k.
Proof. intros k c Hk. unfold zlen, zrep. rewrite repeat_length. lia. Qed.

Lemma skp_law : forall {DS IS : Type} (g : gzst gptr DS IS), gz_ok g -> skp g = g_skip g.
Proof.
  intros DS IS g Hok. unfold skp.
  destruct Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk & Hse & _).
  rewrite Hse. destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; cbn; [lia | reflexivity].
Qed.

Section Zero.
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
Local Notation rsv := (rsv HB0).
Local Notation mw_gz_comp :=
  (mw_gz_comp dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
              i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge HRESET DINIT).
Local Notation mw_gz_comp_sk :=
  (mw_gz_comp_sk dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                 i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge HRESET
                 DINIT).
Local Notation mw_init_step :=
  (mw_init_step dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                i_reset i_end gfuel dsinv dlive dbud HB0 DW DINIT).

Lemma DW_pos : 1 <= DW.
Proof. lia. Qed.

(** What gz_zero keeps of the handle (1.4: it clears the skip, so [wkeep] without the skip and the seek). *)
Definition skeep (g g' : G) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g
  /\ g_want g' = g_want g /\ g_direct g' = g_direct g /\ g_level g' = g_level g /\ g_strategy g' = g_strategy g
  /\ (g_size g <> 0 -> g_size g' = g_size g).

Lemma zkeep_refl : forall g, skeep g g.
Proof. intros g. repeat split; auto. Qed.

Lemma zkeep_trans : forall g1 g2 g3, skeep g1 g2 -> skeep g2 g3 -> skeep g1 g3.
Proof.
  intros g1 g2 g3 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9) (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  repeat split; try congruence. intros E. rewrite B9, A9; [reflexivity | exact E | rewrite A9; exact E].
Qed.

Lemma zkeep_w : forall g g', wkeep g g' -> skeep g g'.
Proof. intros g g' (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11). repeat split; auto. Qed.

(** gz_zero's post (and its loop's): [wc_ok] and the cap, 0 or -1, no input pending; on 0, x.pos grown by the skip
    and no skip left; x.pos plus the pending skip never grows. *)
Definition zero_post (Y : list bptr) (g : G) (s0 : GSt) (C : Z) (r : G * Z) (s : GSt) (mo : Model) : Prop :=
  own_g (hblk (Some (fst r)) ++ Y) s mo /\ wc_ok (fst r) /\ skeep g (fst r)
  /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound (fst r) <= C
  /\ (snd r = 0 \/ snd r = -1) /\ s_ain (g_strm (fst r)) = 0
  /\ (snd r = 0 -> x_pos (g_x (fst r)) = x_pos (g_x g) + skp g /\ g_skip (fst r) = 0 /\ g_seek (fst r) = 0)
  /\ x_pos (g_x g) <= x_pos (g_x (fst r)) /\ x_pos (g_x (fst r)) + skp (fst r) <= x_pos (g_x g) + skp g
  /\ wmove (g_fd g) s0 s.

(** [in]'s bytes replaced by as many (the first round's zeros). *)
Lemma wc_set_inb : forall (g : G) bs, wc_ok g -> s_ain (g_strm g) = 0 -> zlen bs = zlen (b_data (g_in g)) ->
  wc_ok (set_inb bs g) /\ obound (set_inb bs g) = obound g /\ hblk (Some (set_inb bs g)) = hblk (Some g)
  /\ wkeep g (set_inb bs g) /\ x_pos (g_x (set_inb bs g)) = x_pos (g_x g) /\ s_ain (g_strm (set_inb bs g)) = 0
  /\ g_size (set_inb bs g) = g_size g.
Proof.
  intros g bs (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw) Ha Hl.
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int in *;
            destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17
                             & O18 & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag);
            assert (Hin : g_size g <> 0 -> zlen bs = (if g_mode g =? GZ_READ then 1 else 2) * g_size g)
              by (intros E; rewrite Hl; exact (O22 E));
            cbn -[POS_MAX]; repeat split; try assumption; lia|].
    split; [exact Hfr|]. split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hz|].
    split; [split; [exact (proj1 Hsr) | intros E; exfalso; exact (E Ha)]|]. split; [exact Hfd | exact Hsw].
  - split; [reflexivity|]. split; [apply hblk_same; repeat split|].
    split; [repeat split; auto|]. split; [reflexivity|]. split; [exact Ha | reflexivity].
Qed.

(** A round's input: [k] zeros pending at [in]'s start (x.pos and the skip as they were). *)
Lemma wc_zin : forall (g : G) k, wc_ok g -> g_size g <> 0 -> s_ain (g_strm g) = 0 -> 0 <= k <= g_size g ->
  let g2 := set_src (SrcIn 0) (set_ain k g) in
  wc_ok g2 /\ obound g2 <= obound g + DW * k /\ hblk (Some g2) = hblk (Some g) /\ wkeep g g2
  /\ x_pos (g_x g2) = x_pos (g_x g) /\ s_ain (g_strm g2) = k /\ g_size g2 = g_size g /\ skp g2 = skp g.
Proof.
  intros g k Hw Hs Ha Hk g2.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  pose proof (O22 Hs) as Hin. rewrite Hm in Hin. cbn in Hin.
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int in *; unfold g2; cbn -[POS_MAX]; repeat split; try assumption; lia|].
    split; [split; [intros E; exfalso; exact (Hs E) | exact (proj2 Hfr)]|].
    split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hz|].
    split; [split; [exact (Z.le_refl 0) | intros _; unfold src_room, g2; cbn -[POS_MAX]; lia]|].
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
      rewrite E2, E0. pose proof DW_pos. destruct (g_direct g =? 0); cbv iota; nia. }
    split; [apply hblk_same; repeat split|].
    split; [unfold g2; repeat split; auto|]. split; [reflexivity|]. split; [reflexivity|].
    split; reflexivity.
Qed.

(** A round's end: the [k] zeros consumed go to x.pos and come off the skip (the ghost seek follows). *)
Lemma wc_zout : forall (g : G) k, wc_ok g -> s_ain (g_strm g) = 0 -> 0 <= k <= g_skip g ->
  x_pos (g_x g) + g_skip g <= POS_MAX ->
  let g4 := set_skip14 (g_skip g - k) (set_pos (x_pos (g_x g) + k) g) in
  wc_ok g4 /\ obound g4 + DW * k = obound g /\ hblk (Some g4) = hblk (Some g) /\ skeep g g4
  /\ x_pos (g_x g4) = x_pos (g_x g) + k /\ s_ain (g_strm g4) = 0 /\ g_size g4 = g_size g
  /\ g_skip g4 = g_skip g - k /\ skp g4 = g_skip g - k.
Proof.
  intros g k Hw Ha Hk Hp g4.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof (skp_law g Hok) as Hsk.
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  assert (Hsk4 : skp g4 = g_skip g - k).
  { unfold skp, g4, set_skip14. cbn [g_seek g_skip set_seek set_skip set_pos set_x].
    destruct (Z.eqb_spec (g_skip g - k) 0) as [E|E]; cbn; lia. }
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int, POS_MAX in *; unfold g4, set_skip14; cbn; repeat split; try assumption; try lia|].
    split; [exact Hfr|]. split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hz|].
    split; [exact Hsr|]. split; [exact Hfd | exact Hsw].
  - split.
    { pose proof (obound_skp gfuel dbud HB0 DW g g4 eq_refl eq_refl eq_refl eq_refl eq_refl) as E.
      rewrite Hsk4, Hsk, Z.mul_sub_distr_l in E. lia. }
    split; [apply hblk_same; repeat split|].
    split; [unfold g4, set_skip14; repeat split; auto|]. split; [reflexivity|]. split; [exact Ha|].
    split; [reflexivity|]. split; [reflexivity | exact Hsk4].
Qed.

(** The loop, from any round; it never fails (its gz_comp runs past gz_init). *)
(** wr_api's slot 3, next_in in [in] even with no input pending. *)
Definition wsrc (g : G) : Prop := exists off, s_src (g_strm g) = SrcIn off.

Lemma wsrc_adv : forall (g g' : G) a, s_src (g_strm g') = src_adv (s_src (g_strm g)) a -> wsrc g -> wsrc g'.
Proof. intros g g' a E [off Ho]. rewrite Ho in E. exists (off + a). exact E. Qed.

Lemma wsrc_eq : forall (g g' : G), s_src (g_strm g') = s_src (g_strm g) -> wsrc g -> wsrc g'.
Proof. intros g g' E [off Ho]. exists off. rewrite E. exact Ho. Qed.

(** zlib 1.4: the zeros' loop leaves next_in in [in] (each round sets it there). *)
Lemma mw_zero_loop_s : forall (n : nat) Y (g : G) s0 C first,
  wc_ok g -> g_size g <> 0 -> s_ain (g_strm g) = 0 -> x_pos (g_x g) + g_skip g <= POS_MAX ->
  g_skip g + 8 <= 8 * Z.of_nat n ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_zero_loop gops gfuel n g first)
        (fun r s mo => (zero_post Y g s0 C r s mo /\ snd r = 0) /\ wsrc (fst r)).
Proof.
  induction n as [|n IH]; intros Y g s0 C first Hw Hs Ha Hp Hn H0 HC HW.
  { exfalso. pose proof Hw as (_ & Hok & _). destruct Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                                 & _ & Hsk & _). cbn in Hn. lia. }
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof (skp_law g Hok) as Hsk.
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  assert (Hs8 : 8 <= g_size g) by lia.
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof DW_pos as HDW.
  cbn [gz_zero_loop]. cbn [gbind gret gunr gzops]. cbv zeta.
  set (k := if g_size g >? g_skip g then g_skip g else g_size g).
  assert (Hk : 0 <= k <= g_skip g /\ k <= g_size g /\ (g_skip g - k <> 0 -> k = g_size g)).
  { unfold k. destruct (Z.gtb_spec (g_size g) (g_skip g)); lia. }
  destruct Hk as (Hka & Hkb & Hkc).
  set (g1 := if first then set_inb (lput (b_data (g_in g)) 0 (zrep k 0)) g else g).
  assert (Hg1 : wc_ok g1 /\ obound g1 = obound g /\ hblk (Some g1) = hblk (Some g) /\ wkeep g g1
                /\ x_pos (g_x g1) = x_pos (g_x g) /\ s_ain (g_strm g1) = 0 /\ g_size g1 = g_size g).
  { unfold g1. destruct first; cbv iota.
    - apply wc_set_inb; [exact Hw | exact Ha|]. apply (mw_lput_len gfuel); [lia|]. rewrite zlen_zrep by lia.
      rewrite Hm in O22. cbn in O22. rewrite (O22 Hs). lia.
    - split; [exact Hw|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply wkeep_refl|].
      split; [reflexivity|]. split; [exact Ha | reflexivity]. }
  destruct Hg1 as (Hw1 & Hob1 & Hb1 & Hk1 & Hp1 & Ha1 & Hs1).
  assert (Esk1 : g_skip g1 = g_skip g) by (destruct Hk1 as (_ & _ & _ & _ & _ & _ & _ & _ & E & _); exact E).
  assert (Esk1' : skp g1 = skp g)
    by (rewrite (skp_law g1 (proj1 (proj2 Hw1))), Hsk; exact Esk1).
  destruct (wc_zin g1 k Hw1 ltac:(lia) Ha1 ltac:(lia)) as (Hw2 & Hob2 & Hb2 & Hk2 & Hp2 & Ha2 & Hs2 & Hsp2).
  set (g2 := set_src (SrcIn 0) (set_ain k g1)) in *.
  assert (Hfd2 : g_fd g2 = g_fd g)
    by (destruct Hk1 as (_ & _ & A & _); destruct Hk2 as (_ & _ & B & _); congruence).
  eapply mspec_bind.
  { eapply mspec_pre.
    - apply (mw_gz_comp_sk Y g2 s0 (C + DW * k) Z_NO_FLUSH Hw2 ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia) ltac:(lia)).
      + rewrite Hfd2. exact H0.
      + rewrite Hfd2. change (fcost FK Z_NO_FLUSH) with 0. change (rsv Z_NO_FLUSH) with 0. nia.
      + rewrite Hsp2, Esk1', Hsk. nia.
    - intros s mo [-> Ho]. split; [reflexivity|]. rewrite Hb2, Hb1. exact Ho. }
  intros [g3 r3]. apply mspec_pointwise.
  intros s1 mo1 (Ho3 & Hw3 & Hk3 & H03 & HC3 & Hr3 & Ha3 & Hf3 & Hsc3 & Hm3). cbn [fst snd] in *.
  rewrite Hfd2 in H03, HC3, Hm3.
  pose proof Hk3 as (_ & _ & Efd3 & _ & _ & _ & _ & _ & Esk3 & Ese3 & Ep3 & Es3).
  rewrite Hfd2 in Efd3.
  assert (Hk13 : wkeep g g3) by exact (wkeep_trans g g2 g3 (wkeep_trans g g1 g2 Hk1 Hk2) (wkeep_comp g2 g3 Hk3)).
  assert (Esk3' : g_skip g3 = g_skip g) by (destruct Hk13 as (_ & _ & _ & _ & _ & _ & _ & _ & E & _); exact E).
  assert (Ep3' : x_pos (g_x g3) = x_pos (g_x g)) by (rewrite Ep3, Hp2, Hp1; reflexivity).
  destruct Hr3 as [Er|Er]; subst r3.
  2:{ (* gz_comp past gz_init does not fail *)
      exfalso. pose proof (Hf3 eq_refl) as Z2. rewrite Hs2, Hs1 in Z2. exact (Hs Z2). }
  rewrite Ha3, Z.sub_0_r. change (0 =? -1) with false. cbv iota.
  destruct (wc_zout g3 k Hw3 Ha3 ltac:(lia) ltac:(rewrite Ep3', Esk3'; exact Hp))
    as (Hw4 & Hob4 & Hb4 & Hk4 & Hp4 & Ha4 & Hs4 & Esk4 & Hsp4).
  set (g4 := set_skip14 (g_skip g3 - k) (set_pos (x_pos (g_x g3) + k) g3)) in *.
  assert (Hs3 : g_size g3 = g_size g) by (rewrite (Es3 ltac:(rewrite Hs2, Hs1; exact Hs)), Hs2, Hs1; reflexivity).
  assert (Hkk : skeep g g4) by exact (zkeep_trans g g3 g4 (zkeep_w g g3 Hk13) Hk4).
  assert (Efd4 : g_fd g4 = g_fd g) by (destruct Hkk as (_ & _ & E & _); exact E).
  destruct (Z.eqb_spec (g_skip g4) 0) as [E4|N4].
  - (* the skip is done *)
    apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
    split; [| exists (0 + s_ain (g_strm g2)); change (s_src (g_strm g3) = SrcIn (0 + s_ain (g_strm g2)));
              rewrite Hsc3; reflexivity].
    split; [|reflexivity]. unfold zero_post. cbn [fst snd].
    split; [rewrite Hb4; exact Ho3|]. split; [exact Hw4|]. split; [exact Hkk|]. split; [exact H03|].
    split; [lia|]. split; [left; reflexivity|]. split; [exact Ha4|].
    split.
    { intros _. split; [rewrite Hp4, Ep3', Hsk; rewrite Esk4, Esk3' in E4; lia|]. split; [exact E4|].
      destruct Hw4 as (_ & Hok4 & _). destruct Hok4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                         & Hse4 & _).
      rewrite Hse4, E4. reflexivity. }
    split; [rewrite Hp4, Ep3'; lia|]. split; [rewrite Hp4, Ep3', Hsp4, Esk3', Hsk; lia | exact Hm3].
  - (* more zeros: the next round *)
    eapply mspec_conseq.
    { apply (IH Y g4 s1 C false Hw4).
      - rewrite Hs4, Hs3. exact Hs.
      - exact Ha4.
      - rewrite Hp4, Esk4, Ep3', Esk3'. lia.
      - rewrite Esk4, Esk3'. assert (Ek : k = g_size g) by (apply Hkc; rewrite <- Esk3', <- Esk4; exact N4). lia.
      - rewrite Efd4. exact H03.
      - rewrite Efd4. lia.
      - exact HW. }
    + intros s mo [-> ->]. split; [reflexivity|]. rewrite Hb4. exact Ho3.
    + intros r s mo [[(Ho & Hwr & Hkr & H0r & HCr & Hrr & Har & Hxr & Hpr & Hpr2 & Hmr) Hr0] Hws0].
      rewrite Efd4 in H0r, HCr, Hmr.
      split; [|exact Hws0].
      split; [|exact Hr0].
      split; [exact Ho|]. split; [exact Hwr|]. split; [exact (zkeep_trans g g4 _ Hkk Hkr)|].
      split; [exact H0r|]. split; [exact HCr|]. split; [exact Hrr|]. split; [exact Har|].
      split; [intros E; destruct (Hxr E) as (X1 & X2 & X3); split; [|split; [exact X2 | exact X3]];
              rewrite X1, Hsp4, Hp4, Ep3', Esk3', Hsk; lia|].
      split; [rewrite Hp4, Ep3' in Hpr; lia|].
      split; [rewrite Hsp4, Hp4, Ep3', Esk3' in Hpr2; rewrite Hsk; lia | exact (wmove_trans _ _ _ _ Hm3 Hmr)].
Qed.

Lemma mw_zero_loop : forall (n : nat) Y (g : G) s0 C first,
  wc_ok g -> g_size g <> 0 -> s_ain (g_strm g) = 0 -> x_pos (g_x g) + g_skip g <= POS_MAX ->
  g_skip g + 8 <= 8 * Z.of_nat n ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_zero_loop gops gfuel n g first)
        (fun r s mo => zero_post Y g s0 C r s mo /\ snd r = 0).
Proof.
  intros n Y g s0 C first Hw Hs Ha Hp Hn H0 HC HW.
  eapply mspec_conseq; [apply (mw_zero_loop_s n Y g s0 C first Hw Hs Ha Hp Hn H0 HC HW)| intros s mo H; exact H|].
  intros r s mo [H _]. exact H.
Qed.

(** gz_zero: gz_init when nothing is allocated, the pending input compressed, then the loop.  zlib 1.4: next_in in
    [in] before, so after. *)
Lemma mw_gz_zero_s : forall Y (g : G) s0 C,
  wc_ok g -> x_pos (g_x g) + g_skip g <= POS_MAX -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_zero gops gfuel g)
        (fun r s mo => zero_post Y g s0 C r s mo /\ (wsrc g -> wsrc (fst r))).
Proof.
  intros Y g s0 C Hw Hp Ha31 H0 HC HW.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof (skp_law g Hok) as Hsk.
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof DW_pos as HDW.
  unfold gz_zero. cbn [gbind gret gunr gzops].
  eapply mspec_bind; [apply (mw_init_step Y g s0 Hw H0)|].
  intros [g0 r0]. apply mspec_pointwise.
  intros s1 mo1 (Ho1 & Hw0 & Hk0 & Hob0 & H01 & Hl1 & Hr0 & Hs0 & Ha0 & Hsi0 & Hm0). cbn [fst snd] in *.
  pose proof Hk0 as (_ & _ & Efd0 & _ & _ & _ & _ & _ & Esk0 & Ese0 & Ep0 & _).
  assert (Hsk0 : skp g0 = skp g) by (unfold skp; rewrite Esk0, Ese0; reflexivity).
  destruct Hr0 as [Er|Er]; subst r0.
  2:{ change (-1 =? -1) with true. cbv iota. apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [| exact (wsrc_eq g g0 Hsi0)].
      unfold zero_post. cbn [fst snd].
      split; [exact Ho1|]. split; [exact Hw0|]. split; [exact (zkeep_w g g0 (wkeep_comp g g0 Hk0))|].
      split; [exact H01|]. split; [lia|]. split; [right; reflexivity|]. split; [exact (Ha0 eq_refl)|].
      split; [intros E; discriminate E|].
      split; [rewrite Ep0; lia | split; [rewrite Ep0, Hsk0; lia | exact Hm0]]. }
  change (0 =? -1) with false. cbv iota.
  destruct (Hs0 eq_refl) as [Hsz0 Ea0].
  (* the pending input first *)
  eapply mspec_bind with (Q1 := fun p s mo =>
      (snd p = -1 /\ zero_post Y g s0 C p s mo /\ (wsrc g -> wsrc (fst p)))
      \/ (snd p = 0 /\ own_g (hblk (Some (fst p)) ++ Y) s mo /\ wc_ok (fst p) /\ comp_keep g (fst p)
          /\ g_size (fst p) <> 0 /\ s_ain (g_strm (fst p)) = 0 /\ wr_roomb s (g_fd g) 0 = true
          /\ flen s (g_fd g) + obound (fst p) <= C /\ wmove (g_fd g) s0 s)).
  { destruct (Z.eqb_spec (s_ain (g_strm g0)) 0) as [Ea|Na].
    - cbn [negb]. apply mspec_ret. intros s mo [-> ->]. right. cbn [fst snd].
      split; [reflexivity|]. split; [exact Ho1|]. split; [exact Hw0|]. split; [exact Hk0|]. split; [exact Hsz0|].
      split; [exact Ea|]. split; [exact H01|]. split; [lia | exact Hm0].
    - cbn [negb]. eapply mspec_conseq.
      { apply (mw_gz_comp Y g0 s1 C Z_NO_FLUSH Hw0 ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia) ltac:(lia)).
        - rewrite Efd0. exact H01.
        - rewrite Efd0. change (fcost FK Z_NO_FLUSH) with 0. change (rsv Z_NO_FLUSH) with 0. lia.
        - lia. }
      + intros s mo [-> ->]. split; [reflexivity | exact Ho1].
      + intros [g1 r1] s mo (Ho & Hw1 & Hk1 & H0' & HC' & Hr1 & Ha1 & Hf1 & Hsc1 & Hm1). cbn [fst snd] in *.
        rewrite Efd0 in H0', HC', Hm1.
        pose proof Hk1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ep1 & Es1).
        destruct Hr1 as [Er1|Er1]; subst r1.
        * right. cbn [fst snd]. split; [reflexivity|]. split; [exact Ho|]. split; [exact Hw1|].
          split; [exact (comp_keep_trans g g0 g1 Hk0 Hk1)|]. split; [rewrite (Es1 Hsz0); exact Hsz0|].
          split; [exact Ha1|]. split; [exact H0'|]. split; [lia | exact (wmove_trans _ _ _ _ Hm0 Hm1)].
        * exfalso. pose proof (Hf1 eq_refl) as Z2. exact (Hsz0 Z2). }
  intros [g1 r1]. apply mspec_pointwise. intros s2 mo2 Hcase.
  destruct Hcase as [[Er1 [Hpost Hws1]]|[Er1 (Ho2 & Hw1 & Hk1 & Hsz1 & Ha1 & H02 & HC2 & Hm2)]]; cbn [fst snd] in *;
    subst r1.
  { change (-1 =? -1) with true. cbv iota. apply mspec_ret. intros s mo [-> ->]. exact (conj Hpost Hws1). }
  change (0 =? -1) with false. cbv iota.
  pose proof Hk1 as (_ & _ & Efd1 & _ & _ & _ & _ & _ & Esk1 & Ese1 & Ep1 & _).
  assert (Hsk1 : skp g1 = skp g) by (unfold skp; rewrite Esk1, Ese1; reflexivity).
  pose proof (skp_law g1 (proj1 (proj2 Hw1))) as Hsk1'.
  eapply mspec_conseq.
  { apply (mw_zero_loop_s gfuel Y g1 s2 C true Hw1 Hsz1 Ha1 ltac:(rewrite Ep1, Esk1; exact Hp)).
    - rewrite Esk1. unfold POS_MAX in *. lia.
    - rewrite Efd1. exact H02.
    - rewrite Efd1. exact HC2.
    - exact HW. }
  - intros s mo [-> ->]. split; [reflexivity | exact Ho2].
  - intros r s mo [[(Ho & Hwr & Hkr & H0r & HCr & Hrr & Har & Hxr & Hpr & Hpr2 & Hmr) Hr0] Hws].
    rewrite Efd1 in H0r, HCr, Hmr.
    split; [| intros _; exact Hws].
    split; [exact Ho|]. split; [exact Hwr|].
    split; [exact (zkeep_trans g g1 _ (zkeep_w g g1 (wkeep_comp g g1 Hk1)) Hkr)|].
    split; [exact H0r|]. split; [exact HCr|]. split; [exact Hrr|]. split; [exact Har|].
    split; [intros E; destruct (Hxr E) as (X1 & X2 & X3); split; [rewrite X1, Ep1, Hsk1; reflexivity | split; assumption]|].
    split; [rewrite Ep1 in Hpr; exact Hpr|].
    split; [rewrite Ep1, Hsk1 in Hpr2; exact Hpr2 | exact (wmove_trans _ _ _ _ Hm2 Hmr)].
Qed.

Lemma mw_gz_zero : forall Y (g : G) s0 C,
  wc_ok g -> x_pos (g_x g) + g_skip g <= POS_MAX -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_zero gops gfuel g)
        (zero_post Y g s0 C).
Proof.
  intros Y g s0 C Hw Hp Ha31 H0 HC HW.
  eapply mspec_conseq; [apply (mw_gz_zero_s Y g s0 C Hw Hp Ha31 H0 HC HW)| intros s mo H; exact H|].
  intros r s mo [H _]. exact H.
Qed.

(* ------------------------------------------------------------------------- *)
(* A pending seek                                                            *)
(* ------------------------------------------------------------------------- *)

(** gz_seek_pending's post: [wc_ok] and the cap, 0 or -1, no skip pending on 0 (-1 only from gz_init, with the skip
    as it was), x.pos not lowered and x.pos plus the pending skip not raised; no input pending, or the handle as it
    was (no skip was pending). *)
Definition seek_post (Y : list bptr) (g : G) (s0 : GSt) (C : Z) (r : G * Z) (s : GSt) (mo : Model) : Prop :=
  own_g (hblk (Some (fst r)) ++ Y) s mo /\ wc_ok (fst r) /\ skeep g (fst r)
  /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound (fst r) <= C
  /\ (snd r = 0 \/ snd r = -1) /\ (snd r = 0 -> g_seek (fst r) = 0 /\ g_skip (fst r) = 0)
  /\ x_pos (g_x g) <= x_pos (g_x (fst r)) /\ x_pos (g_x (fst r)) + skp (fst r) <= x_pos (g_x g) + skp g
  /\ (s_ain (g_strm (fst r)) = 0 \/ fst r = g) /\ wmove (g_fd g) s0 s.

Lemma mw_seek_pending_s : forall Y (g : G) s0 C,
  wc_ok g -> x_pos (g_x g) + skp g <= POS_MAX -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_seek_pending gops gfuel g)
        (fun r s mo => seek_post Y g s0 C r s mo /\ (wsrc g -> wsrc (fst r))).
Proof.
  intros Y g s0 C Hw Hp Ha31 H0 HC HW.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof (skp_law g Hok) as Hsk.
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  unfold gz_seek_pending.
  destruct (Z.eqb_spec (g_skip g) 0) as [Es|Ns]; cbn [negb].
  - cbn [gret gzops]. apply mspec_ret. intros s mo [-> Ho]. cbn [fst snd].
    split; [| intros H; exact H].
    unfold seek_post. cbn [fst snd].
    split; [exact Ho|]. split; [exact Hw|]. split; [repeat split; auto|]. split; [exact H0|]. split; [exact HC|].
    split; [left; reflexivity|].
    split; [intros _; split; [rewrite O17; destruct (Z.eqb_spec (g_skip g) 0); [reflexivity | lia] | exact Es]|].
    split; [lia|]. split; [lia|].
    split; [right; reflexivity | apply wmove_refl].
  - eapply mspec_conseq.
    { apply (mw_gz_zero_s Y g s0 C Hw ltac:(rewrite <- Hsk; exact Hp) Ha31 H0 HC HW). }
    + intros s mo [-> Ho]. split; [reflexivity | exact Ho].
    + intros r s mo [(Ho & Hwr & Hkr & H0r & HCr & Hrr & Har & Hxr & Hpr & Hpr2 & Hmr) Hws]. split; [| exact Hws].
      unfold seek_post.
      split; [exact Ho|]. split; [exact Hwr|]. split; [exact Hkr|].
      split; [exact H0r|]. split; [exact HCr|]. split; [exact Hrr|].
      split; [intros E; destruct (Hxr E) as (_ & X2 & X3); split; [exact X3 | exact X2]|].
      split; [exact Hpr|]. split; [exact Hpr2|]. split; [left; exact Har | exact Hmr].
Qed.

Lemma mw_seek_pending : forall Y (g : G) s0 C,
  wc_ok g -> x_pos (g_x g) + skp g <= POS_MAX -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_seek_pending gops gfuel g)
        (seek_post Y g s0 C).
Proof.
  intros Y g s0 C Hw Hp Ha31 H0 HC HW.
  eapply mspec_conseq; [apply (mw_seek_pending_s Y g s0 C Hw Hp Ha31 H0 HC HW)| intros s mo H; exact H|].
  intros r s mo [H _]. exact H.
Qed.

End Zero.
