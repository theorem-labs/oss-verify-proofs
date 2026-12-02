(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWApi — the write half's API rows on the instance (gzio model side, D's write half)

    MApiS's rows ([api_s k hd m]) for gzputc, gzputs, gzfwrite, gzflush, gzsetparams and gzprintf, and gzclose's
    write arm, at the write side's [obound] and [wcost] (MWCompTop) and at the handle invariant's deflate fact
    [hd_dsinv] built from the deflate laws' [dsinv], [dbud] and [dlive].  Also [ob_laws_inst], MApiS's laws of
    [obound] / [wcost] that the other rows take.  A write handle's [h_ok] carries the flat clause (pending
    input starts at [in]), which gzprintf needs and every row gives back.
    - [h_ok_wa] / [wa_h_ok]: a write handle's [h_ok] is GzMW's [wc_ok], no caller buffer pending
      ([src_ok], [room_ok]) and x.pos not negative ([wa_ok]), plus the fd's room and the cap.
    - [row_same]: a call that returns the handle and the state as they were; [row_post]: a write call's result
      under the call's cost, which every row's main path ends with.
    - Each row's main path runs with the cap [flen s0 fd + obound g + wcost k], so w_grow and the row's own cap
      [C] both follow. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import MState ITree Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzClose GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzM Require Import MOwn MHandle MApiS MRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzMW Require Import MWFrame MWMove MWLoops MWError MWInit MWComp MWCompTop
  MWZero MWWrite.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** A step that leaves the fd table and the file system alone leaves the fd's room and its file's length. *)
Lemma ghost_eq_wr : forall s0 s fd n, gs_fds s = gs_fds s0 -> gs_fs s = gs_fs s0 ->
  wr_roomb s fd n = wr_roomb s0 fd n /\ flen s fd = flen s0 fd.
Proof.
  intros s0 s fd n Ed Ef. unfold wr_roomb, only_fd, flen, gfd. rewrite Ed, Ef. split; reflexivity.
Qed.

(** gzprintf's two NULs, then its text and a NUL, at [nx] (past the pending input) in [in]: [in]'s length kept. *)
Lemma printf_inb1_len : forall l nx sz, 0 <= nx <= sz -> 1 <= sz -> zlen l = 2 * sz ->
  zlen (lset1 (lset1 l (nx + sz - 1) 0) nx 0) = zlen l.
Proof.
  intros l nx sz Hn Hs Hl. unfold lset1.
  assert (H1 : zlen (lput l (nx + sz - 1) [0]) = zlen l)
    by (apply (mw_lput_len O); [lia | change (zlen [0]) with 1; lia]).
  rewrite (mw_lput_len O (lput l (nx + sz - 1) [0]) nx [0]); [exact H1 | lia | rewrite H1; change (zlen [0]) with 1; lia].
Qed.

Lemma printf_inb2_len : forall l nx sz (out : list Z), 0 <= nx <= sz -> 1 <= sz -> zlen l = 2 * sz ->
  zlen (lput (lset1 (lset1 l (nx + sz - 1) 0) nx 0) nx (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0]))
  = zlen l.
Proof.
  intros l nx sz out Hn Hs Hl.
  pose proof (printf_inb1_len l nx sz Hn Hs Hl) as H1.
  assert (Ht : zlen (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0]) <= sz).
  { unfold zlen. rewrite length_app, length_firstn. cbn [length]. lia. }
  rewrite (mw_lput_len O); [exact H1 | lia | rewrite H1; lia].
Qed.

Section Api.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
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
Local Notation wcost := (wcost FK HB0 DW).   (* MWCompTop's wcost takes HB0 (rsv) *)
Local Notation wc_ok := (wc_ok dsinv dlive dbud).
Local Notation comp_post := (comp_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation seek_post := (seek_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation write_post := (write_post dblocks iblocks dsinv dlive dbud HB0 DW).
Local Notation mw_gz_comp :=
  (mw_gz_comp dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
              i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge HRESET DINIT).
Local Notation mw_seek_pending :=
  (mw_seek_pending dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                   i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
                   HRESET DINIT).
Local Notation mw_gz_write :=
  (mw_gz_write dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
               i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
               HRESET DINIT).
Local Notation mw_seek_pending_s :=
  (mw_seek_pending_s dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                   i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
                   HRESET DINIT).
Local Notation mw_gz_write_s :=
  (mw_gz_write_s dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
               i_reset i_end gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL HB0 DW HB0_nn DW_ge
               HRESET DINIT).
Local Notation mw_gz_error :=
  (mw_gz_error dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
               i_reset i_end).
Local Notation mw_init_step :=
  (mw_init_step dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                i_reset i_end gfuel dsinv dlive dbud HB0 DW DINIT).

(** The handle invariant's deflate fact ([MHandle.z_ok]'s [dsinv (g_reset g =? 0)]): the deflate laws' invariant,
    the budget not negative, and live while no reset is pending. *)
Definition hd_dsinv (b : bool) (d : DS) : Prop := dsinv d /\ 0 <= dbud d /\ (b = true -> dlive d = true).

Local Notation h_ok := (h_ok hd_dsinv obound).
Local Notation h_own := (h_own dblocks iblocks hd_dsinv obound).

Lemma DW_pos2 : 1 <= DW.
Proof. lia. Qed.

Lemma wcost_ge : forall k, 0 <= k -> DW * k <= wcost k /\ 0 <= wcost k.
Proof. intros k Hk. unfold MWCompTop.wcost. split; nia. Qed.

(* ------------------------------------------------------------------------- *)
(* The handle invariant of a write handle                                    *)
(* ------------------------------------------------------------------------- *)

(** wr_api's slot 3 holds with no input pending too, so the second conjunct is
    [wsrc] (next_in in [in]), which gives 1.3.1's [src_ok] ([wsrc_src]). *)
Definition wa_ok (g : G) : Prop := wc_ok g /\ wsrc g /\ room_ok g /\ 0 <= x_pos (g_x g) /\ wflat g.

Lemma wsrc_src : forall g : G, wsrc g -> src_ok g.
Proof. intros g H _. exact H. Qed.

Lemma h_ok_wa : forall s (g : G) C, g_mode g = GZ_WRITE -> h_ok s (Some g) C ->
  wa_ok g /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound g <= C /\ C < WFILE_MAX.
Proof.
  intros s g C Hm Hok.
  destruct (h_ok_Some _ _ _ _ _ Hok) as (Hso & Hwr & _ & _ & Hgok & Hz & Hf).
  destruct (Hwr Hm) as (Hfr & Hro & Hsin & Hmsg & Hout & Hfl & _).
  destruct Hz as (Hz1 & Hz2 & Hio & Hsw & Hxp & _).
  destruct Hf as (Hfd & Hfw & _). destruct (Hfw Hm) as (H0 & HC & HW).
  pose proof Hgok as Hg. unfold gz_ok in Hg.
  destruct Hg as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                  & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  split; [|split; [exact H0 | split; [exact HC | exact HW]]].
  split; [|split; [exact Hsin | split; [exact Hro | split; [exact (Hxp Hm) | exact Hfl]]]].
  split; [exact Hm|]. split; [exact Hgok|]. split; [exact Hfr|]. split; [exact Hmsg|]. split; [exact Hout|].
  split.
  { split; [exact Hz1|]. intros d Ed. destruct (Hz2 d Ed) as (Hi & Hb & Hl). split; [exact Hi|]. split; [exact Hb|].
    intros Er. apply Hl. apply Z.eqb_eq. exact Er. }
  split.
  { split; [exact Hio|]. intros Ha. destruct (Hso Ha) as [off Hs].
    assert (Hsz : g_size g <> 0) by (intros E; exact (Ha (proj1 (proj1 Hfr E)))).
    assert (Eo : in_off g = off) by (unfold in_off; rewrite Hs; reflexivity).
    apply (proj2 (src_room_in g off Hs)).
    pose proof (Hro Hsz Ha) as Hr. pose proof (O22 Hsz) as Hl. rewrite Hm in Hl. cbn in Hl. lia. }
  split; [exact Hfd | exact Hsw].
Qed.

Lemma wa_h_ok : forall s (g : G) C, wa_ok g -> wr_roomb s (g_fd g) 0 = true -> flen s (g_fd g) + obound g <= C ->
  C < WFILE_MAX -> h_ok s (Some g) C.
Proof.
  intros s g C ((Hm & Hgok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & (Hio & Hsr) & Hfd & Hsw) & Hso & Hro & Hxp & Hfl) H0 HC
    HW.
  apply h_ok_intro.
  - exact (wsrc_src g Hso).
  - intros _. split; [exact Hfr|]. split; [exact Hro|]. split; [exact Hso|]. split; [exact Hmsg|].
    split; [exact Hout| split; [exact Hfl | exact Hsw]].
  - intros Hr. exfalso. rewrite Hm in Hr. discriminate Hr.
  - right. exact Hm.
  - exact Hgok.
  - split; [exact Hz1|].
    split; [intros d Ed; destruct (Hz2 d Ed) as (Hi & Hb & Hl); split; [exact Hi|]; split; [exact Hb|];
            intros E; apply Hl; apply Z.eqb_eq; exact E|].
    split; [exact Hio|]. split; [exact Hsw|].
    split; [intros _; exact Hxp| intros Hr; exfalso; rewrite Hm in Hr; discriminate Hr].
  - split; [exact Hfd|].
    split; [intros _; split; [exact H0|]; split; [exact HC | exact HW]|].
    intros Hr. exfalso. rewrite Hm in Hr. discriminate Hr.
Qed.

(** No caller buffer pending bounds the pending input. *)
Lemma wa_ain31 : forall (g : G), wa_ok g -> s_ain (g_strm g) < 2 ^ 31.
Proof.
  intros g ((Hm & Hgok & Hfr & _ & _ & _ & (Hio & _) & _ & _) & _ & Hro & _).
  pose proof Hgok as Hg. unfold gz_ok in Hg.
  destruct Hg as (_ & _ & _ & _ & _ & O6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O19 & _).
  destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E]; [lia|].
  assert (Hs : g_size g <> 0) by (intros Z0; exact (E (proj1 (proj1 Hfr Z0)))).
  pose proof (Hro Hs E). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* MApiS's laws of obound / wcost                                            *)
(* ------------------------------------------------------------------------- *)

Lemma ob_laws_inst : @ob_laws DS IS obound wcost.
Proof.
  constructor.
  - intros g g' Ed Es Er Est Ex Ese Esk. apply obound_frame; [exact Ed | exact Es | exact Er | exact Est | exact Ex|].
    unfold skp. rewrite Ese, Esk. reflexivity.
  - intros g Hsk.
    pose proof (obound_skp gfuel dbud HB0 DW g (set_seek 0 g) eq_refl eq_refl eq_refl eq_refl eq_refl) as E.
    change (skp (set_seek 0 g)) with 0 in E.
    assert (0 <= skp g) by (unfold skp; destruct (g_seek g =? 0); cbv iota; lia).
    pose proof DW_pos2. nia.
  - intros g k Hk.
    pose proof (obound_skp gfuel dbud HB0 DW (set_seek 0 g) (set_skip k (set_seek 1 g)) eq_refl eq_refl eq_refl eq_refl
                  eq_refl) as E.
    change (skp (set_seek 0 g)) with 0 in E. change (skp (set_skip k (set_seek 1 g))) with k in E.
    unfold MWCompTop.wcost. lia.
  - intros k Hk. exact (proj2 (wcost_ge k Hk)).
  - intros k1 k2 Hk. unfold MWCompTop.wcost. pose proof DW_pos2. nia.
Qed.

Lemma ob_seek2 : forall (g : G) k j, 0 <= k -> 0 <= j <= k + (if g_seek g =? 0 then 0 else g_skip g) ->
  obound (set_skip j (set_seek 1 g)) <= obound g + wcost k.
Proof.
  intros g k j Hk Hj.
  pose proof (obound_skp gfuel dbud HB0 DW g (set_skip j (set_seek 1 g)) eq_refl eq_refl eq_refl eq_refl eq_refl)
    as E.
  change (skp (set_skip j (set_seek 1 g))) with j in E. fold (skp g) in Hj.
  pose proof DW_pos2 as HDW.
  assert (Hm : DW * j <= DW * (k + skp g)) by (apply Z.mul_le_mono_nonneg_l; lia).
  rewrite Z.mul_add_distr_l in Hm. unfold MWCompTop.wcost. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The rows' post                                                            *)
(* ------------------------------------------------------------------------- *)

(** A row's post at the result handle [f'] and state [s] (api_s's, from [f] at [s0]). *)
Definition rpost (Y : list bptr) (C : Z) (f : option G) (p : path) (s0 : GSt) (k : Z) (f' : option G) (s : GSt)
    (mo : Model) : Prop :=
  h_own Y C f' s mo /\ gz_step f f' k /\ w_grow obound wcost s0 s f f' k
  /\ (forall g, f = Some g -> gmove (g_fd g) p s0 s) /\ (f = None -> f' = None /\ gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).

Lemma row_same : forall Y C (f : option G) p s0 mo k, 0 <= k -> h_own Y C f s0 mo -> rpost Y C f p s0 k f s0 mo.
Proof.
  intros Y C f p s0 mo k Hk H. split; [exact H|]. split; [apply gz_step_same; exact Hk|].
  split; [intros g g' E1 E2 _; rewrite E1 in E2; injection E2 as <-; pose proof (wcost_ge k Hk); lia|].
  split; [intros g _; apply gmove_refl | intros E; split; [exact E | split; reflexivity]].
Qed.

(** A write call's result: the facts, the cost, x.pos not lowered, the ghost moved at the fd ([row_post'] keeps
    only the mode and the fd: gzsetparams changes the level and the strategy). *)
Lemma row_post' : forall Y C (g g' : G) p s0 s mo k,
  g_mode g = GZ_WRITE -> fd_on s0 (g_fd g) p -> C < WFILE_MAX -> 0 <= k ->
  own_g (hblk (Some g') ++ Y) s mo -> wa_ok g' -> g_mode g' = g_mode g -> g_fd g' = g_fd g ->
  wr_roomb s (g_fd g) 0 = true ->
  flen s (g_fd g) + obound g' <= flen s0 (g_fd g) + obound g + wcost k ->
  flen s0 (g_fd g) + obound g + wcost k <= C ->
  x_pos (g_x g) <= x_pos (g_x g') -> x_pos (g_x g') + skp g' <= x_pos (g_x g) + skp g + k ->
  wmove (g_fd g) s0 s -> rpost Y C (Some g) p s0 k (Some g') s mo.
Proof.
  intros Y C g g' p s0 s mo k Hm Hon HW Hk Ho Hwa Em Efd H0 Hgr HC Hp1 Hp2 Hmv.
  split.
  { split; [exact Ho|]. apply wa_h_ok; [exact Hwa | rewrite Efd; exact H0 | rewrite Efd; lia | exact HW]. }
  split.
  { split; [intros E; discriminate E|]. intros g1 g1' E1 E2. injection E1 as <-. injection E2 as <-.
    split; [exact Em|]. split; [exact Efd|]. unfold gz_used. fold (skp g') (skp g). split; lia. }
  split.
  { intros g1 g1' E1 E2 _. injection E1 as <-. injection E2 as <-. rewrite Efd. exact Hgr. }
  split; [intros g1 E1; injection E1 as <-; exact (proj1 (Hmv p Hon)) | intros E; discriminate E].
Qed.

Lemma row_post : forall Y C (g g' : G) p s0 s mo k,
  g_mode g = GZ_WRITE -> fd_on s0 (g_fd g) p -> C < WFILE_MAX -> 0 <= k ->
  own_g (hblk (Some g') ++ Y) s mo -> wa_ok g' -> skeep g g' -> wr_roomb s (g_fd g) 0 = true ->
  flen s (g_fd g) + obound g' <= flen s0 (g_fd g) + obound g + wcost k ->
  flen s0 (g_fd g) + obound g + wcost k <= C ->
  x_pos (g_x g) <= x_pos (g_x g') -> x_pos (g_x g') + skp g' <= x_pos (g_x g) + skp g + k ->
  wmove (g_fd g) s0 s -> rpost Y C (Some g) p s0 k (Some g') s mo.
Proof.
  intros Y C g g' p s0 s mo k Hm Hon HW Hk Ho Hwa Hsk.
  exact (row_post' Y C g g' p s0 s mo k Hm Hon HW Hk Ho Hwa (proj1 (proj2 Hsk)) (proj1 (proj2 (proj2 Hsk)))).
Qed.

(** The rows' facts at a write handle, from api_s's premises. *)
Lemma row_pre : forall Y C (g : G) p s0 mo k, g_mode g = GZ_WRITE -> 0 <= k ->
  gz_room (Some g) k -> (forall g0, Some g = Some g0 -> fd_on s0 (g_fd g0) p) -> w_cap obound wcost s0 (Some g) k C ->
  h_own Y C (Some g) s0 mo ->
  own_g (hblk (Some g) ++ Y) s0 mo /\ wa_ok g /\ wr_roomb s0 (g_fd g) 0 = true /\ fd_on s0 (g_fd g) p
  /\ x_pos (g_x g) + skp g + k <= POS_MAX /\ flen s0 (g_fd g) + obound g + wcost k <= C /\ C < WFILE_MAX.
Proof.
  intros Y C g p s0 mo k Hm Hk Hroom Hon Hcap (Ho & Hok).
  destruct (h_ok_wa s0 g C Hm Hok) as (Hwa & H0 & _ & HW).
  split; [exact Ho|]. split; [exact Hwa|]. split; [exact H0|]. split; [exact (Hon g eq_refl)|].
  split; [exact (Hroom g eq_refl)|]. split; [exact (Hcap g eq_refl Hm) | exact HW].
Qed.

(** gz_error keeps [again] (gz_ok's 26th conjunct reads it). *)
Lemma ger_again : forall (g : G) err msg q, g_again (gz_error_res g err msg q) = g_again g.
Proof.
  intros g err msg q. unfold gz_error_res.
  destruct (g_msg g) as [[p bs]|]; destruct ((err =? Z_OK) || (err =? Z_BUF_ERROR));
    destruct msg as [m|]; try destruct (err =? Z_MEM_ERROR); try destruct q as [q|]; reflexivity.
Qed.

(** gz_error on a write handle keeps the facts, the bound and what the rows ask to keep. *)
Lemma wa_gz_error : forall (g : G) err msg q, wa_ok g -> - 2 ^ 31 <= err < 2 ^ 31 ->
  let g' := gz_error_res g err msg q in
  wa_ok g' /\ obound g' = obound g /\ skeep g g' /\ x_pos (g_x g') = x_pos (g_x g) /\ skp g' = skp g
  /\ g_fd g' = g_fd g.
Proof.
  intros g err msg q ((Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & (Hio & Hsr) & Hfd & Hsw) & Hso & Hro & Hxp & Hfl)
    He g'.
  pose proof (ger_keep_res g err msg q) as
    (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12 & L13 & L14 & L15 & L16 & L17 & L18 & L19 & L20 & L21
     & L22).
  destruct (ger_err g err msg q) as [Herr Hmsg'].
  fold g' in L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16, L17, L18, L19, L20, L21, L22,
    Herr, Hmsg'.
  assert (Hskp : skp g' = skp g) by (unfold skp; rewrite L20, L21; reflexivity).
  pose proof (ger_again g err msg q) as L23. fold g' in L23.
  split.
  - split.
    + split; [rewrite L5; exact Hm|].
      split.
      { unfold gz_ok, in_int, out_live in *.
        destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17
                         & O18 & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
        assert (Hh : 0 <= x_have (g_x g') < 2 ^ 31) by (destruct L4 as [E|E]; rewrite E; lia).
        assert (He' : - 2 ^ 31 <= g_err g' < 2 ^ 31) by (destruct Herr as [E|E]; rewrite E; unfold Z_MEM_ERROR; lia).
        rewrite L2, L3, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16, L17, L18, L19, L20, L21, L22, L23.
        repeat split; try assumption; try lia. }
      split; [unfold fresh_ok; rewrite L8, L12, L22, L11; exact Hfr|].
      split; [exact Hmsg'|].
      split; [unfold out_ok, comp_live; rewrite L2, L5, L8, L12, L22; exact Hout|].
      split; [unfold wz_ok, comp_live; rewrite L5, L8, L12, L19, L22; exact (conj Hz1 Hz2)|].
      split; [unfold src_room0, src_room, in_off; rewrite L10, L22; exact (conj Hio Hsr)|].
      split; [rewrite L6; exact Hfd | rewrite L8, L9; exact Hsw].
    + split; [unfold wsrc; rewrite L22; exact Hso|].
      split; [unfold room_ok, in_off; rewrite L8, L22; exact Hro|].
      split; [rewrite L3; exact Hxp | unfold wflat, in_off; rewrite L22; exact Hfl].
  - split; [apply obound_frame; [exact L12 | exact L8 | exact L19 | exact L22 | exact L2 | exact Hskp]|].
    split; [repeat split; auto|]. split; [exact L3|]. split; [exact Hskp | exact L6].
Qed.

(** a row's post from a handle [g1] that differs from [g] only as gz_error's result
    does (the mode, the fd, x.pos, the pending seek's count and the bound kept), at a state [s1] with [s0]'s ghost,
    is the row's post from [g] at [s0]. *)
Lemma rpost_lift : forall Y C (g g1 : G) p s0 s1 k f' s mo,
  g_mode g1 = g_mode g -> g_fd g1 = g_fd g -> x_pos (g_x g1) = x_pos (g_x g) -> skp g1 = skp g ->
  obound g1 = obound g -> flen s1 (g_fd g) = flen s0 (g_fd g) -> gs_fds s1 = gs_fds s0 -> gs_fs s1 = gs_fs s0 ->
  rpost Y C (Some g1) p s1 k f' s mo -> rpost Y C (Some g) p s0 k f' s mo.
Proof.
  intros Y C g g1 p s0 s1 k f' s mo Em Efd Ex Esk Eob Efl Ed Ef (Ho & (Hn & Hst) & Hgr & Hmv & _).
  split; [exact Ho|].
  split.
  { split; [intros E; discriminate (Hn E)|].
    intros g0 g'' E1 E2. injection E1 as <-.
    destruct (Hst g1 g'' eq_refl E2) as (A1 & A2 & A3 & A4).
    assert (Eu : gz_used g1 = gz_used g) by (unfold gz_used; fold (skp g1) (skp g); lia).
    split; [congruence|]. split; [congruence|]. rewrite Eu in A3. rewrite Ex in A4. split; assumption. }
  split.
  { intros g0 g'' E1 E2 Hw. injection E1 as <-.
    pose proof (Hgr g1 g'' eq_refl E2 ltac:(rewrite Em; exact Hw)) as H. rewrite Efd, Efl, Eob in H. exact H. }
  split; [| intros E; discriminate E].
  intros g0 E. injection E as <-.
  pose proof (Hmv g1 eq_refl) as H. rewrite Efd in H.
  assert (G01 : gmove (g_fd g) p s0 s1) by (split; [right; exact Ed | left; exact Ef]).
  exact (gmove_trans _ _ _ _ _ G01 H).
Qed.

(** zlib 1.4: every write entry first clears the error ([gz_error(state, Z_OK, NULL)]); a row proved from the
    cleared handle is the row from the handle itself. *)
Lemma row_lift : forall {A} Y C (g : G) p s0 mo0 k (B : G -> Monad.M GSt (option G * A)),
  g_mode g = GZ_WRITE -> 0 <= k -> h_own Y C (Some g) s0 mo0 ->
  gz_room (Some g) k -> gz_low1 (Some g) -> fd_on s0 (g_fd g) p -> w_cap obound wcost s0 (Some g) k C ->
  (forall (g' : G) s1 mo1, g_mode g' = GZ_WRITE -> h_own Y C (Some g') s1 mo1 -> gz_room (Some g') k ->
     gz_low1 (Some g') -> (forall g0, Some g' = Some g0 -> fd_on s1 (g_fd g0) p) ->
     w_cap obound wcost s1 (Some g') k C -> skeep g g' ->
     mspec (fun s mo => s = s1 /\ mo = mo1) (B g') (fun r s mo => rpost Y C (Some g') p s1 k (fst r) s mo)) ->
  mspec (fun s mo => s = s0 /\ mo = mo0) (gbind gops (gz_error gops g Z_OK None) B)
        (fun r s mo => rpost Y C (Some g) p s0 k (fst r) s mo).
Proof.
  intros A Y C g p s0 mo0 k B Hm Hk Hown Hroom Hlow Hon Hcap HB.
  destruct (row_pre Y C g p s0 mo0 k Hm Hk Hroom (fun g0 E => ltac:(injection E as <-; exact Hon)) Hcap Hown)
    as (Ho & Hwa & H0 & _ & Hp & HC & HW).
  set (R := fun s => gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).
  assert (HR : ghost_only R) by (intros s q H; exact H).
  eapply mspec_bind.
  { eapply mspec_pre; [apply (mw_gz_error Y g Z_OK None R HR (proj1 (proj2 (proj2 (proj2 (proj1 Hwa))))))|].
    intros s mo [-> ->]. split; [exact Ho | split; reflexivity]. }
  intros g'. apply mspec_pointwise. intros s1 mo1 (((q & ->) & Ho') & (Ed & Ef)).
  destruct (wa_gz_error g Z_OK None q Hwa ltac:(unfold Z_OK; lia)) as (Hwa' & Hob' & Hsk' & Hx' & Hskp' & Hfd').
  set (g1 := gz_error_res g Z_OK None q) in *.
  destruct (ghost_eq_wr s0 s1 (g_fd g) 0 Ed Ef) as [Er Efl].
  pose proof Hsk' as (_ & Em1 & _).
  assert (Hm1 : g_mode g1 = GZ_WRITE) by (rewrite Em1; exact Hm).
  pose proof (wcost_ge k Hk) as [_ Hwc0].
  eapply mspec_conseq.
  - apply (HB g1 s1 mo1 Hm1).
    + split; [exact Ho'|]. apply wa_h_ok; [exact Hwa' | rewrite Hfd', Er; exact H0 | rewrite Hfd', Efl, Hob'; lia
                                          | exact HW].
    + intros g0 E. injection E as <-. change (x_pos (g_x g1) + skp g1 + k <= POS_MAX). rewrite Hx', Hskp'. exact Hp.
    + intros g0 E. injection E as <-. rewrite Hx'. exact (Hlow g eq_refl).
    + intros g0 E. injection E as <-. rewrite Hfd'. exact (proj2 (wmove_same (g_fd g) s0 s1 Ed Ef p Hon)).
    + intros g0 E _. injection E as <-. rewrite Hfd', Efl, Hob'. exact (Hcap g eq_refl Hm).
    + exact Hsk'.
  - intros s mo H. exact H.
  - intros r s mo H. exact (rpost_lift Y C g g1 p s0 s1 k (fst r) s mo Em1 Hfd' Hx' Hskp' Hob' Efl Ed Ef H).
Qed.

(* ------------------------------------------------------------------------- *)
(* The rows                                                                  *)
(* ------------------------------------------------------------------------- *)

(** gzputs: gz_write of the string, or gz_error when its length is past INT_MAX. *)
Lemma gzputs_m : gzputs_s dblocks iblocks hd_dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                   d_end i_init2 i_inflate i_reset i_end gfuel.
Proof.
  unfold gzputs_s, api_s. intros str Y C f p s0 Hroom Hlow Hon Hcap.
  assert (Hk : 0 <= zlen str) by (unfold zlen; lia).
  destruct f as [g|].
  2:{ cbn [gzputs gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (row_same Y C None p s0 mo _ Hk H). }
  unfold gzputs.
  destruct (not_writing g) eqn:Enw.
  { cbn [gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (row_same Y C (Some g) p s0 mo _ Hk H). }
  assert (Hm : g_mode g = GZ_WRITE)
    by (unfold not_writing in Enw; apply orb_false_iff in Enw as [E1 _]; apply negb_false_iff, Z.eqb_eq in E1;
        exact E1).
  apply mspec_pointwise. intros s1 mo1 [-> Hown0].
  (* zlib 1.4: gz_error(state, Z_OK, NULL) first ([row_lift]); the rest from the cleared handle *)
  apply (row_lift Y C g p s0 mo1 (zlen str) _ Hm Hk Hown0 Hroom Hlow (Hon g eq_refl) Hcap).
  intros g' s1' mo1' Hm' Hown' Hroom' Hlow' Hon' Hcap' _.
  clear dependent g. clear dependent s0. clear mo1.
  rename g' into g, s1' into s0, mo1' into mo1, Hm' into Hm, Hown' into Hown, Hroom' into Hroom, Hlow' into Hlow,
    Hon' into Hon, Hcap' into Hcap.
  cbv beta. cbn [gbind gret gzops].
  destruct (row_pre Y C g p s0 mo1 (zlen str) Hm Hk Hroom Hon Hcap Hown)
    as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (proj2 (proj2 (proj2 Hwa))) as [Hxp0 Hwf0].
  pose proof (wcost_ge (zlen str) Hk) as [Hwc Hwc0].
  pose proof (skp_nn gfuel g (proj1 (proj2 (proj1 Hwa)))) as Hsk.
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  cbv zeta. destruct (Z.gtb_spec (zlen str) INT_MAX) as [Hbig|Hsmall].
  - (* the length is past INT_MAX: gz_error *)
    set (R := fun s => gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).
    assert (HR : ghost_only R) by (intros s q H; exact H).
    eapply mspec_bind.
    { eapply mspec_pre; [apply (mw_gz_error Y g Z_STREAM_ERROR (Some msg_strlen_not_int) R HR
                                  (proj1 (proj2 (proj2 (proj2 (proj1 Hwa))))))|].
      intros s mo [-> ->]. split; [exact Ho | split; reflexivity]. }
    intros g'. apply mspec_ret. intros s mo (((q & ->) & Ho') & (Ed & Ef)).
    destruct (wa_gz_error g Z_STREAM_ERROR (Some msg_strlen_not_int) q Hwa ltac:(unfold Z_STREAM_ERROR; lia))
      as (Hwa' & Hob' & Hsk' & Hx' & Hskp' & Hfd').
    destruct (ghost_eq_wr s0 s (g_fd g) 0 Ed Ef) as [Er Efl].
    apply (row_post Y C g _ p s0 s mo (zlen str) Hm Hon' HW Hk Ho' Hwa' Hsk').
    + rewrite Er. exact H0.
    + rewrite Efl, Hob'. lia.
    + exact HC.
    + lia.
    + rewrite Hx', Hskp'. lia.
    + apply wmove_same; assumption.
  - (* gz_write of the string *)
    eapply mspec_bind.
    { eapply mspec_pre.
      - apply (mw_gz_write_s Y g s0 (flen s0 (g_fd g) + obound g + wcost (zlen str)) str (zlen str)
                 (proj1 Hwa) (wsrc_src g (proj1 (proj2 Hwa))) (proj1 (proj2 (proj2 Hwa)))
                 ltac:(unfold INT_MAX in Hsmall; lia) ltac:(lia) Hp H0 ltac:(lia) ltac:(lia)).
      - intros s mo [-> ->]. split; [reflexivity | exact Ho]. }
    intros [g' put]. apply mspec_ret.
  intros s mo [(Ho' & Hw' & Hsk' & H0' & HC' & Hput & Hso' & Hro' & Hx1 & Hx2 & Hm' & Hfl') Hws'].
    cbn [fst snd] in *.
    assert (Hwa' : wa_ok g')
      by (split; [exact Hw'|]; split; [exact (Hws' (proj1 (proj2 Hwa)))|]; split; [exact Hro'|];
        split; [lia | exact (Hfl' Hwf0)]).
    exact (row_post Y C g g' p s0 s mo (zlen str) Hm Hon' HW Hk Ho' Hwa' Hsk' H0' HC' HC Hx1 Hx2 Hm').
Qed.

(** gzfwrite: gz_write of [size * nitems] bytes (no overflow at the row's premises). *)
Lemma gzfwrite_m' : forall buf sz n, 0 <= sz -> 0 <= n -> sz * n <= zlen buf -> sz * n < 2 ^ 31 ->
  api_s dblocks iblocks hd_dsinv obound wcost (sz * n) hd1 (fun f => gzfwrite gops gfuel buf sz n f).
Proof.
  unfold api_s. intros buf sz n Hsz Hn Hb Hb31 Y C f p s0 Hroom Hlow Hon Hcap.
  assert (Hk : 0 <= sz * n) by nia.
  destruct f as [g|].
  2:{ cbn [gzfwrite gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (row_same Y C None p s0 mo _ Hk H). }
  unfold gzfwrite.
  destruct (not_writing g) eqn:Enw.
  { cbn [gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (row_same Y C (Some g) p s0 mo _ Hk H). }
  assert (Hm : g_mode g = GZ_WRITE)
    by (unfold not_writing in Enw; apply orb_false_iff in Enw as [E1 _]; apply negb_false_iff, Z.eqb_eq in E1;
        exact E1).
  apply mspec_pointwise. intros s1 mo1 [-> Hown0].
  (* zlib 1.4: gz_error(state, Z_OK, NULL) first ([row_lift]); the rest from the cleared handle *)
  apply (row_lift Y C g p s0 mo1 (sz * n) _ Hm Hk Hown0 Hroom Hlow (Hon g eq_refl) Hcap).
  intros g' s1' mo1' Hm' Hown' Hroom' Hlow' Hon' Hcap' _.
  clear dependent g. clear dependent s0. clear mo1.
  rename g' into g, s1' into s0, mo1' into mo1, Hm' into Hm, Hown' into Hown, Hroom' into Hroom, Hlow' into Hlow,
    Hon' into Hon, Hcap' into Hcap.
  cbv beta. cbn [gbind gret gzops].
  cbv zeta.
  replace ((n * sz) mod 2 ^ 64) with (sz * n) by (rewrite Z.mod_small by lia; lia).
  replace (negb (sz =? 0) && negb (sz * n / sz =? n)) with false.
  2:{ destruct (Z.eqb_spec sz 0) as [E|E]; [reflexivity|].
      replace (sz * n / sz) with n by (rewrite Z.mul_comm, Z.div_mul by exact E; reflexivity).
      rewrite Z.eqb_refl. reflexivity. }
  cbv iota.
  destruct (Z.eqb_spec (sz * n) 0) as [E0|N0].
  { apply mspec_ret. intros s mo [-> ->]. exact (row_same Y C (Some g) p s0 mo1 _ Hk Hown). }
  destruct (row_pre Y C g p s0 mo1 (sz * n) Hm Hk Hroom Hon Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (proj2 (proj2 (proj2 Hwa))) as [Hxp0 Hwf0].
  pose proof (wcost_ge (sz * n) Hk) as [Hwc Hwc0].
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  eapply mspec_bind.
  { eapply mspec_pre.
    - apply (mw_gz_write_s Y g s0 (flen s0 (g_fd g) + obound g + wcost (sz * n)) buf (sz * n)
               (proj1 Hwa) (wsrc_src g (proj1 (proj2 Hwa))) (proj1 (proj2 (proj2 Hwa))) ltac:(lia) Hb Hp H0 ltac:(lia)
               ltac:(lia)).
    - intros s mo [-> ->]. split; [reflexivity | exact Ho]. }
  intros [g' put]. apply mspec_ret.
  intros s mo [(Ho' & Hw' & Hsk' & H0' & HC' & Hput & Hso' & Hro' & Hx1 & Hx2 & Hm' & Hfl') Hws'].
  cbn [fst snd] in *.
  assert (Hwa' : wa_ok g')
    by (split; [exact Hw'|]; split; [exact (Hws' (proj1 (proj2 Hwa)))|]; split; [exact Hro'|];
        split; [lia | exact (Hfl' Hwf0)]).
  exact (row_post Y C g g' p s0 s mo (sz * n) Hm Hon' HW Hk Ho' Hwa' Hsk' H0' HC' HC Hx1 Hx2 Hm').
Qed.

(** After the pending seek: no caller buffer pending (nothing pending, or the handle as it was). *)
Lemma seek_wa : forall (g g1 : G), wa_ok g -> x_pos (g_x g) <= x_pos (g_x g1) -> wc_ok g1 ->
  (s_ain (g_strm g1) = 0 \/ g1 = g) -> (wsrc g -> wsrc g1) -> wa_ok g1.
Proof.
  intros g g1 Hwa Hx Hw1 [E|E] Hws.
  - split; [exact Hw1|]. split; [exact (Hws (proj1 (proj2 Hwa)))|]. split; [intros _ N; exfalso; exact (N E)|].
    split; [pose proof (proj1 (proj2 (proj2 (proj2 Hwa)))); lia | intros N; exfalso; exact (N E)].
  - subst g1. exact Hwa.
Qed.

(** gzflush: the pending seek's zeros, then gz_comp at the flush asked for (at most [9 * FK] of markers). *)
Lemma gzflush_m : gzflush_s dblocks iblocks hd_dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                    d_end i_init2 i_inflate i_reset i_end gfuel.
Proof.
  unfold gzflush_s, api_s. intros fl Y C f p s0 Hroom Hlow Hon Hcap.
  assert (Hk : 0 <= 0) by lia.
  destruct f as [g|].
  2:{ cbn [gzflush gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (row_same Y C None p s0 mo 0 Hk H). }
  unfold gzflush.
  destruct (not_writing g) eqn:Enw.
  { cbn [gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (row_same Y C (Some g) p s0 mo 0 Hk H). }
  assert (Hm : g_mode g = GZ_WRITE)
    by (unfold not_writing in Enw; apply orb_false_iff in Enw as [E1 _]; apply negb_false_iff, Z.eqb_eq in E1;
        exact E1).
  apply mspec_pointwise. intros s1 mo1 [-> Hown0].
  (* zlib 1.4: gz_error(state, Z_OK, NULL) first ([row_lift]); the rest from the cleared handle *)
  apply (row_lift Y C g p s0 mo1 0 _ Hm Hk Hown0 Hroom Hlow (Hon g eq_refl) Hcap).
  intros g' s1' mo1' Hm' Hown' Hroom' Hlow' Hon' Hcap' _.
  clear dependent g. clear dependent s0. clear mo1.
  rename g' into g, s1' into s0, mo1' into mo1, Hm' into Hm, Hown' into Hown, Hroom' into Hroom, Hlow' into Hlow,
    Hon' into Hon, Hcap' into Hcap.
  cbv beta. cbn [gbind gret gzops].
  destruct ((fl <? 0) || (fl >? Z_FINISH)) eqn:Efl.
  { apply mspec_ret. intros s mo [-> ->]. exact (row_same Y C (Some g) p s0 mo1 0 Hk Hown). }
  assert (Hfl : 0 <= fl <= Z_FINISH)
    by (apply orb_false_iff in Efl as [E1 E2]; rewrite Z.gtb_ltb in E2; apply Z.ltb_ge in E1, E2; lia).
  destruct (row_pre Y C g p s0 mo1 0 Hm Hk Hroom Hon Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (proj2 (proj2 (proj2 Hwa))) as [Hxp0 Hwf0].
  (* zlib 1.4: wcost carries a Z_FINISH's reserve ([rsv]: 3 * HB0) *)
  assert (Hw0 : wcost 0 = 9 * FK + 3 * HB0) by (unfold MWCompTop.wcost; lia).
  assert (Hrs : 0 <= rsv HB0 fl <= 3 * HB0) by (unfold rsv; destruct (fl =? Z_FINISH); lia).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g (proj1 (proj2 (proj1 Hwa)))) as Hsk.
  pose proof (fcost_rng FK FK_rng fl) as Hfc.
  set (C1 := flen s0 (g_fd g) + obound g).
  eapply mspec_bind.
  { eapply mspec_pre.
    - apply (mw_seek_pending_s Y g s0 C1 (proj1 Hwa) ltac:(lia) (wa_ain31 g Hwa) H0 ltac:(unfold C1; lia)
               ltac:(unfold C1; lia)).
    - intros s mo [-> ->]. split; [reflexivity | exact Ho]. }
  intros [g1 r1]. apply mspec_pointwise.
  intros s2 mo2 [(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1]. cbn [fst snd] in *.
  pose proof (skp_nn gfuel g1 (proj1 (proj2 Hw1))) as Hsk1.
  pose proof (seek_wa g g1 Hwa Hp1 Hw1 Hain1 Hws1) as Hwa1.
  pose proof Hk1 as (_ & _ & Efd1 & _).
  destruct Hr1 as [Er1|Er1]; subst r1.
  2:{ change (-1 =? -1) with true. cbv iota. apply mspec_ret. intros s mo [-> ->].
      apply (row_post Y C g g1 p s0 s2 mo2 0 Hm Hon' HW Hk Ho2 Hwa1 Hk1 H02); [unfold C1 in HC2; lia | exact HC | lia
                                                                                | lia | exact Hm1]. }
  change (0 =? -1) with false. cbv iota.
  eapply mspec_bind.
  { eapply mspec_pre.
    - apply (mw_gz_comp Y g1 s2 (C1 + 9 * FK + 3 * HB0) fl Hw1 ltac:(unfold Z_FINISH, Z_BLOCK in *; lia)
               (wa_ain31 g1 Hwa1)).
      + rewrite Efd1. exact H02.
      + rewrite Efd1. lia.
      + unfold C1. lia.
    - intros s mo [-> ->]. split; [reflexivity | exact Ho2]. }
  intros [g2 r2]. cbv beta iota. apply mspec_ret.
  intros s mo (Ho3 & Hw2 & Hk2 & H03 & HC3 & Hr2 & Ha2 & Hf2 & Hsc2 & Hm2). cbn [fst snd] in *.
  rewrite Efd1 in H03, HC3, Hm2.
  pose proof Hk2 as (_ & _ & _ & _ & _ & _ & _ & _ & K9 & K10 & Ep2 & _).
  assert (Hskp2 : skp g2 = skp g1) by (unfold skp; rewrite K9, K10; reflexivity).
  assert (Hwa2 : wa_ok g2).
  { split; [exact Hw2|]. split; [exact (wsrc_adv g1 g2 _ Hsc2 (proj1 (proj2 Hwa1)))|].
    split; [intros _ N; exfalso; exact (N Ha2)|].
    split; [lia | intros N; exfalso; exact (N Ha2)]. }
  apply (row_post Y C g g2 p s0 s mo 0 Hm Hon' HW Hk Ho3 Hwa2
           (skeep_trans g g1 g2 Hk1 (skeep_w g1 g2 (wkeep_comp g1 g2 Hk2))) H03).
  - unfold C1 in HC3. lia.
  - exact HC.
  - lia.
  - lia.
  - exact (wmove_trans _ _ _ _ Hm1 Hm2).
Qed.

(** gzputc: the pending seek's zeros, then the byte into [in] when there is room, else gz_write of it. *)
Lemma gzputc_m : gzputc_s dblocks iblocks hd_dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                   d_end i_init2 i_inflate i_reset i_end gfuel.
Proof.
  unfold gzputc_s, api_s. intros c Y C f p s0 Hroom Hlow Hon Hcap.
  assert (Hk : 0 <= 1) by lia.
  destruct f as [g|].
  2:{ cbn [gzputc gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (row_same Y C None p s0 mo 1 Hk H). }
  unfold gzputc.
  destruct (not_writing g) eqn:Enw.
  { cbn [gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (row_same Y C (Some g) p s0 mo 1 Hk H). }
  assert (Hm : g_mode g = GZ_WRITE)
    by (unfold not_writing in Enw; apply orb_false_iff in Enw as [E1 _]; apply negb_false_iff, Z.eqb_eq in E1;
        exact E1).
  apply mspec_pointwise. intros s1 mo1 [-> Hown0].
  (* zlib 1.4: gz_error(state, Z_OK, NULL) first ([row_lift]); the rest from the cleared handle *)
  apply (row_lift Y C g p s0 mo1 1 _ Hm Hk Hown0 Hroom Hlow (Hon g eq_refl) Hcap).
  intros g' s1' mo1' Hm' Hown' Hroom' Hlow' Hon' Hcap' _.
  clear dependent g. clear dependent s0. clear mo1.
  rename g' into g, s1' into s0, mo1' into mo1, Hm' into Hm, Hown' into Hown, Hroom' into Hroom, Hlow' into Hlow,
    Hon' into Hon, Hcap' into Hcap.
  cbv beta. cbn [gbind gret gzops].
  destruct (row_pre Y C g p s0 mo1 1 Hm Hk Hroom Hon Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (proj2 (proj2 (proj2 Hwa))) as [Hxp0 Hwf0].
  pose proof (wcost_ge 1 Hk) as [Hwc Hwc0].
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g (proj1 (proj2 (proj1 Hwa)))) as Hsk.
  set (C1 := flen s0 (g_fd g) + obound g).
  eapply mspec_bind.
  { eapply mspec_pre.
    - apply (mw_seek_pending_s Y g s0 C1 (proj1 Hwa) ltac:(lia) (wa_ain31 g Hwa) H0 ltac:(unfold C1; lia)
               ltac:(unfold C1; lia)).
    - intros s mo [-> ->]. split; [reflexivity | exact Ho]. }
  intros [g1 r1]. apply mspec_pointwise.
  intros s2 mo2 [(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1]. cbn [fst snd] in *.
  pose proof (skp_nn gfuel g1 (proj1 (proj2 Hw1))) as Hsk1.
  pose proof (seek_wa g g1 Hwa Hp1 Hw1 Hain1 Hws1) as Hwa1.
  pose proof Hk1 as (_ & _ & Efd1 & _).
  destruct Hr1 as [Er1|Er1]; subst r1.
  2:{ change (-1 =? -1) with true. cbv iota. apply mspec_ret. intros s mo [-> ->].
      apply (row_post Y C g g1 p s0 s2 mo2 1 Hm Hon' HW Hk Ho2 Hwa1 Hk1 H02); [unfold C1 in HC2; lia | exact HC | lia
                                                                                | lia | exact Hm1]. }
  change (0 =? -1) with false. cbv iota. cbv zeta.
  (* the slow path (no room in [in], or nothing allocated yet): gz_write of the byte *)
  assert (Hslow : mspec (fun s mo => s = s2 /\ mo = mo2)
            (gbind gops (gz_write gops gfuel g1 [Z.land c 255] 1)
               (fun x => match x with (g2, put) => gret gops (Some g2, if put =? 1 then Z.land c 255 else -1) end))
            (fun r s mo => rpost Y C (Some g) p s0 1 (fst r) s mo)).
  { cbn [gbind gret gzops]. eapply mspec_bind.
    { eapply mspec_pre.
      - apply (mw_gz_write_s Y g1 s2 (C1 + DW) [Z.land c 255] 1 Hw1 (wsrc_src g1 (proj1 (proj2 Hwa1)))
                 (proj1 (proj2 (proj2 Hwa1)))
                 ltac:(lia) ltac:(unfold zlen; cbn; lia) ltac:(lia) ltac:(rewrite Efd1; exact H02)
                 ltac:(rewrite Efd1; unfold C1 in *; lia) ltac:(unfold C1; lia)).
      - intros s mo [-> ->]. split; [reflexivity | exact Ho2]. }
    intros [g2 put]. cbv beta iota. apply mspec_ret.
    intros s mo [(Ho3 & Hw2 & Hsk2 & H03 & HC3 & Hput & Hso2 & Hro2 & Hx1 & Hx2 & Hm2 & Hfl2) Hws2].
    cbn [fst snd] in *.
    rewrite Efd1 in H03, HC3, Hm2.
    assert (Hwa2 : wa_ok g2)
      by (split; [exact Hw2|]; split; [exact (Hws2 (proj1 (proj2 Hwa1)))|]; split; [exact Hro2|];
          split; [lia | exact (Hfl2 (proj2 (proj2 (proj2 (proj2 Hwa1)))))]).
    apply (row_post Y C g g2 p s0 s mo 1 Hm Hon' HW Hk Ho3 Hwa2 (skeep_trans g g1 g2 Hk1 Hsk2) H03).
    - unfold C1 in HC3. lia.
    - exact HC.
    - lia.
    - lia.
    - exact (wmove_trans _ _ _ _ Hm1 Hm2). }
  destruct (Z.eqb_spec (g_size g1) 0) as [Es1|Ns1]; cbn [negb].
  { exact Hslow. }
  destruct (wc_wbuf_src dblocks iblocks gfuel dsinv dlive dbud HB0 DW g1 Hw1 Ns1 (wsrc_src g1 (proj1 (proj2 Hwa1)))
              (proj1 (proj2 (proj2 Hwa1))))
    as (Hw3 & Hob3 & Hb3 & Hk3 & Hp3 & Ha3 & Hs3 & Hsrc3 & Hhave & Hfull).
  set (g3 := if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1) in *.
  destruct (Z.ltb_spec (in_off g3 + s_ain (g_strm g3)) (g_size g3)) as [Hlt|Hge]; cbv iota.
  2:{ exact Hslow. }
  (* the fast path: the byte at the end of the pending input *)
  unfold lset1.
  destruct (wc_wcopy dblocks iblocks gfuel dsinv dlive dbud DK DK_pos HB0 DW HB0_nn DW_ge g3 [Z.land c 255] 1 Hw3
              ltac:(lia) Hsrc3 ltac:(lia) ltac:(lia) ltac:(unfold zlen; cbn; lia)
              ltac:(lia)) as (Hw4 & Hob4 & Hb4 & Hk4 & Hp4 & Ha4 & Hs4 & Hso4 & Hro4).
  set (g4 := set_pos (x_pos (g_x g3) + 1) (set_ain (s_ain (g_strm g3) + 1)
               (set_inb (lput (b_data (g_in g3)) (in_off g3 + s_ain (g_strm g3)) [Z.land c 255]) g3))) in *.
  apply mspec_ret. intros s mo [-> ->].
  assert (Ho4 : own_g (hblk (Some g4) ++ Y) s2 mo2) by (rewrite Hb4, Hb3; exact Ho2).
  assert (Hfl4 : wflat g4).
  { intros _. change (in_off g3 = 0). unfold g3.
    destruct (Z.eqb_spec (s_ain (g_strm g1)) 0) as [E|N];
      [reflexivity | exact (proj2 (proj2 (proj2 (proj2 Hwa1))) N)]. }
  assert (Hwa4 : wa_ok g4)
    by (split; [exact Hw4|]; split; [exact Hsrc3|]; split; [exact Hro4|]; split; [lia | exact Hfl4]).
  apply (row_post Y C g g4 p s0 s2 mo2 1 Hm Hon' HW Hk Ho4 Hwa4
           (skeep_trans g g1 g4 Hk1 (skeep_trans g1 g3 g4 (skeep_w g1 g3 Hk3) (skeep_w g3 g4 Hk4))) H02).
  - unfold C1 in HC2. lia.
  - exact HC.
  - lia.
  - pose proof (skp_w g3 g4 Hk4). pose proof (skp_w g1 g3 Hk3). lia.
  - exact Hm1.
Qed.

(* ------------------------------------------------------------------------- *)
(* gzclose's write arm                                                       *)
(* ------------------------------------------------------------------------- *)

(** deflateEnd frees the stream's blocks and leaves the ghost alone (MHandle's [d_end_ok], with a ghost frame). *)
Hypothesis DEND : forall X d (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g (dblk d ++ X) s mo /\ R s) (d_end d) (fun _ s mo => own_g X s mo /\ R s).

(** free of a block that may be absent. *)
Lemma mw_free_o : forall X (o : option gptr) (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g (oblk o ++ X) s mo /\ R s) (g_free o) (fun _ s mo => own_g X s mo /\ R s).
Proof.
  intros X [q|] R HR.
  - exact (g_free_spec_R X q R HR).
  - apply (g_free_none_spec (fun s mo => own_g X s mo /\ R s)).
Qed.

(** gz_error(state, Z_OK, NULL): the old message freed (none is kept with Z_MEM_ERROR), nothing allocated. *)
Lemma mw_gz_error_ok0 : forall X (g : G) (R : GSt -> Prop), ghost_only R -> msg_ok g ->
  mspec (fun s mo => own_g (oblk (option_map fst (g_msg g)) ++ X) s mo /\ R s) (gz_error gops g Z_OK None)
        (fun g' s mo => (own_g X s mo /\ R s) /\ g_self g' = g_self g /\ g_path g' = g_path g /\ g_fd g' = g_fd g).
Proof.
  intros X g R HR Hmsg. unfold gz_error. cbn [gbind gret gzops gfree gmalloc].
  destruct (g_msg g) as [[q bs]|] eqn:Em.
  - assert (Hne : g_err g <> Z_MEM_ERROR) by (intros E; rewrite (Hmsg E) in Em; discriminate).
    replace (negb (g_err g =? Z_MEM_ERROR)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hne).
    eapply mspec_bind with (Q1 := fun g1 s mo => g1 = set_msg None g /\ own_g X s mo /\ R s).
    { cbv iota. eapply mspec_bind; [apply (g_free_spec_R X q R HR)|].
      intros u. apply mspec_ret. intros s mo [Ho Hr]. split; [reflexivity | split; [exact Ho | exact Hr]]. }
    intros g1. apply mspec_pointwise. intros s1 mo1 [-> [Ho Hr]]. cbv zeta. apply mspec_ret. intros s mo [-> ->].
    split; [split; [exact Ho | exact Hr] | split; [reflexivity | split; reflexivity]].
  - apply mspec_bind_mret. cbv zeta. apply mspec_ret. intros s mo [Ho Hr].
    split; [split; [exact Ho | exact Hr] | split; [reflexivity | split; reflexivity]].
Qed.

(** gzclose_w on a write handle: the pending seek, the last member (gz_comp at Z_FINISH), the stream and the
    buffers freed, the path, the fd closed, the handle freed: MApiS's [gzclose_w_s] ([gzclose_w_m] below). *)
Lemma gzclose_w_m' : forall Y C (g : G) p s0,
  g_mode g = GZ_WRITE -> gz_room (Some g) 0 -> fd_on s0 (g_fd g) p -> w_cap obound wcost s0 (Some g) 0 C ->
  mspec (fun s mo => s = s0 /\ h_own Y C (Some g) s mo) (gzclose_w gops gfuel (Some g))
        (fun r s mo => own_g Y s mo /\ gs_fds s = fd_remove (gs_fds s0) (Z_to_bv 64 (g_fd g))
                       /\ (gs_fs s = gs_fs s0 \/ exists d, gs_fs s = fs_set (gs_fs s0) p d)).
Proof.
  intros Y C g p s0 Hm Hroom Hon Hcap.
  assert (Hon2 : forall g0, Some g = Some g0 -> fd_on s0 (g_fd g0) p) by (intros g0 E; injection E as <-; exact Hon).
  unfold gzclose_w. cbn [gbind gret gzops].
  replace (negb (g_mode g =? GZ_WRITE)) with false by (rewrite Hm, Z.eqb_refl; reflexivity). cbv iota.
  apply mspec_pointwise. intros s1 mo1 [-> Hown].
  destruct (row_pre Y C g p s0 mo1 0 Hm ltac:(lia) Hroom Hon2 Hcap Hown) as (Ho & Hwa & H0 & _ & Hp & HC & HW).
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (wcost_ge 0 ltac:(lia)) as [_ Hwc0].
  (* zlib 1.4: wcost carries a Z_FINISH's reserve ([rsv]: 3 * HB0), which gz_comp's Z_FINISH takes *)
  assert (Hw0 : wcost 0 = 9 * FK + 3 * HB0) by (unfold MWCompTop.wcost; lia).
  set (C1 := flen s0 (g_fd g) + obound g).
  (* the pending seek *)
  eapply mspec_bind.
  { eapply mspec_pre.
    - apply (mw_seek_pending_s Y g s0 C1 (proj1 Hwa) ltac:(lia) (wa_ain31 g Hwa) H0 ltac:(unfold C1; lia)
               ltac:(unfold C1; lia)).
    - intros s mo [-> ->]. split; [reflexivity | exact Ho]. }
  intros [g1 r1]. apply mspec_pointwise.
  intros s2 mo2 [(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1]. cbn [fst snd] in *.
  cbv beta iota zeta.
  pose proof (seek_wa g g1 Hwa Hp1 Hw1 Hain1 Hws1) as Hwa1.
  pose proof Hk1 as (_ & Em1 & Efd1 & _).
  (* the last member *)
  eapply mspec_bind.
  { eapply mspec_pre.
    - apply (mw_gz_comp Y g1 s2 (C1 + 3 * HB0) Z_FINISH Hw1 ltac:(unfold Z_FINISH, Z_BLOCK; lia) (wa_ain31 g1 Hwa1)).
      + rewrite Efd1. exact H02.
      + rewrite Efd1. change (fcost FK Z_FINISH) with 0. change (rsv HB0 Z_FINISH) with (3 * HB0). lia.
      + unfold C1. lia.
    - intros s mo [-> ->]. split; [reflexivity | exact Ho2]. }
  intros [g2 r2]. apply mspec_pointwise.
  intros s3 mo3 (Ho3 & Hw2 & Hk2 & H03 & HC3 & Hr2 & Ha2 & Hf2 & Hsc2 & Hm2). cbn [fst snd] in *.
  cbv beta iota zeta.
  rewrite Efd1 in Hm2.
  assert (Hm03 : wmove (g_fd g) s0 s3) by exact (wmove_trans _ _ _ _ Hm1 Hm2).
  pose proof Hk2 as (_ & Em2 & Efd2 & _).
  rewrite Efd1 in Efd2.
  pose proof Hw2 as (_ & _ & Hfr2 & Hmsg2 & _ & (Hz12 & _) & _ & Hfd2 & _).
  destruct (Hm03 p Hon) as [[Gfds Gfs] Hon3].
  set (R3 := fun s => gs_fds s = gs_fds s3 /\ gs_fs s = gs_fs s3).
  assert (HR3 : ghost_only R3) by (intros s q H; exact H).
  set (Rest := fst (g_self g2) :: fst (fst (g_path g2)) :: oblk (option_map fst (g_msg g2)) ++ Y).
  (* the stream and the buffers *)
  eapply mspec_bind with (Q1 := fun _ s mo => own_g Rest s mo /\ R3 s).
  { rewrite hblk_eq in Ho3.
    destruct (Z.eqb_spec (g_size g2) 0) as [Es|Ns]; cbn [negb].
    - destruct (proj1 Hfr2 Es) as [_ Ez]. rewrite Ez in Ho3. cbn [zblk app] in Ho3.
      apply mspec_ret. intros s mo [-> ->]. split; [|split; reflexivity].
      eapply own_g_perm; [|exact Ho3]. unfold Rest. solve_Permutation.
    - destruct (Z.eqb_spec (g_direct g2) 0) as [Ed|Nd].
      + assert (Hcl : comp_live g2) by (split; [exact Ns | split; [rewrite Em2, Em1; exact Hm | exact Ed]]).
        destruct (Hz12 Hcl) as [d Ez]. rewrite Ez in Ho3 |- *. cbn [zblk] in Ho3. cbv iota.
        eapply mspec_bind with (Q1 := fun _ s mo => own_g (oblk (b_ptr (g_in g2)) ++ Rest) s mo /\ R3 s).
        { eapply mspec_bind with (Q1 := fun _ s mo =>
              own_g (oblk (b_ptr (g_out g2)) ++ oblk (b_ptr (g_in g2)) ++ Rest) s mo /\ R3 s).
          { eapply mspec_bind.
            { eapply mspec_pre; [apply (DEND (oblk (b_ptr (g_out g2)) ++ oblk (b_ptr (g_in g2)) ++ Rest) d R3 HR3)|].
              intros s mo [-> ->]. split; [|split; reflexivity]. eapply own_g_perm; [|exact Ho3].
              unfold Rest. solve_Permutation. }
            intros u. apply mspec_ret. intros s mo H. exact H. }
          intros u. apply (mw_free_o (oblk (b_ptr (g_in g2)) ++ Rest) (b_ptr (g_out g2)) R3 HR3). }
        intros u. apply (mw_free_o Rest (b_ptr (g_in g2)) R3 HR3).
      + destruct (proj2 Hfr2 Nd) as [Eo Ez]. rewrite Ez, Eo in Ho3. cbn [zblk oblk app] in Ho3. cbv iota.
        apply mspec_bind_mret. cbv beta. eapply mspec_pre; [apply (mw_free_o Rest (b_ptr (g_in g2)) R3 HR3)|].
        intros s mo [-> ->]. split; [|split; reflexivity]. eapply own_g_perm; [|exact Ho3].
        unfold Rest. solve_Permutation. }
  intros u. apply mspec_pointwise. intros s4 mo4 [Ho4 [Efds4 Efs4]].
  (* gz_error(state, Z_OK, NULL) *)
  eapply mspec_bind.
  { eapply mspec_pre; [apply (mw_gz_error_ok0 (fst (g_self g2) :: fst (fst (g_path g2)) :: Y) g2 R3 HR3 Hmsg2)|].
    intros s mo [-> ->]. split; [|split; assumption]. eapply own_g_perm; [|exact Ho4]. unfold Rest. solve_Permutation. }
  intros g3. apply mspec_pointwise. intros s5 mo5 ((Ho5 & Efds5 & Efs5) & Es3 & Ep3 & Ef3).
  (* the path *)
  eapply mspec_bind.
  { eapply mspec_pre; [apply (g_free_spec_R (fst (g_self g2) :: Y) (fst (g_path g3)) R3 HR3)|].
    intros s mo [-> ->]. split; [|split; assumption]. eapply own_g_perm; [|exact Ho5]. rewrite Ep3. solve_Permutation. }
  intros u6. apply mspec_pointwise. intros s6 mo6 [Ho6 [Efds6 Efs6]].
  (* the fd *)
  assert (Hfd3 : fd_rangeb (g_fd g3) = true) by (rewrite Ef3; exact Hfd2).
  destruct Hon3 as (e & He & _).
  assert (He6 : gfd s6 (g_fd g3) = Some e) by (rewrite Ef3, Efd2; unfold gfd in *; rewrite Efds6; exact He).
  unfold c_close. cbn [gbind gret gsys_close gzops].
  eapply mspec_bind with (Q1 := fun _ s mo => own_g (fst (g_self g2) :: Y) s mo /\ s = close_ghost (g_fd g3) s6).
  { eapply mspec_bind.
    { eapply mspec_pre; [apply (g_sys_close_open (fst (g_self g2) :: Y) (g_fd g3) s6 e Hfd3 He6)|].
      intros s mo [-> ->]. split; [reflexivity | exact Ho6]. }
    intros r. cbv zeta. apply mspec_ret. intros s mo H. exact H. }
  intros rc. apply mspec_pointwise. intros s7 mo7 [Ho7 Es7].
  (* the handle *)
  set (R7 := fun s => gs_fds s = gs_fds s7 /\ gs_fs s = gs_fs s7).
  assert (HR7 : ghost_only R7) by (intros s q H; exact H).
  eapply mspec_bind.
  { eapply mspec_pre; [apply (g_free_spec_R Y (g_self g3) R7 HR7)|].
    intros s mo [-> ->]. split; [|split; reflexivity]. rewrite Es3. exact Ho7. }
  intros u8. apply mspec_ret. intros s mo (Ho8 & Efds8 & Efs8).
  split; [exact Ho8|].
  (* the ghost: the fd removed, the file as the writes left it *)
  rewrite Efds8, Efs8, Es7. unfold close_ghost. cbn [set_ghost gs_fds gs_fs].
  rewrite Ef3, Efd2, Efds6, Efs6.
  split.
  - destruct Gfds as [(e' & _ & E')|E']; rewrite E'; [apply remove_insert_same | reflexivity].
  - exact Gfs.
Qed.

(* ------------------------------------------------------------------------- *)
(* gzsetparams                                                               *)
(* ------------------------------------------------------------------------- *)

(** deflateParams pays no charge (' E3: its internal deflate(Z_BLOCK) writes within the budget), at
    any room, on a live or a finished stream. *)
Hypothesis HPARAMS : forall d ao lv st,
  dsinv d -> 0 <= ao < 2 ^ 31 ->
  let '(d', outb, rc) := d_params d ao lv st in
  dsinv d' /\ dblk d' = dblk d /\ zlen outb <= ao
  /\ 0 <= dbud d' /\ zlen outb + dbud d' <= dbud d
  /\ (dlive d = true -> dlive d' = true).

(** deflateParams' output into [out] and its new state. *)
Lemma wc_params : forall (g : G) d d' outb, wc_ok g -> comp_live g -> s_z (g_strm g) = ZDef d ->
  s_ain (g_strm g) = 0 -> dsinv d' -> dblk d' = dblk d -> zlen outb <= s_aout (g_strm g) -> 0 <= dbud d' ->
  zlen outb + dbud d' <= dbud d -> (dlive d = true -> dlive d' = true) ->
  let g2 := out_put outb (set_z (ZDef d') g) in
  wc_ok g2 /\ obound g2 <= obound g /\ hblk (Some g2) = hblk (Some g) /\ wkeep g g2
  /\ x_pos (g_x g2) = x_pos (g_x g) /\ s_ain (g_strm g2) = 0.
Proof.
  intros g d d' outb Hw Hcl Ez Ha Hi' Hdb Hob Hb' HE Hl g2.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & (Hio & Hsr) & Hfd & Hsw).
  pose proof Hcl as (Hs & _ & Hd).
  destruct (Hout Hcl) as (Hxn & Hao & Hna).
  destruct (Hz2 d Ez) as (Hi & Hb & Hlv).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  assert (Holv : out_live g) by (split; [exact Hs | right; exact Hd]).
  pose proof (O23 Holv) as Hol. rewrite Hm in Hol. cbn in Hol.
  assert (Hob0 : 0 <= zlen outb) by (unfold zlen; lia).
  assert (Hlen : zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)))
    by (apply (mw_lput_len gfuel); lia).
  split.
  - split; [exact Hm|].
    split.
    { unfold gz_ok, in_int, out_live in *. unfold g2.
      cbn -[POS_MAX zlen lput].
      rewrite Hlen. repeat split; try assumption; try lia. }
    split; [split; [intros E; exfalso; exact (Hs E) | intros E; exfalso; exact (E Hd)]|].
    split; [exact Hmsg|].
    split; [intros _; unfold g2; cbn -[zlen lput]; lia|].
    split.
    { split; [intros _; exists d'; reflexivity|]. intros d0 E0. unfold g2 in E0. cbn in E0. injection E0 as <-.
      split; [exact Hi'|]. split; [exact Hb' | intros Er; exact (Hl (Hlv Er))]. }
    split; [split; [exact Hio | intros E; exfalso; exact (E Ha)]|]. split; [exact Hfd | exact Hsw].
  - split.
    { (* zlib 1.4: obound carries a pending reset's reserve ([rbud]), which deflateParams keeps *)
      assert (E2 : obound g2 = (s_nout (g_strm g) + zlen outb - x_next (g_x g)) + 3 * dbud d' + rbud HB0 g + DW * 0
                               + DW * skp g).
      { unfold MWCompTop.obound, zbud, pend. unfold g2.
        replace (g_direct (out_put outb (set_z (ZDef d') g)) =? 0) with true
          by (symmetry; apply Z.eqb_eq; exact Hd).
        replace (g_size (out_put outb (set_z (ZDef d') g)) =? 0) with false
          by (symmetry; apply Z.eqb_neq; exact Hs).
        rewrite <- Ha. reflexivity. }
      assert (E0 : obound g = pend g + 3 * dbud d + rbud HB0 g + DW * 0 + DW * skp g).
      { unfold MWCompTop.obound, zbud. rewrite Hd, Ez, Ha.
        replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs). reflexivity. }
      rewrite E2, E0. unfold pend. lia. }
    split; [apply hblk_same; repeat split; cbn; unfold MHandle.dblk in *; rewrite Ez; cbn; exact Hdb|].
    split; [unfold g2; repeat split; auto|]. split; [reflexivity | exact Ha].
Qed.

(** The new level and strategy (ints). *)
Lemma wc_set_ls : forall (g : G) lv st, wc_ok g -> - 2 ^ 31 <= lv < 2 ^ 31 -> - 2 ^ 31 <= st < 2 ^ 31 ->
  wc_ok (set_strategy st (set_level lv g)).
Proof.
  intros g lv st (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw) Hlv Hst.
  split; [exact Hm|].
  split; [unfold gz_ok, in_int in *;
          destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17
                           & O18 & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag);
          cbn -[POS_MAX]; repeat split; try assumption; lia|].
  split; [exact Hfr|]. split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hz|].
  split; [exact Hsr|]. split; [exact Hfd | exact Hsw].
Qed.

(** gzsetparams: the pending seek, the pending input compressed at Z_BLOCK, then deflateParams; the new level and
    strategy kept: MApiS's [gzsetparams_s] ([gzsetparams_m] below). *)
Lemma gzsetparams_m' : forall lv st, - 2 ^ 31 <= lv < 2 ^ 31 -> - 2 ^ 31 <= st < 2 ^ 31 ->
  api_s dblocks iblocks hd_dsinv obound wcost 0 hd1 (fun f => gzsetparams gops gfuel f lv st).
Proof.
  unfold api_s. intros lv st Hlv Hst Y C f p s0 Hroom Hlow Hon Hcap.
  assert (Hk : 0 <= 0) by lia.
  destruct f as [g|].
  2:{ cbn [gzsetparams gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (row_same Y C None p s0 mo 0 Hk H). }
  unfold gzsetparams.
  destruct (not_writing g || negb (g_direct g =? 0)) eqn:Enw.
  { cbn [gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (row_same Y C (Some g) p s0 mo 0 Hk H). }
  apply orb_false_iff in Enw as [Enw Edir]. apply negb_false_iff, Z.eqb_eq in Edir.
  assert (Hm : g_mode g = GZ_WRITE)
    by (unfold not_writing in Enw; apply orb_false_iff in Enw as [E1 _]; apply negb_false_iff, Z.eqb_eq in E1;
        exact E1).
  apply mspec_pointwise. intros s1 mo1 [-> Hown0].
  (* zlib 1.4: gz_error(state, Z_OK, NULL) first ([row_lift]); the rest from the cleared handle *)
  apply (row_lift Y C g p s0 mo1 0 _ Hm Hk Hown0 Hroom Hlow (Hon g eq_refl) Hcap).
  intros g' s1' mo1' Hm' Hown' Hroom' Hlow' Hon' Hcap' Hsk'.
  assert (Edir' : g_direct g' = 0) by (destruct Hsk' as (_ & _ & _ & _ & _ & E & _); rewrite E; exact Edir).
  clear dependent g. clear dependent s0. clear mo1.
  rename g' into g, s1' into s0, mo1' into mo1, Hm' into Hm, Hown' into Hown, Hroom' into Hroom, Hlow' into Hlow,
    Hon' into Hon, Hcap' into Hcap, Edir' into Edir.
  cbv beta. cbn [gbind gret gzops].
  destruct ((lv =? g_level g) && (st =? g_strategy g)) eqn:Eeq.
  { apply mspec_ret. intros s mo [-> ->]. exact (row_same Y C (Some g) p s0 mo1 0 Hk Hown). }
  destruct (row_pre Y C g p s0 mo1 0 Hm Hk Hroom Hon Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof (proj2 (proj2 (proj2 Hwa))) as [Hxp0 Hwf0].
  pose proof (wcost_ge 0 Hk) as [_ Hwc0].
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g (proj1 (proj2 (proj1 Hwa)))) as Hsk.
  set (C1 := flen s0 (g_fd g) + obound g).
  eapply mspec_bind.
  { eapply mspec_pre.
    - apply (mw_seek_pending_s Y g s0 C1 (proj1 Hwa) ltac:(lia) (wa_ain31 g Hwa) H0 ltac:(unfold C1; lia)
               ltac:(unfold C1; lia)).
    - intros s mo [-> ->]. split; [reflexivity | exact Ho]. }
  intros [g1 r1]. apply mspec_pointwise.
  intros s2 mo2 [(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1]. cbn [fst snd] in *.
  pose proof (skp_nn gfuel g1 (proj1 (proj2 Hw1))) as Hsk1.
  pose proof (seek_wa g g1 Hwa Hp1 Hw1 Hain1 Hws1) as Hwa1.
  pose proof Hk1 as (_ & Em1 & Efd1 & _ & _ & Ed1 & _).
  destruct Hr1 as [Er1|Er1]; subst r1.
  2:{ change (-1 =? -1) with true. cbv iota. apply mspec_ret. intros s mo [-> ->].
      apply (row_post Y C g g1 p s0 s2 mo2 0 Hm Hon' HW Hk Ho2 Hwa1 Hk1 H02); [unfold C1 in HC2; lia | exact HC | lia
                                                                                | lia | exact Hm1]. }
  change (0 =? -1) with false. cbv iota.
  pose proof Hw1 as (_ & _ & Hfr1 & _ & _ & (Hz11 & Hz21) & _ & _ & _).
  (* the pending input at Z_BLOCK, then deflateParams *)
  eapply mspec_bind with (Q1 := fun q s mo =>
      snd q = 0 /\ own_g (hblk (Some (fst q)) ++ Y) s mo /\ wc_ok (fst q) /\ wkeep g1 (fst q)
      /\ x_pos (g_x (fst q)) = x_pos (g_x g1) /\ s_ain (g_strm (fst q)) = 0 /\ wr_roomb s (g_fd g) 0 = true
      /\ flen s (g_fd g) + obound (fst q) <= C1 /\ wmove (g_fd g) s0 s /\ wsrc (fst q)).
  { destruct (Z.eqb_spec (g_size g1) 0) as [Es|Ns]; cbn [negb].
    - apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [reflexivity|]. split; [exact Ho2|]. split; [exact Hw1|]. split; [apply wkeep_refl|].
      split; [reflexivity|]. split; [exact (proj1 (proj1 Hfr1 Es))|]. split; [exact H02|]. split; [exact HC2|].
      split; [exact Hm1 | exact (proj1 (proj2 Hwa1))].
    - eapply mspec_bind with (Q1 := fun q s mo =>
          snd q = 0 /\ own_g (hblk (Some (fst q)) ++ Y) s mo /\ wc_ok (fst q) /\ wkeep g1 (fst q)
          /\ x_pos (g_x (fst q)) = x_pos (g_x g1) /\ s_ain (g_strm (fst q)) = 0 /\ wr_roomb s (g_fd g) 0 = true
          /\ flen s (g_fd g) + obound (fst q) <= C1 /\ wmove (g_fd g) s0 s /\ g_size (fst q) <> 0 /\ wsrc (fst q)).
      { destruct (Z.eqb_spec (s_ain (g_strm g1)) 0) as [Ea|Na]; cbn [negb].
        - apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
          split; [reflexivity|]. split; [exact Ho2|]. split; [exact Hw1|]. split; [apply wkeep_refl|].
          split; [reflexivity|]. split; [exact Ea|]. split; [exact H02|]. split; [exact HC2|].
          split; [exact Hm1|]. split; [exact Ns | exact (proj1 (proj2 Hwa1))].
        - eapply mspec_conseq.
          { apply (mw_gz_comp Y g1 s2 C1 Z_BLOCK Hw1 ltac:(unfold Z_BLOCK; lia) (wa_ain31 g1 Hwa1)).
            - rewrite Efd1. exact H02.
            - rewrite Efd1. change (fcost FK Z_BLOCK) with 0. change (rsv HB0 Z_BLOCK) with 0. lia.
            - unfold C1. lia. }
          + intros s mo [-> ->]. split; [reflexivity | exact Ho2].
          + intros [ga ra] s mo (Hoa & Hwg & Hkg & H0' & HC' & Hr & Ha & Hf & Hsc & Hmv). cbn [fst snd] in *.
            rewrite Efd1 in H0', HC', Hmv.
            destruct Hr as [Er|Er]; [|exfalso; specialize (Hf Er); exact (Ns Hf)]. subst ra.
            pose proof Hkg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Epg & Esg).
            split; [reflexivity|]. split; [exact Hoa|]. split; [exact Hwg|]. split; [exact (wkeep_comp g1 ga Hkg)|].
            split; [exact Epg|]. split; [exact Ha|]. split; [exact H0'|]. split; [exact HC'|].
            split; [exact (wmove_trans _ _ _ _ Hm1 Hmv)|].
            split; [rewrite (Esg Ns); exact Ns | exact (wsrc_adv g1 ga _ Hsc (proj1 (proj2 Hwa1)))]. }
      intros [ga ra]. apply mspec_pointwise.
      intros s3 mo3 (Era & Ho3 & Hwg & Hkg & Hpg & Hag & H03 & HC3 & Hm3 & Hsg & Hwsg). cbn [fst snd] in *. subst ra.
      change (0 =? -1) with false. cbv iota.
      pose proof Hkg as (_ & Emg & _ & _ & _ & Edg & _).
      assert (Hcl : comp_live ga) by (split; [exact Hsg | split; [rewrite Emg, Em1; exact Hm | rewrite Edg, Ed1; exact Edir]]).
      pose proof Hwg as (_ & _ & _ & _ & Houtg & (Hz1g & Hz2g) & _ & _ & _).
      destruct (Hz1g Hcl) as [d Ez]. rewrite Ez. cbn [gd_params gzops].
      destruct (Hz2g d Ez) as (Hi & Hb & Hdlv).
      destruct (Houtg Hcl) as (Hxn & Hao & Hna).
      pose proof (proj1 (proj2 Hwg)) as Hokg. unfold gz_ok in Hokg.
      destruct Hokg as (_ & _ & _ & _ & _ & O6 & _).
      pose proof (HPARAMS d (s_aout (g_strm ga)) lv st Hi ltac:(lia)) as HP.
      destruct (d_params d (s_aout (g_strm ga)) lv st) as [[d' outb] rc] eqn:Ep.
      cbv beta iota in HP. destruct HP as (Hi' & Hdb & Hob & Hb' & HE & Hl).
      destruct (wc_params ga d d' outb Hwg Hcl Ez Hag Hi' Hdb Hob Hb' HE Hl)
        as (Hw2 & Hob2 & Hb2 & Hk2 & Hp2 & Ha2).
      apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [reflexivity|]. split; [rewrite Hb2; exact Ho3|]. split; [exact Hw2|].
      split; [exact (wkeep_trans g1 ga _ Hkg Hk2)|]. split; [rewrite Hp2; exact Hpg|]. split; [exact Ha2|].
      split; [exact H03|]. split; [lia|]. split; [exact Hm3 | exact Hwsg]. }
  intros [g2 r2]. apply mspec_pointwise.
  intros s3 mo3 (Er2 & Ho3 & Hw2 & Hk2 & Hp2 & Ha2 & H03 & HC3 & Hm3 & Hws2). cbn [fst snd] in *. subst r2.
  change (0 =? -1) with false. cbv iota.
  apply mspec_ret. intros s mo [-> ->].
  pose proof Hk2 as (_ & Em2 & Efd2 & _ & _ & _ & _ & _ & Esk2 & Ese2 & _).
  assert (Hskp2 : skp (set_strategy st (set_level lv g2)) = skp g1) by (unfold skp; cbn; rewrite Esk2, Ese2; reflexivity).
  assert (Hwa3 : wa_ok (set_strategy st (set_level lv g2))).
  { split; [exact (wc_set_ls g2 lv st Hw2 Hlv Hst)|]. split; [exact Hws2|].
    split; [intros _ N; exfalso; exact (N Ha2)|]. split; [cbn; lia | intros N; exfalso; exact (N Ha2)]. }
  apply (row_post' Y C g (set_strategy st (set_level lv g2)) p s0 s3 mo3 0 Hm Hon' HW Hk).
  - assert (Eb : hblk (Some (set_strategy st (set_level lv g2))) = hblk (Some g2)) by (apply hblk_same; repeat split).
    rewrite Eb. exact Ho3.
  - exact Hwa3.
  - cbn. rewrite Em2, Em1. reflexivity.
  - cbn. rewrite Efd2, Efd1. reflexivity.
  - exact H03.
  - change (obound (set_strategy st (set_level lv g2))) with (obound g2). unfold C1 in HC3. lia.
  - exact HC.
  - cbn. lia.
  - rewrite Hskp2. cbn. lia.
  - exact Hm3.
Qed.

(* ------------------------------------------------------------------------- *)
(* gzprintf                                                                  *)
(* ------------------------------------------------------------------------- *)

(** An allocated write handle's [in] (double size), and its counters. *)
Lemma wc_inlen : forall (g : G), wc_ok g -> g_size g <> 0 ->
  zlen (b_data (g_in g)) = 2 * g_size g /\ 0 < g_size g < 2 ^ 31 /\ 0 <= s_ain (g_strm g) /\ 0 <= in_off g.
Proof.
  intros g (Hm & Hok & _ & _ & _ & _ & (Hio & _) & _) Hs.
  destruct Hok as (_ & _ & _ & _ & _ & O6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O19 & _ & _ & O22 & _).
  pose proof (O22 Hs) as Hin. rewrite Hm in Hin. cbn in Hin. lia.
Qed.

(** New bytes in [in], its length kept. *)
Lemma wc_inb : forall (g : G) inb, wc_ok g -> zlen inb = zlen (b_data (g_in g)) ->
  let g2 := set_inb inb g in
  wc_ok g2 /\ obound g2 = obound g /\ hblk (Some g2) = hblk (Some g) /\ wkeep g g2
  /\ x_pos (g_x g2) = x_pos (g_x g) /\ s_ain (g_strm g2) = s_ain (g_strm g) /\ g_size g2 = g_size g
  /\ s_src (g_strm g2) = s_src (g_strm g).
Proof.
  intros g inb Hw Hl g2.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & (Hio & Hsr) & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  assert (Hin' : g_size g <> 0 -> zlen inb = (if g_mode g =? GZ_READ then 1 else 2) * g_size g)
    by (intros E; rewrite Hl; exact (O22 E)).
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int in *; unfold g2; cbn -[POS_MAX]; repeat split; try assumption; lia|].
    split; [exact Hfr|]. split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hz|].
    split.
    { split; [exact Hio|]. intros Ha. specialize (Hsr Ha). unfold src_room in *. unfold g2. cbn. rewrite Hl.
      exact Hsr. }
    split; [exact Hfd | exact Hsw].
  - split; [reflexivity|]. split; [apply hblk_same; repeat split|].
    split; [unfold g2; repeat split; auto|].
    split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** [a] bytes pending at [in] (from [s_ain]), x.pos advanced by [c]. *)
Lemma wc_addin : forall (g : G) c a,
  wc_ok g -> g_size g <> 0 -> (exists off, s_src (g_strm g) = SrcIn off) ->
  in_off g + a <= g_size g -> s_ain (g_strm g) <= a -> 0 <= c -> x_pos (g_x g) + c <= POS_MAX ->
  let g2 := set_pos (x_pos (g_x g) + c) (set_ain a g) in
  wc_ok g2 /\ obound g2 + DW * s_ain (g_strm g) <= obound g + DW * a /\ hblk (Some g2) = hblk (Some g)
  /\ wkeep g g2 /\ x_pos (g_x g2) = x_pos (g_x g) + c /\ s_ain (g_strm g2) = a /\ g_size g2 = g_size g
  /\ src_ok g2 /\ room_ok g2.
Proof.
  intros g c a Hw Hs [off Hsrc] Hroom Ha Hc Hp g2.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  pose proof (O22 Hs) as Hin. rewrite Hm in Hin. cbn in Hin.
  assert (Eo : in_off g = off) by (unfold in_off; rewrite Hsrc; reflexivity).
  pose proof (proj1 Hsr) as Hio.
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int in *; unfold g2; cbn -[POS_MAX]; repeat split; try assumption; lia|].
    split; [split; [intros E; exfalso; exact (Hs E) | exact (proj2 Hfr)]|].
    split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hz|].
    split.
    { split; [exact Hio|]. intros _. apply (proj2 (src_room_in g2 off Hsrc)).
      change (0 <= off /\ off + a <= zlen (b_data (g_in g))). lia. }
    split; [exact Hfd | exact Hsw].
  - split.
    { assert (E2 : obound g2
                   = (if g_direct g =? 0 then
                        (if g_size g =? 0 then 3 * HB0
                         else pend g + 3 * zbud dbud g) + rbud HB0 g + DW * a
                      else a) + DW * skp g) by reflexivity.
      assert (E0 : obound g
                   = (if g_direct g =? 0 then
                        (if g_size g =? 0 then 3 * HB0
                         else pend g + 3 * zbud dbud g) + rbud HB0 g + DW * s_ain (g_strm g)
                      else s_ain (g_strm g)) + DW * skp g) by reflexivity.
      rewrite E2, E0. pose proof DW_pos2. destruct (g_direct g =? 0); cbv iota; nia. }
    split; [apply hblk_same; repeat split|].
    split; [unfold g2; repeat split; auto|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [intros _; exists off; exact Hsrc | intros _ _; change (in_off g + a <= g_size g); exact Hroom].
Qed.

(** [a] bytes pending at [in]'s start (gzprintf's memmove), from a handle with nothing pending. *)
Lemma wc_left : forall (g : G) a, wc_ok g -> g_size g <> 0 -> s_ain (g_strm g) = 0 -> 0 <= a <= g_size g ->
  let g2 := set_ain a (set_src (SrcIn 0) g) in
  wc_ok g2 /\ obound g2 <= obound g + DW * a /\ hblk (Some g2) = hblk (Some g) /\ wkeep g g2
  /\ x_pos (g_x g2) = x_pos (g_x g) /\ src_ok g2 /\ room_ok g2.
Proof.
  intros g a Hw Hs Ha Hr g2.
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
    split; [split; [exact (Z.le_refl 0) | intros _; change (0 <= 0 /\ 0 + a <= zlen (b_data (g_in g))); lia]|].
    split; [exact Hfd | exact Hsw].
  - split.
    { assert (E2 : obound g2
                   = (if g_direct g =? 0 then
                        (if g_size g =? 0 then 3 * HB0
                         else pend g + 3 * zbud dbud g) + rbud HB0 g + DW * a
                      else a) + DW * skp g) by reflexivity.
      assert (E0 : obound g
                   = (if g_direct g =? 0 then
                        (if g_size g =? 0 then 3 * HB0
                         else pend g + 3 * zbud dbud g) + rbud HB0 g + DW * 0
                      else 0) + DW * skp g) by (unfold MWCompTop.obound; rewrite Ha; reflexivity).
      rewrite E2, E0. pose proof DW_pos2. destruct (g_direct g =? 0); cbv iota; nia. }
    split; [apply hblk_same; repeat split|].
    split; [unfold g2; repeat split; auto|]. split; [reflexivity|].
    split; [intros _; exists 0; reflexivity | intros _ _; change (0 + a <= g_size g); lia].
Qed.

(** gzprintf's text after the pending input may reach [in]'s second half (gz_vacate
    then compresses it): [wc_addin] with the bound [2 * size]. *)
Lemma wc_addin2 : forall (g : G) c a,
  wc_ok g -> g_size g <> 0 -> (exists off, s_src (g_strm g) = SrcIn off) ->
  in_off g + a <= 2 * g_size g -> s_ain (g_strm g) <= a -> 0 <= c -> x_pos (g_x g) + c <= POS_MAX ->
  let g2 := set_pos (x_pos (g_x g) + c) (set_ain a g) in
  wc_ok g2 /\ obound g2 + DW * s_ain (g_strm g) <= obound g + DW * a /\ hblk (Some g2) = hblk (Some g)
  /\ wkeep g g2 /\ x_pos (g_x g2) = x_pos (g_x g) + c /\ s_ain (g_strm g2) = a /\ g_size g2 = g_size g.
Proof.
  intros g c a Hw Hs [off Hsrc] Hroom Ha Hc Hp g2.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  pose proof (O22 Hs) as Hin. rewrite Hm in Hin. cbn in Hin.
  assert (Eo : in_off g = off) by (unfold in_off; rewrite Hsrc; reflexivity).
  pose proof (proj1 Hsr) as Hio.
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int in *; unfold g2; cbn -[POS_MAX]; repeat split; try assumption; lia|].
    split; [split; [intros E; exfalso; exact (Hs E) | exact (proj2 Hfr)]|].
    split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hz|].
    split.
    { split; [exact Hio|]. intros _. apply (proj2 (src_room_in g2 off Hsrc)).
      change (0 <= off /\ off + a <= zlen (b_data (g_in g))). lia. }
    split; [exact Hfd | exact Hsw].
  - split.
    { assert (E2 : obound g2
                   = (if g_direct g =? 0 then
                        (if g_size g =? 0 then 3 * HB0
                         else pend g + 3 * zbud dbud g) + rbud HB0 g + DW * a
                      else a) + DW * skp g) by reflexivity.
      assert (E0 : obound g
                   = (if g_direct g =? 0 then
                        (if g_size g =? 0 then 3 * HB0
                         else pend g + 3 * zbud dbud g) + rbud HB0 g + DW * s_ain (g_strm g)
                      else s_ain (g_strm g)) + DW * skp g) by reflexivity.
      rewrite E2, E0. pose proof DW_pos2. destruct (g_direct g =? 0); cbv iota; nia. }
    split; [apply hblk_same; repeat split|].
    split; [unfold g2; repeat split; auto|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** zlib 1.4's gz_vacate on a write handle: the handle as it was when the pending input stays in [in]'s first half,
    else gz_comp's result (which drains the input: [comp_post]) with next_in back at [in]; the flag false. *)
Lemma mw_vacate : forall Y (g : G) s0 C,
  wc_ok g -> g_size g <> 0 -> wsrc g -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g <= C -> C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_vacate gops gfuel g)
        (fun r s mo => own_g (hblk (Some (fst r)) ++ Y) s mo /\ wc_ok (fst r) /\ wkeep g (fst r)
                       /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound (fst r) <= C
                       /\ snd r = false /\ wsrc (fst r) /\ in_off (fst r) + s_ain (g_strm (fst r)) <= g_size g
                       /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ g_size (fst r) = g_size g /\ wmove (g_fd g) s0 s
                       /\ (wflat g -> wflat (fst r))).
Proof.
  intros Y g s0 C Hw Hs Hws Ha31 H0 HC HW. unfold gz_vacate. cbn [gbind gret gzops].
  destruct (Z.leb_spec (in_off g + s_ain (g_strm g)) (g_size g)) as [Hle|Hgt].
  - apply mspec_ret. intros s mo [-> Ho]. cbn [fst snd].
    split; [exact Ho|]. split; [exact Hw|]. split; [apply wkeep_refl|]. split; [exact H0|]. split; [exact HC|].
    split; [reflexivity|]. split; [exact Hws|]. split; [exact Hle|]. split; [reflexivity|]. split; [reflexivity|].
    split; [apply wmove_refl | exact (fun H => H)].
  - eapply mspec_bind.
    { apply (mw_gz_comp Y g s0 C Z_NO_FLUSH Hw ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia) Ha31 H0
               ltac:(change (fcost FK Z_NO_FLUSH) with 0; change (rsv HB0 Z_NO_FLUSH) with 0; lia) HW). }
    intros [g1 r1]. apply mspec_pointwise.
    intros s1 mo1 (Ho1 & Hw1 & Hk1 & H01 & HC1 & Hr1 & Ha1 & Hf1 & Hsc1 & Hm1). cbn [fst snd] in *.
    rewrite Ha1. change (0 =? 0) with true. cbv beta iota.
    destruct (wc_set_in0 dblocks iblocks dsinv dlive dbud HB0 DW g1 Hw1 Ha1) as (Hw2 & Hob2 & Hb2 & Hk2).
    pose proof Hk1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ep1 & Es1).
    apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
    split; [rewrite Hb2; exact Ho1|]. split; [exact Hw2|].
    split; [exact (wkeep_trans g g1 _ (wkeep_comp g g1 Hk1) Hk2)|].
    split; [exact H01|]. split; [rewrite Hob2; exact HC1|]. split; [reflexivity|]. split; [exists 0; reflexivity|].
    split; [change (0 + s_ain (g_strm g1) <= g_size g); rewrite Ha1;
            destruct Hw as (_ & Hokg & _); unfold gz_ok in Hokg; lia|].
    split; [exact Ep1|]. split; [exact (Es1 Hs)|]. split; [exact Hm1|].
    intros _ N. exfalso. exact (N Ha1).
Qed.

(** gzprintf (zlib 1.4): gz_error(Z_OK) first ([row_lift]); gz_init on a fresh handle; the pending seek's zeros;
    gz_vacate; the text formatted into [in] after the pending input (a text of 1 .. size - 1 bytes is kept); then
    gz_vacate again, which compresses the input once it reaches [in]'s second half.  Here gz_comp drains the input,
    so no stall is left and both vacates answer false.  It needs the flat clause (wr_api's G1: pending input
    starts at [in]): gzprintf appends its text after the pending input and checks only the text against [size]. *)
Lemma gzprintf_m : gzprintf_s dblocks iblocks hd_dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                     d_params d_end i_init2 i_inflate i_reset i_end gfuel.
Proof.
  unfold gzprintf_s, api_s. intros fmt args Hv Y C f p s0 Hroom Hlow Hon Hcap.
  assert (Hk : 0 <= 80) by lia.
  destruct f as [g|].
  2:{ unfold gzprintf, gzvprintf. cbn [gret gzops]. apply mspec_ret. intros s mo [-> H].
      exact (row_same Y C None p s0 mo 80 Hk H). }
  unfold gzprintf, gzvprintf.
  destruct (not_writing g) eqn:Enw.
  { cbn [gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (row_same Y C (Some g) p s0 mo 80 Hk H). }
  assert (Hm : g_mode g = GZ_WRITE)
    by (unfold not_writing in Enw; apply orb_false_iff in Enw as [E1 _]; apply negb_false_iff, Z.eqb_eq in E1;
        exact E1).
  apply mspec_pointwise. intros s1 mo1 [-> Hown0].
  (* zlib 1.4: gz_error(state, Z_OK, NULL) first ([row_lift]); the rest from the cleared handle *)
  apply (row_lift Y C g p s0 mo1 80 _ Hm Hk Hown0 Hroom Hlow (Hon g eq_refl) Hcap).
  intros g' s1' mo1' Hm' Hown' Hroom' Hlow' Hon' Hcap' _.
  clear dependent g. clear dependent s0. clear mo1.
  rename g' into g, s1' into s0, mo1' into mo0, Hm' into Hm, Hown' into Hown, Hroom' into Hroom, Hlow' into Hlow,
    Hon' into Hon, Hcap' into Hcap.
  cbv beta. cbn [gbind gret gvsnprintf gzops].
  destruct (row_pre Y C g p s0 mo0 80 Hm Hk Hroom Hon Hcap Hown) as (Ho & Hwa & H0 & Hon' & Hp & HC & HW).
  pose proof Hwa as (Hw & Hso & Hro & Hxp0 & Hfl).
  pose proof Hw as (_ & Hok & Hfr & _).
  pose proof (wcost_ge 80 Hk) as [Hwc Hwc0].
  pose proof (flen_nn gfuel s0 (g_fd g)) as Hfl0.
  pose proof (skp_nn gfuel g Hok) as Hsk.
  set (C1 := flen s0 (g_fd g) + obound g).
  (* gz_init on a fresh handle *)
  eapply mspec_bind.
  { eapply mspec_pre; [apply (mw_init_step Y g s0 Hw H0)|]. intros s mo [-> ->]. split; [reflexivity | exact Ho]. }
  intros [g0 r0]. apply mspec_pointwise.
  intros s1 mo1 (Ho1 & Hw0 & Hk0 & Hob0 & H01 & Hl1 & Hr0 & Hs0 & Ha0 & Hsi0 & Hm0). cbn [fst snd] in *.
  pose proof Hk0 as (_ & _ & Efd0 & _ & _ & _ & _ & _ & Esk0 & Ese0 & Ep0 & Esz0).
  assert (Hskp0 : skp g0 = skp g) by (unfold skp; rewrite Esk0, Ese0; reflexivity).
  assert (Hsk0 : skeep g g0) by (destruct Hk0 as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & _ & _ & _ & K12);
                                  repeat split; auto).
  destruct Hr0 as [Er|Er]; subst r0.
  2:{ change (-1 =? -1) with true. cbv iota. apply mspec_ret. intros s mo [-> ->].
      specialize (Ha0 eq_refl).
      assert (Hwa0 : wa_ok g0) by (split; [exact Hw0|]; split; [exact (wsrc_eq g g0 Hsi0 Hso)|];
                                   split; [intros _ N; exfalso; exact (N Ha0)|];
                                   split; [lia | intros N; exfalso; exact (N Ha0)]).
      apply (row_post Y C g g0 p s0 s1 mo1 80 Hm Hon' HW Hk Ho1 Hwa0 Hsk0 H01); [rewrite Hl1; lia | exact HC | lia
                                                                                    | lia | exact Hm0]. }
  change (0 =? -1) with false. cbv iota.
  destruct (Hs0 eq_refl) as [Hsz0 Ea0].
  destruct (room_src_keep g g0 Hfr (wsrc_src g Hso) Hro Hsi0 Ea0 Esz0) as [Hso0 Hro0].
  assert (Hflat0 : s_ain (g_strm g0) <> 0 -> in_off g0 = 0).
  { intros N. unfold in_off. rewrite Hsi0. change (in_off g = 0). apply Hfl. rewrite <- Ea0. exact N. }
  assert (Hwa0 : wa_ok g0)
    by (split; [exact Hw0|]; split; [exact (wsrc_eq g g0 Hsi0 Hso)|]; split; [exact Hro0|]; split; [lia | exact Hflat0]).
  (* the pending seek *)
  eapply mspec_bind.
  { eapply mspec_pre.
    - apply (mw_seek_pending_s Y g0 s1 C1 Hw0 ltac:(rewrite Ep0, Hskp0; lia) (wa_ain31 g0 Hwa0)).
      + rewrite Efd0. exact H01.
      + rewrite Efd0, Hl1. unfold C1. lia.
      + unfold C1. lia.
    - intros s mo [-> ->]. split; [reflexivity | exact Ho1]. }
  intros [g1 r1]. apply mspec_pointwise.
  intros s2 mo2 [(Ho2 & Hw1 & Hk1 & H02 & HC2 & Hr1 & Hse1 & Hp1 & Hpk1 & Hain1 & Hm1) Hws1]. cbn [fst snd] in *.
  rewrite Efd0 in H02, HC2, Hm1.
  pose proof (skp_nn gfuel g1 (proj1 (proj2 Hw1))) as Hsk1.
  pose proof (seek_wa g0 g1 Hwa0 Hp1 Hw1 Hain1 Hws1) as Hwa1.
  pose proof Hk1 as (_ & _ & Efd1 & _ & _ & _ & _ & _ & Esz1).
  rewrite Efd0 in Efd1.
  assert (Hm01 : wmove (g_fd g) s0 s2) by exact (wmove_trans _ _ _ _ Hm0 Hm1).
  assert (Hsk01 : skeep g g1) by exact (skeep_trans g g0 g1 Hsk0 Hk1).
  destruct Hr1 as [Er1|Er1]; subst r1.
  2:{ change (-1 =? -1) with true. cbv iota. apply mspec_ret. intros s mo [-> ->].
      apply (row_post Y C g g1 p s0 s2 mo2 80 Hm Hon' HW Hk Ho2 Hwa1 Hsk01 H02); [unfold C1 in HC2; lia | exact HC
                                                                                  | lia | lia | exact Hm01]. }
  change (0 =? -1) with false. cbv iota.
  assert (Hsz1 : g_size g1 <> 0) by (rewrite (Esz1 Hsz0); exact Hsz0).
  assert (Hflat1 : s_ain (g_strm g1) <> 0 -> in_off g1 = 0)
    by (intros N; destruct Hain1 as [E|E]; [exfalso; exact (N E) | subst g1; exact (Hflat0 N)]).
  (* zlib 1.4: gz_vacate before formatting *)
  eapply mspec_bind.
  { eapply mspec_pre; [apply (mw_vacate Y g1 s2 C1 Hw1 Hsz1 (proj1 (proj2 Hwa1)) (wa_ain31 g1 Hwa1)
                                ltac:(rewrite Efd1; exact H02) ltac:(rewrite Efd1; unfold C1 in *; lia)
                                ltac:(unfold C1; lia))|].
    intros s mo [-> ->]. split; [reflexivity | exact Ho2]. }
  intros [gv vr]. apply mspec_pointwise.
  intros s3 mo3 (Ho3 & Hwv & Hkv & H03 & HC3 & Evr & Hwsv & Hbv & Hpv & Hszv & Hmv & Hflv). cbn [fst snd] in *.
  subst vr. rewrite Efd1 in H03, HC3, Hmv.
  assert (Hm03 : wmove (g_fd g) s0 s3) by exact (wmove_trans _ _ _ _ Hm01 Hmv).
  pose proof (skp_w g1 gv Hkv) as Hskpv.
  pose proof Hkv as (_ & _ & Efdv & _).
  assert (Hszv0 : g_size gv <> 0) by (rewrite Hszv; exact Hsz1).
  assert (Hrov : room_ok gv) by (intros _ _; rewrite Hszv; exact Hbv).
  assert (Hflatv : s_ain (g_strm gv) <> 0 -> in_off gv = 0) by exact (Hflv Hflat1).
  assert (Hwav : wa_ok gv) by (split; [exact Hwv|]; split; [exact Hwsv|]; split; [exact Hrov|]; split; [lia | exact Hflatv]).
  assert (Hsk0v : skeep g gv) by exact (skeep_trans g g1 gv Hsk01 (skeep_w g1 gv Hkv)).
  rewrite andb_false_r. cbn [andb].
  destruct (negb (g_err gv =? Z_OK) && (g_again gv =? 0)) eqn:Eerr.
  { apply mspec_ret. intros s mo [-> ->].
    apply (row_post Y C g gv p s0 s3 mo3 80 Hm Hon' HW Hk Ho3 Hwav Hsk0v H03); [unfold C1 in HC3; lia | exact HC
                                                                               | lia | lia | exact Hm03]. }
  (* next_in back at [in] when nothing is pending *)
  destruct (wc_wbuf_src dblocks iblocks gfuel dsinv dlive dbud HB0 DW gv Hwv Hszv0 (wsrc_src gv Hwsv) Hrov)
    as (Hw2 & Hob2 & Hb2 & Hk2 & Hp2 & Ha2 & Hs2 & Hsrc2 & Hhave & _).
  set (g2 := if s_ain (g_strm gv) =? 0 then set_src (SrcIn 0) gv else gv) in *.
  assert (Eo2 : in_off g2 = 0)
    by (unfold g2; destruct (Z.eqb_spec (s_ain (g_strm gv)) 0) as [E|N]; [reflexivity | exact (Hflatv N)]).
  assert (Hsz2 : g_size g2 <> 0) by (rewrite Hs2; exact Hszv0).
  pose proof (wc_inlen g2 Hw2 Hsz2) as (Hl0 & Hsz31 & Ha2nn & _).
  assert (Hro2 : room_ok g2) by (intros _ _; rewrite Hs2; exact Hhave).
  (* a return with only [in]'s bytes changed *)
  assert (Hret : forall ib, zlen ib = zlen (b_data (g_in g2)) ->
            rpost Y C (Some g) p s0 80 (Some (set_inb ib g2)) s3 mo3).
  { intros ib Hib.
    destruct (wc_inb g2 ib Hw2 Hib) as (Hw3 & Hob3 & Hb3 & Hk3 & Hp3 & Ha3 & Hs3 & Hsr3).
    pose proof (skp_w gv _ (wkeep_trans gv g2 _ Hk2 Hk3)) as Hskp3.
    apply (row_post Y C g (set_inb ib g2) p s0 s3 mo3 80 Hm Hon' HW Hk).
    - rewrite Hb3, Hb2. exact Ho3.
    - split; [exact Hw3|]. split; [exact Hsrc2|]. split; [exact Hro2|]. split; [lia | intros _; exact Eo2].
    - exact (skeep_trans g gv _ Hsk0v (skeep_w gv _ (wkeep_trans gv g2 _ Hk2 Hk3))).
    - exact H03.
    - rewrite Hob3, Hob2. unfold C1 in HC3. lia.
    - exact HC.
    - lia.
    - lia.
    - exact Hm03. }
  destruct (vsnprintf fmt args) as [out|] eqn:Ev; cbv beta iota.
  2:{ (* vsnprintf failed: -1, nothing kept *)
      change (-1 <? 0) with true. rewrite orb_true_r, !orb_true_l. cbv iota.
      apply mspec_ret. intros s mo [-> ->].
      eapply Hret. apply printf_inb1_len; lia. }
  pose proof (Hv out eq_refl) as Hv80.
  match goal with |- context [set_inb ?ib g2] => set (inb2 := ib) in * end.
  assert (Hl2 : zlen inb2 = zlen (b_data (g_in g2))) by (unfold inb2; apply printf_inb2_len; lia).
  lazymatch goal with |- mspec _ (if ?b then _ else _) _ => destruct b eqn:Et end.
  { (* an empty, failed or truncated text: nothing kept *)
    apply mspec_ret. intros s mo [-> ->]. exact (Hret inb2 Hl2). }
  apply orb_false_iff in Et as [Et _]. apply orb_false_iff in Et as [Et Eg]. apply orb_false_iff in Et as [Ez El].
  apply Z.eqb_neq in Ez. apply Z.ltb_ge in El. rewrite Z.geb_leb in Eg. apply Z.leb_gt in Eg.
  destruct (wc_inb g2 inb2 Hw2 Hl2) as (Hw3 & Hob3 & Hb3 & Hk3 & Hp3 & Ha3 & Hs3 & Hsr3).
  set (g3 := set_inb inb2 g2) in *.
  set (len := zlen out) in *.
  assert (Eo3 : in_off g3 = 0) by exact Eo2.
  assert (Hx1 : x_pos (g_x gv) + len <= POS_MAX) by lia.
  assert (Hsrc3 : exists off, s_src (g_strm g3) = SrcIn off) by (rewrite Hsr3; exact Hsrc2).
  assert (Hdl : DW * len <= DW * 80) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (Hwnt : g_size g2 <= 32256).
  { pose proof Hw2 as (_ & Hok2 & _ & _ & _ & _ & _ & _ & Hsw2). destruct Hok2 as (_ & _ & _ & _ & _ & _ & O7 & _).
    destruct Hsw2 as [E|E]; lia. }
  (* the text kept: then gz_vacate again *)
  destruct (wc_addin2 g3 len (s_ain (g_strm g3) + len) Hw3 ltac:(rewrite Hs3; exact Hsz2) Hsrc3
              ltac:(rewrite Eo3, Hs3, Ha3; lia) ltac:(lia) ltac:(lia) ltac:(rewrite Hp3, Hp2; lia))
    as (Hw4 & Hob4 & Hb4 & Hk4 & Hp4 & Ha4 & Hs4).
  set (g4 := set_pos (x_pos (g_x g3) + len) (set_ain (s_ain (g_strm g3) + len) g3)) in *.
  assert (Efd4 : g_fd g4 = g_fd g)
    by (destruct Hk4 as (_ & _ & A & _); destruct Hk3 as (_ & _ & B & _); destruct Hk2 as (_ & _ & D & _);
        rewrite A, B, D, Efdv, Efd1; reflexivity).
  rewrite Z.mul_add_distr_l in Hob4.
  set (C3 := flen s3 (g_fd g) + obound gv + DW * len).
  eapply mspec_bind.
  { eapply mspec_pre; [apply (mw_vacate Y g4 s3 C3 Hw4 ltac:(rewrite Hs4, Hs3; exact Hsz2) ltac:(exact Hsrc3)
                                ltac:(rewrite Ha4, Ha3; lia) ltac:(rewrite Efd4; exact H03)
                                ltac:(rewrite Efd4; unfold C3; lia)
                                ltac:(unfold C3, C1 in *; lia))|].
    intros s mo [-> ->]. split; [reflexivity|]. rewrite Hb4, Hb3, Hb2. exact Ho3. }
  intros [g5 vr5]. apply mspec_pointwise.
  intros s5 mo5 (Ho5 & Hw5 & Hk5 & H05 & HC5 & Evr5 & Hws5 & Hb5 & Hp5 & Hsz5 & Hm5 & Hfl5). cbn [fst snd] in *.
  subst vr5. rewrite Efd4 in H05, HC5, Hm5. cbv beta iota.
  assert (Hk15 : wkeep g1 g5).
  { apply (wkeep_trans g1 gv g5 Hkv). apply (wkeep_trans gv g2 g5 Hk2). apply (wkeep_trans g2 g3 g5 Hk3).
    exact (wkeep_trans g3 g4 g5 Hk4 Hk5). }
  pose proof (skp_w g1 g5 Hk15) as Hskp5.
  assert (Hwa5 : wa_ok g5).
  { split; [exact Hw5|]. split; [exact Hws5|]. split; [intros _ _; rewrite Hsz5; exact Hb5|].
    split; [lia | exact (Hfl5 (fun _ => Eo3))]. }
  destruct (negb (g_err g5 =? Z_OK) && (g_again g5 =? 0)); apply mspec_ret; intros s mo [-> ->];
    (apply (row_post Y C g g5 p s0 s5 mo5 80 Hm Hon' HW Hk Ho5 Hwa5
              (skeep_trans g g1 g5 Hsk01 (skeep_w g1 g5 Hk15)) H05);
       [unfold C3, C1 in *; lia | exact HC | lia | lia | exact (wmove_trans _ _ _ _ Hm03 Hm5)]).
Qed.

(* ------------------------------------------------------------------------- *)
(* The rows as MApiS states them                                             *)
(* ------------------------------------------------------------------------- *)

(** MApiS now has the premises of gzfwrite_m', gzsetparams_m' and gzclose_w_m'. *)
Lemma gzfwrite_m : gzfwrite_s dblocks iblocks hd_dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                     d_params d_end i_init2 i_inflate i_reset i_end gfuel.
Proof. exact gzfwrite_m'. Qed.

Lemma gzsetparams_m : gzsetparams_s dblocks iblocks hd_dsinv obound wcost strerror vsnprintf d_init2 d_deflate
                        d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel.
Proof. exact gzsetparams_m'. Qed.

Lemma gzclose_w_m : gzclose_w_s dblocks iblocks hd_dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                      d_params d_end i_init2 i_inflate i_reset i_end gfuel.
Proof. exact gzclose_w_m'. Qed.

End Api.
