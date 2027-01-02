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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_MWApi () := KReplay.lz_vm "##k3I99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit2Gz6GzDefs4gzst00C!st_6GzInst4GzSt4gptrI47Corelib7Numbers7BinNums1Z!t:b4GzMW9MWCompTop5wc_ok!t>,4Init5Logic3and00!sA82eq!tUb!v_,6g_mode!stj8GZ_WRITE!svc;GzContracts5gz_ok!sxo8fresh!s{r6msg!sysout!syc!z04z!sxh6!sx%9src_room!zh39Datatypes4bool!}Yn9fd_rangeb!zsj4g_fdK!u5A1!}?9or!}?osizeK!#4&>1!t:mwantC56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=pow!u8@2!sD=8positive!sKI3!sKG1!uY>t!vkj<set_strategy!szj9set_levelK!#8j;!x{lx_hav!#8Pj3g_x!tgmnex!zd=3mul!#6ln7POS_MAX!u5j5x_pos!ssj8g_direc!zsk5g_how!ssj7g_star!tjneof!#5Alpast!u`m!}L$!suj:g!#3?r7g_reset!v\mskip!stneek!~/=eqb!yZnrr!ssks_ain!u{ntrm!stks_nou!x]ls_aoutC!#9j7no!|TlGZ_READ!suj4zle!wdlb_data!thkg_!yNe5GzRel8out_li!#=>k5g_out!#FT+5Lists7ListDef6Forall00C!#G=:3snd!#Ii<li!#TDc!#7i1th!#5xlagain!#4424Znat5Nat2Z9is_nonneg!#4Y;6of_na!#@&<>pow_po!sn'!#J\74True00!sj<:pow!sf&K!#U]:1!wJ<:comparison!t2>7!sL%eK!x9A1I4!sg&9micromega:ZM!s1';!s|%!w[$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKi!{#?uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!sj<6option02!wk<8B!sl&C!z<@CZ!sT$Checker_sound!sXA=!sX0C!zP<4find!vmI5!vmE7!#Rx=N02!|E@3!sD@!y+F!tnF6!~cB!tp7!~c;2!vTD5Psatz06!sOK!zK=3nat!sEC1!t5K4!vF>3Pol01!#X-?3!vBN!|MG7!z<I!#]585False00".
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
  ltac2:(KReplay.run1z (kr_t_MWApi ()) [] "#69}p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2g0000g001>S10p,2DSp,2ISO3g002LS11Q11g002jS12!sE,p,5dsinvp,5dlivep,4dbudf2O6g004<S13g004WS14!sf%51S15Q!t0/f3O4g006?S16O3Q!sW$7OS17!sL4!sB%8aS18!sB::6S19!sB:;IS1:!sB:<\S1;!uLE3O6!sV%=nS1<!so03Q13Q14g00?AS1=g00?aS1>g00A4S1?!tF4O1g00B@S1@!w$$B`S1AQ!vC'C:S1B!sY4S1Cg00DHS1DO3!sR%Q!s9%fS1E!t053O2!s$1!u2%F4S1Fg00FPS1Gg00FmS1Hg00GJS1Ig00GhS1Jg00HMS1KO1O1S1LQ!s@$I2S1MQ!s%,!sD$O1S1NO1S1OO1S1PO2S1QO1S1Rf3O2g00IWS1Sf3Q1QO2O2S1TQ1TQ!yYFg00J3S1U!uN14g00KGS1V!s=15f6O5O5O6pB1000!s+%f0!vC'!z/25O4Q!z&&Q!y}36!y%$Q!yx3!s='9!s=9:!s=9!yiF6!yi$Q!yd0!ti'4Q1=Q1>Q!yU36O4O1Q1@O3Q!yK'Q!yF36O4S1WQ!yA/WQ!y<36!y<:!v447!v497!v497!v497!v4M7!v467!v4B7!v4F7O4S1X!v40X!v447!v45!tG$FQ1Rf7O2Q1Sf7!{6+YQ1Y!{6GQ!{138Q!{+39f:!{+9!wT29!wT9:!wT9:!wT9:!wTM:!wT6:!wTB:!wTF:O4S1Z!wT0Z!wT4:!wT:!us2;!us9;!us9;!usM;!us6;!usB;!usF;O4S1[!us0[!us4;!us3!zG,;!zG%;!zG+\Q1\!zGX<!zG4=f>!zG9!w;2=!w;9>!w;9>!w;M>!w;6>!w;B>!w;F>O4S1]!w;0]!w;4>!w;8!uZ2?!uZ9?!uZM?!uZ6?!uZB?!uZF?O4S1^!uZ0^!uZ4?!uZ1!ym,?!ym%?!ym+_Q1_!ymX@!ym4AfB!ym9!vz2A!vz9B!vzMB!vz6B!vzBB!vzFBO4S1`!vz0`!vz4B!vz6!uA2C!uAMC!uA6C!uABC!uAFCO4S1a!uA0a!uA4C!uA/!y;,C!y;%C!y;+bQ1b!y;XD!y;4EfF!y;9!va2E!vaMF!va6F!vaBF!vaFFO4S1c!va0c!va4F!va4!u$FG!u$6G!u$BG!u$FGO4S1d!u$0d!u$4G!u$,!xa,G!xa%G!xa+eQ1e!xaXH!xa4IfJ!xa9!vHFI!vH6J!vHBJ!vHFJO4S1f!vH0f!vH4J!vH2!tS/K!tSBK!tSFKO4S1g!tS0g!tS4K!tS'!ws,K!ws%K!ws+hQ1h!wsXL!ws4MfN!ws9!us/M!usBN!usFNO4S1i!us0i!us4N!us0!t=;O!t=FOO4S1j!t=0j!t=4O!t=%!w0,O!w0%O!w0+kQ1k!w0XP!w04QfR!#R3;!u]8Q!u]FRO4S1l!u]0l!u]4R!u]3R!u]%R!u]+mQ1mg00LXS1n!sn'!#Sl0!uW4S!uW4TfUO5O5S1oO!#T?;Q1oO4S1p!sA$8!sA7q!sA$9!sA7r!sA$:!sA7s!sA$!#3gDQ1oO6S1t!~>3Q1oO3S1u!z6?!t9$!wX&S1v!w[<!ta&w!w\0w!w\3!st%3O2S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2S1~O2fOQ1nQ1pQ1~!to$!x6%Dg00M3S20g00NAS21!wU1UO4S22O1S2!xj$SQ2!#ZT&!sj2OLS24Q!sQ%5O2Q1FQ25g00PZS26Q1L!z34!t$$7O2S28!su2Gg00Q7S29O1g00RKS2:!t#&;!t#&;Q29!s[2R!#Zp3!t/$<!u+&<!u+5R!|:4!sX$=!sX&=!u^6Q2!#UA$Q27!sD5IQ1J!s%'!#^D&2>O1S2?!|[4!t8$@!uD&@!sb1!s%5MQ1OO1S2A!s|%!s$1S2B!uO3g00SXS2C!tB6D!u6&D!v-6g00ThS2!ty7F!s]&F!xk9V5S2G!s]6H!s]&HQ1H!xr$IQ2AO1S2IO2S2J!tO6WDS2K!sp6L!sp&L!u-9XQS2M!s]6N!s]&N!s]9Y_S2O!s]6P!s]&P!s]9ZnS2Q!s]6!#5h$Q2R!s]9\@S2S!s]6T!s]&T!v{9]OS2U!s]6V!s]&VQ!vh-4!#gS$^]S2W!sZ4Q1=!sE%_kS2XQ2VQ1!x~$D!z?$KO1n010!s#$20000!#6z%!u7,`HS2Y!tX6Z!tX&Z!u79aUS2[!sZ,g00bbS2\!so6]O3S2^!st&^!yK,!{n%2>!{V%_O1S2`O2S2a!t<6d0S2b!t#,Q!s{%cO!|z%cQ!#3u0!s^,e>S2d!s^4e!t[&eQ!t;%g00fLS2f!#78%2<g00feS2gO3O1!t0$!sj0!u[2VO4O3Q!#5f8VO4S2hO2O2!#=k$!tr%!t8,7Q1D!t3%!xR&h4S2i!s1%i@S2jQ10g00jNS2k!tD52O2!tF$=!sr$X!#6'3VO4Q2gO2S2l!x{'Q1L!x~1Q!tm$3!tm%!#mN$kZS2m!y~6!u%%i!s+$!tg&liS2n!tgCl!x_'!zK4!tK6n6S2oQ11!s%$3Q1SQ1Df!vV$Sf0!#6R/2_!#6-'2O2i201cpB0120S2pg00nWS2q!tt%o4S2rQ11O1g00oTS2s!uT4O3S2t!|&&S!u['tO2Q2`!yn&!|=%10bS2u!{L6v!yj&v!|=&!s$S!zw/Q20Q!#=J1!#BC3T!#BC3UfVO5O5S2wO4S2xO1S2y!tc&y!#;=74Q!sL%z!|U&z!{'9Q!sw%{O2S2|!sl2GQ29O1Q2:!sq&}!sq&}!#=bE!s~&~!tr&~!#=cE!sY%3!x}%Q30!uM8{!sw&{!sD4!#=J4!sw&1!u,%31Q!#<f4Q!#<a1!sY&2!tR&2!u,72!t48!#BK%3!#BK6Q!#<Y1!sY&4!sY&4Q!#<G4Q!#<B1!sY&5!sY&5!tg8M!sY76!sY&6!sY8O!sY7!#Ai%37!sY8Q!sY78!sY&8!sY8S!sY79!sY&9!vP8U!sY7:!sY&:!#</2Q!#<&1!sV$!#6:+3:!#;~NQ!#;y1!tK&!#kq$Q3;!t~8!#;u,!#9;2!sf&<O3S3!#F&%3=Q!#;Q4Q!#;L/!sV%>O!z{%>Q!}U1!sY+d!sY4!#fz$Q3?!t1'!#:0+~Q!#;=H!#4?3U!#4?3VfWO5O5S3@!#;h<Q3@O4S3AO!#;i;{!#;i/!#9v-Q!#;Z1!sr$!uE%!#;[<!sK$!#;\$3B!#;\<!t`$!#:7+Q!#;W1!yS&!t`5n!t`C3B!#;T<!tC4o!t$$pQ2q!t'$!#:b$Q!#:]1!tZ$O3S3C!#:^13C!#:^2Q!#:Y1!z5&!#J^%3D!#:ZYO2fK!z--!#:[3fWO4O1S3E!t6&E!#:,:!s]2XO4S3FO1S3G!{J&G!#BF9!sP$HO2S3I!t#2!#:@+!sp%J!sp&J!#P|F!s}$!#_J$Q3K!#:?E!sX%!#LF%3!#LF5DQ3!#MV%3H!#:>E!sv%M!u&&M!#:=E!sX%!#M9%3N!#:<E!sX%!#]v$Q3O!#:;E!sX%!#Mf%3P!#::E!sX%Q!sX&Q!#:9E!sX%!#N;%3R!#:8E!sX%S!sX&S!#:7E!sX%!#Nh%3T!#:6E!sX%U!sX&U!#:5E!sX%!#O=%3V!#:4BfX!#:3/V!#:3^!tI%W!tI&W!#:2R!se%XO3S3Y!sj&Y!#:1D!sV$ZO!zo%ZQ!}F1!sY+d!sY4[!t1&[!#:133K!#:1IfYO4S3\O3S3]!#3-9!sH$^O2S3_!#9f93H!#9fKfY!#NBE!t@$`!#9g%a!#9g=^!#9g?!y-%!#9fB!t`53a!#9e=^!#9eVfX!#9d$b!#9d2b!#9dB!yg%c!xW&c!#9cY!y_1!#9'4!w7$dO1S3e!zD&eQ3_!s`2!#8d,!sQ$f!sQ&f!#8d63`!u%&`!#8PF!tN$g!sX&g!#8P7!#X[%3^!#8PF!sv$h!tn&h!#8PF!sX$i!t2&i!#8PF!sX$j!sX&j!#8PF!sX$k!sX&k!#8PF!sX$l!sX&l!#8PF!sX$m!sX&m!#8PF!sX$n!sX&n!#8PF!sX$o!sX&o!#8PF!sX$p!sX&p!#8PF!sX$q!sX&q!#8PCY!#8P/q!#8P_!tI$r!tI&r!#8PC!#6;$s!sV&s!#8<D!sV$tO!z[%t!|v2!{V+]!sw&]!#8&4`!#8&JZ!#_L=ZO4S3uO!#Ja:3^!#7yLZ!#7yEZ!#J_'v!#7v=u!#7v@Y!#7vG!t]43v!#7v=u!#7vWY!#7v$w!#7v2w!#7vC!yt$x!xK&x!#7vW!yr1!#^5DX!#Pt3YfZ!#Pt$yO4S3zO1S3!#[H%3{!{W84Q!sL%|!zu&|!#QP:!sw$}O2S3~!sl2!#95,zO1S4!z0$FQ40!#^5F!s~$41!tr%41!#9JE!sY&2!sY&2!#9K7}!uk&}!#9KE!sw&3!u,&3!#^5F!sY%!#]#%44!#9ME!sY&!#]#%45!#9NE!sY&!#]#%46!#^5F!sY%!#]#%47!#9PE!sY&!#]#%48!#9QE!sY&!#]#%49!#9RE!sY&!#]#%4:!#9SE!sY&!#\5%4;!#9TE!sY&!#{Y%4<!#^5C3y!#9V-4<!#^5_!tK%!#]H%4=!#9WC!#\32!sf%>O3S4!#]&%4?!#9lC!sV%!#|W%4@Q!}U1!sY+d!sY4A!t1&A!#9~341!#^5ZY!#4?3Zf[O5O5S4B!#^5=4BO4S4CO!#:R;}!#^5L!t7$2!#^5A4B!#:T&4D!#:T<!t`$!#^5=!yS%!#^5C!t`54D!#:V<!tC4!#^5H3yO4O3S4E!#:W14E!#^5C!z5%!$%6%4F!#:XWO2O2f0!z--!#KQ4[O4O1S4!#]S%4!#]S:[!vK%!{Y0!#pg,!s{2\!s{%H!s{&H!#]^F\O4S4I!ue&I!#9hE!sX%J!sX&J!~67!u<3!sX$!#^j%4K!#9{E!sX%L!u>&L!#LHF!sX$M!t2&M!#9yE!sX%!#^L%4N!#9xE!sX%!#^L%4O!#LHF!sX$!#^L%4P!#9vE!sX%!#^L%4Q!#9uE!sX%!#^L%4R!#9tE!sX%!#^L%4S!#9sE!sX%!#^L%4T!#9rE!sX%!#^L%4U!#LHC\!#9p/U!#LH_!tI$!#_=%4V!#9oR!se%WO3S4X!sj&X!#9nD!sV$YO!zo%Y!~+&4KO!}s0!sa+d!sa4!$/y%4Z!#9v4I!#LvJ]O4S4[O3S4\!#3U9!sH$]O2S4^!#9S94K!#M#L]!#M#E!t@$_!#9T%`!#9T=]!#M&@\!#M&G!t`44`!#9R=]!#M&W\!#9Q$a!#9Q2a!#M&C!yo$b!xW&b!#9PW!y]-!#8U<]!#8U$!$4q%4c!#8U64_!tV&_!#8AF!x4$d!sX&d!|`74!#Tw%4]!#8,F!sv$!#_j%4e!#8,F!sX$f!t2&f!#8,F!sX$!#_S%4g!#8,F!sX$h!sX&h!#8,F!sX$!#_5%4i!#8,F!sX$!#_5%4j!#8,F!sX$!#_5%4k!#8,F!sX$!#_5%4l!#8,F!sX$!#_5%4m!#8,F!sX$!#_5%4n!#8,C]!#8,/n!#8,_!tI$!#_~%4o!#8,C!#5h$!#_|%4p!#7qD!sV$qO!z[%qQ4^!sV/!{V+\!sw&\!#7W4_!#7WJ^!#]O=^O4S4rO!#I{:4]!#7NL^!#7NE^!#Iy's!#7K=r!#7K@]!#7KG!t]44s!#7K=r!#7KW]!#7K$!$<e24t!#7KC!yt$u!xK&u!#7KU!yp1!#]MD\!#P43]f^!#P4$vO4S4wO1S4!#_0%4x!{U84Q!sL%y!zs&y!#Ph:!sw$zO2S4{!sl2!#9D+!sq%!#^@%4|!#]MF!s~%!#\T%4}!#9HE!sY&!$=7%4~!#9I7z!sD&z!#9IE!sw%5!#_T%50!#]MF!sY%!#_T%51!#9KE!sY&2!sY&2!#9LE!sY&!$=7%53!#]MF!sY%!#_6%54!#9NE!sY&!#_6%55!#9OE!sY&!#_6%56!#9PE!sY&!#_6%57!#9QE!sY&!#_6%58!#9RE!sY&!#_6%59!#]MC4v!#9T-59!#]M_!tK%!#`$%5:!#9UC!#[K2!sf%;O3S5!#__%5<!#9jC!sV%=O!z{%=Q!}U1!sY+d!sY4>!t1&>!#9|4}!#]MZ]!#4?3^f_O5O5S5?!#]M=5?O4S5@O!#:P;z!#]ML!t7$2!#]MA5?!#:R&5A!#:R<!t`$!#]M=!yS%!#]MC!t`55A!#:T<!tC4!#]MH4vO4O3S5B!#:U15B!#]MC!z5%!$|B$Q5C!#:VU!s$%!#]M+!#J~<_O4O1S5D!zm&D!#\UF`O4S5!$=;%5E!#8pE!sX%!#_n%5!$a~6!#Ai3!sX$!$yZ$Q5G!#9'E!sX%!#^m%5H!#KNF!sX$!#^m%5I!#9%E!sX%!#^m%5J!#9$E!sX%!#^m%5K!#KNF!sX$!$>Y%5L!#8~E!sX%!#^m%5M!#8}E!sX%!#^m%5N!#8|E!sX%!#^m%5O!#8{E!sX%!#^m%5P!#8zE!sX%!#^m%5Q!#KNC`!#8x/Q!#KN_!tI$!#_^%5R!#8wR!se%SO3S5!#_>%5T!#8vD!sV$UO!zo%U!#70%5GO2!s^/!sa+d!sa4!#^T%5V!#8~35E!#K|JaO4S5WO3S5X!#L&9!sH$YO2S5Z!#8[95G!#L,La!#L,E!t@$[!#8\%\!#8\=Y!#L0@`!#L0G!t`45\!#8Z=Y!#L0W`!#8Y$]!#8Y2]!#L0C!yo$!$8V%5^!#8XU!{\05!$At%5[!#7[F!wN$!#\I%5!#\I5D!v,$!sD$Y!#7GF!sv$`!{V&`!#7GF!sX$a!t2&a!#7GF!sX$!#_}%5b!#7GF!sX$!$?S%5c!#7GF!sX$!#_#%5d!#7GF!sX$!$md%5e!#7GF!sX$!#^a%5f!#7GF!sX$!#^a%5g!#7GF!sX$!#^a%5h!#7GF!sX$!#^a%5i!#7GCa!#7G/i!#7G_!tI$!#_R%5j!#7GC!#5&$!#_P%5k!#73D!sV$lO!z[%lQ5Z!sV/!{V+!#m[%5X!#6q4[!#6qJb!#[o=bO4S5mO!#HE:5Y!#6hLb!#6hEb!#HC'n!#6e=m!#6e@a!#6eG!t]45n!#6e=m!#6eWa!#6e$o!#6e2o!#6eC!yt$!#b5%5p!#6eS!yn1!#[mD`!#NT3afb!#NT$qO4S5rO1S5!$B=%5s!{S84Q!sL%!$B3%5t!#O0:!sw$uO2S5v!sl2!#J3+!sq%w!sq&w!#[mF!s~%!#]a%5x!#9FE!sY&!$sr%5!$sr75!#`;%5u!#9GE!sw&!$tE%5z!#[mF!sY%!$>7%5{!#9IE!sY&|!sY&|!#9JE!sY&!#_&%5}!#[mF!sY%!#_&%5~!#9LE!sY%6!$u;%60!#9ME!sY&!#^d%61!#9NE!sY&2!sY&2!#9OE!sY&!#^d%63!#9PE!sY&!#^d%64!#[mC5q!#9R-64!#[m_!tK%!#_V%65!#9SC!#Yk2!sf%6O3S6!#_5%67!#9hC!sV%8O!z{$68Q!}U1!sY+d!sY4!#_2%69!#9z4x!#[mZa!#4?3bfcO5O5S6:!#[m=6:O4S6;O!#:N;u!#[mL!t7$2!#[mA6:!#:P&6<!#:P<!t`$!#[m=!yS%!#[mC!t`56<!#:R<!tC4!#[mH5qO4O3S6=!#:S16=!#[mC!z5%!#al%6>!#:TS!s$'!#[m+!#[14cO4S6!$BQ%6?!#84EfdO4S6@!sX&@!|Z7!#A'2!sX$!$BR%6A!#8GE!sX%B!|I&B!#JhF!sX$!#_8%6C!#8EE!sX%!$uH%6D!#8DE!sX%!#^U%6E!#JhF!sX$!#^U%6F!#8BE!sX%!#^U%6G!#8AE!sX%!$sR%6H!#8@E!sX%!#^U%6I!#8?E!sX%!#^U%6J!#8>E!sX%!#^U%6K!#JhCd!#8</K!#Jh_!tI$!#_F%6L!#8;R!se%MO3S6!#^~%6N!#8:D!sV$OO!zo%O!#6L%6AO2!s^/!sa+d!sa4!#_,%6P!#8B3!}g3d!#5w$!#KOFeO4S6QO3S6R!#KU9!sH$SO2S6T!#8096A!#KXLe!#KXE!t@$U!#81%V!#81=S!#K[@d!#K[G!t`46V!#8/=S!#K[Wd!#8-$W!#8-2W!#K[C!z$$!#Q$%6X!#8,S!{k0!#7L2!w-$!#Z\%6Y!{k76!$DB%6S!#78F!sv$!$wu%6Z!#78F!sX$!#\~%6[!#78F!sX$!$0y%6\!#78F!sX$!$:'%6]!#78F!sX$!#_V%6^!#78F!sX$!#^d%6_!#78F!sX$!$s2%6`!#78F!sX$!#^F%6a!#78F!sX$!#^F%6b!#78F!sX$!#^F%6c!#78Ce!#78/c!#78_!tI$!#_7%6d!#78C!#4b$!#_5%6e!#6|D!sV$!$wa%6fQ6T!sV/!{V+!#ll%6R!#6b3!#4?$!#6QFf!#Zz=fO4S6gO!#GR:6S!#6HLf!#6HEf!#GP'h!#6E=g!#6E@e!#6EG!t]46h!#6E=g!#6EWe!#6E$i!#6E2i!#6EC!yt$!#ap%6j!#6EQ!yl1!#ZxDd!#M_3eff!#M_$kO4S6lO1S6!$B;%6!$B;84Q!sL%n!zo&n!#N;:!sw$oO2S6p!sl2!#Zx+!sq%!$@O%6q!#ZxF!s~%!$x[%6!$x[5!#Zx4!sY%!#]G%6!#]G76!$C'%6o!#9EE!sw&!#]r%6t!#ZxF!sY%!#\-%6u!#9GE!sY&!%SX%6v!#9HE!sY&w!sY&w!#ZxF!sY%!#^h%6x!#9JE!sY&!#^h%6y!#9KE!sY&!$;l%6z!#9LE!sY&!#^J%6{!#9ME!sY&!#^J%6|!#9NE!sY&!#^J%6}!#ZxC6k!#9P/}!#Zx_!tK%!#_<%6~!#9QC!#Xv2!sf$70O3S7!#^s%71!#9fC!sV%!sI$FQ72Q!}U1!sY+d!sY4!#^p%73!#9x4r!#ZxZe!#4?3ffgO5O5S74!#Zx=74O4S75O!#:L;o!#ZxL!t7$2!#ZxA74!#:N&76!#:N<!t`$!#Zx=!yS%!#ZxC!t`576!#:P<!tC4!#ZxH6kO4O3S77!#:Q177!#ZxC!z5%!$A^%78!#:RQ!s$,!#Zx/!#Ix1gO4S7!#b&%7!%XG7!#@O2hO4S7!$AC%7:!#7mE!sX%!%vv%7;!#J4F!sX$!$Ab%7<!#7kE!sX%!$yP%7=!#7jE!sX%!#^u%7>!#J4F!sX$!#^D%7?!#7hE!sX%!#^D%7@!#7gE!sX%!#^D%7A!#7fE!sX%B!sX&B!#7eE!sX%!#^D%7C!#7dE!sX%!#^D%7D!#J4Ch!#7b-7D!#J4_!tI$!#_5%7E!#7aR!se%FO3S7!#^m%7G!#7`D!sV$!$>B%7H!#5r%7:!|\%!s^'!sa+d!sa4!#^t%7I!#ZFCh!#ZFLiO4S7JO3S7K!#Jy9!sH$LO2S7M!#7V97:!#J|Li!#J|E!t@$N!#7W%O!#7W=L!#K#@h!#K#G!t`47O!#7U=L!#K#Wh!#7T$P!#7T2P!#K#C!z$$!$?]%7Q!#7SQ!yh07!#bu%7L!#6\F!wJ$R!zk&R!#6\F!sX$!#Zv%7S!#6\F!sX$!$?z%7T!#6\F!sX$!$x:%7U!#6\F!sX$!$?s%7V!#6\F!sX$!%Vo%7W!#6\F!sX$!#_2%7X!#6\F!sX$!#^`%7Y!#6\F!sX$!$wb%7Z!#6\F!sX$!#^B%7[!#6\Ci!#6\/[!#6\_!tI$!#_3%7\!#6\C!#4-$!#_1%7]!#6HD!sV$^O!z[%^Q7M!sV/!{V+!#lp%7K!#6-3!#3c$!#5uFj!#Yj=jO4S7_O!#FD:7L!#5lLj!#5lEj!#FB'!$z|=!t^$!#5i=i!#5iG!t]47!$z|=!tA4!#5iHi!#5i$!$z|27!$z|D!yt$!#b]%7!$z|P!yj1!#YhDh!#LO3ifj!#LO$cO4S7dO1S7!#ac%7e!{O84Q!sL%!#aY%7f!#M':!sw$!xN$h!sl2!#Yh+!sq%i!sq&i!#YhF!s~%!#]9%7!$xW7!#Yh2!sY%!$@-%7!$xX5DQ7!$CS%7g!#9CE!sw&!$@O%7l!#YhF!sY%!#]c%7m!#9EE!sY&!$xy%7n!#9FE!sY&!#\+%7o!#YhF!sY%!$<}%7p!#9HE!sY&!%Y3%7q!#9IE!sY&!#^f%7r!#9JE!sY&!#^f%7s!#9KE!sY&t!sY&t!#9LE!sY&!#^H%7u!#YhC7c!#9N/u!#Yh_!tK%!#_:%7v!#9OC!#Wf2!sf%wO3S7!#^q%7x!#9dD!sV$!$uH%7yQ!}U1!sY+d!sY4!#^n%7z!#9v4j!#YhZi!#4?3jfk!#4?${!#Yh>{O4S7|O!#:J;g!#YhM{!#YhF{!#:L'}!#:L=|!#Yh@!yS%!#YhD!t`47}!#:N=|!#YhW7c!#:O$~!#:O2~!#YhC!z5$8!$AB%80!#:PO!s$/!%Hx-!#?s2kO4S8!#a}%81!#7;EflO4S8!sK$FQ82!#IXF!sX$!#a~%83!#79E!sX%!$Ao%84!#78E!sX%!$@|%85!#IXF!sX$!$yS%86!#76E!sX%!$AC%87!#75E!sX%!#^q%88!#74E!sX%!#^@%89!#73E!sX%!#^@%8:!#72E!sX%!%Y^%8;!#IXCl!#70-8;!#IX_!tI$!#_1%8<!#7/R!se%=O3S8!#^i%8>!#7-C!sV%?O!zo%?!#Hc9!t$$@!|>%!sr'!#7J7!su%!#^R%8A!#YJCl!#YJLmO4S8BO3S8C!tt:!sH$DO2S8E!#7898@!#J\Lm!#J\E!t@$F!#79$8G!#79<8D!#J_@l!#J_G!t`48G!#77<!tA4!#J_HlO4O3S8H!#7618H!#J_C!y:$!#_4%8I!#75O!yf,!#6P5!w&$!&6Z%8J!#6PF!sX$!#Q^%8K!#6PF!sX$!#Zh%8L!#6PF!sX$!$w#%8M!#6PF!sX$!$?#%8N!#6PF!sX$!$w#%8O!#6PF!sX$!$>x%8P!#6PF!sX$!#^H%8Q!#6PF!sX$!$0H%8R!#6PF!sX$!#]Z%8S!#6PCm!#6P/S!#6P_!tI$!#^K%8T!#6PC!#3f$!#^I%8U!#6<D!sV$VO!z[%VQ8E!sV/!sY'8!#l-%8C!#5f3!#3C$!#5UFn!#Y&=nO4S8WO!#E^:8D!#5LLn!#5LEn!#E\&8X!#5I=W!#5I@m!#5IG!t]48X!#5I=W!#5IWm!#5I$Y!#5I2Y!#5IC!yt$!#au%8Z!#5IM!yh1!#Y$Dl!#Kg3mfnO5O5S8[O4S8\O1S8!#`y%8]!{M84Q!sL%!#`o%8^!#LC9!sw%_O2S8`!sl2!#Y$+!sq%a!sq&a!#Y$F!s~%!#\O%8!$@-5!#Y$4!sY%!$@/%8c!uM78!$Be%8!$Be4!#Y$5!sw%d!u,&d!#Y$F!sY%!#\{%8e!#9CE!sY&!$wp%8f!#9DE!sY&!#[D%8g!#Y$F!sY%!$wr%8h!#9FE!sY&!$ws%8i!#9GE!sY&!#]~%8j!#9HE!sY&!#]~%8k!#9IE!sY&!%WY%8l!#9JE!sY&!#]`%8m!#Y$C8[!#9L/m!#Y$_!tK%!#^R%8n!#9MC!#V~2!sf%oO3S8!#^1%8!%W?D!sV%!$=n%8qQ!}U1!sY+d!sY4!#^-%8r!#9t4b!#Y$Zm!#4?3nfo!#4?$s!#Y$=8sO4S8tO!#:H;_!#Y$L!t7$2!#Y$A8s!#:J'u!#:J=t!#Y$@!yS%!#Y$C!t`58u!#:L=t!#Y$W8[!#:M$v!#:M2v!#Y$C!z5%!$@X%8w!#:NM!s$1!#Y$'!#H|5oO4S8x!zc&x!#H|FpO4S8!$A/%8y!#6_E!sX%!#a>%8z!#6^E!sX%!$A,%8{!#H|F!sX$!$A+%8|!#6\E!sX%!$A'%8}!#6[E!sX%!$@8%8~!#6ZE!sX$9!#^1%90!#6YE!sX%!#]X%91!#6XE!sX%2!sX&2!#H|Cp!#6V-92!#H|_!tI$!#^I%93!#6UR!se%4O3S9!#^%%95!#6TC!sV%6O!zo$96!#H/9!t$$7!{d%!sr'!#6p7!su%!#]j%98!#XNCp!#XNLqO4S99O3S9:!tt:!sH$;O2S9<!#6^997!#J$Lq!#J$E!t@$=!#6_$9>!#6_<9!$wE@!y[%!#J'C!t`49>!#6]<9!$wCWfpO!x0$?!#6\19?!#J'C!y:$!$>>%9@!#6[M!{y1C!w$6!#_6%9A!#5tF!sX$!$>b%9B!#5tF!sX$!#QZ%9C!#5tF!sX$!$>b%9D!#5tF!sX$!$=q%9E!#5tF!sX$!$v$%9F!#5tF!sX$!$>9%9G!#5tF!sX$!$v$%9H!#5tF!sX$!#]|%9I!#5tC!%-2/9I!#5t_!tI$!$vq%9J!#5tC!#32$!#^E%9K!#5`D!sV$!&63%9LQ9<O!#5D59!#jj%9:!#523!~g%!#4yFr!#Wr=rO4S9MO!#DP:9;!#4pLr!#4pEr!#DN&9N!#4m=M!#4m@!%,3G!t]59N!#4m=M!#4mW!%,1$9O!#4m2O!#4mC!yt$!#aq%9P!#4mK!yf1!#WpDp!#JW3qfrO5O5S9QO4S9RO1S9!#ab%9S!{K84Q!sL%T!zi&T!#K39!sw%UO2S9V!sl2!#Wp+!sq%W!sq&W!#WpF!s~%!$?@%9!$?@7!#Wp2!sY%!$?A%9!$v{79!#bT%9!&rY4!#Wp5!sw%!$v|%9!$v|F!sY&!$?a%9!$v}F!sY&!$>q%9!$v~F!sY&!#\y%9!$w#F!sY&!$w$%9!$w$F!sY&!#[B%9!$w%F!sY&!$w&%9!$w&F!sY&!$w'%9!$w'F!sY&!#]|%9!$w+F!sY&!#]|%9!$w,C!sV$!#9J,!$w-_!tK&!$w/%9!$w/D!#Un2!sf%eO3S9!#^/%9f!#9`D!sV$gO!z{%gQ!}U1!sY+d!sY4!#^+%9h!#9r4X!#WpZq!#4?3rfs!#4?$i!#Wp=9iO4S9jO!#:F;U!#WpL9!$T,E!sK$!#:H%k!#:H=j!#Wp@!yS%!#WpC!t`59k!#:J=j!#WpW9Q!#:K$l!#:K2l!#WpC!z5%!#a4%9m!#:LK!s$3!$d\-!#HH2sO4S9!#`r%9n!#6,EftO4S9!$@E%9o!#6+E!sX%!#a9%9p!#HHF!sX$!$@C%9q!#6&E!sX%!#a:%9r!#6%E!sX%!$@A%9s!#6$E!sX%!$@@%9t!#6#E!sX%!$@?%9u!#5~E!sX%!$?L%9v!#HHCt!#5|/v!#HH_!tI$!#^v%9w!#5{R!se%xO3S9!#]}%9y!#5zD!sV$!%WO%9!'Ln9!t$%{!{2%!sr'!#6>8!su$!#]f%9|!#W>Ct!#W>LuO4S9}O3S9~!tt:uO4S:0O2S:1!#6+:!'B%Lfu!#ILE!t@$2!#6,$:3!#6,<:0!#IO@t!#IOG!t`4:3!#6'<!tA4!#IOHtO4O3S:4!#6&1:4!#IOCtO4S:!#^O%:5!#6%K!{w1E!v~6!$=t%:6!#5@F!sX$!$=t%:7!#5@F!sX$!#_0%:8!#5@F!sX$!$=t%:9!#5@F!sX$!#R0%::!#5@F!sX$!$=t%:;!#5@F!sX$!$='%:<!#5@F!sX$!$u6%:=!#5@Cu!#5@-:=!#5@_!tI$!$><%:>!#5@C!~V$:!$u}%:!&pnD!sV%!&pn%:@Q:1O!#4h59!#j2%9~!#4V3!~3%!#4EFv!#Vb=vO4S:!'O?<:0!#4<Lv!#4<Ev!#C@&:!'O==:!'O=@!xT%!#49C!t]4:!'O;=:!'O;Wfu!#49$!'O:2:!'O:C!yt%!#am%:!'O9J!yd1!#V`Dt!#IG3ufvO5O5S:EO4S:FO1S:!#a\%:G!{I84Q!sL%!$xe%:H!#I{9!sw%IO2S:!#4~2!#V`+!sq%K!sq&K!#V`F!s~%!$?6%:!&777!#V`2!sY%!$?7%:!&785DQ:!#c=%:!%Z?4!#V`5!sw%N!u,&N!#V`F!sY%!$?W%:!$?W8!t48!#\e%:P!#9@E!sY&!$?Y%:Q!#V`F!sY%!$?Z%:R!#9BE!sY&!#\w%:S!#9CE!sY&!$>k%:T!#9DE!sY&!#[@%:U!#9EE!sY&!$v:%:V!#9FE!sY&!$v;%:W!#V`C:E!#9H/W!#V`_!tK%!#^l%:X!#9IC!#T^2!sf%YO3S:!$;p%:Z!#9^C!sV%[O!z{%[Q!}U1!sY+d!sY4!#^&%:!&_}4:L!#V`Zu!#4?3vfw!#4?$]!#V`=:]O4S:^O!#:D;I!#V`L:!&pzE!sK$!#:F%_!#:F=!'Ot@!yS&!#V`C!t`5:_!#:H=!'OvW!tZ$O3S:`!#:I2`!#V`C!z5%!#a2%:a!#:JI!s$5!#V`/!#Gl1wO4S:!#ab%:!&90GxO4S:!#aa%:!&90G!sX$!#`n%:!&90G!sX$!$@?%:!&90G!sX$!#a5%:!&90G!sX$!$@=%:!&90G!sX$!#a6%:!&90G!sX$!$@;%:!&90Dx!#5J/!&90`!tI$!$A'%:j!#5IR!se%kO3S:!$@a%:l!#5HD!sV$mO!#5H$m!#Fw9!t$$n!zX%!sr'!#5d8!su$!#]b%:o!#V-Cx!#V-LyO4S:pO3S:q!tt:!sH$rO2S:s!#5R:n!#HpLy!#HpE!t@$t!#5S%!$>#=:!&o$Ax!#HsG!t`4:!$=}=:!&o$Xx!#5P$!$=|2:!$=|C!y:%!#^'%:!$={J!y`1G!v|6!$x%%:x!#4dF!sX$!#^k%:y!#4dF!sX$!$=j%:z!#4dF!sX$!$=j%:{!#4dF!sX$!#_&%:|!#4dF!sX$!$=j%:}!#4dF!sX$!#R^%:~!#4dC!'GX/:~!#4d_yO4S;!$>[%;0!#4dC!}z$;!$>Y%;!%X2D!sV%!sI$FQ;2Q:sO!#445:!#iR%:q!#B`4t!#3iJz!#UR=zO4S;3O!#B4;r!#3`Lz!#3`Ez!#B2&;4!#3]<!t^$!#3]=!'FYG!t]5;4!#3]<!tA4!#3]H!'FW$;5!#3]1;5!#3]C!yt$!#ai%;6!#3]G!yb1!#UPDx!#H73yfzO5O5S;7O4S;8O1S;!#aV%;!+1/84Q!sL%:!ze&!$Aa9Q!sw%;O2S;<!sl2!#UP+!sq%!&qM%;=!#UPF!s~%!#_g%;!#_g5!#UP4!sY%!#_j%;!%Vi5DQ;!#c7%;!#c74!#UP5!sw%!#`3%;@!#UPF!sY%!$?M%;!$?MF!sY&!$?N%;!$?NF!sY&!$?O%;!$?OF!sY&!#\a%;!$?PF!sY&!$?Q%;!$?QF!sY&!$?R%;!$?RF!sY&!#\u%;!$?SF!sY&!$?T%;!$?TF!sY&!#[>%;!$?UC!sV$!#4z+;!$?V_!tK&!$?W%;!$?WD!#SN2!sf%KO3S;!#^I%;L!#9\C!sV%!+,m%;MQ;!$?l7!#94/!sY%!$vX%;N!#9n3;>!#UPZy!#4?3zf{!#4?$O!#UP=;OO4S;PO!#:B:;!$@RL!sr$!uE%!#UP=;O!#:D'Q!#:D=P!#UP@!yS%!#UPC!t`5;Q!#:F=P!#UPW;7!#:G$R!#:G2R!#UPC!z5%!#a0%;S!#:HG!s$7!'Yx/!#G81{O4S;!#a`%;T!#G8F|O4S;!#a_%;U!#4vE!sX%!#a^%;V!#4uE!sX%!#a]%;W!#4tE!sX%!#`j%;X!#4sE!sX%!$@W%;Y!#4rE!sX%!#a1%;Z!#G8C|!#4p/Z!#G8_!tI$!$A$%;[!#4oR!se%\O3S;!$@^%;!%XTD!sV%!$vc%;!$vc9!t$%_!y~%!sr'!#528!su$!$@D%;`!#TvC|!#TvL}O4S;aO3S;b!tt:!sH$cO2S;d!#4x:!$kvLf}!#H<E!t@$e!#4y%f!#4y=c!#H?@|!#H?G!t`4;f!#4w=c!#H?W|!#4v$g!#4v2g!#H?C!y:$!#^p%;h!#4uG!{s1K!vz6!#_6%;!'P{G!sX$!#^E%;!'P{G!sX$!$xI%;!'P{G!sX$!#^e%;!'P{G!sX$!$>9%;!'P{G!sX$!$=`%;!'P{D}!#40/!'P{`!tI$!#_m%;!'P{D!}F%!$>O%;!$xbD!sV%!$xb%;qQ;dO!#3X5;!#hr%;b!#AR4e!#35J~!#TB=~O4S;!'P{<;c!#3+L~!#3+E~!#@|'!'P{=;!#`yA}!#3%G!t]4;!'P{=;!#`yX}!#3%$!'P{2;!'P{D!yt$!$A{%;!'P{F!y`1!#T@D|!#G#3}f~!#G#$vO4S;wO1S;!#aP%;!'Pk:!sL%!%ZI%;!'Pk:!sw%zO2S;!'Pk<!sq%!'Pk%;!'PkG!s~%!#`R%;!'PkG!sY%!#`S%;!&8Q7;!#c1%;!'PkG!sw$<!{}$FQ<!'PkG!sY%!#`+%<!'PkG!sY%2!sY&!'PkG!sY%!$vp%<!'PkG!sY%!%V<%<!'PkG!sY%!$?i%<!'PkG!sY%!#\]%<!'PkG!sY%!$?I%<!'PkG!sY%!$?J%<!'PkG!sY%!#\s%<!'PkD;!'Pk/<!'Pk`!tK%!$@>%<!'PkT!sf%;O3S<!$?w%<!'PkD!sV%!#^D%<=Q;!'PkD!sY%!#^D%<!'Pk4;!'Pk[}!#4?3~p+01@O5O5S<!'Pn><?O4S<!'Pn<;!'PnM<!'PnF<!'Pn'<!'Pn=<!'PnA;!'PnH!t`5<!'Pn=<!'PnX;!'Pn$<!'Pn2<!'PnD!z8%!#a1%<!'Pnf!#4H3!xv%4S<!#ad%<!#adFp+01AO4S<!#af%<!#afF!s[+!#ah%<!#ahF!s[+!#aj%<!#ajF!s[+!#al%<!#alF!s[+!#an%<!#anC!sX&!#4V,!#ap_!tO+!#ar%<!#arS!sh+KO3S<!#at%<!#atD!sV%!#at%<M!~i9!t'+N!yj%!su'!#4y8!sx$!$@b%<O!#T/B!vh'!#55Hp+01BO4S<PO3S<Q!t}=!sK$RO2S<S!#4m9<N!#4mK!sw&O!#4oA!tF+T!#4t%U!#4t=R!#4t?!yv+!#4vB!ti8<U!#4x=R!#4xV!t^&O3S<V!#4z2V!#4zB!yU+!#_P%<W!#4|E!|=1M!w/9!#_o%<X!#42I!s[$!#_r%<Y!#42I!s[$!#_u%<Z!#42I!s[$!#_/%<[!#42I!s[$!$B/%<\!#42FB!#42/\!#42b!tO$!#`I%<]!#42C!}<%!$y~%<^!#3sD!sV$_O!#3s$_Q<SO!#3T5<!$Kp%<Q!#3B3!|h%!#3-IC!#@j<!sE&S<`O!#@l:<R!~}PC!~}IC!#@p'!+mU=!td$!~zAB!~zK!tf4<!+m[=!tG4!~zLB!~z%!+m^2<b!~zG!z4$!$C&%<!+maD!yv1!#TACp+01A!#G'2!tE$!v>%5O5S<dO4S<eO1S<!$Bt%<!%\484Q!sL%!$|y%<g!#Gb:!sw$hO2S<i!sl2!#TJ+!sq%j!sq&j!#TJF!s~%!#af%<!#af7!#TJ2!sY%!#ag%<!%[17<!#dc%<!$DU4!#TJ5!sw%!$Ao%<m!#TJF!sY%!#b/%<!$xiF!sY&!#a?%<!$xjF!sY&!#aB%<!$xkF!sY&!$6@%<!$xlF!sY&!$xm%<!$xmF!sY&!$xn%<!$xnF!sY&!$xo%<!$xoF!sY&!#]s%<!$xpF!sY&!$xq%<!$xqC!sV$!#9f,!$xr_!tK&!$An%<!$xsS!sf&xO3S<!$A/%<!$xtD!sV%!$xt%<zQ!}U1!sY+d!sY4!$A-%<{!#:34k!#TJYp+01B!#4H6Cp+01D!#4H$|!#TP>|O4S<}O!#:b;h!#TPM|!#TPF|!#:^'~!#:^=}!#TP@<!'8GG!t`6<~!#:Z=}!#TPW<!'8I$=0!#:X1=0!#TPC!z>$=!#bO%=1!#:VC!s$;!#TP/!#Fg4DO4S=2!t4&2!#3uEp+01EO4S=!#c+%=3!#3wE!s[+!#c-%=4!#3yE!s[+!#c0%=5!#3{E!s[+!#c2%=6!#FgF!$e7/=6!#Fgb!tO$!#d$%=7!#4%R!sh+8O3S=!#ca%=9!#4'C!sV%!$A`%=:!#Er<!t'$;!y5%!su'!#4J7!sx%!#by%=<!#SsFE!#SsOFO4S==O3S=>!t}=!sK$?O2S=@!#489=;!#GtOF!#GtH!tF$A!#4?$=!$xx==?!#GwCE!#GwJ!ti4=!$x~=!tG4!#GwK!$e^$=!$y%2=C!#GwF!yU$!#`c%=!$y+D!|;1O!w,9!#`}%=E!#3SI!s[$!#`}%=F!#3SI!s[$!#`}%=G!#3SI!s[$!#`}%=H!#3SFF!#3S/H!#3Sb!tO$!#aq%=I!#3SC!|]%!#`x%=J!#3<D!sV$!${U%=KQ=@O!~u6=!#mS%=!#mS4!|1%!~OJG!#S<@GO4S=LO!#?X:=?!~FPG!~FIG!#?\&=M!~C>L!~CDF!~CK!tf4=M!~C>L!~C[F!~C%N!~C3N!~CG!z4$!#e=%=O!~CB!yt1!#S:GE!#Ep6F!v<%5O5S=PO4S=QO1S=!$~f%=!&?B84Q!sL%S!{$&S!#FL9!sw%TO2S=U!sl2!#S:+!sq%!&=V%=V!#S:F!s~%!#bZ%=!$C+7!#S:2!sY%!#b<%=!$|q7=!$Ec%=!%$E4!#S:5!sw%!+n,%=Y!#S:F!sY%!#bV%=!#bV8!t48!#bT%=!#bT8G!sY7!#bR%=\!#S:F!sY%!#a\%=]!tg8M!sY7!#a_%=!%\_8O!sY7!%\_%=_!#9lE!sY&!$CA%=`!#9jE!sY&!$zS%=a!#9hE!sY&!$8/%=b!#S:C=P!#9d/b!#S:_!tK%!#^j%=c!#9bC!#Q82!sf%dO3S=!$zO%=!'TJD!sV%!&qo%=fQ!}U1!sY+d!sY4!$zN%=g!#:14W!#S:]F!#4H6Gp+01H!#4H$h!#S:==hO4S=iO!#:`;T!#S:L!t7$2!#S:A=h!#:\'j!#:\=i!#S:@!y\%!#S:C!t`5=j!#:X=i!#S:W=P!#:V$k!#:V2k!#S:C!z>%!#bk%=l!#:TA!s$=!#S:/!#F04HO4S=!$F0%=m!#3BEp+01IO4S=!#c&%=n!#3DE!s[+!#c+%=o!#3FE!s[+!#c-%=p!#F0FI!#3J/p!#F0b!tO$!#c|%=q!#3LR!sh+rO3S=!#c]%=!,P0D!sV%!'V/%=t!#E;<!t'$u!xX%!su'!#3m8!sx$!#cF%=v!#R]FI!#R]OJO4S=wO3S=x!t}=!sK$yO2S=z!#3[:u!#G=OJ!#G=H!tF${!#3b%|!#3b=y!#G@CI!#G@J!ti4=|!#3f=y!#G@ZI!#3h$}!#3h2}!#G@F!yU$!$D{%=~!#3jA!|91Q!w'8>!$}z%>0!~tJ!s[$!#aP%>1!~tJ!s[$2!s[&2!~tGJ!~t/>2!~tc!tO$!#ak%>!&=cD!{~$>!#af%>4!~]E!sV$!-Iq%>5Q=zO!~>6=!$LK%=x!#>s4{!}pNK!#Q~@KO4S>6O!#>D;y!}gPK!}gIK!#>H&>7!}d=!td$!}dAJ!}dK!tf4>7!}d=!tG4!}dLJ!}d$>8!}d2>8!}dG!z4$!#dr%>9!}d@!yr1!#Q|GI!#DZ6J!v:%5O5S>:O4S>;O1S>!#dt%>!%ah84Q!sL%!$He%>=!#E69!sw%>O2S>?!sl2!#Q|+!sq%!$~o%>@!#Q|F!s~%!$~o%>!$~o7!#Q|2!sY%!$~o%>!$~o7>!#[|%>!%%o4!#Q|5!sw%C!u,&C!#Q|F!sY%!#bj%>!$DO8!t48!#bN%>!'VS8G!sY7!#bL%>F!#Q|F!sY%!#bJ%>!$DI8M!sY7!#bH%>!+6e8O!sY7!#aR%>!+6f8Q!sY7!#aU%>J!#9hE!sY&!&>w%>K!#9fE!sY&!$Cn%>L!#Q|C>:!#9b/L!#Q|_!tK%!%^y%>M!#9`C!#Oz2!sf%NO3S>!#^?%>O!#9uC!sV%PO!z{%PQ!}U1!sY+d!sY4!$9E%>!$9E4>A!#Q|]J!#4H6Kp+01L!#4H$R!#Q|=>RO4S>SO!#:^:>>!#Q|L!t7$2!#Q|A>R!#:Z'T!#:Z=!+7X@!y\&!#Q|C!t`5>T!#:V=!+7ZW!tZ$O3S>U!#:T2U!#Q|C!z>%!$~h%>V!#:R?!s$?!#Q|/!#EQ4LO4S>!#c>%>W!~gFp+01MO4S>!#c@%>X!~iF!s[+!$FV%>Y!#EQFM!~m0Y!#EQb!tO$!#cr%>Z!~oS!sh+[O3S>!#cS%>\!~qE!sV$]O!~q%]!#D\<!t'$^!w{%!su'!#388!sx$!#c<%>_!#QGFM!#QGONO4S>`O3S>a!t}=!sK$bO2S>c!~~;^!#F^ON!#F^H!tF$d!#3,%e!#3,=b!#FaCM!#FaJ!ti4>e!#31=b!#FaZM!#33$f!#332f!#FaF!yU$!#d;%>g!#35?Q!~=B!w%$!$BM%>h!~=J!s[$!%#o%>i!~=GN!~=0i!~=c!tO$!%$f%>!%`,D!{G%!$E|%>!+r7D!sV%!'Xf%>lQ>cO!}_6>!#lU%>a!#=_4d!}9NO!#Ph@OO4S>!+r=<>b!}0PO!}0I!%?5'>!+rC=>m!},DN!},K!tf4>!+rI=>m!},[N!},%!+rL2>o!},G!z4$!#e=%>!+rO>!yp1!#PfGM!#CD6N!v8%5O5S>qO4S>rO1S>!#dO%>!+rB:!sL%!#dE%>!+rB:!sw%uO2S>!+rB<!sq%!+rB%>!+rBG!s~%!#Yk%>!+rBG!sY%!$GZ%>!+rB7>!$Je%>!+rBG!sw%!$G{%>!+rBG!sY%!$G{%>!+rBG!sY%!%b+%>!+rBG!sY%!%$Y%>!+rBG!sY%!#b\%>!+rBG!sY$?!#bB%?!+rBG!sY%!#b@%?!+rBG!sY%2!sY&!+rBG!sY%!#aH%?!+rBG!sY%!#aK%?!+rBD>!&k6/?!+rB`!tK%!$D{%?!+rBT!sf%6O3S?!$Cb%?!+rBD!sV%!+rB%?8Q>!+rBD!sY%!#^2%?!+rB4>x!#Pf]N!#4H6Op+01PO5O5S?!+rK>?:O4S?!+rK<>!+rKM?!+rKF?!+rK'?!+rK=?!+rKA>!+rKH!t`5?!+rK=?!+rKX>!&l@$?!+rK2?!+rKD!z>%!#_y%?!+rKh!#Dr5PO4S?!%cE%??!#DrIQO4S?!&{s%?@!#DrF!&c|/?@!#Drb!tO$!#d-%?A!~:S!sh+BO3S?!%%M%?C!~<E!sV$D!~<&D!#C}<!t'$E!wF%Q!~[@!sx$!#c2%?F!#P1FQ!#P1ORO4S?GO3S?H!t}=!sK$IO2S?J!~I:?E!#F#OR!#F#H!tF$K!~P&L!~P>I!#F&CQ!#F&J!ti4?L!~T>I!#F&Z!&dK$?M!~V3M!#F&F!yU$!%d@%?N!#F&KU!w#9!#dD%?O!}^GR!}^0O!}^c!tO$!&DN%?P!}^D!zh%!#e:%?Q!}GE!sV$!+;X%?RQ?!#Bq/!sY'?!#kl%?H!|n4?K!|ZNS!#OR@SO4S?!#e\<?I!|QPS!|QIS!#;x'!#e`=?S!|NDR!|NK!tf4?!#ed=?S!|N[R!|N%!#ef2?U!|NG!z4$!#eh%?!#eh<!yn1!#OPGQ!#B-6R!v6%5O5S?WO4S?XO1S?!#dp%?!%e<84Q!sL%!&~B%?Z!#Bb:!sw$[O2S?\!sl2!#OP+!sq%!#cA%?]!#OPF!s~%!$Gk%?!$Gk7!#OP2!sY%!#cU%?!,U57?!$JM%?!$JM4!#OP5!sw%`!u,&!,U6F!sY&!#ZZ%?!,U7F!sY&!$H1%?!&C-F!sY&!$G?%?!&C/F!sY&!&C0%?!&C0F!sY&!$G`%?!&C1F!sY&!%#<%?!&C2F!sY&!#bN%?!&C3F!sY&!#b6%?!#b6F!sY&!#b4%?!#b4C!sV$!#9^,!#b2_!tK&!#b0%?!&C7S!sf&kO3S?!$D{%?!&C8D!sV%!%$G%?mQ!}U1!sY+d!sY4!$DC%?n!#:'4^!#OP]R!#4H6!s'$T!#4H$o!#OP>oO4S?pO!#:Z;[!#OPMo!#OPFo!#:V'q!#:V=p!#OP@!y\%!#OPD!t`4?q!#:R=p!#OPW?W!#:P$r!#:P2r!#OPC!z>%!#aP%?s!#Cv=!s$A!%{9/!y85TO4S?!%+3%?t!#D;FU!}[/!sx6!sF$!#DO`UO4S?!#aV%?u!}qS!sh+vO3S?!%++%?w!}sE!sV$!']>%?!$H\=!t'$y!v}%!~:A!sx$!%b5%?z!#O/FU!#O/OVO4S?{O3S?|!t}=!sK$}O2S?~!~$;!$?rPV!#E\HVO4S@0!~/%@1!~/>}!#E_CU!#E_J!ti4@1!~3>}!#E_Z!/T1$@2!~52@2!#E_FUO4S@!#da%@3!#E_@!};;V!};BV!};e!x,$!#e}%@4!};D!zE$@!#e0%@!'_KD!sV%!'_K%@6Q?!-ju7?!#kS%?!'-]4!yq%!|7JW!#Nd@WO4S@7O!#;0;}!|-PW!|-IW!#;4&@8!|'=!td$!|'AV!|'K!tf4@8!|'=!tG4!|'LV!|'%9!|'39!|'G!z4$!%j+%@:!|':!yl1!#NbGU!#A@6V!v4%5O5S@;O4S@<O1S@!''+%@!+y<84Q!sL%!/Q~%@!%-39Q!sw%?O2S@@!sl2!#Nb+!sq%A!sq&A!#NbF!s~%!$HA%@!+x>7!#Nb2!sY%!#cX%@!+x?7@!#fk%@!#fk4!#Nb5!sw%!#cy%@D!#NbF!sY%!$HA%@!%'i8!t48!#d5%@!-7U7!#Nb2!sY%!$HA%@G!#NbF!sY%!#[S%@!$HA8M!sY7!$HA%@!$HA8O!sY7!$HA%@!$HA8Q!sY7!$HA%@!+?Y8S!sY7!$HA%@!+?Z8U!sY7!$GO%@M!#NbC@;!#9p-@M!#Nb_!tK%!#cZ%@N!#CoR!sf&OO3S@!#b,%@P!#9oC!sV%QO!z{%QQ@!%-k7!#9G/!sY%!%#j%@!,IP4@B!#Nb]V!#4H6Wp+01X!#4H$!#b@=Q@SO4S@TO!#:X:@!%/TL!sr$!uN%!#Nb=@!#b:'@!%gb=!t`$!#Nb=!y\%!#NbC!t`5@!%g^=!tC4!#NbH@;!#:N$!%g\2@!%g\C!z>&!$Gf%@!%gZF!s$9f0!#Cp<X!#CpAX!#CpdYO4S@!$IG%@!''TS!sh+YO3S@!$H0%@!''VD!sV%!''V%@[!#B{<!t'$\!vH%!}]A!sx$!%+e%@]!#N,FY!#N,OZO4S@^O3S@_!t}=!sK$`O2S@a!}K;\!#D}OZ!#D}H!tF$b!}R&c!}R>!%f:DY!#E$J!ti4@c!}V>!%f:[!/Cz$@d!}X3d!#E$F!yU$!#e#%@e!#E$D!|18!v{$!#e9%@f!|1D!y;%!#e6%@g!{rE!sV$!/S=%@hQ@a!{S7@!#k,%@!$O\4@b!{,N[!#L{@[O4S@!%-=<@`!z|P[!z|I[!#9M'!%-A=@i!zyDZ!zyK!tf4@!%-E=@i!zy[Z!zy%!%-G2@k!zyG!z4$!#hL%@!%-I8!yj1!#LyGY!#?W6Z!v2%5O5S@mO4S@nO1S@!%,M%@!%,M84Q!sL%p!zv&p!#@3:!sw$qO2S@r!sl2!#Ly,!sq$s!sq&s!#LyG!s~$!#cC%@!%hP7!#Ly3!sY$!#b9%@!#b97@!%-4%@!%-44!#Ly6!sw$v!u,&v!#LyG!sY$!#bv%@w!#IO7!t48!$Gi%@!&G{8G!sY7!$Gi%@y!#LyG!sY$!#c5%@!'&O8M!sY7!$GK%@!$GK8O!sY7!#Zv%@!'&Q8Q!sY7!$GK%@!+A>8S!sY7!$GK%@!,ZQ8U!sY6A!$GK%A0!#LyD!+b3/A0!#Ly`!tK$!$H=%A1!#BcR!sf&2O3SA!#b9%A3!#9mC!sV%4O!z{$A4Q!}U1!sY+d!sY4!#`u%A5!#:#4t!#Ly]Z!#4H6[p+01\O5O5SA6!#Ly=A6O4SA!#`S<@q!#LyL!t7$2!#LyAA6!#:R&A!#`O=A!#`O@!y\&!#LyC!t`5A!#`K=A!#`KW!tZ$O3SA!#`I2A!#`IC!z>&!#`G%A!#`G:!s$E!$E//!#Bf4\O4SA!'%0%A!03~Sp+01]O4SA<O3SA!#`v%A!04$D!sV%!#a$%A!%h5=!t'$?!u@%!|UA!sx$!$Fk%A@!#KqF]!#KqO^O4SAAO3SAB!t}=!sK$CO2SAD!|C:A!%^lP^!#CsH!tF$E!|J&F!|J>C!#CvC]!#CvJ!ti4AF!|N>C!#CvZ!/2D$AG!|P3G!#CvF!yU$!#bi%AH!#CvE!{R/!x\%!#bt%AI!{;E!sV$!+{K%AJQAD!zt7A!#h8%AB!zb4AE!zNN_!#K:@_O4SAKO!#7b:AC!zEP_!zEI_!#7f'!$JE=!td$!zBA^!zBK!tf4A!$JE=!tG4!zBL^!zB%!$JE2A!$JEG!}R$!#ei%A!$JE6!yh1!#K8G]!#=n6^!v0%5O5SAOO4SAPO1SA!$Hu%AQ!#K89!sL%!$Hk%A!->p9Q!sw%SO2SAT!sl2!#K8+!sq%!-uP%AU!#K8F!s~%!$D3%AV!#K8F!sY%!#aZ%A!04E7A!',o%A!-;&F!sw&X!u,&X!#K8F!sY%!$Dj%AY!#K8F!sY%!#`\%AZ!#K8F!sY%!$C3%A[!#K8F!sY%!%&,%A\!#K8F!sY%!#`s%A]!#K8F!sY%!$Em%A^!#K8F!sY%!#Yf%A_!#K8F!sY%`!sY&`!#K8F!sY%!$EO%Aa!#K8CAO!#K8/a!#K8_!tK%!$FA%Ab!#K8S!sf%cO3SA!$Ex%Ad!#9kD!sV$!/Sm%AeQA!-;K7!#Aa0!sY$!#_b%Af!#9}4V!#K8]^!#4H6_p+01`!#4H$g!#K8>gO4SA!0cv<A!-<:L!sr$!uN%!#K8>g!#:P'i!#:P=h!#K8@!y\%!#K8D!t`4Ai!#:L=h!#K8WAO!#:J$j!#:J2j!#K8C!z>%!%'I%Ak!#K8e!#J[D!/%x$A!#_y%A!$IGD!sj6aO4SAmO3SA!-<I%An!#AN<!sS$o!tw%!|4A!sx$!%#q%Ap!#JoFa!#JoObO4SAqO3SAr!t}=!sK$sO2SAt!{z;o!#CPOb!#CPH!tF$u!|%&!04U=As!#CSCa!#CSJ!ti4A!04[=!tG4!#CSK!-yD$A!04^2Aw!#CSF!yU$!#am%Ax!#CSC!#7P/!xZ$!''$%AyQAt!zB7A!&P4%A!,+74!wV%!ytJc!#J=@cO4SAzO!#6g;s!ykPc!ykIc!#6k'{!yh>z!yhDb!yhK!tf4A{!yh>z!yh[b!yh%|!yh3|!yhG!|x$!#e`%A}!yh4!yf1!#J;Ga!#<q6b!v-%5O5SA~O4SB0O1SB!#dM%B!#dM84Q!sL%!s?$FQB2!#=M:!sw$3O2SB4!sl2!#J;+!sq%!%g1%B5!#J;G!s~$!&Ij%B6!#J;G!sY$!%+8%B!&Ht7B!#fM%B3!#J;G!sw$!%+Y%B8!#J;G!sY$!%+Y%B9!#J;G!sY$!#`{%B:!#J;G!sY$!#`H%B;!#J;G!sY$!%cz%B<!#J;G!sY$!#`g%B=!#J;G!sY$!%%H%B>!#J;G!sY$!$A$%B?!#J;G!sY$!#`~%B@!#J;G!sY$!%#u%BA!#J;D~!#J;-BA!#J;`!tK$!#[B%BB!#J;T!sf$CO3SBD!sk&D!#AcC!sV%EO!z{%EQ!}U1!sY+d!sY4!$Cj%B!%$y4B6!#J;]b!#4H6cp+01dO5O5SB!&Dx=QBGO4SBHO!#:R:B3!#J;LB!&DtE!sK$!#:N$BI!#:N<!t`$!#J;>~!#J;G!t`5BI!#:J<!tC4!#J;I~O4O3SBJ!#:H1BJ!#J;D!z>$!$F{%BK!#J;h!#IOA!&_N$B!,$|%BL!#@]<d!v[%!{BB!t16!-b]$B!$H=%BM!#I]Fe!#I]Of!t0%N!u3=fO4SBOO!{>;!sX6e!$?I$!#B~Kf!#B~H!tW$P!{Y&!'hr=!t{$!#C%@e!#C%J!ti4B!'hv=!tG4!#C%K!xV&!'hx2BR!#C%FeO4SB!#b1%BS!#C%;!z2'B!#fk%B!'oL4!v|%!yPJg!#I9@gO4SB!$K/<BO!y9Pg!y9I!#X~'B!$K3=BT!y6Df!y6K!tf4B!$K7=BT!y6[!}\&!$K92B!'3oG!|F$!#h_%B!$K;2!#4=0!#I7Ge!#;m6f!v+%5O5SBXO4SBYO1SB!#gv%BZ!#I7:!sL$!$IJ%B!$IJ9Q!sw%\O2SB]!sl2!#I7,!sq$!'jS%B^!#I7F!s~%!#fs%B!09<F!sY&!#fs%B!#fs7B!#iU%B\!#I7F!sw%!,cL%Ba!#I7F!sY%!#fG%Bb!#I7F!sY%!%,b%Bc!#I7F!sY%!#fh%Bd!#I7F!sY%!$Ga%Be!#I7F!sY%!#fk%Bf!#I7F!sY%!$GR%Bg!#I7F!sY%!%,b%Bh!#I7F!sY%!%,b%Bi!#I7F!sY%!%+p%Bj!#I7CB!$TY/Bj!#I7_!tK%!#dL%Bk!#I7S!sf%lO3SB!&K+%Bm!#I7D!sV$!#c]%BnQ!}U1!sY+d!sY4!$DV%B!+J34B_!#I7]f!#4H6gp+01h!#4H$p!#I7>pO4SBqO!#:P;!$T4L!sr$!uN%!#I7>p!#:L'r!#:L=q!#I7@B!1%qG!t`6Br!#:H=q!#I7WB!1%s$Bs!#:F2s!#I7C!z>%!$Hj%Bt!#I7b!z:8!#@S5!-_e$B!$IW%Bu!#H/Fh!#H/Oi!#A]@iO4SBvO!z3<v!#A]Oj!#A]H!-V/'Bw!z7=!t{6jO4SBx!#AtCi!#AtJ!t}4Bw!zR>x!#AtZ!-VO$By!zT3y!#AtF!wg$!$LR%Bz!#At5!wr,x!wrPk!wrIk!wr+{!wrPkO4SB|!wrDj!wrK!t}4B!#h{=B|!wr[j!wr%!&S,2B!&S,G!z^$!$O&%B!&S,0!~t1!#FfGi!#9D6j!v&%5O5SC0O4SC1O1SC!t/$SQC!'p?84Q!sL%!0z/%C!#9x:!sw%4O2SC5!sl2!#Ff+!sq%!%/-%C6!#FfF!s~%!#hD%C7!#FfF!sY%!'o<%C!'o<7C!%1b%C4!#FfF!sw%9!u,&9!#FfF!sY%!#hD%C:!#FfF!sY%!#hD%C;!#FfF!sY%!#hD%C<!#FfF!sY%!#hD%C=!#FfF!sY%!#hD%C>!#FfF!sY%!#hD%C?!#FfF!sY%!#hD%C@!#FfF!sY%!#hD%CA!#FfF!sY%!#gR%CB!#FfCC0!#Ff-CB!#Ff_!tK%!%,r%CC!#FfS!sf%DO3SC!%,3%CE!#FfC!sV%FO!z{%FQ!}U1!sY+d!sY4!%,0%CG!#?>3C7!#Ff]j!#4H6kp+01l!#4H$H!#Ff=CHO4SCIO!#?Y:C!#`KL!sr$!uN%!#Ff=CH!#:a&CJ!#:a<C!%j}@!y\&!#FfC!t`5CJ!#:F<C!%jyW!tZ$O3SCK!#:D1CK!#FfC!z>%!%0A%CL!#Ff^!#eY>l!#eYQm!#?sHm!x8&!#?pO!t&%!#?m@m!#?mJn!twI!-Ce&!xi=!tw6n!tw4!#@EK!$^G$C!$MY2C!$MYGmO4SC!#el%CN!#@E3!vM6n!vMKo!vMIo!vMWo!vM]n!vM%!,m92CO!vMGnO4SC!%6~%C!,m<-!#740!#CjGm!#6H6n!uT%5O5SCQO4SCRO1SC!#k$%C!,m#:!sL%!,m#%C!,m#:!sw%UO2SC!,m#<!sq%!,m#%C!,m#G!s~%!%0c%C!,m#G!sY%!$OL%C!%m87C!+V+%C!,m#G!sw%!%mc%C!,m#G!sY%!$Oj%C!,m#G!sY%!#e;%C!,m#G!sY%!$Oj%C!,m#G!sY%!$Oj%C!,m#G!sY%!#gu%C!,m#G!sY%!#gu%C!,m#G!sY%!$Oj%C!,m#G!sY%!#gW%C!,m#G!sY%!#gW%C!,m#DC!&0%/C!,m#`!tK%!#hI%C!,m#T!sf%eO3SC!#h$%C!,m#D!sV%!'o+%CgQC!,m#D!sY%!#g}%C!,m#4CX!#Cj]n!#4H6op+020!#4H$!,m0>CiO4SC!,m0<C!,m0MC!,m0FC!,m0'C!,m0=C!,m0AC!,m0H!t`5C!,m0=C!,m0XC!&/c$C!,m02C!,m0D!z>%!#je%C!,m0_!#>:420!#>:I21!#>:G21!#>:U!t&&!#>:V!sa$3SCn!vv3n!#>:E21O4SC!#mT%Co!#>:1!tRM2!tR%p!tR3p!tRG2O4SC!%1k%C!%1k&!#3a2!#?dF21!~B622p+023!~B%rO4SCsO1SC!#j8%Ct!#?d:!sL$u!#4m%u!~v;!sw$vO2SCw!sl2!#?d,!sq$!%nV%Cx!#?dG!s~$!%2[%Cy!#?dG!sY$!#e/%C!-Lp7C!':e%Cv!#?dG!sw${!u,&{!#?dG!sY$!%2y%C|!#?dG!sY$!$L?%C}!#?dG!sY$!#bu%C~!#?dGrO4SD!%2y%D0!#?dG!sY$!$L`%D1!#?dG!sY$2!sY&2!#?dG!sY$!$K%%D3!#?dG!sY$!#ac%D4!#?dG!sY$!%2S%D5!#?dDr!#?d-D5!#?d`!tK$!$NU%D6!#?dT!sf$7O3SD!#dn%D8!#?dC!sV%!#dM%D9Q!}U1!sY+d!sY4!#dM%D!-@Y4Cy!#?d\22!#4H63p+024O5O5SD;!#?d=D;O4SD<O!#?d;!#u'L!sr$!uN%!#?d=D;!#?d&D=!#?d<!t`$!#?d>r!#?dG!t`5D=!#<&<!tC4!#?dIrO4O3SD>!#:@1D>!#?dD!z>$!#g^%D?!#?d_!#<?K4O4O3!tz2!s[D5!s[$!#<`E5O4SD!#iM%D@!#<`0!t<L6!t<K6O4SD!#j0%D!#j08!#=tG5!|R76p+027!|R%BO4SDCO1SD!$RR%D!0H?84Q!sL%!$RH%DE!}-;!sw$FO2SDG!sl2!#=t+!sq%!,ml%D!1^^F!s~&!%2H%D!1^_F!sY&!%n>%D!+T&7D!$T4%DF!#=tF!sw%!'rQ%DK!#=tF!sY%!#eA%DL!#=tF!sY%!$ME%DM!#=tF!sY%!#`L%DN!#=tF!sY%!&R0%DO!#=tF!sY%!#^3%DP!#=tF!sY%!%/F%DQ!#=tF!sY%!%n6%DR!#=tF!sY%!#^Z%DS!#=tF!sY%!'mC%DT!#=tCD!+NQ/DT!#=t_!tK%!#]m%DU!#=tS!sf%VO3SD!$G9%DW!#=tD!sV$!%0Q%DXQ!}U1!sY+d!sY4!#`'%DY!#=t3DI!#=t]6!#4H67p+028!#4H$!2+}=QDZO4SD[O!#=t:DF!#=tM!%h:E!sK$!#=t%!1%M=!t`$!#=t=D!+OGG!t`6D!1%O=!tC4!#=tHD!+OC$D!1%P2D!1%PC!z>&!#bv%D^!#=t^!#<%L8!#<%J9O4SD!#d0%D!#d0+n!{K-!#<%3p+02:O4SD`O1SDaO2SDb!sf$!#cb$SDc!|i34Q!sR%dO2SDe!|b$d!zk9!t&+fO2SD!yY$hO2SDi!sw-!#;a,!s|$jO2SDk!s|$!+PO$SDlO2SDm!sZ-R!#Y?6!t7$nO2SDo!u6$!'jO$SDpO2SDq!sd1?!sd9rO2SDs!sd$!+Lu$SDtO2SDu!uw0!uD%v!sM$!$La$SDwO2SDx!sM,!#<14!t3+yO2SDz!uW$yQ2BO2SD{O2SD|!tq0!#<<1!sd+}O2SD~!tJ$!#R\$SE0O2SE1!sd1!tJ9E2O2SE!{X$E!#P~$SE4O2SE5!xP1G!sd96O2SE7!sd$!+@q$SE8O2SE9!tJ1K!sd9:O2SE;!sd$!$2k$SE<O2SE=!sd1M!sd9>O2SE?!sd$!$15$SE@O2SEA!sd/!{j%2SEBQ1!{w%!sQ&CO2SED!sQ3!u3$E!sQ&!$5{$SEFO2SEG!tb1S!tb9HO2SEI!tb$!%N|$SE!v3$K!vl1U!sd9LO2SEM!sd$!'RL$SENO2SEO!sa$!#<y6!sa&!#7Q+E!'RTCSEP!uA1Y!t[9!u3$R!t[$!#@9$SESO2SET!uA1!%6-@!sq%UO3SEVO2SEW!sv$!1>#$SEXO2SEY!sv1!#=<-!s_%ZO2SE[Q1FQEZQDgO2SE\O2SE]!s_'!sb+d!sb4^O2SE_!tC$!+f9$SE`O2SEa!#;d,n!#=N%SEbQ!$IuD2!#Sn=!sE&SEcO!#<z'SEdO2SEeQ!#=$/f!$+:N2;!#g^H!#Sz'E!,Fc=E!,EH,SEgQ!#=/5!#@-58!#@-69!xO%5O5SEhO4SEi!#i}H!uE4E!,GH=!t~1jQ!#g|O!'SE$EkO3SEl!y?$!#<P&E!%v}&SEm!{r-u!{#9nO2SEo!y]$!#9:%EpO2SEqO2SErO2SEsO2SEtO2SEuO2SEvO2SEwO2SExO2SEyO2SEzO2SE{O2SE|O2SE}O2SE~O2SF0O2SF1O2SF2O2SF3O2SF4O2SF5O2SF6O2SF7O2SF8O2SF9!#=U$DbQDcg0121SF:p,5gfuel!#ER$1Dg012V!s;,O2SF;g0136SF<Q1LQ2IO2SF=Q1SQ1DQ1LO2SF>!|S'!#Pd%1!0<S$!w?&F?!s/'@!sN&!s\%Ag013^SFBg014:SFC!t,%f1O3pB0000i212HapB!tx%DQFAQFB!t9'!t-+pB1!sF$EQ!to&`O2SFFQ!td,`!td,!&/{'SFG!s/'H!t#&!tO&`!tO,!tI'I!tI1a!tI3J!tI&1!3&P$OO1O1SFKO2SFL!tV,FK!tV+!31N$!sH%!0;4'SFN!s/'O!ta0FK!ta5P!ta0!sk,!ta'Q!ta'PO2SFR!tT,1P!tT,Q!tI,S!s/'T!tI01P!tI5U!tI0!sk,!tI'Vf1g014^SFWg0158g015^!xe'O2QF>eSFXO1SFYQFSf4Q!s3%ZQFNf7!s3&[QFGf:!s3&\QF?p-0Q11g016?SF]g016_SF^O1Q2rQF^O1g017KSF_Q11f!zs$`g017iSFa!~?$g018GSFbg018kSFc!s;'9VSFdg01:5SFeQFeg01:USFfg01;5SFgQ!sQ&QFdQ!sG$Q!sB%YSFh!sB:<=SFi!tz%<hSFjQ11Q1DO2g01=KSFkg01>2SFl!s>$!xp$mO4g01>USFnO7SFog01?5SFp!t/7f3O6SFqO7SFrg01?YSFsQFeO1QFoO8g01@;!s],fO2SFtg01@]f0f2QFWQ1=Q1@O2Q14Q1=g01AOf0f2O2Q1@O3dg01B;!u#%f1O3O4SFui224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yD$5i264__p!s4%6SFv!x6%!#<f'f0O2!wv%w!s7&!s3$x!yh-5!s+$6SFy!#LT%!#K:7HO4SFzO1SF!&#,$QF{p+01`O3i277__arith!tp$7i287__sat33!s7$8i29!s7&1!s7$9i2:!s7%29!s7$:i2;!s7&7!s7$;i2<!s7&6!s7$<!s='=!s=&8!s7$=!se'>!t/&0!s7$>!t5'?!s=&2!s7$?!t]'@4cstr!s4$@Q!#7I/F;QF=QF@QFDQFEQFFQFHQFIQFJQFLQFOQFPQFQQFRQFTQFUQFVQ!|t$Q!|m$Q!|f$Q!|_-QF]Q!|U/QF`Q!|A&QFb!z?7Q!{{9QFqQ!{y9Q!{t$QFmg01BZSF|g01CASF}!s<$!|,%LO2SF~g01CdSG0!#6@$3SG1O4Q!{z$G2O7Q!{O'G2O8QFtQFu!v@$!vZ%!x9%4!z4%!z+&G3!z++f1!3:r%!#Qz%Sf1!#4h2!y~'G4f0!#6U&{!y_/!t0$!xn%!xL%!y3&!xi%!s+$<!s2-=!sD->!sV-?!sh-@O4Q1nQDiQF9!s/$eQDh!x`{QFvQ!|S%FQ24Q!|<$G5!#Ed<HO4SG6O2SG7O2QG5p+01\!u}y!{K~!xn$!{N4g01DBSG8!sA$_Q11f2O2f!s=$`SG9!{'$O4SG:!{t[!#7c84O6SG;!|7CQFkg01E>!s4$~Q!#8y%!3Rs%2SG<O3!|#+=!|#/=!|#Ci2A4__x2!s4$A!|5'>!vE,13f2Q1Ff0!y,%f1!#\N$Q1Ff1!s9&2!#Kf+!|F-A!|L'?!|L+G5O2QG6!yP+4!tX$!|OymQF8!s/$kQDl!yd~!yd9Q!y>]!xx>g01EaSG@!y'%O2QFkQG<!xh+AQG;!xk/A!#5lG!xc&!x`/!wu$Gf0O1f1O2!#>K$!s8$1O!{}$!xZ;!#3P%:!#3P%BQ29O2Q!s-$p!&Uq$!tL$!#31~!#31~!#31&!xK]!~HH!xA/C!x>/C!x>[!}x&!}r%!}p$!x4E!#df&GBO2Q29QGB!x1~!}j&qQF7!s/$oQDp!#@u~!#@uo!x??!}b%G1!}b%Fm!xG+DQFq!xJ/D!#@PJE!#GV0R!#GV&!s4&1!#@P8F!#GP$!#[,5HO4SG!+7s$QGGp+01T!#=h~!#=htQG3Q!#C$'RQGG!u?~!u?$!zk&uQF6!s/$sQDt!uS}EQ!x'+?!x'9!#gA$QGHp+01P!x'~!x'~!x''H!u?~!u?$!x'&xQF5!s/$vQDw!#H,~!#H,$SQG!$>g$QG6p+01L!wl~!wl~!wl$DQG6!u?~!u?$!wl&|QF!s/%zQD{!#8^~!#8^~!#8^/!#R<$2?O2SGI!#8a1J!#8a1J!#8aH!#8^/2?!#8^-2?!#8^8!x8&E!#3V8!$6;$QGKp+01H!#OE~!#OE{!#Wj~!#Wj1!x3$!xD%BO2!x;+L!x8/L!x8Rf1!#N0%B!#N%,B!x8=2?QGK!wy~!wy$!}J%E1QF3!}J$~QE0!#;=~!#;=&!$$75!ze$!$<l$QGMp+01D!#;=~!#;=~!#;=$M!u?~!u?$!x'&5QF2!s/$3QE4!x'~!x',!#3j9!$zd$QGNp+01@!x'~!x'~!x''N!u?~!u?$!x'&9QF1!s/$7QE8!#@B~!#@B&!$0u5!x'$!'pr$QGOf{!#8l~!#8l~!#8l~!#8l0|Q!#iN%~QG0Q2AO1!#`:,P!#8t-P!#OiJQ!#i;3!$GI&Sf1!#{N2!#Oi'R!#CF+O!x+~!zm+=QF0!s/$;QE<!#3r~!#3r'K!zm9!$K;$QGSfw!#3o~!#3o~!#3o$S!u<~!w}+AQE~!s/$?QE@!w}~!w},M!w}9!,=|$QGTfs!w}~!w}~!w}'T!u<~!w}+DQE}!s/$BQEC!w}~!w}'p+02!#[|$!s0$p+01d!wm~!wm~!wm%!u<$!uC~!uC&!wt&GQE|!s/$EQEF!wt~!wt/F!wt+Fp+01c!wt~!wt~!wt,F!uC~!uC&!wt&KQE{!s/$IQEJ!#5i~!#5i'S!#5i8!$\}$QGUfg!#5i~!#5i~!#5i$U!u<~!w}+OQEz!s/$MQEN!#GV~!#GV'U!w}9!3ym$QGVf!}'~!}'yQQ!#Df-V!u<~!w}+PQEyfQ!s1$TQEx!s/$RQES!}/~!}/,Y!x09!&-T$QGWf[!}/~!}/~!}/'W!u<~!x0+YQEw!s/$WQEX!}/~!}/,!$UMA!x2$XO3SG!$jG$QGYfW!#Qq~!#Qq~!#Qq~!#Qq?_!#Qq/ZO7SG[!#Qt+Z!#cjUSf0!$nw%SG\!#Qt%aO2SG]!#i&;DQGY!x/~!{&+]QEv!s/$[QE\!{&~!{&&F!$\Y0!zk%^Q!$;n$^fS!#3|~!#3|v>Q!$7]-^O!$7]$^fS!$+n~EeQEu!s/$aQEd!s/$_QE`!}I~!}Ltr!$7%0Fo!|dIi2B4__p!$<t$B!tg,13QFwf2O2Q!$Lo6!s+$B!%fh-GGQ!&,PK2!,P@$G!'aq<2IO4SG!-I#,SGaQ1S!t#1!{Q%!-w\$QGbfO!$83~!$83w!xssG[!$<v1!#6YJ!xk5G\!xk$!#6N6!xk+Ga!}]'b!wH~!}Z$Eb!wM~!wM&!s%-g01FDQF^g01Fdg01GP!s;%H9SGc!s1&bSGdQ!s%$g01IAO1O1SGeO1O2g01I`!sL%JI!s-&j!$GX%Q!sf$QGeO2O3O3g01KHO2!xq'O3!$>$+8!sN$!s+-!$J:$3O2f5Q!$J5'f2!sJ'!s8%f5!s64!s^%5O2O4O4O4f1!sXJ4!sX'!zLBg01L4!$$_UlQ11Q2>!vN$LX!$Jy,NO1!#{V'O6SGf!#5++!$Lgf7O6!so;!t9-G=O8!#6N-!$=0m!$'E$!ue%N!u`+!t};8O6!$Mn1O8!$BmHi2C4__x3!s4$Ci2D4__x!sH%Di2E4__x!sP%E!~e:!s%/4Q11f2f4!zr$M?SGg!~x%Q13f6!sE&3f5O3Q!s@,Ff!$p'$Lf!/\A3!$,:$5O2f!&rA$f!$t9%!z4$!#nD+!s+/!$D[0C!s+$D!s+$E!#4G1!$,y8IO4SG!4B#$!$vj+G!%,&%G!'m`+gQGh!$@>6IO4QG`QG_f>fPp+01IO!#4g$!#5Eq!$iX$!#@#%gQEtf=!s1$jQEsf9!s1$lQErf5!s1$mQEqf!#x+$oQEp!#RJ~!#RJ'u!#M>8!&PZ$QGif>!#RJ~!#RJ~!#RJ$i!u<~2@!#6S$!s$Q!$~^0!%I[4EhO4SGjO1SG!&S0%G!&S084Q!sL%!,<o%Gl!%<:9!sw%mO2SGn!sl2!%4E+!sq%o!sq&o!%I$F!s~%!'7D%G!1ma7!%I$2!sY%!%c]%G!,uX7G!%iI%G!,y64!%I$5!sw%r!u,&r!%I$F!sY%!+VB%G!-Zt8!t48!%dL%G!%dL8G!sY7!&Nq%Gu!%I$F!sY%!%bm%Gv!tg8M!sY7!'q+%G!'q+8O!sY7!'6=%G!2MI8Q!sY7!%eO%G!/tT8S!sY7!%eO%G!13A8U!sY7!'q+%G{!%I$CE!2;W/G{!%I$_!tK%!%e{%G!,:C8!%I$>!sf%}O3SG!%eZ%G~!%I$C!sV$H0O!z{$H0Q!}U1!sY+d!sY4!%eW%H1!%I$3Gp!%I$]9!%/x6:p+02;O5O5SH2!%I$=H2O4SH!/sv<Gm!%I$L!t7$2!%I$AH2!%2z&H!/sx=H!/r]1!%2/F!tN6H!/sh=H!/shW!yI$O3SH!/si2H!/siC!z+%H!%gd%H!/sjH!s$7ei2F3HagpB012Fi2G3O!#EG%Gf1f0O2n20!ub%1012!uk&i2H1H!sK$Hi2I3O!#F#%I!sX+1!sX3!sS'J3O2!#F@$J!sSEK3O2!#Wq$K!sSEL3O2!$~K$L!sS'1!sS<M3O2!s3%M!t$EN3O19!s3$N!sSEO3O18!s3$O!sSEP3O17!s3$P!sSEQ3O1!#IK$Q!sSER3O1!x5%R!sSES3O1!x0%S!sSET3O1!x0%T!sSEU3O1!x0%U!sSEV3O1!x0%V!sSEW3O1!s3%W!sSEX2O!x/%X!sREY2O!x-%Y!sREZ2O!x,%Z!sRE[2O!x+%[!sRE\2O!x'%\!sRE]2O!x&%]!sRE^2O!x%%^!sRE_2O!x$%_!sRE`2O!x#%`!sR=Q1peQ1nQ1qQ1}fG!s1$rQ1|fC!s1$sQ1{f?!s1$tQ1zf;!s1$uQ1yf7!s1$vQ1xf3f2!#Gr2i2a3Hst!tM$ai2b3Hlv!s3$bi2c3Hsw!s3$ci2d3Hfd!s3$d!tt+0!uH;e3Hsr!s3$e!sSEf2Hz!s2$f!sREg4Hou!t|%g!sTEh4Hms!#7B$h!wMEi3Hf!u'%i!sSEj3Hok!s3$j!sSEk2Hm!s2$k!sREl2!wT&li2m2!wS&mi2n1!u?%no").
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
