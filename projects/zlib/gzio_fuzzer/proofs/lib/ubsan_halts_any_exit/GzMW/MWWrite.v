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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MWWrite () := KReplay.lz_vm "#$U;I47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf<4list00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit4Spec4Prog4bptrI!sr_2Gz6GzDefs4gz!thd6GzInst4GzSt4g!tjc!st/3GSt00!vu,7Numbers7BinNums1Z!vscGzMW9MWCompTop5wc_ok!xV25Logic3notI!s?72eq!tSb!wT,6g_sizeK!ug?1!t:c;GzContracts6sr!uh$!syn7room_okC56Stdlib6ZArith6BinInt1Z2lt!sB>e!sB<3add!w-j5x_pos!ssj3g_x!v_pPOS_MAX!v#=mul!y9@2!sD=8positive!sKI3!#5%<bool00!ts=eqb!wtks_ain!|qntrm!u-<6of_nat!#5gk8wr_room!v'k4g_fdK!w\A!#3%`3GzM7MHandle4flen!#6`n6obound!v}l9WFILE!|=$!tt`Spec5MSafe5mspec!{^=prod!#:2-!sF26option00I4ELinuxProcessSemantics?!s<25State5Model!s~4!#9r%and!#9Za3GzM4MOwn5own_g!#@Y;3app!yTmhblkK!vHC!#:oc7GzWrite<gz_wbuf_loop!x}gonad1M!zjl5gzopsC:!|\c7MW!uf$5!s+$9!ui$post!}^e6MWZero4wsrc!y9=fst!xC<3nat01!#Ax79False_indC4!#6{%9micromega;ZifyClasses7rew_iff!sMB5mkrel!t988iff_reflK!#C8:1!t'Eapp!#8t24Znat5Nat2Z9is_nonneg!#9A;>pow_po!sN'!#<^F1!#<><pow!~{84True!#<w=:pow!tP&!#4c;:comparison!sp>7!sL%e!#9t<list01I!vy5:ZM!w+,!s|$!z^$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eK!#OC?uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!~<8!sX-=!sX0C!xO<4find!z$B2K!z$M2!vPD5Psatz06!sOK2!#5[@!t?L5!sOK7!ueN1!|g@3!sD@2!|gF8!zbE3!sIE5!sIE2!{PI5!#?MC!uLG3!#6`75False!#U;nmode!stj8GZ_WRITE!svc!#Q9-5gz!#Ulq8fresh!s{r6msg!sysout!syc!#\C3z!sxh6!sx%9src_room!#`Cl9fd_rangeb!#]x8or!{cowant!stkx_have!stmnex!#]3<3o!#M2a!z&3in_i!v&l8g_direc!svk5g_how!ssj7g_star!tjneof!zQmpast!u`mlevel!suj:g_strategy!tomrese!}9lg_skip!stneek!y=nrr!tiks_nou!vUls_a!stm7GZ_READ!suj4z!#a+b!u_-b_data!thkg_!#g0d5GzRel8out_li!#94k5g_ou!#s%,5Lists7ListDef6Forall!#y;=3snd!#5$nth!#37lagain!#]Or7DW_pos!#XA<8eqb_!#ec?7reflect00K!#@G:1!s@83a!#TA$!s[:2!ubs;wc!#by$src!w]kset_srcK!yJkz_src!#eda!#a|-5wkeep!#{z9x00I!u/q!#Exj5s!wkn6in_off!#E%<sub!#x6=!#5Ba!#i=,4mre!#f4<!#o;$1!zXo!#|Nl!su$!#xOl!su$in!#w6klp!#=]k4lsub!x`k5mbi!#9Hd!#pj&7gz_com!#Cnj:Z_NO_FLUSH!#j5<1Z03C!#<>95skipn!#}\<to!#}\c!#7m&Loops8!#S|&!#m%=8inj_succ!#:p<min_spec!#a%J4!#^_=3Pol!#]l7!sG03!sGC1!tZK1!#_#E6!sJF!#a'E4!#a'H1!#==r8wc_wcopy!u=F7!ysh!#zW$zlen_lsub_l!#Wskg_self!#uu8eq_trans!#3rfSafe9mspec_ret!t><ind_r!#?BgMove5wmo!#I0a!xm1wfla!#|/l;wkeep!w&g!uj-:!uj$_refl!w~k:!w~%!#8wc!#cx19comp!$#ye!yw4pre!tvo:mw_!#:v%!#4BD7!#:G=N02!xUhComp5fc!$'Rg!u],3rsv!#83J3!#5PE1!xDk?!xD&ointwise!zBukeep!w`l7src_adv!#5:76!#5:$!#3Ik:!#3I$!#BRc!w5-<!w5%conseq!xV6!#yB:3!#4qk;!#4q$trans!$?jA!|_a!#[+$Ops4gr!#cqd!sq%5gbind".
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
  ltac2:(KReplay.run1z (kr_t_MWWrite ()) [] "#?fjp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3p'4g0000S10g000OQ!s-$10S11g001PS12O1g002\g003jS13p,2DSp,2ISO3S14g0058S15g006GS16Q11Q16O1Q16g006eS17!sX,p,5dsinvp,5dlivep,4dbudf4O6S18g0087S19g008PS1:!si%8jS1;Q!tF/f5O4S1<g00:8S1=O3S1>O1S1?g00:VS1@!sT16O4S1Ag00;iS1B!sB17O4S1Cg00==S1DQ1=f4O2S1Eg00=YS1Fg00>5S1Gg00>RS1Hg00?_S1I!sl19O4O1f5O2g00@jS1JO2S1KQ1DQ!s`$B>S1Lg00B[S1Mg00C9S1Ng00C^S1OO1O1S1Pf6!sd$DCS1Q!un%DcS1Rg00E@S1S!t;,g00FMS1T!tP1:O4O3S1UQ1=O2Q1=Q1MQ1OO1n010!s#$20000O2S1Vg00G[S1Wf<O1O2Q1:Q1Qg00H;S1Xf:g00IMS1Y!t,1;O4Q1=O3g00JYS1ZO3S1[Q1FQ1G!uY%K9S1\f;Q!s_3<O4S1]!uQ$LGS1^!xy/!xi$p,3HB0p,2DWf<O6O2Q1L!s4%8O2S1_O2f:O2S1`Q1Df;g00MZS1aO2S1bg00NmS1cQ!z;$P;S1dQ!zN$P[S1e!zC$O2S1f!sF%Q=S1gg00R3S1h!ul$5f1f?!uJ$RNS1ip,4CE__g00SZS1jQ12g00T7S1k!u'/7dblocksp,7i!s0%g00UES1lQ14f@O2O5S1mfAO3f1f0O4O2i202mopB0120i211s!s1$1S1ng00UgS1og00W<S1pQ15O1!v^0g00XF!tg&!tT/8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i_endO>S1qp,5gfuelf@f>f;f:O:Q!v{$Q1gQ1hg00YUS1rfBfAf@f=f?f2!uy$8g00ZoS1s!uM0\=S1tQ14Q!wp&f2O3O3S1uO2!vI%!vD%i221r!s1$2S1vO5pB1000!s+Yi233lenpB1123i243buf!s3$4i251C!s1$5i262s0!s2$6i271g!s1$7i281Y!s1$8S1wi291n!td$9Q11Q12O1!uA$5Q!#5V/Q18Q1?Q1AQ1CQ1EQ!~q&VQ1Wg00\ZS1x!}9%[Q1`Q!{7$]9S1yQ!{:$!v{$nQ1oQ!y07Q!wV,Q1x!wW,vO5Q1RQ!#38-Q!#332>!#33$zQ1=O2S1{Q1Q!s%$D!~,$LQ1Pf<O2S1|!s<$6f0!#3W=Q1WQ!u='F!sN$!sY$1!sY<S1}O2i2:2H!wP%:f0!tH0;O2S1~!#4v%!t&'g00]XS2!sP+|!u1%21!tM/DQ21!s>&2g00^?S23!wL$6!s]$6f0i2;1x!w~$;!s9%!#6h$^dQ1D!zj$2O1i2<1y!sJ$<!sP%S24Q21Q21g00_BS2!xS$21!tm,!t%$!s|'=O1S26g00_\S27Q10!tP'6!sU$W!sS0!s1-0Q!t#%1Wf0O1!{k&;S28Q1xQ1=!sD'!uT$9O<S2:O<f0O4Q!ub$`AS2;!x~'O1!wQ'W!s9,O2S2<g00`fS2=Q1P!wc$Ng00aNS2>Q!s%+!#:/%2?O1S2@O1S2AO1S2BO1S2CO2S2D!vX$=Q1PO2S2E!t9&2C!wH%1=g00b3S2FQ1P!s<$S2GO2!}7%S2H!s/'I!tq'!sl$Jg00bPS2Kg00blS2L!sc%f1O3pB0!}q$=2Ha!v2$=S2MQ2JQ2K!tI'!t-+!yf$=S2Nf1Q25g00cPg00d6!t7'O2S2OQ2EeS2PO1S2QQ2Hg00dWS2Rg00e7S2SO1Q11Q2SO1g00ecS2T!~+$g00fAS2U!s3+_S2Vg00gCS2W!s;'gnS2Xg00hMS2YQ2Yg00hmS2Zg00iMS2[!z+%j8S2\!x;,]g00j[S2^Q2]O4g00kBS2_O7S2`g00kbQ!t-&Q2ZO2S2ag00lDS2bf0f2!y+$QQ1!s@$c!#=a'm6f0f2O2Q1ZO3dg00mb!t>%f1O3S2dO4S2ei2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@!wv'!u&$ff0i2A7__arith!sG$Ai2B6__sat4!s6$Bi2C!s6%3!s6$C!s<'D4cstr!s4$Di2E3Hn0!s3$EQ2fe!xP$:!~D'~!#3H&!#3m/!~d0!sF'S2g!~i2g!tz&hQ!~d3!~_,24Q2g!s%$!~3%g!~3-26Q!|r,hQ!|m02<Q2DQ2IQ2MQ2NQ!y_$Q2RQ!yU/Q!yP&Q!yK&Q2V!x9,XQ!y7$Q2ZQ!y,$Q2]Q2^Q!y-&!uK,iO4Q2_O7Q2aQ2e!wq%!we%!w\1!sX,jf!vm%A!w6%!wB/!w:%!w3'j!w3&i2F1bn0112F00020101f4O1!sM$F!#7z-Q1{!#8V>!w],~!sV'!#9}A?O4O3!#F/C2k!xG2k!xG&l!xGBk!s%$!xG%k!xG64O4Q2l!xGEp-!#7j%g00nAS2mQ2Sg00naS2ng00oMS2o!sD$106S2p!s1&_S2qQ2q!u/%1S2rO2S2sQ!sQ$Q!sL$!sD+2S2tg011>S2u!sd%1gS2v!tC$PO2S2w!sW&1xO2S2xO3O3O3g012PS2yO2!z8'O3!#4i+13<S2z!t4$!s+%!zK%f2g013ZS2{Q16f1O2O4f2Q!sO8Q!sJ%2O2S2|!sM%!sA%O!vW$!#5`&148S2}!{@9!{W>g014\S2~!s1%5?S3!w'$!{g&PO2S31g015bS32!s9$N!#:;,33O2S34O3Q!sC%2>Q33O1S35O2S36!v:$6ES37Q2]!|O&g016lS38Q2YO1Q!u#V!}X&36!}H'!srb37Q34!sr2g017NS39!s`7f4O6O8O8O8!~j;i2G4__x1!{l$Gi2H4__x!#?-$Hi2I4__p!sB%I!{8+!#BW/0O2f!|r$=!#CR&!xk$3!#75$!s3$f!#HN812G!s+$H!s+$If0g0182S3;!~gJEO4S3<O3S3=!~mAfAf5f6f<O6!#5:Fi2J1H!s1$JO2i2K2HW!uv$Ki2L2HC!s2$Li2M2H!#3@$M!#5g&N2Hp!s2$Ni2O2Hl!s2$Oi2P3Hr!#O/$Pi2Q3Hs!s3%Qi2R2H!#O=$Ri2S2Hw!s2$S!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8Q10Q1w!#JdYQ2qf=O1!#Jc/f9Q!#YhF>O6Q!#Rf%6g018OS3>!#7E3S3?g019]S3@O3Q1hg01:mS3A!sO4!sB%<?S3B!sB:=TS3C!t/6D!sE%>gS3E!sa:@:S3F!uHE?!uH$g01ALS3G!so03!ua'Qg01B_S3H!#WO3!t[$IO1Q1ZO3g01D2S3J!v=%Q!#\m2!sR$KQ1=O3!sH&3Kg01DLS3L!sP6MO3O2!s$1!#OH,!#SE%!#W8'AO3S3NQ!#W6'Q1jQ12Q!#W+BQ!#W#$BO2O5fC!#V|+!y|$!#SS%!#PZF2qfCO1f@f=f<!#U70Q1rfDfCfBf?fA!#U2&Q!#T_2!s+$2O5f0!v9'!ym2AO4Q!ye&Q!y`3B!xa$Q!y[3!s='C!s=9E!s=9!yIFB!{k%!yD0B!yD-Q!y?6BO4!y<&Q!y7<BO4S3O!y7$S3P!v#'OQ!y53BO4!y27!v75C!v79C!v79C!v79CO4S3Q!v:KC!v:6C!v:B!t0$R!v=D!sM$S!|N0S!v:4!sK$T!v=3!|G>EO3S3U!|G[F!|G$G!|G`GO1fDfAf@!|G5HfGfFfCfE!|GG!xl3E!xl9F!xl9F!xl9F!{}MF!xi6F!xiBFO4S3V!xiD!sM$W!|$&X!xl'W!xl4F!|$5!uy7G!uy9G!uy9G!uyMGO6S3Y!u|4G!u|BG!~{FGO4S3Z!{d0Z!uv4!sK$[!uy1!{b>IO3S3\!{b[J!{b$K!{b`KO1fHfEfD!{b5LfKfJfGfI!{bH!xP2I!xP9J!xP9J!xPMJ!{K6J!xMBJ!xMFJO4S3]!{H&^!xP']!xP4J!{H3!u]7K!u]9K!u]MK!u]6KO3S3_!u`@KO4S3`!ucD!sM$a!{20a!u`4K!u`1!{,>MO3S3b!{,[N!{,$O!{,`OO1fLfIfH!{,5PfOfNfKfM!{,H!x72M!x79N!x7MN!x76N!znBN!znFNO4S3c!zn&d!x4'c!x44N!x43!uD5O!uDMO!uD6O!uDBOO4S3e!uGD!sM$f!zR0f!uD4O!uD/!zP>QO3S3g!zP[R!zP$S!zP`SO1fPfMfL!zP5TfSfRfOfQ!zPH!ws2Q!wsMR!ws6R!wsBR!z9FRO4S3h!z9&i!ws'h!ws4R!ws1!u'IS!u'6S!u'BS!u'FSO4S3j!yu0j!u$4S!u$,!ys>UO3S3k!ys[V!ys$W!ys`WO1fTfQfP!ys5XfWfVfSfU!ysH!wWFU!wW6V!wWBV!wWFVO4S3l!y\&m!wZ'l!wZ4V!wZ/!tV2W!tVBW!tVFWO4S3n!y/0n!tS4W!tS'!y,>YO3!y&[Z!y&$[!y&`[O1fXfUfT!y&5\f[fZfWfY!y&H!w#/Y!w#BZ!w#FZO4S3o!xW&p!w&'o!w&4Z!w&,!t@>[!t@F[O4S3q!xA0q!t=4[!t=%!x?>]O3S3r!xB[^O2O5S3sf_!xE`_O1f\fYfX!xE5`f_f^f[f]!#ZtJ!vo8]O4S3t!vrD^O4S3u!vr0u!vr4^!vr%fI!#Rj3_!#:U$1h!#hq$g01EZS3vQ!$<A2`O4S3wO1S3xO2Q1DQ3xQ!$#{$1MQ2AO1S3yO2S3z!y?+!sx,FhS3{Q!sd%|O2Q1FQ3|!#jD$!uE4!t6$}O2S3~!sp0g01H6S40Q1JO1Q1H!su%4!$/N%41Q1J!sV&g01HSS42!#^h3`O4S43O1Q1hQ42!w64!sE$!{&$!u3,Q3}!ud&}Q!uQ4MQ1N!s%'!#pW$45O1S46O1S47!wJ4!t-$8!t~&8!se1!s%42>!vs%49O1!s$5S4:!tZ'42g01IfS4!vf64<!uc'g01K6S4=!sJ4!ue1g01LCS4!vV7?!u~%4?!xd,49O1S4@O2S4A!t]0MRS4B!t9:!sG$N_S4C!sG?OmS4D!tT6E!sJ-Q<S4F!sJ6G!sJ-RNS4H!ukES]S4!{V64J!uk&JQ!uX,!|r$g01TkS4K!sZ6L!#q[+4JQ!#||@3!tw+V9S4M!twB!#rS@!tK$NO3S4O!u+&O!wq,!yk%!zX%PO1S4QO1S4RO2S4S!}g6WFS4T!t:-!s~%U!zz&UQ!}R1!s^,XTS4V!s^4W!t^&WQ!t;'9!#4X%43g01YbS4XO!}N$FQ!se0!uY3aO4S4YO3!#3A9!sE$ZO2O!$4,%!tp&!t;'3}Q1=!t6%!x1&[1S4!#|'%\=S4\Q13g01]KS4]!t$4O2S4^O2!tI$!xN'!#3g2aO4Q4XO2S4_!x_'Q1P!xb1Q!tp$3!tp%!#4\$^WS4`!x;4!vA'[!s+$!tj&_fS4a!tj6!tg/4_!xc'!z/4!tK6a3S4!$4<$!#tn$DQ1=f!vY$Df0!#4S/4Q!#4'&cO1O2O2i2T1cpB012TS4dg01aTS4eQ13!#vk&g01b1S4f!zg6gO3S4h!#@S%D!u\'hO2Q4RO2!{z%c?S4i!{z6O2!s$Q!#?0=b!#DI\cO2O5fd!#?&_dO1faf^f]!#?&4efdfcf`fb!#?&G!#:M'!#=O4bO4S4jO1S4k!}>&k!#:i4=Q3{!s`4cO4S4lO1S4m!~X&m!}0:!sP$nO2S4o!t#1!#=F,!sp%p!sp&p!#=F+Q!#=A5!sw$q!#=A;!sE$r!#5t14n!uV&n!uV4!#<|5!si$s!t\&sQ!#<?-Q4!uU7t!t\+!#<52c!#7O34!uE7u!tm&u!#9C,42Q!#;p2!st+42Q!#;k2!sB0D!t26v!sE,F!sE6w!sE,H!u:D!x|7!#D&%4x!#;W2Q!#;R2!sU$y!#;R,x!#;RHQ!#;M2c!#;MP!tF$zO3S4{!tz&{Q!#;&4Q!#:}0!sV$!#Ep%4|Q!{+1!sY+V!sY4!#DK%4}!#:x4qQ!#:sIdO4S4~O3S50!|l:dO4S51O2S5!#:y:4n!#:y/!#9'-Q!#:j2dO4O2S53O!#:j@!tC$!#:m%55!#:m<51!#9H/Q!#:h2c!#:h6Q!#:c2d!#:c255!#:c<!tA4b!t#$dQ!#9s/Q!#9n2cO4S56O3S57!#9n157!#9n+Q!#9i2c!#9iX!#6Y@!v|$8O1S59!z4%59Q5!s`2!#6:,!sQ%:!sQ&:!#6:054!#5~;!t5$;!|M25!$C?%51!#5~F!si$<!tH&<!#5~@!sR$=!#5~;d!#5~C!sg$>!tm&>!#5~@d!#5~=d!#5~=!t2$?!#5~;!sE$@!#5~;d!#5~C!sg$A!u:&A!#5~C!sU$B!}>,5A!#5~Yd!#5~@!#3i$!$Ul%5C!#5jD!sV$D!xg&D!z\2!yb+!#DX$Q50!#5X3!#3C$!#5XFeO4S5E!#IM;!sE$FO!#5R:51!#5RLe!#5R$GO!#5R@!t@$H!#5R%I!#5R=F!#5R@d!#5RGe!#5R3I!#5R=F!#5RW!y|$JO3S5K!#5R2K!#5R=d!#5RT!#H;=f!#H;\gO2O5fh!#H;_hO1fefbfa!#H;4ifhfgfdff!#H;P!#7~4fO4S5LO1S5M!|H&M!{<:!sP$N!vR'!#8B5!t%3gO4O1S5O!s~&O!#Gg@gO4S5P!#8g;g!#334;!sg6Q!~<&Q!#8xF!sX$R!tm&R!#8x@!sR$S!#8x;g!#8xC!sg$T!tm&T!#8x@g!#8x=g!#8x=!t2$U!#8x;!sE$V!#8x;g!#8xC!sg$!#Xk%5W!#8xC!sU$X!#8x,W!#8xYg!#GxP!tF$YO3S5Z!tz&Z!#94C!sV%[!x{&[!{j&5Q!{V1!sa+V!sa4\!t9&\!#9N4P!#9NJhO4S5]O3S5^!};:!sH$_O2S5`!#9T:Q!#9TLh!#9T$aO!#9T@!tC$b!#9T%c!#9T=_!#9T@g!#9TGh!#9T3c!#9T=_!#9TW!y8$dO3S5e!#9T2e!#9T=g!#9TV!#6$Eh!#6$$f!z<&f!#GU1b!#5l;!w`$g!|&25_!zI&_!#5[F!si$h!tH&h!#5[@!sR$i!#5[;h!#5[C!sg$j!tm&j!#5[@h!#5[=h!#5[=!t2$k!#5[;!sE$l!#5[;h!#5[C!sg$m!u:&m!#5[C!sU$n!#5[,m!#5[Yh!#5[@!#3>$o!tf&o!#5GD!sV$!#]t%5pQ5`O!#5?55^!sw&^!#5,4b!#5,JiO4S5q!#GU;!sE$rO!#GU;_!#5#%S5s!#5&Ei!#5&$tO!#5&@!tC$u!#5&%v!#5&=r!#5&@h!#5&Gi!#5&3v!#5&=r!#5&W!z#$wO3S5x!#5&2x!#5&=h!#5&R!#GV=j!#GV\kO2O5fl!#GV_lO1fifffe!#GV4mflfkfhfj!#GVL!#7V=j!#7V$y!|K&y!#FX@kO4S5z!#7j;k!#FXC!sg$!#aS%5{!#7{F!sX$!#aU%5|!#7{@!sR$}!#7{;k!#7{C!sg$~!tm&~!#7{@k!#7{=k!#7{=kO4S60!#7{;!sE$1!#7{;k!#7{C!sg$!u,$DQ62!#7{C!sU$3!#3d+62!#7{Yk!#FXP!tF$4O3S65!tz&5!#87C!sV%6!x{%66!#FX&{!~+'!#8?0!#7o/!sa%7!t9&7!#8Q4z!#8QJlO4S68O3S69!#8T9!sH$:O2S6;!#8W:{!#FXLlO4O2S6<O!#8T@!tC$=!#8T$6>!#8T<6:!#8T@k!#8TGl!#8T26>!#8T<!tA4!#8THkO!wz$?!#8Q16?!#8Q=k!#8QT!{3$6=!#5';!vw$@!{A26:!y`&:!#4rF!si$A!zu&A!#4r@!sR$B!#4r;l!#4rC!sg$!#bJ%6C!#4r@l!#4r=l!#4r=!t2$D!#4r;!sE$E!#4r;l!#4rC!sg$F!u:&F!#4rC!sU$G!#4r,F!#4rYl!#4r@!~U%H!tf&H!#4^D!sV$I!xg&IQ6;O!#4V569!sw&9!#4D3!~/%!#4DFmO4S6J!#Eo;!sE$KO!#Eo:6:!#Eo&6L!#4AEm!#4A$MO!#4A@m!$0a&6N!#4>=K!#4>@l!#4>Gm!#4>3N!#4>=K!#4>W!y|$OO3S6P!#4A2P!#4A=l!#4AP!#Ej=n!#Ej\oO2O5fp!#Ej_pO1fmfjfi!#Ej4qfpfoflfn!#EjF!#E-5n!#3r,!#6~2oO4S6Q!}M3;!sK6R!|V&R!#7:F!sX$S!}Q&S!#7:@!sR$T!#7:;o!#7:C!sg$U!tm&U!#7:@o!#7:=o!#7:=!t2$V!#7:;!sE$W!#7:;o!#7:C!sg$X!u:&X!#7:C!sU$Y!#7:,X!#7:Yo!#E-P!tF$ZO3S6[!tz&[!#7ND!sV$\!x{&\!#6B%6R!}H'!#E->!sa$]!t9&]!#7h33!xx5!#7yJpO4S6^O3S6_!#7|9!sH$`O2S6a!#8#:R!#E?Lp!#7|$bO!#7|@!tC$c!#8#%d!#8#=`!#8#@o!#8#Gp!#8#3d!#8#=`!#8#Wo!#E?$!#dn26!#dn>o!#7|R!#527p!{B46`!ya&`!#4sF!wR$!#eB%6f!#4s@!sR$g!#4s;p!#4sC!sg$h!tm&h!#4s@p!#4s=p!#4s=!t2$i!#4s;!sE$j!#4s;p!#4sC!sg$!$B&%6k!#4sC!sU$l!#4s,k!#4sYp!#E/A!~E$!#e`%6m!#4_D!sV$n!xg&nQ6aO!#4W56!#j\%6_!#E/4c!#44JqO4S6o!#E/;!sE$pO!#E/;`!#E/'q!#41Eq!#41$rO!#41@q!#E/'s!#4-=p!#4-@p!#4-Gq!#4-3s!#4-=p!#4-W!y|$tO3S6u!#412u!#41=p!#41N!#E,=r!#E,\sO2O5ft!#E,_tO1fqfnfm!#E,4uftfsfpfr!#E,I!#6]2r!}+5!z}2sO4S6v!|5&v!#6qF!sX$w!}0&w!#6q@s!#5@-=!sB:1!#6n:!t8$!$I'%6x!#6n@s!#6n=s!#6n=!t2$y!#6n;!sE$z!#6n;s!#6nC!sg$!#fn%6{!#6nC!sU$|!#6n,{!#6nYs!#DcP!tF$}O3S6!#f{%6~!#7&D}O3S70!xx%7!$Iv&6v!|~'!#Dc>!sa$!$CQ%71!#DcCs!#DcLtO4S72O3S7!#7X:!sH$4O2S75!#7[:v!#DcLtO!sq$!&#R$!#7X<!tC$7!#7[$78!#7[<74!#7[@s!#7[Gt!#7[278!#7[<!tA4!#7[HsO4S79O3S7:!#7[17:!#7[=s!#7[P!yX-74!yF&4!#4UF!w7$;!z[&;!#4U@!sR$<!#4X;t!#4XC!sg$=!tm&=!#4X@t!#4X=t!#4X=!t2$>!#4X;!sE$?!#4X;t!#4XC!sg$@!u:&@!#4XC!sU$A!{W,7@!#4XYt!#4X@!~&%B!tf&B!#4DC!sV%C!xg&CQ75O!#4<573!sw&3!#4&3!}\%!#3qFu!%n1$!#3k7uO4S7DO!#DE:74!#DE&7E!#3kEu!~-3!#3h5!t@$F!#3h%G!#3h=D!#3h@t!#3hG!t`47G!#3h=D!#3hWtO4O3S7H!#3e2H!#3e=t!#3eL!#D@=v!#D@\wO2O5fx!#D@_xO1fufrfq!#D@4yfxfwftfv!$IcO!z\3vO4S7I!{i&I!#6MFwO4S7J!|d&J!#6M@w!#C|=w!#6JC!t8$K!tj&K!#6J@w!#6J=w!#6J=!sB0F!tN6L!#6G;w!#6GC!sg$M!u7&M!#6GC!sU$N!#6G,M!#6GYw!#CyP!tF$OO3S7P!tz&P!#6[D!sV$Q!xu&Q!#5R9!t$$!#arF!su%S!tM&S!#D5Cw!#D5LxO4S7TO3S7U!tt:!sH$VO2S7W!#7K:!#arMx!#7HE!t@$X!#7H%Y!#7H=V!#7H@w!#7HG!t`47Y!#7H=V!#7HWw!#7H$Z!#7H2Z!#7H=w!#7HN!#4@=!vl$!$Nc%7[!#4@@!sR$\!#4C;x!#4CC!sg$!#i[%7]!#4C@x!#4C=x!#4C=!t2$^!#4F;!sE$_!#4F;x!#4FC!sg$!#e4%7`!#4FC!sU$a!#4F,`!#4FYx!#CgA!}\$b!tf&b!#42D!sV$c!xg&cQ7WO!#3n57!#ss%7U!#Cg4X!#3KJy!#Cg=yO4S7dO!#Cg;V!#Cg'e!#3EEy!#3EE!t@$f!#3E%g!#3E=d!#3E@x!#3EG!t`47g!#3E=d!#3EW!yy$hO3S7i!#3H2i!#3H=x!#3HJ!#Ch=z!#Ch\{O2O5f|!#Ch_|O1fyfvfu!#Ch4}f|f{fxfz!$EuM!#5t4zO4S7j!|3&j!#5t@{O4S7k!#5t;{!#5tC!sg$l!}#&l!#5t@{!#5t={!#5t={!#C9=!sB0H!u4DI!u46!#n9%7!$TsD!sU$!$Ts,7!$TsZ{!#C6P!tF$oO3S7p!tz&p!#6&D!sV$q!xu&q!#4y9!t$$r!|A'!#C6>!su$s!tM&s!#C6C!t#$t!#6lJ|O4S7uO3S7v!tw:!sH$wO2S7x!#6u:r!#C9L|!#6rE!t@$y!#6r%z!#6r=w!#6r@{!#6rG!t`47z!#6r=w!#6rW{!#C9${!#6o2{!#6o={!#6oL!#3g7!vd$|!#3g;|!#3gC!sg$!%3v%7}!#3g@|!#3g=|!#3g=!t2$~!#3j;|O4S80!#3m;|!#3mC!sg$!#ii%81!#3mC!sU$2!zX,81!#3mY|!#B]AuO3S8!#^M%83!#3YD!sV$4!#3Y$84Q7xO!#3=57!#sY%7v!#B]4y!~oK}!#B]=}O4S85O!#B];w!#B]&86!~iF}!~iF}!#|b&87!~f=!ta$!~f>|!~fH!t]487!~f=!tA4!~fI!yv$8O3S89!~i289!~i>|!~iI!#BX=~!#BX[p+01@O2O5p+01A!#B^^!sg%1f}fzfy!#Ba3p+01B!sI$!t@$f|f~!#|nI!#5O2~!#3v-!#5L0!uC%!#5OA!sK&S8!$S4%8:!#5R?!sz0!#5U4!sE4D!t;9;!#5[:!sg4H!uIGI!t49<!uI&<!#5aB!sX+=!#5d,<!#5dX!tq9!#BV>!tL+>O3S8!%a?%8?!#5~C!sV%@!#5~%@!#4u8!t'+A!|E'!#B\=!sx%!#op%8B!#B\B!t&&!#6kI!{U$O4S8CO3S8D!t}=!sK$EO2S8F!#6z98A!#BbK!sw&O!#6zA!tF+G!#7$%H!#7$=E!#7$?!v4'!#7'C!ti88H!#7-=E!#7-V!zO'3S8I!#7-2I!#7-<!{-+O!#71E!#4,:A!#4,F!w>$!%g1%8J!#4,CA!#4,@A!#4,@!t;$K!#4,>!sH$L!#40>A!#40F!sm$!#kj%8M!#40F!sX$!#km,8M!#40\A!#40@!}:%!%i?%8O!#3qD!sV$P!#3q%PQ8FO!#3R58D!sw&D!#3@3!|f%!#3+IBO4S8Q!#Bw:!sH+RO!#Bz:8E!#Bz'S!#3%HB!#3%H!tF$T!#3%%U!#3%=R!#3%CA!#3%J!ti48U!#3%=R!#3%Z!z<$VO3S8W!#3+2W!#3+@A!#3+F!#C5<p+01C!#C8_D!#C8&E!#C8bEO!t]$Bf~f}!#C;7F!sL$!tC$!uq$!u3$!#CAJ!#5v4C!#5vFDO4S8!$Zt%8X!#5vCD!#5v@D!#5v@!sE0F!tZ9Y!#5s>D!#5sF!sm$!%@}%8Z!#5sFDO4!#5p,Z!#5p\D!#BzS!t{$[O3S8!%Al%8\!#6/D!sV$]!#6/%]!#4x<!t'$^!|2'!#Bz>!sx$!$P=%8_!#BzFD!#BzOEO4S8`O3S8a!t}=!sK$bO2S8c!#6z:^!#BzOE!#6wH!tF$d!#6w%e!#6w=b!#6wCD!#6wJ!ti48e!#6w=b!#6wZD!#Bz$f!#6t2f!#6t@D!#6tH!#3a@!vu$g!yj&g!#3aCE!#3a@E!#3a@!t;$h!#3d>!sH$i!#3d>E!#3dF!sm$!%C>%8j!#3dF!sX$k!#3g,j!#3g\E!#BYA!|q$!#o1%8l!#3PD!sV$!%xp%8mQ8cO!#BY6a!sw&a!#BY4d!~cNFO4S8n!#BY>!sH$oO!#BY;b!#BY'p!~`IF!~`I!tF$q!~`&r!~`>o!~`DE!~`K!ti48r!~`>o!~`[!z<$sO3S8t!~c3t!~cAE!~cE!#BW@G!#BW_H!#BW&I!#BWbI!#BW$Fp+01Cp+01B!#B]7J!sR$!tI$!uu$!u9$!$?NO!#5[5GO4S8!%~|%8u!#5[CH!#5[@H!#5[@H!#B>@!sE0H!sE=!#5U>HO4S8!#j<%8v!#5UFH!#B;/v!#5R\H!#B;S!t{$wO3S8!$_,%8x!#5iD!sV$!%FN%8y!#4Z<!t'$zO!#;Q/!#B;8!sx$!$^C%8{!#B;F!t&$|!#6YMIO4S8}O3S8~!u$=IO4S90O2S91!#6_:z!#B>OI!#6\H!tF$2!#6\$93!#6\<90!#6\CH!#6\J!ti493!#6\<!tG4!#6\KHO4O3S94!#6Y194!#6Y@H!#6YF!#3&:I!#3&@I!#3&@!wS$5!#3,>!sH$6!#30>I!#30F!sm$!%GW%97!#30F!sX$8!ya,97!#33\I!#A_A}O3S9!%<#%99!~tE!sV$!&'K%9:Q91O!#A_6!$gd%8~!~C4!{f%!~+JJO4S9;!#A_>!sH$<O!#A_:90!#A_&9=!~%IJ!~%IJ!#y<&9!%JA=!tg$!}~AI!}~K!tf49!%JG=!tG4!}~L!z9$?O3S9@!~%3@!~%AI!~%C!#AZ@K!#AZ_L!#AZ&M!#AZbM!#AZ$Jp+01Gp+01F!#AZ7N!sR$!tI$!us$!u9$!#]9J!#4y4K!#4y@L!#4y@L!#@}@L!#@}@L!#4sFLO4S9!&2/%9A!#4sF!sX$!&22,9A!#4s\L!#A$S!tL$CO3S9!#jM%9D!#52C!sV%E!#52%E!#3{<!t'$F!{<'!#A$=!sx%G!tP&G!#A$FL!#\=OMO4S9HO3S9I!t}=!sK$JO2S9K!#5}:F!#@}OM!#5zH!tF$L!#5}%M!#5}=J!#5}CL!#5}J!ti49M!#5}=J!#5}ZL!#@}$N!#5z2N!#5z@L!#5zD!~a;M!~aA!w2$O!~d?!sH$P!~g?M!~gG!sm$!&/y%9Q!~gG!sX$R!~g-Q!~g]M!~gA!{q%!$b#%9S!~PE!sV$T!~P&TQ9KO!~169!$j@%9I!#@\4L!}cNNO4S9U!#@\>!sH$VO!#@\;J!#@\'W!}`IN!}`IN!#@\'X!}]>V!}]DM!}]K!tf49X!}]>V!}][!z9$YO3S9!$by29Z!}`AM!}`A!#@Z@OO3S9[!#@]]PO2O5S9\p+01Q!#@`bQ!#@`$Np+01Kp+01J!#@`7R!sR$!tL$p!#@j&O!#@`J!#4^4O!#4^@P!#@A@P!#@A@P!#4XFPO4S9!$f&%9]!#4XFP!#Z@-9]!#4U\P!#@>S!t{$^O3S9!#t'%9_!#4lD!sV$`!#4l%`!#3]<!t'$a!zx'!#@>>!sx$!$eZ%9b!#@>FP!#@>OQO4S9cO3S9d!t}=!sK$eO2S9f!#5_:a!#@>OQ!#5\H!tF$g!#5_%h!#5_=e!#5_CP!#5_J!ti49h!#5_=e!#5_ZP!#@>$!$e529i!#5\@P!#5\B!~=;Q!~=AQ!~=AQ!~=G!wt$!#t-%9!#t-GQ!~=0!#t']Q!#?lA!{G$!%R{%9k!}~E!sV$l!}~&lQ9fO!#?l6d!sw&d!#?l4g!}9NR!$ST<!sE&S9mO!#?i;e!#?i'n!}3IR!}3IR!#?i'o!}0>m!}0DQ!}0K!tf49o!}0>m!}0[Q!}0%p!}03p!}0AQ!}0?!#?d@S!#Y@_T!#Y@&U!#?^bU!#?^$Rp+01Op+01N!#?^7V!sR$!tI$p!#?h&S!#?^J!#4$4S!#4$@T!#4$@T!#4$FTO4S9q!}D&q!#4$FT!#4$/q!#4$\T!#??S!t{$rO3S9!$kv%9s!#4?D!sV$t!#4?%t!#33<!t'$u!zS'!#??>!sx$!#v,%9v!#??FT!#??OUO4S9wO3S9x!t}=!sK$yO2S9z!#55:u!#??OU!#52H!tF${!#55%|!#55=y!#55CT!#55J!ti49|!#55=y!#55ZT!#55$}!#552}!#55@T!#55@!}t;U!}tAU!}tG!wS$!#n^%9~!}tGU!}t0~!}t]U!#>vAwO3S:!zQ$DQ:0!}]E!sV$!'CC%:1Q9!%B]/!#>v'!#~1%9x!#>v4{!|pNV!#>v@VO4S:!x,$!|g9y!|gPV!|gIV!#>s&:!#|<=!td$!|dAU!|dK!tf4:!#|<=!tG4!|dLU!|d$:!#|<2:!#|<AU!|d=!#>q@W!#>q_X!#>q&Y!#>qbY!#>q$Vp+01!uH$R!#>q7Z!sR$!tI$p!#>{&W!#>qJ!#3\4W!#3\@X!#3\FXO4S:!&Gg%:5!#3\FX!#3\-:5!#3\\X!#>RS!t{$6O3S:!$#}%:7!#3sC!sV%!'N8%:8!~g=!t'$9!z4'!#>R=!sx%!$o8%::!#>RFX!#>ROYO4S:;O3S:<!t}=!sK$=O2S:>!#4i9:9Q1=O3S:?!#4lJY!#4lH!tI$@!#4o%A!#4o==!#4oCX!#4oJ!ti4:A!#4o==!#4oZX!#4o$B!#4o2B!#4o@X!#4o>!}V;Y!}VG!w2$!&H[%:C!}VGY!}V0C!}V]Y!}VA!z`%!#zD%:!#zDD!sV%!#zD%:EQ:>!|x7:!$vU%:<!|f4!z1%!|RJZ!#>4@ZO4S:!',m<:=!#>4OZ!|FIZ!#>4'!%b}=:F!|CDY!|CK!tf4:!%c'=:F!|C[Y!|C%!%c-2:H!|CAY!|C;!#>2@[!#>2_\!#>2&]!#>2b]!#>2$Zp+01Wp+01V!#>27^!sR$!tI$p!#><&[!#>2J!#3;4[!#3;F\O4S:!#xK%:I!#3;F\!#3;/I!#3;\\!#=kS!t{$JO3S:!%c{%:K!#3RD!sV$L!#3R%L!~F=!t'$M!ym'!#=k>!sx$N!tP&N!#=kF\!#=kO]O4S:OO3S:P!t}=!sK$QO2S:R!#4H:M!#4HO]!#4HH!tF$S!#4K%T!#4K=Q!#4KC\!#4KJ!ti4:T!#4K=Q!#4KZ\!#4K$U!#4K2U!#4K@\!#4K<!}2A!vi$V!y^&V!}2G]!}20V!}2]]!#=GA!z<$!'3y%:W!|sE!sV$X!|s&XQ:R!|T7:!%j\%:P!#=G4S!|-N^!#=G@^O4S:YO!#=G;Q!{}P^!{}I^!#=G'Z!{z>Y!{zD]!{zK!tf4:Z!{z>Y!{z[]!{z%[!{z3[!{zA]!{z9!#=E@_!#=E_`!#=E&a!#=Eba!#=E$^p+01[p+01Z!#=E7b!sR$!tI$p!#=O&_!$a:P!~r5_O4S:!$x,%:\!~rG`!~r/!sx6!sF$!#3-Z`!#=:S`O4S:]O3S:!'/&%:^!#3ED!sV$_!#3E%_!~9=!t'$`O!#=:E!sx$!$nJ%:a!#=:F`!#=:OaO4S:bO3S:c!t}=!sK$dO2S:e!#4;:`!#4;Oa!#4;H!tF$!%iu%:!%iu=:d!#4>C`!#4>J!ti4:!%i{=:d!#4>Z`!#4>$!'rp2:h!#4>@!'rn9!|g@a!|gBa!|g_a!#<oA!yq$i!z~&i!|PE!sV$!%i;%:jQ:e!|17:c!sw&c!#<o4f!{cNb!#<o@bO4S:kO!#<o;d!{ZPb!{ZIb!#<o'l!{W>k!{WDa!{WK!tf4:l!{W>k!{W[a!{W%m!{W3m!{WAa!{W7!#<m@c!#<m_d!#<m&e!#<mbe!#<m$bp+01_p+01^!#<m7f!sR$!tI$p!#<w&c!#<mG!~O;c!~OBc!~O_d!#<8SdO4S:nO3S:!'E5%:!'E5D!sV%!'E5%:p!}Z=!t'$qO!#<8E!sx$r!tP&r!#<8Fd!#<8OeO4S:sO3S:!$&d=!sK$uO2S:v!#3\:q!#3\Oe!#3\H!tF$w!#3_%x!#3_=u!#3_Cd!#3_J!ti4:x!#3_=u!#3_Zd!#3_$y!#3_2y!#3_@!'fi7!{]=e!#;-A!xg$z!yt&z!{FE!sV${!{F&{Q:v!{#7:t!sw&t!#;-4w!zYNf!#;-@fO4S:|O!#;-;!$07Pf!zPIf!#;-'}!zM>|!zMDe!zMK!tf4:}!zM>|!zM[e!zM%~!zM3~!zMAe!zM5!#;+@g!#;+_h!#;+&i!#;+bi!#;+$fp+01cp+01b!#;+7j!sR$!tI$p!#;6&g!#g:J!}E5g!#9|ShO4S;0O3S;!%w7%;1!}\D!sV%!sI$FQ;2!|P=!t'$!+Zz,1!#9|:!sx%!&]+%;4!#9|Fh!#9|OiO4S;5O3S;6!t}=!sK$7O2S;8!~R:;3!~RPi!~RI!tF$9!~U%;:!~U=;7!~UDh!~UK!ti4;:!~U=!tG4!~ULh!~U$;;!~U2;;!~UA!'Y55!{<=!xF%!#x|%;<!z}E!sV$=!z}&=Q;8!z^7;6!sw&6!zL4!wr%!z8Jj!#9[@jO4S;>O!#9[:;7!z/Pj!z/Ij!#9[&;?!z+>>!z+Di!z+K!tf4;?!z+>>!z+[i!z+%!%'>2;!%'>Ai!z+3!#9Y@k!#9Y_l!#9Y&m!#9Ybm!#9Y$jp+01gp+01f!#9Y7n!sR$!tI$p!#9c&k!&^2PS!{IA!'R|$;!%%R%;A!}8D!sj6lO4S;BO3S;!&h?%;C!|C=!sS$DO!#9NE!sx$E!tg&E!#9NFl!#9NOmO4S;FO3S;G!t}=!sK$HO2S;I!~E;D!~EPm!~EI!tF$J!~H&K!~H>H!~HDl!~HK!ti4;K!~H>H!~H[l!z1%L!~H3L!~HA!'Lo3!zb=!xD%!+15%;MQ;I!z+7;!%-X%;!%-X4!w@%!y^Jn!#8t@nO4S;NO!#8t;H!yUPn!yUIn!#8t'O!yR>N!yRDm!yRK!tf4;O!yR>N!yR[m!yR%!'S@2;P!yRAm!yR1!#8r@o!#8r^20!#8r%21!#8ra21!#8r$np+01kp+01j!#8r622!sR$!tI$p!#8|&o!#uBP!#8-A!'FW$;!&ig%;Q!{R=o!xt%!#8$A!t1520!t1%R!}H&R!#8<E20!#8<N21!t0%S!u3<21O4S;T!}_<!sX60O4!}sO!tR$!}sE!tW%U!}v&V!}v>T!}vC!tp%!}vF!ti5;V!}v>T!}vZ!xV'!%~=2;!%~=@!s]$!}v0!#7p1!%5J%;!&pK4!vf%!y:J2!#7p?22O4S;X!y7<;T!x{P2!x{I2!#7p'!&p:=!td$!xxA1!xxK!tf4;!&p@=!tG4!xxL!}F&!%4H2;!%4H@!s]$!xx+!#7n?23!#7n_4!#7n&5!#7nb5O!t]$2p+01o!#;r$!#7n66!sR$!tI$p!#7x&3!#7nJ!#6fJ3!w<%!']j%;[!#6fF3!#6fO4!|RA4O4S;\!|R=\!|RP5!|RI5!|R+]!|R=!t{65O4S;^!|iD4!|iK!t}4;]!|i>^!|i[!wI$S;_!|i3_!|iA4!|i1!w\/!&&NO26!w\I6!w\+`!w\P6O4S;a!w\D5!w\K!t}4;`!w\>a!w\[5!w\%b!w\3b!w\A5!w\,!#5E@7!#5E_8!#5E&9!#5Eb9!#5E$6p+023p+022!#5E7:!sR$!tI$p!#5O&7!#5EG!#Bo=7!#BoQ8!zhI8!zh&!zeP!t&%!zbA8!zbK9!twI9!tw+!z~;!tw69!tw4!{:L8!{:%c!{:3c!{:A8!{:/!v789!v7K:!v7I:!v7W:!v7]9!v7%d!v73d!v7A9!v7'!~IA;!~I`<!~I'=!~Ic=!~I%!~%$7p+026!~I8>!sR$!tI$p!~S';!#v#G!y/5;!y/K<!y/I<!y/W<!y/]<!y/%!'s'2;e!y/A<!y/,!t<O=!t<%!&=N2;!&=N@!s]$1!zCC?!zC`!&i8&2!&i8b2A!zC%!y{$;p!}m$!zC7B!sR$!tI$p!zM'?!zCH!w4L?O4O3!w12!s[D@!s[$!wU@!&]y%!s~QA!s~E!&Yw%!xS?!&RS_2!&RS&2!&RSb2!&RS$!x3%?p+02>!xS8F!sR$!tI$p!x]'!&RYG!vvMC!vvEDO4O1g01dNQ1F!#3\&p,2DWO2g01efS;g!#qOB2F!}q%hQ1=!s\$fHS;!,ef&!s<%3S;jQ1R!s4&2S;kO2Q!-=-Ap+02G!t$%l!s\&mQ1QQ!t%+!scC!&-h$;!,33$S;oQ!-?U,!u,%2S;pQ1}O2!-:k$p+02MO1O1S;qO2Q3J!yx'!t:EK!t:%!'-K$S;!+]B&1QQ16f!$C1<S;t!sX&u!|C&9Q;sO1S;v!v^'t!s`'O3S;wO!#QD$12:f1!tiJI!ti%x!t7&y!u}&;p!vs$Q;q!wz%kQ1hQ!u/,!$yF$S;z!tf%!t^+!u@,O3S;{!sb$gES;|Q;sQ;zf1Q!#?7$!zo$:i2U1!-OO$Uf0O1!uU$yO1S;}!tT-!su&!tY+g`!tY1!#FG&!t^$~!t^3!sD'!tc+<0O2Q;|Q;vQ<0f1!-]Q&!t4'!tk/V2n!|n%Vf0O1n10212F12201021112U111!#>B$=!-QI&!s+$!y2';j!xV/Q;k!xW=<!,'~%!xT+j!#Io'<!u4-O2!uy$h:!{d$p!#8[4?O5!sh$!-BBD!tc$4Q;mg01iVS<2!y00g01jeS<3Q1!#AP%G!#5U$G!u-34!-C0,Q!-pP@Q!sS%!sJ@!t9%6!#9q%:Q1!-EP&!#7PGQ<4O2O5!#7~MGO2O5!t<$g01l5S<5!#3k4Q<4!vt&!u[%!+a&3Q<4!#9v$!s@4!t1%4!-R\$!#33F!sq%3S<6Q;l!s[0;!sN5!#CW6GO4S<7!uH'mDS<8!se$6Q1:g01m^S<9g01nnS<:!tU>!y3%1RQ!#5v$2Q!y62Q!y1-H!y1%H!y13;O4S<<O3Q<3f0O1O3i2W3off!|a$W!{Q&FQ1Gg020;S<=!uX6<6O2S<>Q<7O2!{v'!s4$3!|4$oO1!#_c&!s$3!{mK<;!{$O;!{$HH!{$^;!{$RH!{$+Q!z{6HQ<;!z{C;!z{>H!z{@<<O3S<?Q;n!zi@;!zi9HO4S<!$5<%!zd-Q<9Q!zZJx!zZDI!zZ%I!zZ1O4!zT-!zM4Q!zH4;O4Q<?O2S<AQ<@!zH,!s4$3Q;}!zC9!#Eg@J!#Eg_KO2O5S<Bp+02L!#EjbL!vK&p!#EO'!#Ej7M!sR$!tL$!x-$!u<$!#EjG!#:,K!#C{EJ!x+$!xgCJ!xg%J!xg2!~IM!y|,r!t;DK!t;%K!#5X2C!#34GK!#34]CO2O5Q<B!~_<KQ<C!~_CC!~_>K!#:\PC!#:\$DQ;r!~q@C!~q9KO4S<E!~q^!ySC!&7V$<F!xADL!xA%L!xA3GO4S<H!#3EPCO4Q<DO2S<IQ<E!#3E+!s4$3!#g,+!te%3!#:r:!zyL<G!z6HL!z6^G!#:DQL!#:D?LQ<G!zcCG!zc>L!#:D@HO3S<JQ<F!zQ@G!zQ9LO4S<K!zQ~M!zQ%L!zQDM!zQ%M!#:j`GO4Q<JO2S<MQ<K!zK,!s4$!zK/L!zK>!#:x@N!#:x_O!#:x$Np+02P!#:xbP!vY&p+02Jp+02I!#:x7Q!sR$!tL$p!#;&&N!$q]L!#9AJ!xyCN!#:yGN!xv%N!#:y4!~QDN!~Q]!u;LO!{6%O!u>DO!u>%O!#6a2P!#:r$N!#35;OQ<P!#35BP!#35=O!#:rP!&0B$<QQ<O!#3G?P!#3G8OO4S<R!#3G}!tn&S!w7DP!w7%!#x@1S<TO4S<U!#3MPPO4Q<QO2S<VQ<R!#3M+!s4$!#3M-S!#3M?!#9sWT!#9sQP!#9s?PQ<T!ydCT!yd>P!#9s@UO3S<WQ<S!yR@T!yR9PO4S<X!yR~!&-T$<Y!yRDQ!yR%Q!#9s`TO4Q<WO2S<ZQ<X!yL,!s4$!yL/Y!yL<!#9q@R!#9q_S!#lT&T!#9nbT!vT&p+02Np+02M!#9n7U!sR$!tI$p!#9x&R!#9nJ!#7fyR!#9{GR!vG%R!x~2!}OQR!}O@!{,NS!{,%[!u,DS!u,%S!#5Y2\!~`C\!~`>S!#9FP!%T0$<]Q<[!~r@\!~r9SO4S<^!~r~!&+9$<_!vkDT!|;&!vk3`O4S<a!~xQ\O4Q<]O2S<bQ<^!~x,!s4$!~x/_!~x>!y]8TQ<`!xLC`!xL>T!#8-@aO3S<cQ<_!x:@`!x:9TO4S<d!x:~!&#g$<e!x:DU!x:%U!#8-``O4Q<cO2S<fQ<d!x4,!s4$!x4/e!x4:!#8+@V!#8+_W!#8+&X!#8+bX!vR&p+02Rp+02Q!#8+7Y!sR$!tI$p!#86&V!#8+F!{+6V!xbMV!#7gGV!v&%V!x_2!|7A!tRLW!z6%g!tUDW!tU%W!#3J2h!}H>W!#6nP!$}T$<iQ<g!}Z@h!}Z9WO4S<j!}Z~!%|R$<k!vJDX!z}&!vJ3lO4S<m!}`QhO4Q<iO2S<nQ<j!}`,!s4$!}`/k!}`<!#6O>l!x,>X!#6O@mO3S<oQ<k!ws@l!ws9XO4S<p!ws~!%x&$<q!wsDY!ws%Y!#6O`lO4Q<oO2S<rQ<p!wm,!s4$!wm/q!wm8!#6M@Z!#6M_[!#6M&\!#6Mb\!vP&p+02Vp+02U!#6M7]!sR$!tI$p!#6W&Z!#ZCM!#4}]Z!#6QGZ!v-%Z!xa4!{p;Z!#4wO!t|L[!zb%s!u#D[!u#%[!#3W2!+dW$<uQ<s!};@t!};9[O4S<v!};~!#Gh%w!uWD\!z`&!uW3xO4S<y!}AQtO4Q<uO2S<zQ<v!}A,!s4$!}A/w!}A:!#5E8yO3S<{Q<w!w0@x!w09\O4S<|!w0~!%p$$<}!w0D]!w0%]!#5E`xO4Q<{O2S<~Q<|!w&,!s4$!w&/}!w&6!#5C@^!#5C__!#5C&`!#5Cb`!vN&p+02Zp+02Y!#5C7a!sR$!tI$p!#5M&^!#5CMS!xlg^!xl$=0!xlD^!v;%^!xl6=0!{??!tYL_!#7$G_!tV%_!~N2=1!|M9_O4S=2!|M~!%l7$=!u/E`!yt&!u/34O4S=5!|SP!uc%!tg>!sH$O3O2S=6Q=2!|t+!s4%!|t-!u-%!|t4!x:;=!$9I9`O4S=7!w+~!%gd$=8!w+Da!w+%a!#4S_!u]%!ta/=5!vl%9Q=!$9]+!s4%!vl/8!vl4!#4`@b!#4`_c!#4`&d!#4`bd!v[&p+02^p+02]!#4`7e!sR$!tI$p!#4j&b!#4`M!~x[b!~xHb!v'%b!xi3!zo7!sx&!zlz!%bq$=:!u%Dd!x-&!~r3;O4S=<!zrP!tkLc!vkHc!th%c!th3=!#4$C=!#4$&>!w?7cO4S=?!|Q,>Q=?!|Q0:!|Q6!wmz!%`9$=@!v'De!v'%e!#3[`;!#3[3<!vG%A!vG7dO4S=B!vG,AQ=B!vG0@!vG2!#3p@f!#3p_g!#3p&h!#3pbh!vp&p+02bp+02a!#3p7i!sR$!tI$p!#3z&!-P{G!y?xg!|AHg!vA%g!|A3CO4S=D!yBQC!yB4D!yB%E!yB7gO4S=F!yB,EQ=F!yB/!uVC!#^}$=G!yh4!#3sC!sZ%!v5@h!yP&!v53H!#3PCH!#3P&I!uk7hO4S=J!uk,IQ=J!ukOi!xC'!uh+!|PAj!|P`k!|P'l!|Pcl!vu%!|0$fp+02e!|P8m!sR$!tI$p!|Z'!-9uH!#9U`j!|:Hj!v'%j!y'3K!y'D!/Z'%!y$7jO4!x}+!u9_k!u9Hk!u9%k!u93L!u9DL!u9=!tI&!{&K!%Ut$=M!{,2!}T+M!u<Dl!zT&!u<3NQ14fR!/|xG0O6S=O!#JS+!$yo1f1!/v/=1O!/Ts$B!s=9C!s=9E!s=9!/O&E1!/O&5!#`,,!/DF71O4S=PO!/DFB!sM$!&Mj$!#4A&Q!+|R3!#NU%!s$1!#3~?30!#3~^31!#3~%32!#3~:Q!#3~$Q1fO2S=RQ1Rg021IS=!zO%g021fS=TQ=S!ui42O4!|w6!s=%S!z--!zx2f2!zu%UO2S=VO2!{_%2S=WO2!zo$g022CS=X!te%g023PS=Y!{;$!0S3$g0240S=Z!{=11G!#e[5!t;$1Q=W!s}$5?S=[!s\4=U!sF'6NS=\!sF0g027]S=]!%5n8!t+$2Q=Vg028iS=^!|[$Q1=Q=WO3O3f2O5O5O5S=_Q38!u2$O4O3g02:5S=`!uW$d!uO$6O2S=a!ue%;CS=b!#8]C=_g02<SS=cO8Q=a!so+Q=Rf!~c$!x;$f0g02=eS=d!$n}%S=eQ!vy'Q!vt0f1!yN$6Q!xi%nQ!xd&<!xS75!xSC!%=Y$=fO2!xP%nO2S=gO2S=h!$pR$!#;9Ep+035f1g02>CS=iQ16g02>aS=jQ=g!#4o$oO3Q=hO:!#4o/1i2X2x0i2Y2g3n200112X00012112Y12!{i%;O5!s\-101!#<5433!|J$!|X$!u;$!}H$!#RQL!#5b23!#5b=4!#5b84!#5b84!#5b84!#5bL4!#5b54!#5bA!$o+%!#5_?4O4S=k!#5_/k!#5_34!#5_8!v455!v495!v495!v495!v4M5!v465!v4B5O4S=l!v7/>!v:'<!up45!up5!#8O@4!#8O_5!#8O&6!#8O<=RQ1R!~T&oQ!#8:86O4S=m!~h76!~hC6!~h%!~_$o!~k%oO2S=p!#8=%!#4=9Q!#8-H6!#8-$pO2Q!#8%6n!sA&!#7|0Q!#7w;6!#7w$oQ=^!~J$Q1=Q=pO3O3f6!#7r&q!#7r-Q!#7m$=a!u7$!#7]EqQ!#7X>!#7DI32!wn:9O4S=r!wn79!wnC9!zX%S=s!wk$32O2S=tO2S=u!#7XO9f1Q=i!ty$jQ=tO!{+$3O3Q=u!#7N2!#7B_7!{=$!{K$!#7L'4!#7BF!#3j27!#3j88!#3j88!#3j88!#3jL8!#3j58!#3jA8!#6xE8O4S=v!#6x/v!#4-38!#4-6!us59!us99!us99!usM9!us69!usB!{;$w!uv4=r!ub0r!ub49!ub3!#6h@8!#6h_9!#6h&:!#6hG33!}x::O!#G|7:O4S=xQ1UO2S=y!}X%!}d$z!#6Eg:!#6E$z!#6E81U!sA&!#6EJ:!#6E$y!#6E%4Q1=Q=zO3O3f:!#6E&{!#6E_{!#6Eg6!wK:=O4S=|!wN7!#ixB!sa%}O3S=~O2S>0!wq%6O2S>1O2S>2!#6KO=!#6K->!%{,$37O3Q>2!#6Ko;!zx$!{-$p!#6U&8!#6KG!#3?1;!#3?8<!#3?8<!#3?L<!#3?5<!#3?2]!#5{C<O4S>3!#3?->3!#3?3!sK$!#3B3!uL5=!uL9=!uLM=!uL6=!#5eA=O4S>5!#5e4|!#5e/|!uL4=!#5e0!#5c@<!#5c_=!#5c&>!#5cH7!}>:>O4S>!#`]6f>O4Q1zO2S>7!|p%7O2S>8!#5cg>O4O1S>9Q!sv$!#5f6z!sA&!#5fJ>O4O2Q>7!#5f%8Q1=Q>8O3O3f>!#5f%>:!#5f^>:!#5fg:!wN:AO4S>;!wN7A!#5fB!sa$<O3S>=O!#Ub$3:O2S>>O2S>?!#5cOA!#5c/>!#5c$;O3Q>?!#5co?!zx$!{-$p!#5m&<!#5cGD!~m7@!~mM@!~m6@!~mB@O4S>@!#5OC!sM$A!#5O/A!#3%3!sK$BO!0@wAA!uGMA!uG6A!uGB!yH$C!uG4>;!u3$S>D!s7,!u63A!#59-!#57@@!#57_A!#57&B!#57H;!|g&3O!|S7B!|SCBO4O3S>EO2S>F!|S%;O2S>G!#5FgB!#5F$HQ!sv$!#5F5>E!sA&!#5FJB!#5F$F!#5F%<Q1=Q>GO3O3fB!#5F&I!#5F_I!#5Fg>!#5F9EO4S>J!wq7EO4Q3!#4x'>O2S>KO2S>L!#4xOE!#4x/K!#4x$?O3Q>L!#4xoC!za$!zo$p!#5&&@!#4xG!0dWKD!~@6D!~@BDO4S>M!#4aC!sM$N!#4a/N!~Q4!sK$OO!0GGSE!u-6E!u-B!y,$!#rj4>!+GT$S>Q!s7,!tu3E!#4H+!#4F@D!#4F_E!#4F&F!#4FH?!#4F&W!{S7F!#4FB!%eP$>RO2S>S!{y%?O2S>T!#4FgFO4O1Q!ss$!#4C6R!sA&!#4CJF!#4C$S!#4C%@Q1=Q>TO3O3fF!#4C&U!#4C_U!#4CgB!#4C9IO4S>V!wn7I!wnC!sa$WO3S>X!#4i&BO2S>YO2S>Z!#4iOI!#4i/!'q>$3CO3Q>Z!#4ioG!{+$!{:$p!#4s&D!#4iG!0i-4H!~6BHO4S>[!#4>C!sM$\!#4>/\!~G4H!~G/!tV2I!tVB!wm$!#Qz4>!-'a$S>^!s7,!tE3I!tE'!#3d@H!#3d_I!#3d&J!#3dHC!#3d&]!zt7J!ztCJ!#3d$_O2S>`!zt%CO2S>a!#3dg!0iD$!ss$!#3d6_!sA&!#3dJJ!#3d$`!#3d%DQ1=Q>aO3O3fJ!#3d&b!#3d_b!#3dgF!#3d9MO4S>c!wn7M!wnC!sa$dO3S>e!#3d&FO2S>fO2S>g!#3dOM!#3d/f!#3d$GO3Q>g!#3doK!{+$!{:$p!#3n&H!#3dG!0mO$FQ1=!vG4L!$98$!$6}FfLO4S>hO3S>i!~;$O1g02?AS>j!vw0!&/_,!#3<;!wE$k!#3<4!0iL%>l!s7,!#3<2M!#3<HL!#3<_M!#3<&N!#3<HG!#3<&!zL8NO4S>m!v{AN!#3?$nO2S>!#yi$3GO2S>!#yih!0mm$>!#yi9>n!sA&!#3?JN!#3?$!#yi&HQ1=Q>!#yi$N!#3?&!#yi_>!#yihJ!#3?9QO4S>!#yi7Q!#3?B!sa$sO3S>t!#3?&JO2S>uO2S>v!#3?OQ!#3?/u!#3?$KO3Q>v!#3?oO!{/$!{=$p!#3I&L!#3?C!}|%!$GE%=Q>m!#3-KO!uz%=O3O1Q!~{0P!~{HPO4S>w!#@iC!sM$x!#@i/x!#343P!#34'>uQ16!&$h%!}c&h!xp7R!xpC!0oB%S>!#u%%KO2S>zO!$HV%f0Q>zO3S>{eQ>{!1S&,!&/i%3LO!--/,!t7?p+03P!vi'!'KA=2S>|!&0['3SO1O1S>!-1~%>|!tJ$W!s@&!&'Y,2S>~!1SU@>|Q>|!vO&>|O2Q>}!1cQ0Q1Gf0!sy,!s>%S?0!t>,O1S?1O1Q!1dEM28!u?,Q?!sa+!sd'2q!sd&?0g02@TS?!wJ$S!uZ-!1e+&!tR'2O<O<O<p+03EO4Q>~Q2;p+03TO1!{B&!sR%TO1O2!1Us2g02A8S?3!yF$l!yF7V!yFCVO4O3S?4O2S?5O2S?6p+03O!&5D+DQ!s9,!{/%=T!s9,S?7Q?6O!&/,&F!s=$Q?6!sS+?7!sP%!{M%!{A&n!ty7W!tyC!%:@$?8O2S?9O2S?:!zC%2S?!x_$!1gn$4@O2S?<Q!1g1'4!-o8%1!-qL$!~A%S?=!s/'>!1f<%!1fd$4@!1fd+!xc$=S??!1f^/!sk/@!1fa%?A!tL'RO2S?B!tL-R!tL,S!s_,C!s/'D!tL1R!tL5E!tL1!sk+!tI'F!1[i0!tU$3yO2S?G!tU,3y!tU+3!+SH'S?!1iv&?I!tU03y!tU5J!tU0!sk,!tU'KQ2QQ?Hf4Q2PO1S?LQ2Hf7!s3&MQ?Cf:!s3&NQ?=!|}-!s%12mQ2SQ2n!1]0&!#5n$!1]6&2rO1S?!z6$PQ2sO3!sM%g02AZS?Q!s1%BCS?R!su$!1ZC$!0hm'?SO1S?Tg02BdS?U!sT%CES?V!{=$!$H`'?WQ1OQ!s<%1=O2S?XO4S?YO3S?Z!t[-!s%'?OO1S?[O1S?\O1S?]O1S?^O2S?_!tp'Q?P!uH'sQ!tw$Q!tr%?TQ!tX$!t='!#4^&S?`!tS$!tH$aO3Q2t!1_N$O3O3Q!1_M$!vI1?_!1`\/?]O2S?bQ!1`-$!sX$S?c!s[2g02CfS?d!s]$!sc/\O2S?e!sc$!wP1xQ?P!s:,!s4%O3S?f!sO3s!u$$S?g!tm'!uk%ZQ?b!v3,!s:+e!se,!s_'h!ud7!u84!sj'W!s~$S?i!u>1[O2S?j!sQ4!u9$!v7$S?k!vn;!sT+_O3S?l!s=4j!u&,t!st$S?m!t~-!1d3&!w}-!1kQ'!1cg-!s+5{Q16f8O2S?nf8!1cm+S?o!s51pf4!s5,!1dP'6O2S?qO4f1!sv05O2S?rf3!s;07O2S?s!s|1t!1e#-!1b,9g02DOS?u!sB:E3S?v!1eZU2EWS?wQ16!1dw%?SO2S?xQ2~!s:,!1eM&2S?y!s9&4!uR$zO3S?{O3S?|Q37Q!1e~'!sT'}!1nz'!1d9>!s]&OO2S?~g02F:S@0Q?|!sc&O7Q!uPVQ?}Q2^!sl,!sSB~Q@0Q!t~+S@1!tF$!1f_^!vF&QO2S@2!t+$~!1g^f?{Q2^!1g^4!srYxQ@0!srj2i!tf$!yF'?SO1S@3O2!1jJl!yd,!sr'!y,:!yDW!1lI$!wi+S@4!yGD2^!ta,!zbZ!|s%?{Q?~O3!sw$x!zm+!x>W!{+$!1oW'S@5!w=,!yjB!xv/O8O7!s+$!s$+!1n-:pB012G!s+$Hi2Z4__x!$x%$Zi2[4__x!1ij$[i2\4__x!1ir$\i2]4__x!1iz$]i2^4__x!1j&$^i2_4__x8!s4$_Q!#@A:!#GO'=Sf4Q1Gf2f3O2S@6O2S@7!1o&$!#N;%@7!#GQ+f1Q@!%4''f0f!&OS%!s6&8!$i~$FQ1Gf4f5O2S@8f!sU,7f8O3S@9!sH$!#>r$f:O2S@!1p+&6!t5&!#_A%f!t[$;Q1Ff6f7!#jj&!$sb$1Gf8f9O2f6!2@'$!t1&6!#^+$@<!#R@&Gf9f:O2f<!#S-&O2!#D3,!s+A!1qI0Z!s+$[!s+$\!s+$]!s+$^!s+$_f0fCp!&&f$;!#Q'3bO4Q5F!#JH05EO3S@!#av4eO4S@>p+03^f=f>fBfgfop!,;%%3YO!yV%Ai2`7!2+I$!2+Z$`i2a!s7&2!s7$ai2b!s7&!2$\$bi2c!s7%28!s7$ci2d!s7&7!s7$d!s='e!s=&9!s7$e!se'f!sv&!&VD$f!t5'g!s=&!2,{$g!t]'h3z2!1sj$hi2i3H!s3&ii2j5cstr!td%j!s+$!1st'k8heq_copy!s8$k!x~00O2S@?Q1Ff0p!#U}$!y%/>yf0O2Q3h!zz-!x|%@!x|+!w44S!#O#B!%rR$@AO2S@B!xJ7PO4!yr/S@CeQ@Cg02Faf!#y\&M!22V&@Df1fu!#Y&0jQ@B!#XF$LO2S@!&<h'f1Q@!y:$FeS@GQ@F!#XI5MO!#XIMQ!#XIG@H!#XI+TO1O1S@!+QJ%@H!#XI+T!#XI1@J!#XI@@HQ@H!un&@HO2Q@I!sK/!#X1'!t@&KO!#X1XTO1Q@K!#X1=Q!#X+$T!u=-!#X+-T!#X+0FO4S@LQ@J!#X/%U!#X/1UO1O2S@M!2/#3?3Q!#U@+@N!#W>,!s<'!#Vi&;Q?:!#W10PQ?:!sF-!sV%3!w+%O!#eU9XO4S@P!{G7X!{GC!sa$QO3S@RO2S@!$'G%QO2S@T!tP$<Q?>Q??Q?AQ?BQ?DQ?EQ!#To1?GQ?IQ?JQ!#SX&Q?LQ2HQ?MQ?CQ?NQ?=p-0!s%5Q!#::7!#LB2!#L4'!#M&32sO3S@U!#M,%O3S@V!#PC$@W!sl&!s/0!#LL-!#LFD!21;%7!#K=%4O2S@XO4f7!sM0?rf7!#KP,@Y!s5/!sT/!su,!sd/s!sU/!sa1!#L|-!#N$33O2S@Z!sc3!t$/q!t$=f7Q2|!#MHE!#DNt!23O-2>Q45O1S@[O1S@\!|Y%!#BY+^Q!21;99O6S@_O7!sF;:O6S@`!#GXE}!#EFZ!#O;+NQ!u4%a!u4%b!uW,!s9'cO3S@dQ@0!s\'?O2S@e!#HX1g02H:S@f!t`U!#PA+N!27#$@g!tG%h!#FI1iO6S@jO8!#Jg_@dQ2^Q!u54!#H;]!srL!#Tg8!zJ;@i!y5;;O6S@k!#K6<@j!s`;<O6S@l!#R6F!|/]@h!ww+m!tV;=O6S@n!tTz\Q16Q47O2S@o!#QG/46O1S@pO2S@q!tr+r!tr;>O6S@s!vH~!yO,S@t!tT;?O6S@u!yr\!{qAe!|o2v!sVG!vZ+!tcE!~l:@vO6!sa+!sJ;5!2@7$S@w!#Q<-!#Q@J!#Q8$!#Q0$!#Q$$!#Px$!#Pp$!s+$Ii2l4__p!#tR$li2m4__p!#Qr$mi2n4__p!#Qr$ni2o4__p!#Qr$oi2p4__p!#Qr$pi2q4__p!#Qr$q!#>bM!#J5$@;f7O2f8!#Ae'1Gf6f5O2f2!#za&f5!#zn$3;!#OD-!#Q[%7!#Pq$xf3!#HC'3f4!#{i%h!#Qm&!#Jd%yf=!#C,$@y!st+S@zf>!#KM-=f8O2S@{f@O2S@|!s=&47f8O2fB!sf&{fD!#tZ%!t/$!,'w%@}!s6'f!#D@%!s4$!%W3$S@~!tC,A0QA0!#Q{I!#R;fI!s+$l!s+$m!s+$!2am$o!s+$p!s+$qf!#Kc$!#M74cO4SA!13~$Q1F!$#62!sH+2Q4!,0k%!#L6BcO4O3SA!/'{$!xg'!#Ls&A!#LPASA4!'$7+!sc&A!'KK$!#V\-!#Gn3fO4SA5!#Gq@f!tg%6O2SA7!xR$5N!x6+D!$&6-!t/6gO4Q5ZO2SA8!vd7d!#Pu-Q1FfDp+03_O2fDQA5QA6QA3QA2QA1Q5NfCfgfhfp!#V5&1hp!&$Y&\p+034p+03]O!2Hg$!2I8$`!#T|$!s+$b!s+$c!s+$d!s2-e!sD-f!sV-g!sh-!2\x$i!s+$!#U2/!s+$kfYQ!#R&$!#Mm2!#M[5@NQ@OQ!#KLr!#3S5!#K72!#uM-mO3SA9O3SA:!#Jy$A;!sV,A9!#pF1SA<!#pAK?qf6!#Hp,!s2-SA=!#p42!#K2&!sL0>O4f1Q@Z!#I?E!#AsO!#<<98O6SA?!#;+A!#kp$w!t}$z!#ev&~Q?}O3SA@O3SAA!#fq`!#pt%TO2SABQ2^Q!sw+!thGAB!tL+!#F=byQ@0Q@!#kf4!#J^DA@Q?y!#h~%z!t^'!#=2fI!{F93JQ1hf6!#;W'=Sf3Q1Gf0f1O2SACO2SAD!#fc,4QAD!#4f'5f4O3SAE!#ff,3f6!#ff&Q@6f4O2f5!#e+3!#9WHI!#9,$=SQ5NQA7O2SAF!#5/%SAGf=!s2$Q5NfDQA6QA5f>fBO!#bu$!#4f~!#4f3!#4d~!#4dF!#A?<!#4m4!$%P,!#~7+eO3SAH!$%S$!$%/,!$$y2!$'f$SQ?YO3!$%+$!$$b&!$#V8!$$I&AHQ?k!$#/7!#5d=?p!#}\-f8!sC0@X!sC0!2dP'!#Y>%8Q?qO4SAI!#Xw6!sJ+!sZ4r!sU$!s?33!sO5s!#Yy$!#6Yr@`!#6>L!#X{+@O!}_$J!#V~0AO2SAK!#W4/2?O1SAL!sU%MO3SANO3SAO!#Kk&AP!#RW=k!tiG!#N5'!#6?d~!#6?9!srVAN!#Qb+@aO2SAQ!s}hJQ@0Q!sr+SAR!su`!#}y%!#xu&SAS!sua]Q37!#Y75@4!#OWu_!#9W%B012l!#4?A!#9f$8!#MV'=Sf5!#NY$4O2O2!#9`%f!$L%%f7f2!#y=/1!%E_$F!#x3$6!#9T$!sB&8f6O3SAT!#y:-!,Wn%1=f7O2Q@;!#Lpu_!#:K$!s+$lf0!#kp%_QAFO2SAUQAGf=QA5Q5NQA6QA1!sD$p,2DWfDf>fB!#H[&Np+03ZO@!wI$!#:_~!#:_3SAVg02H!#t=,QAVO4!#H\~!#H\Y!#:v;jQA:O3SAW!#:%8eQAWO3SAX!#9yN!s+0{Q16f9O2SAYf9!#H7-Z!s51[!s5/!#Hl-9!#9>19!#9>'!#:@1@X!sR7q!sP$!#:'2!sO6n!#:;x!#5b@O!$9X+@[O2SA\!#4#&!#9Ld!sr+!#9Ld}!#9Ll!#:@$!#JQ'!#7S`!#Ip$BQA\!#Ip%y!#JXOA@!s[0SA]!#8/ri2r4__x9!s4$!3C6$I!}XB!$2d-6!#_7$5O2O2SA^!#_9,8QA^!#8B28f3!#8B/2!%T-$!s2&!#J}%@x!#8&$FQ@8f6!$1-?!#7sTr!#7y$f0QAU!#7c-!&XR73cO4!$aD$_Q1JfDQ1HQ5LO1SA_f>fBfxp!$0j-!#7<,!#7~~B212kO:!wI$!'KAE!$hfHSO4O1!#O~$`!$hh6@A!sC%a!$hjLSO4O2Q@BQ@DO3fS!$h]%Ab!'Km%F!'9OB!sP%G!sMB!2P{$!3Q-%!+$;,1!'#jSAb!&~_MfS!&~\;fSQAb!&niAAbO4O1QA`O3!sN-S!w:/T!sX63QAa!sX0;!sK5Q3!&l}%!3YB1!sC%!3Y;1!s}%2!s$1!ypqT!yp$!~|$c!%L>7!ul>fTO4SAdO3SAe!si%f!z>MT!$vP$!#eI4TO4QAeO2!$6d%N!300$3O3fT!zc'g!zcLg!zcHT!zc-2!zc`g!zcOT!zc=TQAg!zcC!+zI$Ac!zcM!&?U$Af!zc@gO!&LG3!ws$!zt9g!zt7g!zt3!$yz@!->k_3!->k&3U!$yzHN!#;K$!$xzcU!|H$3!$xy8!|E@UO4SAhO3SAi!sf%!|BKU!|B;UO4QAi!|B+OQ1=f3!|B$U!|B'jQ!$y^]Aj!$y^gQf6O2SAk!$xMOX!$xM,f6!#>-$RO3QAk!$xL10!$xL_V!yY$!yg$!ty$!zW$!&'VG!#72kV!yh$4!yh9?4!s@%!yBKV!yB$?5!y%&P!3kH$3O3fV!y%%!#6BJ!u2IWO!3ko%SAl!u588!sC%m!u8MW!u8%9!u8&QQ1=f5!u8$W!{;'n!#8,GW!#8,,5!#8,_n!#8,NW!#8,<WQAn!#8,B!1;M$Al!#8,L!+oi$Am!#8,?nO4Q3n!#7t9n!#7t6n!#7t4!yNmX!yN$!~u$o!#FX7R!sC%p!yNMX!#FX$!$Ne&R!$Vs$3O3fX!yN'q!yNHX!yN-6!yN`q!yNOX!yN=XQAq!yNCq!yN%o!yNMq!yN%p!yN@qO4Q@P!yN:q!yN7q!yN1!#>B@!-><_3!-><&3Y!#>BHR!$]W$!#>BcY!z|$7!#>BUYO4SArO3SAs!sf%!{DKY!#>B:YO4QAs!#>B'S!#eQ$3O3fY!{]'t!#>B_t!#>BgUf:O2SA!&2WP\!#>B-:!#>B$VO3QAu!#>BoZ!yY$!yg$p!#>L&W!&X%J!#5dfZ!yf$8!yfVZ!$4T$vf!%t'OZ!yc;ZO4QAv!yc+T!$;J$3O3fZ!#>|+!#6?CZO6SAwQ1_!#69\!vVI[!vV$9O2SAx!vYT!'4a$Ay!sf%z!v\M[!v\;[O4QAy!v\+UQ1=f9!v\$[!}A'{!#8`N[!#8`<[QA{!#8`B!0N[$Ax!#8`L{!#8`$z!#8`?{O4Q3q!#8`9{!#8`6{!#8`2!y$}\O4O1SA|!#3t$}!y'T\O4SA~O3SB0!si$B1!y-M\!y-;\O4QB0!y-+VQ1=f:!y-$\!y-&B2!y-O\!y-=\QB2!y-BB!&Wg$A}!y-L!sX$3QB1!y-?B2!#V?5\O4SB3!yB9!sW%B!t96!#>zI!-?+_3!-?+&3]!#>zHVf;!#>zg]O4O1!sr$!zZS]O4SB4O3SB5!sf%!zWK]!zW;]O4QB5!zW+WQ1=f;!zW$]!zW'6!#>z^B6!#>zgYf>O2SB7!#>zO`!#>z-!&+H%ZO3QB7!#>zo!vW$]!yg$p!#?+&[!&ZnJ!#5Xv^!yv$<!yvV!'<i$B8!sc%!ysK^!ys;^O4QB8!ys+XQ1=f<!ys$^!#?2%2O5Q3s!#4w8_!ueJ_O4O1SB9f=O2SB:!ukT_O4SB;O3SB<!si%=!uqM_!uq;_O4QB<!uq+YQ1=f=!uq$_!|f'>!#7LB>O4O1QB:!#7LL>!#7L$=!#7L?>!#7L5_!#fe:!sT%B!t66!#=c/!x&3`!x&741!}|%?!wi74O!sC%@!wCM`!wC;`O4Q4O!wC+ZQ1=f>!wC$`!wC'A!wCC!+es$B?!wCMA!wC%@!wC@AO4Q3}!w2:A!w27A!w2,!#;S@!-=:_3!-=:&3a!#;SHZf?!#;SgaO4O1!sr$!}nC4YO3SBB!sR%!y:6^!xy7aO4QBB!xy+[Q1=f?!xy$a!xy'C!#:~_C!#:~g]fBO2SBD!#:~Od!#:~-B!#:~$^O3QBD!#:~ob!y+$!y:$p!#;0&!-B'G!~s3b!y%:4jO1f@!#:MUb!#:M$E!sc%!#3=Jb!#3=:bO4QBE!yB+\Q1=f@!yB$b!#:M%!#3:@!#5I6pfAO2SBF!#5I7{!sC%G!u2Mc!u2;cO4Q4{!u2+]Q1=fA!u2$c!{N'!/|g$BF!#5$LH!#5$$G!#5$?HO4Q4!#g}9!sC$!#5$3H!#5$-!vnQ5:!|7%I!vn75C!sC%J!vn753!vU7dO4Q5C!vU+^Q1=fB!vU$d!vU'!/iS$BI!vUMK!vU%J!vU@KO4Q51!vU:K!vU7K!vU'!#8U@!-8z_3!-8z&3e!#8UH^fC!#8Uge!#CK$L!su$!#l|6=!s@%!xG6G!sF$>Q@=!x6+_Q1=fC!x6$e!x6'M!#85_M!#85gafFO2SBN!#85Oh!#85-F!#85$bO3QBN!#85of!xd$!xr$p!#8?&!-=KM!}vIA_fDO2SBO!xR7A6fD!#7oNfO4O2QA!&XO&`Q1=fD!xc$f!#7V%!}p$O!}pL!#3w6OfE!zP95ZfEO2SBP!u#Mg!u#%8!u#&aQ1=fE!u#$g!zd'!%Bs$BP!#3B?QO4Q5Q!#3B9Q!#3B6Q!#3B+!v$\ffF!v$:o!{=%R!}U8a!#6v6hO4Q5o!}f+bQ1=fF!v$$h!v$'S!v$%R!v$@SO4Q5_!v$:S!v$7S!v$%!#6B@!-48_3!-48&3i!#6BHbf!&Syhi!#6B$TfG!#B&E5qO3SBUf!&T195t!w}7iO4QBU!w}+cQ1=f!&T0$i!w}'V!#6e_V!#6egefJO2SBW!#6eOl!#6e-J!#6e$fO3QBW!#6eoj!y/$!y=$p!#6o&g!#6eM!x2/!}lGyfHO!#H$Tj!#H$$XfHO2SBY!#59Lj!#Ew:jO4QBX!yQ+dQ1=fH!yQ$j!#7S'3QBY!~M?!{mIk!{m%ZfI!uo965!s@%!uIKk!uI;kO4Q6!#dj+eQ1=fI!uI$k!{t'[O4Q5{!#4N9[!#4N6[!#4N&!u{al!u{%\fJ!u{:H!s@%!u{56!'B:7lO4Q6H!ub+fQ1=fJ!ub$l!ub']O4Q6:!ub:]!ub7!#hd%!#70>!-1g_3!-1g&3m!#70HffK!#70gm!wD%^!su$!}2C6JO3SB_!sR%!wV6M!wV7mO4QB_!wV+gQ1=fK!wV$m!wV'`!#70_`!#70gifNO2SBa!#70N40!#70-N!#70$jO3QBa!#70on!y/$!y=$p!#7:&k!#70M!}NXnO4O1fL!#79Un!#79$b!sc%!#4kJn!#4k:nO4QBb!yW+hQ1=fL!yW$n!#76&!#gL3nO4SBc!~@9!uuIo!|#%dfM!#4E9[!s@%!uUKo!uU;oO4Q6[!uU+iQ1=fM!uU$o!|-'e!#4A6e!sw%!uV[p!uV%ffN!uV:m!s@%!~E6b!u=7pO4Q6m!u=+jQ1=fN!u=$p!u='!$SN6!s;%!#6V>!-/K_40!#6V%41!#6VHjfO!#6Vgq!v}%h!su$!#6VCoO3SBi!sR%!w76!&J}7qO4QB!$Rn+kQ1=fO!w7$q!w7'!$Rn_B!$RnhmfRO2SB!$RnO44!#6V-R!#6V$nO3QB!$Rno42!y/$!y=$!#6`'!-4?H!}%XrO4O1fP!#6PUr!#6P$l!sc%!#3yJr!#3y:rO4QBl!yQ+lQ1=fP!yQ$r!#6P+B!uYWs!{]%mfQ!#3\9~!s@%!u9Ks!u9;sO4Q6~!u9+mQ1=fQ!u9$s!u9+!u%It!u%%nfR!u%97B!s@%!u%57!%L}7tO4Q7!#q~+nQ1=fR!th$t!th%!|:$!#59$3g02J5SBo!si1uO4Q!s:2!zm$!|P%!#H=&7F!,h55!sK3!&Ro2uO4!s:3!s\&SB!$M3,dQ!,]2+O2SBq!,]72!so$!,]K4!tM3!&SJ2uO4SBr!%SQ5!s_3!1NX2!s_$s!s=3!s_7D!s_6t!/z`5!s_4F!s_6u!/cN5!s_4I!s_6v!-xJ5!s_4K!s_6w!-yK5!s_'9!#CW8!sH&Q!&Xu%!y4&!'~6643O!%~2/!s$1!s`&=P!y87!s`%+01!2v-$3!z_3fw!zs94!zs2X!zs75!zsAx!zs9!s\/BqQ7h!zO7!t%27[!z;7!sK3\!z#7!sK3^!yk7!sK3_!yW7!sK3`!yC7!sK3a!y/75!y/D5!y/4d!sM76O4SBx!y2?!tW+f!x076!x0Ay!x096!x01!#3j2y!#3j8!t:2!#3j2yO4!xR7!s\2!#3g2yO4SBy!xf7!s_3D!s_6z!xz7!s_3F!s_6{!y67!s_3I!s_6|!yJ7!s_3K!s_6}!y^76!y^1Bx!yJ1!#Mu2zO4SB~!y^77O!#3g;!sr&=l!xx77O4SC0O3!#Qk'7t!y}78!y}A|!y}99!y}188!yl79!ylA|!yl9!s\27|!yX7!sK3~!yD7!sK280!y07!sK31!xt7!sK32!x`79!x`11!u+8!xt185!sM7:O4SC1!xc=!wr;}!wr9:!wr1!~q3}!~q9:!x'A}!x'9!s\2!~q3!t:$;!s\DD!s\4SC!0;96!s_4F!s_63!xd7!s_3I!s_64!xx7!s_3K!s_65!y47:!y41C1!~nA~O4SC!y[8;O!~n:!sp&=w!xs7!s\$!#]V+!sG4!1aI$!s^5<!yS18V!yB7=!yB@p!1VL%!yE6=!yE@!s_'!yH6!s_28K!y47!sK3L!xx7!sK3M!xd7!sK3N!xP7=O!~^C=!~^4R!sM7>!xP=!tP%!#DY4<!#DY71B!w_2>!s\58T!sH/1]!y27B!xs1!#3H2<!#3H7!tK3>!xp7!sK3!#372<!xm8!s\4D!s\6D!s\DF!s\6F!s\7SC7O!#34=!s_$I!s_98O!#34=!s_$K!s_99!yb/8!2M^&SC:!s9&=|!yQ61CO4SC;!#KWC>5!~J7?O4O3fN!yy:>!yy9D!yy2?Q8d!s70I!yh7E!yhA?O4Q8!+wp/3M!yT7E!yTA?!yT9E!yTA!tK$h!y@?!sH$i!y%?!sH$j!xj?!sH$kO3Q!1KN'>AQ8o!#JNF!}}3@O4Q8q!|z0@!w;7F!w;A@!}}9F!}}2B!wO7F!wOA@!wO9F!wOA@!}}9F!}}A@!}}9!s\3I!s\6I!s\7SC<!x6?@!}z9!s_$=O!}z/o!}z+!+6M&>;!}z7GO4SC?!#IjA>C!}x7CO!#=|-!y>3BO4Q8|!|d0R!y>7IO4SC@!yA?CO4Q9!$X,/3T!y,7I!y,AC!y,9I!y,A!tK$5!xq?!sH$6!x]?!sH$7!xF?!sH$8O3Q!1;E'>NQ9<!#HdD>M!vr7JO4SCA!vr?D!}59J!}52O!w-7J!w-AD!w-9J!w-AD!}59J!}5AD!}59J!}5AD!}59!s\3K!s\6K!w29!+h+/9<!}2+C!vg'J!}27KO4SCD!#H-?>!#`[7G!}01V!xr7L!#6~@GO4Q9!$4r/3!#_A61M!x[AG!x[9M!x[A!tK$O!xG?!sH$P!x3?!sH$Q!ww?!sH$RO3Q!1'L'>\Q9V!w69g02KC!sJ$[!vl7NO4SCE!wR7!xn$Ff1f=O6i2s3_H!#sp$si2t1B!s1$tf1f0O2n201!#u$%12!s/&!sF$Ji2u3_!5\7%u!sSEv2_!%e/$v!sRBsi2w1A!s1$w!s}C!tKI!tEC!w/&!#V'20O4QBpO3Q;g!#yN%ofTO2SC!+iy%!-J4'!s7%3Q1R!s1&!{q$!#}t%40fU!#}t&!-Ji-!sC%1fV!sC%3!$#w?48O3SCH!$#z]!+:J&4!+:J,SCI!#yb-SCJ!#|V$f1!#|U:5!#}s+SCKO3SCL!#}yQf5Q=cO8SCM!#}{a46f[O2SC!$UDO4!+6[-f[O!vz$7O3QC!$UDMSCOO5SC!,pA0!#~%6;!w6$!wD$!u#$!x7$!#~%ASCQO5f1!y;02f!+^f%3SCRg02Ka!v=&CKQCJQCQ!tG&CI!yL,2!xc%3SCS!yL^:!yL';O3f2f!xe$T!uW,<!u\17!tB$!w{29!yI/Uf3f2O8Q!651-Q!65+/QCUO3O3O2!#8x%5f4!tN&SCVg02M3SCWQ1!tc$<!un$!uS\>O2O5SCXp+04?O3f0f5O4SCY!uV,@!sA$!sR$!u`+=!uV2=!uV/Zf1f6!uVBZO3SC[O3O!%qX'!$22$!u>\!+6x&4>O3!v5$f4O4SC\Q;|!u>&!u9,=p!ws'<!u>2<!u>/]!sR$f5O8SC^!uD0f<O3!&vP/8R!$#w5p!#TR$!$,708Q!%ts$!tQ$O2SC_!#>p&f_QC_O3SC`eQC`!&vx44;O!&vxL4!5|THCa!&vx'4BO1O1SC!14J%Ca!tJ$W!s@&!&vx/Cc!&vx@CaQCa!v>&CaO2QCbQ!&vx5!t@'dO!&vxW!te$Cd!&vxC4B!u=-!&vx,!tM$!&vx+44O4QCc!&-P$4CO!&vu/4CO!'O~5Q!'Oy$8o!xk:!'y}38n!&vT%Cep!}2%!%{V+!s9,!#5L%T!s9,SCfQCe!&wZ/4>QCe!sS+Cf!sP%!'Oe-C?!te:GO4SC!-b<C1GO4!zi,?O!&Lr$!&1<h!xW,!'D;:2tO3SCh!'Cv$CiQ!6%#8!&0Z0!&-k%2!&BH:!&/m$Zf3!&0X,!s2-!&0B&!s6'!&/OB!&,&F]!&,&g!&R9$!&R0%Cj!&g'0Ck!t'+@1!&'cP!wM,!#4/$1!&cJ+Q=S!s5$!#Bu&!sF$2f3!#HQ&!&%|:f0f=frp+04MfBfJO5!tJ$!&MN~!&MN4!t{$p+04:f_O3QCWQ16f`!u]$!%RhB!5{f$G!-8?D1D!%_e,!#KW%i2x4!'2e$012xfWp+04;f0O!tFG=!tFKC!tF,!t-$!#Q&%!u[%a!x:+!$;v6?O4O1SCl!$<=8p!2&f&SCm!uH$!&jx$xfLp+04<!,#&$!#NJ$9!sh=D!sh%n!sZ$O2O3Q;|!#=lYf?!#@%$o!#7R$3p+04@!+bN&!,'$F?O6SCpQ1!,{C64Af?O5SCq!#D[&QQ1X!t0$!#P86AO4SC!+_\&ZO3SCs!#7/$!v#$\!s^%CrO2!xUC!ta$t!#6Q'SCu!tN'!#AO%!#?e%!#?m'3SCv!sI$@!x:4SCw!s@$B!s@6x!#Sb+!x^>4AO!&3i$4=O2O3SCyQ1hg02MQSCzQC!#D++@O3SC{g02N`SC|!sj33SC}Q!s=/f!sV$~!#3&$SD0O2SD1O2SD2O2SD3O2SD4O2SD5O2SD6O2SD7O2SD8!{-&!%EFO!zu%2O5SD!6S[,!z/1f0p+04C!yY%Af9O4i2y1!61V$ySD:!tDX4AO2O5QD:f3QD9p+01_O6QCofUO6Q;|QCpQD8f]!s1$qQD7g02P0SD!#wm4A!u9$f?p+01[fQO8!sY$sQD6p+045!s4$uQD5!#EG0b!#=s9EO4Q8l!#=M&=O2SD<!#E8'bQD<O3SD=eSD>QD=!#E;5>!#E;NB!#E;GD?!#E;+EO1O1SD!'gR%D?!#E;+E!#E;1DA!#E;@D?QD?!v2&D?O2QD@!#E;7!t@&B!#E;YEO1QDB!#E;DE!u=-!#E;-E!#E;07O4SDCQDA!#E>%F!#E>1FO!|7$D!#EA990!xe:IO4Q99!vW%E!z\&SDF!#E5+!s<+!#E5+!sO-GQDE!#E50AQD!-YG+DG!sP%!#F;$DH!zC&9<!t\:!+5839;!#Dy+BO2SDIQ!#D|v!s%/!#E0$A;!&p8,DJ!&NU=@Xf7Q?q!6F10!&MZ'@Y!#Dv1!#E4&7Q?s!';M4!#Djb2^!'7^235!y0%KQ!6Fq$!'\Y%6O2SDLQA\O3SDMO3!#EFfDKQ!'8J'@gO2SDN!&KUl!&qU'DNO3QDM!&K`:!&K3&!&K1dQ!y581Ff1Q1Gf6Q1Lf3f!%-9':Q16f7!&n+,1Gf2!%w7$Lf5f!w6$OO2f4O2!&[v%!sc$SDP!&nO5!&JGOf0!#D,EXO!-W4E4TO6p+04P!s7+R!#@#BRO6!#@W%S!#A76TO4O2fDp!/N3%4GO:!wM$!#IO~!#IO4;|QCvQD4Q25!#Ag2!/,Q$CwQD3fA!s1$xQD2f@!s1$yQD1Q!#;7$!#6z2!#6h5DFQDHQ!#4P|!#RQ1@UQCi!&o'&A<O3SDQ!&\+>!#3~%4!s64@XO4!#4l3!&}@F!&W7E!#4;-1NQ!&l]%DRQ?y!#3ziRQ!'kS-Q!&WGG!tj/?}!tZ/!#3@V!wk0!~f%0!~>%2O!'7B+4!'7N,2QDP!#RoB!~L%f0!#MF9XO4O1SD!|s$P!#Ht9!-Xr:!5|[$fCp+01j!6R:/!}G~!}G4{QD0g02QE!#JO&O2QC}!+84I@O4SDTO3SDU!$@@&!/@FD!$-=$SDV!#t01!s7%3Q1R!s1&!#t0%!suCD!#FD,!/@5L4!$8,%!t@$!#Gj0CO2SDW!/@/04J!#E^$X!/@/P4H!t4+SDYQ!/?U,DYO1SDZQ!/?B$Q1QQ14f3!,W[=4IO5SD[!s0$!#Hr0Q14Q=O!t_'!#8w@1O6SD\!#9zEKO6O3SD]!s}$!#MsO!|~$5SD^!#NKM!-u]%SD_!#UC6Mf3O5SD`!uY'!|Y54!}>%a!}9:NO4!#Dp$b!#Ge&f!x$D!632$3SDc!sZ'm!$HT6!-h3$Dd!,kJNf8O4SDe!,j;5SDf!#@F%!$oD28!#Hb2D!#gw%!ta5RO4O2SDg!u-'s!sK7!%Fz$!,_ZJ4T!{-+!,_W&SD!'EV%Q=xO2SDi!'a_9;O!,8#7!,rv3!vB3;!#i6-QO2SDj!tw$!'HU$!'kZ'4!1,C+!'B#:<!t9C<!t9%f0O2Q>3O2Q!'l-'>!/Z{64WO!'kG0Dk!$uII=O!&dY%!$uF6=~!s@%!$wIJ=O4O2Q>0!$uF$4TQ!'l`$O3f=!%#n%Dl!~y'FQD\Q1GQCt!#b\-U!#G\$SDm!~D/D^Q1mO3SDn!%e53A!}?%o!#7X&aQ1GQ>Hp+04XO2O3SDp!|o-!$|JA!$?l$7!s^%q!|s,>NO3SDr!#^r37O4SDs!#^o3!|Z$t!se'!$W|7!-/n$Du!sK'!s;$^f<O!$#w%D!/LD&!yP2!#7<%M!#7<>!,~q$4!,~q1!$Tp%i2z2E!'L4$zi2{4Hfd!/PU${i2|4Hro!s4%|i2}4Hs!s4&}i2~3Hs!s3%~i303Ha!s3$30i313Hp!s3%1i323Hk!s3%2i333Hb!s3%3i344Ho!s4&4i353Hw!s3%5i362g2pB2136i373Hcp!s?$!'w5$xi384Hio1!s:$8i395Hful!u8$39i3:5Hhave!s5$:i3;5Hsrc!sS%;i3<3Hs!s3%<i3=3Ha!s3%=i3>3Hp!s3%>i3?3Hk!s3%?i3@3Hb!s3%@i3A4Ho!s4&Ai3B3Hw!s3%Bi3C2g1!u+$Ci3D4Hind!s@$DpB!/TCN4F!#<},w!#>6%D!5F`%!#=r,DYQ!/T0&DZQ;{O2O2QD[!|\&D]QD_QD`QDbQDcQDdQDfQDgQDhQDiQ!#4U$DkQ!}4+DmQDnQDoQDpQDqQDrQDsQDtQDuQDvQ2!&v=$z!s+${!s+$|!s+$}!s+$~pB0130!s+$1!s+$2!s+$3!s+$4!s+$5!x>%!s2$!x7&!s2$8!s+$!t-$3:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!w4%!s2$DpB012:i3E1E!s7$Ef!/VT%DwO1!ve-!#a6&!vj3~!vj+<0!#7y&I!vlwfQfLO!$3L$!vo~!vomF1N!s7$Ff!/XW@4:p!029&kp!0U#&cp!0{j&[p!1P&&Sp!2#3&!2?p$fifefaf5fYfUf4fMfIfEfDfBf>OI!uO$!/YP&!|N%Cg!|'$!/\&$vQC~ei3G2Hf!ts$G!'+r&!s$/!uL$!}Q%!++E$!#GC$!#s9W!$3+2]O3SDx!$28&?!#lo$=!,c^&!&cbFDx!&b$$!#E'5>QDx!%vl+!#sF&=!#966>O4SD!1qV$!+\~$!#sC1=QDyO!#sCB!tZ$!{a%<O!$Oo'!ua&4e!uo3!#sI+Q!#sF4QDx!uz&B!s>:!#GO9!sG$O1Q!#sY;>!#sY&:!#S;$hQCzQDyp!$65&=O3Q!#sI2>!s:2QC[!$]6<O2eQC^ep!2pq&hQ!$6[1QDxO3O2ei3H2Ho!z7$Hf5f0O!'f?$J!$FA'!#<_&!$Fg6!$9G%O6!$E$+CJQCLQCQO5!{D%z!#4r&CRO1g02RY!$CI+CMQCOQCJg02SlSDz!{3&!{&A!zB:!#Mn18f!{3$!#?l&5!#Bn&!s6&3fX!#Bs&{O>SD|QCQg02UB!tk&CM!$B?+!$G2[f7!$G/5!vV/QCJQD|g02VT!uqJ!7Pi~!7Pi6!$FN'!w;;2DKp,6DK_posp,2FKp,6FK_rngp,4HDEFp,6HQUIETp,5GFUEL!wo/,6HB0_nnp,5DW_gep,6HRES!sS$DINIT!x90D{Q=cfS!#x0/B~!#KQ6z!#KQBz!#Ld-3O2SD}O2SD~!~0%fXQD}O3SE0!#xI54O!#xIM8!#xIGE1!#XO+;O1O1SE2O2SE3Q1DQE!#3M$!$-F%!#xL,SE4O2SE5!#xO@E1QE!#vj&E!s\$6QE2QE4!#x6W;O1!sa-!#x6<;!u#-!#x6-;!#x6$SE7!+6H&mO4SE8QE5!#h=%<!#x91<!ua%9!#x99C!%E:7~!xnC~!xn'SE!$Jm$O2SE;!#xV+!s<+!#L:&T!s9,SE<QE!+7A047QE!+7A+E!#zb%!t/&=!$#s&AQ!#xV8@O4Q8?!zL'8O2SE>Q!#juTf1Q2OO1SE?!+c@%!s3$@!+c@%!s3$A!+c@%!s3$BQ?=!7G>C!'E#:`!'QxC!7GX-?SO1SEC!+Qj'!7GZ%!7M=%cQ2dO4SE!#dd$!7Gi1hQ2!#ZJ$=Q!sg$2f!7Gi-!#fA~!#fA-D~QE0Q!zf3!zT6E;QE=Q!x-XQ!x#$Q!wx$Q!wq$Q!wj$!'a[Q!+dg&?bQAXO3SEE!'`q3EE!'M`I!#pD%!'`N1Z!'`k7?o!'_m'!+:?9?t!'aL8!t4+!#qR%!s?32Q!'aC$O!'`A~!'`A6]Q@0Q!'_J'!'o=Y@eQ2^!sl,!tAG!'_ql!+1[+P!#6F$F!$GWm!#s^,AMQEF!#u:h!#3A$AK!srJ!'`HD!'QvYAQQ37g02WkSEG!vj$1g02XNSEHQ2AO1O3SEI!y1,!#w1J37Q!s],!'`\1!#5X6pB!'`\~!'`\24Q1Gf5f3O2SEJO2SEKO!+[%-E!/_W'f7!+[%'@!'Oa&2!sc%8O2O3Q@{QATQ1hf>Q1Df7!4_:'Df6!+vn0!s+A!'`Z`Q1=!#h#6JO4SEL!t\$Q=SQ9V!#=/9NO4SEM!$6b1UO3SENO2SEOO2SEPp+04FO2f=fkQEMQ9VQENQEL!s=$!#?k@HO4SEQO3SERf>fBfRfnp!2>J%3C!'b%~!'b%:!$LN$QC!yI%!#T],7f0!#TE+i3I1zpB01!,@k$kQ=lf4O6!sc1!#m;&!#Tk'7!6VF$!#v5@6!7yZ%Q1M!+Gf$ESg02Xlp,2FKQ=cO!$t9&Z;!s]%!s:&!$km&!#OL14fY!#Rl&!t~%!#=^$eSETQ!#IR$E3Q!#GgH!#G\$!$A06!#I#%UO1!#Gx\UQ!#G71V!#?O~!$=xP16Q!$=h?!$09:8!'cT%f2Q!+wg0!sL05Q?sO4SEW!$[j0!$=pkDR!$=`%?zQ34O3!$0Vn!7\]i!$=G036O3!u%,?!,$~%!'b4S!s|/A@Q!7`O-ESO2Q2]!t#%]!t+&!$^;$y!tH-!s8%x!vT'!$2R-!'bylQ!z1;!$>w&7!$>w$!'BQ':Q16f8f7O!$>w/8O2Q!$>n0Q1GQDPQ1LQES!$-c'=O2!'ta%Lf6Q=Sf7f8!#3#+!#9tb!$?@GN!$?@GJO6fkp+04F!s9+H!#6:BH!$?B'IQCFO2fbp!1>l%4=O;!we$!#9C~!#9C4!#8e%!#6j$!#5$~!#5$<!+JSK!s%7!#Mo1!,2$%!7lh$!6wU?!s%~!s%F4cO1!s$~!s$+SEX!#Jq$Y!v9%g02[KSEZQ1!+34&2?Q?aO3SE[O2SE\Q!,6X4!,9--!s%>?^O1SE]O1SE!s0$_O1SE`O1SEaO1SEbO1SE!ul$SEdO1SEeO1SEfO1SEgO1SEhO2SE!,5a0EcO2SEj!$op,!s=%`O2SEkO3SEl!#5v$!xi/x!sL'_O2SEm!sE,xQEmO!,5/+!s[/!v<'QE\!+6N51O!v@&n!t%'gO2SEoO!,8b0!sE,fO2SEp!sE2!sr,YO3QEj!sd5EkO!,81&!ttD?b!up5!{['2>Q!xd$1O2!,?s2Eh!x|%qQ2s!sg%!|>4EXO1SEr!sd/s!sT&!td,yO2SEs!}3&!s/5!}ED!t-$!s$%2SEt!uN'!zU$EnO2!se&!x~+EoQEp!v39q!,=4-!v$51!,A~$Eu!uE+EqQ?j!v\:ESO2SEv!sP,!,@Q$!t@3!,?J3!u9+!xp&^O2SEwQEw!sd5!uc+w!x37!sE/!,A=&!s6%!tc'?PQEq!wT/O!w\1x!wS'!s/4!w\2!~c&`O2!u+'eO2SEy!zv3WQEoO3SEz!s7-p!tA0{!t8'!s/J!,?M4!u>0!+r9R:O2SE|O4!#F[+!s+%!sC$;O2SE}f>!#]i,!s2-!++n,AYf6!sf6=O2SE~!sf=!#GZ3?nf5!sn6<O2SF0!sn3!sG->O2!t$4!#H<P!#Ze[31!#GIHg02\4!s?7O!,6#I!t=%!#ZG&QEHQ49!xw$!$Q`,!#[nB!+/yl!#Gc$@b!#HO%@]Q@cO3SF1O3SF2Q37!#IE,!#`NH1NQ@3!#5+%F3Q@0QF!#jk,!+T]P@O6SF!,<4A!t2%!tt+!+14dz!u&$!#N<J!+uGV!#L2'?zO3SF5!%'G/!+j9,!#a]P!+nF\!+Tp'!v8D!#OE-!x<TAO6SF6!w[^2]!#PhOF1Q!+5R-SF!,?|%!y5D!s=9F!s_,!+y{cF1Q2^!+7=i@bQ!+81N!+y{jBO6SF8!+y{VCO6SF9!}_d!+KQ$!$aY5!|DP!+zB<DO6SF:!t#\!}-F!wz-!tQ9EO6!#4|b~Q37!,J1,!#4|uAB!#4nQ!#9>@!#[F-uO2!#[`&\!#Z}%!xbP!wJG!+C=&SF;!sua!tv$!#=n-2BO1O3!$#B+45O1SF!%4t$2^QDL!u<J!+Sj-!#9ME~!#^Y&}QF5!vQ$!xp/!#r$-!s$;!+Svori3J5__x1!$GH$Ji3K!s5$!$GQ$Ki3L!s5$!#in$Li3M!s5$!$Gc$Mi3N!s5$!$Gl$N!sw$!#s9&B012m!s+$!8^B$!8;L$p!#Y@`JQ?@!#_;$!+DH/<Q1Gf=f;O2O2SF=!+DH,>QF=!#t$%f?!s:'!+DH15!88J$!$V&%!$y+$!#nd$!+{V&!t8$!+|m&7O2Q1F!+}p$!t#%CQ@y!$Ba&GfAf?O2SF>f=O3SF?!$AO+QF!tP'?!$QI$F@!+|`+FA!t9'FQ1GfBf@O2f!%J='fB!tr$!+~s-!-X2$SFBfH!#vW$FB!st+f!1n\$@:!u+,CO2SFCfL!sR&Cf!2nQ$f<f!0kN'fE!ul3FQ1LQEuQ1GfEf!$/[$?!#dG%=fF!#dQ'2GQF<O2!s8+!+Y+%!6Fe%=SfBQ1LfCQ=SfDfE!#dU$fF!#waK!s+k!+I8Y3J!s+$K!s+$L!s+$M!s+$N!sJ$!,$IAf0Q1DQEL!,$+%!,#bC4!->L$FD!,#b7FD!$=Z@SFEQ!,#b2F!xE&!wr%EOfkO2Q9V!wr$!#yS$EPO2f=!#yk+FDQ!$AU&Q!8aT-p,2DKQ1a!#gy3f;f>fBfCfj!$QE'P!#yx&!1\j$5p!0[Z%3Cp!%_'&D!$BL-!$B]&!$By%!$CP%OVpB!+L^~!+L^7\!%b9/CSQ!%a5%:Q15f3p!$Gm$!$HYZ!%hb'<O3f3!/AP$f0QCVQ!%`q0!%_y%!%j++>!tB]!%^k'@O3f1!/1s$!{|'!$Iu$!%^v$:!tO&!$O`'!t>Z<O2O5SF!yt$!$Tt/25!t0'!%D&ZB!t%%G!%D&@@!tC%>f6O!,81$ySFH!t?/CXQFHf0QFGp+01\O6QFFfRO!sU&!$Q7]!&kM0!$QC'!$Pao:f7p+048!$$'%7!$$;15fZ!#6a%0O?!%n+_7f\O2SFI!%n+O>!%n+-!04@$48O3QFI!%n+F!%mh5!zL$!%k<+8!uy%!&lkF4!#md$\X!wLw=f:!tb$!vJ&:!wL28f]O2SF!6n2$!w'&6!$T&%?!wNL!sf$!wBM?!wB/!32f$49O3QFJ!wB3!w-6!%lg7!w-B!sj&!vwp?f!x[$=!vg&<!vw2:f_!{E%!vt,3f2O4!tv$A!uE$!$bk_6!s~,4f3O4SFKO3SFL!#6B-2!/YD&!$brFFLO6!%So$^0SFM!sW,f=QFL!$`N+QQ1Xf2Q>5!$bW8!sA$O!$bTCFLO6!$46'=!vZ2;f!2ue%!#D4$!,Cf&!$bm&6Q!ub%!-hZ/FN!-1:'3SFOO!&4B,!#@Y>!uQ$SFPO!%0B&hQF!%-2&>!,ok$!#9y$!su&!%%y2FPO3g02_FSFQ!s@1=}O3Q=~O2O3QCzQ>!%re$!+x0&!s$/!&#E<!/Ks$:Q1gf0f4O3O2i3O3mo'pB013Oi3P2s!s2%P!}b&1Rf4!-4;+!%~j<!#6>-<faO2SFR!}zPCf5!}z,a!%ZN&3QFR!}zFD!sh$p+04Bp!~+'!8Y|H!|Bk6!/Ny'!w^$BO3!|U%!|<K!sx57f6O4SFSO3SFT!$lM$!|T0@QFT!|T25Q>@!|T:5Q>@!|TFT!|T-@!|T2>fc!|TB!tz$U!|T0U!|T/V!|TMTO4SFW!|T/VQ>D!|IAWO3Q!|D3DTO3QDU!|D+@!y1%5!|D7!wp[8f7O4SFXO3SFY!wp6AQFY!wp2!&EI$!wp86Q>C!wpFY!wp-A!wp2?fd!wpB!tz$!8Sm/FZ!wp/[!wpMYO4SF\!wp/[Q3P!wpA\!wp6><O3Q>=!wp+!~,%f6!wp3!#54=9!#54,8O3!$EL%O!#5#28!#5#D9!#5#/@feO2SF]!#5#OGf9!#5#+!2wU$4AO3QF]!#5#EH!sh$p+04Fp!#51&E!+]`j!{$5:!/L{%!zz5D!sT6;f:O4SF^O3SF_!{?29Q>M!{?:9Q>M!{?F_!{?-D!{?2Bfg!{?B!tc$`!{?0`!{?/a!{?M_O4SFb!{?/aQ>Q!{?Ab!{?6!$Q,2DO4SFcO3!tM1Fc!{O$!{b%M!x^%9!{b5!we2E!we6<f;O4SFdO3SFe!we2:Q>P!we::Q>P!weFe!we-E!we2Cfh!weB!tc$!8Q5/Ff!we/g!weMeO4SFh!we/gQ3X!weAh!we63<O3!/1j$!wB%!$VO$!,`x$O!#3|F=!#3|,<!#3|<<!#3|D=!#3|/DfiO2SFi!#3|OKf=!#3|+!2pM$4EO3QFi!#3|EL!sh$p+04J!#4-'!8bvG!zR0G!zR6>!/J}%!zL1=Q>[!zL:=Q>[!zLE!t75?f>O4SFjO3SFk!zi-H!zi2Ffk!ziB!si$l!zi0l!zi/m!ziMkO4SFn!zi/mQ>^!ziAn!zi6EQO3QER!zi+!%RD$f=!zi3!w%->Q>]!w%:>Q>]!w%W@f?O4SFoO3SFp!w%-I!w%2Gfl!w%B!si$!8J`/Fq!w%/r!w%MpO4SFs!w%/rQ3!w%Bs!#?l6WO3Q>X!w%+]!{t$f>!w%/!~j63N!~a+@!~a=@!~aEA!~a0HfmO2SFt!~aPOfA!~a,m!%Xc&3QFt!~aFP!sh$p+04N!~k+M!'Z%J!z0$@Q3`!z0:A!&S>3LO4SFu!zDWCfBO4SFvO3SFw!zD-L!zD2Jfo!zDB!si$!-p'/Fx!zD/y!zDMwO4SFz!zD/yQ>l!zDAz!zD7hO3Q>i!zD'Fu!wM%A!zD1!vx-BQ>k!vdWDfCO4SF{O3SF|!vd-M!vd2Kfp!vdB!si$}!vd0}!vd/~!vdM|O4SG0!vd/~Q3d!vd@!sU$!vd4dO3Q>e!~&+k!{=$f!/Qw,!~$7U!~$+D!~$=D!~$EE!~$0LfqO2SG1!~$PSfE!~$,q!~$%MO3QG1!~$FT!sh$p+04R!~2+Q!+j#J!yk$DQ3e!ykWF!/FM%!ye,O!ye2Mfr!yeA!sr+GfFO4SG2O3SG3!yt/G3!yt-G4!ytL!t}+G2O3O4SG5!z#-G!2:q&>!&:e$!z2A5!#IcEPO4SG6O!#Ic1G6!#Ic,w!w`%E!zU/!v2@HfGO4SG7O3SG8!v208!v2/9!v2V7!v2%:!v2/9Q3i!v#A:!}37sO3Q>t!u\'!#8G2QO4!zY$fF!um'!}B7\!}B+H!}B=H!}BEI!}B0PfuO2SG;!}BPWfI!}B,!/,W$4QO3QG;!}BFX!sh$p+04V!}L+!8mQH!xt=J!/C[$SG<!xq0!#K,+3!xnU!t'+KfJO4SG=!x}%>!x}-!t]2G=O!}?-!t;'!%iR1U!%`v%!y\A>!y\6AdO3QAe!y\;T!y\%UfI!y\,!uhZLfKO4SG?!uh%@!uh>?!uh03m!uLA@!uL7hO3QAi!uL;U!uL%VfJ!uL%!|$7b!|$+L!|$=L!|$EM!|$0TfyO2SGA!|$P[fM!|$,y!|$%UO3QGA!|$F\!sh$p+04Z!|2+Y!+0Si!xS5N!/@a%4!xM=!sR+OfNO4SGB!{FFY!{FG!#6s<B!t`&!y=3@QO3Q@R!y=;X!y=%Yf!9Lq%!uC?PfOO4SGC!zy1p!u#ZC!u#:ArO3QAs!u#;Y!u#%ZfN!#4J$!{<5g!{<+P!{<=P!{<EQ!{<0Xf}O2SG!+Z1O4_fQ!{<,}!{<%YO3QGD!{<F`!sh$p+04^!{F+!8sFK!x-7Rf!+D}$!zH3B3!z7^!t++!/<W&!xB8~O3QB0!xB;\O4SGE!uV%Q!#9i,!tSUT!9+F%!tS7B4O3QB5!tS'3t!vy$!905$!y\5k!y\+T!y\=T!y\EU!y\0\!$6F%SGF!y_PcfU!y_+!si%!yb$]O3QGF!ybFd!sk$p+04b!yl+a!ybJ!wLUVfU!wL=;O3QB<!wL'4!~+$afUO3g02`WSGGQ1!'%Q4aO!t0$1!#Uv&W!%:&-!w\$If!',O7cO4SGHf`O!sc-VQGH!sd,Q!t@9b!t@&!#L6&Xf0O2QAw!#KU'c!#KU1ap+01G!#HL&!tb&B!tb7dO4SGIfaO!t,-WQGI!#M=Cf!#wV-b!tN2`p+01F!#It'!uL%4rQ16QCz!$=1$efY!vL+2!th7eO4SGJfbO6QCzQGJ!t|$fXO3fL!#eu0df[!#e]+!'Jw4\!'Jw4fe!{U%!#9U&!'@X2\O4Q5!/ds,6QG!x?4!sj0!'6m5\!'<^4!tE4L!sY5!s:3!sY2!'742\!'744!sY4D!sY6D!sYAF!sY6F!sYAI!sY6I!sYAK!sY6K!sY@A|QBLO!&4,,5F!|K$O!']~:]O4Q5N!%nT>!#6n6rQ!#6n&\!#6n<\!#6nD]!#6n/dp+01JO2SGK!#6nOkf]!#6n/!+Og$4eO3QGK!#6nE!sk%p+04jp+04gp+04i!#=RJ!|^5^!|^6g!|^A_O4Q5b!sH/!|[3!sH$g!|^?!sH$w!|M?!sH$h!|<?!sH$i!|'?!sH$k!{r?!sH$l!{a?!sH$m!{P?!sH$!2Hq/B9Q5fO3Q!8;<'3}Q5r!zvA!t++3Q5u!t=0!'eA3fi!#4[1g!v~4i!}S28!v~4!sH3<!v~4!sH3E!v~4!sH3G!v~4!sH3J!v~4!sH3L!v~4!sH31QBTO!#3<-!6hS2Z!#3?3jO!+&V?!#|&;aO!#|&+`!#3C<`!#3CDa!#3C/h!%C2$2SG!00HO4ofa!#3C/!+Kz$4iO3QGL!#3CD50!sk$p+04n!#3M'm!#IoL!~h3bO4Q5!,HP/4rQ6!'Uc/56Q6!'JH0sQ6A!s70tQ6B!s70vQ6D!s70wQ6E!s70xQ6!+yT/4yQ6!+y3/4pQB\O3Q!7~]'51Q6K!xr?!s`'5!:Q>4m!|}15J!|}4m!za15!0ip4!sH3=!|}4!sH3?!|}4!sH3@!|}4!sH3A!|}4!sH3B!|}4!sH3:QB!1yY/6K!|}15FQBc!vx;!|j>eO!|j,d!|j=d!|jEe!|j0lp+01RO2SGM!|jO53fe!|j0!+F6$4mO3QGM!|jF4!sk$p+052!|t'51!#[qM!z32fO4Q6Q!z60dQ6t!wa0RQ6!,{o/5SQ6!1q{/5UQ6!#;h/5VQ6!'h8/5WQ6!#;h/5XQ6!#;W/5OQBfO3Q!7j/'5_Q6p!x_=!t}+w!|54q!yq2!9[44!sH3i!|54!sH3k!|54!sH3l!|54!sH3m!|54!sH3n!|54!sH3fQBhO!|5/p!|52r!#:43rO!'wa;!|D<!x<$!|D&h!|D=h!|DEi!|D/50p+01VO2SG!'PTO57fi!|D0V!|D$51O3QGN!|DF8!sk$p+056!|N+5!|DJ!#E-5jO4Q79!w_0|Q7;!s70}Q7!'kk/60Q7>!s701Q7!'h~/62Q7!,Ad/63Q7!#:c/BZQBnO3Q!7Uu'6:Q7!'aQ;!sm+AQB!2Zg/6BQB!'tx/6DQB!~R06EQB!#DM/6FQBv!s70GQB!#H$/B\!&W'6u!&^K$!zo,7!3mu16KQ7I!u87!z\>m!z\-l!z\=l!z\Em!z\04p+01ZO2SGO!z\P;fm!z\0Z!z\%5O3QGO!z\F<!sk$p+05:!zf+9!#AfM!#541nO4Q7!,6l/6TQ7\!s70VQ7^!s70WQ7!25S/6XQ7!-=L/6YQ7!-='/Bd!x_7xO4O1SGPO3Q!7@r'6`Q7d!xR9!t++gQBy!t=0iQB!#Cz/6jQB{!s70kQB!'s@/6lQB!,`Q/Bf!tp7y!zQ4!4OL16pQB~!t}5!zO>q!zO-p!zO=p!zOEq!zO08p+01^O2SGQ!zOP?fq!zO0^!zO%9O3QGQ!zOF@!sk$p+05>!zY+=!#l$M!#9x4Q7!#>=/6yQ7~!s70zQ8!1nb/6{Q8!,e4/6|Q82!xL0m!xL7|!z>%RO3Q!7+S'74Q85!x?7!sq'7>QC!t&07?QC3!s70@QC!#<x/7AQC!'x?/Bn!t]7}!z'385!z'17DQC6!tj3!z%>u!z%-t!z%=t!z%Eu!z%0<p+01bO2SGS!z%PCfu!z%0b!z%%=O3QGS!z%FD!sk$p+05B!z3+!:CAM!#Bt2vO4Q8!#<w/7LQ8L!s70MQ8M!s70NQ8!:$u,!&rR7w!&|F9p!6kS&SGTO3Q!6ob'7VQ8R!xE5!tA+_Q!+6~07`Q!+6V07aQC!#?H/G!&~191B!yy&!+6E'7dQ!+6-2!yg>y!yg-x!yg=x!ygEy!yg0@p+01fO2SGU!ygPGfy!yg0!0Ev$5AO3QGU!ygFH!sk$p+05F!yq+E!ygN!#I;1zO4Q8!'{H/7m!+5]17n!+5L$!yV?!,yp$Cm!+5s-7w!+5s3!sj,81Q!+1[082QC!$'3/GR!y#:F!y#'!+1J&85Q!+130!x}>}!x}-|!x}=|!x}E}!x}0Dp+01jO2SGV!x}PKf}!x}0j!x}%EO3QGV!x}FL!sk$p+05J!y/+I!x}N!x62~O4Q8!#G//8=!+0b$!xl>p!73f+!sB8!6Ac$!+1M,8E!+1M1!t=-NQC!#]^/GT!s|:J!xu'!+,5&8RQ!++v-!xs=!#3\$!xv+!#5:$!xy;!sD$!x|D!sy$!y#0Hp+01nO2SG!,?~O5O!sq%!y&/n!y&%IO3QGW!y&FP!sn'5N!y4+M!y&N!+1U4CO4Q9!w]0Cn!w]:M!x['!+,E&8b!+,E/!si-m!si:N!#9g$!2eC/9!7b9'GY!t#'o!+2m6O!#Ue+!xpAF!xp1E!xp@E!xpHF!xp0Lp+022O2SG!0dLO5!#5;$!xp/22!xp%MO3QGZ!xpFT!sn'5R!xz+Q!#_+M!w]8!3$k=!5|j%3Q!5vf'90Q9m!wO+!$'I7p!5vG%!$+f%6QCAf0O!$%6&Q!sU65SO4SG[p+01Q!'dq'C@QG[O3Q!'[U4!u}$!&q|$J!sE;2X!sJ'2np+01eO8g02a!tu2!sj%fzO5O8!&of5!t7%JO5!$HY'!tB%1!$HA'!s6%!$7?,!zX?L!zX1K!zX@K!zXHL!zX0Rp!3sI$SG\!zXPY!sq%!zX/8!zX%SO3QG\!zXFZ!sn'5Xp+05Up+05!-ApEo!ve,!:ft%!&E_$1=!yU+f0!v~-:?!~a<9[!v{/N!#>B<1!vxHO!vx0Up+02;O2SG!$~FO5\!sq%!vx/;!vx%VO3QG!$~LE5]!sn'5[!v}+!2Q0Di3Q3Hf3pB113Qi3R2r!}7%R!~i'=!zt/!s9%!#6s4WO4SG^!$?L,g02bG!w@'!uxH!~4$N!ux0!-I6$5UO3SG_!w#&!}j$:O2SG`O:SGa!|O8NO3SG!:Q{49!v<%!,:b:!so'Gb!y7/MO3O2SGc!y:/SGd!wG6!6@O$!x7&!t{$Wp+02=O2p+05!$KvB!sw:!x;%Z!st'!smDSGep!|u/!6A@$Lp+05VQG_QG`p+01C!|M&G!'Zp$9Q@@!''p$3I!&q//<!1KF6p!2O:$Q<!3_p$+05TO2SGfO2SGg!}^+2:QGfO3SGheSGiQGh!&pt45UO!&ptL5Y!|]%!&ptAGj!&pt'5\O1O1SGkO2SGlQ1DQGj!tM$W!sC&!&pt,GmO2SGn!&P3@GjQGj!v>&GjO2SGoQGkQ!&P>5!tI'pO!&P>W!tk$Gp!&q8C5\!uC-!&q8,!tM$2O<SGq!&Q#%5NO4SGrQGn!&B}$5]O!&q8/5]!u}%s!&q89=7!xw:`O4Q=3O2O2SGtp+05XO2SGu!%gh+!s<+!#3D%=T!s9,SGvQGtO!&ps-5XQGt!sS+Gv!sP%!t/&w!'FU8p!2H,$!tp:aO4Q=8!zi'YO2SGxQ1!&ET~!&ET=!&l62!&@$1aO2SGyO3SGzQ@V!&5w&G!&5S&!s/0!&5\-SG|!&5MK3Q?rO4!/9N+!&3|$q!/:s/!/;6-G}!sT/!sk&!sd2n!sd=~!&m@;!/;L$!sP+H0!s|3s!s|<H1!tb62QA[!&5O$SH2!&5DB!&-:\DL!&1g+!0$F%H3O3!%xWn!/M2%b!%}u`!%}3\H!&1x'!sS@H!%wr0O7Q@k!&,9[!&-ME!/LZ5!&,ch!0$`h!&,c$!0$`|@l!&,H?@nO7!&+9^!/}F]@rQ!/|VG!sd:tQF4!xC/w!%}/6SH4!%}2p!s+$!%|?p!#;#$S!&]B%1=!%x>,SH5!#Km%1f!#j8&!%y5&:O2SH6Q1Ff:!'v;$SH7!-V:$!#H>$Gf:f8O2SH8!2%T$!sm$!$wz$SH9!/zz1SH:!$Vt$f;f9!/SC$SH;!s[&;f6O3SH<!#=5%@~!%z?$hQA0f!5WF+!tc$;O2SH!-0T$!s:%4!tb$SH>fE!s:%H6fG!/zg-;!#RN,f;!%9#$SH!%},&<!v-3@QH@!u//!s+b!/D1[!%yY@SHAf!/zy95kO4SHBQ3zO2SHCQ!/z|7!sK%DQ4!xS$E!%zCE5!4wJ$HFQ4SO2SHG!xu'!#GO&HF!#G+@SH!7m@'O3SHI!sf&H!$^R$SHJ!xS'G!#Ah9oO4SHK!tvC2!4gN$HLO2SHMp+02MO!2D@7!su$NO2SHO!#J<+M!yC-!tU930!'7FA!sJ&O!'eP85l!$7~-SHP!tD%HKQHNQHLQHFQHDp+05gQHBQ;>p!57:%20p!3Xk%30p!263%!1nO$Up!,]z%!$l$$dp!$-Y&eOKSHQpB!&eS~!&eS79Vf5QGg!#Ms%GlQ!#L0H!#K}$Gm!#Ka\mQ!#Jx/!#Ju0!#Jc5GuQGwQ!#HFX!'5G?!#7AJ!#GF,!#DJ,!#9I$!'&ok!#9IGQHAQ!yC~!yC<O1O6!#jm+EN!$','y!'p<?9^!'p$5f0foO!1,8%3E!'Ro2!#Yx$4eQGY!'o:K1!13j/1y!#4N%!''55PO4Q9_O2Q9a!tW$p!tW,!tm$v!'T62!t],iQGhQ!#Rc2!zlr!#P4H!z`6!'BB3!#O,C@X!0+f$!s=$A>!0+K-!/v056QA=O!+YMQ!#M;9CkO6SHR!#K]~!#K]7!0t~I!0t$%!0mb&O7SHSQA?!#K`~!&Ef4!#K`i!&FgK!#JlT_!#Jl@`!#Jlak!sd\!xxF!v5,@l!t6E!#UBVDL!#U#;!tmB37QCj!&JP9!01Ye!#9S:!#;RD!#Kd&0!;aZ&!&Gj33:Q1Ff2!/^~$!0q1+Q@xf4O3Q@<!0G-88f7!/wL%!#Ju%y!#L+$hQ@zf<!#Ju&@{f>O2Q@|Q@}!tG-DQ1=Q=S!0qF$O2!#Ip{!#I^;f0QHCQHGQHIQHJQHPQHK!#DO&Bp!3vV%5g!#DN'!#DI1!#DD+d!#D:$!;cM$!'=%~!'=%:!#}18!6UG%!%#r%f0QG]O2Q1J!#;|%I!#;^~!#;^C!zf6!'9>9@Xf2Q!0@B%!#;V6!s65!/vO+!#;]+!+B^kAM!+@r-SHT!#8;_AMQ!/sqt?}O!0>c0!#4qI!'9[&!&Xb%!+CS%3SHUQ!0?Y2!#5$`Q!#4S9f0!'JB$2O2!#VN'6!&2t$!{%$6f3!0+D&!s6$3Q=S!0~p%HV!0}k$!#3/Xf!+DI92o!$-y<5!:#h%J!#31+!}?:jO!'r,$28p!1{S%5a!0?s~!0?s;GXf6!'HY'!$%x%!#w?+!~~&!#Vl%!%6F$!#vq>!#sy-!#3X~!#3XI!#O~P!s%/!#qR1Ez!'$V3yO3!#q`&dO2O!'$P'H!0s,&!s/Og02c!'2M&Ep!t:1!1H+'!1HW&O2SHX!tO$SHY!sR'l!+}%$HZ!tX%!0CH1x!',v0!'4F']O2SH[!'+f+xQH[!'%p%!sW0!sT%bO2SH\Q!1He-!'36$[Q!'3i,!sH&O!''\+O2SH]!vq4p!t11wQG!uH$^Q!u:'!'b`+!sd5!tG%HXQ!'5Q,!sx+!v4+H^!sU4wO3!t/&!to-SH_!t/3Gz!'5Z%!tT-_!',E]@Xf=!#:J7=QE~O4f=!#No8!s+-?n!0U;/=!s21!sO-E|!sC3!t$,!#;y3EW!sd2AY!sd=!+eB9!sg'F0!sU2!tf2}!tf?O!'f&ru!#:y@!0uD/5!|f'`Q!0GZ'@]!#;E%H3Q@bO3SHa!',4+!#ME;!'&EB!t0&!#QG+!#=xg!+hJ%1!1?c$!uQ+@p!uL%b!&n{$!#=d%yQ2i!'R4h!,/t$H`!srJH!0Fr`!#|X'2>Q?TO1SHcO1O!0Ji$!'hnJ!w|:HS!x><6!v8^!'&GQHaQ!0:_-SHd!'&G_Hd!s_+!0~M\2>Q!0~E%H!0tT1HfO6SHg!#X%aHa!&y4/!sr`!'q5%!srK!#3VPHf!u?Bb!#U{0!#3$;Hg!soHi!#3$ki!#\'P!#Z#[H!$$|'F8!t6y!1#-$!0T?+F9!t6\F;Q!',kG!0}eUA\!|72h!sVG!uL+!#]Z[Hh!#]0K!#9'0CjO!'`g%!'?N-O8!s$A!$&`t3J!s+$K!s+$L!s+$!<<s$!'$9{3JQ1hf=!$#}'=Sf9QH8O!0VW'!$g=%f<f0!$>w$!#M4-f1!0~p&Gf!76E'!sK%!s[$3f>!#zu'=S!+z/%Hi!#_U2!sR$?!2dU'hQ!1Pw&!9^w&fDQ!1PU-@f>O2f:O3SHj!sj%!sN$H!4|'%f=!t/1!#`,+F>!$+x+fAf<!'$7'F!+^U%f!3SL%2!s;$A!s;,!$#$&!t_%!&~x+=O!$+T,AO2SHk!-om$!$+T&AO2fM!s7%HkfO!$+Q-B!$+Q-BfCO!'+;+C!vA3!#QH,=Sf@!$,v&=!1%@$!#a^U!s+S!'#yq!'#sEHCQHEQHGQHO!$FL%gQ=SQHNQHMO2SH!8My%Hl!sA$O2f=Q;>!$$a,H!$$d$QHBp!&/\$Wp+05!$f}$!#WB%f>fAfB!$${H3V!$%$<S!~W$!,J'~!,J'5!#WK-`O!#WK'Z!#WDD[O1O2eQENfn!#XH+!$aV4XO4SHm!sC$!'zw+1M!%gs5dQCE!'zo,!s[&!$/{&!6}M$M!'zlE!#{B$!'zo$!w{%G]!$K2&W!#ey~!#ey^!#zJ>@X!'wr2!1pQ$!#eZi!0Wo%!0oH$4!'<]&y!0~r+!'uc$SHn!#L]5!#;fDA@QHn!#de$!1d~,!#ckrFQAC!'sj'2QHiO2!#6d'GQ1G!,T]&Lf3QHVO2!#cZ1!#cNEp+05i!#n{,!~m%!zHDa!'r}&1_!|,7kO4O2fvO!+_,$!#oI~!#oI5!|}$p+05JO@!$^$%GcQ!$`G'2!|X%!$ip&!$`V&!sG,3!$+l$!-tv]1R!&pH%5]!'2>/!t-%!sH$Q!$h$%5!sU$!tu$!t]$!s6%!t]/!to$T!t]`V!t]'aO3SHo!'2\7!tM%!tj0g!tj&!$c|+p!7b-&!t^1Ho!s:$!$cr-!'3Q-!$o<$!7do`U!u9'`!-c^$!sy$RO!'3T+1!1[X$1NO4!'1n/!'1zY!$dT,!$d]3_!u}+!,{0%5Zp!5Q1$SHpp+05\!$djA!sE&3!sy,]p!7fR&P!sy&Xp+02>!#8-$Zf!'$<$!,pm>!0M4$!sx,^p!$kq/Yp+05[f4!,t5C!0Gy$!zm%!ud4!uU'5f4f3O8!t<$!+fse!$JK$q!xQ-f5!3N]&!&lqFHq!+fo:1UQHq!+fo0f!-Ev61UO4SH!,[4,Q1!&ye/H!,[-D!tT$!wv%]O!%#d'!uW%!&/j&!ue,Q!+fh?HqO!+fh7!s>+!#Ie$!#sD3!sG$O!+fh<!7^j%!yx%[p+02AO!#v;%hQCzQHr!|X$f5O!+fo31U!s:2!x127O3SHs!%Cc4!s$'!z11Hs!zj/bp+05a!xi$!zt+_f8f7!,yIAf8O3SH!%B\%1!2K;%!zNYHt!z<'bO3!'$<$!z<K!ta19O3SHu!zN<XQHu!zN28!zN7XO4SHv!zN:8QHv!zNFu!zN'`!zNB9!zNDu!zN:u!zNCu!zN'DS!z5&^p!5Z`%!z5-vp+01Vf8!z56X!z5A:O3SHw!z5?!#3IIw!wy<YQHw!wy29!wy7YO4SHx!wy:9QHx!wyFw!wy'a!wyB:!wyDw!wy:w!wyCw!#3I@Y!#3I,_p+02E!x:1xp+01W!yj$!x:3Y!x:A;O3SHy!x:;!#3G1y!#3G-fp+05ep+05d!#3Q'cf<f;f:!#3G@<O3SHz!#3G0!yDGz!yD<\!t02=O3SH{!yV2<!yV7\O4SH|!yV:<QH|!yVF{!yV'd!yVB=!yVD{!yV:{!yVC{!yVA\!yV-bp!5MJ%!yV-|p+01Zf<!yV6\!yVA>O3SH}!yV=!wv8]QH}!wd2!+~M61]O4SH~!wd:=QH~!wdF}!wd'e!wdB>!wdD}!wd:}!wdC}!wdA]!wd-cp+02I!wd1~p+01[!yU$!wd3]!wdA?O3SI0!wd9!}Y1I!#GA/jp!#QY%5h!~D+gf@f?f>!~:A@O3SI1!~:0!xn6_QI1!xn2!-]w7`O4SI2!xn:@QI2O!&h&J!tm&AO3SI3!y$'h!y$BA!y$CI3!y$9I3!y$BI3!y$A`!y$-fp!5Dl%!y$,I2p+01^f@!y$6`!y$ABO3SI!-nMA!wW$A!wW7aO4SI!'M=:AQI!'M=EI4!wE'i!wEBB!wED4!wE:4!wEC4!wEAa!wE-gp!$is$!wE/5!{'$!y6$!wE3a!wEACO3SI6!wE7!}E26!}E/np+05mp+05l!}O+k!<~'$!}EAD!#Pf$!#<V+!xL'!-bL6!75O&!xI6D!sU7dO4SI7!}9SEO3SI8!xr'l!xrBE!xrD8!xr:8!xrC8!xrAd!xr-jp!5<2%!xr-7p+01bfD!xr6d!xrAFO3SI9!xr9!w:-!&R061eO4SI:!|tF9!w$'m!w$BF!w$D9!w$:9!w$C9!w$Ae!w$-kp+02Q!w$1:!zR$!xq$!w$3e!w$AGO3SI!-v45!|r2;!|r-62p+061p+060!||+o!<~V$!|rAHO3SI<!|u1!x2'G!x27!/~8$!x/C<!x/'o!x/BI!x/C!t}1IO3SI=!xA:=!xAC=!xAAh!xA-np+02T!xA0!v'6hO4p+01ffH!xU6h!xUAJO3SI>!xU7!vM>J!{VD>!v;:>!v;C>!v;Ai!v;-op+02U!v;Ci!v;%g!xR$!v;3i!v;AKO3SI!-s|3!{h2?!{h/6p+065p+064!{r+3!<~\$!{hAL!#9\5!wB8L!ziQMO3SI@!wT:@!wTC@!wTAl!wT,!~Z$2X!wTCl!wT%j!u=$!wT3l!wTANO3SIA!wT5!z=6A!ug:A!ugCA!ugAm!ug-3p+02Y!ugCm!ug%kfM!ug6m!ugAOO3SIB!ug1!z;2B!z;/:p+069p+068!zE+7!<}j$!z;APO3SIC!z>1!vq3C!vq9!so1QO3SID!w'CD!w'@!6hk$!w'&6p+02\!w'B20!w'%nfP!w'520!w'ARO3SIE!w'3!yR6E!uMCE!uMA1!uM-7p+02]!uMC1!uM%ofQ!uM61!uMASO3SIF!uM/!yP2F!yP/>p+06=p+06<!yZ+;!<|j$!yPATO3SIG!yP1!vW3G!vWB!sx1UO!#O>@!6_=$!vf&:p+02`!vfC4!vf$22fT!vf64!vfAVO3SIH!vf1!xs?H!u3A5!u3-;p+02a!u3C5!u3%3fU!u365!u3AWO3SI!&@k,!xq2I!xq/Bp+06Ap+06@!x{+?!<{h$!xqAXO3SIJ!#:[3!v=9J!v=A7!v=-=p!4tn%!v=@8!v=%6fX!v=68!v=AZO3!v:/!t1;9!t1%7fY!t169!t1A[O3SI!&Z/'!wF2K!wF/Fp+06Ep+06D!wP+C!<z+$!wFA\!#>x1!u;9;!u;%9f[!u;6<!u;A^O3SIL!u;:L!&xO:p+02>O!&yl0_!$8w5J!s_66HO4SIMfd!&yl-^QI!'hc-!tC<?O!&yo0`!$9\E!uh2aO!#]w&6H!$9Z&!#KO76IO4SINfe!&z%-_QIN!t@S`!t@,G!&ys'!uS6@!uS%!&z/%2?fa!vg+!/Pz66JO4SIOff!&z/$IO!w\$f`!-]B%!z8$Lp+06K!sS$!tM$!uM$fbfaf`!z8AbO3SIP!-^5^QIP!#z]%6LO3!t@$!#8z$!#o2EIPO6SIQQ!#j=76KQIPO5SIR!#7U&!yY$a!vA7KO4SIS!yp,SI!+A$$!x='aQIS!#P{EP!x-'IO2SIU!tF'!vJ%!#I;1b!#I;-SIV!sS$!#BP2PO4SIWQ!#?r6!sA$X!#:$@PO4O1SIY!#6l;6KO!$vn$6GO2O3SIZ!#5Z%!yP&faO3SI[!#3426KO3SI\!#37>c!#6W+SI]O2SI^O2SI_O2SI`O2SIaO2SIbO2SIcO2SIdO2SIeO2fYQ;|QIQQIefU!s1$RQId!&#@5!zm$2AQIPff!-\4&ITQIcf2!s1$UQIbf1!s1$VQIafE!s1$WQI`!-GW$IXQI_f=!s1$ZQI^!$Fo&!#:6:!&B@$If!#:9%Gp+02m!#>K$!$}%-!w-:L!w-'HO2SIg!}g'!%,k>2!#;o%!%3\&1Gf0!tK&Hp!4^h$O2Q!sr-!%s[-!%Nj43OO!%l+9!s@%S!x9/T!sJ7!$RE$!yC&SI!2wk'!v$$QIhO3SIieQIi!%t44!;ph$!%t4I6L!%t4GI!%t4+6OO1O1SI!9%X%I!%t1+6!6Sz-2O2SI!={VAIjQI!%t-&IjO2QI!%t'7!t@'mO!%t'W!te$Im!%t'C6O!u=-!%t',!tM$!-_M+6AO4QIl!$Le$6PO!%s}/6PO1!-}b;!y>6S!y><S!y>F!=CY'SInp+06K!-~2-!s9,!{9%=T!s9,SIoQInO!%tV-6KQIn!sS+Io!sP%!$Yc$!{M<T!u5<T!u5FT!{M/LO!-~Cx!s%%!-RU9@X!-_w7!$yP05!s64!2Am%!$PSO!%6Og!%5PQHU!%8-+?zQ?}O!-Qz^!s+$\!vx3!#74+f!-H'$3QAE!#6D+!$P[$QEJ!#:?&!s++!$PC=!%4e:3!1yT$!#8D8^!#8D%3@p+06Z!#869]!sL&2kp+044!$PH~!$PH;IffiO6QIYf9!-r,$I[QI]g02dH!#>J&!#EB%p+01Vf0O6QI\f5!%V{K2B!%V{2!s\$!%dH5CO!#v=$!&29$d!%5I'F!#Kz3BO3e!-4k%vO4!s$5f3O4i3S3HmrpB213Si3T3HC!s3%Ti3U3H0!s3%Ui3V4Hws!$k5$Vi3W4Hfl!s4%W!s+$S!$MXBi3X3Hp!sY%X!sSEY4Hro!sT%Y!sT+!/Lv:3Z4Hs!sT&Z!sTE[4Hfr!+I4$[!sTC!sL$T!sLHU!tHE\3Hk!tu%\!sSE]3Hw!sS%]!tNHH!sLC!$RCN!s+$2O:!&?c+GdQ1QQ=Rg02e]!&?3=N!&?3%G`!&>|%G!5Om1QGe!-0B%3Qp+01Lf0fiO7i3^2E!uf%^!-0Y$:!&Ad'!&=U,y!&EN@MO!&EN/!'aj<!sD$!&ATG!'ap/5!|h$9O2SIp!&ATOZ!sq%!&>Z-!79m$5TO3QIp!&ATE!&<5+Yp+05Vp+05X!&ENDi!vl,Q:!$4U%!%AT~!%ATT!&3wPH!%@@'!35m'!,GJ&?PQC!3\o0SIq!sf&!s/0!35^O@Z!&1{1!&3U0!#?P/9QAZO4f1Q!&3;%!sL;!&2\0!s+-!2HR$!t;-!s2,2QH0!%:QH!%0oE1NQ!%4v$SIr!%3:9!%#+O!tA@!%:x%eQ@]!&3lp!u2%@c!%,{`!%=a:^!%2VC!&1/-!&3B}!,B|%b!%5s,pO1!#W9$sQ!3Yw7!%6y`3!y0%t!%,h0IuO6SIv!%6yaIsQ!3\mk@cQ!3\mN!%6yPIu!&4^?Iv!&4^`!x`A!yr$It!uO'!33Pz!359-4PO2SIw!tA+u!uQ~!wz-!&67/!x#Q!{4A4!z|2x!sVG!uv+!#5`[Ix!#5',F6!%4x~!%4x2!%4`CB!33kR!s%$H9Q!&8I':!&8I&H7f<O2QH:QH;Q!&75-A!#WI$A0fB!#x[&H=fD!s0&>!,1m$hQH6fHO2QH?QH@fL!#Px1!s+e!&6Jy!s+$qf0Q3;!%09,!%k|&;>p!&1X=!-}1$!&1W[M!y4$!#RV~!#RV3pB213Q!#Gh%^f0O1!#J\'1021100!#K2$i3_4Hk13!sV$_i3`4Efd!s4%`i3a3Es!#e[$ai3b3E!3;k$3b!#KV11!#Lq4c3_H7!sS$c!sSEd3_H!-_I$d!#Lx1!sS6e3_H5!sS$e!sSEf3_H!,+#$f!sSEg3_H!uW%g!sSEh3_H!v|%h!sSC!s+$s!sLG3`!srHu!sLHv!sL?2!u;$i3Hm!x[%ii3j3HC!s3%ji3k3H0!s3%k!'$^=X!#Nr+fW!#No;fW!'$^DX!#Ni-4_p!/O3$SIy!'^ZOffX!&zZ/!7I@$4`O3QIy!'jwEg!sk$p+04ep!'zl&d!#NfC!#Rp$ii3l4Hsc!yX%l!{\C!sL$Q!y~Em3Ha!sy%m!sSEn3H!&j`%n!z,Hj!sLHk!tGEo3Hk!tG%o!sSEp3Hw!sS%p!sSEq3Ho!sS%q!sSEr3mo!&gp$ri3s2s!s2%s!%+Z$3R!sM$!#]'%i3t1p!,3n$3t!sr%12713Ii3u1a!sV$u!#Y;-CJQCP!-ak$i3v2Nl!sI$v!-kt?B!-jt+!s+${p!-mc'!-nG&!uJ'1!~$?~!sLG30!sLH1!sLH2!sLH3!sLH4!sLH5!sL?213u!s+$!-q9-d!s+$!}3%8!y2+!|}:!sFC!sl$f!sLHg!sLH!#8dm!#8>j!v`$C!#_l?2mO!%77]2n!$-o%2o!&u=8SIz!#8d'!#89$2h!#uG8Q=N!#uE7!s>&!#kY=!sH$O3SI{O2SI|O2!t4$O2SI}O!%Oh$g02f=SI~!#9H:!#:<3!/1JH!tG%1Q!t6$!/1L5I{!sA&!/1MI!sv%2QI|!/1N$2iQ1=QI}O3O3Q=!4Xh&J0Q!$0;&4O7g02gH!uN<!12WKJ0!12WB!v\N!,Di02k!x_:1!5q+&H!70vDo!y|&!&Vy1J1!yJ9J!6=FCJ1!#{e,2kO2SJ2O2SJ3O2O4O7!#?eH32!4Yy-J!'5M$2lO3QJ3!#?c/1!4Yy?9!sP1!#@5430!us$p!'2T%!5z?$!'wiBSJ4O5SJ5eQJ5e!~b,Iz!uRF!$'a$2o!uG&p!6,7'O:QJ4!#A7&!/%C%!#8<G;!#5$F3<!sLH=!sLH>!sLH?!sLH@!sLHA!sLHB!#7\@!#;>%Di3w3HDW!s3$wi3x3Hag!sf$xi3y3O!>xh$3y!#:9Bi3z3O!>yC$3z!sSE{3O!>yv$3{!uCCi3|3O!{&%3|!sSE}3O!zX%3!#A9Ci3~3O!{3%3~!t$D403O1!zI$40!sSE13O18!sS$1!sSE23O17!sS$2!sSE33O16!sS$3!sSE43O1!x0$44!sSE53O!,ju$45!sSE63O!,kY$46!sSE73O!,l=$47!sSE83O!,ly$48!sSE93O!,m]$49!sSE:2O!x/%:!sRE;2O!x-%!#3XCi4<2O!x,%!#3^Ci4=2!#JS$4!#3dCi4>2O!x'%!#3jCi4?2!,\7$4!#3pCi4@!0&Y%4!#3vCi4A!+IL%4!#3|Ci4B2!$,2$4!#4&=i4C4Hok'pB214Ci4D3Hsw!s[$Di4E3Hfd!s3$E!sh+!#3J:4F3H!$,T$4F!sSEG2Hz!sR$G!sREH4Hout!sT$H!sTEI4Hmsg!sT$I!vAEJ3Hf!u'%J!sSEK3Hok!sS$K!sSEL2Hm!sR$L!sR?2!#IK&K!s+$L!s+$!?2~%!s+$!,vP$O!s+$P!s+$Q!s+$!#RB$!?2XGi4M2IHpB014!t$%9f0!,dC%9o").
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
