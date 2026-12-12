(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWError — gz_error on the instance (gzio model side, D; for both halves)

    [GzOps.gz_error g err msg] frees the handle's old message (none is ever kept with Z_MEM_ERROR: [msg_ok]),
    sets [err] (clearing x.have unless Z_OK / Z_BUF_ERROR), and for a message other than Z_MEM_ERROR's allocates
    "path: msg", turning the error into Z_MEM_ERROR if that allocation fails.  [mw_gz_error]: over
    [GzM.MOwn.own_g] of the handle's blocks ([GzM.MHandle.hblk]), the result is [gz_error_res g err msg q] for the
    allocation's outcome [q], and [own_g] holds of its blocks: the old message's block is gone, the new one's
    owned.  Nothing reaches [unr]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState ITree Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzMW Require Import MWFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MWError () := KReplay.lz_vm "##O6I99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit2Gz6GzDefs4gzst00C!st_6GzInst4GzSt4gptrI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes6option!sH>4li!t|d!ur,5g_msg!t;=prod00C:!t;^4GzMW7MWError5!s+$8ger_keep!tG=bool00C56Stdlib6ZArith6BinInt1Z3eqb!uyj;Z_MEM_ERROR!syj7set_err!suomsgK!yLC2!sHD1K!xYA1C!sF;3app!sC=snd!ucj6g_pathK!{fA!u`-!|n6!sD>8positive!sKI1!sKG3!t{B!vs>or!{,k4Z_OK!{ymBUF!{y%!uR25Logic3and01I!sA72eq!#4Lk6g_selfI!tQ<!t7lx_next!stj3g_x!#7Fjx_pos!w/9or!uvohave!|c@1!xCmmode!{]kg_f!#4%msize!stmwant!#@3i5gzbuf!x_l4g_in!zbkg_ou!|Jk8g_direct!tkmhow!ssj7g_star!tjneof!z,mpast!u`mlevel!suj:g_strategy!tomreset!~Ynkip!stneek!~Yj6gzstrm!#<DotrmK!#=T:1K!#9e:1!#J#r<gz_error_res".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** A block in the middle of a handle's list, moved to the front. *)
Lemma mw_perm_mid : forall {A} (a s pth : A) (B Zs Y : list A),
  Permutation ((s :: B ++ pth :: a :: Zs) ++ Y) (a :: (s :: B ++ pth :: Zs) ++ Y).
Proof.
  intros A a s pth B Zs Y. cbn [app]. apply Permutation_sym.
  eapply perm_trans; [apply perm_swap|]. apply perm_skip. rewrite <- !app_assoc. cbn [app].
  change (pth :: a :: Zs ++ Y) with ([pth] ++ a :: Zs ++ Y). rewrite app_assoc.
  change (pth :: Zs ++ Y) with ([pth] ++ Zs ++ Y). rewrite app_assoc. apply Permutation_middle.
Qed.

Section Error.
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

Local Notation gops :=
  (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation hblk := (hblk dblocks iblocks).

(** gz_error's result, given what the message's allocation returned. *)
Definition gz_error_res (g : G) (err : Z) (msg : option (list Z)) (q : option gptr) : G :=
  let g1 := match g_msg g with Some _ => set_msg None g | None => g end in
  (* 1.4 (O5): a fatal error no longer clears x.have *)
  let g3 := set_err err g1 in
  match msg with
  | None => g3
  | Some m =>
      if err =? Z_MEM_ERROR then g3
      else match q with
           | None => set_err Z_MEM_ERROR g3
           | Some p => set_msg (Some (p, snd (g_path g3) ++ [58; 32] ++ m)) g3
           end
  end.

Lemma hblk_set_err : forall (g : G) e, hblk (Some (set_err e g)) = hblk (Some g).
Proof. intros g e. apply hblk_same. repeat split. Qed.

Lemma hblk_set_have : forall (g : G) v, hblk (Some (set_have v g)) = hblk (Some g).
Proof. intros g v. apply hblk_same. repeat split. Qed.

(** The message's block, moved to the front of the handle's. *)
Lemma hblk_msg_perm : forall (g : G) (p : gptr) (bs : list Z) (Y : list bptr),
  g_msg g = Some (p, bs) ->
  Permutation (hblk (Some g) ++ Y) (fst p :: hblk (Some (set_msg None g)) ++ Y).
Proof.
  intros g p bs Y E. rewrite !hblk_eq. cbn [g_msg set_msg g_self g_size g_in g_out g_path g_strm].
  rewrite E. cbn [option_map oblk app]. apply mw_perm_mid.
Qed.

Lemma mw_gz_error : forall (Y : list bptr) (g : G) (err : Z) (msg : option (list Z)) (R : GSt -> Prop),
  ghost_only R -> msg_ok g ->
  mspec (fun s mo => own_g (hblk (Some g) ++ Y) s mo /\ R s) (gz_error gops g err msg)
        (fun g' s mo => ((exists q, g' = gz_error_res g err msg q) /\ own_g (hblk (Some g') ++ Y) s mo) /\ R s).
Proof.
  intros Y g err msg R HR Hmsg. unfold gz_error. cbn [gbind gret gzops gfree gmalloc].
  set (g1 := match g_msg g with Some _ => set_msg None g | None => g end).
  eapply mspec_bind with (Q1 := fun g1' s mo => g1' = g1 /\ own_g (hblk (Some g1) ++ Y) s mo /\ R s).
  { unfold g1. destruct (g_msg g) as [[p bs]|] eqn:Em.
    - assert (Hne : g_err g <> Z_MEM_ERROR) by (intros E; rewrite (Hmsg E) in Em; discriminate).
      replace (negb (g_err g =? Z_MEM_ERROR)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hne).
      eapply mspec_bind.
      { eapply mspec_pre; [apply (g_free_spec_R (hblk (Some (set_msg None g)) ++ Y) p R HR)|].
        intros s mo [Ho Hr]. split; [eapply own_g_perm; [apply (hblk_msg_perm g p bs Y Em) | exact Ho] | exact Hr]. }
      intros u. apply mspec_ret. intros s mo [Ho Hr]. split; [reflexivity | split; [exact Ho | exact Hr]].
    - apply mspec_ret. intros s mo [Ho Hr]. split; [reflexivity | split; [exact Ho | exact Hr]]. }
  intros g1' . apply mspec_pointwise. intros s1 mo1 [-> [Ho1 Hr1]]. fold g1.
  set (g3 := set_err err g1).
  assert (Hb3 : hblk (Some g3) = hblk (Some g1)).
  { unfold g3. rewrite hblk_set_err. reflexivity. }
  destruct msg as [m|].
  2:{ apply mspec_ret. intros s mo [-> ->]. split; [|exact Hr1]. split; [exists None; reflexivity|]. rewrite Hb3.
      exact Ho1. }
  destruct (Z.eqb_spec err Z_MEM_ERROR) as [Em|Nm].
  { apply mspec_ret. intros s mo [-> ->]. split; [|exact Hr1].
    split; [exists None; unfold gz_error_res; rewrite (proj2 (Z.eqb_eq _ _) Em); reflexivity|]. rewrite Hb3.
    exact Ho1. }
  eapply mspec_bind.
  { eapply mspec_pre; [apply (g_malloc_spec_R (hblk (Some g3) ++ Y)
                                (zlen (snd (g_path g3)) + zlen m + 3) R HR); unfold zlen; lia|].
    intros s mo [-> ->]. rewrite Hb3. split; [exact Ho1 | exact Hr1]. }
  intros [q|]; apply mspec_ret.
  - intros s mo [[Ho _] Hr]. split; [|exact Hr]. split.
    + exists (Some q). unfold gz_error_res. replace (err =? Z_MEM_ERROR) with false
        by (symmetry; apply Z.eqb_neq; exact Nm). reflexivity.
    + eapply own_g_perm; [| exact Ho].
      assert (Eg3 : g_msg g3 = None).
      { unfold g3, g1. destruct (g_msg g) eqn:E; cbn; first [reflexivity | exact E]. }
      rewrite !hblk_eq. cbn [g_msg set_msg g_self g_size g_in g_out g_path g_strm]. rewrite Eg3.
      cbn [option_map oblk app fst]. apply Permutation_sym, mw_perm_mid.
  - intros s mo [Ho Hr]. split; [|exact Hr]. split.
    + exists None. unfold gz_error_res. replace (err =? Z_MEM_ERROR) with false
        by (symmetry; apply Z.eqb_neq; exact Nm). reflexivity.
    + rewrite hblk_set_err. exact Ho.
Qed.

(** What gz_error keeps: every field but [err], [msg] and x.have (cleared or kept). *)
Definition ger_keep (g g' : G) : Prop :=
  g_self g' = g_self g /\ x_next (g_x g') = x_next (g_x g) /\ x_pos (g_x g') = x_pos (g_x g)
  /\ (x_have (g_x g') = x_have (g_x g) \/ x_have (g_x g') = 0)
  /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g /\ g_size g' = g_size g
  /\ g_want g' = g_want g /\ g_in g' = g_in g /\ g_out g' = g_out g
  /\ g_direct g' = g_direct g /\ g_how g' = g_how g /\ g_start g' = g_start g /\ g_eof g' = g_eof g
  /\ g_past g' = g_past g /\ g_level g' = g_level g /\ g_strategy g' = g_strategy g /\ g_reset g' = g_reset g
  /\ g_skip g' = g_skip g /\ g_seek g' = g_seek g /\ g_strm g' = g_strm g.

Lemma ger_keep_res : forall (g : G) err msg q, ger_keep g (gz_error_res g err msg q).
Proof.
  ltac2:(KReplay.run1z (kr_t_MWError ()) [] "#%bYp%1p%2p%3p%4p%5p%6p%7p'2g0000g001>S10p,2DSp,2ISO3S11g002LS12g002jS13g003LS14Q12O1O1Q13Q10O1g003lQ!sd/f3O4Q!sV$59S15Q10Q!s\'2S16!sa&6g005YS17f5!s6$!sH%Q11f3g0072S18Q!tS$7RS19f5g007oS1:O2g009BS1;!tC1!sl%6Q11f1g00:QS1<!sH0g00;`Q16O1S1=f7O5S1>f6i201xi211pn10112000021012100O5S1?!u^%!tf$Q!sx5<BS1@!uC%<dS1A!uc-f0g00=DS1BQ!vc$=aS1C!sF-g00>>S1D!sy0Q!uM36!uM,2!tN3Q1=f8O5S1Ef7!u49FO4O3Q!tP'?LS1G!s1&lS1Hg00@JS1Ig00@oS1JQ1IQ1JQ1Jg00ATS1KO1!s$,Q!sa$Q1H!sL$!s%/!sM0g00B9!x[%3O3S1Lf1O3S1MO3O4O2Q1FO5!uZ3Q1:Q1?O5i221q!u>%2!u>$1!u>$n010!s#$20001!v?44!v?,0!v?76O5f5!v<7i233msgi241m!sF%3!tD'400O2f0!s}$!z~/Q17f7!zl25Q!zg$Q19f7Q1:O2!tp47Q1EO5S1N!ya,5!tx5@!t<$!yW1!x$%Q!yM0Q!yHC8!u|79O5O5S1O!x~%!wT+O!wT:NO5!wOT6Q1>!s]'!vh5!{]/BYS1PQ19f9g00C6S1QO2!s5'DBS1RO2O2!vu$8Q17f<!w82:!w8,<!w8$S1!u|5<!u|7=!u|%T!wO,:!wO~=!tQ7>!tQ%UO4S1V!wR0U!wR:T!wRES1W!tL4;!tL7<!tL%X!wl;!w--!w>50Q1WQ!sb:9!sO,S!x$,?!wp%f0!tl4>!tl7?!tl%Y!we,<!we~?!tQ7@!tQ%ZO4S1[!#69&Q1Lf3O3S1\!wr'ZO5S1]!wu8YO5S1^!wxC!w5+0!vF&YO2f;Q10g00EUS1_g00F0S1`!s9%FJS1a!u51@O4S1bQ1bO3g00GXS1cQ1`!#8+$H3S1dg00IAS1e!s]6fO1S1gQ1gO3S1hQ!s`-JLS1iQ!sG%jQ1jO3S1kQ1cg00KYS1l!sO+L3S1m!sO&nQ1nO3S1o!sD%Q1ng00MAS1pO3S1qO2S1r!t3/M_S1s!te6tQ1tO3S1u!sS/NmS1v!sS6wQ1wO3S1x!sS'6!x`3!sN%yQ1yO3S1z!s{/P9S1{!sS6|Q1|O3S1}!sS/QGS1~!sS520Q20O3S21!sS%g00RUS22!#AL&SdS23!s]64Q24O3S25!t2&!sX,U0S26!sX67Q27O3S28!td/V=S29!sS6:Q2:O3S2;!sS/WMS2<!sS6=Q2=O3S2>!sS/XZS2?!sS6@Q2@O3S2A!sS/YiS2B!sS6CQ2CO3S2D!sS/[6S2E!sS6FQ2FO3S2G!sS/\DS2H!sS6IQ2IO3S2J!sS/]SS2K!sS6LQ2LO3S2M!sS/^eS2N!sS6OQ2OO3S2P!sS/`4S2Q!sS6RQ2RO3S2S!sS/aBS2T!sS6UQ2UO3S2V!y>%bP!sG,O2S2Wg00c`S2X!sa6YQ2YO3S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2g00dnS2nQ10Q1bO2Q1_Q1hQ2mQ2n!~5$g!s:&kQ2l!s:'j!s:&rQ2kg00eHS2oQ1oQ1q!sH'nO2O3!sJ$uQ2j!s<'t!s^&xQ2i!s:'w!s:&zQ2h!s:$6Q1y!s:&}Q2g!sN'|!s:%21Q2f!s:&20!s:&5Q2eQ2n!|d'Q24!s?&8Q2d!s?07!s?&;Q2c!sl':!s:&>Q2b!s:'=!s:&AQ2a!s:'@!s:&DQ2`!s:'C!s:&GQ2_!s:'F!s:&JQ2^!s:'I!s:&MQ2]!s:'L!s:&PQ2\!s:'O!s:&SQ2[!s:'R!s:&VQ2Z!s:'UO2!uN$WQ2YO2O4!s$KS2p!zy'0Q!#9T1Q1ZO4Q1bO3!{D+Q1dQ!#9C1!sL$S2qO1Q1g!sQ0iQ!s<%j!s<&!#9-%Q1m!s?$S2rQ1nO3!s<&2rQ1pO3O2!sh-s!t^7t!t30v!sI7w!sI,6Q1[Q1y!sZ0{!sZ7|!sI0~!sI620!sI+!yV+3!sN74!sN56!sN77!tA/!#7n1!sI&:!sI0<!sI7=!sI0?!sI7@!sI0B!sI7C!sI0E!sI7F!sI0H!sI7I!sI0K!sI7L!sI0N!sI7O!sI0Q!sI7R!sI0T!sI7UO!yq$2WQ!#6Q1!sF&YO3O2!s$KeQ17f@Q1ZO2epB0122f0O1Q1_!tQ$!|I4f>O4S2sQ2s!yl0!|K4!sN%tO1S2uQ2uO3S2v!sV-iQ!sB%wQ2wO3S2!#@u$!|V/!sE$yQ2yO3S2z!v-'y!|Y$S2{O2S2|!sw-s!tL6}Q2}O3S2~!sN-v!sN530Q30O3S3!#@x%!#BJ6!sN$2Q32O3S3!}$=!sN%4Q34O3S35!sN-~!sN66Q36O3S37!sN&!}2:!sS%8Q38O3S39!sS36!sS6:Q3:O3S3!#A\+!}<3!sN%<Q3<O3S3=!sN-<!sN6>Q3>O3S3?!sN-?!sN6@Q3@O3S3!#Az+!}K3!sN%BQ3BO3S3C!sN-E!sN6DQ3DO3S3E!sN-H!sN6FQ3FO3S3!#B@+!}Z3!sN%HQ3HO3S3I!sN-N!sN6JQ3JO3S3K!sN-Q!sN6LQ3LO3S3!#B^+!}i3!sN%NQ3NO3S3OQ!}n8!sK%PQ3PO3S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3d!#<?$10Q2s!#<^%vQ3d!#<^&u!s:&xQ3!#>v'!#@H%2|Q3bQ2oQ2zQ2{!sC'y!#A7&2~Q3!#?%'}!sY%31Q3!#?%&3!#@S%33Q3!#?%$6Q32!s:&5Q3!#?%&3!#@b%37Q3!#?%&36!s:&9Q3\Q!#@v,38!s?&;Q3[!s?0!#@{%3=Q3!#?3&3<!s:&?Q3Y!s:'>!s:&AQ3X!s:'!#A7%3CQ3W!s:'B!s:&EQ3V!s:'D!s:&GQ3U!s:'!#AK%3IQ3T!s:'H!s:&KQ3S!s:'J!s:&MQ3R!s:'!#A_%3OQ3Q!s:'N!#A7'3P!#A7O3e!zT'!#A75UO4!#7jC!sL$S3fO1Q2u!sQ0iQ!s<%!#?u&!#7_,3fO1S3gQ2yO!#A7&3g!#A7D!t^$}!t30v!sI63!#@8+16Q1VQ32O!#75<!sZ&4!sI0~!sI76!sI+!#A7;!sN$8!sN56!sN7!#@l09!sI7<!sI0<!sI7>!sI0?!sI7!#A7@!sI$B!sI0E!sI7D!sI0H!sI7!#AZ0K!sI7H!sI0N!sI7J!sI0Q!sI7!#A}0T!sI7NO!#A7;!sF$P!#A7S>Q1UO2eS3hi251oi261g!#]{$5!#]{&601!#]i/!#`S&0Q1]Q!#^Q6!#^1%Q!#KO?]!#KOG]O4S3i!#KO6!s<%!#KO53iO1S3j!#KO-3j!}>E]!#KOD]!#KO4D!sI7!#Ka@]!#KaD]!#KaI]!#KaI]!#KaD]!#KaD]!#KaD]!#KaD]!#KaD]!#KaD]!#KaD]!#KaD]!#KaD]!#KaD]!#KaA]!#Ka[]!#Ka0!#:v?!#i%5UO5S3k!#;6F3kO4S3l!#;67l!#;6:lO1S3m!#;6/m!|vD!t^%!#;6?!sI$!#;61D!sI7!#;H?!sI%!#;H?!sI%!#;HD!sN%!#;HD!sN%!#;H?!sI%!#;H?!sI%!#;H?!sI%!|v@!sI%!#;H?!sI%!#;H?!sI%!#;H?!sI%!#;H?!sI%!#;H?!sI%!#;H?!sI%!#;H<!sF%!#;HV3kO2e!#;;&1!#;;'i271bn0112701020101pB2127!}I$4!#V+$9f:!#~\%!#us&=Q1TO2S3n!#rh'3nf9!s-$h!#VfF<O4S3oQ3o!zy0!#Vf4!sN$pO1S3qQ3qO3S3!#qC+!}o$!sB$sQ3sO3S3t!sB$!}u/!sE$uQ3uO3S3v!s?&3u!#Vf$3wO2S3x!sw-s!tL6yQ3yO3S3!#q:+!#Vf3!sN${Q3{O3S3!#W^'!#Vf4!sN$}Q3}O3S3!#W^-{!sN540Q40O3S41!sN-~!sN62Q42O3S4!~?B!sS%4Q44O3S4!#qv1!#Vf3!sS$6Q46O3S47!zn-9!sN68Q48O3S49!sN-<!sN6:Q4:O3S4!#W^-?!sN6<Q4<O3S4!#W^-B!sN6>Q4>O3S4!#W^-E!sN6@Q4@O3S4!#W^-H!sN6BQ4BO3S4!#W^-K!sN6DQ4DO3S4!#W^-N!sN6FQ4FO3S4!#W^-Q!sN6HQ4HO3S4!#W^-T!sN6JQ4JO3S4KQ!#Vf8!sK$LQ4LO3S4MO2S4NO2S4OO2S4PO2S4QO2S4RO2S4SO2S4TO2S4UO2S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`!#Vf'3o!#R5%rQ4!#Uc'q!s:&tQ4!#mf&3!#W6%3xQ4^Q2oQ3vQ3w!sC'u!#Vf&3zQ4!#Un'!#pO%3|Q4!#mq&3{!s:&~Q4!#mq$6Q3!#W6%41Q4!#Ud&4!#W6%43Q4!#Ud&4!#W6%45Q4XQ!#VM,4!#W;%47Q4W!s?0!#W@%49Q4!#Un&4!#W;%4;Q4!#Un&4!#W6%4=Q4!#Un&4!#W6%4?Q4!#Un&4!#W6%4AQ4!#Un&4!#W6%4CQ4!#Un&4!#W6%4EQ4P!s:'!#W6%4GQ4O!s:'!#W6%4IQ4N!s:'!#W6%4KQ4M!s:'J!#Vf'4L!#VfN!zQ'!#Bk5XO4!#7gC!sL$S4aO1Q3q!sQ0iQ!s<%!#C<&!#7\,4aO1S4bQ3uO!#BS&4b!#LKD!t^$!#K]0v!sI7{!sI,!#LK5!sI$!#CA0{!sI640!sI0~!sI7!#CA+!#LK;!sN$!#LKE!sN$6!#>x/9!sI78!sI0<!sI7!#CA0?!sI7!#CA0B!sI7!#CA0E!sI7!#CA0H!sI7!#CA0K!sI7!#CA0N!sI7!#CA0Q!sI7!#CA0T!sI7JO!#LK;!sF$L!#BSS<Q1X!#BS,!#Vh+S4cQ4c!#BT%0!#BT-i281l!#C+1801S4dQ4d!#C,6i292bspB0129!s+$1f1f0O2n2001121010121126128i2:2p0!sL$:!#B}$PQ19f3Q!$?j&3Q!$?e26!$;M14!$?e+6!$?e$4e!$AC4f7O5S4f!#Y<+4!$:i}7f8O5S4gO4S4hO!$?;,4g!$?;84f!$?;E4i!t745f6O5S4j!$>~G!vW30Q4iQ!sb:!sO,4e!wA,9!$>~;8f9O5S4k!v~,6!v~~9f:O5S4lO4S4mO3Q!$>G'4lO5S4n!w%8kO5S4o!$>GP9Q4kO2f!$K:$!#JW::O4S4pQ4p!#6}/!#JW4!sN$qO1S4rQ4rO3S4s!sV-iQ!sB%tQ4tO3S4!$<c$!#9y-!sE$vQ4vO3S4w!s?&4v!#JW$4xO2S4y!sw-s!tL6zQ4zO3S4{!sN-v!sN6|Q4|O3S4!$<f'!#JW4!sN$~Q4~O3S50!sv-{!sN551Q51O3S5!#;r-~!sN63Q53O3S5!#=z&!#JW:!sS$5Q55O3S56!sS36!sS67Q57O3S5!$=J+!#JW3!sN$9Q59O3S5:!sN-<!sN6;Q5;O3S5<!sN-?!sN6=Q5=O3S5!$=h+!#JW3!sN$?Q5?O3S5@!sN-E!sN6AQ5AO3S5B!sN-H!sN6CQ5CO3S5!$>-+!#JW3!sN$EQ5EO3S5F!sN-N!sN6GQ5GO3S5H!sN-Q!sN6IQ5IO3S5!$>L+!#JW3!sN$KQ5KO3S5LQ!#JW8!sK$MQ5MO3S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5TO2S5UO2S5VO2S5WO2S5XO2S5YO2S5ZO2S5[O2S5\O2S5]O2S5^O2S5_O2S5`O2S5a!#JW'4p!#E~%sQ5!#yP&4r!s:&uQ5!#Jk&4!$;u%4yQ5_Q2oQ4wQ4x!sC'v!#JW&4{Q5!#y[&4z!sY&}Q5!#Jk&4!$<$%50Q5!#Jk$6Q4~!s:&2Q5!$9^&51!s:&4Q5!#Jk&53!s:&6Q5YQ!#J>,55!s?&8Q5!#Jp/5!$<P%5:Q5!#y[&59!s:&<Q5!#Jk&5;!s:&>Q5!#Jk&5!$<d%5@Q5!#Jk&5?!s:&BQ5!#Jk&5A!s:&DQ5!#Jk&5!$<x%5FQ5!#Jk&5E!s:&HQ5!#Jk&5G!s:&JQ5!#Jk&5!$=4%5LQ5!#Jk&5K!#JW'5M!#z?O5b!zT'!#JZ44lO4!#7jC!sL$S5cO1Q4r!sQ0iQ!s<%!#o0&!#7_,5cO1S5dQ4vO!#JZ&5d!#JZC!t^%z!t30v!sI7!#o9,6Q4mQ4~!sZ0{!sZ651!sI0~!sI73!sI+!#JH:!sN%5!sN56!sN7!#om?!sI%9!sI0<!sI7;!sI0?!sI7!#p80B!sI7?!sI0E!sI7A!sI0H!sI7!#p[0K!sI7E!sI0N!sI7G!sI0Q!sI7!#p~0T!sI7KO!#JH:!sF%M!#JHS:Q4l!$<PI8O4S5eQ5e!yl0!#A74!sN$fO1S5gQ5gO3S5!$X:+!|P$!sB$iQ5iO3S5j!sB$!|V/!sE$kQ5kO3S5!s?'5k!#A7$5mO2S5n!sw-s!tL6oQ5oO3S5p!sN-v!sN6qQ5qO3S5!#fY'!#A74!sN$sQ5sO3S5t!sv-{!sN6uQ5uO3S5!$?9-~!sN6wQ5wO3S5!#g$&!#A7:!sS$yQ5yO3S5z!sS36!sS6{Q5{O3S5!$?j,!#A72!sN$}Q5}O3S5!#g2,!#A728O4S60Q60O3S6!#g2,!#A72!sN$2Q62O3S6!}K=!sN%4Q64O3S6!$?j,!#A72!sN$6Q66O3S6!#g$-H!sN68Q68O3S6!#g$-K!sN6:Q6:O3S6!#g$-N!sN6<Q6<O3S6!#g$-Q!sN6>Q6>O3S6!#g$-T!sN6@Q6@O3S6AQ!#A78!sK$BQ6BO3S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2S6OO2S6PO2S6QO2S6RO2S6SO2S6TO2S6UO2S6V!#A7'5e!#<^%hQ6!#>N'!$Vf%5jQ6!#>N'i!s:&nQ6TQ2oQ5lQ5!$W?&5k!#A7&5pQ6!#>Y'!#ek%5rQ6!#>Y'!#ek%5tQ6!#>Y$6Q5!#ek%5vQ6!#>Y'!$={%5xQ6!#>Y'!$={%5zQ6NQ!#@v-!#ey%5|Q6M!s?0!#e~%5~Q6L!sl'!#e~%61Q6K!s:&6!#e~%63Q6J!s:'!#e~%65Q6I!s:'!#ey%67Q6H!s:'!#et%69Q6G!s:'!#et%6;Q6F!s:'!#et%6=Q6E!s:'!#et%6?Q6D!s:'!#et%6AQ6C!s:'@!#A7'6B!#A7O6W!zT'!#A75gO4!#7jC!sL$S6XO1Q5!$282!s<%i!s<&!#7_,6XO1S6YQ5kO!#A7&6Y!#A7D!t^$!#fK0v!sI7!#fC,6Q4hQ5!$&T0{!sZ7!$&L0~!sI7!$37+!#A7;!sN$y!sN56!sN7{!#=\/9!sI7!#fb/!#A73gO4Q6!#fb/!#A73!sI$!$&}/!#A73!sI$!$&}/!#A73!sI$!#fX0H!sI7!#fX0K!sI7!#fX0N!sI7!#fX0Q!sI7!#fX0T!sI7@O!#A7;!sF$B!#A7S8Q4gO2eS6Z!$<F>9!$<F-4nQ!#\P6!#\0&!#KE?n!#KEGnO4S6[!#KE6!s<%!#KE56[O1S6\!#KE-6\!}4En!#KEDn!#KE3!#`G2!sI%!#KW@nO!#KWC!sI$!#KWE!sN$!#KWE!sN$!#KW@!sI$!#KW@!sI$!#KW@!sI$!#KW@!sI$!#KW@!sI$!#KW@!sI$!#KW@!sI$!#KW@!sI$!#KW@!sI$!#KW@!sI$!#KW=!sF$!#KWWn!#KW0!#:l>!#g$6gO5S6]O!#;+E6]O4S6^!#;+7^!#;+:^O1S6_!#;+/_!|vD!t^%!#;+?!sI%!#;+/!|v3!sI%!#;>?!sI%!#;>?!sI%!#;>D!sN%!#;>D!sN%!#;>?!sI%!#;>?!sI$!#;>@!sI%!#;>?!sI%!#;>?!sI%!#;>?!sI%!#;>?!sI%!#;>?!sI%!#;>?!sI%!#;>?!sI%!#;><!sF%!#;>V6]!$<F7!$<AD4!$<A17Q4fO2S6`!#pb'6`f!s-%Z!#VWF6O4S6aQ6a!zt0!#VW4!sN$bO1S6cQ6cO3S6d!sV-iQ!sB%eQ6eO3S6f!sB$!}p/!sE$gQ6gO3S6h!s?&6!$[K$S6iO2S6j!sw-s!tL6kQ6kO3S6l!sN-v!sN6mQ6mO3S6!#WO'!#VW4!sN$oQ6oO3S6!#WO-{!sN6qQ6qO3S6!$?&-~!sN6sQ6sO3S6!#WO&!#VW:!sS$uQ6uO3S6v!sS36!sS6wQ6wO3S6!$?[,!#VW2!sN$yQ6yO3S6!$?[,!#VW2!sN${Q6{O3S6!#WO-?!sN6}Q6}O3S6!#WO-B!sN570Q70O3S7!#WO-E!sN62Q72O3S7!~]=!sN%4Q74O3S7!#WO-K!sN66Q76O3S7!#WO-N!sN68Q78O3S7!#WO-Q!sN6:Q7:O3S7!#WO-T!sN6<Q7<O3S7=Q!#VW8!sK$>Q7>O3S7?O2S7@O2S7AO2S7BO2S7CO2S7DO2S7EO2S7FO2S7GO2S7HO2S7IO2S7JO2S7KO2S7LO2S7MO2S7NO2S7OO2S7PO2S7QO2S7R!#VW'6a!#Q~%dQ7!#UT&6c!s:&fQ7!#m/&6!#W#%6jQ7PQ2oQ6hQ6!%,h&6g!#VW&6lQ7!#U_&6k!sY&nQ7!#m:&6m!s:&pQ7!$9#$6Q6!#W#%6rQ7!#UU&6!#W#%6tQ7!#UU'!#W#%6vQ7JQ!#V>,6!#W+%6xQ7I!s?0!#W1%6zQ7!#U_'!#W+%6|Q7!#U_'!#W#%6~Q7!#U_'!#W#%71Q7!#U_&7!#W#%73Q7!#U_&7!#W#%75Q7!#U_&7!#W#%77Q7B!s:'!#W#%79Q7A!s:'!#W#%7;Q7@!s:'!#W#%7=Q7?!s:'<!#VW'7>!$<Ah4jO4!#7gC!sL$S7SO1Q6c!sQ0iQ!s<%!#C7&!#7\,7SO1S7TQ6gO!#BN&7T!#LFD!t^$k!t30v!sI7m!sI,!#LF5!sI$!#C<0{!sI7!$>_0~!sI7!#C<+!#LF;!sN$u!sN56!sN7w!#>s/9!sI7!$?8/!#LF3!sI$!#C<0?!sI7!#C<0B!sI67!#C<0E!sI7!#C<0H!sI7!#C<0K!sI7!#C<0N!sI7!#C<0Q!sI7!#C<0T!sI7<O!#LF;!sF$>!#BNS6Q4j!$<A87UQ7U!$<A6!$<<57VQ7V!#C$6!sR2!s>'5Q17f3g00ebf3f2f1f0O4!#Mu'!s+$3i2;3err!s3$;!s+$6o").
Qed.

(** Its error: the one asked for, or Z_MEM_ERROR; and it keeps no message with Z_MEM_ERROR. *)
Lemma ger_err : forall (g : G) err msg q,
  (g_err (gz_error_res g err msg q) = err \/ g_err (gz_error_res g err msg q) = Z_MEM_ERROR)
  /\ msg_ok (gz_error_res g err msg q).
Proof.
  intros g err msg q. unfold gz_error_res, msg_ok. cbv zeta.
  assert (M1 : g_msg (match g_msg g with Some _ => set_msg None g | None => g end) = None)
    by (destruct (g_msg g) eqn:E; [reflexivity | exact E]).
  remember (match g_msg g with Some _ => set_msg None g | None => g end) as g1 eqn:Eg1. clear Eg1.
  (* 1.4 (O5): no x.have step between the message-free handle and the error *)
  pose proof M1 as M2.
  destruct msg as [m|].
  - destruct (Z.eqb_spec err Z_MEM_ERROR) as [Em|Em].
    + cbn. split; [left; reflexivity | intros _; exact M2].
    + destruct q as [p|]; cbn.
      * split; [left; reflexivity | intros E; exfalso; exact (Em E)].
      * split; [right; reflexivity | intros _; exact M2].
  - cbn. split; [left; reflexivity | intros _; exact M2].
Qed.

End Error.
