(** * spec/zmodel/InfBackFast — inflateBack's fast trip against inflate's (g-residue,           ;        's BK_FUEL)

    InfBack's [fast_trip_bk] / [dolen_bk] / [dodist_bk] are InflateFast's [fast_trip] / [dolen] / [dodist]
    verbatim, renamed, except [cp1_bk], which reads a window byte from the live output buffer.  The bytes copied
    differ; nothing else does.  [fE f] is [f] with its output buffer erased; [SR] relates two trip answers whose
    records agree under [fE] (and whose modes / messages agree).  On the same [ffx] up to the window ([xwin]):
    - [fast_trip_rel]: [SR (fast_trip_bk x s f) (fast_trip (xwin x w) s g)] when [fE f = fE g];
    so InflateInvFastC's loop facts about inflate's fast loop (in / bits / hold, the mode) hold of inflateBack's. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms InfBack.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InfBackFast () := KReplay.lz_vm "##}OI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffx00C!t%k6ZIface3arr!t}l<!t}&State=i!s3%_state00!vs,7Numbers7BinNums1Z00!vQ{s!vQn;InfBackFast2SR!s~l7!s~&9dodist_bkC!v+w6!t,%!v,x4xwin!u+x7fset_ob!}'25Logic6eq_sym!xPyfE!s~x5fE_obK!#3i?1!ud88eq_ind_r!w/x5x_begC!~jx9code_bits!u1yfdrop!u1y7!u1$op!#8b;4bool!#4oy5fstep!#9h=4negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4landK!#7;>2!sD=8positive!sKI3!t6@1!y'x9fset_!#5Ho!y/08!y/$val!uwG1!wj=ltb!#8=xf!}#~fpull!#?rr6wrap32!vI=add!vI{!#;`s!t&-hol!u-y5zmask!vN=su!yqy5f_out!#4C<and!tGy7x_whave!wpyx_saneK!#7o}2!v4y!#AY$!#;Gy3BAD!#@<;6option!#7im!~j&QMSG_invalid!}S$ance_too_far_back!yw|next!#:0}from!yzx7fromptr!#<>y7x_wsiz!}2y4f!z~o!#4Z1le!#Kax8!x>$!t+o!#Op&:copy_op_bk!yA~tr!#4?m!u1'>!u1$while3!u5{!#6L%1!u3t<!u3$tail!#T3n!t+';!t+$do3!t'o!#Ks5a!#Fpy;is_distcode!#8>rI!#8>7!t8p!{g0!|o&!t'x;!{i-!#9?x!ze+!#5-x!zf'K!#W+62ex01I!s@9q00!sZ:q!sZ<x!#`0y9!#Ln$_ob!t,x8fpull_ob!uM83and!#cy-!#Am9!vL9!sc$1!u+x!#9O'ex!w;{dist!w;}_ou!t+|<!#B~'!t0{;!#>p&!t/{7f_op!wD~!u1~:!#L4%!t-{!#@#/!{ez!#>~,!t0z!#?&+!t/z8fdr!wK}9!#X\$!}x~!#a&%!|o|xw_sane!wByxw!#Q5u!t+0!#Y4s!t+0!#P-s!t+'6xw_beg!#pD@2".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** the record with its output buffer erased; the frame with its window replaced *)
Definition fE (f : ffs) : ffs := fset_ob f (arr_make 0 0).
Definition xwin (x : ffx) (w : arr) : ffx :=
  mkFX (x_input x) (x_last x) (x_beg x) (x_end x) (x_wsize x) (x_whave x) (x_wnext x) w (x_lmask x) (x_dmask x)
       (x_sane x).

Definition SR (a b : fstep) : Prop :=
  match a, b with
  | FCont f1, FCont f2 => fE f1 = fE f2
  | FBreak f1 m1 g1, FBreak f2 m2 g2 => fE f1 = fE f2 /\ m1 = m2 /\ g1 = g2
  | _, _ => False
  end.

(** InflateIeqFast's [loopZ_lock2], word for word (that file pulls in the whole inflate equivalence) *)
Lemma loopZ_lock2b : forall {A} (R : A -> A -> Prop) (step1 step2 : A -> bool * A) n a1 a2,
  R a1 a2 ->
  (forall a1 a2, R a1 a2 -> fst (step1 a1) = fst (step2 a2) /\ R (snd (step1 a1)) (snd (step2 a2))) ->
  R (loopZ n step1 a1) (loopZ n step2 a2).
Proof.
  intros A R step1 step2 n. enough (G : forall k a1 a2, R a1 a2 ->
    (forall a1 a2, R a1 a2 -> fst (step1 a1) = fst (step2 a2) /\ R (snd (step1 a1)) (snd (step2 a2))) ->
    R (loopZ (Z.of_nat k) step1 a1) (loopZ (Z.of_nat k) step2 a2)).
  { intros a1 a2 H HS. destruct (Z.le_gt_cases n 0).
    - rewrite !loopZ_le0 by lia. exact H.
    - rewrite <- (Z2Nat.id n) by lia. apply G; assumption. }
  induction k as [|k IH]; intros a1 a2 H HS.
  - rewrite !loopZ_le0 by lia. exact H.
  - rewrite !(loopZ_step (Z.of_nat (S k))) by lia. destruct (HS a1 a2 H) as [E HR].
    destruct (step1 a1) as [c1 b1]; destruct (step2 a2) as [c2 b2]. cbn [fst snd] in E, HR. subst c2.
    replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia.
    destruct c1; [apply IH; [exact HR | exact HS] | exact HR].
Qed.

(** two records equal up to the output buffer, as one *)
Ltac fE_split E :=
  lazymatch type of E with fE ?A = fE ?B =>
    destruct A as [?i ?o ?h ?b ?l ?d ?op ?fr ?ob1]; destruct B as [?i' ?o' ?h' ?b' ?l' ?d' ?op' ?fr' ?ob2];
    unfold fE, fset_ob in E; cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from] in E;
    injection E as <- <- <- <- <- <- <- <-
  end.

Lemma cp1_rel : forall x x' A B, fE A = fE B -> fE (cp1_bk x A) = fE (cp1 x' B).
Proof. intros x x' A B E. fE_split E. reflexivity. Qed.

Lemma copy_op_rel : forall x x' A B, fE A = fE B -> fE (copy_op_bk x A) = fE (copy_op x' B).
Proof.
  intros x x' A B E. pose proof E as E0. fE_split E. unfold copy_op_bk, copy_op. cbn [f_op].
  apply (loopZ_lock2b (fun a b => fE a = fE b)); [exact E0|].
  intros a1 a2 E1. fE_split E1. split; reflexivity.
Qed.

Lemma copy_while3_rel : forall x x' A B, fE A = fE B -> fE (copy_while3_bk x A) = fE (copy_while3 x' B).
Proof.
  intros x x' A B E. pose proof E as E0. fE_split E. unfold copy_while3_bk, copy_while3. cbn [f_len].
  apply (loopZ_lock2b (fun a b => fE a = fE b)); [exact E0|].
  intros a1 a2 E1. fE_split E1. cbn [f_len]. destruct (2 <? _); split; reflexivity.
Qed.

Lemma copy_do3_rel : forall x x' A B, fE A = fE B -> fE (copy_do3_bk x A) = fE (copy_do3 x' B).
Proof.
  intros x x' A B E. pose proof E as E0. fE_split E. unfold copy_do3_bk, copy_do3. cbn [f_len].
  apply (loopZ_lock2b (fun a b => fE a = fE b)); [exact E0|].
  intros a1 a2 E1. fE_split E1. split; reflexivity.
Qed.

Lemma copy_tail_rel : forall x x' A B, fE A = fE B -> fE (copy_tail_bk x A) = fE (copy_tail x' B).
Proof.
  intros x x' A B E. fE_split E. unfold copy_tail_bk, copy_tail. cbn [f_len].
  destruct (negb (_ =? 0)); [| reflexivity]. cbn. destruct (1 <? _); reflexivity.
Qed.

(** a record equal up to the output buffer is the record with a buffer put in *)
Lemma fE_ob : forall A ob, fE (fset_ob A ob) = fE A.
Proof. intros [] ob. reflexivity. Qed.
Lemma fE_eq_ob : forall B C, fE B = fE C -> C = fset_ob B (f_ob C).
Proof. intros B C E. fE_split E. reflexivity. Qed.

(** pushing a buffer out through the pure record steps (the inflate frame's window is never read there) *)
Lemma fset_in_ob : forall f ob v, fset_in (fset_ob f ob) v = fset_ob (fset_in f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_out_ob : forall f ob v, fset_out (fset_ob f ob) v = fset_ob (fset_out f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_hold_ob : forall f ob v, fset_hold (fset_ob f ob) v = fset_ob (fset_hold f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_bits_ob : forall f ob v, fset_bits (fset_ob f ob) v = fset_ob (fset_bits f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_len_ob : forall f ob v, fset_len (fset_ob f ob) v = fset_ob (fset_len f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_dist_ob : forall f ob v, fset_dist (fset_ob f ob) v = fset_ob (fset_dist f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_op_ob : forall f ob v, fset_op (fset_ob f ob) v = fset_ob (fset_op f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_from_ob : forall f ob v, fset_from (fset_ob f ob) v = fset_ob (fset_from f v) ob. Proof. intros [] ob v; reflexivity. Qed.
Lemma fset_ob_ob : forall f ob v, fset_ob (fset_ob f ob) v = fset_ob f v. Proof. intros [] ob v; reflexivity. Qed.
Lemma f_in_ob : forall f ob, f_in (fset_ob f ob) = f_in f. Proof. reflexivity. Qed.
Lemma f_out_ob : forall f ob, f_out (fset_ob f ob) = f_out f. Proof. reflexivity. Qed.
Lemma f_hold_ob : forall f ob, f_hold (fset_ob f ob) = f_hold f. Proof. reflexivity. Qed.
Lemma f_bits_ob : forall f ob, f_bits (fset_ob f ob) = f_bits f. Proof. reflexivity. Qed.
Lemma f_len_ob : forall f ob, f_len (fset_ob f ob) = f_len f. Proof. reflexivity. Qed.
Lemma f_dist_ob : forall f ob, f_dist (fset_ob f ob) = f_dist f. Proof. reflexivity. Qed.
Lemma f_op_ob : forall f ob, f_op (fset_ob f ob) = f_op f. Proof. reflexivity. Qed.
Lemma f_from_ob : forall f ob, f_from (fset_ob f ob) = f_from f. Proof. reflexivity. Qed.
Lemma f_ob_ob : forall f ob, f_ob (fset_ob f ob) = ob. Proof. reflexivity. Qed.
Lemma fdrop_ob : forall f ob op, fdrop (fset_ob f ob) op = fset_ob (fdrop f op) ob. Proof. intros [] ob op; reflexivity. Qed.
Lemma fpull_ob : forall x w f ob, fpull (xwin x w) (fset_ob f ob) = fset_ob (fpull x f) ob.
Proof. intros x w [] ob; reflexivity. Qed.
Lemma fpull2_if_ob : forall x w f ob, fpull2_if (xwin x w) (fset_ob f ob) = fset_ob (fpull2_if x f) ob.
Proof. intros x w [] ob. unfold fpull2_if. cbn. destruct (_ <? 15); reflexivity. Qed.
Lemma xw_input : forall x w, x_input (xwin x w) = x_input x. Proof. reflexivity. Qed.
Lemma xw_last : forall x w, x_last (xwin x w) = x_last x. Proof. reflexivity. Qed.
Lemma xw_beg : forall x w, x_beg (xwin x w) = x_beg x. Proof. reflexivity. Qed.
Lemma xw_end : forall x w, x_end (xwin x w) = x_end x. Proof. reflexivity. Qed.
Lemma xw_wsize : forall x w, x_wsize (xwin x w) = x_wsize x. Proof. reflexivity. Qed.
Lemma xw_whave : forall x w, x_whave (xwin x w) = x_whave x. Proof. reflexivity. Qed.
Lemma xw_wnext : forall x w, x_wnext (xwin x w) = x_wnext x. Proof. reflexivity. Qed.
Lemma xw_lmask : forall x w, x_lmask (xwin x w) = x_lmask x. Proof. reflexivity. Qed.
Lemma xw_dmask : forall x w, x_dmask (xwin x w) = x_dmask x. Proof. reflexivity. Qed.
Lemma xw_sane : forall x w, x_sane (xwin x w) = x_sane x. Proof. reflexivity. Qed.

(** each copy of inflate's run is inflateBack's with some buffer *)
Lemma copy_op_ex : forall x w A ob, exists ob', copy_op (xwin x w) (fset_ob A ob) = fset_ob (copy_op_bk x A) ob'.
Proof.
  intros x w A ob. eexists. apply fE_eq_ob. apply copy_op_rel. symmetry. apply fE_ob.
Qed.
Lemma copy_while3_ex : forall x w A ob,
  exists ob', copy_while3 (xwin x w) (fset_ob A ob) = fset_ob (copy_while3_bk x A) ob'.
Proof.
  intros x w A ob. eexists. apply fE_eq_ob. apply copy_while3_rel. symmetry. apply fE_ob.
Qed.
Lemma copy_do3_ex : forall x w A ob, exists ob', copy_do3 (xwin x w) (fset_ob A ob) = fset_ob (copy_do3_bk x A) ob'.
Proof.
  intros x w A ob. eexists. apply fE_eq_ob. apply copy_do3_rel. symmetry. apply fE_ob.
Qed.
Lemma copy_tail_ex : forall x w A ob, exists ob', copy_tail (xwin x w) (fset_ob A ob) = fset_ob (copy_tail_bk x A) ob'.
Proof.
  intros x w A ob. eexists. apply fE_eq_ob. apply copy_tail_rel. symmetry. apply fE_ob.
Qed.

(** inflate's run, normalised to inflateBack's record with a buffer put in *)
Ltac rnorm :=
  repeat progress rewrite ?xw_input, ?xw_last, ?xw_beg, ?xw_end, ?xw_wsize, ?xw_whave, ?xw_wnext, ?xw_lmask, ?xw_dmask,
    ?xw_sane, ?fpull2_if_ob, ?fpull_ob, ?fdrop_ob, ?fset_in_ob, ?fset_out_ob, ?fset_hold_ob, ?fset_bits_ob, ?fset_len_ob,
    ?fset_dist_ob, ?fset_op_ob, ?fset_from_ob, ?fset_ob_ob, ?f_in_ob, ?f_out_ob, ?f_hold_ob, ?f_bits_ob, ?f_len_ob,
    ?f_dist_ob, ?f_op_ob, ?f_from_ob, ?f_ob_ob.
Ltac rcopy :=
  first
  [ match goal with |- context [copy_op (xwin ?x ?w) (fset_ob ?A ?ob)] =>
      let o := fresh "ob" in let E := fresh "E" in destruct (copy_op_ex x w A ob) as [o E]; rewrite E; clear E end
  | match goal with |- context [copy_while3 (xwin ?x ?w) (fset_ob ?A ?ob)] =>
      let o := fresh "ob" in let E := fresh "E" in destruct (copy_while3_ex x w A ob) as [o E]; rewrite E; clear E end
  | match goal with |- context [copy_do3 (xwin ?x ?w) (fset_ob ?A ?ob)] =>
      let o := fresh "ob" in let E := fresh "E" in destruct (copy_do3_ex x w A ob) as [o E]; rewrite E; clear E end
  | match goal with |- context [copy_tail (xwin ?x ?w) (fset_ob ?A ?ob)] =>
      let o := fresh "ob" in let E := fresh "E" in destruct (copy_tail_ex x w A ob) as [o E]; rewrite E; clear E end ].

(** a let's value, one run against the other: inflate's is inflateBack's with some buffer (small terms: zeta is
    cheap here) *)
Ltac val_tac :=
  cbv beta zeta;
  repeat (first [ progress rnorm
                | rcopy
                | match goal with |- context [if ?c then _ else _] =>
                    lazymatch c with true => fail | false => fail | _ => destruct c; cbv iota end end ]);
  eexists; reflexivity.

(** one step of the lock step, never zeta-reducing a body: a let is named, an if is split, a leaf is closed *)
Ltac peel :=
  first
  [ progress rnorm
  | rcopy
  | lazymatch goal with |- SR (let a := ?E1 in @?B1 a) (let b := ?E2 in @?B2 b) =>
      let v := fresh "v" in pose (v := E1);
      first
      [ change (SR (B1 v) (B2 v)); cbv beta
      | let H := fresh "H" in let o := fresh "ob" in
        assert (H : exists o', E2 = fset_ob v o') by (subst v; val_tac);
        destruct H as [o H]; change (SR (B1 v) (B2 E2)); cbv beta; rewrite H; clear H ]
    end
  | lazymatch goal with |- SR (if ?c then _ else _) _ =>
      lazymatch c with true => fail | false => fail | _ => destruct c; cbv iota end end
  | lazymatch goal with |- SR (if true then _ else _) _ => cbv iota end
  | lazymatch goal with |- SR (if false then _ else _) _ => cbv iota end ].

Ltac leaf_rel :=
  cbn [SR]; rewrite ?fE_ob; first [ reflexivity | split; [reflexivity | split; reflexivity] ].

Lemma dodist_rel0 : forall k x w s here f ob,
  SR (dodist_bk k x s here f) (dodist k (xwin x w) s here (fset_ob f ob)).
Proof.
  ltac2:(KReplay.run1z (kr_t_InfBackFast ()) [] "#/@qp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2g0000S10g000OQ!s-$10S11g002KS12g003_S13g005ES14g005cS15Q!sA$7>S16g008VS17f6f5f3f2f1O5g00:1S18f6g00;MS19f5f4O2S1:f3f2g00<gS1;f1f0O2S1<O5O2i202obpB1120i211f!s1$1i224here!s4$2i231s!s1$3i241w!s1$4i251x!s1$5S1=i261kpB0126Q11Q12Q13Q14Q!u+'>DQ15g00>`S1>Q1<O1Q1>f1O1g00@8S1?!te%O4Q16Q17g00ASS1@!uT,Q18Q1@Q!uB%Q!u4%e!t?$0!s+$1!s+$2!s+$3!s+$4!s+$5Q10Q1=!tc8B2S1AQ!w#$BPS1Bf5O1!sF$6g00CkS1Cf3!s8$g00EKS1Df3f0O2!u@%FfS1E!sX&g00HDS1Fg00HdS1Gg00JAS1Hg00J_S1Ig00K<S1Jf0g00KZS1Kg00L8S1LQ!s%'g00L]S1MO1!s$%S1NO1O2g00MBS1OO2O1S1Pg00M`S1Qf1g00O?S1Rf6O1O2S1S!uL$Jf1Q!t'$P^S1TQ!s%&!s{-UO2S1V!u[$F!u>%QCS1Wg00Q`S1Xf1O!y5&Yg00S<S1Zf;f1!uj$!sX%Q1WQ1Xf0O1f!tF$[Q1Zf<f0O2f0n010!s#$20000pB2121f1!s<1!si$Q!v#$TWS1\g00UnS1]g00VKS1^f0O1Q1JQ!s@$WgS1_f0!u1%`g00YCS1af1O1O2O2!uo%b!sx$Df0f2O2S1c!s5$\g00Z^S1dg00[;S1e!s}%Bf>!sa$1S1f!uz'GQ1Wf0Q1^!s}%S1gQ1\Q1d!s8&!zT$1S1h!sV+g00\VS1iQ!vU$]4S1jf@!vU'kQ1HQ!x_$^QS1lf@O1Q!x+%O2S1mg00_mS1ng00aJS1of2!s]%pg00bgS1qg00dAS1r!yk%dcO2S1sO3S1tQ1p!wK-Ig00fUS1ufA!t0&S1vg00h2S1w!v|$iQS1xQ!ux$k0S1yfA!|{$lMS1z!vq$!tb&{!xI1!sB$g00mgS1|!sN%S1}g00oBS1~f0!v;'!sB$Q!sq020!yh$10`S21fC!|9&Q!t^%12<S22!sa$!wS&^!sa/3!yD%!yJ&!y`2S24!s?%!tv-!uo&!tN&S2!t6%Q!ui$Q1]Q!ug%!sN&O2!tx26!sm$o!uE,!sD$Q1ufB!sK,7!v8-}Q!uT$Q21fD!uO/!t?$O!sV%8!vh1ufFO1Q!vc+29!t?&!s>$O2S2:!sw$!s}'H!s}'!v&1S2;!v39!sK/!sH61!sH1!v<0!vZ1!t[%<!tI$!w-&!sn1!tF01!xR%3[S2=fB!#5e'15;S2>g016XS2?!xk%O1S2@!tu5!su1i272op!s@$7Q1wf1Q!y<+1!y<%1!ts,A!t:%86S2Bf@!vO+>Q2?fA!tA%!t8:!v,'7!t^5!s>/!~p'IQ1Jf0Q1K!#7F&N!#6?%2CO2!|}%2Dg019SS2Ef7g01;1S2Ff7O1!z;$Rf6!#4u%_!u=%a!xt'GO2O3S2HQ14Q17f<f:f8f0f2O5!tP$2Q1nf1Q1qQ!~b&1<SO2S2IO3S2J!xp1!uU7S2K!u@%S2L!s8'MQ!#:g'Q1DQ1;f3f2O!#4$$2N!zm$!#:g&!uv'PQ!#9G%!#8y+Q1YQ1ZQ19f;f:O2!#8c1[!sB&<f;O2S2O!#8_LS2P!sh$!#7n$!#7e%!#3-+f8O2!ti0gQ!#72,Q1i!|z$jQ19f@f?O2S2Q!#72$!#7/$Q1lQ2Q!#7''S2RO2S2SQ!#6N3Q1uQ19fAf@O2S2TO1S2U!xW&V!|K0yQ!sD%W!|O0Q!#313g01>=S2XQ19fCfBO2S2Y!~A9!#5E4Z!zL-5Q1WQ2U!#5A,[!#5A12WQ2U!#591!s^$!#565Q19fBfAO2S2\!u2=Q!u,%DfCO2S2]!y@%^!s?$!#5;2Q19fFfEO2S2_O1S2`!#5H'!tN%2`!ui&!s~-HfGO2S2a!#5H:b!v69!}q5!#5H8S2c!v^'!vF,!v`-!uj'!w,'S2d!sm0!#3>0!#5G%?ZS2eQ2\!#3{+g01A;S2fQ!xF%O1S2g!sw'h!tt/!#5G0!s:$7Q!#4z&BZS2iQ2Q!#4{-fQ2T!#4|4S2j!#5#[2DQ!#3y%8f<Q19f:f9O2!#4$1!#3f2S2k!t?B7O2i281zpB0128Q1A!t1$y!#Gn+Q!#4'/!#3sG!~m6f!~]<!~$5!}d0f;!xc>l!sX'!|^2f;!|]9!yl+!yE>!#;f$Q!xnG!x;W!wWG!wR1j!wR~!wR21iQ1Wf:!{/$2RO2!w`7{!wI1m!wI:!#CD&!wN\1!wN~!wNXu!wN~!wN6k!wH81If;Q1OO2Q!w@+1W!|2-!wK8f;O!#9QEf<!#9B<!#9/5f@!#8u0f@!xJ&!#8Ia!wf'l!sC1!y0~!y0dl!y0~!y081HQ1If:!#QM'!y<4v!y5,25Q!#MB$!#L{8!xH429Q!#LE%!x7j!#K]$!#37%!~MQS2n!xF~!xF>Cf!#F0&A!v8$;Q1D!#U?%2o!#G^'6Q1Df3f1O2S2!wD$!#I0&f!#Xr$!xfomQ1tQ!v,~!v,&S2q!sF%!v&&1Q2o!#@t$D8S2rQ12Q12g01DRS2s!v9,4f2O2S2tf3O2S2uQ1;Q2tf0O2O3i292o'!ss$9S2vf!sd$lS2w!sd&2pf2O2O2O4g01EFS2xQ12Q2vO2eQ!s2%12Q!t:%2uQ1<O!#aQ$9O2!sE3!tY%5!tR%yf4O2S2zQ1;!x#'{!sa'!}^$y!wi&7!wi3Qf1Q1Rf8O!xF$|!ww,!|I&YQ1Zf=!#MS5f>f!#_&P!#MF9Q1Bf@!#7Q$S2}!~i@WQ1jfB!#MD1fBO!#]H,2~!#M@7fC!sK&S30!#M30!s@%!#VX-31!sc-!#Y=,E!#L{I32!z2&!si&W!tN+!#M#&33!#:W4!sG$!sN$!#:\1S3!#f~$!#[B6D!sK,5!u'9F!u'+!#[33HO!#[3,36!#[3'H!s7%7!s\$!sn'J!yk$38!uv5!u|9!sHB!#652!#[30!wY59Q15Q!vw'!sn1!#3&0!tn$=!#^1+!#Ya$E!#Kc4!sq4!#LX1Q2B!#[t'Q!#[\0!#4,U!{&%2DQ2Ef9Q2Ff9O!#Yn&8O1Q!#Y[%3:!{V$7f>f<f:!#LY?!tR=Q2z!xR$!~J5!~<:Q19f=f<!#Xp;>f=!#Yr$!~JY!~2>!}c530Q!}59XQ19fEfDO2S3;!}?K<!wD-5Q33Q!|Y%!|:9XQ2_!|;736Q!{r0!tX$JfIO2S3=!{|%>Q!{|y!{]&!u=&!sO0!#?36eQ!#XH$Q!{^&fQ!vI%!{_Si!#V4-g!s\:!{`T!{C&8f>Q2O!{D\O2f0!#;J27f5O2f6O2Q1;f4!wY%?O3!#@\'f5f1O2S3@!s5$6Q1Ef:!#;M47Q1Rf;!#3u$!s_%!#;M3@!#;M6A!#;MlC!#;M%3B!#;MDE!#;M2E!#;M-3C!#;M8F!#;M'D!#;M1F!#6r3EQ!|40;!|n5F!xR-!#mY/!#;/'G!#;/4!sG$!#mi%!t@2H!sm$!#;/6G!sK,I!te1!#:?&I!xf%JQ1!#;26K!#;2/K!#;2'K!s7%LQ!~>,1fM!#3f8!xB&!#;/n!w;5MQ15Q!vw'!sn1!}i1!tn$=fG!#;/0H!#;/XE!sl1Ff!#nXYS3N!sA%S3O!ug'!#;@,<Q2Ff<!#;@';O!#n0&7O!#n0+!#;P$P!#;P%Af?f=f0f8O5S3Q!sz$2Q1nf7Q1qQ2IO3S3R!#3B>S3S!t`'T!~W:1!~W-U!yI$!#;h32Q!#;b6!#cz$!~YY!~A>!}r53DQ!}D3b!}D5V!w8-5Q3GQ!|^%!|?9XQ19fIfHO2S3W!|I%XQ!|I23KQ!|$0!sZ$MfLO2S3Y!|2~!{k&!uF&!sO0!#;=819fGfFO2S3Z!#;F0!#kx$!#;FT!#?I,!sn%_!{x][!sA%S3\!uU&!{xB!#D:&]!#;u%AQ19f?f>O2S3^!{r$!#;~PS3_!#R<'!#U6+Qf5Q1Rf9O1!#C~,6Q!|38f!w-$!u6K!~0$Q1;f7f3O2S3`!~:2!uM+!uD%Q1;f8f4O2S3aO5S3!#Y}$2Q1nQ3`!~C,c!u_>!x,&!u\04Q1_!#]>,!~[:;Q3A!tt%d!uY/S3e!u\Ef!uM5!u3+!t}N8Q1E!#J+$4!ta$F!s%$6!tN%f0Q1Qf8Q1Rf<!#4O$f!wo$Jf3Q1UO2S3g!#@22A!#@26B!#@2l!#Q%%S3h!#@2DF!#@22!#?e&!uB%i!#@28G!sK&S3j!#@21!s@$!#;u/kQ!#524!#>B%!#J:Al!{4-!#>d&!t-/S3m!#@J4!sG$!#?t%!tX2n!sm$!#@J6H!sK,o!t}7!#SZ$!#@A3LO!#@A-p!#@A'L!s7%qQ!#7?+1fN!#758S3r!uv9!sK/!sH6!#@D@!wM5s!u?$!vq&!sn1!#6g0!tq$=!$2Y,>Q2?!#CB$O1S3t!tf5!#7O>B!#X,,!so$Gf!$/yr2Q!$/g+3uQ2Ef=Q2Ff=!~k+!~u$JQ1_f8O!~p$2!~p'S3v!#@S%Bf@f>f0f9!#7_&S3wQ1nf8!#56+x!#7o>!~k,;Q3f!#6'$y!w9$!~]3Q2T!#@87\!#@8]!~G=!}x53jQ!}J9!#?C$!}JBz!wG-5Q3mQ!|d%!|E9!#S{$!#@=-pQ!{|0XQ19fNfMO2S3{!|-;|!tZ9!y85!#@@@!{g%!u6&!sO0!#@@8!$+y,!#TW$W!{i'}!tI5!{i?i!#W\-!sq%Z!{kn3uQ!{+&8fBQ2Qf>!#=H$9f5O2S3~!{7+40Q1nQ3a!{8+41!{8>!#Tu$!#Sm$!#k,&!#U%,Qf9Q1Rf=O1O2S42!t:$43Q1;Q42!uS$!#iP%S44f4Q!#jz$3yO2O4!#jC%44!#jn543!#jnCQf:Q1R!$GZ$S45f6O2S46Q!#jj04!#\,$Jf5!#<r$47!#<r2C!#<r6D!#<rlF!#6x$S48!#<rDH!#<r2H!#<r-49!#<r8I!#<r&4:!#<r1I!#8K24;Q!}T521fK!}%9!~T44!#`40!#;C$!t4/S4=!#<x4!sG$!sN$!#<x24!~w$!#<x7J!sK,?!u'9L!u'+!#<~3N!#<~-4@!#<~'N!s7%!{2%!sn'P!#3v94B!u|9!}C5!#<~M!wY5CQ15Q4!#an6!#<~8J!#<50Kf!#VDW!#=l'!#=^0!#4'U46!u7$!|g3Q2Y!#:|7]!|i]!|Q>!|&54:Q!{T9XQ19fKfJO2S4D!{^KE!uc&!t&&=Q!zx%!zY9!t0$LfKO2S4!#r274@Q!zB0!sW$Pf!}z$G!zL;H!tj9!wd5!zL@!z,&!uF&!#870!s41!tR$eQ!#jV$Q!z-&fQ!vR%!#huU!#<4'!#;}0!z0U!#g}4Qf<Q1R!#z8$f8O2Q!#gy,!#gp+Jf8!#8S%I!zj-WQ1Xf7!$Xp%4JQ1ZfFf7O2S4KQ!zz1!#F0$!y25!$L9$1f7!z|A!#8g2I!#8g&M!#8gDK!#8g2K!#8g/N!#8g8L!#8g'O!#8g1L!#443P!sc-}Q3r!u]5!#`_$!#8I0!sn/S4R!#8I4!sG$!#Lv%!t@2!$,F$!#8I6M!sK,T!te0!#7Y'O!#8I<Q!#8I/U!#8I'Q!s7%VQ!},,1fS!|{;W!xB&!#8In!w;5XQ15Q!vw'!sn1!|[1!tq$=!#ic,>Q2?!#PW$O1S4Y!tf5!}C?B!#>-,!so$Lf!#E\SS4!$A^&4!#^s&4\Q!|h0!#8T$_!#8T6!#Fv$!yz5]!vs&!#8WB!|A=!{r54OQ!{D3|!tH5^!wy'!sZ%RQ!z^%!z?9XQ19fOfNO2S4!#y~74UQ!z$0!sW$SfRO2S4`!z2;a!us&!#8/a!yk%^!x56!#8/9Y!#8/0!#N>$O1S4b!tI5!ym?iQ4!$'Q/fQ4!#n[US4c!s5-7S4d!#d@5ZfDf5!#d;/!z;3WQ1XQ3`!#66$!#dC$!yt'Q3`!yu5!tD1!#b}2X!#b},!t84!$r{$Q1;Q4Kf3O2S4e!t=/S4f!t@M8Q1Jf7Q1UO2!#:B26!#8R&ZfE!#|/$!#:<0Ff!#B7<6!|^6!vk-FQ4KO2f3!x&&!#N&1!tR-9O1!uX%g!w-0!sl%Hf9O2S4h!#Oi$i!sQ%f1Q4i!tL23~!t]3;!|F'!s~14h!t>'j!t/$Q4hO2S4kQ4h!}v3lf9!s91f0O2S4m!#PR+!x@2Q4K!xA%!ue8!tW-f!tQ$!xM$k!uQ%n!uIF!tH48!#?Q,!zu$FQ1F!tK8f1!v{1ZfIf:O2S4oO1f4O2S4p!w8&IQ4oO2S4q!#R[$r!ts$o!s3%s!w&4f:!s@%t!wD:!tF+4pQ4qQ4o!vo2:!w#5!uZ,f0!t},Gf8O2S4uO1f2!u`D!u?$J!s'$f;O2S4vO2S4wf7!w:&v!#Bk$x!u'=4wQ4v!tjB!#W_1!vI&q!sN/S4yf5!#WG%4n!#WG-yO2e!sh4s!w3&!sh0z!sh,i!sh/zO2ei2:1bn0112:!tu$!#5T&:!z@:jQ!z#71;Q4l!uU1!tj43~!#[=$!ti0{!#Yt+a!ti/{O2e!td&1!td01XQ4eO1g01E`S4|!#53%O6!#=l$Q4eO2g01G?S4}fFfE!sF%4O6!#3F>8!y%%S4~!u?$uf4!#4v/!$}S'3O2S50!t8$a!#5,<Q3a!~e251!#3R,~Q4u!t',!su$!#RU$!#5{98!yZ?!#]8351!#]8@!#3M&4i!uW74O2S52Q1Z!#b+%!uW;!#3]1S53!#]w1!t6,h!ub-2!#3<$!ub=!#6'1!sa$Q!#HY%]Q!%$w,`Q1af4O1!%$a'5!$Ex$Df0f5O2S5!#_G$!#LJ1K!#LJ%56!#LJDM!#LJ2M!#LJ-57!#LJ8N!#LJ&58!#LJ1N!#H5259!sc-}Q4B!#D+35:!w6&!wm,u!sn0S5;!#LJ4!sG$!#\B%!t@2<!sm$!#LJ6O!sK,=!te0!#KZ'!$k3+!#LJ3S!#LJ-5>!#LJ'S!s7%?Q!#EH+1fUf!#E>85!$F^%!#LJo!w;5AQ15Q!vw'!sn1!tF0!#LJ&!#O9+>Q2?!#_{$!#]mT!#M8'!#M&0!u>6!#Vc5Q53!u'$!{H$!{?%!{#>!zX558Q!z&3H!z&5!#b4%!sZ';Q!yD%!x}9XQ19fQfPO2S5C!y/75>Q!xf0!sW$UfTO2S5!#]t9S5!#[D%!xpb!xQ&B!w%6!#K084!#od14G!xSWi!#Kx,!#Ki0!xTI!#\,1!#7?,;O1f5O2Q4x!s@30O1!#HA$Z!#LR%!#7V91;f;f7O2!#6\1!#\}7Qf6!#6m+!%&o&\Q1_f6O!%&t%7!|Y%F!|b'G!sb$Df0f8O2S5!$Ay$!#6y1N!#6y&I!#6yDP!#6y2P!#6y/J!#6y8!%$?&S5K!#6y1Q!~d4LQ!{u0W!{u5M!vY'!#5>,!sn/S5N!#6y4!sG$!#Zr%!t@2O!sm$!#6y6R!sK,!#Uf0!#61'T!#6y<V!#6y/Q!#6y'V!s7%RQ!#6y-X!}/;!$@-$!#6yp!w;5TQ15Q!vw'!#6yER!#6y0S!}L%S5U!tf5!#6|@P!so1Qf!#UTMS5!$>B%S5W!#?r>!{z$!u`'X!u`$!{n$!{V>!{/55KQ!zY3a!zY5!#99%!sZ'NQ!ys%!yT9XQ19fTfSO2S5Z!#7P7QQ!y=0!sW$XfWO2S5[!yG;\!x}6!#7PU!y$%Y!wJ6!#7P819fRfQO2S5!$Vc1!#]T$O1S5^!tR5!#7\@4!$L,/fQ!#:n$!y5M_!s/'`!$@q:!yF&Q3@O1S5a!#6O'!s7&b!#6S$6!yW'S5c!#\1/5Wf!w`$!t8'!$?J>5W!tE&!#7j+Q1;f6f2O2S5d!#7t&!zy%!zs0!#Rq$!t44!$vp'^!t4>f0Q!#8[&!sm=!v%/!sr%!#9N&5!#9N&!uy+!wV&!$'\67!sk,7!sk/7!sk'8!}?/e!#Nq$fQ1;Q5ef!#Q0-5gf2Q!$oz'5G!$oz&!#MH%5g!#Ms6f!$+,E8!tp,8!tp/8!tp'9!tp/h!#N2$i!#MV15!#MM$Df0f:O2S5j!s5$!#<B1P!#6Z$S5k!#<BDR!#<B2RO!#<B-l!#<B8S!sK&S5!$?p0y!s@%!#8,/n!sc-}Q5@!#4g4o!~V&!#:_-!sn/S5p!#<B4!sG$!#Jj%!t@2q!sm$!#<B6T!sK,rQ!#5l51fV!#<B<XO!#<B-s!#<B'X!s7%tQ!#6'+1fZ!#5y:u!s/%!#<Bo!w;5vQ15Q!vw'!#<BET!#;Q0Uf!#L=W!#=0'!#<z0!#5}<!uD&5i!s[$!{3$!zs>!zL55mQ!yv3E!yv5w!vS'!sZ%pQ!y8%!xq9XQ19fVfUO2S5x!#;_7sQ!xZ0!sW$ZfYO2S5y!xd;z!xB6!#;_U!xE%w!vu6!#;_85!$Vs15!$%DY!#<F+!#<70!xHC!$%26:!#5^+:!#5^-:!#5^&;!#5^+f6!$%T:Df6f=O2S5!%Y%$!#5X1S!#5X&|!#5XDU!#5X2U!#5X/}!#5X8V!#5X'~!#5X1V!}C360Q!z`0S!z`46!xO'!#3u-!sn/S6!%8^5!sG$!#II%!t@23!sm$!#5X6W!sK,4Q!{e61fY!#5X<[!#5X-6!t0'!s>$O2S6!%4K$!sn']!{r:67!{P6!#5Xb!w;5!u3$6!zf8!#5X7W!#5X0X!|7%S69!tf5!#5[@U!so1Vf!#DeGS6!#\j%S6;!#=v$=O2S6!#Yb$!{+=!z]55~Q!z/3\!z/5=!vd'!sK$62Q!yI%!y&9XQ19fYfXO2S6>!y4765Q!xk0!sW$]f\O2S6?!xu;!#`fh!xV&=!vx6!#JJ;WfVO2S6A!#5r1[!xa'B!tR5!#5uA!$#/1!#9/$!xcGC!v+'D!#JD5Df5f<O2S6E!#Im,6;!#Im$!sa'!s^+6E!tO$!#GC4Df7f>O2S6Ff3O2S6GQ1;Q6!$$z$!#Ft&6H!#Ft/{!#Ft16H!#Ft56G!%7kE8f?O2S6If4O2S6J!#FM16!$lo$!#7d1U!#7d%6K!#7dDW!#7d2W!#7d-6L!#7d8X!#7d&6M!#7d1X!#3O3NQ!|[0u!|[5!$sV-!#D[/!#7d'P!#7d4!sG$!#Dk%!t@2Q!sm$!#7d6Y!sK,RQ!}`61f[!#7d<]!#7d/S!#7d']!s7%TQ!}w,1f_f0O2S6UQ!}p6V!}N6!#7gb!w>5WQ15Q!vz'!#7gE!$26/?f!$Vi5!sq4!#7d5!#8U'!#8G0!}t7!u>&6J!sU$!zj=!zC56MQ!ym3z!ym5X!vG'!sZ%PQ!y/%!xh9XQ19f[fZO2S6!#=X76SQ!xQ0!sW$_f^O2S6!vJ$S6[Q!x[6!#Zqh!x<&X!vl6!#7M8!#9_,!#6Q$y!x>WiQ!#84+!#7}0!x?=!#F24Df:fA!#Ec>!#4n&6!#4n$X!#4n&]!y&-!%zv%!#jB$6^!s['^!$H[&O1S6_!#575Z!#572Z!#57/`Q1nQ1of8!x1%aQ1qQ1sO3Q6a!xj,!#5K$[!#5K'b!#5K1[!}34c!sc-}Q67!z\5d!xH&!#3h-!sn/S6e!#5K4!sG$!#D^%!t@2!$sD$!#5K6!%j:'S6gQ!{a61f^!us%hQ!#5N7`!#5N/i!#5N'`!s7%jQ!#5N-b!sq%kQ!{q4!{L6!#5Kb!w>5lQ15Q!vz'!#5KE\!#5K0]!|35S6m!st4001S6n!{[%Q1wf7!%x6+7O1!ze+!ta%o!t,$Bf!#PY/?!#9_$!t9'S6p!s/'q!u+1S6!$rE$7S6s!#>#3!|7+t!#6;<`!#6;3bQ!z]3!#\B46!#Y]%!sZ'eQ!yw%!yX9XQ19f^f]O2S6v!xo%wQ!yb26iQ!yA0!sZ$bfaO2S6x!sZ%yQ!yKy!y+&u!x64!#Fb=\f[O2S6z!#6D0!#H\$!y73{!t#4!#Fb6y!sq2Y!xo1|!tl6!#Fe'}!#F\5wf5!z5+!#ii$6~Q5a!y#$70!#ia/!yQ-Q!#h|$!yR+!#6`3Q3`O1S71O2S72!s]&7!#6`%!ym1nQ1oQ3a!x&$73!#67'7!#Lx$!v38S7!&&s$7S75!$H4$!un?!#kX2e!#jJ,!uI'f0!uC872Q7!vE'!}T&f1Q7!}K&!$F9&!tKF!#ko76sQ!#::2!w4%!t`$!vK-!ue'!tX1!#3-%f!t\X!~a'!t\$B!#W6&!t[$!#;i%6O!$D_+!%,D-!#;w&!$<D%O1S76!#;w5[!#;w2!#;>&O1S77O2S78!#;z%9!xi%9!xi,!$/5-I!#9r%!#;z$7!$n'2\!#7b27!$eU6!#:2%!$eE@7!$m}6!t-/S7!$m}5!sG$!#;d%!tX2!$m}<]!sK,!$fJ6!#If%!#<13aO!#<1,7!$mw+a!s7%!#3&$!#<1&cf!#UH87!$mwv!wM5CQ15Q7!$mwL!#y%/?!#?2$O1S7D!u31!$gi4!~n$!%FM$7Q1wf8!|+,8O1!zh&!td'G!t0$B!#N^,!t<$\f!#V#A!{e+!{R/!{$'Q3~!{%%H!{%,H!x&,7:Q!zS9wQ!zSFI!w6'!sr%=Q!ym%!yN9!#JY$!yN-7@Q!y,0XQ19fcfbO2S7J!y79!tW9!sHB!y43!xm&I!vj6!#;r8!#]7,!#:v$v!xo'K!t#/S7L!sy4!xo$!$-6$7Q1;Q7Gf4O2S7N!st$iQ6!$\Y1!#<|$!x\?!#KB$!#J8-!#AW$7O!xk$!#<&&6a!$Jh'6!#5U61O2Q!#5A$P!#5A'!zD$Q!y>'S7RQ7Q!vI$!{?&S7S!|,3!z&%PQ1nf0!s_'f!x=$!v'9!#\y+`!sc$!#7e0!tV$:f2O2S7T!zn,!$bP-I!#4Q%!#6q%U!#6q1]!~J4V!sc-}Q6V!{+5!$iP%!#4|/!sn/S7X!#6Y4]!#6',!t@2Y!sm$!#6Y6^!sK,ZQ1!#Km6!$d9+!#6_3b!#6_/[!#6_'b!s7%\Q!|X,1fd!~S%]Q!|Q4S7^!|26!#6bb!w>5_!xs$W!{%7!#6b7^!#5L0!%K95!yf7!yR0;Q7Tf6O2S7`!yS,`!vf,7UQ!x}3!#in47a!x}07XQ!x?%!wx9XQ19f`f_O2S7b!x&77[Q!wa0!sW$dfcO2S7!#;L;d!whh!wI&a!wI6!#5>9v!#4;1!#^_I!#4A$!#4$$>Q7QO1S7e!%y?$H]S7f!#Xv&>Q7TO1f0O3Q!s;&4!wn$qO3S7gQ2sg01I8S7hQ14O1Q1s!#46%iO2S7j!#3A&g01IZS7k!s|&7eQ7eO3Q7j!#hk%7eO2Q7kQ7gQ7i!s:$4Q1qO2S7lQ2wQ!t+,O2O4O4Q1>!yP$Qf5O2S7mO1Q1?!s5&O6Q16Q7RQ1nQ7m!yj'O2S7neQ!s&$Q!vL$!#jo4of;f!sO$of7O2S7p!t2$!$^Z07qf6!u&'`!#jh,7q!#jh57p!#jhCof<!#9S$rf8O2S7s!#jh17!$$[-IQ1uf_!#6F't!#6F1_!~-4!$\#,!#4_-!&C[9!|e5v!|e0!#5%$!t4/S7w!#6d4!sG$!sN$!#6d3!$KX$!#6d6`!sK,y!u'6!#ZW%!#6^3d!#6^/z!#6^'d!s7%!&:i$!um'f!#6^$|!up5S7}!}th!#6^0!wV5~Q15Q!vt'!#6^E`!#6^0!%[a%S8!tf6Q7!$Oo,7tQ!xj9XQ19faf`O2S81!xtJ8!%~[07wQ!x6%!wo9!#X{$!#6K-zQ!wN0!tQ$ffeO2S83!wX$84!tT5S85!wXh!w9%8!%|u6!#6N8!#8`,>Q2fQ8!#fD&86!tI5!#gz4of>f6O2f:!#gz:!~$-b!~$'87Q1wf6!~$,!s@$z!$@o%1O2S8!{`/}Q7^!wl59!wl0!#?e,!sn&!t10]!t4+!#?r&8:!t@2!#K$$!}b7c!sK,<Q!y{61fe!xF%=Q!}k8g!}k/8!$a6+g!s7%!$a60if!#JsuS8!$$4%!v30u!w>6!x+$!vz'!}hFc!}h1d!#<{-S8!#S0%S8C!v/&!xh%0!xh4!#3:+8D!w%07d!xh5E!xh=!w&&F!t4/!xX%!t0-G!tX$!x98!}c$efdO2S8H!xC%IQ!xC28>Q8!$`J3ifhO2S8!&0R$8KQ!~?6L!x2c!$Yj'!#6t/!v`5N!tt$!%>&L7!%E2/fQ!#Cz$!x4,!#zZ%S8P!#d,9!x<+a!tZ$!#d4$8Q!#3M$R!#d1/!xx-f0!tv/S8S!x?6Q5dO1S8TO2S8UQ1wQ5d!xD,8T!t0%V!t+%!v>-!sM,!sp&!sQ%!sN&!t@+W!v;<!{G&!uq'!unA]!uq+!#\8&8XQ!uu'Y!uu;!sl&!#5\1!tw'!$P7&!t{,Z!s`'U!vW&!ue'!u=>1!u=O!#^]$!u-'[!u-<!tX-!u:+8V!u%-!tg+S!#3G;!tg?4Q1z!#fc,!vQC!zj%!vP5!yd3!{J%!sg08:!sc4!yZ+;!#6%4!t8;!wER8!th'I!w:'1O!#:M$!|X4f5!~4'Q!#5k/!$ub48\!ul6!sk/!t-/8X!t&5!#;?6b!tL8!#5M$!#Te%!#;33f!#;3,!#;0'f!sk'!#;,'hf!#^z|!{;5!ud3!vL'!z^<!~^&!|6,~Q8!#lc'|Q1;Q88f2O2S8]O1S8^Q1zQ!s1%_!|M%`!y=,!%&78!xk$d!xk&S8a!vc-z!z<&8!x},!sO$z!#e_,8bf4O2S8cO1S8!tb$!s1%eO2S8fQ1wQ2XQ7cf!sR$g!#tO+8gO1Q1^!s-$!sq'hQ8!%uc1!x@0!tJ/S8i!tw1o!tz3]!t}+!#K\%!u-2j!u-%k!z'+Q8k!sT-O1S8lO2S8mO1S8n!uO$!s1$oO2!td5|!u_+!wh$m!s{&8oQ8n!t?%O2!tg$!&{T$8p!t_%!sZ-1oQ8p!tL+S8q!xS,8q!#9y$8q!u4'O2S8r!vj-r!vj&r!sG'Q8p!~]28m!yz1S8s!xX?u!xX6t!vP%uO1S8v!tg$!s1$wO2S8x!uw1u!uw'wQ8v!vk%y!u,%z!u,-z!u,&z!u,,u!#7P>!#5$2!%0y&!zs28bO1S8{!tp$!s1$|O2S8}!tp$1fd!to$b!to'|Q8{!uW'~O2S90!to,90!to%9!#@b'Q8b!to1!tP'!zL48j!yo-j!yo0O2S91O1S92Q1|Q!s1%3O2S94!yo;!u+&91!sz&93Q9!#wX$95!yq29!#K:&!s\+1oQ96!yp,97!yp,97!yp%97!yp-9!#q-+Q9!#q/$!s-$!ux&96!wM291!v18!wR&tO1S99!wR$!s1$:O2S9;!wR0t!uL':Q99!v?'<O2S9=!tX-=!tX&=!wR,t!yCMf0O2S9>!#[Z+!#?g3~Q8A!#6W0Af!v,$?O1S9@!vE$!s1$A!w?%B!#6WA!zS+!#5\,!t7'!z<+eQ8d!uD%f4!wC%C!ui-C!ui&C!ui,c!}|29D!z@,!~0+8xQ8h!|Z10!|ZB!v9@oQ8;!{4,1;Q8;!v9%EO1S9F!#=8,S9GO2S9H!sE%I!v;?!u0/!yH-!'+@$|!'-W$!#6gAf!{v'!sV%!sd&!yX'J!{~1KO!#6q59K!|#-L!|#-!%X{$!s-$!|#,M!wb-M!wb&!%[s'Q9K!wb1f!{~9!#6%/!x}%tQ8y!xp,N!t4-N!t4&NO!#5x:S9O!xGW4!}H$8O1S9PQ!%KL:!#6V-8df!v^1!{00f1!{/4Q!u=-Q!u=&Q!{/<!#6F9!z;%jQ8lO2S9Rf4O2S9SO1S9T!wm$!s1$U!#=$D9S!#3j&UQ9!#LH%!y51V!y58V!y5-W!y5-W!y5&W!y5/X!uh-X!uh&X!y5,V!w`3!#K\1Q!x8S!$3Q'|Q9HO1!x5JQ8|!x6=Q8|!x74Y!uM-Y!uM&Y!x7<S9Z!x:69Tf1!wlMf1!wk:[!wk8[!wk-\!wk-!$-I$!s-$!wk,]!uD-]!uD&!$1;'Q9[!wk~8A!wkA!vX:!uB$RO1S9^!{OO^!vb:_!vb8_!vb-`!vb-`!vb&`!vb/a!vb-a!vb&a!vb,_!vbBS9b!zO-v!#3^7t!#3^+v!zM1c!tK-c!tK&!#dG'!#DoP!ws=z!#5r%d!|cGf1!|bC!$=0'!u:&e!u:-e!u:&eO!#5rD!vW1Q9:!vX=Q9:!vY4f!tE-f!tE&f!vY<S9g!v\\!#4>H!#Hb%!u4'8~!tw'h!tw-h!tw&h!v><S9i!|G5f1Q!|>R!wk'!|=1jO!|=7j!|=-k!|=-k!|=&kO!|=-l!uD-l!uD&l!uD+9j!#3yC!wN]8;O1S9m!#3|?!v[6!#L21f!#L+2nO1S9o!uh$!s1$p!w/E1;Q9n!#=V$!#R9&9pQ9o!w:7r!w:8r!w:-s!w:-s!w:&s!w:/t!w:-t!w:&t!w:,r!vb3q!w:n!#85B!w74!#O_<!v\/!%ZT$9uQ!#OZ4v!vO8v!vO-w!vO-w!vO&w!vO/x!vO-x!vO&x!vO,v!uw3u!#4R7!}-%!#4E@!#5c2y!tH-y!tH&yO1!#7wm!#OG&!#L7-9m!#K},O2S9z!v@-z!v@&!#W?%S9{!#OSD!xEN8g!x'/|!x'8|!x'-}!ti-}!ti&}!x'/~!va-~!va&~!x',|!{C3!x'9!#TE%!w|'9<!wh&:!#Xa,:!#Xa%:0!whj1g01J5S:1fbfaQ!#ce-9PQ9!#Ea&!$1f+!w?+2XQ7J!xG'wf7!#c&+c!vA$!$^q,:2!v_,:2!v_%:2!sE,3f3!|`%;Q21fcQ:3O!&D&%i2;3ob!'02$;!$2g49h!vG$!%f&-;!#e=>eO!#e=%:4!#6j0wf9!u6,!sL$z!%>}%!to$5O1S:6!u5$!s1$7O2S:8!wt&8H!u|&:!$w`&:7Q:6!sb'9f5!x4%:!x4-:!x4&:!x4+1;Q:5f5!%V:/!#Zk0u!tg0S:;!#8}2!u</]!u?+!s]$O2!uH2<!wX'zQ:<!sM-!sD%=O1S:>!uf$!s1$?O2S:@!tZ5|!uy4=!uy'?Q:>!su'Af!#602:BO!}',8H!}'&:B!tV+S:C!yJ-!'+S$!s-$!}'+:D!vn-D!vn&!'/K'Q:B!{`21;Q:=!w#@!xv1u!xv6EO1S:F!ta$!s1$GO2S:H!u{4E!u{'GQ:!%Z[&:I!xv'J!u--J!u-&!&F+'!tu$E!tu5!~3@1!xy'!{=+!z[&1feQ:9O2S:K!tC-K!tC&K!vK,5!v38!yy+!xj=!t0$A!xJ1L!xJ+1fe!xI'L!xI-M!xI-M!xI&M!xI/!#Yy,:!#Yy%:!#Yy+:L!uv2:=!u59H!tq,IO2S:O!s}-O!s}&!%kW'Q:E!w9M!#3w,9!$4z02XQ83!#5m+:!#3]+f!ye%!~Q+S:P!u~-P!u~&P!sE,Qf6!#5m,fQ:Q!#5m&!#<D+21fg!t9&;!t9,g!t9%;!sr,R!t9-R!t9&!%^O+:SO2S:Tf!s2$!$^1$!#6C<iO!#6C&V!|K3=!tQ,!sL$zf!#gT'S:WO1S:X!tP$!s1$YO2S:ZQ2A!{Z$Wf!zf$!#UV-!#t-2!sy/S:\!#5U5=!#5U/!sV$!s]$!#5U$!tZ-]!#5U,]!sM-!sD%^O1S:_!tx$!s1$`O2S:a!tZ5!#5U'!#;N&:!$ze&:`Q:_!su'bf9!{=%c!|4/!#uj%!sg+!|5%d!tY+S:e!wz-!#4:$!s-$!|5,!#P^,:!#P^%:!#P^+:d!#5X5^f9!#5XB!vc+u!x36gO1S:h!ta$!s1$iO2S:j!u~4!'y]&:iQ:h!sb'k!u~'!#NO,:!#NO%:!#NO+1;Q:g!tu5!uC1S:m!#5[;!zU':Z!~^&i!tb$!#av&:YQ:X!vc,n!t[-nO1S:o!t^$n!vf,W!#3d8!z?'!y0=1fiQ:bO2S:p!xh/q!xh+!ti&1oQ:q!xg-r!xg-r!xg&r!xg/s!u&-s!v_&!#N='Q:q!#5v2^!u89j!tt,kO2S:!#Ns,:!#Ns%:!#Ns+:g!#5vPS:u!#o:=wQ:T!t=-UO1S:v!t@$!s1$wO2O1S:x!$3C+!#4@7!xZ-f1Q!#3D3!y;0001Q!ta:4!tR$TO!#PF<!yk0!u5%!yO&f!vF$1;Q:nf3!wi&!$rc&!t_01!t_31!t_7!$tN+!t_[Q:of!tSd:1fgff!z[&!#9S-]!#9V'!$EN%!#9_1y!#6X,y!sM-!sD%!#OK,:!#OK%:!$#d'f7!#K+719fhfgO2S:{!#<F&!ta$<!ta0h!t:%h!ta'<!tC,|!ta-|!sM-!sD%!#OC,:!#OC%:!#OC'S:~f8!#<s,hQ:~O!&hf-!#K[5:c!x|$p!#K[JjO!#<>%;!#713>!#<>+!sL$z!+1Y&O2S;1O1S;2Q1|Q!s1%3O2S;4!x{&21fjQ1~Q;!#wI&;3Q;2!#3H';!%#Q,;5!~I%;!$50'S;6f4!uj%;1f:!#KZ?!tf/S;7!u81o!u;0]!u>+!s]$!wn%!uG-!$5n'zQ;8!sM-!sD%9O1S;:!ue$!s1$;O2S;<!tZ5!#='&19fjfiO2S;=!yM&;9!v&';Q;:!s~'>f:!#Kc1;?O!#=1+;=!z0&;?!t_+S;@!yK,;@!yK%;!'W?%!v~%A!v~-A!v~&A!sG'Q;?!#:[4;9!w0@!x~1u!x~6BO1S;C!ta$!s1$DO2S;E!u=-!u{%B!u{'DQ;C!sb'F!u{%S;G!u--G!u-&!'B/'!tu$B!tu5!#8X>!#=-+!{E+;4Q;6Q;!#}58!yY+!xJ=1fjQ;>!wy1H!wy+!{_&1oQ;H!wx-I!wx-!&jc$!s-$!wx,!#NU,;!#NU%;!#NU+;H!uM2;9!u59E!tq,FO2S;!#N7,;!#N7%;!#N7+;B!vhM!#K:?19fkfjO2S;L!#5{/?!}30!$;g%k!vK%zf?!yT,M!}3-M!sM-!sD%N!v\-!&7R$!s-$!sE'Of;!#5{,kQ;O!#Kp7l!tf,@!tf0l!t?%l!tf'!|Y+S;P!tf-P!sM-!sD%Q!tf-!&%?$!s-$!sE'RO2S;Sf!s2$!%Hz$!#7,<nO!#7,&U!},3B!#7,+!sL$z!+;O,;VO1S;W!tP$!s1$XO2S;Y!#7,+n!}+$V!}+'XQ;W!z3,Z!y4-Z!y4&Z!t&,[f8!}+&Vf>!}+3S;!#Lq-u!ti0S;]!#705B!w;0!sV$!s]$!w;%!uJ-^!w;-^!sM-!sD%_O1S;`!uh$!s1$aO2S;b!tZ5|Q1wf1!}\/cO!#6W+19fnfmO2S;!$;+&;c!t7+S;!#Lk,;!#Lk%;!#Lk-;!#Lk,;!#Lk%;!#Lk+;!#wj3;Q;_f>O2S;g!#6c@!vD+u!x\6hO1S;i!td$!s1$!}%$k!#6c&d!#6c&h!x]'jQ;i!sb'lf>!u1%m!u1-m!u1&m!u1+1;Q;h!x]7n!#6fI!z~';YQ;[Q;V!#4W8!y7'!x$;!zz,_!uC'aQ;`!wG'!xE/o!s,%p!s\/1oQ;o!x>-!$G6,;qO1S;r!xA$!$G9'S;sO2S;!#KI,;!#KI%;!#KI+;o!#7+2_!uS9k!tY+;lO2S;u!s}-u!s}&u!s},h!#7+PS;v!#LH?;S!v</w!#4-$x!#4-;;UQ!~%+!w]A!$<D&!z++~Q1of!}V,S;y!w,-y!|E&!#r''O2S;!$I6,;!$I6%;!#HP+!#=&2!|:4!zCB!v7:4!t^$wO!#L=<!uzJf!uu5!|>$of3O2S;{!v$-|!v$-|!v$&|!v$/}!v$-}!v$&!#Io'Q;{!uQ3!v%c!#ub-oQ;w!#:i'S;~!y9$<0!y9Z!}0&!v2$9JO2S<!+JG+Q<!+JH$!s-$!uR|!xU/~O1S<2!xXZ!uA/1~!xJ$q!xJ$<3!x>%f!x8$<3!x8-<4!ud-4!ud&4!x8~!x8%4!yi$!ud$5!udi!uZ'Q;r!$/3+S<6!uU-6!uU&6!zg~!zg/~Q;~!tc&<2Q<5O2O1S<7O2S<8!#Z8?!uoL!{a%9!uZ-9!uZ&9!uZ90!zoi:1flfkQ!u=$!#Vu9mflO2S<:!#Gx-Q21fm!#FF+A!#B1/mO1Q1ufmO!#B1%!#OX'S<!$N?,<;!sM-!sD%!#w5'|Q<<!#4[$<!#Wh'!#<[-!s^+S<=!sZ-=!sZ&!#f$+<>!%sy$!#HI%mQ<>!#W_B!#@P';s!#}#+;t!#WnJoO!#Gg%<?!s>'!#B1&C!#Gg+!sL$z!'n}&O2S<@O1S<A!u=$!s1$BO2S<C!#Gg+o!|%$!#Sx&<BQ<A!|&,!#xS,<!#xS%<!+$x+<Ef9!u=%<@f?!#Wn?!tf/S<F!u81o!u;0]!u>+!s]$!xY%!uG-G!xY-G!sM-!sD%HO1S<I!ue$!s1$JO2S<K!tZ5|!uu0H!uu'JQ<I!y,5S<!'UA$<M!#H++ofnO2S<N!z|,<L!tZ+S<O!yU-O!yU&!#uc'S<P!$,S%<!$On,<!$On%<!$On+1;Q<Lf4!vy21!s>$H!w9@!y/1u!y/6RO1S<S!to$!s1$TO2S<U!uW&!uN+<!#u1&<TQ<S!sb'Vf?!u5%W!u5-W!u5&W!u50R!tu5!#3R?!#H7'!{N+<CQ<EQ<@!ub8!yb+!xS+!wk&1foQ<PO2S<!$Q/,<!$Q/%<!$Q/+<!#{52<H!t79U!s},VO2S<!$O_,<!$O_%<!$O_+<R!ujM!#VyBpfoO2S<Z!#6#2p!#6#+D!|L0p!{}%!$je%z!+3c,<[!|L-[!sM-!sD%!$P-,<!$P-%<!$P-,!#6#0!s^$S<]!sZ-!%HI$!s-$!sy'^!$,t&;!u%%<^!#Wc7q!uP0!s4,fE!uP0q!u%%!#rB%zfE!t7,_!uP-_!sM-!sD%!$Nt,<!$Nt%<`!uP;!s^$S<a!sZ-!%%i%<!$O/'S<bO2S<!$qq$<dQ!#XM@sO!#7d&e!}[3G!#7d+!$C2$!'|Q,<fO1S<g!tP$!s1$hO2S<i!#7d+s!}Z$f!}Z'hQ<g!uI'S<j!z`-j!z`&!#fq+<kf=!}Z&ffC!#Rn3<l!#63/!ti/S<m!#7g5G!wo0!sV$!s]$!wo%!uJ-n!wo-n!sM-!sD%oO1S<p!uh$!s1$qO2S<r!tZ5|!ux0o!ux'qQ<p!xC5S<!t0$S<t!$%G%<sf8O2S<!$g'0!#6W$ofCO2S<v!#6Z@!ue+u!w}6wO1S<x!u;$!s1$yO2S<z!#93+sfrO2S<!#q$&<!$EV&<yQ<x!sk'|fC!x6%!#Ma,<!#Ma%<!#Ma+1;Q<w!x/7~!#6fI!zP'<iQ<kQ<f!#5U8!xa'!wR+<t!wH/1oQ<s!x9+S=!%$4'|Q=0!|J%=!$AK'O2S=!#MZ,=1O1S=2Q1^!s1$!uN&<s!#7?2o!th9z!tV+<|O2S=3!t$-3!vM%=!#L?'Q<w!#7?PS=4!#W4?<!$Yh,<dO1S=5!wg$!s1$6O2O1S=7!#|VA<eQ!|}+!w/7f1Q!zh4!z^4!x^B!u=:4!u-$cO!#V:<!tkC!u~&!x?'!#}G'=1!#}G3!u;01!u;g!#}f,!u;oQ=2f!u/~!u/$:1fq!#=Y%!#;+,u!#;%$!#:x-=!%-P,=8!|Z&!$yh'fA!#Mv:rfq!~}%!t1%F!t1,!$-t$!'cC&O2S=9!t1-9!t1&!$B8+=:fB!#=[,rQ=:!#L\B<}!xr$3!#LMJtO!#;g%=!$G_1wfH!#;g+!sL$z!'wn,=<O1S==!u-$!s1$>O2S=?!#;g+tQ1~Q=!#Og&=>Q==!#42+@!#30,@!#30%!#p'+=Af>!uj%=<fD!#LM?!tf/S=B!u81o!u;0]!u>+!s]$!#;d$!uG-!$H#'zQ=C!sM-!sD%DO1S=E!ue$!s1$FO2S=G!tZ5|!uu0D!uu'FQ=E!uu'!#;d,=!u/&I!vV21oQ=H!tP+S=J!y<-J!y<&!#wk'O2S=!#w5,=!#w5%=!#w5'S=L!$%-&=H!$9831!s>$D!w/@!x}1u!x}6MO1S=N!to$!s1$!yh$P!#<g+tfsO2S=Q!{}&=!#w>&=OQ=N!sk'RfD!uE%S!uE-S!uE&!&Yb%!u>&M!t~5!~f@!#<d'!{M+=?Q=AQ=<!uk8!ya+!xR+=IQ=LQ=!#{v2=D!sf9P!x=+=RO2S=!$7{,=T!uH&!&gL'Q=M!uAM!#K{Buft!#4+-I!w|,u!w|%!#~]'S=U!yn-U!yn&U!sE,VfE!#4+,uQ=V!#Ja7v!t9&J!t9,v!t9%!'n++=!$zE,=!$zE%=!&[k+=XO2S=Yf!s2$ZQ!#IJ@x!#4a'[!zb3L!#4a+!sL$zf!%%`'S=\O1S=]!tP$!s1$^O2S=_!}1,x!zX$!#NI&=^Q=]!|p,`!x/-`!x/&!%bC+=afBO2S=b!z[$\fHO2S=!$l~2=d!#36/!to/S=e!#4j5L!#4j/!sV$!s]$!#4j$!uP-f!#4j,f!sM-!sD%gO1S=h!un$!s1$iO2S=j!tZ5|!u~0!$F&&=iQ=h!#4j6k!s,%l!v_21oQ=k!tP+S=m!xg-m!xg&!#aY'O2S=!$E@,=n!vx&!#},+=o!#~k&=kf=!#4j7gfH!#HS3=p!y1<u!y16qO1S=r!tr$!s1$sO2S=!#Kz&=q!x>%!%4#N!#3v+!zb'=_Q=aQ=\!tw3v!sF'!xp'!wa+=lQ=oQ=k!#3y2!#~#8=t!x,0!#z7&=sQ=r!w3,w!w3-wO1S=x!w6$!$k:'S=yQ=q!#4<>S=z!#4?4S={!#H{?=!#ZS,=ZO1S=|!tF$!s1$}O2O1S=~!#H{A=[Q!|P+=eQ!xP+=tf1Q!wc@!u82Q!t{:4!tl$YO!#FL<!tQ=!u^'w!#H[2w!#H[3=!$hgN!ty4!#HG,!tyiQ=xf!tmpI!#8O'OO!'Z/K!}Y$M!#7d+!#}{$!'nr,>0O1S>1Q1|Q!s1%2O2S>3!#4'+yQ1~Q>!#R]&>2Q>!#3j+>!#vI,>!#vI%>!#vI'S>5fCO2S>6Q1;Q>0fIO2S>7!|t8!#6,$!tl/S>8!u>1o!uA0]!uD+!s]$!#7a$!uM-!#Iw'zQ>9!sM-!sD%:O1S>;!uk$!s1$<O2S>=!tZ5|!u{0:!u{'<Q>;!#7a5>!$Em$>?!v\21oQ>>!tP+S>!$CU,>!$CU%>!$CU->!$CU,>!$CU%>!#r{+>B!#ne&>>!$1o31!s>$:!w2%C!w21S>D!y1<u!y16EO1S>F!tu$!s1$GO2S>H!y13!$hM&>GQ>F!u:,I!u:-I!u:&!#AY+>Jf4O2S>K!t}$E!t}%L!t}3M!|3@1!'a@2>3Q>5Q>0!yx8!ye+!xV+>?Q>BQ>>!s}2>:!tU3N!sW'HQ>JQ>!$f71S>!%82?!#E-4!wB'K!}M,!$}:$f!#Jy+>P!z=%>PO1O!'bsE!wV$z!#D_%N!t#,!$RT$f!$As+>!$@R,>!$@R%>Q!z;/R!x#-R!x#&!$f:+>SfD!z;&QfJ!#LJ4!wZ,>SQ>Q!sE1!v&4!&'d1!#30%5!sN/S>TfB!&'Q%=b!&'Q,>T!'b'5>7!#3r%!sh0UfH!sh'c!sh/U!'b+2!%_q$!'cj3=dQ1;Q=v!u61e!#30%!x'/Q!#7>Lo!wq0]!wt+ufz!sp%!w}0V!#4~,V!sM-!sD%WO1S>X!xB$!s1$YO2S>Z!#4~/z!#4~-!y@$>!#JZ&>YQ>X!#4~6!&~W$>\!yy3oQ>[!tP+S>!#p@,>!#p@%>]!yi/^!yi-^!yi&!&<^+>_f:O2S>`!x%$[f?O2S>a!|T1S>b!sD$WfJO2S>c!#9;;z!vt0u!{g6dO1S>e!t{$!s1$fO2S>g!uY2>d!v:'fQ>e!u@,!%9a,>!%9a%>!$Z|+>if5O2S>j!tz$d!tz%!,1U1!#4sC!w}'>\Q>_Q>!%E91S>lQ>!$gI8>gQ>iQ>d!t>?!}84!#G<%!zqFuf{!yY/{Q!#u%'O!{'0!sL$!sS$!{'%!#~d+>m!{'-m!sM-!sD%n!y]-!$G1$!s-$!zW7!$#{$>p!w|,!t]'>o!s|+S>!$D4,>!%dD%>!%dD->!%dD,>!%dD%>!$iq'S>sf;O2S>t!x=$of@O2S>u!x/5>nfK!#5`>!we&pQ>sQ>!$E&2>n!#5zA>?!whB!uy'|Q!#yi-!s4,fP!wf0!$br%!%3N%zf!$xQ+>v!wf-v!sM-!sD%!%8c,>!%8c%>w!wf9x!sa+S>!$DR,>!$DR%>!$DR->!$DR,>!$DR%>!#52,{f<!#9g%xfA!#@|6!v#'>{Q>x!{UB!#8}2!xI%s!#8}0|f:!#8}%>!&>:->|!#9g6u!y3&!sh0}f?!sh'!'tm->}!#9gI!#5D%!'v9B>c!#5k%!tK0~fI!tK'C!tK/~!tKKD!s|$N!tK3=t!zGJ!}B%!~v-!#3A%!~j/?!#vO,?!#vO%?!#vO-?!#vO,?!$E'%?!%`>+?!,&5&Q?0!}4A?2Q?0!#?nQ!#7g$i!vv0?3!'z2'>K!vv-?3!w`7k!sh$d!sh14!w`,L!sh/4!w`KM!s|$O!w`2!saG!#42$!#Qh4=y!#QTE!sO$z!tDG=}g01KUS?5Q!#bU$O6Q=|g01M4S?6!s:,1wQ=ZQ=~O2g01NRS?7!sB$Q=~O3O6!#eI%vfuO2S?8!tM$XfFO!,jH$6i2<1E!tV$<i2=3ob9!s3$=!&iq$n201!u3$10121125000i2>1e!tq$>Q=6Q?5Q!$-g$O6Q=5Q?6!s5,1wQ<dQ=7O2Q?7!s=$Q=7!tb-qfp!z5%<b!%/V$f0O6!tZ'?3ob8!s3$?!tZ=!tU&1~Q<0Q<7!ux$P4S?9Q;~f1Q<!t<%1zQ<0O1g01QUS?:!sB$!to%|!s?'S2S?;!s?-oQ;xQ!$OL&g01TPS?<Q;w!$T`$lO1!t#%|Q;xO1Q?;!sA$!uk';T!#7f+Q?7Q;S!$_2,!uu,lfkO2S?=Q1;Q;Rf<!ux3@3ob7!s3$@!uxD:wQ?5Q!%1~$O6Q:vQ?6!s5,1wQ:UQ:x!t]%:Tf1Q:x!tX-gffO2S?>Q1;Q:Sf7!tX3A3ob!s3%A!wRG1;Q9zf2O2Q9{O2Q?9!s5$Q9{!tA$9AQ?:!%rA%O6Q9F!s5$;!s5&1zQ9IO1Q?:Q!%o2$O6Q8_!sI$8!sX'@Q?;!sg,1|!sX&;!sX-^!sI$!sX'1oQ9EQ9GO2Q?<!t:$Q9G!x0%~Q9?Q9B!tu%8Af2Q9B!s@'8]Q8`!s@&8f2Q8`!vR%!~l7!#\A$cO!#le%??!vj$!&ro'!sK&!&/`&!&>P%!&Jc@?!&BO'!#Df,!%H0-S?A!#8w$!%HQ+]Q!%HT&!&EJ%Q!%H]/?B!t_+!&1c6!%Vf+?C!u+7!&K;$!&1f3hO1!&Es+?D!&1i'h!s7%!'B'$!&@w&;!,AD$?F!ux5!u~9!sHB!&1p3!v/1u!%KZ4?G!u{'!w$'!#7H0!s41S?H!#;H'Q??Q:!x>8=Q!x>F!&m]0?AQ?B!s/$!w27!&Sy%!w2-?DQ!vi01fjf!&5W|?G!tB$!&mS6!t#11!#B63!|,1?H!+5DE8aQ8!'-G085!v^5J!v^08iQ8!+t3$!{17!%LA+?!+Z+-!&Ht,?!'N>7!{8%i!{80L!{8+!%7L$?MQ!{80L!wN~8u!vc$J!wN6!zg4N!+8078aQ8b!uy07}!vz5O!vz4j!tG$!v[81fg!vZ7?LQ!v901fk!v8~8t!tB$!'FTLef!&Pv/f!zw$1S?P!s}0?!&ta$eQ8!,$M/fQ!&Yp$O1S?Q!sW/O!+,'6IQ!&@U&O!#@p$:P!+N71!zG-:!+zU9!wk5R!wk0!zi%!%Jz-!#5S%:!#8\/!#|[%!&Av%!%KL,!t`+!|N7!%7`'!u&6!&QR%!|D4k!|D-!|A+!%$@%!|>-<:!y+~!ux2u!%N:3!ul'!vk'!|a?!&\}72=fhf6O2S?SQ!yc+i!y2'T!tV&2e!xF/!yW%J!sK%!sH%S?U!#x$&g01V0fgfff5!$cX7eQ:{Q5d!xN%?S!#6o,!$aA6eQ8JQ3`O2S?VQ1;Q2=fif7O2S?!#R:-;Q16Q?W!u8,j!tk/Q?V!u-,!#=H$O!{V82eQ;LQ3~!tj%2=fkf9!$0O5=flf:O2S?X!#|,&!vg%mf;O2S?Y!tU,n!t:/!&Q\$!tT&!&[^/!#{['?!,,I$!&nX32=fnf<O2S?Zf3O2S?[!v[$Zf!#PS/\!'ZI-?Yf!'ZI0?\!#:n6[!&n_B2=fof=O2S?]f4O2S?^!#7>1?]!uf,p!w=1^!ug,<Z!w==!t4%qf?!'Ma=!t-%s!zi%_O1!s}'!+`3&?`!z>-WTS?afrfq!zA:fQ<!zA-_!zABfQ=Q!zA&b!tz$?ft!zA%c!zA32>Q?c!tk%?bO!yt3fQ?8!yt,?fv!yt8?fw!yt%!$nP$?e!ux0x!yz%f!t3$!#4K$!yR&!sh&>Q?dO1S?g!tA$s!s:'f!&wi$!sR&!y<%?gO2!sC$eO1Q1?Q!t@%!&v=$2!sn%!s-$eO1!yQ$fQ19fwfvO2Q4t!#Mj-!s+$!#Sk+!#3|&!#Mc3!xV$rf@O2!v^%hf0!t<%!yW+s!y<'0121!&XB$5Q?`!|,'h!tX$i2B1H!s9$B!s+$?!tHBBi2C3v1!z:%CQ2eQ?=!u87@!u8E!#;W,g!#;W-R!+ZF$!#Cy-L!#;84i!#7}&!#9],!%]y-!sq$y!sq+!#:h6h!#:h=!#KL%!#:h3l!#:h6l!#:h3!#4B$!s3$!#:hz!%N<'u!%`i3!ul'!vC'!#DK@j!yP/=!&Y3+!#:P&!yW2U!yW'j!yW$!yR-!#UYBBi2D3v1!s3%DQ8QQ?:!,e2$!#W0$3@Q8[O2Q?7f5f1Q8[!#Su$!s?%Y!s?-Y!s?/R!s?-R!s?%;Q1of?f7O2!~@%k!uX-!#FE%7Q!&lz$!&rH18FQ!&l0%!#Si&!&ig%!&nsI!&nS&!vR18P!vR'k!vR-i2E3ob5!s3$E!|=2!vY6F2v!tS%FQ16Q7SQ7mQ1!'8t+!#ab:73Q?<f8f4f0!v;%6Q14Q7F!tE$7!{q%4Q7M!s6,!~t$G2v8!sh$G!t<$OQ14Q!'Wt'!s5%!'K~&O2eQ!'Wg%!'+54wf!$~D+!,Q]$^!%pK,?lf5O2S?mQ1;Q?!#kO/S?n!#g0'7N!#<j-n!#<j6m!'+KCwf!%vk+!+%K$^!%k>,?!+iY$?p!#=$2!'Z8&!'F@'!'F20Q?p!sG$i!'@r,!'@c0!#=631wf<!tX,<!tX%!$~W'!,,B;2Bf`!tr%q!yj$!~r&Q2i!&|U,!&|F&S?r!#=Z,Y6f_f^!#=W9iQ7b!#=W+q!#=WAiQ81!#=W%sQ1;Q2Bfa!#9w$t!#=W2?!+17$>Q2?!'a$$!#@[+s!s@'fQ6!'wm/!#=|1iQ7J!#=|+Bfc!#=|7Bfd!#=|$u!#Dr-Bfe!~\%vQ15Q!#O2&!#Dg$!#Ng&!#D[+uQ!z~82Bff!#D[$w!#D[$x!vD$w!zh1y!#D[/v!#D[2y!zo7x!#D[CBfg!#D[$z!#D[${!zY3z!v~,h!v~1{!v~,!#K2$!#D[<Bfi!#D[Ek!z8%|!#D['!#X%$O1S?!'\e+?afjfi!#DV;;L!y},|!y}BfQ?=!y}&~!tu$?fl!y}$@0f!#DV4@0!#B<%~O!#DV4;d!#DV-n!#DV9o!yX$@!-kj$@2!us0p!y^$@3!#DV=@1O1S@!#d4$!#DV&@3!#DV5@4O2!sC$2!#DV$!t@%!#DV'@1!u@%@!~j$eQ2fQ<N!#B>6?!#DPGBfj!#DP'@5!#DP3kf!#DP6}!u#&@5!#=w2!#C[B!#;C$F!}n$c!u+7A!u+G1wf!&aZ+!,Xx$^!%su+f9O2S@6!uB/B!'7A+!'73+!uI0r!uI'6!uI3!#<gC!s+$GQ16Q6qQ1;Q6of!'_q1S@7!#<k:!#<[$6!tM%!#<['1!'dL$^Q!'t:$!'a6'@!$HD1!s\,O2ei2H2v!'v<$HQ5aQ?5!-#}%@8O6Q6~Q?6!#B&170!#AP+70!#AP'Df;fB!y&'9!vf-!'m7I!'oQ8!u9&!'i@$!'ng&!#FB57!w`16!z'+9!#AP/I3ob!-z,$I!#APDJ2v!#;=$JQ1DQ3@f<O2g01ZWS@:f5f1f<!us+Qf!%<b$]Q1^!,n+'\Q1_f;!+@h&!#<x$!#Gn'S@;!vB/<!s+$:!y|76D!uB';!uB0K3ob!~c%K!uBEL2v!'<Z$LQ5aQ!xJ$5bg01\!x]+<O6Q1QQ3@Q5c!u^$]TS@=!xT$5c!u_%!#Kv'Xf<!+h4&;Q1ZfKf<!#?H%1!#LE-!+h[$7O!+h[$!,1k=Q1;f<f8!$+7/000S@>!vB-!+_$%V!vB75!#Q5&@>!vB0M3ob!#6S$M!vBEN2v!|A%N!|o&4[!|o55Q4JQ!,5=C!|o0O2v!#Nk$OQ1XQ3@O1Q4|!|c,ZQ2]Q3@O2Q4}fDfC!#;/$!yo+=Q1R!%Cc$!#4Q$?!v1-!,?j3fF!#@9&!,Hy'1!tv6!,@^%!|H74d!vh'?!vh0P3ob!uO%P!vhEQ2v!'Bk$QQ16!,_6%1Jf2!,KZ$@@Q14Q!-&q&!xp&!,u@$!sA&[!sA/O2eQ1I!,u0$!,ik+@A!un$!']=/2Ef>Q2Ff>O!,i|&=!}A&_!#JB$af!%%q$2O3S@!-$x$7fCfAf?f0f:O5S@!+<G$2Q1nf9!,aj&!v_3!t<&!sg&8fCQ2Tf?f0Q4tO5S@D!si+Q3~!sj9O2f0!,cG$fAf@f?!,kL$f5!#M^'@C!w1$2!z8'@D!s6,!w[$!vz+wQ40!v@$!#>q%!'i5$5Q!'U3,f9!'U2+7gQ2s!'Sq'2I!,dC$@EO2S@F!#?f'!'Tr'!sv'!s,$O3Q@F!#Eg&!s8%!'T~&@EQ!'Ts02I!'Ts+3aO1Q1?!,|=$!uY%3xQ41O2S@GeQ@G!#;'<FQ1GQ@A!-0sF1!xH,H!y[$!-0d&!-0W2!s|,!sO&!,{d:!#<l@3S!~{5GQ1PQ!,};-!-2N$!,|nK!#3=/R2v!t@%RQ5bQ!#7F,!-%V&Q!#7E%!s6&!#<w+8f6!#9[&I!#WI-!-#P4!-2w$!-5'4!-'l%!-4V+!-@bR!#3Y-3_!#3Y&I!#3Y/S3ob!#?s$S!#3YDT2v!s2%T!-|%%2f1!#H@$Q@:f2!sg$!#W-+2L!wc1!-`Q$!-Xd&!w/2U1!'T[$UQ1lQ1:O1g01_6!/<b$O6Q1u!s;'`S!s;,j!s;'b1!s;,y!s;'cO!s;,B!s;'dm!s;,!/;b$1fIS@Jf7O1!/;f0!s:%!/;jUi2V2I!#eN$V!s+$6f0O!sB%6o").
Qed.

Lemma dolen_rel0 : forall k x w s here f ob,
  SR (dolen_bk k x s here f) (dolen k (xwin x w) s here (fset_ob f ob)).
Proof.
  induction k as [|k IH]; intros x w s here f ob.
  { cbn [dolen_bk dolen SR]. symmetry. apply fE_ob. }
  cbn beta iota delta [dolen_bk dolen].
  repeat peel.
  all: first [ leaf_rel | apply dodist_rel0 | apply IH ].
Qed.

Lemma fast_trip_rel : forall x w s f g, fE f = fE g -> SR (fast_trip_bk x s f) (fast_trip (xwin x w) s g).
Proof.
  intros x w s f g E. rewrite (fE_eq_ob f g E). unfold fast_trip_bk, fast_trip.
  repeat peel. apply dolen_rel0.
Qed.
