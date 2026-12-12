(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBLogicS LBReadB LBDrv LBPrim LBInst LBBase LBHandle LBCore
  LBOpen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_LBHarness () := KReplay.lz_vm "#$?|I47Corelib4Init9Datatypes4list00!sF=prod00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6GzInst4GzSt4gptr!tF,7Numbers7BinNums1Z!td>6option00I!tfi2Gz6GzDefs4gzst00C:!s~h7PlainE0!un&9GzModelsL3GDS!u2j3GzH:GzioDecode3gop!u6t4GzLB6LBOpen7rw_mode!t1w9LBHarness6gop_ok!t3w8LBHandle9hinv_pure!{e=bool!{el3GzM9M!uX&P8run_op_p!t+j4Spec5Monad1MI!}gu3GSt!ypy!wX+4gops!#3ru5hzops!u1~le4hinvC!y^;3fst!tM~le6ybound!{/25Logic2eq00K!#6JB1!tn~le6hshape!t2z!u]$S;mspecLS_pr!t7tSpec6LB_Raw7LBUDGET!#6byInst3QIp!yb=app!wr~le3hbo!wo~cS7!wo&K!#;H|1!u7~cS<!z$'bindC!#?jk7GzWrite6gzputc!#8ft4mretK!#Cr@1C56Stdlib6ZArith6BinInt1Z3ltbK!#C7>1!~=~!~=-retI4ELinuxProcessSemantics?!s<25State5Mode!#=]l2Gz5GzOps5g!xnq!s|%4gret!#?XlH;Gzio!#B5&!#?Z$!#EQyvla00!~3~2!yv~!yv-seq!wEz:h_vla_openK!t0y8vla_init02!#3Et5m!#5F~sC!yPx8upto_nul!#I[<unit!#I[n!wX0;!xb%closeC;!z~u!#MJ+;WithCeiling>!tB+_hinv!}K~3!x~u8gzfwrite!#:%<eqb!uJ~4!}T~!}T%3!#Paw4vsz1!wVm6GzRead6gzread!z{~!z{2=!#5{&!zz~!zz$5!#=RoLib6gzseek!u%~6K!#WR@2!tJ~7!yqwgetc!u&~8!u&t8gzun!u+~gop09!w0zs!u&~:!#8Wt;gzsetparam!u0~0;!u0u7gzflush!u+~<!#<gwprintf!#ABy5FMT_DK!#nK@2I!#7;nOps6gz_arg!#Kak!t#41!uHB1!xt~=!wq~_F!vP{2!u+z:f32_to_f64!w:~>!w:~_C!u/~?!u/~_S!yC{3!v0~@C!t&x:no_percent!u3~A!#F=r8gzoffse!u'~0B!u'vrewind!u'~!}K~0D!#Exvdirec!x5~0E!x5vbuffer!u'~F!t&~G!v/s:gzclearer!v1~0H!#5Wl!#W/,9vsz_fread!{Ct7gz!t#$!v2~I!t&~J!#I+oClose7gzclose!#}yC2!$25}:!tS&_LS!#z;~e:hinv_introC!$${66eq_i!$%?95False!$8f3!sC%4True!$%^3!sB/1!t?89!s{$_!#9v~p0K!t&~L!t&~M!t&~N".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


(** ** The decoded operations *)

Definition gop_ok (o : gop) : Prop := match o with GBuffer sz => sz <= 8192 | _ => True end.

Lemma lor1_small : forall b, 0 <= b < 256 -> Z.lor b 1 <= 8192.
Proof.
  intros b Hb.
  assert (H : forallb (fun n => Z.lor (Z.of_nat n) 1 <=? 8192) (seq 0 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat b) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. apply Z.leb_le. exact H.
Qed.

Ltac dsimp :=
  repeat match goal with
  | H : Forall byte8 (_ :: _) |- _ =>
      let Hb := fresh "Hb" in let Ht := fresh "Ht" in inversion H as [|? ? Hb Ht]; subst; clear H
  end.

Lemma dec_op_body_ok : forall sel d, Forall byte8 d ->
  gop_ok (fst (dec_op_body sel d)) /\ Forall byte8 (snd (dec_op_body sel d)).
Proof.
  intros sel d Hd. unfold dec_op_body, byte_or, byte_map, size16_or8.
  repeat (match goal with
          | |- context [match ?l with [] => _ | _ :: _ => _ end] => destruct l
          | |- context [match ?z with Z0 => _ | Zpos _ => _ | Zneg _ => _ end] => destruct z
          | |- context [match ?p with xH => _ | xO _ => _ | xI _ => _ end] => destruct p
          | |- context [if ?b then _ else _] => destruct b
          end; dsimp; cbn [fst snd]).
  all: split; [cbn [gop_ok]; first [exact I| apply lor1_small; assumption| lia]| repeat first [assumption| constructor]].
Qed.

Lemma dec_plan_ok : forall d, Forall byte8 d -> Forall gop_ok (p_ops (dec_plan d)).
Proof.
  intros d Hd. unfold dec_plan, dec_mode, dec_op.
  destruct d as [|b0 d1]; cbn; [constructor|]. dsimp.
  destruct d1 as [|b1 d2]; cbn; [constructor|]. dsimp.
  destruct (dec_op_body (b1 mod 26) d2) as [o1 d3] eqn:E1.
  pose proof (dec_op_body_ok (b1 mod 26) d2 ltac:(assumption)) as [O1 F3]. rewrite E1 in O1, F3. cbn [fst snd] in O1, F3.
  destruct d3 as [|b3 d4]; cbn; [repeat constructor; exact O1|]. dsimp.
  destruct (dec_op_body (b3 mod 26) d4) as [o2 d5] eqn:E2.
  pose proof (dec_op_body_ok (b3 mod 26) d4 ltac:(assumption)) as [O2 _]. rewrite E2 in O2. cbn [fst] in O2.
  repeat constructor; assumption.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.
Context {ISof : Type -> Type}.
Variable i_init2_of : forall (St ptr : Type),
  (Z -> Monad.M St (option ptr)) -> (option ptr -> Monad.M St unit) -> (ptr -> Z -> Monad.M St (list Z)) ->
  Monad.M St (ISof ptr + Z).
Variable i_inflate_of : forall (St ptr : Type), ISof ptr -> list Z -> Z -> Monad.M St (ISof ptr * Z * list Z * Z * option (list Z)).
Variable i_reset_of : forall ptr : Type, ISof ptr -> ISof ptr.
Variable i_end_of : forall (St ptr : Type), (option ptr -> Monad.M St unit) -> ISof ptr -> Monad.M St Z.
Variable ibl : ISof gptr -> list (gptr * Z).
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable out : list Z -> Monad.M GSt unit.

Local Notation gops := (gops i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation hinv := (hinv ibl).
Local Notation hops := (hzops out).

(** The inflate model's blocks: bounded, and freed by inflateEnd (gzclose_r). *)
Hypothesis I_BND : forall i, (length (ibl i) <= 6)%nat /\ Forall (fun xb => 0 <= snd xb) (ibl i)
  /\ szsumG (map gpz (ibl i)) <= 131072.
Hypothesis I_END : forall X i, mspecLS LBUDGET (QIp (ibl i ++ X)) (i_end_of GSt gptr g_free i) (fun _ => QIp X).

(** The adapter's line on stdout keeps the live list. *)
Hypothesis OUT : forall X l, mspecLS LBUDGET (QIp X) (out l) (fun _ => QIp X).

(** The calls, at every mode. *)
Hypothesis HPUTC : forall Y md f c,
  mspecLS LBUDGET (hinv Y md f) (gzputc gops gfuel f c) (fun r => hinv Y md (fst r)).
Hypothesis HPUTS : forall Y md f s,
  mspecLS LBUDGET (hinv Y md f) (gzputs gops gfuel f s) (fun r => hinv Y md (fst r)).
Hypothesis HFWRITE : forall Y md f buf sz n,
  mspecLS LBUDGET (hinv Y md f) (gzfwrite gops gfuel buf sz n f) (fun r => hinv Y md (fst r)).
Hypothesis HREAD : forall Y md f len,
  mspecLS LBUDGET (hinv Y md f) (gzread gops gfuel f len) (fun r => hinv Y md (fst (fst r))).
Hypothesis HSEEK64 : forall Y md f off wh,
  mspecLS LBUDGET (hinv Y md f) (gzseek gops f off wh) (fun r => hinv Y md (fst r)).
Hypothesis HGETC : forall Y md f,
  mspecLS LBUDGET (hinv Y md f) (gzgetc gops gfuel f) (fun r => hinv Y md (fst r)).
Hypothesis HUNGETC : forall Y md f c,
  mspecLS LBUDGET (hinv Y md f) (gzungetc gops gfuel c f) (fun r => hinv Y md (fst r)).
Hypothesis HGETS : forall Y md f len,
  mspecLS LBUDGET (hinv Y md f) (gzgets gops gfuel f len) (fun r => hinv Y md (fst r)).
Hypothesis HSETPARAMS : forall Y md f l s,
  mspecLS LBUDGET (hinv Y md f) (gzsetparams gops gfuel f l s) (fun r => hinv Y md (fst r)).
Hypothesis HFLUSH : forall Y md f fl,
  mspecLS LBUDGET (hinv Y md f) (gzflush gops gfuel f fl) (fun r => hinv Y md (fst r)).
Hypothesis HPRINTF : forall Y md f fmt args,
  mspecLS LBUDGET (hinv Y md f) (gzprintf gops gfuel f fmt args) (fun r => hinv Y md (fst r)).
Hypothesis HOFFSET : forall Y md f,
  mspecLS LBUDGET (hinv Y md f) (gzoffset gops f) (fun _ => hinv Y md f).
Hypothesis HREWIND : forall Y md f,
  mspecLS LBUDGET (hinv Y md f) (gzrewind gops f) (fun r => hinv Y md (fst r)).
Hypothesis HDIRECT : forall Y md f,
  mspecLS LBUDGET (hinv Y md f) (gzdirect gops gfuel f) (fun r => hinv Y md (fst r)).
Hypothesis HBUFFER : forall Y md f sz, sz <= 8192 ->
  mspecLS LBUDGET (hinv Y md f) (gzbuffer gops f sz) (fun r => hinv Y md (fst r)).
Hypothesis HCLEARERR : forall Y md f,
  mspecLS LBUDGET (hinv Y md f) (gzclearerr gops f) (fun r => hinv Y md r).
Hypothesis HFREAD : forall Y md f sz n,
  mspecLS LBUDGET (hinv Y md f) (gzfread gops gfuel sz n f) (fun r => hinv Y md (fst (fst r))).
(** gzclose_w's two calls (LBOpen). *)
Hypothesis HSEEKP : forall Y g, mspecLS LBUDGET (hinv Y GZ_WRITE (Some g)) (gz_seek_pending gops gfuel g)
  (fun r => hinv Y GZ_WRITE (Some (fst r))).
Hypothesis HCOMP : forall Y g flush, mspecLS LBUDGET (hinv Y GZ_WRITE (Some g)) (gz_comp gops gfuel g flush)
  (fun r => hinv Y GZ_WRITE (Some (fst r))).

(** The harness's own actions keep the handle invariant. *)
Lemma vla_open_hinv : forall Y md f i,
  mspecLS LBUDGET (hinv Y md f) (h_vla_open hops i) (fun _ => hinv Y md f).
Proof. intros Y md f i. apply frame_hinv. intros X. apply g_vla_open_LS. Qed.

Lemma vla_close_hinv : forall Y md f, mspecLS LBUDGET (hinv Y md f) (h_vla_close hops) (fun _ => hinv Y md f).
Proof. intros Y md f. apply frame_hinv. intros X. apply g_vla_close_LS. Qed.

(** ** One operation, at most two *)

Ltac hrun Ho :=
  repeat (first
    [ match goal with x : (_ * _)%type |- _ => destruct x end
    | progress cbv beta iota
    | eapply mspecLS_seq; [apply vla_close_hinv|]; intros ?
    | eapply mspecLS_bind; [apply vla_open_hinv|]; intros ?
    | eapply mspecLS_bind;
        [ first [ apply HPUTC | apply HPUTS | apply HFWRITE | apply HREAD | apply HSEEK64 | apply HGETC
                | apply HUNGETC | apply HGETS | apply HSETPARAMS | apply HFLUSH | apply HPRINTF | apply HOFFSET
                | apply HREWIND | apply HDIRECT | apply (HBUFFER _ _ _ _ Ho) | apply HCLEARERR | apply HFREAD ]
        |]; intros ?
    | apply mspecLS_ret; intros ?s ?mo ?H; exact H ]).

Lemma run_op_p_LS : forall Y md f o, rw_mode md -> gop_ok o ->
  mspecLS LBUDGET (hinv Y md f) (run_op_p gops hops gfuel f o) (fun r => hinv Y md (fst r)).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_LBHarness ()) [] "#%Tkp%1p%2p%3p%4p'2g0000S10g000PS11g0010S12g002HS13O2S14O1Q13g002fS15g003HQ!sH$4`S16p,4ISofQ12O1O3S17O1S18g006DS19g007`f2O1g009CS1:f1!s2$:hp,4CE__!se&p,3iblQ11Q!sb$<OS1;O2S1<f5f4f3g00<oS1=g00>MS1>g00?aS1?O1Q12Q!tS1g00A:!t+3:i_init2_ofp,<i_inflate_!sB&reset!s3$8i_end!s1$9vsnprintfO7S1@g00B\S1Ap,3outO1p,5gfuelf3f2O9Q1<g00D5S1B!uP7f6f5g00EWS1CQ18Q1;f0O3S1DO6i201rpB0120g00F4f5O1Q17g00GXS1EQ18!sa$H2S1FQ17f0O2S1GO3g00HTS1H!t6&f7f1O3pB1000i211gpB1121g00J8Q1?g00KaS1IQ1<Q1=Q1>Q!v\9Q1@Q!uZ65f4O9Q!uR:7f6f5O6g00MDS1J!sJ&g00NcS1KQ14g00O@S1L!s]15O3f7O3O2!tb$!t%98f7Q1DO6!v>%Q19Q1:f0!xS$PaS1MQ1?Q!uK&!sg99f8f7O6S1N!umW7f1!xI$!t+;:f9!tm-S1OO6i222Ho!wC$2f4Q13Q1:g00RFS1Pf0O!{e%SbS1Q!u2'1!y#$!|y$R!y]%UL!tx@!tm+8f1O8S1SQ1R!sm+!s`%Q1<O2S1Tf0g00VeS1U!s;%g00X<S1V!zB&1g00X\S1W!sN$Y9S1XO2O4S1YO3i232x0i241fn2001123000120124!uc$Zi251x!uq$5S1[!vB>f8O6S1\!tu$!sK9;f:Q!|$&3!|$%]!vt,^!wH>!s_$!wH-_p,5HPUTC!tF%f1O4!v<1!yIE<f;Q1]O6S1`Q1Z!sO>=f<!tJ0aO6f0!t6%g00YWS1b!t;-Y!sm;?f>!ur+Q!wa&3f1f0O4S1cO3S1dO6S1e!tX>@f?!tX0f!~P%[@S1g!sZ;Af@!tE63f2O4O3S1h!tP$8f0i261H!t#$6i272mo!s2$7i281s!s1$8S1iO7i291z!s6$9i2:1!sL%:!sk$2i2;1p!y[&;01012112:!sP$<1a!sP$<S1jO;!we1\g00\6S1k!}nBR!sT$!{l2!{a%]LS1l!seB<Q1YO7!{J7!{B'mO9Q1_O6e!tn5^aS1n!#3^S8Q1Pf1O1!s~:!#4YV!sy3!u2$2i2=1c!s1$=!#65%`?S1o!#4B$a[S1p!#4B'c7S1q!tT'0Q13O1!#37$d`S1r!t^,!tI+g00fB!tA$3S1s!sZ'g00gdS1t!sp$!#4~%i<!#4~H9g00jUS1u!tc$8S1v!xB4Q!t$$g00l4S1w!t,%lT!tl6O2S1xQ1wQ!#5Q&!{J';f2Q1Wf1Q!#5B&yO3pB!#A>$zO5S1{!#5E8|!x|'}O5!{^%!wp$\Q1_g00n7S1~!#5B%3S20!va,!#86'!ze%vQ1}!#4{=f9O6S21!sT$`!~,&22!#4\B!~Y,23!#5W%S!st%Q!vk&!#5\S=f<!#5\$24Q1|!sO>>f=!tO05!#5\+Q!yg,w!sh$xQ1z!#4r?dO6S26Q26!t?>Af@!t?07Q1~!sd'3S28!t;$!#6x-y!#5YP2f1O4S29O3S2:O6S2;!t[>BfA!t[0<!tF$!#6s;CfB!t@64f3O4S2=O3S2>!#6v&!#6q$!#6k$!#6f%2?O7i2>2a!sC%>O;!s-$9!s+$!#6j%!#6e6!sT0<!#6e3Q!#6`C!~m+Q!~G,Q!#7>I!}z7!s`C!yD+wQ!#7eFyO7!}x%O9S2@!}u01!#7p-O!v$%8!#5z%S2AeQ2A!#6|ip!#6|6?1v!s1$?f0O1!uv$3Q!#6}%100S2Bf2!w}$!vn$!#6|4!w50!#6Q-11!#DQI0f4f3f=O:S2C!#6K9!w51!#6+4g012g!#6-+2D!#6-'2EO5!#6'72F!w7%S2G!#6'+!#3E;f<O6S2HQ2H!|w>?f>!|w0IQ1~!sc&3!#6k:2CQ2G!sw>f=O6!#Ek=@f?Q!#E^+Q1fp,7HFWRITE!sd%!v|%!sj&!#6ZMAf@!t#$Q2FQ2<!#6-?2E!sk;DfC!#6-%JQ2J!t<>EfD!vX0KQ1~!sd'3!#6'22D!sm?2:O!#7@>FfE!t80L!#5c@GfFQ!#5F>!~4$!#5=j2H!#5=~Q!|l8!#5=p2D!#5=+!#5:G2IO6S2MeQ2Me!v&4!#5:T<Q2Bf!#;e$3!t+&!#5>%!s+$?i2@6nitem!#J5$@i2A2s!#J1$A!#5=&!v:$:g013DS2N!#ER$!}l-!wG-!#EH814`S2Og016!#EP$1S2PO3S2Q!#5}2!#Ax$!s:%O2S2!#65%7\!#E`If2O8S2SQ2R!sr1!xH&!xV-1Q!#D`';!#5[-i2B1l!wn3;12BS2T!wq%S2UO5S2V!xC%Q1\!t3+21!#6`&WQ1_g0194S2X!#E5$Q2PO4S2Y!#5K4!u[$Q2SQ2UQ21!s5$!}/9<f;!#?l,C!uU-f0O3O3S2Z!#5L'!#E#$READ!#E#$f2O4!v46!#E#H2ZO6Q2TQ!#DS&!sg-!#6=R!u58Q1V!uC0f1O4!uG%[O6!}T3!w|8!#76$1!#F>UDfC!tdHQ1cf4!te'\O6S2]Q2]Q!#7=+2\!#7=4!#FB<EfD!tEI29f5!tE'^O6Q!#7DF!t#I=f7!t#'_!#7tqB!s+$;!sL9;!sF'>!#FQ2!tv'!{e<f:O6S2`!|t%f0O1S2aQ2VQ23!#5'&!#GM`!#4?-!s\B!}l,!#3qE!#F\';!#8H-!#3l6!#3i$O9!#9$&!#Fp%beQ2b!#Fph2N!#Fp4!#8<%!#Fk,:g01:lS2c!x2%O!#C'2g01<H!tL@f:f2f1O8S2dQ1[Q2`Q1RQ24!#4N$S2eQ1ap,7HSEEK64!xK%!sW$5Q1!#BuP>f=!#Bu$1ZQ2I!#Bu-!#`VGAf@Q1dO6Q!#OkGh!|8D!|0I<S2f!#@y2`!#@CJdQ!#]r$a!#\r22`Q!#]mU:Q2c!wA$2S2g!s~<=!s~W!su+!y~%i2C6whenc!s6%Ci2D6offset!s6$D!vS%!z<%=_S2hO1!x41!#LL&6g01?;S2iO4S2j!wx;8f7f6O6S2k!yU>9f8!#F|/l!xtA!#hn%!xs=!vW1k!#DQGjO7Q2lO6eS2m!sf4!x?U6Q2hO9!sx%!su4=!su`!x6%!wh%?[S2n!~x7A7!#C5H6O7S2o!~N1Tf0!#R+51Q!xY%pO3!#Qp59S2q!tg$5S2r!u[$R!x\@!#nc+2sQ2lp,5HGETC!yF&3!#4/R:f9!#O~%qQ1_!#4/92p!#B@>!#4/$5!z9A?f>!#4/ot!#4/2k!#4/J!wz7!{MFp!#kv79!x%'u!y{'S2v!{lin!{lqn!{l3!#;o%BOS2w!#M+3!{s&Ck!{sI1f8O8S2xQ1[Q1\Q1^Q1_p,7HUN!zZ$!#un,j!#@rU!w~%xQ!#o{;!w$W8Q2w!#ovs!sy1!w0%!s+$=!#@-':g01EES2y!#Q@=!#Pj78Q15!s='O1S2zO2S2{!wn%Fa!wnI!#Pr%|Q2{!sz&2z!#_}M!#4w%}!#_t+~O5S30i2E2o0!|,6ES31!|0&32O5S33!#Q/+2WQ1_Q!#Pc7{!u{$|Q32Q21!s5$!#G|;!#JN%2zf0O3S34!#PS1GE!#nT&!#PS$!um/!#5sD=f<Q34O6Q31!#PN'!sb%!#^s4~!sk;@f?!ts+!vj&2zf1f0O4O3S35O6S36Q36Q!#ml+35!#^d5}!#D3?!t/42!#Q?%!#DJI!sf44f3O4O3!#MsKE!#7`A:!sT'!#4}0aQ33!#Lq~!#Lq;!yz'!{p5!#_%q}!#m@,37!#_+5!vX%!#MN338eQ38!#4Fiy!#MNJH9S39!#MN<IU!#3oH!#L}$9S3:!#MV%!#MJ%:HSETPARAMS!#MM/!#Jo\3:!#Jor39!#Jo%3;!#Joo!su,!wG%i2F8strategy!s8$Fi2G5level!s5$G!#Jp&!wa&K3S3<!#=@:LO!w_I!$6~$3=Q2r!#=@,6HFLUSH!$4/F`Q2qQ!$3>-!#DX3eQ1fQ1i!#CXQ3>!#>XZ3=Q2u!#>Xo3<!#>Xs!sy1!xo'H5flush!s5$H!#>a/MiS3?!x[;OES3@!x^Jg01P`S3Ag01R=S3Bg01R]S3Cg01T6!$FY$1UOS3DQ3CO1O3S3EO9S3F!y717HPRINTF!#g6%3AQ3EO5Q!w{^F!w{t?!w{u?!w{7I5valu!s5%I!w{0UoS3G!w{8Q!wvOWKS3HQ3BQ!wl$Xhg01ZA!#n:$Q!wn-IO9S3J!wnAHQ3I!wnaJ!wntG!wnuG!wn7J4bit!#rw$J!wm0[cS3K!wme]?S3LQ!|=%M!wMAL!|=dM!wMtK!wMuK!#Ll@!$,[%^\S3!#w-'!$,WK!waL9g01`8S3O!|P+aU!$9I&!|N0PO9S3Q!#Ud43!#L869S3R!uB$5S3S!$<<3Q!$<+<3QQ3SQ21Q22Q23!y1-!$;2$3OQ3P!#g^=24Q3RQ!$:@A2~Q!$9x$27Q!$9C42}Q2;Q2<Q2?!$$mXS3T!$7/~!$7/<!wd8!#Gi6!#Y}&3U!$6-23VeQ3V!{Fj!#n<:?!{F0bnS3W!{F~Q1ug01dJ!t1%S3X!{;+9S3YQ!z]RY!z]A!t',5Q!xu~!xuAYQ!xG4!#5[iW!#5[tW!y;A:g01ekS3Z!wR03!#C_$gG!t@@f6O6S3[!sU$!#Z<37!#Z<$3\O3S3]!#Y^%2k!sS$N!s5'lp,7HOFFSET!#gX+!#I903\Q1NQ1O!s8$!#V3;!#YJ$!#maJ13Q1\!#{@+Q3]Q1O!#UJ:!#fIF3!tx$!v$%!#T2D3\!#T2+!#e&9!#eyV3Z!#eyo!su,!yL%!yB%h`S3^O!#I{5j<!yBF_Q!#mk$!#mB%7HREWIND!xj+!#jf\3_Q!#ik+!vmi^!vmq^!vm7kUS3`O1Q!#tZi3`!u&q`!u&7m1S3a!xq7nM!#9%H6O7S3b!xy3DIRECT!xygb!xyta!vuqa!#oc9ogS3c!#Sl921C!|oA8f1O7S3d!#o[2BUFFER!#|[,5!#o]]3d!#o]r3c!#;:tc!#b=@:g022\S3e!}/ne!y8qe!}/6248S3f!y108!y1%5T!#6zEg!sU$!#=>30!#=>%hO3S3i!t=$4!u-$8!#~6=f0O6S3j!sT$!#=]$9HCLEARERR!#=_+8!#=_0hQ3j!#=_G2!#=_L8!$,2>0!#q4&!#={$i!#={a8!u<$!ve%!#={Eh!#LL%4!#49pf!z#qf!#495!#4<$26oS3k!#kB5!#Ga,!$K%6Q2Og028K!#i+$O1S3lO3S3m!#K+1!$Jn%29j!#9'H3f2f;O9S3n!$=}G!#S<'!$Er-9!$=}6S3!$px$5S3pO5S3q!#Es&`!t-,!#w6;f;O6S3r!#y=&aQ2X!#m_$Q3lO4!#LT4!$@9$3nQ3pQ3r!$K#=>f=Q!$Jb-5p,6HFREAD!tE%f3f2O5!$JeW?f>!$Je$3oQ1f!$Je^CfBQ!$J65!wB9!sn>DfC!$8F,!$J\?!#zw<FfEQ2\O6S3sQ3s!t<>GfF!%%H/~!sa'!#{'MGfFQ2^!$Zi?HfG!t50!#5L>IfHQ!$Ip~!$IpU2H!#M7-qQ25!#6:;`!#SuN!~g/!s\B!|;+!~OH7!z301!~O=!~L%!#z~-aO6S3teQ3te!uP4!#vYWk!#5S%!#v_/!s+$@!s+$A!#vJ&:g02;CS3uO1Q!$6hi3u!#8ppu!#?q6<_S3vO!#E|5>;!#7uH6O7S3w!#_64!#@/3g02?UQ17O!$?^%3xO3S3y!#dB2E129S3!$^j$5!uc$RQ!%5_'f9O2!#Vq'g02@7!}<3!%:<V3ibl!%:B-p,5I_END!uZ'p,6HSEEKPp,5HCOMP!#AP$f4O@!un1!}4/!u%+:O2Q3zQ1!$@S:3x!sS-=O2S3{!$@D,!s@+?!$1Q$g02A]S3|!#4+7!$21+1;Q!v~%}!#Bc$f:Q17Q1EQ18Q3}Q!%;;$2C!s6+!$7k$7p-0f0g02CaS3~g02D>n10112:000210!s#$i2K1!yY%Kg02DZQ!%<:$1O2f0O6Q!s^$E6Q!%<<+Bf2O3f0O2i2L2H0pB212Li2M1!$,w$M!s+$1!#5h%!#DS>3{Q3y!#4n,!#~AI!#Q5[!{<7!#D^Ex!$Bp4E!#gq'!#Drpv!#3$pv!#3$6EUS40!#Mwl40!u&p!su,!u&/G1S41!u&n1!u&q1!u&7HMS42!u&n2!u&q2!#X982IiS43!#X9&!$VU68!#8=$44!#mJ%1!#Av>!$6z$!#PDK\!}GG44O7!#X6m43!#X6s!sy1!w#%i2N3er!%L<$Nf0O1n01121010N1112=1112?3112A12@12?1112A2112D12C0101!sL+!s<$G12F1112H1112I1112J!sm,!s'$01!s$%!sY$!#6D&A12@!s?'!sA%Nf!u@$!#:<0Q1KQ14Q!%K]27O3f9!$C2%4Q!#:S9!#]f$!#:D$4f3!#8V79i2O2S!%Aq$Oi2P2Y!#D'$PO:!vL'Q2RW!s2$Q!s+$!s>%4i2R2md!s2$Ri2S1Y!s1$So").
Qed.

Lemma run_ops_p_LS : forall os Y md f, rw_mode md -> Forall gop_ok os ->
  mspecLS LBUDGET (hinv Y md f) (run_ops_p gops hops gfuel f os) (fun r => hinv Y md (fst r)).
Proof.
  induction os as [|o os IH]; intros Y md f RW Hos; cbn [run_ops_p gbind gret LBHandle.gops gzops].
  - apply mspecLS_ret. intros s mo H. exact H.
  - inversion Hos as [|? ? Ho Hos']; subst.
    eapply mspecLS_bind; [apply (run_op_p_LS Y md f o RW Ho)|]. intros [f' stop]. cbv beta iota.
    destruct stop; [apply mspecLS_ret; intros s mo H; exact H| apply IH; assumption].
Qed.

(** ** One call of LLVMFuzzerTestOneInput *)

Lemma zlen_GZIO_NAME : zlen GZIO_NAME <= 4096.
Proof. vm_compute. discriminate. Qed.

Lemma fuzz_one_p_LS : forall Y d, ybound Y -> Forall byte8 d ->
  mspecLS LBUDGET (QIp Y) (fuzz_one_p gops hops gfuel d) (fun _ => QIp Y).
Proof.
  intros Y d YB Hd. unfold fuzz_one_p, fuzz_rest_p. cbn [gbind gret LBHandle.gops gzops hzops].
  eapply mspecLS_bind; [apply c_open_LS|]. intros [fd|e]; cbv beta iota.
  2: { apply mspecLS_ret. intros s mo H. exact H. }
  eapply mspecLS_bind; [apply c_close_LS|]. intros ?u. cbv zeta.
  eapply mspecLS_bind; [apply g_vla_open_LS|]. intros m.
  eapply mspecLS_bind; [eapply gzopen_LS; first [exact zlen_GZIO_NAME| eassumption]|]. intros file.
  apply mspecLS_exI. intros md. apply mspecLS_pure_l. intros RW.
  eapply mspecLS_bind; [apply (run_ops_p_LS (p_ops (dec_plan d)) Y md file RW (dec_plan_ok d Hd))|].
  intros [file' stop]. cbv beta iota.
  eapply mspecLS_bind; [eapply gzclose_LS; eassumption|]. intros ?u.
  eapply mspecLS_bind.
  { unfold remove_path. cbn [gbind gret LBHandle.gops gzops hzops h_unlinkat].
    eapply mspecLS_bind; [apply g_unlinkat_LS|]. intros r.
    destruct (r =? - EISDIR_N); [apply g_unlinkat_LS| apply mspecLS_ret; intros s mo H; exact H]. }
  intros ?u. eapply mspecLS_seq; [apply g_vla_close_LS|]. intros ?u.
  apply mspecLS_ret. intros s mo H. exact H.
Qed.

(** ** The adapter's calls, and its target_run *)

Lemma run_calls_p_LS : forall n Y d bad, ybound Y -> Forall byte8 d ->
  mspecLS LBUDGET (QIp Y) (run_calls_p gops hops gfuel d n bad) (fun _ => QIp Y).
Proof.
  induction n as [|n IH]; intros Y d bad YB Hd; cbn [run_calls_p gbind gret LBHandle.gops gzops hzops].
  - apply mspecLS_ret. intros s mo H. exact H.
  - eapply mspecLS_bind; [apply (fuzz_one_p_LS Y d YB Hd)|]. intros rc.
    eapply mspecLS_seq; [apply OUT|]. intros _. apply IH; assumption.
Qed.

Lemma target_run_p_LS : forall Y d cfg, (length Y <= 3)%nat -> Forall (fun yb => 0 <= snd yb) Y ->
  szsumG (map gpz Y) <= MAX_INPUT + 1 -> zlen d <= MAX_INPUT -> Forall byte8 d ->
  mspecLS LBUDGET (QIp Y) (target_run_p gops hops gfuel d cfg) (fun _ => QIp Y).
Proof.
  intros Y d cfg YL YN YS DL Hd. pose proof (zlen_nonneg d) as D0.
  assert (YB : ybound Y) by (split; [lia| split; [exact YN| unfold MAX_INPUT in *; lia]]).
  unfold target_run_p. cbv zeta. cbn [gbind gret gmalloc gfree LBHandle.gops gzops].
  eapply mspecLS_bind with (Q1 := fun a s mo => match a with
                                                | None => QIp Y s mo
                                                | Some o => QIp (optz o (zlen d) ++ Y) s mo
                                                end).
  { destruct (zlen d =? 0).
    - apply mspecLS_ret. intros s mo H. exact H.
    - eapply mspecLS_bind.
      { eapply mspecLS_pre; [apply g_malloc_LS; lia|]. intros s mo H. split; [exact H|].
        apply mal_okP_of; [lia| exact YN| unfold SUMMAX_G; change (2 ^ 24) with 16777216; unfold MAX_INPUT in *; lia|
          unfold MAX_INPUT in *; lia]. }
      intros p. apply mspecLS_ret. intros s mo H. destruct p as [q|]; exact H. }
  intros [o|]; cbv beta iota; [| apply mspecLS_ret; intros s mo H; exact H].
  assert (YB' : ybound (optz o (zlen d) ++ Y)).
  { destruct o as [q|]; cbn [optz app]; [| exact YB].
    split; [cbn [length]; lia|]. split; [constructor; [cbn [snd]; lia| exact YN]|].
    rewrite szsum_cons_gpz. unfold MAX_INPUT in *. lia. }
  eapply mspecLS_bind; [apply (run_calls_p_LS _ (optz o (zlen d) ++ Y) d false YB' Hd)|]. intros bad.
  eapply mspecLS_seq.
  { destruct o as [q|]; cbn [optz app]; [apply g_free_LS| apply g_free_none_LS]. }
  intros _. apply mspecLS_ret. intros s mo H. exact H.
Qed.

(** ** Step 3's fact: the harness as the driver calls it *)

Theorem run_p_LS : run_LS_stmt (fun cfg payload => target_run_p gops hops gfuel payload [cfg]).
Proof.
  intros b cap cfg payload Hcap Hlen Hby. cbv beta.
  apply (mspecLS_conseq LBUDGET _ (QIp [((b, 0), cap)]) _ _ _ (target_run_p_LS [((b, 0), cap)] payload [cfg]
           ltac:(cbn; lia) ltac:(repeat constructor; cbn [snd]; lia) ltac:(unfold szsumG; cbn; unfold MAX_INPUT in *; lia)
           ltac:(exact Hlen) Hby)).
  - intros s mo H. exact H.
  - intros a s mo H. exists []. exact H.
Qed.

End WithCeiling.
