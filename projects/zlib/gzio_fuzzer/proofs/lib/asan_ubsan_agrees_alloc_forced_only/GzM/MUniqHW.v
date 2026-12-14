(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling Decode RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzContracts GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioNodes GzioNodesFO GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MDriver MApiS MSafeFO MHarnessP MHarness MOkP
  MOkPP MUniqP MUniqA MUniqR MUniqO MUniqH MUniqW MUniqRW MUniqOW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWarm.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MUniqHW () := KReplay.lz_vm "#$5dI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3GzH:GzioDecode3gop00!t/o6GzInst4GzSt3GSt00C!u5qM5MOkPP6ospecPI47Corelib4Init9Datatypes4prod00!sF<6option!usq2Gz6GzDefs4gzs!urr!vx/4gptr!ur=bool00I4ELinuxProcessSemantics?!s<25State5Model!vP45Logic2eq!x7u9MHarnessP8run_op_p!t1o4Spec5Monad1M!wO{5gzops!t+|hzopsK!{&C2!wz83and00K!|/A1!xCs6MUniqH9stop_null!tj,7Numbers7BinNums1Z00C:!tMq7!tM%W5HarnW<okP_bind_retK!tW?3!sD=8positive03!z]z4mretC56Stdlib6ZArith6BinInt1Z3ltb!u2@1K!#8o~op!y;u!#7i$:!#7i$_retC!{#78eq_!x&$K!{E<1K!#4\:1!wrz5mbindC!#9'p5GzOps5g!t%|4gret!t$r7GzWrite6gzputc!#@4~vla!#=a=4lis!#?Nt!tO/9vla_byte!#72<!tS%1!ts=uni!tsv;Gzio!#<5%;h_vla_close!~q~!~q$2K!u_A1!u_~s:!u_%openK!t5~8vla_init02!|I~uts!zx~8upto_nul!#9U<eqb!yD~!yD$3!v^z8gzfwrite!#:?x;!#:?%bind!z#~!z#-3!u?s!#H2+4vsz!#>h~!xW$4!#CV~nW8ok_cellP!yfr6GzRead6gzread!vC~!vC$5!#=ytLib6gzseekK!#O{@2!uS~!uS$6!t/~!t/$7!xj|getc!u4~!u4$8!u4y8gzun!u6~!u6+9!wD~!#;Op!#Z&+>Z_STREAM_ERROR!vA~!vA$:!#;3y;gzsetparams!u:~!u:$;!u:z7gzflush!u6~!u6$<!#?W|printf!#F]~5FMT_D!#K0A2I!#9;sOps6gz_arg00K!t+~!#WW~!#WW$=!we~!we%F!v?~g!#K6p!u63:f32_to_f64!wN~!wN$>!wN~!wN%C!u9~!u9$?!u9~!u9%S!ya~g03!v?~!v?$@C!t/}:no_percent!u=~!u=$A!#Hcw8gzoffse!u5~!u5%B!u5{rew!#R\u!u53!}}~!}}%D!#HF{direc!xN~!xN%E!xN{buffer!u5~!u5$F!t/~!t/$G!v>x:gzclearerr!#5<q!#Z7,9vsz_f!#Vw~!#Vw&H!{ky7gz!u5~!u5,I!t/~!t/$J!#JTtClose7gz!#k[~!#k['K!t/~!t/$L!t/~!t/$M!t/~!t/$N".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Section HarnW.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Variable out : list Z -> Monad.M GSt unit.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Variable dvalid : Z -> Z -> bool.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation hops := (hzops out).
Local Notation G := (gzst gptr DS IS).
Local Notation h_own := (h_own dblocks iblocks dsinv obound).
Local Notation wh := (MUniqA.wh dblocks iblocks).

(** MHarness's premises. *)
Hypothesis ROWS : api_rows dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                    d_end i_init2 i_inflate i_reset i_end gfuel.
Local Notation R f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                         d_end i_init2 i_inflate i_reset i_end gfuel ROWS).
Hypothesis PF80 : pf80 vsnprintf.
Variables OB WMAX : Z.
Hypothesis OB0 : forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= OB.
Hypothesis WC : forall k, 0 <= k <= KMAX -> wcost k <= WMAX.
Hypothesis WMAX_nn : 0 <= WMAX.
Hypothesis CAP : OB + 3 * WMAX < WFILE_MAX.
Local Notation hci := (hci dblocks iblocks dsinv obound OB WMAX).

(** The node relation; the allocator, inflateInit2 and the stream's blocks from the warm heap. *)
Hypothesis NS_FO : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep_fo n mo rsp mo' evs.
Hypothesis U_MALLOC_W : u_malloc_w ns.
Hypothesis U_IINIT_W : u_iinit_w iblocks i_init2 ns.
Hypothesis DB_LEN : forall d, (length (dblocks d) <= 5)%nat.
Hypothesis IB_LEN : forall i, (length (iblocks i) <= 5)%nat.
(** 1.4: inflateReset keeps the stream's blocks (MUniqRW's [IRES_BLK]: a 'G' handle's first look resets). *)
Hypothesis IRES_BLK : forall is, iblk iblocks (i_reset is) = iblk iblocks is.

(** The write side's rows with the warm heap. *)
Local Notation UW f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                          d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid).
Hypothesis UW_PUTC_W : UW uw_putc_w.
Hypothesis UW_PUTS_W : UW uw_puts_w.
Hypothesis UW_FWRITE_W : UW uw_fwrite_w.
Hypothesis UW_FLUSH_W : UW uw_flush_w.
Hypothesis UW_SETPARAMS_W : UW uw_setparams_w.
Hypothesis UW_PRINTF_W : UW uw_printf_w.

(** The read and gzlib rows (GzM/MUniqRW). *)
Local Notation UR f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                          d_end i_init2 i_inflate i_reset i_end gfuel ns U_MALLOC_W U_IINIT_W DB_LEN IB_LEN IRES_BLK).
Local Notation ULM f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                           d_end i_init2 i_inflate i_reset i_end ns U_MALLOC_W DB_LEN IB_LEN).
Local Notation UL0 f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                           d_end i_init2 i_inflate i_reset i_end ns).

(** MUniqH's steps that take no allocator fact. *)
Local Notation hci_pre := (MUniqH.hci_pre dblocks iblocks dsinv obound wcost OB WMAX WC WMAX_nn).
Local Notation ok_move := (MUniqH.ok_move dblocks iblocks dsinv obound wcost ns OB WMAX WC WMAX_nn NS_FO).
Local Notation ok_cell := (MUniqH.ok_cell out ns).
Local Notation ok_cell_zero := (MUniqH.ok_cell_zero out ns).
Local Notation ok_vclose := (MUniqH.ok_vclose out ns).
Local Notation ok_close_mv := (MUniqH.ok_close_mv dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate
                                 d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns ROWS OB WMAX WC WMAX_nn
                                 NS_FO).
Local Notation ok_op_none := (MUniqH.ok_op_none strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
                                i_inflate i_reset i_end gfuel out ns).
Local Notation ok_open := (MUniqH.ok_open dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                             d_params d_end i_init2 i_inflate i_reset i_end gfuel ns ROWS OB WMAX OB0 WMAX_nn CAP NS_FO).
Local Notation ok_gzclose := (MUniqH.ok_gzclose dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate
                                d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel ns ROWS OB WMAX WC WMAX_nn
                                NS_FO).
Local Notation ok_remove := (MUniqH.ok_remove strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
                               i_inflate i_reset i_end out ns NS_FO).

Local Ltac gzr := cbn [gbind gret gunr gzops] in *.

(* ------------------------------------------------------------------------- *)
(* Progress (PROG_G): the steps MUniqH characterizes without it *)
(* ------------------------------------------------------------------------- *)

(** gzclose of a handle from the warm heap at it reaches only guarded nodes (its frees from the warm heap,
    inflateEnd / deflateEnd, the write side's flush): proved at the instance (GzMW/MWRowsGUW). *)
Definition uc_close_w : Prop :=
  forall Y i g s0, 0 <= i <= 2 -> wh (Some g) s0 ->
    prog ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (gzclose gops gfuel (Some g)).
Hypothesis UC_CLOSE_W : uc_close_w.

Lemma okP_bind_ret : forall {A B} (a : A) (f : A -> Monad.M GSt B) (P : GSt -> Model -> Prop) Q,
  ospecP ns P (f a) Q -> ospecP ns P (mbind (mret a) f) Q.
Proof.
  intros A B a f P Q H. eapply ospecP_bind with (Q1 := fun x s mo => x = a /\ P s mo).
  - apply ospecP_ret. intros s mo HP. split; [reflexivity| exact HP].
  - intros x. apply ospecP_pointwise. intros s mo [-> HP]. eapply ospecP_pre; [exact H| intros s' mo' [-> ->]; exact HP].
Qed.

Lemma ospecP_of_map : forall {A B} (m : Monad.M GSt A) (h : A -> B) (P : GSt -> Model -> Prop) Q,
  ospecP ns P (mbind m (fun a => mret (h a))) Q -> ospecP ns P m (fun a s mo => Q (h a) s mo).
Proof.
  intros A B m h P Q [H1 H2]. split; [exact (ospec_of_map ns m h P Q H1)|].
  intros s mo HP. exact (progf_ebind_l ns _ _ mo (H2 s mo HP)).
Qed.

Lemma ok_cellP : forall (P : GSt -> Model -> Prop) i, ospecP ns P (h_vla_open hops i) (fun _ => P).
Proof.
  intros P i. apply ospecP_of; [exact (ok_cell P i)|]. intros s mo _.
  change (h_vla_open hops i) with (g_vla_open i). unfold g_vla_open.
  destruct i; unfold mbind, mpick, mret, ebind; cbn [bind progf]; first [exact I| intros bs; exact I].
Qed.

Lemma ok_cell_zeroP : forall (P : GSt -> Model -> Prop) v,
  ospecP ns P (h_vla_open hops (VZero v)) (fun J s mo => P s mo /\ J = vla_bytes v []).
Proof. intros P v. apply ospecP_of; [exact (ok_cell_zero P v)| intros s mo _; exact I]. Qed.

Lemma ok_vcloseP : forall (P : GSt -> Model -> Prop), ospecP ns P (h_vla_close hops) (fun _ => P).
Proof. intros P. apply ospecP_of; [exact (ok_vclose P)| intros s mo _; exact I]. Qed.

Local Ltac nstepP :=
  cbv beta iota zeta;
  first [ apply okP_bind_ret
        | eapply ospecP_bind; [apply ok_cellP|]; intros ?
        | eapply ospecP_bind; [apply ok_vcloseP|]; intros ?
        | apply ospecP_ret; intros ? ? ->; split; reflexivity ].

Lemma ok_op_noneP : forall o s0, ospecP ns (fun s _ => s = s0) (run_op_p gops hops gfuel None o)
  (fun r s _ => r = (None, stop_null o) /\ s = s0).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_MUniqHW ()) [] "#%i5p%1p%2p%3p%4p'2g0000S10g001QS11Q!s1$2oS12Q11p,2nsg004LS13g004lS14g005Ng006kS15p,2DSp,2ISO3S16O1S17g008HS18O2S19Q11g008hS1:g009^S1;Q11f1f3O3S1<pB0000i201spB0120g00:8S1=g00;[S1>Q11O1Q!t7/g00=4p,4CE__!s<,p,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i_endO>S1?g00>RS1@p,3outO1p,5gfuelg00@0S1AQ!v2%Bf0O9Q!v+$Q!v#$@RS1CQ1;Q19f2g00@mS1DQ17Q18Q1Bg00AMS1Ef3O1O4O3Q!vS'4O3S1FO2!vU%!vP%i211r!s1$1O6f1g00BnS1Gg00CLS1HQ13!s~$GO2S1I!tR$!t7%G!t7%E7S1Jg00EUS1KO1O4S1LQ1I!s]+Q!wJ$Q19O2S1Mf0g00F:S1N!s;%!ss'8!tG$GVS1O!sI$H3S1PO2O4S1QO3i222x0i231fn2001122000120123121i241x!u8$4S1R!vB%Q1F!u[/S1S!v]+Q!vX,Q!vS-Q1Eg00HQS1T!vV$!uA$U!v[-5O3S1V!v[1!vV%S1Wg00J2S1X!{\'!uR/!t'$OQ1JQ1KO1Q!uO'YQ1SQ1W!t~+g00KSS1ZQ11f5!s<$!tv&Q1Y!tw2Q1Tf4!tr%!to+0f6O3S1[!to$!{p%L1S1\!sj-!uD,5!uD%]g00LLS1^!sH$UO2Q1^!sE$O2S1_O4f2f0O6i251H!s{$5i262mo!s2$6!t5%O7Q!~J,!sm$SQ!xL,YO3S1`Q1WO6e!sP6g00LfS1a!sU$!ys%N!s2'LO3S1bQ1RO5S1c!si%!sg7NCS1dQ!~H7Q1?!s|%g00O^S1e!sL@LO7S1f!zy1Mf0Q!s]?9Q1QO7!zR7!zM'gO9S1h!u4:Q!u/FQ8!sI;!#32&Q!~}$8Q1gO9!t7<=!t7=!#4'3!yz$Tf0O1!sw'i271c!uI$7f0O1g00RVS1iQ1Hg00T7S1jQ1GO1!u$%TW!}y$V<S1k!s=$O2S1lQ!sJ+!x\/b!w66a!#8B$V\S1m!sx%W<!u4,!t|+O2S1nQ1mQ!#3R42Q1Of!|w,oO3!}j%O5S1p!wt?qO5S!#5c%0S1sQ!#3<JXdS1t!#3<+uO3Q!#30:vQ1H!ut'LQ1q!t2$!s;%!ud&ZES1w!s4$`!sg%S1x!sL'!#3f0Y!s='!#3H%Q!#3CIt!#3C-!#37'Q!#32/!u:$]Q!~y&uO2Q!~o,!~j%!~dD`Q1v!~V9!xs'm!s5$nQ1xO5S1y!sV>r!srD!zA/ZeS1z!yJ6g00\L!{?$3S1{Q1sO5!s~%!}QQ!t9+Q1{!s4,!~&BQ!#3c7!s[>!v;+m!#42BoO7!{G&9S1|!{G01!{G1}O9!ww&9!uo~!uo1g00^3!#4sEg00_QS1~!wf$8Q!tzH!#5,St!#5,&vO6ei281v!t2$8f0O1!w\$GQ1i!}D$!ub-!#4k9!#:I'!#AG+Q1PO4S20O3S21!#529!xH1!#4k4g00a5S22!#4p+23!#4p+!#4m=24O5S!}N&0S26!~v'!#@N%8O3S27!#AL/28!tI$!#56CaRS29f5f4f3O3O1O4S2:!#AP,9O3!#5C72;!#5C+20Q24Q28Q!s;&!uz%w!uz8Q1BQ22Q1P!uw+<O3S2=!#5e%2>!sn'!#5e/2<!s='!uF$27!#5e%9!#5e/2<!#5e229f6f5f4O!#GT00f:!uM&!#5r/2<Q!ur-9f9O3!#5{%2:!#Av'9O2!#6&M28Q2=Q2;!#56628!yK32>O5!sS=25!soD!}{026!st'!sV6!#5Yt!#Ba?20O7S2?!#5|y23!#5|+!#5y=2@!#3},!v7~!v70g00c!#5yCf0f3f2Q1BO:Q!ttH!#5sR29f2f1f0O3!s{'!#5r$i296nitem!#Sj$9i2:2sz!s2$:!sX'Q1Gg00dSS2A!tU,!v&-!#<|9f5S2Bg00g\f0O1O1S2CO3S2D!#6o23!vF$j!#D}&2EQ!#7#'2E!~/$!sE+Q1LQ!#EO&4S2FO3!sI$!sh/!yl&!yz-1Q1pi2;!#DL';!#Pn0<1l!yI3;12<!yI'GO5S2H!#4L&IQ1S!t8,!#6Z$V!#6u0J!sR'KQ!#6~Gi;S2L!#E6&!#E3<2Mg00j\S2NQ1SQ2CO2S2O!tY,H!v#$9Q2FQ2GQ2J!tJFQ2L!#DZ&S2P!#8A,6O3S2Q!tT9R!#8/0xQ2JQ2R!#F;4!s=&!v@&!#7T%6!#7T/!#F;42Lf5!#RX37O3S2S!#FG7!u+-6!u+%T!#7V&P!#7V'6O2S2U!#7YNJQ1`Q2R!#6h7JQ1y!sB:!y,12Q!y,1!y<&f0O1S2WQ2H!sl%i2=1a!sJ$=O;!#F~DQ2DQ2IO5Q2M!#Cg]!}:/!sW=!}?&e!sG?2FO7!}9I|!}40!#7>%!}/?XO9!#7y&!ud~!ud1g00lC!#7RBQ1Bf1O8Q!tpH!#7NS!#L1$!sw&!#7-%!#F>,!#Pn-RQ2VQ!#3jGm`S2Yf4f3O2!~M%Z!~M-!|o$[!~M9\!~86VQ2\!{K+!~8&7!~8CYf5f4!tL%!~:-8O3S2]!~:9!tq,7!tq%^!~:'Z!~:+7O2S2!#QqN2V!~:$\!~:8VQ1c!sB%!s@6h!s@<!#>>DoA!sI=Bf1!#[$+!t1;!y\TY!s|$2!sy'i2>6whenc!yh%>i2?6offset!s6$?!sT%Q!#ci;g010]S2`O4S2a!z-'!yU&2O3S2b!#5C0c!zUH11=S2d!zO%eO3Q1<!zC9f!z+'b!z+&3!z+02aQ2eO3S2g!yn+4O3S2h!yn/!sC+3f3O3S2i!yc'e!yc+3O2S2j!ycOc!#LM+2aO3S2kQ2f!x06c!#F=BaO7S2l!sc$S2meQ2m!sj7!xtTdO9!t_'!#3>-!#HQ3!#kw4Q!xZ%nO3i2@1z!#QO5@!v3$4S2oQ!x]K2^S2p!x]%q!x]>r!#Ob2aQ2cQ2r!xtEqO3S2sQ!xh2sQ!x\,qO2Q!xRS2kQ2r!#377c!#cw22oO5S2t!sV%!sT6!#\5W!yQAn!#hr7!wd+uO9S2v!t_[g014?!#;VEO7Q!t8%w!t8<!z{TpO9!ss'!#;>3!#f:I15\S2x!#f:'2y!#H,=z!#eW72z!t4'!#eWJ2x!#eWD!tW%!#eW&2y!#eWX2z!#dc:c!sB%!s@6h!s@<!xxE7=!xxCf0Q1B!#:j'z!#AHix!#AH&z!#AH&7!#AH&!#QG8!#Pq77Q14!#Pt'1S2{O2S2|!tc$!#Py$|!x8&2{!x8$A!sS,O4S2}O3!sI$3!sI'!#a%K!#6I%~!#ng,30i2A2o0!}o6A!}o&31O5S3!zh&S33!zK$!#P`H18\S34!#P`D35Q!#PP1!v,$2}Q31!#PPI34!#PP'36O3Q!#PD937!#aM22k!uP'8Q2JQ37!#8B5!s=%!#PP>2a!t_6!#PP+!#PD62aQ!tx%!#P8&36O2Q!#P-R2kQ37!#P-:!y'138O5S39!sV;WQ32!sB%!t<$!#OkK33O5Q35!#M,~!#M,$!|1%!#Ok=|Q2}O7!|'6!#`gg~!#oe,3:!#`j5!|?+;!#NL,!v7~!v70g01:=!#;fEf1O8Q!tpH!#5tR34!#5t%!sw$!v&$!#P>8D!#?:&Bg01;ZS3<O4S3=!#PTM1=?S3>!#PT,3?O3Q!#PH93@Q!$/W?3<!#ln&3AQ2VQ3@!tO&!#Pa93A!~I4>!#Pa/!#PU63AQ!tr%!#PI&3?O2Q!#P?S!#7z&3AO3Q3@!#PJ:!#sE63=O3S3BQ1RO5!sa%!s_6!#DDC!#jx?3=O7S3C!#<c$!t1Zg01>`!{-H!$9c$!t9?!{$T>!#Qb'!sy$i2B8strategy!w[$Bi2C5level!s5$C!#Qc&!{D-3=Q2o!#DDK@CS3D!#DD'3E!#;i=F!#:641SQ3F!t4'!#DD8!#:65D!#DDA2aQ!tW%!#DD&3E!#DDU2kQ3F!$&%@!vN%B!#Kq$3G!sV%!#D>TQ3C!#Ii$3H!si[g01Ad!z3G0O8!t:$!t7<!z1TD!#63&F!z/$D5flush!vv$D!#6<'!ysYCCS3I!ys,J!ys>K!ys9K!ysTI!ysFJ!ys0J!ysZK!ys:3G!sB%!s@6H!s@;!y6FDdS3L!y9Fg01FDg01GfS3Mg01HFS3Ng01Id!x<%kQ3NO1O3S3OO9!yb&K!ybjI!yb'K!yb$E5valu!#<x$E!ybbKBS3P!yb,Q!yb>R!yb9R!ybTP!ybFQ!yb0Q!ybZR!yb>R!yb<R!#4]Y!y]JLcQ3MQ!yS$NEg01Oc!#z[$!yZ,!yW+R!yWjP!yW'!#rn$F4bit!#||$F!yVbQJS3S!yV,T!yV>U!yV9U!yVTS!yVFT!yV0T!yVZU!yV>U!yV<U!yV~g01RkQ!#3j,U!y9jS!y9'U!#XQ1!$:,I3B!s/$!#b6/30!#an=3VO5S3W!wG%S3X!z1LTMS3Y!z1,Z!z1>[!{=03V!wh$[!#V$/38!s;'!z[7[!z[TY!z[FZ!z[0Z!z[Z[!z[;9!sB>W!sB=!$7F63XO5S3\!s[%!{:Q!sn0!#RLE!#Cz'!y]5!#TC6!y]+]!$49+S3^!tx~!tx3!}eJUn!#8='WPQ!$E6%!#8;0!u:/!u7<!~0TY!~0'[!$6I'!~0<!}5NXnS3_!}5,`!}5>a!}57a!}57a!}59a!}5T_!}5F`!}50`!}5Za!}5>a!}5>!sB<\!sB%!s@6^!s@;!{<~!{<?Q1~g01ZO!{12!{/3a!{/j_!{/'a!{/2HQ1G!s|$!$ca&G!#ft,b!#y'K\5S3c!{4%dO!#y';3e!#y'73e!t0&!#y'<3dO3S3f!#y'13f!#y'+3d!#y'X3e!#y'@!v<%N!s2'!vE%O3Q3bO5!sc%!sa6!y9>!sv%e!sG@!t3&7!wT$l!wT'gO9!t?[g01]V!sI=BO6Q!t,@!z-Tc!ss,!#xb,!$#lM_4S3h!yg%i!yg>j!yg9j!ygEiO3S3k!yg3k!yg-i!ygZj!yg:2t!sB%!s@6v!s@;!#T+E`U!xGA!#Fb$j!xGjh!ss,!w?6!xIHb3S3l!xI%m!xI>n!x2EmO3S3o!x23o!x2-m!x2Zn!wn9l!s@$S3peQ3p!vnhlO9!t<'!$Y^-!|7McTS3q!vl%r!vl>s!|79s!w'ErO3S3t!w'3t!w'-r!w'Zs!#6x@!v'%1Q2oO5!sS%!|-UQ2?!{g&s!|n[e5!#=eE!$0%%!t5<!y-Tq!ss,!$/~[fTS3u!#E=+v!#E==w!$/~73w!t4'!$/~J3u!$/~D!tW%!#Dk'v!$/~X3w!#NB:c!sB%!s@6h!s@<!xuEh5!#6e=f!tt$gO9!t/<!xoTu!#C8&w!#y$1!#6uZiSS3x!xx%y!#3/=z!~pEyO3S3{!~p3{!~p-y!~pZz!#6u;zO6S3|eQ3|!|mhxO9!t<'H!vF$9!vF$7!$2950!$29$3}O3!u3$3S3~!w;Lk4S40!w;$41!w;=42!xE842!wRD41O3S43!wR243!wR,41!wRY42!#7D@!vR%N!s2'BO3Q3~O5!s^%!#6gP!sq%e!sG@BO7!s-$!$,^?3}O7!wj&44O9!tZ[g01l!#B3A!t,@!zLS40!ss,GQ!$;7;!$eX7Q2Bg01n5!#}4%1S45O3S46!#b?1!$eE?20!$eE,47!$eEI!#bx'!$e@-@!$[2=48O5S4!$0'%S4:Q2V!t-,!{N%[!|'/S4;!s5%!|yIoYS4<!$-v+!$-s<4=Q2NQ2VQ45O2!tP,!$e2&47Q48Q4;!tDFQ4<!$-\+S4>O3Q27!tB9?!#ZQ24;Q4?!~U5!s=&!v,&!~U&8!~U3!tU56f5!$Yn39!$uT7aQ!tw$!sK%8f8O!$uT&4>!$S''8!$uTO4;Q2kQ4?!#3764;Q39!sB:!z>+8!vP%f0O1Q4!sT&!t:$!$;o4!$19+!|#,46Q4:O5Q4=!}F6V!#[$I!|A/!sW=!$d\F47!$d\I!#ek'!$d\-!|P@@!$9R,!ud~!ud0g021:!sI;!#4u&f2f1Q1BO9Q!trH!#5xS<!$3D'!sy$!v-$!#^e$:!$3/&!#VfW22XS4A!}u%B!#=7=C!#=78C!#=7DBO3S4D!#=72D!#=7,B!#=7YC!#Vf<!sB$!s@6v!s@<w!s@;!wrUAO9!ss'!#i1,1!#nQ22k!#u02A!#nQ+4E!x0L49S4F!x0%G!x0>H!x09H!x0EGO3S4I!x03I!x0-G!x0ZH!#R_E3BQ4EO5!sS%!#@ZP!#rl;2l!wA?JO9!t<[g025Z!#32B!#CS$!t5@!z2TF!ss,!#M6Y279S4!%Qu$4L!y^>M!yGELO3S4N!yG3N!yG-L!yGZM!}s9l!s@$S4OeQ4O!vnhKO9!t<'!vn[8ZS4P!vn%Q!vn>R!vnEQO3S4S!vn3S!vn-Q!vnZR!vn<RO6S4TeQ4T!vnhPO9!t<'!vn[:;S4U!vn%V!vn>W!vnEVO3S4X!vn3X!vn-V!vnZW!vn<WO6S4YeQ4Y!vnhUO9!t<'G!#{>7!vqH;\S4Z!#^_'4[!#^_<4!${R&!#|5K4Z!#|5D!t@%!#^H&4[!#|5X4!$yE51S!w<$\O6S4]eQ4]!sG6!w<UZ!#]&%!t@$i2G3er!%S1$Gf0O1i2H1gn0112H010N11127111283112:1291281112:2112?12>0101!sL+!s<$C12B1112D1112E1112F!sm,!s'$01!s$%!sY$01!#GI$:129!s?'!sA%Gi2I2s!x+%Ii2J1!%]H$Jo").
Qed.

Lemma ok_close_mvP : forall Y i g s0, 0 <= i <= 2 -> wh (Some g) s0 ->
  ospecP ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (gzclose gops gfuel (Some g))
    (fun _ s _ => fs_mv (gs_fs s0) (gs_fs s)).
Proof. intros Y i g s0 Hi Wh. exact (ospecP_of ns _ _ _ (ok_close_mv Y i g s0 Hi) (UC_CLOSE_W Y i g s0 Hi Wh)). Qed.

Lemma ok_gzcloseP : forall Y f s4, (forall g, f = Some g -> wh (Some g) s4) ->
  ospecP ns (fun s mo => s = s4 /\ hci Y 2 f s mo) (gzclose gops gfuel f)
    (fun _ s mo => hinv Y s mo /\ fs_mv (gs_fs s4) (gs_fs s) /\ (f = None -> gs_fs s = gs_fs s4)).
Proof.
  intros Y f s4 Wf. apply ospecP_of; [exact (ok_gzclose Y f s4)|].
  destruct f as [g|]; [exact (UC_CLOSE_W Y 2 g s4 ltac:(lia) (Wf g eq_refl))|]. intros s mo _. exact I.
Qed.

Lemma ok_unlinkat_P : forall path flags, pspecP ns (g_unlinkat path flags) (fun _ => True).
Proof.
  intros path flags. unfold g_unlinkat. apply pspecP_get_bind. intros s. cbv zeta.
  destruct (unlink_guard s (bytes_of path) (flags =? AT_REMOVEDIR)); [apply pspecP_unr|].
  eapply pspecP_bind; [apply (pspecP_sys ns _ _ (fun _ => True)); [reflexivity| intros; exact I]|]. intros v _.
  destruct (v =? 0); [| apply pspecP_ret; exact I].
  eapply pspecP_bind; [apply (pspecP_upd ns _ (fun _ => True)); [intros s'; reflexivity| exact I]|]. intros u _.
  apply pspecP_ret. exact I.
Qed.

Lemma ok_removeP : forall X s0, gs_fds s0 = md_fds0 -> fs_under (gs_fs s0) GZP = false ->
  (fs_under (gs_fs s0) GZP = false -> exists d, fs_lookup (gs_fs s0) GZP = Some d) ->
  ospecP ns (fun s mo => s = s0 /\ own_g X s mo) (remove_path gops hops GZIO_NAME)
    (fun _ s _ => gs_fds s = md_fds0
                  /\ gs_fs s = if fs_under (gs_fs s0) GZP then gs_fs s0 else fs_remove (gs_fs s0) GZP).
Proof.
  intros X s0 H1 H2 H3. apply ospecP_of; [exact (ok_remove X s0 H1 H2 H3)|].
  apply (pspecP_prog ns _ (fun _ => True)). unfold remove_path. cbn [h_unlinkat hzops]. gzr.
  eapply pspecP_bind; [apply ok_unlinkat_P|]. intros r _.
  destruct (r =? - EISDIR_N); [apply ok_unlinkat_P| apply pspecP_ret; exact I].
Qed.

Lemma ns_sub_hw : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs H. exact (nstep_fo_sub _ _ _ _ _ (NS_FO _ _ _ _ _ H)). Qed.

(** The heap warm at a handle; nothing asked of NULL. *)
Definition owh (f : option G) (s : GSt) : Prop :=
  match f with Some g => wh (Some g) s /\ g_again g = 0 | None => True end.   (* 1.4: and [again] 0 *)

(** gzoffset leaves the model state's [gs_p] alone. *)
Lemma ok_offset_P : forall f, pspecP ns (gzoffset gops f) (fun _ => True).
Proof.
  intros [g|]; unfold gzoffset, gzoffset64; gzr; [| apply pspecP_ret; exact I].
  destruct (not_rw g); [apply pspecP_ret; exact I|].
  eapply pspecP_bind;
    [exact (ok_lseek_P strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end ns
              (g_fd g) 0 SEEK_CUR ltac:(whence_tac))|].
  intros [o|e] _; apply pspecP_ret; exact I.
Qed.

(** close leaves the model state's [gs_p] alone. *)
Lemma ok_close_P : forall fd, pspecP ns (c_close gops fd) (fun _ => True).
Proof.
  intros fd. unfold c_close. cbn [gbind gret gzops gsys_close].
  eapply pspecP_bind; [| intros r _; apply pspecP_ret; exact I].
  unfold g_sys_close. cbv zeta. destruct ((fd =? -1) || fd_rangeb fd) eqn:Eg; [| apply pspecP_unr].
  eapply pspecP_bind;
    [apply (pspecP_sys ns _ _ (fun _ => True));
       [destruct (fd =? -1); [reflexivity| cbn [orb] in Eg; gnode_tac]| intros; exact I]|].
  intros v _.
  destruct (v =? 0); [| apply pspecP_ret; exact I].
  eapply pspecP_bind; [apply (pspecP_upd ns _ (fun _ => True)); [intros s'; reflexivity| exact I]|]. intros u _.
  apply pspecP_ret. exact I.
Qed.

(** A D row over [nstep_fo] with a progress fact proved apart. *)
Lemma ospecP_of_mspec_fo_P : forall {A} (P : GSt -> Model -> Prop) (m : Monad.M GSt A) Q,
  prog ns P m -> mspec_fo P m Q -> ospecP ns P m Q.
Proof. intros A P m Q H2 H1. split; [exact (ospec_of_mspec_fo ns P m Q NS_FO H1)| exact H2]. Qed.

Lemma prog_mkstemp : forall P, prog ns P (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE).
Proof.
  intros P. exact (pspecP_prog ns _ _ P (ok_c_open_P strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                                           i_init2 i_inflate i_reset i_end ns GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)).
Qed.

Lemma prog_close : forall P fd, prog ns P (c_close gops fd).
Proof. intros P fd. exact (pspecP_prog ns _ _ P (ok_close_P fd)). Qed.

(* ------------------------------------------------------------------------- *)
(* One call on a handle                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma ok_call_w : forall {A} k (m : option G -> Monad.M GSt (option G * A)) X U Rr Y i g s0,
  api_s dblocks iblocks dsinv obound wcost k hd1 m -> urow_w dblocks iblocks dsinv obound wcost ns k m X U Rr ->
  0 <= k <= KMAX -> 0 <= i <= 1 -> wh (Some g) s0 -> g_again g = 0 ->
  ospecP ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (m (Some g))
    (fun r s _ => fs_mv (gs_fs s0) (gs_fs s)
                  /\ exists g', fst r = Some g' /\ Rr (alpha g) (snd r) /\ (X (alpha g) -> alpha g' = U (alpha g))
                                /\ wh (Some g') s /\ g_again g' = 0).
Proof.
  intros A k m X U Rr Y i g s0 Hrow Hu Hk Hi Wh Hag.
  apply ospecP_conj_r; [exact (ok_move k hd1 m Y i g s0 Hrow Hk Hi)|].
  apply ospecP_pointwise. intros s mo [<- Hc].
  destruct (hci_pre Y i g s mo k Hk Hi Hc) as (Ho & Hr & Hl & Hon & Hw).
  eapply ospecP_pre; [exact (Hu Y (CAPV OB WMAX) g GZP s Hr Hl Hon Hw Wh Hag)|].
  intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

Lemma ok_call2_w : forall {B D} k (m : option G -> Monad.M GSt (option G * B * D)) X U Rr Y i g s0,
  api_s dblocks iblocks dsinv obound wcost k hd2 m ->
  urow_w dblocks iblocks dsinv obound wcost ns k (fun f => drop3 (m f)) X U Rr ->
  0 <= k <= KMAX -> 0 <= i <= 1 -> wh (Some g) s0 -> g_again g = 0 ->
  ospecP ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (m (Some g))
    (fun r s _ => fs_mv (gs_fs s0) (gs_fs s)
       /\ exists g', fst (fst r) = Some g' /\ Rr (alpha g) (snd (fst r)) /\ (X (alpha g) -> alpha g' = U (alpha g))
                     /\ wh (Some g') s /\ g_again g' = 0).
Proof.
  intros B D k m X U Rr Y i g s0 Hrow Hu Hk Hi Wh Hag.
  apply ospecP_conj_r; [exact (ok_move k hd2 m Y i g s0 Hrow Hk Hi)|].
  apply ospecP_pointwise. intros s mo [<- Hc].
  destruct (hci_pre Y i g s mo k Hk Hi Hc) as (Ho & Hr & Hl & Hon & Hw).
  eapply ospecP_pre;
    [exact (ospecP_of_map (m (Some g)) (fun p => (fst (fst p), snd (fst p))) _ _
              (Hu Y (CAPV OB WMAX) g GZP s Hr Hl Hon Hw Wh Hag))|].
  intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

Lemma ok_calli_w : forall (m : option G -> Monad.M GSt (option G)) X U Rr Y i g s0,
  api_s dblocks iblocks dsinv obound wcost 0 hdi m ->
  urow_w dblocks iblocks dsinv obound wcost ns 0 (fun f => mbind (m f) (fun f' => mret (f', tt))) X U Rr ->
  0 <= i <= 1 -> wh (Some g) s0 -> g_again g = 0 ->
  ospecP ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (m (Some g))
    (fun r s _ => fs_mv (gs_fs s0) (gs_fs s) /\ exists g', r = Some g' /\ (X (alpha g) -> alpha g' = U (alpha g))
                                                          /\ wh (Some g') s /\ g_again g' = 0).
Proof.
  intros m X U Rr Y i g s0 Hrow Hu Hi Wh Hag.
  assert (Hk : 0 <= 0 <= KMAX) by (unfold KMAX; lia).
  apply ospecP_conj_r; [exact (ok_move 0 hdi m Y i g s0 Hrow Hk Hi)|].
  apply ospecP_pointwise. intros s mo [<- Hc].
  destruct (hci_pre Y i g s mo 0 Hk Hi Hc) as (Ho & Hr & Hl & Hon & Hw).
  eapply ospecP_pre;
    [eapply ospecP_post; [exact (ospecP_of_map (m (Some g)) (fun f' => (f', tt)) _ _
                                  (Hu Y (CAPV OB WMAX) g GZP s Hr Hl Hon Hw Wh Hag))|]|].
  - intros r s' mo' (g' & E & _ & HX & HW & HG). exists g'. split; [exact E|]. split; [exact HX| split; [exact HW| exact HG]].
  - intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

(* ------------------------------------------------------------------------- *)
(* One operation                                                             *)
(* ------------------------------------------------------------------------- *)

(** After a call on a handle: its result pair, the file system's move, the two rows' facts, the warm heap. *)
Local Ltac after1 :=
  let f' := fresh "f'" in let r := fresh "r" in
  intros [f' r]; apply ospecP_pointwise; intros ? ? (Hmv & g' & Ef & HR & HX & HW & HG); cbn [fst snd] in Ef, HR, HX;
  subst f'; cbv beta iota.

(** The post, from a row whose result and handle are both pinned. *)
Local Ltac fin_eq HR HX HW HG :=
  split; [assumption|];
  split; [intros Hcj; cbn [fst snd option_map op_abs_some]; try rewrite HR; reflexivity|];
  split; [intros Hcj _; cbn [fst snd option_map op_abs_some]; rewrite (HX I); reflexivity| exact (conj HW HG)].

(** The post, from a row that pins the handle only, of an operation that never stops the call. *)
Local Ltac fin_x HX HW HG :=
  split; [assumption|];
  split; [intros Hcj; reflexivity|];
  split; [intros _ _; cbn [fst option_map op_abs_some]; rewrite (HX I); reflexivity| exact (conj HW HG)].

Lemma ok_op_some_w : forall Y i g o s0, op_ok o -> 0 <= i <= 1 -> wh (Some g) s0 -> g_again g = 0 ->
  ospecP ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (run_op_p gops hops gfuel (Some g) o)
    (fun r s _ => fs_mv (gs_fs s0) (gs_fs s)
                  /\ (cj (alpha g) -> snd r = snd (op_abs_some dvalid vsnprintf o (alpha g)))
                  /\ (cj (alpha g) -> gx o (alpha g) ->
                      option_map alpha (fst r) = fst (op_abs_some dvalid vsnprintf o (alpha g)))
                  /\ owh (fst r) s).
Proof.
  intros Y i g o s0 Ho Hi Wh0 Hag. pose proof PF80 as (PFD & PFF & PFC & PFS & PFT).
  assert (HK0 : 0 <= 0 <= KMAX) by (unfold KMAX; lia).
  assert (HK1 : 0 <= 1 <= KMAX) by (unfold KMAX; lia).
  assert (HK80 : 0 <= 80 <= KMAX) by (unfold KMAX; lia).
  Local Ltac fin_pure Wh0 Hag :=
    apply ospecP_ret; intros ? ? [-> _];
    split; [apply fs_mv_refl| split; [intros; reflexivity| split; [intros; reflexivity| exact (conj Wh0 Hag)]]].
  destruct o; cbn [op_ok] in Ho; cbn [run_op_p run_op]; gzr.
  - (* GPutc *)
    eapply ospecP_bind; [exact (ok_call_w 1 _ _ _ _ Y i g s0 (R r_putc c) (UW_PUTC_W c) HK1 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_eq HR HX HW HG.
  - (* GPuts *)
    eapply ospecP_bind; [apply ok_cell_zeroP|]. intros J. cbv beta. apply ospecP_pure. intros ->.
    assert (Hk : 0 <= zlen (upto_nul (vla_bytes v [])) <= KMAX)
      by (unfold zlen, KMAX; pose proof (upto_nul_len (vla_bytes v [])); pose proof (vla_len v); lia).
    eapply ospecP_bind;
      [exact (ok_call_w _ _ _ _ _ Y i g s0 (R r_puts (upto_nul (vla_bytes v []))) (UW_PUTS_W (upto_nul (vla_bytes v [])))
                Hk Hi Wh0 Hag)|].
    after1. eapply ospecP_bind; [apply ok_vcloseP|]. intros u. apply ospecP_ret. intros ? ? [-> ->]. fin_eq HR HX HW HG.
  - (* GFwrite *)
    destruct Ho as (Hsz & Hn & Hv).
    eapply ospecP_bind; [apply ok_cell_zeroP|]. intros J. cbv beta. apply ospecP_pure. intros ->.
    assert (Hb : sz * nitems <= zlen (vla_bytes v [])) by (unfold zlen; rewrite vla_len_eq by nia; lia).
    eapply ospecP_bind;
      [exact (ok_call_w (sz * nitems) _ _ _ _ Y i g s0
                (R r_fwrite (vla_bytes v []) sz nitems ltac:(lia) ltac:(lia) Hb ltac:(nia))
                (UW_FWRITE_W (vla_bytes v []) sz nitems ltac:(lia) ltac:(lia) Hb ltac:(nia)) ltac:(unfold KMAX; nia) Hi Wh0 Hag)|].
    after1. eapply ospecP_bind; [apply ok_vcloseP|]. intros u. apply ospecP_ret. intros ? ? [-> ->]. fin_eq HR HX HW HG.
  - (* GRead *)
    eapply ospecP_bind; [apply ok_cellP|]. intros J.
    eapply ospecP_bind;
      [exact (ok_call2_w sz _ _ _ _ Y i g s0 (R r_read sz ltac:(lia)) (UR ur_read_w_ok sz ltac:(lia))
                ltac:(unfold KMAX; lia) Hi Wh0 Hag)|].
    intros [[f' r] x]. apply ospecP_pointwise. intros ? ? (Hmv & g' & Ef & HR & HX & HW & HG).
    cbn [fst snd] in Ef, HR, HX. subst f'. cbv beta iota.
    eapply ospecP_bind; [apply ok_vcloseP|]. intros u. apply ospecP_ret. intros ? ? [-> ->].
    fin_eq HR HX HW HG.
  - (* GSeek *)
    assert (Hp : offset <= POS_MAX) by (unfold POS_MAX; lia).
    eapply ospecP_bind;
      [exact (ok_call_w (Z.max 0 offset) _ _ _ _ Y i g s0 (R r_seek offset whence Hp) (ULM ul_seek_w_ok offset whence Hp)
                ltac:(unfold KMAX; lia) Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->].
    split; [exact Hmv|]. split; [intros Hcj; cbn [fst snd option_map op_abs_some]; rewrite (HR Hcj); reflexivity|].
    split; [intros Hcj _; cbn [fst snd option_map op_abs_some]; rewrite (HX Hcj); reflexivity| exact (conj HW HG)].
  - (* GTell *) fin_pure Wh0 Hag.
  - (* GGetc *)
    eapply ospecP_bind; [exact (ok_call_w 1 _ _ _ _ Y i g s0 (R r_getc) (UR ur_getc_w_ok) HK1 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GUngetc *)
    eapply ospecP_bind; [exact (ok_call_w 1 _ _ _ _ Y i g s0 (R r_ungetc c) (UR ur_ungetc_w_ok c) HK1 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_eq HR HX HW HG.
  - (* GGets *)
    eapply ospecP_bind; [apply ok_cellP|]. intros J.
    eapply ospecP_bind;
      [exact (ok_call_w sz _ _ _ _ Y i g s0 (R r_gets sz ltac:(lia)) (UR ur_gets_w_ok sz ltac:(lia))
                ltac:(unfold KMAX; lia) Hi Wh0 Hag)|].
    after1. eapply ospecP_bind; [apply ok_vcloseP|]. intros u. apply ospecP_ret. intros ? ? [-> ->].
    split; [exact Hmv|]. split; [intros Hcj; reflexivity|].
    split; [intros _ Hg; cbn [fst option_map op_abs_some]; rewrite (HX Hg); reflexivity| exact (conj HW HG)].
  - (* GSetparams *)
    eapply ospecP_bind;
      [exact (ok_call_w 0 _ _ _ _ Y i g s0 (R r_setparams level strategy (proj1 Ho) (proj2 Ho))
                (UW_SETPARAMS_W level strategy (proj1 Ho) (proj2 Ho)) HK0 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_eq HR HX HW HG.
  - (* GFlush *)
    eapply ospecP_bind; [exact (ok_call_w 0 _ _ _ _ Y i g s0 (R r_flush flush) (UW_FLUSH_W flush) HK0 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_eq HR HX HW HG.
  - (* GPrintfD *)
    eapply ospecP_bind;
      [exact (ok_call_w 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFD value o Ho))
                (UW_PRINTF_W _ _ (fun o => PFD value o Ho)) HK80 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GPrintfF *)
    eapply ospecP_bind;
      [exact (ok_call_w 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFF bits o Ho))
                (UW_PRINTF_W _ _ (fun o => PFF bits o Ho)) HK80 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GPrintfC *)
    eapply ospecP_bind;
      [exact (ok_call_w 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFC c o Ho))
                (UW_PRINTF_W _ _ (fun o => PFC c o Ho)) HK80 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GPrintfS *)
    eapply ospecP_bind; [apply ok_cell_zeroP|]. intros J. cbv beta. apply ospecP_pure. intros ->.
    assert (HJ16 : zlen (upto_nul (vla_bytes v [])) <= 16)
      by (unfold zlen; pose proof (upto_nul_len (vla_bytes v [])); pose proof (vla_len v); lia).
    eapply ospecP_bind;
      [exact (ok_call_w 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFS _ o HJ16))
                (UW_PRINTF_W _ _ (fun o => PFS _ o HJ16)) HK80 Hi Wh0 Hag)|].
    after1. eapply ospecP_bind; [apply ok_vcloseP|]. intros u. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GPrintfFmt *)
    eapply ospecP_bind; [apply ok_cell_zeroP|]. intros J. cbv beta. apply ospecP_pure. intros ->.
    assert (HJ16 : zlen (vla_bytes v []) <= 16) by (unfold zlen; pose proof (vla_len v); lia).
    eapply ospecP_bind;
      [exact (ok_call_w 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFT _ o HJ16))
                (UW_PRINTF_W _ _ (fun o => PFT _ o HJ16)) HK80 Hi Wh0 Hag)|].
    after1. eapply ospecP_bind; [apply ok_vcloseP|]. intros u. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GOffset *)
    eapply ospecP_bind.
    { apply ospecP_conj_r; [exact (ok_move 0 _ _ Y i g s0 (R r_offset) HK0 Hi)|].
      eapply ospecP_pre; [exact (ok_offset_P (Some g) (gs_p s0))| intros s mo [-> _]; reflexivity]. }
    intros x. apply ospecP_pointwise. intros ? ? [Hmv [_ Ep]]. apply ospecP_ret. intros ? ? [-> ->].
    split; [exact Hmv| split; [intros; reflexivity| split; [intros; reflexivity|]]].
    cbn [owh fst]. split; [unfold MUniqA.wh; rewrite Ep; exact Wh0| exact Hag].
  - (* GRewind *)
    eapply ospecP_bind; [exact (ok_call_w 0 _ _ _ _ Y i g s0 (R r_rewind) (ULM ul_rewind_w_ok) HK0 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->].
    split; [exact Hmv|]. split; [intros Hcj; reflexivity|].
    split; [intros Hcj _; cbn [fst option_map op_abs_some]; rewrite (HX (proj2 Hcj)); reflexivity| exact (conj HW HG)].
  - (* GEof *) fin_pure Wh0 Hag.
  - (* GDirect *)
    eapply ospecP_bind; [exact (ok_call_w 0 _ _ _ _ Y i g s0 (R r_direct) (UR ur_direct_w_ok) HK0 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GBuffer *)
    eapply ospecP_bind;
      [exact (ok_call_w 0 _ _ _ _ Y i g s0 (R r_buffer sz ltac:(lia)) (UL0 ul_buffer_w_ok sz ltac:(lia)) HK0 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_eq HR HX HW HG.
  - (* GError *) fin_pure Wh0 Hag.
  - (* GClearerr *)
    eapply ospecP_bind; [exact (ok_calli_w _ _ _ _ Y i g s0 (R r_clearerr) (ULM ul_clearerr_w_ok) Hi Wh0 Hag)|].
    intros f'. apply ospecP_pointwise. intros ? ? (Hmv & g' & Ef & HX & HW & HG). subst f'.
    apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GFread *)
    eapply ospecP_bind; [apply ok_cellP|]. intros J.
    eapply ospecP_bind;
      [exact (ok_call2_w (sz * nitems) _ _ _ _ Y i g s0 (R r_fread sz nitems ltac:(lia) ltac:(lia) ltac:(nia))
                (UR ur_fread_w_ok sz nitems ltac:(lia) ltac:(lia) ltac:(nia)) ltac:(unfold KMAX; nia) Hi Wh0 Hag)|].
    intros [[f' r] x]. apply ospecP_pointwise. intros ? ? (Hmv & g' & Ef & HR & HX & HW & HG).
    cbn [fst snd] in Ef, HR, HX. subst f'. cbv beta iota.
    eapply ospecP_bind; [apply ok_vcloseP|]. intros u. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GGetc_ *)
    eapply ospecP_bind; [exact (ok_call_w 1 _ _ _ _ Y i g s0 (R r_getc) (UR ur_getc_w_ok) HK1 Hi Wh0 Hag)|].
    after1. apply ospecP_ret. intros ? ? [-> ->]. fin_x HX HW HG.
  - (* GClose *)
    eapply ospecP_bind; [exact (ok_close_mvP Y i g s0 ltac:(lia) Wh0)|].
    intros [x1 x2]. apply ospecP_pointwise. intros ? ? Hmv. cbv beta iota. apply ospecP_ret. intros ? ? [-> ->].
    split; [exact Hmv| split; [intros; reflexivity| split; [intros; reflexivity| exact I]]].
  - (* GVersion *) fin_pure Wh0 Hag.
  - (* GCompileFlags *) fin_pure Wh0 Hag.
  - (* GCrcTable *) fin_pure Wh0 Hag.
  - (* GZError *) fin_pure Wh0 Hag.
Qed.

(** One operation, from [hci] and the warm heap at the handle (MUniqH's [ok_op]). *)
Lemma ok_op_w : forall Y i f o s0, op_ok o -> 0 <= i <= 1 -> owh f s0 ->
  ospecP ns (fun s mo => s = s0 /\ hci Y i f s mo) (run_op_p gops hops gfuel f o)
    (fun r s mo => hci Y (i + 1) (fst r) s mo /\ fs_mv (gs_fs s0) (gs_fs s)
       /\ (f = None -> gs_fs s = gs_fs s0 /\ fst r = None)
       /\ (ocj (option_map alpha f) -> snd r = snd (op_abs dvalid vsnprintf o (option_map alpha f)))
       /\ (ocj (option_map alpha f) -> ogx o (option_map alpha f) ->
           option_map alpha (fst r) = fst (op_abs dvalid vsnprintf o (option_map alpha f)))
       /\ owh (fst r) s).
Proof.
  intros Y i f o s0 Ho Hi Wf. apply ospecP_conj_r.
  - eapply ospec_pre;
      [apply (ospec_of_mspec_fo ns); [exact NS_FO|
         exact (h_run_op_p dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                  d_end i_init2 i_inflate i_reset i_end gfuel out ROWS PF80 OB WMAX WC WMAX_nn Y i f o Ho Hi)]|].
    intros s mo [_ H]. exact H.
  - destruct f as [g|].
    + eapply ospecP_post; [exact (ok_op_some_w Y i g o s0 Ho Hi (proj1 Wf) (proj2 Wf))|].
      intros r s mo (Hmv & Hst & Hal & HW). split; [exact Hmv|]. split; [intros E; discriminate E|].
      split; [exact Hst|]. split; [exact Hal| exact HW].
    + eapply ospecP_pre; [eapply ospecP_post; [exact (ok_op_noneP o s0)|]|].
      * intros r s mo [-> ->]. split; [apply fs_mv_refl|]. split; [intros _; split; reflexivity|].
        split; [intros; reflexivity|]. split; [intros; reflexivity| exact I].
      * intros s mo [-> _]. reflexivity.
Qed.

(** The call's (at most two) operations from gzopen's handle (or NULL), the heap warm at it (MUniqH's [ok_ops]). *)
Lemma ok_ops_w : forall Y os f s0, Forall op_ok os -> (length os <= 2)%nat ->
  (forall g, f = Some g -> cj (alpha g) /\ c_have (alpha g) = 0) -> owh f s0 ->
  ospecP ns (fun s mo => s = s0 /\ hci Y 0 f s mo) (run_ops_p gops hops gfuel f os)
    (fun r s mo => hci Y 2 (fst r) s mo /\ snd r = run_ops_abs dvalid vsnprintf (option_map alpha f) os
                   /\ fs_mv (gs_fs s0) (gs_fs s) /\ (f = None -> gs_fs s = gs_fs s0 /\ fst r = None) /\ owh (fst r) s).
Proof.
  intros Y os f s0 Hok Hlen Hf Wf.
  assert (Hcj : ocj (option_map alpha f)) by (destruct f as [g|]; [exact (proj1 (Hf g eq_refl))| exact I]).
  assert (Hgx : forall o, ogx o (option_map alpha f)).
  { intros o. destruct f as [g|]; [|exact I]. destruct o; cbn [ogx gx option_map]; first [exact I| exact (proj2 (Hf g eq_refl))]. }
  assert (Hmono : forall j f' s mo, 0 <= j <= 2 -> hci Y j f' s mo -> hci Y 2 f' s mo)
    by (intros j f' s mo Hj H; exact (hci_mono dblocks iblocks dsinv obound OB WMAX WMAX_nn Y j 2 f' s mo Hj H)).
  destruct os as [|o1 [|o2 [|o3 os]]]; cbn [length] in Hlen; [| | | lia].
  - (* no operation *)
    cbn [run_ops_p]. gzr. apply ospecP_ret. intros s mo [-> Hc]. cbn [fst snd run_ops_abs].
    split; [exact (Hmono 0 f s0 mo ltac:(lia) Hc)|]. split; [reflexivity|].
    split; [apply fs_mv_refl| split; [intros E; split; [reflexivity| exact E]| exact Wf]].
  - (* one *)
    inversion Hok as [|? ? Ho1 _]; subst.
    cbn [run_ops_p]. gzr.
    eapply ospecP_bind; [apply (ok_op_w Y 0 f o1 s0 Ho1); [lia| exact Wf]|].
    intros [f1 st1]. apply ospecP_pointwise. intros s1 mo1 (Hc1 & Hmv1 & Hn1 & Hst1 & _ & W1).
    cbn [fst snd] in Hc1, Hn1, Hst1, W1. cbv beta iota. rewrite (Hst1 Hcj). cbn [run_ops_abs].
    destruct (snd (op_abs dvalid vsnprintf o1 (option_map alpha f))).
    + apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [exact (Hmono 1 f1 s1 mo1 ltac:(lia) Hc1)|]. split; [reflexivity|]. split; [exact Hmv1| split; [exact Hn1| exact W1]].
    + cbn [run_ops_p]. gzr. apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [exact (Hmono 1 f1 s1 mo1 ltac:(lia) Hc1)|]. split; [reflexivity|]. split; [exact Hmv1| split; [exact Hn1| exact W1]].
  - (* two *)
    inversion Hok as [|? ? Ho1 Hok']; subst. inversion Hok' as [|? ? Ho2 _]; subst.
    cbn [run_ops_p]. gzr.
    eapply ospecP_bind; [apply (ok_op_w Y 0 f o1 s0 Ho1); [lia| exact Wf]|].
    intros [f1 st1]. apply ospecP_pointwise. intros s1 mo1 (Hc1 & Hmv1 & Hn1 & Hst1 & Hal1 & W1).
    cbn [fst snd] in Hc1, Hn1, Hst1, Hal1, W1. cbv beta iota. rewrite (Hst1 Hcj). cbn [run_ops_abs].
    destruct (snd (op_abs dvalid vsnprintf o1 (option_map alpha f))).
    + apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [exact (Hmono 1 f1 s1 mo1 ltac:(lia) Hc1)|]. split; [reflexivity|]. split; [exact Hmv1| split; [exact Hn1| exact W1]].
    + rewrite <- (Hal1 Hcj (Hgx o1)).
      assert (Hcj1 : ocj (option_map alpha f1)) by (rewrite (Hal1 Hcj (Hgx o1)); apply ocj_op; exact Hcj).
      eapply ospecP_bind;
        [eapply ospecP_pre; [apply (ok_op_w Y 1 f1 o2 s1 Ho2); [lia| exact W1]| intros s mo [-> ->]; split; [reflexivity| exact Hc1]]|].
      intros [f2 st2]. apply ospecP_pointwise. intros s2 mo2 (Hc2 & Hmv2 & Hn2 & Hst2 & _ & W2).
      cbn [fst snd] in Hc2, Hn2, Hst2, W2. cbv beta iota. rewrite (Hst2 Hcj1).
      assert (Hn12 : f = None -> gs_fs s2 = gs_fs s0 /\ f2 = None).
      { intros E. destruct (Hn1 E) as [E1 E2]. destruct (Hn2 E2) as [E3 E4]. split; [rewrite E3; exact E1| exact E4]. }
      destruct (snd (op_abs dvalid vsnprintf o2 (option_map alpha f1))).
      * apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd].
        split; [exact Hc2|]. split; [reflexivity|]. split; [exact (fs_mv_trans _ _ _ Hmv1 Hmv2)| split; [exact Hn12| exact W2]].
      * cbn [run_ops_p]. gzr. apply ospecP_ret. intros s mo [-> ->]. cbn [fst snd].
        split; [exact Hc2|]. split; [reflexivity|]. split; [exact (fs_mv_trans _ _ _ Hmv1 Hmv2)| split; [exact Hn12| exact W2]].
Qed.

(* ------------------------------------------------------------------------- *)
(* One call                                                                  *)
(* ------------------------------------------------------------------------- *)

(** gzopen from lps's starting table and a warm heap with no block live: MUniqH's [ok_open], MUniqOW's [ok_gzopen_aw]
    and MUniqRW's [ok_gzopen_w] together. *)
Lemma ok_gzopen_all : forall Y mode s2, gs_fds s2 = md_fds0 -> fs_under (gs_fs s2) GZP = false ->
  (fs_under (gs_fs s2) GZP = true -> fs_lookup (gs_fs s2) GZP = None) ->
  (fs_under (gs_fs s2) GZP = false -> fs_lookup (gs_fs s2) GZP = Some []) ->
  warm [] (Prog.ps_m (gs_p s2)) ->
  ospecP ns (fun s mo => s = s2 /\ own_g Y s mo) (gzopen gops GZIO_NAME mode)
    (fun f s mo => (hci Y 0 f s mo
                    /\ (gs_fs s = gs_fs s2 \/ (fs_under (gs_fs s2) GZP = false /\ gs_fs s = fs_set (gs_fs s2) GZP [])))
                   /\ (option_map alpha f = gzopen_abs (fs_under (gs_fs s2) GZP) mode
                       /\ (forall g, f = Some g -> g_again g = 0))
                   /\ match f with Some g => wh (Some g) s | None => True end).
Proof.
  intros Y mode s2 Hfds2 Hfs2 Hu1 Hu0 W2.
  assert (Hemp2 : forall dd, fs_lookup (gs_fs s2) GZP = Some dd -> dd = []).
  { intros dd. destruct (fs_under (gs_fs s2) GZP) eqn:U; [rewrite (Hu1 eq_refl)| rewrite (Hu0 eq_refl)];
      intros E; [discriminate E| injection E as <-; reflexivity]. }
  apply ospecP_conj_r; [exact (ok_open Y mode s2 Hfds2 Hfs2 Hemp2)|].
  apply ospecP_conj_r.
  - exact (ok_gzopen_aw strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end ns
             NS_FO U_MALLOC_W Y mode s2 Hfds2 Hu1 Hu0 W2).
  - eapply ospecP_pre;
      [eapply ospecP_post;
         [exact (ok_gzopen_w dblocks iblocks obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                   i_init2 i_inflate i_reset i_end ns U_MALLOC_W DB_LEN IB_LEN GZIO_NAME mode s2
                   ltac:(pose proof h_gzn_len as Hz; unfold zlen in *; unfold WARM_N; lia) W2)|]|].
    + intros f s mo H. destruct f; exact H.
    + intros s mo [-> _]. reflexivity.
Qed.

(** gzopen's progress from a warm heap with no block live (MUniqRW's [ok_gzopen_w]). *)
Lemma prog_gzopen : forall Y mode s2, warm [] (Prog.ps_m (gs_p s2)) ->
  prog ns (fun s mo => s = s2 /\ own_g Y s mo) (gzopen gops GZIO_NAME mode).
Proof.
  intros Y mode s2 W2. intros s mo [-> _].
  exact (ospecP_prog ns _ _ _ (ok_gzopen_w dblocks iblocks obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                                 d_params d_end i_init2 i_inflate i_reset i_end ns U_MALLOC_W DB_LEN IB_LEN GZIO_NAME
                                 mode s2 ltac:(pose proof h_gzn_len as Hz; unfold zlen in *; unfold WARM_N; lia) W2)
           s2 mo eq_refl).
Qed.

(** Every Ok path of one patched call from [hinv] and a warm heap with no block live: [call_abs]'s result, lps's
    starting fd table, [fs_end]'s file system, and [hinv] again (MUniqH's [ok_fuzz_one]). *)
Theorem ok_fuzz_one_w : forall Y d s0, Forall (fun b => 0 <= b < 256) d -> warm [] (Prog.ps_m (gs_p s0)) ->
  ospecP ns (fun s mo => s = s0 /\ hinv Y s mo) (fuzz_one_p gops hops gfuel d)
    (fun r s mo => r = call_abs dvalid vsnprintf d (gs_fs s0) /\ gs_fds s = md_fds0 /\ gs_fs s = fs_end (gs_fs s0)
                   /\ hinv Y s mo).
Proof.
  intros Y d s0 Hd W0. destruct (dec_plan_ok d Hd) as [Hops Hlen].
  apply ospecP_pointwise. intros s mo [<- Hinv]. pose proof Hinv as (Ho & Hfds & Hfs).
  unfold fuzz_one_p, call_abs, fs_end. gzr.
  set (mode := upto_nul (vla_bytes (p_mode (dec_plan d)) [])).
  (* the sealed mkstemp *)
  eapply ospecP_bind;
    [eapply ospecP_pre;
       [apply ospecP_of_mspec_fo_P; [apply prog_mkstemp|
          exact (h_c_mkstemp strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                   i_end Y s Hfds)]|
        intros s' mo' [-> ->]; split; [reflexivity| exact Ho]]|].
  intros rfd. apply ospecP_pointwise. intros s1 mo1 (Ho1 & [(U & -> & Es1) | (U & (e & ->) & Es1)]); cbv beta iota.
  - (* the temp file created; its fd closed *)
    subst s1.
    assert (Hl3 : fd_lookup (gs_fds (open_ghost GZP MKF 3 s)) (wz 3) = Some (open_entry GZP MKF))
      by (unfold open_ghost; cbn [gs_fds set_ghost]; rewrite Hfds; reflexivity).
    eapply ospecP_bind;
      [eapply ospecP_pre;
         [apply ospecP_of_mspec_fo_P; [apply prog_close|
            exact (h_c_close3 strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                     i_end Y (open_entry GZP MKF) (open_ghost GZP MKF 3 s) Hl3)]|
          intros s' mo' [-> ->]; split; [reflexivity| exact Ho1]]|].
    intros u. apply ospecP_pointwise. intros s2 mo2 [Ho2 Es2]. unfold fuzz_rest_p. gzr. cbv beta zeta.
    assert (Hfds2 : gs_fds s2 = md_fds0).
    { rewrite Es2. unfold close_ghost, open_ghost. cbn [gs_fds set_ghost]. rewrite Hfds.
      apply md_remove_insert. exact h_lookup0. }
    assert (Hfs2 : gs_fs s2 = fs_set (gs_fs s) GZP []) by (rewrite Es2; reflexivity).
    assert (Hu2 : fs_under (gs_fs s2) GZP = false) by (rewrite Hfs2, h_under_set; exact U).
    assert (Hl2 : fs_lookup (gs_fs s2) GZP = Some []) by (rewrite Hfs2; apply h_lookup_set_self).
    assert (Hok2 : gz_fs_ok (gs_fs s2)) by (apply fsok_of_notunder; exact Hu2).
    assert (W2 : warm [] (Prog.ps_m (gs_p s2))) by (rewrite Es2; exact W0).
    (* the mode cell, gzopen *)
    eapply ospecP_bind; [apply ok_cell_zeroP|]. intros m. cbv beta. apply ospecP_pure. intros Em. fold mode in Em.
    subst m.
    eapply ospecP_bind.
    { eapply ospecP_pre;
        [exact (ok_gzopen_all Y mode s2 Hfds2 Hu2 (fun E => ltac:(rewrite Hu2 in E; discriminate E)) (fun _ => Hl2) W2)|].
      intros s' mo' [-> ->]. split; [reflexivity| exact Ho2]. }
    intros f. apply ospecP_pointwise. intros s3 mo3 [[Hc3 Hfs3] [[Habs Hag3] W3]]. rewrite Hu2 in Habs.
    assert (Hfr : forall g, f = Some g -> cj (alpha g) /\ c_have (alpha g) = 0)
      by (intros g Eg; subst f; exact (gzopen_abs_fresh _ _ _ (eq_sym Habs))).
    assert (W3' : owh f s3) by (destruct f as [g|]; [exact (conj W3 (Hag3 g eq_refl))| exact I]).
    (* the operations *)
    eapply ospecP_bind;
      [eapply ospecP_pre; [exact (ok_ops_w Y (p_ops (dec_plan d)) f s3 Hops Hlen Hfr W3')|
                          intros s' mo' [-> ->]; split; [reflexivity| exact Hc3]]|].
    intros [f' stop]. apply ospecP_pointwise. intros s4 mo4 (Hc4 & Hst & Hmv4 & _ & W4). cbn [fst snd] in Hc4, Hst, W4.
    cbv beta iota.
    (* gzclose *)
    eapply ospecP_bind; [eapply ospecP_pre; [exact (ok_gzcloseP Y f' s4 (fun g E => ltac:(rewrite E in W4; exact (proj1 W4))))| intros s' mo' [-> ->]; split; [reflexivity| exact Hc4]]|].
    intros r. apply ospecP_pointwise. intros s5 mo5 (Hinv5 & Hmv5 & _). pose proof Hinv5 as (Ho5 & Hfds5 & Hok5).
    assert (Hmv3 : fs_mv (gs_fs s2) (gs_fs s3)).
    { destruct Hfs3 as [E|(_ & E)]; [left; exact E| right; exists []; exact E]. }
    destruct (fs_mv_set (gs_fs s) [] (gs_fs s5)
                ltac:(rewrite <- Hfs2; exact (fs_mv_trans _ _ _ (fs_mv_trans _ _ _ Hmv3 Hmv4) Hmv5))) as [d' E5].
    assert (Hu5 : fs_under (gs_fs s5) GZP = false) by (rewrite E5, h_under_set; exact U).
    assert (Hex5 : fs_under (gs_fs s5) GZP = false -> exists d0, fs_lookup (gs_fs s5) GZP = Some d0)
      by (intros _; exists d'; rewrite E5; apply h_lookup_set_self).
    (* the remove *)
    eapply ospecP_bind;
      [eapply ospecP_pre;
         [apply ospecP_conj;
            [ exact (ok_removeP Y s5 Hfds5 Hu5 Hex5)
            | apply (ospec_of_mspec_fo ns); [exact NS_FO|
                exact (h_remove strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                         i_end out Y s5 Hfds5 Hu5)] ]|
          intros s' mo' [-> ->]; split; [reflexivity| exact Ho5]]|].
    intros r2. apply ospecP_pointwise. intros s6 mo6 [[Hfds6 Hfs6] Hinv6]. rewrite Hu5 in Hfs6.
    eapply ospecP_bind; [apply ok_vcloseP|]. intros u2. apply ospecP_ret. intros s' mo' [-> ->].
    split; [rewrite Hst, Habs, U; reflexivity|]. split; [exact Hfds6|]. split; [|exact Hinv6].
    rewrite U, Hfs6, E5. apply fs_remove_set_any.
  - (* an implied directory: the create refused, the call returns 0 at once (patch 05) *)
    subst s1. apply ospecP_ret. intros s' mo' [-> ->].
    rewrite U. split; [reflexivity|]. split; [exact Hfds|]. split; [reflexivity|]. split; [exact Ho1|].
    split; [exact Hfds| exact Hfs].
Qed.

(** (A1)'s uniqueness at this instance from the warm heap: two Ok paths of one patched call from [hinv] states with
    a warm heap with no block live, whose kernels hold the same file system, end with the same result, the same fd
    table and the same file system (MUniqH's [gz_harness_unique]). *)
Theorem gz_harness_unique_w : forall Y1 Y2 d s1 s2 mo1 mo2 r1 r2 s1' s2' mo1' mo2',
  Forall (fun b => 0 <= b < 256) d -> hinv Y1 s1 mo1 -> hinv Y2 s2 mo2 ->
  warm [] (Prog.ps_m (gs_p s1)) -> warm [] (Prog.ps_m (gs_p s2)) ->
  m_fds mo1 = m_fds mo2 -> m_fs mo1 = m_fs mo2 ->
  hpath gops hops gfuel ns d s1 mo1 r1 s1' mo1' -> hpath gops hops gfuel ns d s2 mo2 r2 s2' mo2' ->
  r1 = r2 /\ m_fds mo1' = m_fds mo2' /\ m_fs mo1' = m_fs mo2'.
Proof.
  intros Y1 Y2 d s1 s2 mo1 mo2 r1 r2 s1' s2' mo1' mo2' Hd H1 H2 W1 W2 _ Efs P1 P2.
  destruct (proj1 (ok_fuzz_one_w Y1 d s1 Hd W1) s1 mo1 [] r1 s1' mo1' (conj eq_refl H1) P1) as (R1 & F1 & S1 & I1).
  destruct (proj1 (ok_fuzz_one_w Y2 d s2 Hd W2) s2 mo2 [] r2 s2' mo2' (conj eq_refl H2) P2) as (R2 & F2 & S2 & I2).
  destruct (own_g_ghost _ _ _ (proj1 H1)) as [_ G1]. destruct (own_g_ghost _ _ _ (proj1 H2)) as [_ G2].
  destruct (own_g_ghost _ _ _ (proj1 I1)) as [G1f G1s]. destruct (own_g_ghost _ _ _ (proj1 I2)) as [G2f G2s].
  assert (E : gs_fs s1 = gs_fs s2) by (rewrite <- G1, <- G2; exact Efs).
  split; [rewrite R1, R2, E; reflexivity|].
  split; [rewrite G1f, G2f, F1, F2; reflexivity| rewrite G1s, G2s, S1, S2, E; reflexivity].
Qed.

End HarnW.
