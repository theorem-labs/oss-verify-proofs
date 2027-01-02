(** * Bridge.Infl.ITopEntry — the start of the harness's inflate call, both models (pair I1 and
    the call prologue).

    Part of ITop.  The harness's
    uncompress makes its first inflate call on S5's fresh state [ZApiInst.is0] with the whole
    input [enc] and [avail_out = n]; S5's [inflate_m] starts its loop from
    [RefInflate_runA.W0 is0 zc] (LOAD of the call into the registers).  RT's [zr_inflate] runs
    [inflate_model] on the state [inflateInit2] makes ([rt_st0]) with the same input and a
    zeroed output buffer, starting its loop from [inf_st0].  The two loop-entry states satisfy
    group I's loop invariant [IInv.inv] (mode HEAD), and RT's call context is [ctx_rel FL]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require Import ZProg ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require InflateState Inflate ZApiInst RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsIn Inflate Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require Import IRelArr IRelInfl IFuelInfl.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.Infl Require Import IInv.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ITopEntry () := KReplay.lz_vm "#$mII47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z!sD/5Lists7ListDef6Forall!sG/!t,$5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!tD?1!s`>t!s`@2!sD=8positive!sKI3C99OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit1Z6ZIface7zlength!uL<3pow!tbG1C:!tbb6Bridge4Infl9ITopEntry9is0_facts!x<82eq00!tIk8IRelInfl2IS7is_modeC;!uMx3ZAI3is!u1x4HEAD!v2{hold!t&{bits!t&w8is_total!u/{wrap!u/{w!v4{;is_havedict!v7{sane!v7|siz!t'}hav!t'}next!#;B;6option00!#84e5ZProg3blk!uBw=is_window_blkK!uGC2!#>,<bool00!#6jy2SIAinflateStateChec!t|=!tZ%2!#:mo4IInv3inv!uX{RA2W0!#<py7hc_cal!#6;uRI7inf_st!u1|rt_args!t,z<rt_st!#@,&!v=v4Mode!#@nvRI6h!#@m$!t%v5s_hdr!w:z6!w:%K!w4|1!w4x!#Aoz!t%$!#>`n!#4^+8code_rng!~Wxt_codes!z>ztab!z>z9iz!~O&!#NCl;z!#Ev%_in!#K6~iz!#3Qw5z_tin!w6z5rt_z0!w2m<!w2+out!}Fxz_tout!u$m8zs_adler!}>xz!t&&!w#pdata_type!u%zd!t&o!z/2;is0_related!v4d!u536is_rel!w4m>!#Z^%_nonnegC!#Xr68eq_ind_r!#@1v5InfSt0!#=#w!t&&1!t&vB2BR01!#6ko!#I[$RBa5zlist!#IazCH4zlen!w6w2OB!v2}zero!t&y4Z_OKI!|ae<I!#P3,=!#P@%_state00K!t-r2iw01C!s{r>icall_of_zcallK!#3mk5ZCall01!u|s5iregs!v#h!#;t'c_inp!#<on<zc_avai!#>q$!uxr!#e&'!s~vbi!#E|n!|u$K!#pa;1!#KHt5icore!s~wmode!#=ss<ist_core!#=yp7arr_len!#K6marr_of_list!#rW<ad!#A6k7IRelArr!uA$!v;p8arr_mak!x<u9zstrm!t|$!vA<mu!xVsget!#CJ73no!#kkw8is_flag!#q-{check!#Q+ww_w!#Q+l!#V>1win!wM85proj1K!#z$:1!s[,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!zL<;le_preorder!sK<>pow_pos!#JN%!#|B74True!$%Y=:pow!sf&!#jd<list01I4!sj&9micromega:ZM!s1';!t#%!w}$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#o-<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!vY<8B!u#&C!y&@CZ!sT$Checker_sound!#qbA1!sxA=!sx0C!y^<4find!#VSyC!#8&%!#<d&_all!{V@3!sD@!x>J5!z#F3!#8Gv;ic!#cW+!t-v<!t-+!#`SwIS8ic!#_Zz!u4%!#^`+!#>~k?!#DV%!yz'!#4T;:comparison00K!sLG2!~wE5!|Hz:z!|>$byt!vIn<!}E'make!uRE7!$=-=N!v;G3!#;nA!si7!#;n:2!~ZD5Psatz06!sOK!#7z<3nat!sEC1!t5K4!vF>3Pol01!$A5?3!vBN!#<PF7!#6BH1!#AY75False!$-0q!#]g+c_op!t%y6c!#Ul$!#`sxc_v!$;kx3w_!#xyw4q_s!$:[yr!$@y{3w_!#rjvB7b!u&{!w/$br!w/{!$@px!v/%!$Atz7ir_next!u-{!t&y!{?&!$@jw!z?&!$An{!#g>&!}Hyc!v/w5br!#Ghy6ir_!v'xRI5o!t${4q_ob!{;{lef!$+>xo!t%zIS9ic_outbuf!x6z!t$z3q_z!v-w5i!|=y!z8$!}>}!$3Oy5q!#R|z6ir_re!u'{!t$xIS9is_!$c2%!t+j!#F{+:tviews_!$S-y9is_offsetK!#f-<1!$P&|7s_entry!vWp!$60,!t,&_!$cVm!t128rt_q0_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module SI := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.Inflate.
Module ZAI := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.ZApiInst.
Module RA := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.RefInflate_runA.
Module RCo := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel.Codec.
Module CH := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel.Chunk.

(* ------------------------------------------------------------------------- *)
(* The two calls                                                             *)
(* ------------------------------------------------------------------------- *)

(** RT's stream and state after [inflateInit2] at windowBits 15. *)
Definition rt_z0 : RI.Strm :=
  match RI.inflateInit2 RCo.z_fresh RCo.state_fresh 15 with Some (z, _) => z | None => RCo.z_fresh end.
Definition rt_st0 : RI.IState :=
  match RI.inflateInit2 RCo.z_fresh RCo.state_fresh 15 with Some (_, s) => s | None => RCo.state_fresh end.

Lemma rt_init_eq : RI.inflateInit2 RCo.z_fresh RCo.state_fresh 15 = Some (rt_z0, rt_st0).
Proof. vm_compute. reflexivity. Qed.

(* Keep [cbn] from evaluating [inflateInit2] inside a goal; the facts below are by [vm_compute]. *)
Arguments rt_z0 : simpl never.
Arguments rt_st0 : simpl never.

(** S5's call: the harness's [zic_inflate enc zi_init n]. *)
Definition hc_call (enc : list Z) (n : Z) : ZCall := mkZCall enc n ZAI.iz0.

(** RT's call: [ZRepro.zr_inf_call 0 s z enc n]'s arguments, verbatim; [rt_args] at the
    state [inflateInit2] makes.  (Proofs about the call keep [z]/[s] abstract where they can:
    the kernel would otherwise evaluate RT's inflate on the concrete state while checking a
    conversion.) *)
Definition rt_args' (z : RI.Strm) (s : RI.IState) (enc : list Z) (n : Z) : RI.InfArgs :=
  {| RI.g_st := s; RI.g_state_null := false; RI.g_z := z;
     RI.g_inbuf := RBa.zlist enc; RI.g_next_in := 0;
     RI.g_avail_in := CH.zlen enc; RI.g_in_null := false;
     RI.g_outbuf := RBa.zzero; RI.g_next_out := 0;
     RI.g_avail_out := n; RI.g_out_null := false;
     RI.g_flush := 0; RI.g_walloc := true;
     RI.g_wfresh := RBa.zzero |}.

Definition rt_args (enc : list Z) (n : Z) : RI.InfArgs := rt_args' rt_z0 rt_st0 enc n.

(* ------------------------------------------------------------------------- *)
(* Closed facts of the two fresh states                                      *)
(* ------------------------------------------------------------------------- *)

Lemma is0_facts :
  IS.is_mode ZAI.is0 = IS.HEAD /\ IS.is_hold ZAI.is0 = 0 /\ IS.is_bits ZAI.is0 = 0
  /\ IS.is_total ZAI.is0 = 0 /\ IS.is_wrap ZAI.is0 = 5 /\ IS.is_wbits ZAI.is0 = 15
  /\ IS.is_havedict ZAI.is0 = 0 /\ IS.is_sane ZAI.is0 = 1
  /\ IS.is_wsize ZAI.is0 = 0 /\ IS.is_whave ZAI.is0 = 0 /\ IS.is_wnext ZAI.is0 = 0
  /\ IS.is_window_blk ZAI.is0 = None /\ SI.inflateStateCheck ZAI.is0 = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma s_entry_is0 : RA.s_entry ZAI.is0 = ZAI.is0.
Proof.
  unfold RA.s_entry. replace (IS.is_mode ZAI.is0 =? IS.TYPE) with false by (vm_compute; reflexivity).
  reflexivity.
Qed.

Lemma iz0_facts :
  zs_total_in ZAI.iz0 = RI.z_tin rt_z0 /\ zs_total_out ZAI.iz0 = RI.z_tout rt_z0
  /\ zs_adler ZAI.iz0 = RI.z_adler rt_z0 /\ zs_data_type ZAI.iz0 = RI.z_dtype rt_z0
  /\ zs_total_out ZAI.iz0 = 0.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma rt_st0_facts :
  RI.h_mode (RI.s_hdr rt_st0) = RI.M_HEAD /\ RI.s_hold rt_st0 = 0 /\ RI.s_bits rt_st0 = 0
  /\ (forall i, code_rng (RI.t_codes (RI.s_tab rt_st0) i)).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  intros i. assert (E : RI.t_codes (RI.s_tab rt_st0) i = RBa.mkCode 0 0 0) by (vm_compute; reflexivity).
  rewrite E. unfold code_rng. cbn [RBa.c_op RBa.c_bits RBa.c_val]. lia.
Qed.

Lemma is0_related : is_rel ZAI.is0 rt_st0.
Proof. apply is_relb_sound. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* Arrays                                                                    *)
(* ------------------------------------------------------------------------- *)

(** S5's input array reads as RT's [zlist] at every nonnegative index (both 0 past the end). *)
Lemma arr_get_of_list_all : forall l j, 0 <= j -> arr_get (arr_of_list l) j = RBa.zlist l j.
Proof.
  intros l j Hj. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 j 0).
  unfold arr_inb. rewrite arr_len_make, arr_get_make, Z.add_0_l, Z.sub_0_r. unfold RBa.zlist.
  destruct (Z.leb_spec 0 j) as [_|]; [|lia].
  destruct (Z.ltb_spec j (zlength l)) as [Hl|Hl]; cbn [andb].
  - reflexivity.
  - symmetry. apply nth_overflow. unfold zlength in Hl. lia.
Qed.

Lemma zlist_byte : forall l, Forall (fun b => 0 <= b < 256) l -> forall j, 0 <= RBa.zlist l j < 256.
Proof.
  intros l Hb j. unfold RBa.zlist.
  destruct (Nat.lt_ge_cases (Z.to_nat j) (length l)) as [H|H].
  - rewrite Forall_forall in Hb. apply Hb, nth_In, H.
  - rewrite nth_overflow by exact H. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The loop-entry states                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma rt_q0_eq : forall enc n,
  RI.inf_st0 (rt_args enc n)
  = {| RI.q_st := rt_st0; RI.q_z := rt_z0;
       RI.q_br := {| RB.br_in := RBa.zlist enc; RB.br_have := CH.zlen enc; RB.br_next := 0;
                     RB.br_hold := 0; RB.br_bits := 0 |};
       RI.q_ob := {| RI.o_buf := RBa.zzero; RI.o_put := 0; RI.o_left := n |};
       RI.q_in := CH.zlen enc; RI.q_out := n; RI.q_ret := RBa.Z_OK |}.
Proof.
  intros enc n. pose proof rt_st0_facts as (Rm & Rh & Rb & _).
  unfold RI.inf_st0, rt_args, rt_args'. cbn [RI.g_st RI.g_z RI.g_inbuf RI.g_next_in RI.g_avail_in
    RI.g_outbuf RI.g_next_out RI.g_avail_out].
  rewrite Rm, Rh, Rb. reflexivity.
Qed.

Theorem entry_ctx : forall enc n, ctx_rel FL (RI.inf_ctx (rt_args enc n)).
Proof. intros enc n. split; reflexivity. Qed.

Theorem entry_inv : forall enc n,
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < 2 ^ 32 -> 0 <= n < 2 ^ 31 ->
  inv (RA.W0 ZAI.is0 (hc_call enc n)) (RI.inf_st0 (rt_args enc n)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ITopEntry ()) [] "#${Qp%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11O1Q11g000nQ1!s1&1OS12g001jS13g002FS14f0O2S15g002dS16f0g003@S17g003^S18Q!s%7g004CS19O1O1S1:O1S1;!s2%<O1S1=!s2%>O1S1?O2S1@O2i201bpB0120f1O3Q16g004hS1AQ11f2O2g006:S1BQ17!t3$!t'&C!s6$!s}$DO2S1EO2Q12Q13Q14f2O2Q16f2Q1BQ!sP$g006WS1FQ!s%,!sn$O1S1GO1S1HO1S1IO2S1JO!tC%7<Q!v5$8]S1K!vH%97S1Lg00:SS1MO1g00<2S1NO3S1O!tK$!sN&=KS1PQ1MO1Q14O3S1Q!sD/>gS1R!sD/S!sD/@CS1T!sD/U!sD/A`S1V!sD&7!u=$!v0,WO1S1XO3S1Y!sY/C<S1Z!sY,!ud$[O3S1\!sL/DYS1]!tE/^!sD/F9S1_!sj,9O1O3S1`!sI/GUS1a!sg/b!sD/I2S1c!sD/d!sD/JOS1e!sD/f!sD%g00KlS1gg00LNS1h!w9$M[S1iQ!wF&O=S1jQ1h!t_%k!sZ%O_S1lg00P?!sM'QkO3S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2S1vO2S1wO2S1x!yp&OQ1xg00RKS1yg00SaS1zQ1Mg00U>S1{f6f5!yQ&V]S1|g00X9S1}!s>&1O2f0!sk%!st$QQ1wQ1yQ!sj$Q1{f:f9O!zv$|Q1}!s4&!s[&!sR%2Q1SQ1v!s[0>f=!s[-!s4%!s[&!sR%2Q1UQ1u!s[0BfA!s[-!s4%!s[&!sR%2Q1YQ1t!s[0FfE!s[-!s4%!s[&!sR%2Q1\Q1s!s[0JfI!s[-!s4%!s[&!sR%2Q1^Q1r!s[0NfM!s[-!s4%!s[&!sR%2Q1`Q1q!s[0RfQ!s[-!s4%!s[&!sR%2Q1bQ1p!s[0VfU!s[-!s4%!s[&!sR%2Q1dQ1o!s[0ZfY!s[-!s4%!s[&!sR%2Q1fQ1n!s[0^f]!s[-!s4%!s[&!sR%2Q1kQ1m!s[0bfa!s[-!s4%!s[&kQ1mg00YX!|7+[<S1~g00\WS20g00^2S21g00_LS22O1O1S23g00`jS24O3S25!}7/bES26Q22!}7'27!sD/c`S28!sD/9!s>%e;S2:g00fVS2;g00h2S2<!sN$f0O2S2=O1i211ipB1121S2>O2S2?O2S2@!|a%25Q2@!ui0gff!ui-!s4%!ui%!sR&2Q27Q2?!s[0kfj!s[-!s4%!s[&!sR%2Q29Q2>!s[0ofn!s[-!s4%!s[&9Q2>g00iL!u{/jmg00lCS2AO1g00mbS2Bg00o<S2CO1O3S2D!sU-10YS2EQ!sS%120S2FQ!sN'G!sN/3K!sK'4^S2H!sK+I!sK/6:!sK'7QS2J!sK+K!sH%Q!t8&!wd&LO2S2MO2S2NO2S2O!w2&DQ2O!ux0tfs!ux-!s4%!ux&!sR%2Q2GQ2N!s[0xfw!s[-!s4%!s[&!sR%2Q2IQ2M!s[0|f{!s[-!s4%!s[&!sR%2Q2KQ2L!s[/p+01Ap+01@!sa,!s:0!sg&KQ2Lg018mg01:PQ1MQ22O2g01;hQ11p+0!#>X$3Q14Q1A!s9,!sJ$=AS2Pg01=_S2Qg01?;S2RQ22Q2Cg01@WS2Sg01B0S2Tp+01F!wJ$CLS2U!s5&!s|$4Q14O5g01DkS2Vg01FDS2WQ14!t9%3Q!sU+!s7$g01G`S2XO7S2YQ2Q!ul3G!sS%2O2f0O2pB0121Q!tu$I;S2Z!uY$ZQ1yg01J[S2[f0g01L0S2\g01MOS2]!sl,Q2AO3S2^O1S2_g01NaS2`!v%+g01P9S2aQ2^O1O2S2bQ14g01QLS2c!s;$S2dg01R!#=Q$g01T;S2!#=@%2bQ!sC$USS2fO9O3Q!vY'Q2SQ!vO%GO1!us&G!vJ0Q2VQ!v@+F!v@+G!v@%FQ!v;%g!ut-Q1!sf%1Q1yQ2[!u{$_Q!uB%!u,$Q2df0Q!tk0Q!tf'gO2i221z!st$2!stJQ14f0!so5!sj%g01VbS2hg01W=!sh'\Q!wA%F!xU$!wA&iO1S2jQ!w<-Q2aQ2i!w7%k!t:$c!s6$S2l!vA&2kQ2l!tC&S2mQ2YO2S2ng01XUQ!s6+oQ2hQ12g01YmS2p!{a'S2q!#3B'!w6&3S2r!|s$!s+-!sF&!{x'FO2S2s!zh,O3S2!#=k$!|H%4O2S2u!s7,2sO2S2v!#4T-[KS2w!s1%\]S2x!sp'2S2yg01^3S2z!sa,{O3!u3%^PS2|Q!sU+Q!|y+!sR$yO4!u&2!v{$!s'$O3S2}!sD$!tg,!s?%2S2~!u[,!td'_hS30!sh'!v6%31O2Q!te$!s_'32O3S33!s}$|Q31!zf%Q14O4S34!u%%a;S35Q2jQ2CO2S36!sS$!vL$2}!tB'fQ2XO3S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2!s$1S3A!#7e$!s|&X!s|&B!s:$!up%!wg%7!#LI,:!#LI$O1S3!to$DO2S3E!sY-6!sY$!#M2$4!t6%FO2S3G!vf+g01bVS3H!t#$;O1S3I!sQ+J!sL$1Q1!#?&-1c3S3!ts%!x9$HO1f1O3!x=&Hf1O2S3LO3S3M!t3+Q3LO2S3NQ16Q3LQ1!uz$OO2S3PO2pB1000!#>z%3Q!wW332O4S3R!sr$6Q32Q1JO2S3!#Mb$6Q2{Q!x=%TQ!yO0Q!xN%U!su$!#=w$!#Mw$!#MJ$!#M&$!#Lj$!#LM$!#L5$!#Ku$!#K]$k!xs%dES3VQ1OO1S3W!v#/d^S3X!#L<,3Y!sA+f;S3Z!#M^23[!uc'S3!tN$2>Q!w#&!wS,gXS3]g01i2S3^!#BB+3_O2S3`!uy$_!v_&a!su$!vT$b!sl/Q2Wf0!}F$3c!vA$!s5$!s[&d!s[,eO2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2Q2hQ2qQ3Ag01jLQ!#4i/!#SH%!#Eo%O3!s>'!#SB%!#Ei%O3O2!z#%P!z;$s!ui&!#5HCGO2S3{!#9p+O3S3|Q!#3T0Q3{!}5-f0!#31$!s<$O!#3%&!{U%G!#4h'!#;0$f0!#4g7F!#52$3S3!#4g6F!~J0wQ11Q!#4_'F!yc&~!#4_-FO2S40!tY+3~!#4\,Q12Q35Q2_Q2C!s~%!uU%3}Q37!#3n2!s$5!#;r&h!vh6!#5B%!u3$!#8R,Q2sQ2{O3S41!v:0!#7|4sO4S42Q3@O2S43O2S44O2S45O2S46O2S47O2S48O2g01jgS49!x$$!sJ$:!ta&48Q!s2,7!s2'tQ46Q!sU%!#:i+2S4;!sD$uQ45g01kAS4<!sx$3g01ko!s1+ldO3S4=!#8;$4>!sZ$vQ44g01mIS4?Q1CQ1DO2S4@!#6B&CO2S4A!#7'&DO2!s?'E!#4p,000S4B!sK'!sY$Cg01n1S4Dg01nMS4E!t&%f1O3pB0000i232Ha!wL$3S4FQ4CQ4D!si'!t'/!sF$GQ!tl&IO2S4HQ!ta,I!ta,J!ta3I!s|&!tL&I!tL,!tF'J!tF1J!tF3K!z~0!tK$LQ16!s3$!#78$4M!sc'!}/'KO2S4NO2!{<&!sc'!s=$O!sc&L!sc&P!#66$o1S4Qg01oQS4RO1Q10Q4RO1g020=S4SQ11f!xU$Tg020[S4UQ11!sE$19S4Vg021]S4W!s;'2HS4Xg022gS4YQ4Yg023GS4Zg023gS4[Q!sQ&Q4XQ!sG$Q!sB$4KS4\!t^$256S4]!zR,^g025YS4_g026@S4`!sA$9O2S4aO4g026cS4bO7S4cQ1jQ4YO1Q4cO8g027C!t<,ZO2S4dg027ef0f2!{-$lg028WS4eO!|s%lg0297f0f2O2Q4eO3dg029c!tZ%f1O3O4S4fi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!xd$7S4gQ!#=t%3!s{%2S4h!xf-7S4if0!x?,OO2S4jf9O2i287__arith!t$$8i292H!yd%9i2:1H!s1$:f1f0O2n20010!s#$12!s/&i2;6__sat6!sg$;i2<!s6%7!s6$<i2=!s6%8!s6$=i2>!s6%9!s6$!}j$41Q43!~d'{!#9[$42Q3@!#8i%15Q16f0!#7m$2g02:BS4kp!#@5$Q4@Q4BQ4FQ4GQ4HQ4IQ4JQ!{O-f5O2S4lQ16f5!uz,LO2!#Pu&f6O2f4!s2&7O2S4mQ16f8Q4jO2!|>0!vW$n!{Y&O!{Y&o!s`&:!|0%L!sU,QO2S4p!sU&R!sU&qQ4gQ4if0f>f6O2!w='?2H!#7i$?i2@2H!xI%@!w>=!wi%!wdC!wZ%!wP%!wF%!w<%O3i2A2Hi!sf$A!#Ns%42e!#7F%3?!#7F&}Q3>!w`%p!#H>%4r!#7A%3=Q!#6q%~Q3<!wM?4LQ!#3\&p+0!u}%s!#3T$4OQ4P!v0'p+01Nf2!v3'!uYaQ2hQ33Q3;!yo&32O2S4t!s=$4Q3:!yr2!~w%uO2!u?@!y\'4!~<&1Q!#Gi$!#>4'LQ14O3f6O3Q2Wf6O1O3f4Q!yg'!s^%2Q4nQ4o!sg9P!sg%:!sg%:O1O3!s~%4pQ4qp-0Q11Q4QQ!#6U1;mS4v!#5B$<KS4wQ11O1f1Q!s;$!s+1!sB,TO4f!s7+!s21O4Q!#7;%Q4V!#6^6Q!#6u8Q4\!t3$!#6P$F!#so&!#qu+!#=u$xg02<iS4yQ4^O4Q4bO7!#6g+!t>W^Q4_Q4x!sr2g02=PS4z!s`7f3O6O8O8Q4dQ4!#6w%!s+$5!s+$6!#6Z$i2B4__p!}E%B!wE'uQ4hf3!#=2-!#6f$!s+$Bf0!xI9T!xI%>!xI%>!y2$>f5f6O4!{W-?!~X~12>!~P034!~P$36Q39Q2h!#Le&2>4Q2jO1Q2B!#cA%!#Da'g02?TS4{!sF&!#dS'4|!sI/A5!sF&!#dN'4}!sC+BR!sC&!#dF'4~O2S50O2!#8R&!tE&!#8W$|Q50!s?'F!s?/}Q4~!s?'!t7&!sh+!t&&2O4!{2$!#EA$38Q!#E/%}Q37Q4r!sT'XO2S5!{\$!s$AQ2yg02D!}H$FO1O6!t%%3BQ3zQ51!s2$EQ3y!#5x&D!#5lD2u!#5_/!~71!}F'!}B,!{kF!|_+!{?:Q2uf0!#6`fS52!uVE3D!uVs]!|c$CO2!u^C3D!u^i!xS&GQ3x!xG'FQ52Q49g02EMg02F3O2S53!sO&JQ3w!v7FJ!v7qg02FY!s4$!v?%IO2Q4^O3!vDDJ!vDi!uq$QQ3vQ!#Eb$2hQ3MQ3PQ!#C0'f0O3!s=$NQ3Og02G<!s?$!u}$f1O3S54!sV$!#CVA!#QQ%Mf6O2S55O2S56Q16Q55!#Xi$57!sN0Nf7O2S58!#Cj+!s?&Of8O2O2S59Q16!s:&Pf9O2!sm&:!#D%/PO2S5;!#CR%P!#CR$5<!sw0Rf;O2S5=!#D6$!#A#,RO2S5>!sb&S!sb&?!#A+&!sd&Vf!tD$@!#DC-C2H3!wV$C!#8i$!#8cA@!x0%!#8cV2129Q!wFD56Q57!w2$8!vC$f4Q59Q!vH%5;Q5<!sB$=!sB$!uz%5>Q5?Q!#@A4Q4T!#?G`aQ4y!{Q&1?!~j+S5A!#?-'5A!#=sB!sc$@Q16f!sk%!#=a-f0Q5@f5!#Eb/!wL~!wL,O4O4!#U&,!#9K$RQ3uQ!#F/040O2O!#p&1!#^3&Wf2O!#Uq$12!#;Y'Wf1O1O2!#?|2G!#?|$1O3g02H^!s<-f1O4O!vI%!#>o'R!#>o$SQ3t!#IhE6!#^8+JO!#fp$p!#5K,!y,zg02J5S5B!#5c+1CO2S5Cg02JXS5DQ1HO1O3S5E!#ER3!t'>g02K6Q!#6m%aO3S5FQ4yQ!sk+!z+H6f0!u}$!v:+f1O2S5G!#ZI27!#L|&1!#L|mTQ3s!w|MQ4NO2!#]Q$!wz~!wz&Q!wu%5CQ5DQ1<!we%H!weOQ!wU&H!wUTE!wU%5G!#`627f0Q4jp!#V+$!wLlUQ3rQ!#Q?$2LQ3q!#Sq%1UQ3p!s2'YQ3o!}n&1X!#Fm$1\Q3n!s:'[!s:&^Q3m!sZ'`Q3l!sF'!#nj%!sK%bQ3k!sK'dQ3j!s2'fQ3i!s2'kQ3h!sc$gQ1hO1Q!$<S&!sh$3\Q3gQ3W!s2$YQ3[!y[@s!#;/%J!#;/%IQ3Y!#3Y%!#;W&LO2S5J!sN&M!sN&K!#Mt%!|x%YQ4Rg02L9g02Le!s;%MNS5L!s1%N7g02NVS5MO1O2g02O5!s?%O^!s-%P?!uy'!sY$Q5MO2O3O3g02P]O2!{''O3!{,,!#S'-Tf2!#Rw,2!s='S!$Ez%!sD/!#S1Cg02QI!{~V!#SJ$:!uU$Qm!s6'W!#;3,NO6!#S=B5N!sH,!#Rf84!#RfHD4__x!#]9$D!s+$BS5O!wy+!#9r&!#9>%RTS5P!|X%!s@&1f2O3f4!#S:9D!#S@$S5Qf0Q3YQ1NQ1LQ1MO1f9p+01HO5!}6-!#<P[!zvB5IQ3[!zi%5JQ5KQ5OQ!t`%[!t`{!#>&&!~l$>Q3fQ11!}G$!#y@'2S1Q2=O1S5RO2S5SQ16Q5R!#Ez%T!#c#%!sT,TL!sT&UO2S5V!sT$U!sT&WO2S5X!sT/Ui!sT&YO2S5Z!sT$Y!$N7&!s%8>!#Ze'!$$?$5[!s,%\O2S5]O2S5^!#3;$5SQ5TQ!#qn&Q4=Q5RO4Q!#M<&5XQ5^!s/$VQ5W!sN1U!sN/ZQ5]!sE1Y!sE&!#A`%!#AZ&bQ3e!v\&3`Q3a!s[03_!s[&!sW&!sN&cQ3d!sN0!#|a%!sR/O4!s$O!wU&2pg02WES5_Q2mO1S5`g02X]S5aQ2YO1S5b!#y1,g02Z6g02[R!sS&cO1S5dg02\jg02^FS5e!s]&f!#Z+2__Q!sU%gg02a;Q!sH5bW!sH&hg02d3!sH6eO!sH&ig02fk!sH/3Q14Q5h!#i~,Q5iO!#{<2g02hGS5jg02idS5k!u=&lO1S5mO2S5nQ2zQ5h!sb$S5o!#{G'5mg02k<S5p!tC$!t,$n!vc&!tk&lV!tk&qg02n1g02oKS5r!v-&s!uB230d!sU&tg032@Q!sH-!u4%q!uB0t!uB633[Q!u2%u!#}R$5q!sO$S5v!u/,ug0359S5w!t0$S5x!t'&!#}]&5lg036S!tu$!xY037k!tp$g039E!sE%!u70:^!u7&yg03<9!sH+!sE&=S!sd'>n!uz&zO3O!#~]C!u^/5zQ2X!tD&!v$+gO!s1$5g!#YR$!#3^/Q5d!#AZ%d!$3L%5g!s{-!s\%HQ3I!yA$!s<&!$36/!#K<%5jQ5k!$<,2H!#6q$2AO3S5{O1!$<&25{O1O2S5|Q!$<&$5{O1S5}!sJ$4Q5|Q5}!$<&%O1!$43%5pQ5e!$@-5H!$@-'HO!$@-;G!$@-'H!$@-$GQ2XO7!t%$2S5~!ye0~!v7&~!#Q=$2!#Do/!$&5&5uQ5x!y]$v!{C&6Q5v!#J#%!s4%oQ!$]h'!vH%yQ!z,'!s7%4{!zS$Q14!s</1TQ5`!s<5V!s<&X!s<0Z!s<&[!s<0]!sh8_!s<&!$4d&!sA-a!sW8c!s<8e!s<5!#E8&i!sA&!$Zm&Q12Q3V!s_'L!sD&NO3O1!sw,3XQ5_!$CH=!s5&!$CI'S60O1S61!tR+!sl%ZQ!s9%!uT'!w|'!t7$1Q2:Q2;Q2<Q5aQ2gO1S6!$6~%O1!xF,1!$6h,3]Q3^Q!sL'S63!y+%63!y+&!s\'!sY-5wQ5r!t+$!sY%4!sY&4!sY0O2!s$OS65eQ65eQ2neQ2PQ1~Q24Q1~Q1~p-0f0Q4DQ5P!s%9!sA%4D!s%&!tv'g03@HS66!vO$S67O2S68!tw$7Q5\!tC%9Q69!t%+g03AfS6:Q60Q2gO2S6;Q6;!t6,12Q6;!t,$2Q68Q13Q67!#?X&FQ!$gY$O1S6<O!#3e+!wn&g03CCS6=!tZ&>!#4`$6>Q17Q5[O1S6!}9&O!t2$!uc4i2E1xn0112E000P0!s#?1!#CI&!s08!s#$i2F1mpB012Fg03DaQ23fLO6!w3%Q20Q21Q5bO1O1!w>VQ66!{h$S6@O2S6A!w9$@!w9+BQ6B!s|,6:!$JD'6CQ6CQ!w40C!w4'A!vM$@Q!vz7Q6=!t>&D!vu&DQ!vm/C!u:5!vhmeQ2oeO4!$>%&fuO6!$>M&fyO6g03E=!$QH%3F_O6!$SH2!$N?$!tw$2YO2e!$V<+!s@+1g03HB!s906i2G3Hl!#Hj$Gi2H4Hrel!s4$Hi2I2Z5!xK$Ii2J2Z!#D;$J!#a2A:i2K2Z!#__$K!sREL2Z!#Mh$L!sREM2Z!#y|$M!#K+A:i2N2Rc!sR$Ni2O3_!$1G%O!t3EP2_!$1h$P!sREQ2R!{d%Q!t_C!sx%i2R4Hblk!s4$R!t-ES3Hwn!s3$S!sSET3Hwh!s3$T!sSEU3Hws!s3$U!sSEV3Hs!tU%V!sSEW3Hhd!s3$W!sSEX3Hw!$u`$X!sS+1!sS;Y3Hwr!s3$Y!sSEZ4Htot!s4$Z!sTE[3Hb!sS%[!sSE\2H!w-%\!sRE]2H!y8%]!sR?!zq%^2H!w+%^i2_4Hle!s4%_i2`2H!vD%`i2a1!s=%ai2b3en!{K%bo").
Qed.

Print Assumptions entry_inv.
Print Assumptions entry_ctx.
