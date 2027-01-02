(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AxSymExec3Sound.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 506 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 12 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import PropExec CatExec CatSim SeqExec StoreOk SymExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import SymStepR AxSymExec3.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_AxSymExec3Sound () := KReplay.lz_vm "#+FUI47Corelib4Init9Datatypes3nat00!sE,7Numbers7BinNums1Z!sD/!sc$5Peano2le00K!s}@2!sEA1C56Stdlib6ZArith6BinInt1Z=mod_pos_bound!sM<3div!sC=powK!uM?2!sD=8positive!sKI3!tS=mul!sC<6of_nat!sF<>pow!u|$nonnegC4!sN&9micromega;ZifyClasses7rew_iff!su<2le!siB5mkre!t~44Znat5Nat2Z6inj_le!xE25Logic2eq!x@5!sb-9i!u?'!w\@1!yJ<4list01I!u:5:ZM!uE,!tF$Proof!zw4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#4`=!sF%1I!{B;0!tZA=!tZ0C!yQ<4fi!#5$=2lt!{fB2K!{fM3!wnD5Psatz!s{P2!s{K6!s{N1!}@@2!|zF8!zRI3!{DE!#:T<6option!t^8!sk25!y^83and00!#8_<modulo!#;]<pow_le_mono_!yz79SatDivModCZ_div!#6o%!#97<!sW0mod!sW1!u:84True!u;>:pow!t?'!sJ;7div_modC!vC8no!#;Z<3add!#>u@neg!#>u15!ua$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!v$=1C99OSSVerify6!{5$s4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2AS9LiaFastAS9zify_done!{z@3!#@#F!#7OI1!|nF5!sJF3!sJF7!|JE!smG!#7N85False!#;T7!#4Q71!sOK5!sOK7!sOK4!u~>3Pol!#A?-!#A]5!#4vE7!sg>N02C:!zuf:AxSymExec33AX25ext_Z!#<QA2!~T88eq_ind_rC45stdpp9bitvector;definitions8bv_swrap!~c,N!~c+Nat1N!#HA0!sC2!#HA&!t2@;bv_unsigned!sPA7Z_to_bv!vjw6wrap64!#5C;4la!#?/=6shiftr!sd=ones!#6d<ltb!t%B!#LE<3sub!ysxtwo64!#L1A;!#Lt%_re!#P%<4of_N!zD9!sa%fl!#M@Dapp!#S<=N!#D^7!si/6!si$2!ts34Znat3N2Z7inj_mu!tX,!sG/7nat_N_Z!u;86!|Y%C3!zy%7tactics<f_equal_help!tkB3inj!sI68ZifyInst7Inj_Z_Z!smB9and_morph!v'Ceq_iff!#I3;:comparison!#I9=!sL/2!#5T?1!z_h?!z_,Sound4AX2S:!}n%_mod!xJ8!#Rl$8inj_succ!zc=succ!#84D!#3#<:pow!t1$_!~e=8ltb_spec!w@<8BoolSpec!#Cy=9mod_smal!~s=7mod_!#CB>7mul_1_!sh=?!#3}$_mul_pow2!t\=land_!#56?!sr%r_div!sr%!x||8u_lit64a!#5hv9zext_fast!t+w8!t+$litI!#;J?2bv00!#G&g8PropExec6v_sraw!s{q9u64_range!#63;sym!xx}>mod32_of_mod!#=n=7!zS%!z{=Bdiv_le_upper!#LY$!#EKJ3!#EKB2!sGC3!#67}u!#3J$_id!t3}=swrap32!#4]%!t6|7!~V&C4ELinuxProcessSemantics5Riscv7Prelude4sext!sQA3Sem5alu32K!sN@5Instr5aluop08!szFlow32!}vrw!}v%!#9l<e_tran!{J=6mod_l!}`-7!#?8&MorphismsBsubrelation_proper!sU?:respectful!#Vt8!#jY>AP!t-$_instance_0!t9-Program6Basics4flip!sD=impl!tu?F!uL/!u%7!sY5@!sY1f!sS@5flip2!sH?Iiff_flip_impl_!t'-!s\5?R!sA'!s6%8symmetry!sQE<eq_S!sT%ic!t^??eq!xM&_proxy!wk<Dmul!#^\'!#]^%r!#=p}two64_eq!#<jv7ext_valI!}v:?!s<2<MemImageType7Segment00I!tiv3env!#ph=!#dR&!tJx6kentry00C!tM;7nat_ind!tLw4expr00!#9'}know_ok!#o&<prod!tPj!#Ct2erange_f!#itC!#wH=!tm$1!#X\wedenot!#7a79False_ind!tHw:find!#Dg%!uOwclampi!t%w;lin_trivial!u1xlin_of!#LHwlin!#H{7!z',3fst!sC=s!$+e>eq!#]7w6zdiv64!t%ymod64I!#D%L!#T\<3leb!wzzt_sham!w]=4and!tJx:mask_cove!#X:<3max!sC<4log!#VQ<3min!vQxz!#h4$64!{0=orb!xeHmul!xe05!u9$8PeanoNat3Nat!xh{7two64m!#_;}@!#7'+!$'m$!#8W77!#ch%!#aWG1!sLH3C5!#Eq'!#au%6PosDef3Pos7!sP%!#4S<7CompOpp!#Ly<min!#_g6!$,N%or!~#>8max!sb$!#v-E6!}+x!#5G$_eq!|I>opp!vb@!#}h?7pos_su!#nK=eqb!#HRj!z88?!#:$'!z7&!t8|4tden!t,}<!#=D$!u<~!u<$3eq!#_'}4l!vB~2S2uE!$7f9x!#HDx3l!#9Ox6two64z!#8;wones!t&z9!#@u$_eqK!t+v!#N~$!#Kew2ev!u$}2!#aPH64!#8VE:!sJ<!$Co$!#oq};mod_wrap_hi!#cJM!#?<}7u_add!#I$i!#6s8!uj+neg!#wsD6!v6N2!v6~u_sub!v6~S?!#JJ'!#:-%!#>`?mul!v7N3!v7~u_sll64!$24@9bv_!$2\&!#DF99andb_prop!}jF!#kdq?!tm+!#ok$!vyN4!vy~u_slt64!t\N5!t\}8!t\$u!$6=?xo!#Pz<7log2_up!tp}:lxor!#RP$!vQN6!x/~u_xor!vP><pos_div_eucl!$G773and!$`d=;!#{?%mono!ujN7!zs~u_srl!#6#~>u_sra64!$M$B3l!zL?max_l!$<Di!|>9lor_ge_l!t1~!t1&!#r1}9l!|aV9!t^}6u_!|`@;lan!$Sy&!v4~!t4$le_!#|#85proj1!tM~!tM'!{F=;log2!$gC'!#<>C9!#7{<pre!#W3<:ones_equ!$mL=6ltb_l!$V~<!#zC6!|C~=!v[$highmask!#Ki|3!t%}4!t%}5!t%}6!t%}7!t%}8!#5NM:!#<E~_an!#NV~S<u_addw!#G#&!#[991!tO~u_subw!$9=~!t5'll!t5'!#5q&4Bool!s'$8or!#KM$!#4_;!$>l$t!$>l-!#7-=e_lt!$7A%!uJ~_srl!vY~!vY,ra!vY+!#YxB7mul_divK!#qbL!#X$~u_mul!#MdI!t\%2!sRN3!sRN!}|~9!u\$hu!u^P5!sRN!#ME}8u_div!u1Q7!sRN8!u1~u_remu!#[f~?u_ext_sx0!$Un&!#[f=;of!$WN$!%/3>7!%/3%!sG+!#{f56leb_le!#Cc=!sF%!um|>!um,high!x1~!t7%zx!x1~!x1%z!x1+!#@Du8blob_v!$4Mx2eb!z5Apred_double!$fH<!$vK+0!#5_~_!v$$!x>j!v#2;xinside_a!$;hx5de!t$z6ealig!#v`xxt_di!$qpw7lin_ge!yF~6estart!#Jgv5saddr!#@j~5elenZ!t-}=!wE&!$%`~!wK$xt_!$'x~S<!{d%!#pp&!#:s:divid!#;;+!%-F3:!sG%_a!#W}=<!sJ&!$Z4@9pow_add!#`Ri!z829xt_nowrap!#9awlin_te!$jIyxt_con!t'y6lsub_e!#5[z!$-@y:srl_exp!#8hy7has_sr!#>ww>!#3G'cale!#3H}<!#9z$!#4W~AX2S;deand!#3MA:mod_!#3Q1!sJ3Amul_lt!#d'$pos_r!%Kg';setoid_ring<Ring_polynom!$%P%!%%D+!sP/:!t/%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK7!sPL5!sPL4!sPL3C!sPD>mk_monpol_lis!#L~=quotrem!wHE3Mon00!sNFPol!wn:!sN2eq!sLE:norm!wi%!yfBe!yf-!#5;wa_bas!#6>w5a_off!}p~alu_srl_amt!t4}9u_lit_mo!#J<xmkAlu!vB~!t-$_!$aU6!$Vw,neg!$Vwxcoeffs!#Jiz:lin!#AK}5un!#>=zldiv_terms!t,w;lsplit_divc!t-w<!w>,_!$djx!$k5$!#8,<!$VX&!|F|@!uY-!#?g~!t9$!x{+!t9&!$:oo5v!#D8k!#3h8eqm_!%Hxn!#7+8eqm!#q1~!u@$!~N$!#D8A9div_add_l!$@u@C!v1&_!%L]-!xGp7!#;E%!#7};8list!$rWk!#T39!$[Cr!#;f4S!#L6x;!#::+k!x\<8sub_diag!%JF4divBZminus_mod_idemp!$1<=7mod!%F46!sG,add_0!$7g~A!uh-!{LB!t[$!#A%j!t[88eqm!%0^$!t1|7eqm!%?\~!t0&ad!vE~>!#=`$mod_co!#;7~9u_add_!$b~~!#7k$u_li!#H}}@!$7y-_va!%La<;le_antisymm!#3gv>!tX'_!x2$!ui}?and_low!uh+!uCv=!t2&!uBn!#G:3!#F3'!t,w4mkM!#_Rxlowbit!#I?w>lin_!t-&_kn!#?X@5bv_eq!%e%Abv_wrap!#?pp=!s|&!%Z6%!tP@@!#AN&!#AK'!{~|;and_!{{$id!#=V2:Znumtheory;Z!#lM%!#;6~S>pow2!#ay%!$&D~S<eqm_!&7H$!%Yq~!#6f0!#K$~S@!~x,!#NJ~AX2SD!#7Z0!#Y-%!#J&;add_assoc!w-~!#8'-zero!t9}=!#3p&!w'~!w'$!#5+0!t=~!t=$C!#:Y/!xAClog2_spec!#GB@1!#Ia=9!uO$inj'!sj=testbi!tV=;lt_ge_cas!%e?=A!~E'_!t@$lo!%Uk<?!sH$above_log2!$Fl5<andb_fals!$VL>!$Vo$!v?@6eq_d!%1&36Specif7sum!&8:$!wJBl!$/\zmkAnd!&00=!uW$!~4m!#R/4A!#t}~;!t-$!{LB!&4Y$!#tY%r!#\^smu!%a2~!%cO%!u+rm!u+l!z-8K!t%xis_!#H\y8pow2_log!v1{luK!y:}:mkM!{j'!t3|>!vA'!%Aj&!#HGBdivu!#8`<eqb_n!#I6B@!sm&!#Gd~!#Gd%<!wk%!#sA&!uSCmodu!#3Os!&0R>;lt_!%i`'!vSDmodu!#e^~!$D'zmkMdK!%_Uv9sym_state00!%d6J>Riscv!sE+=machine!smC!$T-/instr!%cFx8sidecond!t,y7scripts00C!vNY:fetch_wor!yBx4s_pc!tiZ8is_ec!$`YC7DecodeC:d!s-$_any!w0ytepres!%eby!{`%epK!u1~!$IY~9scs!#7=%;!t2|Step!s5$6st_okR!%|YH5bvm!#\LjSymStepR5mkstR!vm~mem!#>jm!#7h2s_log!wo~!wo+:resv!u?}6s_res!#}y}7regs_ok!u3|g!#~z}8log_fla!wA{know!#==Y>!#==&result!#:][4stepK!tRi1K!#>jL!#6H};facts_of!z5z8!t-'!#>-xse!$];w!#DI,1!#8EH6bv_eqbK!&?qC1!#Hx@4BvW!vJx6sr_up!#BUxridx!~Tznext!&8Kqregup!$8qtlui!&E<saddi!#?1p9stepR!t{l7!wu&:!tz%!$$g~2S;!#;e%!{-l!t49!#wE%64_u!#7JM!%SKq7v_auipc!xlq;!xl%!t$m!xn';!t}&_lit!vSN3!vSq4btgt!vPq>!vP%jal_link!vSp8btgt!vPR!%&2~conc_expr!$?s|6sr_ge!#DQw9!u5+!#R4~!~Fj7Seq!#82%jal!#n>q4getr!{mq:!{m+!tzr9jalr_tgtZ!|ip<!s}'!#:0~2S=!#8z+mod!#a4F;branch_!#`3$!~WN5!%>aD<!t&&take!$Ykw5sjum!#X&qC!yp%!u1'k_gen!t0~_ft!t0$!v<v=decide!t7&!t0w;enum!t-~7sc_dirs!#6?v!#hi+1!#7Fx!#hi%!%|mw8sc_reads!t'{hint!#Z:}C!zY0!$35~AX2SA!ze-!t:~!t:$8sc!#{+~AX2S>!#h;'_cons!&@{Hsize!#8-O6!#dO~!#dO&C!#lg&!w]%_load!trN7!tr~!tr+D!tr2store!tsN8!#94p?!#94$opimm_gen!&aA>Mtrans_co_eq_inv!&c$$m!sE&!&bRD=eq_Tran!%CW$!t8?NReflexive_partial_app!t9>!&ee,r!sa,!&hdCI!sS,!s]0xy!s\?J!sR,eq_dom!sc,!u{E<eq_!uT+!#WKpsext64!#N0Q9!&p1Iz!#]@k!z9'B!z9%shift!z<'!v-pz!v-W:!u[q<!|n'_gen!tUN;!#A7wmkAluwK!uYqA!#3I,32!x5t<sext32_!&v#$!#LZ|!v:&!#;Q$!wpN<!#VGw!t\%!woqD!}#1!wrwz!wr~!wr,!$9p$w!wqT=!vnq!#^{%op!vh%!tWN>!tWq!#c~%fenc!#?1N?!#5Aw!tT$i!tUN@!sRNA!sRNB!uUq=!uU%mul!#Shk!#kg8mkMd!#45TC!#X`wmkMdw!#EHwmul!#4/%!vh~kMd!#3+%!#LEF6awidth!#LFOD!#JR~!#JR&A!#LF2r!tpNE!tp~!tp<sc!&p:Hmoop!w6PF!uD~!uD+B!uD2amo!uEHcsr!uERG!sRNH!tRG4ffmt!tQPI!sRNJ!u}Hfma!u}RK!}UHfari!t#RL!sRNM!tSIsgn!tSRN!t#G9fminmax!t&RO!u'Icmp!t#RP!t#G7fcvt_ty!t$PQ!u%Imvdir!t#PR!sRNS!$K]v!%l'%0!#4R|:Carry!s6$7zf_k!%<j~S4!$@=k!#6n8!'8\$!'6//5Lists7ListDef6Forall!'QVi7CatExec6wbyte!#ibw6a!$^K%!zF9!$A:A@word_to_le_!tq%!%BW:3ap!&X&}9elenZ_lit!{/~!{/,@!xT%_app_intro!tD~!tD,:!tD&on!#`CE>flip!#`E,!sWEimpl!sW-!uH~!uH+8zf_piec!+7F,!|]9!#sJw5ktrim!zp23Nat3add!{wK6BvBase!$#^$!{l:!sz$subC!u\;firstn!$g='!'0W6!'%&5!'f[,7inj_add!#XioA!uJ0!%2i~2SD!uy%_!ve1!v/?!''j5!v/-;!'id$b_max!w=;5skip!#O3}C!t-$!uI1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.

Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Module AX2S.
Import AX2.
Export AX2.

Lemma aluop_eqb_eq : forall a b, aluop_eqb a b = true -> a = b.
Proof. intros [] []; cbn; intros; try reflexivity; discriminate. Qed.

Lemma mulop_eqb_eq : forall a b, mulop_eqb a b = true -> a = b.
Proof. intros [] []; cbn; intros; try reflexivity; discriminate. Qed.

Lemma expr_eqb_eq : forall x y, expr_eqb x y = true -> x = y.
Proof.
  induction x; destruct y; cbn; intros H; try discriminate;
    repeat match goal with
      | H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H
      end;
    repeat match goal with
      | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
      | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
      | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H
      | H : aluop_eqb _ _ = true |- _ => apply aluop_eqb_eq in H
      | H : mulop_eqb _ _ = true |- _ => apply mulop_eqb_eq in H
      | H : expr_eqb ?a _ = true, IH : forall y, expr_eqb ?a y = true -> _ |- _ => apply IH in H
      end; subst; reflexivity.
Qed.

Lemma saddr_eqb_eq : forall a b, saddr_eqb a b = true -> a = b.
Proof.
  intros [ab ak] [bb bk] H. unfold saddr_eqb in H. cbn [a_base a_off] in H.
  apply andb_prop in H as [H1 H2]. apply expr_eqb_eq in H1. apply Z.eqb_eq in H2.
  subst. reflexivity.
Qed.

Lemma edenot_lit : forall E z, edenot E (ELit z) = Z_to_bv 64 z.
Proof. reflexivity. Qed.

Definition eqm (a b : Z) : Prop := exists q, (a = b + q * 2 ^ 64)%Z.

Lemma eqm_refl : forall a, eqm a a. Proof. intros; exists 0%Z; lia. Qed.
Lemma eqm_sym : forall a b, eqm a b -> eqm b a. Proof. intros a b [q H]; exists (-q)%Z; lia. Qed.
Lemma eqm_trans : forall a b c, eqm a b -> eqm b c -> eqm a c.
Proof. intros a b c [q H] [r H']; exists (q + r)%Z; lia. Qed.
Lemma eqm_add : forall a b c d, eqm a b -> eqm c d -> eqm (a + c) (b + d).
Proof. intros a b c d [q H] [r H']; exists (q + r)%Z; lia. Qed.
Lemma eqm_mul_l : forall k a b, eqm a b -> eqm (k * a) (k * b).
Proof. intros k a b [q H]; exists (k * q)%Z. subst a. ring. Qed.
Lemma eqm_mul_r : forall k a b, eqm a b -> eqm (a * k) (b * k).
Proof. intros k a b [q H]; exists (q * k)%Z. subst a. ring. Qed.
Lemma eqm_mod : forall a, eqm (a mod 2 ^ 64) a.
Proof. intros a. exists (- (a / 2 ^ 64))%Z. pose proof (Z.div_mod a (2 ^ 64) ltac:(lia)). lia. Qed.
Lemma two64z_eq : two64z = (2 ^ 64)%Z. Proof. reflexivity. Qed.
Lemma eqm_snorm : forall k, eqm (snorm k) k.
Proof.
  intros k. rewrite snorm_eq.   unfold snorm_ref. rewrite two64z_eq. pose proof (Z.div_mod k (2 ^ 64) ltac:(lia)).
  destruct (Z.leb (2 ^ 63) (k mod 2 ^ 64)).
  - exists (- (k / 2 ^ 64) - 1)%Z. lia.
  - exists (- (k / 2 ^ 64))%Z. lia.
Qed.
Lemma eqm_Z_to_bv : forall a b, eqm a b -> Z_to_bv 64 a = Z_to_bv 64 b.
Proof.
  intros a b [q H]. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod. subst a. apply Z.mod_add. lia.
Qed.
Lemma u_lit64a : forall z, bv_unsigned (Z_to_bv 64 z) = (z mod 2 ^ 64)%Z.
Proof. intros. rewrite Z_to_bv_unsigned, bv_wrap64_mod. reflexivity. Qed.
Lemma eqm_u_lit : forall z, eqm (bv_unsigned (Z_to_bv 64 z)) z.
Proof. intros. rewrite u_lit64a. apply eqm_mod. Qed.

Section LinDenot.
Variable E : env.
Definition uE (e : expr) : Z := bv_unsigned (edenot E e).

Fixpoint tden (ts : list (Z * expr)) : Z :=
  match ts with [] => 0 | (k, a) :: rest => k * uE a + tden rest end.
Definition lden (x : lin) : Z := (fst x + tden (snd x))%Z.

Lemma lins_sound : forall k a ts, eqm (tden (lins k a ts)) (k * uE a + tden ts).
Proof.
  intros k a ts. induction ts as [|[k' a'] rest IH]; cbn [lins tden].
  - pose proof (eqm_snorm k) as [q Hq].
    destruct (Z.eqb (snorm k) 0) eqn:Hz; cbn [tden].
    + apply Z.eqb_eq in Hz. exists (q * uE a)%Z. nia.
    + exists (q * uE a)%Z. nia.
  - destruct (expr_eqb a a') eqn:Heq.
    + apply expr_eqb_eq in Heq. subst a'. pose proof (eqm_snorm (k + k')) as [q Hq].
      destruct (Z.eqb (snorm (k + k')) 0) eqn:Hz.
      * apply Z.eqb_eq in Hz. exists (q * uE a)%Z. nia.
      * cbn [tden]. exists (q * uE a)%Z. nia.
    + pose proof (eqm_snorm k) as [q Hq].
      destruct (expr_cmp a a'); cbn [tden].
      * destruct IH as [r Hr]. exists r. lia.
      * destruct (Z.eqb (snorm k) 0) eqn:Hz; cbn [tden].
        -- apply Z.eqb_eq in Hz. exists (q * uE a)%Z. nia.
        -- exists (q * uE a)%Z. nia.
      * destruct IH as [r Hr]. exists r. lia.
Qed.

Lemma ladd_sound : forall x y, eqm (lden (ladd x y)) (lden x + lden y).
Proof.
  intros [c ts] [d us]. unfold ladd, lden. cbn [fst snd].
  assert (Hf : forall l acc, eqm (tden (fold_right (fun t acc => lins (fst t) (snd t) acc) acc l)) (tden l + tden acc)).
  { induction l as [|[k a] l IH]; intros acc; cbn [fold_right tden].
    - exists 0%Z. lia.
    - eapply eqm_trans; [apply lins_sound|]. cbn [fst snd].
      destruct (IH acc) as [r Hr]. exists r. lia. }
  pose proof (eqm_snorm (c + d)) as [q Hq]. destruct (Hf ts us) as [r Hr]. exists (q + r)%Z. lia.
Qed.

Lemma lscale_terms_sound : forall m ts, eqm (tden (lscale_terms m ts)) (m * tden ts).
Proof.
  intros m ts. induction ts as [|[k a] rest IH]; cbn [lscale_terms tden].
  - exists 0%Z. lia.
  - pose proof (eqm_snorm (m * k)) as [q Hq]. destruct IH as [r Hr].
    destruct (Z.eqb (snorm (m * k)) 0) eqn:Hz; cbn [tden].
    + apply Z.eqb_eq in Hz. exists (r + q * uE a)%Z. nia.
    + exists (r + q * uE a)%Z. nia.
Qed.

Lemma lscale_sound : forall m x, eqm (lden (lscale m x)) (m * lden x).
Proof.
  intros m [c ts]. unfold lscale, lden. cbn [fst snd].
  pose proof (eqm_snorm (m * c)) as [q Hq]. destruct (lscale_terms_sound m ts) as [r Hr].
  exists (q + r)%Z. nia.
Qed.

Lemma u_add_eqm : forall x y : word, eqm (bv_unsigned (alu64 ALU_ADD x y)) (bv_unsigned x + bv_unsigned y).
Proof. intros. rewrite alu_add. unfold v_add. apply eqm_u_lit. Qed.
Lemma u_sub_eqm : forall x y : word, eqm (bv_unsigned (alu64 ALU_SUB x y)) (bv_unsigned x - bv_unsigned y).
Proof. intros. rewrite alu_sub. unfold v_sub. apply eqm_u_lit. Qed.
Lemma u_mul_eqm : forall x y : word, eqm (bv_unsigned (mul_div M_MUL x y)) (bv_unsigned x * bv_unsigned y).
Proof. intros. rewrite m_mul. unfold v_mul. apply eqm_u_lit. Qed.
Lemma u_sll_eqm : forall (x : word) s,
  eqm (bv_unsigned (alu64 ALU_SLL x (Z_to_bv 64 s))) (2 ^ (s mod 64) * bv_unsigned x).
Proof.
  intros. rewrite alu_sll. unfold v_sll. rewrite (u_lit64a s).
  replace ((s mod 2 ^ 64) mod 64)%Z with (s mod 64)%Z by (symmetry; apply Z.mod_mod_divide; exists (2^58)%Z; reflexivity).
  rewrite Z.shiftl_mul_pow2 by (apply Z.mod_pos_bound; lia). rewrite Z.mul_comm. apply eqm_u_lit.
Qed.

Lemma lin_of_sound : forall e, eqm (lden (lin_of e)) (uE e).
Proof.
  induction e; cbn [lin_of]; try (unfold lden; cbn [fst snd tden]; exists 0%Z; lia).
  - unfold lden; cbn [fst snd tden]. pose proof (eqm_snorm z) as [q Hq]. unfold uE. cbn [edenot].
    pose proof (eqm_u_lit z) as [r Hr]. exists (q - r)%Z. lia.
  - destruct op; try (unfold lden; cbn [fst snd tden]; exists 0%Z; lia).
    + eapply eqm_trans; [apply ladd_sound|]. unfold uE. cbn [edenot].
      eapply eqm_trans; [| apply eqm_sym; apply u_add_eqm]. apply eqm_add; assumption.
    + eapply eqm_trans; [apply ladd_sound|]. unfold uE. cbn [edenot].
      eapply eqm_trans; [| apply eqm_sym; apply u_sub_eqm].
      replace (bv_unsigned (edenot E e1) - bv_unsigned (edenot E e2))%Z
        with (bv_unsigned (edenot E e1) + (-1) * bv_unsigned (edenot E e2))%Z by lia.
      apply eqm_add; [assumption|]. eapply eqm_trans; [apply lscale_sound|]. apply eqm_mul_l. assumption.
    + destruct e2; try (unfold lden; cbn [fst snd tden]; exists 0%Z; lia).
      eapply eqm_trans; [apply lscale_sound|]. unfold uE. cbn [edenot].
      eapply eqm_trans; [| apply eqm_sym; apply u_sll_eqm]. apply eqm_mul_l. assumption.
  - destruct op; try (unfold lden; cbn [fst snd tden]; exists 0%Z; lia).
    destruct e1;
      [ eapply eqm_trans; [apply lscale_sound|]; unfold uE; cbn [edenot];
        eapply eqm_trans; [| apply eqm_sym; apply u_mul_eqm]; cbn [edenot];
        eapply eqm_trans; [apply eqm_mul_l; exact IHe2|]; apply eqm_mul_r; apply eqm_sym; apply eqm_u_lit | ..];
      (destruct e2;
        [ eapply eqm_trans; [apply lscale_sound|]; unfold uE; cbn [edenot];
          eapply eqm_trans; [| apply eqm_sym; apply u_mul_eqm]; cbn [edenot]; rewrite Z.mul_comm;
          eapply eqm_trans; [apply eqm_mul_r; exact IHe1|]; apply eqm_mul_l; apply eqm_sym; apply eqm_u_lit
        | unfold lden; cbn [fst snd tden]; exists 0%Z; lia .. ]).
Qed.

Lemma lterm_sound : forall t, eqm (uE (lterm t)) (fst t * uE (snd t)).
Proof.
  intros [k a]. unfold lterm. cbn [fst snd]. destruct (Z.eqb k 1) eqn:Hk.
  - apply Z.eqb_eq in Hk. subst. exists 0%Z. lia.
  - unfold uE. cbn [edenot]. eapply eqm_trans; [apply u_mul_eqm|]. cbn [edenot].
    apply eqm_mul_r. apply eqm_u_lit.
Qed.

Lemma lterms_sound : forall ts, eqm (uE (lterms ts)) (tden ts).
Proof.
  induction ts as [|t rest IH]; cbn [lterms tden].
  - unfold uE. cbn [edenot]. rewrite u_lit64a. exists 0%Z. reflexivity.
  - destruct rest as [|t' rest'].
    + destruct t as [k a]. cbn [tden]. rewrite Z.add_0_r. apply lterm_sound.
    + destruct t as [k a]. unfold uE. cbn [edenot]. eapply eqm_trans; [apply u_add_eqm|].
      apply eqm_add; [apply (lterm_sound (k, a)) | exact IH].
Qed.

Lemma unlin_sound : forall x, eqm (uE (unlin x)) (lden x).
Proof.
  intros [c ts]. unfold unlin, lden. cbn [fst snd].
  destruct ts as [|t rest].
  - cbn [tden]. unfold uE. cbn [edenot]. rewrite Z.add_0_r. apply eqm_u_lit.
  - destruct (Z.eqb c 0) eqn:Hc.
    + apply Z.eqb_eq in Hc. subst c. rewrite Z.add_0_l. apply lterms_sound.
    + unfold uE. cbn [edenot]. eapply eqm_trans; [apply u_add_eqm|]. rewrite Z.add_comm.
      apply eqm_add; [cbn [edenot]; apply eqm_u_lit | apply lterms_sound].
Qed.

Lemma unlin_ladd : forall a b,
  edenot E (unlin (ladd (lin_of a) (lin_of b))) = alu64 ALU_ADD (edenot E a) (edenot E b).
Proof.
  intros a b. rewrite <- (Z_to_bv_bv_unsigned 64 (edenot E (unlin _))), <- (Z_to_bv_bv_unsigned 64 (alu64 _ _ _)).
  apply eqm_Z_to_bv. eapply eqm_trans; [apply unlin_sound|]. eapply eqm_trans; [apply ladd_sound|].
  eapply eqm_trans; [| apply eqm_sym; apply u_add_eqm]. apply eqm_add; apply lin_of_sound.
Qed.

Lemma unlin_lsub : forall a b,
  edenot E (unlin (ladd (lin_of a) (lscale (-1) (lin_of b)))) = alu64 ALU_SUB (edenot E a) (edenot E b).
Proof.
  intros a b. rewrite <- (Z_to_bv_bv_unsigned 64 (edenot E (unlin _))), <- (Z_to_bv_bv_unsigned 64 (alu64 _ _ _)).
  apply eqm_Z_to_bv. eapply eqm_trans; [apply unlin_sound|]. eapply eqm_trans; [apply ladd_sound|].
  eapply eqm_trans; [| apply eqm_sym; apply u_sub_eqm].
  replace (bv_unsigned (edenot E a) - bv_unsigned (edenot E b))%Z
    with (bv_unsigned (edenot E a) + (-1) * bv_unsigned (edenot E b))%Z by lia.
  apply eqm_add; [apply lin_of_sound|]. eapply eqm_trans; [apply lscale_sound|]. apply eqm_mul_l. apply lin_of_sound.
Qed.

Lemma unlin_lmul_l : forall x b,
  edenot E (unlin (lscale x (lin_of b))) = mul_div M_MUL (Z_to_bv 64 x) (edenot E b).
Proof.
  intros x b. rewrite <- (Z_to_bv_bv_unsigned 64 (edenot E (unlin _))), <- (Z_to_bv_bv_unsigned 64 (mul_div _ _ _)).
  apply eqm_Z_to_bv. eapply eqm_trans; [apply unlin_sound|]. eapply eqm_trans; [apply lscale_sound|].
  eapply eqm_trans; [| apply eqm_sym; apply u_mul_eqm]. rewrite u_lit64a.
  eapply eqm_trans; [apply eqm_mul_l; apply lin_of_sound|]. apply eqm_mul_r. apply eqm_sym. apply eqm_mod.
Qed.

Lemma unlin_lmul_r : forall a y,
  edenot E (unlin (lscale y (lin_of a))) = mul_div M_MUL (edenot E a) (Z_to_bv 64 y).
Proof.
  intros a y. rewrite <- (Z_to_bv_bv_unsigned 64 (edenot E (unlin _))), <- (Z_to_bv_bv_unsigned 64 (mul_div _ _ _)).
  apply eqm_Z_to_bv. eapply eqm_trans; [apply unlin_sound|]. eapply eqm_trans; [apply lscale_sound|].
  eapply eqm_trans; [| apply eqm_sym; apply u_mul_eqm]. rewrite u_lit64a. rewrite (Z.mul_comm (bv_unsigned _)).
  eapply eqm_trans; [apply eqm_mul_l; apply lin_of_sound|]. apply eqm_mul_r. apply eqm_sym. apply eqm_mod.
Qed.
End LinDenot.

Lemma coeffs_div_sound : forall E m ts, (0 < m)%Z -> coeffs_div m ts = true -> (tden E ts mod m = 0)%Z.
Proof.
  intros E m ts Hm. induction ts as [|[k a] rest IH]; cbn [coeffs_div tden]; intros H.
  - apply Z.mod_0_l. lia.
  - apply andb_prop in H as [H1 H2]. apply Z.eqb_eq in H1. specialize (IH H2).
    rewrite Z.add_mod, Z.mul_mod, H1, Z.mul_0_l, Z.mod_0_l, Z.add_0_l, IH by lia. apply Z.mod_0_l. lia.
Qed.

Lemma pow2_div_64 : forall k, (0 <= k <= 64)%Z -> (2 ^ k | 2 ^ 64)%Z.
Proof. intros k Hk. exists (2 ^ (64 - k))%Z. rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.

Lemma eqm_mod_pow2 : forall a b k, (0 <= k <= 64)%Z -> eqm a b -> (a mod 2 ^ k = b mod 2 ^ k)%Z.
Proof.
  intros a b k Hk [q Hq]. subst a. destruct (pow2_div_64 k Hk) as [r Hr]. rewrite Hr.
  replace (b + q * (r * 2 ^ k))%Z with (b + (q * r) * 2 ^ k)%Z by ring. apply Z.mod_add.
  assert (0 < 2 ^ k)%Z by (apply Z.pow_pos_nonneg; lia). lia.
Qed.

Lemma lin_lowbits_sound : forall E e k v, (0 <= k <= 64)%Z ->
  lin_lowbits e k = Some v -> (bv_unsigned (edenot E e) mod 2 ^ k = v)%Z /\ (0 <= v < 2 ^ k)%Z.
Proof.
  intros E e k v Hk H. unfold lin_lowbits in H.
  assert (Hp : (0 < 2 ^ k)%Z) by (apply Z.pow_pos_nonneg; lia).
  destruct (lin_of e) as [c ts] eqn:Hl. cbn [fst snd] in H.
  destruct (coeffs_div (2 ^ k) ts) eqn:Hd; [|discriminate]. injection H as <-.
  pose proof (lin_of_sound E e) as Hs. rewrite Hl in Hs. unfold lden in Hs. cbn [fst snd] in Hs. unfold uE in Hs.
  split; [|apply Z.mod_pos_bound; lia].
  rewrite <- (eqm_mod_pow2 _ _ k Hk Hs). rewrite Z.add_mod, (coeffs_div_sound E _ ts Hp Hd), Z.add_0_r, Z.mod_mod by lia.
  reflexivity.
Qed.

Lemma shamt_of_sound : forall E e bits s, (0 <= bits <= 64)%Z ->
  shamt_of e bits = Some s -> (bv_unsigned (edenot E e) mod 2 ^ bits = s)%Z /\ (0 <= s < 2 ^ bits)%Z.
Proof.
  intros E e bits s Hb H. assert (Hp : (0 < 2 ^ bits)%Z) by (apply Z.pow_pos_nonneg; lia).
  unfold shamt_of in H. destruct e; try (apply lin_lowbits_sound; assumption).
  injection H as <-. cbn [edenot]. rewrite u_lit64a. split; [|apply Z.mod_pos_bound; lia].
  apply Z.mod_mod_divide. apply pow2_div_64. lia.
Qed.

Lemma alu_sll_amt : forall (x y : word) s, (bv_unsigned y mod 64 = s)%Z ->
  alu64 ALU_SLL x y = Z_to_bv 64 (bv_unsigned x * 2 ^ s).
Proof.
  intros x y s Hs. rewrite alu_sll. unfold v_sll.
  pose proof (Z.mod_pos_bound (bv_unsigned y) 64 ltac:(lia)) as Hr. rewrite Hs in Hr. rewrite Hs.
  rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

Lemma alu_srl_amt : forall (x y y' : word), (bv_unsigned y mod 64 = bv_unsigned y' mod 64)%Z ->
  alu64 ALU_SRL x y = alu64 ALU_SRL x y'.
Proof. intros x y y' H. rewrite !alu_srl. unfold v_srl. rewrite H. reflexivity. Qed.

Lemma alu_sra_amt : forall (x y y' : word), (bv_unsigned y mod 64 = bv_unsigned y' mod 64)%Z ->
  alu64 ALU_SRA x y = alu64 ALU_SRA x y'.
Proof. intros x y y' H. rewrite !alu_sra. unfold v_sra. rewrite H. reflexivity. Qed.

Lemma w_shift_amt : forall op (x y y' : word),
  (op = ALU_SLL \/ op = ALU_SRL \/ op = ALU_SRA) ->
  (bv_unsigned y mod 32 = bv_unsigned y' mod 32)%Z ->
  (sext 64 (alu32 op (low32 x) (low32 y)) : word) = sext 64 (alu32 op (low32 x) (low32 y')).
Proof.
  intros op x y y' Hop H. destruct Hop as [-> | [-> | ->]].
  - rewrite !w_sllw. unfold v_sllw. rewrite H. reflexivity.
  - rewrite !w_srlw. unfold v_srlw. rewrite H. reflexivity.
  - rewrite !w_sraw. unfold v_sraw. rewrite H. reflexivity.
Qed.

Lemma u_lit_mod : forall s m, (0 <= s < 2 ^ 6)%Z -> (m = 64 \/ m = 32)%Z -> (s < m)%Z ->
  (bv_unsigned (Z_to_bv 64 s) mod m = s)%Z.
Proof. intros s m Hs Hm Hsm. rewrite u_lit64a. rewrite (Z.mod_small s (2 ^ 64)) by lia. apply Z.mod_small. lia. Qed.

Lemma unlin_lsll_amt : forall E a (y : word) s, (bv_unsigned y mod 64 = s)%Z ->
  edenot E (unlin (lscale (2 ^ s) (lin_of a))) = alu64 ALU_SLL (edenot E a) y.
Proof.
  intros E a y s Hs. rewrite (alu_sll_amt _ _ s Hs).
  rewrite <- (Z_to_bv_bv_unsigned 64 (edenot E (unlin _))).
  apply eqm_Z_to_bv. eapply eqm_trans; [apply unlin_sound|]. eapply eqm_trans; [apply lscale_sound|].
  rewrite Z.mul_comm. apply eqm_mul_r. apply lin_of_sound.
Qed.

Lemma and_lowmask_val : forall (v : word) j, (0 <= j)%Z -> (j <= 64)%Z ->
  alu64 ALU_AND v (Z_to_bv 64 (2 ^ j - 1)) = Z_to_bv 64 (bv_unsigned v mod 2 ^ j).
Proof.
  intros v j Hj Hj64. rewrite alu_and. unfold v_and. apply bv_eq.
  rewrite !Z_to_bv_unsigned, !bv_wrap64_mod. pose proof (u64_range v) as Hv.
  assert (Hp : (0 < 2 ^ j <= 2 ^ 64)%Z).
  { split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]. }
  rewrite (Z.mod_small (2 ^ j - 1)) by lia.
  replace (2 ^ j - 1)%Z with (Z.ones j) by (unfold Z.ones; rewrite Z.shiftl_1_l; lia).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma is_lit_some : forall e z, is_lit e = Some z -> e = ELit z.
Proof. intros e w H; destruct e; cbn in H; try discriminate. congruence. Qed.

Lemma slice_mod : forall a m k j, (0 <= k)%Z -> (0 <= j)%Z -> (k + j <= m)%Z ->
  (((a mod 2 ^ m) / 2 ^ k) mod 2 ^ j = (a / 2 ^ k) mod 2 ^ j)%Z.
Proof.
  intros a m k j Hk Hj Hm. apply Z.bits_inj'. intros i Hi.
  destruct (Z.lt_ge_cases i j) as [Hlt|Hge].
  - rewrite !Z.mod_pow2_bits_low by lia.
    rewrite !Z.div_pow2_bits by lia.
    rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma Z_to_bv64_swrap64 : forall u, Z_to_bv 64 (bv_swrap 64 u) = Z_to_bv 64 u.
Proof.
  intro u. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_swrap.
  unfold bv_wrap. change (bv_half_modulus 64) with (2^63)%Z.
  change (bv_modulus 64) with (2^64)%Z.
  rewrite <- Zminus_mod_idemp_l.
  rewrite Z.mod_mod by lia.
  rewrite Zminus_mod_idemp_l.
  f_equal. lia.
Qed.

Lemma ext_val_full : forall sx (v : word), ext_val sx 0 8 v = v.
Proof.
  intros sx v. unfold ext_val, ext_Z.
  change (2 ^ (8 * Z.of_nat 0))%Z with 1%Z. rewrite Z.div_1_r.
  change (8 * Z.of_nat 8)%Z with 64%Z. change (8 * N.of_nat 8)%N with 64%N.
  pose proof (bv_unsigned_in_range 64 v) as Hr. change (bv_modulus 64) with (2^64)%Z in Hr.
  rewrite Z.mod_small by lia.
  destruct sx; [rewrite Z_to_bv64_swrap64|]; apply Z_to_bv_bv_unsigned.
Qed.

Lemma ext_Z_range : forall lo n z, (n <= 8)%nat ->
  (0 <= ext_Z false lo n z < 2 ^ 64)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#$UZp%1p%2p%3p%4p'2g0000S10Q10g000OS11g000mS12f1g001GS13Q!s%7g001fS14O1O1S15O1S16O1S17O1!s9%8O1S19O2g002ES1:g002lS1;!s~$3IS1<g003fS1=g004DS1>g004iS1?!sf%@g005NS1AQ1=Q1>!s%'!sD&BO1S1CO1S1Dg005kS1Ef3O1O2S1FO2S1GO2S1HQ1<Q1@Q1AQ1DQ1Ef2!sH%IO2S1Jg006KS1K!sH$Ig0073S1LQ12f2Q!u/&7ZS1M!s_&Q1DO2S1Ng0086S1OQ10Q11Q12Q1EQ1Mg008[S1Pf2!sV&g009=S1Q!sK$!tI&Q19!tX$!s;%!sv$RO<f0O4S1SQ!t&$9WS1Tf3O1!sz%:<S1UQ!uS,Vg00:ZS1Wg00;:S1X!t7$;fS1YQ!s3&<FS1ZQ11!s3%dS1[!s3'=BS1\g00=fS1]!s;'>QS1^g00?0S1_Q1_g00?PS1`g00@0S1aQ!y%$@[S1b!u+$UO2S1cg00A>S1dQ!s<&@O2S1eO4g00AeS1fO7S1gg00BEQ!t9&Q1`O2S1hg00Bgf0f2Q1Qg00CYS1ig00D9S1j!w;$DYS1kQ!s;$E3f0f2O2Q1jO3dg00E_!tR%f1O3O4S1li204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00F>S1mQ1U!u&&nf0i237__arith!sL$3S1oi244cstr!s7$4i253Hn0!s3$5Q!wq$Q!wl'V!v?%FZS1pQ1Xg00G:S1qg00GfS1r!t~$4O2S1sg00HOS1tg00I;S1u!sA$sQ!sJ&5O2O3g00IdS1vO!uk$W!xA$O3Q!xK,JPS1wQ11f!yd$!xH+JnS1x!w0,^Q!x9$Q1`Q1\!s=9a!tC$cg00KRS1yg00L9S1z!s<$?O2S1{O4Q!x6%|g00L\S1}Q1_O1!sxCQ!ss$M>S1~!s7$b!{R+20Q1{O3S21!t%'22O8Q1hQ1l!x-%!wz%!wq%i264__x1pB0126!sk$MQ1Uf0O2!s0%!~5%f1O2O2pB1000pB1126f0Q1Ef5O!vB$!x?%!x4%!x,%O4!w,$MaS23!so%g00N<S24Q1HQ1JO2S25O2Q1mQ25!s6$!zT$N\Q1@Q1F!#4<0C!#5D%26O1S27Q!#3F$3Q19!tt&!}o$!uu&8Q!#3<3Q1Pf3!sL+!#32&3!#32-RO<f1O4S29Q28Q1Tf4O!v%&Q1Ef4!~u$2:Q1Tf6!s?/6!s?%;g00OCS2<f5!#5c27O!vY$S2=O2S2>!v}&5!v},!sU18!sw%?O2S2@O2S2A!sN';f7!sS39!sS%BO2S2C!wg0000S2Dg00P4S2EQ1;f6Q!sv%FQ!tX%G!s~&2FO2Q!t4+24Q1;f8!t73:!u;'HO2S2IQ!t<7JQ!#83$!u2%KQ1n!sz'B!xV%1UQ2H!s\3L!uU'!tk$Mg00PeS2Ng00QAS2O!tT0;!ue%Pf1O3pB0000i272Ha!zz$7S2QQ2MQ2N!vw02PO2S2RO2S2S!z}-7S2T!t~'!sH$U!t~,!t>+<!t>%V!u5+!v42=!v4'W!uL3X!tX&!u72>!sw%Y!u7,!u1'Z!u17YO2S2[!},07S2\g00QeS2]f;Q2WO2S2^g00RFS2_Q1kQ11Q2WQ1UO!{R$kQ11f<g00R_S2`Q1AQ2[Q1;f<Q2[O2O2Q24!s2+O3!u5'aQ1:!s=&S2b!x&'[O2Q!~''Q24f=!v-3?!uU%cO2S2dO2S2e!~?&eQ2d!yG,S2fg00S<S2gf=!s@$S2h!sN$dQ1U!t3&m!t'3@!w3'iQ24f>Q2iO2S2j!|V%2j!s`$!t0,kg00ScS2l!sP+m!v;'i!v;$S2n!s7&1;f?!t;3A!u@%oO2S2pO2S2q!s[$!t+'rg00TIS2sf?Q!sF%t!t+'p!sO$!s4'4f@!t%3B!u>'uO2S2vf@!s},wg00ToS2xg00UKS2yf@Q!sM%zeS2{Q2zQ2]Q1;fA!s{3C!s{'|O2!sY&}Q!x~,u!x~0Q1;fB!sh3D!sh'~O2S30Q!yC&|Q1;Q30Q2|!yD&!s3,!u-+31Q1:!s>'S3!~J+|!yF1Q1;fC!tE3E!tE&33O2S34Q!tM%!#8g%35!s6$!xD+36Q2gQ!sL+7!yJ$~!yJ/33!t7&D!t73F!t7'8O2S39Q!t?%:!yU%3:!yU13;Q2lQ!sL+<!vV&33!yQ%3=!vg+Q1;fE!t:3G!t:'>O2S3?Q!tB%@!yY/3AQ2sQ!sB+B!t0'8!yU1Q1;fF!t,3H!z[$3CO2S3DO2S3EQ!t8%FQ3E!t0,GQ2xQ2yQ!sE+HeS3IQ3HQ1oQ1nei283H1!#>E$8i293H1!#>X$9i2:2H9!s2$:i2;2H8!s2$;i2<2H7!s2$<i2=2H6!s2$=i2>2H5!s2$>i2?2H!#>B$?i2@2H!#>T$@i2A2H!#>f$Ai2B2H!tG%Bi2C2H!tF%Ci2D6__sat!sB%Di2E!s6%!s^%Ei2F!s6%!sz%Fi2G!s6%!t>%Gi2H!s6%!tZ%Hi2I!s6%!tv%Ii2J5cstr!t=%J!s+$!#@=%Q!#>6/!#>#+2;Q2>Q2DQ2GQ2JQ2KQ2LQ2QQ2TQ2UQ2XQ2ZQ2\Q2^Q2aQ2bQ2fQ2hQ2kQ2mQ2rQ2tQ2wQ!}q&}Q31Q32Q36Q37Q3;Q3<Q3AQ3BQ3GQ!w`$p-0p-!#@H$!s%5pQ1XQ1qQ1sQ1tQ!#FV26O2S3JO3Q!#FT$S3K!sX&!s/B!#F{&!s$'!#G',VdS3L!zT$!s+-!#G=$7O2S3Mf7Q!#Lq%O4f2!sA&5O2S3NO4f!sX14O2S3Of3!s5&!t}$PO4O4!#H,&Q!#H$:!#H?V!#H/$>g00WBS3Q!#R-%O2S3Rg00WgS3SQ1c!#GF&3TQ!#HDH!s}%!}/$UQ3S!s7&3Q!#S9+O2S3V!s~&O8S3W!t$,!uUncQ1dQ3R!u6+X!t4'g00XNS3Y!sc7g00Y2S3Z!sB7f9O6S3[!tEA3U!tE2\O7O8!uWYg00YVS3]!sY83TO6!wXI3VQ3Sg00Z:S3^!v9$~!s=$R!wa,!xl0_O3Q3UO3!wh-`!wh{yQ1e!vI+a!t4Bg00Z!v'8O5S3bQ!#O{L!wf/cO8O8S3d!uX[g!s_C22!thMd!|<-!#DW$3!v='O8!y]F!t-@{Q1yQ20!sv&!srC!|-9Q!|%::O6!#3tH!uN+f!|6$!uT+7!vCI21!yJ$b!s2$7O2!v;-!s$,!#Tu:!#Tm$i2K4__x!s4%Ki2L4__x3!s4$Li2M4__x4!s4$Mi2N4__x5!s4$Ni2O4__x6!s4$Oi2P4__x7!s4$Pi2Q4__p!#Uw$Qi2R4__p!t0%R!#:N?kQ11f4!#Ah%g!s6&7f4!#@0&!#DU$f5O2Q23f9Q1mf8f6!#Bd+!sX&6!sh$g00[AS3h!sA22`Q1Af7f8O2f9!#Ei+!#Mc-f9!#N[0!#ON1f5O2!#OF&f8!sQ3Mf5Q1D!tp%>Q1m!t9%!#Tj%!se$7O2!wt$!s^/!s+D126!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$Rf0!#Go/!#eJ3J!#EJ&iO2S3j!sE3I!sE'kO2S3l!#V|'24fHQ!sZ%mO2Q3mQ3jQ3ifHQ3kQ3l!sa&f8f;f<f=f@fEfFO@!z2$3Q1MQ3C!ut$e!s8$!#DU$!#Dg%!s+$;!s+$<!s+$=!s+$>!s+$?!s+$!sn%A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$!#CD/O5!uE$G!#S?&7O2S3nO2!#[o%4!#[o-4O!#[o%3o!#[o84!sL+!#[o&4O!#[o12O4Q3oQ1Tf5O!#[S,5!sN%Tf7!s</7!s<$2<!#Yx%!zT&6!wI,C!s1,I!z?3K!uF'!#YE,7!#W6'3n!sV2!#Vt-27!#Ve2!#Vb/!sb0!sC$EQ1;f9Q2RO2S3pQ2H!tf+3pO2Q2S!z@0!#V{$!w8'VO2O!#[X1!#GG/!u?&Y!u?0c!u?+2i!u??o!u?@2p!u?3]!#UK%Q2_Q2nO!#4:&?!#R3&pQ2q!#XI$!#Tm$!#3?,1:!s:&!tg'p!#Q{/v!s?%2vQ2u!#4X,2g!#TX%!sC$u!#QH-2|Q24fA!#Rz%q!vq%3q!#P~/Q2l!sH&!#O_&|!#Om-30!#PH,Q2sfBQ2~!sR,~!#Vp1CQ33O2fC!sX,xQ2y!s=&S3reQ3rQ2]!#R=&Q2_Q3=!vC'Q3!vD'38Q3@!#UI%!#Q]$!vE0!s;'!zH'8!vF/3F!s?%3FQ3>!vF0!#QD&!sD$>!#Ti/D!yo&GQ!#4S$sQ!#R<$t!vR&t!vR3Q!sI&!u0'D!v#/1;Q3j!sp$!v[1!s<,!s[%k!#Sw4I!#6;2K!#6;&uO2S3vQ3iO2Q3v!w#1Q!s?&S3weQ3w!#O-B!#O$'!#N}$3Q1!#h2$3x!s?&3JQ1s!#NP$vO2S3y!#Ns&y!si=!s%59O1S3zO1S3{O1S3|O1O1S3}O1S3~!t>$40!sl03{O2!tF04!u$'!s/>!tX23!z[$!s7/zO2S4!s~23!sl'!s/=!ua4g00[!#I]$!t+$40!sy$!sB+\GS44!sE$!#Ru&3|O2S45!sJ'Q1sQ!sH$g00]!wf%!#m}-!s%~!s%l26!#or$!s$~!s$92Q45!#U{&S46!wI'2!wD+]YS47!s1%^B!s-&c!#G:&48!ze'8O2O3S49!s6'7O2!#Vx&!y-$:!y}<!{i5!z[G!z#P!tL>!s/6:!se4!t:F!t$G!~K>!w@,7!s+$8!w]$Q49!va-;!sv';!tBN!u2G!~G3}!~G+3x!~<1<!sa'!voX!se,!voj!v15!w%5!s/~!s/~!s/R!#`}2!s$~!s$~O!#c/,Q!#c&43P!#bx13O!#bn,!s+&Mf3!sJ-7Q3N!#blz3fQ!#bM/4=!#Y+I{Q3SQ3_!#U_'!#ZfY!t>L!#Z>'B!#7Z$>!u-0!tN\!#cRFf!#ZY2!#ZB:[!#[PD!su-S4?!u/^!#b}94=!#b}K_!x0$!#bx-fQ4>O3Q1{!#bc,!#]FC!#glZ!#iOJ!tv%!xXe!#hW+!x-;!#cGFU!xz'!#h/H!#f@D!#d0[!#f5CQ!#erQf!#cxNx!v`\V!#d7Jc!u4P_!#f-j3f!$9u$_A!t+$eg00_d!#FY$3S4@!#fE`1|Q4?!#3PD1|!#3PF!t[+!#e_2!#ekL!#ec$!#e[$!#eS$!#eK$!#eC$!#e;$!#e3$!#dzA1!#Qa,f1f5!#T<+!s8$2!sE/!$#-$S4A!sI'mQ1Uf3!#cP$:Q1mf3f4!#ST,3gQ!#e318!#e3%5f:O2!sR$!t=17!t=/:f7!sE+4A!s;'!tR&B!tR09!#V#,f<O2S4CQ1mf<f:!t]-4B!t]3:!t]&;f<O2f=!#fj9=O2S4D!s?%!sE04C!s;04C!sW&>O!#_w&@!#fz4<Q3n!t|%!tr'=O2!s7&DQ1mf=!sG$!#f{Q!s+G!#gGO!#gA1K!#We2M!#We%4EO2S4!$+}3L!sE'GO2S4HO2Q1;Q4FQ4G!#^b$KQ4EO2!s8$EfKQ4GQ4Hf2f3f5f6f8f9!#gA%?fDfHfIO!#f5$3!$1p2J!sv%3uO2S4I!#[G$4I!v^&ei2S3H1!$'m$S!s+$!#grd!#glAi2T!$+K$!$-O$Ti2U!s6%!tH%U!s+$!#h4/!s+$Ci2V1!si%VQ!$Eq,`Bg00a\f3f2f1O4S4J!uZ&J!uZ,W2Hn!~H$Wi2X1z!s1$Xi2Y1!s<%Yi2Z2lo!s2$Zo").
Qed.

Lemma ext_val_compose : forall sx lo n lo' n' (v : word),
  (lo + n <= n')%nat -> (n' <= 8)%nat ->
  ext_val sx lo n (ext_val false lo' n' v) = ext_val sx (lo' + lo) n v.
Proof.
  intros sx lo n lo' n' v Hle Hn'. unfold ext_val.
  f_equal.
  rewrite Z_to_bv_unsigned.
  rewrite (bv_wrap_small 64) by
    (pose proof (ext_Z_range lo' n' (bv_unsigned v) Hn'); change (bv_modulus 64) with (2^64)%Z; lia).
  unfold ext_Z. cbv beta iota.
  assert (Hs : (((bv_unsigned v / 2 ^ (8 * Z.of_nat lo')) mod 2 ^ (8 * Z.of_nat n') /
        2 ^ (8 * Z.of_nat lo)) mod 2 ^ (8 * Z.of_nat n) =
        (bv_unsigned v / 2 ^ (8 * Z.of_nat (lo' + lo))) mod 2 ^ (8 * Z.of_nat n))%Z).
  { rewrite slice_mod by lia.
    rewrite Z.div_div by (try apply Z.pow_pos_nonneg; lia).
    rewrite <- Z.pow_add_r by lia. f_equal. f_equal. f_equal. lia. }
  rewrite Hs. reflexivity.
Qed.

Lemma wrap64_mod : forall z, wrap64 z = (z mod 2 ^ 64)%Z.
Proof.
  intros z. unfold wrap64. destruct (Z.leb 0 z && Z.ltb z two64)%bool eqn:H; [|reflexivity].
  apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. unfold two64 in H2. symmetry. apply Z.mod_small. lia.
Qed.
Lemma land64_eq : forall z, land64 z = (z mod two64)%Z.
Proof.
  intros z. unfold land64. destruct (Z.leb 0 z && Z.ltb z two64)%bool eqn:H.
  - apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. symmetry. apply Z.mod_small. lia.
  - unfold ones64z, two64. rewrite Z.land_ones by lia. reflexivity.
Qed.
Lemma land32_eq : forall z, land32 z = (z mod 4294967296)%Z.
Proof.
  intros z. unfold land32. destruct (Z.leb 0 z && Z.ltb z two32z)%bool eqn:H.
  - apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. unfold two32z in H2. symmetry. apply Z.mod_small. lia.
  - unfold ones32z. rewrite Z.land_ones by lia. reflexivity.
Qed.
Lemma land_63 : forall y, Z.land y 63 = (y mod 64)%Z.
Proof. intros y. change 63%Z with (Z.ones 6). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_31 : forall y, Z.land y 31 = (y mod 32)%Z.
Proof. intros y. change 31%Z with (Z.ones 5). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma zext_fast_eq : forall sx lo n x, (0 <= x < 2 ^ 64)%Z -> zext_fast sx lo n x = zext_lit sx lo n x.
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#,Fmp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2g00CYS10g0000S11Q11g000OS12g00MaS13g007ZS14g00:<S15f0O2S16g00F>S17f0g003IS18g003fS19g004DS1:g004iS1;O1O1S1<Q19Q1:!s%4!sE&=O1S1>O1!s4%?O1S1@O2S1AO2O2S1Bg00b<S1CQ!tg$N<S1DQ10Q12f4g00bZS1Eg00cAS1Fg00_dS1GQ1>O1S1Hg00c^S1If2O1O2Q1Dg002lS1Jg00d>S1KQ1GQ!tA%Lg00dhS1MQ1Lf1!tI%NQ18Q1<g005NS1O!u=$!t#$Pg005kS1Qf3O1O2S1RO2S1SO2!sW%Q1OQ1PQ1Q!tF%S1TO2S1UO2S1VO2Q1Vi202sxn0112000020101S1WQ1AO2!u]%DYS1XQ12!u`&5Q11Q12f3g00eNS1Yg00fiS1Zg00gGS1[f2!tC,4!tC%\O2g00ggS1]Q1RO1S1^O2O1S1_!s{%g00hES1`Q1ZQ1[f3!sg,5!sg%aO2Q1]Q1\O1S1bO2S1cg00hbS1d!v%$;O1g00iBS1eQ1\!s9'!vY%fO2Q1YQ1cO1Q!t|$R_S1gQ1eQ1cQ!sf,Q1\O2S1h!ty$i_S1iO2O1n010!s#$!v<$i211ni222n0!vP$1!s?%11122Q1_!vd00S1jf0O3i231zpB0123Q!yP$Q1Df1!v~$S1k!s6$!v|%jQ!yd+5Q1EQ1FQ1HQ1I!xG'l!sF$Jf0!xH'!t~$mO2Q1SO2S1nO2Q1n!tR-000!t5$O3!tM%S1o!tP%f1Q!s1'Q1Jf1!sg&p!t[-!xY1!v^$Zf0Q!w~'q!sH%Q!wy$f1Q!wZ%rQ!w3+r!w3$Q!w-&rQ1hO2Q!vq7!vf6q!vf1!v53!u~'2Q1mO2S1s!u5&tO2Q1t!uv6S1u!uy'!wH+Q1pQ1U!{I$!ui<f0O1!u^+f1!uS'f1!uR-f1!uQJ0!uQ$!sz$!uU3!tl-T!tl's!xS%!#5=$v!}A'6KS1wQ1<f1g009=S1x!sV'Jf3!y,'aO2!~\'f!yO$yO2S1zO!u_&f0Q1zO3S1{eS1|Q1{Q!sl&a!sH+!s3$3S1}eS1~Q1}g009WS20f6O1Q14Q15Q1Qf6!zU$21Q20f8!s?/8!s?%2g00OCS23f7!#4:29!}R&24O2S25!sa%f7O2!sk'!sU1:!sU'6!sH,Jf9!sM3!~P'27O2S28O2S29pB1000!s+%S2:g00P4S2;Q1Jf8Q26O2S2<!vJ&!s3$=O2S2>!t3&2<!t`1f!t#$?!s;,!w?$:!tV3<!tV'@O2S2A!sb&!t^$BO2O2!tb1CQ!xA$Q1!sT$DQ17!t%$<O2S2E!t7'@O2!s?'A!sg3F!sK'!sY$Gg00PeS2Hg00QAS2I!t&%f1!y{$000i242Ha!z/$4S2JQ2GQ2H!si'!t'/!sF$K!tl'!uS'=!xK%LO2S2MQ!tp,!sF'>!sF%N!u#,!v;1?!sF%OO2S2P!uA3Q!t\&!u+&!sZ'@!sZ%R!u;,!u5'S!u51!t9$2RO2S2T!u@3U!u@%f;O2S2V!u0+f!vT$W!t{/f!xs$X!tk3Y!tk/f>!t[5Z!t[5f>O2S2[!tZ3\g00QeS2]f?!v>3A!ub%^O2S2_O2S2`g00RFS2a!#4V%2_Q15O3O1!}c&@Q1g!se$!sn1B!sn%bO2S2cQ1Jf@Q2c!~x%D!s2+O3!uS'dg002ES2e!sB&S2f!v1&!s4%gQ13!{\+fA!t<3C!t<%hO2S2iO2S2j!xn%2jQ2i!{Z,S2kg00S<S2lfA!s@$S2m!sN$iQ15O2!t3$!#343D!|^'nQ1DfBQ2nO2S2o!}=%2o!s`$!t0,pg00ScS2q!sP+r!vX'n!vX$!#8>&JfC!t83E!t8'sO2S2t!sU$!s~'ug00TIS2vfCQ!sF%w!s~'s!sO$S2x!t%'DfD!t%3F!t%'yO2S2zfD!t$,{g00ToS2|g00UKS2}fDQ!sM%~eS30Q2~Q2]Q1JfE!s{3G!w=$3!s'$2O2S3!#8S%fCO2S34O2S35Q!yP+34!yP0Q1JfF!sx3H!sx%6O2S37O2S38!yu/fDO2S39Q1JQ38Q39!yf&!s3,!uK+3:Q2e!s>'S3;!yc&39!xS&!#6>,G!tR3I!tR%<O2S3=O2S3>!tL&EO2S3?O2S3!#5f%3@Q3?!xk-3AQ2lQ3>!s<$S3B!sJ$?!yq4fFO2S3C!tN&H!tN3J!tN%!ub$!tA$FQ3!vo$G!z1%3G!z113HQ2qQ!sL+I!w5'C!y,%3J!w6+Q1JfI!t=3K!t=%KO2S3LO2S3M!tt&GO2S3NO2!zE/3OQ2vQ3MQ3NO2S3P!t:'N!t:&Q!zA+Q1JfJ!t:3L!t:%RO2S3SO2S3T!t:&HO2S3UO2S3VQ3T!t=,WQ2|Q2}Q3TQ!sE%XeS3YQ3Xg00:ZS3Zg00;:S3[O1g00;fS3\Q!s3&<FS3]Q12!s3%dS3^!s3'=BS3_g00=fS3`!s;'>QS3ag00?0S3bQ3bg00?PS3cg00@0S3d!#A8$@[S3e!uW$5O2S3fg00A>S3gQ!s<&!yK$hO4g00AeS3iO7S3jg00BEQ!t9&Q3cO2S3kg00Bgf0f2Q1xQ10g00D9S3lO!#A;$0g00E3f0f2O2Q3lO3dg00E_!tH%f1O3O4S3mi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q2Ef0i287__arith!s<$8Q2Eei293H10!s7$9i2:2H9!s2$:i2;2H8!s2$;i2<2H7!s2$<i2=2H6!s2$=i2>2H5!s2$>i2?2H4!s2$?i2@2H3!s2$@i2A2H2!s2$Ai2B2H1!s2$Bi2C2H!tF%Ci2D1H!s1$Di2E6__sat!sM%Ei2F!s6%!si%Fi2G!s6%!t,%Gi2H!s6%!tI%Hi2I!s6%!te%Ii2J!s6%!u%%Ji2K!s6%!uE%Ki2L!s6%!ua%Li2M5cstr!th%Mi2N4cstr!s4$Ni2O5heq_k!s5$Oi2P!s5$u!s5$PQ!#FS%~Q1}Q!#F2%!#E{+22Q25Q2:Q2>Q2CQ2DQ2FQ2JQ2KQ2MQ2QQ2SQ2UQ2VQ2YQ2ZQ2\Q2`Q2dQ2fQ2kQ2mQ2pQ2rQ2uQ2wQ2{Q!#7F$35Q3:Q3;Q3AQ3BQ3HQ3IQ3OQ3PQ3WQ!|?$p-0p-!#Jk$!s%9g00FZS3nQ3[g00G:S3og00I;S3p!sD%GfS3q!s1%1fS3rO2S3sg00]YS3t!s>%^BS3u!s1&cS3v!#Re%S3wQ!sa+GS3xQ3xQ3rO1O1S3yO2S3zO3S3{O3g00HOS3|Q!tC$Q3s!s^%Q!sY&yO1S3}O1S3~O2S40!sW$IdS41O2S42O2S43Q!u9$Q!s/}3o!tl'{Q3sO3Q!tG%4!sN'4!si=!sJG!sSP4!sSa!sJ}!u<~!u<@ZQ3[O1O3!s$~!s$4Q!#9k+VdS45Q12Q!s+-g00JPS46Q12f7O2S47f3Q!#:9%O4f!sR+!sG$9O2S48f5!sG,S49O4f1!sx/!sR&8O2S4:f4!sR/;f9!sD&6O2S4<O4O4Q!#;A+JnS4=!#:%+aQ3b!s%$cQ!s=:3_!s=9!#;V%L9S4>!s1%WBS4?Q1!#N_$4@g00WgS4AQ3fO4Q3iO7S4Bg00L\S4CQ3bO1!t&@Q!s}$Q1=O2S4DQ4A!s7'>O2S4E!sy&O8Q!ss'!uMmQ3fQ3gQ4@!u-+F!t4'g00XNS4G!sc7g00Y2S4H!sB7f;O6S4I!uhBD!tE0!uT{!vf%4?Q4?!#hG%O2S4JQ!wq1KQ!wlO:!ss$!#i?'4!#Cn$4M!w~-!sC&2S4N!x'c!tkLE!uK0!yC~Q4J!vX+O!t4,G!suWg00KRS4PQ4M!sz+Q!u_BM!tR0!ua]g00YVS4R!w=:O6!w?JNQ4Ag00Z:S4S!~|%M>S4T!sB$JQ4EO3Q4MO3!w_~!w_$4PQ3h!vc+U!t4Bg00Z]!s?7O5S4V!upI!tC%!#3A,WO8O8S4X!uX[j!s_C!t]G!}8%;O2S4Y!th+Z!t$,FO8!}C]!vuCQ!vZR!|X,[!te^!vWi!zp$!#OA%PO2S4\!#5H0!#5E%]O2S4^!{6+!tH,O!u8_!tnF!#6I&S4_!t4D[!wLP!#<P&S4`!u:G!syG^!sy+a!{;l4LO2S4b!t$+c!t$`4YQ4A!xd&4\Q4b!xA6!v|:!#8984_Q!#>O9<O6S4dO7S4e!t&,ZO8!s$?Q3kQ3mpB212!#R6$!#R+$7i2Q4__x1pB012Qi2R4__x2!s4$Ri2S4__x!#r@$Si2T4__x4!s4$Ti2U4__x5!s4$Ui2V4__x6!s4$Vi2W4__x7!s4$Wi2X4__x8!s4$Xi2Y4__x9!s4$Yi2Z4__p!tL%Zi2[4__p!tL%[!#Q'C!#gk%7!#\,$4f!s6&3f7!#[J&!#`H$!#Fj$gQ13f;Q17f4f9!#^@+Q!s^+;f4!s^,!s8$8!#eJ,f:!t5&h!t%0!#aJ-f=O2S4iQ17f=f:!t1/hg00[AS4j!t,07!#b}$f;f<O2f>!#b`+!#kR-f?O2S4k!s?%!#]p%4l!#lq+!uR$m!t\&@O2S4n!sR/Q!sR-!#_1$!t7$2Q!sM1S4o!sv&;O2S4p!s3&!sv$q!s3&BO2S4r!t'1kQ4k!uD&=!t,&@O2O3Q13Q4kfHO2Q!u21!s+t12Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[f0Q17fL!$+a%!#fX,L!#b]2N!#EW$sO2S4tO2S4u!#b]%JO2S4vO2S4w!#n`$LQ!sG%xQ4vQ4uQ4t!sf&Q1QfMO1Q4wfLfJf2f5f8f9f;f<f=f>f?f@fDfEfFfGfKOJ!}V$8!wC&IO2S4ye!s:$!#_E%!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#_$$I!s+$!tN%K!s+$L!s+$M!s+$N!s+$O!s+$PO4!#t'&yO2S4zQ2eQ1Jf4!v[3!#|^$4{O2O2S4|!vX&!s3$}!#}Z&DQ4|Q4}O2S4~!#cP%2f1Q4~O3S50eQ50!sP&4{!sE+3Q4{O3S51eQ51Q20f7!#}c-7!tD$52Q20f9!s?/9!s?%3Q23!#|9%Q4m!sE&2!#}a+2AO2S54!z0/Q2;Q28Q2?O2Q29!sN'B!yS2;!uv&2L!ug$5!#vP&9O2S56O!#|61!#`X/!#x7$:O2Q2EQ4p!#x&/<O2S57!sc3!#x#,=!#x#2!#w|/2XO2S58!|I-4!#{h%2R!t>%!sN&^O2Q2g!t4;Q2h!t5Ai!#y%0Q2]!#w?%!#r,+2c!#xW0A!#q`%2iQ1J!#v]&59O2Q2j!#5n-e!sB&!#x-&i!#qI-!#vU$7Q2oQ2n!#6},2l!#vM%!sC$n!#pa-2sQ1D!#uk&5:!x5%5:!#p2/Q2q!sH&Q!#u|+J!#u>&5;!#oI,Q2v!s>&!u^'y!#9+$5<!#oB'fEQ32O2fE!s[,|Q2}!s=&S5=eQ5=Q2]!#t/&!#uZ,9!#uZ03>!vT&3?Q1J!#sA&O2Q3@!vR0!s@'!#tv&?O2S5>!vV,!#rz$7Q3GQ3C!vV0!#rw&!sD$C!vW/3NQ1D!#r&'5!$,-%5?!vX3!sI'Q!#r<+J!#qG&!vW1!s<,!uS%U!vX&@!vX+Q1JfK!#3`2M!~%%!}`$BO2S5!#{_%fIO2S5DO2Q5C!w01Q5CQ5DO2S5EeQ5E!t;$!#a0$!#_r&!#^C%!t#$F!#^?&!#EEZ3gQ!#MO+5G!#C7'5G!#Bs<!#Bk$!ul$7Q!$Cw%5H!s3&1!|m0Q!$;Z&fKO2S5IfIO!#oN$8!x]&4vO2!#9-p!#8zAi2\!#ov$!t>%\i2]7!#qF$!#ox$]!s+$!#9C63!#B%+!wB$JQ17f1Q4}!#6D$KQ1!#Aq%!$:O%0!$:O%7Q1Yf3!$:O-4!$@k/ef5!$AM+S5L!#~9$Yf4!$:k-!sY/f!{'$!$:wL3!$:w/0!$=N-0!$@]/!#:0%Mf3O2f3!$@>7f8Q!$:y-!$3K3!si&NO!$;0+3O2S5OO2S5PO!$:f+5PO3S5QeQ5Q!sx&5N!sE+4Q5NO3S5ReQ5Rg00k9!s?&5g00kdS5S!u',!$:r$5TO1S5U!#G6'!$5N,!sG&VO3g0086S5WQ!#Ho,O!wj$0i2^1x!{?$^!s>-!#[#$lBS5X!s~&1f0O3O1i2_1y!sU$_!s[%S5Yf5f5!uA%f5O2S5ZQ5UQ5Vg00l`S5[g00mES5\!tK'2Q5SQ5S!tL$!tG'!s1,5\!v4'Sf0O!|c$!s>%T!sy%mcS5]Q5\!s%&!sz+1F!s}&5SQ1Og00nI!vF$P!w}'PO2S5^!vW&!v=&Q5[Q11!sn-IQ1Q!tj1g00njf8!sW'!ss&!v{+_O<OBO<O<!#x\-0f:!#@e-:!sQ%`Q23f9!#@W,!#?^$a!#;m&@!s>'Q55!#?32;Q2A!#@^$54!sK'!$?`,!zQ$!$>s%Q2!zB$S5b!zE&:O2S5c!#@lDQ2O!#?U/R!#:9'2_!#@k<Q2b!#?]@cO2S5d!#5q,!#@l%f=!t<-f>O2S5e!#B5/?!u%5!#B2,@!tD@!sh%@O2S5f!#A,4!#@;%!#A,+i!#A,0B!#A,&nQ1J!$7Z&5gO2Q2o!#A,0!#@O+15!s1&!#=U&!#@E$7Q5:Q2s!#A,0!#@E%!#@w%!#A,,yQ2z!xD%2z!#@{3!#@P%!#@B'33!#@q1!#@9$!sD'2!#S+,Q1DfFQ37O2fF!#@n1!s=%S5heQ5hQ2]!#?|'!#@n+?!#@n1F!#@n&CQ1J!#?r&O2Q3G!#@n1!#@4+15!s1&!v<+!#A/%5?Q3N!#@k1!#@%%!#@]%!#@k,UQ3V!v=%3V!#@`4!#@6%!#@$+J!#?9&!#@`1!s<+!sM$5D!#@`%i!s7&4wQ4u!#@&14uQ4vO2S5jeQ5j!#XQ$!#XT>!#z[$!$%&+t!s+$!$%h%Q3}O2O3Q3sO3S5kQ4!~}$l!s[&5l!#{8-!#A2+!#yy2Q4<!#xu-!#yj+:!#y`/5m!#y`47f8!s_-!#zW,O4!#B5B!#BL]D!#BL'n!#^]+!#_J9!#_G8:O6!#`{A^!t80!#r~~g!#d~,5o!uGDI!#rLG!sx,p!#vJ^!#l,N!#g2$S5q!#iI}!#z<&!#Cp&r!u]+s!tDD`!sH,WO8S5t!#i/a!#g62N!#g6'S5u!t$C!zx/!#g[O5sQ4d!#hA,5u!#g,H!#K8$!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Z!s+$[i2`4__p!#gM$`!#4bD!#L5$3O2S5vQ13f9Q17f5f4!#6e,!sI%6O2!#f3'9f7!#7,-GQ2HQ5a!#=L/!#=w$5O2S5wQ5aQ4p!sE1!#Fw%!#c,$5O2O3Q4gQ13Q4mf@O!#gu,!sG$8!#9Z+!s+J!#biT!#bc%!s+$`!#bi$N!#bi0fN!#Iv2P!{A%xO2S5yO2S5zO!#B}0NQ!s>%{!#@'%LO2S5|O2S5}O2Q5zQ5{Q5yQ5}Q5|fNQ1QfOO1fLf5f;f?fDfGfJfMO!#O]$8!v3&KQ4sO3!#PU~!#PU3!s+$\!s+$!#P@/O!$BE$!#PB%!tn&3Q!#Kw-!#bL$5~O1O3g00oGS6!$ng$!z<$!#=J$1Q!#lO$!#Ol%!#PG&5!#PG16!#PG,6!s'$!#PJ%5!#PJ-!s\/f6O2S63O!#PMKDQ1e!s+$gf4Q1JQ1v!$IA$64O2Q1vO2Q!s0%!$iD,!u5$!y#'0O1O!|f%DQ2<!sX%12Q4zQ5K!ud04Q1Yf2!ud/3!ud24!ud/!#Rb%!#S`%!ua'!sY/!}i%!u^8S66!uaA!#Am$O!ua&7O2Q5OO2Q!s0$!ua%i2a2Hu!|&$ai2b3Hk2!s3$bi2c1!$Fo$ci2d1!$G1$d!}o'Q1Q!$Ce$2S68!v5&1Jf7Q2!vn+!v<,!$nR&!tB%S69!y8+f0!t}03!w`$!}@$68O2S6:!u0&;O2Q6:O2Q!s0$!wk/g00ocS6<!#5L&D!wB%!uz0!se1S6=O1Q1AQ1AQ!s^,!#5j'D!tx%6=!#P'&!sC,!sI+O2S6>!#V?+2A!t+$S6?!#56'2Q6?O3S6@eQ6@g0073S6A!|U+1DQ55!sZ&B!#UB'!s>'!#49/5O2S6CO2S6DO2O3S6EQ!#UO7!#R=$!s9+5Yf3f3!#Tu%3O2Q6BQ!#jT0!t-&!sa-!$eQ$1O2O2O2S6F!sO<5O1S6GO2S6HO2S6IO2Q5]!vJ+!s%-DQ!#Ul8!s1/D!sS'xQ12g010@S6J!s:%g010cS6KQ1Df1f0O2O4O2i2e1m!sc$e!s+$1!vi$F!wT&6F!wI'!s=%O3eQ6:Q6I!tp:8!tpF8!tp/Q!tk'Q6KQ18!tf,!ta01<!s%$!y7%<O2Q68Q6H!tR:O!tRFO!tR=O!tR9S6L!w~$PQ5^!}d'Q6G!#Xr%!tL,Q!s%$!tD9!#Xo,!#Z[,S6MQ3rQ1!#[l%!zb&NO<OBOBS6OOBO<f0O4Q6EQ6A!#bL+4O2S6PQ17f4!{b&QO2Q13Q!s;+D!z8%Rg011GQ6PQ6Q!sC,IO2g0120!s>$PQ1xp-0Q6!#_r$!s1%Q6PO3eO3!|0-7!uF07!s=&5XQ17!vU&!$%L$!#^=&6Sf4f4!|F&4O2!yS&6OO<O6f2O4Q6R!uK$7Q1!}x%!s1'!~s$T!tI>6S!vQ$5Q6N!s|-f4O4Q6TQ20f@!#\T-!$nP$6UQ23f?Q2_O2Q4kQ5d!#Sw&9!#[FC6C!#[F-!s4$6T!sZ1!#[>,6C!#Yx?!uU%V!#Bd,4Q2;Q5;!s@$!tc';O2S6WQ6V!#Aa+38!xE&!#6A0!tp$3!uY$X!ts,36!vn+3=!sY1S6!$p+/Q3D!$p,36!$p,03E!#[q0S6[Q2]fG!t%$!#X^,=!#[t0H!#X]&EQ3FO2Q1DfH!sr$!#[q0!s:%!t{'EO2S6\!$hF-fIQ3LO2S6]!sL%6]!s6$!#[~-!sH%Q17Q3L!#Xg/SQ1DfJQ3SO2S6^!v}%6^!#\03!sH%!u='S!#XF$6_!#5U&C!#\>1KQ5B!#5s+B!#\>-4xfL!#\71!$&=%6`eQ6`!$m4%M!#GL2O!zc%aO2S6bO2S6c!x}%!v{+6D!#\[05{!v|&6DQ1JQ5{!y3&Q1D!s3'S6d!#\f0!s>$Q1xg012Vg013<O2S6eQ6Te!#o2,Q6d!w/&d!sz'!#[2$1Jf!$ti3Q!u-%fO2S6gO2S6h!tI&ieQ6iQ!#tZ5!#tPD!#V%:Z!#QwC3gg00_AS6j!tH$hg013!$:6+!#Pu,!#RhE!$OF+6k!#uPG3Q16Q17!%1j+!y{$!y>'f1!yl&l!|X-Qf0fIfDO!#uX'!|F'5!#L'&!#Kq~!#Kq+Ni2f3Hk!#uF$fi2g3Hu!s3%gi2h6heq_!s6&!$i~$!#L5&!#aw$S6m!#Ep&5!s+$!sB$0!#Df+0!#Df1!#EH%c!#;<&!sN&!z:$!sO12f3f0O!w2%CO!#sp'AO2S6nO8!#J?%g014@S6of2O1O6!|/&!#JZ&DQ6=!#Ff%!#=f$!%&-$b!sz$c!s+$d!#Kf-Q3xf0!#CD$!sm$DQ28!#HU2!#F,&5bQ5OO2S6pO!#F,,pO3S6qeQ6q!sP'!t%-5!$VC%6r!sY+4Q6rO3S6seQ6sQ!#F['5!s^06O1O1S6tO2S6uO3S6v!sM3gQ!$4#$!%;X-O3S6w!#FeJ5f5Q5ZQ6u!#F#52!x6%!t%+!#={&x!tC&O1S6yO1S6z!#FA;!#B{H!#BJ-6tQ6z!#BEN6M!vI&Q6y!s^'!sa'3x!sa&6xg015eS6{f6!vQ+!#B{&6!vV$<!#tk$!#BY$w!$6f&!$6W$B!#?B-B!y=$23!$1]'4Q15f!z]$|!sL&!#oc$!s1%!x+$}!#>x0;Q5g!#tb-5g!s1,cO2S6~!#>A+5!#K9%f;O2S70O2S71!#@L=6XQ6YQ6ZQ6[!#sa%>!#@W$4k!#<]%!#rc/!#@W1fA!#sPEAO2S72O2S73!#>`-Q2]!#='&!#>]+L!#>]0J!#>]&SQ3TO2Q6^!#>V0!#='&!#>V$SO!%#s/!#<r%S74!sI%74!s6$!#>S-!#=<&7!#=9%!#>S&4tQ4x!w&%4x!#>I3!#=D$!#=d&t!#=r-6c!#>F1MQ6b!sR+6b!#5c$75!s7&5zfN!#>I1!#^%%76eQ76Q2]Q6h!#r]$2aQ3JO!%'s,P!#<W2RO1O2S77O2S78O2S79!v]'NQ1JQ79!#s5%Q1D!s3,!#>;-!s;&!vn'NO2S7:!vq/Q1JfQ!tE3S!tE%!z-$<O2S7=!%#B$7>!w>&>!s6$!w>-Q!sI&Q!#tG$!w?-5D!t4&R!t43T!t4%?O2S7@O2S7A!$4`$7!$?O%7B!wn3Q!sI&Q!#tL'!%'8$S!t%3U!t%%CO2S7!sy$EQ4vO!#uP2!s<+!xe%v!x9&F!t&'!u,$T!t&3V!t&%GO2S7HO2S7IQ5IO2Q7I!xf1Q!s?&S7JeQ7J!$OOD!#u|%oQ5kQ!$x-8~O1S7KO2S7LO3Q4!%3v$7M!s`&!s/0!$rD-!#v4>7f9!#v40!$pY/;f3Q!$p00!#s?t!#of+7N!#s?cb!sx0!#s<]!#tsEQQ!#tFH!#sS\!$`0l4\Q4J!$ZJ45oO!$c^]!$_8+!#t6F!$_E,!sH;a!#tzoS!s/$^!$b|&!#gZ'7O!{}$!$]MH!zR/!u+:e!#K#I\!wU$!$A\'7PO!$]XM!#K9$!s+$!#uQLY!s+$!#uW%!$\XE7Q15f2O2Q13f:!$\3$3O!#uF27!#=&,f:O2S7QQ17f:f8O!#uQ27Q!#?M0!$ZA0!%?C%!s{$;!#?x15wQ4pQ4i!s;07QQ7!$H/%!#jf+gf;!#Fz0!sx&:!tu%7QfC!#9E$1Pf:!t41!s+V!$Z#gV!$Z#4V!#9\2X!uE%S7RO2S7!#;#%fMO2S7TO2S7UO2S7VQ1DfVQ!sJ%WQ7SQ7R!sc&Q!$Z'%7UQ7TfVfM!#v8%!$Ys,fUO!$Xk$!$Yu$PfL!$Gj~!$Gj5!s+$!#v;5i2i6heq_!#QQ%i!s+$!#vI'!ty$3O2Q6!{3%8Q1<g016IQ65O1S7XO!{3%X!sD+f5O2S7Yf0!#tH'!#nv+8Q1<O1S7ZQ7Zf4Q7X!#nu'!z3'ZO2!#Ob+1Jf=Q2PO!t$'4O2S7[O2S7\!#?/&f3Q7\O3S7]eS7^Q7]!#hC&uO2Q6veS7_Q6v!#OX+6!#OX/7O1O1S7`O2S7aO3S7b!sM3gQ!$GF$!#OX17c!#OXJ6f6!#ew%6O2Q7a!#O_4!#OG$!tY&dO1S7e!#OGm7`Q7e!#OGT7O1Q7d!#OG=Q6{f7!v;+!#OB&7!#OB2S7fQ7c!$E70C!#OE-!%RI$7gQ23!$@<&7hQ4r!#O6&sO2Q6W!~w/S7iQ2;Q2t!#N{$7jQ6}!sT&70!~H/33Q57O2S7k!#et17l!#hP536O2S7m!#f^,<O2Q6\!s`1n!#fV0K!#fV37o!#fV0LO2S7!$,L+!sI$q!#P9%?O2S7rQ2EQ4q!#JS%7!#hK1S7s!#P?/B!t?5t!#PB5BO2S7uO2S7v!tI1wQ2]!#f+&7xQ2aQ6_!#P='K!#L^%5BQ5CO2Q74!#LN+S7yQ2e!#Oz'z!#R<&B!#:?,!#O[%7Q4xQ4t!#:?+S7{Q2l!#e|&7|!#P1%!#K~,6bQ1D!#OS%S7}!x4%7}!#KY/S7~Q2q!sK'80Q!#Om+{!#K2,S81Q2v!#On&8!#gj'!$^u%8!$E,,OQ6gO2S84fO!sd,5!#PW%!sC'6eS87Q86Q2]!#OG&S88Q2aQ3Q!#P]'7=!#P9&UQ1J!#N^&O2Q7!$q:,S89Q2e!sC'S8:!#P7&!s4$;!ve,!#NR$7Q7BQ5!#nM,S8<Q2l!#NU&S8=!#OX&!#T#,vQ1D!#N%&S8>!vg%8>!vg18?Q2q!sL,@Q!#ND+J!#M_&!vp0AQ2v!#Mx'8B!vq'I!vq&C!#O&/U!#<L2W!#<L%8!u+$EQ5|O2S8FQ8!$c6'S8G!#O,%!sE+HeS8IQ8HQ!#iV@!#EzF!%1i$16gS8J!s=&7OO3S8K!s-$!#Er&!#hMD!|3$0!$-t%!#`8,!#8k,3!#hC'NO!%OS$!#hA&M!s^&M!#GC,8L!sa/!#>M~!#>MK!s+$!#>C/O8!x9$!$TQ&!$1{$S8Mg017J!s8%Q!#<i$!#<Z$!#8@97gQ7hQ7iQ7jQ!#7#17mQ7nQ7oQ7qQ7rQ7sQ7tQ7wQ7xQ7yQ7zQ7{Q7|Q7~Q80Q81Q82Q85Q!}L%88Q89Q8:Q8<Q8=Q8?Q8@Q8AQ8BQ8GQ!yYG!#KR:P!#K0H!#O_$8K!#Rd&!#JsAS8N!yb$4Q1Pf0O2S8O!#7`&ef!#?M/!#7_,QS8Pf0fNfJO!#o-'!sZ$8!#Dt~!#DtN!s+$!yM13!#m>'7[Q8MO3!#C_/>Q2TO2Q7YO2S8Q!#CU'4Q8QO3S8ReQ8R!sW&7aO2Q7beQ7b!#CO+!$7A-xf8O1O1S8SO2S8TO3S8U!sM3gQ!$^D&!#CO/8V!#COJ7f7!#CO%7O2Q8T!#CO:!tY&WO1S8X!#COm8SQ8X!#COT8O1Q8W!#COA!$aY'5_!#k_/8V!${-&53Q20fD!#C@-DO!#k_$Q5c!$2U%~Q2G!sF'JQ57!s=$!#Pz123!$u=&8Y!sR%fDO2S8Z!#Ag&2!#CI'38!#AB18[Q2;!#C]'8\!sN'3O2Q5!{y'1DQ3>Q2[!tH3S8]!#C|51ef?!y%/S8^!#S@,ef@!sC/!#=F%!#:}%efA!yc0!t<2_!#DX/1efB!#8G-`!#CN38a!#CN4Q8`!~h24S8b!#Dl%A!#n#%r!#?,&4!w13!#Df,D!#n#?39O2S8c!t6/!v>&4s!$0f/a!u{+5y!t<=Q6f!$0n@g!uJ1Q2]Q3?!y[%!#o2'!#}u$3S8d!#BD'3C!#BD%1<Q1J!s5$!yw$!xb$!s3%S8e!#kZ0!s>$Q6eQ2E!$&`/8e!uA%8e!sk'!%k`%N!sn&feQ8fQ2]fQQ7!tg07!tg'g!#G_'R!tf&7@Q7A!t^$fRQ7@O!$0U1!s:%!#I`&@O2S8h!#q$/SQ7!{s$!%#u%8i!s6$!vK'Q2l!sH&Q17Q7!#D#/7HQ1DfTQ7HO2S8j!#C~%j!#lB2!sH&!u@'!$%=$S8!%6/%Q8E!#k{0fUQ8!$bL+8!$bL%8l!sf'WfVO!#q50!#Xn%8meQ8m!$0X%W!#D?2Y!|z'nO2S8o!#Kz%NO2S8p!w0/8p!t?&q!#qn-X!su3Z!su'rO2S8s!y:'!s{$OO2S8tQ1JQ8sQ8tO2S8u!yG%!s6&!yD1!s;&!wi&!s1%!#qu0Y!tL3[!tL'vO2S8w!tF&PO2S8xO2S8y!x:&yQ8x!x:0Q8w!s9$!sD$x!x;/!si%QO2S8z!tE&Z!tE3\!#3|&S8{Q8zO2S8|!xd&|!xd3Q!sI&!vu'z!vu&}!vs+Q1Jf[!t13]!t1,~!tb&RO2S90O2S91!y@1Q8~Q90!t1+90!t1%9!#[a'!u<$\!t13^!t1+9!%|Z&SO2S94O2S95Q93!yu1Q93Q!sB%6eQ96!#e;E!#;4$!#rJ&!%kC-7KO1S97O1S98O2S99!#re597O2S9:!#r]+9;!ss&!s/+!%j\+!%lG-xQ98O1S9<O1S9=O1S9>O2S9?!sR09=O2S9@!$k$+40O3S9A!#sL$!#tB7!$Q;$9B!t`+!$kt3!sQ'9>O1S9CO2S9D!$l829@O3!s:&40g00\G!${z$]!vj%<O2Q3sO3O3S9E!t[$41!t8+!ux0!%hl4!#uT=!#uO%f4!%/2%:O2S9FO4f2Q!$lW8;!sO&;O2S9GO4f3!sB'8f6!$m=,9H!#v2]!$l?[=O6S9!#uxBJ!$lB~!$lB2!%_F'9J!uJC!$ipN4!~f$S9!#LP&!scA9K!tZ0!uiH!trb1:!tr+L!trILQ3g!%_1+!%RmE!s=:R!u/Vh!%fC0!%baJD!#Wq'!%Ze&hQ4NO3S9MQ9L!%bZd!$q/PQO!%]a~!%]aK4\Q4@!#yT49J!tm^!$r6EQ!#UpN!|V,!%m\$9!%]{'9!%_5HW!vM`!yO&!yI+Y!#|{K!#|NF^!srJ!$t'_!#6~8>O6S9P!$JOP!%qb,!s$9!#~Opi2j5__x1!#Lr$ji2k!s5$!$Y{$k!s+$!#~mL!s%$!$u4$<Q17f6!$u4/!$s|$2WQ17f<!%\;/13!%Nr$f;!#LW&8dQ!%[=8!#wd%f=!#G;-GQ2H!#~Z1S9Q!$#E2!#NF%7!%4~%!sT/Q4mQ5eQ4q!s;1!$8c%f;!tG&8!$#5$4Q1Pf=!sr+=O2S9R!u;$ifG!#E6&f<f=!tp'!s+h!$#PZj!s+$k!s+$!$#\/^!$#\4^!#F{2`!#JX%9SO2S9!&>9&UO2S9!s'$VO2Q1Df^Q9S!#Ky$9U!#B{$9TQ9S!sh&Q9VfUQ9Uf^Q1J!sH+!#WI'U!#X'/9Wf5f;!%Zv%AfIfKfPfQfSf]O!#`z$!#h{%!sf,T!#XN0!$no%fTO2S9X!yg%3ei2l3H1!&9r$li2m3H1!#c,$mi2n3H1!#j#$n!s+$!#c-~!#c-9i2o!%Id%!tW%oi2p!s7&!tu%pi2q!s7&!u;%q!s+$!#ca;!vC05L!v7%7Y!v,&!$%a-Q61O2S9Y!s7$!s[%!$v#&6!$v#17!#[e,9Z!w5%Y!$Lh$!$v#&!sY/!%$J$!$v#%S9[!$v&0!z1$!$U2&6f0O2Q2?O2!s/$!$xD0!$Uk$O!tX+9YO2S9\!u#7f0O2S9]!te'!tBA!uv&9ZO2S9^!tN&Q!s0$1AO2S9_!tR=2!~T$`!vS9!ty-^!vD9!u\%!v7&a!ts2!tF4!wc5!uY,!w@/!tm-?!wA-!t,C2=!u=89^O2S9b!vj+!tu=g017nf5!w_$g018PS9cQ17!s8&Q14Q9Yf5O!%#Q%9Y!zA$9bQ10Q!sO%!&To'ef8!~l1d!sf&d!$8u$!tr,f1Q1Y!%b~$!ux'9Q5c!uk&S9eO1S9f!xm>!&aC'ef:!tB1gO2S9h!$'A$9iQ!s6%j!%Pw&1Q17f8!sc,9!sc1kO2!$|O+9!#6a%!#w?,!tP-!&a='e!$9i0S9lO2S9m!$+Z$9l!{w2S9n!$3v,D!uz%DQ9jO!$|4B9Q9jQ6>!yl'h!tg,:Q1ef0!t:$!y3,!#oq&!$-E&9o!wI'f9Q9oO3S9peS9qQ9p!$]95<!$]9%9!$]9+;Q9rO3S9seS9tQ9!$]<,<!sa0=O1O1S9uO2S9vO3S9w!sM3gQ!${d$!#iT/3S9x!#p9J<f!$x]%f<O2Q9v!t#'!#p92!tY&yO1S9!$]'n9uQ9!$]'U=O1Q9y!#p9A=!v;+!$4b&=!v@$!$4b-9{Q9xQ20f>!#p>-!&ea$9|Q20fI!s?/!&YW$9}Q23!$px%S9!$\@%fHO2S:0Q7!%uU%Q3TO2S:1!#@M-S:2Q2;Q3MQ5fO2S:!%dr'MO2Q7!#cD,5CQ7uO!#ng2:4!#o}8C!|D0:5!#o}/D!#:K,:!$tv+!}%+E!sF/7!tB58!#p'2F!sW/9!#p'3::!#p'5:9O2S:;!#p-1:<!u:&5x!#ny/f!tt+78!#ny=7;!#ny?7<!#ny1!#qB$G!t9%:!$HE%Q5D!#qB=J!t0@4v!#p'3!#mO%S:=!#nD,@!#e8$:>!#nD'S!#nD&DQ7EO2Q8i!#I>+S:?Q2e!#mw&:@!v%'!s4$!%$E+Q!#mQ$7Q8jQ7H!w~,S:BQ2l!#mv&:C!#n1&!#i&+8DQ1D!#mF%S:!${m%:D!#hY/S:EQ2q!sK+FQ!#m`+S!#gu,S:GQ2v!#ma&:H!sJ'R!uh&!&``&1DfWQ8nO2S:JfW!sd,K!#nJ%!sC'LeS:MQ:LQ2]!#lt':N!#m},!$ay$S:O!#m}'8w!vj&8xQ1J!#kp&O2Q8y!vr/PQ2e!sC'S:Q!#mM&xO!#mM,!#k]$7Q8|Q8z!v&/RQ2l!#k`&S:S!sJ$z!vq/90Q1D!#jw&S:T!vr&T!vr2UQ2q!sL,VQ!#k:+J!#jN&!v{0WQ2v!#jg':!%cj%Q94!u{&Y!v|+Q1Jf]!#K{2_!#8^%2S:ZQ9XO2S:[Q:Z!t,,\!#kq%!sE+]eS:^Q:!#8&&!%o?3!#fQ$6Q12f!s}$_f1!#f[+!$7ON!$7D%S!s8'NO3S:`!%LU-!#U5F!tu&!|a%!$ux$gf0f1O2S:af1O!$7J'!#P?$!$yB+efV!#610bfUO!$y,0T!su&TQ9WO2S:c!s-$!$7`~!$7`Fo!s+$!&dR$!#Lb<9ig0194S:dQ9hQ5cQ!#@&$!#?R$!#;8/!#;%+9}Q9~Q:2Q:3Q!#9^1:5Q:8Q::Q!#7V&fEO2S:e!%dE+FO2Q7:!#6D-S:f!#6G/H!#8v4g!$$f0U!#8k2h!#8k%77O2S:i!#8n+7;O2Q8h!t=1j!#8i0!%2T3S:k!#8l0D!t>3lQ:=Q:?Q:@Q:BQ:CQ:EQ:FQ:GQ:HQ:KQ!#4G$:NQ:PQ:QQ:RQ:SQ:UQ:VQ:WQ:XQ:\Q!|L$!#uBS9D!#u#6!#QX$4!{4$mO2S:n!#tv3z!#t6$:o!sf1!#u;6!s%29CO!'<Z$:pO1S:qO1S:rO1S:sO1S:tO1S:uO2S:v!#t?39O3Q9BO3S:w!#sw'O2S:x!tl&!s/+!ta+7L!s/&9A!#t[%!uL&y!uG,!u9G:uO1S:zO1S:{O1O2!sL0:r!s7+99!u'37L!u'&O3S:|!#uU%!u/'}!%d59u!s+$v!&Us+O2S:~!t='{O2S;0!#wC'!vG2!sN,qO2S;1!sN+!sE+9:O3Q9EO3S;2!t_-S;!&aI&!s/+!to;!t2,z!y@$!v+0tO2S;4!sV:pO2S;5O3Q!tI26!wVB;0!s/'1Q!ve2!tz'n!s/4!y-+y!sA3!ua6!sJ'!tY+!sw?!t$=!sJ>!uR<4Q!{70!tN=!uPF!sJK!&fqx!$tE@4Q9GO4f2Q9H!#}`,5m!#}I'9Ff;!%k2-O4S;7!$tUv5r!%8$0;8!#m7I^Q4A!#zV,8S;9!#sHY!tAK9L!&_v1S;:!#vRZ!v1B3g!t6,!t1,G!sr[!#rV+9I!#yj]!$y9Ea!w|D!$z3/;;!#{I^!#}e8;8!#};KM!#};25rQ9LO3Q!&X\,O8S;<!tp[B!tWO!yp0=!tA[F!wjC9O!{MBNQ!&l62S;>!t]D!&aY~!&aYD!$#E'E!#{v5FO8O8S;?!tp|!&ZV,7N!t;%@!x-[!$'^O_O!&`/~!%{N,;A!t4D!$%-,Q!uz%B!sZD`!xj`!#~c%!&`#';C!suc3g!$#Z+!sr`!#:u$9!$7I';D!tia!$'E$!&a_';E!suC!%&9E!~}9;AQ9PO7S;!#3OC!yWF:`!#Tx'!sS?:`!%2x3!s$G!%'Uuj!s+$!$'rW6m!#V4%6f9!#YU';G!s;&!&4o$!s3&!$P`%;H!sL'I!%a=$!#\;+f5f8!&_x$!sI%!$&=%!sF&5aQ17f9f!&Tv,!tJ'!t5%!$+^1!$nl%f7f?O2f:!$+],;!#`<%f>!$IV-!$'H%qQ17f@!&`<$!s@&!$,5%!$+J0!$,21!#vm%7!%HF&;J!sT35eQ9R!s;09QQ5e!#VG%CO2S;K!s3&EO2S;L!sR04!'Jp%f=fBO!vK$>f!%n[+A!$,v%@!$,v,D!t^+!&7?%;LfN!#a'-1gfCfDO2S;M!sQ%;MfE!#i}2!s+~!s+1!$-\s_!$-\+DQ1Jf_!#a\2a!#^B%;NO2S;!$SS&VO2S;PO2S;Q!zY&JQ;OQ;PO2Q1Df_Q;NO2!s8$N!sk&Q;QfVf_Q;PQ:bfUf2f3f4f5f6f9f;f=f>f@fA!%/G%LfQfRfTf^OP!}m$8!wU,:c!wL%:cQ9UO2!$ij~!$ijF!#_WGO3O6O8Q!%XR&9O1Q6of9O1O6i2r2HlpB012r!'c\$4Q9kf8O!#{d+Q9e!wj%9n!#`7m:eQ:fQ:gQ:hQ:iQ:jQ:kQ!#]zl!#5R+!#gK8:_f!&Wo&3O2O4S;R!#gFISQ12!#gF%:`Q5rO3S;S!#Cl%7O!s7$O3Q4A!#9W-!#8ZJ!#7[,!#jW$gQ1eQ:af!{g$T!$+h,f!%ac$:a!#gi0!}L%f0!{L'O!$3K$8!sv1!zy%!$-~/!$~a$:c!#gg~!#ggl!uD/!$+0%!uD/!&M}$Q9h!$5X+!sQ%!$'1$S;U!sT/70!#3f$V!w>-!%b?$ef;Q57O!$-%%;!'uQ$S;X!$+L'f0!sF&!#k}&<!#k}/;YO!$5:8DQ;U!tY&Z!tD,!t#'f0Q!s`4S;[!sc&;UQ;[!$t=&1!#9R':Q71O3S;\eS;]Q;!&Tm&9vO2Q9weS;^Q9w!$'O+=!$'O/>O1O1S;_O2S;`O3S;a!sM3g!$#]%!$'O1;b!$'OJ=f!&'_%f=O2Q;`!$'O:!tY&cO1S;d!$'Om;_Q;d!$'OT>O1Q;c!$'OA>!v;+!$'O&>!$'O3;eQ;bQ20f?!$'6-!'ij$;fQ20fJ!s?/!'\X$;gQ23!%u$&;hQ4y!#nL&S!#;z%5Q5C!#>I0S;i!'Qs0;Q4uQ34!sW+4uO2S;jQ8c!t='DQ5{!'^m/!s+%!#oF%:6O2S;k!#B%+:!{Y$7!s1$!%HN1S;l!$&m2G!$&m,;m!#o]3;n!$&m5;mO2S;o!#oh1;p!#r=%FO2S;q!#r=+GO2Q8;!tV1r!#r=/I!tF5s!tF05!#p}2;t!#r=&;O2S;u!#r=,?O2Q:A!t=1v!#r=0G!t>5w!#r=0H!t>3xQ2]!$&3&;y!$&|,!%wq0fT!$&y&HQ7IO2Q8!&ra,S;zQ2e!$&:&;{!$&y&HO!#E#,!$&0$7Q:DQ8!%79-;|Q2l!$&0&;}!$&h&!$r7,RQ7W!y]%7W!#~x0;~Q2q!$&E&<0Q!$&7'8o!#~o-<1Q2v!$&'&<!#5N&8!'kD$S<!%:n,XQ8rO2fX!sa,4!$&i%!s@%S<5eS<6Q<5Q2]!$%n'<7!$&i,x!vV0Q8!%{I&8zQ1J!$%d&O2Q8|!v_-<8Q2e!$&%'<9!$&f&z!v`0T!v`&TQ90!u|-<:Q2l!$%v'<;!$&X&!$&f,4Q9!s4$4Q95!va1<<Q2q!$&''<=Q!$%u+J!$%8&!vj0>Q2v!$%Q'<?!sS&9X!vk&!&Yv&9VQ9!'f5+<A!$n}&TQ9UO2S<BeS<CQ<B!#5l+!#Ah2!#AQV;SQ4NO3!#AN+!%|S&Q1LO3S<D!#A\&!s[/4YQ5rO3Q!sD$!#Arh;Tf1O!#>[/1AO2S<EO!sH&!'fG%!#<Z&!#B%5!#K7$WO2S<!&<I'efW!#>$/<G!$yu$!#BJ3!$''$UQ:bO2Q;PO2S<H!s3%!tQ-U!#K~%A!$'G~!$'Gn!w$0U!$F9$!uF-:!%L+%iO2O3S<IeQ<I!#Bg/!v4%;!#@u$57O2!s0$S<J!sl$S<K!x5-Df!&rZ$!#BS&!sa$<!wO,=!wO1LO2Q2XO2Q!s0$!x[%M!#B^4<J!sB&N!t9+f0Q!sP/xQ12Q<N!tG%<K!sU$g019WS<O!se$!yf+!#Bk&kO!$G#+7kO3S<PeQ<!&o`&;`O2Q;aeQ;a!#Be+>!#Be/?O1O1S<QO2S<R!#Z0'>!#Bb/?!#Bb3<S!#BbJ>f!&F{%f>O2Q<R!#Bb:!tV&TO1S<U!#Bbm<QQ<U!#BbT?O1Q<T!#BbA?!v;+!#Bb&?!#Bb2Q<SQ!&=E%6UQ20fK!#BP-KO!%}3%J!#B<,fJO2S<!&;]&5BO2Q;j!#>8-!#BI26c!'zh%!sW$6c!s1+3!+2;/!%wp%!#BN87!$D[-:!st$7Q15Q!#AG/!$D[21efH!#BH,<W!%|}DQ<W!tQ0124!#T9/!#BK$I!t\%<V!tT&5I!tT=fL!tD@5|!t<22]!%1|&2aQ8k!#@r'U!#=A&DQ8EO2Q:DO!%4+/!%2&&!#=2$!s1$!%Q#'W!s?%7WQ7R!uU,Q2l!#@,%!#@X%!$D^-nQ:J!wd%:JQ!%3m2!#@<$Q!#@''8s!#bm-2v!#?w%!sD'rQ1!&rN/YQ8vO2fY!sX,|Q2}!s=&S<XeQ<XQ2]!%/>'2aQ8}!#@C+~!v$&90Q91O2Q:T!v$0!%-j+!v%$!s1%!v%'!#?P$7Q95Q9!$kg-2l!$Bk+7!$BL%!#@/'XQ:[!v&&[!v&3!#?m'<!&r;,!#?/%!v31!s<,!sM$9U!v4/;QQ;O!v-1!#`J&S<YeQ<Y!#?i3!$'u%!$'l+!${5U<D!${52!#?B9!uR'A!#B$%Z!#i&'f!%h#$8Q2aQ<ZO1!#a2~!#a2j4O6Q;W!&:v'DQ;ZQ:d!#W#$Q!#V%$!#Ur$!#QX/!#QI+;gQ;hQ;iQ2;Q3TQ72O2S<[Q:1Q7v!#5#+!#Pq%!~y1S<\!#5v/;kQ;lQ;nQ;pQ;qQ;rQ;sQ;tQ;uQ;vQ;wQ;xQ;yQ;zQ;{Q;|Q;}Q;~Q<0Q<1Q<2Q<4Q!#Ih$<7Q<8Q<9Q<:Q<;Q<<Q<=Q<>Q<?Q<AQ<CQ<B!$@2S!$63:!s/&5!s/&99Q9:O3S<]!$4:%!$<T%<^!sq&!s/+!sz;!$<8';1Q!sl4_!sl'!s/=!$?]440!$?]/<`!tPB!$;l%sO2!$;+%!tM+a!s`,9?Q:mO2S<b!tO'!s/>`!t|4!sJ>a!swF!s\P!t$~!t$@!$:|~O1Q!$:3D!$8eD!$7l[!$5fD9IQ!$59H!$3iD!$2pD!$1[f!$03D!$/@D!$+ff!$+9bN!&+=/!t<D!$'dC!$'7f!$&pg;S!$&pG;S!$&pS!$&l~!$&lT;GQ;I!#C8$f4O2Q13f>Q17f8f!#BM-!#G0$5Q!$%k6<!#DD$f6f>O2f9!#DA,!#Q6&!$'X,=!#By-!tD%<O2S<cQ13!&Hj$f?f=!tH-4lQ4oQ2EQ4iQ<c!#=g-Q2WQ6|Q;K!s;04q!tE'f@O3Q14f=f<!#D&&f?Q!$%'$>!$%',BO2Q;JQ13Q;KfL!#F2-!#U5$AfBO2fCO2S<!&[d%<df!#MF3!s+~B!$$wt`!$$w+!%0U&`!$$z2b!#Wl&eO2S<fQ<FO2S<gO2Q1JQ!s6&Q1Df`Q<eO2!s8$e!s^&Q<gfWf`Q<FQ<GfVf2f3!$$k1!$$i$MfRfSfUf_O!#D[$!$$i,<H!w2&HQ;PO!$$i~!$$ipQ1DQ;V!#\b$<OQ;U!#x%,!#F`O<[Q!#F0~!#F0@Q1!%r9V!'XA,!#M&96kO6!&b0F5HQ6l!#3o'!{n/f0Q<F!$gg,!#k%';PQ!#k%$!#Lv~!#Lvn9m!#Lv,9fQ6oQ9e!$/,$s3Hg!&`@$sf0O1i2t1bn200212t000010211000!s'$i2u2b!#Or$!'&I$tQ9`g01:8S<hQ2=O1O6Q9\Q<hQ9Y!s3$63g01:YS<i!$'H'6!%sK/!&s2%2=O2S<j!#6<'5Q<jO3S<keS<lQ<k!sZ&8TO2Q8UeS<mQ8U!#b-+8!#b-/9!#`V$nO2S<o!#8^'8!#b-/9!#b-4p!#b-J8!'YD&f8O2Q<o!#b-:!tV&qO1S<r!#b-nnQ<r!#b-T9O1Q<q!#b-A9!v;+!#b-&9!#}j3<sQ<pQ!'U~%5`Q20fE!#b1-E!#_q$tQ8YQ8[Q8\Q!%qo18^Q8_Q8aQ!%op&Q3RO2S<!#yd,5AO!#Z|&4t!#Se2!#yl06a!#yl3<!#yl06b!#_g0S<x!#`t%CO2S<yQ2EQ8ZQ5>!t51z!#`r/F!t45{!t403C!t43|Q2]!&45&<}Q2aQ8!#zo+O!#]y%6gQ6hO2Q8!&6i-<~Q2e!&4/&=!%$b&6g!#>r/DfPQ78O2S=1!vK%=1!s6$!tU'S=2Q2l!sK+!#zk$8!#^5-7<Q1D!%p,%S=!$%b%=4!#^?/S=5Q2q!sK+6Q8g!#5^%7A!#BA,S=7Q2v!%%^&=8Q:>!sM&8ifS!sL,9!#a@%!#~1%=:eS=;Q=:Q2]!&3f'=<!vJ$C!#aF+E!vK&5|Q1J!&3%&O2Q8F!vS-==Q2e!&3F'=>!vT&5|!uf%7V!ui$UQ7T!uT/?Q2lQ7S!s<$S=@!sJ$T!#dV/pQ1DQ8oQ8pO2S=!#@\%=A!vD2BQ2q!sL,CQ8!#DM%Q8u!vE0DQ2v!%%;'=EQ:O!sN'yQ8w!sN,F!&5f&!#}{%=GeS=HQ=GQ1!&/3a4Z!#;_F8OQ5!$I]+!&5$$RfNO2S=!%K0'4Q15fQ!#Ah~!#Ahp62Q!#:$+Q61Q!#9S$!#9D$!#5,9!#4vI<uQ<vQ<wQ<xQ<yQ<zQ<{Q<|Q<}Q<~Q=0Q=2Q=3Q=5Q=6Q=7Q=8Q=9Q!{a%=<Q==Q=>Q=?Q=@Q=BQ=CQ=DQ=EQ=FQ!xc%8NQ8PQ!wA1Q1efQ!#:e-!#F8~!#F8oJQ2=Q1<O2!#@#+i2v2H!&{@$vi2w2H!'Ba$w!zP$!&yE5i2x2n'!s>$x!,+3'101020111121f2f1O!'ku$MO1!#A8,!|}%11Q!$Sd$!&za$!'E1:EQ5~!$%a,e!#|:%!'C[2f3!$@@1x!sL%O!&{j'!&|$&!t5$t!tv%0!%R,$a!s+$!&{s1ZQ1pQ1]Q1TO1O2g01;B!s8$TQ20!&|c$!#<^&!,:_$!%>A/!%v0-s!#d:0z!$ub,!#`Y&!'+fN!+H4+!$fDOY!%iW-!&;f@=!'>,$6!uX'OQ1P!,<e$!#4=-S=Kf0Q!&yD$f3!#Ht&i2y!'xv$!#E}$y!s+$!&Ym$N!z9%[f1Q1R!vp%e!s2$Q20!'KU$!vo'3!vo4=JQ!t='7!t=/!t3;kQ:df1Q1A!w]4!'0w~!'0w3Q<!%tg+S=L!x$+=L!'0;GBQ13Q!'{w&!{E$2!#8_14!v%9!u{%Ng01<NS=Mf1!'+a$KQ1LQ1M!s+$W!z@$=MQ1W!'+~+g01>1f4f3!}r$4g01?O!s5,O3ei2z2H!'x?$!,=Y$^!s+$1i2{2lo!s2${!s+$0o").
Qed.

Lemma mkExt_denot : forall E sx lo n e, (n <= 8)%nat ->
  edenot E (mkExt sx lo n e) = ext_val sx lo n (edenot E e).
Proof.
  intros E sx lo n e Hn. unfold mkExt.
  destruct e as [x|v|op a b|op a b|op a b|op a b|sx' lo' n' e'|sx' k i n'].
  1: { cbn [edenot]. rewrite zext_fast_eq by (rewrite wrap64_mod; apply Z.mod_pos_bound; lia).
       unfold zext_lit. rewrite Z_to_bv_bv_unsigned. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
       rewrite wrap64_mod. change (bv_modulus 64) with (2 ^ 64)%Z. rewrite Z.mod_mod by lia. reflexivity. }
  all: destruct (Nat.eqb lo 0 && Nat.eqb n 8)%bool eqn:Hfull;
     [ apply andb_prop in Hfull as [H0 H8]; apply Nat.eqb_eq in H0; apply Nat.eqb_eq in H8;
       subst; symmetry; apply ext_val_full
     | ]; try reflexivity.
  destruct sx'; [reflexivity|].
  destruct (Nat.leb (lo + n) n' && Nat.leb n' 8)%bool eqn:Hc; [|reflexivity].
  apply andb_prop in Hc as [Hc1 Hc2]. apply Nat.leb_le in Hc1. apply Nat.leb_le in Hc2.
  cbn [edenot]. symmetry. apply ext_val_compose; assumption.
Qed.

Lemma ridx_inj : forall r r' : reg, ridx r = ridx r' -> r = r'.
Proof.
  intros r r' H. apply bv_eq. unfold ridx in H.
  pose proof (u5_range r). pose proof (u5_range r'). lia.
Qed.

Lemma nth_sr_upd : forall n sr e i,
  nth i (sr_upd sr n e) (ELit 0) = if Nat.eqb i n then e else nth i sr (ELit 0).
Proof.
  induction n as [|n IH]; intros sr e i.
  - destruct sr; destruct i; cbn; try reflexivity; destruct i; reflexivity.
  - destruct sr as [|h t]; destruct i as [|i]; cbn; try reflexivity.
    + rewrite IH. destruct (Nat.eqb i n); [reflexivity|]. destruct i; reflexivity.
    + apply IH.
Qed.

Definition regs_ok (E : env) (sr : list expr) (regs : bvmap 5 word) : Prop :=
  forall r : reg, getr regs r = edenot E (sr_get sr r).

Lemma regs_ok_upd : forall E sr regs rd v e,
  regs_ok E sr regs -> edenot E e = v ->
  regs_ok E (if bv_eqb rd 0 then sr else sr_upd sr (ridx rd) e)
            (if bv_eqb rd 0 then regs else regupd regs rd v).
Proof.
  intros E sr regs rd v e Hr Hv.
  destruct (bv_eqb rd 0) eqn:Hrd; [exact Hr|].
  assert (Hne : rd <> 0).
  { intro Hc. subst rd. rewrite bv_eqb_refl in Hrd. discriminate. }
  intro r. unfold sr_get. destruct (bv_eqb r 0) eqn:Hr0.
  - assert (r = 0) by (apply bv_eq; unfold bv_eqb in Hr0; lia).
    subst r. unfold getr. rewrite Hr0. reflexivity.
  - rewrite nth_sr_upd.
    destruct (Nat.eqb (ridx r) (ridx rd)) eqn:Hi.
    + apply Nat.eqb_eq in Hi. apply ridx_inj in Hi. subst r.
      rewrite getr_same by exact Hne. exact (eq_sym Hv).
    + assert (Hrr : r <> rd).
      { intro Hc. subst r. rewrite Nat.eqb_refl in Hi. discriminate. }
      rewrite getr_other by exact Hrr.
      specialize (Hr r). unfold sr_get in Hr. rewrite Hr0 in Hr. exact Hr.
Qed.

Lemma regs_ok_pin : forall E sr regs (r : reg) e,
  regs_ok E sr regs -> getr regs r = edenot E e ->
  regs_ok E (sr_upd sr (ridx r) e) regs.
Proof.
  intros E sr regs r e Hr Hv r'. unfold sr_get.
  destruct (bv_eqb r' 0) eqn:Hr0.
  - assert (r' = 0) by (apply bv_eq; unfold bv_eqb in Hr0; lia).
    subst r'. unfold getr. rewrite Hr0. reflexivity.
  - rewrite nth_sr_upd. destruct (Nat.eqb (ridx r') (ridx r)) eqn:Hi.
    + apply Nat.eqb_eq in Hi. apply ridx_inj in Hi. subst r'. exact Hv.
    + specialize (Hr r'). unfold sr_get in Hr. rewrite Hr0 in Hr. exact Hr.
Qed.

Lemma ridx_range : forall r : reg, (ridx r < 32)%nat.
Proof. intro r. unfold ridx. pose proof (u5_range r). lia. Qed.

Lemma ridx_roundtrip : forall r : reg, Z_to_bv 5 (Z.of_nat (ridx r)) = r.
Proof.
  intro r. apply bv_eq. unfold ridx. rewrite Z_to_bv_unsigned.
  pose proof (u5_range r). rewrite Z2Nat.id by lia.
  apply bv_wrap_bv_unsigned.
Qed.

Definition reg_ev (regs : bvmap 5 word) (rest : nat -> word) : nat -> word :=
  fun n => if Nat.ltb n 32 then getr regs (Z_to_bv 5 (Z.of_nat n)) else rest n.

Fixpoint mem_denot (E : env) (base : word -> option byte) (log : list sentry)
  : word -> option byte :=
  match log with
  | [] => base
  | SE a w v :: rest =>
      wbytes (mem_denot E base rest) (adenot E a) (word_to_le_bytes w (edenot E v))
  end.

Lemma mem_denot_grows : forall E base log, mem_grows base (mem_denot E base log).
Proof.
  intros E base log. induction log as [|[a w v] rest IH]; cbn [mem_denot].
  - apply mem_grows_refl.
  - eapply mem_grows_trans; [exact IH | apply wbytes_grows].
Qed.

Definition estart (E : env) (a : saddr) : Z := (bv_unsigned (edenot E (a_base a)) + a_off a)%Z.
Definition elenZ (E : env) (n : expr) : Z := bv_unsigned (edenot E n).

Definition flat (E : env) (a : saddr) (n : Z) : Prop :=
  (0 <= estart E a)%Z /\ (estart E a < 2^64)%Z /\ (0 <= n)%Z /\ (estart E a + n <= 2^64)%Z.

Lemma flat_u : forall E a n, flat E a n -> bv_unsigned (adenot E a) = estart E a.
Proof.
  intros E a n (H1 & H2 & H3 & H4). unfold adenot, v_addi, estart in *.
  rewrite Z_to_bv_unsigned, bv_wrap64_mod. apply Z.mod_small. lia.
Qed.

Fixpoint log_flat (E : env) (log : list sentry) : Prop :=
  match log with
  | [] => True
  | SE a w _ :: rest => (w <= 8)%nat /\ flat E a (Z.of_nat w) /\ log_flat E rest
  end.

Definition extz (sx : bool) (n : nat) (u : Z) : Z :=
  if sx then bv_swrap (8 * N.of_nat n) u else u.

Definition kentry_ok (segs : list Segment) (E : env) (base : word -> option byte) (K : kentry) : Prop :=
  match K with
  | KWord a w v =>
      (w <= 8)%nat /\ flat E a (Z.of_nat w)
      /\ rdn segs base (adenot E a) w = Some (word_to_le_bytes w (edenot E v))
  | KZero a n =>
      flat E a (elenZ E n)
      /\ forall i, (0 <= i < elenZ E n)%Z -> base (Z_to_bv 64 (estart E a + i)) = Some (Z_to_bv 8 0)
  | KBlob a n k =>
      flat E a (elenZ E n)
      /\ Z.of_nat (length (eb E k)) = elenZ E n
      /\ forall i, (0 <= i < elenZ E n)%Z ->
           base (Z_to_bv 64 (estart E a + i)) = Some (nth (Z.to_nat i) (eb E k) (Z_to_bv 8 0))
  | KImg lo hi =>
      (0 <= lo)%Z /\ (hi <= 2^64)%Z /\ forall i, (lo <= i < hi)%Z -> base (Z_to_bv 64 i) = None
  | KAlign e m => (0 < m)%Z /\ (bv_unsigned (edenot E e) mod m = 0)%Z
  | KRange e lo hi => (lo <= bv_unsigned (edenot E e))%Z /\ (bv_unsigned (edenot E e) <= hi)%Z
  | KWr a n => flat E a (elenZ E n) /\ forall d m, (0 <= d)%Z -> (d + Z.of_nat m <= elenZ E n)%Z ->
                 RiscvSemantics.store_ok segs base (Z_to_bv 64 (estart E a + d)) m = true
  | KDisj a1 n1 a2 n2 => (estart E a1 + elenZ E n1 <= estart E a2)%Z \/ (estart E a2 + elenZ E n2 <= estart E a1)%Z
  | KFill a n c =>
      flat E a (elenZ E n)
      /\ forall i, (0 <= i < elenZ E n)%Z -> base (Z_to_bv 64 (estart E a + i)) = Some (Z_to_bv 8 c)
  | KUnk a n =>
      flat E a (elenZ E n)
      /\ forall i, (0 <= i < elenZ E n)%Z -> base (Z_to_bv 64 (estart E a + i)) <> None
  end.

Definition know_ok (segs : list Segment) (E : env) (base : word -> option byte) (kn : list kentry) : Prop :=
  Forall (kentry_ok segs E base) kn.

Definition sc_denot (segs : list Segment) (base : word -> option byte) (E : env) (s : sidecond) : Prop :=
  match s with
  | SCBr t c a b => branch_taken c (edenot E a) (edenot E b) = t
  | SCFlat a n => flat E a (elenZ E n)
  | SCDisj a1 n1 a2 n2 =>
      flat E a1 (elenZ E n1) /\ flat E a2 (elenZ E n2)
      /\ ((estart E a1 + elenZ E n1 <= estart E a2)%Z \/ (estart E a2 + elenZ E n2 <= estart E a1)%Z)
  | SCInside a1 n1 a2 n2 =>
      flat E a2 (elenZ E n2) /\ (0 <= elenZ E n1)%Z
      /\ (estart E a2 <= estart E a1)%Z /\ (estart E a1 + elenZ E n1 <= estart E a2 + elenZ E n2)%Z
  | SCStoreOk a n => RiscvSemantics.store_ok segs base (adenot E a) n = true
  | SCReadBase a n sx e =>
      exists bs, rdn segs base (adenot E a) n = Some bs
                 /\ Z_to_bv 64 (extz sx n (bytes_le_to_Z bs)) = edenot E e
  | SCEq a b => edenot E a = edenot E b
  end.

Definition scs_denot (segs : list Segment) (base : word -> option byte) (E : env) (l : list sidecond) : Prop :=
  Forall (sc_denot segs base E) l.

Lemma w_add_nat : forall (a : word) (n : nat),
  a + nat_to_word n = Z_to_bv 64 (bv_unsigned a + Z.of_nat n).
Proof.
  intros a n. apply bv_eq. unfold nat_to_word.
  rewrite bv_add_unsigned, !Z_to_bv_unsigned. apply bv_wrap_add_idemp_r.
Qed.

Lemma w_add_1 : forall (a : word), a + 1 = Z_to_bv 64 (bv_unsigned a + 1).
Proof.
  intros a. apply bv_eq. rewrite bv_add_unsigned, !Z_to_bv_unsigned.
  change (bv_unsigned (1 : word)) with 1%Z. reflexivity.
Qed.

Lemma u_small : forall z, (0 <= z < 2^64)%Z -> bv_unsigned (Z_to_bv 64 z) = z.
Proof.
  intros z Hz. rewrite Z_to_bv_unsigned. apply bv_wrap_small.
  change (bv_modulus 64) with (2^64)%Z. lia.
Qed.

Lemma elenZ_elen : forall E n, (n <= 8)%nat -> elenZ E (elen n) = Z.of_nat n.
Proof.
  intros E n Hn. unfold elenZ, elen. cbn [edenot]. apply u_small. lia.
Qed.

Lemma rdn_skipn : forall segs mem n (a : word) bs k,
  rdn segs mem a n = Some bs -> (k <= n)%nat ->
  rdn segs mem (a + nat_to_word k) (n - k)%nat = Some (skipn k bs).
Proof.
  intros segs mem n. induction n as [|n IH]; intros a bs k H Hk.
  - assert (k = 0)%nat by lia. subst k. rewrite word_add_0. cbn in H |- *. exact H.
  - cbn [rdn] in H.
    destruct (match mem a with Some b => Some b | None => seg_rom segs a end)
      as [b|] eqn:Eb; [|discriminate].
    destruct (rdn segs mem (a+1) n) as [rest|] eqn:Er; [|discriminate].
    injection H as <-.
    destruct k as [|k].
    + rewrite word_add_0. cbn [Nat.sub skipn rdn]. rewrite Eb, Er. reflexivity.
    + cbn [skipn]. replace (S n - S k)%nat with (n - k)%nat by lia.
      replace (a + nat_to_word (S k)) with (a + 1 + nat_to_word k)
        by (rewrite word1_nat, nat_to_word_add_merge; reflexivity).
      apply (IH (a+1) rest k Er). lia.
Qed.

Lemma rdn_slice : forall segs mem n (a : word) bs d k,
  rdn segs mem a n = Some bs -> (d + k <= n)%nat ->
  rdn segs mem (a + nat_to_word d) k = Some (firstn k (skipn d bs)).
Proof.
  intros segs mem n a bs d k H Hdk.
  eapply rdn_firstn; [eapply rdn_skipn; [exact H | lia] | lia].
Qed.

Lemma skipn_Z_to_le_bytes : forall w d z, (d <= w)%nat ->
  skipn d (Z_to_le_bytes w z) = Z_to_le_bytes (w - d) (z / 2 ^ (8 * Z.of_nat d)).
Proof.
  induction w as [|w IH]; intros d z Hd.
  - assert (d = 0)%nat by lia. subst. cbn. reflexivity.
  - destruct d as [|d].
    + cbn [skipn Nat.sub]. change (2 ^ (8 * Z.of_nat 0))%Z with 1%Z. rewrite Z.div_1_r. reflexivity.
    + cbn [Z_to_le_bytes skipn Nat.sub]. rewrite IH by lia.
      rewrite Z.shiftr_div_pow2 by lia.
      rewrite Z.div_div by (try apply Z.pow_pos_nonneg; lia).
      rewrite <- Z.pow_add_r by lia.
      replace (8 + 8 * Z.of_nat d)%Z with (8 * Z.of_nat (S d))%Z by lia. reflexivity.
Qed.

Lemma firstn_Z_to_le_bytes : forall m n z, (n <= m)%nat ->
  firstn n (Z_to_le_bytes m z) = Z_to_le_bytes n z.
Proof.
  induction m as [|m IH]; intros n z Hn.
  - assert (n = 0)%nat by lia. subst. reflexivity.
  - destruct n as [|n]; [reflexivity|]. cbn [Z_to_le_bytes firstn]. rewrite IH by lia. reflexivity.
Qed.

Lemma slice_word_bytes : forall w d n (v : word), (d + n <= w)%nat ->
  bytes_le_to_Z (firstn n (skipn d (word_to_le_bytes w v)))
  = ((bv_unsigned v / 2 ^ (8 * Z.of_nat d)) mod 2 ^ (8 * Z.of_nat n))%Z.
Proof.
  intros w d n v H. unfold word_to_le_bytes.
  rewrite skipn_Z_to_le_bytes by lia. rewrite firstn_Z_to_le_bytes by lia.
  apply bytes_le_Z_to_le. apply Z.div_pos; [apply u64_range | apply Z.pow_pos_nonneg; lia].
Qed.

Lemma length_firstn_skipn : forall {A} (l : list A) d n,
  (d + n <= length l)%nat -> length (firstn n (skipn d l)) = n.
Proof. intros A l d n H. rewrite length_firstn, length_skipn. lia. Qed.

Lemma bytes_le_to_Z_bound : forall bs,
  (0 <= bytes_le_to_Z bs < 2 ^ (8 * Z.of_nat (length bs)))%Z.
Proof.
  induction bs as [|b bs IH]; cbn [bytes_le_to_Z length].
  - change (2 ^ (8 * Z.of_nat 0))%Z with 1%Z. lia.
  - pose proof (u8_range b) as Hb.
    replace (8 * Z.of_nat (S (length bs)))%Z with (8 * Z.of_nat (length bs) + 8)%Z by lia.
    rewrite Z.pow_add_r by lia.
    assert (Hlor : Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)
                  = (bv_unsigned b + bytes_le_to_Z bs * 2 ^ 8)%Z).
    { rewrite Z.shiftl_mul_pow2 by lia.
      rewrite <- Z.lxor_lor by
        (apply Z.bits_inj'; intros i Hi; rewrite Z.land_spec, Z.bits_0;
         destruct (Z.lt_ge_cases i 8) as [Hi8|Hi8];
         [ rewrite (Z.mul_pow2_bits_low) by lia; apply andb_false_r
         | rewrite (Z_testbit_high 8 (bv_unsigned b) i) by lia; reflexivity ]).
      rewrite Z.add_nocarry_lxor by
        (apply Z.bits_inj'; intros i Hi; rewrite Z.land_spec, Z.bits_0;
         destruct (Z.lt_ge_cases i 8) as [Hi8|Hi8];
         [ rewrite (Z.mul_pow2_bits_low) by lia; apply andb_false_r
         | rewrite (Z_testbit_high 8 (bv_unsigned b) i) by lia; reflexivity ]).
      reflexivity. }
    rewrite Hlor. change (2^8)%Z with 256%Z. nia.
Qed.

Lemma Z_to_bv_u_plus0 : forall a : word, Z_to_bv 64 (bv_unsigned a + 0) = a.
Proof. intro a. rewrite Z.add_0_r. apply Z_to_bv_bv_unsigned. Qed.

Lemma rdn_pointwise : forall segs mem n (a : word) bs,
  length bs = n ->
  (bv_unsigned a + Z.of_nat n <= 2^64)%Z ->
  (forall j, (j < n)%nat ->
     mem (Z_to_bv 64 (bv_unsigned a + Z.of_nat j)) = Some (nth j bs (Z_to_bv 8 0))) ->
  rdn segs mem a n = Some bs.
Proof.
  intros segs mem n. induction n as [|n IH]; intros a bs Hlen Hnw Hpt.
  - destruct bs; [reflexivity | cbn in Hlen; lia].
  - destruct bs as [|b bs']; [cbn in Hlen; lia|]. cbn in Hlen.
    cbn [rdn].
    pose proof (Hpt 0%nat ltac:(lia)) as H0. cbn [nth Z.of_nat] in H0.
    rewrite Z_to_bv_u_plus0 in H0. rewrite H0.
    destruct n as [|n'].
    + destruct bs'; [reflexivity | cbn in Hlen; lia].
    + assert (Hu1 : bv_unsigned (a + 1) = (bv_unsigned a + 1)%Z) by (apply u_add1; lia).
      rewrite (IH (a + 1) bs'); [reflexivity | lia | lia |].
      intros j Hj. rewrite Hu1.
      replace (bv_unsigned a + 1 + Z.of_nat j)%Z with (bv_unsigned a + Z.of_nat (S j))%Z by lia.
      rewrite (Hpt (S j)) by lia. reflexivity.
Qed.

Lemma rdn_img : forall segs mem n (a : word) zs,
  (bv_unsigned a + Z.of_nat n <= 2^64)%Z ->
  (forall j, (j < n)%nat -> mem (Z_to_bv 64 (bv_unsigned a + Z.of_nat j)) = None) ->
  img_bytes segs (bv_unsigned a) n = Some zs ->
  exists bs, rdn segs mem a n = Some bs /\ map bv_unsigned bs = zs.
Proof.
  intros segs mem n. induction n as [|n IH]; intros a zs Hnw Hpt Himg.
  - cbn in Himg. injection Himg as <-. exists []. split; reflexivity.
  - cbn [img_bytes] in Himg. rewrite Z_to_bv_bv_unsigned in Himg.
    destruct (seg_rom segs a) as [b|] eqn:Hrom; [|discriminate].
    destruct (img_bytes segs (bv_unsigned a + 1) n) as [zr|] eqn:Hrest; [|discriminate].
    injection Himg as <-.
    pose proof (Hpt 0%nat ltac:(lia)) as H0. cbn [Z.of_nat] in H0. rewrite Z_to_bv_u_plus0 in H0.
    cbn [rdn]. rewrite H0, Hrom.
    destruct n as [|n'].
    + cbn in Hrest. injection Hrest as <-. cbn. exists [b]. split; reflexivity.
    + assert (Hu1 : bv_unsigned (a + 1) = (bv_unsigned a + 1)%Z) by (apply u_add1; lia).
      destruct (IH (a + 1) zr) as (bs & Hbs & Hmap); [lia | | rewrite Hu1; exact Hrest |].
      { intros j Hj. rewrite Hu1.
        replace (bv_unsigned a + 1 + Z.of_nat j)%Z with (bv_unsigned a + Z.of_nat (S j))%Z by lia.
        apply Hpt. lia. }
      rewrite Hbs. exists (b :: bs). split; [reflexivity | cbn; rewrite Hmap; reflexivity].
Qed.

Lemma zbytes_map : forall bs, zbytes_le_to_Z (map bv_unsigned bs) = bytes_le_to_Z bs.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma bytes_le_to_Z_repeat0 : forall n, bytes_le_to_Z (repeat (Z_to_bv 8 0) n) = 0%Z.
Proof.
  induction n as [|n IH]; cbn [repeat bytes_le_to_Z]; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma extz_0 : forall sx n, extz sx n 0 = 0%Z.
Proof.
  intros sx n. unfold extz. destruct sx; [|reflexivity].
  unfold bv_swrap, bv_wrap. rewrite Z.add_0_l.
  rewrite Z.mod_small; [lia|].
  unfold bv_half_modulus. split.
  - apply Z.div_pos; [apply Z.lt_le_incl, bv_modulus_pos | lia].
  - apply Z.div_lt_upper_bound; [lia|]. pose proof (bv_modulus_pos (8 * N.of_nat n)). lia.
Qed.

Lemma extract0_Z_to_bv64 : forall (m : N) (u : Z), (m <= 64)%N ->
  bv_extract 0 m (Z_to_bv 64 u) = Z_to_bv m u.
Proof.
  intros m u Hm. apply bv_eq. rewrite bv_extract_unsigned, !Z_to_bv_unsigned.
  rewrite Z.shiftr_0_r. unfold bv_wrap.
  unfold bv_modulus.
  rewrite <- Znumtheory.Zmod_div_mod; try (apply Z.pow_pos_nonneg; lia).
  - reflexivity.
  - exists (2 ^ (Z.of_N 64 - Z.of_N m))%Z. rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma zext64_small : forall (m : N) (u : Z), (m <= 64)%N -> (0 <= u < 2 ^ Z.of_N m)%Z ->
  zext 64 (Z_to_bv m u) = Z_to_bv 64 u.
Proof.
  intros m u Hm Hu. rewrite zext64_lit. f_equal. rewrite Z_to_bv_unsigned. apply bv_wrap_small.
  unfold bv_modulus. lia.
Qed.

Lemma sext64_small : forall (m : N) (u : Z), (m <= 64)%N -> (0 <= u < 2 ^ Z.of_N m)%Z ->
  sext 64 (Z_to_bv m u) = Z_to_bv 64 (bv_swrap m u).
Proof.
  intros m u Hm Hu. rewrite sext64_lit. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  rewrite bv_wrap_small; [reflexivity | unfold bv_modulus; lia].
Qed.

Lemma load_result_val : forall sz sx bs,
  length bs = msize_bytes sz ->
  load_result sz sx bs = Z_to_bv 64 (extz (eff_sx sz sx) (msize_bytes sz) (bytes_le_to_Z bs)).
Proof.
  intros sz sx bs Hlen.
  pose proof (bytes_le_to_Z_bound bs) as Hb. rewrite Hlen in Hb.
  unfold load_result, le_bytes_to_word, extz, eff_sx.
  destruct sz; cbn [msize_bytes] in *.
  - rewrite extract0_Z_to_bv64 by lia. destruct sx.
    + rewrite sext64_small by (cbn; lia). reflexivity.
    + rewrite zext64_small by (cbn; lia). reflexivity.
  - rewrite extract0_Z_to_bv64 by lia. destruct sx.
    + rewrite sext64_small by (cbn; lia). reflexivity.
    + rewrite zext64_small by (cbn; lia). reflexivity.
  - rewrite extract0_Z_to_bv64 by lia. destruct sx.
    + rewrite sext64_small by (cbn; lia). reflexivity.
    + rewrite zext64_small by (cbn; lia). reflexivity.
  - rewrite extract0_Z_to_bv64 by lia. reflexivity.
Qed.

Lemma scs_denot_cons : forall segs base E s l,
  scs_denot segs base E (s :: l) <-> sc_denot segs base E s /\ scs_denot segs base E l.
Proof.
  intros. unfold scs_denot. split.
  - intros H. inversion H; auto.
  - intros [A B]. constructor; auto.
Qed.

Lemma scs_denot_app : forall segs base E l1 l2,
  scs_denot segs base E (l1 ++ l2) <-> scs_denot segs base E l1 /\ scs_denot segs base E l2.
Proof. intros. unfold scs_denot. apply Forall_app. Qed.

Lemma log_lookup_acc : forall kn log rb rk n sx hints acc,
  match log_lookup kn log rb rk n sx hints acc with
  | LHit _ scs _ | LMiss scs _ => exists pre, scs = pre ++ acc
  | LStuck => True
  end.
Proof.
  intros kn. induction log as [|[[kb kk] w v] rest IH]; intros rb rk n sx hints acc; cbn [log_lookup].
  - exists []. reflexivity.
  - destruct (rel_lit rb rk (Z.of_nat n) kb kk (Z.of_nat w)) as [d| | |].
    + exists []. reflexivity.
    + apply IH.
    + match goal with |- match (match ?lb with _ => _ end) with _ => _ end => destruct lb; [exists []; reflexivity | exact I] end.
    + destruct (ranges_apart kn rb rk (Z.of_nat n) kb kk (Z.of_nat w)); [apply IH|].
      destruct hints as [|[|] hs].
      * specialize (IH rb rk n sx (tl (@nil bool)) (SCDisj (SA rb rk) (elen n) (SA kb kk) (elen w) :: acc)).
        destruct (log_lookup kn rest rb rk n sx (tl []) _) as [v0 scs h|scs h|]; try exact I;
          destruct IH as [pre ->]; exists (pre ++ [SCDisj (SA rb rk) (elen n) (SA kb kk) (elen w)]);
          rewrite <- app_assoc; reflexivity.
      * specialize (IH rb rk n sx (tl (true :: hs)) (SCDisj (SA rb rk) (elen n) (SA kb kk) (elen w) :: acc)).
        destruct (log_lookup kn rest rb rk n sx (tl (true :: hs)) _) as [v0 scs h|scs h|]; try exact I;
          destruct IH as [pre ->]; exists (pre ++ [SCDisj (SA rb rk) (elen n) (SA kb kk) (elen w)]);
          rewrite <- app_assoc; reflexivity.
      * exact I.
Qed.

Lemma lit_strip_val : forall E e v c,
  lit_strip e = (v, c) ->
  bv_unsigned (edenot E e) = ((bv_unsigned (edenot E v) + c) mod 2 ^ 64)%Z.
Proof.
  intros E e v c H.
  assert (D : (v = e /\ c = 0%Z) \/ e = EAlu ALU_ADD v (ELit c)).
  { destruct e as [z|n|op a b|op a b|op a b|op a b|sx lo n a|sx k i n]; cbn [lit_strip] in H;
      try (injection H as <- <-; left; split; reflexivity).
    destruct op; try (injection H as <- <-; left; split; reflexivity).
    destruct b as [z|n'|op' a' b'|op' a' b'|op' a' b'|op' a' b'|sx lo n' a'|sx k i n'];
      try (injection H as <- <-; left; split; reflexivity).
    injection H as <- <-. right. reflexivity. }
  destruct D as [[-> ->]| ->].
  - rewrite Z.add_0_r. symmetry. apply Z.mod_small. pose proof (u64_range (edenot E e)). lia.
  - cbn [edenot]. rewrite alu_add. unfold v_add. rewrite !u_lit64a.
    rewrite Zplus_mod_idemp_r. reflexivity.
Qed.

Lemma shifted_bound : forall (x : Z) c c' lo hi,
  (0 <= x < 2 ^ 64)%Z ->
  (lo <= (x + c') mod 2 ^ 64 <= hi)%Z ->
  (0 <= lo)%Z -> (lo <= hi)%Z -> (hi < 2 ^ 64)%Z -> (0 <= lo + (c - c'))%Z -> (hi + (c - c') < 2 ^ 64)%Z ->
  (lo + (c - c') <= (x + c) mod 2 ^ 64 <= hi + (c - c'))%Z.
Proof.
  intros x c c' lo hi Hx H L0 LH H64 D0 D64.
  assert (E2 : ((x + c) mod 2 ^ 64 = (x + c') mod 2 ^ 64 + (c - c'))%Z).
  { replace (x + c)%Z with ((x + c') + (c - c'))%Z by lia.
    rewrite <- (Zplus_mod_idemp_l (x + c')).
    apply Z.mod_small. lia. }
  lia.
Qed.

Lemma find_range_sound : forall segs E M kn e lo hi,
  know_ok segs E M kn -> find_range kn e = Some (lo, hi) ->
  (lo <= bv_unsigned (edenot E e))%Z /\ (bv_unsigned (edenot E e) <= hi)%Z.
Proof.
  intros segs E M kn e lo hi Hkn. induction kn as [|K rest IH]; cbn [find_range]; intros H; [discriminate|].
  apply Forall_cons_iff in Hkn as [HK Hrest].
  destruct K as [| | | | |e' lo' hi'| | | |]; try (apply IH; assumption).
  destruct (expr_eqb e e') eqn:Heq.
  - injection H as <- <-. apply expr_eqb_eq in Heq. subst e'. exact HK.
  - assert (SH : forall v c v' c', lit_strip e = (v, c) -> lit_strip e' = (v', c') ->
              (if expr_eqb v v' then
                let d := (c - c')%Z in
                if (Z.leb 0 lo' && Z.leb lo' hi' && Z.ltb hi' (2 ^ 64) && Z.leb 0 (lo' + d) && Z.ltb (hi' + d) (2 ^ 64))%bool
                then Some ((lo' + d)%Z, (hi' + d)%Z) else find_range rest e
              else find_range rest e) = Some (lo, hi) ->
            (lo <= bv_unsigned (edenot E e))%Z /\ (bv_unsigned (edenot E e) <= hi)%Z).
    { intros v c v' c' Hs Hs' H0.
      destruct (expr_eqb v v') eqn:Hv; [|apply IH; assumption]. cbv zeta in H0.
      match type of H0 with context [if ?b then Some _ else _] => destruct b eqn:Hb end; [|apply IH; assumption].
      injection H0 as <- <-. apply expr_eqb_eq in Hv. subst v'.
      pose proof (lit_strip_val E e v c Hs) as V1. pose proof (lit_strip_val E e' v c' Hs') as V2.
      cbn [kentry_ok] in HK. destruct HK as [HK1 HK2].
      apply andb_prop in Hb as [Hb B5]. apply andb_prop in Hb as [Hb B4]. apply andb_prop in Hb as [Hb B3].
      apply andb_prop in Hb as [B1 B2].
      apply Z.leb_le in B1. apply Z.leb_le in B2. apply Z.ltb_lt in B3. apply Z.leb_le in B4. apply Z.ltb_lt in B5.
      rewrite V1. rewrite V2 in HK1, HK2.
      apply (shifted_bound (bv_unsigned (edenot E v)) c c' lo' hi' (u64_range _)); try assumption. split; assumption. }
    destruct (lit_strip e) as [v c] eqn:Hs. destruct (lit_strip e') as [v' c'] eqn:Hs'.
    destruct e; first [apply IH; assumption | exact (SH v c v' c' eq_refl eq_refl H)].
Qed.

Lemma u_lit64 : forall z, bv_unsigned (Z_to_bv 64 z) = (z mod two64)%Z.
Proof. intros. rewrite Z_to_bv_unsigned, bv_wrap64_mod. reflexivity. Qed.

Lemma two64_eq : two64 = (2 ^ 64)%Z.
Proof. reflexivity. Qed.

Lemma u_add64 : forall x y : word,
  bv_unsigned (alu64 ALU_ADD x y) = ((bv_unsigned x + bv_unsigned y) mod 2 ^ 64)%Z.
Proof. intros. rewrite alu_add. unfold v_add. apply u_lit64. Qed.

Lemma u_sub64 : forall x y : word,
  bv_unsigned (alu64 ALU_SUB x y) = ((bv_unsigned x - bv_unsigned y) mod 2 ^ 64)%Z.
Proof. intros. rewrite alu_sub. unfold v_sub. apply u_lit64. Qed.

Lemma u_and64 : forall x y : word,
  bv_unsigned (alu64 ALU_AND x y) = Z.land (bv_unsigned x) (bv_unsigned y).
Proof.
  intros. rewrite alu_and. unfold v_and. rewrite u_lit64, two64_eq. apply Z.mod_small.
  pose proof (u64_range x). pose proof (u64_range y). apply Z_land_range; lia.
Qed.

Lemma u_or64 : forall x y : word,
  bv_unsigned (alu64 ALU_OR x y) = Z.lor (bv_unsigned x) (bv_unsigned y).
Proof.
  intros. rewrite alu_or. unfold v_or. rewrite u_lit64, two64_eq. apply Z.mod_small.
  pose proof (u64_range x). pose proof (u64_range y). apply Z_lor_range; lia.
Qed.

Lemma u_xor64 : forall x y : word,
  bv_unsigned (alu64 ALU_XOR x y) = Z.lxor (bv_unsigned x) (bv_unsigned y).
Proof.
  intros. rewrite alu_xor. unfold v_xor. rewrite u_lit64, two64_eq. apply Z.mod_small.
  pose proof (u64_range x). pose proof (u64_range y). apply Z_lxor_range; lia.
Qed.

Lemma u_sltu64 : forall x y : word,
  bv_unsigned (alu64 ALU_SLTU x y) = (if (bv_unsigned x <? bv_unsigned y)%Z then 1 else 0)%Z.
Proof.
  intros. rewrite alu_sltu. unfold v_sltu, c_ltu, bv_ltu.
  destruct (bv_unsigned x <? bv_unsigned y)%Z; reflexivity.
Qed.

Lemma u_slt64 : forall x y : word,
  bv_unsigned (alu64 ALU_SLT x y) = (if (bv_signed x <? bv_signed y)%Z then 1 else 0)%Z.
Proof.
  intros. rewrite alu_slt. unfold v_slt, c_lts, bv_lts.
  destruct (bv_signed x <? bv_signed y)%Z; reflexivity.
Qed.

Lemma lit_shamt_sound : forall E b s, lit_shamt b = Some s ->
  (bv_unsigned (edenot E b) mod 64 = s)%Z /\ (0 <= s < 64)%Z.
Proof.
  intros E b s H. destruct b; cbn [lit_shamt] in H; try discriminate. injection H as <-.
  cbn [edenot]. rewrite u_lit64, two64_eq. split; [|apply Z.mod_pos_bound; lia].
  apply Z.mod_mod_divide. exists (2 ^ 58)%Z. reflexivity.
Qed.

Lemma u_srl64 : forall x y : word,
  bv_unsigned (alu64 ALU_SRL x y) = (bv_unsigned x / 2 ^ (bv_unsigned y mod 64))%Z.
Proof.
  intros. rewrite alu_srl. unfold v_srl. rewrite u_lit64, two64_eq, Z.shiftr_div_pow2 by (apply Z.mod_pos_bound; lia).
  pose proof (u64_range x). apply Z.mod_small.
  assert (0 < 2 ^ (bv_unsigned y mod 64))%Z by (apply Z.pow_pos_nonneg; [lia|apply Z.mod_pos_bound; lia]).
  split; [apply Z.div_pos; lia|].
  apply Z.le_lt_trans with (bv_unsigned x); [|lia].
  apply Z.div_le_upper_bound; [lia|]. nia.
Qed.

Lemma u_sll64 : forall x y : word,
  bv_unsigned (alu64 ALU_SLL x y) = ((bv_unsigned x * 2 ^ (bv_unsigned y mod 64)) mod 2 ^ 64)%Z.
Proof.
  intros. rewrite alu_sll. unfold v_sll. rewrite u_lit64, two64_eq, Z.shiftl_mul_pow2 by (apply Z.mod_pos_bound; lia).
  reflexivity.
Qed.

Lemma u_sra64_nonneg : forall x y : word, (bv_unsigned x < 2 ^ 63)%Z ->
  bv_unsigned (alu64 ALU_SRA x y) = (bv_unsigned x / 2 ^ (bv_unsigned y mod 64))%Z.
Proof.
  intros x y Hx. rewrite alu_sra. unfold v_sra. rewrite bv_signed_small by exact Hx.
  rewrite u_lit64, two64_eq, Z.shiftr_div_pow2 by (apply Z.mod_pos_bound; lia).
  pose proof (u64_range x). apply Z.mod_small.
  assert (0 < 2 ^ (bv_unsigned y mod 64))%Z by (apply Z.pow_pos_nonneg; [lia|apply Z.mod_pos_bound; lia]).
  split; [apply Z.div_pos; lia|].
  apply Z.le_lt_trans with (bv_unsigned x); [|lia].
  apply Z.div_le_upper_bound; [lia|]. nia.
Qed.

Lemma swrap32_small : forall t, (0 <= t < 2 ^ 31)%Z -> bv_swrap 32 t = t.
Proof.
  intros t Ht. apply bv_swrap_small. change (bv_half_modulus 32) with (2 ^ 31)%Z. lia.
Qed.

Lemma swrap32_shift : forall t k, bv_swrap 32 (t + k * 2 ^ 32) = bv_swrap 32 t.
Proof.
  intros t k. unfold bv_swrap. f_equal. unfold bv_wrap.
  change (bv_modulus 32) with (2 ^ 32)%Z.
  replace (t + k * 2 ^ 32 + bv_half_modulus 32)%Z with (t + bv_half_modulus 32 + k * 2 ^ 32)%Z by lia.
  apply Z.mod_add. lia.
Qed.

Lemma u_small_id : forall t, (0 <= t < 2 ^ 64)%Z -> (t mod two64 = t)%Z.
Proof. intros. rewrite two64_eq. apply Z.mod_small. lia. Qed.

Lemma u_addw_small : forall (x y : word) (t : Z),
  (0 <= t < 2 ^ 31)%Z ->
  (exists k, bv_unsigned x + bv_unsigned y = t + k * 2 ^ 32)%Z ->
  bv_unsigned (sext 64 (alu32 ALU_ADD (low32 x) (low32 y)) : word) = t.
Proof.
  intros x y t Ht [k Hk]. rewrite w_addw. unfold v_addw. rewrite u_lit64, Hk, swrap32_shift, swrap32_small by lia.
  apply u_small_id. lia.
Qed.

Lemma u_subw_small : forall (x y : word) (t : Z),
  (0 <= t < 2 ^ 31)%Z ->
  (bv_unsigned x - bv_unsigned y = t)%Z ->
  bv_unsigned (sext 64 (alu32 ALU_SUB (low32 x) (low32 y)) : word) = t.
Proof.
  intros x y t Ht Hk. rewrite w_subw. unfold v_subw. rewrite u_lit64, Hk, swrap32_small by lia.
  apply u_small_id. lia.
Qed.

Lemma mod32_of_mod64 : forall z, ((z mod 64) mod 32 = z mod 32)%Z.
Proof. intros. apply Z.mod_mod_divide. exists 2%Z. reflexivity. Qed.

Lemma u_sllw_small : forall (x y : word) s,
  (bv_unsigned y mod 64 = s)%Z ->
  (bv_unsigned x * 2 ^ (s mod 32) < 2 ^ 31)%Z ->
  bv_unsigned (sext 64 (alu32 ALU_SLL (low32 x) (low32 y)) : word) = (bv_unsigned x * 2 ^ (s mod 32))%Z.
Proof.
  intros x y s Hs Hb. rewrite w_sllw. unfold v_sllw. pose proof (u64_range x).
  assert (Hs' : (bv_unsigned y mod 32 = s mod 32)%Z) by (rewrite <- Hs; symmetry; apply mod32_of_mod64).
  rewrite Hs', Z.shiftl_mul_pow2 by (apply Z.mod_pos_bound; lia).
  assert (0 <= bv_unsigned x * 2 ^ (s mod 32))%Z by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]).
  rewrite u_lit64, swrap32_small by lia. apply u_small_id. lia.
Qed.

Lemma u_srlw_small : forall (x y : word) s,
  (bv_unsigned y mod 64 = s)%Z ->
  (bv_unsigned x < 2 ^ 32)%Z ->
  (bv_unsigned x / 2 ^ (s mod 32) < 2 ^ 31)%Z ->
  bv_unsigned (sext 64 (alu32 ALU_SRL (low32 x) (low32 y)) : word) = (bv_unsigned x / 2 ^ (s mod 32))%Z.
Proof.
  intros x y s Hs Hx Hb. rewrite w_srlw. unfold v_srlw. pose proof (u64_range x).
  assert (Hs' : (bv_unsigned y mod 32 = s mod 32)%Z) by (rewrite <- Hs; symmetry; apply mod32_of_mod64).
  rewrite Hs', Z.shiftr_div_pow2 by (apply Z.mod_pos_bound; lia).
  rewrite bv_wrap32_mod, (Z.mod_small (bv_unsigned x)) by lia.
  assert (0 <= bv_unsigned x / 2 ^ (s mod 32))%Z by (apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; [lia|apply Z.mod_pos_bound; lia]]).
  rewrite u_lit64, swrap32_small by lia. apply u_small_id. lia.
Qed.

Lemma u_sraw_small : forall (x y : word) s,
  (bv_unsigned y mod 64 = s)%Z ->
  (bv_unsigned x < 2 ^ 31)%Z ->
  bv_unsigned (sext 64 (alu32 ALU_SRA (low32 x) (low32 y)) : word) = (bv_unsigned x / 2 ^ (s mod 32))%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#%KFp%1p%2p%3p%4p%5p%6p'2g01@lg00_dS10g004DS11Q!s%1g004iS12O1O1S13O1!s/%4O1S15O1S16O1S17Q17g000OS18g00DYS19Q!s1$N<S1:g00d>S1;Q16f1O2g003fS1<Q!sh%=O2f0O3g00F>S1>Q!sN%3!sN%IS1?Q1<!t[$!tS&@Q1<g00WBS1AQ!s%,!sD&B!s,%CO1S1DO2S1E!so$b<S1F!tt$1AOf4f3O2S1GQ17Q!tx$!tC&0!sR$2lS1H!s8&5O2S1IQ1?Q1@Q1:f3!t[$!uu$JO2S1KO2O2O3i201bpB0120g01Bdf4O1g00MaS1Lg007ZS1Mg00:<S1N!t$&4O2S1OO2Q1>Q1O!t0'=O2S1PO2!tW$oG!ti$:!sF$!s@$Q!s7$9!s='IQ!tT%RQ1:f0!s3$O3i211s!tZ$1g01D<!sS'Q!sF$!su'!s^$Sg01DXQ1OO1O4f3f2O6!t+'SQ1KO3Q1F!se%f4!sY&T!tP-;Q16g00dhS1U!s1%bZS1VQ10!vA&Wg00gGS1XQ1VQ1W!up&7O2S1Y!xd$2!s$%Q1HQ1Y!w+,5!uA%2S1ZO2S1[O3i221z!uK$2!tb'H!s{06O2S1\O2S1]!sn'TO2S1^O2!u$2Q!t{$!sc%!tQ'Q1[O3!t,1\!s]>Q1Hf0Q1Z!u6,!se+g006KS1_!tP%g00P4S1`!wq$!x0$aQ1MQ1NQ1IO2!s1'!s?$b!s4':!v%$=O2O2pB1000!s+%S1cQ1`!v9&S1d!sU%!z_%e!sb'!sA$f!sp+f7!s9&gO2S1h!su1iQ!tt&!tM$j!zF$NQ1@O2S1kQ1b!s7'P!tV3l!t-'!sQ$mg00PeS1ng00QAS1o!sz%f1!v0$000i232Ha!v<$3S1pQ1mQ1n!si'!t'+S1qpB1!sI$r!tg'!}v$sQ1k!sT'D!|=&NQ1E!td3t!t#'!tO%D!tO,!tI'u!tI1!sh/!sF$vQ1`!yd&;O2S1w!v[&x!sX'wO2Q!v|-!sR&!v]$y!sR&zO2S1{!th1|g00QeS1}!sW&<O2S1~!sW%20g00RFS21!z&'JQ1NO3O1S22!s9'yg00R_S23g005NS24!sL$HQ!tD&O2Q1zO2O3!t?&25g002ES26!sH%g009=S27g012Vg013<O2S28!vh'!tU$9eS2:O3S2;Q1LQ1{!sC$z!}='2<g00ToS2=g00UKS2!#7L&>O2S2?!sj&@eS2AQ2@Q1}f>!s:&BQ!u='f?Q23Q!u2'f?!u1+:!s2&S2C!u;/DQ26!s@$Q!tg%E!tg$!wA$2C!xv%2C!to+FQ2=Q2>f@!sq&GeS2HQ2GQ!w<+BO2S2!}<&2JQ!w7,=!w7+K!#8[/CO2S2L!u''=Q1HQ2L!}O&Q1:!s3'S2M!u,/NQ26!sA%Q!w%,=O2eS2OO3S2P!u=-M!u=&M!s|&S2Q!u=%!tP&DO2S2R!t4&SeS2TQ2Sg00:ZS2Ug00;:S2VO1g00;fS2WQ!s3&<FS2XQ18!s3%dS2Y!s3'=BS2Zg00=fS2[!s;'>QS2\g00?0S2]Q2]g00?PS2^g00@0S2_!#=_$@[S2`!v;$NO2S2ag00A>S2bQ!s<&@O2S2cO4g00AeS2dO7S2eg00BEQ!t9&Q2^O2S2fg00Bgf0f2Q27g00CYS2gg00D9S2hO!yC$!s6$E3f0f2O2Q2hO3dg00E_!tM%f1O3O4S2ii244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q1kf0i277__arith!s<$7Q1kei282H8!s6$8i292H7!s2$9i2:2H6!s2$:i2;2H5!s2$;i2<2H4!s2$<i2=2H3!s2$=i2>2H2!s2$>i2?2H1!s2$?i2@2H0!s2$@i2A6__sat!s6%Ai2B!s6%!sR%Bi2C!s6%!sn%Ci2D!s6%!t2%Di2E!s6%!tN%Ei2F!s6%!tj%Fi2G!s6%!u-%!#?$$!zG&f0O2S2j!z@,1:f2f1O2S2kO2S2l!zL$kf1!#:9+:f3f!#;%$26f2f1f0O3f1n20010!s#$12!s-%0!#6j,0i2H1!#8@$H!tN&2jQ2l!#6m,!s+%Hf0f5!~o$`Q1\!{O&m!tJ'\O2Q!#;]/!{{$8O2S2n!#;g62oQ1`f6!~`$!#;d%6O2S2p!#7[-f8!#3$%qO2S2r!sg/Q1jQ1lQ1pQ1rQ1sQ1tQ1uQ!#8e%~!s}-Q1~!#8X1!#5Z'sO2S2t!s|1}!#7O&!#5b'Q2!#5c/!se'O2Q2s!#3S+Q26!s@%Q2:O3Q1LQ2t!wh$s!sT+!#33,?O2S2u!tU&veQ2vQ1}!#6Y%!#7'+@!#7'/@!#7',!#68&w!tO0!s=$!tN+!#4f%w!#4f%w!tV0fA!sh&xeQ2xQ1}!#5x&Q!#6W'2R!#6M0R!#6M-!#5?&y!ux2RQ1=Q2O!tP0y!tP&y!sg'!v$/EO2S2z!st&{eQ2{Q2UQ2VO1Q!#5{%Q!#5v%Q!#5q%Q2Z!#4T+\Q2]!s%$^Q2_!u+$aQ!#5>+!uX$|O4Q2dO7Q2fQ2i!|w$!}E%!};%6Q29f!~>%7Q29e!s0$!#3f$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$GO!~z%@S2}O4!#9j&^O2g01FAQ1YQ1ZQ2mQ2o!#B7&:!|4&S2~O2S30Q1kQ1h!s`'?Q1@Q!|-$31!|q232!#BD0:f9!so%33!#BN334!#BN0!s}$33O2S35!#BY136Q1`!}P'37!}s&8O2S38!}s0:!sI&9!tf3:!}s?!}T'3;!yV'?!#CP7@O2S3<!sR&=O2S3>!t41?!{<$u!~'23<!~'0!sh&O2Q3=!{11!s@$!|[+3>Q1>Q3=!~'7AO2S3!}H&3AeQ3AQ1}!|o&!~',B!~'0B!~'-!s2%S3B!~'1B!~'53B!|Y%3B!~'1!#B9$S3CeQ3C!um$!|`&3DQ!#A_1FO2S3E!~803E!~8-!s3&S3F!#A_,3G!v0$E!~;'S3H!tc-F!tc&F!#AP&3I!v>0GO2S3J!s}&KeS3LQ3Kp-0!}e$!~J1g00JPS3MQ18f1O2S3NQ!#AG+JnS3O!~Y7g00XNS3P!~u9!#34@g00KRS3Qg00L9S3R!vH$!u;$S!#3>%S3Tg00Y2S3U!sp7f3O6O7S3Vg00L\S3WQ2]O1Q3TO8!#3x:i2I4__x1!}2$Ii2J4__p!s4%J!v6&!v|'f0O!#>3$3X!s7&!s3$Y!}H-I!s+$Jf0Q!#Z-'!x{$ZQ1PO2Q3ZfE!#3z%!}b&!sK&IO2S3[O2!#5H~B212Gi2K!#@t$!#C0$Ki2L!s6%!tB%L!#5E%30Q32Q34Q36Q37Q!#3+=3;Q3?Q2BQ2DQ2EQ2FQ!#J]'2I!~N2!#J3+J!#J3&J!#J3-!vI$\!#:d1L!}16\O2S3]!{O$\!~d12R!sm&^eQ3^Q3DQ3GQ3HQ3IQ!{Q$!{N6Q!{?,Q!{:9!#;+F!za-_Q!z7+_!z7=!z/%S3`!#Cl%!#E?$!#9--!sE$af0!#Z}+H!uS&bO2S3cfCO!#Fj$7!#9w/1:fG!v3&S3d!yj~!yj'!s+$K!s+$LO4!{>'[!#<5$bQ2n!#;`&~O2S3e!s7$`!#ZJ&S3!#9D'Y!#F579O2S3g!#F563h!#=,&gO2S3iQ1kQ2r!v&&!#;q/!sT$j!#<p/39!#<f4k!#<f6!tN$l!#<f2mQ1`!#=Y'!sX&!ty%o!#<f/;!sI&p!t\3q!|`;g00OCS3rQ3<!x?,!#Ul$!xA%s!{l'<O2S3t!t|02CO2S3u!#H>+H!}<$!sB%wO2S3v!ve5wQ1`!#<k&S3xQ3t!#Hq0!}}%!s\3yQ1}!#Fz&3z!#<J+A!#<J/A!~A,!#Fe&3{!#:l-|Q26!s@$!#WT$3}!~E-{!#:k%{!{5+~!#<S%!#==%40eS41Q40!#<V&!vN'!#X-'4!s'$3!#W\+42!#W\%!#?j&!#<n'!sb'D!sb+4!#=$%44!#=$,44O2S45!u:-46!#=$%!sA%!}D'44O2!#P@-Q3J!t3,E!t3+8O2S49!u`%49Q48!w1,S4:g00S<S4;Q3J!sA$S4<!sO$!#VM$!t,$>!s|,F!s|+=!|O,HO2S4>Q4=O2S4?!y1%4?!sf$!t7,@g00ScS4AQ!sQ+B!vP'!#[-$!#@H&HQ3[Q3dO!vf%!sf'Cg00TIS4D!sD'S4E!w$'d!sf0:Q3ZQ3cO2Q3Z!sf,!#\u%!sB'S4GeS4HQ4GQ1}Q3Z!x]&I!#9B+!uR%KO2S4J!#9L/4J!z1,!s3'S4K!wv/LQ26!sA%!z3%4M!wn,4K!wQ&K!vj+N!#Ax/LO2S4!#lv%4PeS4QQ4P!#^l+MO2S4!#NP%4S!#Cx2NO2S4T!#Cx/4T!#Cx,!s3&S4U!t~/V!t~$T!#Cx'4W!t~-U!t~&U!#Cx&4X!t~0OO2S4!#6j%4ZeS4[Q4ZQ3`Q!#9Q0P!uH&\O2S4]fK!#9Q:O!v5+^O2ei2M3H1!#:p$Mi2N3H1!#;'$Ni2O3H1!#@z$Oi2P3H1!sx%Pi2Q3H1!#ZT$Qi2R3H1!#OY$Ri2S2H!#:A$S!s+$!#:SR!#:GMi2T!#A/$!t+%Ti2U7!#\=$!t[%UQ3fQ3hQ3iQ3jQ3kQ3mQ3nQ!#7^<Q3sQ3wQ3xQ3yQ3zQ3|Q3}Q3~Q!#4O$43Q46Q47Q4:Q4<Q4@Q4BQ4CQ4EQ4FQ!{Q%4IQ4LQ4MQ4NQ!ym%4SQ4VQ4WQ4XQ!x#$p-0!s%+Q!#]8%!s%0g00FZS4_Q2Vg00HOS4`g00I;S4a!sD%\GS4b!s1%]0S4c!s]$<Q!#z_3!s%~!s%f5!#|?$!s$OS4d!sKE!s$CS4eO1O2S4fQ!vd$Q!vu'GfS4g!s1%1GS4hQ!s%@g001fS4i!sy%jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO2S4tg00]YS4u!t@%^BS4v!s1&c!#}h$2S4wQ!t`$Q4qO2S4xO3S4yO3S4z!u'%!u7'!sJ%kO2S4{!s4'lO2S4|O3Q4|O3S4}O3O3!s\1!uv+zQ4z!sE>a!t2-rO2S4~Q!tY$50!sW1!tI+jO2S51O3Q51O3S52!t&<g01GNS53!s1%H7Q18Q12g01HX!sM$vQ!{@&!v,$Q12!s9'NO2O4S54O3O2S55!t7$!u6;!t,$Q54O2Q4{!sM5!|L-!y/$1O2!vu1hQ4sO1S56O2!s9'iO2S57O3S58!su3!sG%oO2S59Q50!sE259!tR$!s:3!sr%:!u047Q!w~%!s$5g00IdS5;O2S5<Q4_Q2VQ4`!tY7!zp'56O1S5=O1S5>!u[$59O3!te-!xT/nO2S5?!sh-i!zM$5@!tK%Q!tF%A!tF&!tO+!s8+!tX3!uG+5Q!x|%S5B!sH=7!sH%C!wn7@!wd+59!sr+D!x@:!$/@&O2S5E!ua4u!s+$!|p'5>O2O3Q4~!uY%S5F!s{:3!v[%:!|=<{!y}&S5G!sB6!xY%H!x<1!vo$!vc<!vJ+!v1+5G!tJ3!zG-!v,+5F!uj'E!t~$!t@>!#SV%!sJ1O3!#\6,VdS5I!ss$!s+$!#\B$4O2S5Jf2!s;07O2S5Kf5!#h7&O4O4f1!sI&!s:&f3!sS&6O2S5LO4O4!#ToB!#\~XQ3QQ!#\t%!x|&2S5M!#U>&5NQ!#\t99O6S5OO7!#U^+!td:!#VlU!t^&1!t^+Pg00WgS5QQ2a!ti+R!tI+!ssJA!sy+!{Y&SQ5Q!#W{+O8!uBZ!tXRBO2S5TQ!uC1U!tL\!tA@5PQ2b!t6,!t1,P!sr[5!vM'!y/;:O6S5V!vm^!#\wE5P!vW+W!uJ`!{f%!uJ,!uwAS!tJ0!uY]g00YVS5X!yd:O6!yfJSQ5Qg00Z:S5Y!#AP$M>S5Z!ws&5TO3Q5SO3!{FM!#3Hb1!#9I-!wi+[!yA;;O6S5\!#3Jx!tf%2c!{`4!wX;Z]!s?7O5!wRI!t=$g00_AS5]!s7$cQ16O3S5^!wE+!{x|!wG,3O2S5_!w@+`!t?C!vaG|!va35[O8S5a!uE]e!s_C5[!t;,W!vWG!~CGT!xyIQ!#3Y-!|6P3T!{O;<O6S5b!tIE!#4,@MQ5QQ!xL+!#3&K3QQ!~r+3!~m/!s$=!#l>@i2V4__x2!s4$Vi2W4__x!$Ex$Wi2X4__x4!s4$Xi2Y4__x5!s4$Yi2Z4__x!sl%Zi2[4__x7!s4$[!#t;$i2\4__p!t$%\i2]4__p!t$%]i2^4__p!t$%^!#UzC!#u$+2O2S5cf7O!#f<&2!#`:,f8f!#qA+!s8%3!sE$S5d!sH'!s6&e!sL'>f4!#bx,f5f:O2f<!#bF&!#oK%5!#dG,f;O2S5fQ1>f;f6!#bq+!t/&6!t/$g00[AS5g!sA223Q24f7f;!t2%!tz,!t&':O2S5hf?O!$&\$q!sF&5f!#iW'f>O2S5i!s?%!se'kQ5i!ty&<O2S5j!sE1!s^$?O2Q5!$7x+!sO%kfF!vh+?f@O3Q1Mf>Q24f?f>!#ja2!s+n!#yo&V!s+$W!s+$X!s+$Y!s+$Z!s+$[!#z;$!s+$\!s+$]!s+$^!#zM-RO2S5l!#zM$1>Q4!#v^$!u[$:Q5lQ4]O2S5m!xS&>!#h5+QO2S5!$8m$S5o!s-$Q5mQ1H!s\,pQ4\fPQ5oQ4]Q5lf2f8f9f:f;f<f>fDfFfHfJfKfMfOOI!|d$7Q1MQ5nQ24Q4^Q5nO2!#t~&M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#a{~B212L!s+$T!s+$UO5!vC$HQ2nQ3eO2Q2nO!$R2':!$Qu'Q3g!#d{&gO!}5$qO2S5rg00i_S5sO!$S<+f0Q!$X]'!{0$tQ31O2S5uO!$S905q!sZ+Q1:f0Q!sm$!sM,g01I9!sL$`Q!$=X%S5v!#gg%!tu%!#vu,5t!#vk65w!#vk%2!t~$x!$P'+33!xx&NQ!#u~/!s\$y!#vs0p!#vs35z!#vs6p!tN0!sN${Q1`!$45&5|Q5h!#vf/!$2Y&!tL1}!#f'<rQ3@Q3uO2S5~!u?'@O2S6!~?&Q3vO!#vD-L!ti'{O2S61!t:462Q1`Q!$3A&63Q60Q1fQ3]!sL14!$=5%61O2S65!#tF+61!#tF0!$=H+!tE%BO2S66!$=S%66O!$=S+!s3%!#mD'67!$=S%66O2S6!$Ly&66O!#t<02zQ42O2S6!#t&%69!s6$!#rq'6:Q4;!sL,;!~l$2!#s}-44Q45!vC%45!#sV06<Q4A!#ui'6=!uK&44!#sQ2!#u+$!#sQ-6>Q4D!#uE'6?!sa'8!sa/4?Q4>!sY,@!#oX%!#tj&6AeS6BQ6AQ1}!$%C%S6C!#zB+H!#zB/H!#s7&3b!vf/DQ26!sB$!#s'$6!$Rf,3b!vR%3b!#ot&6!$Rf&!$aP%6GeS6HQ6GQ1}!#t4'6!#tn,4O!#td0O!#td-!#se%6J!t^/KQ26!sA%!t_&L!t_,6J!x3&!#uS&S6M!v2'!$/8%6NeS6OQ6N!t`$!#sn%6P!#tP+4Y!#tF0Y!#tF-!#sG%6Q!t`/R!t`$Y!#tF'6S!t`-Q!t`&Q!#tF&6T!#tF/PO2!sz&UeS6VQ6U!#@C;!#aN2!#b8$mO2!#]B&@!#a-%!#]/-!#^@+H!s^'y!#_[3!#d},!#``&5?O3!su&!sy,!#]y,!$2U'!#]h42O2f5!s2&3O2!#]P,!sL/5O2S6W!#]y-f5Q5J!#]]]!#PT<7O6!#PQ[5U!#GmI!#^`'3O1O2S6X!#HZ/O8S6Y!tQ~!tQ$S!#[y/O8S6Z!#P^y2b!#MD+S6!#NJ+!#Lf:!w^98O6!t8A6X!t82\!#_k^!#YD9U!#YDJ5_!xA$Y!s2$!#MF$TQ3SO3Q6X!#MK,S6]!#O+_!#NO%!#TR'6^!ugDT!sHC!wi/!|cQ`Q!#fBF!vVC2bQ!#XC+0Q1CO1O3S6!uZ,`!yYDT!vTD2bQ!#YB+7!#QlT!#Qd$!#Q\$!#QT$!#QL$!#Q0$!#Q$$!#Px$!#Pg<LQ5c!#O@$9Q18!#Om$3S6a!#Nl&f3!#PZ15!#=g$5d!s<'>!$\#%Q1Lf:Q1>f8f7O!#Ow27!s~&bQ!#Ou98f5O2f9!#Ou-Mf5!s~$2p!t3&:!#@R$3o!#P%$>f:Q1E!s:%5h!s6&PO!#Nnd!#NVB!#NJ/!#ND-SO2S6c!tS$S6d!#C;+6c!$0X+!$yM$S6eO2S6fO2S6gO2S6hQ1>Q6e!sC&iQ6gQ6fQ6e!sb$HQ6cQ!sS%jf8!#N7%?fJfKfLfNfOO!#Lk$7!#=^+5pO2S6kQ1>Q5p!v4&ei2_3H1!$co$_!s+$!#NMv!#NASi2`!$1:%!$2|$`O2Q5rg01J^S6lQ5qQ5vQ5wQ5xQ5yQ5zQ5{Q5|Q5}!$W^0!#JQ,5~Q62Q63Q64Q65Q67Q68Q6:Q6;Q6<Q6=Q6>Q6?Q6@Q!#EE$6CQ6DQ6EQ6FQ!#D,$6IQ6KQ6LQ6MQ!#B]$6PQ6RQ6SQ6TQ!#A-0!#ZN;!#{_8|Q57!#@N44t!$$3:4d!$$-$|!s[6!#B1$pO2!#A34S6m!tO&!s/+!#B:+?!s/'1!#Ba>!tW0!zV$n!#|$&=!#|$$!sM-6n!$#D-6nQ!#~x/!#yd2!#Bm75Jf2Q6W!#B_35Kf7!#BU,3Q!#y4~Q3Q!#ow+!#9BG!#Ce<5V!sdE!#BDD!#AK[!#@vD5\Q!#@1H!#>aD!#@S:N!s_+!#j~F!#>z~!#>zG!#iIE6!#nB`5PQ5QQ!$#w'!#?-h!#@$,oO7S6p!#?46!#?:cZ!s+$[!#?F5B!#i8K3Y!#i-$LQ1ef9O2Q6b!#>I%9f6!#>;'5eQ6a!#?H/9!#?H$>!#hA$:!#?H3:!#?~%!#?E09!#?E%;f6!#h<1!$jH$5k!#>:-Q1Mf7f:O2!sD$>!#h7%!#gT+=O2S6qf!%/}$f>!#?d%!t7$=f>!$]B$6qQ1>f=!sB$!#g`u!#gZd6dQ6hQ6!#jI$:Q5l!#T~%r!#f{$!#?_,fQQ6rQ6jf2!#?[,F!#?]+fPOH!yR$7!uo$!#?T'!up$!#fn$!#?M~!#?MQ!s+$`O2O6!#C4$!%9W%5rO2O2g01LFQ5rO1O!#AV$!$^M%i2a2H!%%V$aQ1]Q6lQ1\Q1aQ1cQ1dQ1i!#?j;1xQ1|Q20Q25Q2;Q2<Q!%1c$!$db42JQ2NQ2PQ2QQ2TQ2S!$k_8!$c7E3V!#4jCo!sH+!#3&$!~lF!$j/&3XQ1>f1!#HB+cQ1>f2!{P9!$j313J!$j%%JfBfCO!t9%!#F-,3!sz$>Q3E!yU0!$xS~!xw$XQ1]Q1T!xo$;e!s3%Q2}O3O6Q1Rf0O6i2b3Hs'!s[$bi2c1!{Y%c!#d<&!ya%GO!%B3$!%E/':f2!#`b%O2O3eg01MhQ1WQ16g01NSg01O;g01OgS6sf4O1Q6sf3!#AV$g01P!%GZ%O6i2d2Hx!wN$di2e2H!%EA$e!s+$1i2f1y!s1$fi2g1!sN%go").
Qed.

Lemma u_mul64 : forall x y : word,
  bv_unsigned (mul_div M_MUL x y) = ((bv_unsigned x * bv_unsigned y) mod 2 ^ 64)%Z.
Proof. intros. rewrite m_mul. unfold v_mul. apply u_lit64. Qed.

Lemma u_mulhu64 : forall x y : word,
  bv_unsigned (mul_div M_MULHU x y) = (bv_unsigned x * bv_unsigned y / 2 ^ 64)%Z.
Proof.
  intros. rewrite m_mulhu. unfold v_mulhu. rewrite u_lit64, Z.shiftr_div_pow2 by lia.
  pose proof (u64_range x). pose proof (u64_range y). apply u_small_id.
  split; [apply Z.div_pos; nia|]. apply Z.div_lt_upper_bound; [lia|]. nia.
Qed.

Lemma u_divu64 : forall x y : word, (0 < bv_unsigned y)%Z ->
  bv_unsigned (mul_div M_DIVU x y) = (bv_unsigned x / bv_unsigned y)%Z.
Proof.
  intros x y Hy. unfold mul_div. replace (bv_unsigned y =? 0)%Z with false by (symmetry; apply Z.eqb_neq; lia).
  apply bv_divu_unsigned.
Qed.

Lemma u_remu64 : forall x y : word, (0 < bv_unsigned y)%Z ->
  bv_unsigned (mul_div M_REMU x y) = (bv_unsigned x mod bv_unsigned y)%Z.
Proof.
  intros x y Hy. unfold mul_div. replace (bv_unsigned y =? 0)%Z with false by (symmetry; apply Z.eqb_neq; lia).
  apply bv_modu_unsigned.
Qed.

Lemma u_ext_zx : forall lo n (v : word),
  bv_unsigned (ext_val false lo n v) = ((bv_unsigned v / 2 ^ (8 * Z.of_nat lo)) mod 2 ^ (8 * Z.of_nat n))%Z
  /\ (bv_unsigned (ext_val false lo n v) <= 2 ^ (8 * Z.of_nat n) - 1)%Z
  /\ (bv_unsigned (ext_val false lo n v) <= two64 - 1)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#%{Rp%1p%2p%3p%4p%5p%6p%7p'2g0000S10Q10g01@lg00_dg004DS11Q!s%1g004iS12O1O1S13O1S14O1!s4%5O1S16O1g01Bdf0O1g00MaS17g007ZS18g00:<S19g00d>S1:Q16f0O2S1;O2g00F>S1<Q1;g003IS1=g003fS1>!tH$!t@&?Q1>Q!t8%@O2S1AO2!sb$2lS1BQ!sy%1O2Q1=Q1?g005NS1C!sZ$4O1S1Dg005kS1Ef3O1O2S1FO2S1G!si$0OS1Hg006KS1IQ1?Q1Fg009=S1JQ1HQ!t,+2!t,'Q1CQ1DQ1Ef4O1O2O2S1KO2S1L!su$DYS1MQ1Hf0Q1LO3S1NeS1OQ1Ng009WS1Pf5O1Q18Q19Q1Ef5!t^%QQ!tJ&!uT$RQ1<!sF$?O2S1S!sT'@O2!s?'AO2pB1000!s+%S1T!sK'!sY$Ug00PeS1Vg00QAS1W!t&%f1O3pB0000i202HapB0120S1XQ1UQ1V!si'!t'/!sF$Yg00OCS1Z!v%&6O2S1[!v+38!v+'\O2!sq'[!s1,!sS19!un%]O2S1^O2S1_!sN'!w6'8!w65:!s[%`O2S1aO2S1b!u}1!vc']O2Q!vU,`!vU,!su1;!su%cO2S1d!sp3!v/%W!sW0<!sW%e!vf,!v`%!v]1!t3%eO2S1fO2S1g!vk/g00QeS1h!u[&9O2S1iQ1d!yR$RFS1jQ!yU$Q1dQ19O3O1!s6'!sV$:O2S1kg00R_S1l!th$f!vQ$kQ1f!{z&N<S1m!s8,O3!tN%g002ES1n!s@'!v2'!tr$oQ17!u6'm!t:&;O2S1p!vS3=!uz%qO2S1rO2S1s!sq&sQ1rO2!ve'g00S<S1tQ1p!s>$!sI$rQ19O2!t9$<!s~3>!s~%uO2S1v!tS,<O2S1wQ1vO2S1x!yd&x!sn$!t9/cS1yQ!sN&!vO'v!v_$!s4'!ym'=O2S1z!tL3?!tL%{O2S1|O2S1}!sc$!t/+TIS1~Q1zQ1|!t/,|!sJ$S20!s7'!u''>O2S21!t23@!t2$22O2S23O2Q21!t//oS24g00UKS25Q21Q23O2S26eQ26g00:ZS27g00;:S28O1g00;fS29Q!s3&<FS2:Q1H!s3%dS2;!s3'=BS2<g00=fS2=!s;'>QS2>g00?0S2?Q2?g00?PS2@g00@0S2AQ1Hg00@[S2B!uN$9O2S2Cg00A>S2DQ!s<&?O2S2EO4g00AeS2FO7S2Gg00BEQ!t9&Q2@O2S2Hg00Bgf0f2Q1Jg00CYS2Ig00D9S2J!vm%!s6$E3f0f2O2Q2JO3dg00E_!tM%f1O3O4S2Ki214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1Sf0i247__arith!s<$4Q1SeS2Li252H4!s9$5i262H3!s2$6i272H2!s2$7i282H1!s2$8i292H0!s2$9i2:1H!s1$:i2;6__sat!sA%;i2<!s6%!s]%<i2=!s6%!sy%=i2>!s6%!t=%>i2?!s6%!tY%?i2@4cstr!s4$@i2A5heq_q!s5$AQ1OQ1NQ1Pf4!#9;-4O1O2Q1Pf6!s</6!z-%MQ1RQ1TQ1XQ1YQ!#7j'7O2S2NQ1^!#7H'2N!#7S+a!s1,BQ!#4O%S2O!#6m8`O2S2P!#6p,cO2Q1o!#:?/2Q!#6Q0q!#6B2S2R!#6E0r!#9|12SQ1h!#4k+!#5~'f!#5~1pQ!#5o%r!u2$!#4,$O2Q1s!#5b+Q1n!#4G/!t=%S2T!#5],x!sB&xQ1v!#3s+Q1t!#3n+<!#3k%!#5%'|!~b$!#3+$S2U!vc%2U!#4]/Q1y!#3O'!#3A+B!~R,V!#4%,Q1~!s?'!sP&23!#3|%W!#3|2!}F$X!#3|2A!xt%YO2S2ZO2S2[Q2X!t,+24Q25Q2XQ!sB%\eQ2\p-0!s~$!s%,g00FZS2]Q28g00G:S2^g00GfS2_!sD%1fS2!xt$ag00HOS2bg00I;S2c!u%$aQ!sO+GS2dQ!s%&`!#Dp%2eO2O3g00IdS2fO2O2S2gQ!t=$Q!s/07Q28O1O3O3O3Q!#5T+VdS2h!t7$!s+%!#5`$f2g00JPS2iQ1Hf4O2O4f1!sI'!s:$3O2f5!s2&5O2S2jO4O4Q!#6;+JnS2k!#4{+>Q2?!s%$@Q!s=;<!s=9A!tC$CQ2Dg00L9S2l!vw$1g00WBS2m!#Ff%O2S2nO4Q!#6J$og00L\S2pQ2?!t]$XNS2q!tFWg00KRS2rQ!tF%2mQ!tA0s!tA+t!spBsQ2DQ!tq+O7O8Q!tm&Q!vGrrQ2E!te+u!t4Bg00Z]!s?7O5S2v!sc,!tCF!wE,wO8!uU]G!s_D!tZDg00M>S2x!s7$!#<`$DO2S2y!x4,!#M7+2zO2S2{O3!u5&!tM,o!u=H!v8F{!v8+|!sug!{h%!~J$}!t$+~!t$Dq!t?b!vP&2S30!tD'31g00Y2S32!sk7f7O6!vn/!t8F!wy%yQ2}!wV+S33O8!s$,Q2HQ2KpB212!#>e$!#>[$3i2B4__x1pB012Bi2C4__x2!s4$Ci2D4__x3!s4$Di2E4__x4!s4$Ei2F4__x5!s4$Fi2G4__p!sl%G!#7u4!#;9$f3!#:V%8Q19f5O2S34Q1<f5f4!#:K-!#=%+f6O2S35!#>@0!#>2'CQ1Df5!#<X$!t,$7O2S36!sT034!sp&4O2S37Q17Q35f:!#?R+!sk$6!tM,!s+D12B!s+$C!s+$D!s+$E!s+$F!s+$Gf0!t]$:Q16fAO2S38Q1AO2Q1mQ38!#;r2C!y0%9O2S3:O2S3;Q3:!s?&!sU$EfBO1f5f7f8f<f=f@O<!x#$!uN&Q2YO2S3<e!s;$5!s+$6!s+$7!s+$8!s+$9!s+$:!#DM$!#DC$!#D9$!#D/&H!#D?$!sf%Hi2I5cstr!#E6$I!s+$@!s+$AO4!#@L&GO2Q1nf1Q1Kf0O3!#O4-!s;$O2S3=!wa%3=!s6$O2g01FA!v9&4O!#Ss3!#Dm$3>O2S3?Q!#W^&QQ1Pf7!#E=-7!sN%@g00P4S3AQ1BQ1[Q1\O2S3B!s|3!sT&CO2S3DO2S3E!sp&3B!xu,!#V?,mQ1bQ1^!y%,S3F!s/'G!#FX/2PQ2QQ2RQ2SQ1Z!#Ce&S3H!sq'p!s|,vO2S3I!s4'}!#YC13J!#FX&uO2S3K!{L-{!#D_'23!s\3L!#F`/2Y!#F`33M!#F`/2ZO2S3N!{2-0S3OQ1h!#D9'3PQ1jQ2W!#F['2X!#F[%2ZQ1B!#C>'3QO2Q2[!#F^+S3RQ1n!sF,S!u''!s4$T!#UC5@O2S3U!wt3B!wt%VO2S3WO2S3X!yZ&XQ3W!wZ/YQ1tQ3U!s<$S3Z!sJ$W!#GA-3:Q3;!wG%3;!#G6/S3[Q1yQ38Q!}&%\!ub&3:!#Tn7BO2S3]!tw3D!tw%^O2S3_O2!#Gh,S3`Q1~Q3]Q3_O2S3a!t,'_!#Gn$3b!#Gn2!zZ$c!t03EO!#]t$3dO2S3eQ3c!t0,f!#Gn%3cQ!sE%geS3hQ3gQ1h!u0,!{U$i!s~3F!s~'jO2S3k!sg&l!#LO+3!#[O$S3m!#LR+!sy'EO2S3n!sy3G!sy'oO2S3!#L~&3jQ1BQ3pQ3j!#7L$m!s3,!uA,qQ1n!s>'S3r!yN&3j!#8z,!vH$!tP'F!#3?4H!tM'sO2S3tQ!tU%u!yP&u!s6$!xk,v!yP$!sL'w!sJ$o!yP0s!t?0GO2S3x!tB3I!tB'yO2S3zQ!tJ%{!z/&{!z/2|!z/$!sL'}!w/'s!z/3!tB'HO2S3~!tB3J!tB&40O2S41Q3y!z7142Q1~Q!s?&S4!t#'3y!x>%44!z7-!t8'IO2S45!t83K!t8'6O2S47Q!t@%8Q47!t;,9!zB&!sE+:eS4;Q4:!#>>%!#MS%!#MM&!#Le%1O2S4<!#La&!#BTR~Q!#Aj93!#Aj0~!#A$<!#@x$!#@8$S4=!#@;&!#?}&!u@$>!#lI$!s7$!u#$?!#62,!#>>$GS4@!#>%-KO2S4AQ1AO2S4BQ4AfJO!#Yg$!#=A&!sN%JO2S4CO2ei2J3H1!#<R$Ji2K2H!#==$Ki2L2H!#=O$Li2M2H!#=a$Mi2N2H!#=s$Ni2O2H!#=E$O!s+$!#>9Y!s+$Hi2P!#>?$!sf%Pi2Q!s6%!sp%Qi2R!s6%!sz%R!s+$!#>V%!#:W%3>!#=G43@Q3EQ!#;{=3HQ3JQ3KQ3LQ3MQ3OQ3PQ3RQ3SQ3YQ3ZQ3[Q3\Q3`Q3aQ3fQ!#58$3lQ3qQ3rQ3vQ3wQ3|Q3}Q42Q43Q49Q!z@$Q2L!tl$J!s+$!xs%!s8%M!s+$N!s+$!vXf!s+$P!s+$Q!s+$!v:2!v1~!v1Rp-0!#Hf6!s%'!#XA%^Q2aQ2bQ!#Y=0Q!#Y8+eO1O1S4DO1S4EO2S4FO3Q!#Y9%4G!sm&!s/0!#Y9-S4H!~m,!#Y7-!#Xr,8O2S4If4!#YL&O4f2!sA&6O2S4J!#YL-jf3!sB&7O2S4K!#YE-!#UwrDQ!#W^+4L!#3r+!#P/b4O2S4M!t$+N!saA4M!tX0O7O8S4O!#V4Z!#X6BQ!#Ws-tO8O8S4P!#WI{33!sH+4L!t;%Q!t;Z31!s_Dt!sH,!#YpH!#V&D|!#VLY!#:s9:O6S4R!yaB!y[%3O2S4S!y1$!#ZJ'!#Vu$4T!yq+U!#;i-!{l\!sw-V!uf[1!ui;;O6S4W!tv-!#Wm0!#Ws@!#=q,C!#W[$!#WS$!#WK&S4__x6!s4$Si2T4__x7!s4$Ti2U4__x8!s4$U!#>[$i2V4__p!#X[$V!#6>A!#W$$6!#F3,!#4w$XQ1<f8!#4L$Y!#X279O2S4Z!#O?-!#X223!#6\$[!t3&:!#oz13!t?':O2S4\Q4\!sE34ZQ17f>Q1<f!te$!#Pa&!tJ%]Q17Q4ZfAO!#Xd0!#F?,!s+V!#XvBS!s+$T!s+$U!#B0$!s+$Vf0Q4B!#In/4A!#Eu2M!{@%^O2S4_O2S4`!sH3L!sH%aO2S4bO2S4c!#KG$4AQ4_O2Q4_Q4`!sO&Q4cQ4b!t5$!t%$f;f=f>f?fEfFfGfHfJOC!yw$!#CP&4aO2!#Yh$!#?G~!#?GEO4O!#]w&!#YU$QdQ1mf3Q3?O2S4df3!#EL%5O2S4eg01RF!sD$Q!$31'4eQ3DO2S4fO!#rO%f3Q4fO3S4geS4hQ4g!#@K,1Pf9!#Z%-!$/{$4i!#@^/3Af8Q1df5O3S4j!sS'd!yu,mf!$+4$!#M6'4k!#XN&eO2S4l!{h-q!zk'Q1v!#XN14m!#x00{!#XN34n!#x00|O2S4!#xu+!sI$pQ1Z!#v@'4q!sQ'z!t}+23O2S4r!s4&3Q!tT3s!u2&2!}\$tQ1SQ3<!#Q}&WO2S4u!sW1v!u,039!u,5w!u,03!~P/!sF$xQ1h!#XK'4y!#Ti,W!#z:%S4z!s9'8!#T=&:Q1B!#XD&O2Q3;!#T5,4{Q1n!#Xa'4|!u6'!s4$}!#T8/!#X#&4~!wa%4~!s6$!x;+50Q1t!sL+51Q1<!#XJ%2S5!#Sj'dQ3e!#S3%e!#S3053Q1y!#X$'54Q3m!uA'k!#RL-55Q1~Q3i!#V8$56!sK'j!#RL$57!#RL+3nQ3oO2Q3n!sd,8!#Y9&!sB%S59eS5:Q59Q1hfD!s:&;!vy-o!vy'5<!|7&E!vx'sQ1BfEQ3s!#X6%!s2+!t=,=Q1n!s=&S5>!v}'!s4$?!#dk/F!#Tl$5!$<&%5@!s6$!v<,AQ1t!sK+B!vj$y!v{&C!v{&40Q1mfG!#TE$5D!w,%5D!w,2EQ1y!sK+F!u\&40!v\&G!#W<'fHQ46!#Vg05HQ1~!s>&S5I!sb'6!sb&J!w@+fIQ4bO2fI!sa,K!w>%!s@&S5LeS5MQ5LQ!#V15!#V#E!#Bs,!#UKC!ts$>Q!#T|0f0fKfHO!sO%!#6L&J!#8/~!#8/M!s+$AQ!#7,9!#6v14jQ4kQ4lQ4mQ4nQ4pQ4qQ4sQ4tQ4vQ4wQ4xQ4yQ4{Q4|Q50Q51Q53Q54Q55Q56Q58Q!{f%5;Q5=Q5>Q5AQ5BQ5EQ5FQ5HQ5IQ5KQ!ws_!#MyE!#wA'5N!xH+5N!xHG!#@a$!{4$O!s3&1!#67/Bf0!#>e2N!#]~%5PfJ!xq,!}R$4_!xr~!xrUO4g01Fb!#=F$Q4e!#Yn&C!$6D&2MQ1Pf8!#=4-8O1O2S5QQ!#p2$!$6;'\f2O3S5RQ3F!$6i0!#<r$cO2S5S!#<r,eO2Q2T!#:c/5T!#<j0u!#:c35U!sH&3I!#:[/5VQ1Z!$4@&S5W!t3'wO2Q4o!#<b&V!#<T15X!tl'{O2S5Y!tl,22O2Q3!tl2Z!#<Q0V!tl5[!#<Q0W!#<Q15\Q1h!#o5'5]!#8V+2Z!#8V%!#8f&U!#8T&WQ1B!#=+'5^O2Q3X!#8Q-_Q1n!sF,`Q4u!#8G+!#ni$<Q3;!#=5%!s['aQ1t!#=-'5b!sJ$:Q!#h|-_Q!#<x$8Q4~!#811cQ1y!#<x+dQ!#n9+B!#<O&!#7}/eQ1~!#<h+f!#<h+1m!#<W&Q3i!sV,g!#<2&!#<s&heS5iQ5hQ1h!#lB'5jQ1jQ57!vP,t!vP'o!tW$!#kQ$O2Q3u!vM/k!vM$!#kn%5l!#;y&oO!#m/,!#k7$<Q3{!#<_%!sc'm!vU$!#k7%5nQ!#lE%!vU-yQ1m!#jJ'5o!#;k%o!v`2pQ1y!sL,qQ!#jb+B!#io&!v`0rQ1~!#j0'5sQ!#<6+!#L9$C!#;<%t!#<B$5t!sa,u!vk&!sB&S5veS5wQ5v!#cT~!#cTQ!#3o05QQ!#3K45SQ5TQ5UQ5VQ5WQ5XQ5YQ5ZQ5[Q5\Q5]Q5_Q5`Q5aQ5bQ5cQ5dQ5eQ5fQ5gQ!yR%5jQ5kQ5lQ5mQ5nQ5pQ5qQ5rQ5sQ5uQ!v1$!#T<>!#bB?4K!#b82j!#b--!$<w%3Q4J!#b%F!#__D!#^lD!#]yE!#\gDw!#\gp9O6Q!#[tF!#[G^4R!#[+?!#[&X!#Zz$!#Zr$!#Zd$!#Z\E<!$3U%!#ZY+7O2Q1<f7!$28-!#8~%4X!#9`-Q1SQ4[Q4]!s;1!sk$3O2Q4XQ17f<Q4YO!#Yj&8!t7%4Xf?O!#Yg08!#YgY!#YaN!#Y[+!#th'LO2S5x!#th$5y!#KO'Q1BQ5xQ5PO2Q4_O2S5zO2Q1m!s;'S5{Q5P!#Y%%Q5zQ4_Q5x!#B3%!#Y9%EfFfHfIfKOA!x+$!#Y7'^!#Y7~!#Y7OS5|!#7H&!$eU$2O1Q4eO2Q4eO3g01Rf!y>%p-0i2W1y!v_$Wi2X1x!s1$Xg01SUS5}!sM+!xt'M!{^%!s@$!z<$!s7%g01T<S5~O4S60O4Q18g01TUQ!sh11!$ME&!sh9U@!{9%p-0g01U^S61O4S62O4S6!$=Y$g01V<S64!s{;!sr,Vo!sJ$!s6%O2S65Q60Q63Q!sc$!tF-!s-+65Q5~Q62g01W\p-0Q5~!|p&61f0!#HE$012W!s+$Xg01X>O4!~4$1[!w-/1[O2S66g01Y4!tR-g01Y_!t8&6Q1[f0O6!s]$\!sX&7Q67g01ZNQ1HQ67O2O=i2Y5lemm!$gI$Yg01:8Q4e!ss$[:!t@+!#Gb%!#:h~!#:hPQ4=Q4@f0Q5yQ5xfKO!#~s04A!|8~!|8OQ5!#[Z'DO2!#QB73A!$;A$f3O3Q!$j=+mQ2OQ1a!#6H-!#Qk-!#Qec1h!#DT&Q!#Z8&Q3z!#Z9-!#D7&O2Q3{!$YJ0!s@&Q!#Y{-!#D;$<Q5o!#Yq/Q1t!#D8&Q!#Ya-48!#HL%8Q!$Y+2!#DP&!#YD,!#Ce&!#Dd,Q1~!s<+!#Y2'4cQ4`!sH+!$08%`!#Dl$68eQ68Q!#T2W!#S],!#T=@!#SZ$>!#sM&69Q2r!#TM+!#T?F5O!vo$!si%!#T:DO!#T:%6:fG!#Z,/!}q&5PO2ei2Z3H1!t?%Z!s+$!{~e!#TF^:O5O2O5O5!xp$dQ4eO2g00b<S6;!v_$mQ1mf4!#k&$6<g00i_S6=O2S6>!sF$!#c+%f0Q1mf5!$E[$6?!$G7&f0g00iBS6@Q1\!wT/!#qc$f0Q6@Q6=!s@/BO2O2O2i2[1z!wR$[S6CQ!t\%6<Q!s2+1A!tN/Q6?Q!tE,!s4$!#rn%6?Q6@f0!t1,!s$%!t%%!#m^%!$G1$!u>$4Q3BO3S6DeS6EQ6D!#6`,1Pf:!#WE-!$us$6F!#mS29Q1ff6O3S6GQ1g!#3M'f:!$qf/S6H!#Ui&qO2S6I!#WW,!$=Q%!#la%!#Ae-S6J!$Fs02!#Uq36K!#Cq&r!zo-0S6LQ1Z!$Fh'6M!t;&21O2Q3N!#3B&^!t>3N!#m5&YO2S6O!tt,3VO2Q4}!sT1P!#W_0^!tl5Q!#W_0_!|e00S6RQ1hf?!#Vc$6SQ!#lv&f@!#lu-f@!#lt&1m!s2+!#QA'6TQ1n!s=&S6UQ!#lo0fA!#VN$6V!w+%6V!#ln06WQ1t!sK+XQ!#lb-1mfB!#V\$6Y!yu&Y!#Sx06ZQ1y!sK+[!#W%,BfC!$C]%!#Sv+6\Q1~!s>&S6]Q!#lc,!#l2%fD!sS,^!#hI%!#lL%6_eS6`Q6_Q1hQ3x!#U:$6aQ1jQ44!#WT+~!vW&40Q41!#G%$3~Q40!vQ1bQ1n!s>'S6c!z=&!#Uv$!#pK,45!#U3$6d!v[&d!s6$!uu,eQ1t!sL,fQ1<!#jv%!vd'4b!sn$!#VG%6g!ve&g!ve2hQ1y!sL,i!#9L&bQ!$D`,4`!vj0jQ1~!#{g&S6k!sK'_!sY/5{Q5x!sY,l!#WZ&!#J2%6meS6nQ6m!$8}H!$8w'_!t8$DO2!s70!$k9&2Q2a!$j`$fO2S6o!se2g00[^S6p!sY$!s7&]YS6q!s1$1H7S6r!tF$2g01HX!sG%^BS6s!s1&c!#6;'tQ12Q!s>$!vm%4S6uO3!$:d24EO1O1S6vO1S6wO2S6xO3!u0&!tD$Q6t!sZ&6vO2!sB+4F!u?&S6y!s;'g00\GS6z!ul1!s%-6w!t;%{!$n:$O2S6|!sm$!$<S+!sd$g00]!w7%>Q!%4|3!s%~!s%f5!uQ&!s$~!s$82Q6|!$??%6}!x056|O3!x>4{O2!sW%~!zN'70!zN&!zW+!s85!s/~!s/~!s/7!$Bm-!s$MS7!sY+!#`'>J!#`'2!s=%If8!s=,!#`=-!#`a&5!s\-3!sQ/S72!$CUv4Mg00WgS73Q2C!#t_&74!#H$I!$lF&2z!~,$75Q73!$;\+!$qy[!tNL{Q!u-/O8S76!tAZ!$>+F!$Ep&!t1,!#aI8!$@7B75!su0!u/%7!u/Yg00YVS78!vf:O6S79!vkI4TQ73g00Z:S7:!ul$x!y7%Q2{O3Q75O3S7;!xIc!tQ@30!x>0S7<!xvJ}!z6$S!s^+=!z9]<!{aO2mQ1!%El$7>!u12?!tQ]!x;:<O6!x8JSQ73Q!x3/30Q7>O3!$ul-!x0]!$M@N4NO8O8S7@!sZD!uGE!${L+7A!su`2}Q2r!#4U+!srD!~D:W!t4EDQ!${1'!$K7g!st+!u&Z!t1D!v50!#34A2Dg00_!sa%EQ16O3S7B!ud6!tYW!~/$!#ZA'!sj[2rg016gS7C!{k&69!%'+,!y9E!s^%7B!s^/!#7V$!s$;!#rJi!$N6%!s+$!$N-CMQ1Hf5Q19O3S7D!s6&8f3!#_{+!s8$!$:1%7EQ7E!#Lc%7FQ36Q17f;Q1<f:!#qm-S7!#`w%f8!s^$g00[AS7H!sD'I!s|,lQ1C!$Md$f;O2S7J!tG+!t\+5f8O3S7K!s>'E!s>&<!tb&L!tx07!s<&MQ!t>'!s?&:!t;&8f=O2f7!#d--!$PU,>O2S7!$x%+!t}$O!sh&;f<O3S7PQ18f9f;O2Q17fC!ut%;O!$Ou+<!#Q[$7NQ1<f>Q!%WZ$!#]y+=f=!#]n'=Q6@f>!#\C-!s<'Q1A!#]e,7Q!#\]&1!#ugL!s+G!$Pn^!#XX'LQ6:O2S7RO!$Kb+!#vT%NO2S7S!#cj2P!#cj%7TO2S7UO2S7VQ7UQ1B!sr+WQ7TQ1BQ7SQ!sL%XfLQ7SQ6:Q7Rf2f3f5f6f8f9f<f=!$Pm$fKfMOG!|B$4!#``+1mfK!#TD$7YQ7Y!#`j'7YQ6@Q5P!wC2Q7YQ!w4'!$@J~!$@JR6=g01[hO6Q6>g01I9Q6<Q!#b99!#b&16GQ6HQ6IQ6JQ6KQ6LQ6MQ6NQ6OQ6PQ6QQ6RQ6SQ6TQ6UQ6WQ6XQ6ZQ6[Q6\Q6]Q6^Q!#[e$6aQ6bQ6cQ6eQ6fQ6hQ6iQ6jQ6kQ6lQ!#X>L!#M_'!#XG'!#W[,!#Px&!#WQ$!%7\$Q6uO3Q6xO3Q6yO3Q6}O3Q!#Q0,Z!t#37ZQ!#N$5!#Ls[!#JqJ!#L1$!#=L+!#A\C!#K8D!#IQZQ!#I0J!#G]$!#Hj~!#J=&!#F_-[!t4+!#H=^!sl-!#GXt[!#GX\4T!#GXU!#FeD!#F8g!#D4c~Q!$h#/!sd:!$5%^!znC2DQ!#DZN~!#H9F!sw-!#C#~!#C#S!#Br,!#@?+7FQ7GQ!#A}'5Q!#Am-EQ!#Aa+MQ!#AT'!sT+!#A>&9!#A>37OQ!#@k&:!#@?$4\fC!#@e'=!#l2,!s3%<f=!#@l%S7\Q7\!#?xg!#@+k<Q7RQ6:O2Q!#?C$!#?9$7XfLQ6:Q7S!#?-L8Q19Q7!$9r%7Y!uj&!$R4~!$R4R2O6!#BO$g00dhQ16Q6<O!$iB$LFQ6<O1O6i2\3Hl!u+%\i2]2H!%b;$]i2^2Hm!s2$^i2_2Hw!s2$_i2`1!sI%`i2a2Hv!s2$a!#B9,!t@%1]Kg00a\f2f1f0O4O2S7]!%54&;!#D&2!#|''!s?31!#DC&^O2!#C++]Q6@Q7^!#C+3]Q!#}y&ei2b1v!|\$bi2c1n!s1$ci2d2lo!s2$do").
Qed.

Lemma u_ext_zx0_small : forall n (v : word),
  (bv_unsigned v < 2 ^ (8 * Z.of_nat n))%Z -> bv_unsigned (ext_val false 0 n v) = bv_unsigned v.
Proof.
  intros n v Hv. destruct (u_ext_zx 0 n v) as (H & _ & _). rewrite H.
  change (2 ^ (8 * Z.of_nat 0))%Z with 1%Z. rewrite Z.div_1_r. apply Z.mod_small. pose proof (u64_range v). lia.
Qed.

Lemma u_ext_sx0_small : forall n (v : word),
  (bv_unsigned v < 2 ^ (8 * Z.of_nat n) / 2)%Z -> bv_unsigned (ext_val true 0 n v) = bv_unsigned v.
Proof.
  intros n v Hv. unfold ext_val, ext_Z. pose proof (u64_range v).
  change (2 ^ (8 * Z.of_nat 0))%Z with 1%Z. rewrite Z.div_1_r.
  assert (Hw : (0 < 2 ^ (8 * Z.of_nat n))%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hhalf : (2 ^ (8 * Z.of_nat n) / 2 <= 2 ^ (8 * Z.of_nat n))%Z) by (apply Z.div_le_upper_bound; lia).
  rewrite (Z.mod_small (bv_unsigned v)) by lia.
  rewrite bv_swrap_small.
  - rewrite u_lit64. apply u_small_id. lia.
  - unfold bv_half_modulus, bv_modulus. replace (Z.of_N (8 * N.of_nat n)) with (8 * Z.of_nat n)%Z by lia. lia.
Qed.

Lemma u_ext_sx0_high : forall n (v : word),
  (2 ^ (8 * Z.of_nat n) / 2 <= bv_unsigned v < 2 ^ (8 * Z.of_nat n))%Z -> (1 <= n <= 8)%nat ->
  bv_unsigned (ext_val true 0 n v) = (2 ^ 64 - 2 ^ (8 * Z.of_nat n) + bv_unsigned v)%Z.
Proof.
  intros n v Hv Hn. unfold ext_val, ext_Z. pose proof (u64_range v).
  change (2 ^ (8 * Z.of_nat 0))%Z with 1%Z. rewrite Z.div_1_r.
  assert (Hw : (0 < 2 ^ (8 * Z.of_nat n))%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hw64 : (2 ^ (8 * Z.of_nat n) <= 2 ^ 64)%Z) by (apply Z.pow_le_mono_r; lia).
  rewrite (Z.mod_small (bv_unsigned v)) by lia.
  cbv zeta. cbn [negb].
  rewrite bv_swrap_hi.
  - rewrite u_lit64. unfold two64, bv_modulus.
    replace (Z.of_N (8 * N.of_nat n)) with (8 * Z.of_nat n)%Z by lia.
    rewrite <- (Z.mod_add _ 1) by lia. rewrite Z.mod_small by lia. lia.
  - lia.
  - unfold bv_half_modulus, bv_modulus. replace (Z.of_N (8 * N.of_nat n)) with (8 * Z.of_nat n)%Z by lia. lia.
  - unfold bv_modulus. replace (Z.of_N (8 * N.of_nat n)) with (8 * Z.of_nat n)%Z by lia. lia.
Qed.

Lemma u_blob_zx : forall bs i n,
  (bv_unsigned (blob_val false bs i n) <= 2 ^ (8 * Z.of_nat n) - 1)%Z
  /\ (bv_unsigned (blob_val false bs i n) <= two64 - 1)%Z.
Proof.
  intros bs i n. unfold blob_val. pose proof (bytes_le_to_Z_bound (blob_bytes bs i n)) as Hb.
  assert (Hlen : (length (blob_bytes bs i n) <= n)%nat) by (unfold blob_bytes; rewrite firstn_length; apply Nat.le_min_l).
  assert (Hp : (2 ^ (8 * Z.of_nat (length (blob_bytes bs i n))) <= 2 ^ (8 * Z.of_nat n))%Z) by (apply Z.pow_le_mono_r; lia).
  rewrite u_lit64. pose proof (Z.mod_pos_bound (bytes_le_to_Z (blob_bytes bs i n)) two64 ltac:(rewrite two64_eq; lia)).
  pose proof (Z.mod_le (bytes_le_to_Z (blob_bytes bs i n)) two64 ltac:(lia) ltac:(rewrite two64_eq; lia)). lia.
Qed.

Lemma mod_wrap_hi : forall t, (2 ^ 64 <= t < 2 ^ 64 + 2 ^ 64)%Z -> (t mod 2 ^ 64 = t - 2 ^ 64)%Z.
Proof. intros t Ht. symmetry. apply (Z.mod_unique_pos t (2 ^ 64) 1); lia. Qed.
Lemma mod_wrap_neg : forall t, (- 2 ^ 64 <= t < 0)%Z -> (t mod 2 ^ 64 = t + 2 ^ 64)%Z.
Proof. intros t Ht. symmetry. apply (Z.mod_unique_pos t (2 ^ 64) (-1)); lia. Qed.

Lemma pow_cover : forall h, (0 <= h)%Z -> (h + 1 <= 2 ^ Z.log2_up (h + 1))%Z /\ (0 <= Z.log2_up (h + 1))%Z.
Proof.
  intros h Hh. split; [|apply Z.log2_up_nonneg].
  destruct (Z.eq_dec h 0) as [->|Hne].
  - replace (2 ^ Z.log2_up (0 + 1))%Z with 1%Z by reflexivity. lia.
  - pose proof (Z.log2_up_spec (h + 1) ltac:(lia)). lia.
Qed.
Lemma lor_cover : forall h x y, (0 <= x <= h)%Z -> (0 <= y <= h)%Z -> (Z.lor x y <= mask_cover h)%Z.
Proof.
  intros h x y Hx Hy. unfold mask_cover. replace (h <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia).
  destruct (pow_cover h ltac:(lia)) as [Hh Hk]. set (k := Z.log2_up (h + 1)) in *.
  enough (Z.lor x y < 2 ^ k)%Z by lia.
  apply (Z_bounded_by_bits k); [lia | apply Z.lor_nonneg; lia |].
  intros i Hi. rewrite Z.lor_spec.
  rewrite (Z_testbit_high k x i) by lia. rewrite (Z_testbit_high k y i) by lia. reflexivity.
Qed.
Lemma lxor_cover : forall h x y, (0 <= x <= h)%Z -> (0 <= y <= h)%Z -> (0 <= Z.lxor x y <= mask_cover h)%Z.
Proof.
  intros h x y Hx Hy. unfold mask_cover. replace (h <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia).
  destruct (pow_cover h ltac:(lia)) as [Hh Hk]. set (k := Z.log2_up (h + 1)) in *.
  assert (Hnn : (0 <= Z.lxor x y)%Z) by (apply Z.lxor_nonneg; lia).
  enough (Z.lxor x y < 2 ^ k)%Z by lia.
  apply (Z_bounded_by_bits k); [lia | exact Hnn |].
  intros i Hi. rewrite Z.lxor_spec.
  rewrite (Z_testbit_high k x i) by lia. rewrite (Z_testbit_high k y i) by lia. reflexivity.
Qed.
Lemma land_le_l : forall a b, (0 <= a)%Z -> (0 <= b)%Z -> (Z.land a b <= a)%Z.
Proof.
  intros a b Ha Hb.
  pose proof (Z.add_lor_land (Z.ldiff a b) (Z.land a b)) as Hal.
  rewrite Z.lor_ldiff_and in Hal.
  assert (Hand : Z.land (Z.ldiff a b) (Z.land a b) = 0%Z).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.ldiff_spec, Z.land_spec, Z.bits_0.
    destruct (Z.testbit a i), (Z.testbit b i); reflexivity. }
  rewrite Hand in Hal.
  assert (0 <= Z.ldiff a b)%Z by (apply Z.ldiff_nonneg; lia). lia.
Qed.
Lemma land_le_r : forall a b, (0 <= a)%Z -> (0 <= b)%Z -> (Z.land a b <= b)%Z.
Proof. intros. rewrite Z.land_comm. apply land_le_l; assumption. Qed.
Lemma lor_ge_l : forall x y, (0 <= x)%Z -> (0 <= y)%Z -> (x <= Z.lor x y)%Z.
Proof. intros. pose proof (Z.add_lor_land x y). pose proof (land_le_r x y H H0). lia. Qed.
Lemma lor_ge_r : forall x y, (0 <= x)%Z -> (0 <= y)%Z -> (y <= Z.lor x y)%Z.
Proof. intros. rewrite Z.lor_comm. apply lor_ge_l; assumption. Qed.

Ltac fr_case Hkn H :=
  lazymatch type of H with
  | match find_range ?kn ?e with _ => _ end = _ =>
      destruct (find_range kn e) as [[flo fhi]|] eqn:Hfr;
      [ pose proof (find_range_sound _ _ _ _ _ _ _ Hkn Hfr) as Hb; unfold clampi, two64m1 in H;
        injection H as <- <-; lazymatch goal with |- context [bv_unsigned ?v] => pose proof (u64_range v) end; unfold two64 in *; lia
      | clear Hfr ]
  end.

Ltac er_both IHe1 IHe2 Hkn H :=
  destruct (erange _ _) as [[al ah]|] eqn:He1 in H; [|try discriminate];
  destruct (erange _ _) as [[bl bh]|] eqn:He2 in H; [|try discriminate];
  try (specialize (IHe1 al ah Hkn eq_refl)); try (specialize (IHe2 bl bh Hkn eq_refl)).

Lemma lin_range_sound : forall E rng,
  (forall a lo hi, rng a = Some (lo, hi) -> (lo <= bv_unsigned (edenot E a) <= hi)%Z) ->
  forall c ts lo hi, lin_range rng c ts = Some (lo, hi) -> (lo <= c + tden E ts <= hi)%Z.
Proof.
  intros E rng Hrng c ts. induction ts as [|[k a] rest IHts]; intros lo hi H; cbn [lin_range tden] in H |- *.
  - injection H as <- <-. lia.
  - destruct (rng a) as [[al ah]|] eqn:Ha; [|discriminate].
    destruct (lin_range rng c rest) as [[lo' hi']|] eqn:Hr; [|discriminate].
    pose proof (Hrng a al ah Ha) as Hb. pose proof (IHts lo' hi' eq_refl) as Hrest. unfold uE.
    destruct (Z.leb 0 k) eqn:Hk; injection H as <- <-.
    + apply Z.leb_le in Hk. nia.
    + apply Z.leb_gt in Hk. nia.
Qed.

Lemma testbit_mask : forall j i, (0 <= j)%Z -> (j < 64)%Z -> (0 <= i)%Z ->
  Z.testbit (2 ^ 64 - 2 ^ j) i = ((j <=? i) && (i <? 64))%Z.
Proof.
  intros j i Hj Hj64 Hi.
  assert (Heq : (2 ^ 64 - 2 ^ j)%Z = Z.shiftl (Z.ones (64 - j)) j).
  { rewrite Z.shiftl_mul_pow2 by lia. unfold Z.ones. rewrite Z.shiftl_1_l.
    rewrite <- Z.sub_1_r, Z.mul_sub_distr_r, <- Z.pow_add_r by lia.
    replace (64 - j + j)%Z with 64%Z by lia. lia. }
  rewrite Heq.
  destruct (Z.lt_ge_cases i j) as [Hlt|Hge].
  - rewrite Z.shiftl_spec_low by lia. symmetry. apply andb_false_intro1. apply Z.leb_gt. lia.
  - rewrite Z.shiftl_spec_high by lia. rewrite Z.testbit_ones by lia.
    destruct (Z.lt_ge_cases i 64) as [Hi64|Hi64].
    + replace (j <=? i)%Z with true by (symmetry; apply Z.leb_le; lia).
      replace (i <? 64)%Z with true by (symmetry; apply Z.ltb_lt; lia).
      apply andb_true_intro. split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia].
    + replace (i <? 64)%Z with false by (symmetry; apply Z.ltb_ge; lia). rewrite andb_false_r.
      apply andb_false_intro2. apply Z.ltb_ge. lia.
Qed.

Lemma land_align_mask : forall x j, (0 <= j)%Z -> (j < 64)%Z -> (0 <= x < 2 ^ 64)%Z ->
  (x mod 2 ^ j = 0)%Z -> Z.land x (2 ^ 64 - 2 ^ j) = x.
Proof.
  intros x j Hj Hj64 Hx Hmod.
  assert (Hx' : x = ((x / 2 ^ j) * 2 ^ j)%Z).
  { pose proof (Z.div_mod x (2 ^ j) ltac:(apply Z.pow_nonzero; lia)) as Hdm. lia. }
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, testbit_mask by lia.
  destruct (Z.lt_ge_cases i j) as [Hlt|Hge].
  - replace (j <=? i)%Z with false by (symmetry; apply Z.leb_gt; lia).
    rewrite andb_false_r. rewrite Hx'. symmetry. apply Z.mul_pow2_bits_low. lia.
  - replace (j <=? i)%Z with true by (symmetry; apply Z.leb_le; lia).
    destruct (Z.lt_ge_cases i 64) as [Hi64|Hi64].
    + replace (i <? 64)%Z with true by (symmetry; apply Z.ltb_lt; lia). apply andb_true_r.
    + replace (i <? 64)%Z with false by (symmetry; apply Z.ltb_ge; lia). rewrite andb_false_r.
      symmetry. apply (Z_testbit_high 64 x i); lia.
Qed.

Section ZBits.
Local Open Scope Z_scope.
Lemma testbit_drop_low : forall q r j i, 0 <= j -> 0 <= r < 2 ^ j -> j <= i ->
  Z.testbit (q * 2 ^ j + r) i = Z.testbit (q * 2 ^ j) i.
Proof.
  intros q r j i Hj Hr Hi.
  replace i with ((i - j) + j) by lia.
  rewrite <- !Z.div_pow2_bits by lia.
  f_equal. rewrite Z.div_add_l by lia. rewrite (Z.div_small r) by lia.
  rewrite Z_div_mult by lia. lia.
Qed.

Lemma land_highmask : forall x j, 0 <= j < 64 -> 0 <= x < 2 ^ 64 ->
  Z.land x (2 ^ 64 - 2 ^ j) = x - x mod 2 ^ j.
Proof.
  intros x j Hj Hx.
  assert (Hp : 0 < 2 ^ j) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.div_mod x (2 ^ j) ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound x (2 ^ j) Hp) as Hmb.
  set (q := x / 2 ^ j) in *. set (r := x mod 2 ^ j) in *.
  replace (x - r) with (q * 2 ^ j) by lia. rewrite Hdm.
  replace (2 ^ j * q + r) with (q * 2 ^ j + r) by lia.
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec.
  pose proof (testbit_mask j i ltac:(lia) ltac:(lia) ltac:(lia)) as Hmask.
  rewrite Hmask. destruct (Z.lt_ge_cases i j) as [Hij|Hij].
  - replace (j <=? i) with false by (symmetry; apply Z.leb_gt; lia). rewrite andb_false_r.
    symmetry. apply Z.mul_pow2_bits_low. lia.
  - replace (j <=? i) with true by (symmetry; apply Z.leb_le; lia).
    destruct (Z.lt_ge_cases i 64) as [Hi64|Hi64].
    + replace (i <? 64) with true by (symmetry; apply Z.ltb_lt; lia). rewrite andb_true_r.
      apply testbit_drop_low; lia.
    + replace (i <? 64) with false by (symmetry; apply Z.ltb_ge; lia). rewrite andb_false_r.
      assert (0 <= q) by (subst q; apply Z.div_pos; lia).
      assert (0 <= q * 2 ^ j < 2 ^ 64) by nia.
      destruct (Z.testbit (q * 2 ^ j) i) eqn:Ht; [|reflexivity]. exfalso.
      assert (Hb : forall n a, 0 <= n -> 0 <= a < 2 ^ n -> forall k, n <= k -> Z.testbit a k = false).
      { intros n a Hn Ha k Hk. destruct (Z.testbit a k) eqn:E; [|reflexivity]. exfalso.
        apply Z.testbit_true in E; [|lia].
        assert (Hpk : 2 ^ n <= 2 ^ k) by (apply Z.pow_le_mono_r; lia).
        assert (Hsmall : a / 2 ^ k = 0) by (apply Z.div_small; lia). rewrite Hsmall in E. cbn in E. lia. }
      rewrite (Hb 64 (q * 2 ^ j)) in Ht by lia. discriminate.
Qed.
End ZBits.

Lemma erange_f_sound : forall segs E M kn fuel e rlo rhi,
  know_ok segs E M kn -> erange_f fuel kn e = Some (rlo, rhi) ->
  (rlo <= bv_unsigned (edenot E e) <= rhi)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#I&sp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p%\p%]p%^p%_p%`p%ap%bp'2p'3p'4g00;fS10g01^gO1g01_fg01@lS11g00_dS12g004DS13Q!s%1g004iS14O1O1S15O1S16O1S17O1S18O1S19O1S1:!s|$a@S1;Q11Q12Q16O1O1O1pB1000Q!tK$abO1g0000S1<g01c?Q!s-%`S1=g000OS1>Q1>g01e;S1?f8f7f6f5O4g00DYS1@Q1;g01f]S1AQ!sQ$O2S1BO1S1Cg01g=S1Df4f6f3O3g01hZS1EQ1Bg01i<S1F!sY%f2f1O4S1GO2S1HO3g00MaS1Ig007ZS1Jf3g00d>S1KQ1:g01i\S1Lf9f4O2O2S1MO2Q1JQ1Mf2O2O2!uU%!s+%i203rhipB1120i213rlo!s3$1i221e!s1$2S1Ni234fuelpB0123Q1=!tg%Q1?!uf%f4O4Q1@Q1CQ1Dg001fS1Of5f3O3Q!u$&oGS1P!sG%Q1Of6f4O3!s5$;Q1Bp-0f0g00[AS1Qg00PeS1Ri241on101124000210!s#$S1Si252e0!t[$5S1Tg00ToS1UQ!vZ$Q!vU+3f2O4O2S1Vf0O6Q1Qg01k7S1WQ1IQ1Jf4Q!vP$Q!vK$5!vK%X!vK&Xf3O2O2f0O2i262H0pB2126i271H!tG$7i283Hkn!s3$8!s+$!t`%1!s+$2Q1<Q1N!vI09!y5%!vI2GS1Yf5O1f7!vM-1kVS1Zf8f4O2Q1Cg009=S1[Q1Cf0O2S1\!si'Z!u1%f0O3!vi%!s?,;f7!s?'@!w0+Q1Cf1Q!y{'m5S1]f0O1O2!sE+g00CYS1^!s1$1nPS1_g0200S1`f8O1!{v$L\S1aQ!{-%b!s`-21KS1cQ1Df:f<O2g022iS1d!uv$0Q!{i&=O2O1S1eQ!sw&3g023FS1f!sD$!s=,O3!sX'>!un$Q!tb&23cS1gg024@S1hf1O1Q1h!u;'!xp0g00iBS1if1g005NS1jQ!sW%g00i_S1kO2S1lO2Q1if0Q1lO!yF$Q1bn0!z'&2!z0%mi291pi2:2loi2;2hin200112900012012:12;S1nQ1bi2<1x!zu%<!zu%!sM$!sy01S1o!tz%!x=%p!y>$Cf8!u7425[S1qf0O1Q!s,%!{8%rQ1bg0276S1sQ1Cf!x,,Q1Df=f?f1O3S1t!v`3!sK-@fBf3O3S1u!w,90hES1vg00R_S1wf3!tx%xQ1k!w-4Q1wf4f1O2S1yQ1x!tq%z!wv+7bS1{Q1kQ1y!sa6iQ1y!s{&iQ!t-&!wM8!s41i2=2p0i2>2bli2?2bh!wY&=!wY$112>12?S1|Q1b!wT/!sH%i2@2ali2A2ah!x90112@12A!s[590!v]/!vw=!vl8Q1{f0f!v5$}!uw5f4!vz%~Q1if3!vf$20!vc$21!sf'v!s?'!wB6Q1~!v_&wQ20!v_K!vM823!vM8!vAk>!y#%8?S24f3O!uT,Q1j!}[$3IS25g003fS26Q13Q!#=^%27!vA$28O2S29!zB9jf2Q!sG%:Q29!v^%;!u{4!}X$B1s!}X2B!u[9S2<!xyrg029]S2=!xA$Q25Q27Q26g00WBS2>Q!s%/!ur'?O1S2@O1S2AO1S2BO1S2CO2S2DO2S2EQ1vf0Q!s3%FO2!vr&!y?526!sx$!s-'!v?%G!wI'}!#6:4:<S2HQ2HO4S2IO2S2J!sy4H!st1K!z/?S2LQ!sH01!zC;MQ2K!zCJ!sO4!wc[2L!tZ9N!tZ~!tZ;!w+4g02:;S2Og02;ZS2P!#74$O1S2QO4O2i2C2z!vj1012C!u6$R!z~20!#5V%D1z!#:b2D!~450!~4KQ!~/'!y[32lS2S!}P+TQ2Sf1!s3$!yH%U!t?5!}A30!}A'V!tkd!#6J&1!|=&WQ!tO%!zf2X!~R5!~~<Y!~~n!xe2P!#<C$Q!xS%!xM3!z]%Z!xM8!v^7!tvC=!#>a4>f@f2!#Be8Q2=Q2=Q1gQ1wg00N<S2[f3Q1kO2S2\!~t+2S2]!#5;$g02<7S2^Q2]!s>%_O2Q1{!x~&_O2S2`Q2Sf0!s3&aO2O2Q1gQ2`Q!s3'!v>2[!s`&Q2[!s]&!#;=$!tn'1gQ1iQ1kQ2\O2S2b!#6l&^Q2bO1S2cO2S2dO2Q1vQ2c!u&$9O1S2e!t<71if1!tA&d!sF%if0!tH&!s7$!#<aD1!yX9f!w`:b!s%5i2E1bi2F1mi2G1ni2H3op0i2I2a0i2J2b0i2K2sxi2L1ki2M1in0112E00081112F1012G3012H12I12J!s1D4012K12:12G125!s4&L12M12GQ1p!#55k<US2g!#5,%!{S6!#4z$h!sa5f!#A_%i!{kE!#55$!{E-=f?f0O3S2j!#8Z2i!sb6?S2k!#4/7!x&5i2N1r!sO2N01i2O2op!wX$O000:01!s$5Q!#IF4!#EBR2=!|f$HQ1wf4!s:$>Q1gf1!#Ax$lg02=2S2mf1O1f1!#5Q2nO2S2o!{z%1wf3!sf&2lQ2mf0O1f!#=k3pO2S2q!#@X'Q!#@3$rO2S2s!}m8oQ2q!|;9!#<o7tQ!#Eh~!vgC}!~{$0Q!uB&21!u+A!#7>'uQ!#Gn~!#:s6Q1jf1!wM'[f0Q26Q18O1S2vO2S2wO2S2xO2S2y!uC$!#Ge8!sG$zQ2y!wg8S2{!#;`M|!#5-B!uYR!#GZ$!uY+!uL$}O2g02>PS2~!wo$HQ!u_$30!sQ&sO2S31!zE8S!uf'32!#9{%x!#?{%33!up534!upM35!xBi31Q!tY86!tYN7!wK>!#483!s#%!s0&g02>mS38!#4=e!#4@&f!v|$9!s3&1O2S3:O2S3;!z}&!#Vb$3<!#Qy$!za7!#Vd$3=Q3<!wq%>!}FI3?Q!#A^C!}FA!zqF!u|?3;!z?5Q3=!#R$$2SQ!uk'!#5nC!uH+@!uHf!uE==Q1C!#8L%C!|h'[f!#V[$S3AO2S3B!|a83AO!|^&3A!uF:!#@i9P1d!#@<,012P!#@<o!|-9C!v;d!u~6HQ2gf1Q1iQ3A!#G1+!v+O!v#~!v#:D!v#8!#3%'8!u&&1!s&'!tv$^!v#&<!#3'2!#JZ$0O3S3E!~t;3:!#W`%S!#7y%1j!vK$6O1S3Fg005kS3Gf!vZ&S3HQ27O2S3I!~z6f1!#D7%3J!#3}/2=g02?YS3KQ1YQ1OO1f4O2Q3Kf4!s7$!s%8OO1O1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3R!tT%{Q3If!#9W%vf0Q3HO2S3SO!#`57iQ1k!sH&Tf1O2Q1wQ3T!#Fr&!y011!#J[G3U!z~;i2Q2n!x-%:!sw%1012Q!wr5!wg@!u@$3!#[>7g!{F$!#[G+2S3V!#N-&!s9,W!#IF%!#5#6!uA2X!t4<!y5+3FQ3Gf1!y$%!t5/YQ!t8'S3Z!v-7!t$I2!t$5[!t$-\!vm4!s7$K!ww&1!{w,!#LP5@9S3]!sn%^!t^K0!t^3Q!vo-!tG'000S3_i2R1a!s<$2!#3=&D!#3=$112O12R12E!s1:0!s1+41!#3=,R!s4&!#3=&!#9b0N01!s85!}L37f6!uh%`O3!#vs%8!#vs+?f9!~8%aO2Q1JQ3af7O!#z@$127i2S3Hfr!s3$Sf1!s~$!zf+!#u:&=f9O2Q1p!#u;+!tO%]!y;%!t^39f8!t^%b!t^+:!t^,Af;!t^%c!t^&c!to%!t^%!tW&0!tQ3@f<!|2$!tQ4Q1G!tR7<f;O4O2O3g02AUfEfDfCfBf>f3f2f;f1O9!th&3!th,Df>!th%d!th&d!#}b$g02C@S3e!tE$>!s+$!~5%>f0!vL->f0f!#Rm6DS3fg012VS3g!sR&3gf4!s-%Q3Wg02C]S3hg013<S3ig02DCS3ji2T1yi2U2y'!z0$T0003001012U!s'$!sh+Q3jg02Di!#Q4%3kQ3j!sYDiQ!t9$ENQ3kO1S3l!sX9i2V2x!tO%<!sB,V!s'$f4f4Q3W!sC/00!#TY&!$#4%!v&$!$#'$!}F4Pf4Q2HO2Q2gf3!}'$S3m!#7K$!x<1>f=!yh%nf1O6!xp$>Q3mf=O3Q!w^H1!w^9oQ!wY/6!v<&2HQ3h!v?$!vd:S3p!sQ-jQ!w7>S3q!sQ-i!s%$!w0:S3r!w,:6Q2Hf6!w,^5!w,$S3sQ2g!wy$!#;R&!w,1?f>!w,%tf2!w,,sf?!}+&!sr$6!sr$f@O3Q1P!s:&7!x5%!}g&>Q2gf7!x>&ufA!~d+1!|z,JfD!|z%v!|z&vfBO!$/^,0121!ss,6!ss$!tB-3u!t;$IQ1JQ2Pf9!tN%3vO2S3w!sv&0!sv%0120g01BdS3xQ1LfIfCO2S3yO1!sf'H!te&3yO2S3zO2g00F>S3{Q3z!#Rf&eO2S3|!~l&EoS3}f8Q1iQ3|!#:e-~!sE$FQS40Q1IQ3{f8Q3~O2!u@,!s6%S41f8O3O2!tQ&3~f8!sL+41Q3~O3!#:1$gf9!sh&>g02FkS42f;!ud%!t2+!s6%S4!wk-!s9'!|n$!t6,2Hf;O2S45!t9'4f;!t8'Pf<!x4'g006KS46!up+47Q3{Q2!#DJ%48!vU&!sB%9!sB&3|O2S4:!$4h-S4;!sQ'!s_$<Q1Rg00QAS4=!t'%f1O3pB0000i2W2Ha!wv$WS4>Q!sS$!sd&!t%%?!s{'@pB1!sL$Ap-0!s%+!{U&!s%'g00FZS4Bg00;:S4Cg00HOS4Dg00I;S4E!sI%GfS4!{e$3PO2S4GQ!s?$Q!s:&LO2S4H!s4&1OO2S4IO3S4JO3S4Kg00IdS4!sK$MQ4BQ4CQ4DQ!t%']YS4N!s1%^BS4O!s1&cS4P!yG'4Q!t8'!t&$RO3S4S!tQ1MO2S4TQ!tF%UO3Q!t>%V!t>2Q!s^2!#H0&2S4W!sc&X!sc+Y!sc'!u+3Q!uw3NO2S4Z!sg&[!sg+\!s^'!sp+!t^+\g00:ZS4]Q4C!$2~$!s$/Q10!s>$g00VdS4^!t9$^!v8%JPS4_Q1>f4O2S4`f2g00<FS4aQ1>O1O4S4bf1!sT%Q!sO%5O2S4cf3Q!sJ-dO4g00<dS4e!s:$g00JnS4fg00=fS4g!s;'>QS4hg00?0S4iQ4ig00?PS4jg02GMS4kQ!sQ&Q4hQ!sG$Q4jg00XNS4l!sB:Y2S4m!sB7f7O6S4ng00=BS4o!se:@0S4p!v%%L9S4q!x5$!v&$rg00WgS4sg00@[S4tQ1>!~?&u!ue$AeS4vO7S4wO7Q!tn9Q!ti:8O6S4xQ!td9Q!t_$Q4rQ4sQ!t`&!w;$yO4Q4vO7O7O7Q1aQ4iO1Q4f!sj9!vj8!tuR9O6S4z!tuB!to$!$'Y&2S4{!u,,2>!$-f,4|O2S4}!u:+!tZR:O6S4~!tZB{Q4sg016gS50!xC%_AS51!sB$!x-%7O2S52Q1:O3S53!s<'!#9C'54O3S55!w/O!u<:!tv@ug00KRS56!xN'3!tO+7!tJ&S58!skA57g00A>S59Q53!s[+:!u$zyQ56Q!tk-;!tkCQ56Q!x\+S5<O7S5=!ti,!tRWr!tR2>!tRH{!sV+?O7S5@O8!s$%g00BE!se,jO2S5Ag00Bgf0f2Q1[Q1^g00D9S5B!#>e%^g00E3f0f2O2Q5BO3dg00E_!yY$Hf1O3O4S5Ci2X4__ffpB212Xi2Y8__varmap!s8$Yi2Z5__wit!s5$Zi2[4__x!$GB$[i2\4__x!#Ay$\i2]4__x3!s4$]i2^4__x4!s4$^i2_4__x5!s4$_i2`4__p!sl%`i2a4__p!sl%ai2b4__p!sl%bi2c4__p!sl%c!#=b=!#@z$f!#@E%f0Q2HO3S5DO2Q1If!#F$%f0f3!#@[%!sU%8!s>&3f5!#A:%f9!s9'!#BA+!#AP'3O2S5EQ3{f3Q!#Cq$!#F5%6!$IV$Jf4!#S@$S5F!$Kb&f5O2S5GQ1Jf5f6O2S5HO2S5I!#A;-!s+212[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$cf0!#DS%?O2Q3{f?!#DA%!u,$@O2S5JQ3{f@!#Hh$?f@f5!#H8+QfK!u'%Kf3f4f6f7f<O=i2d7__arith!xj$di2e6__sat2!s6$ei2f!s6%3!s6$fi2g2z1!s2$gi2h2H!s2%!sd%C!$N6$Q1IQ!#HM&!#Fk%WO2O2O2e!sG$7fAf0O6!x]$!s210O!su%6!s0,i2i2Hb!s2$i!sL%!s+$Si2j3fh!s9%ji2k3flo!s3$k!#R]$!#OP'1!#^5$D12D!sF$9!$Hn$!#VP&:f6O2Q1b!$N83!#kU&_Q1`f7O1O1!#hw0cQ1Df9f;O2Q!$MK%e!sP'3Q!$M6-7!$M6&n!#m[4!$K23Q!$J}'7Q1r!t@$!$JR5<f>f1O3S5L!#p$;Df?fAf3O3S5MQ!$H#9!#{hU!t@=5MQ!$Egl5LQ!$CSC!tYA!$?}k!t5AN!t5~!t5-R!#t-D!$>RH5LQ!$=1C5LQ!$;pC!t}A!$;/~f=f?f2O3Q!$72Nn0!$6X~!$6X,!v6AhQ!$5RW<f>f0O3Q!$5&K!sJ2N01!uw$!$4wM!u>At!#3U~!#3U+u!#3Un!$/HK5LQ!$,'C5LQ!$'t]Q!$'o3!u~@!$&-r!t;A!$$yn5LQ!#~3F5LQ!#{Yp2jQ!#wS<!sz$!#wM@2jQ3XQ!#u37!#tFD3_!s7$!#rx~!#rx/!#f=26f5!#oZ$Q1oQ1CQ!$hN+!#@_,9!#@_9;f=!#@_19!#@_39!#@_N!$ic4!tT-;!tT:=f?!tT2;!tT4;!tTU!$jx3!#BJ&<!#BJ=AfC!#BJ$N!#BJ=DfF!#BJ$O!#BJn!t@<5O!#BJnN!#BJE!tY@!#BJl!t5@N!t5~!t5-!#BJlN!#BJEN!#BJE!t}@!#BJ~fBfD!#BJ~!#BJa!v6@!#BJYAfCf0O3S5P!#BM~!#BM3!uA@t!#3X~!#3X+u!#3Xn!#BMLN!#BMEN!#BMq!u~?!#BMs!t;@!#BMoN!#BMHNQ!$?$sBfD!|E%Q!#BX`5Q!#BX~!#BX~1>f;f:O4O2S5R!$$z'<!#_h+Cf=!#_h$S!#`C$5S!$4q$!$6@&l4Hlin!s4$l!$6A8!#Ap,=!#Ap9?fA!#Ap1=!#Ap3=!#]#QO!$6'/f1O2S5T!ur3=f<!#EL&!uo$>!uo,Ef?!uo%U!uo&U!v$%!$7Q,lf0!ua<@!ua:BfD!ua2@!ua4@!uaP!$8f-H!uW3@f?!xK%V!$34<3ff3!t4%!$0^6V!sy3Af@!sy%W!%4b$@Q1>f!$-^$!t/;of5!t/=!t+14f3!$1T6BfA!tC%X!$5[+f4fB!uq&>f5fCO3S5Y!$02$!$4}$!s@%6fDO!$1;5MfG!xN%Z!xN&ZfEO!$1;2!sv2!$?E%!sY-!$0v,!xg&F!xg%^!#o`$f0O2S5[!tY$^!sH&GO1O!#IR%^!s?0I!s?,!yf,f!y\7LfN!y\2J!y\4!s8$O3S5\!y_J!~_05K!uZ&K!$@A%5!#l\$li2m5Htriv!s5$mf1!u90HO1O1S5^Q5B!u=,b!x<3:f!%%s$5_O!$5'$!sK%TQ1UQ5R!%;Q%Q1WQ5]f0O!#lC$!#j`$!%=v$m!tB&5^g00a\S5`O!#j#4!vG$KfM!vG2I!vG4I!|}AQ!tt$5\!s{$!#QL'!t+$MfO!t+2K!t+4!s8$O3!#P`4!sh$OfQ!sh2M!sh4M!sh/!#Ot3!u':3t!x;+@!{[,UfO!x;%!$G6%5a!#5<&b!xL'n3Hl!$G9$n!#7v8!u-$QfS!u-2O!u-4O!vv'!#72,!#?9,1Q1m!#FW2:12;Q5W!u1+B!u1,WfQ!tx%!$Ga%5cfA!#76'l!u#&0!ty6TfV!ty2R!ty4R!ty&!#6J-!#7s$gQ1hf2!%=W$!$Ig6Q1if2Q!%=M$!sM$kO2S5dO2!$wu$5d!$Z2;!{y1DfC!{y%e!{y&>Q1h!$f$$!#9U1gf0!sA&!t[84Q1jf!$_+%5f!tV%3Q5f!tVJFfE!tV%gO!#{/$Df0Q2S!$|g&5hg02H1S5i!tO$6!vK35h!v#&!tj83Q1j!sI$!sq$j!tk%2Q5j!tkJEfD!tk%k!vCDQ2Sf5!t7&lf0!t]85!t]$l!sL&m!t]%4Q5m!t]JGfF!t]%n!vJ-5hQ!v;;2Sf4!t;&oQ5h!x,<Q5o!sM&p!x-+p!tb;5gO3!w@$lQ5oO2Q1^Q!#9f+!tB$6!ss&qQ5l!%H=&^!sH08!sH&rQ2Sf7!s3&s!%Hi0!#:&&!u$49Q1jQ2Sf!%;:&!sc$t!u/%8Q5tO2S5u!vF%v!vqDKfJ!sQ%w!~b+L!~b,af[!~b%xO!~b%x!#~^&y!#4m&o2Hc!s2$o!#:8+gQ5sQ5qO2S5z!#:7/!uB48!wD$r!u;&{!u;%7Q5{!$JR8JfI!t|%|!#B<>!sS&9g02IPS5}!vN&:!vN/~!{&&>Q!sF+;!sF-60O1S61f:Q26g02ImS62!$RO%63O1S64g02JNS65!s<'!$MH$!$Rb71>Q!sq$65f0f1O2S67Q4PQ!so%8!s^9n!#9W&!$N[/!#C[;5vQ5w!#DM+Q5ufJ!#DN>!vA&;Q6!u}4<!u}/9O1S6:f<Q64Q!uYC!sM$7Q!uHj!yB5:Q5~O2S6;!{k%5~!y:9LfK!y:$6<!$Tm,6;fL!zE&!sr$;Q60O2fM!#5,+if<Q69O!$Pf,!s9$!v2%!$r3$S6!s-%O2S6>fNO!#Fc5ef_!sF%?!|?%6?!#>?$!%YR&p3l!$,W%p!t[09!t[06!ui%IQ1JQ1if>!tT&>!tT&@!tT&Q!t4-0O2O2i2q3l!$-l%q!vW'I!}L&2l!}A,!%\-$3!$LQ%6A!s;&!#G2+^Q1g!sJ$2S6B!s^$S6C!%^D%6C!sU&3f2!sj'g02Jo!{q%!$XM%!#3z$12!s-%!xD%F!s+$GS6D!yJ'ApB1!s>$1!s>$Ef0Q6@Q6=f6!wt+!s6$O3g02KOffQ1DfbfdO2!%Y=,!#3b$Dfefgf2!#?;%fef3f2f1faf0O!$8z$W!s+$;!s+$:!s+$R!#@4/`O1O3S6F!#@7/!s;&Gf?f>f=O8!xa&?Q1wQ6Fg02M9S6HffQ6!#LL$6I!wY&I!$`n$g02NXfgfa!s1$P?g02Q]S6JfgQ1`faO1!s>$S<S6K!sL%!s6$TY!uR->Q6JfiQ1`fc!#=}$wQ6KfifcO2!#?a$3|O2S6LO2O3i2r1q!uR$r!yV,B!yV&B!~8/MO2!zu,!ss$O2S6N!u4&NQ1ifAQ6MO2O2O2!#Cn%!t['kQ1`fe!t[-kfeO2Q!tQ%Q1`ffO1g02U!%>e'e!yk'_f0O1Q!#J]-cQ1DfkfmO!#Da+f!#D\-f!#FR%!~C1HfG!~C%O!}<+IQ1w!si,2O3Q6Hfp!sn,2!$<q$S6P!uZ&PfH!|T$!}>&!sc-3!sc%q!sc,!$>&&!ue%qf!vf$jf6!wB&Q!#Wy+Q1ifK!w7&K!w7/R!w7/rfl!t[%!#[+%6SQ1ifJQ6R!w7%i2s2Hq!{}$s!s+$!%eg$!#[>$m!wU&!vt,!v7'e!$v3%!w%6nfp!w%-!sW,!%go$6T!w9-Q6T!w:$!#>R0w!sc63f2O4S6U!vN%s!sh-U!w4'V!uW&V!#>x$!w45!st,4f3O4S6W!st%t!st-W!wE0tfn!wE%9!$Aq%O3Q!$_U$ufoO2S6X!$_U46XO2S6YO2Q3{Q6Y!$BR'!wW'vfp!t~%ZQ1>Q2SfP!sI$!$Mc$QeS6[fQQ3|Q1[!tb$!s]'xfr!s]%\!uQ'f1Q6\O3S6]eQ6]!sV&2SfR!yA&^!sO/^O3S6_eQ6_g00OCS6`!sN&!u2%fRO2Q4?!u?&2SfT!sk&a!%kz0Q47Q4;Q4>Q4AQ6`fV!sM&b!sm&VO2S6c!sp0X!sI&d!sp1S6eQ6[fW!sD$g00RFS6f!wz&3|!$G0$6gO1S6h!u<&X!x:$jQ3|Q6d!%HG$!t&'iO!#8n,02ES6j!sB$Q1[Q3gQ3iO2S6kQ4:eS6l!|N+2HQ6i!wn&i!wn+Ug00UKS6mf!x&%S6neQ6nQ6[!s7+oQ!tc+Z!tc,2SfZ!sG&p!tm%!s5'q!tm,S6rQ6j!s@$Q6lO3S6s!t\-q!t\&q!t\&S6tQ1UQ6mf[!sq&ueS6vQ6uQ!$\x%!$\h&!$[r&Q!$[f+YVS6w!$OkT53Q4sQ4u!$TP&6S6xQ5AQ5!$G4$X!$My$!$Mp$Q6gQ1Q!uP'yf!%ng$dQ6heS6zi2t2H4!s9$ti2u2H!$HB$ui2v2H!#[A$v!$H<,6!#[S&21!$H#%fi2w!$H|$!sl%wi2x!s6%5!s6$xi2y6heq_p!$H'$yi2z5heq_!s}%z!#?j'Q!wl0Q!xZ'2[!s2+O3S6{Q!}2:yfs!wT%|!|a+2Q6|O3S6}eQ6}!}2,S!wm&~!sO/~O3S70eQ70Q6`!sI&!|>&SO2S71!|>0U!si%72!}0=g00P4S73!|L&S74!su&WO2S75!su-!zr'!}2276Q6`!|L'77!sd&XO2S78!sd,6p!s]39Q6oQ6rQ6sQ6tQ!zG%6[!z['7:!{~,\!w80\!sG&;!w;%!s5'<!{~-7=Q6j!s@$!{~%7!$on'HQ7<O2S7?Q3{Q7<!|%'7@!|%&]!st&AeS7BQ7AQ6z!z2%!z+%!y~G!yt%!yj'{!yz%!sN%{!yp%!yg+6{Q6j!x3$!y<3zft!tg%C!xk+3Q7CO3S7DeQ7D!sV&6a!sE-6aO3S7EeQ7EQ73!#6t%!wU&T!#79/[!#6j%!y+26`!yG&!s[&UO2S7F!yg0!y;'G!#7q=73!#53&7H!sp&YO2S7I!tP0!xV'J!y-3KQ6`!#5D&7L!sg&ZO2S7M!sg,7;!s]3NQ7:Q7=Q7>Q7@Q!x'&[!x?&!yb,^!yb0^!u}&Q2[!s2&S7O!y_,Q6j!s=$Q!#8707OO2S7P!yY$O!sh'!yV%_!sk&QeQ7Q!#6VB!$bUBQ!$ac/7R!#68;4:!#6+&S7SQ4:eS7T!s6$!zuG!zo0!ze%i2|!zu%!sH%|i2}!s6%8!s6$}!s+$!{,,!v7+2[!#4c&7U!#9t$7U!|q+V!{R;{fu!sH%W!{3+4Q7WO3S7XeQ7X!sV&72!sE/2O3S7YeQ7YQ73!zu'!zk0!#>N&!{K3bQ6e!zn3!z,%Q!yx%7?!{|3[!{|/[O2S7Z!{|0!#3<&[!t:3!#4M&!z>,]!z>,7[!z7%!sd'\!z71]!z76\!vt&\!z41!zy']eQ7]Q6!{2,^!tG,_!{_0!zf'!%bS%!s5'`!#6C-aQ6j!s@$!#6C%b!tW-`!tW&`!xM+c!tZ&!s8%S7deS7eQ7dQ!zIa!z?%!z587Vg00b<S7f!#5a$!yk$!ub$U!ub+f0!uW%!zE'!#eX'2f4fF!#xq'T!sW,4O2S7gQ2[!#6?%!#M:$!zp1}fw!uk%h!zQ+6Q7hO3S7ieQ7i!zp'G!sE/GO3S7jeQ7jQ74Q76Q77Q79!zH3\!z%/\O2S7k!zR$P!zR3]!sO/]O2S7l!#5u,_!zH27^Q7aQ7bQ7cQ!w]%6[!wq+m!y<,a!y<0a!sG&n!vc%!s5'o!y</pQ6j!s@$!y<&q!y<-o!y<&o!y<+r!y<&b!sq&seS7tQ7s!$iF5!s%5!$|w2!#N@$!%Fr03RO1S7uO1S7vO1S7wO1S7xO1O2!s\07x!s7,!$}f'N!s+$QQ4ZO3S7y!s='H!sF1O!s+$PQ!&<^3!s%~!s%f9!&=j$!s$OS7z!sKE!s$CS7{!wD%WO3g00\GS7|!%+'%0S7}Q!$ww$!sK%S7~!%%~$80O!%%H-4LO2S81!xo97wO2S82!x34!sC%vO2S8!sj$!sE$!tJ$Q7~!%'C&QO2S84!sE+4R!s/'Z!s/'TQ!t[85!t[&!s/,1!s/4!sJ8!%'{@Q!%'v,!%'N/8O2S86f4!%'N+f2!sG0:O2S87f6!sG,O4f1!sp69O2S88f5!sp-3!sG0;O2f7!%+^,89O4O4!#@C+!$|HnQ!$|C'2>Q4|!xs$8:!#A%&8!$zVA8:!#AY/!$|;E!s=96x!s_,!%%tE?O2S8<Q4sg00Z:S8=!{6%M>S8>Q!#RT%{O3Q8:O!ti+8!%$$xQ!%#{-!v^'?!v^+@!%&~:=O6S8A!vO~!vO&yQ4sQ!v?$Q!v:,!%,D'5!t~%BO3Q8?!vJOf!vJ\!%0d&S8C!t4D!suE!#Hl+8D!v0J!s^$8B!s^+EO8!ug~Q8<!t8+F!t4C!u:Q!%'1+8G!u:H!%++A4s!v5,!|;~!|;%6O2S8H!u7+I!#3nAH!#3nR!st@!{u$4}!}o,!&;%'O2S8JO3S8K!|F-H!|I&4rQ5!#8}$!vC~y!yK$K!t1'!u?AK!yx0!v5b!xq%!yl+!zIJrQ4s!%3++O8S8L!%2Q&!s$/!#SA:pB012[!s+$\!s+$]!s+$^!s+$_i2~4__x!%&`$~i304__x7pB0130i314__x8!s4$1i324__x9!s4$2i335__x10!s5$3i34!s5$1!s5$!%1A$`!#FpG!#Gq&!#=t$MQ3{f:!#Oa&6y!#I&%8Q1wQ7gf!#^@,Q1IQ45f=!sM/7!#LR+<O2f=!sT/!t2$7O2S8N!#Jc'f>O2S8O!#Je/4!#aF+!#?-$!#K]0!t7&f>!#Qk$8OQ3{f>!u#'!sD$Q1wf<!$jf$wf?Q1jf8!#J%$8!#t<,f<Q1wf=!tP%R!#LT$8R!$?&$!t3&;f<O3S8SQ8S!tQ/!s+\!%39B~pB113!sP$31!s+$2!s+$3!s+$4!sJ$`f0Q3{Q2[fe!uJ&!#_j%2[fd!s8&UQ8TQ2S!sH&fEfdQ6Hp+01MfKO2fLfeQ2S!sT&fDfQf2f3f5f6f7f;f=fFfGfHfVOG!z}$d!v'&PfCO3!#b]$!#Smq!t/&Bf5O3Q7fQ!$Lb/!x1%!u5%@!#~w$Q1wf8!#|A'!#yP&YQ8QO2!%ch$Jf9Q1ifX!s9$!#Z<%12s!#~<&!s~'>Q6Hf~!$Rj$Q1wf7Q!#zM&!#T9/!tI%yO2O2S8V!y4+8Q8VO3S8WeQ8W!#jp+!#bu%8X!sO/XO3S8YeQ8YQ7HQ7KQ7LQ7N!#TF2^!#Su-^O2S8!#[I-!#SR&!#e#4_!s^/_O2S8[!#TU,n!#TU2mQ7pQ7qQ7rQ7tQ7sQ6[!#S2%!#TR+c!#TR/c!|m'2[!s2&S8!#\81c!#\848\O2S8]Q3{Q8!#\;1!zh'^eQ8^!#4B5!#NC2TQ4JO3S8_!#M0%`!sH4!#NQ'TO3Q4!w6$a!sS&b!#M#+S8c!#Lv:`f2Q4c!#L>-!#Kc$f3!#Ky%6O2S8d!#KmG!#=0D8JQ8<O3S8e!#<s+4{!#F>&7Q53O3S8f!#<v~!%F|%8e!#<vHe!#FY/!t`/!tIV50!tO&8fO3!#Co/!u%B{Q56!sd'yQ!v?-O7!#<q\!#<i$Q!#;a5!#30&!%DO$8gQ1wf2!&8J$3!#`F'I!$:H%w!%Dj%8h!#9D%h!&m'$!#4R+!sa$!%El$S8iO2!%Eg'Q1if5Q8iO!&mK3!#9,Ff0!#5w%OfMO2fNfffGfFfgf?fJO!#jm$d!tS,fQ1jfE!tS&jO2fF!tS%FQ1ifeQ8jO!%Cq,!#89q!w0$sfCf0f9O!sd%7i352D2pB2135i362B!s2%6i372B1!s2$7!sD'82D!s8%8i392!#|4$39i3:1!tk$3:!u],O!$30%O!$30,8kO2Q6!$^1%6ZQ1ifNQ8k!ug&i3;2H!ua$3;!sn,N!sn&N!sn/lO2Q6Y!sn&YQ1ifMQ8l!vW+0!#9c&!$>o$!&nu$mi3<2t!s>$3<i3=1c!s1$=!$=r$i3>1l!$VB'1!$n4$D13>fNfDf6f1O4!th$>!t+-r!%GP,0!$p}$2!$D8%p!we,i!s+$o!s8%fN!%H|,N!%I05!s0-!s@$!$]<$o!{q$^Q5z!$5U/bQ5|O!$^54w!$^5-y!$^57o!$zC%1!$mP$!%R_$!tw-E!s+$l!s+'!s^+ni3?3hi!#Fd$?i3@3lo!s3%@!%JUNcQ1DfNfPO!$YD0L!$YD3L!$[?&!%J~,bQ3n!ul53t!ul/b!ul8n!$Hb&1!$pd&!up/n!s+$4!sV-m!vD47!sR&m!vD%fD!x1-D!%NG@!s@%!t+-!$@\$p!vVO!$m+,:O!$m+8<f>!vt2:!vt4:O!$ogO!wB-=Q1Cf;!%2L=@fBf1O3S8m!%2L=CfEf3O3S8n!%2Lm!t@=8n!%2Lm8m!%2LD!tYA!%2Lk!t5AN!t5~!t5-!%2Lk8m!%2LD8m!%2LD!t}A!%2L~fAfC!%2L~!%2L`!v6A!%2LY@fB!%Mp~!%Mp6!u>At!#3U~!#3U+u!#3Un!%2IK8m!%2ID8m!%2Ip!u~@!%2Ir!t;A!%2In8m!%2IG8m!%2Iq5P!%2>aP!%2>~!%2>_!$z|$1=f>!#A'$!$\u$!'7y,F!&>>$!'7y,fBfD!'7o'!#O0%!&>H,G!'=+%8o!#O8%of!#N_8!s+%1!s+$RQ1!&ib$!tQ7G!tS%!tQ+8n!tI:H!tI'p!tI&p!tIK@!tI:H!tK%!tI+5O!tI:I!tI'q!tI&q!tIJ!#C'/0!#C'=EfG!#C'$r!#C'=HfJ!#C'$s!#C'n!t@<8s!#C'nr!#C'E!tY@!#C'l!t5@N!t5~!t5-!#C'lr!#C'Er!#C'E!t}@!#C'~fFfH!#C'~!#C'a!v6@!#C'YEfG!#C'~!#C'7!u>@t!#3U~!#3U+u!#3Un!#C'Lr!#C'Er!#C'q!u~?!#C's!t;@!#C'or!#C'Hr!%NNtFfHf0O3S8t!#C6`8t!#C6~!#C6`!%=/8G!&f`$S8u!#?e%u!#}'$pB1127f?!xe$!#?O$rQ!%IC@!w$$>!s+$^Q3g!s5&3gf2!&U0AQ5B!s%$`n!vT'!&Ss%Q1vf2g02VKS8vO2!sH%!sA%20000f2g00fiS8w!sM$WfS8x!&eg3!wQ$!%&w3!%5Y4q!'S5$!s,$O4O2Q!%K--!s>&!%K3@!uw<3!uw_3Q!ur93Q8wf3Q!uh`2!uh%2!uh'!%LS,!s>&!%LX+Q1qf3O1fCO!%,B'qf4!%;I+!s6$5O1!%Ld4g00dhS8yQ1:f6!z+%z!z+&z!%Lj5!ss+4!t<35!t<&!#mD$qf6O1Q!sq-0O2S8{O!%M,&!$U\$2[f5!#q5%|!sc+f0!s^%!sT+D!sT/!#n4$}!t9,2[!${h&8~!%=i$!sh$~!u1%!se$!$#C17!#}x$!$0K,Q2[!$x6%S90O2S91!$#?0[!$/]%!#~T+9!#~T/!$xr&Q90!#~J09!#~J-91Q3{Q90!#~?0!$3$$S92eQ92Q1>!$be4_Q1>f1O2S93!#|^+!#{+[4r!$<6&94Q94O7!#xx@!w]-!x2$95Q95!#41%[!'?0$!$k^$S96!#j~%d!w`,;!sA&7Q97O2S98Q98!#vO&!#v=A!sk&8|Q8}!y\&}Q8!vX$e!#5y%!zt%5O2O2g01LFS99f5!%BB$!zN$g02YB!s8%!#m5N!uf&A!t40!#70$9:!tY%9:f@!tX&!sR01LfHg02Z`S9;!&s6&S9<!s[&<!s[&!tI%!z[%!#mj$<!#sN,V!#p`/CQ1S!#3%$S9=Q1U!#5P'QQ!'g7'!%M#%g02\;S9>fI!#Q\$S9!%6y%9?!%M+$!#q@'!uY39>fH!uX'@!sZ&@!uX@]RS9A!uX,B!s[&B!uX5G!uX%sQ1=!#Rw,!#Ri5GfIf1O3S9C!#Ri=JfLf3O3S9D!#Rim!t@=9D!#Rim9C!#RiD!tYA!#Rik!t5AN!t5~!t5-!#Rik9C!#RiD9C!#RiD!t}A!#Ri~fHfJ!#Ri~!#Ri`!v6A!#RiYGfI!#Ri~01Q5e!%6r'Lf2O2S9EO1S9!&Qa%Q!%6u'9EO2S9G!$it$9G!#=5%S9H!sc&M!sc%IO1S9J!sc4IO2S9K!sc&K!sc+LQ1s!#5C/!x^1KfMf5O3S9M!#5C=NfPf7O3S9!%vu3!$#d$vQ1x!#?~$!'nt&Q1{Q3|!'no=!sT%i!s_'O!'1vK!'LL09O!#5kk!uw<!ul;}Q!'mu'!'ml:!u\%wQ20!u\aP!u\~!s1%Q24f7O!'L|,2!#Dz$Q!'lq5S9Q!t55B!w<u!#9]m!t5@N!t5~!t5-!#9]l!x3C!'g<M!t9dX!xy~!xy-!#;;q4!s7-DfLfNf6O3S9R!~H8!'f%,Q2[!$Ct&9S!&m%,9T!'dK+9T!s9%UO!'ew+9UO2S9VQ2Sf0!s3&W!#N:$gQ9VQ!s3'!#3J02[!s`&Q2[!s]&!#3H$!td'!'ew$3|Q9SO2S9X!tR-XO1S9YO2S9ZO2Q1vQ9YQ!'eoB9Z!sF%!'eo'!s7%!#4dB1!'B:99[Q!#?%~!#?%Y!y|@!#?%YKfMf4!#?%~Q!%Ti0!#M{%^mS9\f1Q1LfPf6O2S9]!s2%5O2S9^O3O2S9_!#M$%_!%To$!#`A%5!#>Q&!u<-JfLf4O3S9`!#>I=MfO!|9%aQ!#<jc5n!$[d&Q2[Q1w!#O@+O!u9%bO2S9c!s=/4O2S9dO2S9eO2!#<M%!#Un&I!#Yl'!ua'012DS9f!xc$!%{e,9Rf0O3S9g!uP'!$#a&NfPf8!%zj$S9h!vA2f1!v5>RfTf;O3S9i!v5e6<!xZ+M!v73Tf:O2S9jO2S9k!s=/9O2S9lO2S9m!v7&S9n!xi&nfL!#D:$!+?B$7i3A3He!$bm$A!%|58DfPfRf:O3S9pQ1pO3S9q!sB'!u{-1!u{0SfUf<O3S9r!u{Q!%]D0NfMO!xU$s!u}+O!u}3Vf<O2S9tO2S9u!s=/;O2S9vO2S9w!u}+!%qE%9xfN!{h,!us&!%}%1!u:%=O3S9yQ3JO3S9z!|86TfV!sK%{!#G6;w!+3[%9|!zd&!#DM2f5!#_1$}Q9|!#7|,!#G^$9}!#7N6Q9}!#G^'!s~&!#E$Y!wc8!wO3QfPO4S9~O2S:0O3Q1DfUfWf>O3S:1!|_01DfVfXf?O3S:2!|L$:!&+}1DfXfZfA!|j&:4!|jD!vg-9!vg$:5!vg;:!vg$:6Q:5!vg4:6!vg8:6!vg+!s~&!vg~fVfU!{8$:7!{8+W!{83^fDO2S:8O2S:9!s=/CO2S::O2S:;!{8':!#`V%:<fV!~7$:=!~7'B3He!$mx$B!~7;Zf\fCO3S:>!~7%:?!~79!wH-:!wH%@!wH;;!wH%AQ:@!wH5A!wH9A!uB&B!s4$@!wKa!w61XfW!w6%C!w6+Y!w63`fFO2S:!w;$E!s=/EO2S:!sB$G!w6+H!w6&HfX!#3H1B!#3H4]f_fFO3S:I!#3H$:J!sB'!vp'!ur&!vg6<f!x=$KQ:A!vg5K!vg9!#UA$Q:B!v\F!vH3[fZ!vH%LO3fPfIf=f<fZf;O5S:M!vY&=!v<,cfIO2S:NO2S:O!v2&Of<!zB%P!sg$4f3f[f2O5S:Q!sg&!+OM,dfI!sS%!$wD%:R!+OM$S:S!z%&>!'b>$!v=$!&+Z-!sC$?f5!sC&!&+V1!sD$Af7O2S:T!sG-!w>,!&+K5wfCf9O2S:UQ1wfBf!}2$V!v-%W!wA1UO2S:X!wD7U!#3O+!%go%:Y!wOVbfa!tG%Z!zq+c!zq3jfPO2S:[O2S:\!s=/OO2S:]O2S:^!zq+!#C}%:_fb!zq,i3C2C!#>6$C!&,W+!v[$@f6!sb+`!&,]=:VQ:T!ty%a!u;3af`!s@%b!&,GECf9!s0&:fD!&%hD!sL%!&%gi2Q:WQ:Z!#}P,:Vfa!&+1EEf!#R]$>f<fF!u'F!sL$!u'l!{#5Df:O2S:cQ:U!z3%!wW1cfb!wW%d!#}I,:cfc!#}E+wfEf;O2S:efdO3S:f!#|7&wfFf<O2S:g!s5$!sa%gfeO3S:h!za&1!za3nfTO2S:iO2S:j!s=/SO2S:kO2S:l!y}+m!za&mffO2S:n!#}x1!tY+!tP&IQ1JQ1wf!%,8$:oQ!sg-!&Ko-!#Jo$!td/m!tM%pO2S:q!s=/RO2S:rO2S:sO2S:t!t6,:o!#}Y+1wfGf=O2S:uO!#}b8!wV&!s%-!$zj2Z!${4$:v!$z_$:w!${V6XO3S:x!sH&y!${%,:zO3S:{!${+<8dO4S:|f1Q4!s0$}!%G]v!'@y%yO4S:~!#}P$;0!%7~GJ!#~$&;1O7S;2!${A|!%>\+;3!$ynF!'Dk+;4O7S;5!${J_!$~3%rQ57O3S;6!us$!$~G&4yO3S;7!${[G;7!%;V/!${P$S;!${S_S;9Q!zg5!~#&f3O2S;:Q1Jf3f5O2S;;O2S;<Q;<!}0,2!sL%=Q8g!}0%!$|+$6f7O2S;>O!${-US;?f0f?!#W{&Q1LfpfUO2S;@O2S;!#~',pfVO2S;BO2S;Cf@fJf;f<!${Q&!$'<-Q2[Q:tQ3|O2g0194S;D!s6%!}i/!'Eh;!}M6!%Z,'XO3S;E!%T:&;F!sS4RQ!'Y@+;G!%S{-S;H!}t3bf!$/y&!vt$IO4S;J!}nZ58!%N0:6O6S;KO7S;L!%F\}rO4S;M!|W&NQ4nO7S;O!t?[xQ;0O7S;P!sg[zQ;3O7S;Q!sgBg02_US;R!sB6!uk5g02`9S;S!}Y-!%Hk,g00Z]S;T!sq5;SO5S;UO6!#3a_!w/%;6!#4]'V!#3HA6!%JZ1!%Eka`!s+$!'fC$b!s+$!'O<=!#z8%f1O2S;Wf4O2S;XQ1IQ;Wf6O2S;Y!'O'$!#3k$ZQ1If:!s3&!#Ig,;!%CI$!#Ec%!#{4&8hO2S;\Q3{Q8h!#PD$!#3|2!s+5!#46<!'NR:fJQ;C!#>@$@Q;AO2S;]Q3{Q;C!tc%3{Q;!#Qy%;^f?fIQ;AQ;CfRfSf;f<f8O=!#4I4O3O6fe!$7[,e!$}vJ3!&D5$^Q:`!%'5/!#Kk-V!#P-4:YQ1iQ!#M%%!#K]7Q:bO3Q:X!#N+0!sw%c!#M~3!s>%g!&SBHQ:u!v?&_!s4$g!s4&!#JC$;a!tZ5!#F=1ffe!sQ%!+#T+g!#C|$:nO2S;c!#LD&D2C!#XC$D!#LD+!ty%eO2S;d!#L>=;`!tj$e!v@-!tS1efd!tS%e!#LCD!sY&Gf!$ez%f>fH!#JDE!sL$!#JDRS;fQ5}Q3|O1S;g!uD'gQ:o!&PME!sN&!#K`c!+|Z&;aQ;b!#Me,;`fe!#MeD!uu&I!$Og%>f@fJ!vMF!sL$!vMUhQ!vE/1wfJf@O2S;i!vNI;i!vNn!|:6!%t[$S;jQ;_!zF7gff!zF%k!#O2,;jfg!#O2+iQ1wfIf?O2S;l!su$fhO3S;m!&S}'Q;!&={$S;n!s7$!sk%nfi!|o+!#O93rfXO2S;oO2S;p!s=/WO2S;qO2S;r!#O9&;s!#DF$;sfjO!$N02!tU+!tJ&!#E+$!u&$LfBO2S;!#C;$S;uQ!so-!#OA5i!to0qfWO2O2S;v!s:/!#dG$;wO2S;!$3b&!tC';u!#OC,!tO$KfAO2S;!$3]$!#OKK!#NP,!#N0D!#LdD!#KCa!%G%$;6Q53!%Gg$!s7&!%JX%;z!#K@Hz!sa,8K!%a0$!%Gu}!#K$/iQ;=!wq&iQ8!#8}&{!xy&{!sG$>!wi-!#K1Pf0fCfM!y:,tfYO2S;!t2$}!s=/ZO2S;~O2S<0fDfNf?f@!#K-:!yq&g02`YQ;x!#K$M;G!s/'F!#U?,<!s'$2!#U?8!%Q3%2Q4`!%QJ,;I!%wD-S<3O4S<!%v5Z;KQ5:O7S<5!#HIZn!#TTD!&8l-<6O7S<!%R&w8JQ!'r$/<8Q4xO7S<9!#Lww}!$W:0<:Q4z!%TSD!#KBIQ!#K='53!#Up/Q!#Jwc!sw%!#Jw'!#JtF!#Wy$53!~|5!#K#~!#K#/f4Q3{!%Sy%S<;O2S<<!'s7$!s3%=!#:m%5f3O2S<!&$W$<?Q1IQ<>f:O2!#DU/;>!#K,03|Q8h!#I[$8hQ1wQ3|!#3}:!#K2fQ<0!''O$JQ;}fCO2S<@!#L\%<0O2S<A!s4&;}O2S<BfDfNQ;}Q<0fVfWf?f@!#K592O6fi!#K%,i!#K5KD!v>&;d!%OD1;eO3S<C!$Zw+!$Zk$!#D+$S<D!$Zn%;c!$ZB+!s}/n0!%OJ83D!sR$E!sR-C!sR44!sR&!yq%Ei3E4IHe!s:%Ei3F4IHe!%UV$F!sn-B!s2$?!s+$>!%LHNDfWfYf@O3S<EQ1bO3S<F!v#,!#B}1Uf!#o|$<GO3S<H!v>3:7!v>%I!v>&:=!v>8B!#D`&!%Ot63B!sV$4!sV-A!s2$!s+%!%RLO!$7/$7O!%Q}$S<!#zB'bQ5wO3S<K!u836<!u8%L!u8&9o!u88A!u8@A!u8%!#<\%9\g02b?S<MQ9bQ9dO3O2g02bk!s5&2!zk'!tk'!$<Y'!$9X;9aQ!$L[c!$9M1iQ9cQ!$8}+!$8]-!$8P'!$8;M9i!tpe!$803iQ9kQ!$7`+<!&mp%<N!$7`%<O!#S1$p!$7Y6!$7@B9r!u$P!$6v3iQ9uQ!$6N+<!&m%%<P!$6N=!$654!$6&:{f0f5O2S<Q!#Ml4f5f0O2S<RQ1i!+ny%<S!}]%T!sf'v!s?'U!#v^4Q<!&gG&wQ<!&P1$O!$2Fn:0O3Q!$5b'!$5J'!$55K{f0f:O2S<V!ur6!$1'$<WQ1if9!uY%X!ur%Y!ur,!s?&Z!ur7W!ur,X!urv!$4{2iQ:9Q!$4S+<[!y=&[!#O2%<\!y@-!$4L2!$43@{f0f;O2S<]!vF6;!vF%^!vR%!v,$_!vF%`!vF,!s?&a!vF7^!vF,_!vF`!$3v3iQ:EQ!$3N+<b!v1&b!$3N=!$352{f1f<O2S<c!ur6<!uM%d!u~%!w+$!#_Y$<f!ur,!s?&g!ur7d!ur,e!urKQ:LO3Q:MQ:PQ:QQ:SQ1{f4f?O2S<h!#bf1f5f@O2S<i!#bg2f7fBO2S<j!'7+GC!#D-$kQ1ifBf9O2S<l!u^%m!u^,!s?&n!u^7k!u^,l!u^M!$1C2iQ:\Q!$0s+<!%Jb%<o!$0s-p!$0m1{f6fAO2S<p!'7D@Bf7O2S<qQ1ifA!uf%r!tt$:bO3S<s!$0`DQ5}f:O!'3j+f;O1!$0jF!sQ-!$-jk<m!$0o%S<t!ui$>Q<lfaO3S<u!$0uD!u@8F!u@M!$1+~ifD!z#%v!zX%:!yc&!$0s$S<w!ue'vfcO3S<x!s6&1ifEf:O2fdO3S<y!'5a+F!#52$z!s5$!sQ'Ff=O2S<{feO3S<|!#`l/iQ:jQ!$0W+<!%#}%<}ffO2S<~!#`G1!tM-<O2S=0!tP$=1!tP&<{!sE$!#Za%fH!tG$=2Q!s}-!#`R7:qQ:sO2S=3!sf,=2!#`$-fGf>O2S=4O!$0EP!&+:5Z!#}T$=5!#}3$=6!#}3/=7!#`WM!#W2\!&%a'Q5;O7S=8!#aH~!#aH'!$,e&=9!#`h+!$,e&=:!#UMG=:!sa-}Q8JO3S=;!#aNkS=<!x:61IQ<>!$,g$!%&{$==!#ab-!$,d%=!zX$!&&k$=!%+U%=?Q1i!$,m%=@!#abVS=Af0f@!#w|'?!$,E@=!$fQ$Q;D!s1%!#a>G!#`u,!$'~D!$'DD!#_'\xQ5?!&He~!#^S+=B!#^Sx!$72%yO4S=C!#^V+S=D!$&Re=9!u5+E!|5B9!$&R~!$&R@;XQ<=!+R9%Jf3f4O2S=FO!+Q_+!|;$G!#^9/!|1%!$&>11i!&3z%=H!#^@$=!+k'$!#^8x;CfIO2Q;]!#]x&CO2Q;^fJf?!$&/~!$&/,<p!$&/5v!#Ax%=I!#D;6q!#D;+r!#D;<!$&8$<n!#FP0v!#>0$f0O3S=J!#FP,v!#<M$!$Q-F!#;a$<!$RF'wQ<{!#=a$=!'Md$=L!t\5!$%{/<}O2Q<~O2S=M!#EL,!$%u,vfDf;O2S=N!#EL>wQ<z!tS+=!%$3,!$%dNQ5}f>!#C3-?O1!$%nF!sQ-!#C3RQ3!%H5$>!s/$ifHf?O2S=O!tCF3|Q=O!#~Im=L!$%q0=K!$%qN!vZ8J!vZMJ!vZeJ!vZ%P!vZJP!$%}}wQ=!#FR%=Q!s4$4!zP-!$%n-=Q!$%n-!|_$I!#EB$!#[7$fhO!%O8'wQ=!'E5'!sX0JfAO2S=!'+i%=T!$%|3iQ;pQ;rO2S=!':0%=!'H/%=V!$%W5!t\1@!$]@&!tY,=T!sG$!#A7$!sM$LfA!#I<&=WQ!t+-!$R/8iQ;vQ;wO2S=X!uI,!#HH$W!$Qg-Q1ifKfB!t&&!#HMK!#GnO!#F}~!#HC$=Q!#='%!$%G%!s7&:!$%G$=Y!#FzHY!sa-;!$%G~!va%!#Fc-wQ=>!#6]+?!xW&!&EC%=Z!s<$@!wi-1!$%GRDfM!#sO%C!$$w@!yF&g02dMQ=X!#F_G!$Ky,!$#wD!$#XD!$J-D!#}p\z!$$DD!$UB-=[!#FCv}Q59!$X:,=\!#FC%]!{l_g02!,>O$53O2!#FM/!#FJF!'L1+!#FJ~!#FJ2<<Q;YQ<?Q!$ID,!#F&4;gQ!#Ey,2H!#EyyfNQ<0O2Q<@Q3{Q<!#@r$Q<B!|J-!#|s~Q1^Q=N!#Ey$<CQ!#|O'=M!#|O~!#|O$!s2$!s+%!#|?`<FQ<HQ!#{C'<\!#{C~!#{C=<JQ<KQ!#za'<O!#zahfWS=^!#za/gC!#zaW>Q!%@g$6O1Q!%Fbc!#ze1jQ9c!,mt'Q9e!%<|%S=_!#zxe!u/';!u/g!#z|3jQ9k!u1-m!u1+`!#A3'!+1$%=a!#{7%=b!#LE,!#{7M!u?'<!u?R!#{;3jQ9u!u&-w!u&+c!u&+!,Or%=d!#{NJ!tk'=!%M>/!%jV$!#G23jf3Q28O2Q2:!#QU4000!uR8!#z0$24!#Jr$;!#8k$1[!s1'f0O2S=!'i@$!sC&24f?!+<E$S=f!tt'!sE0A!sE'g!uA2f!,uR07!-3%$=h!uF;8!uF%=h!uFO!#y\2jQ:9!w^,:;!w^+i!w^+j!w^&j!#yo%=k!wa%i3G2Hs!wg$Gf1!u_5BO!#TZ$>f0O2O3S=l!ug'!u\15Q27f1O2S=mO2S=n!uf==mO2Q=n!uf:!sW0fWf!%#a$=oO3fLfEf9f8fVf7O5S=p!uy&!%27,_fEO2S=qO2S=r!ug&rf8!ug%sg02hef`fE!'mK%=t!sh$@Q!#3S$:G!vU$!&@u$IQ!,/A&2eO2S=!'R4$=v!sX0!tF+afFO2S=wO2S=x!sl%4O3S=y!#\p'!#]Q$zQ3{f4!wd+{!u8&[!x3&!sv+bfHO2S=!x#$}!xG,!sF-GO2S=~O2S>0!su'>1!x['>2!ur%>2fZO!'v:%!u&4c!'t&%!t|$6O3S>!um$8NQ3{f7!s{+4!&y`%8!wX$!t}$_!t}3ffLO2S>5O2S>6!{6%!tV%7!tV&7f^O!#N,+!yJ%>!yJ&8O2S>!sY'!#\E1Q1jf?!sN&9O2S>9!#PN&!%-h3jfA!sO&;O2S>:O2S>;!sR-!#\k?jfC!sc&<O2S><O2Q1jfBQ>!s5$!,YB$>!,w{4!#{R4jQ:\!sp&=O2S>?!v%+!%q/%>@!#{\$S>A!#5q,!%,N0jf@!sj&!u<$!#Qg&S>C!#]L>!t~$:O2Q>;!#{g'!#{dE2H!sg&!t@%>O2S>DQ2H!+3<$jOS>E!+2~%>FO1S>GQ4PQ!s1%H!#Xe?!sl%>HQ>G!#Xe_!#yh&>>!%,s0>=!%,sH!uX3?O2S>I!tj$GQ!u:CI!u:q!wz5DQ>!t_$J!zC%>?!#{~/!ua'J!%,s-jfEQ>D!#{y$!#Zm&jfFQ>IO!#Zl-jfF!uh&@O2S>KO2S>Lfe!#Zl1jQ:j!sM&AO2S>MO2S>N!z-&!%:+%>OffO!#Zv9!t[$I!t[0>L!s@$!#UC$jfHQ>MO2Q!ss-!#Ze-46!tp$!s-'O2S>PQ!,Y#&!ta%QQ!,YB%!tt$BO2S>RO2S>!'32/S>T!,XP%4=Q27!+ty$!,Xw$!t8$WS>U!,Xq/!st%CO2S>V!#My,!sP$WQ7!&OM,ofTO2S>XO2S>!%[5$S>Z!sl&>YO2Q49!sz'[Q;!#AJ&!tk1[!'{f0[Q;r!sp&\Q!'z|'2e!,\l$1S>]!v~'!tS'sf!tN$^O2S>!'a4&2eQ2SQ>_!%\q&2[!s3'S>!'a3->aQ6j!sA%Q6k!vl'eO2eS>bO3S>c!#:E'Q>`O2S>dQ3{Q>`!#8S'e!&-L$Q;}!t,&feS>gQ>f!'j4g2!#Us&>h!'j4<8!'y:'48eS>!&wS$!&,;/S>j!s/$!&,>/S>k!s/$!&|X%Q>PQ>TQ>UQ>WQ>ZQ!w_2>\Q>aQ>cQ>eQ!uV$!#Ts%!u\3!&0y-!#Z2O;N!%#y:3O6!#Yu,;N!#W8G`S>l!#Vf&!#?O&0O2S>mf1O2Q;W!#Uy3`S>nf0Q3{fI!#>8$IfAO!'|m$d!sg&HO2S>o!&1<GS>p!v|/O4!ys&!#3t$q!#Ng%>N!~o0IQ>RO!$/9-jfH!s9$!#>a,!~m%!~]$r!~m,!~Z$s!t2'V!|s3t!~`0D!~`5u!~`6DO2S>v!~`3wQ73Q;A!{T&x!sX&;A!~L3r!~L8y!~L3!}M+zQ!~9+;}!}}0!|i&!}}%!|v+{!}}/|Q6j!sA%Q!}n%}!}n-{O2S>~!}n${!}n'?0!}n&!#3M'u!#D?$S?1!t/%?2eS?3Q?2!$\>6!s%$!$3:1!'_Z'!'a/%1GNS?4!s1%H7!sZ$4g01HX!sb$OQ1!,ZA,Q14!s9'HO2O4S?5O3O2S?6Q4WO!'`f284Q4R!s:6IO3S?7!tW2Q4R!s@&8!'`j/!u5984Q4H!t%+!ss9HO3O3S?9!sq-!$5r+!%3|7!s1%cf3!%>w$?:O!$h?Df!#d%S!'WS&!#63'?;!#f3C!%0N54jO5S?<!sa+8DO8O8S?=!#h;C!s=9>h!s_C!'WY-!#8cE!$hp'?>!th%?!t/C?>!#jGY8F!$iz$?@!#k0Z!wvE!#k,+?AQ4zO7S?B!t<Z!%Bb<!$2E%S?C!'>ua!'WJ+7O3S?DQ56!s:'{!s:&E!#k7G?E!sa-y!sa$!#kB,S?F!#kGa!#sy%!#;S$!s+$a!#4x<<Q4@!#6J%?GQ48!#RJ$!#TK&?H!#7k-!s?&3O2S?I!#<K+8O2S?Jf9O2S?KQ1IQ?Jf;O2S?L!#G|%5f7O2S?MQ1Jf!#R:$?NO!'@$'j!$<n%?OQ1jf8!s2%!$[@%?PQ1jf9!,^q$O!#lcD!#=n0!'RI?!#lu&!'R1$!#8['wf\!#8[$!+:J$S?RQ3{fJ!#8h%SfJQ?QfP!sV/]!sV%!%},%fJO2S?UfQf4f8f9fBfYfGO>!#?3&!ui'P!sT&IO2S?VO2!#V9/vf\O2S?WO2S?XQ?VO2S?!'>-%?YQ1jfO!s;$O2!&J6I!#?u-Q>OQ;DQ>NQ3|Q>rQ>tQ>uQ>wQ>xQ!#=:1>zQ>|Q>}Q?0Q!#;V,!,e06!#9G7!#:E4ZO3!s'$O3!sJ-IO3S?Z!#::?!'vD'13!s%~!s%~!s%'!-xE1!s%~!s%hB!'{@@!s$yS?[!sKE!s$~!s$%2S?\!z<&?6!#A0']!{H4T!'|h2!zi'!u<$2!sP-W!si%^!#B@&Z!s^0!t<+!'}m%uO2!|%$!'}o4!|],T!sx%_!si384!t<+`O!'|r-!#C9B_Q1>f2O2S?a!#CC+`f3Q4cO4S?b!#CCD!#Ab[!#C8D!#Bw,58!#A5$c!sZD!#AW~!%Q3$?d!sgZ?A!#B@%e!#A&ZNQ<6O7S?f!sgC!%QUC!$-BT?E!$L0/Q!%Q,i?D!#AyHD!$MV1S?g!#Al+!#Ate!$-C0!#;>:?G!#SC%=z!#A^/!#A}-5O2S?h!sE0?HQ?KQ!#AU&Q2Hf6O2S?iQ3{!&eo%O2S?jQ1If>!#Aj$9O2S?kO2!#j//:!s=%!$h4$!$NZ2jf9f:O2S?m!$/_$?m!t#&!#AzI!#B4T!$/}/!$/w$QQ?TO2Q?RQ!#Ap+?UQ?Tf4f7!#AU'ZfGf?OA!#AY/2HQ?!+`d%?!+S[&!#@zSO3O6i3H2HppB213H!$Ofa>C!%-`1:bO3S?n!%'H3!$h\$?o!$,S%>A!$,S7!$0c48O!$0c/!#tH/efJ!y,%p!#Ea%qf1O6i3I3Hsr!sv$Ii3J3Hsv!s3$J!'Z<6!#q\$!t'$Rp!$1b2G!s2$B!%+%'!#{4+@O1Q1!%>5%3S?r!$1X/=k!uS8G!$0$1D!$0$/!'r;$!$1Xo=b!$1Xhk0S?s!$1X/k\!%,;_!&P%c!$1T,1!&w7$vg02m>S?t!u+$bO2Q!s1&!/-,$!#\J%Q2H!#w@1!%,ge!uDd!$1i/!uF'!u6'j!uA,l!uA@S?!&}v%?u!$1}$pB!%-3^!uLO!$1v/!u73t!u7,v!u7B!-Q&%?v!%-Zf!-{w$4!/:J$?wQ!/Cd,<UQ!/CA'<QQ2JQ!/BZA?xQ!/BZF!vP8!%,~b!u>%9!u>&y!u>0Z!u>-V!u>Gz!u>_!$2l-!xT2:8!xT+::!xTB!%Pa%?{!$3$$!xT-!%,nO!v6%:!v6$!v30a!v3-]!v3G|!v3I!%,7/!uv3D!uv,F!uvB!$x$%?}!%,^L!ub%;!ub&W!ub,g!ub-c!ubG~!ub4!%,#4!t<%>!z0%@0Q?wO!$0?0!sG%?!sG&1Q1vf5!s3$!$0?2!sO%A!sO&2Q1vf7!s3&3!$0?8!uA%n!uM,1{f8fCO2!uSE!uP6!$0E-!wx3[!wx,]!wxA@4!wx%@4!&750K2C0!w~$K!$0e'!ug%@!uZ&5Q1vf6!v8&S@6!$0e/!uT$=I!x/-j!uZF:bO3g02mfS@7Q1vfB!t9&8Q1vf8!s3&9!,,,$!,4}&@8!tG,^Q@9!s4$!#bK%!$jv'!yr%!sN-?y!#Gf,fd!v^31LfkfQO2S@:!vg+!s:$PO2S@;!vpB!&G&%@<!,0\$!$9/%!$l7$!tX41vf<!s;-!#>6$:j!t]$!tk$h!tk+f0!tY&>X!tPB=!tP&=fgO!#yF+!t&&l!t&7!$'p-UO2S@>O2S@?f0!t6@!$76%@@!t60!u4%>!,4j$v!$c7%!$oQ1JfA!$9w4fLfC!|H8!|?/CfNO2S@A!yfF!$A>1mf!%7@$@!xh,n!v{,6f5O2S@C!ue>D!ue&Dfm!#531!$9r-!$dM$S@E!{x/2G!t\3lfk!t\%F!$9Y?!t\&!$5d:S@GQ2GQ@B!$7{,!sY&fl!$8$?!t#DH!u'6nfmO4O2!$6U,!t;'n!ua&!s8,oO3S@I!$4~%!vs'1>!sL2pO3S@!&y%%!#5z%!wU$!#RK$@K!wU>LO2S@M!wX$LfqO2S@NO!$6^0!tM8!#P~$!s7&@L!xB&L!$6P-S@OQ1vf9f8O2S@P!z{0@Kf0O3S@Q!zx0<f;!zx'!t-0!uF$f1!u<>!&K6%@R!sJ'O2S@SO2i3L1C!ys$LS@T!yv/;f:O2S@U!yv$S@V!+sE4`!#7:$!+sE+;Q@WO3S@XeS@YQ@X!sY3|fbO2S@ZO2S@[!s\+=Q@[O3S@\eS@]Q@\!$,h$Q2CO2S@^!$,i'!s7$!$5h&DO!$+60@_!$,g-Q2!$9J4@`!$,h0!sh/!sF$a!#nd/!$6'C!%4}V4Q56Q54!#z=&@bQ@b!'=M<!xR2!w~-cQ@cO2!$6d&!s+$!#WT%S@!s5%!+yG&3M5heq_!s5$3Mi3N!s5$y!s5$NpB013L!z/'UQ5`O3S@eQ!x&%!wR%@^Q@_Q@`Q!v>1!$dc61!%ld?4Q4`O4S@f!%lg-2!%lg,@g!#g-D!#b-6=\g02nI!#b36O5S@h!#aw-!$#Qm{Q!&C_-Q;K!%40\nQ<:!$l>vrQ59Q4{O4S@i!#d}i!{%%!$k\'S@!$/hH!{Y,kO7S@lO!$l8f!#dj5!#4j&!%<I$@m!#_@%IQ1Jf2f4O2S@nf5O2Q1If7Q1Jf4!'B?$!s`,3f4!#c|1!#6Q'O2S@o!#3E&!}C,!,5w1!#ceK!#c_%S@q!#c\$\f!&6m%BfQO2fBfCfRf[f7fMfNf?O:!~K5!~H/!~?%!~6/!#a>%0!#a>&!#ba$3L!sV$Efp!#c/,p!#c;S@E!&7+6fBfM!#K,8Q@FO3Q@AQ!%R|1DfO!&6b4fF!ux$!#C#5!t#5S@r!#>|2qfp!#A%$!#YI+r!#<p$!#=P%!#B,&!&6'-fE!#HD$t!#B,/!/?^2fpfo!t&%u!#B,@H!#A#<vQ2JQ@s!#B$-Hfp!#A{@!su6S@w!sx'x!tw6rfq!tw%y!#A|-HfrO3S@z!s6,sO3S@{!#@N&H!|T'!sB$!']a+!#Ah,>f=O2S@|!#?R=}O2S@~Q1JQ@}!,3&%A0!#Ah0!t@2!|x%HQ@!#U/%@!%N1/SA1Q1vf=f<O2SA!#I[0@|f0O3SA!#IX0@f?!%:A%A4!t+-RO2SA5!#A>&!&~M'3LSA6!#A1-?f>O2SA7!#A1$A8!+XK7d!uO%9!#@V'?QA9O3SA:eSA;QA:!s\6A!$TL$SA<!s\+AQA<O3SA=eSA>QA=!#<`d!#|T$`O4f4Q<3!#<CD!$}v-!#xxPKQ<8!%HG~!$<x+A?!#{]$A@!#;mm!&Zc%!#;\G@kQ@jO7SAA!#:Z~Q@m!#9r&f5!#:>$1O2SAB!#Vi$=Ff7!#:K+{!#:K1@pQ@o!#:'aAC!#:'$Gf!&j^$fVfFO2fFfGf`fUf7fQfR!#:'V!u&&A7!#E;$ADQ!|1%!{Y@!#HSw!$Cj%!#@P'AEQAE!#HSD!%'g$SAFQAF!#HI9AG!uzA!#=#At!#<s,t!%'%S@t!#=#-2KQ!#:@0@G!s:$!#9l$@J!s?-x!s?$!#8t$@zQ!#8Z8!#SL%tO3Q!#7p1!sG1sO3!#Ri1A1Q!#7X'!#7K$!#78$A5Q@S!#6}+Hf1QA8!y'~!}w$!#N'A@p!#Mn<AI!xK/SAJ!xN5Q!{<~4jQAEQ@k!u7AAFQ@p!u7;K!u71Lp!z_~!z_/!%2/_9O!%2/32!,En$<!#hH&kO2SAMg02nmSANQ:k!#<0=!#6j%!$CT';E!$9s1SAO!#<B2!#Qv%1Q?aO!,6L[!$b#84O6SAPQ;3!%\Ay9Q!/6T$52Q12!$An$3SAQ!$5s8!#63?rQ59Q!s`+SAR!#;HO!+|c-If2Q1J!-$%%ASO2SAT!#BX+2!#kE$A!#\d$Q3{!s8&!#:g?`SAV!#:U$CQ>_O2fBQ>_f>f5O!,aY$!#:F;O2O6!y]'iO2SAWQANQ:i!yXE!y=4!#BS$!#Ws'AX!y@ZAPQ5>O7SAY!y$t57!x30!xm1ARO8SAZ!xCOQ!w<'!&Jr,sfYO2SA[O2SA\O2SA]fLQA\f?f6!wSGi3O2Cb!~j$Oi3P2Ca!s2$P!$3=@3K!#3J,K!#;W&6!#;W1!$|S0!#;W$!$zD/!#:c&!$zI/!#;f$!$x1/2H!$x1,2H!$vM,!#;z6eO3SA^!#M^3QAWQAM!#o]>A!'-@%A_!$wy;!t2'd!#<e31!#Mk,!so-!-KV/!#wm'p!#wm+r!#X\$^!s%$!sg'!u&$!0'V%!ty9`!t0&`!#Xg+O2SAaf0QAJQA!#9P1!x^$E!$;=YK!%C{;!#;#$!%C{o!yS+<GO3SAb!yV4!&@d$Ac!wW2UO3SAd!y\3=of1O6SAe!yR,WO3SA!$yK'HfXO3SAg!ye>YO3SAh!ye5!x-%=|!x9+=~!#wd@Ai!wz&i!$m~$!yu>!tc$j!yx?!sr,!yx81LfafGO2SAk!tn,w!z%-!y@%IQAK!y@1SA!+oU$EfY!y7-Y!yCL!%H`~!%H`'!y;+5wO3SAm!y;3!&Dg%An!vu2KO3SAo!y;3!#Zf1MfLO4O2SAp!yR%q!yB,MO3SAr!s6,NO3SAs!yR>OO3SAt!yR;1LfX!#XF$u!$#t-Xf=O2SA!$9-AAw!xp&wfP!ydB!tu$x!yd?!sr,!yd;W!tc%y!tw/W!#[e$z!ym'!yQ+O!yE-O!yQL!$C%R30KSA{!$C%-317!$C%`!'jub!$C%5!&IA'!x8;!$Blg!u/c!$Bl8!&IX&!zC=|!yO&|!$B\g!u<N!$B\8!&Il&!u#=!#cu%A}!$BL`?x!$AA~!$AA%?z!$@6b!&F]&!v-=!/Ny%A~!$?~Z?|!$>vM!&E2&!t^<B!%-w$QB0!$>fF?~!&C_5!$S/+KO2SB1O2SB!%=Q$!s@'f!s@%3O2SB4!th%f@!#`v$!#i^,=I!#p4&=!$?~/!$3}1:fEO2SB5!$3}TdfcO4O2SB6!vI+eQ!$3R,d!uw2!$3R+<n!$3I1:d!#H82GQB6!#H85c!sN0HQ2GQ;ef1O6QA^!sQ2fO3SB7!$1]BgO3SB8Q1IQ!$1$'hO2SB9!#:01!sp4@OQ!$0O'!$0B$@Tf1Q!$-t';rO!$-c+;rO3SB:eSB;QB!#lU&A!-<B+=QA\O3SB<eSB=QB<Q!$&s$!#[t1@eQ!sf%!sJ%!#lYQ@g!$j%-!&og-B>O4SB?!$&%V!#VO@yQ59!#kY+Q!$&8]5<!$%fa=B!$%f{57O4SB@!#S%5!$$EhQ!#~-&Q!-zt$Jf@fFO2f@fAfGfPf5fBfCf=!#k%:!#`@Og!#@|,gf!#}zR<n!#}z79fD!#}z9!~V$B5Q!#}z1;!uV$!#}z2=fHO2SBA!#}},!#}a4hfg!#4C$!$AB+i!#}a$!~1&!#}a7<fGO2SB!%SI$SBD!#4H&JQ;k!#3x/vQ2JQB!$?{/H!#3J$E!#He0!#|M3ifh!tg%F!#Uo0iO3SBG!s6,jO3SBH!#|M8k!uJ%!#{p'!-Mz$BI!#4X0!sc-!#jj56!#jV$!$;n1vf[O2SBJO2SBK!#4E'?QBKO3SBLeSBMQBL!s\&?T!sH+AQ?TO3SBNeSBOQBN!#yv[4!#yv&!$7P'!#^[,!#z0~K!#cN@!&KM%!'RB&!#3KD!#yfD!&BA,!#xjhQ!#w&&Ef!w`$JfKfDO2fDfEfUfJf5fFfG!#3#JQADQ!x[%!x?%!#tR$!#3KOk!#3?,kf!#tFRBC!#_m1!}92GQ2K!}9'B8!#Rk2!|m&BGQ!|S9!#>5%kO3Q!|F2!sG1jO!#tFE!#t2%!vM0I!vqFK!vq~!vq0!#pX_6O!#pX;!s>$!#^piAbQAcQAdQAeQAfQ!#]b1!#]P6=}Q>!$Tn?B!%;|%BP!#]@5!#]-?!s`-!#VH1!#6%$AkO2SBQQ=x!#V11!#\\~!#\\aAmQAnQAoQAqQArQ!#[71!#Z}6!ub&uO!-\/&!#ZkBB!$OS%BR!#Zk5!#ZY?!s`-!w79yO2SB!#M,&AzO2SBTO!#ZM~!#ZM;2YSBU!#ZM/3E!#ZM`!+E5b!#ZM+g034hSBV!#ZL'!#Z3f!tmc!#Z3/BV!#Z,&SBW!xb&W!&$I%BX!#Yoa!txN!#Yo/BV!#Yi&SB!%E/%BY!$tva!%l402HQ2O!1-V$0O2O1SBZO!0~'9!u:8!$t7]!tW:9!tW'[!tWR!#Z@-BV!#Z:&SB\!vW&\!%~{%B]!#Y|T!t{;:!t{'^!t{<!#ZH/BV!#ZB&SB!#ts%B_!$qiG!tO:!+06$B`O1SBa!%q3$!#ZP2!$Hc<!#6O$!+y$,!0R@/?!s-&5!0R?BBb!sP&6!0R>BBc!sP,!0R=@B!0n7$<!%tL2f?f5f?!sB/0000Q3pQ3qQ!0Rr:Q5`!+{-92HQ!0`q&g035FQ1wQ2P!+,+$SBe!#8a&O!/7G$!s4+!#\u1!#7O%0!&R'1SBf!w~<>f4!yO%g!w{$!#NK1^f!0bu$Bh!0Sb,Bgf]O3SBi!#E&/!t/8BeO1SBj!t%7_f!zi$SBkf3!#ON-_O!#~?,`O3SBl!#Ev6!u3$!+/?$BmO1SBnfaO3SBo!#=<'BV!&{Y&SB!,Em%Bp!$u:'!#FN3!sw$!+0v$BqO1!tI%r!tI&B!'Un,2HQ!sv-!#<{,g035gQB!%gO,i!/C<%Bs!s:/N!s:%tQ42!u8'u!0Rv+B!0S[,Bm!0Sw-f8fB!sA/B!-vY%BvQ2P!+2O%BwQ1>!&MY7!w^&!s%%!&t{%b!&t{58a!'s,&Bx!%Iq=@gf1Q@f!$6vE!0GoP!$KAB9!-5t+!$^NA!-;F$!-=C'By!0GY<!#R;B!-6G%!0J^N!'si^!$8?C!-BT-Bz!%c,D;N!$4i$B{!$M7eB!%F`<!{'+2f3!zh'f1f3O3SB|!{,$f4!s<+2O3SB}O2O2Q!'q'&@n!{R%5EQ=FO2SB~!$MCX!s+$!%E%%HQ:jO2SC0Q3{Q:j!&57%Jf=fGO2f=fGf3Q:jf4fQf:!#UP/!-n/&3Q2z3pB213Q!s8$uSC1QBuQBvQ!||PBxQ!-'V5!%S?,!'X}$`O4O4SC2!|fq;KQ!{g?!#Zy@<!$UH/!|9H!$Uu'C3!|<~!|<K!~d,C4!t[-!{u~!{u,f4Q!{b&Q1Jf3f2O2SC5Q!{`21Jf2!,04$Q!{[g>!'0R%{Q:!%OT%3{!+88$!{X'lf4fPf9!{X7!{R16O5fa!#P;,a!#PGB!&U/xB!/\?+!#Uo~!#Uo7!%JU-BXf!%JUf37LSC7!#S'/88!&U/c!+p'c!&U/-SQ9cQ=_!&Tll!tld!&Tl0SQ9kQ=`O2SC8!#Bm$C8!#S-%C9!#L3,!&TQY!t|O!&TQ0SQ9uQ=cO2SC!,:%%C:!&T6W!#Gx1S!&S}'!'Zn$C;!tp8!&So7=eQ!&SJ'!&S47!t:4!&Rq%2S!&SD%!tA%<!tA:!&Rj/SQ:9Q=iO2SC!%9?%C=!#RR%C>!uz-!&RI%!&R'+!tS6=m!tS'=mO2SC!/o|$C@Q=oO3Q=pQ=sQ=tQ!&Oz$=yQ!&O5-SQ=}Q>1O2SC!#x_$QCA!&NJ'>3Q!&Mm9SQ!&MV%SC!,;z%CB!&MQ/!#R#=!yi+!s%%Bf?Q2I!s1%Q>!#M5/f@O4SCCg039ZSCDf1Q>:O2SC!161-BQ!s?$!#6^$O2SC!se%Bf0!sp,5}f1!${K$4SCG!s>/Q1wf!#P:,SCHO1SCIQ1wQ>Df1O2O4SCJQCJn0112N!#Qc+9!s'$!{P3r12Ni3R2b'!#kJ'!sV+113R!u\,CC!u:1E!u++!to/CIQ1i!tX-KQCK!tXM!t01F!#Pf+1Q5}!vM$4!s]7SCL!u401!t2%3Ri3S2a!uP%R!sB+3S!s'$!1&g4r!#St=!{,6?Q>!|Z&>!s0$SCMO4O2QBhf6!#RZ'CMf]!&Ma@!ys4A!ys-:!ys0BO4SCN!yU%><O2SCO!vP4!wZ:wQ>I!wZ'PQCP!wZM!y-A:QC!w|2O!tR<i!tR-QQCQ!y-N!xO;!xIz@Q>9O2SCR!xV&!s3$S!xL%kf7!xL,R!#X$-SfAQ>BO2f`!#v=+S!&V9%SC!'&j$@!s<,!x/$UfaO3SCV!#X/'2SQ:\!&Qp$C!#gP%CW!#X/<!tB$!t-$X!tE-C!&Sl$!#X$$S!&Rh&CYQCWO2SCZ!s|&!&P<4<Q73QBt!%h'$C[!#Xh&t!&B{1!#A%$@;O2SC\!&C-6C]!&C-2!#Xy'l!/s@%C^!t4&_!&C?+:s!&C?/:s!&C?,!s3&SC!&N>-CaQ6j!sA%!&C?$C!/0L,C!/0L%C!&N+'C!/0L%Q:l!ss&deSCeQCdQ!&Le6!s+$!$^y/QC[Q!uR2C_QCaQCbQCcQ!sq&lQ!&J$&C!t5$fCf;!&J$'>s!%o$G!&Ig+<O2g03:@SCfQ!x%'Q2S!&Wy%SCg!sF%[SChfD!yS%f!x>'=O2SCiQ48!-bC$!sv$I!wr3j!&IS/@!%Bi3Ck!%Bi/>K!sg-!sF$lQ73Q!x>+m!wE'^!yL2!w;&!tM3n!&II3!&Ua%Co!&II,A!&II0A!y0-!&Jk&Cp!y0/qQ6j!sA%!y0&r!y0-pO2SCs!y3$p!y3+!/Nv%!&Vg&SCueSCvQCu!$o0,!$sR1!$hF[5>QAP!#Ql,5>!$g1NSCw!$lQ-QASf2!#XO$1!#QA$x!#Pp9`SCyf0Q1JQA\fLO2QA\fMfC!-NW$2dQ1JfLQ;p!%vdV5QChQ:\!zU$f0QCiQCjQCkQClQCmQ!xT2CoQCqQCrQCtQ!w%d!$l&,!veSz!$my,TQ!vU?{f0Q!$j|&!vN/Q;pfK!vNX!-Rl%H!#T7NQ!%x?$pB013I!s+$!%x1`!%wm1C>f!%wm~!%wmKC9!#T>h;@SC|!#T>/;l!#T>d!,D0b5nO3!#T&h!tXc!$[?0!vV+1O;SC}Q9jQ9lO3O2SC!$V#%C~!#T:%D0!#T:e!u4N!$[70!tw&QC}Q9tQ9v!tr$D1!tr%D1!'%U\AUQC!2=X7!tu5!#T?X!t4$@3Q!#Sy$!t4G!$Zx/!uo-:8Q::!uo%!#8I$QD2!#T=%D3!#T=>!tQ+@!tQ5!#T,D!tQ/=|Q=~!tQ%!%mE%D4!#T81@0Q!%D+/1!$K^0@!&y8E!#@x$<O2QC!,3\$D5Q!&x|@!vE0[Q:]!tr%6!tr&6!&xu%D7!vE-!$YU+@5!$YU-!t[2CTQCXO!&xRF!#O=3C!#O=,D!#O=/DO4SD8!#O=%IO2SD9!#O=MR!#Mi%D:QD:!#O=jDQD8!tR0D9!tR<i!tR-;QD;!#O=~!#O=ND5!%#V&CV!#T/OE!wp-I!wp0FO4SD<!wp&KO2SD=!wpNV!vD'>QD>!wpkIQD<!wp1=Q!wp>!tR+?QD?!#T/~!#T/]CYQC!$-7$!%+6/CY!%+6-S!&}A42S!&}A3!s9%!wp$@!&}7/!#3&/iQ:k!#3&$!#b0%DA!%+2<S!&},4D!s@$!#Su'!&},$SDBQ!sv-!'Xo42SQ:!24u&C`O2O!'Xl,DBf!&q{'2SfG!sx&C!sk+!%w^%f!tH-DB!sy$j!#cl$D!$gq%DDQ!s]0!&~T&!%61-!&wo1!sA0!&t42>qQCf!t=0!ti%E!t=&E!t=$QChfH!sC%f0!&[g/!t'/73!&}C'DF!#NY%;r!#PD$>!#v//SDG!#P42!&pv&DH!#P4+BK!#P4/BK!#P4,!s3&SDI!#P4,DJQ6j!sA%!#P4$DK!#P4+DI!#V>$DI!#P1&DL!#P1%?Q!ss&MeSDNQDMQCwQ!#Mq&!#X9'yf_O2SDOO2SDPfRO2QDPfSfI!#N,-R!sU,xf^O2SDQO2SDRO2SDS!#JtS!s+$}i3T!/gn$9pB213T!#NZ%j!y^$!wV>DFQ!w-2DHQDJQDKQDLQ!u^&zQC{!#z-$SQDPO2fRQDP!uJ0QDRfQ!#M%U!u3%!u%'!#M5&QC`f9O6!}h1pQ:r!#IH%=N!s5%!zu1!'#fG!#}q/!%>a3!$la$!$_+&!#U>Y8C!%D{:5!'#|/!$_^S5>O7SDT!$^K+Z!$%'U!%X,:!{h&f!{Z$U!$1m$If5QCxO2SDV!#A`%2E!%C|'3!%C|6!$$q<!&jS+1JfPQ?X!|w%B!,IQ$SDWQBKfOQ?XfXfFf>!/+/'!&k%-u!0J\%DX!tJ$!&O=W!&O1a@5!$_S$?nQ!&Ne'D7f!&NeWp!#U%yD3!#U%~!#U%LD0!#U%\!sV%!#Me,!$UtE!,pNb!$Ut/?7SDY!$Uto!tmc!#Th/DY!$Ut'D!'ks%DZ!#TX&[!#TXX!$Ut'!txN!#TT/DY!$Ut'D!$RC%D\!$UtpP!,b2$Q!$Ul8>!$Ul~!$Ul$P!+M~$Q!$Ud8>!$UdHDY!$Ud'D]!vG&]!#Ty&^!vJ-!$UdXB`Q!$UV8!%0x4DY!$UV'D!$UV%D!$UVWP!,Zw$Q!$UKC!$Q:4BeQ!$Q+%!$Pm%!$P`-!#N{3!$Uh-A!s-&7!-O~B!sM%8!$UeA!sM,!$Ub?n!xK'!s<&!$U_%Af7fA!sB/0!-PRM2P!,WE$SD`Q!$S-%!$Ro/D`!#ym,Bq!#xG,Bm!s+$!$RN+DY!$RN'D!'c:%Da!#yE5!$R38P!,Sw$Q!sa-!#L6-!#J#$BwQDYQBsQBtO2SD!+UJ%DbQBnO2g03?TfCf9QDbg01QdSDcfCQBsQDb!#m$0!#Gf5lfR!{l%dfEO2QDdfFf8!#E?&p!#=t,g03@5!tQ%!#C{0!#w0'QD!+UP%DdfO!#w2&!si/SDe!sa;C!+Y#%C^fN!sa9fO4O5QDcf9QBt!uP>C^f;!so%<f7!u?:AX!u?&DeQ!t#%O5g03C;QBm!s@&C1QC6O5O4!$Bb~!$BbJD^f!$Bb~!$BbKD[!#mJhD_SDg!#mJ/EK!#mJB1!2N_&!#:Y'MQ!-+<~!-+<\!#Aj?!-+<V9D!-+4^!$E2-8w!#B@&SDhQ9fg03Fl!s9'g01T<SDi!#TI&hO!1p%$!s4$9!0y;%2H!sR$O2!w}$GQ!xE']O2SD!'50&9^O2SDkg03I5SDl!sw'j!#UB%!$Ub$f3O3Q!sC,k!sC&!+_<$f2O3O4Q1JQ8wQDj!sE%Dj!tC$I!'7;,Q!1pr%D!$a3,Q!-`:%Dn!t,-!&v[%D!&v[$f4!tJ0n!sC&n!tg+!tJ,m!sE%!s'$1!1k8&!zS+DfOfQf9O3!zJ~!zJS!,|3-!398&!ya+p!tw~!twQ!#nU$!tg%!t{-:!v|0RfTf<O3SDo!u-~!u-W!#FC3!~`-Do!~`;:1!~`Zi!~``!$lp1OfNO!1<r-PQ8wQBSQBTO2SD!$k%%Dp!0o_'127i3U3H18pB113U!#GJ%!w{-;!ty-y!#7=~!#7=R!wq+!1?p4PfO!#uB$q!#sl+B!xD-Bf0f0!1=>;!#E#%f2O2Q:0f!%Ae&Bf2Q9~!tD&Bf3!t=,RfQO4!#7/%!tT-SfRO4SDr!vp3@!{m0XfZfB!#3k~!#3kSp!yT+UQ8!,G`,\!2H#$!s7/A!#8}$SD!,HO%DsfT!s7%t!yf%i3V3r1!/yu$V!u|0?!u|0WfYfAO3SDu!v#~!v#S!yk$DrO2SDvO3!/:=5!u7-Yf[fC!x5=SDw!u7~!u7:<G!x8'Q2H!w},]!+e7%Dx!#;b%!-Xb%2Q!#>_'8wQ!-2u0!xU&y!sM$!#>x':9!#>x'!sA%!s5%8wQ=r!sd,_!-';$O2Q!+$I&8wQ!-/l0!/>m$DzO2Q!s'$!z=%ZQ8wQBQ!sO,a!$fM$O2SD!&wz%D{fYO2O2i3W3Hl2!z3$Wi3X3Hl!-$G$Xi3Y3Hnn!s3$Yi3Z2R!sL%Z!#5G%!#ra$!xF$Dw!#VY,!vQ0^Q!-o>,D!$fz$QD|!vV7!up0Q9;!2c'&SD}!v[1=!yo$~!v^'}!v^0!v=0Q9;!1:@$!sG$:E!sL+!v:0Q9;!2kC'E0O2Q!s'$1Df^f`fHO!3Yt$!-<1,_fafI!1B&6DfafcfK!1A[;!#;F0^Q1!-Qi096!$Xn,E!2~>'^QE!'Ha$E!u\$!-Q_%E!t|$3Q2Sf0!s3&!/oX%gQE3Q!s3'!#U71[!s`&!-PE$E2!+_y&!tZ'!-Q_+6O2SE5!tR-5O1SE!s<$7O2Q1vQE6!#u<&!t42!-Q_+E7!sF%!-Q_'!s7%!tB%!$/r-!-Q_G!#548Bk!#6t'`!#6t/gfMO2SE8O2SE!}I-gQ9;f:!y''SE!$dD%E:!1-c%E;!{F%!#c?7!xW+cfe!1-Y$!1E+;!xM42[f!,S|$SE<!xW/=!w'-=!s9%>!xW/>O2SE?!xW&!s3$@!xW+?Q!s3'!xW7>!xW+>!xW<E<O2SEA!tR-AO1SEBO2SEC!xW&B!xWEC!xW3C!xW_:!+eZ+b!}e$!%-1-Q9;f<!x-,!$#V%ED!1,>$!x'00!w}3ffhfPO!1H05!wo2!+VL$SEE!wo/F!vC-F!s9%G!wo+2QEGO2SEH!w|&!s3$I!wo+HQEI!wo:!s`%!vf&G!wo=EO2SEJ!tR-JO1SEKO2SEL!wo&K!wo=2!t9&L!wo'!x$'L!woJQB6O3fYfRf3f2fcf1O5!wi&3QD!+C%%D!2ku%Q2[f!+Yf$SEM!u]$^Q1w!&29+O2!%J/$!w<-!&s\+O!3Lr$!vv&!$is%ENQ2Sf5!s3&O!vv+NQ!s3'!'-s0!s}%CH!$ky$1{QC!|P$6!$l#$EP!sg'C?Q!s3%!$=w0!tg/4!tg/5Q27f3O2SEQ!tq+9QEQO2SERQ2Sf8!s3&S!tq+RQ!s3%!$>qE[f:!t1&4O2SET!vh%9QETO2SE!$?,$EV!y35f5O2SEW!y2-WO1SEXO2SEY!y2&X!y2=:!tH%EY!y2'9!tE&Y!y2G001!&eM$!x|%mQ8wQ<0!}g,tQ9;fG!}g,!#s0%EZ!%cP$!}g,!1GS,!wF/3!wF4!sm$[!wF+8QE[O2SE\Q2Sf7!s3&]!wF+\Q!s3%SE^!$AX=!ug%Q!w8%!x3%O!%>#5kfj!wL%_!$A}Q:!$=3+!u;%6O2SE`!tO-Hf;O4SEa!$pu%!sK$7O2SEbO2SEc!$=GMB!$;s%EdQE!%Cx$!$=GdE`QEa!tR0Ec!tR<i!tR-eQEe!tRM!$=GR!#Uz1!s+$N!#QU3!$=G&EVQ@F!#QN'>QEUfk!$oLQ<!x6,Eb!x+0=O4SEf!$BC%8O2SEg!wzN:!vN'hQEh!wzkbQEf!wz1gQ!wz>!tR+iQEi!wz~!wzP!}^5;!|'&5O2SEjO2SEk!#4o%!1Z`&@B!$B^,EkfmO!$B^'[f<QE`O2f!0+v&!s:$=QEbO!$B^-[f=!x3&lfo!#52'1Q8wQD!$;A-Q9;fK!#52+!-Fh%Em!1<#$!$Bf6!tO$b!tO0E!'9{+Q2[!$qo%Q!ss-!#uS-@7!#5q+9!#5q,>!#;z%CMQ2S!u4+n!tf%oQ1gQCMQEnO2SEpf5!uI&@Q1^QEo!'<q-E!,F}$O!'>s,!t>+:!t>/9!t>&SQ!$yA$9O2SEqO2!'=h1gQCSQEq!&{41[f@Q>BO2!vo$!#i2,yQ9;fL!vo,!#RV%Er!v7&B!s?%f0!ti3!#Gy/s!+K}$1{QCXQ!$un$:!s_%!ti3UQ!$t9$<!sC,@7!sy&>!ud/?O2SEt!sy$gQ!$u_$!1i&$Eu!'Ba0Et!vl0u!vl4!t'%?!t'/!'A<2{Q!$uT$D!$}>$C!s0$!v`4!$IF$!#Lb/~!&0N$!s7-Q9;fQ!vn,!'S~%EvQ2[fD!sg$!vn0!tk%!3Bk,Q>K!tk4DCQ!$Kg$M!td,6DQ6Ef0Q1wfD!wQ/wQ>V!3dJ$!}C%wQ>V!sU-2SfK!~,&EO2SExO2SEyQ2SfJQ!s3%zf8!sd,yQEzO3g03K4SE{Q1wfG!#E&0J!$RM$2SE|!$JQ%G!0OF&^Q1wf!'&1,O1SE}O!%IO&GQE}O3SE~eSF0QE~!s\&6q!sH+IQ6qO3SF1eSF2QF1Q6`!+#q%SF3!tH&OO2SF!1;$%Q?!1}J%2HQ2SfQ!u]&KO2SF5O!~|-1000SF6!sv&UO2SF7Q!sl+F5O2SF8!so5LO2SF9!so5:!#~D/!u{%MO2SF;!+A,+N!':A+!sr$!u-$<!sp3=!$v_/P!$v_3F>!+A45PO2SF?!sq-!sP$@Q73!0~_&F!,pu%faO2SFBQ4?Q8]!tH1CQ6[fUQF?O2SFD!+L>+F?!+L>%!wZ&V!$MN&!tI$QO2SFEQ2SfVQFEO!#KO%!s2'O3SFF!t/'GQ6j!s@&SFH!v&&FEO!2h[+Q2[f!#Gx%fRO2SFIO2SFJ!vW%FJQFI!wA,SFKg00S<SFLfW!s@$SFM!sN$I!3'W%I!t1$!ss$SO2SFNQ2[fXQFNO2SF!+Q~%FO!+wD/SFPg00ScSFQ!sP+R!u~'N!1K<$FS!s7&2SfY!t-&TO2SF!s'$U!sK$!st'Vg00TISFWfYQ!sF%X!st'T!sO$!sq'[fZ!sq&!zJ$YO2SFZfZ!sp,[!/VH%ZQ!sC%\eSF]QF\!14?$!sa%!{}$^O2SF_!x,-^!u,&`!x0+]!x00WO2SFaQ2Sf]QF!y5$b!x3%!s5%!$R`,Fc!14s$!sL%d!x0'!s4$e!x30^!t&&XO2SFfO2SFg!x3&gQF!$X},SFhQFLf^!s;$SFi!sI$f!x-5!ui$jQ2[f_QFjO2SFk!x-&k!x-2lQFQ!sK+m!uz'j!uz&!&TV'Sf`!t%&ZO2SFoO2SFp!x%0qQFWf`Q!sA%!&T9&Fo!so&s!x#,a!so&[O2SFtO2SFufa!sn,v!x#&aQ!sC%weSFxQFwQ6[f!#}~$SFy!/\b+o!wb&!/\b$!10t&Q2[!s2&SFz!wX/{Q6j!s@$!11a$F|!wM,FzO2SF}!vq$!,@W$O2SF~!t]&p!st%G0eSG1QG!$O8,!&tr3!&2^,!%Vq'!3,S-G2f3Q93!1$C-!%W5&!sM03!s5/O4SG!$S/Bg03KYSG5!$S48E!%Wh;!&~bD!,-H+G6Q8IO7O7SG!$Sh+>h!$R}N!vY,DiQDUQ40Q>mQ;!-<h$G8Q48!#7>,!$R?/SG9f0!#?3-p+01`p+01F!sc%:!s@1Q9;fr!#??$SG;O2SG<QG;QG:foO4SG!,'h%Q48ei3[3H1!%\d$[i3\3H1!$4t$\i3]3H1!&-s$]i3^3H1!&k0$^i3_2H!$[M$_i3`2H8!s2$`i3a2H!0VR$ai3b2H!$8n$bi3c2H5!s2$c!tH$!0XLi3Ti3d6heq_m'!s6$di3e5heq_j!s5$eQ!#>l$!#>P$F3QF6QF7Q!#<s1F;QF=QF>QF@QFAQFCQFDQFGQFHQFKQFMQFPQFRQFVQFXQF[Q!#6L$F_QFcQFdQFhQFiQFlQFmQFqQFrQFvQ!}o%FyQF{QF|QF~Q!|J$!%ZU3!|P?!'Lb'B>O4SG>!%`L'<3f4Q?aO4SG?!$\2D;N!$[VB!|F;@!|F;8FQ8EO!30@\8E!&Iq0;N!%^\^SG@!vv3>mQDiQ=zQ40QDUQ5E!{o%AQ1IQ=zf6O2SGBQ5E!#@f-!}1;!s+$!%^=%SGC!$CD$G!+sq$Q!|e+`fIfofp!$\C'8[e!zA$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$bp!|-v!s+$!&Q/$e!%=S'!#9|$GO2O2!1ay'!#HU,Q6q!#HV/GD!#H4'HQGDO3SGEeQGE!|_~!|_L!|Y=!#9&CQ!#7m,7R!#7mXG8Q!3H_,!#7Z3FQ!#6h+:!x~~!x~R!$ta'Q2Hf!$nM$fI!#>6&GG!,6,'f[!/v^$G!'H--[fP!#MR$!#:'1Jfo!sf%If0O2SGJ!#BU$G!sY$!#MP$O!#Xv&D!#YQ%!sf%!/p`$!$eN$GK!s>$JQGJ!$HG$012DfVQGHQ99f[O1O6SGLQ!#~f$!tM/If!#YC$GMQGHO2!s'$SGN!t76\!{^$!t4%!sk2K!1p`%GOf0O2QGO!tP+XQ2[f\!v,&PQ99f\!tZ%Q!sm&GIQGPO2QGIO2SGR!tF6!#ij%>!$&5/!tL/Lfq!tL%S!#\A$!$&2+GSO2Q>m!v^,fZ!#HE$!t^%TQ99f]!t^%U!t,0GOQGT!sr2O!#RV'!sA%O2SGV!t~6^!vF+IQ>mQ3{f!/zI&SG!2#~$DSGXf\!#I<$!tX%YQ99f^!tX%!'A+,G!+;5%G!+;5&SG[!uq0M!1tB%G\!t?$!'La3N!1jV%G]!#49'0QG]O3SG^eQG^!#VD/P!#4l0_!sY+OQG_O3SG`eQG`!sY'!0}9&SG!1d}+QQGaO3SGbeQGbQ6`fW!#Q4$75!#GX&!xT$cQ!#UM'YQF!$bc&!#9A'!s_&I!s_0NO2SG!+q0%QFU!sX2!#Ur4UO2SGeQ48Q6cQFe!sT/SGf!#UY/X!#UY3Gg!#UY/FfO2SG!+C6+!sI$iQ73f!-]f$!sM%fiO!1gU0!$Kf$SGj!uU3[f]!sz$!#PQ,f!#UX0!1eG&FjQ2Sf^!#N'$Gk!#Km$!s5%!0%X0!s:%!#P>&!sT$l!#P>/_!#M~$G!$LL%Gm!s6$!th'QFL!sH&Q3{!#NB%!#P-&FtQ2[f`!#Ms$G!/NT%Gn!#O|/QFQ!sH&!uG't!#T'/S!#O&'\O2SGoO2!#Op,QFWfaQ!s;$!sU%G!#Oj%Gp!#Oj+!4B]%f]O2SGqO2SGrfb!sh+!1Xn&!s@%seQGsQ6[fd!s[&^O2SGt!w7/G!tn%SGuO1SGv!w=&e!#Te/_O2SGwQ2SfeQG!'&O$2[!s2+!wD/!s:%!wD&GwO2SGx!wD0f!sy&`O2SGyO2SGz!wN&zQGy!wN1f!s8$!sC$y!w'$SG{!#TY/aO2SG|Q2[fgQG!yx$!&u`%G}!w[4!sH%!uk'!1}l%G~!w^,h!s{&bO2SH0!w^4hQ!s;$!sU%H!3F^%H!#le,!&:p%fcO2SH2O2SH3fi!w^2iQ!s@%4eQH4Q6[fv!|E%!#TA'w!#TA/w!#TA,!s2%SH5!w71wQ!11S3H5O2SH6Q3{QH!/M'%!02:&!$?w$SH7eQH7!'UT6!s%7!&652!11F'WO!+c#%H8!&6C$H9!sS&!s/~!s/J!'Gp'H:!+['-!s$5!#Vz=89!1Y#2c!1Xc386f;!sJ-!#W<&88f6Q87O4!13[G!s=:w!#M3+!#Ve?{!2%\/SH;!1Ox|9!/,:$H<!t9&!3TSC8A!s{B!1L3$7O2!t''!&9l&!u:\!vUK!1VF$@O2SH>!&<,/!tI~!tI&y!2-V0!t>[H!3XrauQ56QH>!&5BGH>!wgk!22$:wO6SH?!v`I8<!1[`24rQ4yO3QH>!1[PMH!+egC8!+ePCG!#Wj[I!%6B:>!%6BG!~rF!-;/'!sr_!-h5%7Q54O!26O$r!s}4!&;l?0!wf&!sf'!1Sv,!s$9!#ZdW!+}o,30!s+$!13D$2!s+$3!s+$!1SC&B!+~5?!s%25!&nC$>f3!#>3%!+~Q%!#@t$f1O2SHAQ1If=Q3{!%#H$!#?_'!s_%!#?2$SH!$Op$>f<f8!#=Z'H@!s;&7!sK&!2P@%SHDQ?HQ!1Rf+f5!s~45!sY&E!2:X+H!'JL$>f;!#?0$f6f9O2SHGf?!#>w,!u0%6O2SH!202&?O2SHIQDiQHI!#OR'f<O2SHJQ8!$A{%IQHIfE!#LT'<f=!#}R+sf;!s3+1i!$'7-f=!tG'!s+h!#_D<!1SrM!s+$!,$m%2[f!#ns$SHK!#L5,Q2[fn!#C[%hO2SHLO2SHMO2QHMQ2[fmQ!s8%NfhQ8wfJQHKO2QHKfmfJQ2S!sF+OQ2Sfn!s3$fiQHLf6f8f;f<f>f?fPfQfLfKfRfTO!'fZ$d!vb+!tJ&gO2SH!#QI,fh!1T\%!#aQ~!#aQR!s+$M!u1%g03L=SH!$$W&NO2SHR!'Io$!#U|%HQQF<O1SHS!u`$!uf$8wf2f0O2SHTQ2[f2QF!zp$SHUi3f2m'!}w$!/VJ%g00ggfO!$JD$HU!#VJ$g01;Bf1fO!#UU5O!2:o%H!1U;+1QHVO3SHWeSHXQHW!#UX/Q!#UX/HY!s\+PQHYO3SHZeSH[QHZ!s\&8!'6u+RQ8\O3SH\eSH]QH\!2@,$FIO2SH^Q78Q!#Tk'2SfZQFT!#UL2SH_!sZ&NO2Q7!$+I&FTO2SH`!sb0Y!#V03!#UV4VO2Q48Q75!#Rr&f!sY3!#UX,Y!#UX2!#UU0jO2SHa!}@-WQ73fj!#UR-j!#UR1!-ZE%!#UO3!#TV%6fQFnO1SHb!v]&!,Py&FoQ2S!#T[&HcO2QGm!#Li0!#TU+2H!sM&!+p/,G!$z?%GnQFt!#Pf0!#TN%!#U$%HO2SHe!#Pf%GoQ2[!#T2%SHf!uL%Hf!#P\3!#TT%!#TF+S!#Sz&Hg!#PG1!s>%!sN&Gq!#7Y%!#OW%Q2[fcQGtO2SHifc!#P=1!s@'jeQHjQ6!#Sy&!#Tk,w!su&k!#Y#'f!v^&GyQ2S!#SI%O2QGz!v[1!#Sb+2H!s1$SH!#Xu,G}!v[&}QG|!v[1!#SN%3{!#SK%!#Xk&H0Q2[!#S+%SH!$@&%Hm!vX4!#SN%!#S@+S!#Rt'n!vX2!s>%!sN&H!#<3&o!vX,!#WF&dO2SHpO2SHqfj!vb2jQ!s@%reQHrQ6!#SO&!#Sy+x!#Sy/x!#Sy,!#S4&s!vY1x!#Sy5s!v1%Hs!#Sv0!/:#$SHteQHtQG@Q!#r\&2[f!-DY%H!/H'%HvQ8wfKQHuO2QHufKfifRfMfL!1U=+!|n$h!%Oz%!#8K~!#8KXO3QHSg03L[fOO1O6fP!%7`$2!%3`&>Q8wf0fO!v|%0QHRO2!,|J,f1QF<O2SHwQ1!#mC,V!$85$Hxf!%aq+!$8K&O!#l~+6!sf%Q!#7r$!#7B$!#6~$H^QH_Q73f5!#6P$!vf%5O2SHyQ!#6O+[f7!#6O66`!$5f&HzQ7!$-o'YO2SH{!#73+[QF^O2SH|!#7r2}!#795W!#79%8QGl!t;0!#71-Z!#71@oO2SH!%b'+!#71%k!#71-k!#711m!#719!#6G%6fQFsO1SI!#E5&`!#71&tQ2S!#64%O2QGn!{v1!#6M+2H!#dJ$I!2b$,HfO2SI!|+%fQG!#eA1!#6F%!#6x%HO2SI3!#71&qQG!$IU%Gr!#3M3!#6T%!#6F+S!#6+&I4!#3M1!s>%QGu!#3?+d!#bz$I5fd!#351!s@'6eQI6Q6[!#6#&!#6q+y!#46$I7!#6q'g!#6q&|Q2S!#5w%O2QG}!vF1!#68+2H!#c5$I8!vF-!#h^%HmQH0!vC1!#61%!#6c%!#6q,2QH3!#6g%3!v@4!#6<%!#6-+S!#5b%!v=2!s;&!#6d%!$9O$SI9!vK,!-+b%feO2SI:O2SI;fk!vU2kQ!s@%<eQI<Q6!#6:&!#6d+y!#6d/y!#6d,!#5z%I=!vL1y!#6d4I=!u|%I=!#6d0!#I3%I>eQI>Q6[!$JQ'iO2SI?!x+/I!$DO$SI@O1SI!2wi&L!#id/jO2SIBQ2SfLQIB!tu'!s2'!tr/!s:%!x@&IBO2SIC!#id/M!sy&kO2SIDO2SIE!u9&EQID!xT1M!s8$!sC$D!{q&F!#id/lO2SIGQ2[fNQIGO2SI!0-N%IH!xk4!sH%!uk'G!uk&!-#/'SfO!s{&mO2SIJ!y'4OQ!s;$!sf&J!sf&K!y',!,My&nO2SILO2fP!y$2PQILO2SIMeQIM!$3|HG?!#e3'B>!'VK/IN!#dtD!#ZjD!#ZH^!$34/H?!$34_IO!v-3!#T>$0O2SIPQGAQGBQH@!#U''!s+8!$3&>IQ!#?L&p+01!/cp$SI!//j%8wfRQIRO2QIRfR!x5&pO2SISfXfTfS!#?W'!,s,+!sJ$oO2SI!$J%$SIUO1SIVei3g3H1!$<w$g!s+$Ui3h3H1!$<r$hi3i3H1!$<s$ii3j3H1!$<t$ji3k3H1!%os$k!s+$!#@_~!#@_Ei3l7__sat!$?J%l!s+$!#@p2!#37$1!#;`&<Q2S!#@F%O2QHwO2O3Q6!#@C$!#Q=5P!+PV%I!+h;+2QIWO3SIXeSIYQIX!#Q=/R!#Q=/IZ!s\+QQIZO3SI[eSI\QI[!#Q=&U!sH+SQ8UO3SI]eSI^QI]!#@W%NO2SI_Q7I!#A0,Sf[!#@_$I`!#@L1IaQ73f6QFTO2Q?iQ!#A$+[f8QF^!#Ad6!$O\%IbQ7M!#@;&^O2SI!$${,\!$NH$I!2vG2IeQ6`!t$&Q?J!se'!sR$f!se,:!$NW/!tI&!#BE4!tU$gQ48Q7MQI!1%y/SIh!#BK/\!$%03Ii!#BN/G!{d$j!}5-WSIkQ73!#B4%SI!%LH%fm!#BT$F}!t>1mQ6[f>!#@}$6fQGpO1SI!$OJ%!3/@$1jQGqQ2Sf?QGq!#9m&!s2%SIo!#9p0!s=%!#?2&!sH$p!#9p/@!#AC%!sA$rQ3{QIq!s9$!#9i-!sK%Q3{!#~D%2SIs!#B\&wQ2[fA!#AD%t!#9_%t!#9_3!sH%QHk!#9Q+B!#P^$Iu!#9J1!s>%QI7!#9<+C!#A>%vfC!#951!s@'weQIwQ6[fg!#A;$6fQH1O1SI!/&m%fh!vY&H2Q2SfhQH2!vY'!s2'!vV/!s:%!vV&H!}A$y!vV0i!#P=$I!$#|%Iz!s6$!vS/!sH%Q3{!#Ac%2SI!$#|&I:Q2[fj!#AB%!#HW%I|!vS4!sH%!#<L&:!#6Q%}!va,!#BQ&fO2SI~O2SJ0!vk2kQI!4bT+I~!si%J!$#u,lQHPO2SJ2fl!vy2!s@'3eQJ3!$U1$HL!#A[-HL!su&4O1SJ!4Ha&!$UD&I?Q2SfoQI?!w/'!s2'!w//!s:%!#AQ&?O2SJ6!w/0p!#Ag$J7!sL%J7!#B>%!w/,p!#B<'IB!w/%J8!w/'DQ2[fqQIDO2SJ!%@{%J9!w/4!sH%!vD'D!uM&:!w/,r!#B$$J;!v}2!s>%Q!#Ah+[fsQIJO2SJ<fs!vo2!s@'=eQJ=Q6[p+01A!#F~0p+01B!#G%-!s7%!#G+'!s5,SJ>!vh0!s@'!#G21J>!vV&>!#G2/!#>-,J?eQJ?QIOQ!#>M0!2+N%J!%0O%JAQ8wfTQJ@O2QJ@f!,k0&rO2SJBfZfVfU!#>P:qO2SJC!vY$O1!#;j$!#>C%!s+$h!s+$i!s+$!$Rm$!#>#~!#>#K!s+$li3m!#>,%!$V^$m!s+$!#>,8!$gm&F!{a$!#W7$O2QHx!#>,,E!#>,5QfvO2O2SJ!$L-+3QJDO3SJEeSJFQJE!#>,/S!#>,/J!2l-+RQJGO3SJHeSJIQJH!#>,&!'jR+TQ8TO3SJJeSJKQJJ!2s]$FT!2s]$!#=N-\!#=N9!#>B%JLQ7ZQ!#=C'Fb!#=91JMQ73!#=9,!#=-+[!#=-86`!#>,%Q7kQGh!#<>&k!sM5!se%Q8MQHa!#>'+<!$<N/!sT&!#>'4[!#YJ%kQIp!sQ1!#=},^!#YJ?GtO2SJN!sd+!#YJ%!$cS$!#=t%o!#YJ1!34M&!uB1!#<n&Q!$;W'!&e~&!$;M$!#<F%JOO2QIt!#680!#<@%!$;>1!#<C%JP!~U&P!$;43!#<M%!$;%'G|QI!$wu%Iv!#5p3!#<N$Q!$:_-DQ!$:U5D!#f,2[fEQH2O2fE!#5\1!s=%SJQeQJQQ6!#<9&Q6fQI9O1SJ!$n[%fj!#9?&:Q2S!#;R%O2QI|!u~1!#;k%!#98%:O2SJS!v10!#;I$SJT!v1&T!s6$!v1/!#;k%3{!#;h%2SJU!#Y2&PQJ2!#9-%2!v<4!#;i$!#;U&P!#9-%V!s7'O!vC2!#x8$QJ4!vC,n!#;;%Wfn!vF2!s@'XeQJXQ6!#;P&!#WJ,B!#6P%SJY!vQ&q!vQ'DQ2S!#:t%O2QJ9!vQ1q!#VA'2H!#;b%!+fx-[!#;5'[!vQ&[!s6$!vQ/!#;?%3{!#V4%2SJ\!#<c&JQJ!,BL%J<!vQ4!#;K$Q!#Uz+SftQIL!yg4!s;&!ua&!#?P&]!vX,uQITO2fu!vU2!s=%SJ^eQJ^!#<S%C!#<S4D!#<S2D!#<S0!s5%SJ_!#<S3D!#<S5_!vF&_!#<S3!#<4&`eQJ`!#<S4!16s$SJ!$zq$Q8wfVQJaO2QJafV!#<+%tO2SJbf\fXfW!#<P:sO2SJc!vC&d!#<S~!#<Sw!s+$mi3n!#<Y%!$lF$n!s+$!#<Y2FFQ6jf4QFIf:!wK/2[!s;$O2SJe!wU&e!$|L%Q6jfYQFN!$,P$!sW-!#RG%Jf!sW&f!$R{%!sW&Tf<!sW5!yt$!$xI%Jg!#}-%QChf!#m/$f=!#=w5UfzO2O2SJ!3&h+7QJhO3SJieSJjQJi!#=w/W!#=w0!,n2&>fVQJkO3SJleQJl!$Uo+!01\%Jm!sO+XQJmO3SJneQJn!2Up$!#;{$Z!#;{,[!$x[&Jo!#<T4!$yg%JpQ8[QH~!#<W+a!#{o/!s+%SJqQ73!#m8&8!'%0&F!zz$rQI!t+173f=!$Qr%JQ2!/PP$JsQIj!s]&I!t]6!#|Z%JtQFB!sM&GqO2SJu!s['4!ta3vQ6`!#R`&HIQJN!}e'O!#>dC`!#>d$FB!#5{%H0!sY3!#>l,c!#>l?H!vI/!#>i%t!#>i-t!#>i1v!#>i9!#<#$Q6fQHoO1SJ!/V7%fF!#R8&pQ2SfF!#Q?%Q2[!s2+!#8J-F!#QM'2H!#Qz$J!#?$0G!#<3%!#~5%Jy!#<g%!si&FL!sH&Q!#R#%HO2SJz!#8J&~Q2[fH!#<`%!%fb%J{!#8T3!sH%Q!#Q?+SfI!#<:$!#8T0!s;&!#<A'2[fJ!$58$J!#8F1!s=%SJ|eQJ|!#Qd$I?O2Q!#l''!#QN'B!#QN%!#ky'!s2%SJ}!#QQ3BO2Q!#kq1p!#;w%!#>o%J~!#kg3!sH%Q!#k\'!#kR$q!#<A$K!+H2%K0Q!#Q;5!#PZ0SfrQ!#k:5r!#<02[fsQILO2!#Q#6LO2SK1eQK1Q6!#;z&QI!vm&fv!v2'SQ2SfvQIS!v2'!s2%SK!yT2!s=%!#>x&SO!%4V0wQJCO2SK3!sI%K3!s6$!v:/!sH%!vW$C!uw$!vB&JBQ2[fxQJBO2SK!&ou%K4!vB4!sH%!uo&J!#A7$!vM,yQJc!vM4!s;&Jd!vM,zQJbO2fz!vM2!s=%SK5eQK5!#>y%H!#>y4I!#>y2I!#>y0!s5%SK6!#>y3I!#>y4K6!vJ&6!#>y3J!sn&7eQK7!$|~N<3!,JH-f1QINO4SK8!$smC!%,lR58!%,?%!#p>Y5>!#p>05>O8SK9!'\'[!vB2DiQ5EQ40Q;WQDU!v{%IQCx!,FQ$J!,Fu%K!5?N/!#p@AK;f0Q1Jf[f~O2SK<Q8wf[!xf&L!wv&=O2QK=f!s:$@f]f{!2]=%dQ1Jf~fZO2ei3o3H2!#@t$oi3p3H2!#V\$pi3q3H2!#mp$q!s+$!#CK~!#CK2!#C9S!s+$ni3r!#C?%!%0l$r!s+$!#C?05Q1JQI`Q2S!$/f'QChf8f[QF^f!$pY6Vf{O2O2SK>!#@d'8QK>O3SK?eSK@QK?!#Ak/X!#Ak/KA!s\+WQKAO3SKBeSKCQKB!#An+!$?8$SK!#Yn+YQKDO3SKEeSKFQKE!#@d%j!#@d$!#A='FuO2SKG!yP/Q6`!#B,&K!$L[&`O2SKIQJr!#5z&Sfb!$-Z/!s+%SKJQ73!$/G&KI!#A@+GrO!#Aq3!#m3%8OQJuQIr!tR3!$>^%KK!tR&bO2SKL!#A4+2S!$-;%!tR3MQ6`!#W6&5!#pb&GwO2SK!sb'Iu!#ApCa!#Ap$KLQIy!sQ1!#Ah,d!#Ah@p!#Ah4u!#Ah-u!#Ah$H6!ur1!#A#&Q!#VA'G!#VA/G!#VA&Jy!#:t0!#@_%!#V6-J{!#:E%{!#V+3!#@J&!#Uy,2[!#@8%SK!$zS%KO!#:Z3!#@Z3S!#@C%!#:O1J!#U|4KQI?O2fK!#:O1!s=%SKPeQKPQ6!#@X&Q!#Uf'p!#Uf/p!#Uf'~!uv1!#@@%!#U[-K!$2h%K0!#UQ3!#@6%!#UF-!#V1$JO2SKQ!uv&Q!uv4!#@F3S!#@/%!uv2!s;&!#UB-t!#UB$t!uv2!s=%SKReQKRQ6!#@D&!#Xq,S!t&$!$6@'!$o]&JCQ2S!#?s%O2QK3!v-1!#@4+2H!s1%!v6,4!v6&4QJ!#nF1!#@&%!#@\%!#@j,cQ2[!#?m%SK!3yJ%KS!v>4!#@73S!#?x%!v>2!s;&!#A:%b!sD$SKT!vL,!$2#&uO2SKUO2SKVf{!vY2{Q!s@%WeQKW!#@z%I!#@z4J!#@z2J!#@z0!#@2&X!#@z3J!#@z5!&nf%KX!#@z3!&nx%KYeQKY!#@zB!#@Xu;N!#@XI!&s9,!#@<$Z!#@<s>m!#@<&DVQ!#@+P[f0Q1Jp+01Af\!#\>$\!wp&M!w$&\O2QK\!#@&$\f^f|!#@+'K<!#=B$o!s+$!-BL$!#?i~!#?io!s+$!#?^;2S!#nH&H|O2Q2Sf9!#n%$!|u%!#Xj%1>QGk!|R&!#md$Q1>QFuQ1>QHf!zQ1!$zJ1TQH8!-TI3!+#|6;IO4SK]!%FIC3!$ji_!10I%!$j^3!3>t$!%>>V1J!&[=$SK^!#Ga$1O2SK_!#6V%3f4O3SK`QK`!zm2!zs8f0f4!38<%8fH!$Nz%!384&5f!&Gq&>f5!tI$!s=$!#p#+f0!3%,$O3Q1Jf7f1!#ID&7!#7O&!-hZ%Ka!sG%5O2O2i3s3HqhpB113si3t3Hqa!s3$ti3u2Dx!s2$ui3v2xqpB013!#qH&@!tG'tf5O2f3!tG'6!5C|$Jf7!s/$!u#%7!u#,!$H|&H0!u#$5O2O3i3w2h!t,%wf?f8fK!%r}&!$YF+|f8!uV,!se$!4@G&!s%7!zG27yQ8_!-e\94R!+9>+!+9;=!17}$!#P]$c!34%'!vn$bO4O4SKc!%#OC!$rE?J!$vQ,<Q4{!33hL!${2D!s},r!s}j}!s}0!-rE,!#RRYA?!t?D!%Z'/Kd!#S#-@!$tilQ!yi9!}:%Q1wf6f2O!%p@'f4Q1w!|{%!s9+6Q1wf8!{x'IQKaQ?NO2Q!5Qk_!$pd%f0f1fifFfjf7f9f8f2fCf5ffO;!#33$i3x2PQpB213xi3y2D!#:6$y!uR$!3/H$t!s+$uf6f0f>f8f7O9i3z2E!+0Z$zi3{2h!#94${i3|3a!%YP%|i3}2x!s?%!#9e$wi3~2a!#;Q$~!s+$!32I$s!s+$!#:a$!#oe33yi402DapB214!#T~$uQ8wf1fPO2f0O6i412H!tZ$4!&my$!/lu&2[f!65x%fMO2SKeO2SKfQ8wQG\Q7`O2SK!1;V%KgQ2[fRQ!sI%hO!29m+Q!sW+2[f_!4LG&K!,?_%KiQ!sT&!tf$Z!s+$!yW$3!yc$3WQGK!%KM'!te,!%sm$!t#$M!%KZ0Q9;!sS$!%H4$K!/SY%KjQ2[fN!-u>+i423H!w-%4!#XL$Hi433Hj!v?$4!&r{$!vu$27i444Hpow!s@$4!s:'52_HpB0145!s+$4!'1bA!4NM$!34Z$o!sRCfo!&ra,o!&rm5!s0-!yr$!$ro$!34H&E^!+y74!&:{-4O2SK!/]o'^QKkO1SKlO2SKmO2Q1vQKl!&:{<!&:j%Km!sF%if8Q2[f8!s7&!&:{7QE_O3QEXQ1>!tW06O!&@%&vf!/S&&Q!-GT2!sS'7O2!&?c%vf!'Cy$!&?K5!sT+9O2!&9t$!6oT$!sT-!&>o>1if?Q2[f?QET!uU'>Q2[f>!s7&SKnO!v]$oQ!'Vz3!,zV/!&'/+!%Pq%KppB113Ui463HchpB1146!&=6-!u1+8O2Q!&<|$vf2!'EH&Kq!&<Z=!tt-Q!u,'=Q!&1=$Q!w\+!,{BA!sq$f?Q5}!ux&jO2SKrO!0'j+Q2[f@QE`!#]m$sf@!0&XE!sM%!0&WkKo!,|q0Kn!,|qA!uL%A!u4&A!u4$SKt!uL2BQEbO2SKuO1SKvfB!uOG!sM$!10#|f@!w5&j!xn%w!z[%Kr!x<'!,~_-KwfrO!%,b,AQKt!#q=$!%Vd&ifBQKuO!/Q4-ifB!ur%>!/_d$Kx!,~x/!&/m-}!4Th%Ky!s:-Q9;fP!#6i+!2V$%Kz!$UI$!#<V&!&7Q,!tg$!wL%b!}F$!tn,Kx!sG$IQ!0GI$DQ!&0\$9!{4$!t%-!&7_1!|B+>!&7W%SK{Q!-O4$eO2SK|!&7?0K{!&1/-K|!&3Q7!sv$?!&77&!&1_-vf9!s~$!&3=-1ifEQ!&3B$!#wm$!&2p,!u?-!&6e%!&2w1!t9$AO2!&6\$!t91<!t9-!&2j'!sW$DO2SK}Q>D!&2e,!s6$O3!yT'!-QT,1f0!sm'3{!#ME$!wa%SK~Q3{!sF&!sU+!sG$!sU$SL!#cV&L0Q3{!+Kc$!s8%g03M?!s`%!4_nEL!|z'K!/5@$!4_n&L2f0f@Q2!4XX$!5l[$eO2QE{!u_&GO2O1Q>Q!#fO%B!#k',!sF$HO2O1SL!+VK+BQL3O3SL4eSL5QL4!#k\/I!#k\/L6!s\+HQL6O3SL7eSL8QL7!s\&7!$g6'fJQ7JO3SL9eSL:QL9Q6`!%ei%SL!62+%fPO2SL<Q!&3_-RQ!&3U5L=!sd%F5O2SL>QL<!sW&F9O2SL!4:D,!#B,$!se3@!#ia5IO2SLA!&4<+JO2SL!$+`&F5!si3C!#iy/L!$[P3LD!sG&L!4<H+!s>$E!t>&!ub$F!t>,Q!#c&'F!+,'2LG!t;0S!t;5H!sG&Gd!t;1IQ73!3^[&L!#lt%fdO2SLK!$,|/f!sI&L!tH3MQ6!&2q'LNQ6fQFS!#eW'Y!#RD%FTQFUO2QJg!#ao+SLO!$66&O2SLP!uR'!s4$Q!#a}+FZ!un%F!%3_0SLRQFL!$aM&LS!sI$Y!#e_-F^Q2[!$|0&L!,34$QLT!#e_/SLUQFQ!sK+VQF`!~J&Id!#e^,SLWQFW!$b>&L!&40'a!$#x/!%am&f]!s^,Y!#eW%!s@%SLZeSL[QLZQ6!&1?'L\Q!%3m'!${b'oQFpO2QJ!49L-L]Q!${^$oO2SL^Q!%3^$KG!uc$u!$6e/SL_!${N$FtO2SL`Q!%3Q1!#tE$SL!'?P%La!v42b!${S%!sK$c!%3W/c!$5x$!v;/d!${V%qO2SLe!$|+,[fdQGt!'f<$!sS'f!v0&!s@%SLgeSLhQLgQ6!$Le&SLi!$x0+r!#ha-fr!#h^+!s2&SLj!vA/kQ6j!s@$!&2+$L!%3D,L!w3$mQ3{QL!#xX$O2SLn!$/c'!st%oeSLpQL!0Go,!&2+D9!&1N/f3QG2!&2%-!&$~%3QG3O4SLqO4SLr!#iJZ;!&$J;IQ8@O7O7SLs!#V@'!&1=Q!&0[6cp+01!1|F$Lt!s@1Q9;fu!&0[%LuO2SLvQLuQLtfrO4SL!#fT$dQ48!%2y}i47!$#s$65pB2147i48!s7&!sH$48i49!s7&7!s7$9i4:!s7&8!s7$:i4;!s7&9!s7$;i4<!s7%7!#Q`$<i4=!s7&1!s7$=i4>!s7&2!s7$>i4?!s7&3!s7$?!u9$!#hk%i4@6heq_j!u1$4@Q!#<#$!#;O$!#;3$L;QL=QL>Q!#9r1LAQLCQLDQLEQLFQLGQLHQLIQLJQLMQLNQLOQLPQLRQLSQLUQLVQLWQLXQLYQ!#3p$L\QL]QL^QL_QL`QLbQLcQLdQLeQLfQ!}2%LiQLkQLlQLnQ!{e$!&1GO!#if&!%bu-!-AT$f1QG>O4SLx!&1Dd!{=-!$|VQ@Q;KO7SLy!sg+!&0g`!%;v'L!$$6%!{^+^fLfrfs!$N6'7l!%;\~!{V$!s+$!{/%!z|%:!s+$;!s+$<!s+$=!s+$>p!zV4!s8$@O4Q>SQ!&/W4iQ3|Q6q!#CP$z!#C-'CQLzO3SL{eQL{!#D'-Q7J!#D+0|!sZ+IQL|O3SL}eQL}!{R~!{RX!{L=!#7MD!zS-!&0:QGFQ!#5x+:!y=~!y=^!y7'3Q!&/d'!&/Z-1ifPQ2[fPQExO2O2Q!&/C,1ifOQ2[fO!sB&O!#Pa&DQGLQGNQGQQGRQGUQGVQGZQG[Q!&%[-!#KE'O!ya%~!ya/~O3SM0eQM0!#Jd&!%z:'fPQ7oO3SM1eQM1!&6|;73!#FP%!#Fp%fO2SM!$Mn0!09_$SM3O2SM4!#Fs-!$y-$!$%s/!$x~'!#@5$!1mP&QM!$,A1h!$%]-M4Q3{QM3!$%U/!$TK&M5eQM!#ug$>QH:!+L2N!%c|D53Q57!%dd]53Q4rO3SM6!%dg1!{fG!|}'@!s+$!xS$1O2SM7!#ap'>QM7!53V+!#m\-f0fZQFT!$gL$!%]+03|QFNO2fY!42S&!#>e1A!'};$!#=g$Ai4B!s6%!#=f$!'Xp$!s^%!$#y,!#5~$4@!t40?VO2!%[{,!s;&UO2SM!+i;+Q1ifVQ!%JF$5O2SM9O2SM:QH!#KN%HTQ1ifUQ!%JR$!7h+$M!5`k%013f!,z8&!'%$'!t/%<O!+-5,M:!%KB+!sb,!%K;&?UQ!%\/2!w2$Q!|_$M=!|@+KQM=O3SM>eSM?QM>Q!%1q$!%1U$I_QIaQHzQ!%JP7RO2SM@Q48Q71QL!%8f/SMA!#QJ/U!#QJ3MB!sG&H{!xW-WSMCQIgQIhQIiQIkQIlQ!%-d$!$Zq%MDQ!%-_'b!#|4&qQHgO2QGr!#J&,MEQ6j!$@n&MFQ!%-I-H!5#|%Hi!%-</SMGQFL!%I%&MHQ!%-7-I!$I~$QI5!#MC0MIQFQ!%Hp&MJ!%-3/e!$pL$!#MC,MKQFW!s>&SML!%-6/fQG|O2ff!sS,M!~s&!s@%SMNeSMOQMNQ6!%W{'MPQ!%-4'i!$#k&2QHnO!%HV$!ss,QQ6j!%W|&MRQ!%,y-H!%1m%Hq!%,o/SMSQFL!%WS&MTQ!%,j-I;!v-&;!v-2UQFQ!%HI&MVQ!%,X-l!$AC$!v-/WQFW!s>&SMX!$[&,[fmQHPO2fm!sS,!#SU&!s@%SMZeSM[QMZQ6!%jK'M\!#7<+{!#7</{!#6g&Hu!v5/]Q6j!sB$!#PA$M!-=2,HuO2SM_QHvO2SM`!tK&!'CN$SMaeSMbQMa!#GRB!#F{D!%DSD!#F{D!#F\,!%D7aMc!$n5,f!2xu$SM!#[k%MeQ8wfNQMdO2SMfQMdfNQHPfTfPfO!$n--J1!$mn&!#F{~!#F{c!s2$!%Ay4?UQ2S!#6u%O2QM<O!%&r+5Q!%AI2iQ3|fR!#6W$g!#6W'LQMgO3SMheQMhQ!%&@$!%%|$!%?v$!%%|3S!%%|8IbQIe!%%U%E!%%U$!&BA+[f:!&BA99!&BA$8P!%lI/;!%lI5!#8$/GeQGfQGgQGi!#84%\!%%:%l!#`1%!#5s$i!sh1!#89,_!$Nm9K!%%:3p!#Bb-p!$Ne$Lm!u?1[fA!$<K$!%[G'!%4`&!%[G$B!%[G&2[!s2&SMj!#BT0!s=%Q!%[F-!%=|$oO2SMkO2SM!uR$Mk!%[P3!sK%Q!%[E-2[fD!#9K%!%gv%M!%gv4D!%[O4E!vW&!%gv2E!%[O4F!#9C%ofF!sP+!#4&$!s@'peQMpQ6!%=m&Q6fQI}!#eN'k!v@&I~QJ0O2QJT!v/1!%$P+2!$QU%!v7+J2!$K[%2QHP!v&1!%$M%!$Qz%!%[7,LQH!%cH%HN!v$4!%$T3S!%$:&Mq!v$2!$kJ&!#BN&J}fo!uv2!$kC%MreQMr!#ai$ID!uv%J:!uv+!#ak&IGQJ;O2QJ[!uv1!%#u+2H!%W9%!uv+<!uv&<QIJ!uv1!%#r%!$Qz%!uv,ILQ!$Q'$LO2SM!']q%Ms!v$4t!$Q`2S!$k$&!u}1!$k=&U!sN&K2fv!u}2!$k6%MteQMt!$NN%D!#KY0p+01EQ!$NN1E!#;I&J@O!$NA2E!$NA4!%<l$AO!$N9,F!#8U%ueQMuQ!#8y/p!$iw'SM!&D0%8wfWQMvO2QMvfWQISf]fYfX!#8v'IV!%#a~!%#aI!#9=Ti4C!#`{%4!s7$Ci4D!s7&!#bd$DpB!#9_A!%=S'5Q!%=S$!,Dh$M9!#9_,9Q!%<{2iQ3|fS!#9_$w!#9_'MQMwO3SMxeQMx!#w5/T!#Z//My!sY+SQMyO3SMzeQMz!sY&L!%/h'fUQLLO3SM{eQM{QJLQ!%<N$\!&UE%k!#9w/^!#9w9]!&U:%l!#9w/_!#9w6!sT%f!sT%!%#X'Hc!sM273!#:^%Q45!%>|/=!%>|9<QFYO2QHJQ!%U>->!&},%!sT0!#LL4X!#;>%IQHd!sQ1!#;3,[!#;39J!$e@+!s;$!sx$_O2SM|Q48QKIQI8!s{/SM}!s~0b!#MF4~!$c}0!%#J-12WSN!v>$s!#<A-s!$~j1!#c5$!vE3!#:n&Q6fQHh!#6C'!#3C&GtQM!5-j%!#:I$!#6J0!#:]%Mi!#3=+M!%pK%Mo!$g`/QFL!#:^%Q!%Ty%!#6B+GyQ2[fG!#M,$N!+m3%N1!#6B3G!%T\2Sf!%nt$!#6B1H!%?/2[fI!vQ$fI!#6I1!s=%SN2eQN2Q6!&5W&Q!%Pp'n!#9C&?QMqO2QJW!uw1!#:T%!%PW-J!&$7%J}!%PM3!$eJ&!%PB,J!+qf%J~!ue4!$eA&!%P&,!$d~%!ue1!$~K2KQfr!u^2!$eH%N3eQN3Q6[ft!%%$1u!u^'B!#:8%!%%$'u!%m{5u!%$}7v!%$}$N!$c}%N4!%$}3v!%$}7w!%$}$N!#Si%N5!v$4w!%$}4x!%$}6x!%$}4y!%$}$y!v/2!s=%SN6eQN6!#PO$Jb!{l%KTO1SN!yz&!#PT'KU!#PT$K!#J2$KV!v01!s?%!#?;%KUO2SN8!v;0|!$Hu%vO2SN9O2SN!%/>%N:QN9!vE1|!s8$!sC$!%V>$SN;!vP&!sk%wO2SN<Q2[f}QN<O2SN!,Hv%N=!vZ4!sH%!v/&N<!vP$SN!+eL,~!s{&xO2SN?!vr4~Q!s;$!sf&!%tZ%N!#C+&!#>7$!0k0&!}v$AO2!s:$!w81!sM%NAO2SNBeQNB!#@G%M!#@G4N!#@G2N!#@G&!t<%!0e/%NC!#@T3N!#@T4N!$kd%NC!sk'!t]+!5K/$SNDeQND!#@\4!0CV%NE!#@\'`QNEO2QNEf`QNAfffbfa!#RT-N@O1ei4E3H2!#>H$Ei4F3H2!#>f$Fi4G3H2!#xp$!-8{$!$dm~!$dmD!#SYi4C!s+$Di4H!#A=%!#|j$Hi4I!s7&!s~%!-8@$!#ANG9!#AN%9!#44&!s2'O3Q6jf4QKe!%Bp5KeO2SNF!x_&F!$7C%!$3/$HR!%Bp5HRO2SN!#J+%NG!&1t$!%Bp&<!%Bp6!|{$!18i%NH!%ps&!%Bp&?f=Q!%B@2iQ3|fWO2O1SNI!#BB'QQNIO3SNJeQNJQ!%#Q$!%#'$JpQ!%@o$`!#@M$KI!#@M,[fb!#@M66`fa!$i&$FB!%XL,Sfc!%XL6JtQJvQ73fb!#BT$KL!%C-/d!%X'673f@!%$i$5J!%$i+M!&od3`!se&QLK!%$Y/f!%$Y5Q6`!#TL&>!%Bp,2S!#?y%!#C&C^!#C&$8[QH!&3z<a!%YV@|!#B#0!t$&e!t$%M!#7x&HP!t[3!t0-h!%$0@L!t0273!&,6%!sG%fy!#C-$M_!v:1[fJ!%Bc$!%B['!+p@&!%B[$K!%B[,K!%B[5!s:%Q!%BP1L!#ep$N!3_3%NK!%BP3!sH%Q!%BE1M!#ez$NL!#9^%L!#9^3M!%BE4N!%BE6N!%BE4O!%BE$O!#=:1!s=%SNMeQNMQ6[fs!#@C1t!#@C/t!#@C,t!#@C5t!#@C7u!#@C%!'P,%NN!#@C3u!#@C7v!#@C%!%'J%N!%'J4v!#@C4w!#@C6w!#@C4x!#@C$x!v/2!s=%SNPeQNPQ6[fy!#@C$!#@;'z!#@;/z!#@;&2[!s2+!v//!s:%Q!#@71{Q!#@,$!$D`%NQ!#@,3!sH%Q!#?z'!#?p$|!#?p%!-@6%NR!v/4!sH%Q!#?b-}Q!#?X5!s;&!#?J,f~QNAO2f~!v/2!s=%SNSeQNS!%oL'!uL$!%'^'K!'Oy$O1SNT!#?J+!#a}&N9!%o_'N!#9c&!s5/!#?G1B!#Bx'2H!vF&U!v\/p+01C!v#&V!v_&V!s6$!v_-!sK,!v\'HO2SNW!vm'?!%[^'N?O2SN!8an%NX!vp3!sK,!vK-!#[1%NA!vv3!s>-!sQ%NA!#CS%Y!w/+p+01!1%#&zO2SNZ!#CS$F!#CS4FQNZO2SN[eQN[!wB&G!sa%!wM$O2SN\!wO/N\!wO&!wL,H!wL&!s\+BO2SN]!u;&HQN]!wY-!s5'!wY2!s=%!wY']O2!wV3I!t,,CO2SN^O2SN!%_+%N_QN^!wc4I!s;$!sF$^Q2!'Rk1!w;$O2SN`!%-V'N`O2SN!$G5%Na!wm7!sK%!v$'`!v$$!wx0K!t+,EO2SNb!x,7KQN!%1E+N!%1E%Nc!x,0L!so,FO2SNd!x0%L!x05LQNdO2SNeeQNe!x0&Y!#H]4Z!#H]2Z!#H]0!5mo%Nf!wa4Z!#H]5!%^=%Nf!#H]3!5n}%NgeQNg!'IJV2!$>t/Nh!$GLs58!$GL%!#vk'!%J_\Q!%IU&lp+01PO2SNiQ8wfl!vt&!5i9%NjO2QNj!sL%Qfnp+01M!%I[,!sc$fkO2ei4J3H3!#K1$Ji4K3H3!#K1$Ki4L3H3!$EA$Li4M3H3!$-w$Mi4N3H3!$/<$Ni4O3H2!#Im$Oi4P3H2!#J$$Pi4Q3H!#JA%Qi4R3H!#JT$4R!s+$E!s+$F!s+$!#LF~!#LFI!#L4`!s+$H!s+$Ii4S!#L/%!ss%Si4T!s7&!s~%!&V03!#L@'!%2i&[QF?O!,uW%!%}9%!%KP&Ef>Q!%Jx2iQ3|fX!#JK$!%e`+RQNkO3SNleQNl!#fa/Y!#fa/N!%ej-NmO3SNneQNn!sY&Gj!sE+ZQGjO3SNoeQNoQKHQ!%J4$!#Jc6[!#Jc86`!#KQ%QKL!%|1+2Sfd!'9w%!sT0KKQKMQ73fc!#Jc$!#Fx$cO2SNp!%fo,[fe!%fo5Q73!#xU&>QQJrQMl!tY3e!%fa-eO2!#Jl/g!#Jl66`!#x,&!s[%CO2SNqQ!%fa'M!5?/2!#KE-M|QM}QM~QN!,eT&f!#JO$!sr%g!#:-'H!$^11!#JV/i!#JV?I!'mg1Q73!$-d%!t4&z!#f^1|!#f^9K!%Ko1!&P$&!%Ko$L!%Ko&NK!#DL0L!%Ko4NL!#7c%L!%Ko3M!%Ko7!#Ib$SN!$vh%N!&XB4!#J+3S!#Im%!#DB1O!%Ko4P!%Ko$!&Nc5?O2SNseQNs!#cq%!%Ko/!#cq'DQ!#cq$!%Ko$NN!#cj3!%Ko2NO!uv&O!%Ko3v!%Ko7!#IQ$SN!zZ&N!&?R4!#Is3S!#I\%Q!#c`3!%Ko2y!%Ko$!#c`5TO2SNueQNu!#c`$!#I]$!#F|%!#cX'N9Q2S!#IC%O2QNQ!#cX2!#I\$!#F^,NR!uv&R!#FQ2!#IR'!#FC/!#I@%SN!$q#%N!&'z4!#Ib3S!#IK%Q!#bd3AO2Q!#F%1@Q!#Ew&!#bL8ZO2SNweQNw!#@m%!#I6%!#Ej+9!#Ej3C!v='<!#@}%!#Hy$O2QNV!#@p3!#I=+2H!#e>%!vK+!%KH%NX!uY$!#E91!#I,%!vH&!#E9+NA!uQ&!#Hx$SN!3lP%Nx!#E+6E!v43!u#$!#Hh$!#Dl4!s>&!up&Z!#EZ/!#I5-f{O2SNy!vw%G!vw5GQNyO2SNzeQNz!%i2'N]!vw0]!vw4!%iB&N^!%iB'!#HJ$QN!&%04!#HQ+2H!s1%!vw,a!vW&aQN`!vw4!#H7%3{!#H4%!vw+b!u[&!#Gj$SN!%s7%N{!vw7!#H7%!#H%+!u#$!#GW$!vw5!s>&!up&d!vw5M!#Hb+GO2SN|!vz%M!vz5MQN|O2SN}eQN}!vz&Z!#Hb4[!#Hb2[!#Hb0!#Gr&~!vw4[!#Hb5!$2,%N~!#Hb3!6=a%O0eQO!'k-C!#H@u;N!$hf&O1!#HC+!%Rf[Q!%Ql,Rfm!#lD$m!vR&!61X%!uw$!wf%Qfmfop+01N!#H@'Ni!#Cn$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#GP~!#GP~!#GPI!s+$S!s+$!#G:D!$?p%!#GD$!+-2%S!$?X&!#8R$!$,+$!s3,T!s3%FYQ1>Q73faf0!#E~$;W!#A7+c!'9]-!{[&!sR$1!sR%DU!sR/3O2SO3!sU5?f2!&'J$5E!sU,Af4O2SO4!#B<4df3!$%s%@!$%s'!'V$%f4Q2Sfe!+h?$Q2[!s1%SO!'Qe1!s<$!':v%!t?+ff5O2SO6O2SO7Q3{QO6!';3/FL!sI%Q3{!8;-%!#5>$f6Q2[fgf!s_$!-G=%O8!#<e3!sG$!t|&6Q2HO3SO!&p,'Sfhf7!#<p3!s:%HC!#5/'fif8O2!'T~4f8O2SO:eQO:Q6[fFf!#<`-!8:S$3SO;!vL+!%jW%f!%jV$f:O2SO<!vO%!s4$!vL1!2JE$3{Q!5l1$!vS0!886$O!&pa%O=!7:O'!vP&!sF$Q4!$Bm%f<Q2[fIf<O2SO>!vI&>!vI4!sG$!ty&!#|+%O?!vI,Jf=!vI4!s:%!sY%=!sY&!#cS,Kf>O2SOA!%k&4!s?%BeQOBQ6[fof!&rG-f!#|j%OC!vY+!%k:%f@Q2Sfpf@O2SOD!vY%!s4$!vY1!s9$!vY&@!vY2qfAO2SO!&r%%OE!7'%'!vY&!sF$Q3{fA!z'/BQ2[frfBO2SO!5YN$QOF!v`4r!-i,+f!&%}$SO!/<w'Sfs!0cG$!v`0!s:%!sY%!&T;$SOH!v`,tfD!%ki6fDO2SOIeQOI!-Z/8!#:V%!%WR1!'Z['!t5$JQ4I!%W`3SOK!#\i8`!62R'8d!62H-SOL!5e38cO4O4SOM!'XOZ!'QsB!0J5%ON!%U%$O!-_?,!-_$X8?!s{'!sx&P!'RF]!t]Fz!'RDC!t]1Q!t]~jQ!85HB!/w`$!t]-R!t]H!x4@r!'Tv3!2dA%OS!%[[N!uS/!t>?=9Q4sQOS!'Q7/SOT!%[Af!-dT0SOU!}N?!#4H$2O2SOV!0O,$3{!2[d$!#3T'?IQ1If9!s?%4!s?/HQ1If;Q3{!2eG$!s?+!#3J$3!#6#%!2\,$OW!%cz%H!#3Z&=HQ1j!1P9%OX!#3^&!s+/SOY!s;2!%\LG!-es0SOZf0!#6s+wfFO2SO!3#4%!s:%S!s:%\!s:/v!s:%]O2QO]QO\fHfFQO[fwf5f;fAfPfY!1OW+!uF$1ifv!s`%EO2SO^O2Q1jfEfGO2!'M?&!$2v~!$2v2A!s+$!$p6%!tq,aQ2[!#CQ$!tn%0!%a<%73fbf1!#b9$!#C;-d!#C;$!6M`33fbf2!sU%!#C;-d!#BM$`!sU5@f3!$-H$=z!sU,B!#BQ$a!#Cj4Af4!#<v-!8Pm%!#<s&!#yA%f5Q2S!sk%O2QOa!#<j0!s>$Q?h!#<c/C!zL%bO2SOcQ3{QOb!,Db$!s^&FL!sI%!#C^%!#<f+7Q2[fDf7O2SO!+sN%Od!#<f3D!#C81SfEf8!#<Y3E!/#V+f8!#<Y%!/{M'!#CE%SOf!$\;4!s?%geQOgQ6[fjf:!vC/!&r`%Oh!$\F2f;Q2Sfk!#Bz$Q2[!s1'!vL/!s9$!~n&;!#@81l!#C7$!$q:%Oif!#\x1!sF$!#Ce%!vP,=Q2[fmf=O2SO!#hO%Oj!vP4!sG$Q!#C2+Sfnf>!vP4!s:%!uK%>!u]&!$qm'!#C<%SOl!$\m4!s?%meQOmQ6[fqf@!vP/@!sq&n!$\x2fAQ2Sfr!#Bq$Q2[!s1'!vP/r!#B~%Q!1}F$!vP0s!#C#$!$Mn%Oof!$Jt1!sF$!#CU%!vP,CQ2[ftfCO2SO!,Bj%Op!vP4!sG$Q!#Bz+Sfu!/\s$!vP0!s:%!uK%!&t`%O!/{u&O^!$]74!#4d$reQOr!#9#>!#Bs,!#B/[!#AWG!#?K~!#A&$!#B41!#<lv!vh@!#<_+5!#<_:7!#<_/!#;Uf!#;R-TfGO2SOs!#;>-w!s:%t!s:/x!s:%uO2QOtQOufJfGQOsfT!#;R%RfZ!#;R4SQ!#<?$jfFfI!#;I~!#;I;!%+M0!th,>Q2[f>!,@s$Q1jf1!#@$%73!#Wu$QNp!#:r+O5!#:i4cf3!sL%!#:i-ef!+d\3Q73!#:f%>QQHyQOc!sD06!s[&Q6fQHE!#40'!%~h%f6Q2Sff!#:;$Q2[!s1%SOv!#430!s<$QH!#Wp0g!#:E$!$ZW%Owf7!#4+0!sF$!#:s%!#4++8Q2[fh!#Bn$!#iy%O!#iy3!sG%Q!#:M+Sfif9!#4+3!s:%O;!#7I+jf:O2!'Xe4!#Vz$yeQOyQ6!#VM%!#7F+!'&-$!v9+!#iE%f<Q2S!#U{$O2QO!'$w0!#V;%!#7=$<!#7=1J!#:+$!'0d%Ozf=!v71!#VD$!#:Z$!v7,>QO!-8x%OA!v-4Kf>O2Q!#:'+SfLf!$;f4!s:%O!#Zh,Mf@!7C~$!v-0!s<$SO{eQO{Q6!#9m%!v-,A!v-1!-ef%fB!#U&$!$B%$O!'7J1!#9a&Q!2+v$!v-,O!&`w%Opf!&Y}1!#9X$!#:/$!u},DQ2[!#9M$SO!#{Y%O!'3[4!#9n$!#9a'2S!#9Q$!v-2v!'qu,E!#:<%!%,M&O[fw!v52!#I+%~eQO~QOUQ!#IJ0xfHO2SP0!#4b-U!s:%1!s:/y!s:%2O2QP2QP1fIfHQP0fx!#4v%Qf[!#4v4wQ!#5c$jfGfH!#4v~!#4v<!&;:/!th,bQ2[!#HT$!tn%!&4'&!%9@%j!4<%%P!3;W+f0!%mD$O4O2SP!&_,%P4Q1ifdQO`O2SP!#4s%!-@R+!so%6O2SP!7k^+Q1jf4!s;%7!%:2+!sc;!t<$!%;q,P7!sf%7O2SP!'64%P9!%nD,D!,uR%P3QP!-O~%P6QP8O2g03M_SP:f5f6f3Q73!#Kg%P;QLKQ=zQO7!yO%!s+%SP<!sJ%!tQ$=QLKQHy!{e'v!#7T0SP>Q73!#KY%P?Q>sQ?!+J`&O!'DP2P@Q6!#Jk&PAQ6fQO9!}M+!&y3%f7Q2S!#J0$O2!si$!{<'SPBQ6j!#Jl%PC!}S&!s3$D!#4^/Ef8O2SP!#aY%P!s5$!tX'SPFQFL!sI'G!#7h%!}e,9QO!'mO%O!'mO0SPHQFQ!#Jk%PI!#7L+O<!}\-SPJQFW!#gC%PKQO!%%P&O=f!sK-!-BQ%!#g-%PMeSPNQPMQ6!#JT&PO!v<$?!v<+m!v<&=Q2S!#It$O2QO!%`c-PPQ6j!#JX%P!2FC%!#f]$!v9-nf>O2SP!$%U%PRf!4Cw,SPSQFL!sI'T!#7j$!v9-?QOl!v9&l!v92UQFQ!#JT%PV!#7W+OD!v90WQFW!#f{%PXQO!+p2&OEfq!sK,!%:Z&!#ff$PZeSP[QPZQ6!#J=&P\!v9$G!v9+!$R{%fCQ2S!#7'$O2QO!-pF-P]Q6j!#JA%P^!v9&!&Q8/O|!#7|%|f!$Rs,SP_QFL!#7d%P`!#7u%!v0,EQ!#WW$JQO^!v02aQFQ!#J=%PbQO!%=s,wfF!#8#/SPcQFW!#7S%P!&C7&F!sH$!v@'u!$S$+SP!2GD%!#E7%PfeSPgQPfQ1!2DgV!%<B,!2D3DQ1>QIP!2Cn1f0fIf\O!,{+$dQ!2CQ%!#89~!#893!&LG/SPhQP;QP<QP=QP>QP?QP@QPAQPBQPCQPFQPGQPHQPIQPJQPKQPLQ!}4%POQPPQPQQPSQPTQPUQPVQPWQPXQPYQ!zE%P\QP]QP^QP_QP`QPaQPbQPcQPdQPeQ!wO+1!-rRV5!1vo+!-rRJSPi!t=&AS!-rI7SPjf0fLfK!-+U+Q1JfJ!-r>'!wo~!woBO5QP:f6f4f3Q!wz~!wzIPiQ!vH$JfL!#E5$!vH'KfI!vH~!vHKO4Q1ifcQO!1X~$6Q!&0c'!#Rc$!&0N$ifdQO_O2f2O6i4U2E!$M-$Ui4V2E!$M,$Vi4W2E!$M+$Wi4X1!$+&$!&@0$!%T|$!&BlM!sb$!&Bf-QM!#?U$NMf1fJ!%Sa%!%S6LM@QMAQMBQ!%R<7MDQMEQMFQMGQMHQMIQMJQMKQMLQMMQ!%OX$MPQMQQMRQMSQMTQMUQMVQMWQMXQMYQ!%Lt$M\QM]QM^QM`Q!%Kai!%k^f!%Ka,!#qDY59!9$5&eO!2I#'Pk!#ZtB;NQPk!+Bo+!&_`h>m!'j&%=uQ=!%Wa+!s+5!#Z,<`f0QMeQ!%MU%fgfUfPfOfVO9p!}U&I!$nw$ff!&?A%!%M`~!%M`o!|$~!|$p!{z=!$]-6!%}i%1QLq!'rQDO1!{UC!214,?f!&_JZG8Q1IQ;WQ<!#kf%DUQ3{f!3B3&SPl!zNAf0!z?+Pp+01O!0sJ&!#Dk'fM!#UM$!%'g$!zC~!zCsO4!+1^0!s+$!3`k,SQ!&S<,HO2SPm!vQ%nQ!&S3,1ifRQ2[fRQ!sE'oO!&S:,PnQ!&S$,!sB&!tN$!&S$H!%p0+>!039$!&Rf,1ifNQ2[fN!sB&!t&+!&Rf&!s2$3i4Y4Hj6!$ah$Y!ub,!&R_&pB0!s>$!&RYD46!1,XC!&R,74!&F[$^QKq!2/O1@u!%jA%!2/L,!&J4&QQ1WQKpf!-D1&!sw0!,YL%!-_b+3!sL%4!x;%Ei4Z2!&&#%Z!s^,!6`/55!t+&!6`/%i4[1j!s]$!{$%f!s+$F!si,!-FTU!ud&Df`fbfJO!6_]2Bh!uz5Bk!uz-E;!uz7!-G,9!0?K&!-_N,3W!s+$X!s+$!xW$3!v2/F!ts%!5o],!-$?<!5m}+P!#a?%Pp!$Jk&!-$?=A!-$?'P!'r|$40Q!-$4'!s9%!{<%!-$44A!-$4GA!-$4'PrO2Q!s'$!vq2:Lf4O!5qb0\!t>$O!sp,cQ9Af6!&Lw'P!#oL%Ps!,&?$!wM2!vuA!5pz8!4<c3ZfY!#_@$tO3SPu!w=6bg03P5SPv!8$/$O3SP!7Rb$P!-0:%P!-0:8!uN0Pvf4!8&^$!sa%!-0C2OO2SP!#nX&P!-0F0!sm+d!28y%P!-kz,dQPvf5f4f3O3SP|!s_&P{!wp,!,Yi,eQPv!:`:%!tV&}O2Q!s'$!{g54O6SP~!ww0`Q8wQ!-$@0Pv!:]h%!-2-%SQ!#fQ%Q0!-$D$!w{Ki4\4e2_2pB014\i4]4e2_1!s4$!#Cp$Of!878$3!xC,!wv<QPSQ1!wv+Q!th&!'EZ%Q3!wvEQ1!wv0Q4!wv'!wk+!s9%!w,+!wZ1Q1!wZ+Q5!wZCQ1!wZ0Q6O2Q!s'$!wDEQ1!wD3!33K%Q7!wDQ!w<%!w4838!w4CRkSQ8!w4,!9m$$Q!$J^%Q:!w4F8!w41;!w45;!w4?8!w4,<!w4D8!w41=O2Q!s'$!w4F8!w43!$L=%Q>!w4~!w43TFSQ?!w4,@!tX%!$-U%QA!w4F?!w41B!w45B!w4??!w4,C!w4D?!w41DO2Q!s'$!w4F?!w43!#9u%QE!w4l1^Q1<!s%$!#8p<\f[O4O2SQFO3SQG!w\6dg03UaSQH!vv%f1O4SQ!&Gt$Q!%h[%QJ!w^7!vJ2H!vw%!:nq$O2SQKO!#8t/B!s;$!7rw%Q!sD%!w>+>6!sr,fQQH!w>%f3O4SQ!87|%Q>6!sU+!w22H!:q{+!tI%NO2Q!s'$!#=]2bf4O6SQO!x,0!-4y5QH!:oS+!x/'!0W3%QP!-5#$!#8iL^2e!#8g$!#UE$!-}3$!8=j$K!8>6%0O4!x='>Q1<Q!wp<W<SQQ!wp/!-j0$Q!'Wk%QS!wpFQ!wp3!,?N'!we,T!we?Q!we/U!weDQ!we3VO2Q!s'%!wOEQ!wO5!/i=%QW!wOQ!wC-M!s+$L!wI3n0112201!-L&$D11!6IPG1!6IP82!6IP0f0f=f;f:f9!8Cg$3Uf4f0f3O7i4_3E!-P`$4_!/,67!#I%$V!#J--=Q1Cf9!-No/QfSf;O3SQX!-Q$~!-Q$Q!9PR5QX!-hB;{!5mX[QfSf:!5mXN!/$'$D!98\09y!-J[6UfWf?!-J[0!-UG1f2!w9~!w9ef2!-`r;>!w8Y<E!w0N!#:11Tf!4W%$QYO3Q!-YM$2!/#0$!-IR>Du!-IJ/!wG$A!uM0!-B{,!-Da-!3Mh%QZ!,|+,Q[!'%++Q[!s9%\O!-IR+Q\O2SQ]Q2Sf0!s3&!,Mj%gQQ]Q!s3'!-IR5!sm$2[!s]&O!-Da8QZO2SQ_!tR-_O1SQ`O2SQaO2Q1vQQ`!-IRCQ!:b3%!-IR'!s7%O!-DaD!-O'9!zg~!zgC!x51!~6-[f]fDO3!zdP!//t/!-[?$:;O2SQ!/#q%Qb!19U3!-K_;Zf\!tN$!-K_-!z:$D!z+9!8R>%Qc!z+/d!xX-d!s9%e!z++3QQeO2SQfQ2Sf2!s3&g!z++fQ!s3'!z+4!s`%!{J%Qe!z+=cO2SQh!tR-hO1SQiO2SQj!z+&i!z+=3!t9&j!z+'!t@'j!z+J!#5Y~!#5YKQ1Df\f^fEO3SQk!#5e2!vy2HQ2g!4di$O!0ek;!sY3!#B+$!z`5!#5T2Yf!4bc$QlO3Q:IQ1!-]Z0^f`fG!-]Z8`fb!-]u+!#8-0!0h<Eg!0f<%!uGM7!uG:!#bQ$!|m$_!#DK%B!uH$!&9b%Qm!0:f&!/9`;!uJ+bfdfKO!-ZM>!u@7;!u@Nf`f!4cT$Qn!u,+aQ!#]/-h!0^j%Qo!s:/!#K<%SQ!$W}%Qpf`!uL4!#353efgfN!#351!u87<!-CX$O2Q:dO3fXfQf>f=fbf<!-Tl'!'mR&@:O2SQ!7#^%Qq!$9u$!sX$4f!$Of$!sX'4!0%Y$!/2v$3!}e$!'7M<!/;0-@QBbQBcQ!0hU;@f@f5!sB/0!/9tN!uh$?f!wK$!4_x$;b!0fh,Qr!4>/0!0fe8gf@f5!vR&;!/:[$BE!sh&2HfhO3SQ!1XK7g!4d'%Qt!4:>/8w!4:;'Q!2k|%Qu!4:3;2g!4b=$!4:',Q!5ct,2HQ!sk-!'3c-3}!tM%Q!0]L'C!0eQ,QtfCO!0eQ-C!sA/8!#V;$Q2g!4^p$Q1!0[M8!$zbT!vw$3RO2SQvO3SQw!sH&84Q4JO!30b&SQx!si&!s/+!sr+!sY+4GQ4X!sY-y!sY'!5eV,!,UGDd!&z=/!'~'0!$|3'6!${_%!$`SC!0g3PxQC3!0]K=z!$x&C4sQ!7z2'!'eIFC4!sHCBz!sHC!%;'9;N!&|k;CQ8F!,~7^FQ4~O7SQz!sgZ!,N19;O6SQ{!$}eD6!w&/!tQq<O6SQ|QA!4[K-!0`D&O!'WEi2!48N5i4`4__p!'O_$`!~,F0Q1If6!0`x&f!%qG&1!:'K$O2Q1J!s3$2SQ}Q@n!'kH+HyQ8!+CN$!3L6$<O2SQ~Q!31@&!30b$R0!s}%@!#49$9O2SR1!sY%8NQ?!2]L,!s+H!$fiU!s+$cpB114`!%c>$I!/`Z$1Jf>QBKO2QDWQ1J!1J[$Q3{!4k3$f=QBKfHQ?Xf3Q8wQ?X!sR$f4fTfUfVfX!uW$!$yO$di4a!%_D$!+,j$4ai4b!s7&!$=0$bi4c3z!+wA$4cpB213g!4:^P!/G>i!#?;'_fafHO3SR2!#FX/!#C736!#H[$!#A50]f\O4O2SR3O3fRfKf8f7f\f6!#>t'8QB!#`w%B2!$UP%!#>t;f9!#>3L!:]@$QB!4Q,,f8f^!#>$B!9CB$QQn!/T[$l!#=y+aO3SR4!#=y4f<fb!#=o0QqQC\O2SR!&=C%R5!'K>%R6!#=r4f;fa!#=k&f!#eV$!#=j&!sf-!#=j,SR7!#<u4Q!#<f>RQ!:J@+R8!sE&R8!#;g-SR9!#;f'!1Z[D!#8nx?A!#6Z]?A!1Zra5;!#6}1SR:!$AK_B!,\Z9K^QDiQ;WQ40Q5EQ=!1s8%IQHy!%F/$!0p9%5!%Gz%1IQ=zQ5GO2SR;!yV%SR<!$B-R!#5>$!#5+$@Q:!&o4%:!'='%R=Q:sQ:qf?Q8w!4xh'R>fL!5?N%!0pP%i4d!#4[$!#4N%!&xL$afb!#4B,b!#4NE!#4H/!$2%72!$2%%!/S`4!$48cTfV!831$b!#YJ1>!#V%7!#V+00!#V+~!#V+':2!#cf:QDvO3Q<E!sU$\Q:4!#TU/:>!#TM8!ss;!/d]/!$4-$:!z#$?!#4$%?!/d]$SR!:Z7$!#SU>Qk!#SM<!;=g8QP!'ZG+[Q8w!1NJ&SR!$sD%RA!1N1'!#RS:R2!#RK?f!73z$R3O3fQfJf3f2f\!/$2/?!#Sg%?!7T<%!#9t=4!#9tM3!#9t43!#9tE4!#9t1!#9g77fbO3Q!#9C76!#9C,7Q!#8xC!#8D~!#8DF?AQ8C!#J4^C!'?_$R!3oH+!#7\~!#7\%=z!-IN%QGBQ!#71`;Q:sO2QR=!#6s$f:QR>fK!#6s0!#6h_!1Z4-!#D2]Yf[!7=;$!$CD/=oO!$CD3:C!$CD,R@f!/d{f!$Cz>!9AN%!/|L2!s^%!sX8!$Ft%3U!sV'213Wp!$KQ+Y!#^8%9\g03XWSRC!/dm/Y!4VZ3n0112R01!6f:8f2!wW%3Zi4e2R!#I\$!74<&!$Cv&9\f3Q9EQ1LfLf1O2SRDO3O2SR!$1,%RE!$n[$!s^31LfLQ!$AI%R!%WD%RF!sR&!v$,4^i4f2e!$=h$f!s>$!$=h5!xF&!75%2!7&T@!7T#k!t5Au!t5n!7T#L9C!7T#D9C!7T#_5eO3Q9FQ9HQ9JQ!7'5?!6nz@!wOm!t5@u!t5~!s1%Q!6yQ&!;L[L!x>L!tBC!;K,M!uUc!;JeM!yt]!6s>61MhSRGQ12!;QU$RH!s<%NSSRIf1g01OgSRJQ9]O1SRKQRJQ9^O1SRLO3!#4B$!5ib%RM!6sY@!/qS@!zmc!0al_!tT%i!tTe!0ah5RGQ!vq$QRIQ<M!v]$jO1SRN!s1$lO1SRO!vh'!$=&%RP!04L%RQ!#Fi,!04LV!uFN!0az5!u16tO1SRR!s1$vO1SRS!u1'!'H5%RT!3Y`j{Q2HQ1wf5Q2nO2SRUO!;^C&4Q2pO2SRVQ!;]h8RUQRVO!#~H30!uo+!2<<0!v@7!3YYf!u7':!u7&W!u7+9!u7&X!u7;WQRX!u7c!0dH4!x=5:!~O$Y!s1$:O1SRZ!x='!%`-%R!5`<&R\!#OW=!3YLC!v%';!v%&]!v%+:!v%&^!v%;]QR^!v%M!2AP0!ul;DO1SR_!s1$FO1SR`!ul'!&QE%Ra!3Y?P!uU'<!s:$>Q6BQ2mf2O1f!1bK1O2SRb!ur+;!sU0!;f}5O2SRc!v7;bQRc!v78!2C=5g!#\+$SRdQ!24|/g!3N?$!+8~01g!48-$!+8f2!ua0!s:%>f!1x#'{Q2!5XV$ReQ1i!7\$%f9!ti1!s63O2SRf!v-+B!sz88O2SRgQ1i!7]B%f8!sz28!sz5h!vS;fQR!4nm51!0jA8!yP6[O1SRi!s1$]O1SRj!yP'!/'b%Rk!3Zo/4g3CeqpB114g!+:s'1g!+QI$SR!9g;%Rg!w\0Re!wV2!u}$;O2SRmf0O3SRn!w]<F!va,i!7]V%f<!v>5o!w:+E!w2&RmQ1i!7]m%f;!sX5p!vp;oQRp!vp9;!0b/+f!vp=pO1!s-$r!#}0%2SR!$,3%Rqfe!vj/h3C!<FY$4h!vj,!v:$:O2SRr!vk&r!vk&Rn!va3=!{:%SRs!v^<IQ1if?!$x_&RtO2SRu!vI&H!vz/!/`H%Rvf>!vK5w!;i_$Rx!vN6tQRw!vN9!2>T/!vN;;B!vN%;@!vN,y!vN&yfh!u,%z!vQ'i4Chi!v_$4i!vR2<O2SR!+8G$SR|!v/<HQRvO2SR}O2SR~!v$&GQ1i!/h3%O2SS!;qD$SS1!ue6}QS0!y5:kO3Q2=Q!v~%R}!sk&!yz$!+Fj1!t['JQ1i!/a#%O2SS3O2SS4!sd$t!sd&5!+F{6!se'LQ1if!,Yc&SS6O2SS7!uI&KQ1if!$`>&SS8!sv&9!+GEGwfMQ1if!,Yg%S:O2SS;QS!;Sr$S<!ur5!/]^/!xY<~O1SS=!s1$|O1SS>!x_&S!#ed%S?!2BC%S!#ed-C!xW+!ur+S8O2SSAQ1vQS3!uP&BO2SS!4qM>S6QS!#v2$!/\sB>Q1>fMQS:!v-'if!,H,%SDfN!+DcE!sM%!+DcjSSEQS<!/Yx0S6fkO3SSF!+G:COQ1i!8d&&SG!uH,!'HU%SHf!5M0F!sM%!uHm!5W^5fNQSDO2SSJQS!4v6$!/W5/SJfmO3SS!&S'&1wfOQSG!/Ug$SSL!'jk&wfPQSHO2SSM!s6$!sc%M!/W4/!z`;DQ!#4;$1Lfxf]O2SSN!#4D'S!&x3%SO!-zi%SP!#hn-SSQQ!tS+!tI&IQ1JQ1wfRQ1if!5]<&SSRQ!sr-0O2SSS!#{B'STQ@7!~@,QQ1if!7^#'SUO2SSV!{]$M!{]&W!+Fy0SV!#5X$SX!s7'W!s7&YO2!sM,!|U&R!+D2&SZ!s?'vQSU!;}V$!s?%[!u=,SQ1i!/$\'!vb=O!vb+yf^O2SS\!vb,!vr$^!uq$]!tM$SS_!+GS-!un'TQ1if!$iL&SS`!t]+a!tv-`!tv/b!%[f&wQ@[Q1i!#av+|faO2SScO2SSd!sy+e!wh0WQ1i!%4S'!wZ%fQ!6{c&VQ1if!,6'$!sb%g!wu&D!38R<6Q27Q2rO2SSh!&aJ'!s7$!%Si$!u1$!#jq-SSi!&aN-Q2r!'I53Sj!&aR/!sh0!sF$k!|Z'!s%-!6Tr~!6TrT!6y7+0Q1!8xD'O3SSlQ!6yB-!8uE'!sE'm!&5F&!t,@Sm!sl-}!6U<&J!5SV$Sn!6UA~!6UA1wf2Q1i!;<=,w!8uH&!#6t$oO2SS!#w@%SpQ1wf6Q1i!8%$%!s$%!$7VRf0fRf!75N+p+01D!#Aw%Sq!s=2i!s=%rfSf]fNfOO8SS!+d5$d!s+$!+{[A!~[<@Z!~[%Sc!~R,tg03ZeSSuQ@ZQScQSe!|E<ShQSiQSjQ!{18!$1m4:v!+t%:GQ:x!+t%>!{rF!2b~R!z5&yQSnO3!3=33AO1O3SSv!{-'!3=30!tQj!/M/%!|T2}Q!9@-0;UO6SSw!$2iZ!+sSD5!7+3H!+~s$!+t$+SxO7SSy!tfx{!,$-0BzO7SSz!#4z_!w3%SlO4SS{!#4KFlQ59Q!xp+!%Pca!9'H@^!#I|%3Q!#3p$|!#;q+!#>@0|!#</'}Q1IQ=GQ1Jf3!$?N%!6$p,6!s7'!#9r$S!%=w%S!#SM&!#~b7!#4gNSf\f]QSqQSrf7f8fNfO!3W,F!#4@&g03\LSS~!uz->Q1wQ!+cP/!1CO%T0O2ST!'wN$!sH%iQT!87S+jf0Q2}O2ST2!%jF$012LQ2}!#4d0!#=w$vO2ST3!#=w,!s7$!/ID'}!#=z1T5!#=z0v!#=z3T6!#=z0}!#=z1T7!#6/A!%e1>!z\?;6!&K7+Sl!96T&!#4p&RHO3ST8QT8!#3O-!+6iSw!3J6%T!8<D$wf0Q1i!92w'Q1jQ2}!uj$!%n_%!yQ+f0!#:_/F!$[O$ST!/YR0Ff!9-V%ST;!yQMpB!,7H+O4ST<O5!$%/$3O!s+$!3EtBC!+wmC!1,+@S!4U72E!:dF/!%Lf%F!$,L,S!$,L3ST=!sz%!$<x%!2bb4!wn%!$/T,4i!tN&R{!3`C$T!$dV'!#Y'&!#Xn$:u!#K1$T?!#X]7:u!#f38!#X]0:o!sk&@!#X]4!#XA$;l!sH&A!#XA5!#W}$;!<J8$STB!#WlFS;Q;tO4O2STC!tm5@FO3Q!#Vf<!#V[$;i!t?&DO2STE!#V[@;y!#V[Mf!sD%>f!#VOGf!#VNh!$<|%STFQTC!#VN0;tfkO3STG!u1,!#TR4SJQ1wfMfCO2STH!#TQ-SK!#R[3!~P'PfFO2STIfoO3Q!#S:1TJ!sN,OfE!#Tz%T!6`&$>QTIQ!#Rn$!#RR$TI!wT&L!#RR&!#RD'TL!#:d$TM!#:D$!#R--1wfQfGO2STN!#P?,TO!sN$!#QB&1wfRfHO2STPO2STQO2f0Q!#P|-1wfTfJO2STR!sl/S!#Q,%!#P^'!#PF-!#{;%TT!#P>C!#7n,!$gTK!9oz,:xO!4pw4STU!#Fm~8K!#@]/!#FOr!#B1&!#GNw!$g;%JO4STV!#ES$TW!#G>$TX!#EVZxQ;1!$C/D!#SG-z!$cFu!yT;!{/+8g!#D:91w!#lx$!6&2+!sJ0g!#DE$!s:&If9Q1Jf6f8O2ST!#\J&J!&7&%TZQTYO2f<!#DE=!#DKI!s+$!$DA,!#Se&]Q1if!%AD'1wQSrQ1iQS!:G='T!#~0%T[Q1wf\!1,1$!s9$fSQSqO2ST\fRf\!#EJ%Sf]f7f8fKfNfO!5u~6p!#>}9QStQ!#R:Q!wk<!}h~!#QW-8J!#QW$!}s1ST!3']C!#PCD!6#<V!}A&!}>&^!t[&_!}>]SxO7ST`!uDDz!}A~!}AG1w!&AH%Ta!#9J-bQS}!}+,!,P%$Tc!}/14!}/%dO2Q5F!|v|2HQT!-;Y%T[!#OP%STeQ!|H$!#Np2!|HU!#H9~!#H97T!4:5%!#GTV!sR3!t5%4i!sP,4!$<I$^QRr!t5%!#}Q1!#}=:;lO2STfQ!#|M6;l!#|M70!#|M&!#{a&p!#{Y&!#{A::oO2STgQ!#zs6:o!#zs7!#I<-TfQ!#zh<;iO2SThQ!#zL=;tO2STiQ!#ywHTH!#yc&Tj!#I1S!t?&yO2STkQSBO2STl!#I1=;t!#xf8SEQTj!#GL&!#vgFf!2Ey$>fF!#vQF!sL%!#IJlm!#vP6fDO2STn!#vO7TnfmO3SToQ!#H?/!#tu9TP!#td$!#tZ,Tp!#tZ+TNO2STqQ!#t>2T!,Ef$STrQ!#t06TP!#5L'sQ!#sr/fIO2QS]O2STtQ!#s'5T!#tj'TuQ!#r\'!#r52fM!#r,%TvQ!#qmE!#=:3!#7g5!#HU2!:9H,OJ!#HU5!%/}7!3Ah$cO4f5Q4!5:?E!#<ESAQ!#e2/!#<B%!#=Ut!t6%!#fo+!3PDF!#H1\n!#H1G!#Ho=!2f7-!#>2i!&j}I!zy+Df4!#HL4D!#^U$x!#Z$%y!#>=+2f6!#HC,8Q?!#R@$f:!s0$!#>8e!&kS3!#H0'fSO2Q!#Gm1Q1i!:m'%!#Gu+]QSrO2STzQ!#Gx1EfH!#Gv~!#Gv-!}S:!:IZ'W!%;d,IO3!}^K!'m++?a!:By,9!-9g/!}uE!}/|!3ZMP!#Gz,AP!{_R!&?k-!#8$$x!zT%!zk13!zk&f5!zKF`f0QTefR!yA'!&6'%!#Dk~!#Dk^l!#Dk\Q!#e34TgQ!#e$6:o!#e$%ST{!#Bm?!#dx6ThQ!#dm7TiQ!#dbHTH!#db'|!#BWSTkQ!#dW$}!#BL@!#dW7TFQT|!#BL&!#be-!#@g4TnQ!#b\0!#@Q1TJ!s51pQ@7QTqQ!#an+TrQ!#a`&TsQ!#aA$TtQ!#a,%TuQ!#`f'!$2m$SdO2ST!#sc$IQTvQ!#`a9!#qE-!#4Z-;9Q;?Q!$&@O!#5\-T~!t4G!%?D;!#ao4!7};'!#@\6U!,vqD!#@S'!7Yb+!'F2'U0!#5dC!#VfC!6x\D!2~&D!#UVD!%J0<!3/5G!7yWG!#~,,SU1!#?Wa!%E:5!xc<!#7:%vQ;=!#`~-IQDUf5O2SU2!s3&7O2SU!#VW%TZO2SU4!'A<$!s3%5Q1IQ!7yE'!#UY%U6!#?]]!%DA5f0QTzQT!t4$S!,M+$!s1$!#`[$!#?:,7feff!#?8T!#~U0!#~9$T1Q!#}w0H!|s0T3QT5QT6QT7!~5<!|m&!#|`e;!5ph'u!#|RTSU7!uV19!uV$!;Mp$H!#|>7SU8Q!#{j\!#<g~!#<g6}!#ZT~4h!sJ:h!sJ-!2Mr$^QRl!,v18!#YY$VO2Q1vQ:T!|6&Q:a!$bk5b!#=Y$!sZ&!$l4%:!$l&+!#YX6:c!sM&!$H&$!#Y];:g!sN&e!sN0!#>1>:uQ:!3q<$U9!#?W5!%HI+g!$]J<iO1SU:!s1$kO1SU;!$=R%U!-um%U<!4iO%U=!#>{:!u6&e!u6&!$fd&SU>!#?3=:gQ:eO4!6|~D;f!#Y/:QU9!6z>&:h!#[&=;h!sh<T{!6v{0:o!6v{,;lfhO3SU?!#?w%;i!}_,;i!%c9/!$XF;oO1SU@!s1$qO1SUA!v}'B!v}&B!%c_5!t@3IQ1JQ;tQ!s[-!,p41TkQTD!#Z]1k!#Q`-TD!s4$!#Ze-Ti!sG0B!#9]'1JQTH!uI<A[!$Cn$>^!$Cn'U!4z}$QUCQ;tO2!#[74n!#S=1vQTn!#:y,!#C6'!%Uu%SUD!un,TNf!'+C'TI!um+D!#8%A1!#A|?!#Ai+T!#P^'SUE!sP&!s/+:!%da&:w!%da;!#rLXTW!#O]0;!$>K{g!%\f$!#5S%IQ@n!#>]%FQUF!#V1+!4n/$!:Bk+Q1w!'X^$O!$=y:!$=sFJfTQ@W!$<v+{!&7~$SUGfKfUfCfFfG!&i-&p!#:k9!zH<?W!zH%B!;uG%O2QSuQ?WQBJQU!y6U!xm5!yH+84!$Jr-!$K64v!#HF5!y;R!#H$E!$J1a4}O3!$'xbT^!#WTG!$I@D!#wg,!#H&c!{i=Tb!#460a!#460Tc!{|+1J!'LN$Q!#w>%Q!#GN_!{g/KfTfUQ@WQUGf5f6!{Z&!#CGAQ!$FM4?TQ?QO2SUHQ1wQUH!#G%3!#FuFU7QU8f0QT0QKy!$?-%!#DtG!#DhU!6yOX!#Dh&U>!wb%!6yO-U!7s`8!#E+Ng!#D`9g!sP%!#@:&!$sB3?!s:$>QRdQ2mf5O1f5!$v&3UIO!$z%&>!sU04O1f4!sU5J!#Df'!#AQ0UIQUJ!#y/9!&'g-!#5n:>5!#5n%3!#=8+!<'[%UK!&+/-e!%HN'!22KuR!6|8~!6|8MRQ!tV8!2Jl{!%D3b!%=Sh!tTc!%=SA=^QRNQ!%=C'U!+lE%UL!$A-%U!7HI-!%=CV!u6N!%=CA=^QRRQ!%=3'U!,D[%UN!%=3i<QQ1vQ<S!~''<T!}m4!%7E/0!%<Y~=Q<V!t]$!%<='<Y!t]_!%<#@=^QRYQ!%;o'U!$u1%UO!%;o%UP!v|-!%;oR<]!u?$_!u?+`!u?I!%;=A=^QR_Q!%;,'U!-rb%UQ!%;,O<c!tk$!#TY&Q<f!#V+5!5lh5<hQ1vQ1i!0KA$!#V69<i!sK&?f6!sK+!#V43<j!tQ$r!#V+<<m!tc6!%8%@=^QRiQ!%7q'U!+qC%UR!$^~%US!v?-!#U[/<p!u'&!4X/$!#UY&T!#BN$<sQ<tQ<uQ<wQ<xQ!7lQ'!7lH$!7l2,!ta8U:Q!#W>+!1IX%UU!2q-5!7l#7=2Q!s[-!#S?1BC!vd${!u#$SUV!#SJ&!4Jy%^QUV!#S?3BA!#R'1=4!#R',!tC&R!v|:JQ@>O1SUWQRJQ>XO1SUX!uQ'!4/@%UYQ=OO!#SM0f?fJ!#SK3=S!#SK3=!3H],1ifMf!#sB$!#SF%1i!5iX$!uz+D!$b1;=<Q=Af0fGfPQ?QQ?TfFfQfBfC!7Gm6pB!#Nm?=^QU@Q!#XJ&g03\fQ;oQ;qQ=U!#Tu_=5!#NS<!-h&,!$rcW!#mR9<8!7gy^=BQ!7H/w=;!$T@T!7ghD!7g;H!$o=~!$o=%!~{$!2`O$Cx!}A%ABQQ!1VI&!{s%@!};/!|E'5!$0R-Q!$FV$=!+Y0%=?!#4U%!#OJaGfPfQfF!|5&BfC!tD$!$o$A!$l:y!+73$!7Lw+!$knSi!$kn%UZQUZ!$kP3!uY$!#PFB!#P8S!2pi`UT!2pi4US!#P8I!7J5~!7J5,UP!#L{~!#L{LUM!#L{~!#L{'>Q1!3FB+!%hyb!3FBl!tXc!#M'A?s!#M'0!$<,%U[!#M'&!%[~-!3FHZ!u:N!#M/A?s!#M/0!2mg%U]!7I&`z!#7,$!$KX2jf3Q2xO2Q2z!#X%8!uM7!3Fx]1!7Ei&xO2SU^!tc;8!tc%U^!tcO!#M+@?s!#M+0!2p,%U_!#M+&`!vy-!3GZ81!7Gv-!&m%$2vO2SUaO2SUbO2SUc!uH=UbO2QU!%^O9!3HFJ!uH3JQ=|O1SUd!s1$~O1SUe!uX'!'r9%Uf!3Ha11!7Ci-Q2[f8!u=&!&im$!u7%!%_j-!7Cq-Q2[f9!sV&h!sV+!%[U1!7Cy-Q!1zF$!sW$iO2SUjO2SUk!s]-!#M4/!vX5C!sn,<!sn$O2SUlO!7D4%UlO2SUm!#|]$n!#MpS?s!#Mp0!+~x%U!8@n%SUp!#Mp71!7D8-Q!23t$!uX$q!v1+SUr!#|V=!u2%jO2QUk!y$$!7D@WQ2[f>!v2+sQ!7AnG!sN&!7Anc!-og&Un!5Hd0Um!7D&WQ2[f?!uB+t!uBJt!uBq!wl5D!tl,=!tl+uO2SU!xq$CQUu!&g~'!$$@,Uv!7DD2Us!7DD4UtO!-r6-!7DD'Q2[f@!yh&wO2SUxO2SUy!3F>5!{22!#TA/!-q3%Uz!7DP@Ut!tg0Uy!s@$!#Qa$jfH!t`,A!t`&{O2SU|O2Q!t0-!3sO3QUw!s/+O!,/k+QU{!%MG+!t#'B!t#&}O2SU~!#Io0!%6]0[fC!sR%V0!,04?!t%%V0O2SV1O!%6o/Q73!t?&Q>sQT!1yS&2[fD!t%&!#KA1!6zp5!#J7-!3AW4!0Z5$v!+{~-2v!+6T%SV!y'&!0Z$+vQ2SfL!yr&Q2[!s2&SV4!+6c0LQ2v!7DQ,!sI$5eSV6!#M[-V4O2SV7Q3{QV4!sz'!+8F%!sZ&8eQV8!3uD&!+2zS!s+$!$:$;!|F&IP!t`,2[!/C1%V9O2SV:!ti$9f!+64/3!&E_%6j!&7I&!-tL;!x^'!#sD$RSV;!tB,V!1[e-E!s+$RSV<f0!zy$!zM'{O2SV=!zP-}!zP+!yB0000SV>!z>0V2!%=u3V?!z77!$&}0!sN$@Q73!z|+AQNq!z:0E!s?&B!tO3CQ73!3t>'VD!sX&;!|b$9Q>!,y{/SVE!ze<6!3Ln+VF!3MF+?!<A[&!3MF$!3LD%!zF$!3LQ'VG!+,4,VHQ6j!sA%!3MF$V!718+QVGO2SVJ!xQ$G!//#&VK!z?%!#4`%SNO2SVL!t%&MeSVNQV!|C$!{^'OQ!|3+M!|30M!|3-!{4'P!tj/QQ6j!s@$QV6O3SVR!ti-PO2SVS!ti$P!sn&SVT!|&&N!st&UeSVVQVU!'lo4!$Md$!#UDH!+kw%!'tK$!s~$W!#UOAQV5!7MY'!~3$!sD%!}Tr!'~$%7!1hk'UxO2SVY!+<7'Q:jQU|O2!#8P/IQU~!#c4/jfH!s9$!#8A'DQV=QV>QV?QV@QVAQVCQVDQ!zL@fI!v9&Z!x\,J!x\0J!x\-!s2%SV!-6r,SV\Q6j!s@$!x\&]!x\-[O2SV^!x\$[!x\+_!x\&!#7D$SV`eSVaQV`!4,t+S\O!/6w$SVbQ!7U?4z!2]p%Vc!|D0Vc!|D-!s3&SV!+<{-VeQ6j!sA%!|D&f!t{-d!#4/$Vd!|A+g!|A&@W!ss&heSViQVh!%$Q<!/NG4|Q1>QQv!7Gu-!s:,IO3SVjQ!7Gj/!sf1Vj!7+Z24G!7+>%!$W6J!s+%Kb!1P'2!&yb,!7HXF!7+;[!;w0D!}~D6Q!}s+SV!+#C+8IO8SVlO8SVm!t2C!7,5E!7+k^z!&gh^4~!sd-!7Cx-!%0Dd!1E1$!%0JD>Q?GQ?iQT4Q!;oL1!#<G$H!/q{/SVn!1Cs&P!+gk&8P!+CA&TYQ!&v@&1JQOXQ1j!6St%V!#O@%VoQ1jf:!$A9?!s+;!#hDCpB!1B,&2!1Am/!%W2%SVpQ3{fP!~2&qQ!0sd$vO2SVrfPQT0fVQKy!#?'&rO2SVsfWf9f<f=f?fHf_fMO@!wM$!7CJ,V!#Gp+O!#5B'!+P_$Q@[QVtO2SV!'/S%VuQ1jfU!s;$O!7%B'!#D4rUzg03^M!3jv$fAf:!#8o;!#sm:VZQV\QV]QV_Q!#7J$VbQVeQVfQVgQ!#5a,!%H$G!7;v1!<:k+zO1O2SVv!7;e,H!#55$!s^%^!s^1~Q!7DO$!sC%`!s/'_!sL0?\Q?7O!7;u94ZQ4WO3SVwO3SVx!sK=IO3O3SVy!sB4H!$v,'!s$3!$v=FOL!#6~2!7<;g!#5[D!s=:!7WAEI!#4N+!7Vl$Vz!#6Nd!7VMD!7UYD!7;6D!$iF:~!9f+$V{!sgC!#yhS!7;U$!#yh:!#;3>!7:i$!#y++8!s$3!%A|kB!+nuB?GQHyQT4Q?J!#8^08Q?JQ!7:c4!'01$:O2SV|QQ~Q!7:Q$?Q!7:H0?l!#z$,!7:$$2s!#8PQ!#8\S!%'S4JfWQKyO2SV}QVpQVqQ!#8J+VsQKyf7!1RO%Hf_f`fMfE!'/p&Q3{QV!%`J$!#7^w!#xp$!7:@eUr!#xJ5p!#xJI!3j5~!3j5,U`!t^8!3j5~!3j57U\!#xJjbQ5nO3SV~!%h926Of0O6SW0!'l&/I!#ay5A{QRKQ!&^6'W!#ZD%W1!&^6$!tx3QV~Q!s|FBU!s|12!s|&2!s|`C7!s|1!1=v%W3!s|:1!#{hQ!&dGc!#{hk!tXd!#{hAC|!#{h/W4!vh&4!#{h%W5pB!#{hb!u:O!#{hAC|!#{h/W!'tu%W6!#{h\2=!/eJ%}O2Q2~Q!?74$!#r#%W!%|&%!#m20!4q-$xO2Q32O4O2SW8!#|+~!tu-7!%zk$W9!tx,7!tx&:!tx:!#|>%!4ql$!?9'&W;!#|HhC|!#|H/W!$si%W!:N&&W!$si-!#|H82=Q!uE%!?1n$UaO2Q!uC>Ub!uC'Ub!uC'>!#|ChC|QUdQ!#|3'W!&KO%W?!#|312!77V&!yH&!u/&!$x<$f>!wV&!38a%!$y71vf?!s^3h!s^%!$:Y$SW!;1j&!$yH1vfA!s_3i!s_%A!s_&BO!$yYG2SfCQUl!vd%!#|3%W!=Vo$WD!#|38SWE!vU&c!xr:!#|6,W!&}/%WF!#|6%WG!xr-!$y]0vf@!uK3q!uK%!$>9$SWH!si%I!#|>=!u=%j!uG%A!s0$!#|E'SWJ!#|H>!$Ej1!4H6/UsQ!4G~&UtO2SWK!sV-!3#oAU~!'ai$SWLQW!2}n$!2~C@1!3#oE!t_%!tR/WK!tR<i!tR-MQWM!tRM!4C4~2QWD!7WB&WN!#e9%WCfaO3SWO!#~v>!wp4!4H6,UtQ!4G~&UxO2SWP!wpMV1!vD'QQWQ!wpkt!4G~2WP!tR<i!tR-RQWR!wp~!wpP!|t5DQUuO2SWS!#3J%!$%40SW!0I;&WSfcO3SW!-yg&2S!$%:,SW!2L3&2S!$%=%SWW!t3$@!s<,!x5$XfeO3SWY!#4&%1!#7Y9!$%-,W!3:u%WZ!4HQ@!$%-&SW[!t[&WX!tQ$!#k^$SfHQU|O2SW\Q!sy-!/t62vfF!#<}%]!#4o,w!#4o$FQ2!$Y#$W^!%'L0W]!$L?-W^!$W331vfG!#5l$!sN-!t-,{!t-%G!t-&!$Lx/S!#qh%SW_!vK:WQ!$WC'W!6O/%W`!uh&!s_$!+6d%!tZ,I!tZ=V2!tZ%J!tZ0!#|Z$VBQ73!#zz%!tj$HfEO2!#{?/G!#d-$W!16;1!$uM/73!4Hz&!s^&?1!#{E$V!#Uv1!#{B<!#qL%!#r2+@W!#qy/!#pw%!#qy$!#q+&Wc!$&`/!s>%Q>b!$&O-Wc!#qs$W!#rb'!#qp$S!#r'$SWdeQWdQ6!#fh&!#uD+Q!#uD/Q!#uD,!s2%SWe!$+/0Q!#uA&!tL-!0~f%We!se'!#u8$R!sh&feQWf!$'rzV;QV<f0fFQ2vQ73!s-$O2QE|!xO0!$-%%Wg!xOA!$$'%!s^&BKO!4xH0!#~o%!sj2!x_>!x2&!x_,Sd!x_0!wf&!x_%!ws+h!x_1!s>$!x_3hO2SWi!w<$h!xb1T!049$SWjeQWjQ6!x8,k!xe,R!xe0R!xe-!w{'l!#y/,WmQ6j!s@$!#{'$Wn!tX-!5HZ%Wl!#ld&Wo!xn&S!sq&peSWqQWpQ!$#7~!$#7,!#nx%BO!3|o$`4Q!?T7'!y4%SWrO2SWsQ1vfL!#Ce%tf1O3Q4!#3u&Ws!#5r/t!#5r&!sG+!sy%Wb!$dg2fM!#`o02SQD!;1W&WgO2SWuO!$EE&!sq1g!s\&g03`PQ?!;24'!$$4'W!s'$wQ2s!#50%!s7%xQ48Q!$#M$!$:--!$#F%WyO2SWz!zr1SW{!$2q04!$2q3W|!$2q64O2SW!&Is2W~Q73!t>'X!29A&K!#6b$V!8Y;0X1!}&3!#5>&X!},'@W!},2!{8&!u92X3!}00WkQWmQWnQWoQ!z+%6!2ah0B!%DZ%X4!}J2!sK/C!7TZ$SX5!}^0X5!}^-!s3&SX!0z70!s>%!}^2X!,dP$QX6!#7?1q!sj&7eQX7Q1!,7naH=!#j8BSX8Q!$9V$HA!x'-[SX9f0!yK,X!x3&:O2fB!#]Q%d!yp3W!sK&;O2SX<!#wez!-Oq%!7,P&!$H/'!+:~'X=Q27O3SX>QX>g01R!$K#%p-!uR%T!s+$<g01SUSX?!sC/00!,q3%O1Q!s@$p-!s7,DiO4SX@O4Q1Jg01TUQ!sc112T!sc<g01U@!#ml'g01U^SXAO4SXBO4SXCO4Q4vg01V<SXD!s{;!sr,Vo!#Ee'!ui%EQX@QXCQ!sc$!u'/!t_+EQDiQXBg01W\p-0QDi!#oH%XA!$eT$!x~$T!s+$<g01X>O4O8O8Q27QX=g01Y4!tB-g01Y_!t$&=Q27f0O6QWzQWzg01ZNQ1>QWzO2O=i4j5lemmapB014jf0g00N\!ww-QV[!#Bn&[O2SX!016+QW!24H+W!&WA2X!017/QV!3?\4XH!#4W6!6,X/1!sN$IQ73!$=5&X!01H&L!#D81!$<2$!tS3K!#4c2!#=B&X!+W`&SdO!5>Z61Lf~!'sK$!#4q7M!#4q/6[QA9!#4K=A!'0v$SXN!#4K0N!#4K-!s3%SX!=Pf0!s>%!#4K2!-OY%XO!#4K0!#5x%SXPeQXPQ6[fU!#B3$!#>}'V!#>}/V!#>},!s2%SX!-N/1V!#Dd4X!-q;%X!#EK'!#>t$!#3d&ReQXR!#DdzXFQXGQXHQXIQXJQ!xO2XLQ!wa4!#AO%!uz,S!uz0S!uz-!#A-%XS!uz1S!uz6!+^~%XS!uz1T!sh&TeQXTQ6!#9j'!#Dw,q!#Dw0q!xr-!#9S'U!#Dw1q!xr6!/7@%XU!xr1!z6/E!&qN%XV!s~&WeQXW!#:SX!$#2M!2bS%!&,:$XX!$##H!7U@%!9d%'XY!#;`B!#5D&!#Bf%f!0EF&SX!8q9$!#4m$f!$T/0!;t$%Y!wn&[f@!#;s'!sZ,QX:!#{j|!t=%!=d-$7QWwO2!{;H!$4Y:6[!z3&!{G,U!{G0U!{G-!s2%SX!<y/1U!{G6!=VA%X\!{G1!#3,&]eQX]!{G$V!{G2T:!{G0T:!{G-!s3&SX^!{G1!s>$!{G3!-Sq%X^!{G=G!&ew$!s{&_eQX_!$7>M!$5%$VvQ4GO3!&x-6!$E+=8d!2/^/X!<zY,;I!$5&D!{qA2!&5Z0!$B{YIQ4x!sd\G6!$CaG!$3Ju!$Qu%y!%VTb!t3A{Q59QT8!$4WT!,I1$!<~c'Sv!2i<,!$4\~!$4\:1JQ!9;d$Q1IQ?if7!s0+9!s0$f;Q;;O2!#6$/7!#RZ0W9!#RS&f6Q!$si$!%/$B!s+/!$48[bQG!,Bm$!~20I!7y}$SX!1`a%3{f[!~?$f[QXaQ2[f!$SY$SXb!3'%&QXbO2QGMfAfSfjfXfBfGO?!w8$d!t,3H!t,'cQ1j!#M1+Z!sz&dO2SX!%B`&!,A2$!,CtF!#8QM!s+$!1';,27!+r?%Of!'xP&^Q1vf!&h',g03a<Q2SQ?XQWwO2SXfQ?XQ2sg01Fb!s<%!s+$xQW{QW|QW~QX0Q!#Ta1X2Q!#T%1!$Xb1!#A5&g!#9A+T!#9A/T!#9A,!#@x&!#^2,SXiQ6j!s@$!#\]$Xj!#7u,!:U6%Xh!sk&SXk!#9J%!#:4&leSXmQXlQ6!#AA,n!#9P+XV!#Ge0V!#Ge-!#@q&!0P,-XpQ6j!sA%!$XF$X!=bT,X!-4%%Xo!sm&SX!=bT%!#:E+seSXtQXsQX8QX9f0QXefD!#Sd7X[O2SXu!#>uyp!yJ-!xT`XgQXiQXjQXkQ!w2%XnQXpQXqQXrQ!ub$!#3s;!#<+7!$J8'?6!$ZW&w!$K&$XvO3!$KN:?6!8`d??4!s+$5O2!8jF&!$MV57!8b5'Qv!sM>6Q!=ML,QVj!$M1;G!sk1Vy!sN:IQ!uP&!s?5!$M18!#?;L4c!=_U/!+W}6;If5!66M%!$MN~!$MN&!$\'D!$L}g!8asC!8aT^!#@V0!#=rB6!#=r+!1/i,!$KTm!#=pH?GQ=zQT4Q8N!#<]-QVn!$KN%H!8z20?hQ!$KD$1IQ8N!-D:$Jf8QVoO!$K&V!#=jB!#=d23{QXc!&6f'!#<^0!'Y9$X!3:v%XxQ3{fZ!#6_%yQXdfZQXwQXeQXcf9f>f?f@fDfRfifj!$\\+J!#In1!s{&zQ1jQXuQXzO2!#6z~!#6z%O5!#6|G!#Nj<!#[,&!#:s,4!#:s04!#:s-!#Zn&{!#[Z14!#ME5!%$h%X{!#ME0!#ik'|eQX|Q6!#[0&!#=z+W!#=z/W!#=z&X;!#P30W!#P35!-M#%X;!#P30!#h[&}eQX}!{I<!7^94!s+%d!&D45!#MfC!s=9G!#IK+Vl!=jz[G6Q4n!+A%^4xO7SX~!sgZ4zQ5>!%U5u!-a\$!$Yi'SY0!#LuS!sc-1!#5stSY!9&J<5EQT4Q?!06q0GBQ!3f4$8!#Li$:Q!:=$$!#Gy&5!#x0/!s5&!#5bpSY3!#LK$aQXcO2QXxQ!#5;+f`QXcf>fRfifWfA!&EJ&!|Q$!%F`$!#4p~!#4p%p!#K2'!$Wp,211000!s'$!sN$!5|[$SQA!3~E%QW!7ZH$!v^$!2rf%SQ<!#t/&WbO2SY4O2SY!0TO$!$2j&OQWu!$}T-2SfN!s9$O!$}T+!-:h$!s@$Y4O2QY!+_+%Y5Q2SfM!s;$!/E8$NQ<0QY4f1Q6`!s1%O2SY6Q!:wV'W!$m~%2HQX!3%t1SY7!#|k&gO2SY8!#o,,v!#o,'!#nC%[O!#l`2Y9!#o5/Wy!#o53Y:!#o5/!#}P/!sF$;Q73!%#1&Y<QLBQT4QV7!t51=!#no2!$}g&Y!#UA$HQVc!#no$W!{b0SY?!#9m>!#<'-@!#nL$!x%'lO2SY@O2SYA!%8@+Y@!-Gn/QA<!#8s&!#L\$SO2SYB!y8$<QY!/c$&!s3,!#NA'YCQ6j!s>'SYD!w-&Y!-H6/2!#~/2!#}b$YE!t='hO2SYFO2SY!/o=%YGQYF!wk,SYHQFLQYE!s<$SYI!sJ$F!-7f,!sp'\O2SYJ!t@3C!']-%YKQYJO2SY!%yq%Y!/g80SYMQFQQ!sL+!$Dm&YJ!-7h-2SQSr!t>'QO2SYOO!-8S/YPQFWQSrQYOO2SYQ!sl'O!sl0!tp1E!'K$%YRQX<O2QYR!su,S!#>%%!sB&SYTeSYUQYTQ6!#~W'YV!#>/+Y!#>//Y!#>/'!%-]-YWQ6j!sB$!#Ty$YX!#>5,!''I%X!%-Z'Y!-=`&!#Y=%YZeSY[QYZQ6!#ZS$!{$$\!#ut8J!3kV%Y]!#A@/Y]!#A@,!s3&SY!#g_,SY_Q6j!sA%!#U5$Y`!ts,Y!#ge%Y!#ge&SYa!#gh5K!3nJ$!t+&beSYcQYb!5;:-G\feO2QG\fff\!5^8-eQGS!#[j&!-L7wpB!#\6N3r!5^e$<0fM!#5{$Y6QY7QY8QY9QY:QY;QY<Q!#3h1Y>Q!#3@=YAQYCQYDQYHQYIQYMQYNQYPQYQQYSQ!yz%YVQYWQYXQYYQ!xb%Y\QY_QY`QYaQ!vm&!5_[+fQG!}:$dfeQG\!vp0QGSfd!vp~!vpWO!5<J&!$FD1S=Q!'~m&g03aaQ;~Q;|fGf@!w=~!w=R!#As'!%6rA8`Q:z!#oTB7!#W?0!%5q&!s=-!$}gK!s=;!%?{D!>&i+Y!#Ug,!#G];!sx@!/+q$!,0W-!-jjZ!%7ND!%6y-!>/'GY!#X>C!,/~[?AQQ{O7SY!$~~ZQ|!#KV\!+g|5;S!#Km:!/2M&YgQY0!'N9}!#rh_!s`+!#[im!%9w6B!&kjF!s%'?h!''c$3{!+@X$!#@O&!%$g%!%:20Q!-YI$8N!%:/'N!%:/%f?Q5H!#MW'!$Sz&f8!$j=%!$F~18!$TT,!-Ya$}!#\jw!%:F5!#N:$!s+$cf0QY!#rT3M!1Wt%Yh!#s['!9jV$!#EX+G\!#rl+_!#@U%iO2SYjO2SYkO2QYkQYjf_QYhQYi!#:]$;fDfIfWfnf\fJfKO!x^%!tM$GS!uw$!#:l~!#:lQ!#>O~!#>OQ1!$3IVY!-?++Y1!$2<F3{f!+A1$Q3{f1!#UD0!$2%%SQG\QYjO2fH!#r6/S!x-$!x~'^!#Fg%!#R`%!#@0~!#@0R6O6i4k3Hs!s=$4!-Qb$H!#U;$!s+$!&%`~Q1^QWI!%0<4WG!%0<~!%0<TW=!%0<~!%0<LW5f!&%`~!&%`6!+i+c!%+vl6!%+v~IQC}!%+v/Y!-i7%Yl!%+v%Ym!~U$!%+v`6!%+vl}!%+v/Y!43,%Yn!%+v\W7Q!%+5~!%+5%W:Q!%'Bk}!%'B/Y!%RD%Yo!%'B%Y!%z^-!%'B8W:Q!%&[k}!%&[/Y!+X5%Yq!%&[1W@Q!%&2-WA!%%a0W!=o5$!%$?@}!%$?/Y!/yB%Yr!%$?%Ys!uo-!%$?+WH!#B=$WJQWNQWOQWTQWUQ!$t~'!$tt$!$t]@}!$t]/Y!/46%Yt!$t]5!$tI7W\Q!s[-!%v8773!6h|&!#B=%:s!$S'1!6ci%!#DN0!$-4;!:6<6p!#;o,!$lz'A!$lz$!6e@&!tL'l!tL%Cs!t<I!9qg2!$i5&!#=QMO!$hi+!%ho'!6>l$U|O2SY!@uJ,W_!#j=+!$uQ$!vm$!#j6&W\QY!#iL%YuQ2SfG!si$!6?I,U|f0!%i9SVFQVHQVIQVKQ!%o%$VOQVQQVRQVTQ!%m\$!#^C,KyfVO2QKyfWfM!#^C-VQ@[!$LZ{!6=L'!uY}!#]/%V}fVQKy!uR0Q@[fU!$O-|4QYtg03cH!%\V^!uYFY2QY3!uY$!%No3Kyf<!%_}$fE!#t;-@[!#t;|!%NdkWH!#EN4Ys!#EN~!#ENTYp!#EN~!#ENLYm!#ENc!%LDHDg!%LD/Y!%&X%Yv!%MB_RC!s|1!8H?%Yw!s|9!%3B%!,=5Cp!,=/6!tF-f3QRJQ9EO1SYxQRJQRDO1SYy!tU'!&2^%Yz!,=A=!-Rl%Y!-I%%Y{!,=A5p!,=;6!-Ka'!#@{$!=f,3!,<+?!=f,r!t;A!=f,n9C!=f,G9C!=f,U!,<h338!v|0!,7sB!s@%!==s82=Q!AYL$3!?C3&Q!AXyB!==C&Y!=Ouc!,;:E!u2?!AXy:3|O!AXy&!uI$!&I13!9^59SY}!uHf!uE=!5~g&!&OD'H!-3:$Y~!%>052!sB%Z0Q!-;p$c!u?:SZ!-2WF!AUo~!AUo$!v/d!u|6!AXm+!-86/Z2!v&7000SZ3!v&~!v&b!~?>!,A363doSZ4Q1:f1Q9]Q9!7j~$Z!$3&%Z5!,@a]!}od!:~p69eO2SZ!=$=%!6N$e!tsd!:~\89mO2SZ!+f]$SZ!00b%Z!7Py&Z!7PyY!u'%r!u'P!:~H89wO2SZ!=hq%Z!1YN%Z;!'&=i!'6C&f5O2SZ<Q3:O2SZ=Q!&Rw$!=2#$Z!3ZO+!&Mm3!=2%$Z?QZ>!}78!#6T6!v08!'&ze!uB+:O2!u?&@!u?&9!u?%A!u?=!;ve$ZBQZA!u?c!7S3/!:~w&:;O2SZ!,'>%ZD!x5&D!#[e%ZE!x8-!''QR!un+;!un+F!un&!;|x$ZG!un=!7}o$ZHQZG!unM!;x}3j!,kF'Z!33z%Z!1rM%ZJ!'+$O!uB+<O2SZK!s3&!vA$LO2SZMQ1vQZH!uF=!=,^$ZNQZH!uF8!'+f7!tD+?O2SZOQZ!tL$P!vc&!='_+O!5jt7!s`$@O2SZQ!s3&6O2SZRO2SZ!=+K$j!=+-,!%b-5!sk+BO2SZT!s3&!2IJ$ZU!sh&!7zZ$ZV!sk0!v[,f!&_Y7f9O2SZWQ1j!7z%%Z!-G&$Z!'3}4!:|V9:^O2SZ!0ls%Z!&k:%Z[!#`l%Z\!#`l7!uJ/AO2SZ]!s3&!u9$!sx$_!uM&!='D+O2SZ!='F>ZXQZVO!&_JUf:Q!&\sF!sM&!&\rRSZa!~c%!']V5ZY!&_90ZX!&_9Qf<!u1I<!u1Zb!u1<!&_$5f:O2SZcQZWO!&^f3Zc!&^f1f;O2SZdfdO3SZe!&^k,!~8%!wl%!sa%f!:{w8:lO2SZ!<SR%Z!'XH%Zh!#f\5!t-+!s}&IQ!&^2%f>O2SZiQ!sd-!5ao5!zX$GO2SZj!s3&=O2SZkO2SZlQ1vQZ!2Ex%Zm!%\+0Z!+@K,^QZm!%M8&!sG+!t++HO2SZn!s3&!tc$o!$,L2Q1j!7qy$!#Ag$5!%\8+1j!<^Y%Zp!v<&@?Q>YO2SZ!2@c%Z!#k<%ZrQZiO!%[z-!tP+JO2SZsQZQ!tF7J!;[:'!sB%!+>{&fLO2SZtQZTf!5``/Z!5``/ZT!uo4!sd%M!t:2!s;$C!uS4N!0#y$!uP$<0Q;}!tZ&SZ!#gU%ZuQ1j!+cd$!uS0!sw%O!t47F!s;'!#bC,!$34;!&?L28!$o`&!&=n:T!&?E&!s?3H!&Mo'!$oV>!;vsD!$npD!'}_f!<zED!:OO-!&9kB6!0?K+SZv!$8Ma!$8;5SZw!x0<?GQU2QU3QU4QU5Q1JQOWQOXO2SZx!$6e]!$6S5SZ!#m_$fT!#^[+z!9vO%Z!#_-$fJ!$WA$3{QZ!0r1%3{QV!$m+$fIfSQVcQZzf1f\f]fEfF!'|a6!|&%!'\E&Q1j!+ku$!$\c'1jQDRQV!}W$!</,-j!+Ho$f!&[,-R!#P%$O!'?;5!$<,>!${,74G!0MW%!&Fo:!|#9W!'l9%O3SZ|!|$=!'>6D!&VBE!zg?OS!$u/+!<+~&Z!8-L'Z!$hhC!$i2[;0!&U8^;3!&U80!$Czd!=-r%!%E1$[0!t$,!tO9ZvQZ~!%7@~!%7@>?GQ1JQP8QOW!#9[$Hy!$iO%QTZ!0[m&TZ!0Zh'^QZ<!#9Z-!:rh&9O2S[!&;Q%[1Q1jf:!0@'%!$B|J!%7HZQUG!8gz%Q@Wf!/1S%@!?}r%[2!'q?&!'q-%1f3f]fFfGf5!%6{&!~y02[QZ!2-/$Q;D!s1%!~25Q!~%ER!:pP%!s:2WO3Q!;'i$!&b-7!sO+!#;:+!'wL$?!39n4!~9-<4!~9~Q!#9z'!~'+!#</~!#</'!$MzRZ}Q!:cl<!:bQ-!#;{_!#;f7!#8k$1f2O2QP!|L&5E!-HF%Q5!0JF+!&M{$O!#E]32H!}6%3{QO!?~#6!#<JX!%%i$U!#WH$Q!{q0!{m%^f9!'qE6O3O!#}N'!$ChLi4l2CcpB014l!sX$C!$DB~1^QZ`!#}r4Z\!#}rI!'F|~!'F|,ZE!t^8!'F|~!'F|7Z9!#}r\!#Bk%Z4!#jI$eY!-:H%4O2g03f!8h/4!#}F<!sj'gg!#k,,[!&K\%[3!#~>S!sv'hS!sv/!&Hj%[4!&LT]!#l,'}!#l,mSQ!#kzn}!#kzoSQ!#ko&[!#o]%[5!#ko%[6pB!#ko_}!#koZSQ!#kd&[!/Rd%[7!#kdfZ=!#zk5Z!,rP$!s1$!#k]%!#zkJ!#k=wZ@!ts7B!ts,A!tsh!8>~1!#jf&[!#qe%[8!#jf%[!#qe-!#jfOZF!u?7!23y%[:!s4$G!uBR!#jE0SQ!#j:&[!#q|%[;!#j:LZM!tn7!1uB$Q[:!tc8!#ib4Z!:K20ZS!#hZ0ZU!&K9FQZ!#F7&<!s4$!@Jh%[!;eY$[>!tV6!#h%/SQ!#gv&[!&NT%[?!#gv%[!+]Y8Z_!#g>=[=!sy$V!wc,!7kXRQZa!&EW+3|!$#V/ZcO4S[A!&Eh$!u'%!-[F-!&EhA!2\n$O4S[CQ[!#=w$!&D<GS[!9,J&!&Ek83|Q[!/Az-BQ[B!tU;M7O4S[EQ[E!tNOF!&Eg~2Q[!;gO1[!;gOC!w{5b!w{=fO4S[GQ[BQ!vgFGQ!ud~!ud$!|Q6!?g`%[HQ[<!#jm4[!9nh/SQZ!?n^%dO3S[!:Vs'S!#hh'[J!t%$!sb%J!#jn0SQ!#jc&[!+3,%[K!#jc5!s}+!sr&!#Ij$SQZ!2g[%[LQ!sf-!#je1ZjQZk!#j;1j!#gJ/!+Ku$S[!+f[%!s<&n!sJ0o!#K5/SQZ!2O&%2SQ!#i`&[!++N%[NQ[LO!#g3-Z!&9e/Z!&Hg%!%;Y&Q1j!=H:%[O!s{+1j!/3P'[!<GO$S[!+#W%[Q!s[&!=GF$[!+vX&QChQ[OQ!sU$!$KG/7Sp!#Kd,S[S!#_LD!#hE4!#^Y>!#g[fRB!#]T]n!#]T_!%pOE!#\t,!#gfq!#gZ:!%Fb$!:O}$Q;;!%la&;;!%la$!y`$3!%lB%!#gol!#[X$DXf!{2&?1fD!#S^$?!#9Y&TQ?1QDXfEfOf1fWf@fAf4O<!uo$!#Re05!zP$PQ!z`$Q!z51QZwQ!#h}&OQD!/'V%E!&N5$3{QD!#=P&UQ[TfDfN!tD&1fWfXf@!%G~+!t@1O!0#E$!$pc~!$pc+Z_!#SG4[@!#SG~!#SGT[9!#SG~!#SGL[6!#SGki?!#SG/ik!#SGUkO!#RO-!<U8%[V!#ROZ=Q1Cf6Q!$Et~!$Etc!$s%\!7@/%!uT~!uTe!$s}5!xZ'l;S[W!8=~%!x]$!2#|%[X!#TN&Yp!#TNT!v3$<!v3~!v3Q!$tv5!uv$Q[W!8>}%!uq$!&bC%[Z!#U\G!uZ$=!#OL%!$Nw73QQcO2QZ!-E49!v9~!v98Q:0O3fFf!/~K$Pf1O5S[!,Cg%!?S@-Yf!6fM$[!1:K%[\!'`l$S[]!-q%,=!#VL-!uu86!uu%2Sf5!$Qk=[^!v#~!v#:QY!#F++!/x<,\f!09J$[!2+t%[!4dz&S[!%Mm%fV!yU31Lf]fCO2S[a!s2%!sU$!>9z$[!7W{%[cfU!yg'!7>2$!?>@0[^!7A];!7>2-[!'Ve%[!-;9'[e!$V;&ZO2S[fQ!'xD12HQ9S!$>q$S[g!#V,+!sA%8!<<m%S[!#5<'!#V8:f<Q8~!x:%;!s0$S[i!uY%j!#Wc9!vM%\!vM3:N!6;7%7O2S[!;$w$[!%$u%[l!6?~%[m!#VK7!&]`'4!uv+!#KM$S[o!u7'!u/4;!u]$Q2Sf:!?40$4O2!/1;$!&z0N!6{1,2!?9G&S[pQ!6{'&90O2S[q!#V^L96!#V^&rQ[r!#U6L!#Rr?!t_%!#V[/q!tR<i!tR-sQ[s!tRM!#V_~2Q[jQ:L!#V_-ifZ!#V_Pf>!wt,9!8vP,2Hf?O4S[t!7,,%[!?=V&[uO2S[v!x+ME!/b'%S[wQ[w!x+j90Q[t!x+1v!tR<i!tR-xQ[x!x+~!x+P!}75=Q2[!-A;%S[yO2S[z!#3W$[y!}D&Q!9r0-[zf\!#Y7,f>Q[p!3^<$!&zO+?!|~$!t1$!sM'?Q!x3%{f^!#Y9,!#4'1E8!#4'%;O2S[|!#4'$!6;M%[}!'gA$!#YQ/!tT-90!tT0[!$6y,2SfA!?AZ$[~Q[}O2S\0!sy&!#Yd-!$G0%!ta$!tU%:O2S\1O2S\2QGX!15r$!AVC$S\3Q99f:!4%r-HQ\!0E#%\!-EZ'!#rY'!01v'[|O2S\4O2!tn0B!7KL$\5f!%nF-A!s<&6!tt+!?H},!AWT$S\7!so,\5Q2SQQof0O2S\!#l1%\8Q!sg0!#ZW$[~!td&!v6$\!1'G%\9Q2Sf@!s;&:!%+0$A!sM%!#Z303!7IW&\;QJs!2/6/!<tB%\<O2S\=!#Tx-S\>Q6!7EH'\?!37Z+!5EK&!37Z$!-dk&Q\!A49-\@Q6j!sB$!37Z$\AQ1IQ\=!w8$!A4-'\B!%ff%!59J%\CeS\DQ\CQ!%IGW!&U2,!&i?E\EQ1>QXZ!&i?2\F!&TB$!5<E%\Gf=!#Nc%!&<Q'[!-ap%S\H!%%M&!%%;AS\I!wZ0\;Q\>Q\?Q\@Q\AQ\BQ!un%!%02,:jfGO2Q:jfHfD!%02-GQ:q!tEJ!#Xg$E9!y=$Q!tRK!%/'%C0fGQ:j!tK0Q:qfF!tKLO!:yt&!{$+\!zk$!$]l%\JQ\:O2O2eQ\4Q99f;!}Y$[}g03lgQE8Q[|!|R&!|H%IP!{~%S\KQ\!%q=$H!sy$!sg0O3!~F%!#3?&!t3'pB213Zf^!#Yt,^!#Z$S[!:,+$S\LQPu!'Pi2!#<Z$S\M!#W1&m!#ZAI3!#ZA0!#6r%W!#Cw38Q!7]R&2O1O2S\NO4O2S\!+hc%\!+hc%e!t5$Z!tA,!?Mu+<H!#G@8!0]3+\!33I%\P!}]+Q!u_3!:Ty%\R!#XI/X!t~3=qQ!0]Z&3!t~%!05Q$\!$=\%\T!>12$!vD1!u/0!0[P:QlO3S\U!uC6a!/@^&\!2Us%\!$`|&S\W!wx6!u?$X!u?0!#H86!0[P$!~S$!0\c$\!#R@%\Z!0]w1!u;4!0L-:!uK'!u=:!%+Z%\!%uu%\!2-=&S\\Q!u#KQ5O2S\!9b>$\!/|L%\^!u#Z!%,Z'!u#;!0V;$\!#OX%\!#OX'\`!u#M<O2S\!>iC$\!04_%\b!u#{!0T-$\!$Pv%\!@]'&S\d!u#MCO2S\!=dd$\!+JC%\f!y%[!0R16:LO3S\g!u86cQ!0Q`%\!&R+%\!3]n&S\i!{Q3R3!{Q%j!uN0^!uN3B1Q!0M=$MO2S\!#Pc$\!#Pc%\l!6g2$!uN>!#n7$!0OJF!uH;!0O8$\!5u,%\!5ys&S\nQ!u2LUO2S\!;9a$\!-a|%\p!u2C!0M3~!0M3A1f<!#8P%!#kY-!#j%dY!#j%\!sV%!#iWEnJ!#iW,\!%RC%\q!#iWb!%,I~!%,Ia!#iWe!uT~!uTd!#iW=o6S\r!#iW,\s!x]&s!#iW%\t!#iW]!v3~!v3O!#iW;\r!#iW,\!$ju%\u!#iWgHQ2gf2Q!%6B;!v9~!v99!$@b$[[Q!#hwO!0Di$!u==S\v!u@~!u@:QYO3Q!#hD9\rQ[aQ!#h2%\!%J$%\w!#h2@\v!#h2$[eQ!#gN'!#g9$!#f|C!0CG$Q1iQ8~!2b6,2S\!DMM$\y!xi5!#g&;\rQ:NQ!#fx%\!%J^%\z!#fx%\{!#fx1!#fX;!0GF$!tc$!CQ',!#f^H!0B#-<!s-%Q1iQ[y!%>X,\|!8VBG!s^$p!s^/}!8VSGQ\}!8VTX<f<Q\|!sC/0!#_v>\y!#d|0\x!#d|0!0C@:<Q\|!#`,62Hf\O3S\!3G%'Hf]O3S]!#]u&2!0CN0?!v>$u!yL0]1!#`2;\r!#SH$!y3$]2!y3%]2!#`$<gf>Q1iQ9!7ue-!#`5-]!:@{0!sy-!#`$-!%?f'>6Q\!sI$!sZ$>m!#^h%gf@!t4$7!u>13O!#^u2\3!t=02[QE!%97$]!$UL%]4Q!s]06jQ>6Q[u!#^;2!#\]$QHJ!#^8+EEO2S]!-'J/Q6!8%>&!#^$+>!#^$/!%<o'EE!&\y0>!2UE-]5Q3{QE!3Zf'!#]w$!#_N%]6eQ]6Q\EQ\Ff0Q\H!#C~&!#\J'EM!#\@J]!13//!w7%[uO2S]8!#Ga$]8!s6$O2g01RF!#aO7QBs!8&H$]!%jk&BsO2Q]5!s|,Qq!#`h$!$c+/S]:Q73!#aS&];Q8O!v{-MO2S]!-6x/S]=Q6!#bL']>!w%,@!w%0!/C2&!sj$!#b'']?Q6j!sB$!#b'$]@!w/$<!w/$!/3\&S]A!w2&!#`&%]BeS]CQ]BQ6[Q:jQ\GO2S]!7ZS,\G!&Pc0@!#c_&2[!/By&]EQ2SQ@?Q]!7ZU&!s3,!tm,FQ6j!s>'S]G!x8&]!7ZT1Q;CQ2[!/@x&]HO2S]!9%H%]IQ]!&O>-]JQFLQ;C!s<$S]K!sJ$H!&PM/[!/?Z&]L!t&$vQ]LO2S]!/e2%]M!&P80]NQFQ!sL,O!ui&]L!&P81;pQ2[!/@J&]!38g0S]QQFWQ;pQ]PO2S]!7[;&]P!&P71A\Q2[!/<E%S]SO2QA\!sk,!+[l%QA\Q]SO2S]UeS]VQ]U!8aZ'[UQDXfX!%o[%dQ<A!#`J$!&/<X!%gs5!{l0]9Q]:Q];Q]=Q]>Q]?Q]@Q]AQ!yR%]DQ]FQ]GQ]JQ]KQ]NQ]OQ]QQ]RQ]TQ!u-%!~,'2[!/=U%S]W!&}-4[!/@1'!uDr!8Wf$2[!#m8&QE9O2Q3}fA!#z7$!#<?,]XO!0T9,AQ]!A8a'Q2g!s6&S]YfA!%3O'JQ]Xf!34=+]YQ]XO!0TF'B!#v;$!#7q-Q1>!#3k2Dd!~-$!{p&!80c&2HQ\H!s1+2!}Z+!#3p0Q73!~/&Q>Q!#3j+]E!sM2!wnG6!wI'!#4,+!5Tj/!/B[+]!3\01!5TW5]!$q|%]!$q|&!#4+%!5;H%]ZeQ]Z!%09-!%+MG!-ME+!-Bm&84O3S][!'$/'!}v$\!,kC3!Aa?&][!0Wi/]]!sP&!sY+!s85!sk+][Q4K!s`+^!s`4^!,l%2!%6a'!&Ni7!-DJ'!7-=/X`!7]y0!&N\YH!6{f,!&G<A!:5A-!7%%\!t>J8BQ!7&Ag!2VR^!;zM%S]_O!7%dsH;!&KVK}!2Si58BO3!'$W0!tmD!0]dP!&Sl;!-tw%!0^$=!2W+D4s!>;F+5!}N$`!%4c&]a!09=F=[!$USZNQ]_!t-E!&SK^!53_/!sd:!%'16Yg!%&_0!0\%2O!%4VvB012!%#h$!0\#E!7%6'1f4!#7|'!7$u&!2BV$3!2=c-Q!7$['7Q1wQH!@qj$!s_'!0\u$!2&a%f5!:Oc'f<!s9'Q1if!#<d,O!0]3'5!%6/&!<g<%!%V\$Q1IQ8M!2gT%fBQ1!>>j$2O!'Fd0;!%+w,8MQ1J!%66&!#;N-!s+V!%6LU!s+$!0]?+DSQ3{QD!BFK+1iQ2[!/U%%S]b!#?g-c!4oL%fQQ]c!#><-DRQ]bO2S]d!$b5$!s6&fQ!s0%f>Q]df5f6f8f9f?f@fAf[fNfGO!:r&$d!#H9/?TQ2[f!@9;']!&6{%]e!0sE$!&MGR!#Be-!&,l9!:Bj&!s+$!#Ns%!#N\2\3O2S]!#s&%]fQ]1!t[$Q\2!$3f,!#Tp0>5Q\1O!$V=$ob!s5%!#R~+\KQ]!D%v&\3!sq2O3O6!$${[!$$m$!$$W'\{!$$Wm\rQ:8Q!$$I%]!1fL%]g!$$IF\QQ!$#Z?\rQ=qQ!$#L%]!%Vn%]h!$#LR\UQ\W!#xP@!#_a$!#~I%]!1h4%]i!#~Ie!#}tB!tH&!#}j$]!1h`%]j!#{ie!#}=B!tH&!#}3$]!/z`%]k!tHgd!tHH!#|T$]!#z+%]l!#|Te\gQ\i!#yO@\rQB1Q!#{Q%]!1'l%]m!#{Qp!#z|B!tS&!#zr$]!&N[%]n!#zr~!#zr~!#zr\\t!#zrb!ul$F01080!&72P!wP$!0M>$R!B{q$]!&P0%]o!&6r>!$/=$]!$#o%]p!&6rY1bQ!C$N'!$'^,5!1nm-!tM%F!tM&!&93'Z4QRHf4Q!/mN$Mf3O2!--}$9IO1O4O3O2S]!#}Q%]q!@h}$!w,,!uK2!s|23QYxQYy!sl'!%d3%]r!v0?!$0F$]!#y4%]s!v0K!$/F5^Q!@uG;If!<Tt$]!@uGa]!@uG^5gO!@SC&Nf1O2S]uO!Bc73]uO2S]!'7^%]!67W&Q!$[j%!u\'0!ti&5!u\0LfNf3O3S]w!$#S2!%wu&!D_O6!DV^$7!#kE&x!D2S$]!1nY$!D_'3Q!D^~,7O2Q3Kf7Q!D^A+]y!$`;$!t5%]xO2S]zO!%n}4wQ!1B1$!sH%{!'fe$wQ]{f0!%7x:!#u`-!8pLLS]|!xI>!v^-!vS@!u:$!D^;=]x!#FX-}Q3!BzC%!u'G!sy73V!si+S]~!uL41!tW<!xD25!xD&^!#r$,S^1!DIV$^!tq'!v9,1!D]_5!t80fIfH!td$^3!#ss'!'Qx%g01]KS^4f1f6f5Q1LfQf!sP$5!sW%!+gu%^6f!8E-&!&5//!wV$!@L;0KfMf2O3S^7!{6U!1y5%S^8!{6%^9!{6E6!{6%6!{6-^9!{6/^8O2S^:!{6>!sH%;!{6'^;!{6s!{38!&9U$<!vi00!vi0MfOf4O3S^<!viU8!vi'=!vi&>!viE8!vi%8!vi/>!vi0!Azw%!vf;=O2S^?!vf+?!vf~!vf,!AgW$!{;$K!#76%^4Q5Bf1f6Q1LfRf5O2S^!CMn$^!0ry%^AfJ!{76]|Q!|2$^<!wI$!1K`,NfPf5!1K`8PfRf7!9&<Q!x#=!8y:%S^B!x#&C!x#E<!x#%<!x#/C!x#0B!x#ABO2S^D!x#+D!x#t!$6S5!wk$Q1Of:Q1LfVf9O2S^!CAV$^!+jP%^F!1Kc%^!+jP-!9%4;RfTf9O!9%4F!wE==!wE'!DVX%^I!wEE=!wE%=!wE/!Ds\/^H!wEAHO2S^J!wE+J!wE_Dq!w0+Q!w03<Q1LfXf;O2S^!>gQ$^!'Jy%^L!;Fk'!w,,0!w#3UfWf<O!9$68ZLQ!5b1$!vq4>!vq'M!vq&!1<z%H!vq>>!vq%>!vq/N!$|%$!t5%^M!vqAMO2S^Of2!vq&O!$lO$!vqDQDvO3fF!Dl=%R!0~%/!#G$'[f>O2S^PO2S^!%@y%^Q!tk&2=Q39Q!5d]$!v$4@!v$'R!v$$!u8%!&:j0Z<Q!=8C$!sc4A!#>F$SO2S^T!sf+f!%Q2/2=QZ^Q!='z$!sg4C!tL'U!wN&V!sg,!$:S=f8!1XZ$S^W!ww>D!ww%D!ww-!tP5D!u9%XO2S^Y!tS$!#dq&vf7Q^Y!tm%Z!xD=YO2S^[!#e]$wQ^[f7!xDIQ!#xJ'fZ!{{3EQ1LfafD!#C@%^!%'0%^\f!5QD&!{x'!$|,+2=QZRQ!'`R$!u\4B!u\%]O2S^^!wo+S^!%T-/3`!%X$$!$<H;f8!$:#3!$7W$5S^`Q^WQQl!$:&+f7fX!$x#>f:!ss=aQ3bQPt!1,@,9fZ!tv&>f:f[O3S^b!$8S$!@?f%!s@$;!$sc$!vs$1!vs3IQ1LfefHO2S^!;vX$^!#~v%^df!v8$eO!$9|0!t12!s}$=Q!s\-!%MD2KQ!=9H$!wF4H!{N'f!wC&S^g!%Mm1K!%$z$^!/W9&^g!s7$O2Q1IQ[!7gv$!|V$<!t-6I!t-'i!t-&!%N0,!1]N'!v$+JQ1LfffI!yu'!#a$%^j!1]a%!%N9'O!tb&k!tL,?!tL6!8t4%S^l!}|&m!tO'!&-R%!#4T&ifLO2S^nO!$tm+f!::f+!3V{&012DS^o!$'z/!&|h$!t@+!Dfl$^pO2S^q!'c-+!sF+P!sF%!0B[,!u$1Q!sF%sO2S^tO!$9?0^u!'cO/!sZ+R!sZ%!0+04^w!+Sm5^vO2S^xO2S^!'Dz+!sT$zQ6`Q^t!+&~$!sY%^tO2!sj$!sg%!w#4S!tI%{O2S^|!w&&!'Di1Q6[Q^!#Sz$!,tE,!7vH%^~O1S_!+Xa%Q^|!$,y%27Q^}!$9:$!s}'_1!'vG0!s>$Q6kQ48eS_!6&d%!tu%_!%K4%_1!z2'!$6D$!u22T!y3&_3!t0&4eQ_4!#6E&!$vS4!69pD5!,OB+5@!#xVNS_5!tF,1I!2m<$!|o%CxQK:O2S_6!#tt:S_7f0!@=+-rfUO2S_8O2S_9fJfF!$tC+!{?$!sQ-q!9Vq%_:!xa%_:!$\z$!$B5G!s+$!'+6&!~$2MQ^!5zU$_;g041E!s7$g009WS_<fMO!8x6%Q3GfMO1O2!|b6!|3$!|P+^s!|A+^x!yx2!{|/^{!,}6?^!4R~26`!z\+^y!{Q0!y-+=!{76!zT%Q!zy+_3!zy,_=!zy%!sg+!37'0!s>%Q!zr2!78z%_>!zr@U!zr'?!t%&@eQ_@!+7X:g00G:S_AQ4Z!$65,I!&0S%!9D5$AOO!/Bq>!8;T/`!+4R-!$4=[!=oOOG6O8!$1N[!,[&D!']OC!&<i'tQ1>Q3FO2S_B!-{A/!$2?H!'^B$J!'Vo,!u{DA!$-^Y4n!/EK1!$-^L!&2i?!;Qd$!+QR+!'YeF!</D%O8S_C!$/Ee!B^Q6!~<%!+#50S_D!#<j1!$-r$QPD!~$0HyQ;!01U&@!0f/%3!-U;%!sO/!s+8!+#CCf0!#Y^-1LfsfVO2S_EO2S_FO2!~;3W!~;'G!s4&fJQ2SQ_G!#3r%Ff5f6f9fGf:!&3g&Q3{Q_9!#=/5V!sr'!#TI$!#7xUi4m4cstrpB214m!&4l$!%_k;00!%_k2\!$&`,\!%+iS^_!/AS7!#M`3C!#M`$C!#RY-V!0JQ&vf6Q^!6nz%!#M;:UO2S_I!%e^$wQ_If6!#M;9!#KH$^ZQ!&d~4!ta1E!ta%E!#OC?E!we'J!we$f9!u$'8Q_JO!#Qa6!t64G!t6%G!t6@!9N2%S_K!t6%;!t6':Q_KO!#R0F!vJ-fO2S_L!&F3$wQ_Lf;O2S_!@~@$_N!vP5R!#j`+^!#Kc$^eO2S_!?p/-Df1!uZ>F!uZ%F!uZ@F!uZ'P!uZ%!,N|%vf9Q_P!s@%Q!#P\-!uV;_KO2S_R!'dy$wQ_Rf!?[u&Q!=QH@!#4?1!s%3<!$MS$2!>d'$42of0O1O1S_Sn0112G!#T#$1012G!sK%Q>EQ16f0O2S_TO1S_UQ4PQ!s1%V!$f[9!#oc%g043X!+xB$2S_W!;}G$!sV0!%H/$Q2HQ4Pf0O!;Bk&!$ft2<!s'$Q3|Q26Q62!ta$!E#z$!s1~!s1~!s1~!s1~!s1~!s1~!s1~!s1\1!2U%%!s$~!s$@S_XO2S_Yf0O2O1S_ZQ65Q!s5%S_[!}[0112U!s'$!1si%>f=!#4P%!#5O1J!#5O&\O2S_]!0+VE=Q_]!0|%k5Q_NQR3!$rC,_Mf\O!&s4C!#6$A!#L}$!#5r8_UQ!#5XBQ!#5Lh_ZQ!w]<!t~&!$sk$!w]5!9Ub%S_^O2S__!w]F?Q__!w]n!#=W;iO2S_`f=O2S_aQ1wQ_`f<!#;&%Bh!$vl,_a!$v%$@!sf&_]f>O2f!0[S&!s:%_f?O!-U[-!t5+lO2f?O2S_bf!/FL+1Q_!&?'%_;f!5'x/!$vV,!s}%!t91_b!s@$IQ1J!t2,!w92MO1O2S_cO2S_dO2fAO2!t=/!&vA4!#?M0L!#?M$L!#Dt-m!49f$S_e!#b;$^lO2S_f!#dJ0_e!&1y-_f!#dG,!#@c-!t9-M!t9%M!#@`0_d!#@I$!3vP$!sy-1vf@Q_d!&t01!u|:N!u|%gO2S_hO2S_i!3cZ$!#Z80NQ1LfjfM!#e:%_!#e:%_j!wD$i!3wq%!&w7/!u91O!u9%O!#Bs6^pO2S_k!uD%C!uD6!-dB&^rO2S_l!&wf,!t31Q!t3%Q!t3&S_m!t6&!#b~%fEO2S_n!&x40_m!wU0n!wU7!t2-R!t2%R!u?'!tx/!t:%!#[_$!&wB+!wF2^|O2S_ofG!w+5SQ1LfofR!w+'!$@_%_p!w+$o!&p$$!w+1!th-T!th%T!th<!#[F%fI!v_-!sf-VO2S_qQ3KfV!si$S_r!vH2q!vH0r!vH4!ss-W!tO13KfW!s{$!zQGX!#5b$O2S_s!|u$!vE2XQ1Lftf!EmL&_!'hl%_t!vE$s!C{a$!vE-!te-Y!te4Z!te/!$A1$!uE,!#Qg$!sC$g000mS_uf!6Pi-_vQ_u!sK&!sZ+!6Pi,_w!#V2%_wQ_uf!6Pi/449!s`%!6PiE_x!tj&_!DQ-$!6Pi&_yf0!uR+\f2O3Q_u!s7,O2Q_xQ_yf0f^Q3Rf3!sF$!s2$O!6u8'!'$[+!ud-QK_!uY'zQ1J!uY01{!uY0!3I6%Q_{QC5!uS,\!uSK!tV&_z!uP/!$+h7`!#4Y$!|N$}!#cQ%~fT!5@R$JQ_~!{i$L1QL2f0fU!se3b!#<Q%`0fA!#ZQ$UQ`0!&ya+!zL:c!zL+`!D9Q+!+Rv$bO2S`!sB&3!#9gDd!sp,4fX!$Iw$Q!0eC%Q`4!$Y;$!#s9&g0073S`5Q_ufc!}F%`6Q1J!ta&!#b4$`7g0086S`8!#A>$Q_uQ3GQ1Jg008[S`9fc!sV'!,M<$!uF'S`:Q3RQ3F!s>'FO2O<S`;f4O4S`<Q`7Q!tJ$!yc+!$yK&!#Ag%!uE'S`=Q!tL4Q`9!s^'!sW+!,Nd%!$Ae'`>fd!sl&!tj,!v@%<f7O4S`?Q`=Q_<fe!#lf-e!sc%@!#vM>h!xW'A!#vJ5i!sC%!#vG8j!s`'!-bw2`C!#vD8k!t]%!>}w4`E!#vD5`DO2S`F!#mc0S`GQ6`Q`!$9D%`!7Ea%Q`B!#vD@l!tz'I!s_&!Ct`2`KQ6[Q`F!sE&L!#n6+`!$}+&27Q`J!#n6$!sm+!%27-`NQ6j!sA%Q_2O3S`O!#n<+`!,0[%`!$3<$O2S`P!#n?8m!w:&!t/%QeS`RQ`Q!#4/&!s%$!#v62!A/P\?Q!>szd=Q1>QM6!67I$!/hM'M6Q4{O3S`!'1w&!slA`S!sa1y!1<m/!#iGR!vL0_!3Lp'w!67O$2!s0&3O2S`!%f;%`T!s;&!#Q|%!#hR@f0fb!#55/L!+Y]%`Ufc!x?3o!z:'Vf_!3RR1!#5S:n!sY'WO2S`Xfb!u&%`X!tC0K!,6+%`YO2S`!%f?%`Z!sP%!#Ix$!#hd;!+;;<!#h\$i4n3Cn0!s3$!s?$4n!u&,`!#@A$`!&og%`3!s;&!6|7&!#?j2cQ`2O4O2g045<!s4$Q!#64%!#4e-!#4V1`AQ`CQ`EQ`GQ`HQ`KQ`LQ`NQ`OQ`PQ!{{$!$vb;!#wE&Q_AQ84!#w@/!CgO$!%U6$`[!sM&!s/+=6!s/&8`!%,52!$$4+c!||Z!4WOH!?+P'!&SbE!s=9!D7KW2!%+X0!%&5J{!%&5252Q4rO3Q8<!%&5N!#zfe!C]WI!#zf~!#3u$BQ8J!#z[4OO!tmH!wj@4!0[,0!#z[X58!'8FG5!'0H`!?r^$!C[O5!sr9B!1B<C5>Q!4^h$!%'Rr!-hZL!4\O'!#=Y%Q^~!8V\'!#>k$f!,,F'7f2!$D=%!$,m&!#{w4!#tA$!#{w1!#De+!,JB%Q?i!4,T+!?,>$Q1Jf7!#q<%3{f!&]1%Jf8!+Vc&R0Q3{!%&pc!%&jG!-iJ6`!D98-Q2[Q`V!#@]%\O2Q`\!#;\%fbfcQ`VQ`UQ2S!sJ'!CXz':flf_f<f>!-X1'!#B'%SQ`W!sQ$Q`!9W6%`YQ`W!#;3]!#;+-g00k9Q1I!#IE-cO2S`]Q`!'5/%!#IP0!#JA%^Q`7O2g011GQ!sR$Q!s9$!#IfH`>!#KB+`:O<Q`;O6!#;jhQ1!&3CWY!~\arQ56Q_!Cp/'`_!~=CXYQ`_O!1Y`E!}?$!|2,!#O|%!#OI$!wc1!#Cp$Jf2!#No$2!{D5f0!zH':!<%z,!xP4nO!'Cg%!s2%!su&!z&fO4O4O6i4o2Cd!s8$o!sn,4!<vA$7i4p3Cn!3nc$p!s9'q3Cn1!s9$q!sX'0!sE$014q!$+g11!$+g1D!sL$!':I$D!sRHo!sR11!sR:f`!$,[,`!$,gK!/k=&_Q!$,g$QG!$yJ+!CIp$!#oh&QQ1WQ_!?{,8!=&-`!%2G1i4r3IH!xO$4r!s_-!$~mT1!$\Z&OfQ!Dg?$!2OY/ApO3!ud39!3ns-^!+[28!+WzO<Q!@z^-!t3%!=\u$!$}=/M!#I+0Yf2O1f8Q1LfTf7O2S`!AK0$`!22D%`!?z;%!tn72:!#rY'G!w+%1!#]>$O1!tc'!$m<,!$q#,!$pt?^:O!$uW?^8!#Y$-b!$sg$`cO!$uZ]!$t|4!3mY%!t8/d!$u~+`e!$u~5]~!v$$!$u6-Q6OO3g046ef5f4Q1LfP!#QD$f!#gi+!$T%-`!sM$`!AF2$`gQ2[Q2!=&W&`fO2Q^0O2Q3HO!$F0+`gQ3!&j~%`g!EyV'!t'96f5Q!$uy%`h!t'0^5O2Q^8!t0&!t',hQ^!#5j%`h!t'&!y]&!$ns-`f7f6Q!$nj%`!%9M%`i!$nj$!#h@%!tX18f7Q1LfSf6O2S`!;Et$!uc0jO2Q^=O2Q]x!t^-!si/9f8Q!zj'k!y-$=!wt/!%6m%`k!u,0!sh0:f9Q1LfUf!<Q:&`m!xx69!xx5!%4w%`m!t&$!v/&!$m7-`f;f:Q!$m,%`!%0}%`o!$m,$f0!tW3<f;Q1LfW!$5='!tT5;!tT3!sz%!sl/=f<Q!$j>$!te%3x!s?&>f=Q1LfY!#z@$S`p!%+94`pO2S`!2oF%`!1Ae&!$x6@WfY!2m$$!$s2@^!3MN$!~/?^!uM,!%$]c!vY5?!x/5r!t5,!%$~L^!>^E-`s!~l-t!~W5!&gF$!wg11f@Q1Lf\f?O2S`!1Xp$`s!x752fAQ1Lf]f@O2S`v!x@%!6Rl/!sT/3fBQ1Lf^fAO2S`w!t`%!3x6%`!3x6'!zb%X!s`04fCQ1Lf_fBO2S`y!s`%!%|~%`z!#k@$i4s2R0pB114si4t3Hb2!s3$ti4u3Hb1!s3$upB!&#S&!$y?/Q!B:A%=!y<FT!y<D!6JS,S`{!y?g^M!z72S`|!y':!;/a$!wn0Q1Of?Q^P!x6%r!x64Q1Of@Q!xV&!x-<Q1OfAQ!xT%S`!/PV%`}!w~+!3QD$AO!;%/3[f]fB!$}q8]f_fD!$}qY^i!wODi!wO/~!vW%a0!wRb_P!wR3a!GH,$a!wU7!&,35!vl+GQ1LfcfF!}T&a!#cD%a3f!,Jp&!$Fq&!$}%;_fafFO!$}%N_\!vUC_\!uW44!vRJ!$I5/!ud2IQ!$nh%a!'R5%a5!%H,$!u^0!${Z3bfdfI!${ZA_!3^0%H!uJ=!#7`,Sa6!uM&7!uM5QQnO3fSf!%I=$_!$z?8h!E<h%a!&aN%a8!$z<4_!:_9%!$yu8_hO!$yS>_lO!$N#8^W!{T=t!w}4!EPw$a:!uY2!0jt5!wl+RQ1Lfnf!:tv%Sa!$5h%a;!'B+'!wr'!$wT7_!7ip$a<!$'-+CQ3`!0j?1!$v_$!@e--f7!3M|0!$v4$!0iN-f9!0iM+f:fhO3Sa=!$v46!0iJ4!uS+VQ_!Fn_$a!4#C%a>!,M?%a!7Oj'0121Q!t$2!st$=Q!s\-0O2Sa@O!$v-5_?O2SaA!$8C&!$uY'aA!$0?,!$uY0_H!$0$/!$u:/!u-$WQ_!#C$$a!0j\%aB!$u4'!$t~1!#?80Y!#?8$!t,'!$tp1vfYO2SaCO2Q^oQ_<fZ!#}B-Z!|:%D!#}B>!GJJ$aEO2SaF!#}E5^O!#}E=_!tk'!#XV-Sa!-I@0_|!#}33a!-I@0_!-Vf2aIQ_5Q_7f0!%Nh'1Lf|!/Wu%aJfG!<QI+!s+$!$]f94m!wN3ZQaCO!#s=$8H!s4$!vT'!vE2aFQaGQaHQaI!#f;2!,i>,!1-&DG6!#jrY;K!$fO0!$dy$!'E<Y!u825EQ1If5Q;:O!,d\,4!1<''!%l_$4!#ff9!'Dn=!$d'$GQaJO2Q!$2P$fFQ_}QaJf5fCf6!0C>Bp!$bVX!0`t`a<!$bV/!#9w:l!#9w-K!#DC'!0y1B!&CF,!wK0!s%&<Q1>fRQ!$Lm|5}!u-+1Sa!@;W$>QaLQ^|!2MNE!sN&!@trS!uf%3~!=KtBaM!sQ-!=Ku@aN!sQ-!=Kv@aO!te;iQ^!%QK-aPQaPQ3~!sU/0!&Ey<5Qa:!@yD0a9!@yD3!>o_%5SaQ!yc9!t@$!yS'!#;g$BEQ!3b<9!z9$?!#>W3RfiO3Q!#;;1!sZ03!sZ2!3b9,a!''L$!#JA&a>O2Q!#;R,_<fU!#9>-U!sj%}!s}$!>yR-aS!#K3$!&5G&Q!s7'!tW+!s7&SaTQaS!&5J,3~QaS!sO+aTQ!Fv5,!t5$G!u42Q1>!#:e>Z!#:E%!#:_4[!#:_>\!#:_6!#:\/aE!/}PE!#<,$U!#:d0!'YAD4SQ4J!+-=1Y!$+R-SaV!#9a'!=ABu!&'TL}!&'T$aW!$+v+!$y~<!s}G!Fj:+SaX!#}bD!,YhD!/X+E!#sdD!uV+!sr+!&'2+!+-iq!=AL&!#Fr$!1{>%!{Y+!&%h&!6q7&!G#=,=zQPl!#L<%if5!sZ-2Q!3PM&!#=MR!s+$aSaY!#af$3~Q1iQaU!~H/!7mY%aZ!}D%!#Dh$QaUf5!#BA2]Q1Lfyf!4,t%f6f7fKfM!=BA:!%~a:4m!#=kZ!#q@Bp!#q9m\f^!CVZ$b!#>}D!7Zx,Sa[!#8P'Sa\!&[HM!yZ01!#?$,G!#?$}!#>s/f!#>sIf!#>sUaMQaNQ!#=S>_K!vd/]Qa]!#=SO2!&\N0a1!&\N0!#=G;]!#:d%!0Ho$!&\R%\~Q!&\87a4!&[y5!|,+KQ1LfgfJ!xl'!0Hg%a_!&[~;a0!&[j,a!%?R$!#=Q'!se,!$cv-_<fJ!#=X-J!#=X&!#Y/%!#=H,6!#=H-a7Qa6!#==16!sD/!#==1^l!#==A^qQ^uQ^wQ^z!#5[5!#:},!3QTD!#:}}y!#:}%`!#:}+!#:4F!%6kD!#:4h`!#:4xSaaQ!#8A,a!'3]%!#Et%Q!%JB$Q^xf5Qa;f6f7f@fB!#7nU!&5yX!$#v85!$#v44s!s+$t!s+$u!sh%!#sT+`t!'Vl%!#jN1Yf1O1!#j+'Q`!,7V%!sJ22O1fBQ!#oP$!{F&!#jv7Y!CiJ$Q!#o@%ab!vi&b!#jz&!#8'`E!#8'~!#8',_P!#8'H_P!#8'ta[Qa[!#7sN!#dt;!6Ue,Sac!#7`%d!#7`$l!<E+,ad!%Zq0aQQa\QPt!4pX$!#L0$H!%ZG+Q2Hf[!#7-'!#Nc4^f!#Nc3e!%Z_9!yH$9O1!#jp,!&@C%af!#jp'!#8U3^!tM-aeQ!#8U/!se,!#8U1H!#8U-H!#8U&!#pY%!#8U+!s7'!#9h&Q`~!#8U0`!sD0!#8U'!#:,$!#NW4_c!#NK-_!6Ub+_k!#N'=^r!#N'?_l!#Mx0Q!#4o1!6wu%!#Z:%Q!%Y/$Q_l!#Ez2Yf@O1fPQ1LflfO!#E~,<f>!#56U!%@CQ!#4^6!s+$!$4P9:!&9C&!t=$!sc0!#^V>0!t='5!$;k'1!sL5!,LO$0!&7[&!#G]+1!u%%!&7I'G!va+!4`%$Q]!1s'$a!&E5%ag!$u4$!sV31LfN!';K&a!&D^%ah!sR&!us-!zq%!&=bF!#7~$3_!F2Y%!&1x2!Ga2:3!#HA$Sa!'fI$a!#\T$!G`o&!,9B84:2Sakf1g04;OSal!CG`$!4b7$O2Sa!&@9%am!,9K/!+E&&3^!'46$!#8J<26g04<fg04=OSanQ!s%$!sl$!/:1%Q!s;'Qanf1Q62f1Q13f3!/7G$O1SaoO2Qaof0!#65+!#8&+!xu&!/7i%i4v3mulp?100014vQ14Q_XO2O1!?i55!&}$&3^!/w5%!~Z&3]fGO!&}$03^Q^3!&|c0IO3Sa!8:O'HfJO3Saq!#6853]!4H+$!#5x/akQ5BQal!CF3%ar!%p-'a!$-@%a!'4|%!#5|53]!5,[$!t9$3!58:$!#5|'!se,!#5|-3x!tA,Sf8O2Sat!4fO$Sa!&9A5auO2SavO2SawQ3{Qa!&9D'!#5]-!$LQW!#D]-!&]=;!#D`E!GDi-!$L&EGWQ!5;M$!$K|$!6c[,!#V5$f0!w`3!>tz$ax!FY4&!#Sj&!#lG57Q1IQaw!w>$v!t'&e!s:1]!s:$fK!#6:,K!#DVF!~X'!~M8YQ!#Sh&!}<C!#B`F3!#B`~!#B`,3H!#B`H3H!#B`t`dQ`d!#B`L2Qaj!~{1ai!~{4`e!~{'apQ!~a8`c!~a:`Q!~X/!3G9%ay!~X<^2!~X-`!;sj$!~X+!se,!~X-g04>4Q!~K&!$C>0!tO&t!Gpo'azQ`!'RL%az!$C-0ayQ]!'jv%ay!$BE,!#39,!st%lfUf:O2!Gp3'a!#K;%a{Q2gQ`l!|+&!$BU0!sb+Vf;O2!FV:&Q!$C_&!sK0!}F+!$B4'!sd+Xf=O2!Gp%$Sa|!#5+5|O2Sa!$7z%a!$7z'_<f<!#Dp-<!#ly,^!#ly/!#E$2a!#E$/2g!s7'Sb0Qa!#E31a!sO,b!#E3,`!+q0$!%lR4S!%lR/!7-w+^U!#E3>X!%lR@YO!#l,B!#WU,!$z}E!#WUR]a!#VuI!EP0D!#Vug]!#Vuy!#I%/!'Zw%!#Ne%Q!&-@$Q^Y!#I%'!{#+afFO2!FRa&!9-H%:!#H|T!#:2$p!#Gk<1!#GE2!#:6T!#Gq10!||'!#G;'akf4QalfNf3O2f2!442$Sb!$Qu%b1!#Gq>!%@h$b2!sR&2!#Gq4!&]$~!&]$@3!#JS%!97}$!+EY32l!$[j>!E+$%!+DY,2S!sV@S!sV4!Hx45i4w2I!8z_$!#},$3!#Ma$0123i4x2!Hxn$4xi4y1!vQ$4yi4z1!2&T$zi4{4seg!#N3${o").
Qed.

Lemma facts_of_ok : forall segs E M kn, know_ok segs E M kn -> know_ok segs E M (facts_of kn).
Proof. intros segs E M kn H. rewrite facts_of_filter. apply Forall_forall. intros K HK.
  apply filter_In in HK as [HK _]. exact (proj1 (Forall_forall _ _) H K HK). Qed.

Lemma erange0_sound : forall segs E M kn e rlo rhi,
  know_ok segs E M kn -> erange0 kn e = Some (rlo, rhi) ->
  (rlo <= bv_unsigned (edenot E e) <= rhi)%Z.
Proof. intros. eapply erange_f_sound; [eapply facts_of_ok|]; eassumption. Qed.

Lemma deand_sound : forall E e e' s,
  deand e = (e', s) ->
  (0 <= s)%Z /\ exists rho, (0 <= rho <= s)%Z /\ eqm (bv_unsigned (edenot E e)) (bv_unsigned (edenot E e') - rho)%Z.
Proof.
  intros E e. induction e; intros e' s H; cbn [deand] in H;
    try (injection H as <- <-; split; [lia|]; exists 0%Z; split; [lia|]; exists 0%Z; lia).
  destruct op; try (injection H as <- <-; split; [lia|]; exists 0%Z; split; [lia|]; exists 0%Z; lia).
  -
    destruct (deand e1) as [a' s1] eqn:H1. destruct (deand e2) as [b' s2] eqn:H2. injection H as <- <-.
    destruct (IHe1 a' s1 eq_refl) as (Hs1 & r1 & Hr1 & [q1 Hq1]). destruct (IHe2 b' s2 eq_refl) as (Hs2 & r2 & Hr2 & [q2 Hq2]).
    split; [lia|]. exists (r1 + r2)%Z. split; [lia|].
    cbn [edenot]. pose proof (u_add_eqm (edenot E e1) (edenot E e2)) as [q3 Hq3].
    pose proof (u_add_eqm (edenot E a') (edenot E b')) as [q4 Hq4].
    exists (q3 + q1 + q2 - q4)%Z. lia.
  -
    destruct e2 as [m| | | | | | |]; try (injection H as <- <-; split; [lia|]; exists 0%Z; split; [lia|]; exists 0%Z; lia).
    set (m' := (m mod two64)%Z) in H. set (j := Z.log2 (two64 - m')) in H.
    destruct (Z.eqb (two64 - m') (2 ^ j) && Z.leb j 48)%bool eqn:Hc;
      [|injection H as <- <-; split; [lia|]; exists 0%Z; split; [lia|]; exists 0%Z; lia].
    apply andb_prop in Hc as [Hpow Hj]. apply Z.eqb_eq in Hpow. apply Z.leb_le in Hj.
    destruct (deand e1) as [x' s1] eqn:H1. injection H as <- <-.
    destruct (IHe1 x' s1 eq_refl) as (Hs1 & r1 & Hr1 & [q1 Hq1]).
    assert (Hj0 : (0 <= j)%Z) by (subst j; apply Z.log2_nonneg).
    assert (Hp : (0 < 2 ^ j)%Z) by (apply Z.pow_pos_nonneg; lia).
    split; [lia|].
    assert (Hm' : (0 <= m' < 2 ^ 64)%Z) by (subst m'; unfold two64; apply Z.mod_pos_bound; lia).
    cbn [edenot]. rewrite u_and64, u_lit64. fold two64. fold m'. unfold two64 in Hpow.
    replace m' with (2 ^ 64 - 2 ^ j)%Z by lia.
    pose proof (u64_range (edenot E e1)) as Hx. set (x := bv_unsigned (edenot E e1)) in *.
    rewrite land_highmask by lia.
    pose proof (Z.mod_pos_bound x (2 ^ j) Hp) as Hmod.
    exists (r1 + x mod 2 ^ j)%Z. split; [lia|]. exists q1. lia.
Qed.

Lemma erange_sound : forall segs E M kn e rlo rhi,
  know_ok segs E M kn -> erange kn e = Some (rlo, rhi) ->
  (rlo <= bv_unsigned (edenot E e) <= rhi)%Z.
Proof.
  intros segs E M kn e rlo rhi Hkn H. unfold erange in H.
  pose proof (fun lo hi (He : erange0 kn e = Some (lo, hi)) => erange0_sound segs E M kn e lo hi Hkn He) as H0.
  destruct (deand e) as [e' s] eqn:Hd.
  destruct (Z.eqb s 0); [exact (H0 _ _ H)|].
  destruct (erange0 kn (unlin (lin_of e'))) as [[lo' hi']|] eqn:He'; [|exact (H0 _ _ H)].
  destruct (Z.leb s lo') eqn:Hs; [|exact (H0 _ _ H)]. apply Z.leb_le in Hs.
  pose proof (erange0_sound segs E M kn _ lo' hi' Hkn He') as Hb'.
  assert (Hn : edenot E (unlin (lin_of e')) = edenot E e').
  { rewrite <- (Z_to_bv_bv_unsigned 64 (edenot E (unlin _))), <- (Z_to_bv_bv_unsigned 64 (edenot E e')).
    apply eqm_Z_to_bv. eapply eqm_trans; [apply unlin_sound | apply lin_of_sound]. }
  rewrite Hn in Hb'.
  destruct (deand_sound E e e' s Hd) as (Hs0 & rho & Hrho & [q Hq]).
  pose proof (u64_range (edenot E e)) as Hu. pose proof (u64_range (edenot E e')) as Hu'.

  assert (q = 0%Z) by nia. subst q.
  destruct (erange0 kn e) as [[lo hi]|] eqn:He.
  - pose proof (H0 lo hi eq_refl) as Hb. injection H as <- <-. lia.
  - injection H as <- <-. lia.
Qed.

Lemma base_range_sound : forall segs E M kn e lo hi,
  know_ok segs E M kn -> base_range kn e = Some (lo, hi) ->
  (lo <= bv_unsigned (edenot E e))%Z /\ (bv_unsigned (edenot E e) <= hi)%Z.
Proof.
  intros segs E M kn e lo hi Hkn H. unfold base_range in H.
  destruct e; try exact (erange_sound segs E M kn _ lo hi Hkn H).
  injection H as <- <-. cbn [edenot]. rewrite u_lit64. unfold two64. lia.
Qed.

Lemma zlit64_eq : forall z, zlit64 z = (z mod two64)%Z.
Proof.
  intros z. unfold zlit64. destruct (Z.leb 0 z && Z.ltb z two64)%bool eqn:H; [|reflexivity].
  apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. symmetry. apply Z.mod_small. lia.
Qed.

Lemma lin_nowrap_sound : forall segs E M kn e,
  know_ok segs E M kn -> lin_nowrap kn e = true ->
  bv_unsigned (edenot E e) = (fst (lin_of e) + tden E (snd (lin_of e)))%Z.
Proof.
  intros segs E M kn e Hkn H. unfold lin_nowrap in H.
  destruct (lin_range (erange kn) (fst (lin_of e)) (snd (lin_of e))) as [[lo hi]|] eqn:Hlr; [|discriminate].
  apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. unfold two64 in H2.
  pose proof (lin_range_sound E (erange kn) (fun a lo hi Ha => erange_sound segs E M kn a lo hi Hkn Ha) _ _ _ _ Hlr) as Hb.
  pose proof (lin_of_sound E e) as [q Hq]. unfold lden, uE in Hq.
  pose proof (u64_range (edenot E e)). nia.
Qed.

Lemma lins_e_sound : forall E k a ts, tden E (lins_e k a ts) = (k * uE E a + tden E ts)%Z.
Proof.
  intros E k a ts. induction ts as [|[k' a'] rest IH]; cbn [lins_e tden].
  - destruct (Z.eqb k 0) eqn:Hz; cbn [tden]; [apply Z.eqb_eq in Hz; subst; lia | lia].
  - destruct (expr_eqb a a') eqn:Heq.
    + apply expr_eqb_eq in Heq. subst a'. destruct (Z.eqb (k + k') 0) eqn:Hz; cbn [tden]; [apply Z.eqb_eq in Hz; nia | nia].
    + cbn [tden]. rewrite IH. lia.
Qed.

Lemma lsub_e_sound : forall E ts2 ts1, tden E (lsub_e ts2 ts1) = (tden E ts2 - tden E ts1)%Z.
Proof.
  intros E ts2 ts1. unfold lsub_e. induction ts1 as [|[k a] rest IH]; cbn [fold_right tden]; [lia|].
  rewrite lins_e_sound. cbn [fst snd]. rewrite IH. lia.
Qed.

Lemma find_align_sound : forall segs E base kn a m,
  know_ok segs E base kn -> find_align kn a = Some m ->
  (0 < m)%Z /\ (bv_unsigned (edenot E a) mod m = 0)%Z.
Proof.
  intros segs E base kn a m Hkn. induction kn as [|K rest IH]; cbn [find_align]; intros H; [discriminate|].
  apply Forall_cons_iff in Hkn as [HK Hrest].
  destruct K as [| | | |e' m'| | | | |]; try (apply IH; assumption).
  destruct (expr_eqb a e') eqn:Heq.
  - injection H as <-. apply expr_eqb_eq in Heq. subst e'. exact HK.
  - apply IH; assumption.
Qed.

Lemma ctz_fuel_sound : forall f z, (0 <= ctz_fuel f z)%Z /\ (2 ^ ctz_fuel f z | z)%Z /\ (ctz_fuel f z <= Z.of_nat f)%Z.
Proof.
  induction f as [|f IH]; intros z; cbn [ctz_fuel].
  - split; [lia|]. split; [exists z; lia | lia].
  - destruct (z mod 2 =? 0)%Z eqn:E.
    + destruct (IH (z / 2)%Z) as (A & [q Hq] & C). split; [lia|]. split; [|lia].
      exists q. rewrite Z.pow_add_r by lia. change (2 ^ 1)%Z with 2%Z.
      apply Z.eqb_eq in E. pose proof (Z.div_mod z 2 ltac:(lia)). lia.
    + split; [lia|]. split; [exists z; rewrite Z.pow_0_r; lia | lia].
Qed.

Lemma ctz64_sound : forall z, (0 <= ctz64 z <= 64)%Z /\ (2 ^ ctz64 z | z)%Z.
Proof. intros z. unfold ctz64. destruct (ctz_fuel_sound 64 z) as (A & B & C). cbn [Z.of_nat] in C. split; [lia | exact B]. Qed.

Lemma pow2_divide_le : forall a b, (0 <= a <= b)%Z -> (2 ^ a | 2 ^ b)%Z.
Proof. intros a b H. exists (2 ^ (b - a))%Z. rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.

Lemma divide_mod64 : forall k t, (0 <= k <= 64)%Z -> (2 ^ k | t)%Z -> (2 ^ k | t mod 2 ^ 64)%Z.
Proof.
  intros k t Hk Hd. rewrite Z.mod_eq by lia.
  apply Z.divide_sub_r; [exact Hd|]. apply Z.divide_mul_l. apply pow2_divide_le. lia.
Qed.

Lemma ealign0_sound : forall segs E M kn e,
  know_ok segs E M kn ->
  (0 <= ealign0 kn e <= 64)%Z /\ (2 ^ ealign0 kn e | bv_unsigned (edenot E e))%Z.
Proof.
  intros segs E M kn e Hkn. induction e; cbn [ealign0];
  lazymatch goal with
  | |- context [find_align kn ?e0] =>
      destruct (find_align kn e0) as [m|] eqn:Hfa;
      [ destruct (find_align_sound segs E M kn e0 m Hkn Hfa) as [Hm0 Hmod];
        destruct (0 <? m)%Z eqn:Hp; [|split; [lia | apply Z.divide_1_l]];
        destruct (ctz64_sound m) as [A B]; split; [exact A|];
        eapply Z.divide_trans; [exact B|]; apply Z.mod_divide; [lia | exact Hmod]
      | clear Hfa ]
  end; cbn [edenot].
  -   destruct (ctz64_sound (z mod two64)) as [A B]. split; [exact A|]. rewrite u_lit64. exact B.
  - split; [lia | apply Z.divide_1_l].
  - destruct IHe1 as [A1 B1], IHe2 as [A2 B2].
    pose proof (u64_range (edenot E e1)) as R1. pose proof (u64_range (edenot E e2)) as R2.
    destruct op; try (split; [lia | apply Z.divide_1_l]).
    +   split; [lia|]. rewrite u_add64. apply divide_mod64; [lia|].
      apply Z.divide_add_r; (eapply Z.divide_trans; [apply pow2_divide_le|]; [|eassumption]; lia).
    +   split; [lia|]. rewrite u_sub64. apply divide_mod64; [lia|].
      apply Z.divide_sub_r; (eapply Z.divide_trans; [apply pow2_divide_le|]; [|eassumption]; lia).
    +   destruct (lit_shamt e2) as [s|] eqn:Hs; [|split; [lia | apply Z.divide_1_l]].
      destruct (lit_shamt_sound E e2 s Hs) as [Hsv Hsr]. split; [lia|].
      rewrite u_sll64, Hsv. apply divide_mod64; [lia|].
      eapply Z.divide_trans; [apply (pow2_divide_le _ (ealign0 kn e1 + s)); lia|].
      rewrite Z.pow_add_r by lia. apply Z.mul_divide_mono_r. exact B1.
    +   split; [lia|]. rewrite u_or64.
      set (k := Z.min (ealign0 kn e1) (ealign0 kn e2)).
      assert (D1 : (2 ^ k | bv_unsigned (edenot E e1))%Z) by (eapply Z.divide_trans; [apply pow2_divide_le|exact B1]; lia).
      assert (D2 : (2 ^ k | bv_unsigned (edenot E e2))%Z) by (eapply Z.divide_trans; [apply pow2_divide_le|exact B2]; lia).
      destruct D1 as [q1 Hq1], D2 as [q2 Hq2]. exists (Z.lor q1 q2).
      rewrite Hq1, Hq2. rewrite <- !Z.shiftl_mul_pow2 by lia. rewrite Z.shiftl_lor. reflexivity.
    +   split; [lia|]. rewrite u_and64.
      set (k := Z.max (ealign0 kn e1) (ealign0 kn e2)).
      assert (Hk : (0 <= k)%Z) by lia.

      assert (Hlow : forall x y, (0 <= x)%Z -> (0 <= y)%Z -> (2 ^ k | x)%Z -> (2 ^ k | Z.land x y)%Z).
      { intros x y Hx Hy [q Hq]. exists (Z.land q (Z.shiftr y k)).
        rewrite Hq. rewrite <- !Z.shiftl_mul_pow2 by lia.
        apply Z.bits_inj'. intros i Hi.
        rewrite Z.land_spec.
        destruct (Z.lt_ge_cases i k) as [Hik|Hik].
        - rewrite !Z.shiftl_spec_low by lia. reflexivity.
        - rewrite !Z.shiftl_spec_high by lia. rewrite Z.land_spec, Z.shiftr_spec by lia.
          f_equal. f_equal. lia. }
      destruct (Z.le_ge_cases (ealign0 kn e2) (ealign0 kn e1)) as [Hc|Hc].
      * replace k with (ealign0 kn e1) in * by lia. apply Hlow; [lia | lia | exact B1].
      * replace k with (ealign0 kn e2) in * by lia. rewrite Z.land_comm. apply Hlow; [lia | lia | exact B2].
  - split; [lia | apply Z.divide_1_l].
  - destruct IHe1 as [A1 B1], IHe2 as [A2 B2].
    destruct op; try (split; [lia | apply Z.divide_1_l]).
      split; [lia|]. rewrite u_mul64. apply divide_mod64; [lia|].
    eapply Z.divide_trans; [apply (pow2_divide_le _ (ealign0 kn e1 + ealign0 kn e2)); lia|].
    rewrite Z.pow_add_r by lia. destruct B1 as [p1 Hp1], B2 as [p2 Hp2]. exists (p1 * p2)%Z. rewrite Hp1, Hp2. ring.
  - split; [lia | apply Z.divide_1_l].
  - split; [lia | apply Z.divide_1_l].
  - split; [lia | apply Z.divide_1_l].
Qed.

Lemma find_and_atom_k_some : forall sg ts y mm, find_and_atom_k sg ts = Some (y, mm) ->
  (0 < mm)%Z /\ Z.land (mm + 1) mm = 0%Z.
Proof.
  intros sg. induction ts as [|[k a] r IH]; intros y mm H; [discriminate|].
  assert (DFL : find_and_atom_k sg r = Some (y, mm) -> (0 < mm)%Z /\ Z.land (mm + 1) mm = 0%Z) by (intros H'; exact (IH y mm H')).
  destruct a as [z1|v1|op b1 b2|op b1 b2|op b1 b2|op b1 b2|sx lo n b1|sx kk i n]; cbn [find_and_atom_k] in H; try (apply DFL; exact H).
  destruct op; try (apply DFL; exact H). destruct b2 as [z| | | | | | |]; try (apply DFL; exact H).
  destruct (Z.eqb k sg && Z.ltb 0 z && Z.eqb (Z.land (z + 1) z) 0)%bool eqn:Hc; [|apply DFL; exact H].
  injection H as <- <-. apply andb_prop in Hc as [Hc H3]. apply andb_prop in Hc as [H1 H2].
  apply Z.ltb_lt in H2. apply Z.eqb_eq in H3. auto.
Qed.

Lemma u_and_mask : forall E y mm k, (0 <= k <= 64)%Z -> (mm + 1 = 2 ^ k)%Z ->
  bv_unsigned (edenot E (EAlu ALU_AND y (ELit mm))) = (bv_unsigned (edenot E y) mod 2 ^ k)%Z.
Proof.
  intros E y mm k Hk Hm. cbn [edenot]. rewrite alu_and. unfold v_and.
  pose proof (u64_range (edenot E y)) as Hr.
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)) as Hp.
  pose proof (Z.pow_le_mono_r 2 k 64 ltac:(lia) ltac:(lia)) as Hp64.
  assert (Hones : bv_unsigned (Z_to_bv 64 mm) = Z.ones k).
  { rewrite u_lit64. unfold two64. rewrite Z.ones_equiv. rewrite Z.mod_small by lia. lia. }
  rewrite Hones, Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (bv_unsigned (edenot E y)) (2 ^ k) ltac:(lia)).
  rewrite u_small by lia. reflexivity.
Qed.

Lemma fold_lins_e_sg_sound : forall E sg ts acc,
  tden E (fold_right (fun t a => lins_e (sg * fst t) (snd t) a) acc ts) = (sg * tden E ts + tden E acc)%Z.
Proof.
  intros E sg ts acc. induction ts as [|[k a] rest IH]; cbn [fold_right tden]; [lia|].
  rewrite lins_e_sound. cbn [fst snd]. rewrite IH. lia.
Qed.

Lemma pageup_low_k_sound : forall sg E e m j r,
  (sg = 1 \/ sg = -1)%Z ->
  (0 <= j <= 64)%Z -> m = (2 ^ j)%Z -> pageup_low_k sg e m = Some r ->
  (bv_unsigned (edenot E e) mod m = r)%Z /\ (0 <= r < m)%Z.
Proof.
  intros sg E e m j r Hsg Hj Hm H. unfold pageup_low_k in H.
  destruct (lin_of e) as [c ts] eqn:Hle. cbn [fst snd] in H.
  destruct (find_and_atom_k sg ts) as [[y mm]|] eqn:Hfa; [|discriminate].
  destruct (find_and_atom_k_some sg ts y mm Hfa) as [Hmm Hland].
  destruct (Z.ltb 0 m && Z.eqb ((mm + 1) mod m) 0 && Z.leb (mm + 1) two64)%bool eqn:Hc; [|discriminate].
  apply andb_prop in Hc as [Hc Hle64]. apply andb_prop in Hc as [Hm0 Hdm].
  apply Z.ltb_lt in Hm0. apply Z.eqb_eq in Hdm. apply Z.leb_le in Hle64. unfold two64 in Hle64.
  destruct (lin_of y) as [cy tsy] eqn:Hly. cbn [fst snd] in H.
  set (rest := lins_e (- sg) (EAlu ALU_AND y (ELit mm)) ts) in H.
  destruct (fold_right (fun t acc => lins_e (sg * fst t) (snd t) acc) tsy rest) as [|t0 r0] eqn:Hfold; [|discriminate].
  injection H as <-.
  assert (Hp : (0 < m)%Z) by lia.
  split; [|apply Z.mod_pos_bound; lia].
  assert (HK : exists K, (0 <= K <= 64)%Z /\ (mm + 1 = 2 ^ K)%Z).
  { exists (Z.log2 (mm + 1)).
    pose proof (Z.log2_nonneg (mm + 1)) as HK0.
    destruct (Z.log2_spec (mm + 1) ltac:(lia)) as [HKle HKlt].
    assert (E2 : (mm + 1 = 2 ^ Z.log2 (mm + 1))%Z).
    { destruct (Z.eq_dec (mm + 1) (2 ^ Z.log2 (mm + 1))) as [Heq|Hne]; [exact Heq|]. exfalso.
      assert (Ht1 : Z.testbit (mm + 1) (Z.log2 (mm + 1)) = true) by (apply Z.bit_log2; lia).
      assert (HL : Z.log2 mm = Z.log2 (mm + 1)).
      { apply Z.log2_unique; [lia|]. split; lia. }
      assert (Ht2 : Z.testbit mm (Z.log2 (mm + 1)) = true) by (rewrite <- HL; apply Z.bit_log2; lia).
      pose proof (Z.land_spec (mm + 1) mm (Z.log2 (mm + 1))) as Hls. rewrite Hland, Z.bits_0, Ht1, Ht2 in Hls. discriminate. }
    split; [|exact E2]. split; [lia|].
    destruct (Z.le_gt_cases (Z.log2 (mm + 1)) 64) as [Hok|Hbig]; [exact Hok|]. exfalso.
    rewrite E2 in Hle64. pose proof (Z.pow_lt_mono_r 2 64 (Z.log2 (mm + 1)) ltac:(lia) ltac:(lia)). lia. }
  destruct HK as (K & HKr & HKe).
  pose proof (lin_of_sound E e) as [q1 H1]. unfold lden, uE in H1. rewrite Hle in H1. cbn [fst snd] in H1.
  pose proof (lin_of_sound E y) as [q2 H2]. unfold lden, uE in H2. rewrite Hly in H2. cbn [fst snd] in H2.
  pose proof (lins_e_sound E (- sg) (EAlu ALU_AND y (ELit mm)) ts) as Hrest. fold rest in Hrest. unfold uE in Hrest.
  pose proof (fold_lins_e_sg_sound E sg rest tsy) as Hf. rewrite Hfold in Hf. cbn [tden] in Hf.
  rewrite (u_and_mask E y mm K HKr HKe) in Hrest.
  set (x := bv_unsigned (edenot E y)) in *. set (v := bv_unsigned (edenot E e)) in *.
  rewrite HKe in Hdm. apply Z.mod_divide in Hdm; [|lia]. destruct Hdm as [w1 Hw1].
  destruct (pow2_divide_le K 64 ltac:(lia)) as [w2 Hw2].
  pose proof (Z.div_mod x (2 ^ K) ltac:(lia)) as Hx.
  set (xq := (x / 2 ^ K)%Z) in *. set (xr := (x mod 2 ^ K)%Z) in *.
  assert (E1 : tden E ts = (sg * xr - sg * tden E tsy)%Z) by (clearbody xq xr; destruct Hsg as [-> | ->]; lia).
  assert (E2 : v = (c + sg * cy - sg * (2 ^ K * xq) - (q1 + sg * q2) * 2 ^ 64)%Z) by (clearbody xq xr; destruct Hsg as [-> | ->]; lia).
  rewrite E2. rewrite Hw2, Hw1.
  replace (c + sg * cy - sg * (w1 * m * xq) - (q1 + sg * q2) * (w2 * (w1 * m)))%Z
     with (c + sg * cy + (- sg * w1 * xq - (q1 + sg * q2) * w2 * w1) * m)%Z by ring.
  apply Z.mod_add. lia.
Qed.

Lemma pageup_low_sound : forall E e m j r,
  (0 <= j <= 64)%Z -> m = (2 ^ j)%Z -> pageup_low e m = Some r ->
  (bv_unsigned (edenot E e) mod m = r)%Z /\ (0 <= r < m)%Z.
Proof.
  intros E e m j r Hj Hm H. unfold pageup_low in H.
  destruct (pageup_low_k 1 e m) as [r1|] eqn:H1.
  - injection H as <-. eapply (pageup_low_k_sound 1); eauto.
  - eapply (pageup_low_k_sound (-1)); eauto.
Qed.

Lemma pageup_align_sound : forall E e,
  (0 <= pageup_align e <= 64)%Z /\ (2 ^ pageup_align e | bv_unsigned (edenot E e))%Z.
Proof.
  intros E e. unfold pageup_align.
  destruct (match find_and_atom_k 1 (snd (lin_of e)) with Some p => Some p | None => find_and_atom_k (-1) (snd (lin_of e)) end)
    as [[y mm]|] eqn:Hfa; [|split; [lia | apply Z.divide_1_l]].
  set (k := ctz64 (mm + 1)).
  destruct (Z.eqb (mm + 1) (2 ^ k) && Z.leb k 64)%bool eqn:Hc; cbv iota beta; [|split; [lia | apply Z.divide_1_l]].
  apply andb_prop in Hc as [Hm Hk64]. apply Z.eqb_eq in Hm. apply Z.leb_le in Hk64.
  pose proof (ctz64_sound (mm + 1)) as [Hk0 _]. fold k in Hk0.
  destruct (pageup_low e (mm + 1)) as [r|] eqn:Hpl; [|split; [lia | apply Z.divide_1_l]].
  destruct r as [|rp|rn]; try (split; [lia | apply Z.divide_1_l]).
  destruct (pageup_low_sound E e (mm + 1) k 0 ltac:(lia) Hm Hpl) as [Hmod _].
  split; [lia|]. rewrite <- Hm. apply Z.mod_divide; [lia | exact Hmod].
Qed.

Lemma ealign_sound : forall segs E M kn e,
  know_ok segs E M kn ->
  (0 <= ealign kn e <= 64)%Z /\ (2 ^ ealign kn e | bv_unsigned (edenot E e))%Z.
Proof.
  intros segs E M kn e Hkn. unfold ealign.
  pose proof (ealign0_sound segs E M (facts_of kn) e ltac:(eapply facts_of_ok; exact Hkn)) as [A1 B1].
  pose proof (pageup_align_sound E e) as [A2 B2].
  destruct (Z.max_spec (ealign0 (facts_of kn) e) (pageup_align e)) as [[_ ->]|[_ ->]]; split; try lia; assumption.
Qed.

Lemma u_srl_lit : forall E e s,
  bv_unsigned (edenot E (EAlu ALU_SRL e (ELit s))) = (bv_unsigned (edenot E e) / 2 ^ ((s mod two64) mod 64))%Z.
Proof.
  intros E e s. cbn [edenot]. rewrite alu_srl. unfold v_srl. rewrite (u_lit64 s).
  pose proof (u64_range (edenot E e)) as Hr.
  pose proof (Z.mod_pos_bound (s mod two64) 64 ltac:(lia)) as Hm.
  rewrite Z.shiftr_div_pow2 by lia.
  assert (Hp : (0 < 2 ^ ((s mod two64) mod 64))%Z) by (apply Z.pow_pos_nonneg; lia).
  set (m := (2 ^ ((s mod two64) mod 64))%Z) in *.
  assert (bv_unsigned (edenot E e) / m <= bv_unsigned (edenot E e))%Z.
  { apply Z.div_le_upper_bound; [exact Hp|]. nia. }
  pose proof (Z.div_pos (bv_unsigned (edenot E e)) m ltac:(lia) ltac:(lia)).
  rewrite u_small by lia. reflexivity.
Qed.

Lemma fold_lins_e_sound : forall E q ts acc,
  tden E (fold_right (fun t a => lins_e (q * fst t) (snd t) a) acc ts) = (q * tden E ts + tden E acc)%Z.
Proof.
  intros E q ts acc. induction ts as [|[k a] rest IH]; cbn [fold_right tden]; [lia|].
  rewrite lins_e_sound. cbn [fst snd]. rewrite IH. lia.
Qed.

Lemma u_srl_rem : forall E e s, (0 <= s < 64)%Z ->
  bv_unsigned (edenot E (srl_rem e (2 ^ s))) = (bv_unsigned (edenot E e) mod 2 ^ s)%Z.
Proof.
  intros E e s Hs. unfold srl_rem. cbn [edenot]. rewrite alu_and. unfold v_and.
  pose proof (u64_range (edenot E e)) as Hr.
  pose proof (Z.pow_pos_nonneg 2 s ltac:(lia) ltac:(lia)) as Hp.
  pose proof (Z.pow_le_mono_r 2 s 63 ltac:(lia) ltac:(lia)) as Hp63.
  assert (Hones : bv_unsigned (Z_to_bv 64 (2 ^ s - 1)) = Z.ones s).
  { rewrite u_lit64. unfold two64. rewrite Z.ones_equiv. change (2 ^ 63)%Z with 9223372036854775808%Z in Hp63.
    rewrite Z.mod_small by lia. reflexivity. }
  rewrite Hones, Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (bv_unsigned (edenot E e)) (2 ^ s) ltac:(lia)).
  rewrite u_small by lia. reflexivity.
Qed.

Lemma srl_expand_sound : forall segs E M kn ts c ts',
  know_ok segs E M kn -> srl_expand kn ts = (c, ts') ->
  tden E ts = (c + tden E ts')%Z.
Proof.
  intros segs E M kn ts. induction ts as [|[k a] rest IH]; intros c ts' Hkn H; cbn [srl_expand] in H.
  - injection H as <- <-. cbn [tden]. lia.
  - destruct (srl_expand kn rest) as [c0 t0] eqn:Hr.
    specialize (IH c0 t0 Hkn eq_refl).
    assert (KEEP : (c, ts') = (c0, lins_e k a t0) -> tden E ((k, a) :: rest) = (c + tden E ts')%Z).
    { intros HK. injection HK as -> ->. cbn [tden]. rewrite lins_e_sound. unfold uE. lia. }
    destruct a as [| |op e b| | | | |]; try (apply KEEP; congruence).
    destruct op; try (apply KEEP; congruence).
    2: {
      destruct b as [mk| | | | | | |]; try (apply KEEP; congruence).
      destruct (highmask_s mk) as [s|] eqn:Hhm; [|apply KEEP; congruence].
      destruct (lin_nowrap kn e) eqn:Hnw; [|apply KEEP; congruence].
      injection H as <- <-.
      unfold highmask_s in Hhm.
      set (m' := (mk mod two64)%Z) in Hhm.
      destruct (Z.eqb (two64 - m') (2 ^ Z.log2 (two64 - m')) && Z.ltb 0 (Z.log2 (two64 - m')) && Z.ltb (Z.log2 (two64 - m')) 64)%bool eqn:Hc; [|discriminate].
      injection Hhm as Hs. rewrite Hs in Hc.
      apply andb_prop in Hc as [Hc Hs64]. apply andb_prop in Hc as [Hm Hs0].
      apply Z.eqb_eq in Hm. apply Z.ltb_lt in Hs0. apply Z.ltb_lt in Hs64.
      pose proof (lin_nowrap_sound segs E M kn e Hkn Hnw) as He.
      set (x := bv_unsigned (edenot E e)) in *.
      pose proof (u64_range (edenot E e)) as Hxr. fold x in Hxr.
      assert (Hp : (0 < 2 ^ s < 2 ^ 64)%Z) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_lt_mono_r; lia]).
      assert (Hand : bv_unsigned (edenot E (EAlu ALU_AND e (ELit mk))) = (x - x mod 2 ^ s)%Z).
      { cbn [edenot]. fold x.
        rewrite alu_and. unfold v_and. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod. fold x.
        assert (Hmm : (mk mod 2 ^ 64 = 2 ^ 64 - 2 ^ s)%Z).
        { subst m'. unfold two64 in Hm. clear - Hm. lia. }
        rewrite Hmm. rewrite land_highmask by lia.
        pose proof (Z.mod_pos_bound x (2 ^ s) ltac:(lia)) as Hxs. unfold two64 in Hxr. pose proof (Z.mod_le x (2 ^ s) ltac:(lia) ltac:(lia)) as Hxl. apply Z.mod_small. clear - Hxs Hxr Hp Hxl. lia. }
      assert (Hrem : uE E (srl_rem e (2 ^ s)) = (x mod 2 ^ s)%Z).
      { unfold uE. subst x. apply u_srl_rem. lia. }
      cbn [tden]. rewrite lins_e_sound, fold_lins_e_sound.
      unfold uE in Hrem |- *. rewrite Hand, Hrem.
      destruct (lin_of e) as [ce te] eqn:Hle. cbn [fst snd] in *.
      assert (QX : (k * x = k * ce + k * tden E te)%Z) by (rewrite He; ring).
      clearbody x. clear - IH QX. lia. }
    destruct b as [s| | | | | | |]; try (apply KEEP; congruence).
    destruct (Z.eqb (k mod 2 ^ ((s mod two64) mod 64)) 0 && lin_nowrap kn e)%bool eqn:Hc; [|apply KEEP; congruence].
    apply andb_prop in Hc as [Hdiv Hnw]. apply Z.eqb_eq in Hdiv.
    pose proof (Z.mod_pos_bound (s mod two64) 64 ltac:(lia)) as Hs64.
    set (m := (2 ^ ((s mod two64) mod 64))%Z) in *.
    assert (Hm : (0 < m)%Z) by (subst m; apply Z.pow_pos_nonneg; lia).
    pose proof (lin_nowrap_sound segs E M kn e Hkn Hnw) as He.
    pose proof (u_srl_lit E e s) as Hsv. fold m in Hsv.
    set (q := (k / m)%Z) in *.
    assert (Hk : k = (q * m)%Z) by (subst q; rewrite Z.mul_comm; apply Z_div_exact_2; lia).
    set (x := bv_unsigned (edenot E e)) in *.
    pose proof (Z.div_mod x m ltac:(lia)) as Hxm. pose proof (Z.mod_pos_bound x m ltac:(lia)) as Hrm.
    set (r := (x mod m)%Z) in *. set (d := (x / m)%Z) in *.
    assert (Hrem : uE E (srl_rem e m) = r).
    { unfold uE. subst r x m. apply u_srl_rem. lia. }
    destruct (Z.leb ((s mod two64) mod 64) (ealign kn e)) eqn:Hal.
    +
      injection H as <- <-.
      apply Z.leb_le in Hal.
      destruct (ealign_sound segs E M kn e Hkn) as [Hab Hdv]. fold x in Hdv.
      assert (Hr0 : r = 0%Z).
      { subst r. apply Z.mod_divide; [lia|]. eapply Z.divide_trans; [|exact Hdv]. subst m. apply pow2_divide_le. lia. }
      cbn [tden]. rewrite fold_lins_e_sound.
      unfold uE in *. rewrite Hsv. fold d.
      assert (Hkd : (k * d = q * x - q * r)%Z) by (rewrite Hk, Hxm; ring).
      destruct (lin_of e) as [ce te] eqn:Hle. cbn [fst snd] in *.
      assert (QX : (q * x = q * ce + q * tden E te)%Z) by (rewrite He; ring).

      rewrite Hr0, Z.mul_0_r, Z.sub_0_r in Hkd. clearbody m q x d r. clear - Hkd IH QX. lia.
    + injection H as <- <-.
      cbn [tden]. rewrite lins_e_sound, fold_lins_e_sound.
      unfold uE in Hrem |- *. rewrite Hsv, Hrem. fold d.
      assert (Hkd : (k * d = q * x - q * r)%Z) by (rewrite Hk, Hxm; ring).
      destruct (lin_of e) as [ce te] eqn:Hle. cbn [fst snd] in *.
      assert (QX : (q * x = q * ce + q * tden E te)%Z) by (rewrite He; ring).

      clearbody m q x d r. clear - Hkd IH QX. lia.
Qed.

Definition sfact_ok (E : env) (f : sfact) : Prop :=
  (fst (snd f) <= tden E (fst f) <= snd (snd f))%Z.

Lemma sum_fact_x_sound : forall segs E M allkn ts lo hi,
  know_ok segs E M allkn -> (lo <= tden E ts <= hi)%Z -> Forall (sfact_ok E) (sum_fact_x allkn ts lo hi).
Proof.
  intros segs E M allkn ts lo hi Hall Hb. unfold sum_fact_x.
  destruct (srl_expand allkn ts) as [c2 ts2] eqn:Hx.
  pose proof (srl_expand_sound segs E M allkn ts c2 ts2 Hall Hx) as S1.
  destruct ts2 as [|t r]; [constructor|]. destruct (Z.eqb c2 0); [constructor|].
  constructor; [|constructor]. unfold sfact_ok. cbn [fst snd]. lia.
Qed.

Lemma fact_nowrap_sound : forall segs E M allkn e lo hi,
  know_ok segs E M allkn -> fact_nowrap allkn e hi = true ->
  (lo <= bv_unsigned (edenot E e) <= hi)%Z ->
  bv_unsigned (edenot E e) = (fst (lin_of e) + tden E (snd (lin_of e)))%Z.
Proof.
  intros segs E M allkn e lo hi Hall H Hb. unfold fact_nowrap in H.
  destruct (lin_range (erange allkn) (fst (lin_of e)) (snd (lin_of e))) as [[a b]|] eqn:Hlr; [|discriminate].
  apply andb_prop in H as [H1 H2]. apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. unfold two64 in H1, H2.
  pose proof (lin_range_sound E (erange allkn) (fun a lo hi Ha => erange_sound segs E M allkn a lo hi Hall Ha) _ _ _ _ Hlr) as Hr.
  pose proof (lin_of_sound E e) as [q Hq]. unfold lden, uE in Hq.
  pose proof (u64_range (edenot E e)). nia.
Qed.

Lemma sum_facts_sound : forall segs E M allkn kn,
  know_ok segs E M allkn -> know_ok segs E M kn -> Forall (sfact_ok E) (sum_facts allkn kn).
Proof.
  intros segs E M allkn kn Hall Hkn. induction kn as [|K rest IH]; cbn [sum_facts]; [constructor|].
  apply Forall_cons_iff in Hkn as [HK Hrest]. specialize (IH Hrest).
  destruct K as [| | | | |e lo hi| | | |]; try exact IH.
  assert (GEN : forall c ts, lin_of e = (c, ts) -> fact_nowrap allkn e hi = true ->
               Forall (sfact_ok E) ((ts, ((lo - c)%Z, (hi - c)%Z)) :: sum_fact_x allkn ts (lo - c)%Z (hi - c)%Z ++ sum_facts allkn rest)).
  { intros c ts Hle Hnw. cbn [kentry_ok] in HK.
    pose proof (fact_nowrap_sound segs E M allkn e lo hi Hall Hnw HK) as He. rewrite Hle in He. cbn [fst snd] in He.
    constructor.
    - unfold sfact_ok. cbn [fst snd]. lia.
    - apply Forall_app. split; [|exact IH]. eapply sum_fact_x_sound; [exact Hall | lia]. }
  destruct e; try exact IH;
    (destruct (lin_of _) as [c [|t1 [|t2 ts]]] eqn:Hle; try exact IH;
     pose proof (GEN _ _ eq_refl) as GEN';
     destruct (fact_nowrap allkn _ hi) eqn:Hnw; [exact (GEN' eq_refl) | exact IH]).
Qed.

Lemma sub_fact_sound : forall E q fts ts,
  tden E (sub_fact q fts ts) = (tden E ts - q * tden E fts)%Z.
Proof.
  intros E q fts ts. unfold sub_fact. induction fts as [|[k a] r IH]; cbn [fold_right tden]; [lia|].
  rewrite lins_e_sound. cbn [fst snd]. rewrite IH. lia.
Qed.

Lemma sum_subst_sound : forall E fs ts lo hi hit ts' lo' hi' hit',
  Forall (sfact_ok E) fs ->
  sum_subst fs ts lo hi hit = (ts', (lo', hi'), hit') ->
  (tden E ts' + lo' <= tden E ts + lo)%Z /\ (tden E ts + hi <= tden E ts' + hi')%Z.
Proof.
  intros E fs. induction fs as [|[fts [flo fhi]] r IH]; intros ts lo hi hit ts' lo' hi' hit' Hfs H; cbn [sum_subst] in H.
  - injection H as <- <- <- <-. lia.
  - apply Forall_cons_iff in Hfs as [Hf Hr]. unfold sfact_ok in Hf. cbn [fst snd] in Hf.
    destruct (fact_quot fts ts None) as [q|]; [|exact (IH _ _ _ _ _ _ _ _ Hr H)].
    pose proof (sub_fact_sound E q fts ts) as Hs.
    destruct (Z.leb 0 q) eqn:Hq.
    + apply Z.leb_le in Hq. pose proof (IH _ _ _ _ _ _ _ _ Hr H) as [A B]. rewrite Hs in A, B. nia.
    + apply Z.leb_gt in Hq. pose proof (IH _ _ _ _ _ _ _ _ Hr H) as [A B]. rewrite Hs in A, B. nia.
Qed.

Lemma lin_test_rel_sound : forall segs E M kn c ts test,
  know_ok segs E M kn -> lin_test_rel kn c ts test = true ->
  exists lo hi, test lo hi = true /\ (lo <= c + tden E ts <= hi)%Z.
Proof.
  intros segs E M kn c ts test Hkn H. unfold lin_test_rel in H.
  pose proof (sum_facts_sound segs E M kn kn Hkn Hkn) as Hfs.
  destruct (sum_facts kn kn) as [|f fs] eqn:Hsf; [discriminate|].
  destruct (sum_subst (f :: fs) ts 0 0 false) as [[ts' [lo0 hi0]] hit] eqn:Hss.
  destruct hit; [|discriminate].
  pose proof (sum_subst_sound E _ _ _ _ _ _ _ _ _ Hfs Hss) as [A B].
  destruct (lin_range (erange kn) c ts') as [[lo hi]|] eqn:Hlr; [|discriminate].
  pose proof (lin_range_sound E (erange kn) (fun a lo hi Ha => erange_sound segs E M kn a lo hi Hkn Ha) _ _ _ _ Hlr) as Hb.
  exists (lo + lo0)%Z, (hi + hi0)%Z. split; [exact H|]. lia.
Qed.

Lemma lin_test_sound : forall segs E M kn c ts test,
  know_ok segs E M kn -> lin_test kn c ts test = true ->
  exists lo hi, test lo hi = true /\ (lo <= c + tden E ts <= hi)%Z.
Proof.
  intros segs E M kn c ts test Hkn H. unfold lin_test in H.
  destruct (lin_range (erange kn) c ts) as [[lo hi]|] eqn:Hlr; [|exact (lin_test_rel_sound segs E M kn c ts test Hkn H)].
  destruct (test lo hi) eqn:Ht; [|exact (lin_test_rel_sound segs E M kn c ts test Hkn H)].
  pose proof (lin_range_sound E (erange kn) (fun a lo hi Ha => erange_sound segs E M kn a lo hi Hkn Ha) _ _ _ _ Hlr) as Hb.
  exists lo, hi. split; [exact Ht | exact Hb].
Qed.

Lemma lin_brange_sound : forall segs E M kn e lo hi,
  know_ok segs E M kn -> lin_brange kn e = Some (lo, hi) -> (lo <= bv_unsigned (edenot E e) <= hi)%Z.
Proof.
  intros segs E M kn e lo hi Hkn H. unfold lin_brange in H.
  pose proof (sum_facts_sound segs E M kn kn Hkn Hkn) as Hfs.
  destruct (sum_facts kn kn) as [|f fs] eqn:Hsf; [discriminate|].
  destruct (sum_subst (f :: fs) (snd (lin_of e)) 0 0 false) as [[ts' [lo0 hi0]] hit] eqn:Hss.
  destruct hit; [|discriminate].
  pose proof (sum_subst_sound E _ _ _ _ _ _ _ _ _ Hfs Hss) as [A B].
  destruct (lin_range (erange kn) (fst (lin_of e)) ts') as [[l h]|] eqn:Hlr; [|discriminate].
  destruct (Z.leb 0 (l + lo0) && Z.ltb (h + hi0) two64)%bool eqn:Hc; [|discriminate]. injection H as <- <-.
  apply andb_prop in Hc as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. unfold two64 in H2.
  pose proof (lin_range_sound E (erange kn) (fun a lo hi Ha => erange_sound segs E M kn a lo hi Hkn Ha) _ _ _ _ Hlr) as Hb.
  pose proof (lin_of_sound E e) as [q Hq]. unfold lden, uE in Hq.
  pose proof (u64_range (edenot E e)). nia.
Qed.

Lemma tden_map_scale : forall E sc ts,
  tden E (List.map (fun t => ((sc * fst t)%Z, snd t)) ts) = (sc * tden E ts)%Z.
Proof. intros E sc ts. induction ts as [|[k a] rest IH]; cbn [List.map tden fst snd]; [lia|]. rewrite IH. lia. Qed.
Lemma lin_srange_sound : forall segs E M kn e lo hi,
  know_ok segs E M kn -> lin_srange kn e = Some (lo, hi) -> (lo <= bv_unsigned (edenot E e) <= hi)%Z.
Proof.
  intros segs E M kn e lo hi Hkn H. unfold lin_srange in H.
  set (j := srl_scale_need (snd (lin_of e))) in H.
  destruct (if Z.leb 0 j then Z.leb j 24 else false) eqn:Hj; [|discriminate].
  assert (Hj0 : (0 <= j)%Z) by (destruct (Z.leb_spec 0 j); [assumption|discriminate]).
  assert (Hsc : (0 < 2 ^ j)%Z) by (apply Z.pow_pos_nonneg; lia).
  destruct (srl_expand kn (List.map (fun t => ((2 ^ j * fst t)%Z, snd t)) (snd (lin_of e)))) as [c2 t2] eqn:Hx2.
  pose proof (srl_expand_sound segs E M kn _ _ _ Hkn Hx2) as S2. rewrite tden_map_scale in S2.
  destruct (if has_srl t2 then srl_expand kn t2 else (0%Z, t2)) as [c3 t3] eqn:Hx3.
  assert (S3 : tden E t2 = (c3 + tden E t3)%Z).
  { destruct (has_srl t2); [exact (srl_expand_sound segs E M kn _ _ _ Hkn Hx3) | injection Hx3 as <- <-; lia]. }
  destruct (lin_range (erange kn) (2 ^ j * fst (lin_of e) + c2 + c3)%Z t3) as [[lo' hi']|] eqn:Hlr; [|discriminate].
  pose proof (lin_range_sound E (erange kn) (fun a lo hi Ha => erange_sound segs E M kn a lo hi Hkn Ha) _ _ _ _ Hlr) as Hb.
  destruct (Z.leb_spec 0 (zcdiv lo' (2 ^ j))) as [Hlo0|Hlo0]; [|discriminate].
  destruct (Z.leb_spec (zcdiv lo' (2 ^ j)) (hi' / 2 ^ j)) as [Hlohi|Hlohi]; [|discriminate].
  destruct (Z.ltb_spec (hi' / 2 ^ j) two64) as [Hhi|Hhi]; [|discriminate]. injection H as <- <-.
  pose proof (lin_of_sound E e) as [q Hq]. unfold lden, uE in Hq.
  pose proof (u64_range (edenot E e)) as Ru. unfold two64 in *.
  set (L := (fst (lin_of e) + tden E (snd (lin_of e)))%Z) in *.
  assert (HL : (lo' <= 2 ^ j * L <= hi')%Z) by (unfold L; lia).
  assert (Hfl : (L <= hi' / 2 ^ j)%Z) by (apply Z.div_le_lower_bound; lia).
  assert (Hce : (zcdiv lo' (2 ^ j) <= L)%Z).
  { unfold zcdiv. assert ((- L) <= (- lo') / 2 ^ j)%Z by (apply Z.div_le_lower_bound; lia). lia. }
  assert (q = 0%Z) by nia. subst q. lia.
Qed.
Lemma lin_srange_exact : forall segs E M kn e lo hi,
  know_ok segs E M kn -> lin_srange kn e = Some (lo, hi) ->
  bv_unsigned (edenot E e) = (fst (lin_of e) + tden E (snd (lin_of e)))%Z.
Proof.
  intros segs E M kn e lo hi Hkn H. unfold lin_srange in H.
  set (j := srl_scale_need (snd (lin_of e))) in H.
  destruct (if Z.leb 0 j then Z.leb j 24 else false) eqn:Hj; [|discriminate].
  assert (Hj0 : (0 <= j)%Z) by (destruct (Z.leb_spec 0 j); [assumption|discriminate]).
  assert (Hsc : (0 < 2 ^ j)%Z) by (apply Z.pow_pos_nonneg; lia).
  destruct (srl_expand kn (List.map (fun t => ((2 ^ j * fst t)%Z, snd t)) (snd (lin_of e)))) as [c2 t2] eqn:Hx2.
  pose proof (srl_expand_sound segs E M kn _ _ _ Hkn Hx2) as S2. rewrite tden_map_scale in S2.
  destruct (if has_srl t2 then srl_expand kn t2 else (0%Z, t2)) as [c3 t3] eqn:Hx3.
  assert (S3 : tden E t2 = (c3 + tden E t3)%Z).
  { destruct (has_srl t2); [exact (srl_expand_sound segs E M kn _ _ _ Hkn Hx3) | injection Hx3 as <- <-; lia]. }
  destruct (lin_range (erange kn) (2 ^ j * fst (lin_of e) + c2 + c3)%Z t3) as [[lo' hi']|] eqn:Hlr; [|discriminate].
  pose proof (lin_range_sound E (erange kn) (fun a lo hi Ha => erange_sound segs E M kn a lo hi Hkn Ha) _ _ _ _ Hlr) as Hb.
  destruct (Z.leb_spec 0 (zcdiv lo' (2 ^ j))) as [Hlo0|Hlo0]; [|discriminate].
  destruct (Z.leb_spec (zcdiv lo' (2 ^ j)) (hi' / 2 ^ j)) as [Hlohi|Hlohi]; [|discriminate].
  destruct (Z.ltb_spec (hi' / 2 ^ j) two64) as [Hhi|Hhi]; [|discriminate]. injection H as <- <-.
  pose proof (lin_of_sound E e) as [q Hq]. unfold lden, uE in Hq.
  pose proof (u64_range (edenot E e)) as Ru. unfold two64 in *.
  set (L := (fst (lin_of e) + tden E (snd (lin_of e)))%Z) in *.
  assert (HL : (lo' <= 2 ^ j * L <= hi')%Z) by (unfold L; lia).
  assert (Hfl : (L <= hi' / 2 ^ j)%Z) by (apply Z.div_le_lower_bound; lia).
  assert (Hce : (zcdiv lo' (2 ^ j) <= L)%Z).
  { unfold zcdiv. assert ((- L) <= (- lo') / 2 ^ j)%Z by (apply Z.div_le_lower_bound; lia). lia. }
  assert (q = 0%Z) by nia. subst q. lia.
Qed.

Lemma xlo_sound : forall segs E M kn e lo,
  know_ok segs E M kn -> xlo kn e = Some lo -> (lo <= bv_unsigned (edenot E e))%Z.
Proof.
  intros segs E M kn e lo Hkn H. unfold xlo in H.
  destruct e; try (destruct (erange kn _) as [[l h]|] eqn:Her;
                   [ injection H as <-; exact (proj1 (erange_sound segs E M kn _ l h Hkn Her))
                   | destruct (lin_brange kn _) as [[l h]|] eqn:Hbr;
                     [ injection H as <-; exact (proj1 (lin_brange_sound segs E M kn _ l h Hkn Hbr))
                     | destruct (lin_srange kn _) as [[l h]|] eqn:Hsr; [|discriminate]; injection H as <-;
                       exact (proj1 (lin_srange_sound segs E M kn _ l h Hkn Hsr)) ] ]).
  injection H as <-. cbn [edenot]. rewrite u_lit64, zlit64_eq. lia.
Qed.

Lemma xhi_sound : forall segs E M kn e hi,
  know_ok segs E M kn -> xhi kn e = Some hi -> (bv_unsigned (edenot E e) <= hi)%Z.
Proof.
  intros segs E M kn e hi Hkn H. unfold xhi in H.
  destruct e; try (destruct (erange kn _) as [[l h]|] eqn:Her;
                   [ injection H as <-; exact (proj2 (erange_sound segs E M kn _ l h Hkn Her))
                   | destruct (lin_brange kn _) as [[l h]|] eqn:Hbr;
                     [ injection H as <-; exact (proj2 (lin_brange_sound segs E M kn _ l h Hkn Hbr))
                     | destruct (lin_srange kn _) as [[l h]|] eqn:Hsr; [|discriminate]; injection H as <-;
                       exact (proj2 (lin_srange_sound segs E M kn _ l h Hkn Hsr)) ] ]).
  injection H as <-. cbn [edenot]. rewrite u_lit64, zlit64_eq. lia.
Qed.

Lemma lin_nowrapR_sound : forall segs E M kn e,
  know_ok segs E M kn -> lin_nowrapR kn e = true ->
  bv_unsigned (edenot E e) = (fst (lin_of e) + tden E (snd (lin_of e)))%Z.
Proof.
  intros segs E M kn e Hkn H. unfold lin_nowrapR in H.
  destruct (srl_expand kn (snd (lin_of e))) as [c2 t2] eqn:Hx.
  lazymatch type of H with (if ?c then _ else _) = _ => destruct c eqn:Ht0 end.
  2: {
       destruct (lin_srange kn e) as [[slo shi]|] eqn:Hs; [|discriminate]. exact (lin_srange_exact segs E M kn e slo shi Hkn Hs). }
  clear H. rename Ht0 into H.
  apply (lin_test_sound segs E M kn) in H as (lo & hi & Ht & Hb); [|exact Hkn].
  pose proof (srl_expand_sound segs E M kn _ _ _ Hkn Hx) as S1.
  apply andb_prop in Ht as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. unfold two64 in H2.
  pose proof (lin_of_sound E e) as [q Hq]. unfold lden, uE in Hq.
  pose proof (u64_range (edenot E e)). nia.
Qed.

Lemma lin_apart_sound : forall segs E M kn b1 k1 n1 b2 k2 n2,
  know_ok segs E M kn -> lin_apart kn b1 k1 n1 b2 k2 n2 = true ->
  ((estart E (SA b1 k1) + n1 <= estart E (SA b2 k2))%Z
   \/ (estart E (SA b2 k2) + n2 <= estart E (SA b1 k1))%Z).
Proof.
  intros segs E M kn b1 k1 n1 b2 k2 n2 Hkn H. unfold lin_apart in H.
  destruct (shares_var b1 b2); [|discriminate]. unfold lin_apart0 in H.
  apply andb_prop in H as [H Hm]. apply andb_prop in H as [Hw1 Hw2].
  pose proof (lin_nowrapR_sound segs E M kn b1 Hkn Hw1) as E1.
  pose proof (lin_nowrapR_sound segs E M kn b2 Hkn Hw2) as E2.
  destruct (lin_of b1) as [c1 ts1] eqn:Hl1. destruct (lin_of b2) as [c2 ts2] eqn:Hl2. cbn [fst snd] in *.
  apply (lin_test_sound segs E M kn) in Hm as (lo & hi & Hm & Hb); [|exact Hkn].
  rewrite lsub_e_sound in Hb. unfold estart. cbn [a_base a_off]. rewrite E1, E2.
  apply orb_prop in Hm as [Hm|Hm]; apply Z.leb_le in Hm; lia.
Qed.

Fixpoint xt_den (E : env) (ts : xterms) : Z :=
  match ts with [] => 0 | (e, k) :: r => (bv_unsigned (edenot E e) + k + xt_den E r)%Z end.

Lemma xt_lin_sound : forall segs E M kn ts,
  know_ok segs E M kn -> xt_nowrap kn ts = true ->
  (xt_const ts + tden E (xt_lin ts))%Z = xt_den E ts.
Proof.
  intros segs E M kn ts Hkn. induction ts as [|[e k] r IH]; cbn [xt_nowrap xt_const xt_lin xt_den]; intros H.
  - cbn [tden]. lia.
  - apply andb_prop in H as [H1 H2].
    pose proof (lin_nowrapR_sound segs E M kn e Hkn H1) as He.
    specialize (IH H2).
    assert (FR : forall ts acc, tden E (fold_right (fun t a => lins_e (fst t) (snd t) a) acc ts) = (tden E ts + tden E acc)%Z).
    { intros ts0 acc. induction ts0 as [|[k' a'] rest IH0]; cbn [fold_right tden]; [lia|].
      rewrite lins_e_sound. cbn [fst snd]. rewrite IH0. lia. }
    rewrite FR. rewrite He. lia.
Qed.

Lemma lin_ge0_scaled_sound : forall segs E M kn c ts,
  know_ok segs E M kn -> lin_ge0_scaled kn c ts = true -> (0 <= c + tden E ts)%Z.
Proof.
  intros segs E M kn c ts Hkn H. unfold lin_ge0_scaled in H.
  set (j := srl_scale_need ts) in H.
  destruct (if Z.ltb 0 j then Z.leb j 24 else false) eqn:Hj; [|discriminate].
  assert (Hj0 : (0 < j)%Z) by (destruct (Z.ltb_spec 0 j); [assumption|discriminate]).
  assert (Hsc : (0 < 2 ^ j)%Z) by (apply Z.pow_pos_nonneg; lia).
  destruct (srl_expand kn (List.map (fun t => ((2 ^ j * fst t)%Z, snd t)) ts)) as [c2 t2] eqn:Hx2.
  pose proof (srl_expand_sound segs E M kn _ _ _ Hkn Hx2) as S2. rewrite tden_map_scale in S2.
  destruct (if has_srl t2 then srl_expand kn t2 else (0%Z, t2)) as [c3 t3] eqn:Hx3.
  assert (S3 : tden E t2 = (c3 + tden E t3)%Z).
  { destruct (has_srl t2); [exact (srl_expand_sound segs E M kn _ _ _ Hkn Hx3) | injection Hx3 as <- <-; lia]. }
  apply (lin_test_sound segs E M kn) in H as (lo & hi & Hr & Hb); [|exact Hkn]. apply Z.leb_le in Hr.
  assert (G : (0 <= 2 ^ j * (c + tden E ts))%Z) by lia.
  nia.
Qed.

Lemma lin_ge0_sound : forall segs E M kn pos neg,
  know_ok segs E M kn -> lin_ge0 kn pos neg = true -> (xt_den E neg <= xt_den E pos)%Z.
Proof.
  intros segs E M kn pos neg Hkn H. unfold lin_ge0 in H.
  apply andb_prop in H as [H Hr]. apply andb_prop in H as [Hp Hn].
  pose proof (xt_lin_sound segs E M kn pos Hkn Hp) as XP. pose proof (xt_lin_sound segs E M kn neg Hkn Hn) as XN.
  destruct (lin_test kn (xt_const pos - xt_const neg)%Z (lsub_e (xt_lin pos) (xt_lin neg)) (fun lo _ => Z.leb 0 lo)) eqn:Hplain.
  { apply (lin_test_sound segs E M kn) in Hplain as (lo & hi & Hr0 & Hb0); [|exact Hkn].
    apply Z.leb_le in Hr0. rewrite lsub_e_sound in Hb0. lia. }
  destruct (srl_expand kn (lsub_e (xt_lin pos) (xt_lin neg))) as [c2 t2] eqn:Hx.
  pose proof (srl_expand_sound segs E M kn _ _ _ Hkn Hx) as S1.
  rewrite lsub_e_sound in S1.
  destruct (lin_test kn (xt_const pos - xt_const neg + c2)%Z t2 (fun lo _ => Z.leb 0 lo)) eqn:H2.
  { apply (lin_test_sound segs E M kn) in H2 as (lo & hi & Hr2 & Hb2); [|exact Hkn]. apply Z.leb_le in Hr2. lia. }

  lazymatch type of Hr with (if ?c then _ else _) = _ => destruct c eqn:H3 end.
  { clear Hr. destruct (has_srl t2); [|discriminate].
    destruct (srl_expand kn t2) as [c3 t3] eqn:Hx3.
    pose proof (srl_expand_sound segs E M kn _ _ _ Hkn Hx3) as S2.
    apply (lin_test_sound segs E M kn) in H3 as (lo & hi & H3 & Hb); [|exact Hkn].
    apply Z.leb_le in H3. lia. }

  pose proof (lin_ge0_scaled_sound segs E M kn _ _ Hkn Hr) as SC. rewrite lsub_e_sound in SC. lia.
Qed.

Lemma tden_div : forall E ts d, (0 < d)%Z -> forallb (fun t => Z.eqb (fst t mod d) 0) ts = true -> (d | tden E ts)%Z.
Proof.
  intros E ts d Hd. induction ts as [|[k a] r IH]; cbn [tden forallb fst]; intros H; [apply Z.divide_0_r|].
  apply andb_prop in H as [H1 H2]. apply Z.eqb_eq in H1.
  apply Z.divide_add_r; [apply Z.divide_mul_l; apply (proj1 (Z.mod_divide k d ltac:(lia))); exact H1 | exact (IH H2)].
Qed.

Lemma xt_div_sound : forall segs E M kn ts d,
  know_ok segs E M kn -> xt_nowrap kn ts = true -> (0 < d)%Z -> xt_div ts d = true -> (d | xt_den E ts)%Z.
Proof.
  intros segs E M kn ts d Hkn Hnw Hd H. unfold xt_div in H. apply andb_prop in H as [H1 H2]. apply Z.eqb_eq in H1.
  rewrite <- (xt_lin_sound segs E M kn ts Hkn Hnw).
  apply Z.divide_add_r; [apply (proj1 (Z.mod_divide _ d ltac:(lia))); exact H1 | exact (tden_div E _ d Hd H2)].
Qed.

Lemma xinside_and_sound : forall segs E M kn b1 k1 n1 b2 k2 n2,
  know_ok segs E M kn -> xinside_and kn b1 k1 n1 b2 k2 n2 = true ->
  (estart E (SA b2 k2) <= estart E (SA b1 k1))%Z
  /\ (estart E (SA b1 k1) + elenZ E n1 <= estart E (SA b2 k2) + elenZ E n2)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#,<rp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g00;fS10g01^gO1g01_fg01@lS11g00_dS12g004DS13Q!s%1g004iS14O1O1S15O1S16O1S17!s7%8O1S19!sy$a@Q11Q12Q16O1O1O1pB1000Q!tE$ab!sJ$c`S1:g000OS1;Q1:!s%$;Q1:g01e;f9f8f7f6O4g00DYS1<g00CYS1=g04?Xf7f6f5f4f3f2f1O7g00D9S1>O3!sm$<Q1=!s/$=f0g01f]S1?!t-'=g04A8S1@f9O1!sN$=g00hES1Ag00:<S1Bf0O2S1C!sC'29]S1DQ!s%$g023cS1Eg00N<S1Ff:g003IS1Gg003fS1H!vJ$!vB&Ig02<US1Jg04BRS1Kf<f;O2Q!sL&!vv,WBS1L!s]+MO1S1N!s2%OO1S1PO2O2S1QO2Q1BO2g027bS1RQ1Bf2O2O2Q1Rf2Q1QO2O2g04CmS1Sg00FZS1TQ!uq'O2S1Ug01i<S1V!s9%f8f7O4S1WQ1TQ1UQ!s>+6Q1B!wA$:ZS1XQ1UO1S1YO3O3S1Z!t7&!v='4EHS1[f<!sj31g00iBS1\f:f0O2O4Q1YO3!sL'W!s4$O3!sl%Q!sg%Z!sj7R_S1]f:!vS$4O1O2S1^!ss&O3Q!tH:2IPS1_f0O1!sQ&S1`!s-$g00a\S1an010!s#$20!zX$!s7/1!s7Gi201xi212e'i221sn20011!st$121!s%$2S1bQ1a!s%5i232n1i242nni251ni262opi271ai281bi292sxi2:2loi2;1ei2<1ki2=1in011230008111241012530126127128!s1D4012912:12512;!s4&<12=125Q1>!v@$MaS1cg007ZS1dg04FdS1ef<g04HES1ff6f5!zP%gQ1ef<Q1ff9f8!s9%hO2Q1dQ1]Q1hg04IaS1if<f1!yI%]Q1gQ!s7$4O!zy$O2i2>1HpB112>f5!}Y$!}u%b!t\$Q1@f:O1Q1Ug009=S1jQ1Uf0O2!sM$UQ1@f;O1f0O3!{O+!s@,=!s@'!sx%!~b,f!~X&Q!~D'Q!~?'Q1EQ1Ff?Q1GQ1IQ1JQ1KfAf@O2Q!}='k!}=&Q!}8%7!}8'7Q1k!s2%S!zP3=f<O4S1l!s>3;!|v$!{2&S1m!sh+!{{'A!{B4Q1\f?!|_6l!|_4AQ1m!se6]f?!|Z,!|W0AQ!|3&Q!|-f!{v7!x@&c!y7$efBQ1f!#5h$O2S1n!s9+?f>!s9%oO2S1p!ye'oQ1ifBg02Z`S1qf6O!yj,n!sA$f:!s]%rO2O2!yh%i2?3Hde!s3$?f1!y73@O1!v:-f0O4!yD,!s%%AQ1Bf1!wY,!y=1@!y=0BfA!y=-s!y=18!y='8Q1s!y=:>f=O4S1t!s>3<!y=1u!sh+!xY'B!sX32Q1\f@f1!y=4t!y=4BQ1u!se6]f@!y=:!t;7_f1!#6i'!yYl!yE&A!#;-%!t~$jQ1=!#=6$v!wo'!sF$3O2!~I%=!s=05!s='!xB,!~Z,!x:1E!x:0GfF!x:-w!x:1=!x:'=Q1w!x::CfBO4S1x!s>3A!x:1y!sh+!wV'G!sX37Q1\fEf6!x:4x!x:4GQ1y!se6]fE!x::!t;7_!|i$!x:y!~Y'JQ1ffDfC!v}%z!s9+!w=$O2S1{O!#9='{Q1ifJQ1qf>!~Q-z!s<$fBO!#9=%S1|!~Q'@2Hs!s2$@f1!x|04O2S1}!tY&!~D/!xx1D!xx0FfE!xx-~!xx1<!xx'<Q1~!xx:BfAO4S20!s>3@!xx021!sh+!x<'F!sX36Q1\fDf5!xx320!xx4FQ21!se6]fD!xx:!t;7_f5!xxf!w4$;!s%$c!wU+f1!#=[$!#?W$F>S22f2f1O2S23!#JL$S24Q22!sN'!s]'!sJ$!s]$S25!#Ju%25Q22f3f2O2S26!s;%g03M?!sc%f1n20!tb'!#:0$000i2A1mpB012A!s+$!#?a$;Q24!yQ$A!s+$5f0Q1Bf7f2O3Q22!#>,%!y/&IfH!y/&!sa$!yZ1H!yZ%f0O2S27!yK1@!yK'@Q27!yK:FfEO4!s;3D!yH/!sb+=Q!#5b+!tS1I!tS&!vu$8!tS1A!tS'AQ28!tS:GfF!tS5E!tS1!sb$!#6y1!tT1K!tT&3O2S29!tT1C!tT'CQ29!tT:IfHO4S2:!tl4!|N1;!sh&!#8><[fN!sj3>Q1\fLf=!#6Z3!sG'JfIO4S2<!|o4!sq'2!#KE3H!tf1=!tB6]fL!}=:!tp7_f=!}=k!#6~&QQ1ffKfJO!|B$>!s9+NfM!s9%?O!#6~&2?Q1ifQQ1qfE!#6~+2>!s<$fIO!#6~&2@!#6~&B2Hc!s2$B!#6~+!y%1J!y%&!s^$A!y%1B!y%'BQ2A!y%:HfG!zW5F!zW1!sb$S2B!#8=5[fM!sc3=Q1\fKf<!#6Y3:!xh4MQ2;!se6]fK!xB:!t;7_f<!xBU>O3g02mfS2C!vm0L!vm&4O2S2D!vm1D!vm'DQ2!s2$S2EQ1SQ2=!s6$S2Ff1!y0&!vA$2E!vO/2F!s4$O2!#7b,!tG-M!tG&5O2S2G!tG1E!tG'EQ2G!s2%!wO-!xA4KfJ!xA5I!xA1GO!#Ja2RQ1ffLfK!uO%H!s9+OfN!s9%I!{-,IQ1ifRQ1qfF!{--H!s<$!{p%O2O2f0!u^6O!u^&7O2S2J!u^1!uR&RfGQ2J!u^ENfM!u^5L!u^0!t:%8!sr,!x]&!tY$Q!sE&9O2S2K!tY1!}C$S2LQ1RfIQ2KO2S2M!xM2L!xM0M!xM8!t7$R!t7&:O2S2N!t71!u^5RfJQ!sL%!wf0WQ1ffQf!#As$2O!s9+TfS!s9%P!wf,PQ1ifWQ1qfK!wf-O!s<$fO!wf8!tw$T!tw&<O2S2Q!tw1L!tw6!zs'=O2S2R!w&/!su$V!sE&>O2S2S!su&S2T!sx&NO2S2U!vs2T!vs0U!vs5!t$$W!t$&?O2S2V!tw+!tk/Q1BfO!vd4\Q1ffVfU!vQ%W!s9+YfX!s9%X!vd,XQ1if\Q1qfP!vd-W!s<$fT!vd5!th$Y!th&AO2S2Y!th<!vK+!#CU2E!#CU,!s:$;f2f1O3S2Z!#CS&[!s>&!#Z0/E!#CV/\!#CV&\!sR&3f2O!#D<%g02Jo!#CV>!#CQ6[!#CQ2Ff\!u`&!#5a%]Q1Bf2!u''Q!s6$!uV6R!uV0d!u+%!uP'^Q1d!#E}0R!uM0_!uM'_Q1d!#E}&`!uM'44\!uMKS2a!uP'^!uP/S2b!#E~$Vf3!tn$!s2$O2Q2aQ2bf0fX!uk&HO2S2cf:!u;%XQ2cO2Q1[fc!#4>2SQ1\fafR!#AM;_f!#eZ-!#EX-[fd!sS3TQ1\fb!~P$!st9`f_!st+!#Dy1[ff!sT3VQ1\fd!{t$!su9bfaO4S2d!sx0!su%!#D?2g!sb3cfb!#7E4a!#7E0!sC1WQ1]fe!#>95S2e!t18WQ1_fV!#><W!~q,jQ1ffdfc!{,%f!s9+gff!s9%g!~q,gQ1ifjQ1qf^!~q-f!s<$fb!~q'S2h!#CG&C2H1!s2$C!#CG+[fe!u?3UQ1\fcfT!wO<af`!v+-i!#3W/=!xM22!yM4`!w<?VQ1]fd!#BO9!yI7_fU!w9D>O3Q2e!{63h!st3dfc!y:5b!t|?XQ1]ff!t|6!{T4j!sa3ffe!t;5d!t;?ZQ1]fh!t;<!{o1[fk!sf3[Q1_fZ!vKH!zM+nQ1ffhfg!y_%j!s9+kfj!s9%k!zM,kQ1ifnQ1qfb!zM-j!s<$!z|%!sY%l!zM'D2H!#fM$D!zM/i!u-3efd!vH5c!vH?YQ1]fg!}q8m!zk0!w^6ZQ1_fY!vD3>O3g04KAS2nfnfmfl!v}8\fifZ!t=+S2o!sJ3gff!sC+pfdf5O8Q1dg04LiS2qfmQ2pO2Q!s0%o!va$2nfo!t@%!sr3hfg!v55f!v5/S2r!sF3\Q1]fj!v84S2sfef2!t\$Q2qfnQ2s!tW%nQ2r!tW'p!tY%!sz3]Q1_f\!#w8+2tQ1Yff!su-oQ1Y!su%oQ2tO!#zl$NJfq!sy'fgO6!z3$!z6%BQ1KfnfmO2S2u!yw%2u!u'$8O1S2v!sh&P1S2w!#;I$Q2uO2g00d>S2xQ19g01i\S2yfpfm!z8'!t/3ofnO2S2z!t/&zQ!t#%Q!sz,zO2Q!su$Q2yfqfn!sn-!|+$rQ1fflfk!{>%{!s9+!t$$O2S2|!|+,|Q1ifrQ1qff!|+-{!s<$!|[%O!#CF%!tq-qfpO2S2}!tq&}!tq41Kfrfq!s:%!tw't!s7%O2Q1jQ1;!#]l%sfrO!#]l$S2~!#@a%;fYQ2~O3S30eQ30g02EoS31Q1KftfsO2S3!sX%g02FQS3!~v$22Q!s<&!#B:%1J!s7'S34Q32!#GH'dQ1PQ32!sO+34Q1PO3!th%!tb$uftO2S35!sd&6Q1;g006KS37!uS&vfuO2S38O2!#`5$Q1IO2S39!vA,wfvO2S3:!sH,!v7'xfwO2S3;O2!#CZ&!$-,&d!sp,<g00PeS3=g00QAS3>!sc&yfxO2S3?f1O3pB0000i2E2HapB012EQ3<Q3=!so'!t?$3?O2S3@!t9-!sN$7Q1If^O2Q!u&'f_!tx1f`O2S3A!tq2!t-%!t\$fa!tR,!tL;faO2S3BO2S3C!tN/g00P4S3DfxQ3A!zJ&BfxO2Q3C!sf'Ffz!sk&bO2S3E!vM3g04PQS3F!vw,{fzO2S3GO2S3H!z6,}fz!{%$8O3g02TYS3I!#H?&!#HS$!sO'~f{!|,$3Jg005NS3K!t&,|f{O2S3LO2S3Mf0O2O3i2F1z!up$FO2Q!s{:p+01@f|!s~%NQ!sy/}!s='O!sv%!sq%S3P!|y+f7O2S3QQ1df7!#m$%f0!t29Bf!#l;$!t/-!tI%~O2S3RO2!t2%S3Sg00QeS3Tf~!v}&fO2S3UO2g00RFS3V!{}'UQ1BO3O!#;I$;!st$Q1]!t0+fgO2S3Wg002lS3X!sF%3W!|U%F!s5/!#Mj+02ES3Y!sB,!z/&!s1$!#3f+!sc$A!t4&hO2S3ZO2S3[!sV%3[Q3Z!x{,g00S<S3\!sZ%3Z!sK&Z!#Pa%!~w$!sp%iO2S3]!t,&BQ3]O2S3^!z<%3^!sV$!s{/cS3_!sP,!v3'!#No&!s4%!ul$C!t-&jO2S3`O2!sH$!sn+TIS3a!sM%!sC%!s`%`!sL$S3b!#4\&!td$!#rh%fkO2S3cO2S3d!s=$!sv/oS3eg00UKS3f!sZ%!sP%geQ3gp-0!s%%!zK'!s%2Tg00;:S3hg00HOS3ig00I;S3j!#59$GfS3k!s1%1GS3lQ!s%-g001fS3mO1O1S3nO1S3oO1S3pO1S3qO2S3rQ!sn']YS3s!s1%^BS3t!s1&c!$5h&3uQ!t6$Q3pO2S3vO3S3wQ!sY$Q!sB,o!zp%xO3O3g00IdS3yO2S3zQ1TQ3hQ3i!t?%!sV'lQ3qO1S3!}`$|!sB'w!s/'x!sN'nO2S3}O3O3O3Q!sy%~!sy4|!s]4mO2S40!s[,41!s[4!ux&Q3vQ!sP02!sP4!td+}!sP$S4!sS,4!sS640!sE+5!sE'!u}+!u3'!t_+!t>+!sr+!s\+!u',~!sn4!sw>!s\Y!tU=!s\TXQ3hO1!wz%!s$_Q10!sp$g00VdS46Q1;Q!s+4g00JPS47Q1;f7O2S48f7g00<FS49Q1;O1O4f7Q!s291!su1!sj$4O2S4:f3!sM-2!sG05O2f7!s2&6O2S4;O4O4O4g00<dS4<!s\$g00JnS4=g00=fS4>!s;'>QS4?g00?0S4@Q4@g00?PS4AQ4=Q!sL&Q4?Q!sB$Q4Ag00=BS4B!sB:@0S4C!uz%L9S4DQ1;Q1L!$DT,4EO2S4Fg00WgS4Gg00@[S4H!sN$BO2S4I!u-$AeS4JO7S4Kg00L\S4LQ4@O1Q!tG9Q!tB$Q!t=,!#3-$4MQ4G!s<-5O1S4NO2S4OO4Q4JO7O8S4PQ!t'+!uh8!s=<KQ!tdO!xx$Q!t_$I!tL+!tI[!t>@Ig00A>S4RQ4F!t8&S4S!t9'g00XNS4T!x/:Y2S4U!sB7f9O6S4V!tJBMQ!tE1W!u\]g00YVS4X!wC:O6S4Y!wHJOQ!z$$Z:S4Z!z[%M>S4[!sB$FQ4QO3S4\Q4MO3!w`~!w`&KRS4]Q!{X&IO2S4^!vL+_!tDBg00Z]!s?7O5S4`!v'JIQ4]!wi,O8!ub{!xx$!uR,a!t4D!u+F!~%+L!~E+1S4bO1S4cO2S4d!t=+e!t=,S!uZFg02GMS4f!tQ9T!u#V!ty'4E!#4:$g!v-$!xe%PO2S4h!tz&!snH4O2S4iQ4GQ4g!x$'7!tg<!}w9:O6!t:B!t/%!tg'!t1%!w{_d!sv$i!u_+!srBT!y-\!v2'S4j!ut;;O6S4k!uHcM!#7g/S4l!su,!u4]!v?'S4m!wgE]!wg,S4n!}w%!s$3g00BE!sn,AO2S4og00Bgf0f!#Y7$=Q1>O2S4p!#ak$g00E3f0!$EO$>O3dg00E_!z9$Bf1O3O4S4qi2G4__ffpB212Gi2H8__varmap!s8$Hi2I5__wit!s5$Ii2J4__x1pB012Ji2K4__x2!s4$Ki2L4__x!#Ql$Li2M4__x4!s4$Mi2N4__x5!s4$Ni2O4__x6!s4$Oi2P4__x7!s4$Pi2Q4__p!t0%Qi2R4__p!t0%Ri2S4__p!t0%S!#LHB<Q!$IP$!#N\'f2f4!#MN&!s8&3!#N3$4r!s6&8!#Ni,!$;u%4O2Q1cf:Q22f4!$V5$!si05!sY$g00[AS4s!sA07!#R|$f6f:O2!sa$3!#Y+/!#U%$8!#YH2!#Yv&;!#Rm&f9!sI3!#]w%f:!#]v,!t5$!#]i$f>!s9'!#]_,!s7$<f7!#jT+Bf<O2S4tf!yd$u!sI&:!vQ&!sJ':O2Q1d!t9&!tW1!s+V12J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$Sf!#^M$Kp+01Hp+01GO2S4vQ2v!#[u%PQ4!s1'!#V1&!#[Q%fmO2S4wO2S4xO2!#TS%FQ4wO2fmQ4v!s5'Q4xfAf2f3f5f6f=f>fBfCfEfXODi2T7__arith!{p$T!v>,@O2S4yQ1df@!vA&ei2U2H9!sO$Ui2V2H8!s2$Vi2W2H7!s2$Wi2X2H6!s2$Xi2Y2H5!s2$Yi2Z2H0!s2$Z!{O$>!s+$0!#}:$!#}8/!$WD%i2[3Hal!sY$[i2\6__sat!su%\i2]!s6%!t9%]i2^!s6%!tU%^i2_!s6%!tq%_i2`!s6%!u5%`i2a2z4!s2$ai2b2H!s2%bi2c5heq_j!s5$!#h~+fY!yE%Y!$K7&4zeQ4z!#b>%Z!#fh%34!zP+ZQ34O3S4{eS4|Q4{Q31Q!#e?&4}!{Q+!s:'!#X}&6Q35!#f?15!sD/!{^'S4~Q1JQ38!sx%50!sF$7Q1IQ3:O2S51!}#+Q3!}$+Q!#dN/000S52!#cq-Q1KfzfyO2S53!#c{2S54!#eL553O2S55!#eL0S56!v7&_O2S57!~Z,`!tX,B!tX38!#eK/b!tN59!tN03EO2S5:!tF1;Q3Dfy!t'$S5<!tC&yO2Q5:!|P+f{!|M&cO2S5=!~[3S5>Q3FQ3MQ3Jf9O3S5?!#cz%3!w0$@!#d0>Af}!wd$5A!#d0/~f}O2S5!td$C!#d3/5DQ39!#cr:Cp+01@!#cu6A!s@+!#cu%5EQ3Tp!#bN'S5FQ!#cg+W!#cg3A!#cg%3Z!#3=%!#b0$O2Q3[!#7v+S5GQ!#cL$!sE%S5H!x+'Z!za,BQ3^!#bk%^Q3]!vn,S5IQ!#c6$!#bc%5J!sL$]!#c9-3`!#5'%!#am$S5K!#5C$5K!#c//S5LQ!#c,$!sN'MQ!#b2'!u9%!#aV$!#;0,S5NQ!#bq$!#aq%5O!sW'c!#;g$5P!s7&!tQ%!$\X%flO2S5QO2!s:$!st,RQ3eQ!#bj$EQ5QO2S5SeS5TQ5S!#ZV&!#Yl&!#XO&Q!#Wy%Q4aQ4oQ4qpB212G!s+$H!s+$I!xn$!s1$TS5UQ39e!s3$U!s+$V!s+$W!s+$X!s+$Y!s+$!#6AI!sR$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$cQ!#4_$4}Q4~Q!#3`$51Q52Q54Q56Q57Q58Q59Q5;Q5<Q5>Q5?Q!{}+5D!}+&d!#l2&5EQ5FQ5GQ5HQ5IQ5JQ5LQ5MQ5NQ5OQ5RQ!v`$!#A#&!vf37Q1;f1O2S5V!vk,!#HdPm!#H7:3O6S5W!#H7-mO8!wn;!w2$J!#CF$S5X!t~'!#8n&0O2S5Y!$9T$!s7$!u&$Z!#>_3QS5[f0Q1dfnQ1PO2fnfDO3!t1$T!s`&mO2!xr~!xrIO4!#uz/!~z$g04Q6!s7&[O2S5!$=J%!#:A$!#sd'wft!#5Z$]g03\L!#6&/!sV&8O2S5^Q3Kf0!sv&\O2!#5l+!#5A&\Q35!t8%_O2S5`g00oGS5a!sp,1]Q5_!sI%bO2!t6,5^f0!st'g00oc!tT'GQ1IO1S5cQ5cQ35Q5b!#};&;!wq%Q5cO!#}O&36!#=e'[Q36O3S5deS5eQ5dQ31!#<k+f!#=e,8!#=e-50Q38!#=e18!sD/!#=e'5gQ1JQ3!#Ed$S5hQ!#=e+;!#z[,Q3?!#<0'!#<d/!#zR1Q3G!#zS?3H!#{n7`!#{n-a!#=B+E!#{d=c!t7@5=O2S5i!t:1Dfz!sz$!t7&zO2Q5i!#=6+|!y&&d!y&$!tH2FQ3OQ3Nf:O3S5j!#3{'O2S5k!#=0+3S!#<N&l!#8A&RQ1]!yi$RfeO2feO2O3!#<g:Dp+01!$WN$5m!#<j2B!sC+!#<j&n!#<j%!#w=%!#<g+Z!#<g3B!#<g&]!#:T%!#;a$O2Q3^!#M_-Y!sB,!wK']!#<a-5K!s?%5KQ3`!vD,!#<^%!#w%%!#<M%!#<[,cQ3d!w>%3d!#<N/!#<K%!#<2%!#;^'!tr%!#;4$!#PR-!#<E$!s>'!{4%Q!#QJ,Q4xp+01F!sW,!#<$&!#Kf$S5oeQ5o!wt&!#8C3!#mH,!wJ$pf!#<@'O4!#8U+!#[hE!#ds$16gS5q!s='!#]>$!#lV%2S5rO3S5sQ5r!#e''!#8REKQ!#5-,f0!ys%f0f1O2f1!x8&!#O{'f0fo!yT&Jp+01IO2S5tO2!s|$T!#5r&!sF$Ip+01HO2S5u!zo&5ufnO2fnO2O3!#8f~!#8fH8Q3KQ5`Q5\!#8_$\Q1IQ5_f[Q!#5n$5fQ5gQ!#4o%DfvQ27O2S5v!~J&!#R%+!$in$!~R'x!$aN%!~K/S5w!#4F%!wm$x!#4I+2!{|+2!#VB1S5y!#4L/4!#Je4z!#4O/2D!#L&2{!#6w&GO2S5|!#6z,L!}C,O!tE3}!#6}/5B!tF5~!#5o0C!tF260Q5jQ!#4s'5l!v;'\Q3R!%-K$!#B-%!#3u+2NO2S61!#3x+2N!#3x;!#6R$;O2S6!#V&&BQ6!$9^%F!s5/!#Fp'63!#47'62O2S6!#>S&6!$<4,!#W;&CQ2QO2S65!vC%65!s6$!#I6'66!#4J'!sN%7Q22Q2Q!#4M-2R!$+M'2RO2S6!y9&68!#J&069!#4]'!sN%:!uu'RQ!$-43EQ!$[s&!uM+;!#4n'2SO2S6<!se'S!se/!#Yb&2V!#J$$!#4{'S6=!#4~-2VO2S6>eS6?Q6>!#`M'!#`P3!#~3'!#}y&!#5F2!#5L,3O2S6@f2Q4:!#|Y$!#5S4!#ogs!#5m$MO2S6A!#f5&6B!#g\C!#H%86O6S6C!#mGG5O2S6DQ4RQ!tF+!#u,G!#ohP!tu97O6S6E!tuA5r!#m2/!#o3=!uc@h!#j_/!tAH!#oEN!wp/!#nsr5r!u++!ve98O6!#pC\mQ4V!sd/!t^Fs!v7'!#m^'!#=HF!s+$L!s+$M!s+$Q!s+$R!s+$Si2d4__p!#lH$d!}}<!#i0$!#h^%!%$n%4!#A~-3Q1cf6Q2!#Xp,P!#O}$<!#l$%!#i1&!sq%!{e$F!#PW+4O2S6Gf9!se%6G!%Jw$!#8Y%f5f6O!#h|F!#h^<!#hL/!s+$d!#hR$5t!#hC&fA!#KM$6HQ22Q5t!#LA%!#8;,HQ2YO2S6IO2Q2YQ6IfAQ5tf5fBfDfEfGO=!wE$T!#:b+5u!%&=$!#X+~!#X+H!#<n%_O2e!#@B55vQ5wQ5xQ5yQ5zQ5{Q5|Q5}Q5~Q!#=843Q!#=%'61Q63Q64Q66Q67Q69Q6:Q6;Q6<Q6=Q6?Q6>Q5XQ5[f0Q6HfAfE!#UL'4y!v3~!v3Of[O2eO5O6O4f2O5Q2wQ5\Q5]O2!$u@$g04R?S6JfvQ!$VA1rfq!$Wr4pQ!$Wr-6KO2S6LQ!se7fQ1]ft!$W|46!%%'$6N!$^V$g04S]S6OfvQ1\g04U:S6PQ6KO1Q6PQ6MO1O2g04VWS6Qg04X2S6R!sE&R!sE&S6S!~&'R!#ZD%!#C+,:S6TO4Q1>Q1?!sJ$0!s/':O2O1S6U!tT%YMS6VfvQ6SO!%7}&6Ofx!#I#%6P!uV3tfs!v=5r!v=1W!u<%!$[k2Q1]fv!v86X!uD%Yf1O2f0Q!u-+!$f@'=g04ZlS6Zf0O1!u=&!u6$Q6Vfxf0O2Q6Ofz!u&$!u,:vfu!u,5t!u,1[!u,8jQ1]fx!u,6\!u,%]f3!#M>$!u1&i2e2c3i2f2t3!%K#2e12f!$k<6g04\HS6^fxQ6YQ6Q!xS$W!x[&!v=$O3!$dJ/1!s41i2g2c2i2h2t2!tB3g12h!sT1S6_f<O!$yR,6N!$bh-6_!s4$!#8B%!$b{$DQ6Jfw!v93sfr!vs5q!vs1`O2!sb8gQ1]fu!vu6aO!$%E&!tK'!zS'w!xI&6`!|4&aO1O2!vM'`!vM&!s;$S6bQ!{f1!yF+wQ6b!{Q/y!yJ<uft!uU5s!uU1c!yJ8iQ1]fw!uS6d!tk%e!{Q=Q!{L9y!{L'{!{L?wfv!u$5u!u$1f!u$8kQ1]fy!u$6gO1O2!{I2!{=KQ6^fyQ6e!wi'c!wi&d!{8E!{+E!zq0JfxQ6W!yN&!%'E-6JfyQ6c!zC%yQ6d!yt<zQ6]!tw'[!tw&!~A&h!yb;zQ6h!yb/|!w`<xfw!w`5v!w`1i!w`8lQ1]fz!w`6j!tk%k!ybT|!yb'~!yb?zfy!u$5x!u$1l!u$8nQ1]f|!$oY4!y_a|Q6k!wf'i!wf&j!y_m2CQ6Jf{Q6fO2S6m!s3&gO2S6n!%0X06!$qn/6n!#6+36Jf|Q6i!y~1!s;%j!s;4}!v\3yfx!w>5w!w>/!{M36Jf~Q6l!t%3p!$`L$!so1oQ1]f}!wb5!sy&1i2i2_HpB012i!s+$D!#B~6!s/%pB212D!sR711!sR9!tj'!%8/$g04]kfzfyfxfwQ6`!#Zv%]O2S6ofpf0f2fTO:Q2wQ6oQ2qfyQ6`!#h/$!$$E1qf{!~C%!#q=,_O!#q=/!#DF$ef{Q1f!$l[$O2S6p!s9+xfw!s9%q!#J>%]Q6qQ1if{Q1qfoO!$p6'6p!s<$fsO!$p6,!tX-}!yY$!tX%3BO2!u^$_Rf~f{flfkfjO5!#M8+k!uC0cQ1cQ5YQ1df0flO2O2g02P?S6rQ3NQ1\!$h01mO!#l#&2O2i2j3rho!ue$jO!#]k-fl!t3=!si$Q6rQ5A!t-3A!$s?$!t-'!t#'!vh+!sJ$Q1f!$04$O2S6s!s</!$i`&6t!vn,tQ1i!sG&qft!vq-s!s?'fx!vt/!u4$n!u4=p!u4+m!u43D!$t#$!u44!sp:q!sp'!sj/Ep+0!#`;$!t+3Efr!t+5!v80EQ1f!$/R$O2S6u!s<-p!#q-/S6v!v>,v!u}&EQ1qfx!v>-u!s?'!vs%O!z4,!u<0s!u<7G!v,$!u<7G!{l%!u<'!ss'Z!%8z$t!ss7H!tT$!ss7Hfu!ss$1O2!y;2I!uk&C!vm+S6w!sB2F!s~+S6x!v/,x!un&IQ1qf|!v/-w!s?'p!vg'O!$zP0!#W}$df3fv!u>7!$?J$!u>7K!zA%!#XW$!$56>Mp+01!%E;%]!sl3M!$t-%6!#4B/Q2vO2S6yO2S6zO2O3i2k1q!yT$k!vQ0M!v5&!x&$!%bL$6{!sB2!#q4&O2S6!$}r+6|!v8&MQ1q!v;%!vT,{!sB'p!w4'O!$se=Op+01L!uW:O!zH%f8O2Q!uB%g01BdS6}!sG&P!t7$O2S6~O1!w]+!sj&6~O2S70!#\#$70Q6y!wk%!sc'Qf!sG$1!s`571O2S72!s`&2!s`'!%#D,!tK+OO!$~I%7!xz$<!#G2$73O3S74eQ74Q31!sV&Q!s[$O2S7!$?i%!$%;'7!$?z/1J!s7'S76Q7!$@,17!$@,+7!$He-!td'R!t9$O!%_v+!#qS$!y'$7!$>X+!#]Q$!#n\%y!#qS17!$>Y/Q2v!#qS37!$>Z0!sh,S7:!#qV%7!tI'!tf%Up+01T!{V%!%$\+p+01V!sE$O2!t^+!#~{-W!sH$O2S7<O!$$j3!$B#/p+01X!sY$O2S7=!%#&DQ7!$?r0!$']+|!$']-}!tf1!yK%>!tY=p+01@!tLE!sM$O2S7?O2S7@!tT1D!u>$Q7>!}%&B!uN&Q7@!sj'Fp+01Y!sr,AO2S7!#xa3Q3FQ7?!|c0\!s_$!|f$SO3!#4'>]p+01!$@4%KQ7Af!$B#,!#4e@^p+01[!s`'!tr+BO2S7B!sm/!|@&?Q1BO3S7C!#3,:`!t^$O2O2S7D!sz0DO2S7E!sz%Q!%';,p+01_!tZ$O2S7FO2S7G!sy0a!sC&O2f[!u~Ab!sr$!uD0!t/&`!s@&S7H!#;%%!v=Hc!sb$!uD%I!sz3a!sC&S7JO2S7K!vM6D!vM$!vJ;e!u&$!t}7c!s@&S7LO2S7!%,E%S7N!#{g%b!vu,!tJ$OO!$0k,7OQ!#{q2cQ!#{q,p+01KO2S7P!#y?%cQ7P!#4J$F!s5/O!$1&0!s=%!|p&7PO2S7Q!#76+!sa%d!t0,!u/$RO2S7S!#7E%SQ7RO!$1G2d!s;$!sF$RQ!%'72p!#9'%7T!t-&eQ7TO2S7U!|}%7UQ!$1a5!sK%!v''TQ!#|#3f!t+,NO2S7!%X#%!$1y0fQ!s>%!sl%VQ!#|-3g!sl,OO2S7WO2S7!t-$gO!$2;3gQ!sF%YeQ7Y!#|8<!s%;!${o$i!%&<'\GS7Z!uG$!%%-'!s%5{O1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1O2S7a!%#H&!%&X07]O2S7bO3!%&>/7[O2S7cQ3|!$|9%!sC%!tY%!sq,!sR%^O2!s|-|O3S7d!s[8}O3!s4%g00]0S7e!ui$HQ!&Bm3!s%~!s%f8!&D#$!s$~!s$4S7fO1S7gO1O2!vo,40O3S7h!%$~'3yO2S7i!y\2!sV'!w4+L!s%~!s%z4c!vBE!s$yS7!#_V$7k!vf&!vr&b!{j1\O2S7lQ!{_%S7mQ7a!{i5!wH'7f!sy%n!{t'1GN!s-%H7Q1;Q4bg01HX!t,$t!w|'4!xj$14!s9'BO2O4O3O2S7o!tZ1_O2!}=&p!tR5!tB&Q7oQ7m!sE@!st&`O2S7q!uC=13!s%~!s%~!s%$!|`$!s$~!s$F!~-+o!%8V'!w,/k!~M,!x=7!wL~!wL~!wL213Q!|t$!s$~!s$H2Q7h!#:A&!{q-qQ!{f%!s$1!#6l%r!#6l%!#6u'!s8K!%:D8!$;W8!$;c3:O2S7sf5!%8t,<!sG0<O2S7tf8!sG,!%9?-!sO-;O2S7uf<!sp1!s[-!tY2;f4!sQ-3!s='8f<!sw&9O2S7v!%:2$!$=AC!%75~!%75,!yy$4EO1S7w!#6y$x!%7BiS!$>[Y>O6S7yQ!%61^Q!%5hO!$On$Q!%5^'7xO3!%5[h!%4vBQ!%4[Og00_AS7z!s7$^Q19O3S7{!$;3,!$<RZ!wN9?O6S7|!y[H6O2S7}Q4RQ!t^,!%/M~!tD%NO2S7~!$Ec&80!saA7~!tnS!stC!yO'!$V:$7}!|a,4N!|Y$81O3!ym'iQ7{O3!$VB,!v;{81!$DsG81!$CB/!v,i\!uTKS!uv[e!zl;@O6S82!vw]!%6-;AO6S83!%6-b!zv%!#3n$!#<%$}g02f4!yV$rO2O3Q4I!y4Ml!#3=Ii!%7M084!%5|6!$GNaN!s+$O!s+$Pi2l4__x8!s4$li2m4__x9!s4$mi2n5__x1!#bD$ni2o!s5$!%4d$oi2p!s5$!#sA$p!s+$!$HQ/!s+$d!#V6S!%4U'3f6O!%4w04!#Ww,f=!#XM-6FQ1cf?Q22!$Gz0!sR&6!s_%!%4h19!#\O$f7f?!#oN$!#XQ+<Q7!%#r%Q1cfBQ22f9!#ko'!#qV&=O2S85Q22f=!sB+!t#$>!#n+$f;fA!#pK$7!sF&O!%3x,BO2S86Q1dfBf9!sc-@Q3Kf<fBO!&L;+=!tD/CO2fI!s7%86f!$|N%!$[^$1]fAQ1_!&T/$!#\T%!s|+!ux$7C!#f>-!s+t!%5NN!%yn$m!s+$n!s+$o!s+$p!s+$!$LF;!#bJ$kp+01jO2S87!$LU&p+01Q!$LJ-!#c<-mp!#gY&S8!$c0-p+01i!#^R+QO2S89O2S8:O!$_=&iQ89O2fVf=!t0%!s}4!%|i$8;Q87!sV&8Q89Q8:p+01ZfN!%6j'FfKfLfMfRf<fefffhflf{OO!}i$!$g]%fM!wn$ei2q3H1!$,I$!~>%!$Jm=012Zi2r2x!}_%r!$JmD!%6oHs3Hd!%5P$s!s+$!$KH;i2t7__sat!u$&ti2u!s7&1!s7$u!s+$!%#}1rg00b<S8!#b}$B!s+$!s2$!w$/T!w]&O!#wh6!sC$!{L$!|1$!#wk$!#y|/U!#y`%Op!#df$O2S8=!sB2!#u&&O2S8!#oy&]Q8>!#y`%U!#y|%I!#y|+8=!sB'p!#fk$!s$%S8?i2v2Hq!zn$v!w#$k!uJ6Sp!#wQ$!uJ8!sC$!$t>$<!#k&%!#uX$S8@!#nD$!#lh<!t]$R!t#$!$2d,!$,f$!#lR&8?fK!sd9Wp!#vB+!sd,z!sd%!tB&!#kv&f0!#ku%S8A!w7$!x3%F!&<@&BO3Q2wf2f3!#wa'8BQ2wf1f!#4B'Q1F!&<U$!sU$S8!#4I%Q8CQ2w!$Y~$!s8%g04a8f!&\R$3!&<n;!s+%12!#:i$7!u#&8AQ8B!#4N,8!s+$7f0!xI&G!#w8%S8D!#|p+7<!#{g$8E!#6>'|Q8EO3S8FeQ8FQ31Q7=!#|U2=!#|U2!s7%S8GQ7=!#|U1=!sO+8G!#|U5Yp+01XO!#|U+77Q78Q79Q!#{>1\p!#5-$S8HO!#{A3]!sH$O2S8I!#{D7^!sK$O2S8JO!#{D>7F!#yg?7G!#{,6p!#v<$!tb+p!$'6$!tU/p!$+H$S8K!#{6@G!#{6HGO2S8LO2S8M!t]1D!uc$Q8!#;r'!s6$O2Q8M!#8W/`!sr,H!~0%!td1FQ7KQ7If]!}<Adp+01!$O%$!#ux1b!s@&S8N!#ww<7!#B~$!%=H,!td+I!|:&O1!#wD:g!tO$!#4;$O!tM3e!sC&S8!zU$Q!#zu&Tp!#u&+!#w7+!$q3$!#w7-e!#w7%7T!#;a%!#tc$O2Q7U!#vx3!#u#%!#vx%TO2S8R!#vx2!#t]$S8!#vk%8S!s6$!#vk1!#u&%22!#u#%!#vk&7WQ7!&Mg%7XQ!#vQ5!#tm$!uE'WQ!#vQ3h!vx,!v/$TO!#vQ5hQ8!#w?+8!#w?/!#=x$i!#v74!#>q$S8UeQ8U!wo$!%%I1!%:\E!#KdBR!%Yu,8V!#J}+!%hE884O6!#JMB!yb$2Q!%:\%8W!#5P%1!#Gb0!|i-J!#8s&p+01SO2S8XfgO2S8!$ci$T!{$6R!{$+!$dS$!#@jG!#@8B!sR$!$dSF!%Z~$!#?s5fgO4Q2wQ8Dp!$2L$!~>2p+01W!#;\$7>O!$Gy4p+01[!#?5%!$3Q+S8Z!sB2!$2`&O2S8[O!#?Q'[!#?5%[!#?Q%O!#?Q,Z!sB'!w'&O!$:O2p+01Y!tj&A!~/$!#B0%!|q$Rg00i_O2S8\!sX+!#;C$S!u<'g0194!sR$Q6yg00N\!ws&BQ1P!#;[+8H!#:m%!&+E'!sJ%8]O3S8^eS8_Q8^Q31Q8I!sP&`!#;d+!s:&!x~'J!sK,aQ8I!#;d08I!}#,a!#;d'S8b!s^$J!s^&cQ!#;^77JO2S8d!#;R+8N!#45+M!#7y0S8e!$7M5dp+01cO2S8f!$9P38g!$7P58fO2S8h!#;L0S8i!#;O+IO2S8j!#;R/JO2Q7Q!t\1k!#;@2L!tO5l!#<j0R!tD3mQ3FQ8QQ8OfaO3S8n!#:I>hp+01e!v|%o!#8}2f!sC&S8pO2S8q!#:O0S8r!t$?!zr$!&RB$8s!t$3g!sC&S8tO2S8u!t$/S8v!%Rb=k!u+$!s}%w!s}3i!sC-x!$3D%8yQ5U!t$$>!#3Mq!#L<0!{c%8`Q8bQ!zY58dQ8eQ8gQ8iQ8jQ8kQ8lQ8mQ8nQ!ve+8v!#Q{%M!{G$!ux%8y!%Lx9!%Ln[5WQ4n!#]H-n!%LSH!%LP'f1Q1df0Q!#L0&df1!s2$!#8g-!#Tq$!#T_%!{U$!%SF%QffO!$v#%!w[~!w[&O5Q1dQ7!#Fs'PO2S8zO!$GQ&8a!#4w-CQ8!|>${eS8|Q8{Q31!#3r+!%`0,!s:&!#4N&cQ8J!#4l1J!sD/!#4l+~Q1JQ7F!sx%9!vk$!#I@%P!#I1/!$9f+8z!#Hc=1P!#G<?!sb012E!#6$58fO2S9!%aP,8!tI-q!#6$19!%aP08t!#4H393!tO1u!#4H194!#5f+LO2S95!#5f/M!#7L+V!tJ36!#5n2O!tL57!#5n0W!tL38!$B]2hp+01gO2S99O2S9:!#3n/j!sC&O2S9;fdO3S9<!#5E+8y!#4Z%9=O2S9>!#5_>lp+01i!sp%?!#4`2j!sC+!#4]%9@!t$'A!#GS'p!$BP$Q2!|P$`!#b%%!#5x:np+0!'E5$S9B!t>3l!sC&S9C!tA,D!%:=;!&=8-!&<X'!%:PB!#|?$f4!s6&6@f4Q4:!#|n/5p!#|h-!#|JE!#G3?FQ4]Q!#vd+2Q1OO1!#qo~!#qo%!#sD+!&^_$!#H[%9EQ6C!tF~!tF&7wO2S9!&/4&Q6E!#oXbi!&0,/!srDm!sH,!%7p<!t?C!#x-/O!%7eh!{36df1Q!#8G$cQ6Gf5!s0+7!#:_$3f4O2Q6G!#k'+!%F5$f5!|{&!#4=-!s+8!%6_C!#i3-!}Y$mO2S9G!$XH$9H!#>9%T!#8l%I!s3%9G!#MP+TO2S9Jp+01dfAfifkfzf|O;!#<:,!#M>si2w!#fD%!%QQ$w!#<Q4!s+$!&yD'Q8\p+01RO3e!#4B$g00dhQ19p!#bv&g01L!#K^$O1O6!#4m5^!#Lq%R!#Lq$!su+!#JV%i!sJ4!sH&S9KeQ9K!#Lj$p+01!%27$!x>%]!t10`p!$V7&p!$Vj$S9LQ1]Q7Dp!#^n%9M!#NZ'9Mf0!#NH$9L!tM&!sf$XO!#NH%!#7V$g03:@!t:6_!t1&!t:%XO2S9N!sJ8\!sJ'[O2S9OO2S9P!tQ'Op!#Sf%9Q!s6$N!se5W!t]'Q!#@K$8}Q8~Q!#?L$!#>85N!#?X-7!%R#+!#L3/!#?X28!#?XAQ!#?X1!#>+'J!#a=1K!#>%+R!t>=p+01M!#bW@T!t@3FQ8qQ8ofb!#`0'8v!#T{3Q9;Q3KQ9:!#K=/9R!x,6jp!#_5&p!#Oz$!wF$!yv$f!#<s+9@!#{$H!#<B1!$P5'rO3S9S!s='v!$F@/3lQ3mO1O2S9T!$LS$9UO!#<yJ:!$;,+!#=+%9!$:8%8O2S9V!$:s6!s+$7vf6!$:y,5!$;,89!#=Z-!#=\bM!$0n24O!&A,,6!uy%W!$0n+IQ7{O3S9X!#>$ck!thA9W!&Df0!t6[9E!$-0:<!%MF^!$/-;=!s|H!wZ@!$-},4iQ5!zf$YQ4IO3!$/D24O!w|&6DQ4F!z_$!$/E7!w/@Y!s|-MQ6D!$=#,!$-ol!s+$l!s+$!'O~$!$-20!~#H<Q!'^{%!%NB$8O2Q!#wC%1cf:Q1df9!&;J$!#?7+9O2S9Zf<!s:%9Zf!#y`+1]!&;y$S9[!#iV%!s:$9Q1\f7!'>^&!$'R%dQ1]!$-`$Q1]!sD%S9\!#@/_!$&x@!&9T59C!$&Q-R!#Rm%!u\$WO2fW!s<%9C!#K]4!#;'+p+01jQ9Bp+01g!sO5hO2O2fJfSfgfifoOA!xT$!#V1~!#V1%!xP&!#tS1EO2S9]O2S9^Q1cQ23Q22Q3Kf3Q8L!#{t$2!s0$O2S9!'8U'!s>'K!sH%1!s0$O2Q!'Wa&S9`Q9_!&Ag$!#{l'g04a\Q8K!#{4%4f0!#{4A!';Q09^Q9`!xb-!';Z,]f9f3O2S9afR!#XO&cO!#XO,DQ8cO3S9beS9cQ9bQ31!#WU+d!#{-,F!#XO-90Q7F!#z{1F!sD/!#XO'9eQ1JQ7!#gl%9fQ!#f=8LO2S9g!#W;,f!#@++Q!#Uo2h!#@/0p!#Um4i!#@20q!#Um2j!#@5+KO2S9k!#@8/LO2Q8R!tB1l!#@32N!tD5m!#@60V!tD3nQ3FQ8uQ8sf!w:$o!#@1%9RO2S9p!s4'=!#A]&WO2S9q!#UI-8;!#U2+87!#T{+r!sI$!#acS!#sH,8V!#6eBS9s!tQ$W!#s5%1!uU0JS9tQ!#ra&!}h~!}h'!zk%9dQ9eQ!yl59gQ9hQ9iQ9jQ9kQ9lQ9mQ9nQ9oQ!w-23KQ1]fDf>O2!#y/$3Kf]!s0$!#Cn'r!$o$Q!#Cz37l!s/'c!#Cl&!&p?&!#D/+}!#DO29TO3!$^O%!$Yh/!#D,B!#CW-t!#CW/4Q7s!$XS,9V!#Ci-S9u!#DE9!#Dj$=!&k<$!ss+=Q7u!#DG,7vf=!#DGn!#D2'!%ZP$9v!#DW29FQ9WO3Q!#D9e!#YsD9W!t1'7|!#B=m7}Q4OO3!#B20g!#BI%IO3O3S9w!uo$[Q!#BD%MO3S9x!ugK!#BW?v!t$,4i!$XX-!#][}Q!t1'!$O']80Q!$Nhd!w8-9F!s/&6A!&c8&!$n+&S9y!#FT'!xv$w!w@g6A!w@,5r!w@9!u3@!s`$9Y!s`$Q4RQ!y#+!$OPt!s+$!#G_-n!s+$!%GU$pi2x5__x1!#SU$x!s+$!#H$U!s%/<Q!&Y^$]!#G/$<!#H4-Q85!#Gh$!#[]$]Q9\!#G]%:!#Gj%!#GW$3Kf5f4O2!$O\,3Kf3!&\U$!#Hl+?O2fB!#H}->O2fD!#Hp-=Q1^!s}&!s8&;!#IC$!s2$>!tC/!te'f;Q3Kf8f9O!$NH%!#9X$!s7$f:!tk%;!+-K$!#I5C!s+5!$MAlx!s+$!&\5;mp+01lO2S9z!#In-S!#In&fX!#IQ%!s/%S!#ID/o!sc&O2S9{Q9z!sC5g!#G;$!s=3]!#JI&h!sB5i!sB'kfaQ8XfBfHfKfTf`fGfhfjfofAOH!#?f~!#?f-O!&[1$>Q22!xL%2O2fQ!#=3$1?g04bGS9|!}w%!s-&O2S9}!#B}$!s-%T!{P&!s-$!%W_$;Q9]!si$;!$p#&Q10!s4$g04c!s'$`S9~f0f1g04dOS:0Q1;g04e9S:1Q1;Q!s+$g04ecS:!&FJ$4O2Q!s1&!&:M&O3S:3g04fM!s=$!%Wy'3!sO'!'#:':4O3S:5!s}%Q!t<$Q:3Q:4O!s'%S:6Q3eQ!&jv+4g!$Gj$B!s}'Q!%6M%\Q1_Q1Eg04ghS:7f1O:!%pi&?!u%%hIO2g04i1!vM&!uk$iY!su$Eg04j?S:8!t'@Q:7Q9~f0Q:5O<Q!sSL6O<O4i2y3lm!&lI$y!&m'$O7i2z7fv_lis!xr%zi2{8hyp!s8,{!#4;%!~D$Q9a!%$8,7E!#30$3KQ9a!s4%7EO2S:9O3S::eQ::Q!&KN$!sc%1]f:f4O2S:!%$~-9]O!wZ%df0Q3KfT!#P`%!{D$FQ!#67'8WQ1cQ2`Q1dQ3Kf4f!#5_%3f!$Ej,S:<!sF&3f1!#Qz%!%Q/&d!#QH$S:=!sR%Q:=!sR&5f3!sR%!sG$!#Qk,jl!+Mz$f0O4!$Mx>i2|1!$`y$|!s+$!#Qu0!u3%:<!#5;,!+1d$!#Q~-!#6z$5O2!v9,!v%$!#R3%9fO!#R3,FQ9fO3S:>eS:?Q:>Q31Q7!$'\%:@!#R3,!$'\/1J!sK,AQ7!$'g17!$'g+:A!#R>+:BQ1JQ8N!s^&CQ!#kA8!sC$D!#R>,p!#R>+u!#R>1:E!#R>/99!#Px3:F!#Px/9:!#Px1:G!#R>+MO2S:H!#R>/NO2Q9q!tB1I!#R>2!#le3S:J!#S\0!#kN1S:KQ3FQ8xQ8wfeO3S:L!#N$&AO2S:M!#kW+9r!z|%S:N!u{'9!$$j09{!#RG+9z!#RG':OQ9sQ9t!$Dq-UO2fiO2!#8H~!#8H-Q!yh%:@Q:BQ!x^5:DQ:EQ:FQ:GQ:HQ:IQ:JQ:KQ:LQ!ux+:N!#?H+F!+J\$!{:+_!u~':O!|,,!&LJ85pf1Q6@!#N$a9YQ4RQ4M!#EXP!#G_$YQ9y!#g<%!sf'!#EJN!uW,!#<4$!&Lg$!#cx'Q1]!$[?&!v=+3!#Vs0!s+$!#AB%f0fcfDfJfA!#=3%!$8z~!$8z'!s-$>!#85%:;!#7U$9]!zp$6!sC'dQ:9Q3KfRQ7!%a9%!#4c$0!#4c-EQ90O3S:PeQ:PQ31!#^s&!#4],H!#_j/fQ7H!#4R1H!sD/!$[g':A!zd391Q92Q93Q94Q95Q96Q97Q98Q9<Q!$4F'9A!wM+Q9?p!#ev$p!$3\%!s=%!$4`3f!#C&&e!#Cd1!sD$!&Z&%!#YO'D!%IN[!#Y@+7d!$3s+!#Y@'!#v'$!#Y$Y!#X3-!%1`-!#vS26Q7s!#vI/9u!#X\-<Q7u!#XWf!#Q_$[!s2-dQ7}O3!#V8%O!}6&!sG%Q!s7$S:Q!#Q]f!#S&-!#r?%S:R!s=1A!#WS-Q4GQ!tIji!#WB,d!uK$!#WB`9EQ7y!#vm^!#[>dM!wn$O!v=g!&IQ%!v=$!#\2%!#7eX!#V?$!#v}&:RQ6A!#v}5!#VH~!#VH&!s+$!$73=!s%;d!#IL&]f:f6O2f7!s&%!#Sm$!+G'%!#V,'[!#9M%6!#V,2<f8!#V,,!s9&9!#V,&4tf?O2Q4uQ1d!#W:%!sO%7!sO%=!sO%!$1-$\!&HE$!#IF%;!$qH$!#UCQ!${Xsf0Q9HQ9Ifbf!$8t+9Jf!#wU/20!#84%!#7j$i!sB5j!sB'dp+01l!sG5!%|H$?fafH!$9d%BOE!#<|C1!#<|hi2}3Hq!#D8$}i2~3Hq!$y?$~O4Q1cQ!$5r$!$5e'!$7>$!$5_&S:!$^e%e!s?'!$8~%S!#Rg$Tf0!'tM%!$7U4g04kWS:!$xi&!$q>&S:VO1O!&uK$m2S:WQ!s7%S:X!si4Q!sd+!$qS':Y!sd%Q:WQ!s2%S:Z!#AS':ZQ:T!z#%:XQ!u3-!$b;,_Q:VO2S:[!s6,YO2S:\!sl,\!sl,[!sl,i302UnpB2130i313HqkpB0131i322!s2&2!$~C=333Hk!wB$3!$Tf$>i343Hqa!s`$4i352!s2&5!#Bw>012vf4f0f3O7!sm'62Ue!t#$6i372U!xi$3!'@o$!$|&%!sx+1!sx8>i384H!&'x%38!tN7!s/%!zo-j!ttB>i393Hs!s3$39!tO7!sy'2127i3:2Ht!sR$:i3;1!s1%;!#EyA>i3<3Hnw!ug$<!s9$si3=2Hp!s8$=i3>2Hj!s2$!u'%[i3?4Hal!td%?!u_?!t,%@1C!se$@i3A1B!s1$Ai3B1A!s1$B!v--!&3V&2mQ1aO!&=h'aQ1>O3S:]Q5a!s7'=Q1=p-0f0Q4sQ3=n01128!+,?&!ss$;Q3eQ1>f0O6S:^Q4sg01k7S:_Q2lf0!#O@%!&Qp-D!sk&1020101!'HV$!sL$D!s+$8!sR-C!tx'i!tx%:]Q!t2$Q:_Q2h!t,8C!t,4G!sL&!v=$28i3C4Hnn!s:$3!s:%Zi3D3Hn!|A%D!sy'!{e+!t,$3D!s+$3!wOB!w-$3C!tY$B!sRCi3E4Hdi!{`$3E!sZI!ua-B!v<'B!v<6@!v<8B!v<45!sL&B!v<'F1!zE%F!s7$@!si4@!yF'}!tD51|!tD8@!xa<!t,%!xa/?!s+$!#^_$1!v'-12|!#9`&;12F!sj-?!s+$|!sj-4f0O1g0000S:`!to1!#6^%f>Q1ff8!#?I$S:a!s9+!#lK%S:b!#6d+bQ1if>g02]Rf2O!$q]':a!s>$!%>y$O!$Zn%!ur/i3G2v3pB013G!t`%276S:cQ1:Q1:!tf4!+ud33P!,/-%!%+Y&r!t49H2b!t4%Hi3I2a!s2%Ii3J3o!'Oy$3J!%/p&Q!tLNQP!tLF!tF%!t@%!t91g02>mS:d!t>LRk!t>`Q!t9NTF!t9a1=Q:`Q:`!t<7!yu$DQ1ff>!+sT$S:e!s9+A!&d1$S:fO2S:g!yx'fQ1ifDg03Ua!,4j&O4!y~+e!sD$!#E_$S:h!tz<Ii3K3n!xz&Ki3L3lo!s3%Li3M3s!'W$$3M!#fu+!u?&1;Q!|65!tl6W<!tl2!t[>Ki3N3i!t[&Ni3O3k!s3&O!tT3!~|$;01!,-v$F1112531!,-`+!s1C41!,-v/1!,-v-f0O!%KB$>i3P3Hkn!tK$Pi3Q2n2!s2$Qi3R2k!s2%Ri3S2b!s2%!%KR$3i3T2k!si$3Ti3U2b!s2%Ui3V2!st&Vi3W1M!s1$Wi3X1E!s1$Xi3Y4segs!s4$Yo").
Qed.

Lemma xinside_sound : forall segs E M kn b1 k1 n1 b2 k2 n2,
  know_ok segs E M kn -> xinside kn b1 k1 n1 b2 k2 n2 = true ->
  (estart E (SA b2 k2) <= estart E (SA b1 k1))%Z
  /\ (estart E (SA b1 k1) + elenZ E n1 <= estart E (SA b2 k2) + elenZ E n2)%Z.
Proof.
  intros segs E M kn b1 k1 n1 b2 k2 n2 Hkn H. unfold xinside in H.
  destruct (xinside_and kn b1 k1 n1 b2 k2 n2) eqn:Hand; [exact (xinside_and_sound segs E M kn b1 k1 n1 b2 k2 n2 Hkn Hand)|].
  destruct (shares_var b1 b2).
  2: { destruct (novars b2); [|discriminate].
       destruct (xinside_num kn b1 k1 n1 b2 k2 n2) eqn:Hnum.
       2: { destruct (novars n1); [cbn in H; discriminate|].
            change (xinside0 kn b1 k1 n1 b2 k2 n2 = true) in H. unfold xinside0 in H.
            lazymatch type of H with (if ?c then _ else _) = _ => destruct c eqn:H1; [|discriminate] end. rename H into H2.
            pose proof (lin_ge0_sound segs E M kn _ _ Hkn H1) as A. pose proof (lin_ge0_sound segs E M kn _ _ Hkn H2) as B.
            cbn [xt_den] in A, B. unfold estart, elenZ. cbn [a_base a_off]. lia. }
       clear H. rename Hnum into H. unfold xinside_num in H.
       destruct (xlo kn b2) as [lo2|] eqn:Xl2; [|discriminate].
       destruct (xhi kn b2) as [hi2|] eqn:Xh2; [|discriminate].
       destruct (Z.eqb lo2 hi2) eqn:Heq; [|discriminate]. apply Z.eqb_eq in Heq. subst hi2.
       destruct (base_range kn b1) as [[lo1 hi1]|] eqn:Hb1; [|discriminate].
       destruct (xhi kn n1) as [h1|] eqn:Xh1; [|discriminate].
       destruct (xlo kn n2) as [l2|] eqn:Xl2n; [|discriminate].
       apply andb_prop in H as [Ha Hb]. apply Z.leb_le in Ha. apply Z.leb_le in Hb.
       pose proof (xlo_sound segs E M kn b2 lo2 Hkn Xl2). pose proof (xhi_sound segs E M kn b2 lo2 Hkn Xh2).
       pose proof (base_range_sound segs E M kn b1 lo1 hi1 Hkn Hb1) as [A1 B1].
       pose proof (xhi_sound segs E M kn n1 h1 Hkn Xh1). pose proof (xlo_sound segs E M kn n2 l2 Hkn Xl2n).
       unfold estart, elenZ. cbn [a_base a_off]. lia. }
  unfold xinside0 in H.
  lazymatch type of H with (if ?c then _ else _) = _ => destruct c eqn:H1; [|discriminate] end. rename H into H2.
  pose proof (lin_ge0_sound segs E M kn _ _ Hkn H1) as A. pose proof (lin_ge0_sound segs E M kn _ _ Hkn H2) as B.
  cbn [xt_den] in A, B. unfold estart, elenZ. cbn [a_base a_off]. lia.
Qed.

Lemma sub_itv_sound : forall segs E M allkn b k n c m,
  know_ok segs E M allkn -> sub_itv allkn b k n c m = true ->
  (estart E c <= estart E (SA b k))%Z /\ (estart E (SA b k) + n <= estart E c + elenZ E m)%Z.
Proof.
  intros segs E M allkn b k n [cb ck] m Hkn H. unfold sub_itv in H. cbn [a_base a_off] in H.
  lazymatch type of H with (if ?c0 then _ else _) = _ => destruct c0 eqn:Hlit end.
  - destruct (expr_eqb b cb && Z.leb ck k)%bool eqn:H12; [|discriminate].
    apply andb_prop in H12 as [H1 H2].
    apply expr_eqb_eq in H1. subst cb. apply Z.leb_le in H2.
    destruct (xlo allkn m) as [ml|] eqn:Hx; [|discriminate]. apply Z.leb_le in Hlit.
    pose proof (xlo_sound segs E M allkn m ml Hkn Hx). unfold elenZ.
    unfold estart. cbn [a_base a_off]. lia.
  - destruct (Z.leb 0 n && Z.ltb n two64)%bool eqn:Hn; [|discriminate].
    apply andb_prop in Hn as [Hn0 Hn1]. apply Z.leb_le in Hn0. apply Z.ltb_lt in Hn1. unfold two64 in Hn1.
    pose proof (xinside_sound segs E M allkn b k (ELit n) cb ck m Hkn H) as [A B].
    unfold elenZ in B at 1. cbn [edenot] in B. rewrite u_lit64 in B. unfold two64 in B. rewrite Z.mod_small in B by lia.
    split; [exact A | exact B].
Qed.

Lemma if3_cases : forall (a b c d e : bool),
  (if (if a then b else false) then true else if (if c then d else false) then true else e) = true ->
  (a = true /\ b = true) \/ (c = true /\ d = true) \/ e = true.
Proof. intros [|] [|] [|] [|] [|]; cbn; intros H; try discriminate; auto. Qed.

Lemma kdisj_apart_sound_gen : forall segs E M allkn kn b1 k1 n1 b2 k2 n2,
  know_ok segs E M allkn -> know_ok segs E M kn -> kdisj_apart allkn kn b1 k1 n1 b2 k2 n2 = true ->
  ((estart E (SA b1 k1) + n1 <= estart E (SA b2 k2))%Z
   \/ (estart E (SA b2 k2) + n2 <= estart E (SA b1 k1))%Z).
Proof.
  intros segs E M allkn kn b1 k1 n1 b2 k2 n2 Hall Hkn. induction kn as [|K rest IH]; cbn [kdisj_apart]; intros H; [discriminate|].
  apply Forall_cons_iff in Hkn as [HK Hrest].
  destruct K as [| | | | | | |c1 m1 c2 m2| |]; try (apply IH; assumption).
  apply if3_cases in H as [[Ha Hb]|[[Ha Hb]|H]]; [| |apply IH; assumption];
  cbn [kentry_ok] in HK;
    apply (sub_itv_sound segs E M allkn) in Ha as [Ha1 Ha2]; try exact Hall;
    apply (sub_itv_sound segs E M allkn) in Hb as [Hb1 Hb2]; try exact Hall; lia.
Qed.

Lemma kdisj_apart_sound : forall segs E M kn b1 k1 n1 b2 k2 n2,
  know_ok segs E M kn -> kdisj_apart kn kn b1 k1 n1 b2 k2 n2 = true ->
  ((estart E (SA b1 k1) + n1 <= estart E (SA b2 k2))%Z
   \/ (estart E (SA b2 k2) + n2 <= estart E (SA b1 k1))%Z).
Proof. intros. eapply kdisj_apart_sound_gen; eassumption. Qed.

Lemma ranges_apart_sound : forall segs E M kn b1 k1 n1 b2 k2 n2,
  know_ok segs E M kn -> ranges_apart kn b1 k1 n1 b2 k2 n2 = true ->
  ((estart E (SA b1 k1) + n1 <= estart E (SA b2 k2))%Z
   \/ (estart E (SA b2 k2) + n2 <= estart E (SA b1 k1))%Z).
Proof.
  intros segs E M kn b1 k1 n1 b2 k2 n2 Hkn H. unfold ranges_apart in H.
  lazymatch type of H with (if ?c then _ else _) = _ => destruct c eqn:Hbr end.
  2: { lazymatch type of H with (if ?c then _ else _) = _ => destruct c eqn:Hkd end.
       - eapply kdisj_apart_sound; eassumption.
       - eapply lin_apart_sound; eassumption. }
  clear H. rename Hbr into H.
  destruct (base_range kn b1) as [[lo1 hi1]|] eqn:H1; [|discriminate].
  destruct (base_range kn b2) as [[lo2 hi2]|] eqn:H2; [|discriminate].
  pose proof (base_range_sound segs E M kn b1 lo1 hi1 Hkn H1) as [A1 B1].
  pose proof (base_range_sound segs E M kn b2 lo2 hi2 Hkn H2) as [A2 B2].
  unfold estart. cbn [a_base a_off].
  apply orb_prop in H as [H|H]; apply Z.leb_le in H; lia.
Qed.

Lemma sub_itv_x_sound : forall segs E M kn b k n c m,
  know_ok segs E M kn -> sub_itv_x kn b k n c m = true ->
  (estart E c <= estart E (SA b k))%Z /\ (estart E (SA b k) + elenZ E n <= estart E c + elenZ E m)%Z.
Proof.
  intros segs E M kn b k n [cb ck] m Hkn H. unfold sub_itv_x in H. cbn [a_base a_off] in H.
  pose proof (xinside_sound segs E M kn b k n cb ck m Hkn H) as [A B]. unfold estart in *. cbn [a_base a_off] in *. lia.
Qed.

Lemma kdisj_apart_x_sound : forall segs E M allkn kn b1 k1 n1 b2 k2 n2,
  know_ok segs E M allkn -> know_ok segs E M kn -> kdisj_apart_x allkn kn b1 k1 n1 b2 k2 n2 = true ->
  ((estart E (SA b1 k1) + elenZ E n1 <= estart E (SA b2 k2))%Z
   \/ (estart E (SA b2 k2) + elenZ E n2 <= estart E (SA b1 k1))%Z).
Proof.
  intros segs E M allkn kn b1 k1 n1 b2 k2 n2 Hall Hkn. induction kn as [|K rest IH]; cbn [kdisj_apart_x]; intros H; [discriminate|].
  apply Forall_cons_iff in Hkn as [HK Hrest].
  destruct K as [| | | | | | |c1 m1 c2 m2| |]; try (apply IH; assumption).
  apply if3_cases in H as [[Ha Hb]|[[Ha Hb]|H]]; [| |apply IH; assumption];
  cbn [kentry_ok] in HK;
    apply (sub_itv_x_sound segs E M allkn) in Ha as [Ha1 Ha2]; try exact Hall;
    apply (sub_itv_x_sound segs E M allkn) in Hb as [Hb1 Hb2]; try exact Hall; lia.
Qed.

Lemma know_lookupA0_acc : forall allkn segs kn rb rk n sx hints acc,
  match know_lookupA0 allkn segs kn rb rk n sx hints acc with
  | LHit _ scs _ | LMiss scs _ => exists pre, scs = pre ++ acc
  | LStuck => True
  end.
Proof.
  intros allkn segs kn.
  induction kn as [|K rest IH]; intros rb rk n sx hints acc; cbn [know_lookupA0].
  - exists []. reflexivity.
  - assert (Hnil : exists pre : list sidecond, acc = pre ++ acc) by (exists []; reflexivity).
    assert (Hone : forall s, exists pre : list sidecond, s :: acc = pre ++ acc)
      by (intros s; exists [s]; reflexivity).
    destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len k|lo hi|ae am|re rlo rhi|wa0 wn0|da1 dn1 da2 dn2|[kb kk] len fc|[kb kk] ulen];
      [ | | | | apply IH | apply IH | apply IH | apply IH | | apply IH].
    5: { cbv zeta.
         destruct len; first [ destruct (rel_lit rb rk (Z.of_nat n) kb kk (z mod 2^64)%Z); first [exact I | apply IH | apply Hnil | apply Hone | destruct (xinside allkn _ _ _ _ _ _); [apply Hnil|]; destruct hints as [|[|] hs]; first [exact I | apply IH | apply Hnil | apply Hone]]
                             | destruct (xinside allkn _ _ _ _ _ _); [apply Hnil|]; destruct hints as [|[|] hs]; first [exact I | apply IH | apply Hnil | apply Hone] ]. }
    + destruct (rel_lit rb rk (Z.of_nat n) kb kk (Z.of_nat w)); first [exact I | apply IH | apply Hnil | apply Hone].
    + destruct len; first [ destruct (rel_lit rb rk (Z.of_nat n) kb kk (z mod 2^64)%Z); first [exact I | apply IH | apply Hnil | apply Hone | destruct (xinside allkn _ _ _ _ _ _); [apply Hnil|]; destruct hints as [|[|] hs]; first [exact I | apply IH | apply Hnil | apply Hone]]
                          | destruct (xinside allkn _ _ _ _ _ _); [apply Hnil|]; destruct hints as [|[|] hs]; first [exact I | apply IH | apply Hnil | apply Hone] ].
    + destruct (expr_eqb rb kb); [|apply IH].
      destruct (Z.leb kk rk); [|apply IH].
      destruct len; first [ destruct (Z.leb (rk + Z.of_nat n) (kk + (z mod 2^64)%Z)); [apply Hnil|]; destruct (Z.leb (kk + (z mod 2^64)%Z) rk); [apply IH | exact I]
                          | lazymatch goal with |- match (if ?c then _ else _) with _ => _ end => destruct c; [apply Hnil|] end;
                            destruct hints as [|[|] hs]; first [exact I | apply IH | apply Hnil | apply Hone] ].
    + destruct rb; try apply IH. destruct z; try apply IH.
      destruct (Z.leb lo rk && Z.leb (rk + Z.of_nat n) hi)%bool; [|apply IH].
      destruct (img_bytes segs rk n); [apply Hnil | exact I].
Qed.

Lemma know_lookupA_acc : forall allkn segs kn rb rk n sx hints acc,
  match know_lookupA allkn segs kn rb rk n sx hints acc with
  | LHit _ scs _ | LMiss scs _ => exists pre, scs = pre ++ acc
  | LStuck => True
  end.
Proof.
  intros allkn segs kn rb rk n sx hints acc. unfold know_lookupA.
  pose proof (know_lookupA0_acc allkn segs kn rb rk n sx hints acc) as H.
  destruct (know_lookupA0 allkn segs kn rb rk n sx hints acc) as [v scs h|scs h|]; try exact H.
  destruct (know_bytes_lit segs kn rb rk n); exact H.
Qed.

Lemma rel_lit_inside : forall E rb rk rn kb kk kn d,
  rel_lit rb rk rn kb kk kn = RInside d ->
  rb = kb /\ d = (rk - kk)%Z /\ (kk <= rk)%Z /\ (rk + rn <= kk + kn)%Z /\
  estart E (SA rb rk) = (estart E (SA kb kk) + d)%Z.
Proof.
  intros E rb rk rn kb kk kn d H. unfold rel_lit in H.
  destruct (expr_eqb rb kb) eqn:Heq; [|discriminate].
  apply expr_eqb_eq in Heq. subst kb.
  destruct (Z.leb kk rk && Z.leb (rk + rn) (kk + kn))%bool eqn:Hin.
  - injection H as <-. apply andb_prop in Hin as [H1 H2].
    apply Z.leb_le in H1. apply Z.leb_le in H2.
    unfold estart. cbn [a_base a_off]. repeat split; lia.
  - destruct (Z.leb (rk + rn) kk || Z.leb (kk + kn) rk)%bool; discriminate.
Qed.

Lemma rel_lit_disjoint : forall E rb rk rn kb kk kn,
  rel_lit rb rk rn kb kk kn = RDisjoint ->
  rb = kb /\ ((estart E (SA rb rk) + rn <= estart E (SA kb kk))%Z
              \/ (estart E (SA kb kk) + kn <= estart E (SA rb rk))%Z).
Proof.
  intros E rb rk rn kb kk kn H. unfold rel_lit in H.
  destruct (expr_eqb rb kb) eqn:Heq; [|discriminate].
  apply expr_eqb_eq in Heq. subst kb.
  destruct (Z.leb kk rk && Z.leb (rk + rn) (kk + kn))%bool; [discriminate|].
  destruct (Z.leb (rk + rn) kk || Z.leb (kk + kn) rk)%bool eqn:Hd; [|discriminate].
  split; [reflexivity|]. unfold estart. cbn [a_base a_off].
  apply orb_prop in Hd as [Hd|Hd]; apply Z.leb_le in Hd; lia.
Qed.

Lemma rdn_inside_wbytes : forall segs E M (ka : saddr) w (V : word) (ra : saddr) n d,
  flat E ka (Z.of_nat w) -> flat E ra (Z.of_nat n) ->
  estart E ra = (estart E ka + d)%Z -> (0 <= d)%Z -> (d + Z.of_nat n <= Z.of_nat w)%Z ->
  rdn segs (wbytes M (adenot E ka) (word_to_le_bytes w V)) (adenot E ra) n
  = Some (firstn n (skipn (Z.to_nat d) (word_to_le_bytes w V))).
Proof.
  intros segs E M ka w V ra n d Hfk Hfr Hst Hd Hdn.
  pose proof (flat_u E ka _ Hfk) as Huk. pose proof (flat_u E ra _ Hfr) as Hur.
  assert (Haddr : adenot E ra = adenot E ka + nat_to_word (Z.to_nat d)).
  { rewrite w_add_nat. apply bv_eq. rewrite Hur, u_small; [lia|].
    destruct Hfk as (?&?&?&?). destruct Hfr as (?&?&?&?). rewrite Huk. lia. }
  rewrite Haddr.
  eapply rdn_slice.
  - apply rdn_wbytes_hit. rewrite length_N_to_le_bytes. rewrite Huk.
    destruct Hfk as (?&?&?&?). lia.
  - rewrite length_N_to_le_bytes. lia.
Qed.

Lemma ext_hit_value : forall sx d n w (V : word),
  (0 <= d)%Z -> (Z.to_nat d + n <= w)%nat -> (n <= 8)%nat ->
  Z_to_bv 64 (extz sx n (bytes_le_to_Z (firstn n (skipn (Z.to_nat d) (word_to_le_bytes w V)))))
  = ext_val sx (Z.to_nat d) n V.
Proof.
  intros sx d n w V Hd Hdn Hn.
  rewrite slice_word_bytes by lia. unfold ext_val, ext_Z, extz. reflexivity.
Qed.

Section Lookups.
Variable segs : list Segment.

Lemma rdn_cons1 : forall mem (a : word) n b bs,
  rdn segs mem a 1 = Some [b] -> rdn segs mem (a + 1) n = Some bs ->
  rdn segs mem a (S n) = Some (b :: bs).
Proof.
  intros mem a n b bs H1 Hn.
  change (rdn segs mem a (S n)) with
    (match (match mem a with Some b0 => Some b0 | None => seg_rom segs a end) with
     | Some b0 => match rdn segs mem (a + 1) n with Some rest => Some (b0 :: rest) | None => None end
     | None => None end).
  change (rdn segs mem a 1) with
    (match (match mem a with Some b0 => Some b0 | None => seg_rom segs a end) with
     | Some b0 => match rdn segs mem (a + 1) 0 with Some rest => Some (b0 :: rest) | None => None end
     | None => None end) in H1.
  cbn [rdn] in H1.
  destruct (match mem a with Some b0 => Some b0 | None => seg_rom segs a end) as [x|]; [|discriminate].
  injection H1 as ->. rewrite Hn. reflexivity.
Qed.

Lemma word_byte_at : forall w d (V : word), (Z.to_nat d + 1 <= w)%nat -> (0 <= d)%Z ->
  firstn 1 (skipn (Z.to_nat d) (word_to_le_bytes w V))
  = [Z_to_bv 8 ((bv_unsigned V / 2 ^ (8 * d)) mod 256)%Z].
Proof.
  intros w d V Hw Hd. unfold word_to_le_bytes.
  rewrite skipn_Z_to_le_bytes by lia. rewrite firstn_Z_to_le_bytes by lia.
  cbn [Z_to_le_bytes]. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned.
  rewrite Z2Nat.id by lia. change (bv_wrap 8 ?x) with (x mod 256)%Z. cbn [bv_wrap bv_modulus].
  change (bv_modulus 8) with 256%Z. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma log_byte_lit_sound : forall E base log rb rk b,
  log_flat E log ->
  log_byte_lit log rb rk = Some b ->
  flat E (SA rb rk) 1 ->
  rdn segs (mem_denot E base log) (adenot E (SA rb rk)) 1 = Some [Z_to_bv 8 b] /\ (0 <= b < 256)%Z.
Proof.
  intros E base log. induction log as [|[[kb kk] w v] rest IH]; intros rb rk b Hlf H Hfr; [discriminate|].
  cbn [log_flat] in Hlf. destruct Hlf as (Hw8 & Hfk & Hlf').
  cbn [log_byte_lit] in H. cbn [mem_denot].
  destruct (rel_lit rb rk 1 kb kk (Z.of_nat w)) as [d| | |] eqn:Hrel; try discriminate.
  - destruct (rel_lit_inside E _ _ _ _ _ _ _ Hrel) as (<- & Hd & Hkk & Hrn & Hst).
    destruct v as [z| | | | | | |]; try discriminate. injection H as <-.
    split; [|apply Z.mod_pos_bound; lia].
    rewrite (rdn_inside_wbytes segs E _ (SA rb kk) w (edenot E (ELit z)) (SA rb rk) 1 d Hfk Hfr Hst) by lia.
    rewrite word_byte_at by lia. cbn [edenot]. rewrite u_lit64. reflexivity.
  - destruct (rel_lit_disjoint E _ _ _ _ _ _ Hrel) as [<- Hdis].
    destruct (IH rb rk b Hlf' H Hfr) as [IH1 IH2]. split; [|exact IH2].
    rewrite rdn_wbytes_out;
      [ exact IH1
      | rewrite length_N_to_le_bytes, (flat_u E _ _ Hfk), (flat_u E _ _ Hfr); exact Hdis
      | rewrite (flat_u E _ _ Hfr); destruct Hfr as (?&?&?&?); cbn [Z.of_nat]; lia
      | rewrite length_N_to_le_bytes, (flat_u E _ _ Hfk); destruct Hfk as (?&?&?&?); lia ].
Qed.

Lemma log_bytes_lit_sound : forall E base log rb n rk zs,
  log_flat E log ->
  log_bytes_lit log rb rk n = Some zs ->
  flat E (SA rb rk) (Z.of_nat n) ->
  exists bs, rdn segs (mem_denot E base log) (adenot E (SA rb rk)) n = Some bs /\ map bv_unsigned bs = zs.
Proof.
  intros E base log rb n. induction n as [|n IH]; intros rk zs Hlf H Hfr.
  - cbn in H. injection H as <-. exists []. split; reflexivity.
  - cbn [log_bytes_lit] in H.
    destruct (log_byte_lit log rb rk) as [b|] eqn:Hb; [|discriminate].
    destruct (log_bytes_lit log rb (rk + 1) n) as [r|] eqn:Hr; [|discriminate].
    injection H as <-.
    assert (Hf1 : flat E (SA rb rk) 1) by (unfold flat, estart in *; cbn [a_base a_off] in *; lia).
    destruct (log_byte_lit_sound E base log rb rk b Hlf Hb Hf1) as [H1 Hb8].
    assert (Hb8' : map bv_unsigned [Z_to_bv 8 b] = [b]).
    { cbn [map]. f_equal. rewrite Z_to_bv_unsigned. apply bv_wrap_small. change (bv_modulus 8) with 256%Z. lia. }
    destruct n as [|n'].
    { cbn in Hr. injection Hr as <-. exists [Z_to_bv 8 b]. split; [exact H1 | exact Hb8']. }
    assert (Hfn : flat E (SA rb (rk + 1)) (Z.of_nat (S n'))) by (unfold flat, estart in *; cbn [a_base a_off] in *; lia).
    destruct (IH (rk + 1)%Z r Hlf Hr Hfn) as (bs' & Hn & Hmap).
    exists (Z_to_bv 8 b :: bs'). split.
    + apply rdn_cons1; [exact H1|].
      replace (adenot E (SA rb rk) + 1) with (adenot E (SA rb (rk + 1))); [exact Hn|].
      unfold adenot, v_addi. cbn [a_base a_off]. rewrite w_add_1, Z_to_bv_unsigned, Z_to_bv64_wrap_l. f_equal. lia.
    + cbn [map]. rewrite Hmap. cbn [map] in Hb8'. injection Hb8' as Hb8''. rewrite Hb8''. reflexivity.
Qed.

Lemma log_lookup_sound : forall E base kn log rb rk n sx hints acc,
  know_ok segs E base kn ->
  log_flat E log -> (1 <= n)%nat -> (n <= 8)%nat ->
  match log_lookup kn log rb rk n sx hints acc with
  | LHit v scs _ =>
      scs_denot segs base E scs -> flat E (SA rb rk) (Z.of_nat n) ->
      exists bs, rdn segs (mem_denot E base log) (adenot E (SA rb rk)) n = Some bs
                 /\ length bs = n
                 /\ Z_to_bv 64 (extz sx n (bytes_le_to_Z bs)) = edenot E v
  | LMiss scs _ =>
      scs_denot segs base E scs -> flat E (SA rb rk) (Z.of_nat n) ->
      rdn segs (mem_denot E base log) (adenot E (SA rb rk)) n
      = rdn segs base (adenot E (SA rb rk)) n
  | LStuck => True
  end.
Proof.
  intros E base kn log. induction log as [|[[kb kk] w v] rest IH]; intros rb rk n sx hints acc Hkn Hlf Hn1 Hn8.
  { cbn. intros _ _. reflexivity. }
  cbn [log_flat] in Hlf. destruct Hlf as (Hw8 & Hfk & Hlf').
  cbn [log_lookup mem_denot].
  destruct (rel_lit rb rk (Z.of_nat n) kb kk (Z.of_nat w)) as [d| | |] eqn:Hrel.
  -
    intros Hscs Hfr.
    destruct (rel_lit_inside E _ _ _ _ _ _ _ Hrel) as (<- & Hd & Hkk & Hrn & Hst).
    exists (firstn n (skipn (Z.to_nat d) (word_to_le_bytes w (edenot E v)))).
    split; [|split].
    + apply rdn_inside_wbytes; auto; lia.
    + apply length_firstn_skipn. rewrite length_N_to_le_bytes. lia.
    + rewrite mkExt_denot by exact Hn8. apply ext_hit_value; lia.
  -
    destruct (rel_lit_disjoint E _ _ _ _ _ _ Hrel) as [<- Hdis].
    specialize (IH rb rk n sx hints acc Hkn Hlf' Hn1 Hn8).
    destruct (log_lookup kn rest rb rk n sx hints acc) as [v' scs h|scs h|]; [ | | exact I];
      intros Hscs Hfr;
      (rewrite rdn_wbytes_out;
       [ exact (IH Hscs Hfr)
       | rewrite length_N_to_le_bytes, (flat_u E _ _ Hfk), (flat_u E _ _ Hfr); exact Hdis
       | rewrite (flat_u E _ _ Hfr); destruct Hfr as (?&?&?&?); lia
       | rewrite length_N_to_le_bytes, (flat_u E _ _ Hfk); destruct Hfk as (?&?&?&?); lia ]).
  -
    match goal with |- match (match ?lb with _ => _ end) with _ => _ end => destruct lb as [zs|] eqn:Hbl; [|exact I] end.
    intros Hscs Hfr.
    destruct (log_bytes_lit_sound E base (SE (SA kb kk) w v :: rest) rb n rk zs
                ltac:(cbn [log_flat]; split; [exact Hw8 | split; [exact Hfk | exact Hlf']]) Hbl Hfr) as (bs & Hbs & Hmap).
    cbn [mem_denot] in Hbs.
    exists bs. split; [exact Hbs | split].
    + exact (rdn_length _ _ _ _ _ Hbs).
    + cbn [edenot]. unfold lit_of_bytes. rewrite <- Hmap, zbytes_map. unfold extz. reflexivity.
  -
    destruct (ranges_apart kn rb rk (Z.of_nat n) kb kk (Z.of_nat w)) eqn:Hap.
    { pose proof (ranges_apart_sound segs E base kn _ _ _ _ _ _ Hkn Hap) as Hdis.
      specialize (IH rb rk n sx hints acc Hkn Hlf' Hn1 Hn8).
      destruct (log_lookup kn rest rb rk n sx hints acc) as [v' scs h|scs h|]; [ | | exact I];
        intros Hscs Hfr;
        (rewrite rdn_wbytes_out;
         [ exact (IH Hscs Hfr)
         | rewrite length_N_to_le_bytes, (flat_u E _ _ Hfk), (flat_u E _ _ Hfr); exact Hdis
         | rewrite (flat_u E _ _ Hfr); destruct Hfr as (?&?&?&?); lia
         | rewrite length_N_to_le_bytes, (flat_u E _ _ Hfk); destruct Hfk as (?&?&?&?); lia ]). }
    assert (Hgen : forall hs,
      match log_lookup kn rest rb rk n sx hs (SCDisj (SA rb rk) (elen n) (SA kb kk) (elen w) :: acc) with
      | LHit v0 scs _ =>
          scs_denot segs base E scs -> flat E (SA rb rk) (Z.of_nat n) ->
          exists bs, rdn segs (wbytes (mem_denot E base rest) (adenot E (SA kb kk)) (word_to_le_bytes w (edenot E v)))
                              (adenot E (SA rb rk)) n = Some bs
                     /\ length bs = n /\ Z_to_bv 64 (extz sx n (bytes_le_to_Z bs)) = edenot E v0
      | LMiss scs _ =>
          scs_denot segs base E scs -> flat E (SA rb rk) (Z.of_nat n) ->
          rdn segs (wbytes (mem_denot E base rest) (adenot E (SA kb kk)) (word_to_le_bytes w (edenot E v)))
                   (adenot E (SA rb rk)) n = rdn segs base (adenot E (SA rb rk)) n
      | LStuck => True
      end).
    { intros hs.
      specialize (IH rb rk n sx hs (SCDisj (SA rb rk) (elen n) (SA kb kk) (elen w) :: acc) Hkn Hlf' Hn1 Hn8).
      pose proof (log_lookup_acc kn rest rb rk n sx hs (SCDisj (SA rb rk) (elen n) (SA kb kk) (elen w) :: acc)) as Hacc.
      destruct (log_lookup kn rest rb rk n sx hs _) as [v' scs h|scs h|]; [ | | exact I];
        intros Hscs Hfr; destruct Hacc as [pre ->];
        (assert (Hd : sc_denot segs base E (SCDisj (SA rb rk) (elen n) (SA kb kk) (elen w)))
          by (apply scs_denot_app in Hscs as [_ Hscs]; apply scs_denot_cons in Hscs as [Hd _]; exact Hd));
        cbn [sc_denot] in Hd; destruct Hd as (Hf1 & Hf2 & Hdis);
        rewrite (elenZ_elen E n) in Hf1, Hdis by lia; rewrite (elenZ_elen E w) in Hf2, Hdis by lia;
        (rewrite rdn_wbytes_out;
         [ exact (IH Hscs Hfr)
         | rewrite length_N_to_le_bytes, (flat_u E _ _ Hfk), (flat_u E _ _ Hfr); exact Hdis
         | rewrite (flat_u E _ _ Hfr); destruct Hfr as (?&?&?&?); lia
         | rewrite length_N_to_le_bytes, (flat_u E _ _ Hfk); destruct Hfk as (?&?&?&?); lia ]). }
    destruct hints as [|[|] hs0]; [apply Hgen | apply Hgen | exact I].
Qed.

End Lookups.

Lemma u_lit0 : bv_unsigned (Z_to_bv 64 0) = 0%Z.
Proof. reflexivity. Qed.

Lemma estart_lit0 : forall E rk, estart E (SA (ELit 0) rk) = rk.
Proof. intros E rk. unfold estart. cbn [a_base a_off edenot]. rewrite u_lit0. lia. Qed.

Lemma adenot_shift : forall E (ka ra : saddr) nk nr d,
  flat E ka nk -> flat E ra nr -> estart E ra = (estart E ka + d)%Z -> (0 <= d)%Z ->
  adenot E ra = adenot E ka + nat_to_word (Z.to_nat d).
Proof.
  intros E ka ra nk nr d Hfk Hfr Hst Hd.
  rewrite w_add_nat. rewrite Z2Nat.id by exact Hd. apply bv_eq. rewrite (flat_u E _ _ Hfr).
  rewrite (flat_u E _ _ Hfk).
  destruct Hfk as (?&?&?&?). destruct Hfr as (?&?&?&?).
  rewrite u_small by lia. exact Hst.
Qed.

Lemma elenZ_lit : forall E l0, elenZ E (ELit l0) = (l0 mod 2 ^ 64)%Z.
Proof. intros E l0. unfold elenZ. cbn [edenot]. rewrite Z_to_bv_unsigned. reflexivity. Qed.

Section KLookup.
Variable segs : list Segment.

Lemma u8_lit : forall c, bv_unsigned (Z_to_bv 8 c) = (c mod 256)%Z.
Proof. intros c. rewrite Z_to_bv_unsigned. reflexivity. Qed.

Lemma map_unsigned_repeat8 : forall c n,
  map bv_unsigned (repeat (Z_to_bv 8 c) n) = repeat (c mod 256)%Z n.
Proof. intros c n. rewrite map_repeat, u8_lit. reflexivity. Qed.

Lemma fill_lit_denot : forall E sx n c,
  edenot E (fill_lit sx n c) = Z_to_bv 64 (extz sx n (bytes_le_to_Z (repeat (Z_to_bv 8 c) n))).
Proof.
  intros E sx n c. unfold fill_lit, lit_of_bytes. cbn [edenot].
  rewrite <- map_unsigned_repeat8, zbytes_map. unfold extz. reflexivity.
Qed.

Lemma fill_read : forall E base (ka ra : saddr) n sx c L,
  (forall i, (0 <= i < L)%Z -> base (Z_to_bv 64 (estart E ka + i)) = Some (Z_to_bv 8 c)) ->
  flat E ra (Z.of_nat n) ->
  (estart E ka <= estart E ra)%Z -> (estart E ra + Z.of_nat n <= estart E ka + L)%Z ->
  exists bs, rdn segs base (adenot E ra) n = Some bs /\ length bs = n
             /\ Z_to_bv 64 (extz sx n (bytes_le_to_Z bs)) = edenot E (fill_lit sx n c).
Proof.
  intros E base ka ra n sx c L Hc Hfr Hlo Hhi. exists (repeat (Z_to_bv 8 c) n). split; [|split].
  - apply rdn_pointwise; [apply repeat_length | rewrite (flat_u E _ _ Hfr); destruct Hfr as (?&?&?&?); lia |].
    intros j Hj. rewrite (flat_u E _ _ Hfr).
    rewrite (nth_indep _ (Z_to_bv 8 0) (Z_to_bv 8 c)) by (rewrite repeat_length; exact Hj).
    rewrite nth_repeat.
    replace (estart E ra + Z.of_nat j)%Z with (estart E ka + (estart E ra - estart E ka + Z.of_nat j))%Z by lia.
    apply Hc. lia.
  - apply repeat_length.
  - rewrite fill_lit_denot. reflexivity.
Qed.

Lemma know_lookupA0_sound : forall E M0 allkn base kn rb rk n sx hints acc,
  know_ok segs E M0 allkn ->
  know_ok segs E base kn -> (1 <= n)%nat -> (n <= 8)%nat ->
  match know_lookupA0 allkn segs kn rb rk n sx hints acc with
  | LHit v scs _ =>
      scs_denot segs base E scs -> flat E (SA rb rk) (Z.of_nat n) ->
      exists bs, rdn segs base (adenot E (SA rb rk)) n = Some bs
                 /\ length bs = n
                 /\ Z_to_bv 64 (extz sx n (bytes_le_to_Z bs)) = edenot E v
  | _ => True
  end.
Proof.
  intros E M0 allkn base kn. induction kn as [|K rest IH]; intros rb rk n sx hints acc Hall Hkn Hn1 Hn8.
  { cbn. exact I. }
  apply Forall_cons_iff in Hkn as [HK Hrest].
  cbn [know_lookupA0].
  destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len k|lo hi|ae am|re rlo rhi|wa0 wn0|da1 dn1 da2 dn2|[kb kk] len fc|[kb kk] ulen].
  10: { apply IH; assumption. }
  5: { apply IH; assumption. }
  5: { apply IH; assumption. }
  5: { apply IH; assumption. }
  5: { apply IH; assumption. }
  5: {
    cbv zeta. cbn [kentry_ok] in HK. destruct HK as [Hfk Hz].
    assert (Hin : flat E (SA rb rk) (Z.of_nat n) ->
              (estart E (SA kb kk) <= estart E (SA rb rk))%Z ->
              (estart E (SA rb rk) + Z.of_nat n <= estart E (SA kb kk) + elenZ E len)%Z ->
              exists bs, rdn segs base (adenot E (SA rb rk)) n = Some bs /\ length bs = n
                         /\ Z_to_bv 64 (extz sx n (bytes_le_to_Z bs)) = edenot E (fill_lit sx n fc)).
    { intros Hfr Hlo Hhi. eapply fill_read; eauto. }
    assert (Hx : xinside allkn rb rk (elen n) kb kk len = true ->
                 scs_denot segs base E acc -> flat E (SA rb rk) (Z.of_nat n) ->
                 exists bs, rdn segs base (adenot E (SA rb rk)) n = Some bs /\ length bs = n
                            /\ Z_to_bv 64 (extz sx n (bytes_le_to_Z bs)) = edenot E (fill_lit sx n fc)).
    { intros Hxi _ Hfr. pose proof (xinside_sound segs E M0 allkn _ _ _ _ _ _ Hall Hxi) as [Hlo Hhi].
      rewrite elenZ_elen in Hhi by lia. apply Hin; assumption. }
    destruct len as [l0| | | | | | |];
    first
    [ destruct (rel_lit rb rk (Z.of_nat n) kb kk (l0 mod 2 ^ 64)) as [d| | |] eqn:Hrel;
      [ intros Hscs Hfr; destruct (rel_lit_inside E _ _ _ _ _ _ _ Hrel) as (Heqb & Hd & Hkk & Hrn & Hst);
        apply Hin; [exact Hfr | lia | rewrite elenZ_lit; unfold estart in *; cbn [a_base a_off] in *; subst; lia]
      | apply IH; assumption
      | apply IH; assumption
      | destruct (xinside allkn rb rk (elen n) kb kk (ELit l0)) eqn:Hxi; [exact (Hx eq_refl)|];
        destruct hints as [|[|] hs];
        [ apply IH; assumption
        | intros Hscs Hfr; apply scs_denot_cons in Hscs as [Hsc _]; cbn [sc_denot] in Hsc;
          rewrite elenZ_elen in Hsc by lia; destruct Hsc as (_ & _ & Hlo & Hhi); apply Hin; assumption
        | apply IH; assumption ] ]
    | destruct (xinside allkn rb rk (elen n) kb kk _) eqn:Hxi; [exact (Hx eq_refl)|];
      destruct hints as [|[|] hs];
        [ apply IH; assumption
        | intros Hscs Hfr; apply scs_denot_cons in Hscs as [Hsc _]; cbn [sc_denot] in Hsc;
          rewrite elenZ_elen in Hsc by lia; destruct Hsc as (_ & _ & Hlo & Hhi); apply Hin; assumption
        | apply IH; assumption ] ]. }
  -
    cbn [kentry_ok] in HK. destruct HK as (Hkw8 & Hfk & Hrd).
    destruct (rel_lit rb rk (Z.of_nat n) kb kk (Z.of_nat w)) as [d| | |] eqn:Hrel;
      try (apply IH; assumption).
    intros Hscs Hfr.
    destruct (rel_lit_inside E _ _ _ _ _ _ _ Hrel) as (<- & Hd & Hkk & Hrn & Hst).
    exists (firstn n (skipn (Z.to_nat d) (word_to_le_bytes w (edenot E v)))).
    split; [|split].
    + rewrite (adenot_shift E (SA rb kk) (SA rb rk) _ _ d Hfk Hfr Hst ltac:(lia)).
      eapply rdn_slice; [exact Hrd | lia].
    + apply length_firstn_skipn. rewrite length_N_to_le_bytes. lia.
    + rewrite mkExt_denot by exact Hn8. apply ext_hit_value; lia.
  -
    cbn [kentry_ok] in HK. destruct HK as [Hfk Hz].
    assert (Hin : flat E (SA rb rk) (Z.of_nat n) ->
              (estart E (SA kb kk) <= estart E (SA rb rk))%Z ->
              (estart E (SA rb rk) + Z.of_nat n <= estart E (SA kb kk) + elenZ E len)%Z ->
              exists bs, rdn segs base (adenot E (SA rb rk)) n = Some bs /\ length bs = n
                         /\ Z_to_bv 64 (extz sx n (bytes_le_to_Z bs)) = edenot E (ELit 0)).
    { intros Hfr Hlo Hhi. exists (repeat (Z_to_bv 8 0) n). split; [|split].
      - apply rdn_pointwise; [apply repeat_length | rewrite (flat_u E _ _ Hfr); destruct Hfr as (?&?&?&?); lia |].
        intros j Hj. rewrite (flat_u E _ _ Hfr). rewrite nth_repeat.
        replace (estart E (SA rb rk) + Z.of_nat j)%Z
          with (estart E (SA kb kk) + (estart E (SA rb rk) - estart E (SA kb kk) + Z.of_nat j))%Z by lia.
        apply Hz. lia.
      - apply repeat_length.
      - cbn [edenot]. rewrite bytes_le_to_Z_repeat0, extz_0. reflexivity. }
    assert (Hx : xinside allkn rb rk (elen n) kb kk len = true ->
                 scs_denot segs base E acc -> flat E (SA rb rk) (Z.of_nat n) ->
                 exists bs, rdn segs base (adenot E (SA rb rk)) n = Some bs /\ length bs = n
                            /\ Z_to_bv 64 (extz sx n (bytes_le_to_Z bs)) = edenot E (ELit 0)).
    { intros Hxi _ Hfr. pose proof (xinside_sound segs E M0 allkn _ _ _ _ _ _ Hall Hxi) as [Hlo Hhi].
      rewrite elenZ_elen in Hhi by lia. apply Hin; assumption. }
    destruct len as [l0| | | | | | |];
    first
    [ destruct (rel_lit rb rk (Z.of_nat n) kb kk (l0 mod 2 ^ 64)) as [d| | |] eqn:Hrel;
      [ intros Hscs Hfr; destruct (rel_lit_inside E _ _ _ _ _ _ _ Hrel) as (Heqb & Hd & Hkk & Hrn & Hst);
        apply Hin; [exact Hfr | lia | rewrite elenZ_lit; unfold estart in *; cbn [a_base a_off] in *; subst; lia]
      | apply IH; assumption
      | apply IH; assumption
      | destruct (xinside allkn rb rk (elen n) kb kk (ELit l0)) eqn:Hxi; [exact (Hx eq_refl)|];
        destruct hints as [|[|] hs];
        [ apply IH; assumption
        | intros Hscs Hfr; apply scs_denot_cons in Hscs as [Hsc _]; cbn [sc_denot] in Hsc;
          rewrite elenZ_elen in Hsc by lia; destruct Hsc as (_ & _ & Hlo & Hhi); apply Hin; assumption
        | apply IH; assumption ] ]
    | destruct (xinside allkn rb rk (elen n) kb kk _) eqn:Hxi; [exact (Hx eq_refl)|];
      destruct hints as [|[|] hs];
        [ apply IH; assumption
        | intros Hscs Hfr; apply scs_denot_cons in Hscs as [Hsc _]; cbn [sc_denot] in Hsc;
          rewrite elenZ_elen in Hsc by lia; destruct Hsc as (_ & _ & Hlo & Hhi); apply Hin; assumption
        | apply IH; assumption ] ].
  -
    cbn [kentry_ok] in HK. destruct HK as (Hfk & Hlen & Hb).
    destruct (expr_eqb rb kb) eqn:Heqb; [|apply IH; assumption].
    apply expr_eqb_eq in Heqb. subst kb.
    destruct (Z.leb kk rk) eqn:Hkk; [|apply IH; assumption].
    apply Z.leb_le in Hkk.
    assert (Hst : estart E (SA rb rk) = (estart E (SA rb kk) + (rk - kk))%Z).
    { unfold estart. cbn [a_base a_off]. lia. }
    assert (Hin : flat E (SA rb rk) (Z.of_nat n) ->
              (rk - kk + Z.of_nat n <= elenZ E len)%Z ->
              exists bs, rdn segs base (adenot E (SA rb rk)) n = Some bs /\ length bs = n
                         /\ Z_to_bv 64 (extz sx n (bytes_le_to_Z bs)) = edenot E (EBlob sx k (rk - kk) n)).
    { intros Hfr Hhi. exists (firstn n (skipn (Z.to_nat (rk - kk)) (eb E k))). split; [|split].
      - apply rdn_pointwise.
        + apply length_firstn_skipn. lia.
        + rewrite (flat_u E _ _ Hfr). destruct Hfr as (?&?&?&?). lia.
        + intros j Hj. rewrite (flat_u E _ _ Hfr), Hst.
          replace (estart E (SA rb kk) + (rk - kk) + Z.of_nat j)%Z
            with (estart E (SA rb kk) + (rk - kk + Z.of_nat j))%Z by lia.
          rewrite Hb by lia.
          rewrite nth_firstn. replace (j <? n)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
          rewrite nth_skipn. f_equal. f_equal. lia.
      - apply length_firstn_skipn. lia.
      - cbn [edenot]. unfold blob_val, blob_bytes, extz. reflexivity. }
    destruct len as [l0| | | | | | |];
    first
    [ destruct (Z.leb (rk + Z.of_nat n) (kk + l0 mod 2 ^ 64)) eqn:Hle;
      [ intros Hscs Hfr; apply Hin; [exact Hfr | apply Z.leb_le in Hle; rewrite elenZ_lit; lia]
      | destruct (Z.leb (kk + l0 mod 2 ^ 64) rk); [apply IH; assumption | exact I] ]
    | lazymatch goal with |- match (if ?c then _ else _) with _ => _ end =>
        destruct c eqn:Hrg;
        [ intros Hscs Hfr; apply Hin; [exact Hfr|];
          lazymatch type of Hrg with (match erange allkn ?ln with _ => _ end) = true =>
            destruct (erange allkn ln) as [[rlo rhi]|] eqn:Her; [|discriminate];
            apply Z.leb_le in Hrg;
            pose proof (erange_sound segs E M0 allkn ln rlo rhi ltac:(assumption) Her) as Hrb;
            unfold elenZ; lia
          end
        | destruct hints as [|[|] hs];
          [ apply IH; assumption
          | intros Hscs Hfr; apply scs_denot_cons in Hscs as [Hsc _]; cbn [sc_denot] in Hsc;
            rewrite elenZ_elen in Hsc by lia; destruct Hsc as (_ & _ & Hlo & Hhi); apply Hin;
            [assumption | unfold estart in Hhi, Hlo |- *; cbn [a_base a_off] in Hhi, Hlo |- *; lia]
          | apply IH; assumption ] ]
      end ].
  -
    cbn [kentry_ok] in HK. destruct HK as (Hlo0 & Hhi64 & Hnone).
    destruct rb as [z| | | | | | |]; try (apply IH; assumption).
    destruct z; try (apply IH; assumption).
    destruct (Z.leb lo rk && Z.leb (rk + Z.of_nat n) hi)%bool eqn:Hr; [|apply IH; assumption].
    apply andb_prop in Hr as [Hr1 Hr2]. apply Z.leb_le in Hr1. apply Z.leb_le in Hr2.
    destruct (img_bytes segs rk n) as [zs|] eqn:Himg; [|exact I].
    intros Hscs Hfr.
    pose proof (flat_u E _ _ Hfr) as Hu. rewrite estart_lit0 in Hu.
    destruct (rdn_img segs base n (adenot E (SA (ELit 0) rk)) zs) as (bs & Hbs & Hmap).
    + rewrite Hu. destruct Hfr as (?&?&?&?). rewrite estart_lit0 in *. lia.
    + intros j Hj. rewrite Hu. apply Hnone. lia.
    + rewrite Hu. exact Himg.
    + exists bs. split; [exact Hbs | split].
      * exact (rdn_length _ _ _ _ _ Hbs).
      * cbn [edenot]. unfold lit_of_bytes. rewrite <- Hmap, zbytes_map. unfold extz. reflexivity.
Qed.

Lemma rdn_one : forall mem (a : word) b,
  match mem a with Some b0 => Some b0 | None => seg_rom segs a end = Some b ->
  rdn segs mem a 1 = Some [b].
Proof.
  intros mem a b H.
  change (rdn segs mem a 1) with
    (match (match mem a with Some b0 => Some b0 | None => seg_rom segs a end) with
     | Some b0 => match rdn segs mem (a + 1) 0 with Some rest => Some (b0 :: rest) | None => None end
     | None => None end).
  rewrite H. reflexivity.
Qed.

Lemma Z_to_bv8_mod : forall c, Z_to_bv 8 (c mod 256) = Z_to_bv 8 c.
Proof.
  intros c. apply bv_eq. rewrite !u8_lit. apply Z.mod_mod. lia.
Qed.

Lemma know_byte_lit_sound : forall E base kn rb rk b,
  know_ok segs E base kn ->
  know_byte_lit segs kn rb rk = Some b ->
  flat E (SA rb rk) 1 ->
  rdn segs base (adenot E (SA rb rk)) 1 = Some [Z_to_bv 8 b] /\ (0 <= b < 256)%Z.
Proof.
  intros E base kn. induction kn as [|K rest IH]; intros rb rk b Hkn H Hfr; [discriminate|].
  apply Forall_cons_iff in Hkn as [HK Hrest].
  cbn [know_byte_lit] in H.
  destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len k|lo hi|ae am|re rlo rhi|wa0 wn0|da1 dn1 da2 dn2|[kb kk] len fc|[kb kk] ulen];
    try exact (IH rb rk b Hrest H Hfr).
  -
    destruct v as [z| | | | | | |]; try exact (IH rb rk b Hrest H Hfr).
    destruct (rel_lit rb rk 1 kb kk (Z.of_nat w)) as [d| | |] eqn:Hrel; try exact (IH rb rk b Hrest H Hfr).
    injection H as <-.
    cbn [kentry_ok] in HK. destruct HK as (Hkw8 & Hfk & Hrd).
    destruct (rel_lit_inside E _ _ _ _ _ _ _ Hrel) as (<- & Hd & Hkk & Hrn & Hst).
    split; [|apply Z.mod_pos_bound; lia].
    rewrite (adenot_shift E (SA rb kk) (SA rb rk) _ _ d Hfk Hfr Hst ltac:(lia)).
    rewrite (rdn_slice segs base w _ _ (Z.to_nat d) 1 Hrd) by lia.
    rewrite word_byte_at by lia. cbn [edenot]. rewrite u_lit64. reflexivity.
  -
    destruct len as [l0| | | | | | |]; try exact (IH rb rk b Hrest H Hfr).
    destruct (rel_lit rb rk 1 kb kk (l0 mod 2 ^ 64)) as [d| | |] eqn:Hrel; try exact (IH rb rk b Hrest H Hfr).
    injection H as <-. split; [|lia].
    cbn [kentry_ok] in HK. destruct HK as [Hfk Hz]. rewrite elenZ_lit in Hz.
    destruct (rel_lit_inside E _ _ _ _ _ _ _ Hrel) as (<- & Hd & Hkk & Hrn & Hst).
    apply rdn_one. rewrite <- (Z_to_bv_bv_unsigned 64 (adenot E (SA rb rk))), (flat_u E _ _ Hfr), Hst.
    rewrite (Hz d) by lia. reflexivity.
  -
    destruct rb as [z| | | | | | |]; try exact (IH _ rk b Hrest H Hfr).
    destruct z; try exact (IH _ rk b Hrest H Hfr).
    destruct (Z.leb lo rk && Z.ltb rk hi)%bool eqn:Hr; [|exact (IH _ rk b Hrest H Hfr)].
    apply andb_prop in Hr as [Hr1 Hr2]. apply Z.leb_le in Hr1. apply Z.ltb_lt in Hr2.
    destruct (seg_rom segs (Z_to_bv 64 rk)) as [bb|] eqn:Hrom; [|discriminate]. injection H as <-.
    cbn [kentry_ok] in HK. destruct HK as (Hlo0 & Hhi64 & Hnone).
    split; [|apply (u8_range bb)].
    assert (Ha : adenot E (SA (ELit 0) rk) = Z_to_bv 64 rk).
    { rewrite <- (Z_to_bv_bv_unsigned 64 (adenot E (SA (ELit 0) rk))), (flat_u E _ _ Hfr), estart_lit0. reflexivity. }
    rewrite Ha. rewrite Z_to_bv_bv_unsigned. apply rdn_one. rewrite (Hnone rk) by lia. exact Hrom.
  -
    destruct len as [l0| | | | | | |]; try exact (IH rb rk b Hrest H Hfr).
    destruct (rel_lit rb rk 1 kb kk (l0 mod 2 ^ 64)) as [d| | |] eqn:Hrel; try exact (IH rb rk b Hrest H Hfr).
    injection H as <-. split; [|apply Z.mod_pos_bound; lia].
    cbn [kentry_ok] in HK. destruct HK as [Hfk Hz]. rewrite elenZ_lit in Hz.
    destruct (rel_lit_inside E _ _ _ _ _ _ _ Hrel) as (<- & Hd & Hkk & Hrn & Hst).
    rewrite Z_to_bv8_mod.
    apply rdn_one. rewrite <- (Z_to_bv_bv_unsigned 64 (adenot E (SA rb rk))), (flat_u E _ _ Hfr), Hst.
    rewrite (Hz d) by lia. reflexivity.
Qed.

Lemma know_bytes_lit_sound : forall E base kn rb n rk zs,
  know_ok segs E base kn ->
  know_bytes_lit segs kn rb rk n = Some zs ->
  flat E (SA rb rk) (Z.of_nat n) ->
  exists bs, rdn segs base (adenot E (SA rb rk)) n = Some bs /\ map bv_unsigned bs = zs.
Proof.
  intros E base kn rb n. induction n as [|n IH]; intros rk zs Hkn H Hfr.
  - cbn in H. injection H as <-. exists []. split; reflexivity.
  - cbn [know_bytes_lit] in H.
    destruct (know_byte_lit segs kn rb rk) as [b|] eqn:Hb; [|discriminate].
    destruct (know_bytes_lit segs kn rb (rk + 1) n) as [r|] eqn:Hr; [|discriminate].
    injection H as <-.
    assert (Hf1 : flat E (SA rb rk) 1) by (unfold flat, estart in *; cbn [a_base a_off] in *; lia).
    destruct (know_byte_lit_sound E base kn rb rk b Hkn Hb Hf1) as [H1 Hb8].
    assert (Hb8' : map bv_unsigned [Z_to_bv 8 b] = [b]).
    { cbn [map]. f_equal. rewrite Z_to_bv_unsigned. apply bv_wrap_small. change (bv_modulus 8) with 256%Z. lia. }
    destruct n as [|n'].
    { cbn in Hr. injection Hr as <-. exists [Z_to_bv 8 b]. split; [exact H1 | exact Hb8']. }
    assert (Hfn : flat E (SA rb (rk + 1)) (Z.of_nat (S n'))) by (unfold flat, estart in *; cbn [a_base a_off] in *; lia).
    destruct (IH (rk + 1)%Z r Hkn Hr Hfn) as (bs' & Hn & Hmap).
    exists (Z_to_bv 8 b :: bs'). split.
    + apply rdn_cons1; [exact H1|].
      replace (adenot E (SA rb rk) + 1) with (adenot E (SA rb (rk + 1))); [exact Hn|].
      unfold adenot, v_addi. cbn [a_base a_off]. rewrite w_add_1, Z_to_bv_unsigned, Z_to_bv64_wrap_l. f_equal. lia.
    + cbn [map]. rewrite Hmap. cbn [map] in Hb8'. injection Hb8' as Hb8''. rewrite Hb8''. reflexivity.
Qed.

Lemma know_lookupA_sound : forall E M0 allkn base kn rb rk n sx hints acc,
  know_ok segs E M0 allkn ->
  know_ok segs E base kn -> (1 <= n)%nat -> (n <= 8)%nat ->
  match know_lookupA allkn segs kn rb rk n sx hints acc with
  | LHit v scs _ =>
      scs_denot segs base E scs -> flat E (SA rb rk) (Z.of_nat n) ->
      exists bs, rdn segs base (adenot E (SA rb rk)) n = Some bs
                 /\ length bs = n
                 /\ Z_to_bv 64 (extz sx n (bytes_le_to_Z bs)) = edenot E v
  | _ => True
  end.
Proof.
  intros E M0 allkn base kn rb rk n sx hints acc Hall Hkn Hn1 Hn8. unfold know_lookupA.
  pose proof (know_lookupA0_sound E M0 allkn base kn rb rk n sx hints acc Hall Hkn Hn1 Hn8) as H0.
  destruct (know_lookupA0 allkn segs kn rb rk n sx hints acc) as [v scs h|scs h|]; [exact H0 | | exact I].
  destruct (know_bytes_lit segs kn rb rk n) as [zs|] eqn:Hbl; [|exact I].
  intros Hscs Hfr.
  destruct (know_bytes_lit_sound E base kn rb n rk zs Hkn Hbl Hfr) as (bs & Hbs & Hmap).
  exists bs. split; [exact Hbs | split].
  - exact (rdn_length _ _ _ _ _ Hbs).
  - cbn [edenot]. unfold lit_of_bytes. rewrite <- Hmap, zbytes_map. unfold extz. reflexivity.
Qed.

Lemma know_lookup_sound : forall E base kn rb rk n sx hints acc,
  know_ok segs E base kn -> (1 <= n)%nat -> (n <= 8)%nat ->
  match know_lookup segs kn rb rk n sx hints acc with
  | LHit v scs _ =>
      scs_denot segs base E scs -> flat E (SA rb rk) (Z.of_nat n) ->
      exists bs, rdn segs base (adenot E (SA rb rk)) n = Some bs
                 /\ length bs = n
                 /\ Z_to_bv 64 (extz sx n (bytes_le_to_Z bs)) = edenot E v
  | _ => True
  end.
Proof.
  intros E base kn rb rk n sx hints acc Hkn Hn1 Hn8. unfold know_lookup.
  apply (know_lookupA_sound E base kn base kn); assumption.
Qed.

End KLookup.

Lemma Z_to_bv64_u : forall z, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 z)) = Z_to_bv 64 z.
Proof. intros z. apply Z_to_bv_bv_unsigned. Qed.

Lemma Z_to_bv64_mod : forall z, Z_to_bv 64 (z mod 2 ^ 64) = Z_to_bv 64 z.
Proof.
  intros z. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod. apply Z.mod_mod. lia.
Qed.

Lemma to_saddr_denot : forall E e imm,
  adenot E (to_saddr e imm) = v_addi (edenot E e) imm.
Proof.
  intros E e imm. unfold to_saddr.
  assert (Hgen : forall b k, split_lit e = (b, k) ->
            adenot E (SA b (k + imm)) = v_addi (edenot E e) imm).
  { intros b k Hs. unfold adenot, v_addi. cbn [a_base a_off]. apply bv_eq.
    rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
    destruct e as [z|v|op a1 a2|op a1 a2|op a1 a2|op a1 a2|sx lo n a1|sx kk i n]; cbn [split_lit] in Hs;
    try (injection Hs as <- <-; f_equal; lia).
    - injection Hs as <- <-. cbn [edenot]. rewrite u_lit0, Z_to_bv_unsigned, bv_wrap64_mod.
      rewrite Z.add_0_l, Zplus_mod_idemp_l. reflexivity.
    - destruct op; try (injection Hs as <- <-; f_equal; lia).
      destruct a2 as [z| | | | | | |]; try (injection Hs as <- <-; f_equal; lia).
      injection Hs as <- <-. cbn [edenot]. rewrite alu_add, v_add_lit, Z_to_bv_unsigned, bv_wrap64_mod.
      rewrite Zplus_mod_idemp_l. f_equal. lia. }
  destruct (split_lit e) as [b k]. apply Hgen. reflexivity.
Qed.

Lemma and_highmask_val : forall (v : word) j, (0 <= j)%Z -> (j < 64)%Z ->
  alu64 ALU_AND v (Z_to_bv 64 (- 2 ^ j)) = Z_to_bv 64 (bv_unsigned v - bv_unsigned v mod 2 ^ j).
Proof.
  intros v j Hj Hj64. rewrite alu_and. unfold v_and. apply bv_eq.
  rewrite !Z_to_bv_unsigned, !bv_wrap64_mod. pose proof (u64_range v) as Hv.
  assert (Hp : (0 < 2 ^ j < 2 ^ 64)%Z).
  { split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_lt_mono_r; lia]. }
  assert (Hm : ((- 2 ^ j) mod 2 ^ 64 = 2 ^ 64 - 2 ^ j)%Z).
  { rewrite <- (Z.mod_add _ 1) by lia. rewrite Z.mod_small; lia. }
  rewrite Hm. f_equal. apply land_highmask; lia.
Qed.

Lemma and_mask_id : forall (v : word) j,
  (0 <= j)%Z -> (j < 64)%Z -> (bv_unsigned v mod 2 ^ j = 0)%Z ->
  alu64 ALU_AND v (Z_to_bv 64 (- 2 ^ j)) = v.
Proof.
  intros v j Hj Hj64 Hmod. rewrite alu_and. unfold v_and. apply bv_eq.
  rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  pose proof (u64_range v) as Hv.
  assert (Hm : ((- 2 ^ j) mod 2 ^ 64 = 2 ^ 64 - 2 ^ j)%Z).
  { assert (0 < 2 ^ j <= 2 ^ 64)%Z.
    { split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]. }
    rewrite <- (Z.mod_add _ 1) by lia. rewrite Z.mod_small; lia. }
  rewrite Hm, land_align_mask by lia. apply Z.mod_small. lia.
Qed.

Lemma and_lowmask_zero : forall (v : word) j,
  (0 <= j)%Z -> (j <= 64)%Z -> (2 ^ j | bv_unsigned v)%Z ->
  alu64 ALU_AND v (Z_to_bv 64 (2 ^ j - 1)) = Z_to_bv 64 0.
Proof.
  intros v j Hj Hj64 Hd. rewrite alu_and. unfold v_and. apply bv_eq.
  rewrite !Z_to_bv_unsigned, !bv_wrap64_mod. pose proof (u64_range v) as Hv.
  assert (Hp : (0 < 2 ^ j <= 2 ^ 64)%Z).
  { split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]. }
  rewrite (Z.mod_small (2 ^ j - 1)) by lia.
  replace (2 ^ j - 1)%Z with (Z.ones j) by (unfold Z.ones; rewrite Z.shiftl_1_l; lia).
  rewrite Z.land_ones by lia. rewrite (Znumtheory.Zdivide_mod _ _ Hd). reflexivity.
Qed.

Lemma coeffs_divk_sound : forall segs E M kn m ts,
  know_ok segs E M kn -> (0 < m)%Z -> coeffs_divk kn m ts = true -> (tden E ts mod m = 0)%Z.
Proof.
  intros segs E M kn m ts Hkn Hm. induction ts as [|[k a] rest IH]; cbn [coeffs_divk tden]; intros H.
  - apply Z.mod_0_l. lia.
  - apply andb_prop in H as [H1 H2]. specialize (IH H2).
    assert (Hka : ((k * uE E a) mod m = 0)%Z).
    { apply orb_prop in H1 as [H1|H1]; apply Z.eqb_eq in H1.
      - rewrite Z.mul_mod, H1, Z.mul_0_l, Z.mod_0_l by lia. reflexivity.
      - destruct (ealign_sound segs E M kn a Hkn) as [Hr [q Hq]]. unfold uE. rewrite Hq.
        replace (k * (q * 2 ^ ealign kn a))%Z with (q * (k * 2 ^ ealign kn a))%Z by ring.
        rewrite Z.mul_mod, H1, Z.mul_0_r, Z.mod_0_l by lia. reflexivity. }
    rewrite Z.add_mod, Hka, IH, Z.add_0_l, Z.mod_0_l by lia. reflexivity.
Qed.

Lemma lin_lowbits_kn_sound : forall segs E M kn e k v, know_ok segs E M kn -> (0 <= k <= 64)%Z ->
  lin_lowbits_kn kn e k = Some v -> (bv_unsigned (edenot E e) mod 2 ^ k = v)%Z /\ (0 <= v < 2 ^ k)%Z.
Proof.
  intros segs E M kn e k v Hkn Hk H. unfold lin_lowbits_kn in H.
  assert (Hp : (0 < 2 ^ k)%Z) by (apply Z.pow_pos_nonneg; lia).
  destruct (lin_of e) as [c ts] eqn:Hl. cbn [fst snd] in H.
  destruct (coeffs_divk kn (2 ^ k) ts) eqn:Hd.
  2:{
      exact (pageup_low_sound E e (2 ^ k) k v Hk eq_refl H). }
  injection H as <-.
  pose proof (lin_of_sound E e) as Hs. rewrite Hl in Hs. unfold lden in Hs. cbn [fst snd] in Hs. unfold uE in Hs.
  split; [|apply Z.mod_pos_bound; lia].
  rewrite <- (eqm_mod_pow2 _ _ k Hk Hs). rewrite Z.add_mod, (coeffs_divk_sound segs E M kn _ ts Hkn Hp Hd), Z.add_0_r, Z.mod_mod by lia.
  reflexivity.
Qed.

Lemma ldiv_terms_sound : forall E m ts, (0 < m)%Z -> coeffs_div m ts = true ->
  tden E ts = (m * tden E (ldiv_terms m ts))%Z.
Proof.
  intros E m ts Hm. induction ts as [|[k a] rest IH]; cbn [coeffs_div ldiv_terms tden]; intros H.
  - lia.
  - apply andb_prop in H as [H1 H2]. apply Z.eqb_eq in H1. rewrite (IH H2).
    pose proof (Z.div_mod k m ltac:(lia)) as D.
      rewrite H1, Z.add_0_r in D. rewrite D at 1. ring.
Qed.

Lemma wrap64_eq : forall z, wrap64 z = (z mod two64)%Z.
Proof.
  intros z. unfold wrap64. destruct (Z.leb 0 z && Z.ltb z two64)%bool eqn:H; [|reflexivity].
  apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. symmetry. apply Z.mod_small. lia.
Qed.

Lemma u_swrap32 : forall t, bv_unsigned (Z_to_bv 64 (bv_swrap 32 t)) = sx32 (t mod 4294967296)%Z.
Proof.
  intros t. rewrite u_lit64. unfold bv_swrap, bv_wrap, sx32.
  change (bv_modulus 32) with 4294967296%Z. change (bv_half_modulus 32) with 2147483648%Z. unfold two64.
  pose proof (Z.mod_pos_bound t 4294967296 ltac:(lia)) as Hr.
  set (r := (t mod 4294967296)%Z) in *.
  assert (E : ((t + 2147483648) mod 4294967296 = (r + 2147483648) mod 4294967296)%Z).
  { subst r. rewrite <- Zplus_mod_idemp_l. reflexivity. }
  rewrite E. destruct (Z.ltb_spec r 2147483648).
  - rewrite (Z.mod_small (r + 2147483648)) by lia. rewrite Z.add_simpl_r. apply Z.mod_small. lia.
  - replace (r + 2147483648)%Z with (r - 2147483648 + 1 * 4294967296)%Z by lia.
    rewrite Z.mod_add by lia. rewrite (Z.mod_small (r - 2147483648)) by lia.
    replace (r - 2147483648 - 2147483648)%Z with (r + 18446744069414584320 + (-1) * 18446744073709551616)%Z by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma zfast_eq : forall op x y, (0 <= x < two64)%Z -> (0 <= y < two64)%Z -> zfast op x y = zalu op x y.
Proof.
  intros op x y Hx Hy. unfold two64 in Hx, Hy.
  pose proof (u_small x Hx) as Ux. pose proof (u_small y Hy) as Uy.
  destruct op; cbn [zfast]; try reflexivity; unfold zalu.
  - rewrite u_add64, Ux, Uy. unfold two64. destruct (Z.ltb_spec (x + y) (2 ^ 64)).
    + symmetry. apply Z.mod_small. lia.
    + replace (x + y)%Z with ((x + y - 2 ^ 64) + 1 * 2 ^ 64)%Z at 2 by lia. rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. lia.
  - rewrite u_sub64, Ux, Uy. unfold two64. destruct (Z.leb_spec 0 (x - y)).
    + symmetry. apply Z.mod_small. lia.
    + replace (x - y)%Z with ((x - y + 2 ^ 64) + (-1) * 2 ^ 64)%Z at 2 by lia. rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. lia.
  - rewrite land64_eq, land_63, u_sll64, Ux, Uy, Z.shiftl_mul_pow2 by (apply Z.mod_pos_bound; lia). reflexivity.
  - rewrite u_sltu64, Ux, Uy. reflexivity.
  - rewrite u_xor64, Ux, Uy. reflexivity.
  - rewrite land_63, u_srl64, Ux, Uy, Z.shiftr_div_pow2 by (apply Z.mod_pos_bound; lia). reflexivity.
  - rewrite u_or64, Ux, Uy. reflexivity.
  - rewrite u_and64, Ux, Uy. reflexivity.
Qed.

Lemma zfastw_eq : forall op x y, (0 <= x < two64)%Z -> (0 <= y < two64)%Z -> zfastw op x y = zaluw op x y.
Proof.
  intros op x y Hx Hy. unfold two64 in Hx, Hy.
  pose proof (u_small x Hx) as Ux. pose proof (u_small y Hy) as Uy.
  destruct op; cbn [zfastw]; try reflexivity; unfold zaluw; rewrite ?land32_eq, ?land_31.
  - rewrite w_addw. unfold v_addw. rewrite u_swrap32, Ux, Uy. reflexivity.
  - rewrite w_subw. unfold v_subw. rewrite u_swrap32, Ux, Uy. reflexivity.
  - rewrite w_sllw. unfold v_sllw. rewrite u_swrap32, Ux, Uy. f_equal.
    rewrite !Z.shiftl_mul_pow2 by (apply Z.mod_pos_bound; lia).
    rewrite Zmult_mod_idemp_l. reflexivity.
  - rewrite w_srlw. unfold v_srlw. rewrite u_swrap32, Ux, Uy, bv_wrap32_mod. f_equal.
    change (2 ^ 32)%Z with 4294967296%Z.
    symmetry. apply Z.mod_small. rewrite Z.shiftr_div_pow2 by (apply Z.mod_pos_bound; lia).
    pose proof (Z.mod_pos_bound x 4294967296 ltac:(lia)).
    assert (0 < 2 ^ (y mod 32))%Z by (apply Z.pow_pos_nonneg; [lia | apply Z.mod_pos_bound; lia]).
    split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. nia.
Qed.

Lemma zfastm_eq : forall op x y, (0 <= x < two64)%Z -> (0 <= y < two64)%Z -> zfastm op x y = zmd op x y.
Proof.
  intros op x y Hx Hy. unfold two64 in Hx, Hy.
  destruct op; cbn [zfastm]; try reflexivity. rewrite land64_eq. unfold zmd. rewrite u_mul64, !u_small by lia. reflexivity.
Qed.

Lemma wrap64_range : forall z, (0 <= wrap64 z < two64)%Z.
Proof. intros z. rewrite wrap64_eq. unfold two64. apply Z.mod_pos_bound. lia. Qed.
Lemma Z_to_bv_wrap64 : forall z, Z_to_bv 64 (wrap64 z) = Z_to_bv 64 z.
Proof.
  intros z. apply bv_eq. rewrite !u_lit64, wrap64_eq. unfold two64. rewrite Z.mod_mod by lia. reflexivity.
Qed.
Lemma zalu_l_eq : forall op x y, zalu_l op x y = zalu op x y.
Proof. intros. unfold zalu_l. rewrite zfast_eq by apply wrap64_range. unfold zalu. rewrite !Z_to_bv_wrap64. reflexivity. Qed.
Lemma zaluw_l_eq : forall op x y, zaluw_l op x y = zaluw op x y.
Proof. intros. unfold zaluw_l. rewrite zfastw_eq by apply wrap64_range. unfold zaluw. rewrite !Z_to_bv_wrap64. reflexivity. Qed.
Lemma zmd_l_eq : forall op x y, zmd_l op x y = zmd op x y.
Proof. intros. unfold zmd_l. rewrite zfastm_eq by apply wrap64_range. unfold zmd. rewrite !Z_to_bv_wrap64. reflexivity. Qed.

Lemma mkAlu_denot : forall E op a b,
  edenot E (mkAlu op a b) = alu64 op (edenot E a) (edenot E b).
Proof.
  intros E op a b. unfold mkAlu.
  assert (Hsll : edenot E (match shamt_of b 6 with
                           | Some s => unlin (lscale (2 ^ s) (lin_of a))
                           | None => EAlu ALU_SLL a b
                           end) = alu64 ALU_SLL (edenot E a) (edenot E b)).
  { destruct (shamt_of b 6) as [s|] eqn:Hs; [|reflexivity].
    destruct (shamt_of_sound E b 6 s ltac:(lia) Hs) as [Hm Hr].
    apply unlin_lsll_amt. change (2 ^ 6)%Z with 64%Z in Hm. exact Hm. }
  assert (Hsr : forall op', (op' = ALU_SRL \/ op' = ALU_SRA) ->
            edenot E (match is_lit b with
                      | Some _ => EAlu op' a b
                      | None => match shamt_of b 6 with
                                | Some s => EAlu op' a (ELit s)
                                | None => EAlu op' a b
                                end
                      end) = alu64 op' (edenot E a) (edenot E b)).
  { intros op' Hop. destruct (is_lit b); [reflexivity|]. destruct (shamt_of b 6) as [s|] eqn:Hs; [|reflexivity].
    destruct (shamt_of_sound E b 6 s ltac:(lia) Hs) as [Hm Hr]. change (2 ^ 6)%Z with 64%Z in Hm, Hr.
    cbn [edenot].
    destruct Hop as [-> | ->];
       [ apply alu_srl_amt | apply alu_sra_amt ]; rewrite (u_lit_mod s 64) by lia; symmetry; exact Hm. }
  destruct (is_lit a) as [x|] eqn:Ha.
  - apply is_lit_some in Ha. subst a.
    destruct (is_lit b) as [y|] eqn:Hb.
    + apply is_lit_some in Hb. subst b. cbn [edenot]. rewrite zalu_l_eq. unfold zalu. apply Z_to_bv_bv_unsigned.
    + destruct op; try reflexivity.
      * apply unlin_ladd.
      * apply unlin_lsub.
      * apply Hsll.
      * apply Hsr. left; reflexivity.
      * apply Hsr. right; reflexivity.
  - destruct op; try (destruct (is_lit b); reflexivity).
    + destruct (is_lit b); apply unlin_ladd.
    + destruct (is_lit b); apply unlin_lsub.
    + destruct (is_lit b); apply Hsll.
    + destruct (is_lit b); apply Hsr; left; reflexivity.
    + destruct (is_lit b); apply Hsr; right; reflexivity.
Qed.

Lemma end_hi_sound : forall segs E M kn b k n lo1 hi1 h1 e,
  know_ok segs E M kn -> base_range kn b = Some (lo1, hi1) -> xhi kn n = Some h1 ->
  end_hi kn b k n lo1 hi1 h1 = Some e ->
  (estart E (SA b k) + elenZ E n <= e)%Z.
Proof.
  intros segs E M kn b k n lo1 hi1 h1 e Hkn Hb Hx H. unfold end_hi in H.
  assert (GEN : (if (if Z.leb 0 (lo1 + k) then Z.ltb (hi1 + k + h1) two64 else false)
                 then match find_range (facts_of kn) (mkAlu ALU_ADD (mkAlu ALU_ADD b (ELit k)) n) with
                      | Some (_, ehi) => Some ehi
                      | None => None
                      end
                 else None) = Some e -> (estart E (SA b k) + elenZ E n <= e)%Z).
  2: { destruct n; [discriminate | apply GEN; exact H ..]. }
  clear H. intros H.
  destruct (Z.leb_spec 0 (lo1 + k)) as [Hlo|Hlo]; [|discriminate].
  destruct (Z.ltb_spec (hi1 + k + h1) two64) as [Hhi|Hhi]; [|discriminate].
  destruct (find_range (facts_of kn) (mkAlu ALU_ADD (mkAlu ALU_ADD b (ELit k)) n)) as [[elo ehi]|] eqn:Hf; [|discriminate].
  injection H as <-.
  pose proof (find_range_sound segs E M (facts_of kn) _ elo ehi (facts_of_ok segs E M kn Hkn) Hf) as [_ B].
  rewrite !mkAlu_denot in B. cbn [alu64 alu edenot] in B. rewrite !bv_add_unsigned, u_lit64 in B.
  pose proof (base_range_sound segs E M kn b lo1 hi1 Hkn Hb) as [A1 B1].
  pose proof (xhi_sound segs E M kn n h1 Hkn Hx) as Xn.
  pose proof (u64_range (edenot E b)) as Rb. pose proof (u64_range (edenot E n)) as Rn.
  unfold estart, elenZ. cbn [a_base a_off]. unfold bv_wrap in B. change (bv_modulus 64) with two64 in B. unfold two64 in *.
  rewrite (Zplus_mod_idemp_r k (bv_unsigned (edenot E b)) (2 ^ 64)) in B.
  rewrite (Z.mod_small (bv_unsigned (edenot E b) + k) (2 ^ 64)) in B by lia.
  rewrite Z.mod_small in B by lia. lia.
Qed.

Lemma ranges_apart_x_sound : forall segs E M kn b1 k1 n1 b2 k2 n2,
  know_ok segs E M kn -> ranges_apart_x kn b1 k1 n1 b2 k2 n2 = true ->
  ((estart E (SA b1 k1) + elenZ E n1 <= estart E (SA b2 k2))%Z
   \/ (estart E (SA b2 k2) + elenZ E n2 <= estart E (SA b1 k1))%Z).
Proof.
  intros segs E M kn b1 k1 n1 b2 k2 n2 Hkn H. unfold ranges_apart_x in H.
  assert (LIT : forall z1 z2, n1 = ELit z1 -> n2 = ELit z2 ->
            ranges_apart kn b1 k1 (zlit64 z1) b2 k2 (zlit64 z2) = true ->
            ((estart E (SA b1 k1) + elenZ E n1 <= estart E (SA b2 k2))%Z
             \/ (estart E (SA b2 k2) + elenZ E n2 <= estart E (SA b1 k1))%Z)).
  { intros z1 z2 -> -> HL. pose proof (ranges_apart_sound segs E M kn b1 k1 _ b2 k2 _ Hkn HL) as A.
    rewrite !zlit64_eq in A. unfold elenZ. cbn [edenot]. rewrite !u_lit64. exact A. }
  assert (GEN :
    (if match base_range kn b1, base_range kn b2, xhi kn n1, xhi kn n2 with
        | Some (lo1, hi1), Some (lo2, hi2), Some h1, Some h2 =>
            if (Z.leb (hi1 + k1 + h1) (lo2 + k2) || Z.leb (hi2 + k2 + h2) (lo1 + k1))%bool then true
            else
            if match end_hi kn b1 k1 n1 lo1 hi1 h1 with Some e1 => Z.leb e1 (lo2 + k2) | None => false end then true
            else match end_hi kn b2 k2 n2 lo2 hi2 h2 with Some e2 => Z.leb e2 (lo1 + k1) | None => false end
        | _, _, _, _ => false
        end then true
     else if kdisj_apart_x kn kn b1 k1 n1 b2 k2 n2 then true
     else if negb (shares_var b1 b2) then false
     else if lin_ge0 kn [(b2, k2)] [(b1, k1); (n1, 0%Z)] then true
     else lin_ge0 kn [(b1, k1)] [(b2, k2); (n2, 0%Z)]) = true ->
    ((estart E (SA b1 k1) + elenZ E n1 <= estart E (SA b2 k2))%Z
     \/ (estart E (SA b2 k2) + elenZ E n2 <= estart E (SA b1 k1))%Z)).
  2:{ destruct n1; [destruct n2; [eapply LIT; [reflexivity | reflexivity | exact H] | ..] |..]; apply GEN; exact H. }
  clear H. intros H.
  lazymatch type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc1 end.
  2: { lazymatch type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc2 end.
       { eapply kdisj_apart_x_sound; eassumption. }
       destruct (negb (shares_var b1 b2)); [discriminate|].
       lazymatch type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc3 end.
       { pose proof (lin_ge0_sound segs E M kn _ _ Hkn Hc3) as A. cbn [xt_den] in A.
         unfold estart, elenZ. cbn [a_base a_off]. lia. }
       pose proof (lin_ge0_sound segs E M kn _ _ Hkn H) as A. cbn [xt_den] in A.
       unfold estart, elenZ. cbn [a_base a_off]. lia. }
  clear H. rename Hc1 into H.
  - destruct (base_range kn b1) as [[lo1 hi1]|] eqn:H1; [|discriminate].
    destruct (base_range kn b2) as [[lo2 hi2]|] eqn:H2; [|discriminate].
    destruct (xhi kn n1) as [h1|] eqn:X1; [|discriminate].
    destruct (xhi kn n2) as [h2|] eqn:X2; [|discriminate].
    pose proof (base_range_sound segs E M kn b1 lo1 hi1 Hkn H1) as [A1 B1].
    pose proof (base_range_sound segs E M kn b2 lo2 hi2 Hkn H2) as [A2 B2].
    pose proof (xhi_sound segs E M kn n1 h1 Hkn X1). pose proof (xhi_sound segs E M kn n2 h2 Hkn X2).
    lazymatch type of H with (if ?c then _ else _) = _ => destruct c eqn:Hnum end.
    { unfold estart, elenZ. cbn [a_base a_off]. apply orb_prop in Hnum as [Hn|Hn]; apply Z.leb_le in Hn; lia. }

    lazymatch type of H with (if ?c then _ else _) = _ => destruct c eqn:He1 end.
    { destruct (end_hi kn b1 k1 n1 lo1 hi1 h1) as [e1|] eqn:E1; [|discriminate]. apply Z.leb_le in He1.
      pose proof (end_hi_sound segs E M kn b1 k1 n1 lo1 hi1 h1 e1 Hkn H1 X1 E1) as HE. left.
      unfold estart, elenZ in *. cbn [a_base a_off] in *. lia. }
    destruct (end_hi kn b2 k2 n2 lo2 hi2 h2) as [e2|] eqn:E2; [|discriminate]. apply Z.leb_le in H.
    pose proof (end_hi_sound segs E M kn b2 k2 n2 lo2 hi2 h2 e2 Hkn H2 X2 E2) as HE. right.
    unfold estart, elenZ in *. cbn [a_base a_off] in *. lia.
Qed.

Lemma mkAluw_denot : forall E op a b,
  edenot E (mkAluw op a b) = sext 64 (alu32 op (low32 (edenot E a)) (low32 (edenot E b))).
Proof.
  intros E op a b. unfold mkAluw.
  assert (Hsh : (op = ALU_SLL \/ op = ALU_SRL \/ op = ALU_SRA) ->
     edenot E (match is_lit b with
               | Some _ => EAluw op a b
               | None => match shamt_of b 5 with
                         | Some s => match is_lit a with
                                     | Some x => ELit (zaluw_l op x s)
                                     | None => EAluw op a (ELit s)
                                     end
                         | None => EAluw op a b
                         end
               end) = sext 64 (alu32 op (low32 (edenot E a)) (low32 (edenot E b)))).
  { intros Hop. destruct (is_lit b); [reflexivity|]. destruct (shamt_of b 5) as [s|] eqn:Hs; [|reflexivity].
    destruct (shamt_of_sound E b 5 s ltac:(lia) Hs) as [Hm Hr]. change (2 ^ 5)%Z with 32%Z in Hm, Hr.
    assert (Heq : forall x : word, (sext 64 (alu32 op (low32 x) (low32 (Z_to_bv 64 s))) : word)
                                   = sext 64 (alu32 op (low32 x) (low32 (edenot E b)))).
    { intros x. apply w_shift_amt; [exact Hop|]. rewrite (u_lit_mod s 32) by lia. symmetry. exact Hm. }
    destruct (is_lit a) as [x|] eqn:Ha;
      [ apply is_lit_some in Ha; subst a; cbn [edenot]; rewrite zaluw_l_eq; unfold zaluw; rewrite Z_to_bv_bv_unsigned; apply Heq
      | cbn [edenot]; apply Heq ]. }
  destruct (is_lit a) as [x|] eqn:Ha.
  - destruct (is_lit b) as [y|] eqn:Hb.
    + apply is_lit_some in Ha. apply is_lit_some in Hb. subst. cbn [edenot]. rewrite zaluw_l_eq. unfold zaluw.
      apply Z_to_bv_bv_unsigned.
    + destruct op; try reflexivity; apply Hsh; tauto.
  - destruct (is_lit b); (destruct op; try reflexivity; apply Hsh; tauto).
Qed.

Lemma mkMd_denot : forall E op a b,
  edenot E (mkMd op a b) = mul_div op (edenot E a) (edenot E b).
Proof.
  intros E op a b. unfold mkMd.
  destruct (is_lit a) as [x|] eqn:Ha; [apply is_lit_some in Ha; subst a|];
    (destruct (is_lit b) as [y|] eqn:Hb; [apply is_lit_some in Hb; subst b|]).
  - cbn [edenot]. rewrite zmd_l_eq. unfold zmd. apply Z_to_bv_bv_unsigned.
  - destruct op; try reflexivity. cbn [edenot]. apply unlin_lmul_l.
  - destruct op; try reflexivity. cbn [edenot]. apply unlin_lmul_r.
  - reflexivity.
Qed.

Lemma mkMdw_denot : forall E op a b,
  edenot E (mkMdw op a b) = sext 64 (mul_div op (low32 (edenot E a)) (low32 (edenot E b))).
Proof.
  intros E op a b. unfold mkMdw.
  destruct (is_lit a) as [x|] eqn:Ha; [|reflexivity].
  destruct (is_lit b) as [y|] eqn:Hb; [|reflexivity].
  apply is_lit_some in Ha. apply is_lit_some in Hb. subst. cbn [edenot]. unfold zmdw.
  apply Z_to_bv_bv_unsigned.
Qed.

Lemma mkSrl_denot : forall segs E M kn a sh (y : word),
  know_ok segs E M kn -> (bv_unsigned y mod 64 = sh)%Z ->
  edenot E (mkSrl kn a sh) = alu64 ALU_SRL (edenot E a) y.
Proof.
  intros segs E M kn a sh y Hkn Hy. unfold mkSrl.
  pose proof (Z.mod_pos_bound (bv_unsigned y) 64 ltac:(lia)) as Hsr. rewrite Hy in Hsr.
  assert (Hlit : edenot E (mkAlu ALU_SRL a (ELit sh)) = alu64 ALU_SRL (edenot E a) y).
  { rewrite mkAlu_denot. cbn [edenot]. apply alu_srl_amt. rewrite (u_lit_mod sh 64) by lia. symmetry; exact Hy. }
  match goal with |- edenot E (if ?c then _ else _) = _ => destruct c eqn:Hc end.
  2: {
    destruct (if (negb (lin_trivial (lin_of a)) && lin_nowrap kn a)%bool then lsplit_divc (2 ^ sh) (snd (lin_of a)) else ([], []))
      as [dts rts] eqn:Hsp.
    destruct dts as [|d1 dts']; [exact Hlit|]. destruct rts as [|r1 rts']; [exact Hlit|].
    destruct (negb (lin_trivial (lin_of a)) && lin_nowrap kn a)%bool eqn:Hnw; [|discriminate].
    apply andb_prop in Hnw as [_ Hnw].
    destruct (if lin_nowrap_l kn (fst (lin_of a)) (r1 :: rts') then erange kn (unlin (fst (lin_of a), r1 :: rts')) else None)
      as [[lo hi]|] eqn:Her; [|exact Hlit].
    destruct (lin_nowrap_l kn (fst (lin_of a)) (r1 :: rts')) eqn:Hnr; [|discriminate].
    destruct (Z.eqb (lo / 2 ^ sh) (hi / 2 ^ sh)) eqn:Hq; [|exact Hlit]. apply Z.eqb_eq in Hq.
    assert (Hp : (0 < 2 ^ sh)%Z) by (apply Z.pow_pos_nonneg; lia).

    assert (SPLIT : forall m ts d r, lsplit_divc m ts = (d, r) ->
              coeffs_div m d = true /\ forall E0, tden E0 ts = (tden E0 d + tden E0 r)%Z).
    { intros m ts. induction ts as [|[k a0] rest IH]; intros d r H.
      - cbn in H. injection H as <- <-. split; [reflexivity | intros; cbn; lia].
      - cbn [lsplit_divc] in H. destruct (lsplit_divc m rest) as [d0 r0] eqn:Hs0.
        destruct (IH d0 r0 eq_refl) as [Hd Hsum].
        destruct (Z.eqb (k mod m) 0) eqn:Hk; injection H as <- <-.
        + split; [cbn [coeffs_div]; rewrite Hk, Hd; reflexivity|]. intros E0. cbn [tden]. rewrite Hsum. lia.
        + split; [exact Hd|]. intros E0. cbn [tden]. rewrite Hsum. lia. }
    destruct (SPLIT _ _ _ _ Hsp) as [Hdiv Hsum].
    pose proof (lin_nowrap_sound segs E M kn a Hkn Hnw) as Hval. rewrite (Hsum E) in Hval.
    set (c := fst (lin_of a)) in *.

    unfold lin_nowrap_l in Hnr.
    destruct (lin_range (erange kn) c (r1 :: rts')) as [[lo2 hi2]|] eqn:Hlr; [|discriminate].
    apply andb_prop in Hnr as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. unfold two64 in H2.
    pose proof (lin_range_sound E (erange kn) (fun a0 lo0 hi0 Ha => erange_sound segs E M kn a0 lo0 hi0 Hkn Ha) _ _ _ _ Hlr) as HR.
    assert (HuR : bv_unsigned (edenot E (unlin (c, r1 :: rts'))) = (c + tden E (r1 :: rts'))%Z).
    { pose proof (unlin_sound E (c, r1 :: rts')) as [q Hq']. unfold lden, uE in Hq'. cbn [fst snd] in Hq'.
      pose proof (u64_range (edenot E (unlin (c, r1 :: rts')))). nia. }
    pose proof (erange_sound segs E M kn _ lo hi Hkn Her) as HRr. rewrite HuR in HRr.
    rewrite (ldiv_terms_sound E (2 ^ sh) (d1 :: dts') Hp Hdiv) in Hval.
    set (A := tden E (ldiv_terms (2 ^ sh) (d1 :: dts'))) in *. set (T := tden E (r1 :: rts')) in *.

    pose proof (Z.div_le_mono lo (c + T) (2 ^ sh) Hp ltac:(lia)) as D1.
    pose proof (Z.div_le_mono (c + T) hi (2 ^ sh) Hp ltac:(lia)) as D2.
    rewrite alu_srl. unfold v_srl. rewrite Hy, Z.shiftr_div_pow2, Hval by lia.
    rewrite <- (Z_to_bv_bv_unsigned 64 (edenot E (unlin _))). apply eqm_Z_to_bv.
    eapply eqm_trans; [apply unlin_sound|]. unfold lden. cbn [fst snd]. fold A.

    Local Ltac Z.euclidean_division_equations_cleanup ::= stock_euclid_cleanup. Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= Z.to_euclidean_division_equations.
    replace (c + (2 ^ sh * A + T))%Z with (A * 2 ^ sh + (c + T))%Z by lia. rewrite Z.div_add_l by lia.
    exists 0%Z. lia.
    Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup. Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid. }
  apply andb_prop in Hc as [Hc Hnw].
  apply andb_prop in Hc as [Htriv Hdiv].
  assert (Hp : (0 < 2 ^ sh)%Z) by (apply Z.pow_pos_nonneg; lia).
  pose proof (lin_nowrap_sound segs E M kn a Hkn Hnw) as Hval.
  destruct (lin_of a) as [c ts] eqn:Hl. cbn [fst snd] in *.
  rewrite (ldiv_terms_sound E (2 ^ sh) ts Hp Hdiv) in Hval.
  rewrite alu_srl. unfold v_srl. rewrite Hy, Z.shiftr_div_pow2, Hval by lia.
  rewrite <- (Z_to_bv_bv_unsigned 64 (edenot E (unlin _))). apply eqm_Z_to_bv.
  eapply eqm_trans; [apply unlin_sound|]. unfold lden. cbn [fst snd].
  exists 0%Z.
  replace (c + 2 ^ sh * tden E (ldiv_terms (2 ^ sh) ts))%Z
    with (tden E (ldiv_terms (2 ^ sh) ts) * 2 ^ sh + c)%Z by lia.
  rewrite Z.div_add_l by lia. lia.
Qed.

Lemma and_highmask_srl : forall segs E M kn a j, know_ok segs E M kn -> (0 <= j)%Z -> (j < 64)%Z ->
  edenot E (mkMd M_MUL (ELit (2 ^ j)%Z) (mkSrl kn a j))
  = Z_to_bv 64 (bv_unsigned (edenot E a) - bv_unsigned (edenot E a) mod 2 ^ j).
Proof.
  intros segs E M kn a j Hkn Hj Hj64. rewrite mkMd_denot. cbn [edenot].
  rewrite (mkSrl_denot segs E M kn a j (Z_to_bv 64 j) Hkn) by (rewrite u_small by lia; apply Z.mod_small; lia).
  rewrite m_mul, alu_srl. unfold v_mul, v_srl.
  rewrite (u_small j) by lia. rewrite (Z.mod_small j 64) by lia.
  apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  pose proof (u64_range (edenot E a)) as Ha. set (x := bv_unsigned (edenot E a)) in *.
  assert (Hp : (0 < 2 ^ j)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp64 : (2 ^ j < 2 ^ 64)%Z) by (apply Z.pow_lt_mono_r; lia).
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.div_mod x (2 ^ j) ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound x (2 ^ j) Hp) as Hmb.
  assert (Hq : (0 <= x / 2 ^ j <= x)%Z) by (split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; nia]).
  rewrite (Z.mod_small (2 ^ j)) by lia. rewrite (Z.mod_small (x / 2 ^ j)) by lia.
  f_equal. lia.
Qed.

Lemma land_mod_pow2 : forall x y j, (0 <= j)%Z ->
  ((Z.land x y) mod 2 ^ j = Z.land (x mod 2 ^ j) (y mod 2 ^ j))%Z.
Proof.
  intros x y j Hj. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec.
  destruct (Z.lt_ge_cases i j) as [Hlt|Hge].
  - rewrite !Z.mod_pow2_bits_low by lia. apply Z.land_spec.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma lor_mod_pow2 : forall x y j, (0 <= j)%Z ->
  ((Z.lor x y) mod 2 ^ j = Z.lor (x mod 2 ^ j) (y mod 2 ^ j))%Z.
Proof.
  intros x y j Hj. apply Z.bits_inj'. intros i Hi. rewrite Z.lor_spec.
  destruct (Z.lt_ge_cases i j) as [Hlt|Hge].
  - rewrite !Z.mod_pow2_bits_low by lia. apply Z.lor_spec.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma lxor_mod_pow2 : forall x y j, (0 <= j)%Z ->
  ((Z.lxor x y) mod 2 ^ j = Z.lxor (x mod 2 ^ j) (y mod 2 ^ j))%Z.
Proof.
  intros x y j Hj. apply Z.bits_inj'. intros i Hi. rewrite Z.lxor_spec.
  destruct (Z.lt_ge_cases i j) as [Hlt|Hge].
  - rewrite !Z.mod_pow2_bits_low by lia. apply Z.lxor_spec.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma mod_pow2_mod_pow2 : forall x j k, (0 <= j <= k)%Z -> ((x mod 2 ^ k) mod 2 ^ j = x mod 2 ^ j)%Z.
Proof.
  intros x j k H. rewrite <- Znumtheory.Zmod_div_mod; try (apply Z.pow_pos_nonneg; lia).
  - reflexivity.
  - exists (2 ^ (k - j))%Z. rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma lowbits_sound : forall segs E M kn e j v,
  know_ok segs E M kn -> (0 <= j <= 64)%Z ->
  lowbits kn e j = Some v -> (bv_unsigned (edenot E e) mod 2 ^ j = v)%Z.
Proof.
  intros segs E M kn e j. intros v Hkn Hj. revert v.
  assert (Hp : (0 < 2 ^ j)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hdflt : forall e' v,
    (if Z.leb j (ealign kn e') then Some 0%Z else lin_lowbits_kn kn e' j) = Some v ->
    (bv_unsigned (edenot E e') mod 2 ^ j = v)%Z).
  { intros e' v H. destruct (Z.leb j (ealign kn e')) eqn:Hle.
    - injection H as <-. apply Z.leb_le in Hle.
      destruct (ealign_sound segs E M kn e' Hkn) as [Hr Hdv].
      apply Znumtheory.Zdivide_mod. eapply Z.divide_trans; [apply pow2_divide_le | exact Hdv]. lia.
    - exact (proj1 (lin_lowbits_kn_sound segs E M kn e' j v Hkn Hj H)). }
  assert (Hlit : forall c, ((bv_unsigned (edenot E (ELit c))) mod 2 ^ j = (c mod two64) mod 2 ^ j)%Z).
  { intros c. cbn [edenot]. rewrite u_lit64. reflexivity. }
  assert (M64 : forall x, ((x mod 2 ^ 64) mod 2 ^ j = x mod 2 ^ j)%Z) by (intros x; apply mod_pow2_mod_pow2; lia).
  induction e as [z|n|op a IHa b IHb|op a IHa b IHb|op a IHa b IHb|op a IHa b IHb|sx lo n a IHa|sx k i n];
    intros v H; cbn [lowbits] in H; try exact (Hdflt _ _ H).
  -   injection H as <-. apply Hlit.
  -
    destruct op; try exact (Hdflt _ _ H).
    +
      destruct (lowbits kn a j) as [x|] eqn:Ha; [|exact (Hdflt _ _ H)].
      destruct (lowbits kn b j) as [y|] eqn:Hb; [|exact (Hdflt _ _ H)].
      injection H as <-. cbn [edenot]. rewrite u_add64, M64.
      rewrite Z.add_mod by lia. rewrite (IHa x eq_refl), (IHb y eq_refl). reflexivity.
    +
      destruct (lowbits kn a j) as [x|] eqn:Ha; [|exact (Hdflt _ _ H)].
      destruct (lowbits kn b j) as [y|] eqn:Hb; [|exact (Hdflt _ _ H)].
      injection H as <-. cbn [edenot]. rewrite u_sub64, M64.
      rewrite Zminus_mod. rewrite (IHa x eq_refl), (IHb y eq_refl). reflexivity.
    +
      destruct b as [c| | | | | | |]; try exact (Hdflt _ _ H).
      destruct (lowbits kn a j) as [x|] eqn:Ha; [|exact (Hdflt _ _ H)].
      injection H as <-. cbn [edenot]. rewrite u_xor64, lxor_mod_pow2 by lia.
      rewrite (IHa x eq_refl). cbn [edenot] in Hlit. rewrite <- (Hlit c). cbn [edenot]. reflexivity.
    +
      destruct b as [c| | | | | | |]; try exact (Hdflt _ _ H).
      destruct (lowbits kn a j) as [x|] eqn:Ha; [|exact (Hdflt _ _ H)].
      injection H as <-. cbn [edenot]. rewrite u_or64, lor_mod_pow2 by lia.
      rewrite (IHa x eq_refl). rewrite <- (Hlit c). cbn [edenot]. reflexivity.
    +
      destruct b as [c| | | | | | |]; try exact (Hdflt _ _ H).
      destruct (Z.eqb ((c mod two64) mod 2 ^ j) 0) eqn:Hz.
      { injection H as <-. apply Z.eqb_eq in Hz. cbn [edenot]. rewrite u_and64, land_mod_pow2 by lia.
        rewrite u_lit64, Hz. apply Z.land_0_r. }
      destruct (lowbits kn a j) as [x|] eqn:Ha; [|exact (Hdflt _ _ H)].
      injection H as <-. cbn [edenot]. rewrite u_and64, land_mod_pow2 by lia.
      rewrite (IHa x eq_refl). rewrite <- (Hlit c). cbn [edenot]. reflexivity.
  -
    destruct op; try exact (Hdflt _ _ H).
    destruct a as [c| | | | | | |]; try exact (Hdflt _ _ H).
    destruct (Z.eqb ((c mod two64) mod 2 ^ j) 0) eqn:Hz.
    { injection H as <-. apply Z.eqb_eq in Hz. cbn [edenot].
      rewrite (eqm_mod_pow2 _ _ j Hj (u_mul_eqm _ _)). rewrite u_lit64.
      rewrite Z.mul_mod, Hz, Z.mul_0_l, Z.mod_0_l by lia. reflexivity. }
    destruct (lowbits kn b j) as [y|] eqn:Hb; [|exact (Hdflt _ _ H)].
    injection H as <-. cbn [edenot].
    rewrite (eqm_mod_pow2 _ _ j Hj (u_mul_eqm _ _)). rewrite u_lit64.
    rewrite Z.mul_mod, (IHb y eq_refl) by lia.
    unfold two64. rewrite M64. apply Z.mul_mod_idemp_l. lia.
Qed.

Lemma lsplit_div_sound : forall kn m ts dts rts,
  lsplit_div kn m ts = (dts, rts) ->
  coeffs_divk kn m dts = true /\ forall E, tden E ts = (tden E dts + tden E rts)%Z.
Proof.
  intros kn m ts. induction ts as [|[k a] rest IH]; intros dts rts H.
  - cbn in H. injection H as <- <-. split; [reflexivity | intros; cbn; lia].
  - cbn [lsplit_div] in H. destruct (lsplit_div kn m rest) as [d r] eqn:Hs.
    destruct (IH d r eq_refl) as [Hd Hsum].
    destruct (Z.eqb (k mod m) 0 || Z.eqb ((k * 2 ^ ealign kn a) mod m) 0)%bool eqn:Hc; injection H as <- <-.
    + split; [cbn [coeffs_divk]; rewrite Hc, Hd; reflexivity|]. intros E. cbn [tden]. rewrite Hsum. lia.
    + split; [exact Hd|]. intros E. cbn [tden]. rewrite Hsum. lia.
Qed.

Lemma split_mod_core : forall (ua ur SA : Z) j,
  (0 <= j <= 64)%Z -> (SA mod 2 ^ j = 0)%Z -> eqm ua (SA + ur) ->
  (ua mod 2 ^ j = ur mod 2 ^ j)%Z.
Proof.
  intros ua ur SA j Hj HSA Heq.
  rewrite (eqm_mod_pow2 _ _ j Hj Heq). rewrite Z.add_mod, HSA, Z.add_0_l, Z.mod_mod by lia. reflexivity.
Qed.

Lemma and_high_split_denot : forall segs E base kn bk j c dts rts (a : expr),
  know_ok segs E base kn -> (0 <= j)%Z -> (j < 64)%Z ->
  edenot E bk = Z_to_bv 64 (- 2 ^ j) ->
  coeffs_divk kn (2 ^ j) dts = true ->
  eqm (uE E a) (c + tden E dts + tden E rts) ->
  edenot E (and_high_split kn bk j c dts rts) = alu64 ALU_AND (edenot E a) (Z_to_bv 64 (- 2 ^ j)).
Proof.
  intros segs E base kn bk j c dts rts a Hkn Hj0 Hj64 Hbk Hdiv Ha. unfold and_high_split.
  rewrite and_highmask_val by lia.
  set (m := (2 ^ j)%Z).
  assert (Hp : (0 < m)%Z) by (subst m; apply Z.pow_pos_nonneg; lia).
  set (cA := (c - c mod m)%Z). set (r := unlin ((c mod m)%Z, rts)).
  set (SA := (cA + tden E dts)%Z).
  assert (HSA : (SA mod m = 0)%Z).
  { subst SA cA m. rewrite Z.add_mod, (coeffs_divk_sound segs E base kn _ dts Hkn Hp Hdiv), Z.add_0_r, Z.mod_mod by lia.
    rewrite Zminus_mod_idemp_r. rewrite Z.sub_diag. reflexivity. }
  assert (Hr : eqm (uE E r) (c mod m + tden E rts)%Z).
  { subst r. eapply eqm_trans; [apply unlin_sound|]. unfold lden. cbn [fst snd]. apply eqm_refl. }
  assert (Har : eqm (uE E a) (SA + uE E r)).
  { eapply eqm_trans; [exact Ha|]. apply eqm_sym in Hr.
    eapply eqm_trans; [|apply eqm_add; [apply eqm_refl | exact Hr]]. exists 0%Z. subst SA cA.
    pose proof (Z.div_mod c m ltac:(lia)). lia. }
  pose proof (split_mod_core (uE E a) (uE E r) SA j ltac:(lia) HSA Har) as Hmod. fold m in Hmod.
  unfold uE in *.

  assert (GOAL : forall res, eqm (bv_unsigned (edenot E res)) (SA + (bv_unsigned (edenot E r) - bv_unsigned (edenot E r) mod m))%Z ->
                 edenot E res = Z_to_bv 64 (bv_unsigned (edenot E a) - bv_unsigned (edenot E a) mod m)).
  { intros res Hres. rewrite <- (Z_to_bv_bv_unsigned 64 (edenot E res)). apply eqm_Z_to_bv.
    eapply eqm_trans; [exact Hres|]. rewrite Hmod. destruct Har as [q Hq]. exists (-q)%Z.
    Local Ltac Z.euclidean_division_equations_cleanup ::= stock_euclid_cleanup. Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= Z.to_euclidean_division_equations. lia. Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup. Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid. }
  assert (RES : edenot E (mkAlu ALU_ADD (unlin (cA, dts)) (mkAlu ALU_AND r bk))
                = Z_to_bv 64 (bv_unsigned (edenot E a) - bv_unsigned (edenot E a) mod m)).
  { apply GOAL. rewrite mkAlu_denot. eapply eqm_trans; [apply u_add_eqm|]. apply eqm_add.
    - eapply eqm_trans; [apply unlin_sound|]. unfold lden; cbn [fst snd]. apply eqm_refl.
    - rewrite mkAlu_denot, Hbk, and_highmask_val by lia. fold m. apply eqm_u_lit. }
  destruct (erange kn r) as [[lo hi]|] eqn:Her; [|exact RES].
  destruct (Z.eqb (lo / m) (hi / m)) eqn:Hq; [|exact RES].
  apply Z.eqb_eq in Hq. apply GOAL.
  pose proof (erange_sound segs E base kn r lo hi Hkn Her) as [Hlo Hhi].
  eapply eqm_trans; [apply unlin_sound|]. unfold lden; cbn [fst snd].
  set (x := bv_unsigned (edenot E r)) in *.
  pose proof (Z.div_mod x m ltac:(lia)) as Dx.
  assert (Hqa : (lo / m <= x / m)%Z) by (apply Z.div_le_mono; first [assumption | lia]).
  assert (Hqh : (x / m <= hi / m)%Z) by (apply Z.div_le_mono; first [assumption | lia]).
  assert (Ex : (x / m = lo / m)%Z) by (rewrite <- Hq in Hqh; exact (Z.le_antisymm _ _ Hqh Hqa)).
  exists 0%Z. subst SA. rewrite <- Ex.

  Local Ltac Z.euclidean_division_equations_cleanup ::= stock_euclid_cleanup. Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= Z.to_euclidean_division_equations. lia. Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup. Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Qed.

Lemma and_low_split_denot : forall segs E base kn bk j c dts rts (a : expr),
  know_ok segs E base kn -> (0 <= j)%Z -> (j < 64)%Z ->
  edenot E bk = Z_to_bv 64 (2 ^ j - 1) ->
  coeffs_divk kn (2 ^ j) dts = true ->
  eqm (uE E a) (c + tden E dts + tden E rts) ->
  edenot E (and_low_split kn bk j c rts) = alu64 ALU_AND (edenot E a) (Z_to_bv 64 (2 ^ j - 1)).
Proof.
  intros segs E base kn bk j c dts rts a Hkn Hj0 Hj64 Hbk Hdiv Ha. unfold and_low_split.
  rewrite and_lowmask_val by lia.
  set (m := (2 ^ j)%Z).
  assert (Hp : (0 < m)%Z) by (subst m; apply Z.pow_pos_nonneg; lia).
  set (r := unlin ((c mod m)%Z, rts)).
  set (SA := (c - c mod m + tden E dts)%Z).
  assert (HSA : (SA mod m = 0)%Z).
  { subst SA m. rewrite Z.add_mod, (coeffs_divk_sound segs E base kn _ dts Hkn Hp Hdiv), Z.add_0_r, Z.mod_mod by lia.
    rewrite Zminus_mod_idemp_r. rewrite Z.sub_diag. reflexivity. }
  assert (Hr : eqm (uE E r) (c mod m + tden E rts)%Z).
  { subst r. eapply eqm_trans; [apply unlin_sound|]. unfold lden. cbn [fst snd]. apply eqm_refl. }
  assert (Har : eqm (uE E a) (SA + uE E r)).
  { eapply eqm_trans; [exact Ha|]. apply eqm_sym in Hr.
    eapply eqm_trans; [|apply eqm_add; [apply eqm_refl | exact Hr]]. exists 0%Z. subst SA.
    pose proof (Z.div_mod c m ltac:(lia)). lia. }
  pose proof (split_mod_core (uE E a) (uE E r) SA j ltac:(lia) HSA Har) as Hmod. fold m in Hmod.
  unfold uE in *. rewrite Hmod.
  assert (RES : edenot E (mkAlu ALU_AND r bk) = Z_to_bv 64 (bv_unsigned (edenot E r) mod m)).
  { rewrite mkAlu_denot, Hbk, and_lowmask_val by lia. reflexivity. }
  destruct (erange kn r) as [[lo hi]|] eqn:Her; [|exact RES].
  destruct (Z.eqb (lo / m) (hi / m)) eqn:Hq; [|exact RES].
  apply Z.eqb_eq in Hq.
  pose proof (erange_sound segs E base kn r lo hi Hkn Her) as [Hlo Hhi].
  rewrite <- (Z_to_bv_bv_unsigned 64 (edenot E (unlin _))). apply eqm_Z_to_bv.
  eapply eqm_trans; [apply unlin_sound|]. unfold lden; cbn [fst snd].
  set (x := bv_unsigned (edenot E r)) in *.
  pose proof (Z.div_mod x m ltac:(lia)) as Dx.
  assert (Hqa : (lo / m <= x / m)%Z) by (apply Z.div_le_mono; first [assumption | lia]).
  assert (Hqh : (x / m <= hi / m)%Z) by (apply Z.div_le_mono; first [assumption | lia]).
  assert (Ex : (x / m = lo / m)%Z) by (rewrite <- Hq in Hqh; exact (Z.le_antisymm _ _ Hqh Hqa)).
  apply eqm_sym in Hr. destruct Hr as [q Hq']. exists q. rewrite <- Ex. unfold uE in Hq'. fold x in Hq'.

  Local Ltac Z.euclidean_division_equations_cleanup ::= stock_euclid_cleanup. Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= Z.to_euclidean_division_equations. lia. Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup. Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Qed.

Lemma mkAnd0_denot : forall segs E base kn a b,
  know_ok segs E base kn ->
  edenot E (mkAnd0 kn a b) = alu64 ALU_AND (edenot E a) (edenot E b).
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#1hKp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3p'4g00;fS10g01^gO1g01_fS11g01@lS12g00_dS13g004DS14Q!s%1g004iS15O1O1S16O1S17O1!s4%8O1S19O1S1:g01a@S1;Q12Q13Q!sJ'pB1000Q!tK$ab!tK$c`S1<Q1<g01e;f5f4f3f2O4!s8$0DYS1=Q!su$i\S1>f6Q!sS$f0g00CYS1?!sN$29]S1@g023cS1Ag00iBS1Bg00i_S1Cg00N<S1Df0Q1CO2S1EO2S1Fg003IS1Gg003fS1H!uV$!uN&Ig02<7S1JQ1FO1S1KO2S1LO2g00hES1MQ1KQ1HQ!uh%NO2O2Q!tY'7bS1OQ1Kg04BRS1Pf5f4O2S1QO2f4!sL%Q1@g054VS1Rg01nPS1Sg0200S1Tf4!tO%UO1S1Vg05OPS1Wf5Q1Lg023FS1Xg000OS1Y!vd%f]S1ZQ1YQ1<O2S1[O1S1\Q!so&3S1]O3O2g0582S1^g01i<S1_!sV$\Q1Bg022iS1`!s7'!s]+aQ1DQ1aQ1L!uS%]O4O1Q1Z!sL$\!u:$?!s5+O2S1bQ1UQ1_!s7%g00:ZS1cQ!t^%d!sf$g05e`S1e!uC$Q1]O3n010!s#$20!y+%Q1[Q1<f1g05g?S1fg03eYS1gg02Z`S1hQ1GQ1IQ1JQ1BQ1CQ1Df2!xB&iO2S1jO1S1kO2S1lO1g05N6S1mf7f6Q1kO3O3!t1,2Q1fQ1gQ!sz84!sz$O2O1S1nO2O1Q1mf9f8Q1nO3O3S1og05a1S1pf;f7!sa06!t]&q!sd%rQ!vz/:!vz%s!y%$6i203rtsi212p0i222l1n10112!v0&20121122i233dtsi241pi252l0!sM%3!sM&1124125i261xn200112600!sc%3120!w+-101!w:01!zN+Q!|E$R_S1tQ1E!{B$5O1O2S1u!v?-uO1S1vO2S1wO2Q1MQ1vQ!{e/Q1O!s9$QO2Q1hg00:<S1xO1Q1;!za%g05hXS1yf5f4Q1vO3Q1hf0O!tV+Ug051VS1zg03XWS1{f4f!vR$|!si/j4S1}!si5!z[/!y|$w!y|$!yn-Q1zQ1{f6f!x4$~!x}0!s@$8f5O3g05d>S20!xK+tQ1q!v1,O1Q1sf4O5!wt:71l!s@%7!s@,4125!wb00127120i281v!sT%6000210128!wk3!sFC!x3-@!w[$xQ1EO2!wS$t!u7$EO1!xA-21!w{+VO2!vw+Q!vr&21!vr$g00fiS22f0Q1Df1!{y+Q1|!t_40Q1|!~'1!z3<101Q1|Q1~!s%-!wA$7f4O3S23Q23i291bi2:1ki2;1ni2<2opi2=2a0i2>2b0i2?2sxi2@2loi2A1ei2B1in0112900081112:1012;3012<12=12>!s1D4012?12@12;12A!s4&:12B12;O2g02^mS24Q1{Q1>!yZ$2!s/%0O2O3O3f1Q1Yg04NJf8f7f6f5f4f2O6g00MaS25Q25g007ZS26!wi$QO2Q26Q1Q!wT&g04P1S27!|~'QO2g00d>S28Q19Q1>!vA$2!s$%Q!sv$Q!sq&Pf6f5O2S29!sz%29!xP'!su+!sA%!sp'8f5!sn&1=Q1:Q1>f9!~j/Q1jQ1l!~B&k!~B5kQ1Pf7f6O2S2:O2f6!sc-RQ1SQ1Tf6O1O1S2;O1S2<Q1Wf7Q1lQ1X!#5f+6O1O3S2=O!vi$^Q!#:7,!#66/!sN&>Q1DQ2>!tg$O2Q2=!#:27bQ2;!#:#'Q1d!sN$Q1e!tM%2=!#9m=Q1o!#8p>r!#8Y&;f:Q1r!#9G$pf=Q1hf8O1!#8V/8!#8V$2?!sZ%!uC-<!uC%@!#8S$!#3J7!#8-7!#8%^!~f$i!~a/A!#7|+2AO1S2BO2S2C!x`%2B!x`42BQ2:O2!v+$!#7w-Q1yf7f6Q2B!#7r22;!#6l&Q1hf2!ul%D!#3t/!s_4!#7h07Q2C!ww$!#7h48Q1h!#@9$!#7j4:Q1h!yI%Q20!wd1tQ2?!#7o/2@!#7o;!#7jK!#7evi!#7e/i!#7e0E!~;+<!#7e1!vo$E!vo$Q!#7`&3!#7`+2D!#7`52D!#7`LO2Q!#5W'9f6!#5W$9!xN'!#5\$0!#4F/8f7O2S2F!#4F%F!#4F31Pf9f8!s:%!#4L&;!s7%O2Q1Df5!u6$!uZ$!|n&f0!|c%Yg002ES2Gf!ss+NO2S2Hg009=S2I!s[/Q1Df7!}K&JO2O1S2K!#5U%Yf0Q2KO3S2LeQ2Lg00P4S2M!}z&!uB%f8O2S2N!uO'!sm$O!s4'Df:!w'&!#LN$!s+%g006KS2P!u\&>f=O2O2g00F>S2Q!s_$IO2S2R!vL,?f>!v$%!sE%!v?'@f?O2S2S!t03!s_'!sm$Tg00PeS2Ug00QAS2V!sc&Af@O2S2Wf1O3pB0000i2C2HapB012CQ2TQ2U!so'!#8x$W!t60!sK$P!v|,XQ!u$,N!tz+2HO2S2Y!s\%S2Z!s/'[!t/'!t]%N!tT,!tN%S2\!tQ0!sn%]!tL/S2^g04PQS2_!v1,BfAO2O2S2`!yM,D!s:%f8O3g02TYS2a!xp$Y!xT%!sO,EfBO2S2b!wT$5NS2c!t#,C!sB%dO2S2e!#=q$i2D1z!t}$DO2Q!s{;Ff!y'$fO2S2gQ!sy/D!s@%hO2S2i!sy%!st%Q2Yf0!sq6HfE!xu%!sk-F!s:%!se%S2jg00QeS2kfB!z9$g00RFS2l!sq&1CQ1xO3O1S2m!{J&CQ1t!sx$Cg002lS2nfC!zt&Q1D!s2&S2o!tm%!yu%G!s=$Q2Ig012VS2pg013<O2S2q!zb'CO2eS2rO3!~U,2o!y,%2o!t-&g00ToS2sg00UKS2tfD!t;&ueQ2uf0!xm$Tf:f0f1O2i2E1!z\%ES2v!y4$]!xx$ES2wf;Q2IQ2pg05?G!{c'O2S2xQ2ReS2yO1S2zQ2Zf3!s|&?!s|%!sw'{!sw$6!|n0Of!{@$|!{^&12Ef@Q!sq%}!uJ'|!}M5PfOO2S2~!|=,Q1cg00;:S30O1Q10Q30O1g00<FS31Q1Y!s3%dS32!s3'=BS33g00=fS34!s;'>QS35g00?0S36Q36g00?PS37g00@0S38!#5Q$@[S39!x[$xO2S3:g00A>S3;g00_AQ1YQ!sD&IO2S3<Q19O3S3=O4g00AeS3>O7S3?g00BEQ!tI&Q37O2S3@g00BgS3Af0f2Q2IQ1?g00D9S3BO2S3C!yg$?g00E3f0f2O2Q3BO3dg00E!#CG$xf1O3S3DO4S3Ei2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wit!s5$H!{z$i2I7__arith!s<$Ii2J6__sat3!s6$Ji2K!s6%2!s6$Ki2L2z!sR%Li2M!sB%1!s6$Mi2N!s6%0!s6$N!sL%Q2Yei2O2H!sh%Oi2P2H!sX%Pi2Q2H!sT%Qi2R1H!yS$R!s+$6f1f0O2n20!#;`&12!#<A%i2S4Hdiv!s_$S!t;-M!ts%!u1'T!t]%4!s6$Ti2U5heq_j!s5$U!|W0J!|W&JQ2HO2O2e!sB+f1O2S3FQ2Qf1!sC&S3Gg00mES3HQ12!#B/$2f1O1Q25!wy$2f2O1!u5$3!#3x'f3!x/$!s/$1O2O3S3I!{2'!sI'2f1!sI%!#4+%!ss&3O1!sA$!#34%S3JQ3I!sB&4O1!t$$!sB&g05kWf2!tJ%f0!v[0!s-%0i2V2b!}\%Vi2W2b1!s2$W!s+$;S3KQ!uM43J!}c$V!s+$W!s+$;S3Lf0Q19g00dhS3MQ19f9O2S3NQ!s3%3O2S3Og00b<S3P!|X$5l;S3Q!sP+R!#78'f0!#7:%!sa%!#N;$!#7b&!sc$Q!s^%!s{$S!#7p+!s<%:O2f0!sV21Df9!#;'$3T!t6/!sX%4!t-41Df3!sV$!t',1Df:!s9$!t',S3U!t^'TQ3U!}j$YQ3TO2Q1DQ3T!sU$g05R:S3V!tO$Q!#AT49!#7;$3WO2O1S3X!#AT'2Q3XO3S3YeQ3YQ2M!#@|%!zG&:O2Q!#AA-<!#AA5!#?#%2SO2!#>|+2W!#>|+`!sV3!#>s,2d!#>s2!#>p0e!#@;2XQ2[Q2\Q2^Q2_Q2iQ2gf:O3!#=P;GfD!#<]3E!s:%!#=D-!#>:-2j!#=X&!#<`&2HQ1xO3S3ZO1S3[!#=n7JfGO2S3\!t:2H!s=%]!t='Q2k!#;h%Q!#=T'E!#=T'Q2nfE!#=O,!s2%S3^!#=O0E!sQ$!#=-/3^!w7%3^!se'2sQ2tfF!sh&_eQ3_!#<|%vQ2wQ!#<7-!#;~6QfPO2S3`O2S3a!#<%&Q!#;z'3`!#;z4RfQO2S3bO2S3c!#;},Q!#;x-Q!#;s%Q!#;n+YVS3d!#:F+5Q36!s%$7Q33!s=98!{i$=g00WgS3eQ3:O4Q3>O7O6Q3@Q3EpB212F!s+$G!s+$HQ3Zg00[AS3f!tg%f!#8S$IS3g!#7c$!#7o,L!#8%,!#9J&3[e!s0$O!s+$P!s+$Q!#93H!sR$!#9';!s+$T!s+$UO3O6!#3n&T!~>$W!#8P$3eQ3Sg05laS3hf3O1O6Q3RQ3hf9!s2$!#4z%O!~i$n=S3i!#4j%!sB,NO2Q!s=%9O2O6O!#:B$R!t=$:!#5]%8O2!s0&2O2S3jO3g01BdQ1>f@f=O2S3k!#9j$!}V&!t$%kO2S3l!z?&l!#:Q%!#WD&BQ1Cf4O2!y>%!#6M$mO2Q1Mf3!#K=$3n!#W4$2IQ1?f0O2S3o!td$?!sj05!sj+4O2S3p!sj%4!sj&q!#62$!s[$!sa47!sa+6O2S3rO2S3sQ1Mf6!sd&t!sd'!#^p&E!#Th$f!#Tp'Of7Q2dO2fB!#^M5BO1O1S3uO1S3vQ1WfC!t=&7O2S3w!#^W/BO1O3S3x!#^WB!sN&y!xt$yQ3w!vs$3x!#^W93u!#^W/3x!#^W$CQ3wQ3x!#^W?!#^I/!#;n$z!#^K$EfDf9!#pk@f;!#^x&GfFf;!#^w&IQ1hfDO1f=!uK0H!uK%{!#^_K0!#^_G0!#^_Af8!#YZ,3|!#4a&JQ3|O1S3}O2S3~!yf$Q3}!#^^33}!xh$!#^^7CfBQ3}!#^^23u!#]F%BQ1hf>!uk$40!#Zm/!s_4!#^^0CQ3~!w~$!#^^4DQ1hf@!#^^8FQ1h!yP&41Q20!wN+!#^a$f>!u~-42O1Q3{!#^c~!#^cZf8O!#^b+!#`p$!u,,3!wg'3vO2!vr443!#^a+f9!zZ$4!tp50Q40!#^YU2b!~z&!xC%2O3O3i2X2HcpB112Xf1!#4'56!#4''5O2S44!#4f$5!u<&S45Q3BO3g02mfS46Q3sQ3tf0!#=s$!st%3s!sI$!s4't!s4$O2!sG,!t:+8O2Q3w!#Nt%!sC'Mf7!#Zm$3BO3S47!#5<+F!#54+8Q2hO2fC!#545CO1O1S4!wM$WfD!uC&8O2S49!#51/C!z7%:!#51B!sN&;Q1DQ4;Q49!x=$4:!#51948!#51/4:!#51$DQ49Q4:!#51M:!#4Y&FfEf:!#5-A<O2S4<!sV%HfGf<!#51&JQ1hfEO1f>!uK0IO1O3!#5-~00!zH/f!x-&hf?!#eu,!x}2:O2Q3z!x}4:!x},Q!#Fr%!y`,!#@U$!sX,Y!#Oo/4=!s;&!#Py+!s[$!#PV$!yw%>!#D$%4>!sR&3f2O3S4?!#P?&2Jo!t4%f1!#P=8Y1mpB012Y!#P0%4@!tv&4=!|w$Y!#Ow%4Af0!ua&=O2S4BQ4<f!#Q|&YQ!s6$!uZ6M!uZ/2Q!u3%!uW'CQ2Q!sF&!sU+!uT/D!uT'DQ2Q!#Si$!uN'3M?!uN?!uI1E!uI'C!uI1Ff0f>Q1Nf3!tk%>!ws$g03K4S4G!ud&@!#lb$6Q1xf?O2Q3P!#CJ+AO2!~=$!~C'O!~C,AQ1PfMfLO2O2fL!~I6L!~I%H!~I%M!{q&AO2S4I!~I0L!}y%J!~IC!sN&K!~I$KQ4I!~I%J!~I;H!~I1J!~I%MQ4IQ4J!~INCO2S4L!}t%OfNfC!~LBEO2S4M!sV%QfPfEO3O3S4NQ1pfSQ1hfNO1fG!uQ0R!~O~!~O51>fOfL!#E}$!#Ql%9!#U?1fAO2O1S4O!zy&Yf@Q4OO3S4PeQ4P!sT'DfH!#O{$4Q!sO+BQ4QO3S4ReQ4RQ2MfI!#U]-I!#U]1K!#U]=|!#U]/~!#P4'!#PS%!#U]83b!#U]?!#P\+!#U]6PQ1IfGO2S4S!tH+fH!#QU0fIO2S4T!tQ1S4U!tT/fJ!#o#34V!#pR4fJO2S4W!t`1S4XQ!#o%-UfTO2S4YO!#uP,W!s:%ZO2fK!#WX=XfUO2S4[O2S4\!#VJ/V!s@%]O2S4^!#Wd:!st2YfV!#?L$_!sq0WfVO2S4`O2S4a!#nu/!sf%1BQ2H!uf&KO2S4bO2fL!#9Y$!t24[fXO2S4cO2S4d!t50Y!s@%eO2S4f!#oE%4gQ2kfU!#XR1V!#XR/V!#XR,!s2%S4h!#XR0V!#XR44hO2S4iQ2QQ4h!#XU0W!sk&jeQ4j!#XU+!#XD/fSO2S4kO2S4l!#X=&z!ye&S!ye2!x8$mO2S4n!#VL%!#Y@'wQ2}Q2Zf6!#nb%D!#nb/4o!#Yb5efdO2S4pO2S4q!#ne'E!#ne$4r!uU'p!#Yi4ff!vz$sO2S4t!zQ+-0!x{'Y!#me$FZS4uQ30g00HOS4vg00I;S4w!sD%]YS4x!s1%^B!s-&c!#H='yg00GfS4z!s@%1GS4{Q4{g001fS4|!#9#$}O2S4~O3Q!sM$Q4|O2S50O3g00IdS51O2!#[N&O3S52!#pM,VdS53!t%%JPS54Q1Yf2O2S55f1Q!s@$!#[x&f3Q!sE%4O2S56O4O4S57!#\6,JnS58!#\6U:g00KRS59g00L9S5:!t]%WBS5;Q5;!$Io%O2!#\R%S5<g00L\S5=Q36O1Q!tCVg016gS5>!tN$=Q!tA$!$K&'2S5?O3S5@Q3e!sA'5O2S5A!tP&Q!tHAg00XNS5B!v%WQ59!tA&!uo'2S5C!tF&g00Y2S5D!sh7f6O6O7S5E!tk+!t8@!uq,AO3S5F!ua$?!w$+GO8O8O8!#`[:i2Z4__x!#m]$Zi2[4__x!|q%[i2\4__x!#4~$\i2]4__x4!s4$]i2^4__p!s^%^!|62!~I&3O2S5H!#5^-f2O2f1!#3p,!z@%!#\;$5J!sQ03O2f4!#4V&!s+212Z!s+$[!s+$\!s+$!#{D$^f!$'v$PfgffO2S5KQ1NO2f[Q5Kf\!#3z%[O2S5LfKfNf^O8!v#$Ii2_7__sat7!#bC$_i2`!s7%69!s7$`!s+$Li2a!s=&!s_%ai2b!s7&7!s7$b!sN'c!s=&6!s7$ci2d!s7&5!s7$d!sN%!#8u5QO2S5MO2fRO3!#dXf!t8%c!tl-a!uH-_i2e!up&!#x#$ei2f6heq_k'!s6$!#z2$U!tw6@O2S5NO2fAO3g00oGS5O!sJ,4IO2S5!#qV$!#Gh&P!#Gh+BQ1PfNfMO2O2S5QfM!#Gk5MO1O1S5RO1S5SQ1WfN!tH&BO2S5T!#Gn/M!#5h$U!#GnB!sN&VQ1DQ5VQ5TO2O2Q5U!#Gn95R!#Gn/5U!#Gn$NQ5TQ5U!#GnMDO2S5W!#G>$PfOfDO3O3S5X!#Gq=FO2S5Y!sY%RfQfF!#S?&TQ1hfOO1fH!uQ0S!#Gn~!#Gn6PfM!#i]'0O2S5Z!#Zf$g2k'!z_$gQ3KQ!#yc%!sN%!y3&5TO2S5!}?$\!s?%g02IPS5]Q5TO1S5^O2S5_!#y6-Q!sU%`!yg'!#yo1Q5]Q4LO1S5aO!#yx9Q!s|%b!sh+!s=&!zn&LO2S5c!#z,7Q5[!#yV0!#z'&Q!t<$!sU5^!#z]$5d!t:,1DQ5c!#z125eQ!|B&DQ1t!s^$c!#`1&!si&fO2S5g!tM%5eg00ocS5h!sZ$!ti&O1!s-$g!sY$!v|$!sE+!$8z%!t,$!u<$5g!#L+&!sD,!sJ+O2!#Lw2CO2O1S5i!#LN,5iO3S5jeS5kQ5j!#Lz+J!#DH$5l!sR+DQ5lO3S5meS5nQ5mQ2M!#L`%S5o!#8O%KO2S5p!#M'/M!sI&q!#K'15r!#M1%3`O2S5s!#M4+3b!#CW4SfRO2S5tO2S5u!sp3v!$;w0PfTfSO2S5w!#L#35x!$=S55wO!$=S1S5y!#Mb5IO2S5z!#Mb+J!tu+4b!ta3{!#MX/L!tW5|!#MX5!zq$}!tY3~Q2_Q4aQ4_fMO3S60!#LC;ZfWO2S6!~3$!#K4,XfWO2O2S6!#}q1S6!#N+,4g!{&&64!#8j5MO2S65O2!{<$]Q65O1Q5fO2!#Lh9]fZO!$#D2[!s:%!#L\%66Q2k!#KE&67!#L_+X!#L_/X!#L_,!s2%S68!#L_+S69Q2G!s@$Q2rO3S6:!#Le+68O2S6;Q2QQ6!$Em$O2S6<!#Lh%Y!st&=eS6>Q6=!#Lk:UO2S6?!#KC&S6@!#Lk+U!#Lk1VO2S6A!#^p'6B!#Lk9!#LZ45KO2S6C!t4,DQ!#LM'5K!{t5hfgO2S6EO2S6F!t?,G!wQ$!$#>1!#J:$1O2S6H!#J3&!#EZAFQ3eg00Z:S6IQ1Yg02f4!s?$AO2g00M>S6JQ!$;s+!#nA'6KQ3=O3O3!#H^&!#E}9!#Eu$!yN,!#DQ$0!yu'f0!yt+!#DL$f0!w$&]O2S6LO!#@h$I!#A#$!#A3,L!#AE,b!s8-!#Ac$!#C%64k!{:+4kO1S6M!tG&!#C0P1!#C0V!s+$!t6%!#Bs%O8!#6~%2HO2O8Q5dg019WQ5^!#9;,Q!#7O$!#7%$5oQ5rQ5sQ5vQ5xQ!#4e15zQ5{Q5|Q5~Q60Q!~M+64Q!$0|&66Q67Q69Q6:Q6<Q!{q1!{S%!{-?!zg%6GQ!$+[%!wTU!$+mh!w1U4O6Q5bQ3hQ5^O1O6Q5`!s3$[!$+e,5_!$+I&Q5^!$+a,5\!s>,[!$+b:Q5P!#B+&!yu$I!#nM$!#ha%5_!#hZ/Q!#Gp+CQ2|O2S6NfN!#Gj5NO1O1S6O!#hW$OQ4L!#G]/NO1O3S6P!#G]B!sN&QQ1DQ6QQ4!$t`$6P!#G]96O!#G]/6P!#G]$!tM$6P!#G]>4N!#G8=GO2S6R!#G8$SfRfG!#G8&UQ1hfPO1fI!u+0T!#G8~!#G86QfN!#h$15!wp$!$0V'6N!$0'1OfEQ3`!$/\2T!x8%f1!xW,!xB-Q!xB%S!xB%RQ5Y!xB0Q!wr%T!xBC!sN&U!xB$UQ5Y!xB%T!xB;S!xB1T!xB%!tM$6T!#LyMHO2S6V!x4%TfSfH!#mi;4!#MG%VfUfJ!xZ'XQ1hfSO1fL!uD0W!uD%W!x]~!x]4TfQO2S6X!}l,5Y!$$]+h3HlepB112h!$$^+OfDQ2~O2S6Y!#y-8O!#vR/6!#vR/6ZQ!#56&!sU,!#vR,6[!#IB%6[Q26!#vR044\!#vRK6\!te&6!#Y_$!#vR&6]f0fF!#m|%Q26!s2$O2g01D<S6^Q1:!v:,UfRO2S6_!v:,6R!#5$%6_g05nlQ6_fG!#K82HO2O1S6`!#Jd'GQ6`O3S6aeS6bQ6a!#K8+O!#Bp%c!sR+IQ6cO3S6deS6eQ6dQ2MfP!sL&f!#Bc%PO!#q:0R!#q:5S6g!#K2%4]O2S6h!#K2+4!$BN+6!s\4i!#Jv/4e!#I<36j!#I</4f!#I216k!#Je5NO2S6l!#Je+OO2S6m!#Dx/PO2S6n!t]3o!#Jr/Q!t\5p!t\05M!t\3q!#qB/\f[O2S6rO!#qB,^!s:%s!#]E$S6t!#K2;_f\O2S6uO2S6v!#I_/]!s@%w!$J$2S6x!st<`f]!#Hm$y!sq0^!#Cx$zO2S6{!st/S6|!v\&!zT$}!#KL7bf_O2S6~O2S70!s~0`!s@$71O2S7!#KX&73Q2kf\!yu%74!#KX+]!#KX/]!#KX,!s2%S75!#KX,76Q2G!s@$!#KX$77!#KX+75O2S78Q2QQ75!#KX&79!#KX%!$K$$S7:eS7;Q7:!#KX:ZO2S7<O2S7!$'{$ES7>!#K[+!sD$?!yd&5L!#3r'7@!#KTK1PflfkO2S7AO2S7B!#K]'7C!#K]+7A!#K]4mfl!uI%D!tE,!$'U$!#KZ1!#KP,!#nXXQ59Q!#le'S7F!#j{'7FO8S7G!#K@@S7HQ!#iN'0O2S7IQ3F!|:-ZS7Jf0fbfRO!$^%$!#K2Z!t1%XO2S7K!#Ff~!#Ff;Q!#6c$!#6=$6fQ6gQ6hQ6iQ6jQ!#4L16lQ6oQ6pQ6qQ6tQ!}d+6|Q2QfR!#k@$!|v$73Q74Q76Q77Q79Q!zl1!zK%!z,?!y]%!y0x5AQ3;!#QN&NO2S7L!y;+M!y;,MO8S7N!y;CO!y;$Qf0!sq&P!$ap$!s3%Q!yE1R!yE$S!yEcQfX!t-$!yB~!yB=g060R!#6=%6_O2S7SQ6Rg04Q6S7TQ6RQ5uQ7Sg0619S7UfGQ5t!yvj5Q6}Q26fRQ6z!#[l$!y~s!#Xg53!yH$5f!$Y2'O4S7V!z>c59!#wW,7W!#z2AQ!#4j,!#z897FQ7WO7!#xF>!zp%!s+$[S7!#JZ$YQ26!$&A$Q3F!#wI+2O2S7!sB$2f3!#A_2!{4%!s+$[S7Zf0Q1PfnfmO2S7[fbfKfR!#RI%!{H\5Q7KQ26fXQ1PfdfcO2S7\O2!{Y~!{Y?O3fIO5O3O5!uN&!$ov$!tB%h!#OK&Yg00a\S7]O3Q1TfPO1g02U3S7^Q2IQ7^!#I7&7^!#NF%!#Od$!#]x$\!s@,SO1!#O~0W!#Ot1f1O1!#Ol$UQ4!#ug+f1O3S7_!#Og>!sI%`Q1DQ7`Q4!#u]$7_!#Ob9!t8%!#Of/7_!#Of$!tG$7_!#OfG4b!#O6$WfVfK!#O\;65!sL%YfXfM!#O\&[Q1hfVO1fO!u9,7!#U3v!#OF'4Z!#Z',T!#O=+i2H!$4E$if1!ww3V!vC&!w$%f0O4S7aO3!#Tl,!sC'2f1O4S7bO1S7cO1S7dQ1WfXQ5}f1!w~%!#V4,!se53f2O4S7e!xm'YQ65f2O3!$_c6!s`15f4O4O1S7fO1S7gQ1Wf[!#DW%OO2S7hf4O3S7i!#W92^!#W9&!yh2f6Q1Df6Q6nO2O2f5!yX<!tQ,6!sL%S7j!yh/f5!yg%\Q6nf5!yf3S7k!#VQ=RO2S7l!yM%^f]fR!#VQ<m!sL%`f_fT!ys'bQ1hf]O1fVf<!yh`0!yh@6s!#Rk,n!yh,j4Hcd!#6J$j!$W`/!x$14f3O4S7m!xb'Z!us&NO2S7nf3O3O2S7o!#V8$46Q7gQ7i!$Wg07g!$Q8-7i!$Wg4RQ7jO1!$Q^/W!wY+!s=,!y%$_!xy37Q1Df7Q5M!xy$6O4O!us-u!#Xt,M!$S14!ub18f7O4S7pO1S7q!t^4_Q4kf8!t^'!$N2,Q1BQ70Q1DQ70Q4mO!%:?%!#dg,c!u&3;Q1Df;Q6?!u&$:!u&%!#}9'9!#T2%T!#WN2UO2O1S7r!#Vz'TQ7rO3S7seS7tQ7s!#WN+!#P1&u!sR+VQ7uO3S7veS7wQ7vQ2M!#P&'x!#<f%]O2S7y!#WQ/_!sI&z!#U?17{!%8K&PfcfbO2S7|O2S7}!#W]+7\!#yr+!#|G27~!#W]0s!#V#380!#W]0t!#V#181!#W]5[O2S8!$KJ+f\O2S83!#Y2&!#Pw+84!s/'5!#WV/^!tU56!#{J5^O2S87!t_38!#W`/ifhO2S89O2S8:!#UF+kfhO2O2S8;f_O3S8<!#Vm;lfiO2S8=O2S8>!#Up/j!s@%?O2S8@!#Wf18A!sw<mfj!tI%B!st0kfjO2S8CO2S8D!#Vf%8E!#Wi%8FQ2R!#W_7o!#SN%8GQ2cQ7!s`+HQ2kfi!yL%8I!#WH+j!#WH/j!#WH,!s2%S8J!#WH,8KQ2G!s@$!#WH$8L!#WH+8!$$b%8J!#WE&8M!#WE%k!sq&NeS8OQ8N!#WE:gO2S8PO2S8Q!#V5%8R!#WE+!sD$S!#^'/!x:$!$PQ'S8U!#WONyfxO2S8VO2S8W!#WO'8X!#WO+8V!#WO4zfyO2S8YO2S8Z!tH,[!$|CB!#W=C3;Q3<!#{DA!xd$!s1$IS8\!#Ep,!#GnOR!#VM~!#VM<!#5b$!#5<$7xQ7{Q7}Q7~Q80Q!#3<182Q85Q86Q88Q8<Q!|K+8F!xy&_O2S8]!{g%8HQ8IQ8KQ8LQ8MQ!yw1!yV%!y-?!x^%8[Q7HQ7Jf0fof_!#ZXgeO2S8^!w1~!w1=S8_O4Q4ng02NXS8`fcf`O2g02P?S8ag02Q]S8bfcQ1Tf`O1!sA$S<S8c!sO%O2Q5O!#FE%aO1Q7^Q8aQ8bfef0O2Q8cfefb!#Of$0127f0!#=C+<f;O4S8df:O6!s[&dQ8d!s\%dfa!t''1!$:F%f=g02M9S8efef<O2S8fO2S8g!~>&WO2S8!~C$i!#5B'f0Q1Df>!sH&XO2S8jO2S8k!#f_'8l!$<-+1tQ1Df=Q!sl%mQ1DQ8f!s4&nO2!s0$Q!sW,x!#6Q+!sc%8k!uj%jO2Q!t1,!sU&8m!sU/f0!sM=8l!#>C%8mO2!tS$m!tI%3V!tk$!#?:2XO2O1S8oO2S8p!un&WQ8oO3S8qeS8rQ8q!sZ&7zO2S8s!sK&!s6$3S8teS8uQ8tQ2Mf`!#6}%v!zX&`O2S8w!#?6/b!sI&x!#>O18y!#od&sO2S8zQ2RQ6G!sC'!$9`/Q89!#==4!$9a08:!#=32}!#>l5^O2S8~Q2RQ8]!#8</`O2S90!tp291!#>i/a!tR492!#>i5aO2S93!t\294Q2_Q7B!#<<+nfkO2O2S95fbO3S96!#=\+8!#Y0$DS97O2S98!#=v;pfm!sj%9!#=v+7[O2S9:!#nU/9;!%:<+!ts%bO2S9<!%P$&9=!#>/7rfo!t,%!#?s0p!s='?!#>@%9@Q2kfl!xV$!#>=+m!#>=/m!#>=,!s2%S9AO!$`r/m!$`r49!#l=%9A!se'!#>4$n!sh&BeQ9B!#>1:jO2S9!$9t'!#>'+!s>$D!xm0kO2S9E!#<a'9F!#>'N|f{O2S9GO2S9HO2S9I!t@&!#>''9G!#>'4}f|O2S9JO2S9K!tH,L!wN$!#nWs3;!#nW,9!#hB+!%<8V5AQ!%<30S9N!#a;B!yn$Q!#o?&9O!y:&1!z@$Q!%<S&!|A-!$;d+rO2S9PfM!#<$b!{g'8T!%B}$9QO1S9!#@?~!#@?<S9S!%=R$tQ8mQ1x!%Ha$[Q8mO1O6Q8ng05S<fffefdfcQ8hf<f`f2f3O9O6Q8ig05Thf=!#9f$Q9SO4O6Q1D!}q,e!~@%TO2S9U!#:2$9Vg062bQ8gQ9UfWQ8pQ8qQ8sQ8tQ8vQ8yQ8zQ8{Q8|Q!#6:18~Q91Q92Q94Q96Q!#4?'9;!#f?+!t=$WQ26fb!#nI$9XO2f0Q2k!#Id%!~w,k!~w0k!~w-!#IC%9Y!~w1k!sQ$q!~w0YO2S9Z!~z$Y!~z1!#46$!%\9'8!$kW/9[!}w,!#IT%12Ef9Q2xO1S9\!uD&!vN$!#8p0iO2S9^O2S9_!th%!%\E'=!t01`Q2wf>!sw&a!$m2-B!sO1b!tY-ZO2S9!%2u$EfC!sc&d!sD'Y!#3E4{fzO2S9eO2S9!$'f'S9g!#3EX!#l]-!sH:M!#m#E!#nCE!#uP+9hO7S9iO8O8S9jQ3@Q!%\U%3CQ3DO4S9k!|;$!#3T97IQ7QQ25Q!#mM%!z4&l!#=Z0!#u_%9mf0fpf`faO!%[}$!#3LY!s+$!#32/!~xsf0O5!%IK'9VQ8m!#\j%YQ8k!#=:&:Q1>fg!#\R2?Q1Df?!zm&!|-$nO2S9oO2S9pf>!#^f%!$]w+!#32&gfdO2S9qO2S9rf0O!$]/-5O!#^4+!sW+f!tH3>Q8kO2f=O4S9sO1O2S9tO2S9u!#^U,f0!tI,9rQ!te%v!t9+9g05DRQ9u!ti0ffcO2S9wO2S9x!t3$S9yg05F8Q9uQ8bffQ9sO2S9zQ!s>$G\!s8&!#Ai21tf?Q8efgf>O2S9{O2Q1tQ9rQ2cf0!$]Z$9|O2O3i2k1q!t`$kQ8a!sK$pQ!sV$9vO2!#kR%!sy'AQ8efif@!#4n$t!u-,iff!#AY$}Q!s}%g03\L!t`2Q1BfCQ1DfCQ6LO2S9~O2Q8efkfB!sw'1BQ8;Q!s?$!sn%!th%f1!#IK2]O2O1S:!$<a&Yf\Q:0O3S:1eQ:!sT+Dfd!#6`$:2!sO+^Q:2O3S:3eQ:3Q2Mfe!#7U$8^!#I</g!#6c%!|k/!#I6%8CO2Q2RQ7E!s='!#I0,7[!%'r?9!#I,1!#I&0M!vp,qfnO2S:4O2S:5!{J&cO2S:6O!%-6%Q:5!s1+!sF%dO2S:7O2S:8!u?+!sx,sfp!wj$:9!sU&eO2S::!u[9!sr%;Q2R!v7$!#8f,fO2S:<O2S:=!#7'%:!%:p%S:?!#J^/g!#J^3:@!sG&8!$'>-CS:AQ2MfLQ:<!uH'fLO2S:BQ8Q!wY,NQ8T!t|5!#bo,sfr!uX%C!ul,ufrO2S:DO2S:Efi!%,p=vfsO2S:FO2S:G!#Iw/t!s@%HO2S:If!%,pHwft!tZ%J!sq0uftO2S:KO2S:L!#Kz/:M!|70OQ1DfOQ9^O2S:N!|7%wfN!|7-:JQ!s?$2cf>!%VS%!$`V9yfv!tZ%O!tZ0wfvO2S:PO2S:Q!tZ%Q2kfR!xW&lO2S:RO2!#Dx+:R!#Dx$:SO!#p^$YfS!#@j&!sY$mO2S:TQ2nfSQ:T!#@t&!s2'!#@q-!s:%!yo&:TO2S:U!#@|+1DfT!sy&!{l$VO2S:!%db%:WQ:V!xu,g00S<S:XfT!s=$!sH$VQ1xO!&86$Q!sm&oO2S:!~p$UQ:YO2S:Z!z%%:Z!sS$!su/cS:[!sM&!uo'Y!uo&\!vy'nfV!t$&pO2S:]O2!sH$!sk+TIS:^fVQ!s@%!sk%]!#Is$!xT&DfW!sh&qO2S:_O2fW!v@,!%1M%:_O2S:`eQ:`Q2k!x@+p+01Af}!xC%aQ9P!wl/9P!#RE%!xu2p+01Bf~!s[%b!w~0!{E$cQ2nQ:bQ:c!x#&!s3,!x$-!s;'!x%'cO2S:d!x%/!t?0Cp+01@!tB%e!t<&!{h$fO2S:g!ww&gQ:f!wJ,Q:XQ:e!s9$!sD$f!x=5uO2S:h!t;3D!v6$!t;%iQ:hO2S:j!xU&j!xU0Q:[Q!sI&!wd'h!wd/2n!t#0E!vZ$!t#%k!tQ&!|J$l!xf0Q:^Q:kQ:!$p{'Q:l!xb1!s|0F!v?$!s|%m!s|&wO2S:nO2Q:m!x{1Q:mQ:!{s$oeQ:oQ2k!vx$!#:}%p!#K4'!uy$!#K7-!s7&!#K:&!s5,S:q!#nM,:rQ2G!sC'!#W<1:q!wP&q!sn&S:s!td%!v6$!st&teQ:t!#KM'G!#Ir/:u!#WS2}O2S:v!#KW&S:wfHQ2y!%I+'!sE$x!#9o/~O2S:y!#Iq':z!#KW'M!t:/Q2wfN!sq&!#KQ+R!sI1!#Wz2p+0!s'%OO2S:{O2S:|!tj,}fS!tj-Q:{O!#Ke2p+01Q!sk$O2S:~O2S;!#_C'S;1p-0!s%+Q!#8}%!s%74uQ30Q4vQ4w!s5$x!s+$y!%9,&{!s%'}O1S;2O1S;3!$Tk%50O3Q!%9?0!$;h2!s+-!%9%&4!$mm%8O2O4f2!s4&6O2S;4O4f1!s[85!sM&9!s[$3!sJ'!s:$7O2f9!$<v+O4O4!#NIB!#[#]!%7/&5;!&\o,;!$o'$;6!#N6&;7!#O0B!%7Y9;O6!#OHA!%8X'4!%;O+S;8!#K>$;Q!tR+O7O8!#Q#B!s=:!u4\<!u4D?!trT!sv@6IQ!#RT%CO3Q3e!s7'!%=8$!yk$9Q!$sx$!s:%;5O2S;:Q3=O3S;;!$sv+!tTB;7!tv`!%=\-14Q!wu%S;!#x~&S;=!wqD!%>z[;9!uZ+!w|9=O6!uwE!%@Jb;8O2S;>!tYB>!tY0!xiG>!xo'?O3!xt3!sB$;9!sB%!x[-!%@X$!s$'!$G@F!s+$\!s+$]i2l4__x5!s4$li2m4__x6!s4$mi2n4__x7!s4$ni2o4__x8!s4$oi2p4__x9!s4$p!s+$^i2q4__p!#8r$qi2r4__p!#Hl$ri2s4__p!%A^$s!#7uJ!#g#$6O2Q25f:Q2Qf9f7!#?k,!sF%7!sF%<!%^n$8!sF-!#J-&f2!%xp$tf5Q2cf6!#Id'!sh&!&Wa%1xf;O2S;?Q25Q2Nf@!#Ak$;?fB!#?w'!#J{$7f8O2!s]$!s6%:f8O2Q2cf;!t%+!tQ%!s+J!%CA<!$Br$m!s+$n!s+$o!s+$p!s+$^!s+$q!s+$r!s+$s!%Cq&p+01Rp+01QO2S;@!%ei$2Q!#Aw/T!sF&O2S;A!%6J$!#J^'!#C,%p+01FO2S;BO2S;C!sH-Q;AQ!s<%DO2Q;D!sP$Q;BQ;@fZQ;AQ8e!t2$fjO2Q;CfkfAfGfYf`fup!#FW&IOD!z^$Ii2t!%BM%!#k{$t!#^#,L!#^9,!#_a-!#^]$!#^i$L!we0aQ1Dfa!#A,%{O2S;EO2S;FO2!tc&J!$#A%!#Oo$!v1/Jp+01G!v1%GQ!sY$2cfP!xE+ei2u3H1!$M<$ui2v3H1!#aX$vi2w3H1!u6%wi2x3H1!%'$$xi2y3H1!#`u$yi2z2H!%Gd$zi2{2H!%GY${i2|2H!%GT$|i2}2H!%GI$}i2~2H!%GD$~i302H!tJ$30i312H!tI$3!t5%!%'+~!%'+-ti32!ws&!tM%!ui%!%#8'i332HqpB013!#\m'!#oz:!#^q%!$uH'9sO3Q8eff!$xI+9sO3!ws$9yO2eQ8aQ9z!s2%O5O3Q9tg05IeQ19Q9tO2!#o=$9xQ8jO2f0O6i344Hmo!uU$34i352Hs!s2$!vq$35i362Hp!s2$6!$CZ&~!$M9,m!#DO$g05^aS;HQ6~fTQ8_!$2`iQf_!$b/,!$2]kOQ7Rf0fof`O!$_pce!$_p~!$_p@O4O6i373Hcd!ye$7i382_H!s2$8!{<7!tJ%!sc$!&;l$j!~v$?Q7oQ!$W]$?Q1bQ7f!$N`/4!$N`$[Q!$P4$!$UH2bQ2IQ1bf0O2S;!&E<$bQ7k!$X''!sm%!s<$!t,&q!t,07!t,%^Q7lf7!t,3!$QD0a!$Pq-f1!$P%76?!$OQ$af`fU!$Ow;8h!sL%cfbfWO3O3S;JQ1pfeQ1hf`O1fYf?!$OzfO!$~v,af^O2S;K!|L&6MO!$Op$393HsppB1139f1!vO6!$M9-;!$Ks$!v`0!%}$%aQ6?f!%}#5!sP&!$W@%;L!$MS4!#`X'dfaO2S;MO2S;NQ1DQ;NQ6AO!$Mg4eQ;J!$MG-g064I!#|L$fbfafVf_!#jq2!&F;$;!%p,+VQ;OO3S;PeS;QQ;!%p0,!$u:%;R!sR+XQ;RO3S;SeS;TQ;SQ2M!$M/&;UQ8]!#jz/a!#jz5S;V!$55&pO2S;W!$}s,s!#Sv'!%AS%!s\-X!#kD/6E!#hB3;Y!#kG/!%A_+p!#hJ$;Z!$5N5]O2S;[!$M<+!y/$\!#W5/_O2S;]!t]3^!#ix/`!t\5_!#l}0!}K$`!t_1aQ2_Q8DQ8BfaO3S;b!#h3295Q2cQ7B!#hY0S;c!$$6&7!u,&!yC$d!#g:-:5!#g%/ofnO2S;eO2S;!%n@&;gQ2k!$$%&;h!$$V+l!$$V/l!$$V,!s2%S;i!#\?,;jQ2G!s@$!$Kf$;k!#\?+;i!x@%;i!#\?&;l!#cz%!$5B%;meS;nQ;m!$4[49!wS$!#Du$ES;p!$4W+iO2S;!&_E&9!yA+S;r!$4ME9fO2S;s!s}'t!$4<,e!z>+9H!s{,u!$E}'qfa!#:Fa8S!$0e~!$0e<;vQ!~9%!}k%;UQ;VQ;WQ;XQ;YQ!|%2;[Q;^Q;_Q;aQ;bQ!z,0Qfa!#>G,;gQ;hQ;jQ;kQ;lQ!x71!wx%!wZ?!wC%;u!#>G'qfb!#>Gdg!#>G~!#>G@S;wO9!#9_%;M!$bM,A!#B|$S;xQ;HQ;MfVQ;vQ;w!$4N$!#7s&d!#<+,A!#;^$bfafVO3O3O2Q;!&@V,!#:49>f=!#:43!&}r%dQ8jf=!#:4<0f3O4S;y!#=~-g!#=p79n!tj%efdfY!#=p06!sL,5!&,M%gfff[!$fi&iQ1hfdO1f]fCf5f8!#=mN!#=Y'9q!vx,9!$fG'!#=N%3!v:<=f<!v:4<!v:%!$9@$!v:<Q1df2O4S;zO3f1pB0139!ug$!#>]<Af@!t;4@!t;%gQ5Lf@!t;=4uQ1[!z^$3S;{f6O4S;|!xhDCfB!t?4B!t?%iQ6LfB!t?C!&9T$;}!#@'$~!xu/l!xu887!xO%jfif^!xO'lQ1hfgO1f`fF!t#&6f5O3S<0f3!x\:!xG+8=!xG,87!xG27!uq<BfA!uq4A!uq%!$n`&\O2S<1fA!u{C2f1O3S<2Q1dO4S<3O3f6!x^HFfE!tR4E!tR%lQ90fE!tH=<0Q;{O4S<4O3!sz0GfF!sz%!$t:-!sF-HfGO4!$zB&?!sG6JfI!sG,!$o=+!$yC$WfqQ::f!&9q$!#K;$!uR,f2!u@0KO4S<5Q1efrQ:<fK!veC<f;O3S<6!s5&7f6O3S<7O4S<8!yo/uQ1pfsQ1hfnO1fgfM!sW&=f<O3S<9!s5&8f7O3S<:O6!yA+:D!yA-P!yA'S<;!yD%pB112ji3:3Htr!s9$:!$r9+!v@-IfHO4O1S<<!$oJ/@Q1RQ3B!vE%pQ:7fIO3S<=!vH2!v@-JO4!u{3;f:O3S<>Q<0O4S<?O3Q5OQ1bQ<5!sd$!#MX%p-0f!$}F%p-0f1Q2UQ3f!|7%!&PD'!s#%!#LG%4!#LG&712!#c|$AQ2sQ<8f0O6Q3fg01k7Q<;f0!#<;%R!{%%!#Px$!s2$!#J`$?Q<<!uG,!un'7]O1Q!ub4e!yE+Q<?O3g0664S<@!y#&Q<6Q<7!tN$!$t{+W!sC$Q<6!$ti'!$$9&8ef0fL!#]o$8ef0Q<9O2S<A!s3&:O2S<BO2O3i3;1E!x-$;O!$u~-WfsQ8PQ<9!t%9M!t%-!wS%>f=O3S<C!$0/$!s<'9f8O3S<DO2S<E!#FR%13;!z_,vQ1pftQ1hfoO1fhfNQ<CQ<D!zG/F!zG-T!$vW4WfuQ9^!t>&?f>O3S<F!u+9P!u+4Af@O3S<G!u+'<6O2S<H!tx-!&F0-lO!$?<55]Q:!%Nx%!#P0$!$@I/!%dE$9EO2S<I!#Pi-!sx%mO2S<J!$w5,!%tJ%!sF&O1S<KQ<KflQ<I!#PD&:!#G^$Q<KO2S<L!#Q42lO2O1S<M!#P`'kQ<MO3S<NeQ<N!#Q1+s!#J>$<!#Q]+mQ<OO3S<PeQ<PQ2Mft!$=#$!#J2$tO2S<Q!#Q5/v!si&RO2S<S!#N~-!$=7&YO2Q2RQ;u!s='!#Pq,9J!$=7@!uU$T!#O8-!#Pn5rO!$w%,!#R=+:!$K`+<U!tJ5fu!tI@:hO2S<V!tI1_!$$2/Ap!$0]$S<WO2S<XQ:efv!$:r4:i!#P4-p+01Bp!$0%'<Y!#P7%<!#qG$DS<[O!$:g3:k!si3Cp!$/k&!sf'\!sf']!x9&w!z7&:lO!$:&9p+01Gp+01D!tZ%^!t43E!sC+!$:0'p!$-q+<_!$/O/B!$/O2B!$/O0!$-Y%<`!#R6,<a!$/O%B!#R9'<b!#R9+<!%VH%<`!#R9&<c!$/R+!'2I%<deS<eQ<d!#R<4!$-`%12ES<f!#R9+!&I`+!#o='!x5$g!yG,h!#RCE!$,l%!t+$i!#R@+:!t,2Q;@!#Z>+S<j!#u>2!&?I+Q!&>a+!#zL;<!#znCG!sHD!&;>JAQ3eQ5@!#yS/!#yKR!s+$!&:]3!&:S11O2f2O3Q!&:?&f3!s?&4O!#v<:!&:?Ep+01Sp+01RO2S<!'Od$!{Y$Q<!#u#,GO2S<lp+01Hfvfyp+01J!&:Q&!#Q9,!#R~N!u:%}Q!%~+-|O2S<mO2!&9g~!&9g'!s+$!#j\08!#O5,EO1O2S<nfYO6!#9{%rO2fi!#S,-yQ1hfrO1O2Q<nO3S<oeQ<og067_f{fzfyfxQ1hfsO1flfR!#<9%BfAO3S<pQ<9fwfu!#:52m!#:5$qO2S<r!vD&lQ<qO3S<!%2k,!#9i$S<tO2S<u!sN&nQ<tO3S<vQ2Mfu!sH&w!~/&uO2S<x!#:6/w!#dE6<!$rT&9eO2S<zQ2RQ9L!sC'!$rT01Pf~f}O2S<|!#bW3<}!#8z/!~E%<!xQ$~O2S=!ze/CS=!%2Y6sO2S=2Q2RQ<Q!#:O&h!t}2=3!#:O/v!tV4=4!#:R0lO2S=5!tK16Q2_Q<YQ:ifwO3S=7!#9S%<]O2S=!$r=3:m!#8S2Dp!$AP$S=9!%b]0S=:!wF&wO2S=;f0Q:pQ!$@J1qO3S=<Q!$@2$!$?y&9[Q:wQ9\Q!$>v&9`Q2wQ!$c7,9bQ:}Q9dQ;!$XC$!$b3<!%]/$!$`=<S==Q7Jf0p+01Ffu!#^9`!s+$!$_i~UQ<rQ<sQ<uQ<vQ<wQ<yQ<zQ<{Q<}Q!y_2=2Q=3Q=4Q=6Q=7Q!x:+=:Q2Qfw!#ay&!wZ%!wJ~1Q!%[>$!wJ?>Q7R!wJ'v!wJ~!wJhf0f2g05VlS=?Q1tQ1tfRQ8efzQ<pO2!#JF$zQ<!&ri$8cfz!{g%@Q8`!s2%!%+P%zQ1TfwO1O2Q=@!%,S-x!%,S-|f!%,S%|fyO2S=AO!%,V5SfRO4S=BfQ!%,V'{Q=B!s_%{fxO2S=C!%,Y'8ef|fSO2!s2$aQ1tfU!t3'}fzO2S=D!t3&Df0!#L}%|!#7j%DfCO3!uZ%|Q<FO2O2S=Ef3f|!$r|$!su$TQ=EO2Q=A!%-t+tfU!sp&}!sp&EfDO3S=FO2S=G!s?/@f?O3S=HO2S=!&k'$!tv$f0Q8cf~f{O2S=J!to1!t,$=GO2Q=IO2S=Kg069NS=L!s=$Q=IO3!tk%=KQ=DO2!%8\$!$'^&!s+/O3O@i3<4Hbk!zE$3<i3=4HsumpB013=i3>4Hdts!s4$>!$#?A=p!#UK3!'l+%1020101f0fD!'Dn$213:!sZ$!sT$39i3?4rts'!s4$?i3@2r!#c|$@!tB&!#WC%1!#`Q&4!y%$O!#dI%i3A4d!se'Ai3B2d!s@%B!se?1O1i3C2R6!t^$C!u4-!#9I$3!uf-124!$2=&7!tI+2!sV$212!$<l$j!ud3!&8V%!'I{$9!#?5+ZQ1!%Z4&!%Tu+!$1N+7bO3S=M!&&m?!sJ%NQ1DQ=NQ5}!yO$=M!%SS97c!#\%-!sN$Q1e!tE%=M!%Z%G7!#kI%ZfYfN!$&;;6!sL&\f[fP!#ex&^Q1hfYO1fR!u6-p!%Z&s!''v-61!#Ch+5}!#Xr&e!wm$ii3D2!{9&Di3E1c!s1$E!x\9D!x\-2i!s+$!#^@$h!x\:!%`o$9Q5\!$5{$F4Hneg!yC$FfBf0O!$9t$R!#EB%GO2f>!#EB-!&6S'Of@Q1PfLfKO2O2fK!yK,!&1O'KO1O1S=!&6k%LQ5N!&1O/KO1O3S=!&6kC!sN&Q!yd$QQ5!$fJ$=!&6k:=!&6k0=!&6k%!tM$=P!ydH5T!y>%NfMfB!yd35XQ1pfRQ1hfMO1fFQ6U!&0s~!&0s2NfKO2!wP&hfG!#vF%=RO3ei3G3Hj!#6L$Gi3H4Hj6!$>s$H!xC%i3I4Hpow!s:$!#=i$!#d9$!$6Y$I!#6@AX!yp$X!x{$?Q45!#d>%JQ1tf7!+$;0Y!'3q%!':s&f0O2S=SO2Q1Mf!%sW$O!%aK4AQ1tf9!sp,!sb&1!sS%M!%t'%!%aK6!s`$;!s`-3mO2S=TQ3n!%a02I!zh%f!'Ay,4Q1PfGfF!t6%!'<=5GfFf4O!++h2!{K$F!{K%UQ4!sY/}!sY4!'<60GQ3p!{s0FO1!z#1!'<E&HQ!';p$O!'<E5JQ1h!s`%S=VQ20fMQ1hfHO1f:Q4K!'<0~!'<0[<O2S=W!'<3+<O!'<3-=X!y1+RQ=UO1S=YO2!vv3Q=XO!'<;+=!'<;$!t[50Q4!t^1!#75:1>fIfF!|d%IQ!'@8%!$:a%J3Hc2pB113Jf!'<41tf:!zi4!$9G%M!%,=%O2S=Z!%cH'!zM$!%cH0=T!#pv-3n!%cH4!t7$<!{@/pO!'67/3q!%cN1J!{?,5Q3]!{9:HfGf5!{99G!{9%[!y|&GQ1h!';b$!wO0!sg3!{G1HQ44!{G0G!{G;!w8$E!{G9K!#5:&3S=\Q20!#5K$IO1f;Q5V!{G~!{GJ!yY+3\!w@&!vH%!';>342Q3r!w~'47Q4@Q!'8s$tfA!{f/]Q3z!'8x,!s6$O3Q4EQ4Ff0f;!'7#,;!$U1$4GQ1tfD!+#I06!|y&!#ou/EO!$@y0S!y>,>!&a|$=^!yA8QfPf>!yA9P!%l+$!ws$PQ1h!'6W%=_!yA0!sg3!yA1!$tJ&>O2S=`!yK0P!yK;RQ!'5R$!yK7TQ!&Ll$O3S=aQ20fWQ1hfRO1fD!#?>/VO1O3!yZ~!yZS1>fSfPO2S=bf!'6L8tf!+@u,O1S=!&Cr+=Q=cO3S=deQ=d!#`[2F!sT%e!sT+EQ=eO3S=feQ=f!sT&5q!sE+GQ5qO3S=geQ=gQ2MfN!#s`-NO!&Da0P!#`M5!#^x%A!#rM-B!#k2'4L!sT3!#^y,D!#rJ?5!'581!&0=V1!#iE&4b!vm,fS!#q/&!&0Eif9!sH$TfI!$wx/=h!#nT+<!~R$i!#nW$fJ!'0g$=jQ84!#n7>!$sa52!s<'6f4!$sL-f!&cF&3O2S=kO4S=l!&>yf!$lr'!zH%!$lo%=m!$onf?Q6KO3S=nQ3eQ!',rJQ!'+OP5A!t3$!'+L/!#pBxtf2!#8--of1!#pJ,Q1Bf3!zA-!''h^qfpO2S=p!#b%$^Q=pffQ87fQfTfh!#p3/!$e:F!#pEGQ1BQ5M!u6-Y!#p@~!#p@6!uA$!$bf0i3K6heq_j!#[x$K!ty,!#9\$=O2S=!+M1,fE!$3N%!sJ$=`!#CY-!%G',T!#;s+?Q3bO2S=r!#;s7RfQf?!#;s26S!#::%QQ!#PE$O3S=s!#;j/!s^3!#;j0!%8j&?!&]%$!#;X5SQ!'%<$O3S=t!#;[4UQ1h!&]y$Q20!&[{+EQ6W!#;I~!#;IQ6XQ!'%l$!yD$gQ=^Q!#P2-=r!#O`1OfAQ5w!#OH2!&8e%f1!wg8UfTfBO3S=u!#@_6TO1O1Q=a!wb0!sY&!wb:UQ!'0K1T!#@D:V!#?o%!#@D6!wY$!s`$S=vQ20!&81+!'-U0Z!#@D~!#@DU!&8f'1B!u~$!#@,'!$EB'!&`~0@Q5tO2S=w!#G2$6\Q6]f0fBQ4Yf!&_,%BQ4YO2Q!&_$-4[!t4,4L!t41Q1>!v\$!xY$O2g06:1Q4[fC!#Ap/K!#Ap0x!#@{'CQ=xO3S=yeS=zQ=y!#As2L!sW%{!sW+KQ={O3S=|eS=}Q=|!#{T+S!#{2$=~!sR+MQ=~O3S>0eS>1Q>0Q2MfT!sL%>!#B-&TO2S>3Q2OQ4i!#yJ/>4Q4SQ4UQ4VQ4X!#{U%6rO2S>5!$`t+6w!#B6'6{!#z41>6!#{n2_f^O2S>7!#z>3>8!#{n5>7!#C_/!sN$9!#{h5!u9$:Q2RQ6B!tI';!#C\/W!t?5<!t?08hO2S>=!t:1>!%K,/bfaO2S>?O2S>@Q;NfXO3S>!&,l39U!#{]+7|O2S>!$a#2>C!sZ4x!sZ-\O2S>D!#|,/>E!ws&QO2S>F!%Id7hfeO2O2S>GQ2cQ4t!$7T%>HQ2k!%tK&>!&-5,c!$aM/c!$6@+!s2&S>!&-5->KQ2G!s@$!$6:$>!&-5,>!&-5%>!&-5'>!&-5&!%T6%>NeS>OQ>!&-5/;`!#EP$S>PQ2zQ8w!$`;&!%s['S>Q!%n_NrfqO2S>RO2S>S!$6/'>T!$6/+>R!zk+:!$bF+>U!#GS$!#GB-9<O2S>V!sj'WQ=jQ9W!sb'6O2S>X!se'Y!$b0'dfW!#zP/!#@zf!xg%WO2S>Z!#@m~!#@mG!s8$KQ!#4X$!#4,$!#3_$>2Q!#361>5Q>6Q>8Q!}i2>:Q>;Q><Q>>Q>AQ!{s+!{J$fQ!$bm,>HQ>IQ>KQ>LQ>MQ!yW1!yK%!y7?!xg%!xK-!x4%>!}-%!%gbT!%g@+9h!#HxBS>[Q1YQ7PQ26!#g^%!#Gu-S>\!yD$X!yDvfW!$d_~!$d_9!yA=7TQ4LQ4^Q4\Q7UfCQ4]!yU|5Q>F!y[%!&W;$!y]~Q>YQ7XQ7Zf0Q:PfdfQfW!&YS/!x;h5Q>Z!xA%8?O2!xC~!xCQO3fLO5!&Yl?=w!#qU%yfTfSfAO!#f<%O!%e{$!s1%f0O2S>!$Jd$!sC&=u!#Gs$;!#;$&!s>&1yfWfVfDO3!#H;0Z!#GP'f1!#Gw6W!#aX,W!#K=%O!#gp0XfWfEO3S>^!#H09XQ4M!#H0/W!#H0:YQ1hfUO1O3S>_!#H34[Q1h!sc%Q20!#~8+K!#H0/]!#H0~!#H0>!#~^41B!up$!#V>'>`!#nV&L4HlowpB113Lf1!wr5!vr&g01hZQ1Y!xW%aO3g06;\f\f[fZfYfXfFf1fV!#GO/N!#GO/>b!#FJ'FQ>bO3S>ceQ>c!#GL2O!sT%d!sT+NQ>dO3S>eeQ>e!sT&4!%[='fPQ4hO3S>feQ>fQ2M!'Eb%!|}$!#b:,!'DU%>g!#b=7J!#b=$5p!#>U%!'I3/!#b62M!#b6?65!#b61!#H<$>7!#cH,Q71O!%W#2faf`O2S>hO2S>i!tM=Q>?!tN@>@!tN3!#H33WO2S>jQ2RQ7K!#C0&!'$s2>k!uj0Z!#HD4l!sG&7!#H91mQ2_Q4qQ9rf[!$X#->!&82&>nO!$WS39}Q2cQ6C!#GR-Q25Q>3Q26fT!#}E'!sX,8;Q2cQ8!&8E%S>oQ2k!%rh&!#G@'f!#G@/f!#G@,!s2%S>pO!%dJ-!s=$!%^z1>!'nU%>p!se'!#G7$!%sf$S>qeQ>q!$VE56O2S>!%G:$!&71,cO2S>s!#ET&!&Sf'!#GCE:L!#G/&!$V5,!'Jr5vfu!#I0$!&VL'S>u!#G=4::!su+=jQ:>Q!#B%@!&$~%!#A]=vQ9mf0fgfZf[O!&$B-!#<-i7?Q26fZ!xy&!#<-~!#<-Mf0O!#u_$YQ1DQ4dQ5Y!'jj%!%8O/!%wk,\fYO2S>wO2Q6RO2S>xO2S>y!#vO/]Q1!+L2$!&^o-3PQ1Yf!#b',3OQ5Z!|;,I!s:$jO2Q>xf0!$6%-\Q!+tS&Q>yO3e!#8k%>w!#8k+6R!#XY0g05bTS>zQ>w!'8Z/tfO!#7|0!#Wt+GQ>{O3S>|eS>}Q>|!#8#2P!sW%!#Wy+OQ>~O3S?0eS?1Q?0!#XM+!'VM%?2!sR+QQ?2O3S?3eS?4Q?3Q2M!'VF&?!&tx$!#8:,Z!s?&6!#5&1?7!#5W%KO2S?8Q2RQ:B!#X@&5!sS39!#5W/!+qs4?:!#6v/7n!#6v0S?;!#8I%71O2S?<!#8L+>h!}l+!#7T/!tE$=!#8;/7!$VF4?>!#8>0B!tF3?Q2MQ;NQ7hO2S?@!sN&;NO!%SA&6nO!%SL,9!'9X$!tV3A!#9/5YO2S?BQ2RQ7@!sN'C!vE0\!t}5D!sG&=i!tu1EQ2_Q6CQ9}f]O3S?F!#8b2!|A+jfgO2O2S?GQ2cQ6F!#8A%?!#9G%O2S?I!#9^,o!#9^%?J!#6r%VO2S?K!#93$8EQ2kQ95Q9nO2S?!&A\,9n!%vt08G!#93%7<Q2nQ8GQ7<!#94%!s3,!#YL'?MQ2G!s>'S?N!xN&7<O2Q!%vY-99Q5LO2S?O!xr%?O!s6$!#7Q'?PQ:X!sL,QQ2QQ5L!%v>-<1Q1DQ:5!#xC$?R!x:%?R!%uu/S?SQ:[!sL,T!uK&<1!%u{19>Q6LO!%uZ-S?UQ:^!s?'S?V!sS&6L!%u`1:9Q87O2Q:9!sa,W!%uB&!sB%S?XeS?YQ?XQ2k!%>X&?Z!#=7+n!#=7/n!#=7,!&L_%?[!w'/\Q2G!s@$!#]Q$?]!vz,?[O2S?^!vr$[!#]T&?_!#=C%!+w4$S?`eS?aQ?`!%u<'@!#|B/?!&@0,!&M4%!s=$cfA!#|B$?!&@0%fkO2S?e!#=^&RO2S?!&II%S?g!%u-'E!t+1hQ2wfF!sp&i!%u4-K!sO1jQ2TQ<T!tM'kfL!s[&l!tk'!'i&+<~!xc,m!#~j'P!sw1n!#>7,!&D3'S?ofQ!t#&p!uN&m!s~+:V!s~,q!&`_,!%=_/!#;Z%!#=y$L!#;x,_!s8-!#=sB9W!sZ%{!s+$|!s+$}!s+$~!t2$!$Dw$!%\RP!#>0ii3M!%\X%!$F>$!+bw$!#Xf0!#;4$!#:a$!#:;$?5Q?7Q?8Q?9Q?:Q?;Q?<Q?=Q?>Q??Q?@Q!#6\1?BQ?CQ?DQ?EQ?FQ!#4|'?JQ26fVQ1NO2S?r!#4p'?LQ?MQ?NQ?PQ?QQ?SQ?TQ?UQ?VQ?WQ!|~%?ZQ?\Q?]Q?_Q!{Y-?bQ?cQ?dQ!zd'!zS$Q!zL-?jQ?kQ?lQ!yd'?nQ?oQ?pQ?qQ>[Q>\!xu$c!xuuX!xu~!xuap!xj:!%[f$N3Hv!tk%NpB013Li3O2v0!s2$O!#W,$!#SY/VfUfCO3Q5=!s9$O!%8k$!$8V$!#XB$?!#CC+[!#yz%0Q=v!#X;/YfXfFO3S?s!#X;9Y!'\o2X!#X;:Z!#xp%!#yE6\Q1h!s`%S?tQ20f_Q1hfZ!'[-3^!#X;~!#X;+O!#x}'c!#x},!'n{-?u!$A+'!#F6-M!#F6/?v!#E1'EQ?vO3S?weQ?w!#F32N!sT%!#x3+MQ?xO3S?yeQ?!#x0'D!+C5%S?z!#F\,?zO3S?{eQ?{Q2M!+C-%Q?KQ2OQ6;!#BL-!'lO/!#wD%zO!#V-,!#V<$!#?8$!$;#3!#Ur-h!#Ur@i!#DZ0!#Ci5VO2S?|Q2RQ>Z!t@&8j!#DJ2}!#Cz/Y!#Cz4~!tE09!#GA2@0Q2_Q>DQ9xfZ!%-{49rQ2cQ4qf!&BG6>n!w#&[Q1BQ4k!xE-!$;}%?HQ2k!#t^%!#?P+e!#?P/e!#?P,!s2%S@1!#Ua0e!#Ua4@1O2S@!wP$@1!#Ud0!#VN%@3eQ@3!#hb+WQ2zQ>Y!#U5FIO2S@4!#U83!+Ng+:!$@;'!#T|-:8!#Tt+!#=Y$d!sX,!&K2'S@5!$=`=!$<zD!$<@h!$;3$S@6!$;6/!%,Qq!$<F$!$=S$!$<@eS@7!$<C>!$V3,!%,d4f4!z\/!|R/!{u-!$<@;S@8!$<C$8!#>@$ffQ8VQ:<fnfYf\fp!$<:xfaQ1BQ9n!u0/!#t0~!#t0N!#7%&>`!$;q&fNQ1!$;c,\Q>_O2S@9!#X1+!$7m,!&Z{/fTO!$Q<,!sX-!$La-g0530S@:f[!$5p/4!si&NO2fKO6Q?u!$h~,>^!#>&'!#ow0?s!#ow9}f[fZfH!#ow2^!#ow6!#=y0\!'J|-Q1Tf[!#=y$S@;!#=|4]!#nd%!#=|6_Q1h!sc%Q20!'BV+O!#=y/a!#=yzO!'Bh31B!uP$!$7j0i3P3HlbpB113P!#nj4}f\f[fIO3Q!#n^%=DS@<f`f_f^f]f\fJf1fZ!#>S/!#^4-1S@=!#=T'JQ@=O3S@>eQ@>!#>S2S!sT%?!sT+RQ@?O3S@@eQ@@!sT&?6!sE+TQ?6O3S@AeQ@AQ2Mf!#QV$!#7U%[O2S@BQ2OQ78!#=o/!$PG-!%}qV!'TP,!#j\,!%}yi!#9y';pQ=jQ;rQ!#g#&kf^f_O!#g#u;\Q26f^!#L|$@C!#g&~!#g&T!$dV%YQ1DQ6vQ4W!+Rq+!,E@&4W!{/$2!sR1yQ4b!#92%!&lI%Qf2!s:$!yV&!~j$a!#g8'!|8&!%{''1BQ5}!|81S@D!$a''!t3$70Q65!$O=$!#@['f5O2S@EQ2Qf5Q7n!t=$!#i&1!#az&@FO2S@G!#hq/eQ1hf7!#hq76!#79+!#5}$7O2!#hx5!sA$6!tF$@Ff1!%jM1!,bd$2Q@G!#i#+!%k?'1BQ7h!#Ii,@H!um%IQ>zQ;MfO!~C0W!~C1J!#Hq,@JO3S@KeS@LQ@KQ!'2$$!'1a$!&xo$!#G;$SO2S@MQ2RQ>!'GO'?!#G;1@N!#G;/V!#G;3@O!#G;/!+>_+!#G;&P!#Iq&EO2S@Q!#It+89!#CX'8!#gV2@R!#Iw/8C!tF5S!tF08D!tF3TQ2MQ8>!$A/$@!sN+>!#4P&!'6G$!s1%1D!#dj&!tV3V!#Jk5aO2S@W!vV$!,]t&@!%~,/f!,Eu3S@!%~+&:8!tu1ZQ2_Q;fQ:5feO3S@[!#JU+9@!yq%S@\O2S@]!%?F3!'2L,=pO2S@!+m5/S@_Q;\!#yS-:EQ2cQ:!#z,%S@`Q2kQ:GQ93O2S@a!#g[,3!#g[0:!,jG$cQ9<Q2nQ:JQ9!#g['!s3+!#cV'@bQ2G!s>'S@c!xS&!s4%!&_98fx!#x,%@e!#yY$@!&^c%@f!s6$!#Ig+gQ:XQ!sL+hQ2QQ:6!#go-:7!td$OQ:7O2S@i!xS%@i!#go0@jQ:[!sL,k!u_'7Q!&^l8!%:'$O2S@lQ::!#h$0@mQ:^Q!s?&S@!#O0%Q::!sK$S@o!#4a+!su+{f!t\$S@p!&m3$@p!su,q!#h<%!sB&S@reS@sQ@rQ2k!%H~&@t!#Oj+v!#Oj/v!#O$&<R!wZ/uQ2G!sB$!#h2$@vQ25Q<SQ2QQ<!+,k&S@w!#O^%!%Ii$S@xeS@yQ@x!#_L'!#O?+cO2S@z!#eI%@{Q?dQ<U!#_c<2!&]16Fp+01!~v$!,_O,S@}Q!#g8'@!,_K4p!%Ya&F!z4$!x@+~!#`f'2TQ<!$FX&A0Q?pQ<!&_Y&:!'#>'SA1!#f}'wfjO!#a-sD!#a-~!#a-wQ!#8~:@MQ@NQ@OQ@PQ@QQ@RQ@SQ@TQ@UQ!#5x1@WQ@XQ@YQ@ZQ@[Q!#4c'@_Q@C!#4:$@`Q@aQ@bQ@cQ@gQ@hQ@jQ@kQ@mQ@nQ@qQ!{R%@tQ@uQ@vQ@wQ!zB1!z'E!yX%!y$-!xt%A1!#fh'wfk!x`t26fj!$Eq,!#fo~!#fowQ3HvrpB013Qi3R2Hv!s2$R!tY7!s/%!si$!%C>$P!u,$8!#g=3}fZfYfG!#g=0ef[Q6V!#OH/Z!#fC&bQ!&CR'@;f!&CR6ef^Q4b!sd0]!sd%f!&C;KzQ1{f`Q1hf\!#PH8bQ1h!#f{$Q20!&B|+R!#PH/d!#PHhO2Q@DO3p!&Bg7efaQ7n!ud0`!vJ&;LO3!}iT!#@]4`O!%mk$dQ@d!#A3-!#@`/c!#eX9>r!#@]-Q2_Q9:Q99fd!#d--;!+_c%O!#ct&@!&yf%feQ1BQ6L!#ct4!#<o%!#;u&tfqO2O2SA2Q2cQ>Sf!&}l'n!#d?1o!#;S/o!#d?,!#{s%A3!#d?0o!#d?4A3!#9k$A3!#d<0!$;1$SA4eQA4!$:z5RO2SA5!#c?%!$:z'lO2SA6Q:!%pG%!#dc?=!vg%!#dX,<!#;G8@!&{7%A7!#dl6!t^&V!#<A&!#dt+nO2SA8!#;S&Y!sc'Q@7Q!#_~&=!-88$fpQ=9Q:]fxfcfffz!#_~ykQ1BQ:6!#_~~!#_~`WQ@H!#_~'X!zZ':Q!';F$zQ1{fcQ1hf_!}L$2SA!#_Z&9!#`4=^O2SA:!#Q1+!s[-f0O3SA;!#Q4'@:fe!#4@/!#`5&XO2SA<fUO6!|S$!#ca,!#`E,1!#Q3,!tz$a!#^C%O3O2Q@I!#5R+!#3u&dQ5!$Os0c!#3u&!&;q=!t%$d!#5|%!#6N-6!sB&fQ1hfb!#6N&!&;]'V!#6N/hO1O3f8!#6NNO!&;k31BQ7l!#_J2p!&;s1efc!vP$!u]-b!u]'!&;;;efgQ4m!s[0f!s['!&:O3efiQ6A!sS0h!sS'!&9c=!vK$!v=$e!vK'!&9Y'Y!vK0k!vK$3!vK:O!&9Z31BQ8h!v6:!&9b'efhQ6?!u+0g!u+&!&8k<eflQ9!vk1k!s['4O3Q<@fmQ7<!sG0l!uT$<7Q<2!&0T3!sS$<7!&,K7!sk0m!{,&1tQ<B!sE%;}O!#QA&!&0R4nQ5LQ<:!t#En!t#-E!&-_-4f3O3SA=!t3/!x9,qQ20foQ1hfjO1f\!wu0!sy$QA=O!zq,:4!wa,<1!wa3f!&0a,pQ6L!tP&:!,e0%!u8Bq!u8-H!&0[%7!u+0!%?a-gO!'Hn90!td1!#4A%!&/|'!&/t$gQ1BQ;]!#]P,A>Q!&/p/tfg!#]D/A!#h3+_QA?O3SA@eQA@!#ha2h!sT%A!sT+gQAAO3SABeQAB!sT&A3!sE+iQA!wf$CeQACQ2M!#=H%!#;B%pO2SAD!$G:/r!#=w%!#A-0PQ!'E'$Q2RQ@5!#AD5f!$#v?:<!#\z0!#^?%1Pf!%r=$AE!t%%8[!t%5Q9e!t&:;s!sz1!#CN3pO!%=c,qO2SAF!#Yp&P!uX3!uB-s!t>:@z!#C`2<~Q:aft!$$h4:bQ2cQA7!#\l/AGO!&0K4eQ2cQ<X!sO1!#yn%fuQ1BQ:T!#D;4<\Q2kf~!#Cp0p!'85$!&/N0@!#Cv+!s5,SAI!#Cy/!s@'!#C|2I!#C|%I!#C|/p!&0t+AJeQAJ!#D#4<m!#Wb'AK!#D#+!#C@+!'7w%000SAL!$x@Mp+01Op+01NO2SAMO2SAN!#CZ'!#DQ'AM!t7,|!#D=3<fQ=jQ<h!#Ci-!t$%Tp+01SO2SAO!$qw$!u`$AO!tM%!s4$O2SA!sR$Ifsfvp+01K!#D6y{!xk$c!#D6~!#D6YO8Q<Jfd!#l8-tQ1hfmO1!'Y='A>O2O3SAQeQAQg06?3fvfuft!&Ic+`!#8\/rO1O3SARQ<9Q<:frfp!#6+/h!#6+0!wj$!$Kr%f`QASO3SAU!#6'2i!sS%VO2SAW!sS&hQAVO3SAX!$7:+!#L3&YO2SAZ!sN&jQAYO3SA[Q2Mf!'@\$SA\QAF!#6++<O!#3K0SA]Q:;Q:?Q:@Q:A!#5;%8!tM$^Q2RQ9g!sO'_!#580G!#j<3A`!sH&9I!#3{-SAa!#5>5qO2SAb!#5A+rO2Q:!#Qp/SAc!#59/t!t?5d!#7X0!+iP2AeQ2_QA7Q:bfuO3SAf!#4y%AHO2SAg!s4&<[QA!|a$kf}!vS&!&g~,~!#QA/~!#QA,!s2%SA!&g~-AjQ2G!s@$!&'p$A!&g~,A!&g~%A!&g~'Al!#4L+!#5<&!&bi%!'iQ-;!$Nl+AnQ!'iM'!'C/+!#4i%!tO$o!&$K<!#4H7Np+01MO2SApO!#f<+AqQ!'i#'A!,Vz+A!$~`'SAr!#4K$:uQ!'F]$xO1SAsQ:zQ!&,7,@frO!#`0,!#3qf!s+$!&$}x!#PT<ATQAUQAWQAXQAZQA[QA\Q!|J2A^QA_QA`Q!{W2AbQAcQAdQAeQAfQ!z6/2Qfn!%+y&AhQAjQAkQ!y+%!xw-!xc%!xH?!wu%!wY0Q!wR&!&,?+@fs!wR~!wR~!wR1f0f2Q!&,^&QARQ8efu!&,S'!s2$:!s2%c!'^^%AtQ8`!s2%!&+Y%u!#7e&2QAtO2Q1Tfs!&,Y$1!+X_,!#M,$vQ:6!#Hd'!$6?$!%uR+=HQ<>O4!#I<;!+R~$Q!&V0'pO2Q<A!#I7,!&/?%f2!&/:&!'1&%!'1,+f3!'1+${!#JZ%CfBO3SAu!uf'{Q<!#4A$=!+%T%35!s+$=!#O}%0!uG3yQ:!#O,,7a!uH1AuQ<C!uH>Q7e!uI0=F!&U>&=H!#Ka/!uP%}Q7eO2Q=D!&0Z-~!-p2$!&0Z&5f!&0Z$!zc%|O2SAvO!&0]2~!uu&FfE!#Z@$w!s<%<GO2SAxO2SAyf1f~!&0c,4QAyO2Q=J!&0c-5!sv%!#6q$!sy%GfF!sy%z!s?+<pO2SA{!#89$!&0Z'p!']0+!tl/!s|$AzO2QA{O2SA|Q=L!s8$QA{!&0U&A|QAv!&0U2!x[5Q7mO3QAwO2QAx!u2&epB0!sY$0!xC$!&,x&3Dp!&$BB!-N{$!$4]$7!tA%O3O@!s0$<!sv-!&1LM3?!s+$!&0bH!s+$A!s+$!&0T5!-o$&!&0T%S2DF!th$S!sc,!&0TX3Pi3T1o!t:$3T01021112D!&'#+3P!s+$T!&'E0!sg$!u&%L!sb>L!sb%!tg$!&+/AfF!&'r3KO2fB!#E\-R!%2#&Of=!,v2$!%SV6PfOf=O!%m47O!%2Z,OQ1h!&'Q$!$YE/!sd3!$BG0PQ=q!#Vu/OO!$YB3=s!#pl-=tQ20!%So$QO1fC!#G</UO!%l`~!%l`WRfOO2!w3&!v>%!&2&&213G!s+$!&'C%!s2$!&';S3J!sL$!$M5$?Q=Z!%8d%tQ1Jf;O!#[\,!vE$@Q1@Q=WQ1Of!&'+'!%|q$!&'11!%}f&=O2Q1Of!/&}+RQ=[!#gJ%!&'&1!sY'?!sY%!-;6&SA}!&2Q+IO!/<F$A~!%Zs2!,cX%f!&&D0KfJ!&&D%!%~K$AO2O1Q=V!wI40Q=V!%~K0!wL/MfJ!wL%MQ!&&0%!$Fx%U3Hc!#9+$Uf1!uB6>!uB%2!uu-!u?%H!u?%O2SB0!%~?'A}QA~f!%~?/A}!%}b-A~!%~?4!t9'@!t9%4!t9'!s]-!tD+J!tD%!%~O1N!vQ0LfK!%}N%!vQ%B!vQ%\!vQ5O2Q=R!#a_-!tY'B!tY%6!tY65S!ud+!sR%DO2SB1Q1Of8!$Dq$B!$C$'!sX%B!+cU/B2!ux5!sn$E!ui2Of!#sM$!ub2S!ub0QfPf:!ub-G!ub%_!ub8!x|%=b!sm&!%zj$!#dY1!tY$G!tY4<!tY-!%}B%Q1xfJf!'V&+JO2!%^''@!%}]'6f!'Sh%4GfM!'i_'1JfM!}I%!$h>$!t:$!$R;7!$%6%C!$$&&!$RC5\f[fE!$$J2_!$RC0!v<%S!v<$?t!v<>6u!sd&!$hk$!#lR+!$P#7]f\fF!$P#%Q@<fa!$O|'Gf1f[!#V2&tQ1JfS!#4:-SB!#eJ+GQB3O3SB4eQB4!#Wl/!#`X-1SB5!sY+LQB5O3SB6eQB6!'N05!#U>$P!#cV$>!#cL&7l!#cL=S!#cL94l!#cL/!'7iV5Q?KQ?rO!'7jp!#`-'?cQ=jQ?g!$_5/!'oW@;3O2SB7O3!sE'!s<%2O2SB8Q5!#K/$!'o[S3Q=kO4f2!%z?+!,+i-!,3~c!'cx&;<!$bb-!$clB!'hCD9h!'g=}!,-h'B9!'g5:5!'g5/!+?n$!$e-U!%zB1!|6$0Q=oO3Q5HQ9lQ5JQ25Q5IQ26!#9['!{u/!s+2!$dp6!%z+%<!%XO$Q1JfuO1Q<WfifQfWfXfw!,~_'3V!$}w$3!s7$3Vi3W!s7&!#J+$W!sN$Li3X!s=&!&Q}$Xi3Y!s7&!#Ko$Y!sN'Z!s=&!$~o$Zi3[!s7&!&T>$[!sN'\!s=&!$9b$\i3]!s7&!#Gi$]!sN%Q25Q83Q26f\!v%&!#gSe!t'%3\!t_,3Z!u;,3Xp!uo+3Vi3^!tf&9!s7$^!sm$!#Vl/i3_!%{0$!uX%_!$X_4yQ6R!$X_46RO!$X_4!$4x$;KO2Q6V!$Xg46V!#@m$!#96&b!#9'%3!+xH$!#8n+~!sD'f[!#<+1!$J~0!+e;&4W!$Xo+!$Xe&!$Y|%!#y7$A<!#y0'!#j&%22f7fYO2SB:O2SB;Q!$-K,!,{g,B;!$/N+!#LO$!sZ$<O3SB=!+F$%22Q9!-fm&B<O2SB>O!%C1'!$8,&!tD+8fZO2SB!+{a$!,zu5B!-sk$SB@!|q/22Q9r!sq/!,q?$!#tO+!sg&>g!tG,1DQB?!#t=%2Q!+Fk$SBA!sX1fY!sW32HO2Q!sM,g06@aSBBfYf>O!%:n'!#e7$JfYO!&'9$2Q2Qf!+_U%g016ISBC!sF'1!y@,!sa/Z!sa$Z!sa%!,&V%Q!s\%Z!s\'Q2Q!,/p&!#=x%[O!$#j02!#s2%!s|'\!s|$!+}0$f]!s|0]!s|+!vJ%!s<%^!#Pm$!za$_Q=S!#XI1!sG$!t@,g06AD!s]+O6i3`1BpB013`!s+$8!$DvB!vF%65!+l+-9rQ7nO2SBD!yL-2Q>Gf[O2SBE!#B7$[!x[+8g06Ae!xC&!yd$FQ22QBD!vl$!+P<$3!-1N$@g06BHSBGQ9}f1O2QBGf\f1O2SBHO!-fE$=Q1?f0QBGQ22Q1DQ?GQ5MO2f]!}w$!$&-+!sx'QBG!u'$}Q6!u'$I!s~%!su/!sL&?Gf2!tA%]!&KZ$f!']h-Bif1fPO2g02FQSBJQ2Q!s7%Q26fP!&Sv%!s=%2f!/OZ$fQf!#3G&!t2'8;f3!t2%^f3O2SBKO2!ts,8;Q7lO2!sI%K!#}B%2Qf3fR!xu&?!sk$>f4O2SBL!u838Bf5O2SBMQBGf`!s2%N!t/$f0QBN!v<-2I!s\'LQBGf_!sw%O!u;%!tZ%>Q4kO2f4!y\$CNQ8>fSf4!#F>/_!#F>0P!#Ec'SQBPO3SBQeSBRQBQ!#FA/`!#FA0S!s\+XQBSO3SBTeSBUQB!,0?3a!sW%V!sW+`QBVO3SBWeSBXQBW!#w7+!-JR$SB!+AM'fbQBYO3SBZeSB[QBZQ2M!,%N&B\Q;qQ2OQ9Z!#uH/B]!#G\%\O2SB^Q2RQ7y!#G_%!,,F/!sS$!#w7/f_!#uu3B`!#uu/!'`]/!sF$a!t<&!|1$bQ2RQ@!%OY&<1!t<3!#w30]!t<5!#w306LO2SBe!t?1fQ2MQ:E!%HF$Bg!#w^&EO2QBe!#NU&DQ:J!ud$!tP3h!#z<%:HO2SBiQ2RQ>!':b%SBj!#z</:P!tn5k!#x{0Q!v+3l!#zD5lO2SBmQ2RQ?q!t8'n!v#0o!t75o!t71Y!t73pQ2_Q8Z!#==+|fyO2O2SBqfpO3SBr!$0@2!sP+}fz!sP%sQ2cQ9!'c[&Bt!#7:$O2SBu!sc<~f{!sc%v!sc$H!$16/BwQ2QfFfe!%b$0:aQ2cQ<~!t7'xQ2kQ:bQ8TO2SByQ9R!sO'!%3J&9^Q2nQ:e!'cP$BzO!$gF$!s6%!#{p,B{Q2G!sN,|Q9_Q!$g;-:iQ9!|:$}O2Q2QQB}!s6$!#yv'B~Q:X!sL+C0Q2QQ9C!$g&-9E!sn$k!'Cp$C1O2Q26QC1!$g&0C2Q:[!sL,!$ft&9E!$f6$C!-2H&2nQ:m!$OD$C5!$fw-C6Q:^!sB,7Q:S!#>n+<^!+N~$C8Q<^!sY,!,d=%!sE,:eSC;QC:Q<_Q<aQ<bQ<cQ!'<3,?bQ<fQ?dQ!';O&!$^/32TfJ!%LF/C<Q<ifK!%L2$C=Q<j!$^G+KQ?pQALf<!s`&U!s`1>!#~i1p!'?\&!{%$ESC?fV!s~&!%Y9%!sH&!$QZ-p!$fT$!w/,A!zU'!%dx1!,W5d3;!#OK,CB!#O-'CB!#O$H!tg&2Q!,VJ%2Qf1f2O2SCC!}q-!#NI%!#|;$Bfbf!x?$!#N#$!-M8%4!#LN$ai3!-M8%4!#gF$!#|/,!#K'$3V!s8-!#KZ$Y!s8-!#Kx$[!s8-!#L>$!#MO'QfRfq!$bB~!$bB/!#MjN!s+$!uZ%!ul$3ai3!-O~%4!#Ou$!#~<$!#M|/!s+$_!$b_$d3HltpB013df0O1Q26fRf3!&?Q%?QBOQ7]g06D9f_!-6p$!&-cT!+{9,7F!+zKF9O!,jZ1f0f`fEO!$&,%!#>E%@1!#>;'_Q@1O3SCDeSCEQCDQ2M!%A=&C!,8j&fO!&ZA,BYO2SCG!#;8/CHQ2k!%pZ%!$3W+hQ!$3W-!-c2'B!+u}1h!$@j-CGQ2QQB!+ur1!#?t%CIeQCI!}Sy@6!#Yx/!}P\6Q1tf!$KN,!}]$!}T9f:Q1JfeO1f6!}V'Q2QQ1JfdO1f9!|C'!{q+!#rU&!/;e%fO4O!#8B$?Q7]QBO!$[=%!s4$!#F}195f6O2f0!#Gy-95Q6?O2f6O2SCJ!#<R,!#J@&!sm-f0Q1@QCJQ7]!sM?Q7]!%,_,!#Gp$7]!#I>/BQ4mO2f5O2SCK!sC$g06DbSCLQCKO1O6!sR$M!s]%CLQBM!s;$BN!#z?+i3e3Hg!$#S$ef0O!-&Q+10211000!s'$!}a$T!#L}%BIf\!wS%g06EBSCM!s9$f1O3O6!sJ&9}!sJ'QCM!s4$!sE%i3f2Hi!t=$f!uQ$BO3f8f!/?k+BFQB?!+uF'22f9f[O2SC!%@e'!#X;$2f:f\O2SCO!-Px1g0194SCPQCNQ2H!y`'!#?I&2!/PD$!#M[%7YQ3FO2SC!+kA%QBJQ3FQ7IO2!sV,!u;$!#:n+RQCQ!sC,3!#O%$!sC%g03Fl!t-%!/QL8!x:%!s+$!,l%&CR!{$$!'fD$Ef0f:f\!#Lk/\!#Lk/C!#L5+PQCSO3SCTeQC!#L2-tf]!#Lh/CU!sY+UQCUO3SCVeQCV!#Le2^!sT%W!sT+]QCWO3SCXeQCXQ!#5#$CFQCH!%`+/>jQ>kQ>lQ>mQ2MQ9>Q9!%p[+9>O2Q7=!#Cf+A2!%lK/!#4g&PQ!%-F%Q2RQ>!'[m5Q:H!$Qb:4!~m-!$Rz6i!s|%9F!s|5fl!s{:A!'I4/Q2_Q:QQ:Ofm!$R_4@l!%0X+AEO!'[O&C!-3h$!+ou5@pQ2cQ8W!#HW-QBJQ:BQA8!#HV&BtQ2kQBv!%,G$2lQ@oO!$6W&!'[~-@f|O2O2SCZ!#8n%:<Q2nQCZ!%+m$C[!#HW$!s6&!#8z/!s;'Q:=!#HQ0aQ8PO2SC!,Z#%C\!s6$!wy'Q:X!sI'Q2QQ8P!#HK-8T!sh$!#JH%C]!#HK%]Q!+h73!sI%Q9Q!~U'zQ!+g[1!#JB$!sE&9^!%0k-B}Q:i!uA,!%pn$!#J2&^eQC^!$AN%!$G|'rO3!$AX'e!$A\'?bQAnQ?d!$A\'!#H-3C<QAqQC=!$A\'!%mN-!xc$fyO2SC_!#GL&Q!%mN'y!#G?0!#O&$!u%%!#HP$!#H?-AP!sg+!#H'-A!#H'4BO2SC!/X/+!+Sw+!,xR76H!#rgN!#p|9!#pO<3O6SCa!#=x+g02GMSCb!t+9!sj94O6QB9O7!#>YG^!s+$q!um,25Q7If1O2SCcQBJf3Q3!+:l0!#>`$!+S\%f0Q9]Q2Qp+01KQ2H!$XG$Kp+01I!&Ex-3apB!#I7uBJ!%KG$Q1x!x}%!#I@~!#I@k!s+$!#I5<!#BL$!%Bx&CN!#>T$eQCO!~T$g06FESCd!}q&!s<%3SCeQ2lQCeO1O2Q!sD+22f;f!+y/&SCf!sJ$f!/UV/2f<f^O2SC!+v#%C!-gX$!#67$!t1%g!se&h!#mV&x!y@+Q2Qf!,1b$O2SCi!#6|&RQBQQ!#aC$!#`p$!#`J$B\QB]QB^QB_QB`QBaQBbQBcQBdQBfQBgQBhQBiQBjQBkQ!#\91BmQBnQBoQBpQBrQ!#Z@'Bw!#6l,xO2Q2YO2SCj!#8F%xQByQB{QB|QB~QC0QC2QC3QC6QC7QC9Q!#V-aC<Q<iQ!#Un>C>QC?QC@QCA!,ajC!#}4\!,Ip'Q3?!,b-=Cj!,b-&!zI-!}LsCj!}=~!}=~!}=0Q22f=f_O2SCk!'Iu$g2HzpB013g!#SW$lQChO1g06Fef=f_!{[~!{[86m!{H~!{H[!#<&9!#VJD!,F><!#;U-!#VfE!#:t$SCl!tY&Cc!#Vr1!#:]$SCm!#qZ$kQC`O2fkfeO!%\?,!|$z@B!|$~!|$~!|$1!{O~!{O7AF!#7q~!#7qZClQ!yY&p+01N!#A2'Np+01L!yb~!yb':x!#@{~!#@{~!#@{-4Q26Q1JQCkO1g02<USCnQ1Jf=O1!#zH%!#VZ$BQ22f>f`O2SCo!#T~/`!#T~0p!#Su'TQCpO3SCqeQCq!#T~/a!#T~0!-'P+YQCrO3SCseQCs!#T~2b!sT%t!sT+aQCtO3SCueQC!'xc'D!#aF'!&+-+cQCvO3SCweQCwg02EoSCxQ1JfB!u\%dO1!$#k%!,95$!s?2!#Bd%n!s?3SCy!s9&!$Jc&!vj$fd!sJ%B!sc/y!s\'!+m>$!ss%C!sO%!#Db$1YQ2M!,gW&A6Q2OQ?^!#VT4f_!#VS%Q!#UU5!/Oj:>!+370!$DP-2MQ@eQ;]!#X1'@eO2Q;`!#SF+@lQ93!#X19:!$FW%!#O[%E!#OE'8W!sV3!#XJ,8Y!tv:9c!tv0!#XJ4o!t=%A!,hx&:_!t5=frf!%-X>!%+w/!#Xc%9KQCZfs!#Xc-Bx!#Gz$!#XF'AG!tJ&22fR!,I7$!#5v$<ZQ2k!#w%&Q2lQC4!#X1':!,lg&:RQC5!#Wj$!#vj%!#Wj0!s;&Q?f!#G|+C8!#J8%8!,GK%!sU&:X!#vx&Q2QQ:T!#W_-:VQ!,?01H!#tx'SCzQ:VO2SC{!#Wv%{!#Wv3!sI&!u5'VQ1!,A/;!+|n&O2SC|!,G8%!#XH/!s<'!,G@'1DQ;G!,Fu$;G!#XE1!s?&SC}eQC}!+8$%!0'u1!u@$Q!%/U1!0'{,!s5,SC~O!%/U2!0+%5C!+5r%C~!#mq/!uO$!sn%D0eQD0f!%a13!#W`%12EQ!&Io&p!#W{$!#X62!#~4,!#;G<!#Z%0QAOO!#zM'QC!#bU&AO!t+1!$za%Up+01!,M[$!t6'!#[$3!+9B%!#Zv-p!+9]$!sw&AP!#Zr<<l!#Zr7G!ub5H!yc-!#EeW9N!$LwB!,et,9M!$KjDQ1!$A\+1!,pm-!$F%$Q!-S5$!#3Q-!#F+$f0Q22f!yw$QO2fafd!#?A/c!#<S+!#>c%b!#<q+!s8&!#=1$X!s8-!#=O$Z!s8-!#=m$!-3$$L!#3f+^p!+Bp&!#?R~!#?R-!#?L_i3h!#{i%!$JE$hi3i3z!$L\%ii3j3H!s3&!'wo$!#?w6!$D/2QCoO1SD1O2QC!0Lg%Co!$C7+D!$Dg:Q22f?faO2SD2O1SD3O2QD!$DZ$QD2!sg-!,GD$2!#Z0/@fbO2SD4!sU&4!#Z0+!t02AfcO2SD!$iK$D5!sV%22fBfdO2SD6!$E0-QD6!$E1&g00N\!s?,22fCfeO2O1O1SD7Q1NQ8!#pC&9!$<9+eQ9YO3SD8eQD8Q!#@P$!0#~$ff!#@P3!s?0!#@P-!s?/SD9!s9&!#@P0f!sJ%D!sc-!sP%f!#@P1E!sO%g!#@P,!%\s%A8!#~T+AYO2SD:!#=?0k!%\s%!#~Q+p!#~Q/!&pZ'A!#~Q1p!#7f-D:Q2QQA!#~Q1!%7\%D;eQD;!,<o8!$]+1B7!s/'8!$\w&~!$]$/4{Q4|!u]$!$]&$O3SD<!$]1&!ss+D<!$]B1!$]D?;4f6!$]8,!,Mr&5O2!,Mo-6f3!'Xv-!#TxY!,EOF!#]Z+!sS?;!,Mo,17!'YI'!$^>D!#je:!u#V;>!$5D/!$5qACQ3eQ!,FJ'O7!,M<Q8!,M<CC!'Z<0!v&F!$7rB59Q!/aj'!sr`=n!,yX/!&GNH!$-n$!s[+!,HHZ!s+$l!s+$!0#s$^!}B925Q5H!$N/$5O2!#4w,f5!$O0'Y!sC$!#4T$f7Q4?!~M%6!,Fv%26!%-i$!$yY,NO2SD=QD=!#=l1!#=x1!s+$!,Ek@!']P&Jfm!#5F$K!t0%C!s2&Q<Of5!sE,Q22fKfmO2SD>O1SD?f2f6f=fPO;!vN$I!t|%!sP&J!+^U$!#SJ,D!$q^$!$1W5i3k!0X'$!$bo$ki3l2z!$bd$l!s+$!#=a$fO!#;Q,D7O2!,Fv%!%T%$!tG'Dff!tG1O!#O1,!sL+Efg!sL5!#ER-!sO'F!%WH$!$Ym0!#8A0!#Oi,!s]+G!%Hz$!uu/A!#Nv?!uL&A!t,0!#P<1f1!,`k'4!,_|-!tD+Ifk!uL@D!+Xj,Q!#9#8!#8v,!$nd@!$C_b?Q59Q3=!~kJ!$C~,!#G`D!--4\3;!ta,O7SDB!#3$L!~S'6!0_A%QCCQ7!~c/!#BL%!}gAf0!z?,D!0yl-2QD>f7f8fAO!,Jp$!%-F$!0OJ$!0P^-!0am03m3Hp!+34$!+BP$!$`8Ii3n3Hl!}4%ni3o3Hn!#nd$of0O1i3p1s!%1N$3p00!%5]$A1112!~i$3pi3q3Hln!s3$qO3QBE!#oS$r3LO!#H<$ri3s3Hkj!s3$s!'9_$!vU%P!s0$!#_s/Y!|X1C!#6;'MQDCO3SDDeQDD!#_s/Z!#_s/DE!sY+RQDEO3SDFeQDF!#_s2[!sT%G!sT+ZQDGO3SDHeQD!tb'8!&dC+\Q8xO3SDIeQDIQ2M!'V6%Q>sQ2OQ@!#3/0?|Q?}Q?~Q@0!'I9/2MQ8GQ6AO!&?]'GO2Q>!$6M,:5Q8jO!#]B87[!#57-;!,7W,?!#4W==p!#4<?@^!#44<!#]J%f!tE%8!+l[6i!t':;o!s{1_Q:IQ:Gfj!#]1':MO!$6H4eQ2cQ>tf!';%1?e!#px$!$#>+YQCYQ2kQ@pQ9<O2Q9!0?:%QBq!#]?&6Q2nQBq!&>q%Q1D!s3,!#]G-!s;&Q>X!#~E,DQBs!&>L$D!&y|%DJ!s6$!#6R':X!sI'Q!&?N%!#]R,:!sh$!$8:$SDK!x]%DK!#];3!$8]&!&>T'C[!#\i2!$7y%!sE%:<!#]]-C\Q:a!#\l1!$8:&DLeQDLQ2kfz!#Kk1{!#Kk/{!#\c+!s2&SDM!#Ku0{!#\]4D!%c'%DM!#K}0|!sh&NeQDN!#\Z41GQ1If!uz'!#\a-fx!{3+C!#d@'!#\TK!#\,$Kp+01JO2SD!#\c7D!#\c8L!sa$O!#\c9=!&+/&!$8S'v!sl+:!&la'!#\X':wQC@Q:z!{8$!#[zSD!#;@+DB!#[VFCiQ3!$Py+12Z!$Wz$Hp!#cV$pB!#sH~!$~6$=;Q2Qfw!}P&!$5T~!$5T~!$5T/!$L#+@!${:%>gO2O3SDPeQDPeQB>g01LFSDQfY!/_$,B;O2QDQQB:!s;/=O2g03YCQ9wQB<!/_#/A:!&'v$!$~f&e!$~f%6!-_t$O!&%D'T!sD'f^O1O!+Q6+3!vX$!&='c[fZfD!&='/@:f^!'Tq/!%Mf%!%L}30!%Ma2i3t4Hj!xY&ti3u3H!%&Q%u!ul%i3v3Hk!sF%!0{P$!%H/$u!s+$v!uAA3U!#@b$!s+$U!sRH!0++$?QB0!%H[$@:fLQ!+@X-!uQ%U!%O$/!uM,!y2$29i3w2!u>&w!sV$J!%OX83J!sV'x2!+%K%!#q5$X!%P09X!sV'y3Hu!zY%yi3z3Hbk!s3$zi3{3H!0-N$3{i3|1!#A~$!|l%!&<9$Si3}3Hal!tg$}!%Ki@!x{%2:f!0<$$00SDRQ@:f7Q1{f4g02]Rf0!v4'2;!sM%276SDSQ1<Q1<Q@:f;Q1{f8g03P5!0}K&!sW&V!s+$!0}'$<!sB'Q!sb8QP!sbGg02>mSDT!sg6Rk!tKI!sb7TF!sbH1?QDRQDR!se&=Q1{f:g03Uaf3!sK&4!sg&!$U[$;!s+$!&ZI$?!sJ,!so&1YQ!w4%!so+W<!so4!si%B!s+$:!so3!y\$A01!1Q9$D1!1Q9,E129!s1D!1Q9>!#47+5g06GH!tD%!#WX$!%Nz&!#Wu%>f5f!#47&i3~3HknpB013~!v%-Ei402!s>%40i414base!s4$!%[\$;i424segs!s:$2o").
Qed.

Lemma testbit_pow_sub : forall a i n : Z, (0 <= i <= a)%Z -> (0 <= n)%Z ->
  Z.testbit (2 ^ a - 2 ^ i)%Z n = (Z.leb i n && Z.ltb n a)%bool.
Proof.
  intros a i n Hi Hn.
  replace (2 ^ a - 2 ^ i)%Z with (Z.shiftl (Z.ones (a - i)) i).
  2:{ rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.ones_equiv.
      replace (2 ^ a)%Z with (2 ^ (a - i) * 2 ^ i)%Z by (rewrite <- Z.pow_add_r by lia; f_equal; lia). lia. }
  rewrite Z.shiftl_spec by lia.
  destruct (Z.leb_spec i n).
  - rewrite Z.testbit_ones by lia. cbn [andb]. apply Bool.eq_true_iff_eq. rewrite Z.ltb_lt. rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
  - rewrite Z.testbit_neg_r by lia. reflexivity.
Qed.

Lemma land_mask_narrow : forall x i j : Z, (0 <= i <= j)%Z -> (j <= 64)%Z -> (0 <= x < 2 ^ j)%Z ->
  Z.land x (2 ^ j - 2 ^ i)%Z = Z.land x (2 ^ 64 - 2 ^ i)%Z.
Proof.
  intros x i j Hij Hj Hx. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  rewrite !testbit_pow_sub by lia.
  destruct (Z.ltb_spec n j).
  - replace (n <? 64)%Z with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - replace (Z.testbit x n) with false; [destruct (i <=? n)%Z; reflexivity|]. symmetry.
    destruct (Z.eq_dec x 0) as [->|NZ]; [apply Z.bits_0|].
    apply Z.bits_above_log2; [lia|].
    assert (Z.log2 x < j)%Z by (apply Z.log2_lt_pow2; lia). lia.
Qed.

Lemma mkAnd_denot : forall segs E base kn a b,
  know_ok segs E base kn ->
  edenot E (mkAnd kn a b) = alu64 ALU_AND (edenot E a) (edenot E b).
Proof.
  intros segs E base kn a b Hkn. unfold mkAnd.
  destruct b as [k| | | | | | |]; try (eapply mkAnd0_denot; exact Hkn).
  destruct (narrow_mask kn a (k mod two64)) as [m|] eqn:Hm; [|eapply mkAnd0_denot; exact Hkn].
  rewrite (mkAnd0_denot segs E base kn) by exact Hkn. cbn [edenot].
  unfold narrow_mask in Hm.
  pose proof (ctz64_sound (k mod two64)) as [Hi _].
  set (i := ctz64 (k mod two64)) in *. set (j := Z.log2 (k mod two64 + 2 ^ i)) in *.
  destruct (Z.ltb 0 (k mod two64) && Z.eqb (k mod two64 + 2 ^ i) (2 ^ j) && Z.ltb j 64)%bool eqn:Hc; [|discriminate].
  apply andb_prop in Hc as [Hc Hj64]. apply andb_prop in Hc as [Hk0 Hpow].
  apply Z.ltb_lt in Hk0. apply Z.eqb_eq in Hpow. apply Z.ltb_lt in Hj64.
  destruct (xhi kn a) as [h|] eqn:Hx; [|discriminate].
  destruct (Z.ltb h (2 ^ j)) eqn:Hh; [|discriminate]. apply Z.ltb_lt in Hh. injection Hm as <-.
  pose proof (xhi_sound segs E base kn a h Hkn Hx) as Hua. pose proof (u64_range (edenot E a)) as Hr.
  assert (Hj0 : (0 <= j)%Z) by (subst j; apply Z.log2_nonneg).
  assert (Hp : (0 < 2 ^ i)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hij : (i < j)%Z) by (apply (Z.pow_lt_mono_r_iff 2); lia).
  assert (Hpi : (2 ^ i <= 2 ^ 63)%Z) by (apply Z.pow_le_mono_r; lia).
  apply bv_eq. rewrite !u_and64, !u_lit64. unfold two64 in *.
  rewrite (Z.mod_small (2 ^ 64 - 2 ^ i)) by lia.
  replace (k mod 2 ^ 64)%Z with (2 ^ j - 2 ^ i)%Z by lia.
  symmetry. apply land_mask_narrow; lia.
Qed.

Lemma mkAndK_denot : forall segs E base kn a b,
  know_ok segs E base kn ->
  edenot E (mkAndK kn a b) = alu64 ALU_AND (edenot E a) (edenot E b).
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#/$up%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g00;fS10g01^gO1g01_fg01@lS11g00_dS12g004DS13Q!s%1g004iS14O1O1S15O1S16O1!s4%7O1S18O1S19g01a@Q11Q12Q!sG'pB1000Q!tE$ab!tE$c`S1:Q1:g01e;f5f4f3f2O4!s8$00OS1;Q1;g00MaS1<g007ZS1=g00:<S1>f1O2S1?g00F>S1@f1g00i_S1AO2O2S1Bg00DYS1C!si%d>S1DQ18g01i\S1Ef9f6O2O2g00fiS1FQ!sD$Q!s?$3O2O2f2O2O3S1Gg00b<S1HQ19g02^mS1Ig03XWS1JQ1Ef:f4O2!s/$g02Z`S1KQ1Ff3g00N<S1Lf2Q!t`%O1S1M!sy%NQ19Q1CQ19f0Q1IQ!so%;f8O2S1O!s2$Q1Kf3O1O2O3O3i201bpB0120g00mES1PQ11f0O1Q11f1O1Q1<!sv$1f2O1f1f0O3!s6$;Q1D!vq$2!s/%!sv$S1Q!wQ'!sI'2f1!sI%2f0O2!sc&1f3O1!sA$3!sV%S1RQ1Q!sB&4O1!t$$!sB&g05kWf2!tJ%f0n20010!s#$12!s-%0i212b2!u=$1i222b1!s2$2i231n!s1$3Q!uO5RpB1121!s+$2!s+$3f0!wp$!vV,5O2S1Sg00dhS1T!sC$Ff4Q1Lf3!wC$S1UO2S1VO2S1WO3S1X!sd'OQ!sV$f3O2S1YO3S1ZQ1H!v4$!y$+SO2S1[!s4'WO2S1\O2!sJ$CQ1;f0!sA'!t_'<f9O2S1]!t&&4O2S1^O3O2O3i241z!ub$4!t64OO2S1_!s4'YO2S1`!t6-!sP-Ef<!z{%S1a!s:'!um'5Q1Lf4!um&bO2S1c!z<$2f0O3!tH1LQ1V!sO$!t21af0O2!t<-]O2S1d!s4'^!st$!sp2U!sh2!t&$c!{_&S1e!s<$d!yr%!ut4[!|O%!sg+eQ1Ff0Q1b!sT,g01BdS1fQ1S!{S&=Q1>Q1[O2Q1@Q1[g003IS1gg003fS1hQ13Q!#4S&iQ1hQ!#4K$jO2S1k!~U&2ES1l!vI$g006KS1mQ1iQ!sJ%n!s}$>Q1iO2S1o!t>'!sB$p!sB'kO2S1q!|&'r!s/'s!sT'!sb$tg00PeS1ug00QAS1v!t3%!|d%!{}%52Ha!u^$5S1wQ1tQ1u!si'!t1$x!t$'y!{f$5S1zf1g009=S1{g012VS1|g05?G!tE'O2Q1oeS1}O1S1~Q1rg00:ZS20g00;:S2!|h$0Q21O1g00<FS22Q1;!s3%dS23!s3'=BS24g00=fS25!s;'>QS26g00?0S27Q27g00?PS28g00@0S29!#6n$@[S2:!x>$>O2S2;g00A>S2<g00_AQ1;Q!sD&iO2S2=Q18O3S2>O4g00AeS2?O7g00BEQ!tF&Q28O2S2@g00Bgf0f2Q1{g00CYS2Ag00D9S2BO2Q1CQ!s6$E3f0f2O2Q2BO3dg00E_!tZ%f1O3O4S2Ci264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q1qf0i297__arith!s<$9i2:6__sat3!s6$:i2;!s6%2!s6$;!s<%!yF'AO2S2DeS2EO3!{'-b!{'&b!|>&!|%+f6Q1Lf5!s_&FO2S2G!~m9>f8!|x$2H!}r+FQ2Hf7O2Q1Lf6!si&IO2S2J!}96!sq-=f7!sq%Kf6O2Q!tE%L!tE+f0Q!sh/{!x8$L!tB%2KQ2GO2g06HcQ2Kf6Q2FO3O6Q1LQ2G!tR$g0194S2M!s6%g03:@S2N!v$&2G!v$%!sR&!tB$;!vG-Ff1f0!}s%2FQS2O!s?%!#:}$?O2S2P!#:w%2OQ1?!sD&0O2S2QO2!sl,2f1O2O2!|d&2RQ2P!sC,3f2!sC,g03Fl!tD%!#:r8!#='$i2<1!}x%<!u'&2!#:U$0!s+$<f0f7Q2Ig00P4S2S!wV&!tn&6!ti,!wk$T!s4'Lf8!s9&U!t^'!#=N&nQ1sQ1wQ1zg00QeS2Vf9!v~&0RFS2W!y:'AQ1>O3O1S2X!x-&:g00R_S2Yg005NS2Z!#5V$2lS2[f:!zA+L!s2&S2\O!#={'Q1l!s=$!xf$|g013<O2S2]Q!{<$^!{</2\O2S2_!x=$\!s|&g00ToS2`g00UKS2af;!t1&beQ2bf0Q1uQ1tf5f0f1O!#>g$<S2cQ1tQ1x!vh%S2df6Q1}O1S2eQ1rp-0p-0!w8$!#4}$!#5,,JPS2fQ1;f1O2S2gQ!#5,+JnS2h!#3`+6Q27!s%$8g00XNS2i!sB7Q24!s=99!tM$;g00KRS2jg00L9S2k!wF$4O2S2lO4Q2?O7S2mg00Y2S2n!sp7f3O6S2oO7S2pg00L\S2qQ27O1g02GM!tJ9mQ!sr:4O6S2rO7O8Q2@Q2C!#5=$!#51$!#5$$i2=4__x!#Bc$=i2>4__p!s4%>i2?4__p!wJ%?!w',1<Q2Q!vn%s!|s%f3!zZ-12=!s+$>!s+$?f0!{1,@!xY&t!~A$fA!s5$fAf?O4!#6I&@!#69$!s6%@!#6O&A2z!#6k$AQ!~O+=O2S2!#;j'Lf<!t'&vO2O2ei2B2H1!sZ$Bi2C2H0!s2$Ci2D1H!s1$D!t'%!t7%i2E!tG%5!s6$EO!#7r$Dg03a<Q2G!}d$g03GQf6Q2FQ2S!#79'w!t^&5O2S2xQ!}q/7!{Z&!}n/S2y!}q/Q2V!~@+zQ!}W+9Q2YQ!}M$Q2[!~5&!}H%!s2%S2{!}H,S2|Q1l!s@$Q2^O3S2}!}:-{!#6N%{!sk&S2~Q2`Q2a!~;'30eS31Q30!}3%2cQ2dQ!|g'!|d6Q!|U,Q!|P9Q2pQ!zu&Q2m!z<=!z4%!z+%S32!t='sQ1?!ye5S33f0Q1@!y\&f@f>!wl&9!yC/!y=&!wZ%<O2S34e!xu%!xo%!xj5!x`%Q2wQ!wa3zQ2|Q2}Q2~Q!v?9Q32Q!te&Q1Lf?!vo&!y1%Q35f:!tqCQ1L!#5X&36O2S37!t|HO4!t~X!}x'!#6$6VdS38!sA$fQ1;f2O2S39f1Q!#DD%O4S3:!xfD!#639r!#66AlQ2<Q!#6+%!#I&%2S3;!#61&3<O7!yg+3<!ygCi2F4__x!#4g$F!yu%!up,1<f2Q1@!#9V$!#47$1f2!#4o5F!z6%!#4o&f@O2S3=Q1A!z9$4!xF=@!#4:%!x8I5O4O3O6i2G2H!#D`$Gi2H2Hx!s2$HQ1_f1O6Q1`g01LFS3>f3O!s7$\Q3>Q1V!s3%!#C@$ZO2g03YCS3?Q1OQ1YO2!sC,XO2Q3?Q1SQ1WO2O6!u9&DQ1CQ19Q1N!#Qs+:!#Dc$Ef:Q1Kf2!#W%$S3@O3e!#X3%6IGS3Af8f4Q1MO3O2S3Bg06JaS3Cf;f:f9!sB&f5O7O6!#LH$i2I3HM!#9U$Ii2J1k!s1$Ji2K2!s=&Ki2L1x!s1$LQ1:!wz'BQ1G!tv&3BQ3@!#5Q&!w{-J!s+$K!s+$!sa%!sd/!#X3%!#F^%;f4!xj%!#Fr,;!#[8-!v2'Ef<Q3Af:!u]+!#U7-5!vB%<!vB-!tfE!s~'8!tq%f1Q3Af7f2f5O3S3DQ3Dg0276S3EQ1:f2Q3Af9f4f7O3S3FQ!s%;!sr%0!s-&8Q3Af;f3Q1K!uY$Lf1!#3i%GQ1Lf0!s3&HO2O1S3IO3!sV%6f9O3S3JQ3Af=f8f;O3S3KQ!s%,Af>f9f<O3S3LQ3Li2M3op0i2N2a0i2O2sxi2P2loi2Q1ei2R1in01!#GM$81012J101233012M12N122!s1D4012O12P12312Q!s4&J12R12!u'$:f5f8O3S3MQ3Af<f7f:O3S3NQ!s%,KQ3Ki2S2b0i2T2m1!ta$S!ta'T!tapi2U2op!t0$U000:0!s#51Q3Fg02>mS3O!xP%!xv'!x~+J!s%$!xn'K!s%3!xZ1<Q2AQ1:g023cS3PQ2FQ1gQ1iQ1LQ3GQ1jO2O2S3QO2S3RQ3Af?!y-'g00iBS3SQ1AQ3QO2Q!y#'T!y#%?f:f=O3S3Un!#La&!x9$Q3UQ3AfAf<f?O3S3VQ!s%,AfBf=f@O3S3WQ3Wi2V3op1i2W2a1i2X2i0!y$-1!y$/V12W121!s1D!wE;X!y$$LQ3Af@f;f>O3S3XQ!s%,VQ3V!tJ$2!tJ'R!tJl!zL%!wf&!t3$M!xl4!v`&!x8-LQ3L!zK14!t`%1!z&$L!z5,W!s1<!t`AMQ!{p6Y1m!tD$N!u~'Y!{i/W!tDe!#4N5!{x+8!u~'!s#'!sF$MQ3M!sI$<!v$5U!v$$S30!s1$N12S!s<&N!s<1!tb?!#7]-8!#i\$Ef8f4!#jw&Z5MERGEpB112Zf3Q1;!#93><Q1Kf4O1!#983<!#98+S3Y!#9;-=!#6_$!#;r+Z!t_,=Q1Kf5O!td&=!#9C'S3[!#9FE3C!#<Z%7Q1Kf1O1f5f4O7pB012Z!s+$4f0O1g0000S3\!uN@g02]RS3]!uS+!u;-!u$13]!u$&!trS3]!tr8Rf0O1!#5I$!#=PA@g03P5S3^f6!sl$3S3_!wO4@!wO/`!wO/A!#5/$!wO,a!uM,AQ3^f7f6!#<x$b!wV%A!wV-c!ubGE!u4?BQ3^f4f7f6O3S3d!u/4B!u//e!u//C!#6q$!u/,f!u/,CQ3^f5f8!#>c$g!u/%C!u/-h!#@#N?!#9q%1Q3Af=Q3^f1f4f3O3S3i!#>Q$jQ!s%;!#:1$3!#:9'!w3$6Q!#?I&?Q3^f3!w$'kf=!s=%AQ3g!#9A$lQ!s%,A!vL%6f9!#=x$m!#9M$nQ3n!#?<~Q3Af>Q3^f2!yv'of<!tv%@Q3d!#9O$pQ!s%,lQ3l!#7m,1!#?:r!#?4@!#51-?Q3i!xk%?f;O2S3q!xf&!#5+%!zV=AQ3^g02b?S3r!we's!z\4A!z\/t!z\/B!#<e$!z\,u!td,BQ3^Q3r!{['v!tp%B!z]-w!#3JH?f>f=f<!su&3f2O3S3xf:f9!#3R&!uYFfWS3y!uY'z!#5<$!uA,!u-5y!u-'{O2Q!txWy!tx'|!txRk0S3}!tx'~!txE}!tx&40!txZ}!tx&41!txQ30KS42!tx&43!txD42!tx'4!txY42!tx'5!txR2YS46!tx'7!txE6!tx'8!txZ6!tx'9!txR7LS4:!tx';!txE:!tx'<!txZ:!tx'=!txR;@S4>!tx'?!txE>!tx'@!txZ>!tx%!tuQ1O;S4A!tu'B!tuEA!tu'C!tuZA!vo'D!voRD_S4E!tx'F!txEE!tx'G!txZE!tx'H!txOQ1J!ts'I!tsD1J!ts'J!tsK!#D6@C!s|&8f4O3S4K!#:K3C!#:K,4L!#:K-D!#Q]$!#:K'4M!t{,D!s}&9!uO%N!#:K$D!#:K+4O!#B&N@!#A@%!#U3&=!#;n$7!#AH'@!v;+3O3f>!s;%BQ4Nf@O3S4PQ!s%+3A!uj+:f6O3fAO3S4QQ4Q!#AD~!#C<&!x[%2O3!#C:+4Kf?O3S4RQ!s%,PQ4P!#AB~!#@|-!vY'5f1!#`#$Ef@f<O2S4S!#A,,!$##$!y^=!x_+!#O;&3!y`4D!y`/T!y`/E!w\$!y`-U!tm,E!ws'!#OE&3S4V!tu%E!ye-W!{pJ!#BH+!y`%0!wK$f8!#`q&U!#Z\%!#Gx'!|+%!$>@&3S4Xf!sC&CQ4Vf3O3S4YQ!s%+3A!v%+;Q1Kf6O1O3!|j%ZQ4Z!yz~!xC0!#33'!vA'!xH&B!$8E$O3f=Q1;f2f8Q1Uf0Q1lf3Q1AQ!$/t$!$;R1EfCf8O2S4[O2S4\Q!$;P/f0!xS29O!xO$]Q1bO2S4^O!$:=?4]f0O2Q!sM/{!sA'\Q1UO2S4_O2Q1`Q!#kx+!t;%!ub$4[Q1Y!uT$3?!s3&2O6!#5<44X!zN$4_O3eO5!t9$J!#S3$\Q3CfDfCfBfAQ4XQ3]f0O1f>!#7f%3!#SY03CfHfGfF!zV+<Q1Kf7!y1%`!#L^$1f0O3S4afB!sj&!$B:%!s+$U!sG'!sz84`g03QPS4b!sn,c!snCO!sn:RkS4d!sn,e!sn[TFS4f!sn,g!snB2A!vs$\!sq&JfIfHfG!vM&>Q1Kf9!vM%hg03UaS4if3!sc&4S4jfD!t+&!$2-$!y,%P!s+$O!sO,!t4&1;!x/&!t4'!s{$W<S4k!s{/l!s{+!su%R!s+$J!s{3!}T$Q01!#6q$4!}T+U12<120!s1D!}T?!t:$!#ZD$T!z7'!#6NG!#\6%!#6N$!#66,!#5{8!#\@%3O2Q!#5jG3!{^$f@!#:<+!#\J%O3f=f<!#@S&!vZ%!#\LKH!ss&=Q3_!#8X5H!#8X-m!#8X-IQ3AfG!#8X,n!u[,I!yY+3b!#4~&I!#8Q,o!ueIFfEfD!#>B+!#YA$2f!zP$pO3fAf@!ul'i2[2m!{E%[!x$%!{Q2!v&Q4b!#_S'4q!x?'!uu,!ub94b!#_2'4r!xF%!u_Z4b!u_,s!u_1!uY?O!uYPd!uY,t!uYLd!uY,u!uYad!uY,v!uY{f!uY,w!uYLf!uY,x!uYaf!uY,y!uYL!#7:-!u\>J!t5&?Q4i!u#%f4O4S4z!}{6J!}{/{!}{/KQ3AfI!}{-|!v1,K!t0&@Q4if8!v3&4S4}!~0'K!~0-~!vAI!#=#24i!$]R$f1O4S50O3fC!#:Q'!vC%Y!s+$!#9QF!vKIk!vK-5!#7R'!v3,!ux:k!ux-52!y,%!uj[k!uj/3!uj6!#;@O1!#s<+<120!s1D41!#;@/1!#;@-f0O!#>g$!#F|$<010:01!s$5!sN,!wj-L!{/2!#oBGQ4q!#SP$!#nr+!#n_04rO2Q!#nFHC!#U7$f;Q4sf9f8!#8j+\2a!#8j$\!s+$W!tx3O!txHt!txBu!txLO!t8?BQ4d!#p@'5!$1+$!#p$,!#om04d!#om'55O2Q!#o_SO!#T[-4!s-+3Af?!#7J$6f5!#Rb$S56Q56!$'++AfAQ55f?O3S57Q!s%2!sn%!$'8&@!$'8$Q!$&m$Cf3Q!$&P&!u8$7f:f9!#U6%58!$&Y158Q3AfEQ4df9f<f;O3fCO3S59Q!s%+3AfFQ4df:f=f<O3fDO3S5:Q5:!$&X~Q!#W]$d!#qe&f@O3S5;!#Pe$4df8f;f:O3fBO3S5<Q!s%,9Q59!$&u~!wK+!$&uA!wu,;Q5;!$&u~Q3A!#>z$!#sg%!#sd+54f>O3S5=Q!s%,!u1+!$'5{A!#A5$!#x3&5>f;O3S5?Q!s%4!$'L<!#Tq-?Q5>O2Q!#t'N4dg03eYS5@!|o%O!#b,?4dQ5@!~p%!#b&j!sy%!$;l$5!$MA$!#aj,!#aW0!sR%!$9,$5BO2Q!#aI`5!xj%!s|%3f6!#a=$S5CQ5C!#3e-BQ5B!|d%DQ!s%2!#3e0A!#3e/D!#3e,!u2'7!}A,E!#3f2E!#3F&Q5@!$=B$!#3G$FQ!s%+3AfG!sG&:f=O3fEO3S5GQ5G!#3h~!#5v&Q!y;$!#5w'H!#5f&Q5@!$?Y$!#5g$IQ!s%,FQ5F!#3j~!wP+!#3jB!wz+HQ5H!#3j~Q!#:P%Q5@!$DH$!#f5+5A!#:C$JQ!s%,!u2+!#3ky!#f50!te%1f4!#Dg$S!#3-0!#f+A!sc$!#f&%f8O!#V\A!sT+5O1f9O!#V\K!#36@F!s~,6O!u>$S5!#n?4F!$J-8G!zo$!$J-5G!s|,7O1f5O3S5L!#Jz$GQ!$J@VC!#3p'!#=3%!vX-2!#=9&MQ5M!#3m-DQ5K!~y%NQ!s%2!#3m0C!#3m&PQ2U!$D-%AfF!#3u,!vE-8O1f6!#3Q&O!#3z2OQ3AfH!sT,:!xI%fFO3S5PQ!s%+3AfI!sL,;!xA%fGO3S5QQ5Q!#4+~!#3l$5L!#3c$R!#5Z,!#aN%f7!#5_&SQ!s%,PQ5P!#4$~!wc+!#4$B!x5+RQ5R!#4$~!{8/C!v@,3O1!#q]+Cf?!{0+12Zf5!~TB!|$1Q!#q_;G!#U0,5!#q_/H!zZ%!#U0'5!#3+,H!ze0!#33%!ty'H!#U++5V!#N5HE!#k[$!|~0Q!$B:$O3f@f?!#R</4!#e&E!uv2!#e//!u^-!uK>!#e4,!u=`!#e9'!u=3!#e9LK!}x0!#e>8K!x7/W!x7/LQ3AfJ!x7-!%0S'EfL!t$,<O1!#eC,L!x3-Y!utG!$Bb?M!t5,=O1Q3dO3S5Z!u:4M!u:/[!u:/NQ3AfL!u:-\!u:,N!t',>O1Q3gO3S5]!u=%N!u=-^!#8WNJ!$Bp-!#6f0Q3iO3S5_!#6j$`Q!s%2!#89$!$Bn&G!#8A,v!#8A'Jf6!#8A'J!wI2kO3fHO3S5a!#8B2a!u{$Q5]fJO3S5bQ!s%+3A!w%/?O1Q3mO3fKO3S5cQ5c!#85~!#9Y4Q3o!#9Z$Q3AfKQ5ZfIO3S5dQ!s%,bQ5b!#83~!wU+!#83@!#6x-JQ5_!yK%JfF!#6j/!#NH?!|P3s!}R6L!{>/!$K%/M!vA$!{>-!#Z:,!|C3v!}R'M!{;-g!#4HH!#v1'!sx'9O1Q3xO3fE!#v,'Z!u]O!#gL&!uE-!u2?{!#6F$!t|`|!t|]~!t|P40!t|e41!t|\43!t|Q4!t|f5!t|]7!t|Q8!t|f9!t|];!t|Q<!t|f=!t|]?!t|Q@!t|M!#?W@!#<A2^Q4>!$>5$O3S5h!#573N!#Nv8OQ3AfM!#Nv5O!t-,?!t-+9f5!t-%!$SW%OQ!#O$V!$kr&!#[r&H!#<o+1Lf=!$q=$5j!#<y'Kf7!#<y'K!vn1!$G`&3O3O3!#:b$k!#=&2k!#<j$5i!#<[$lQ!s%+3A!ve/@!sv+:f6!sv$LO3S5mQ5m!#=3~!#?G6!tT$6f!$8%$H!up%LQ5h!#?<$nQ!s%,lQ5l!#=<~!y%/!#Fb2!tt$!$?N$!#;=%KfG!#=,/!$?MB!y{9Q!#Ly'!#=>4O!#=>-o!{0/P!x=$!#=>,p!u0,P!xT8Q!#M''3S5q!u8%P!{8+S5r!}[J!#>h+!{6%0!{60!%?b%5s!$t/+1U!%L]$5tO2S5uO2S5v!xQ$!$@G'!$t,$5uO!$t,&O3S5w!xu%!~V7Q!$@_&O3S5xf!sU$y!{o3y!{W%5q!#j0$zQ!s%+3A!wQ/A!s~+!$A&+!$A+%5{Q5{!{t~!z-0M!~J8!wg'!z3+M!$A;'HQ1;Q5tQ1;Q3PQ35!w8%!%FV$!wZ${Q2A!%I<$CQ2AQ3PQ2t!sK&1!ym$!$&{%!sE+1LfB!x-&|!sO&3!sO+!xg+S!x_%!#KP$Qf=!x30!s\%4O2S5}!%Ik%O!$EI%Q!uW,C!uW+=Q!#R<$!x:%~!zc+!x<1!vF/SQ5~!v%%S!sT'!$qx%]2Hm!zg$]f1!uK0!%>b$S60!tm&2O2O2S61Q2BO3!}e'<!sY+f1!vT$!sC%C!$EA$!%]Q+62!s;&1!v5'!s[%!%^8$2BO3S6!sR&Q6!sg'!%]v/2Jo!t1%f1!%J$;!$+S%!tk&6!%]F$Y!s+$3f0Q1LfC!uK&4Q5}f1!ty'Q!s6$O3Q1lQ2{Q1jQ2S!%>,%!%40%9O2S65Q2TQ37!~M/Q2SQ2\!}a$Q2_Q1p!%9R'Q2v!}x%66!%J]12SfF!t&/FO2S67!%@M/H!tu&8!%K@2mQ1iQ66O2Q!%Xd+LQ5j!t9&9O2!%RL&!#3O&5s!%$X%!sq3!%X6$v!%%#&5!si&:!%Xi+!vl$5!%X`0!s}$6:O2S6;!%7`/5Q2V!t;'Q!%Lp+jQ1>O3S6<O1S6=!s<&35!%BC&jQ2[!tJ'O2!t#$!xa'Q1l!s@%Q2]!uK'!tp$>eS6?O!%L[,6:!um%6:!sn'2`Q2a!}o$!sX$@eQ6@Q2V!{:&!%Cs+B!%Cs/!}}%O2Q5|!tU0!s?$Q!%Mw05|!tB%5|!s['!%C`$!yw'AeQ6AQ2VfO!tA2P!tA0P!sd'1L!s2&S6B!tK1P!tK56B!ug&B!tK1Q!sh&CeQ6Cf!%O7&;!%O7-!x<$=!y801LfI!s_&D!vO&E!yE&12<f<Q1}O1!tH'EO2S6F!y{31LfJ!si&G!z,2!%FB4!%@d$!%@_+!%O>@Q2<!%]B&!ti$H!%@%%!%?o:Q6>f!%K8$9i2^!%Jy$!%KT$^i2_!s6%!sF%_!%>t%6>ei2`2H!sg%`i2a2H!sy%ai2b2H!%K_$bi2c2H!%=O$ci2d2H!%E6$d!%>w$!s+$!%?W4!t2%^!s+$!%\}%!s+$@!x=%2xQ1@f!{e+!~=$f6!$Ro&L!#3a&S6IO!#6?&6Q6IO3S6JeS6KQ6JQ2S!%FE&6L!#3X%;O2S6M!#3X+5j!%Lx16N!t:&8O2S6OQ1oQ65!xC/f:!#372S6P!#3:-f;!#3-2S6Q!#314!tY%R!#300S6SQ2S!#33&S6!tu+sO2S6U!#6D0!}z'V!t]3WQ2S!z4+X!up&JO2S6Y!#6J/L!sI&ZO2S6[!sj1\Q2VfK!sG&]!}[,L!}[0L!|t'6Z!}Q,S6^Q1l!sB$!%Oa$6_Q1<Q6[!}O$Z!sY&S6`!}R&M!t4&aeS6bQ6aQ2V!#33'c!tH,D!tH0D!~}-!s2%S6d!tR/eQ1l!s@$!tR&f!#3',dO2S6g!t]$d!t]+h!t]&E!st&ieS6jQ6iQ2VQ1L!#:7%S6k!w<&lQ!#7['1Lf!%aO$S6m!#7e/6m!z~+L!s3'S6n!tu/oQ1l!sA%Q6?O3S6p!tv-n!#4{%n!sm&S6q!#7g%68!ss&reS6sQ6r!#5&'=!%];/6t!#5,1fGO2S6uO2S6v!#4u$S6wf>!%]P$6x!yC&!sK$y!{]0HO2S6zO2S6{!u2'|!#4pg=!#4eB1o!#4e&!#3,,!#39$AQ1o!%L@$`!s+$a!s+$b!s+$c!s+$!#43Yi2e6heq_i'!s6$eQ!#3X$6LQ6NQ6OQ6PQ6QQ6SQ6TQ6WQ6XQ6\Q6]Q6^Q6_Q6`Q!{0%6cQ6eQ6fQ6hQ!yc%6lQ6oQ6pQ6qQ!x#-6tQ6wQ6xQ6|!%Tn,fI!xT$fIfCO!%Tb-!uy2!wy$EO2S6}!v'x!s+$eO4!x~0!&$2%6LGQ1if7Q1j!#7C+36!z\&~!#7C'7Q6~O3S70eS71Q70Q2S!%^\&72Q34Q2TQ6U!#42/73!#71%9O2S74!#C^'f:O2S7!#7;&!#6A/!s]$6!#74/<!#74377!#745<O2S78!#74179Q2S!#D/'7:!sX&35O2!#71/60!}W&!tW1;Q2S!#6B&7!~3&fKO2!#7'/!#5T%7=O2S7>!sg1?Q2V!#7L&7@!#5a+M!#5a/M!#5a&7=!#3`,7AQ1l!sB$!#5W$7BQ1<Q7>Q1@Q7=!#5L&7C!#5L%N!t4&DeS7EQ7DQ2V!#6V&7F!tH,E!tH0E!#7',!#65%7G!tR/HQ1l!s@$!tR&I!#53+7!%pb%7G!tZ+J!tZ&!#6i%7KeS7LQ7KQ2V!#6<'7M!#6v+68!#6l08!#6l-!#5w%7N!t^/OQ1l!sA%!#6l$7P!t_-N!t_&N!#6l&7Q!#6l&!#D+%7ReS7SQ7R!}k+!#6['6zO2S7T!#6Q%7UQ!#6J'HO2S7V!|J0IO2S7WO2S7X!th'Y!#6Ja!#D6$h!%]>&7Z!#6ZI@!s['!%{7$7[!#6j=7[!#3e}Q!~u%72Q73Q74Q76Q77Q79Q7:Q7;Q7<Q7?Q7@Q7AQ7BQ7CQ!ze%7FQ7HQ7IQ7JQ!yC%7MQ7OQ7PQ7QQ!ws1!w\%!w1d;Q2jQ!#H<'S7\!v|=p!#:X>p!vl~!vl~!vl3!%kW\!%eo9o!%eoF!wF-]!%e_,7]!%lHI7^!%s@'f1Q1@f!#7i&Q1@f1!s2$!#8Y,!%l]&7_f0Q6YfJfD!#=#>@fF!sh$!#<|~6!}r$gQ1i!%dF$kO2f;fA!#^v/8O2S7`O2S7af9!#=5+!%tG$kO2!#5+%b!#=<'8Q7bO3S7ceQ7cQ2Sf=!sN%2uQ1x!#:R+?!s<$!#Yx6f:O2Q1oQ6M!#5G%78!#YT<f=!#YHDf=O2S7d!#YG2SQ!%wa$kO2S7e!u>$!#7m&e!#=31!#bd$!ud'!t\3!%ni-SfN!sO&=Q1>fNO2S7f!uo0P!t@&gO2S7h!sp0!#Ww$k!#[%/k!#[%$7iO1S7j!#X52k!#X5%!vi$Q7g!#X'3kQ2]Q1qeS7k!#Rs$7hQ1@Q7g!sZ'!#X&'!tc$leQ7lQ2VfG!tV%!t@+H!t@0H!sd'!#_4$!sa$m!tJ1HQ1kQ!tC'!vu&m!#;d%m!tK1I!sh&neQ7n!#MA%J!w5,!#M;/K!sR&o!#=M/7o!#=M,!s3&S7p!#^,0!s>$Q!#]s07p!ta&p!sg'!#=D$!#R8$!{E,qeQ7q!#M6'<!#M6/7rQ2df=!#Lm$7sQ1rf3!sO&B!sO1!#M_3!y5$uO!#[S&C!sj&vQ7f!#>'/OO2S7wO2S7!&;5%!#6+Y!%t[E>!#5j'y!%{2+!suW!#NX$!&+M'7z!su,!&,YWQ2jg016gS7!&6V$>Q2lO3S7|!#@-'!sf?7|!uT0O7O8!#84B!z0$@f0!z0&}!wX%f1O2S7~!yY,3SQ1kf2O2S80!yc%8!sY%!#3,0!#8R$f!#l^&PO2S81fHfI!#8S&i2f7__sat7!#>-$fi2g!s7%6!#8o$g!s+$Ai2h!s=&!t|%hi2i!s7&!u;%i!sN%!tp2Q7WO2S8!#:<$Q8!#8<$!#9U[i2j!tB&!#`N$j!tH-hi2k!sC&8!s7$k!s+$!u5%fi2l!u]&!#an$l!s+$e!}I-a!}I&a!#IK%eQ!&Pm%6LnS83!&JW%GO2S84Q1IQ4>Q1EfWfAO2S85!sE&<O2S86O3S87O2Q19!#3H&DQ18!&I91EfXfBO2S88O2S89!#;D/9O!#qO$8:O!$rN$0!t['5C>Q85Q86O2S8;!t02Q!tu+HO!&PD$2Q!si2!#b`$Z!sV'4O2S8<!ta'TQ18g00gGS8=!sH'5O2S8!#:+$!s7%!tH$?!#4O$8@O2S8!#Lr$8!uC$!#^<$!t6$C!%8e$!tO+!%8I&6m!sE+!t[%f0!tO/Q8=Q89!t?,!uG%=!#6e$!#hT%!s3%A!uU/!&MX,8A!tS1!ui&6!wH&!s]82v!sU5!sr$!t[&!#BC%S8D!si&!sp<7`!uU6!so'!#r'$!se?!tW/69Q8D!sF,{!s:$6O2Q8?Q3>f<!%;M$!#A5%8@O3Q1fQ88!&NM-8!#sD%89!#<&'!z='YfC!s7%;!tI'[f0Q6;!vX578Q3H!u$'1Ff1!zk&78O!&Q/-2Vf0Q6R!#C4&!t6'ZfD!y7%EO2!y+,EO3S8FeS8GQ8F!uR'V!sH+<Q6VO3S8HeS8IQ8HQ2S!#z[&8J!#@t%!s3$K!#W9+64!#Wm18L!#Ca%>O2S8M!#Y}+?O2S8N!#;2/!{0$O!sg3!#j=0A!#Z/38!#j=6!tf$!#j=28SQ2SQ6d!y]&TQ6g!#Z#0!#et%8!&E/1S8V!#Cq2R!u~&W!uD&RO2S8X!#Z9/T!sI&YO2S8Z!sv1[Q2VfS!x;%!#Xl'T!#Xl/T!zb'8Y!#B=0T!#tf-8Z!yp$Y!sS'!#B5$U!tI&\eQ8!#b76!#BG$!#ZS%8]!#BJ4!#v[$S8^!#BJ/8^!#BJ,!s3&S8_!#BJ0!s>$!#BJ18_!{h&_!#BJ06B!sj&`eQ8`!#BC$7rQ2dQ!#B',!#Ar4!w3$a!#Ar&S8bQ7vQ8X!yb0SO2S8c!x6'S8dQ!#AnW!#@J+g00YVS8e!#B=Vg00WgS8fQ2!&7g'8gO6S8h!#?pHQ!&Nn%8i!yA&1Q1>O3g00[AS8j!#?S=TO2S8kfMO!&6F$!#?5$f!#=+,A!#=O$!#=[,A!#KI,!sj$MO2S8l!#KS$8mO1S8n!#QQ^!#>o/!s+$!#>d/!s+$!#>Y%i2m6heq_u!&8H$!%8%&;f0!zV&6R!#60%R!zU&!s2+O3Q1lf1Q78f5!zI/1L!s;$O2S8o!zS&o!#6C%Q!&Sx+[f2Q7dO2S8pO2S8qQ1=Q8p!#Cq$rg01FA!sG$!#51%=O2S8s!#51+>O2S8t!zM0?O2S8u!#3]2v!#51/@!#514!&^50!#5r/!sF$x!#4F/1~Q1rf4!#Ji$8y!t\&!$$b%!tY+CO2S8z!|$,{!#mI-!#:A$S8|f9!&C01!#V>$!#VP$!#V\5Q8sQ8vQ8wQ!tc7Q8yQ8{!}9cQ7z!|>G8iQ7~!{t8DO2S8}f=!{t0!uOBS8~O4g01Fb!xa$f2Q8~!ucG!&B='g00FZS90Q21g00HOS91g00I;S92!sD%\GS93!s1%]0S94!s]$hQ!&sj3!s%~!s%f7!&t|$!s$~!s$92S95Q!v^&1GNS96!s1%H7!vf$4g01HXS97!w#%^BS98!w#'4O1O2Q14Q!s9&>O2S99O4S9:O3O2g00GfS9!x2&1GS9<Q9<g001fS9=O1O1S9!sY$?O3O3Q!x=$!tX%Q!ta'Q!t\$Q9:O2Q!so$Q9<Q!sb$2S9@!s]5!sI+>O1S9AO2S9BQ9@!sM3!y9%iO2!s7'B!sa'=O2S9C!t^>?Q!sE'!s?2@!s?&!s$,g00IdS9DO2!}l'O3!}n+!&LhE!#V9Yj!#n7+S9E!#W0Ag00Z]!s?7O5!s`,!t@F!#Ut'8O8!#XKC!#Wk9mQ2r!#gs,!#Y1\!&OM'!u9JlQ2jg00M>S9FQ1;Q3;Q2lO3!uI-!#iMG!&O~4tQ1y!#C`&<!&]l%!#?u%!s0$=f3Q2Zf4!$H#$!#?m1!#6}'!s+$!&PI+8|Q8}f9f3f:f=O6!#70LO5O4Q1<Q8qQ8rO2!#MH+3!#8,%!}C$GO2S9!#Q=$!#MU,8u!#Q/$k!#MT$4!#Xh%8uO2O2S9I!#Oh2ZQ9GQ9HO2S9J!sr+f0Q!sP,g05^aQ1Ef]f!tA$Kf>!#N4/9KO2S9L!#Md'3Q9LO3S9MeS9NQ9M!#jo+64!#G+$9O!sS+?Q9OO3S9PeS9QQ9PQ2S!#|>&9R!#=n%D!#~I-6k!#?B19S!#@'%!sZ$TQ1oQ8!$0I&9U!#?^/D!#?^39V!#?^0}!#?^19WQ2S!#|C'9!$83%Q6mO2Q1pQ6F!tY1Y!$I,$8}O2S9ZQ65!#ID/E!#CA$!#B|&!#EL&FO2S9[!yn3S9\!&lU1OCS9]f<Q6uO2S9^Q34Q7T!#CN+>!#^<$9_!sn3`Q2SfW!vr&a!vr&W!$&=1!#Mn$S9b!sd3cQ2V!t&+d!#GX+7W!&mp%!x7+!#MW%!uJ$JO2S9eQ2[f?Q9e!#F1&!s2%S9f!$#R,9gQ1l!s@+h!#CG%9eO2!#FI/!#qz&!z&$iO2S9!wW$kQ1@Q9jQ9i!v^,S9lg00S<S9mf@!s@$S9n!sN$iQ1>!s~&!sv'LO2S9oQ1LfAQ9oO2S9p!wj%9p!sS$!s{,qg00ScS9r!sP+s!v%&9o!#JQ$9t!s7&2[fBQ8lO2S9u!sA$!sj'vg00TIS9w!sF+xQ8m!#QD+CQ7!xK$y!$47$!s[%z!$IO'!sC%{eS9|Q9{Q2Vf^!w}&}!#Sc+_!#Sc/_!#[G'L!s2&S9~!wE-:0Q1l!s@$!$,Q$:!#Zm,9~!#5[$9~!sk&S:!#S~&`!sq%:3eS:4Q:3Q2Vf!'+y$S:5!tZ,W!tZ0W!tZ-!zN&:6!tZ/7Q1l!s@$!tZ&8!tZ,:6!tZ%:6!tZ+9!tZ&X!sq&:eS:;Q::Q2VQ9b!}h%:<!#UD/!$AK$S:=!#UD/:=!#UD,!s3&S:>!th/?Q1l!sA%!$/7$:@!ti->!ti&!$P,$O2S:A!#pq+[!tA&!#UW%:CeS:DQ:!$M3+C!#pN/:EQ2dfD!#LH$:F!#pw-J!sO1G!#V'2]O2S:HO!#V'&:IfK!sm&!#]Z&]O!#M70^O2S:K!{I+:L!#M7-!#Wh$f_fY!#M4&i2n!#iM%!#Jt$n!s+$!#Qx$!#Sd$!#R>$!&qe&!tC%XO2S:Mei2o3H1!sp%oi2p3H1!sl%pi2q3H1!#jH$qi2r3H1!#m4$ri2s2H!#;x$si2t2H!#k2$!'&p$!#TB~B212ni2u!ue&!u+%u!s+$!#Ug$mQ!#:y$!#:R$9RQ9SQ9TQ9UQ9VQ9WQ9XQ9YQ9ZQ!#7l0Q9^Q9`Q9aQ9cQ9dQ9gQ9hQ9lQ9nQ9qQ9sQ9vQ9xQ9zQ!~A%9}Q:0Q:1Q:2Q!|w%:5Q:7Q:8Q:9Q!{U%:<Q:?Q:@Q:AQ!yq-!y`$Q!yY-:GQ:IQ:JQ:LQ7^Q7_f!&iT&_!xV1!uu%!v%-!xK8@fX!y8$!v/%o!s+$!'/a$q!s+$r!s+$s!s+$!wx~!wx/!s+$!wm0O4!~[$9!$bf%9K!#n6&2IPS:NQ9G!$bf$!#l|%3SQ9LQ1LQ9LQ9GO!#lk$3g02C@!sk$!#A%%O1!$c^+^fHO2S:!'>F%Q:NQ8u!sz%S:P!s},!#Aa$:OO2S:QQ1LQ:Q!#Br%O2S:Rf0!&##1:PO!#j\&:R!tS%0oGS:S!sI,!tQ+_fIO2S:T!tQ-OO1O2S:U!$hM$!&%m,!#oa,!td+1Ef`fJ!tX%V!tj$VQ8!#\J$!#k8,f!&&S,:TO2S:W!s4'U!sb%XQ3?Q:T!s6%!uE':X!tC3:W!t2$WQ8O!t2,Q!uP0!sQ&!'4n$6!t[&S:YO2!uE-Q1Ff7!sX0:N!#5/%BO2S:ZO1S:[!s`%\!'@M-f0Q:Yg06NBQ:Y!#Et%:!#l|+6Q:VO3S:]eQ:]!sE&8U!sE+BQ8UO3S:^eQ:^Q2S!$QJ%Q6y!#E{,D!#A}0!#Ex%DO!$1k$!#|U%Q9[!sM3!#F',G!$1k96v!sY+!$1Y%!$^0%!tJ'GO2S:!$g006Z!#:9%!t<02S!#D|%!#Dy/1L!#Cu&:`O2S:a!tp1!#4{-]!#C>%Q8!#b-&9iO2S:bQ!#El'!#Ab%:c!tJ3V!#Bz%!#E$+!#B}$3S:d!#E''A!#=>%9oQ:cO2Q9!$-m0!t+&!vl'!s1$!#Db,!#BB%:e!#=6%e!s6$!tW'Q9m!sH&Q1@Q!#fu$!#DJ&7uQ9y!vp%9y!#D6/Q9r!#Bg%!u+&7!#Ch$S:f!#D'+DQ7wO2S:g!#D',Q9w!s>&!s_'w!sD$!#@'+EQ8!}k$hfE!s[+!$Xy&!s@%ieQ:iQ2V!#o]%!#BF+V!#BF/V!#BF,!#Bs&j!vW1VQ!$fQ3:j!vE&j!se'!tK%!#C0&keQ:k!#p_%!#BQ&l!#p_19b!#B7/!#Bd%!tX$!#Bq+!$5[0!s>%!#pU1:!$5\%:m!#pU0!#B{'neQ:n!#Ay'?!#AP0oQ2df@!#A2%p!#Ay-F!sO1q!#Ay2\O2S:r!#Ay&fG!sj&!'H_%!sE%!#ie&!#BI%000!'55$!#VL,!s%790Q21Q91!#]D0@!#^H,!s%%AO1S:uO1S:vO1S:!y^$x!#]{&g00]YS:y!sY$8!#`w%c!$KS&:z!st,:wO1S:{O2S:|!#^a':x!#^9'Q9DO2S:}!tf4!sg+{O1S:~O2S;0!sB'!#_9$S;1!sf';2!sf&!so+!s8+!sx+!t|%!tj/9<Q:~O1S;3O1S;4O2S;5O3!t&$!s}&6!st'6!#_w+!s$,!#`%+8Q1;!s+0!$K$%f4!'-H%9O2S;7O4f2Q!'-_-8O2S;8f5!'-_+O4f!sv1!sO%7O2S;9f9!sO,f3!sA&6O2S;:O4O4S;;!$HRZ!#`?Ek!xU%WBS;<Q;<!'QL&;=O2S;!#`\&!'=\:;O6S;?O7S;@!#`=C!s=9!#xVV6HQ!#xQ-O6S;A!#`pI!'1~&;<Q1!'T0';B!{F$;CQ8fg00Z:S;D!yb$F!t<&!'2]+3!vA/E!s]%FO3S;GQ;>!#a`,S;H!#d+Z!wzE;C!$<^G;C!'4i+;<Q15!t}%I!#g:&;JO7S;K!x#Z!w-F!vI'2S;L!wx0S;M!wvI3;!s^$!$@P&!#gyE!s=9!t>K!xW&5O2S;N!y{18!vFx;Q2<Q;L!v6+O!$C$d!#il+S;P!}o;<O6S;Q!uM^!}n:;MO6!#k3K8fQ!|w/;LQ;NO3Q3;!|W-!w<[m!#mUcj!w^/R!uKJ!s^%N!s^+S!#onG!|YFEO2S;T!vQ$!$J=';U!#3jZ!y'9=O6S;V!}HD!zp/!#q]E!#rC;7yO7S;W!sgC!{zh!$Kw%l!ys$S;X!#6?HX!$Kw5!s$7!#rrFi2v4__x!#P2$vi2w4__x4!s4$wi2x4__x!&T2$xi2y4__x!'@#$yi2z4__x!%Ml$zi2{4__x!t$%{i2|4__x9!s4$|!s+$>!s+$?i2}4__p!t<%}!#DpG1<Q2x!#@`$YQ6<Q!$4}&S;Z!#I}%!'O`'jf:O2S;[f7!#cK,;\Q1<!%&D$f9!'`~%;]!sa&5!#L4$;^!s6'f4!#Hs+!#Ru%!sH%_!s6&8!s6&`!sL'@Q1>!#Ag$a!#I@'!s6%bf@!#MV';`!u/-c!sr&7!u/%f9f:O2!ti$!tJ';bQ75Q34!#H8%!t_/<f=O3S;dQ1<fDQ1@f:f!&p;$1<Q7!u\$:!$Du'!tj$=!#P--3S!sg$2S;!#P,%;e!$QH8!s+_!#xb0!$~G$w!s+$!'\}$!'kV$z!s+${!s+$|!#y4$!s+$?!s+$}f!'XT,SQ:KO2S;f!u&&f!s6$!uV$LQ1Lf!'g%$S;g!#M>$;h!#N_$2[Q!s9&!s-$AQ;hf^Q2[!sv&Q:KQ;ffSf8f9f;f>f?fAfBfCfKfQfTfWO!'XD$9i2~!%4,$!|S%~!s+$E!s+$!#aY$!#z^$!#zj$!$Sc/f!tl$L!#M}%W!#[<$S;i!u=&i!$Sp/!#apj!$fY@!u-%~i30!uJ%!~q$3!#hH$!#at&!&_},Ff6!#\Z28RO1!u@%Q:YO!&bb%g05l;!sG$[O2S;j!sc$!zn$0!#|y&zO2S;k!#\|&S;l!$Ot+:[!$9M$;mQ;l!#^R&LQ2YQ:[!~8$!$sK&!sK$nO2S;o!s3&pQ!so+;o!s2$!$LH0afK!w;%qO!$~k+;qO3S;reS;sQ;r!$LH&n!sH+CQ6nO3S;teS;uQ;tQ2S!%Ca&;vQ7VQ2TQ:_!{\/S;w!#^+%EO2S;xQ1oQ67!#S:%6!$=o2;y!#^2/H!#}73;z!sG&7T!|d-5S;{!$hk%!$~6%;|!{X&}!z2&;|O2S;~!#^E/7=!#^E5S<!$hm3!#z+%<1Q8NQ!#]d'9p!s_32Q9]!#yY&<3Q3=!sP'oO!#_t&9!uh3<4Q2S!#rt&<!#~_%f[!#|}1]!sF&!%HH1S<7Q2V!#]o&<8Q8n!wo+!#8I$7uQ2[!#xy&<9O2Q9y!#8R,<:Q1l!sE+!$GX%!#]e%!#^x,!#]W%<<!}V%<<!s6$!tZ'S<=Q9m!sK+!%$y$w!#^~-81Q:h!uz%:h!#|60<?Q9r!#]h&<@!|m&81!#^K-2[f!'KP%fQO2S<AO2!#|5-<BQ9wfFQ<!vA$C!s[&<!'ni$S<D!}i'LfGQ8aO2fG!sa,E!#]l%!s@%S<FeS<GQ<FQ2V!#6;&<H!#_?+c!#_?/c!#_?,!s2%S<I!v|/JQ1l!s@$!#z_$<K!vt,<I!vj&!%F$$O2S<L!tZ&!%:z$S<MeS<NQ<MQ2V!#zH&<O!tZ,[!tZ0[!tZ':!%H<,S<PQ1l!sB$!tP&Q!#_;,!$F^%:!%HB&S<R!tP&!'po$S<SeS<TQ<SQ2VQ<!%2{%<U!#|1/!$#X%<V!#`x/<V!sS&W!v<$!s6,X!tk/YQ1l!sA%!#|4$<Z!v>-X!v>&!#s\$S<[O2S<\!#a/%9~!s<&]eS<^Q<]!#a2'D!#`a/<_Q2dfE!#`F$<`!#uR-!#`y1a!zR&!s\$aQ!#{j'!$e0%!sN+bO2S<!$/<'S<c!z_$!$Hj=!#F/?DQ1;g02f4!sl$lO2!#Mq%7ZQ2>O3O3S<dQ8fQ!$kx,!$RSC!|A%YQ:Nf0O1Q;nO2!$k7%!+/U%!$IP/cO2S<eO!#|]$!#x9:!#vZ$!#vf$A!t0/Q:r!t1&S<f!#:n%:rO2O3!#xU~!#xUcQ;pQ2MQ;oQ1kQ!#;1$!#:m$;vQ;wQ;xQ;yQ;zQ;{Q;}Q!#8_1<1Q<2Q<3Q<4Q<5Q<7Q<8Q<:Q<;Q<=Q<>Q<?Q<@Q<BQ<CQ<EQ!#3V$<HQ<JQ<KQ<LQ!~4%<OQ<PQ<QQ<RQ!|t%<UQ<YQ<ZQ<\Q!{<-!{'$Q!z|1!za%!z<E!#Na8!$tVD!$t%fQ<d!#NuG<d!$snW7}Q!$sZ-!{X%2!zM+g!#3F%g!$s_><ef[f\O!$$w@!{d2!#4P'!#HC%<f!#F+/!$%0~!$%0^3O6Q;mg019WQ:[!#Dh,!{g~!{g~!{g+!%8cB!$bWW>!#i#1!%8y;7i!#Qu'!%9&/!y\C7j!$/N~!$/NeO6Q;jg05laQ:[O1O6Q:\g05n=!#L:&!$'X+\!#8G&Z!$'@9:NQ8z!#M2$S<h!#:C,ZQ8}Q2[!$Fa%O2S<iQ1Ff9f!+Bw43Sf8Q1Lf8Q8!'N%$!sl+<i!$'Q+!#LS2bfL!s~%j!#L1'8Q<jO3S<keQ<k!sV&!%Dr$!sE$DQ7NO3S<leQ<lQ2S!%b$%!#>L%I!#Hf$;~!#3T-!#LN%FO!$'T$|!s<'!#L7,I!%60?7W!#4M,!$'K&!$'%$Q6[!#Ky/!$n2%!#4}0Q2S!$'&%Q8!#@d&9eO2Q9k!tv1!$'30!$%d%8K!sY&!$%2$!#52$9!t05!#DC$Q:t!#K`+<!%]Z1!%[I$7u!$'M$:f!$'?'!%[K&7wQ:gO2Q<<!$#f0!$%@%7x!#Eu,h!#Eu%hQ8!+;e,Q9m!#JL%!#Jw%!#K,,<AQ1L!#J#'m!uD%<m!$'73!sH%Q!#J8'2[!#Iv%!$&~1!s;'!#KY$a!$&~1HQ8cO2fHO!$&{0!s=%S<neQ<nQ2V!#J8%!#I-+d!#I-/d!#Jb,!#Io&o!v;1d!$&{4<!$-e%<o!se'!tK%e!sh&peQ<pQ2V!#J5%!tK,\!tK0\!tK-!#Ij&q!tK1\!tK6q!tK&q!tK1!#Q[&reQ<rQ2V!#Il&!$+>,~!$+>0!#I<&s!tQ$!s6,t!$+A1~!$+A4<!+7_$Q<!%d}%<uO!%9?,!$Jn$!s@&veQ<v!$@S<!#J#'!#IM%12<!#Iu+!+G2&>Q<e!{R+-!s%0Q1!#ez=;!$%5A:vO2!$$z/<w!sX&!s/\!$%X5!$%\K;8!$%R-!s=&6!$$p%:O2!$%O6!sL&5Q;7O4f3!s=&;9f:!$&,-O4!$%J|;F!#E>&;Q!#oG[!#pWB!#r6%BO2S<x!#}?/!$#u%<y!#prL!#wJO!#Gc@y!#@93!#uOG!u3+EO1O2!#x%2<y!$&Y,=!$FR%<x!#x6d8g!tnI!#}d$!#te+8S<z!tA~Q!$$J+!$##+S<{!tA[h!u\JL!w?3!#uH&<|Q;N!w5+S<}O8S<~!t]Z!|QGT!t9'=0!t4+!$y+$!#x}X!#zP8>O6!xfD!%FA/=1!|\E<}!~Q[R!tv;?O6!tFE7z!tFZ=0!tF;@!tFG!~nAx!$0P/!zFI<|Q8f!#|b%!$'\%!{l+!#|2^!s+$v!s+$w!s+$!+<<$y!s+$!+hE${!s+$|i315__x10pB013!+O\%!s+$?!s+$}i324__p4!sF$2i334__p5!s4$3!#=#P1<Q;b!%X?$<f<Q1@f5!+\Q$Q!#yv';!#yv'<O2!#{{-!sF&3!#D9,!'#d$!sE%S=!#Je&4!sH%;!#or%S=3Q;^!#P9'!#KQ'!t5%6f7O2f9!t5-6MQ;!$M?%Q1<fC!#zm$!tt%!sb%:!sb&8f9O2f;O2!#AS$6M!#KN$@Q!%q#$Q1<Q3=f!&&L+@f<!#jv+Zf=f>O2S=4Q3Sf?f@!tQ,!s+n!#{<Y3!+pr$!#{B/!s>$2!s+$!$b5%!%?:$Q1@fY!$tS%!#MA%fY!#ch%dO2S=5O2S=!+]p,Lfs!#F+$=7!vM&Lfh!s8&!+Rb$Q2[!sJ&fsQ!s:$fdQ=7Q=6fYQ2[fYQ=5O2Q=5!#{h,Ef1fWfXfZf]f^f_OL!{y$!$^?I!wY&Q:HQ2[fRQ:H!x]$3SfRQ1L!s7+!#e1~!#e1f1Ff8Q<hO2f1O6Q;kf0!$zI%Di342H!sw$34!s+5Q1LQ9!%\q%2M!s1%!$dDG!#wS1;Q9[O2Q6MQ6v!x\,=!%rH$=!#R62!$do$2V!sG&!$V<+6z!}x$!#Qx'>!#Qx&WQ9_O2Q:`!#M>0!#T-%7X!#Ki+9!#aW%9f!$tb%!tB'm!$X6&1@Q9e!#Qx-9iQ9!$Yq%9j!#Qn3!$X0%:d!tr&:c!#Qg1!#U$%!$s?':efB!#QU1!#xz%=:eQ=:Q2V!%Gw%!#P0+S!#P0/S!#P0,!s2%S=;!up1S!#P04=;!uS%=;!#P00!%Hh%=<eQ=<!$UR%!%GY%==!#P:1:j!#P:/:!&CX$!tX$!s3'S=>!#P70!s>$!#P71=!$p]%=!$p]&!$UR&!#t~%=?eQ=?!#sF'@!&>Z/2dfA!&>+%!#P?&!$U;3YO2S=@!#PI+!$U4&YO!#s@0ZO2S=A!#PS3!#:I>!#PJ79:Q!$R>0!sM:7!s2$zQ14Q99O4!s[B!#QE$;3O2!#Q_9uO2S=BO3S=CQ;1!$UJ'!sn4!$W/&!$U~-|!%5R'!t}<!$U#-;!$Jc$=DO3S=E!sM&=C!sk/S=F!sn3=D!s/'B!sP1G!sP&!sY+=G!#S'C!$T1D!$R`D!$OyD!$NKD!#LdD!#Kk[!#rAD;SQ!$JRH!#K`[!$H6-!s_:!$IO+;PO!$H'E!$GK[;VQ!#K4~!ub$!#OsA!#u]0!t6C!#wJh!%l:H<|!$GAI!#J7r!#J$4!#68G;YQ;\Q;]Q=2Q=3!#G6%5!#<V$65!$Dn-_!#Hd2!$Ft%f7f8O2f!&T--!%6>&f8O2Q75!#?//!$Df,<!%i9$!su&<!su&:f;O2f=!#Hw&2uQ1@!%}>%!#8w&f<O!$66,=4!#:W%4!$Dwt!#Hg_!$D}<P!#;1%[O2S=HO2S=!$4T%=IQ=HO2Q<uQ<s!%1w$Q<tf[Q=IfPQ2[fP!sF%=H!$Db5NfOfQfTOI!y^$!#Gt$!$DZ4!&'R1!#~U'ZQ8kQ2[fIQ8!vd$S=J!tb&J!$DT~!$DT@p!$DJ4!,,n%9H!#G%+H!#G%V9]!#G%62[!#G%'K!#qj4!$w]%!#F{+u!#F{0!%4N&6zQ=KO2Q=9!#D10!#Gc%6{Q1<Q:aQ1@Q:`Q7W!#Fs0!#GI%1@!%=C%!#Fs'e!#GQ%=Q9f!#Fs3!#GQ&!tg$!#GT$!$=n,!#G9%!#G,0!#GN29pfA!#G,1!$y>%=LeQ=LQ2V!&[p%!#G,+R!#G,/R!#G,,!%hP%=M!uz1R!#G,5M!z$&M!#G,0!#Go&NeQ=NQ2VQ8Y!#F{1=!%8`0=!%8`-!s3&S=O!#F{0==!#F{5O!tP&O!#F{1!#Gg&PeQ=P!#p&%oQ2dQ!$u70E!&^h=fXO!$;9'fF!#GL$:!&2^&=@!#Fg0Q!#FdL9B!s/'@!#CN0Q!#CE&Q!#EK8!$t=%!#D4&E!#Eh05Q!$uN+!#EJ+;0!#G;%S=R!#D1%!#FT<;5!t/A;5O3Q!sn1!#E>1!#q;=;:f3Q!$sb/;8!$s/-!#q/3;9f4!$sN,9!#q\%5!#q\$!#p||<x!#p|'?!#oQ[!$qwQ6O2S=S!#jK+;G!#nLQ!ud\=S!#AVG=SQ2<!$f%+!v6\!#DP@I!$pd0=T!vcI;CQ8f!$m=+!#qs[!t>-8g!$p/~!$tb+=U!#FbB;QQ;J!$o?t=T!#vIJ!#s>$!$o?/IQ2lO3Q;C!#v/d!%_o-!#q}E!vW,V!tA\;S!s_+=U!$o4a!#wn$!#39+!}^Zm!usBl!$u^/!#~B\P!xYD!#Na9;W!#L}~!#L}9!$lQF!#Kw$3O2S=Wf9O2Q!$lL'7Q2YQ;[f5!#?,-<Q;bQ1!'oy$!#L2+9!#oV-;f5!#ou1:!#oS%^!s<'@Q!&q&$Q1<f@Q1@f=f<!#C\,!#M/&!s\$!#oz9=f7O2f!#`n/tQ8t!s2&!&a=&f?!s{2;!#oE$!$kx$=!$l1-34Q!,4|$!#I|%XQ=!&Y|%!s+h!#Mba!#M\-OQ=AO2S=YO2Q<[Q<WQ=YQ=AQ<VQ1AQ<XfZfOQ2[!sN&!#MG12f1fJfLfPO!#Kg$9!#K=,!#KI$!$jy?2[!$9w&=Z!#Di%Z!#M=~!#M=D!#M70C!{=$LQ!%gN$1LQ!%hT+Q1LQ5!$f5$!xb%A!s,+Q1Ff3!&6v%!%M^%3ei352HqpB2135i363Hm!u4$36i373Hdm!s3$7Q8=f0Q6:O2g01;e!s2$Q!&6v$!&6Z$8JQ8LQ8MQ8PQ8QQ8SQ8TQ!&3~18WQ8[Q2V!&b}&!&cR,D!#I_/!&bP%O2Q6E!#IT0!s@$!#IT'!'#W$6E!#IL0!%HG%S=[eQ=[!&3E7!%e/%!#LV+Z!#LV/Z!vT':=!#LL0Z!#LL4:=!y7%:=!#LL0!$hZ%=\eQ=\f!&2y;!&2[%d!#4t2!$NN2!#GP/9f3!#Fq,!%;h63O2!sJ0!s2-!#G;\!,QL;5!$'6G!#B+9V!s_C7\!sH,mO!%uw\;S!u6;6!u61m!#:QW!#:,:<Q2Qf3O2Q=WQ1pQ=W!#61-Q1<Q=Wf6!sE$!#6PK!#6+,@fT!#~9&Q1LQ!%Ir%S=!&;[%:lfTQ=]f>fCfNO!%`7$!&6CH!#7-&Q1L!#Ul&!|t%!#47$!&6:~B!#5E0i382!&6@$3!u7%!,UD%Q6mf3O6!&FH/8BQ3>Q8A!s3%<Q3>fG!+[0-!&J<$!&F3$3>Q8C!&F~+!sI&83Q84Q8!#;w%FQ8!&O>$S=^O3eQ87g05JW!&MV&O6g03doQ18Q5@!s^$7O4g06Od!s3&!+\05W!'BX+G!'BX'AQ!'N>$O3!'K?%!t=$O5i394Hp6!#~[$9i3:2Hp!s2$:i3;3H!&}7$3!#90$]!v5%!zE$]Q!'AA$61g00a\O3Q3CfSfRfQ!'KW-B!tN+!+\j+O3S=_Q!'zs%M!'W=%]!'HF%1020100!+B>$!tA+0i3<2!tY&!,zO$!'k\%2AQ1:Q5vQ!'J^&5xQ1Kf0!'E&@NQ5xO!'kf+0!$An$O3e!tY$!+_R-OfNfM!s}%!+_R%I!u#&!+_R4!us'=_Q4a!uO+!+_6D!s^/c!s^CO!s^9e!s^Zg!s^B!+^^1UfTfSfR!xN,D!xN+!+^k+O3S=`Q4jfO!t%&!+^[O!t1'=`Q4l!si+!sc%X!s+$!+^I~!+^I>R!'xEE!'UJ9!'xM'!'_5%!'U2+!'TwE!'xW'3O2Q!'TfG3CfMfLfK!'Yq9!'xa'O3fHfG!'xcYS!'OF83_!u]+!&\5-S!'X%,=aO!'Pn,TQ3AfR!'X%+=b!v0,T!z$93b!v+&!sI$!'Wz'=!+M;IQfPfO!'^[9Q4p!v6$LfK!v6'i3=3si!|$$3=i3>3si!|;$3>!|;2!vT^4q!#7>+!v<,!v%F4r!v%&!usis!us3!ul%!ue9O!ue]t!ue[u!uepv!ue~!ue/w!ue[x!uepy!ueN!+_lIU!t9,E!t9+?Q4z!~d8U!~d/d!~d/VQ3AfT!~d-e!v;,V!t2,F!t2+@Q4}!~d,V!~d-f!vII!#@:?50!vI$N!#;e'Zi3?2si!vI$!$%V$!#:nF!vWU5!#C#,!v?,!v+F52!yA'!uvh3!uv3!uj-!+_~~!+_~C!vr?!'tm2BO!'tmOC!#<P$!'vk_D!'vk\F!t|QG!t|fH!t|]I!t|QJ!t|e!+ge$3!'s?%!u,-!z7$!+f%I!}s&Li3@3o!-$6$3@!#=XO!'s/1!+ut'!+:S,!+:@=!+un%!+:2HC!u}%!+G|1Q4sO3fDfC!#4I+A3m!-F_$3Ai3B3m!-F`$3B!sF$!#:aP!uU3t!uUQu!uUfv!uU1!uN%!uGlw!uGQx!uGfy!uGL!#<dI!|l3!+4|'!+?[+!+?H=!+to%!+?7G3CfK!}E%!sj,:O1Q50O3fFfE!zB,C2mb!uJ$C!s8$!#;ea!uX2!+tW'!uXI!+tO%!uXa3!uX1!uL-!#;G~!#;GC!s+$Y!#QBE!+Y/&!#Q3$!+Y/J!#P|$!+Y/N!,0e,!si+1!+Wt$!,0e_!ss&_f<!u0'!,$H:!sP&bf=!u+%!,$=Q!se%4p!+b@$!,/y,3D3m!+v6$3Di3E3ma!#6V$EpB!#O_S!uF'4q!uFK4r!uFas!uF3!u?%!u89O!u8Nt!u8Lu!u8av!u8{w!u8Lx!u8ay!u8N!,-vK!t&&zf>!u;'!,'D:!sP&}f?!u;%!,'7Q!se%50!+k%$!,'&+i3F2ma!u;$!#n^$!#8;a!uI'51!uIK52!uIa3!uI3!u=-!#LM~!#LM_!+v3%ggS=g!+v3I=g!+v3P!,[+,!sd%!,^uQ!to$hSS=h!toKh!to`h!toXi?S=i!toKi!to`i!toXkOS=j!toKj!to`j!toXl;S=k!toKk!to`k!toXnJS=l!toKl!to`l!toXo6S=m!toKm!to`m!to5n0112Y0108!#S5AC!s+$Fi3G2mo!s2$G!#<aO@Q4w!uV%!,8D;xO!,:>Uy!,:>-!s+$!,:88!#<CIBQ4!,x#%!,8v;}O!,8kI3Cf@!wF%Q50f;f:!tu0<!s+$!#;waBQ51!t}A52!t}W3!t}4!#;Y~!#;YE2!|[$!uV$1Ef5g06Q8!tN%!{t$!ug+5f2!#g/$5f!#}b&i3H3Hkn!zr$H!u0$!#y~$<i3I2!s>&Ii3J4base!s4$Ji3K1E!s1$Ki3L4segs!s4$Lo").
Qed.

Lemma itv_ltu_sound : forall al ah bl bh x y t,
  (al <= x <= ah)%Z -> (bl <= y <= bh)%Z -> itv_ltu al ah bl bh = Some t -> (x <? y)%Z = t.
Proof.
  intros al ah bl bh x y t Hx Hy H. unfold itv_ltu in H.
  destruct (ah <? bl)%Z eqn:C1; [injection H as <-; apply Z.ltb_lt; lia|].
  destruct (bh <=? al)%Z eqn:C2; [injection H as <-; apply Z.ltb_ge; lia| discriminate].
Qed.

Lemma itv_lts_sound : forall al ah bl bh (x y : word) t,
  (al <= bv_unsigned x <= ah)%Z -> (bl <= bv_unsigned y <= bh)%Z ->
  itv_lts al ah bl bh = Some t -> (bv_signed x <? bv_signed y)%Z = t.
Proof.
  intros al ah bl bh x y t Hx Hy H. unfold itv_lts in H.
  pose proof (u64_range x) as Rx. pose proof (u64_range y) as Ry.
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:C1 end.
  - apply orb_prop in C1 as [C1|C1]; apply andb_prop in C1 as [Ca Cb].
    + rewrite (bv_signed_small x) by lia. rewrite (bv_signed_small y) by lia.
      eapply itv_ltu_sound; [exact Hx | exact Hy | exact H].
    + rewrite (bv_signed_hi x) by lia. rewrite (bv_signed_hi y) by lia.
      pose proof (itv_ltu_sound al ah bl bh (bv_unsigned x) (bv_unsigned y) t Hx Hy H) as Hl.
      destruct t; [apply Z.ltb_lt in Hl; apply Z.ltb_lt | apply Z.ltb_ge in Hl; apply Z.ltb_ge]; lia.
  - match type of H with (if ?c then _ else _) = _ => destruct c eqn:C2 end.
    + injection H as <-. apply andb_prop in C2 as [Ca Cb].
      rewrite (bv_signed_hi x) by lia. rewrite (bv_signed_small y) by lia. apply Z.ltb_lt. lia.
    + match type of H with (if ?c then _ else _) = _ => destruct c eqn:C3 end; [|discriminate].
      injection H as <-. apply andb_prop in C3 as [Ca Cb].
      rewrite (bv_signed_small x) by lia. rewrite (bv_signed_hi y) by lia. apply Z.ltb_ge. lia.
Qed.

Lemma range_branch_sound : forall c al ah bl bh (x y : word) t,
  (al <= bv_unsigned x <= ah)%Z -> (bl <= bv_unsigned y <= bh)%Z ->
  range_branch c al ah bl bh = Some t -> branch_taken c x y = t.
Proof.
  intros c al ah bl bh x y t Hx Hy H. destruct c; cbn [range_branch branch_taken] in *;
    unfold bv_eqb, bv_ltu, bv_lts.
  - match type of H with (if ?c then _ else _) = _ => destruct c eqn:C1 end.
    + injection H as <-. apply Z.eqb_neq. apply orb_prop in C1 as [C1|C1]; apply Z.ltb_lt in C1; lia.
    + match type of H with (if ?c then _ else _) = _ => destruct c eqn:C2 end; [|discriminate].
      injection H as <-. apply Z.eqb_eq. apply andb_prop in C2 as [C2 C4]. apply andb_prop in C2 as [C2 C3]. lia.
  - match type of H with (if ?c then _ else _) = _ => destruct c eqn:C1 end.
    + injection H as <-. apply Bool.negb_true_iff. apply Z.eqb_neq. apply orb_prop in C1 as [C1|C1]; apply Z.ltb_lt in C1; lia.
    + match type of H with (if ?c then _ else _) = _ => destruct c eqn:C2 end; [|discriminate].
      injection H as <-. apply Bool.negb_false_iff. apply Z.eqb_eq. apply andb_prop in C2 as [C2 C4]. apply andb_prop in C2 as [C2 C3]. lia.
  - eapply itv_lts_sound; eassumption.
  - destruct (itv_lts al ah bl bh) as [t'|] eqn:Hi; [|discriminate]. cbn [option_map] in H. injection H as <-.
    f_equal. eapply itv_lts_sound; eassumption.
  - eapply itv_ltu_sound; eassumption.
  - destruct (itv_ltu al ah bl bh) as [t'|] eqn:Hi; [|discriminate]. cbn [option_map] in H. injection H as <-.
    f_equal. eapply itv_ltu_sound; eassumption.
Qed.

Lemma cond_on_eq_sound : forall c (v : word), branch_taken c v v = cond_on_eq c.
Proof.
  intros c v. destruct c; cbn [branch_taken cond_on_eq]; unfold bv_eqb, bv_lts, bv_ltu;
    rewrite ?Z.eqb_refl, ?Z.ltb_irrefl; reflexivity.
Qed.

Lemma lin_branch_sound : forall segs E M kn c a b t,
  know_ok segs E M kn -> lin_branch kn c a b = Some t ->
  branch_taken c (edenot E a) (edenot E b) = t.
Proof.
  intros segs E M kn c a b t Hkn H. unfold lin_branch in H.
  set (ltu := if lin_ge0 kn [(b, (-1)%Z)] [(a, 0%Z)] then Some true
              else if lin_ge0 kn [(a, 0%Z)] [(b, 0%Z)] then Some false else None) in H.
  assert (Hltu : forall t', ltu = Some t' -> bv_ltu (edenot E a) (edenot E b) = t').
  { intros t' Ht. subst ltu. unfold bv_ltu.
    destruct (lin_ge0 kn [(b, (-1)%Z)] [(a, 0%Z)]) eqn:G1.
    - injection Ht as <-. pose proof (lin_ge0_sound segs E M kn _ _ Hkn G1) as L. cbn [xt_den] in L.
      apply Z.ltb_lt. lia.
    - destruct (lin_ge0 kn [(a, 0%Z)] [(b, 0%Z)]) eqn:G2; [|discriminate].
      injection Ht as <-. pose proof (lin_ge0_sound segs E M kn _ _ Hkn G2) as L. cbn [xt_den] in L.
      apply Z.ltb_ge. lia. }
  assert (Hsgn : forall ah bh, erange kn a = Some (fst ah, snd ah) -> erange kn b = Some (fst bh, snd bh) ->
            (Z.ltb (snd ah) (2 ^ 63) && Z.ltb (snd bh) (2 ^ 63))%bool = true ->
            bv_lts (edenot E a) (edenot E b) = bv_ltu (edenot E a) (edenot E b)).
  { intros [al ah] [bl bh] Ha Hb Hc. cbn [fst snd] in *.
    apply andb_prop in Hc as [H1 H2]. apply Z.ltb_lt in H1. apply Z.ltb_lt in H2.
    pose proof (erange_sound segs E M kn a _ _ Hkn Ha) as Ra. pose proof (erange_sound segs E M kn b _ _ Hkn Hb) as Rb.
    unfold bv_lts, bv_ltu. rewrite (bv_signed_small (edenot E a)) by lia. rewrite (bv_signed_small (edenot E b)) by lia.
    reflexivity. }

  assert (Hne : (lin_ge0 kn [(b, (-1)%Z)] [(a, 0%Z)] || lin_ge0 kn [(a, (-1)%Z)] [(b, 0%Z)])%bool = true ->
                bv_eqb (edenot E a) (edenot E b) = false).
  { intros Hor. unfold bv_eqb. apply Z.eqb_neq.
    apply orb_prop in Hor as [G|G]; pose proof (lin_ge0_sound segs E M kn _ _ Hkn G) as L; cbn [xt_den] in L; lia. }

  assert (Heq : (if lin_ge0 kn [(a, 0%Z)] [(b, 0%Z)] then lin_ge0 kn [(b, 0%Z)] [(a, 0%Z)] else false) = true ->
                bv_eqb (edenot E a) (edenot E b) = true).
  { intros Hab. destruct (lin_ge0 kn [(a, 0%Z)] [(b, 0%Z)]) eqn:G1; [|discriminate].
    pose proof (lin_ge0_sound segs E M kn _ _ Hkn G1) as L1. pose proof (lin_ge0_sound segs E M kn _ _ Hkn Hab) as L2.
    cbn [xt_den] in L1, L2. unfold bv_eqb. apply Z.eqb_eq. lia. }
  destruct c; cbn [branch_taken].
  1: { destruct (lin_ge0 kn [(b, (-1)%Z)] [(a, 0%Z)] || lin_ge0 kn [(a, (-1)%Z)] [(b, 0%Z)])%bool.
       - injection H as <-. exact (Hne eq_refl).
       - destruct (if lin_ge0 kn [(a, 0%Z)] [(b, 0%Z)] then lin_ge0 kn [(b, 0%Z)] [(a, 0%Z)] else false) eqn:G; [|discriminate].
         injection H as <-. exact (Heq eq_refl). }
  1: { destruct (lin_ge0 kn [(b, (-1)%Z)] [(a, 0%Z)] || lin_ge0 kn [(a, (-1)%Z)] [(b, 0%Z)])%bool.
       - injection H as <-. rewrite (Hne eq_refl). reflexivity.
       - destruct (if lin_ge0 kn [(a, 0%Z)] [(b, 0%Z)] then lin_ge0 kn [(b, 0%Z)] [(a, 0%Z)] else false) eqn:G; [|discriminate].
         injection H as <-. rewrite (Heq eq_refl). reflexivity. }
  -
    destruct (erange kn a) as [[al ah]|] eqn:Ha; [|discriminate].
    destruct (erange kn b) as [[bl bh]|] eqn:Hb; [|discriminate].
    destruct (Z.ltb ah (2 ^ 63) && Z.ltb bh (2 ^ 63))%bool eqn:Hc; [|discriminate].
    rewrite (Hsgn (al, ah) (bl, bh) eq_refl eq_refl Hc). exact (Hltu t H).
  -
    destruct (erange kn a) as [[al ah]|] eqn:Ha; [|discriminate].
    destruct (erange kn b) as [[bl bh]|] eqn:Hb; [|discriminate].
    destruct (Z.ltb ah (2 ^ 63) && Z.ltb bh (2 ^ 63))%bool eqn:Hc; [|discriminate].
    rewrite (Hsgn (al, ah) (bl, bh) eq_refl eq_refl Hc).
    destruct ltu as [t'|]; [|discriminate]. cbn [option_map] in H. injection H as <-.
    f_equal. exact (Hltu t' eq_refl).
  -   exact (Hltu t H).
  -
    destruct ltu as [t'|]; [|discriminate]. cbn [option_map] in H. injection H as <-.
    f_equal. exact (Hltu t' eq_refl).
Qed.

Lemma decide_branch_sound : forall segs E M kn c a b t,
  know_ok segs E M kn -> decide_branch kn c a b = Some t ->
  branch_taken c (edenot E a) (edenot E b) = t.
Proof.
  intros segs E M kn c a b t Hkn H.
  assert (Hdiff : forall t', diff_branch c a b = Some t' -> branch_taken c (edenot E a) (edenot E b) = t').
  { intros t' Hd. unfold diff_branch in Hd.
    assert (Hsub : forall z, is_lit (mkAlu ALU_SUB a b) = Some z ->
              (bv_eqb (edenot E a) (edenot E b) = Z.eqb (z mod two64) 0)).
    { intros z Hz. apply is_lit_some in Hz.
      pose proof (mkAlu_denot E ALU_SUB a b) as Hm. rewrite Hz in Hm. cbn [edenot] in Hm.
      pose proof (u64_range (edenot E a)) as Ra. pose proof (u64_range (edenot E b)) as Rb.
      assert (Hu : (z mod two64 = (bv_unsigned (edenot E a) - bv_unsigned (edenot E b)) mod 2 ^ 64)%Z).
      { rewrite <- u_lit64, Hm, u_sub64. reflexivity. }
      rewrite Hu. unfold bv_eqb.
      destruct (Z.eqb_spec (bv_unsigned (edenot E a)) (bv_unsigned (edenot E b))) as [E1|E1].
      - rewrite E1, Z.sub_diag, Z.mod_0_l by lia. reflexivity.
      - symmetry. apply Z.eqb_neq. intros Hz0.
        apply E1. destruct (Z_lt_le_dec (bv_unsigned (edenot E a)) (bv_unsigned (edenot E b))).
        + rewrite <- (Z.mod_add _ 1) in Hz0 by lia. rewrite Z.mod_small in Hz0 by lia. lia.
        + rewrite Z.mod_small in Hz0 by lia. lia. }
    destruct c; try discriminate;
      destruct (is_lit (mkAlu ALU_SUB a b)) as [z|] eqn:Hz; try discriminate;
      injection Hd as <-; cbn [branch_taken]; rewrite (Hsub z eq_refl); reflexivity. }
  assert (Hrange : forall t',
            match erange kn a, erange kn b with
            | Some (al, ah), Some (bl, bh) => range_branch c al ah bl bh
            | _, _ => None
            end = Some t' -> branch_taken c (edenot E a) (edenot E b) = t').
  { intros t' Hr.
    destruct (erange kn a) as [[al ah]|] eqn:Ha; [|discriminate].
    destruct (erange kn b) as [[bl bh]|] eqn:Hb; [|discriminate].
    eapply range_branch_sound; [eapply erange_sound; [exact Hkn | exact Ha] | eapply erange_sound; [exact Hkn | exact Hb] | exact Hr]. }
  assert (Hrest : (if expr_eqb a b then Some (cond_on_eq c)
                   else match diff_branch c a b with
                        | Some t => Some t
                        | None =>
                          match (match erange kn a, erange kn b with
                                 | Some (al, ah), Some (bl, bh) => range_branch c al ah bl bh
                                 | _, _ => None
                                 end) with
                          | Some t => Some t
                          | None => lin_branch kn c a b
                          end
                        end) = Some t ->
                  branch_taken c (edenot E a) (edenot E b) = t).
  { clear H. intros H. destruct (expr_eqb a b) eqn:Heq.
    - apply expr_eqb_eq in Heq. subst b. injection H as <-. apply cond_on_eq_sound.
    - destruct (diff_branch c a b) as [t'|] eqn:Hd.
      { injection H as Ht. rewrite <- Ht. first [exact (Hdiff _ eq_refl) | exact (Hdiff _ Hd)]. }
      match type of H with match ?m with _ => _ end = _ => destruct m as [t'|] eqn:Hr end.
      { injection H as Ht. rewrite <- Ht. first [exact (Hrange _ eq_refl) | exact (Hrange _ Hr)]. }
      eapply lin_branch_sound; [exact Hkn | exact H]. }
  unfold decide_branch in H.
  destruct a; try exact (Hrest H). destruct b; try exact (Hrest H).
  injection H as <-. reflexivity.
Qed.

Lemma land_aligned_small : forall x b k, (0 <= k)%Z -> (0 <= x)%Z -> (2 ^ k | x)%Z -> (0 <= b < 2 ^ k)%Z ->
  Z.land x b = 0%Z.
Proof.
  intros x b k Hk Hx [q Hq] Hb. subst x.
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.lt_ge_cases i k) as [Hik|Hik].
  - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
  - rewrite (Z_testbit_high k b i) by lia. apply andb_false_r.
Qed.

Lemma or_disjoint_sound : forall segs E M kn a b,
  know_ok segs E M kn -> or_disjoint kn a b = true ->
  Z.lor (bv_unsigned (edenot E a)) (bv_unsigned (edenot E b)) = (bv_unsigned (edenot E a) + bv_unsigned (edenot E b))%Z.
Proof.
  intros segs E M kn a b Hkn H. unfold or_disjoint in H.
  destruct (erange kn b) as [[lo hi]|] eqn:Hr; [|discriminate].
  apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
  pose proof (erange_sound segs E M kn b lo hi Hkn Hr) as Hb.
  destruct (ealign_sound segs E M kn a Hkn) as [Hk Hdiv].
  pose proof (u64_range (edenot E a)). pose proof (u64_range (edenot E b)).
  pose proof (Z.add_lor_land (bv_unsigned (edenot E a)) (bv_unsigned (edenot E b))) as Hal.
  rewrite (land_aligned_small _ _ (ealign kn a)) in Hal by (try lia; exact Hdiv). lia.
Qed.

Lemma or_as_and_not_plus : forall x c, (0 <= x)%Z -> (0 <= c)%Z ->
  Z.lor x c = (Z.land x (Z.lnot c) + c)%Z.
Proof.
  intros x c Hx Hc.
  assert (Hd : Z.land (Z.land x (Z.lnot c)) c = 0%Z).
  { rewrite <- Z.land_assoc. rewrite (Z.land_comm (Z.lnot c) c). rewrite Z.land_lnot_diag. apply Z.land_0_r. }
  rewrite (Z.add_nocarry_lxor _ _ Hd).
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.lxor_spec, Z.lor_spec, Z.land_spec, Z.lnot_spec by lia.
  destruct (Z.testbit x n), (Z.testbit c n); reflexivity.
Qed.

Lemma or_R1 : forall segs E M kn a0 c, know_ok segs E M kn ->
  edenot E (mkAlu ALU_ADD (mkAndK kn a0 (ELit (Z.lnot (c mod two64)))) (ELit c))
  = alu64 ALU_OR (edenot E a0) (edenot E (ELit c)).
Proof.
  intros segs E M kn a0 c Hkn. rewrite mkAlu_denot, (mkAndK_denot segs E M kn) by exact Hkn. cbn [edenot].
  apply bv_eq. rewrite u_add64, u_and64, u_or64, !u_lit64.
  pose proof (u64_range (edenot E a0)) as Hx. set (x := bv_unsigned (edenot E a0)) in *.
  pose proof (Z.mod_pos_bound c two64 ltac:(unfold two64; lia)) as Hc. set (c' := (c mod two64)%Z) in *.
  assert (Hln : (Z.lnot c' mod two64 = Z.land (Z.lnot c') (Z.ones 64))%Z).
  { unfold two64. rewrite Z.land_ones by lia. reflexivity. }
  rewrite Hln.
  replace (Z.land x (Z.land (Z.lnot c') (Z.ones 64))) with (Z.land x (Z.lnot c')).
  2: { rewrite (Z.land_comm (Z.lnot c')), Z.land_assoc. rewrite (Z.land_ones x 64) by lia.
       unfold two64 in Hx. rewrite (Z.mod_small x) by lia. reflexivity. }
  rewrite (or_as_and_not_plus x c') by lia.
  apply Z.mod_small. rewrite <- (or_as_and_not_plus x c') by lia. unfold two64.
  apply Z_lor_range; unfold two64 in *; lia.
Qed.

Lemma mkOr_denot : forall segs E M kn a b,
  know_ok segs E M kn -> edenot E (mkOr kn a b) = alu64 ALU_OR (edenot E a) (edenot E b).
Proof.
  intros segs E M kn a b Hkn. unfold mkOr.
  assert (Hcomm : forall u v : word, alu64 ALU_OR u v = alu64 ALU_OR v u).
  { intros u v. rewrite !alu_or. unfold v_or. rewrite Z.lor_comm. reflexivity. }
  destruct (is_lit a) as [x|] eqn:Ha; [destruct (is_lit b) as [y|] eqn:Hb|].
  - apply is_lit_some in Ha. apply is_lit_some in Hb. subst. cbn [edenot]. unfold zalu. apply Z_to_bv_bv_unsigned.
  - destruct (or_disjoint kn a b) eqn:H1; [|destruct (or_disjoint kn b a) eqn:H2];
      [ rewrite mkAlu_denot, alu_add, alu_or; unfold v_add, v_or; f_equal; symmetry; eapply or_disjoint_sound; eassumption
      | rewrite mkAlu_denot, alu_add, alu_or; unfold v_add, v_or; f_equal; symmetry;
        rewrite Z.lor_comm, Z.add_comm; eapply or_disjoint_sound; eassumption | ].
    apply is_lit_some in Ha. subst a.
    destruct b; try discriminate; rewrite Hcomm; eapply or_R1; exact Hkn.
  - destruct (or_disjoint kn a b) eqn:H1; [|destruct (or_disjoint kn b a) eqn:H2];
      [ rewrite mkAlu_denot, alu_add, alu_or; unfold v_add, v_or; f_equal; symmetry; eapply or_disjoint_sound; eassumption
      | rewrite mkAlu_denot, alu_add, alu_or; unfold v_add, v_or; f_equal; symmetry;
        rewrite Z.lor_comm, Z.add_comm; eapply or_disjoint_sound; eassumption | ].
    destruct b; try (eapply or_R1; exact Hkn).
    all: destruct a; try reflexivity; try discriminate.
Qed.

Lemma lxor_ones64 : forall x, (0 <= x < 2^64)%Z -> Z.lxor x (2^64 - 1) = (2^64 - 1 - x)%Z.
Proof.
  intros x Hx.
  pose proof (Z.sub_lxor_2rlandn (2^64-1) x) as H.
  assert (Z.land (Z.lnot (2^64-1)) x = 0)%Z.
  { replace (Z.lnot (2^64-1)) with (-(2^64))%Z by reflexivity.
    apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z_lt_dec n 64).
    - replace (-(2^64))%Z with (Z.shiftl (-1) 64) by reflexivity. rewrite Z.shiftl_spec_low by lia. reflexivity.
    - rewrite (Z.bits_above_log2 x); [apply Bool.andb_false_r| lia |].
      destruct (Z.eq_dec x 0); [subst; cbn; lia|]. apply Z.lt_le_trans with 64%Z; [apply Z.log2_lt_pow2; lia| lia]. }
  rewrite Z.lxor_comm. lia.
Qed.

Lemma eval_closed_sound : forall E e v, eval_closed e = Some v -> edenot E e = Z_to_bv 64 v.
Proof.
  intros E e. induction e; intros v H; cbn [eval_closed] in H; cbn [edenot]; try discriminate.
  - injection H as <-. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod. unfold two64. rewrite Z.mod_mod by lia. reflexivity.
  - destruct (eval_closed e1) as [x|] eqn:H1; [|discriminate]. destruct (eval_closed e2) as [y|] eqn:H2; [|discriminate].
    injection H as <-. rewrite (IHe1 x eq_refl), (IHe2 y eq_refl). unfold zalu. symmetry. apply Z_to_bv_bv_unsigned.
  - destruct (eval_closed e1) as [x|] eqn:H1; [|discriminate]. destruct (eval_closed e2) as [y|] eqn:H2; [|discriminate].
    injection H as <-. rewrite (IHe1 x eq_refl), (IHe2 y eq_refl). unfold zaluw. symmetry. apply Z_to_bv_bv_unsigned.
  - destruct (eval_closed e1) as [x|] eqn:H1; [|discriminate]. destruct (eval_closed e2) as [y|] eqn:H2; [|discriminate].
    injection H as <-. rewrite (IHe1 x eq_refl), (IHe2 y eq_refl). unfold zmd. symmetry. apply Z_to_bv_bv_unsigned.
  - destruct (eval_closed e1) as [x|] eqn:H1; [|discriminate]. destruct (eval_closed e2) as [y|] eqn:H2; [|discriminate].
    injection H as <-. rewrite (IHe1 x eq_refl), (IHe2 y eq_refl). unfold zmdw. symmetry. apply Z_to_bv_bv_unsigned.
  - destruct (eval_closed e) as [x|] eqn:H1; [|discriminate].
    injection H as <-. rewrite (IHe x eq_refl). unfold zext_lit. symmetry. apply Z_to_bv_bv_unsigned.
Qed.

Lemma esubst_sound : forall E s r e, edenot E r = edenot E s -> edenot E (esubst s r e) = edenot E e.
Proof.
  intros E s r e Hr. induction e; cbn [esubst];
    (destruct (expr_eqb _ s) eqn:Heq;
     [ apply expr_eqb_eq in Heq; rewrite Hr, <- Heq; reflexivity
     | cbn [edenot]; rewrite ?IHe1, ?IHe2, ?IHe; reflexivity ]).
Qed.

Lemma all_eval_to_sound : forall s e v lo cnt, all_eval_to s e v lo cnt = true ->
  forall z, (lo <= z < lo + Z.of_nat cnt)%Z -> eval_closed (esubst s (ELit z) e) = Some v.
Proof.
  intros s e v lo cnt. revert lo. induction cnt as [|c IH]; intros lo H z Hz; [lia|].
  cbn [all_eval_to] in H. destruct (eval_closed (esubst s (ELit lo) e)) as [w|] eqn:Hw; [|discriminate].
  destruct (Z.eqb w v) eqn:H1; [|discriminate]. rename H into H2. apply Z.eqb_eq in H1. subst w.
  destruct (Z.eq_dec z lo) as [->|Hne]; [exact Hw|].
  apply (IH (lo + 1)%Z H2). lia.
Qed.

Lemma eval_closed_range : forall e v, eval_closed e = Some v -> (0 <= v < two64)%Z.
Proof.
  intros e. unfold two64. induction e; intros v H; cbn [eval_closed] in H; try discriminate.
  - injection H as <-. apply Z.mod_pos_bound. reflexivity.
  - destruct (eval_closed e1) as [x|]; [|discriminate]. destruct (eval_closed e2) as [y|]; [|discriminate].
    injection H as <-. unfold zalu. apply u64_range.
  - destruct (eval_closed e1) as [x|]; [|discriminate]. destruct (eval_closed e2) as [y|]; [|discriminate].
    injection H as <-. unfold zaluw. apply u64_range.
  - destruct (eval_closed e1) as [x|]; [|discriminate]. destruct (eval_closed e2) as [y|]; [|discriminate].
    injection H as <-. unfold zmd. apply u64_range.
  - destruct (eval_closed e1) as [x|]; [|discriminate]. destruct (eval_closed e2) as [y|]; [|discriminate].
    injection H as <-. unfold zmdw. apply u64_range.
  - destruct (eval_closed e) as [x|]; [|discriminate].
    injection H as <-. unfold zext_lit. apply u64_range.
Qed.

Lemma evalS_eq : forall s z e, evalS s (wrap64 z) e = eval_closed (esubst s (ELit z) e).
Proof.
  intros s z e. induction e; cbn [evalS esubst]; destruct (expr_eqb _ s);
    cbn [eval_closed]; try (rewrite (wrap64_eq z); reflexivity); try reflexivity.
  - rewrite wrap64_eq. reflexivity.
  - rewrite IHe1, IHe2. destruct (eval_closed (esubst s (ELit z) e1)) as [x|] eqn:C1; [|reflexivity].
    destruct (eval_closed (esubst s (ELit z) e2)) as [y|] eqn:C2; [|reflexivity].
    apply eval_closed_range in C1. apply eval_closed_range in C2. rewrite zfast_eq by assumption. reflexivity.
  - rewrite IHe1, IHe2. destruct (eval_closed (esubst s (ELit z) e1)) as [x|] eqn:C1; [|reflexivity].
    destruct (eval_closed (esubst s (ELit z) e2)) as [y|] eqn:C2; [|reflexivity].
    apply eval_closed_range in C1. apply eval_closed_range in C2. rewrite zfastw_eq by assumption. reflexivity.
  - rewrite IHe1, IHe2. destruct (eval_closed (esubst s (ELit z) e1)) as [x|] eqn:C1; [|reflexivity].
    destruct (eval_closed (esubst s (ELit z) e2)) as [y|] eqn:C2; [|reflexivity].
    apply eval_closed_range in C1. apply eval_closed_range in C2. rewrite zfastm_eq by assumption. reflexivity.
  - rewrite IHe1, IHe2. destruct (eval_closed (esubst s (ELit z) e1)) as [x|]; [|reflexivity].
    destruct (eval_closed (esubst s (ELit z) e2)) as [y|]; reflexivity.
  - rewrite IHe. destruct (eval_closed (esubst s (ELit z) e)) as [x|] eqn:C1; [|reflexivity].
    apply eval_closed_range in C1. rewrite zext_fast_eq by (unfold two64 in C1; lia). reflexivity.
Qed.

Lemma all_eval_toS_eq : forall s e v lo cnt, all_eval_toS s e v lo cnt = all_eval_to s e v lo cnt.
Proof.
  intros s e v lo cnt. revert lo. induction cnt as [|c IH]; intros lo; cbn [all_eval_toS all_eval_to]; [reflexivity|].
  rewrite evalS_eq. destruct (eval_closed (esubst s (ELit lo) e)) as [w|]; [|reflexivity].
  destruct (Z.eqb w v); [apply IH | reflexivity].
Qed.

Lemma conc_try_sound : forall segs E M kn e cands v,
  know_ok segs E M kn -> conc_try kn e cands = Some v -> edenot E e = Z_to_bv 64 v.
Proof.
  intros segs E M kn e cands v Hkn. induction cands as [|c rest IH]; cbn [conc_try]; intros H; [discriminate|].
  destruct (closedb c); [apply IH; exact H|].
  destruct (negb (evalS_def c e)); [apply IH; exact H|].
  destruct (erange kn c) as [[lo hi]|] eqn:Hr; [|apply IH; exact H].
  destruct (Z.leb (hi - lo) conc_limit); [|apply IH; exact H].
  rewrite evalS_eq in H.
  destruct (eval_closed (esubst c (ELit lo) e)) as [v0|] eqn:Hv0; [|apply IH; exact H].
  destruct (if Z.ltb hi lo then true else if probeS c e v0 hi then probeS c e v0 (lo + (hi - lo) / 2)%Z else false);
    [|apply IH; exact H].
  rewrite all_eval_toS_eq in H.
  destruct (all_eval_to c e v0 lo (Z.to_nat (hi - lo + 1))) eqn:Hall; [|apply IH; exact H].
  injection H as <-.
  pose proof (erange_sound segs E M kn c lo hi Hkn Hr) as Hb.
  pose proof (all_eval_to_sound c e v0 lo _ Hall (bv_unsigned (edenot E c)) ltac:(rewrite Z2Nat.id by lia; lia)) as He.
  rewrite <- (esubst_sound E c (ELit (bv_unsigned (edenot E c))) e) by (cbn [edenot]; apply Z_to_bv_bv_unsigned).
  apply eval_closed_sound. exact He.
Qed.

Lemma concretize_sound : forall segs E M kn e v,
  know_ok segs E M kn -> concretize kn e = Some v -> edenot E e = Z_to_bv 64 v.
Proof.
  intros segs E M kn e v Hkn H. unfold concretize in H.
  destruct (closedb e); [apply eval_closed_sound; exact H | eapply conc_try_sound; eassumption].
Qed.

Lemma foldK_denot : forall segs E base kn e,
  know_ok segs E base kn -> edenot E (foldK kn e) = edenot E e.
Proof.
  intros segs E base kn e Hkn. unfold foldK.
  assert (CC : edenot E (match concretize kn e with Some v => ELit v | None => e end) = edenot E e).
  { destruct (concretize kn e) as [v|] eqn:Hc; [|reflexivity].
    cbn [edenot]. symmetry. eapply concretize_sound; eassumption. }
  destruct e as [x|i|op a b|op a b|op a b|op a b|sx lo n e1|sx k i n]; try reflexivity;
  lazymatch goal with |- edenot E (match erange kn ?e0 with _ => _ end) = _ =>
    destruct (erange kn e0) as [[lo' hi']|] eqn:Hr; [|exact CC];
    destruct (Z.eqb lo' hi') eqn:Hq; [|exact CC];
    apply Z.eqb_eq in Hq; subst hi';
    pose proof (erange_sound segs E base kn e0 lo' lo' Hkn Hr) as Hb;
    pose proof (u64_range (edenot E e0)) as Hu;
    set (v := edenot E e0) in *;
    cbn [edenot]; apply bv_eq; rewrite Z_to_bv_unsigned;
    rewrite bv_wrap64_mod, Z.mod_small by lia; lia
  end.
Qed.

Lemma mkSlt_denot : forall segs E base kn c op a b,
  know_ok segs E base kn ->
  (forall x y, alu64 op x y = if branch_taken c x y then Z_to_bv 64 1 else Z_to_bv 64 0) ->
  edenot E (mkSlt kn c op a b) = alu64 op (edenot E a) (edenot E b).
Proof.
  intros segs E base kn c op a b Hkn Hop. unfold mkSlt.
  assert (Hd : forall t, decide_branch kn c a b = Some t ->
            edenot E (if t then ELit 1 else ELit 0) = alu64 op (edenot E a) (edenot E b)).
  { intros t Ht. rewrite Hop. rewrite (decide_branch_sound segs E base kn c a b t Hkn Ht). destruct t; reflexivity. }
  destruct a; destruct b; try apply mkAlu_denot;
    (destruct (decide_branch kn c _ _) as [[|]|]; [exact (Hd true eq_refl) | exact (Hd false eq_refl) | apply mkAlu_denot]).
Qed.

Lemma mkAluK0_denot : forall segs E base kn op a b,
  know_ok segs E base kn ->
  edenot E (mkAluK0 kn op a b) = alu64 op (edenot E a) (edenot E b).
Proof.
  intros segs E base kn op a b Hkn. unfold mkAluK0. destruct op; try apply mkAlu_denot.
  1: {   eapply mkSlt_denot; [exact Hkn|]. intros x y. rewrite alu_slt. reflexivity. }
  1: {   eapply mkSlt_denot; [exact Hkn|]. intros x y. rewrite alu_sltu. reflexivity. }
  -   destruct (expr_eqb a b) eqn:Heq.
    { apply expr_eqb_eq in Heq. subst b. cbn [edenot]. rewrite alu_xor. unfold v_xor. rewrite Z.lxor_nilpotent. reflexivity. }
    destruct (is_lit a); [apply mkAlu_denot|]. destruct b as [k| | | | | | |]; try apply mkAlu_denot.
    destruct (Z.eqb (k mod two64) (two64 - 1)) eqn:Hk; [|apply mkAlu_denot].
    apply Z.eqb_eq in Hk. rewrite mkAlu_denot. cbn [edenot]. rewrite alu_sub, alu_xor. unfold v_sub, v_xor.
    pose proof (u64_range (edenot E a)) as Hr.
    assert (Hb : bv_unsigned (Z_to_bv 64 k) = (2 ^ 64 - 1)%Z).
    { rewrite Z_to_bv_unsigned, bv_wrap64_mod. unfold two64 in Hk. exact Hk. }
    rewrite Hb, u_small by (unfold two64; lia). f_equal. symmetry. apply lxor_ones64. exact Hr.
  -   destruct (is_lit a); [apply mkAlu_denot|].
    destruct (shamt_of b 6) as [sh|] eqn:Hs; [|apply mkAlu_denot].
    destruct (shamt_of_sound E b 6 sh ltac:(lia) Hs) as [Hm Hr]. change (2 ^ 6)%Z with 64%Z in Hm.
    eapply mkSrl_denot; [exact Hkn | exact Hm].
  -   destruct (expr_eqb a b) eqn:Heq; [|eapply mkOr_denot; exact Hkn].
    apply expr_eqb_eq in Heq. subst b. rewrite alu_or. unfold v_or. rewrite Z.lor_diag. symmetry. apply Z_to_bv_bv_unsigned.
  -
    assert (Hcomm : alu64 ALU_AND (edenot E b) (edenot E a) = alu64 ALU_AND (edenot E a) (edenot E b)).
    { rewrite !alu_and. unfold v_and. rewrite Z.land_comm. reflexivity. }
    destruct a; destruct b; try (eapply mkAnd_denot; exact Hkn); try (eapply mkAndK_denot; exact Hkn);
      rewrite <- Hcomm; first [eapply mkAndK_denot; exact Hkn | eapply mkAnd_denot; exact Hkn].
Qed.

Lemma mkAluK_denot : forall segs E base kn op a b,
  know_ok segs E base kn ->
  edenot E (mkAluK kn op a b) = alu64 op (edenot E a) (edenot E b).
Proof.
  intros segs E base kn op a b Hkn. unfold mkAluK.
  rewrite (foldK_denot segs E base kn _ Hkn). eapply mkAluK0_denot. exact Hkn.
Qed.

Lemma pow2_log_sound : forall m k, pow2_log m = Some k ->
  (0 <= k < 64)%Z /\ ((m mod two64) = 2 ^ k)%Z.
Proof.
  intros m k H. unfold pow2_log in H.
  destruct (Z.ltb 0 (m mod two64) && Z.eqb (m mod two64) (2 ^ Z.log2 (m mod two64)) && Z.ltb (Z.log2 (m mod two64)) 64)%bool eqn:Hb;
    [|discriminate].
  injection H as <-.
  apply andb_prop in Hb as [Hb H3]. apply andb_prop in Hb as [H1 H2].
  apply Z.ltb_lt in H1. apply Z.eqb_eq in H2. apply Z.ltb_lt in H3.
  split; [split; [apply Z.log2_nonneg | exact H3] | exact H2].
Qed.

Lemma mkMdK_denot : forall segs E base kn op a b,
  know_ok segs E base kn ->
  edenot E (mkMdK kn op a b) = mul_div op (edenot E a) (edenot E b).
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#&LJp%1p%2p%3p%4p%5p%6p%7p%8p'2g00;fS10g01^gO1g01_fg01@lS11g00_dS12g004DS13Q!s%1g004iS14O1O1S15O1S16O1!s4%7O1S18O1S19g01a@S1:Q11Q12Q!sJ'pB1000Q!tH$abO1g02>mS1;g01c`S1<Q1<g01e;f6f5f4f3O4g06RSS1=f2O1Q1:g000OS1>O1g009=S1?Q1:Q1>O1f0O2S1@g00DYS1A!s='Q1=f3!sD$3!s9%Q!sB15!sB'AQ!u+$i\S1Bf:!sR'<f1g05g?S1Cf8f7f6O3S1DQ1;Q1<f7Q1Cf7f6f5O3S1EQ!s%0<Q1<f5!sn+g06SnS1Ff0O1g06UKS1Gf:g03;@S1Hf8g02Z`S1If0O1O4S1JQ1Di201xi211kn10112000021012100Q1DQ1Cf:f9f8O3S1KQ!s%,Cf;f:f9O3S1LQ1Li221bi231mi241ni253op0i262a0i272b0i282sxi292loi2:1ei2;1in011220008101231012430125126127!s1D4012812912412:!s4&112;124!vA7Q!v<%Q!v7&XWS1Mf8Q1Ig00iBS1Ng003IS1Og003fS1P!zP$!zH&Qf0O2Q1P!s7%2O1S1RO4S1SQ1D!v\:!vQ/LQ1L!uf~4i2<2op!t0$<00080!s#11i2=1z!tv2=01O2g03doS1TQ18f7Q1Bf:f6O2S1U!s2%5O2S1VO4O3i2>2HapB112>f1!{O56!~F$hZQ1>!|9%WO3g06VfS1Xf;!{C&4pB012>!s+$0!wS%!sk04!}-$L\S1Y!s:$O3!{q$AQ19!t^$!|#&0Q1Cf0!|#'ZQ!s%0!xd;JQ1Cf1!|r'[!w{7[Q1Cf3!{Y'\Q!s%,Cf4!{Y']Q1]!zy~4!u;@SQ!u0<!t}/!tr~!tr$!z#=O2Q!yc%0Q1UQ!yQ%f6Q1Xf9g03eYf5f4O4!s6'gg!s61hS!s61i?!s61kO!s6'<!y+0<!y+&!xb7g03l;S1^f7f1O3S1_!v^7_Q1CQ1^f9f3O3S1`Q!s%,!s>$:f4O3S1aQ1a!vv~4!v\'Q1^Q!}9'!|[$b!vf$4!uU$!uR&!|D'@!|R0Ff1!#9h$S1c!#:/5F!#:K&S1d!v`,?!#:,,Q1Gf>Q1Hf<Q!#8|&!uz&;Q1If4O1O3!v`5!u/0Bf?f;O2S1e!t'&!s]%2S1f!#3P$?2HppB112?!#3P4Ff4O1Q1WO3S1gg06XKf5f!u%&hg00MaS1iQ1ig007ZS1jg00:<S1kf!t/$lg00F>S1mf1Q1PQ!#>q$nO2O2S1o!t6$>g00N<S1pf5g00i_S1qO2Q1OQ1Qf1O2O3O2S1rQ!t2$Q1jQ1kf!sd$sQ1mf2Q!ss't!ss%Q1pf6Q!si-2O2O3S1u!v{,BQ1Gf@Q1Hf>Q1If3O1O!xV1BfBf>O2S1v!sU&If7!vM%w!xd$0!tX,!s_$mf4!tU+x!tU,9!tU/5!tU%yg00b<S1zQ19g02^mS1{Q1HQ1BfEfAO2S1|!s2$Q1If6O!uu$S1}!u/$AQ19f0!tu0FfBO2S1~!s2$Q1If;!tu$20O4O3pB0122Q1z!w%$5l;S21Q18f:O2S22!xT'>f0!tp&7O2S23!s^&=S24!sa%Q1pf:!sI%!u[$S25O2Q24f0Q22g05laS26f:O1O6g00d>S27Q18g00dhS28!t?&O2S29g05n=S2:!s:'6S2!#9A$>Q29!tS&6O2S2<O3S2=!tM&23!ty'9Q!vJ+GfCO2S2>Q!t0%8O2O3g00CYS2?!vx%3cS2@f0Q1kO2S2A!sO%g00^cS2B!#>r%S2Cg06Z4S2DQ18Q!su+<O2S2EO3i2@4div0n0112@000!|p$!v@'g01D<Q2?Q2@!ts$!t7$Fg00a\S2G!u'$>!y?$A!sK%!|B$2Q2G!ty$RFS2H!wH&2f1O3O1S2I!#GU%!s@+!|u$!#='$!sj%2f1!sj&!sQ%S2JQ2I!sF,3f2!sF0g06ZZ!tH%f0n2001!#8e%2!#8n%i2A1y!uG$A!#>C$!u/&2J!~n$A!s+$0!y;+8O2S2KQ1kg006KS2L!s;&Q1mQ1kQ1QO2S2M!|'&9O2S2N!sA'!sf$!z;$OO2!tl%!ue'!sl$!sT$PQ!sd+!sQ$Q!sd0;O2S2R!sd1S2S!sW%!tK&Tg00PeS2Ug00QAS2VQ1Qf<f1!w}$!s\$012>S2WQ2TQ2U!sb'!t-$!xg$XO2S2Y!t1+!sS$Zg00P4S2[f?!~3$S2\!tt&?O2S2]!sl'!sA$^!s4'pfA!s9&_O2S2`!u,1ag00QeS2bf@!sL&c!xg+Q1qQ1k!y'%!#8e$>fAg00R_S2eg005NS2fQ1qg002lS2g!t7&O2Q2_O2!y3,hg002ES2i!sG$Q1?g012VS2jg013!ud$k!w#'qO2eS2lO3S2mQ1iQ2`Q1mQ2_!t#&S2ng00ToS2og00UKS2pfB!u-&qeS2rQ2qf0Q2UQ2Tf6f0f1O2i2B1a!w6$BS2sQ2T!w30AO2S2tO2S2u!w,$BS2vf7Q1?Q2jg05?G!xB'O2Q2MeS2wO1S2x!w>&!sd$y!y40BO2S2z!y4'S2{f9Q!s[%|!s[&!sH$}!s[0CO2S2~O2S3!w_'31p-!{l&g00:ZS32g00;:S3!}@$0Q33O1g00VdS34!sK%JPS35!~$$O2f1g00<FS36!#GW$4S37g00<dS38Q!#Q~%JnS39g00=fS3:!s;'>QS3;g00?0S3<Q3<g00?PS3=Q39Q!sL&Q3;Q!sB$Q3=g00=BS3>!sB:@0S3?!tl%@[S3@!uG$kO2S3Ag00KRS3Bg00L9S3C!sA$!#Mo%2S3DO4g00AeS3EO7S3FQ1YQ3<O1Q!t:9Q!t5$Q!s}$A>S3GQ!sx&4O2S3HO4Q!sn%IO8S3J!ss,!uK;XNS3K!t79Fg00Y2S3L!sE7f4O6S3MO7S3N!t4'g00YVS3O!su9!uE@Hg00WgS3PQ3A!u:&O6O8O8g00BE!s`,=O2S3Qg00Bgf0f2!z}$?g00D9S3RO2!#7@$g00E3f0f2O2Q3RO3dg00E_!wY%f1O3O4S3Si2C4__ffpB212Ci2D8__varmap!s8$Di2E5__wit!s5$Ei2F4__x1!|n$Fi2G4__x2!s4$Gi2H4__p!sB%H!{5+Q1l!{b%f1!|4+3TQ1iQ1sf3O2S3U!#:0&Q1kO3S3Vg00[AS3W!#4i-!#5q,F!s+$G!s+$Hf0Q1mfD!#>d$3XfD!|q&DO2S3Yf1f?O5S3Zi2I7__arith!u@$Ii2J1H!s1$Ji2K6__sat2!s6$Ki2L!s6%1!s6$Li2M2z!s]%M!#6',!t5$?O2S3[!#65&3\ei2N2H!so%Ni2O2H!sk%Oi2P2H0!s2$Pi2Q!t/%!s6%Q!t5%!tK%!ta%O3!s-&4S3]!#<W&GQ2FO3S3^g00oGS3_!s<'?!#@82H!uu%`!#?A%9O2S3aO3S3b!sS$9f0Q2CQ!#?g$!sL+!yk$cO3S3d!#?b72g00mES3eQ11!#KB$1f1O1!#?T%11f2O1f!#]}+>Q27!#>X&7f3!#G|$S3f!#<m%!sI+!#?C%7f2f0O2!sc&1f3O1!#@1$!yI'gQ3f!sB&4O1!t$$!#?U'5kWf2!tJ%!#?W:R2b!zf%Ri2S2b!zd%S!s+$4S3hQ!uM43g!yw$R!s+$S!s+$4S3if0!vS$bQ3dQ!#Gw%5C>Q3`Q3aO2S3j!#G]&>Q27Q18f0O2S3k!s3%!w9&1BfIfEO2S3l!wB&>O2S3mO3!#<5$!#Gi+Q2g!s`&3`O2S3n!s4'cO2S3oO!#Gx+!t/'!#EH%gGS3p!sS'lO2S3qQ1pQ29!|7&rO2O2O2S3sf!#E2'!#HI&O!#AO&3t!t,,3sQ2gQ3q!wk%!sW021!t4$pQ3n!t2$!tC%!v+$u!t=&vO2S3wO2S3x!sy+f0!sx%Q2OO2S3y!#I{'3z!#I{'Q3wQ25O2Q!s:+!#Jm$!tl${!tl,1pf0!t9$f:!sm,|!#Jj+9!sl$S3}Q!s<'f9Q3|g0194S3~f9Q1nQ2PQ2SQ2WQ2ZQ2\Q2aQ2cQ2hQ2mQ2nQ!#?S-sQ2vQ2xQ2!tQ$32Q!#=<-Q!#=+$1O2S40Q!#<n%!#9q9Q!#9l:!#;<@Q3BQ!#;++4!#;lBHQ3GQ!#<|%nO2S42!sa+3O7S44!#;g'44O8Q3QQ3S!#8_$!#8S$!#8J$!#8B$!sk$!#Q?&0O2S45Q1m!wD&S46O2S47Q1o!#7V-f0fCf>O!#5l$I!#5>,!#5J$MQ1iQ2]Q1mf?!#R1%e!#63$!#6,$!#5a$!#6%4O3Q3}Q!x+$25!#IF$!tT&8!#IG'!s7&9!#B]%25!#9z'4:!s/';!#Hc%2V!sh%!#I,34<!#I,/!ya$4=!#H{/4>!#Jo%;O2S4?!#Jo+<!#Km+!|f$=O2S4@!#Jl14A!tQ/f>!tP5B!#JW5>O2S4C!sq-!sP$DQ2[!#Iy&4EQ2yQ!#J:-C!s?&FO2S4G!tS1HQ2b!#H,&4IQ!#Iz'CQ2eQ2fQ1qQ2g!sh&O2Q4F!#Ik,4JQ2i!sB$Q2lO3S4KQ1iQ4GQ1mQ4F!#IE&4LQ2oQ2pfD!t4&MeS4NQ4M!|f,!#H}&2~!uO$12BQ!#HM'CO2S4O!vm&3Y!x9,Pf3!#I{%;!#I{$!#Iv$Q2TQ!wn$12BS4Qf<Q2wO1Q4:!}l7!}bE!|6-!}m:!}@Hg00_!#6Q$!}H%QO2S4RQ18O3S4S!#C}&7S4T!}BG47!}E$lQ1mf1!zY$!y#0Ff0fHfC!}2'i2T!#?`$4!s6$Ti2U!s6%!#?V$U!}F%!}X:yQ1mfA!t2&!}XH!s{-TO3O6!#7T'Q3}!#7U$9O3eQ3{Q26f9O1O6Q3uQ!#ZK$9O2!sW+3vf9O3!#7_%:!#8E-Q!#;+'1BfJfF!y}%U!#XC$5O2Q2gQ4UQ2RO2S4V!#:W13yQ!#980!~8%WQ!sP,g01BdQ3l!#@v%!zY$3q!~2%3q!v&&g01FA!t5%Q2[!#<x-f;!t_%X!#46%Y!si&4XO2Q49!}N+Q3o!#5P%!}I1ZQ48Q4;Q4<Q!#3h'!~U$[Q2M!#62$!~n,@O2S4\O2S4]!sl1^!#3d/A!#3d4_!sG'u!#3R0`Q2[!}b+a!}<&DO2S4b!#3\/!~?%S4cO2S4d!tK1eQ2bfE!sG&f!#3\+F!#3\/!#3%&Q4c!#3\-gQ2i!sB$!#3\%hQ1iQ4dQ1mQ4c!#3\'i!#3\%G!t4&jeS4kQ4jQ2b!wS0D!t0$!wP%l!#I@,n!#I6&4m!#B'4fE!t3%n!t~'n!yj$n!wv&Q1p!s3'S4o!u2/pQ2i!sA%Q!#X?+nO2eS4qO3S4r!yh,4o!yh%4!xt'S4s!uJ%!tX0F!u6-teS4uQ4t!#XM'9!#5P-S4v!#XH2IO2S4w!#6S&S4xf:!#WO$4y!xG&I!#:I1JO2S4!#X%+4{!#6d'>!t:1|Q4Qf?!st&}Q4:!#Oc%!#6aT!#6V=!#T-83O6S4~O7!#@P+1!#64B!s+$HS50!#QY&iQ45f1O2Q1l!#68-!#Pn$S51f0Q1m!#3l+]fY!wi$5!#3h%52fCO!#6>$!#@j$T!#5M,!#6J7!#;#$!sv'VfR!sv%3O2ei2V2H!#7C$Vi2W2H!t#%W!s+$N!s+$!#6rMi2X!#8,$5!s6$XQ4YQ!#3Z14[Q4^Q4_Q4`Q4aQ4eQ4fQ4gQ4hQ4iQ!|U%4lQ4pQ4rQ4sQ!z3-4vQ4xQ4yQ!y0'!xw$Q!xp/!#GD67!xsD!#ZOBQ!#Yc+Q3IO8!x`HG!xf'4!tj-TQ3U!#WD%!#6z1!#Vh4S55!#Vk$N!#:Y$N!|5&NO2f4fIO!w&%!xqJ!|u-GO2S56O2S57!#<C$V!s+$!xaZ!s+$XO4!#3`&VO2g03`P!z-,KfG!z-%8Q2XQ25O3!#GC&XO2S59!{S0LfH!sS%:Q2fQ4@!#;8%!sJ$g!sM,MfI!#7d$CO2S5;!#H6,!s+%!#R++5:Q4@O2S5<!#<j'f0Q5;!#=1+?Q1>Q5<!#6Y$5<!#Of%~!s1%g03:@S5=!uU&!sM%m!sM+2[!#<8&S5>!#=E&o!#<Z1!#6Q-?!#6Q'!#<i15?!|5/g00OCS5@!uh,OfK!v7%AQ4\O2S5B!ta'AO2Q2u!~D'!vC-QfM!sY%CQ2z!t?5D!#=v%AO2S5EQ2MQ3!$:$%S5F!#=X/D!#=X35G!#J>/!#GB+!#=`%5HQ2[!#;f&5I!#8?%GO2!#=]/I!#<@%!tf1J!#<5+1BfSfO!u;%K!t4$S5L!#<7+3Y!#<7%!#<4/1BfTfP!s[%M!#<3&!{`$EO2S5N!y+$MQ5N!wQ%p!s3'S5O!#<=,5PQ2i!sA,!#qY&5NO2!#<6+1!#D;,UfQ!tB%R!t<&FO2S5SO2S5T!yK&TQ5S!uf,S5Ug00S<S5VQ5R!sA$S5W!sO$SQ1k!t6&mQ56!ts$3Q!}k%XO2Q1jQ5X!sJ$!ss,Yg00ScS5Z!sQ,[!v6&56!vF$!vD'!y9-Wf!t_$S5\!u'&HO2S5]O!#dI$!t%'^g00TIS5_Q5\Q5]O2S5`!t%']!#ds$5a!#GI+!t++XfT!t+%bQ4wO2Q5b!sz,c!#?V%!sB&S5deS5eQ5dQ2bfN!yO&!#CE,O!#CE/O!#CE&1p!s2&S5g!x+/hQ2i!s@$!#CO$5!$&6+Q5g!wU&g!#CW&5j!#CW%P!sq&keS5lQ5k!#CW2M!}t+S5mQ!#CD7!yl$S5!#CD05!#CD-!s3&S5!#CD-5p!z,$nQ1nQ4qO3S5q!u$-!#C5%5!#C5'5r!#C55!|7&s!t,&teS5uQ5!#C8+?!#A|/5!#C83R!ye&!sD$wf@!#B?$5!#Rl&RO!#C50!zn$y!z?,z!#C5'E!t71{Q4QfF!st&|!#Rm\1!#BSMQ1>Q45!#B@1!#a8$!z]+ffb!vP%}!uH&WO2S5~O2fKO!#\&-X!#;0,!#B>=!t$-_f[!x\%!s}$PO2S60O2O2ei2Y3H1!#ki$Yi2Z3H1!#kZ$Zi2[2H9!s2$[i2\2H8!s2$\i2]2H7!s2$]i2^2H6!s2$^i2_2H!#>A$_!s+$!#=\@!#=VAi2`!#C?$!t+%`f0Q5>Q!#:20Q5BQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5LQ5PQ5QQ5UQ5WQ5YQ5[Q5^Q5`Q5cQ!~3%5fQ5hQ5iQ5jQ!|i%5mQ5pQ5qQ5rQ!zf-5vQ5wQ5xQ!yf'!yU$Q!yN$p-0!#rE,!#Cq54!s<$!s+%!#z8$f2!#dM%3O2O4f1!s>'O4!#DDe!#dz\!#z,%g00WBS61!$H~%O!#dV&!#KD:5O6!#KA,!teRF!s|;6!s|1IO8!#FaJi2a4__x!#B%$!$%;$Hi2b4__p!~\%b!wy4T!#fL+3O2S62!$8l$iQ62f6!#3h&f3!#GC3!#GI6!$IN$H!s+$b!#GR$WQ1n!#6'%}!#ME%}fWQ5~f4fLfRO!|d%!~6JmQ1kQ60!#\k&Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$!}Bf!s+$`!#B{%=O2!#fZ+>O2S6!#Gd&3[!#Fq1!#[P'3mO2S6!$<\$!#4K%64!#Ej=@O!#Ej8!~[1!#Eb,PfLO2O2S65Q2t!t2,5!s1+2zO2S66!#5p5R!#;g%67Q2~O2S68!u<3!um$B!um%4P!s<'!#Ed,E!#Ed2!#Ea/5N!#Ea0Q2[fHQ1q!tj'fH!#E[1J!#>2$69O2S6:!tZ1b!#D/&!#EJ+5N!#A#$6;!#EM'5R!#>'%5SQ2g!#CR'6<O2Q5T!#={+Q2i!sC'!#D|&!s1$!#=}'X!zx&XQ56!wS,Q5V!#CY&!#D=&!#DK,]Q1p!#Bu'6=!u]%6=!#DK/Q5Z!sI'Q!#C/'2g!#BZ&!#Cr,Q5_!s<,!sM$4w!#Dj-!#Cd-YfU!x9%>Q4zO2Q6>!u_,oQ2pQ!s?&S6?eQ6?Q2b!#C1%!#C[+P!#C[/P!#C[,!#Bh%6@!v]0!s=$Q2lO3!vT,6@!v6%6@!se'!#CR$Q!sh&AeQ6A!x9$!#BV$!#C=+5s!#C'0s!#C'-!#A|%6B!x-2s!#C$&!tP-B!tP&B!sg'!#Bz4P!|r+S6CeQ6C!#;4'!#Bc'!#B&%12BQ!#BR'!yA,!#?1$T!xC,!#;d3fI!#n,$!s`%W!s`2X!~<-!#7:1!s%-g00FZS6DQ33g00HOS6Eg00I;S6F!sD%]YS6G!s1$1H7!sZ$4g01HX!sD%^BS6H!s<$!$\`&Q14Q!s9&kO2O4S6IO3g00GfS6J!s[%1GS6KQ!s%Fg001fS6L!$e/%6M!s/%O1S6NO1S6O!s2%PO1S6QO1S6RO1S6SO2O3Q!u6'\GS6T!uA&0S6U!t{&61!s%~!s%~!s%$!$`{%6V!v-'!s$~!s$:S6WO1O2S6XQ!xE$Q6RO2O3S6Y!w@%Q!w;$Q!w6+!$j_3!s%~!s%f7!uxE!s$sS6ZO1S6[!|S$!vr&QO2S6\O3S6]!vu'!s?%P!sJ,LO2S6^O3!s$%g00IdS6_O2S6`Q!~6$Q!s/,E!wc~!wc~!wc2!s%1!vP$!s$~!s$F2!vo%g01GN!vw$IO2S6a!wh'NO2S6bO3!#4D&!wE36Z!|Y%c!s?'!s`+MO2S6d!s`5!sP/^!t#=!vlV!s%~!s%U6W!wCF!s$~!s$$!xK&!wY'OO2S6eQ6bO3S6f!w@3X!s/'e!w_$S6gO3!w{4dQ!xB%!s$,Q!}g%h!}^'h!}g4G!s+$HQ1>Q!$ZG'!ta'KQ6S!$^S%6i!sW'!#7-']!y9&!t4+j!t''j!~u:e!s5'iQ6\!yt5XQ!un%g!sz-k!sq'k!#TR&!uW1O3!#Tb85Q1>f4O2f2!s806O2f7!#Th+!#Tv$!#U</3!sV07O2f5!sV/!#UDE!#S;9!#S889O6!#U=A!#U7$5O2S6lQ!$OU+3Q61!{4$!#=I%m!#UK,!#U0E9!#VoUDQ!$N]-S6n!$QaI!u#$61Q!tr%S6o!sn$!$=[&O8!t{Z!tNRVO2S6p!u90!tI\!#Z7CGQ3D!vF+q!$6;B!#[-E6o!#Zo'!sS?6o!tJ0!uY_!$Tt86nO6!w=JHQ3Pg00Z:!#GK$M>S6r!y^&6pO3Q6oO3!wOc!#fH,!s_;!$YGK!w,$p!w|+sO8!y6}BQ4R!x?'!tmN!$;k+!th~!}f+!%'p%!v/'t!tA+6q!}k]q!s_D!$IGD!y^+4S!yY+S6u!vhI6pQ3G!vh/!uBE6s!sHC4T!uM`6lQ3P!}m,!srD!#3M86t!#9\::!#en/6u!#en$!s$7!$,eKai2c4__x!%-P$ci2d4__x5!s4$di2e4__x6!s4$ei2f4__x7!s4$f!#fZ$!#fR8!s%0if7Q1mf3f!$'>$3V!#[1%8!$XN+!s8&3!#\G,f7!#\s-!#g&$!#g>%2QQ1m!%1J$!#]f'!sZ%5!sg%!$_^&!s<+2eQ2ff6f9O2f;!#Z],!#Xg$!#c+'f7!s0+;O2S6v!#a20!$HY%!s2$!$qU%f9O2S6w!s<&6wQ1mf9Q2ff:!$,}+f>!$,c5!t3$=O2S6x!uI-!s[+!u-$>f<!#\C$63fD!sq%=Q2f!sv&!#j-9!s+_!#jj6c!s+$d!s+$e!s+$f!#k&4Y!#h$-1pf]!#_P%y!#^y$!#aW'hfd!#aW$z!#\r%YO2S6{O2!#`~$Q6zQ!s4$6yfYQ6{Q6zf<f?f@fBfCfGf3f1fLfMfNfSfTOF!{8$I!#je,`!#jM,M!#je,!#jq$MQ!$2u-`f\!#`#$!$+9&Q!$H>%O2ei2g3H1!#x?$g!s+$!#lWd!#lKAi2h!#vm$!#x#$!$f&$PO2O4O3O6i2i2Hu!s:$i!s+$Ji2j2Hr!s2$jQ3pQ3qf:O2g01;e!s2$Q2[!$^i&!#k:&9!#l_8EO!#lX8?Q4AQ4BQ4DQ4EQ4HQ4IQ4JQ4KQ4LQ4NQ4M!$%B2A!#cX'!$%?8B!xj%|!#e:/6|!#e:,!s3&S6}!#e:0!s>$!#e:2}!#cV$6}!#e:<C!#e:,~eQ6~!$>5'!#e:+S!#e:'!$Du'FO2Q57!tM&50Q!$Aw%fH!sq$fH!$Ad1!#s&04b!$;J_O3O6Q3rf0O6i2k3Hk'!s>$kQ3xQ26Q3wO1O6!u[/Q3w!ut%:!s3+6Q3of2!sM+3dO2S70g06[;!s6$`Q3c!$R',!sL&jO2Q70O3eQ3bg05JW!$g9&O6O!$CV$JQ2@Q2KQ1kO2S71f0O!#~[$JQ4X!u#%l2Hb!s9$l!t&$9Q1}!%0H,!%0r+:O1O2S7!{E$e!s<&GfCQ1HfA!%1:&4O2g06[jS73fFfEfD!sF1f?O8O6i2m2HmpB012mi2n2Hk!s2$n!%'B$!$jg/!s/&!tm$!#:p$?!s+$1!%B^3F!%Ls$!%BY&S74Q1Xf>Q1^f:!%4i'!sh%i2o1o!%8U$o01021112=00f0O!$'Y$?!s+$o!sS$3!%KZ$000S75Q1Xf;Q1^f7g02]RS76!%9Z$!sP$4!sP%276S77!%=l$Q1Xf?Q1^f;g03P5!$mC&S78!sZ&R!s+$!$l~$<!sE'Q!se8QP!se,9!se@1;!se6Rk!se,:!seUTF!se,;!se@2?Q75Q75!sh&AQ1^f=g03Uaf3!sK&4S7<!sj&!$#F$!s2%9!s+$8!sM,!sr&1>!s+$!sr-W<!sr/=!wG'!s+$;!s+$1!sr3n0112:0108!x\$!%A/'<12B122!s1D!%Fs@!%Cg$nJ!%CgPS!%Cg$o6S7>!%Cg%7?!%Cg57?Q1CQ7>!%Cg%7@Q!s%+!s>%!%Cg$7AQ7A!%Cg~!%Cg'7>Q1UQ!%C^A!%CH'!%C2@Mf<Q1R!%C-$7>!%C-H7>Q1eQ!%Bo$pB!%Bi,gQ1hQ!%A7%tQ!%@W6Mf>Q1IQ1!$M]&3O!%Rw/O!u[1vQ!%@U+xQ1y!$vz$Q1{Q1M!#5q,Q1NQ2<!%Sg/7BO2O3S7C!%?v47>Q1~Q!%?_/2;Q!%=[;M!%<['!t5$K!t5-2!|~%19Q2AQ2>g06]QS7!%=7'EO3!%<}8Q3]Q3^Q!$}a8M!$}2'Q1NQ3t!t>,S7EO2S7FO3S7G!$}i'3`Q7D!#:A,S7H!$}_8Q3hQ!$zh&7GQ7H!$zh&6^7!sl$FO2S7I!$zh+!$z^'!t-&lQ!$zK71pQ3nQ!$z5>fiS7JQ3q!#<q/1NQ2O!uS/!$Mp$7L!vw$2S7M!$zB3!$z8-7M!tG$!$z8<7JQ!$|#'!uQ%NO2S7OO2S7P!sn+f0!sm%!$z,$7Q!sq'S7R!uU,7O!$4s$!s:+!t0&!wU$S!sr/7K!sg,T!sg-E!sg&TQ3~!s4%Q!$R+'!sm%UQ1m!sN'S7V!$z5&LQ!%?p%7WQ2MQ6vQ59!#EJ-S7X!$1M/=!$P337Y!$1P/!$t4/!sF$ZQ2[!%=n&7[!#CU%@O2S7\!$1Y/!$s&%7]O2S7^!tS1_Q2b!$t,&7`!$,q+B!$,q/B!$,2&7]!$HC,7aQ2i!sB$!$JD$7bQ1iQ7^!v/$]!$J<&7!$Kq%!$tz&7deS7eQ7d!$sK-66!#Em$S7fQ2xQ31Q2|Q4P!$],~!$],0!#\PCg016gQ!#Zl%!$rh$!#3U'3S7g!#Z8-!$]tK!$]q3!wy%Nf!#6Z-2!#Qo?!%5h%E!#H|$EQ5Nf1f@!$]t/J!#HA,!$HC01NQ4\!t9/!#ID$!$<bFJg06_KS7hQ7EQ3tQ25!%&ok!$L:-!w^?7gQ3G!#kZ+!%%?EmQ1Nf0!ug,f0!#L~%Ff0Q2~!#FE%!%%%7mQ1NQ3[!$1Q,3[!$vUIg00N\S7iQ1Q!%-8]!{h4!#r>$!vII!#lM$!#f=+!vI:Q2Mf!#JR$IS7j!u}62M!uhH!uXX!$nDs~Q43!#hyKHQ3BQ!%08'!$nSI7k!$nS'f1Q46O2Q1jf1!}B$!}f4HS7lf0Q4OfCf>!#SZ=1j!%/~%!%/|H5O5O4Q1iQ7UQ7VO2eO3Q7SQ26Q7EO1O6Q7N!#S5%7E!$}:,7NQ7E!$};&Q7KQ1!$}<,7JQ!$}'-1p!$}''7m!#;n+nQ3_!#p5$ggS7of:O1Q7n!sx'Q!sx,4WQ!s^,Q2i!#=M$Q7WQ7XQ7YQ7ZQ7[Q7_Q7`Q7aQ7bQ7cQ!#8r0!#8f'54Q55Q3Z!v]-!$l+/Q4]!vV;!#\~/!#YT-7Q!#YT$7QQ2O!#Y<$!u:%mQ!#?U058Q2X!#@E-!#46$m!vB%7m!$is'!s1$!#>h,mO2S7p!t2$!sK%S7qQ2[!vu,r!#=|&UO2Q2Y!#]O+!$kG%!#8T0S7s!#?H%<O2S7tQ2MQ6x!$@?%!%3&/!sS$u!#?P/?!#?P4v!$h]0[!#?P2wQ2[!#?,'xQ2}!#?F/!%#X%7yO2S7z!tI1{!$h\/NfJ!v}$3[O2S7|Q3\!y8&5A!#?V%4\Q2gQ!$kl%!vu%!s3+!#?_+}Q2i!s>'S7~Q4]Q!$g{-!$Mo%S80!xF%80!s6$!uL'S81Q5V!sL,!sJ$2t!$J6-2z!tH$!$lh$S83!~7$Q83!$g[084Q5Z!sL,5!#Gj&z!$LR$8!|z'68!$g6-87Q5_Q!$O$&88!s\'~!$JH1!$ky&89Q5K!sd,:!$fx&!sE';eS8<Q8;Q2b!$m%%S8=!#CP+J!#CP/J!#CP&69!vo-8>Q2i!sB$!#CP$8?Q1iQ6:Q1mQ69!#CP&8@!#CP%K!t4&AeS8BQ8A!$dQ'<!$c@/8C!#bX+!%$#%!s=$Df=!$cT$8E!#F3%JO!$H<0K!w'/F!#bt,Q!#k#-[fW!y:%!sZ$LO2S8GO2S8HQ8GO2Q8HfAO!$~#;!tf&6=!#6f&!$W,R!#3Z5!s+$XQ7h!~D$RQ25Q7rQ7sQ7tQ7uQ7vQ7wQ7xQ7{Q7|Q7}Q7~Q81Q82Q84Q85Q87Q88Q8:Q!x>%8=Q8>Q8?Q8@Q!w--8CQ8DQ8EQ8F!#GF_!$']9M!#zkF!$+W+8I!#<Q,8I!#F|X1if2Q1m!yT%!xz$f1!$}x/!#Fr5!x,$8HO2Q8G!xZ%!#f6$!xZ8mQ6=Q5]!xZviQ1Qf;Q1n!xY<2b!#Li&8J!}M,D!}M0D!#Mw'y!}M/KQ2i!sB$!}M&LQ1iQ7zQ1mQ7y!}M+M!}M&!%6t%8NeS8OQ8NQ2b!#4K+PQ2HQ86!$Yl'67!tO&2~Q68!#6h$!#4B%!tP/QQ2i!#4Z+RQ3!%tF+Q89!#6]%9Q3Y!}h/SQ5V!#4N+TQ1m!$yb%!$Ym'NQ5O!#6R$5O!#6R1UQ5Z!$y/'8VQ6!%qv&6<!#6D/WQ5_!$[s'8X!#9?&S!#6D-5XQ53!sY,Y!#69&!$x0%8ZeS8[Q8Z!|g4Q!#F|%!y]1!#F|&!yUn!yJ:8JQ8KQ8LQ8MQ!x:%8PQ8QQ8RQ8SQ8TQ8UQ8VQ8WQ8XQ8YQ!u<;kQ7l!|;'fLO2fLfG!#5j?!#rU%!u^r!#E{,pQ7qO2eO3!#p]%jQ!#\P$!#Dn$!#w|$B!#w|$!#DNX!#8z%3XfDf?!ub>7\!#DVIO6g03L=Q2OO1g03L[!%z#$Q7L!#re$p3Hm!#PG$pQ7PQ26Q7O!#tf37!#E-$!#HW%O!#tf47HO2S8\g06`!%\a$!#tf77IO2Q8\O3eQ7Gg06`_!#a7&!#tf,!#t[5!s3$!#tU&7C!#e#,|Q!#tG5MfAQ7BO4O2Q!#t>-!s=%!#t:$pB012!#t:$!#t-21!#t-C!#sj&7>!#sj3!#seN!#oE%;Q7>f7Q!#s[4!#ro17>f;Q!#sIO!sX%!#s<N!sX%:!sXT!#rzQ7>f=Q!#rkZ!sc%!#r\~!#r\G!t&$301!&8]/1000!tT%>!xx/012=01!xx+>!xx%!{6&1Bf6g06b5f4!u0%!#nK+f3!sD$f2O2!s/%1!$,<$ei2q3Hkn!t8$q!vc-B!w@%i2r2!sD&ri2s4base!s4$si2t1!#@Z$ti2u4segs!s4$uo").
Qed.

Lemma swrap32_neg : forall v, (2 ^ 64 - 2 ^ 31 <= v < 2 ^ 64)%Z ->
  Z_to_bv 64 (bv_swrap 32 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31)%Z. change (bv_modulus 32) with (2 ^ 32)%Z.
  replace ((v + 2 ^ 31) mod 2 ^ 32)%Z with (v + 2 ^ 31 - 2 ^ 64)%Z.
  - replace (v + 2 ^ 31 - 2 ^ 64 - 2 ^ 31)%Z with (v + (-1) * 2 ^ 64)%Z by lia.
    rewrite Z.mod_add by lia. reflexivity.
  - symmetry. rewrite <- (Z.mod_add _ (- 2 ^ 32) _) by lia. apply Z.mod_small. lia.
Qed.

Lemma mkAluwK0_denot : forall segs E base kn op a b,
  know_ok segs E base kn ->
  edenot E (mkAluwK0 kn op a b) = sext 64 (alu32 op (low32 (edenot E a)) (low32 (edenot E b))).
Proof.
  intros segs E base kn op a b Hkn. unfold mkAluwK0.
  assert (Hgen : forall (f : Z -> Z -> Z),
    (forall x y : word, (sext 64 (alu32 op (low32 x) (low32 y)) : word) = Z_to_bv 64 (bv_swrap 32 (f (bv_unsigned x) (bv_unsigned y)))) ->
    (forall x y : word, bv_unsigned (alu64 op x y) = ((f (bv_unsigned x) (bv_unsigned y)) mod 2 ^ 64)%Z) ->
    edenot E (let d := mkAlu op a b in
              match is_lit d with
              | Some v => ELit (zsx32 v)
              | None => match erange kn d with
                        | Some (lo, hi) => if sx32_stable lo hi then d else if zband32 kn d then d else mkAluw op a b
                        | None => if zband32 kn d then d else mkAluw op a b
                        end
              end) = sext 64 (alu32 op (low32 (edenot E a)) (low32 (edenot E b)))).
  { intros f Hw Hu. cbn zeta.
    pose proof (mkAlu_denot E op a b) as Hm.
    assert (Hcongr : bv_swrap 32 (f (bv_unsigned (edenot E a)) (bv_unsigned (edenot E b)))
                     = bv_swrap 32 (bv_unsigned (edenot E (mkAlu op a b)))).
    { rewrite Hm, Hu. symmetry.
      pose proof (Z.div_mod (f (bv_unsigned (edenot E a)) (bv_unsigned (edenot E b))) (2 ^ 64) ltac:(lia)) as D.
      set (t := f _ _) in *. set (q := (t / 2 ^ 64)%Z) in *.
      replace (t mod 2 ^ 64)%Z with (t + (- q * 2 ^ 32) * 2 ^ 32)%Z by lia.
      apply swrap32_shift. }
    destruct (is_lit (mkAlu op a b)) as [v|] eqn:Hl.
    - apply is_lit_some in Hl. rewrite Hw, Hcongr, Hl. cbn [edenot]. unfold zsx32.
      apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod. unfold two64. rewrite Z.mod_mod by lia.
      f_equal. apply bv_swrap_congr. unfold bv_wrap.
      change (bv_modulus 32) with (2 ^ 32)%Z.
      symmetry. apply Z.mod_mod_divide. exists (2 ^ 32)%Z. reflexivity.
    - assert (ZB : zband32 kn (mkAlu op a b) = true ->
                   edenot E (mkAlu op a b) = sext 64 (alu32 op (low32 (edenot E a)) (low32 (edenot E b)))).
      { intros Hz. unfold zband32 in Hz.
        destruct (lin_range (erange kn) (fst (lin_of (mkAlu op a b))) (snd (lin_of (mkAlu op a b)))) as [[zlo zhi]|] eqn:Hlr;
          [|discriminate].
        apply andb_prop in Hz as [Hz1 Hz2]. apply Z.ltb_lt in Hz1. apply Z.ltb_lt in Hz2.
        pose proof (lin_range_sound E (erange kn) (fun a0 lo0 hi0 Ha0 => erange_sound segs E base kn a0 lo0 hi0 Hkn Ha0) _ _ _ _ Hlr) as HL.
        pose proof (lin_of_sound E (mkAlu op a b)) as [q Hq]. unfold lden, uE in Hq.
        set (L := (fst (lin_of (mkAlu op a b)) + tden E (snd (lin_of (mkAlu op a b))))%Z) in *.
        rewrite Hw, Hcongr.
        set (u := bv_unsigned (edenot E (mkAlu op a b))) in *.
        replace u with (L + (- q * 2 ^ 32) * 2 ^ 32)%Z by lia. rewrite swrap32_shift.
        rewrite bv_swrap_small by (change (bv_half_modulus 32) with (2 ^ 31)%Z; lia).
        rewrite <- (Z_to_bv_bv_unsigned 64 (edenot E (mkAlu op a b))). fold u.
        apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod. rewrite Hq. symmetry. apply Z.mod_add. lia. }
      destruct (erange kn (mkAlu op a b)) as [[lo hi]|] eqn:Hr; [|destruct (zband32 kn (mkAlu op a b)) eqn:Hz; [exact (ZB eq_refl)|apply mkAluw_denot]].
      destruct (sx32_stable lo hi) eqn:Hhi; [|destruct (zband32 kn (mkAlu op a b)) eqn:Hz; [exact (ZB eq_refl)|apply mkAluw_denot]].
      unfold sx32_stable in Hhi. pose proof (erange_sound segs E base kn _ lo hi Hkn Hr) as Hb.
      pose proof (u64_range (edenot E (mkAlu op a b))) as Hr2.
      rewrite Hw, Hcongr. apply orb_prop in Hhi as [Hhi|Hlo].
      + apply Z.ltb_lt in Hhi. rewrite swrap32_small by lia. symmetry. apply Z_to_bv_bv_unsigned.
      + apply Z.leb_le in Hlo. unfold two64 in Hlo. rewrite swrap32_neg by lia. symmetry. apply Z_to_bv_bv_unsigned. }
  destruct op; try apply mkAluw_denot.
  - apply (Hgen (fun x y => (x + y)%Z)); [intros; rewrite w_addw; reflexivity | intros; apply u_add64].
  - apply (Hgen (fun x y => (x - y)%Z)); [intros; rewrite w_subw; reflexivity | intros; apply u_sub64].
Qed.

Lemma mkAluwK_denot : forall segs E base kn op a b,
  know_ok segs E base kn ->
  edenot E (mkAluwK kn op a b) = sext 64 (alu32 op (low32 (edenot E a)) (low32 (edenot E b))).
Proof.
  intros segs E base kn op a b Hkn. unfold mkAluwK.
  rewrite (foldK_denot segs E base kn _ Hkn). eapply mkAluwK0_denot. exact Hkn.
Qed.

Lemma extK0_denot : forall segs E base kn v,
  know_ok segs E base kn -> edenot E (extK0 kn v) = edenot E v.
Proof.
  intros segs E base kn v Hkn. unfold extK0.
  destruct v as [x|i|op a b|op a b|op a b|op a b|sx lo n e|sx k i n]; try reflexivity.
  destruct lo; [|reflexivity].
  destruct (Nat.leb n 7) eqn:Hn7; [|reflexivity].
  destruct (erange kn e) as [[lo hi]|] eqn:Hr; [|reflexivity].
  destruct (Z.ltb hi _) eqn:Hhi; [|reflexivity]. apply Z.ltb_lt in Hhi.
  pose proof (erange_sound segs E base kn e lo hi Hkn Hr) as Hb.
  cbn [edenot]. symmetry. apply bv_eq. destruct sx.
  - apply u_ext_sx0_small. lia.
  - apply u_ext_zx0_small. lia.
Qed.

Lemma extK_denot : forall segs E base kn v,
  know_ok segs E base kn -> edenot E (extK kn v) = edenot E v.
Proof.
  intros segs E base kn v Hkn. unfold extK.
  rewrite (foldK_denot segs E base kn _ Hkn). eapply extK0_denot. exact Hkn.
Qed.

Lemma flat_sc_sound : forall segs E base kn a n rest,
  know_ok segs E base kn -> (1 <= n)%nat -> (n <= 8)%nat ->
  scs_denot segs base E (flat_sc kn a n ++ rest) ->
  flat E a (Z.of_nat n) /\ scs_denot segs base E rest.
Proof.
  intros segs E base kn a n rest Hkn Hn1 Hn8 H. unfold flat_sc in H.
  destruct (base_range kn (a_base a)) as [[lo hi]|] eqn:Hb.
  - destruct (Z.leb 0 (lo + a_off a) && Z.leb (hi + a_off a + Z.of_nat n) (2 ^ 64))%bool eqn:Hc.
    + split; [|exact H]. apply andb_prop in Hc as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
      pose proof (base_range_sound segs E base kn _ _ _ Hkn Hb) as [A B].
      unfold flat, estart. lia.
    + apply scs_denot_cons in H as [Hf Hr]. cbn [sc_denot] in Hf. rewrite elenZ_elen in Hf by exact Hn8. auto.
  - apply scs_denot_cons in H as [Hf Hr]. cbn [sc_denot] in Hf. rewrite elenZ_elen in Hf by exact Hn8. auto.
Qed.

Lemma conc_expr_sound : forall segs E M kn e,
  know_ok segs E M kn -> edenot E (conc_expr kn e) = edenot E e.
Proof.
  intros segs E M kn e Hkn. unfold conc_expr.
  assert (Hg : forall e', edenot E (match concretize kn e' with Some v => ELit v | None => e' end) = edenot E e').
  { intros e'. destruct (concretize kn e') as [v|] eqn:Hc; [|reflexivity].
    symmetry. exact (concretize_sound segs E M kn e' v Hkn Hc). }
  destruct e; try reflexivity; apply Hg.
Qed.

Lemma enum_branch_sound : forall segs E M kn c a b t,
  know_ok segs E M kn -> enum_branch kn c a b = Some t ->
  branch_taken c (edenot E a) (edenot E b) = t.
Proof.
  intros segs E M kn c a b t Hkn H. unfold enum_branch in H.
  destruct (cond_probe c a b) as [e pos] eqn:Hp.
  destruct (concretize kn e) as [v|] eqn:Hc; [|discriminate]. injection H as <-.
  pose proof (concretize_sound segs E M kn e v Hkn Hc) as Hv.
  assert (Huv : bv_unsigned (edenot E e) = (v mod two64)%Z) by (rewrite Hv; apply u_lit64).
  set (x := edenot E a) in *. set (y := edenot E b) in *.
  pose proof (u64_range x) as Rx. pose proof (u64_range y) as Ry.
  assert (SUB : e = EAlu ALU_SLTU (EAlu ALU_SUB a b) (ELit 1%Z) -> (Z.eqb (v mod two64) 0 = negb (bv_eqb x y))).
  { intros ->. cbn [edenot] in Huv. fold x y in Huv. rewrite alu_sltu in Huv. unfold v_sltu, c_ltu, bv_ltu in Huv.
    rewrite u_sub64, (u_small 1) in Huv by lia. unfold bv_eqb.
    assert (D : ((bv_unsigned x - bv_unsigned y) mod 2 ^ 64 = 0)%Z <-> bv_unsigned x = bv_unsigned y).
    { split.
      - intros Hz. destruct (Z.lt_ge_cases (bv_unsigned x) (bv_unsigned y)).
        + rewrite <- (Z.mod_add _ 1) in Hz by lia. rewrite Z.mod_small in Hz by lia. lia.
        + rewrite Z.mod_small in Hz by lia. lia.
      - intros ->. rewrite Z.sub_diag. apply Z.mod_0_l. lia. }
    pose proof (Z.mod_pos_bound (bv_unsigned x - bv_unsigned y) (2 ^ 64) ltac:(lia)) as Hm.
    destruct (Z.ltb_spec ((bv_unsigned x - bv_unsigned y) mod 2 ^ 64) 1) as [Hl|Hl];
      rewrite u_lit64 in Huv; unfold two64 in *; rewrite <- Huv; cbn.
    + destruct (Z.eqb_spec (bv_unsigned x) (bv_unsigned y)) as [E1|N1]; [reflexivity|]. exfalso. apply N1, D. lia.
    + destruct (Z.eqb_spec (bv_unsigned x) (bv_unsigned y)) as [E1|N1]; [|reflexivity]. exfalso. apply D in E1. lia. }
  assert (SLTU : e = EAlu ALU_SLTU a b -> (Z.eqb (v mod two64) 0 = negb (bv_ltu x y))).
  { intros ->. cbn [edenot] in Huv. fold x y in Huv. rewrite alu_sltu in Huv. unfold v_sltu, c_ltu in Huv.
    destruct (bv_ltu x y); rewrite u_lit64 in Huv; unfold two64 in *; rewrite <- Huv; reflexivity. }
  assert (SLT : e = EAlu ALU_SLT a b -> (Z.eqb (v mod two64) 0 = negb (bv_lts x y))).
  { intros ->. cbn [edenot] in Huv. fold x y in Huv. rewrite alu_slt in Huv. unfold v_slt, c_lts in Huv.
    destruct (bv_lts x y); rewrite u_lit64 in Huv; unfold two64 in *; rewrite <- Huv; reflexivity. }
  destruct c; cbn [cond_probe] in Hp; injection Hp as <- <-; cbn [branch_taken];
    first [ rewrite (SUB eq_refl) | rewrite (SLTU eq_refl) | rewrite (SLT eq_refl) ];
    try reflexivity;
    first [ destruct (bv_eqb x y); reflexivity
          | destruct (bv_lts x y); reflexivity
          | destruct (bv_ltu x y); reflexivity ].
Qed.

Lemma to_saddrK_denot : forall segs E M kn e imm,
  know_ok segs E M kn -> adenot E (to_saddrK kn e imm) = v_addi (edenot E e) imm.
Proof.
  intros segs E M kn e imm Hkn. unfold to_saddrK.
  destruct (split_lit e) as [b k] eqn:Hs.
  destruct b; try (destruct (concretize kn (mkAlu ALU_ADD e (ELit imm))) as [v|] eqn:Hc;
                   [ unfold adenot; cbn [a_base a_off edenot];
                     pose proof (concretize_sound segs E M kn _ v Hkn Hc) as Hv; rewrite mkAlu_denot in Hv; cbn [edenot] in Hv;
                     unfold v_addi; apply bv_eq; rewrite !Z_to_bv_unsigned, !bv_wrap64_mod; rewrite Z.mod_0_l by lia; rewrite Z.add_0_l;
                     apply (f_equal bv_unsigned) in Hv; rewrite Z_to_bv_unsigned, bv_wrap64_mod in Hv; rewrite <- Hv;
                     rewrite alu_add; unfold v_add; rewrite !Z_to_bv_unsigned, !bv_wrap64_mod;
                     rewrite Zplus_mod_idemp_r; reflexivity
                   | apply to_saddr_denot ]).
  apply to_saddr_denot.
Qed.

Section StepSound.
Variable segs : list Segment.

Definition st_ok (E : env) (base rom : word -> option byte)
                 (ss : sym_state) (ms : machine_state) : Prop :=
  exists regs, ms = mkst regs (Z_to_bv 64 (s_pc ss)) (mem_denot E base (s_log ss)) rom
            /\ regs_ok E (s_regs ss) regs
            /\ log_flat E (s_log ss)
            /\ know_ok segs E base (s_know ss).

Definition resv_denot (E : env) (r : option saddr) : option word :=
  match r with Some a => Some (adenot E a) | None => None end.

Definition st_okR (E : env) (base rom : word -> option byte)
                  (ss : sym_state) (ms : machine_state) : Prop :=
  exists regs, ms = mkstR regs (Z_to_bv 64 (s_pc ss)) (mem_denot E base (s_log ss)) rom
                              (resv_denot E (s_resv ss))
            /\ regs_ok E (s_regs ss) regs
            /\ log_flat E (s_log ss)
            /\ know_ok segs E base (s_know ss).

Lemma st_ok_R : forall E base rom ss ms,
  st_ok E base rom ss ms -> st_okR E base rom (clr ss) ms.
Proof.
  intros E base rom ss ms (regs & -> & HR & HL & HK). exists regs.
  split; [reflexivity|]. split; [exact HR|]. split; [exact HL|exact HK].
Qed.

Lemma st_okR_ok : forall E base rom ss ms,
  st_okR E base rom ss ms -> s_resv ss = None -> st_ok E base rom ss ms.
Proof.
  intros E base rom ss ms (regs & -> & HR & HL & HK) Hr. exists regs. rewrite Hr.
  split; [reflexivity|]. split; [exact HR|]. split; [exact HL|exact HK].
Qed.

Lemma s_clean_None : forall ss, s_clean ss = true <-> s_resv ss = None.
Proof. intros ss. unfold s_clean. destruct (s_resv ss); split; intros H; congruence. Qed.

Lemma msize_bytes_range : forall sz, (1 <= msize_bytes sz)%nat /\ (msize_bytes sz <= 8)%nat.
Proof. destruct sz; cbn; lia. Qed.

Lemma msize_bytes_R : forall sz, SymStepR.msize_bytes sz = msize_bytes sz.
Proof. destruct sz; reflexivity. Qed.

Lemma amo_nbytes_sz : forall wd, amo_nbytes wd = msize_bytes (amo_sz wd).
Proof. destruct wd; reflexivity. Qed.

Lemma amo_msize_sz : forall wd, amo_msize wd = amo_sz wd.
Proof. destruct wd; reflexivity. Qed.

Lemma v_addi_0 : forall x : word, v_addi x 0 = x.
Proof. intros x. unfold v_addi. apply Z_to_bv_u_plus0. Qed.

Lemma wrap_swrap : forall n z, bv_wrap n (bv_swrap n z) = bv_wrap n z.
Proof. intros n z. unfold bv_swrap, bv_wrap. rewrite Zminus_mod_idemp_l. f_equal. lia. Qed.

Lemma low32_sext64_32 : forall v : bv 32, low32 (sext 64 v) = v.
Proof.
  intros v. apply bv_eq. rewrite low32_unsigned, sext32_unsigned.
  rewrite bv_wrap_bv_wrap by lia. rewrite wrap_swrap. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma sym_read_sound : forall E base ss scr a n sx' v scs scr' nx',
  sym_read segs ss (facts_of (s_know ss)) scr a n sx' = Some (v, scs, scr', nx') ->
  scs_denot segs base E scs ->
  log_flat E (s_log ss) -> know_ok segs E base (s_know ss) ->
  (1 <= n)%nat -> (n <= 8)%nat ->
  flat E a (Z.of_nat n) /\
  exists bs, rdn segs (mem_denot E base (s_log ss)) (adenot E a) n = Some bs
             /\ length bs = n
             /\ Z_to_bv 64 (extz sx' n (bytes_le_to_Z bs)) = edenot E v.
Proof.
  intros E base ss scr a n sx' v scs scr' nx' Hs Hsc Hlf Hkn Hn1 Hn8.
  set (mem := mem_denot E base (s_log ss)) in *.
  pose proof (facts_of_ok segs E base _ Hkn) as Hfk. set (fk := facts_of (s_know ss)) in *.
  unfold sym_read in Hs.
  pose proof (log_lookup_sound segs E base fk (s_log ss) (a_base a) (a_off a) n sx' (sc_hints scr) [] Hfk Hlf Hn1 Hn8) as HL.
  destruct (log_lookup fk (s_log ss) (a_base a) (a_off a) n sx' (sc_hints scr) []) as [v0 lscs lh|lscs lh|] eqn:Hll;
    [ | | discriminate].
  -
    injection Hs as <- <- <- <-.
    apply (flat_sc_sound segs E base fk _ _ _ Hfk Hn1 Hn8) in Hsc as [Hfl Hsc].
    split; [exact Hfl|].
    destruct (HL Hsc ltac:(destruct a; exact Hfl)) as (bs & Hrd & Hlen & Hval).
    exists bs. split; [destruct a; exact Hrd|]. split; [exact Hlen|].
    rewrite (extK_denot segs E base fk v0 Hfk). exact Hval.
  -
    pose proof (know_lookupA_sound segs E base fk base (s_know ss) (a_base a) (a_off a) n sx' lh lscs Hfk Hkn Hn1 Hn8) as HK.
    pose proof (know_lookupA_acc fk segs (s_know ss) (a_base a) (a_off a) n sx' lh lscs) as HKacc.
    destruct (know_lookupA fk segs (s_know ss) (a_base a) (a_off a) n sx' lh lscs) as [v0 kscs kh|kscs kh|] eqn:Hkl;
      [ | | discriminate].
    +
      injection Hs as <- <- <- <-.
      apply (flat_sc_sound segs E base fk _ _ _ Hfk Hn1 Hn8) in Hsc as [Hfl Hsc].
      split; [exact Hfl|].
      destruct HKacc as [pre ->].
      assert (Hlscs : scs_denot segs base E lscs) by (apply scs_denot_app in Hsc as [_ H]; exact H).
      destruct (HK Hsc ltac:(destruct a; exact Hfl)) as (bs & Hrd & Hlen & Hval).
      exists bs. split.
      * destruct a; cbn [a_base a_off] in *. unfold mem. rewrite (HL Hlscs Hfl). exact Hrd.
      * split; [exact Hlen|]. rewrite (extK_denot segs E base fk v0 Hfk). exact Hval.
    +
      injection Hs as <- <- <- <-.
      apply (flat_sc_sound segs E base fk _ _ _ Hfk Hn1 Hn8) in Hsc as [Hfl Hsc].
      split; [exact Hfl|].
      apply scs_denot_cons in Hsc as [Hrb Hsc]. cbn [sc_denot] in Hrb.
      destruct Hrb as (bs & Hrd & Hval).
      destruct HKacc as [pre ->].
      assert (Hlscs : scs_denot segs base E lscs) by (apply scs_denot_app in Hsc as [_ H]; exact H).
      assert (Hrd' : rdn segs mem (adenot E a) n = Some bs).
      { destruct a; cbn [a_base a_off] in *. unfold mem. rewrite (HL Hlscs Hfl). exact Hrd. }
      exists bs. split; [exact Hrd'|]. split; [exact (rdn_length _ _ _ _ _ Hrd')|]. exact Hval.
Qed.

Lemma storeok_sc_sound : forall E base fk a n,
  know_ok segs E base fk -> flat E a (Z.of_nat n) -> (1 <= n)%nat -> (n <= 8)%nat ->
  scs_denot segs base E (storeok_sc fk a n) ->
  RiscvSemantics.store_ok segs base (adenot E a) n = true.
Proof.
  intros E base fk a n Hfk Hfl Hn1 Hn8 Hsc.
  unfold storeok_sc in Hsc.
  destruct (wr_covered fk fk a n) eqn:Hw.
  - clear Hsc. revert Hw. pose proof Hfk as Hall. generalize Hfk. generalize fk at 1 3 as kn. intros kn Hkn0 Hw.
    induction kn as [|K rest IH]; cbn [wr_covered] in Hw; [discriminate|].
    apply Forall_cons_iff in Hkn0 as [HK Hrest].
    destruct K as [| | | | | |[kb kk] len| | |]; try (apply IH; assumption).
    cbn [kentry_ok] in HK. destruct HK as [Hflk Hs0]. unfold elenZ in Hflk, Hs0.
    match type of Hw with (if ?c then _ else _) = _ => destruct c eqn:Hc end.
    { destruct (expr_eqb (a_base a) kb && Z.leb kk (a_off a))%bool eqn:H12; [|discriminate].
      apply andb_prop in H12 as [H1 H2].
      apply expr_eqb_eq in H1. apply Z.leb_le in H2.
      destruct (xlo fk len) as [l|] eqn:Hxl; [|discriminate]. apply Z.leb_le in Hc. rename Hc into H3.
      pose proof (xlo_sound segs E base fk len l Hall Hxl) as Hl.
      replace (adenot E a) with (Z_to_bv 64 (estart E (SA kb kk) + (a_off a - kk))).
      + apply Hs0; lia.
      + apply bv_eq. rewrite (flat_u E _ _ Hfl). unfold estart. cbn [a_base a_off]. rewrite <- H1.
        destruct Hfl as (?&?&?&?). unfold estart in *. rewrite u_small by lia. lia. }
    match type of Hw with (if ?c then _ else _) = _ => destruct c eqn:Hxi; [|apply IH; assumption] end.
    destruct (xinside_sound segs E base fk _ _ _ _ _ _ Hall Hxi) as [I1 I2].
    replace (SA (a_base a) (a_off a)) with a in I1, I2 by (destruct a; reflexivity).
    unfold elenZ in I2. cbn [edenot] in I2. rewrite u_lit64 in I2. unfold two64 in I2. rewrite Z.mod_small in I2 by lia.
    replace (adenot E a) with (Z_to_bv 64 (estart E (SA kb kk) + (estart E a - estart E (SA kb kk)))).
    + apply Hs0; lia.
    + apply bv_eq. rewrite (flat_u E _ _ Hfl).
      destruct Hfl as (?&?&?&?). rewrite u_small by lia. lia.
  - apply scs_denot_cons in Hsc as [Hok _]. cbn [sc_denot] in Hok. exact Hok.
Qed.

Lemma resv_inval_sound : forall E r a r',
  resv_inval r a = Some r' ->
  resv_inval_w (resv_denot E r) (adenot E a) = resv_denot E r'.
Proof.
  intros E r a r' H. unfold resv_inval in H. destruct r as [ra|].
  - destruct (saddr_eqb ra a) eqn:Heq.
    + injection H as <-. apply saddr_eqb_eq in Heq. subst ra. cbn. rewrite Z.eqb_refl. reflexivity.
    + destruct (expr_eqb (a_base ra) (a_base a) && negb (Z.eqb ((a_off ra - a_off a) mod two64) 0))%bool eqn:Hc;
        [|discriminate].
      injection H as <-. apply andb_prop in Hc as [Hb Hne]. apply expr_eqb_eq in Hb.
      apply negb_true_iff in Hne. apply Z.eqb_neq in Hne.
      cbn [resv_denot resv_inval_w].
      destruct (Z.eqb (bv_unsigned (adenot E ra)) (bv_unsigned (adenot E a))) eqn:Hz; [|reflexivity].
      exfalso. apply Z.eqb_eq in Hz. apply Hne.
      unfold adenot, v_addi in Hz. rewrite Hb in Hz. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod in Hz.
      unfold two64.
      set (u := bv_unsigned (edenot E (a_base a))) in *.
      replace (a_off ra - a_off a)%Z with ((u + a_off ra) - (u + a_off a))%Z by lia.
      rewrite Zminus_mod, Hz, Z.sub_diag. reflexivity.
  - injection H as <-. reflexivity.
Qed.

Lemma amo_alignedb_sound : forall E M kn e wd,
  know_ok segs E M kn -> amo_alignedb kn e wd = true ->
  (bv_unsigned (edenot E e) mod amo_bytes wd = 0)%Z.
Proof.
  intros E M kn e wd Hkn H. unfold amo_alignedb in H.
  set (k := match wd with AW => 2%Z | AD => 3%Z end) in H.
  destruct (lin_lowbits_kn kn e k) as [r|] eqn:Hl; [|discriminate].
  apply Z.eqb_eq in H. subst r.
  assert (Hk : (0 <= k <= 64)%Z) by (subst k; destruct wd; lia).
  destruct (lin_lowbits_kn_sound segs E M kn e k 0 Hkn Hk Hl) as [Hm _].
  replace (amo_bytes wd) with (2 ^ k)%Z by (subst k; destruct wd; reflexivity).
  exact Hm.
Qed.

Lemma amo_val_alu32 : forall op o (a b : bv 32),
  amo_aluop op = Some (Some o) -> amo_val op a b = alu32 o a b.
Proof. intros op o a b H; destruct op; cbn in H; try discriminate; injection H as <-; reflexivity. Qed.

Lemma amo_val_alu64 : forall op o (a b : word),
  amo_aluop op = Some (Some o) -> amo_val op a b = alu64 o a b.
Proof. intros op o a b H; destruct op; cbn in H; try discriminate; injection H as <-; reflexivity. Qed.

Lemma amo_val_swap : forall op n (a b : bv n),
  amo_aluop op = Some None -> amo_val op a b = b.
Proof. intros op n a b H; destruct op; cbn in H; try discriminate; reflexivity. Qed.

Lemma amo_store_bytes_newval : forall E M fk op aop wd bs vold src,
  know_ok segs E M fk ->
  amo_aluop op = Some aop ->
  length bs = msize_bytes (amo_sz wd) ->
  edenot E vold = load_result (amo_sz wd) true bs ->
  amo_store_bytes op wd bs (edenot E src)
  = word_to_le_bytes (msize_bytes (amo_sz wd)) (edenot E (amo_newval fk wd aop vold src)).
Proof.
  intros E M fk op aop wd bs vold src Hfk Hop Hlen Hold.
  unfold amo_store_bytes, amo_newval.
  destruct wd; cbn [amo_sz msize_bytes] in *.
  -
    destruct aop as [o|].
    + rewrite (mkAluwK_denot segs E M fk o vold src Hfk). cbn [edenot]. rewrite Hold.
      unfold load_result. rewrite low32_sext64_32.
      rewrite (amo_val_alu32 op o _ _ Hop).
      rewrite <- store_bytes_low32, low32_sext64_32. reflexivity.
    + rewrite (amo_val_swap op 32 _ _ Hop). apply store_bytes_low32.
  -
    destruct aop as [o|].
    + rewrite (mkAluK_denot segs E M fk o vold src Hfk). cbn [edenot]. rewrite Hold.
      unfold load_result. rewrite (amo_val_alu64 op o _ _ Hop). reflexivity.
    + rewrite (amo_val_swap op 64 _ _ Hop). reflexivity.
Qed.

Lemma sym_step_sound_load : forall E base rom ss regs sz sx rd rs imm ss' scs scr scr' w,
  fetch_word segs (Z_to_bv 64 (s_pc ss)) = Some w ->
  is_ecall w = false ->
  decode_any w = Some (Load sz sx rd rs imm, 4%Z) ->
  sym_step segs (Load sz sx rd rs imm) ss scr = SOk ss' scs scr' ->
  scs_denot segs base E scs ->
  regs_ok E (s_regs ss) regs -> log_flat E (s_log ss) -> know_ok segs E base (s_know ss) ->
  exists ms', RiscvSemantics.step segs (mkstR regs (Z_to_bv 64 (s_pc ss)) (mem_denot E base (s_log ss)) rom
                                              (resv_denot E (s_resv ss))) = MachineOk ms'
              /\ st_okR E base rom ss' ms'.
Proof.
  intros E base rom ss regs sz sx rd rs imm ss' scs scr scr' w Hf He Hd Hs Hsc Hregs Hlf Hkn.
  set (mem := mem_denot E base (s_log ss)) in *.
  cbn [sym_step] in Hs.
  pose proof (facts_of_ok segs E base _ Hkn) as Hfk. set (fk := facts_of (s_know ss)) in *.
  set (n := msize_bytes sz) in Hs.
  set (sx' := match sz with SZ8 => false | _ => sx end) in Hs.
  set (a := to_saddrK fk (sr_get (s_regs ss) rs) (bv_signed imm)) in Hs.
  pose proof (msize_bytes_range sz) as Hnr. fold n in Hnr. destruct Hnr as [Hn1 Hn8].
  assert (Hadr : adenot E a = v_addi (getr regs rs) (bv_signed imm)).
  { subst a. rewrite (to_saddrK_denot segs E base fk _ _ Hfk), Hregs. reflexivity. }
  assert (Hsx : sx' = eff_sx sz sx) by (subst sx'; destruct sz; reflexivity).
  destruct (sym_read segs ss fk scr a n sx') as [[[[v rscs] rscr] nx']|] eqn:Hr; [|discriminate].
  injection Hs as <- <- <-.
  destruct (sym_read_sound E base ss scr a n sx' v rscs rscr nx' Hr Hsc Hlf Hkn Hn1 Hn8)
    as [Hfl (bs & Hrd & Hlen & Hval)].
  rewrite Hadr in Hrd.
  eexists; split.
  - apply (stepR_load segs regs _ mem rom _ w sz sx rd rs imm bs Hf He Hd). rewrite msize_bytes_R. exact Hrd.
  - exists (if bv_eqb rd 0 then regs else regupd regs rd (load_result sz sx bs)).
    split; [cbn [s_pc s_log s_resv]; rewrite v_addi_lit; reflexivity|].
    cbn [s_regs s_log s_know]. split; [|split; [exact Hlf | exact Hkn]].
    apply regs_ok_upd; [exact Hregs|].
    rewrite load_result_val by exact Hlen. rewrite <- Hsx. fold n. symmetry. exact Hval.
Qed.

Lemma sym_step_sound_store : forall E base rom ss regs sz rs1 rs2 imm ss' scs scr scr' w,
  fetch_word segs (Z_to_bv 64 (s_pc ss)) = Some w ->
  is_ecall w = false ->
  decode_any w = Some (Store sz rs1 rs2 imm, 4%Z) ->
  sym_step segs (Store sz rs1 rs2 imm) ss scr = SOk ss' scs scr' ->
  scs_denot segs base E scs ->
  regs_ok E (s_regs ss) regs -> log_flat E (s_log ss) -> know_ok segs E base (s_know ss) ->
  exists ms', RiscvSemantics.step segs (mkstR regs (Z_to_bv 64 (s_pc ss)) (mem_denot E base (s_log ss)) rom
                                              (resv_denot E (s_resv ss))) = MachineOk ms'
              /\ st_okR E base rom ss' ms'.
Proof.
  intros E base rom ss regs sz rs1 rs2 imm ss' scs scr scr' w Hf He Hd Hs Hsc Hregs Hlf Hkn.
  set (mem := mem_denot E base (s_log ss)) in *.
  cbn [sym_step] in Hs.
  pose proof (facts_of_ok segs E base _ Hkn) as Hfk. set (fk := facts_of (s_know ss)) in *.
  set (n := msize_bytes sz) in *.
  set (a := to_saddrK fk (sr_get (s_regs ss) rs1) (bv_signed imm)) in *.
  destruct (resv_inval (s_resv ss) a) as [r'|] eqn:Hri; [|discriminate].
  injection Hs as <- <- <-.
  pose proof (msize_bytes_range sz) as Hnr. fold n in Hnr. destruct Hnr as [Hn1 Hn8].
  assert (Hadr : adenot E a = v_addi (getr regs rs1) (bv_signed imm)).
  { subst a. rewrite (to_saddrK_denot segs E base fk _ _ Hfk), Hregs. reflexivity. }
  apply (flat_sc_sound segs E base fk _ _ _ Hfk Hn1 Hn8) in Hsc as [Hfl Hsc].
  pose proof (storeok_sc_sound E base fk a n Hfk Hfl Hn1 Hn8 Hsc) as Hok.
  assert (Hok' : RiscvSemantics.store_ok segs mem (v_addi (getr regs rs1) (bv_signed imm)) n = true).
  { rewrite <- Hadr. unfold mem. eapply store_ok_mono; [apply mem_denot_grows | exact Hok]. }
  eexists; split.
  - apply (stepR_store segs regs _ mem rom _ w sz rs1 rs2 imm Hf He Hd). rewrite msize_bytes_R. exact Hok'.
  - exists regs. split.
    + cbn [s_pc s_log s_resv mem_denot]. rewrite v_addi_lit, msize_bytes_R. fold n.
      rewrite Hadr, (Hregs rs2), <- (resv_inval_sound E _ _ _ Hri), Hadr. reflexivity.
    + cbn [s_regs s_log s_know]. split; [exact Hregs|]. split; [|exact Hkn].
      cbn [log_flat]. split; [exact Hn8|]. split; [exact Hfl | exact Hlf].
Qed.

Lemma sym_step_sound_lr : forall E base rom ss regs wd aq rl rd rs ss' scs scr scr' w,
  fetch_word segs (Z_to_bv 64 (s_pc ss)) = Some w ->
  is_ecall w = false ->
  decode_any w = Some (Lr wd aq rl rd rs, 4%Z) ->
  sym_step segs (Lr wd aq rl rd rs) ss scr = SOk ss' scs scr' ->
  scs_denot segs base E scs ->
  regs_ok E (s_regs ss) regs -> log_flat E (s_log ss) -> know_ok segs E base (s_know ss) ->
  exists ms', RiscvSemantics.step segs (mkstR regs (Z_to_bv 64 (s_pc ss)) (mem_denot E base (s_log ss)) rom
                                              (resv_denot E (s_resv ss))) = MachineOk ms'
              /\ st_okR E base rom ss' ms'.
Proof.
  intros E base rom ss regs wd aq rl rd rs ss' scs scr scr' w Hf He Hd Hs Hsc Hregs Hlf Hkn.
  set (mem := mem_denot E base (s_log ss)) in *.
  cbn [sym_step] in Hs.
  pose proof (facts_of_ok segs E base _ Hkn) as Hfk. set (fk := facts_of (s_know ss)) in *.
  set (n := msize_bytes (amo_sz wd)) in Hs.
  destruct (amo_alignedb fk (sr_get (s_regs ss) rs) wd) eqn:Hal; [|discriminate].
  set (a := to_saddrK fk (sr_get (s_regs ss) rs) 0) in Hs.
  pose proof (msize_bytes_range (amo_sz wd)) as Hnr. fold n in Hnr. destruct Hnr as [Hn1 Hn8].
  assert (Hadr : adenot E a = getr regs rs).
  { subst a. rewrite (to_saddrK_denot segs E base fk _ _ Hfk), Hregs. apply v_addi_0. }
  destruct (sym_read segs ss fk scr a n (amo_sx wd)) as [[[[v rscs] rscr] nx']|] eqn:Hr; [|discriminate].
  injection Hs as <- <- <-.
  destruct (sym_read_sound E base ss scr a n (amo_sx wd) v rscs rscr nx' Hr Hsc Hlf Hkn Hn1 Hn8)
    as [Hfl (bs & Hrd & Hlen & Hval)].
  rewrite Hadr in Hrd.
  pose proof (amo_alignedb_sound E base fk _ wd Hfk Hal) as HA. rewrite <- (Hregs rs) in HA.
  eexists; split.
  - apply (stepR_lr segs regs _ mem rom _ w wd aq rl rd rs bs Hf He Hd HA). rewrite amo_nbytes_sz. exact Hrd.
  - exists (if bv_eqb rd 0 then regs else regupd regs rd (load_result (amo_msize wd) true bs)).
    split; [cbn [s_pc s_log s_resv resv_denot]; rewrite v_addi_lit, Hadr; reflexivity|].
    cbn [s_regs s_log s_know]. split; [|split; [exact Hlf | exact Hkn]].
    apply regs_ok_upd; [exact Hregs|].
    rewrite amo_msize_sz. rewrite load_result_val by exact Hlen.
    replace (eff_sx (amo_sz wd) true) with (amo_sx wd) by (destruct wd; reflexivity).
    fold n. symmetry. exact Hval.
Qed.

Lemma sym_step_sound_sc : forall E base rom ss regs wd aq rl rd rs1 rs2 ss' scs scr scr' w,
  fetch_word segs (Z_to_bv 64 (s_pc ss)) = Some w ->
  is_ecall w = false ->
  decode_any w = Some (Sc wd aq rl rd rs1 rs2, 4%Z) ->
  sym_step segs (Sc wd aq rl rd rs1 rs2) ss scr = SOk ss' scs scr' ->
  scs_denot segs base E scs ->
  regs_ok E (s_regs ss) regs -> log_flat E (s_log ss) -> know_ok segs E base (s_know ss) ->
  exists ms', RiscvSemantics.step segs (mkstR regs (Z_to_bv 64 (s_pc ss)) (mem_denot E base (s_log ss)) rom
                                              (resv_denot E (s_resv ss))) = MachineOk ms'
              /\ st_okR E base rom ss' ms'.
Proof.
  intros E base rom ss regs wd aq rl rd rs1 rs2 ss' scs scr scr' w Hf He Hd Hs Hsc Hregs Hlf Hkn.
  set (mem := mem_denot E base (s_log ss)) in *.
  cbn [sym_step] in Hs.
  pose proof (facts_of_ok segs E base _ Hkn) as Hfk. set (fk := facts_of (s_know ss)) in *.
  set (n := msize_bytes (amo_sz wd)) in *.
  destruct (amo_alignedb fk (sr_get (s_regs ss) rs1) wd) eqn:Hal; [|discriminate].
  set (a := to_saddrK fk (sr_get (s_regs ss) rs1) 0) in *.
  destruct (s_resv ss) as [r|] eqn:Hrv; [|discriminate].
  destruct (saddr_eqb r a) eqn:Heq; [|discriminate].
  apply saddr_eqb_eq in Heq. subst r.
  injection Hs as <- <- <-.
  pose proof (msize_bytes_range (amo_sz wd)) as Hnr. fold n in Hnr. destruct Hnr as [Hn1 Hn8].
  assert (Hadr : adenot E a = getr regs rs1).
  { subst a. rewrite (to_saddrK_denot segs E base fk _ _ Hfk), Hregs. apply v_addi_0. }
  apply (flat_sc_sound segs E base fk _ _ _ Hfk Hn1 Hn8) in Hsc as [Hfl Hsc].
  pose proof (storeok_sc_sound E base fk a n Hfk Hfl Hn1 Hn8 Hsc) as Hok.
  assert (Hok' : RiscvSemantics.store_ok segs mem (getr regs rs1) n = true).
  { rewrite <- Hadr. unfold mem. eapply store_ok_mono; [apply mem_denot_grows | exact Hok]. }
  pose proof (amo_alignedb_sound E base fk _ wd Hfk Hal) as HA. rewrite <- (Hregs rs1) in HA.
  eexists; split.
  - cbn [resv_denot]. apply (stepR_sc_ok segs regs _ mem rom w wd aq rl rd rs1 rs2 _ Hf He Hd HA Hadr).
    rewrite amo_nbytes_sz. exact Hok'.
  - exists (if bv_eqb rd 0 then regs else regupd regs rd (Z_to_bv 64 0)). split.
    + cbn [s_pc s_log s_resv resv_denot mem_denot]. rewrite v_addi_lit, amo_nbytes_sz. fold n.
      rewrite Hadr, (Hregs rs2). reflexivity.
    + cbn [s_regs s_log s_know]. split; [apply regs_ok_upd; [exact Hregs|reflexivity]|]. split; [|exact Hkn].
      cbn [log_flat]. split; [exact Hn8|]. split; [exact Hfl | exact Hlf].
Qed.

Lemma sym_step_sound_amo : forall E base rom ss regs op wd aq rl rd rs1 rs2 ss' scs scr scr' w,
  fetch_word segs (Z_to_bv 64 (s_pc ss)) = Some w ->
  is_ecall w = false ->
  decode_any w = Some (Amo op wd aq rl rd rs1 rs2, 4%Z) ->
  sym_step segs (Amo op wd aq rl rd rs1 rs2) ss scr = SOk ss' scs scr' ->
  scs_denot segs base E scs ->
  regs_ok E (s_regs ss) regs -> log_flat E (s_log ss) -> know_ok segs E base (s_know ss) ->
  exists ms', RiscvSemantics.step segs (mkstR regs (Z_to_bv 64 (s_pc ss)) (mem_denot E base (s_log ss)) rom
                                              (resv_denot E (s_resv ss))) = MachineOk ms'
              /\ st_okR E base rom ss' ms'.
Proof.
  intros E base rom ss regs op wd aq rl rd rs1 rs2 ss' scs scr scr' w Hf He Hd Hs Hsc Hregs Hlf Hkn.
  set (mem := mem_denot E base (s_log ss)) in *.
  cbn [sym_step] in Hs.
  pose proof (facts_of_ok segs E base _ Hkn) as Hfk. set (fk := facts_of (s_know ss)) in *.
  destruct (amo_aluop op) as [aop|] eqn:Hop; [|discriminate].
  set (n := msize_bytes (amo_sz wd)) in *.
  destruct (amo_alignedb fk (sr_get (s_regs ss) rs1) wd) eqn:Hal; [|discriminate].
  set (a := to_saddrK fk (sr_get (s_regs ss) rs1) 0) in *.
  destruct (resv_inval (s_resv ss) a) as [r'|] eqn:Hri; [|discriminate].
  destruct (sym_read segs ss fk scr a n (amo_sx wd)) as [[[[vold rscs] rscr] nx']|] eqn:Hr; [|discriminate].
  injection Hs as <- <- <-.
  pose proof (msize_bytes_range (amo_sz wd)) as Hnr. fold n in Hnr. destruct Hnr as [Hn1 Hn8].
  assert (Hadr : adenot E a = getr regs rs1).
  { subst a. rewrite (to_saddrK_denot segs E base fk _ _ Hfk), Hregs. apply v_addi_0. }
  apply scs_denot_app in Hsc as [Hsc Hsok].
  destruct (sym_read_sound E base ss scr a n (amo_sx wd) vold rscs rscr nx' Hr Hsc Hlf Hkn Hn1 Hn8)
    as [Hfl (bs & Hrd & Hlen & Hval)].
  pose proof (storeok_sc_sound E base fk a n Hfk Hfl Hn1 Hn8 Hsok) as Hok.
  assert (Hok' : RiscvSemantics.store_ok segs mem (getr regs rs1) n = true).
  { rewrite <- Hadr. unfold mem. eapply store_ok_mono; [apply mem_denot_grows | exact Hok]. }
  rewrite Hadr in Hrd.
  pose proof (amo_alignedb_sound E base fk _ wd Hfk Hal) as HA. rewrite <- (Hregs rs1) in HA.
  assert (Hold : edenot E vold = load_result (amo_sz wd) true bs).
  { rewrite load_result_val by exact Hlen.
    replace (eff_sx (amo_sz wd) true) with (amo_sx wd) by (destruct wd; reflexivity).
    fold n. symmetry. exact Hval. }
  eexists; split.
  - apply (stepR_amo segs regs _ mem rom _ w op wd aq rl rd rs1 rs2 bs Hf He Hd HA);
      rewrite amo_nbytes_sz; [exact Hrd | exact Hok'].
  - exists (if bv_eqb rd 0 then regs else regupd regs rd (load_result (amo_msize wd) true bs)). split.
    + cbn [s_pc s_log s_resv mem_denot]. rewrite v_addi_lit. fold n.
      rewrite Hadr, <- (resv_inval_sound E _ _ _ Hri), Hadr.
      rewrite (Hregs rs2), (amo_store_bytes_newval E base fk op aop wd bs vold _ Hfk Hop Hlen Hold).
      reflexivity.
    + cbn [s_regs s_log s_know]. split.
      * apply regs_ok_upd; [exact Hregs|]. rewrite amo_msize_sz. exact Hold.
      * split; [|exact Hkn]. cbn [log_flat]. split; [exact Hn8|]. split; [exact Hfl | exact Hlf].
Qed.

Ltac alu_case STEP DEN :=
  match goal with
  | Hs : SOk _ _ _ = SOk _ _ _ |- _ =>
      injection Hs as <- <- <-;
      eexists; split; [ STEP |];
      eexists; split; [ f_equal; cbn [s_pc sset]; apply v_addi_lit |];
      cbn [s_regs s_log s_know sset];
      match goal with
      | Hregs : regs_ok _ _ _, Hlf : log_flat _ _, Hkn : know_ok _ _ _ _ |- _ =>
          split; [ apply regs_ok_upd; [exact Hregs|]; DEN | split; [exact Hlf | exact Hkn] ]
      end
  end.

Lemma sym_step_soundR : forall E base rom ss ms i ss' scs scr scr' w,
  fetch_word segs (Z_to_bv 64 (s_pc ss)) = Some w ->
  is_ecall w = false ->
  decode_any w = Some (i, 4%Z) ->
  sym_step segs i ss scr = SOk ss' scs scr' ->
  scs_denot segs base E scs ->
  st_okR E base rom ss ms ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms'
              /\ st_okR E base rom ss' ms'.
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#-Hvp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g01_fS10g01@lS11g00_dS12g004DS13Q!s%1g004iS14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g01a@S1;Q11Q12Q!sM%O1pB1000S1<Q1<g06cOS1=g06doS1>g06f6S1?Q1=g00;fS1@g06fbS1AO1g06hAS1BQ1B!sy'!tA$CO1S1Dg00DYS1EQ1;Q1D!sT$i_p,4segsg00dhS1FQ19g06jaS1Gf7O1O2O2g01hZS1HQ1Df0O2O3Q1Eg00CYS1Ig06l:f1O1g00a\S1J!sD$Q1;g01f]Q1?g000OS1KO2S1LO1S1Mg06m:S1Nf2O1Q1HQ1Lg01i<S1OQ1?Q1Kf7g003fS1PQ!vZ%QO4!tD+6mkS1Rg06oIS1S!u2&f8f:f5O4g070fS1Tf7f6f4O3O3g072DS1U!sO'=f>f7!sO$3hS1Vf?f>f=f<f;O5g02TYS1Wg075SQ!xJ$WBS1X!xA$!x9&YO1S1ZQ1:O2S1[Q1[g00MaS1\!uj$>f=g076?S1]f0Q!vi$Q1Gf>O1O2g077SS1^fAf@g0797S1_!s@$3f?g07:QS1`fAg07<@S1a!sZ%O5O3Q1\g07=[S1b!sE$?=S1cf>O1f0!sC'@XS1dfAQ!sw&2g01e;S1e!uj'!t@%B;S1f!sG$4O2O2O2i204regspB0120Q1WQ1>!s%$\!w/$7CVS1gQ1>O1g07D^S1h!sw'>!uE$EZS1iQ1>f0O2S1jO3Q1VfBfAf@f<f0O5O2i213ms'!t/$1O2f0Q1[Q!vJ+?Q!vE1@O1O2Q1^fCfBQ1_!s6$3fAQ1`fCQ1a!sF%!v1&Q1bfCQ1cf@!v#+Q1dfC!s^'2Q!uu,!su$f!s=$!up&!tR,@Q1]f1!tR,A!tR'D!sr%A!tR$BQ1`fDQ1a!sF%!tR-DQ1cfAO1f1!tR+D!s^'!tR/!su$f!s=$!tR$!w42Q!w/&Q!w&,BO2Q!vs'FfEfDf@!vs%!vl/!u:$BQ1]f3!u:,C!u:'FfEQ1_!s6$3fDQ1`fFQ1a!sF%O5O3g00b<S1k!tU$]f4!si,D!si'GfFQ1_!s6$3fEQ1`fGQ1a!sF%O5!u6'bfHQ1cfEO1f5O3S1l!v%&HQ1_fE!v%2HfGQ1f!s=$4O2S1m!v+G2!v+-JfIfHfDf0O5S1n!v/,!#62$i222m!{:%!xV%bfGQ1cfDO1f4!wk+G!uL'!th/!uc$f!s=$4!y=+lQ1m!tnDQ1]f7!v],G!v]'JfIQ1_!s6$3fHQ1`fJQ1a!sF%O5!uJ+n!xD1bfJQ1cfGO1f7!u$+KQ1_fH!u$2KfJQ1f!s=$4!t~&dfLQ1_fI!sP2LfKQ1f!s=$4!uEH;!uE,K!uE'NfMQ1_!s6$3fLQ1`fNQ1a!sF%!uE-VfNfMfLfH!zo5dfN!sh'!tl/OfNQ1ffL!tl%?!tc$MQ1NfG!#8p&Q!#8k'0Q!#8^,Q1RQ!#8T+1fOfJO4Q1TfLfKfIO3O3!ucHA!uc,Q!uc'TfSQ1_!s6$3fRQ1`fTQ1a!sF%!uc0TfSfRfN!uc1i232HspB1123i242Hd!s2$4fKQ11Q1ZO1S1o!#=8&!#>t$YO1S1p!#9^$qO1S1r!u~,J!u~4g07FbS1sf1f0O2!v2<Q1sf2f1O2fRfM!v9%OfNfLO3S1tO3Q1^fVfUQ1_fSO1O3S1uQ1<Q1`fWQ1afTO1O2S1vQ1;Q1:O1S1wg07GNS1x!w:'XfWQ1ffUO1f8O5S1y!xE-XfWg07I4S1z!sJ&O1O4S1{Q!s7%V!uc%|Q1@g01abS1}O1g02C@S1~!u=$B!s+$RQ1Bf0f0fSi251si262ssi273scsi283scrn0112500023012612712800i291e!wZ$9S20Q1Tg07JQS21fWf7g02Z`S22g00d>S23!xp$!#A6$0hbS24g02m>S25Q1qf6O2Q1P!wr'X!#>P&26O1S27O1S28O2S29O2O2O1g00R_S2:Q1GfWO1Q1QO2S2;O4g00:ZS2<Q1AO1fRO3Q1T!yX$QO3S2=f4O6!x1$BfR!s9%>Q!v%&@!sY$!v-'!s4%f0f1Q!ss&!ux:!us'?Q1TQ21fXf8Q22Q!ud-Q24Q!uZ%7O2Q!u=%@!u=%Q!u8%X!u8+AO4!t>'fS!u3%UfTfRO3S2Bf5!u3&!ty&!sO'TO3S2C!u>'=!u9'=f0f2g07KjS2D!t8&Z!t8+EQ1I!y-%c`S2FO1g07MJS2GQ1Zf:g07N7S2HQ1Zg00:<S2Ig00ToS2Jg07NZQ1ZQ2IO2dO3S2KO3S2LQ1cfZ!sm$O=S2M!s5,PXS2Nf:O1!v6<9!v6+O!v6%S2PO3n010!s#$20001Q1_!u4%f!s}&R1S2Q!s9%afZO1O6!wh91!wh%!we&Yf9!tU<8!tU+R!we0Y!vS+SO4S2T!w?/Q1TfVfUfSO3S2Uf6!wh&=Q2TfV!#35%=Q21fZf:Q2PQ2EO4fWO3g00oGS2V!sD&[f;!te<:!te+W!te0[!te+XO4!xf$!y15XO3S2Y!{X&XfWO3S2Z!#7YGO!#7Y+_O1O2S2[f;f`f:!#7B'S2\Q1Vfbfaf`f3!#7E0!#>j$!#>p&:3s!#E|%:S2]!tv7!tg$^Q2V!s@3!}N,!#K%'_f`f0O4S2_!uN&Y!u]%`!uNHP!uN,`!uN%af<faf;!uN-bQ1VfcfbfaQ21f`f@!wb<?!wb+c!wb0`!wb+dO4!v97i2;3HscpB112;!sA$7!uY-^f_!uw'O4S2eQ2Zg03\LS2f!uX,!wE-Q21f_f?!tu<>!tu+g!tu0_!tu+hO4S2i!tx/Q1]Q1IQ1[Q!~r%>Q!~G%jfNg07SLS2kfNf>g07TaS2l!t;,=!t;+mO1S2nO3S2o!~'00g07V5S2p!wR,^!wR%q!t]&rf:f_f9O5S2sg03:@S2t!xA<NQ2q!sV'O2S2uQ1iQ1>Q2s!#=H$V!z`$_Q21f^f>!vC4mO2O2S2vO1S2w!v7&^!v7+xO4S2yQ2sO5g07WJ!wi'!tC,fWf>f=!~d$<O<Q2fQ1[!#NG-!vg3?Q2H!#6>$Q2JO3S2zO3S2{fOQ2kfOf?Q2lQ2gO1!#5X10Q2pQ2[!te&|!}C'!#OK0Q2i!#B>&bfaQ1_!s7$S2}O3f`Q1`fbQ1a!sK&!#M},bQ1c!s<$!#OR,bQ2}!#Ds/!sw$f!sc%!#OO%!#R9&!y=1!uF$~fNQ!xe3S30Q!x6&!v4$30Q!xX,!s7&!u@,y!y%$31Q1^!{J$1_!s:$S32O3S33f_Q1`fa!uF$!sQ&4!uI-a!uI$yO1Q3!uJ,aQ32!uJ0!s~$f!sg%!uJ$S35g00ocS36Q1w!tv3O4!s5&31Q33f_O4f9Q34Q36Q1<!sV%!#\H%37!s_-O3!s]/O3f_f_!sZ'<Q37!sZ'8!sZ+O2!sX+O2f:Q33!sV$:!sV$8!sV'9!sK%O1S3:Q3:Q2rQ31g009=S3;Q1:Q39!sQ'<Q3:O2g07XbS3=!{I03>!wX$!se&O3eO8Q3;!t8$3O2!s3'f_O2S3?!s5&wQ34!sB$2t!w3&IQ1@Q2FO1Q2~Q1c!t,$!#>D$!s0$Nf>O1Q2w!#=m3!wd01_!~g&3@!wk4!s@$4S3AO2S3Bg07Z:S3C!xV$f^O1fNf>Q2nQ2wfFg07[`S3DQ2mO1!uS&!~K&vO2Q2nO3e!s=%g01i\S3EfaQ2w!sA'!uM%3@Q3AfBfAO4S3FO4Q35eO4!s$%i2<1H!{c$<!s+$;fXf0fPO7!s:%fXf0O6!s2&0O1pB2!s0:i2=2fk!s2$=i2>3H!s3&>i2?2rv!s2$?i2@3mem!s3$@!s|$3!s+$4i2A3imm!s3$Ai2B2rd!s2$B!#K{&oQ!#LSC]FS3G!#LSB3G!#LS0tO3Q!#L8%v!{]$yQ1{Q1|Q1@Q1}O1!#Eb&BQ20!#BW%Wf7!#6x3:Q29!#I8%!#3V$O1Q2;!#G%,RO3Q!#I'%!#Hw3!#H@?:Q2@!#H$%!t$,!#H'2!#Gx%!#Ga:Q2DQ!#GM&!{@&!#Fc&Q!#F^'Q!#FY9:Q2O!#H?%!tO'S3H!#FS@Q!#FNi:Q2R!#F6%!us,SO4S3I!#F9/!#F-/3I!#F-43H!#F-'Q!#F%?:Q2W!#Ei%!t@,XO4Q2]Q!#C]@2_Q!#C?1!#B\E:Q2c!#CG'!t='!#BG9!#B@/2eQ2ZQ!#A{Q:Q2g!#G,'!t<'hO4S3J!#Af9jfNQ!#AT'^2S3KQ2qQ2mO2S3LO3S3M!#=p2!#@~+3NQ!#@y0!#@]'3N!#@]G:Q2m!#B0+3OO2S3PO2S3QO1S3RQ2xO4S3SQ3NO5g07_H!#@`_!#@E,3KQ2[Q2gO2S3T!#@K4!#@@:3J!#@@13JO1S3U!#@@/!sK%!#@@23J!#@@13U!#@@6!sc$!#@@7~fNQ!wS3S3V!#@30V!#@32V!u3-S!w+%W!#@3,3SO1S3XO3S3Y!#@3,!sQ'Z!#@323SO1Q3V!#@3-X!#@36!sg$!#@3%[Q!#@-/V!#@-0VQ3WQ3Y!#@-&Z!#?R%!#?z%V!#?z-!sQ&!#?z/!#?n%V!#?n+VQ3W!#?n$Y!#?n%!#?b%VO1S3\Q3\Q2r!sp$;Q3<Q3\O2Q!#?=/W!#?=/Y!#?=$!#?3,Z!#?3U3R!#?34VO3Q3BQ!#>V23LQ3RfFQ1k!u2$PQ1:!tk%f0Q3TO3i2C1b!y1$Cg01D<S3]!sO$LQ3Pg07`b!#Ag&2mO2O!#l7&3QO2Q3DQ3OO1!#6F%:Q3EfaQ3RO2Q3L!uk&FO4Q3[!#>{'!#>vf!#>p$!#>i$!#>c$!#>\4!#>U$!#>O3!#dA$XQ!#d9%3^!#AY%!#>a<b;S3_!#>aC_!#>ak;O1!#5%2!#`u%25Q3^f6!#7,%2!#>hZA!t/8X!t/+7!t/6!#>oJ!s}4Z!s}+9!s}'S3`!#?=MEO1S3a!#6O3!#>ykS!v+8Y!u,+8!v+,S3b!#?$=b!#?$5aQ3`!#?$:X!tG8[!tG+:!wM/!#?/kd!tD8`!tD+?!tD,!#?6lhO1S3c!tF6_!tF+>O2S3d!y7'eO4S3f!#?FCQ2rO3S3g!#YU3bgS3hQ2q!t'&=O2S3iO2S3j!#?P+k!#?P;k!#?P;xO1S3l!u?6^O1Q!t0%mO2S3nO2S3oO4S3pQ3kO5g07d:!#?Pj2|!{t43hQ2[Q3dO2!#?M:f!#?M2fO1S3q!#?M0f!#?M7f!#?M2q!#?M7f!#?M?!wj2S3r!#?M0rQ!wb,!s7&!u3,p!#>z$s!#?M-pO1S3tO3S3u!#?M-!sQ&v!#?M3pO1Q3r!#?M-t!#?M7p!#?M+w!#?M0!tq'!#?M%rQ3sQ3u!#?M&v!#?M0!sS%!#?M%!sQ&!#?M6rQ3j!#?M%rQ3s!#?M$u!#?M0rO1S3xQ3xQ3j!sp$!#?M$xO2!#=i&n!#=i-!#=5%eO2O!#;R$CQ!#=g$!s?&oO2Q3nQ3DQ3mO1O4Q3jg07eWS3y!{1/!#=j+jQ3s!#@P/u!#@P3v!#@PVl!{-5r!#@P82rQ3lfF!u>&2!y2'2xO2Q3>O4!#?d/lO2!~w$!#?d+w!#?d~!#?dN!#?g&27O1S3zO1S3{!#?e+L!#?e6fmS3|f2f!}:&!#?g;|f3f2f1O3fTfO!#|y$QfPfNO3S3}O3Q1^!#|;$_fUO1O3S3~!#|y%YQ1afV!|E$40!{U$!#|l'ZfYQ1ffWO1f:O5S41!|>-!sB$z!sE&O1O4S42!s7&XO1O1S43!#@{&g07gYS44!sa'\f[f0g07iCS45Q1cfYO1f7O2S46f!#Dy/\g07j^S47f0Q46O2O2!s<$!s2%3Q47f1Q!sh%ZO1f8O2S48O2Q2FQ3;Q2F!w=%EQ2FQ47f2!sQ&[O1f9O2S49O2!vr$2F!sK,4!sK&]O1f;O2S4:!sK&!w6%2FQ1Rf1!#?%%_f>Q3cg00N<S4;g00fiS4<Q2:g05l;S4=Q19!tR$25Q3zf<O2S4>O2g00^c!$=M,4?!s:$3I!#~@&!s=$!s3$8!w]%@!#Bj/ZO3g07l<S4AQ!s%4i2D1xi2E1zi2F1ni2G2opi2H1ai2I2sxi2J2loi2K1ki2L2i0n0112D00081112E1012F3012G12H12C!s1D4012I12J12F129!s4&K12L12FQ1Tf[fZfXO3S4B!vd&!xH$bf!x;&b!w7&_O1f=O2!{B%!#twEQ!#8m'fa!vC%Cf;fb!#wG-4DQ1Vfdfcfbf^f0O5S4E!$/i-M3HcepB112M!$/p&N2Hg!s2$Nf1Q1K!y-,5!tu&^O1f<O2O2S4FQ22f0O1!}C,!y'-Q4;Q!xy$Q!xt%1O2Q4>O2Q4?O2Q!x?5Q1T!{}$YO3S4G!vH/cQ22f2O1!vM%c!tV&`O1f>O2S4HO2S4IO3Q!$-Q8]!$'>?!u%&a!#DJ%:!vl&!#j7$4JO1!u=33!{3+!tK$K!uG:\!uG%^f]f[O3S4L!~5+Bf\!s9%M!#Kl:bfA!t[,b!t[+N!t[54!t[+?O2S4O!t[:]!t[%_f^f\O3S4Pf2!$+w8^O3S4Q!#LK<!tM26!tM+AO2!tJ/S4R!#;H/GQ1ZfCQ2KO3Q1cfd!#;R'!s0$NfCO1!uh,d!uh+SO1S4T!#Lg6!sJ$f!se%Q!s4%afd!#LgJcfB!t=,c!t=+U!w#55!uX+@!uX1O4S4V!vV/Q1Tf`f_f]O3S4Wf3!#M+'4Vf`O!#M+,dfCQ4TQ4RO4fa!#M+-efD!td,e!td+X!td57!td+B!td3!$+59b!tP&BfbfaO3S4Y!#3iGY!#3i+i!#3i$ZfCfjfB!#3i,[Q1Vflfkfj!$+2>!s:$:!ti7!uz'!$'}Cifjf0!#@w%Bfc!uJ%!u;FZ!u;,jO1O2fDfkfC!$>`/mflfkQ21fjfI!wJ,j!wJ+\!wJ5<!wJ+GO2S4]!wM&S4^!{h&_!#PME!uS,hfi!uq'O4Q4Y!#Pb/!w&-Q21fifH!ts,i!ts+`!ts5;!ts+FO2S4a!{$3b!$'v>G!}f$fXQ2kfXfGQ!$'4-h!x|%c!tI&dO3S4e!#Q:3mZS4fg07nnS4gfX!tS%h!t`&EO2S4iO2S4jfBfifAO5S4!#QH2!x70XQ4c!sQ'O2!#Qa%4!#Qa'kfjfiQ21fhfG!v>,h!v>+lO1S4m!vA3:O2Q4i!#4k0nO4S4oQ4kO5g080A!wk'!tO,fafGfFfE!~Q$DO=!$'{DHQ2zO3fYQ2kfYfHQ2pQ4Z!th$!#5634fQ4gfY!yo%pQ4aO2!}+'!#R214b!#R2&lfkQ1_!s7$S4qO3fjQ1`flQ1a!sK&!#Ot,lQ1c!s<$!#R2,lQ4!#R20!sw$f!sc%!$'s<G!$'s$4rfXQ!xo3S4s!#R?/4sQ!xY,!s7&!u@,o!yh%tQ1^!{N$1_!s:$S4uO3S4vfiQ1`fk!uF$!sQ&w!uI-k!uI$oO1Q4s!uJ+kQ4u!uJ0!s~$f!sg%!#R?$4x!#R?/!tq+!#R?$4sQ4tQ4vfiO4fAQ4w!#R?/!sS&O3!sQ/O3fifi!#R?/!sN$!#R?$!sL$O2fBQ4v!#R?/4sO1S4yQ4yQ4jQ4t!#R?%4yO2fPfFO!$$S&4hQ3Efk!#A9%hO1fF!#D`&!#Re$Efl!sC&iO1fGO2O2!#Rw'Q4gfZfHO2S4zf0!#Rx&f0!s\%22f;!vw%{f8!#KI'4pQ4{!t,+!wu$f<!sz/!s9$g081ZS4|f0!~;&!t3$}!tL%!xQ$!}+2=O2Q4}!#4=/!#TY+!t:-Q4^!t;4Q4|!tW&!sl'!#Kg$!sd%g0832f<Q4]!tJ,_O2g084LQ4^O1O6Q!uu$6i2O3Hg!#R0$O!s+%!uk'j!s`'nO2!$+Y'!w`%!#U\-4v!$/E,i!s2+wQ4w!#Uc,k!#AA-4r!x#&!#A7%!s0$!$SM$4m!~h5!{3/1_!#6u&~!{:4!s@$4S50O2Q3C!{u$!y4$XfGQ4dQ4mfP!#V8%4d!uR'lO2Q!$2$$!#5z&!#VD-kQ4mO2Q4d!$/6'4~Q50fLfKO4O4Q4x!#VP8bf0fZ!#VP'b!#VPL012M!s+$!x7%N!s+$Ef0O1g0000S5!{j$2FQ4Fg02]RS5!#KB04AQ!#JU25!#JU&4I!#?K%!sM$1RQ1Rp-0f0g00[AS53g00Pe!#JF9S5!uW%9S55Q2JQ!#IA%53g01k7S56!#?kGS!#<&+c!x3$57f=fdf<!#?n/ffefdf`f0O5S58!#>y+f0O2!vF@F!vF%276S59Q2F!#U$/9!~p&bO1f@O2S5:O2S5;g03P5S5<!#YP&!vh0WO3S5=!vk,gQ5<f4f3f2O3!#NF$g!s|&dO1fBO2S5>O2S5?!w//!vO%1Tfbfaf_O3S5@!vZ&Q!vUJW!vU,g!vU%AfAfhf@!vU0jfifhfd!vU%B!vU7S5C!vX5i2P2e!sS%Pi2Q2e!#JD$Q!s+$G!#\_'!vo2!vW$QPS5D!vW-!vI2D!vI-!v1$!tM7!tG%!tA7g02>mS5E!tF5RkS5F!tF=F!tFaQ!tA7TFS5G!tA=G!tAb1IQ51Q51!zp0;Q!yd%Hg03UaS5I!#`h$f0O4!zd/5@O3S5J!t^,iQ5If5!t`&4!zf%i!zf&fO1fDO2O2S5K!~l254i2R2e!#Kk$R!zr&dfcfaO3S5L!zr:!#Lh-f!$dx2O2S5M!}i@9!s+$F!s+$J!s+$!u\-!v5&1KQ!#5M'!v'$W<S5N!v'0!uu2N!uu0!u`1!}E%!uF-!toAFi2S1i!s1$S!s+$K!tt3n0112901!#^w&112F31!#^a+!s1C41!#^w/1!#^w&S12Ff0f7f2O3!tq$N!s+$9!s+$M!#hKLi2T3rs!~4%T!s+$B!|q,864!#h_/1XQ2!$~B$5OO!$%H,NO!#ha486fS5P!wu/!#hc:5P!wU%f1O4fVfQ!#he$SfRfPO3S5QO3Q1^!#gp$_fWO1O3S5R!#he%[Q1a!$?g$S5S!#he0\f[Q1ffYO1f<O5S5T!#>P,!sB$z!sE&!#>U$U!s7&Z!uV%V!$&b'!#|l;5O!$&D+Q1KQ1I!uQ$Ig087RS5Wf;Q4gfM!#MU$gfMf9O2O3f0O3S5X!sT+Q5Wf=Q4gfOf<!sO%Of;!sO'!#ckI4Cf9fbf8!#8@/dfcfbg088AS5Y!#p}%Kf2f5Q4Ji2U1t!zY$U!#B#&!}H$!$lk/V2HtpB112Vf1!tz,<Q4gfNf;!tz%Nf:O2O3S5Zg00D9O3!#TC/!u$;PQ2af8faf7!#Xs+5[!$#p+5Yf`f4O2S5\!#T+1fO!#zd%!wF%:O2S5]O2S5^f7f`f6O5S5_!#S#>OQ2[!sQ'O2S5`!#S&%5_!#S&&!$#~$5Yf_f3O2S5aQ5_O5g089[!yU'!sk,fX!%&X$f:fWfVf9f0O?!#RG7fP!u/$a!u/&;O2O2!uy'!#Qh15\!#Qh&cfbQ1_!s7$S5bO3faQ1`fcQ1a!sK&!#OE,cQ1c!s<$!#Qh,cQ5b!#OD/!sw$f!sc%!#Qh/fO!#Q>+5_Q!$bz/Q5!#jZ$5c!#~X,5aO1S5dO3S5e!#~[,!sQ'f!#~^25aO1fOO3S5g!tk&bQ5dO2S5h!#~d4!sl$4S5iO2S5jO2!#Q7-fOQ!x[%O4!s4&cQ5ef`O4f6Q5f!#Q5-!sQ&O3!sO-O3f`f`!#Q3-!sL$O2!sJ'O2f7Q5e!#Q1-fOO1!s,'5^Q5c!#Q1%!s9%O2S5k!#NO/!$-4+!zZ%lO2S5mQ!#|k2f4!#|j9!#3x$5mO2O2Q5mQ3DQ5lO1O4Q5^Q!#|m$!t''!#Q;'!tf$!#N7-5e!#N7,`O2S5n!#N:'5f!#N:&5gQ5jfG!s1$hQ5ifCfB!#Kz&!#K~'V!~\'ZQ1J!~A2!}m3Q2!xC$o!}n52|!}Y,p!}Y2!}=,p!}=5Q2hO2S5qQ5p!}>$;=!}>a2pQ2a!#^/$5r!}:;!#Y7$5s!}=/oO1S5tO3S5u!}@/!sQ&v!}C4!sV$w!}F1t!}F8!#Yd%S5x!}I:p!}I3q!tC%y!}I/qO1S5zO3S5{!}I/!sQ&|!}I4q!}I'}!}I,zO2S5~!}I6q!}I$60O2S61!}I4!xK%!}I+yQ5{!}I'|!}I22|!}I-yQ5{!}I82|!}I+y!}I%{!}I;2|!sn$k!#TX%!$k6&!|#&!sD$!|#0{!{c$!{u/|!{u+}Q61!{u&~Q60!{u9n0112C01020101!#TO$012V!s+$U!|8$X!#=P:5`!#=7'!{H-!#=2&3Q2h!#=,@!#j@,Ug08<_S62f2f;!$#x,:O2!s4-9O2S63O4Q1;Q1IO1!uj$!s1%f!x;$!#Ww$!sC&62f3f<!#ze,;!ss+^!t%%S65O4!{:%;!#@S&!sc,5f>!#yr,=O2S66!s7-<O2S67!sf'!#D6$!sl%!s/+!ti&!#E#$I!tq%8!sC1Q62f6f?Q47f!t''a!#{0%69O2!s>3!tT$:O2O4S6;Q68g08>AS6<!sj$69Q6:O4n1!$$o&210!wE$!s85Q1TQ5Yfb!wt&0f6Q4N!wt3!#yG0@!uR%g08?aS6=f\O1Q4A!so&c!so&1f7Q4U!so3g00FZS6>Q1Ag08A=S6?f1fA!uN&c!#WN%6@!s7-?O2S6!$_g,O3g08B\S6Bf0g08D:S6Cf^O1g08EWS6Df^O1O3O3i2W5dirs'!uj-002012U12W!v#64L!#EqISQ57f;fd!$&O-6EQ!#ZV-!$&3&X3Hdb!s3$Xf1!yo5!wr-Q68!yT,!wY01!wY8S6F!w\04PO!$%?:_!$%?C!w~-2!w~8!#{7/4Wf0!$$b'^f]O3S6G!$$b75Yfd!s~&3f8Q4S!s~<_O3Q1Tfaf`f^O3S6H!$%m'!#y+1`!u],!$$54!t9%5f:!#@<%f!#rb&6I!tH1S6J!#Uq%Q1_!s,%f!s,$2Q!s4%aff!$#;<!vX1e!tE&4f9Q4X!wn5K!u205@!$&b'=Q6K!#}7'=Q5YffQ6JO2fc!#~\'5Yfg!t,&6f;!uL&g!uL+L!vn4!#~D8dO3S6M!wx&dfcO3S6N!{RH[!#_n+kO1O2fCfl!#~D-6OQ1Vfnfmfl!#~DXc!#~DJkfl!#~D,efd!}dJ\!u8,l!u8$Dfm!#~D1ofnfmQ5Yfl!w2&;f@!w2&l!w2+P!#:aK!#}{4jfk!#}{,6Nf=f9!#qo+m!#5D%j!#qo$S6QO!#oa'IQ5WfIf0Q4gf[fGO2O3f:!#p?1!si2FO2S6R!si3Q3Efn!sL&kO1fHO2S6S!#pO$!sx,g08G4S6T!u/'mflf?fHQ6QQ6Rf9f@f8O!#sU%FO2fRfF!#pf$gfZfG!s7$GO1O6!v5&!#m1&df0f\!#m1'd!#m1O!tg%X!s+$Uf0O1!#6A14f=!uL&_!#<y$!s4-;O2S6UO4g00L\S6V!s[$!#=:A!#>-'7f5Q66!#<g$5Q67O2O4Q68Q6<!sF$66Q67!#<Q6!~t&!#WA&0f5Q4J!#5N;\!#<?,Q6=f[!#<:'6FQ6>Q1AQ6?f1f!#;X&b!#;X&W!s7->O2S6X!#;i-Q6Bf0Q6Cf]O1Q6Df]!#;Z$!#;QJ1Tf]f\fZO3O3Q6!#B9'Q!#B537f@Q47f7Q6W!vH%7Q6X!$XO%!#B&89fB!#nY-dO1fAO2S6Y!sf%!s>/@O2S6Z!st,!#B8@!wa%:fC!sh&e!#n]%6[!s7-!t9$\O4S6]!x$<f!x$+:Q!#9-2!x$-a!x$2`!#A<-!#7[&1f;Q!#7L5!xG-E!tl&g!#ht$S6^!s7-CO2S6_!xG8b!xG%b!xGQ5@!#64IWQ5Af?fhf>!#6$+!#pp-!#@o&Y4Hdb!s4%Y!#@p6!wV$7f:Q6[!xO%:Q6\!|Y&!#@~1!w>'1!w>8S6`!wA1Tfcfbf`!#tm$!#A-7c!#=TF!wp'2!wp9!tA'bO3Q5Lf0O6Q4Y!#@z:h!sr&3f<Q4l!sr<c!u5%efdfbO3S6af1O6Q6M!#@fD>Q4\!#@W2b!#8F%Q1_!s,%f!s,$2Q!s4%afj!#@WJi!t6&4f=Q4`!wG5c!#?6-Q1Tfffe!#?2$d!#@b-cff!#@b-jQ6bO2fg!#@b-!$%P$Kf6f?!#<V%k!#<V'e!#@bIhO3S6f!#>M%hfgO3S6g!{BH_!#>P+oO1O2fGfpfF!#@b,hQ1Vfrfqfp!#@bXg!#@bJofp!#@b,ifh!}TJ`!u8,p!u8$HfqfG!#@b/sfrfqQ5Yfp!w2&;f!%NI&p!w2+i!#@b]nfo!#@b-gfA!#@b-q!#4t%nO1fKO2S6jO2S6k!#?z/M!#@e$_fK!#@e:!sl/JO2S6lO2S6m!sl1Q3Efr!sO&oO1fLO2S6n!#@h2!wW$!s{'7fCQ!t`%o!#A^1M!$5+$!sv/!u5$p!tq2!st4!th$q!st3!sr&7fDQ6n!$3v&!sm-!#BH+qfpfCfLQ6oQ6qf9fDf8O:Q6mQ!$[B+!sI$Q6lfDO6O6Q6k!sB5j!sB&4gf^fJO2fVfJ!#C$&^fK!s7$K!#C$5hf0f`!#C$'h!#C$UY!s+$!#C$68fAQ47f8Q6@!#8Q$8Q6A!#8Q$!#Bp:6<f9fBQ6YQ6ZO4!#M~10!#M~7!}3+`!#=-1_!#B0+`!#<g-D!xQ&f!#<V&r!s7-BO2S6s!#<g7a!#<g$a!#<gP6HO3Q6]!#B$:<!}U$6rQ6s!#Ar;<f=fF!tr&hO1fE!#Fj'h!$$p%!#A^6!$_X$5Yfj!v]+!#9<4!v]-e!v]2d!#@e-!#7^&1f?Q!#7O5!v|-IQ6S!tl&k!$?6%!vk7f!vk%f!vkR!#Ob2!#Q<-h!#4r3123i2Z4Hdb3!s4$Z!#@74<f>fG!t~&i!#MZ$!s4-E!#@?8!vp'1!vp8S6t!vs1Tfgfffd!#@?=g!#=<F!wJ'2!wJ9!tA'f!tA%hfgfeO3!#ZO,f!t\%!#@P8!#R_&3f@Q!#RP4!#;#/1TfifhffO3S6u!#@P$f!#@PDB!#9z%n!#9z%!#@\2v!#8=%Q1_!s,%f!s,$2Q!s4%afn!#@\Jm!tB&4fA!tB&m!tB8O2S6w!#?<-Q1Tfjfi!#?8$x!#@h-wfj!#@h-nQ6vO2fk!#@h-o!tD&6fC!tD&o!#<\'y!#@hIl!t3&BflfkO3S6z!#>SGc!#>S+sO1O2fKftfJ!#>S/vfuft!#@bXk!#@bJsft!#@b,m!uD%!u5Fd!u5,t!u5$LfufK!u50wfvfuQ5Yft!w+&;fH!w+&t!w++{!#@b]rfs!#@b-zfE!#@b-u!~q&rO1fOO2S6|!#>,1Q!#@_$cfO!#@_:!si/NO2S6}!si3Q3Efv!sL&sO1fPO2S6~!#ZF5Hb!u+'uftfGfPQ6|Q6}f9fH!#ZC&bfNO2fZfN!#>A&bfO!s7$O!#>A5lf0fd!#>A'l!#>AUZ!#>A9<f<fEQ6^Q6_!#>36!#9c,c!#=B+t!#9D-!#\o%!#997e!#99$e!#99=Q6aO3!#:k&!t>$!#s8%!s1%!$uB&!s@'6=fe!$,H&@!#8x&!sB,g!sB'!u50f!#;m,!~c'1fCQ!~T6!uO-MQ6nQ6p!uO8j!uO%j!uO@x!#;P2!#L&,l!{`1S70!#;S&[5Hdir!%zc$[!$4v%!uW,f!~>&!wl/4AQ6u!$>R46xf0!$@r'70!$K51!y,%[!v+$!t,&!t81!uY$>Q1I!$Jg1!ve%!#L$&2fDQ!#Kq4!ve,2fN!|?&pO1fM!#=Q'p!#J'$!v{31Q6Cfk!v{%k!v{%Q1Tfmflfj!#=3<Q6Bf3Q6Cfm!s`%mO1O3S71!#:%Fq!#<D'E!#4]%q!#:%9!uK,3fO!u=&q!#32$!s4-M!uK52Q6Cfl!ti%l!ti%2!uN%nfmfk!#>@-Q7!#:R$!#>A01!%yt3!tY+5fQQ6~!#4B,O!tN1S73!u|Gr!#=#'F!u|&r!u|D4!#5,&!t>14Q7!zY$TfofnflO3!#s4274fnO!#s/C6fHQ!#8~2S7!u]$t!#?i$!s,$f!s,$2Q!s4%aft!#?iJs!#A,'G!uh&s!#?i:76Q7!x7$4Q6Cfn!x7%n!z\,pfofmO3!#?t,76fpO!#?t,tQ75O2fq!#?t-u!tO&7fI!tO&u!w9;!#?q0!wG+8fT!xg&vO1fS!zE+vO1fR!xu37fr!t`&BQ6Bf8Q6C!xR$6DfrO1O3fqO3S78!#>MGi!#>M+yO1O2fQfzfP!#>M/|f{fz!#@\P!uN+7f!#Ke&u!u@%!s4-Q!uN1!vq+!yr'7!|C,!#>x'yfz!#A++Q6Bf9Q6C!x]$6Dfs!sm$rO!#A?Hj!up,z!up$Rf{fQ!up0}f|f{Q5Yfz!xO&<fN!xO&z!xO:!#A<MxfyQ77O4Q78fKf:!&'2$^gS79O1Q1<Q10Q1A!uz,\Q1U!$Kr$!v}%!#7r%4Q1\g08JNS7:!$Pj+Q1U!s3&1O4!tV'S7;Q1\Q7:!$La+!sz+f0O4O2!s]+!t1&2f1O3O4S7<!sh%Q7<!sh&6!sN%!sh%!s3%2!t8,g08L1!t4'f0O5f1n20!$dj&1!vJ$000i2\1l!v6$\!s+$5i2]1E!s1$]i2^4bas!&3B$^i2_!vS$!s4$_Q1@Q!vD97;!w3$\!s+$5!s+$]!s+$^!s+$_f0!wD'{f|Q6?f;f!#r@&yO1fV!z_+yO1fUO2O4S7=!#Hk'!~t$\Q7:!sk/7=!u{$!s9/!#FZ'O2!sV1|f}Q6?f<fX!t5&zO1fW!tC+z!tQ%O4!sx0|f}!#GT,1!#FA&YQ4gfkfXO2!s/%WO2O3f=O3f0!t@-~p+01@Q6?f>fZ!t5&|O1fY!tC+|O1fX!tC3!s\$p+01A!tI/!#H,%p+01B!sd&~O1f[!$o+-!tj$]!#Hp$o!sA$3fA!#Hp3!si3Z!si5!sL&!#sn%!t_$O1f\!#`l'!s{+f1Q4gfnfZO2f!$SI$6!s7%[!s7$[O1O6i2`2_!%r/$`i2a3Hbr!s3$a!z]$2!z[0!s/&pB2!}l$212<!#I:1rf0fj!#I:'r!#I:U[!s+$W!s+$U!tR&10112\!$=p$2112C12\f0f2!#Cr%[!s+$\!sk-Zi2b1o!s^%b01021!$>Y$!s[-Z!s+$b!s[-Y!sV@Y!sV4X!sV88!sV&X!sV%i2c5Hcond!s5$ci2d2t!%u>$!s8%!$[TIe3rs!w0%!~U%Ti2f1c!s1$f!$Zk+g08MZS7>Q1I!$[g%!%E8-PO!$[U5NFS7?!#4>-Q!$[W;7?!#6D&f1O5fXfSO4Q2BO3g08O2f\f[fZfYfI!#5X&f2fVfU!&EZ%QfPf1f0fMfAf=f<OG!u\5!uO%!s+$Bi2g6signe!%w|$gi2h2sz!s2$h!t|07>!u`6!$^77PjS7@!$^7F7@!$^735Q!u\$QV!uX$XfWfG!uZ+!uV,OfN!uZ$Kf?f;f:OF!uZ:e!u`-h!t`-59!uBKSOS7A!uBHA!uB8Q!$`8$!$`&$5TQ5UQ!$_A,!#aR8W!#EG?S7BQ!%9Y$[f8g06UKS7C!#jH$5Q!%HG%7O2S7!%88$5Q3zf6O2O1S7EO4!%v0%!#9C%V!#EH$XfWfUO3S7F!&EQ,V!s9%G!%?$:\f9Q7Cf1f:!tG&\!%J;%7H!tG,7!tG%IO4!#@B%\!#@B%S7J!tV-W!tV%YfXfVO3S7K!%d1$Y!#IL<2x!#Py%!%>;,;!&8K$7LQ!%Rj6;O1Q7Cf3f<Q65!tp,9!tp%MO4S7N!%>E6^!#J6$!sl$Q!s4%af^!%>EJ]f:Q7C!$#Y$3!tD,8!tD%O!v6+]!v6+PO4S7Q!v9+X!v9%ZfYfWO3S7R!%d;,7Q!%FS$!%>5&^f;Q7NQ2xO4f[O!%>5,_f<Q7Cf4f=Q6U!tT,:!tT%SO4Q2hO!%=n:\O3Q4M!#Vy0EQ!$z$'!#HcCS7T!s}7[O3S7U!#bGHcfdf0O4S7!$Z$$Bf]f\O3S7W!#H4GT!#H4+dO1O2S7Xf<fe!&B+-7YQ1Vfgfffe!%Av$AQ7C!#tG$ZQ22Q4OO1S7ZO4Q4S!%<bObf!$&%'O4S7[Q4M!$\,/!vh-!%Dd$@Q7Cf8fAQ6A!tG$KO1S7\O4Q4UO4S7]f!$\F0!{l$!&=K,!{g$^fRQ2kfRf?g02^mS7_f@Q4gfRf>O2S7`g01MhS7aQ3z!%/I$3S7bO3S7cO3S7d!%|C2!%=&,b!v^%e!zj&ff:fcf9O5S7g!$hC>RQ7e!sQ'O2S7h!$^+%7g!$^+&efdfc!%K_$?Q7Cf7f@Q6X!zi,=O2S7iO1S7jO4S7kQ4NO4S7lQ7gO5g08T;!w8'!t:,f[f@!&lJ%ZfYf<O>!%<1D@!%9c$7mfSQ2kfSf@Q7_fAQ4gfSf?O2S7nQ!vW+>O3O3S7o!&A;657!vB&p!$Of&Q!$_H07]O!$i\%ffeQ1_!s7$S7qO3fdQ1`ffQ1a!sK&!$]O,fQ1c!s<$!$_<,fQ7!%<F0!sw$f!sc%!%<F7{fRQ!xV3S7!%gR07rQ!xN,!s7&!u3,l!xw%sQ1^!zz$1_!s:$S7tO3S7ufcQ1`fe!u9$!sQ&!$aU-e!u<$lO1Q7!%gR+eQ7!$aS0!s~$f!sg%!%<9$7!%gR0!tq+O4!s5'sQ7ufcO4f9Q7!%gR0!sS&O3!sQ/O3fcfc!%<9/!sN$O2!sL+O2f:Q7!%gR07rO1S7xQ7xQ7fQ7!%gR&7x!%5E'!%SY'7y!vq$:!sO%!$_n-7u!$ho,cO2S7z!$_x'7!%fh-e!#;1/{Q!$CQ$!#:|%!s0$Nf?O1Q7k!zG4!v}01_!}v'{!w+4!s@$4S7|O2S7}Q3C!wj$fbO1fRf?Q7cQ7kfJ!#MR%7_f@Q3EfeQ6XO2S7~!s3%7jO2O3S80Q!$lX,7o!#N7+!u~%`Q7~O3S81g08UYS8!%<j+O1S83g08VS!s3&4!}3%3EffQ6AO2S85!zB&4KO2S86O3!sH%7nQ86O3S87g08WCS88Q59!s~$:Q1:!#Vy%8!&E?&8!t>$59O1g01SUS8;Q1:Q89Q83Q!s2%1:!s2$3O4S8<O4S8=Q7_g08X>S8>Q59Q8!s{+?Q8;!s8%!s{'Q8=O4S8@g08XkS8AQ8?Q!s4$YaS8B!sR&8=Q8B!tE'<!s2&!tE$g08ZXS8C!uz&DO4S8EO4O4!uc$O4S8FfAg01ZNS8GQ59f!v7$HQ85Q7ng01Y4S8I!sq'1Y_!sn&J!vC$5f0O6S8KQ86!s%$G!sO$6O2O>Q7oQ7o!s9&7oO2O9i2i5lemma!x0$ifJf>O1!$rI/7iO2S8L!x1+Q87!wX'f0O3S8M!$r@+!vx$!yR$7`Q8LO3O2Q7bg08[G!#81%O6!#qU%:Q80Q7cO3e!yq&kO2g06[jS8N!zw-!#8u&7jf8O8O6!|A%7{Q7|fFfEO4S8OO4Q7!%nX9\f0fT!#SJ'\!%nXy!#N#%!s+$G!#KK6!%nk%6O1S8PO!%,,B\_S8Q!#KXF8Q!#KX^!#K+-Q!#K#%!#Jq%3Q8P!#Jq$!#Jn6!#Jc%!#JWG!#JI%!sw$7!sw&!#J73!#J+S!#IwK!tF$9!tF%S8R!#It~!#It&!tA$8!ua'PO4S8S!#Ib/!#IW/8S!#IW48R!#IWG!t7$:!wk'hO4Q7TQ!#H>@7VQ!#Gx1!#G=B!t4%?!t4&!#GAG!#G%T!t3%>O2S8T!t6%UO4S8U!#G08!#F{,!#3r&g08]KS8VQ8P!#Fm&8WO3S8XO3S8Y!#;y2!#FS+8Z!#FS1!#F7'8Z!#F7E!u-$=O2S8[O1S8\O4S8]!#F7$8^Q8ZO5g08^6!#F7b!#F&37nQ!uc+!#Ey$8_!#>X4!#En:8U!#En18UO1S8`!#En/!sK%!#En28U!#En18`!#En6!sc$!#En;!wW3S8a!#En/8a!#En18a!u3-!&Jo$8b!#En,8^O1S8cO3S8d!#En,!sQ'e!#En28^O1Q8a!#Ao,8c!#En6!sg$!#En$8f!#En/!tq+!#En$8aQ8bQ8d!#En%8e!#En/!sS&!#En$!sQ'!#En5!sN$!#En$!sL$O2f:Q8d!#En/8aO1S8gQ8gQ7fQ8b!#En%8gO2Q!#E_-8b!#E_-8dO2O8Q!#EU,8e!#EUU8]!y{4!vd$!#D}58XQ8]!#D}0!#Ds&8\!#Ds$hQ!#Ds,8_!#?+'81Q!#D`$83Q!#DN&!#DD'8TO2S8i!#DD-iO3S8jQ!#D?$!#C&/Q7_Q8FfAQ!#Ar&Q8KQ8i!s%$!#AM$iO2O>Q8_!s%$!s9%_O2O!%G|$!#AD68[O2S8k!#AD,jQ!#A8<kO3O2Q8Wg08_W!#32%!#A8-hQ8X!#A8'8]O2Q!#A378\!#A3'8OO4Q8f!#@|~!#@|7i2j5shamt!s5$j!s+$!#A,Do!#@xA`oS8l!#@xGl!#@xu!#d|+6O2S8m!#@ze!#dV+7O2S8n!#@|~!#@|0!tH%^!%/5%8oO4S8p!#@~~Q63!tC&]!#g=%8q!#A$'r!#A$=r!#A$5p!#A$C!t9%_!%0p%8s!#A&z!t6%d!$ph%8t!#A+y!t5%c!$qf%8u!#A''v!#A'K!#`~$=O2S8wO3S8xO3S8y!#@z=z!#@z;z!#@zA!t|%b!%30%8{O4S8|!#@v%}Q8zO5g08a[!#@vv4gfS!vB%~O3S90!#@uMv!#@u2vO1S91!#@u0v!#@u7v!#@u191!#@u7v!#@u?!wR2S92!#@u/92!#@u192!u3-}O1O2S93!#@u-}O1S94O3S95!#@u-!sQ&6!#@u3}O1Q92!#@u,94!#@u7}!#@u'97!#@u/!tq+!#@u$92Q93Q95!#@u%96!#@u/!sS&!#@u$!sQ'!#@u5!sN$!#@u$!sL$O2f:Q95!#@u/92O1S98Q98Q7fQ93!#@u%98!#@u193!#@u-95!#@u296!#@uV!&O>4!vd$!#@u6xQ8|!#@u9{O2S99O3!#@u-90!#@uB3EffQ8uO2S9:!#@t,9:O3S9;!#@tK9:Q9:!#@a%9:O2S9<O>Q90Q90!s<'0O2S9=!#@z2!#@#$wQ99O3S9>!tr09;!se$8Q!#_2+<!tp$O1!tgBO8!tf$!#\g$nO2S9?!tn$~Q!#]_&Q8JQ8~Q9:f0O6S9@O;!t|&!tq0=!$Nj%:Q8x!}-%!w3&|!#Ar;{!#Ar097!#[p~!#[p<!$$7-!#Ai4!$$:4!&KJ68c6S9A!s[&!&KJ=9!$$^%!&KJ'3}O3Q!&K/$!&Jy$41Q42Q!&J8+!$$69U!$$6@9!#B6&Yf8g08cbS9Cf0g02b?S9DQ46Q!$#w$S!#A8,!&`>%!$#l+TfSO3S9E!#B?:Zf9Q9Cf1Q9DQ48Q!$#P$E!sx-UO3Q1TfWfVfTO3S9F!'E7:VO3S9G!#BT<7J!#BT4\!#3#'\!#BT+9Cf3!t]$!#Ct':O2Q7MO4S9H!#BR6\!#BR$!si$Q!s4%af\!#BRJ[f:Q9Cf2!tA$9Q!$#:$XO4S9I!#F&2!#BE+9I!$#?$!#BE&\f;Q9HQ7JO4fY!#BE-]f<Q9Cf4!t+$:Q7S!#CK%!#~j9ZO3S9!%mD$BfZfYO3S9K!#B=/!&Ie-!#~yD9L!t47!s}$M!#~yHafbf0O4S9N!td&[!ts%O!#~yGRQ7ef<fc!#~j-9P!#AB1AQ9Cf9Q9DQ5:Q!#~c$N!#~cO`fa!#~c,9QQ9K!&<J0!vR,Q!&J#%9Cf8!y{,a!#Eg%9RQ!#~j$JO4S9S!#D[;PQ2kfPf?Q7aQ1CQ19g01NSS9TQ9Dg01OgS9UQ4gf!#_]$9VO1S9W!#{>&Cf=O3S9XO3O3S9!wR$Z!{;01Q5rf:faf9O5S9[!#~W>PQ2a!sQ'O2S9\!#EJ%9[!#EJ&!&j9,?Q9Cf7!ul$HQ7jO4S9]Q2dO4S9^Q9[O5g08e>!vs'!t%,fY!#E;%XfWf<!&;O@7mfQQ2kfQf@!v;+Q!v6$Q!v1%Q!w/%_O1S9`!v1,>O3!v-%!&oj21Q2pQ4C!#x[$9b!&R\&!#Ed19S!#Ed&dfcQ1_!s7$S9cO3fbQ1`fdQ1a!sK&!#CN,dQ1c!s<$!#Ed,dQ9!#]D0!sw$f!sc%!#Ed9PQ!x03S9d!#Ed0d!xB-!s7&!u3,!#_0$9e!%`z,9^O1S9fO3S9g!%`z,!sQ'h!%`z29^O1Q9d!u=+cQ9fO!%`x59!#_[+9i!#Ed0!tq'!#Ed%dQ9eQ9gfa!#Ed$h!#Ed0!sS%!#Ed%!sQ&O3fafa!#Ed0dQ5!'#F%!sL$!#Ed$g!#Ed0dO1S9jQ9jQ5rQ9e!#Ed&j!#~K'!'M?'9k!#Ay%!sO$!#Es/g!#~K,aO2S9l!#E}+h!#E},c!#E}4`!#9|'`!#E}+9!#_t4!v}01_!'P%%9m!w+4!s@$4S9nO2S9oQ3C!wj$f`O1fPf?Q9YQ9]fH!#FU&!|45IO1Q9UQ3Efc!#~S$1!|&%p!#Fk/a!#~W19V!&5Z$!#Fv/!t'43EfdQ9RO2S9qO1S9rQ9UQ86O1S9sO3S9tO3!s\4`Q!sB%uO3S9vQ8>Q1D!#~U$12CS9wQ8;!s8%!tX$DO1S9x!#~;$9yQ8AQ9wQ9yQ8B!sK&83Q8DO4O3S9z!t:+O2S9{Q9tQ9u!#Fl%1D!s%%!#~g%9|!s/'}Q!#G+'!tF$9|Q9x!tR'DQ9xQ9xO4S9~O4S:0Q9TQ!$#Z$9}!sh&:1!$#Z%!sq-:0O4S:2Q8AQ:1Q:2Q!$#P$9}Q:0!u1&9|Q9~!u='!t6$8C!ue%:3O4S:!#Fw$3Q9TO4S:5Q9DQ8G!sk$DO2Q9rQ9`!vZ$:Q1Di2k1v!v_$kS:6!$%l&DQ83!u3%:7!tX$6Q:7!$$j&!t@$:3!vW$:8Q9UQ9qQ9_!#IZ/9_Q9qf0O6O7Q9sQ9sQ8G!s`$sO2O>O7Q9aQ9a!#Kj&a!#ec,H!#ec'!y=$8LO1S:!wK%!yt%v!y,5!$m_$!#eu2!sL2WQ:9!sM$2Q9Xg08f^!$$;49pQ9Y!#f%%cQ9]O2g08h8S::!|g-!#:Y,!$$<-9mQ9nfDfCO4S:;O4Q9i!#KJ8Zf0fR!#KJ'Z!$$<~!&-B+!#f,Mi`S:<!#f,F:<!#f,jg08jLS:=!$$&-1Z!$$&%3!#f-Y:=!$$$-1Z!$$$%3!#f&~1Q:=!$#~-1Z!$#~%3S:>!#e~x:=!$#|-1Z!$#|%3!#ez$:?!#ez<:?!#ez4:>!#ez9:=!$#z-1Z!$#z%3!#evn:=!$#x-1Z!$#x%3!#erm:=!$#v-1Zf>O2S:@!t4%UO4S:A!#eqE!#3a+f@Q9UQ7`O1S:BQ8VQ1Z!#H$&:CO3O3S:DO3S:E!#D{1!#f0,:F!#f0::F!#f07:=!$$&-1Zf=O2S:GO1S:HO3S:I!#f2$:JQ:FO5g08kg!#f2o!ut-A!ut$nO1S:K!ut,!#Gk&:L!#Gk3!#fF;:A!#fF1:AO1S:M!#fF/!sK%!#fF2:A!#fF1:M!#fF6:A!#fF>!wh3S:N!#G`/:N!#fF1:N!u3-JO1O2S:O!#fF,:JO1S:PO3S:Q!#fF,!sQ'R!#fF2:JO1Q:N!u=+eQ:P!#fF6:!'J?'S:S!#G`/!tq+!#G`$:NQ:OQ:Q!#fF%:R!#G`/!sS&!#G`$!sQ'!#fF5!sN$!#G`$!sL$O2f:Q:Q!#G`/:NO1S:TQ:TQ7fQ:O!#G`%:T!#fF1:O!#GQ-:Q!#fF2:R!#fFU:I!#6V3!vd$!#fF5:DQ:I!#fF+!}|4~O1S:U!#Et%eQ:H!#Fq':V!#Fq-:L!#f^;!|&385O1S:WQ9U!yD&:@O2O1S:XO3S:Y!#Fc0fAQ:KQ!sA%ZO3S:[Q8>!#F4%9zQ9{Q:YQ:Z!#En%!#Dc/Q9TQ:5!#gE$:WQ:KQ8>!#C=%!#C&$!#gZ&O7S:\Q:XQ:X!#Br%:X!#Br%:LQ:L!#Br%:L!$%W7D!u?-G!u?%]!#Bz+:[!uD4!#ByBf@Q:BQ:]!#Bx%:Cg08mJ!#5'%!#Bx,:VQ:D!$%{':IO2g08ndfe!#5a$:HO4!#f|+:S!#f|~!#f|<!$%gi90KS:^!#B`G^!$%gk9!$%g'!$%Y]9!$%Y'!$%K~!$%K$9!$%K'8oO4S:_!#B=x9!$%='!$%/+:`!#B3=`!#B35_!#B399!$%/'!$$yr9!$$y'!$$kq9!$$k'!$$]+:a!#AjR:BQ9UQ8wO1S:b!#6`$cO3S:d!$$g<:e!#A];e!#A]79!$$g'8{O4S:f!#AM%gQ:eO5g0917!#AM|:K!uW$~O1S:hO3S:iO3S:j!$$fL:a!#AF2aO1S:k!#AF0a!#AF7a!#AF2k!#AF7a!#AF?!$aM2:l!#AF0l!#AF2l!u3-!&do$:m!#AF-gO1S:nO3S:o!#AF-!sQ&p!#AF3gO1Q:l!#AF-n!#AF7g!#AF+q!#AF0l!#AF0lQ:mQ:o!#AF&p!#AF0l!#AF-!sQ&!#AF6l!#AF+lQ:m!#AF$o!#AF0lO1S:rQ:rQ7fQ:m!#AF&r!#AF2m!#AF/o!#AF3p!#AFVf!#AF4l!#AF9cQ:f!#AF9!#A>$99O1S:sO3O!$$o/:j!#A7H!#A/$9:O1S:tO3S:u!#A#7!sA$vO3S:w!#A#3uQ:v!#A#H:\Q:tQ:t!#@e&tO2S:x!#@h$jQ:j!#@h&jO2S:y!#@k1!$%:1:w!sW$!tZ2vQ:iQ88!#`z+9~!u;$!$%O'!tp;O8Q:K!tf'KO2S:z!tz$h!#C+2!$%d$9@O7S:{O;!u1+!t~0!$%U+:c!$%U-:fO2Q!#]A+!$%U=:q!$%U~!$%U[!&dJ$5O1O1S:|Q!s%%!#Ag1!%/z692TS:}!%/zH:}!%/z9Q1^!&cU$_fY!#ZO$!'N1&]!'c0&2S;!'N11^f]Q1ff[O1f>O5!#4K,!s?$z!sB&O1O4!s4&\!'JK$!$&n?Y!%JGF]Q7PO2S;1!#?q24O6Q2Z!#C+75Yf^!'T4$!#|p,Q4!'gO$9J!#Bs=d!#nT&!#n,$!#mr%Q2Q!s4%af`!%LOHq!$#H-Q4G!#Ao,5q!&4H$!s3%of]!%K\-aQ4JO2S;2Q1=Q4QQ6G!#~5G!#Kr&!'@3$O2S;3f;ff!&Gl-;4Q1Vfhfgff!%clX]!%clJefff!%cl+_!'Bg$!u;F!'wh+ffO1O2f<fg!$$V,Q1VfifhfgQ!&CT$I!%I/Odfe!$$A+Q6G!#D,/!v:-Q5YfeQ4XO2S;5!#Ct1fTQ2pQ7X!#ur$;6f:fef9O5S;7!#~r>TQ7X!sQ'O!';i&;7!#CR&!#FM$5YfdQ4SO2S;8Q;7O5g093@!u4'!si,f]fA!#C@'\f[f<!&]N:UQ2pQ;3!t{$!x{'!#BZ1;5!#BZ&hfgQ1_!s7$S;9O3ffQ1`fhQ1a!sK&!#@D,hQ1c!s<$!#BZ,hQ;9!#@C/!sw$f!sc%!#BZ/fT!#B=+;7!%-,0Q;!'VX$;:Q1^!wT$1_!s:$S;;O3S;<feQ1`fg!te$!sQ&=!th-g!th$8!+O'&!th$gQ;;!th0!s}$f!sf%!#B,$;>!#B,-fTQ!xI%O4!s4&:Q;<feO4f9Q;=!#B'-!sQ&O3!sO-O3fefe!#B%-!sL$O2!sJ'O2f:Q;<!#B#-fTO1!s,';6Q;:Q!&gV'T!wh$!#},$!'NC&!#B7%!sP$!#B7-;<!#}&,!&fL+wQ;=!#B>,gQ!$O8%!vB/!'N}$O2S;?!vI4!s@$4S;@O2fLQ2tQ;?Q;@fHfGO4O4Q;>!#<R8^f0fV!#<R'^!#<Rs!%Bn'l4suc!%EH$li2m4pr!%Bz%mi2n2f!+<8$n!#;|0!$?GG94ZS;!$?GE;!$?G]!$>s$5YfYQ2S!#:O,!$>W,!$>K95YfZQ2E!sZ-UO3Q!$>-%!$=oB!$=W$!$<zU!#=30[Q2XO2S;B!#Y92!#;5+;B!$<h,5Yf\Q7JO2!$<c,;1Q9LQ!$:}@9NQ!$:_1!$:3-5YfbQ4N!#8^E!$9a@;2!#8?2P!$8$-;C!#841!$7d';C!$7d05oQ;CO5g095F!|Z'!$7EQfQQ!$6;;;2O!$6;0;2O1S;D!$6;/!sK%!$6;2;2!$6;1;DO!$6;5!sc$!#7]0P!#7],C!v:&sQ5ufaQ!&o015wfPO3Q5xO2S;E!#6Y/P!$4a-!sh,O4f9Q5!%4,/!sQ&!#6Y$!sO&!$4^4!sL$!#6Y$PQ5!%4%$5!%4%/!#Gn$!s,%5rQ5s!#6Y+P!vd$!$4Q-5!%3v/5!%3v$!$4G,5v!$4G0!$3%%O3Q9ofHQ:;O4Q;E!$%D~!$%DR!#56'F!#5666aS;F!#5-=FfNfIO4Q1TfKfJfHO3S;GO3Q1^fRfQQ1_fOO1O3!#J]%SQ1a!vs&1w!~+$!'?W0NfMfK!%kn%!'?TLC!#DD+SO1O2f3fTf!+sR0!%Tz$P!~\1!%vn-!vU,S;H!vX/!v>B7MS;I!v>>I!v>&!v3$!t$25E!#i|J89S;J!#i|F;J!$,^l6b5S;K!#j%e;K!#j%~!#j%0;K!#j%/;L!#j%x;K!#j%4;M!#j%<;M!#j%4;L!#j%9;K!#j%z;K!#j%y;K!#j%4;N!#j%Cg03doS;OQ19!$xO%wO4S;PO3S;Q!#iv<;R!#iv:;R!#iv7;K!#iv/;S!#iv$;TQ;RO5g098!#:}'!#ivf!uG%!$|[$~O4S;U!#icL;NO!#ic0;NO1S;V!#ic/!sK%!#ic2;N!#ic1;VO!#ic5!sc$!#ic;!w>3S;W!#ic/;W!#ic1;!'OS+Q;!,$g$;X!#ic,;TO1S;YO3S;Z!#ic,!sQ'[!#ic2;TO1Q;W!u=+eQ;YO!#ic5!sg$!#N\%\!#ic/!tq+!#ic$;WQ;XQ;Z!#ic%;[!#ic/!sS&O3!sQ/!#ic5!sN$O2!sL+!#Nb$Z!#ic/;WO1S;]Q;]Q7fQ;X!#?/%;]!#ic1;X!#NR/Z!#ic2;[!#icU;S!y{4!vd$!#ic5;PQ;S!#ic'!}5+~Q99O4!#iS-;U!#iS:!{I'85Q9:O4!{Y/9:O4S;^Q88Q5!uh$1:!$Jx+;_!s/$HS;`Q1EQ5E!$Ii%:Q;_!$j>$O4S;a!sv%O1S;bQ8>Q5EQ;`!$I`%;cQ8;!s8%!sh+;aO4S;dQ8AQ;cQ;dQ8B!sH&;a!$H:%;_Q8<Q8EO4S;eO4O3Q;bO4fAQ8GQ5EfAO2S;f!$l}29<O>Q;UQ;U!#jP%;UO2S;g!#jP@;^!sW$8!uL/!v?'O2!v6,!v&$!uI$h!u@-Q!ui,h!sF'i!ui'h!ui2j!ui$iQ;j!ui'h!si$!uX0;f!$md$!$mY'9@O;!uM&!uB0!#jl+;P!#jl-;SO2g09:A!}9-!#jn:;\!#jn~!#jnZ!#BIL;gS;k!#BIGk!#BIl9<SS;l!#BG'!$HuZ;l!#BE'!$Hi~O1Q;l!#BC'3S;m!#BCyl!#BA'!$HQ%;n!#BA=n!#BA5m!#BA:l!#B?'!$HEo;l!#B='!$H9n;l!#B;'!$H&%;o!$,>M;OQ1C!$8m%bO4O3S;pO3S;q!#BA=r!#BA;r!#BA8l!#B?'3S;s!#B?%tQ;rO5g09=m!#B?n!uP2!#|%$hO4S;uO3S;v!#BMMo!#BM2oO1S;w!#BM0o!#BM7o!#BM2w!#BM7o!#BM?!wJ2S;x!#BM0x!#BM2x!u3-t!#Az$y!#BM-tO1S;zO3S;{!#BM-!sQ&|!#BM3tO1Q;x!#BM-z!#BM7t!#BM+}!#BM0x!#BM0xQ;yQ;{!#BM&!'H:/!sS'!#BM%!sQ&!#BM6x!#BM+xQ;y!#BM$!'H>/Q;xO1S;~Q;~Q7fQ;y!#BM&~!#BM2!'H:/;{!#BM3|!#BMVs!#BM4x!#BM9pQ;s!$,24!}L+UQ:s!'j@$!#BX,v!$,,C!{b+WQ:tO4S<0!$,$-!|$/!sD$1O3S<2!$'O2<0Q<1!#?y&!$et+12CS<!&f-$HS<4!#C1/DQ<3!$'x$O4S<5!t8%O1S<6!#@F%<4!#@F%<7!#@F%!sh-<5O4S<8Q8AQ<7Q<8!#@F%<4Q<5!$e_%<3Q9~Q:4O4S<9!v7$<6!#@W%!$-^2!$-S%;vQ;v!#C%&vO2S<:!#C%@<2!sW$!v&21Q;u!$-S%!uY'!vf'!#C>+DQ!v7$!uV$;!uM-Q!uv,;!sF'<!uv';!uv2=!uv$<Q<=!uv';!si$!ue2!$/S$!$/H'!$/-%!ud%!uY0!#C@,p!#C@/sO2g09?K!$IT&8{!$IT-;}!#C3~!#C3Yg09A1S<!&7o$I!$-sGA^S<!&7oI<!&7o<9BJ!&7oc!#sy'o2r!&FB$oi2p2aq!s2$pi2q2w!#p/$q!t~0!ue3!uh-R!uh7D@S<@!u@,!&V^$!uj<@!uD-1O6fZfUO4Q9F!ul$Dlf^f]!up$Kf7!sP-XfW!ur-1f0fOfCf?f>OH!x@Fo!uh%!ub&!tx0g09Fb!ui?T!ui7GNS<A!u?/f0O7!uk>A!uC01O7f\fWO4Q7K!um$H:f`f_!uq$Mf8!sR0!&;-&!us%1f0fQfEfAf@OI!uoS!s+$G!u+3g09J1S<B!#y\5!#K[7J]S<C!#K[F<C!#K[D!#k=12U!#k5QK!#k5+[!#k5%\!#k51!yf%X!#k5G<D!vr/i2r3cs!&HT$r!vy4!#O9-!v\MKIS<E!v\HE!v\9!tq1!tj%i2s4u!,<3&s!tr9g09L5S<F!twKL`S<G!twHG!twL!&E01t3f!%\A%t!vj/!tqLMLS<H!tqHH!tqR!|W/t!vb0N8!to,!s%&!,$['4O1O1O1S<I!#3DANdS<J!#3DMJ!#3D=Q1^f`f_Q1_!'Hi$!#u4%a!#R@&!#u464G!|uRQQ4Cf3fb!|i/!+`U-!|]9!v{/i2u2r!z_%ui2v3rs!s?%v!w64!zx%!y-%!#4[6OP!wH0!w3/!#:<7P=S<K!#:<KK!#:<;Q1^!$D,$_f[!w/-_!$,X&!w/77R!w/ROQ2[f3f`!#4r1!,]6$\!#4rF!w;/!w5%!w$B!v81!vy+!vv/!}48PiS<L!}4HL!}4Lu!tt5!}40QU!}41!#Bg?RBS<M!uS-!#Bg>M!#Bg9Q!$JL$!$J>$!xK3F!xKRM!#:K+]!#:K%^!xW2!#>D$Z!#:KHN!v^4!xT=!u}-g09Rn!vfNS^S<O!vfJO!vf;!t{^TJ!t{NU7S<P!t{JP!t{vUcS<QQ<Q!|T6!t~8VQS<R!t~JR!t~N!|X0i2w3sr!$>r$wi2x3ds!u4%x!u42W=!w1-!~\@WjS<S!~\HS!~\L!v|0i2y3di!#BU$y!t7-!tn5!$@Z7XVS<T!s[&!$@Z=<T!tj&!$@Z;!#Ex2=!~SRI!~S,Y!~S&Z!~S2!#ON$V!#8+W!#6&0!uf&i2z1wn0112S010S2112B12A!s-33!s-%T12A4112f!s1$e12A5112h12g!sE0h!sE+4!+Au$!sB-!s4+j!s40e!t02!sM;5112n12m12l!s:%!s^-0101!sT1!sb5z12p12o!s:%6!s7312e7!sY%!s=3!sp0r!s4,s!s4&t!u40t!uw+!su&!sE+e12v12u6!s=5u!sm0u5!sH3!s7Ix12w!sj+4112y!sH+3!t-,fCfBO2i2{3Hkn!y#${i2|3Hlf!s3$|!y2$!&m^9012<i2}5H!-=C'}!sUCfC!#Z%,!sRB!s+$0!sL+1!sL,!'47$!sL-;!{I/i2~2H!#6y$~i302H!uA$3!sV%zi314scr'!s:$!#qi$8!s+$!#[s$:!s+$!+JV$!|e%6i323rom!sW$!s9%^!s+$]o").
Qed.

End StepSound.

Lemma sidecond_eqb_eq : forall x y, sidecond_eqb x y = true -> x = y.
Proof.
  intros x y H. destruct x, y; cbn [sidecond_eqb] in H; try discriminate;
    repeat match goal with
      | H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H
      end;
    repeat match goal with
      | H : saddr_eqb _ _ = true |- _ => apply saddr_eqb_eq in H
      | H : expr_eqb _ _ = true |- _ => apply expr_eqb_eq in H
      | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
      end; subst; reflexivity.
Qed.

Lemma sc_mem_In : forall x l, sc_mem x l = true -> In x l.
Proof.
  induction l as [|y t IH]; cbn [sc_mem]; intros H; [discriminate|].
  apply orb_prop in H as [H|H].
  - left. symmetry. apply sidecond_eqb_eq. exact H.
  - right. apply IH. exact H.
Qed.

Lemma sc_add_denot : forall segs base E news acc,
  scs_denot segs base E (sc_add news acc) ->
  scs_denot segs base E news /\ scs_denot segs base E acc.
Proof.
  intros segs base E news. induction news as [|x t IH]; intros acc H; cbn [sc_add] in H.
  - split; [constructor | exact H].
  - destruct (sc_mem x acc) eqn:Hm.
    + destruct (IH acc H) as [Ht Hacc]. split; [|exact Hacc].
      constructor; [|exact Ht].
      apply sc_mem_In in Hm. unfold scs_denot in Hacc. rewrite Forall_forall in Hacc. apply Hacc. exact Hm.
    + destruct (IH (x :: acc) H) as [Ht Hxa]. apply scs_denot_cons in Hxa as [Hx Hacc].
      split; [constructor; assumption | exact Hacc].
Qed.

Section ExecSound.
Variable segs : list Segment.

Local Ltac fetch_cases Hstop :=
  lazymatch goal with
  | |- context [fetch_word segs (Z_to_bv 64 (s_pc ?ss))] =>
      destruct (fetch_word segs (Z_to_bv 64 (s_pc ss))) as [w|] eqn:Hf; [|exact Hstop];
      destruct (is_ecall w) eqn:He; [exact Hstop|];
      destruct (decode_any w) as [[i sz]|] eqn:Hd; [|exact Hstop];
      destruct (Z.eqb sz 4) eqn:Hsz; cbn [negb]; [|exact Hstop];
      apply Z.eqb_eq in Hsz; subst sz
  end.

Lemma sym_exec_go_sound : forall fuel first stops scr ss acc ck E base rom,
  sym_exec_go segs fuel first stops scr ss acc ck = ck \/
  (let '(r, accr, _) := sym_exec_go segs fuel first stops scr ss acc ck in
   s_resv r = None /\
   (scs_denot segs base E accr -> scs_denot segs base E acc) /\
   (forall ms, scs_denot segs base E accr -> st_okR segs E base rom ss ms ->
      exists mr, msteps segs ms mr /\ st_okR segs E base rom r mr)).
Proof.
  induction fuel as [|f IH]; intros first stops scr ss acc ck E base rom.
  - cbn [sym_exec_go]. destruct (s_clean ss) eqn:Hc; [right|left; reflexivity].
    split; [apply s_clean_None; exact Hc|]. split; [intros H; exact H|].
    intros ms _ Hst. exists ms. split; [apply mst_refl|exact Hst].
  - assert (Hstop : (if s_clean ss then (ss, acc, scr) else ck) = ck \/
            (let '(r, accr, _) := (if s_clean ss then (ss, acc, scr) else ck) in
             s_resv r = None /\
             (scs_denot segs base E accr -> scs_denot segs base E acc) /\
             (forall ms, scs_denot segs base E accr -> st_okR segs E base rom ss ms ->
                exists mr, msteps segs ms mr /\ st_okR segs E base rom r mr))).
    { destruct (s_clean ss) eqn:Hc; [right|left; reflexivity].
      split; [apply s_clean_None; exact Hc|]. split; [intros H; exact H|].
      intros ms _ Hst. exists ms. split; [apply mst_refl|exact Hst]. }
    cbn [sym_exec_go].
    destruct (negb first && existsb (Z.eqb (s_pc ss)) stops)%bool; [exact Hstop|].
    fetch_cases Hstop.
    destruct (sym_step segs i ss scr) as [ss2 scs2 scr2|] eqn:Hstep; [|exact Hstop].
    cbv zeta.
    set (ck' := if s_clean ss2 then (ss2, sc_add scs2 acc, scr2) else ck).
    specialize (IH false stops scr2 ss2 (sc_add scs2 acc) ck' E base rom).
    destruct (sym_exec_go segs f false stops scr2 ss2 (sc_add scs2 acc) ck') as [[r accr] scrr] eqn:Hgo.
    destruct IH as [Hck|(Hr & Hacc & Hrun)].
    +
      subst ck'. destruct (s_clean ss2) eqn:Hc2.
      * right. injection Hck as -> -> ->.
        split; [apply s_clean_None; exact Hc2|].
        split; [intros H; apply sc_add_denot in H as [_ H]; exact H|].
        intros ms Hsc Hst. apply sc_add_denot in Hsc as [Hsc2 _].
        destruct (sym_step_soundR segs E base rom ss ms i ss2 scs2 scr scr2 w Hf He Hd Hstep Hsc2 Hst)
          as (msA & HstepA & HstA).
        exists msA. split; [|exact HstA].
        eapply mst_step; [destruct Hst as (rr & -> & _); reflexivity | exact HstepA | apply mst_refl].
      * left. exact Hck.
    + right. split; [exact Hr|].
      split; [intros H; apply Hacc in H; apply sc_add_denot in H as [_ H]; exact H|].
      intros ms Hsc Hst.
      pose proof (Hacc Hsc) as Hacc'. apply sc_add_denot in Hacc' as [Hsc2 _].
      destruct (sym_step_soundR segs E base rom ss ms i ss2 scs2 scr scr2 w Hf He Hd Hstep Hsc2 Hst)
        as (msA & HstepA & HstA).
      destruct (Hrun msA Hsc HstA) as (mr & Hmr & Hstr).
      exists mr. split; [|exact Hstr].
      eapply mst_step; [destruct Hst as (rr & -> & _); reflexivity | exact HstepA | exact Hmr].
Qed.

Theorem sym_exec_soundR : forall fuel first stops scr ss acc ss' scs scr' E base rom ms,
  sym_exec segs fuel first stops scr ss acc = (ss', scs, scr') ->
  scs_denot segs base E scs ->
  st_ok segs E base rom ss ms ->
  s_resv ss' = None /\ exists ms', msteps segs ms ms' /\ st_okR segs E base rom ss' ms'.
Proof.
  intros fuel first stops scr ss acc ss' scs scr' E base rom ms Hex Hsc Hst. unfold sym_exec in Hex.
  destruct (sym_exec_go_sound fuel first stops scr (clr ss) acc (clr ss, acc, scr) E base rom) as [Hck|H].
  - rewrite Hex in Hck. injection Hck as -> -> ->. split; [reflexivity|].
    exists ms. split; [apply mst_refl | apply st_ok_R; exact Hst].
  - rewrite Hex in H. destruct H as (Hr & _ & Hrun). split; [exact Hr|].
    apply (Hrun ms Hsc). apply st_ok_R. exact Hst.
Qed.

Theorem sym_exec_sound : forall fuel first stops scr ss acc ss' scs scr' E base rom ms,
  sym_exec segs fuel first stops scr ss acc = (ss', scs, scr') ->
  scs_denot segs base E scs ->
  st_ok segs E base rom ss ms ->
  exists ms', msteps segs ms ms' /\ st_ok segs E base rom ss' ms'.
Proof.
  intros fuel first stops scr ss acc ss' scs scr' E base rom ms Hex Hsc Hst.
  destruct (sym_exec_soundR fuel first stops scr ss acc ss' scs scr' E base rom ms Hex Hsc Hst)
    as (Hr & ms' & Hms & Hst').
  exists ms'. split; [exact Hms | apply st_okR_ok; assumption].
Qed.

Theorem sym_exec_ex : forall fuel first stops scr ss acc ss' scs scr' E base rom ms,
  sym_exec segs fuel first stops scr ss acc = (ss', scs, scr') ->
  scs_denot segs base E scs ->
  st_ok segs E base rom ss ms ->
  exists R, regs_ok E (s_regs ss') R
         /\ log_flat E (s_log ss')
         /\ msteps segs ms (mkst R (Z_to_bv 64 (s_pc ss')) (mem_denot E base (s_log ss')) rom).
Proof.
  intros fuel first stops scr ss acc ss' scs scr' E base rom ms Hex Hsc Hst.
  destruct (sym_exec_sound fuel first stops scr ss acc ss' scs scr' E base rom ms Hex Hsc Hst)
    as (ms' & Hms & (R & Heq & Hregs & Hlf & _)).
  exists R. split; [exact Hregs|]. split; [exact Hlf|]. rewrite <- Heq. exact Hms.
Qed.

End ExecSound.

Section XSound.
Variable segs : list Segment.

Definition eagree (b : nat) (E E' : env) : Prop :=
  (forall n, (n < b)%nat -> ev E n = ev E' n) /\ eb E = eb E'.

Definition eupd (E : env) (i : nat) (v : word) : env :=
  Env (fun n => if Nat.eqb n i then v else ev E n) (eb E).

Lemma eagree_refl : forall b E, eagree b E E.
Proof. intros b E. split; [intros; reflexivity | reflexivity]. Qed.

Lemma eagree_trans : forall b E1 E2 E3, eagree b E1 E2 -> eagree b E2 E3 -> eagree b E1 E3.
Proof.
  intros b E1 E2 E3 [A1 B1] [A2 B2]. split; [|congruence].
  intros n Hn. rewrite (A1 n Hn). apply A2. exact Hn.
Qed.

Lemma eagree_le : forall b b' E E', eagree b' E E' -> (b <= b')%nat -> eagree b E E'.
Proof. intros b b' E E' [A B] Hle. split; [|exact B]. intros n Hn. apply A. lia. Qed.

Lemma eagree_upd : forall E i v, eagree i E (eupd E i v).
Proof.
  intros E i v. split; [|reflexivity]. intros n Hn. cbn [ev eupd].
  destruct (Nat.eqb n i) eqn:Hni; [apply Nat.eqb_eq in Hni; lia | reflexivity].
Qed.

Lemma eupd_at : forall E i v, ev (eupd E i v) i = v.
Proof. intros E i v. cbn [ev eupd]. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma edenot_evars_lt : forall b E E' e,
  eagree b E E' -> evars_lt b e = true -> edenot E e = edenot E' e.
Proof.
  intros b E E' e [HA HB]. induction e; cbn [evars_lt edenot]; intros H.
  - reflexivity.
  - apply HA. apply Nat.ltb_lt. exact H.
  - apply andb_prop in H as [H1 H2]. rewrite (IHe1 H1), (IHe2 H2). reflexivity.
  - apply andb_prop in H as [H1 H2]. rewrite (IHe1 H1), (IHe2 H2). reflexivity.
  - apply andb_prop in H as [H1 H2]. rewrite (IHe1 H1), (IHe2 H2). reflexivity.
  - apply andb_prop in H as [H1 H2]. rewrite (IHe1 H1), (IHe2 H2). reflexivity.
  - rewrite (IHe H). reflexivity.
  - rewrite HB. reflexivity.
Qed.

Definition st_okX (E : env) (base rom : word -> option byte) (ss : sym_state) (ms : machine_state) : Prop :=
  forall E', eagree (s_next ss) E E' -> st_okR segs E' base rom ss ms.

Lemma st_okX_R : forall E base rom ss ms, st_okX E base rom ss ms -> st_okR segs E base rom ss ms.
Proof. intros E base rom ss ms H. apply H. apply eagree_refl. Qed.

Lemma st_okX_clr : forall E base rom ss ms,
  (forall E', eagree (s_next ss) E E' -> st_ok segs E' base rom ss ms) -> st_okX E base rom (clr ss) ms.
Proof. intros E base rom ss ms H E' Ha. apply st_ok_R. apply H. exact Ha. Qed.

Lemma st_okR_parts : forall E base rom ss ms,
  st_okR segs E base rom ss ms ->
  regs_ok E (s_regs ss) (ms_regs ms) /\ ms_mem ms = mem_denot E base (s_log ss)
  /\ log_flat E (s_log ss) /\ know_ok segs E base (s_know ss)
  /\ ms = mkstR (ms_regs ms) (Z_to_bv 64 (s_pc ss)) (mem_denot E base (s_log ss)) rom (resv_denot E (s_resv ss)).
Proof.
  intros E base rom ss ms (regs & -> & HR & HL & HK). cbn [ms_regs ms_mem]. repeat split; assumption.
Qed.

Definition rd1 (mem : word -> option byte) (x : word) : option byte :=
  match mem x with Some b => Some b | None => seg_rom segs x end.

Lemma rdn_defined : forall mem n (a : word),
  (bv_unsigned a + Z.of_nat n <= 2 ^ 64)%Z ->
  (forall j, (j < n)%nat -> rd1 mem (Z_to_bv 64 (bv_unsigned a + Z.of_nat j)) <> None) ->
  exists bs, rdn segs mem a n = Some bs /\ length bs = n.
Proof.
  intros mem n. induction n as [|n IH]; intros a Hnw Hall.
  - exists []. split; reflexivity.
  - cbn [rdn].
    pose proof (Hall 0%nat ltac:(lia)) as H0. cbn [Z.of_nat] in H0. rewrite Z.add_0_r, Z_to_bv_bv_unsigned in H0.
    unfold rd1 in H0.
    destruct (match mem a with Some b => Some b | None => seg_rom segs a end) as [b|] eqn:Hb; [|exfalso; exact (H0 eq_refl)].
    destruct n as [|n'].
    + exists [b]. split; reflexivity.
    + assert (Hu1 : bv_unsigned (a + 1) = (bv_unsigned a + 1)%Z) by (apply u_add1; lia).
      destruct (IH (a + 1)) as (bs & Hbs & Hlen); [rewrite Hu1; lia | | ].
      { intros j Hj. rewrite Hu1. replace (bv_unsigned a + 1 + Z.of_nat j)%Z with (bv_unsigned a + Z.of_nat (S j))%Z by lia.
        apply Hall. lia. }
      rewrite Hbs. exists (b :: bs). split; [reflexivity | cbn; lia].
Qed.

Lemma rdn_rd1 : forall mem n (a : word) bs j,
  rdn segs mem a n = Some bs -> (j < n)%nat ->
  rd1 mem (a + nat_to_word j) <> None.
Proof.
  intros mem n a bs j H Hj.
  pose proof (rdn_nth segs mem n a bs j H Hj) as H1.
  unfold rd1. cbn [rdn] in H1.
  destruct (match mem (a + nat_to_word j) with Some b => Some b | None => seg_rom segs (a + nat_to_word j) end); [discriminate|discriminate].
Qed.

Lemma zf_covers_sound : forall E M0 allkn rb rk n kb kk len,
  know_ok segs E M0 allkn -> (n <= 8)%nat ->
  zf_covers allkn rb rk n kb kk len = true ->
  (estart E (SA kb kk) <= estart E (SA rb rk))%Z
  /\ (estart E (SA rb rk) + Z.of_nat n <= estart E (SA kb kk) + elenZ E len)%Z.
Proof.
  intros E M0 allkn rb rk n kb kk len Hall Hn8 H. unfold zf_covers in H.
  apply orb_prop in H as [H|H].
  - destruct len as [l0| | | | | | |]; try discriminate.
    destruct (rel_lit rb rk (Z.of_nat n) kb kk (l0 mod 2 ^ 64)) as [d| | |] eqn:Hrel; try discriminate.
    destruct (rel_lit_inside E _ _ _ _ _ _ _ Hrel) as (Heqb & Hd & Hkk & Hrn & Hst).
    rewrite elenZ_lit. unfold estart in *; cbn [a_base a_off] in *. subst. lia.
  - pose proof (xinside_sound segs E M0 allkn _ _ _ _ _ _ Hall H) as [A B].
    rewrite elenZ_elen in B by exact Hn8. lia.
Qed.

Lemma kentry_overlay_sound : forall E M0 allkn base rb rk n K,
  know_ok segs E M0 allkn -> kentry_ok segs E base K -> (1 <= n)%nat -> (n <= 8)%nat ->
  kentry_overlay allkn rb rk n K = true ->
  flat E (SA rb rk) (Z.of_nat n)
  /\ forall j, (j < n)%nat -> base (Z_to_bv 64 (estart E (SA rb rk) + Z.of_nat j)) <> None.
Proof.
  intros E M0 allkn base rb rk n K Hall HK Hn1 Hn8 H.
  assert (GEN : forall kb kk len (P : option byte -> Prop),
    (forall x, P x -> x <> None) ->
    flat E (SA kb kk) (elenZ E len) ->
    (forall i, (0 <= i < elenZ E len)%Z -> P (base (Z_to_bv 64 (estart E (SA kb kk) + i)))) ->
    zf_covers allkn rb rk n kb kk len = true ->
    flat E (SA rb rk) (Z.of_nat n) /\ forall j, (j < n)%nat -> base (Z_to_bv 64 (estart E (SA rb rk) + Z.of_nat j)) <> None).
  { intros kb kk len P HP Hfl Hz Hc.
    destruct (zf_covers_sound E M0 allkn rb rk n kb kk len Hall Hn8 Hc) as [A B].
    split; [unfold flat, estart in *; cbn [a_base a_off] in *; lia|].
    intros j Hj.
    replace (estart E (SA rb rk) + Z.of_nat j)%Z with (estart E (SA kb kk) + (estart E (SA rb rk) - estart E (SA kb kk) + Z.of_nat j))%Z by lia.
    apply HP. apply Hz. lia. }
  destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len k|lo hi|ae am|re rlo rhi|wa0 wn0|da1 dn1 da2 dn2|[kb kk] len fc|[kb kk] len];
    cbn [kentry_overlay] in H; try discriminate; cbn [kentry_ok] in HK.
  - destruct HK as [Hfl Hz]. apply (GEN kb kk len (fun x => x = Some (Z_to_bv 8 0))); [intros x ->; discriminate | exact Hfl | exact Hz | exact H].
  - destruct HK as (Hfl & Hlen & Hz). apply (GEN kb kk len (fun x => exists b, x = Some b)); [intros x [b ->]; discriminate | exact Hfl | | exact H].
    intros i Hi. eexists. apply Hz. exact Hi.
  - destruct HK as [Hfl Hz]. apply (GEN kb kk len (fun x => x = Some (Z_to_bv 8 fc))); [intros x ->; discriminate | exact Hfl | exact Hz | exact H].
  - destruct HK as [Hfl Hz]. apply (GEN kb kk len (fun x => x <> None)); [intros x Hx; exact Hx | exact Hfl | exact Hz | exact H].
Qed.

Lemma kentry_readable_sound : forall E M0 allkn base rb rk n K,
  know_ok segs E M0 allkn -> kentry_ok segs E base K -> (1 <= n)%nat -> (n <= 8)%nat ->
  kentry_readable allkn rb rk n K = true ->
  flat E (SA rb rk) (Z.of_nat n)
  /\ forall j, (j < n)%nat -> rd1 base (Z_to_bv 64 (estart E (SA rb rk) + Z.of_nat j)) <> None.
Proof.
  intros E M0 allkn base rb rk n K Hall HK Hn1 Hn8 H.
  assert (OV : kentry_overlay allkn rb rk n K = true ->
    flat E (SA rb rk) (Z.of_nat n) /\ forall j, (j < n)%nat -> rd1 base (Z_to_bv 64 (estart E (SA rb rk) + Z.of_nat j)) <> None).
  { intros Hov. destruct (kentry_overlay_sound E M0 allkn base rb rk n K Hall HK Hn1 Hn8 Hov) as [A B].
    split; [exact A|]. intros j Hj. unfold rd1. specialize (B j Hj).
    destruct (base (Z_to_bv 64 (estart E (SA rb rk) + Z.of_nat j))); [discriminate | exfalso; exact (B eq_refl)]. }
  destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len k|lo hi|ae am|re rlo rhi|wa0 wn0|da1 dn1 da2 dn2|[kb kk] len fc|[kb kk] len];
    try exact (OV H).

  cbn [kentry_readable] in H. cbn [kentry_ok] in HK. destruct HK as (Hw8 & Hfk & Hrd).
  destruct (rel_lit rb rk (Z.of_nat n) kb kk (Z.of_nat w)) as [d| | |] eqn:Hrel; try discriminate.
  destruct (rel_lit_inside E _ _ _ _ _ _ _ Hrel) as (<- & Hd & Hkk & Hrn & Hst).
  assert (Hfr : flat E (SA rb rk) (Z.of_nat n)) by (unfold flat, estart in *; cbn [a_base a_off] in *; destruct Hfk as (?&?&?&?); lia).
  split; [exact Hfr|]. intros j Hj.
  pose proof (rdn_rd1 base w (adenot E (SA rb kk)) _ (Z.to_nat d + j) Hrd ltac:(lia)) as X.
  rewrite w_add_nat in X. rewrite (flat_u E _ _ Hfk) in X.
  replace (estart E (SA rb kk) + Z.of_nat (Z.to_nat d + j))%Z with (estart E (SA rb rk) + Z.of_nat j)%Z in X by lia.
  exact X.
Qed.

Lemma know_byte_cov_sound : forall img E base kn rb rk,
  know_ok segs E base kn -> know_byte_cov segs img kn rb rk = true ->
  flat E (SA rb rk) 1
  /\ (if img then rd1 base (Z_to_bv 64 (estart E (SA rb rk))) <> None
      else base (Z_to_bv 64 (estart E (SA rb rk))) <> None).
Proof.
  intros img E base kn rb rk Hkn. induction kn as [|K rest IH]; intros H; [discriminate|].
  apply Forall_cons_iff in Hkn as [HK Hrest].
  cbn [know_byte_cov] in H. apply orb_prop in H as [H|H]; [|exact (IH Hrest H)]. clear IH.
  assert (LIT : forall kb kk (l : Z) (P : option byte -> Prop),
    (forall x, P x -> x <> None) ->
    flat E (SA kb kk) l ->
    (forall i, (0 <= i < l)%Z -> P (base (Z_to_bv 64 (estart E (SA kb kk) + i)))) ->
    match rel_lit rb rk 1 kb kk l with RInside _ => true | _ => false end = true ->
    flat E (SA rb rk) 1 /\ (if img then rd1 base (Z_to_bv 64 (estart E (SA rb rk))) <> None
                            else base (Z_to_bv 64 (estart E (SA rb rk))) <> None)).
  { intros kb kk l P HP Hfl Hz Hm.
    destruct (rel_lit rb rk 1 kb kk l) as [d| | |] eqn:Hrel; try discriminate.
    destruct (rel_lit_inside E _ _ _ _ _ _ _ Hrel) as (Heqb & Hd & Hkk & Hrn & Hst).
    split; [unfold flat, estart in *; cbn [a_base a_off] in *; subst; lia|].
    assert (B : base (Z_to_bv 64 (estart E (SA rb rk))) <> None).
    { rewrite Hst. apply HP. apply Hz. lia. }
    destruct img; [|exact B]. unfold rd1. destruct (base (Z_to_bv 64 (estart E (SA rb rk)))); [discriminate | exfalso; exact (B eq_refl)]. }
  destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len k|lo hi|ae am|re rlo rhi|wa0 wn0|da1 dn1 da2 dn2|[kb kk] len fc|[kb kk] len];
    cbn [kentry_ok] in HK; try discriminate.
  -
    destruct img; [|discriminate]. cbn [andb] in H.
    destruct HK as (Hw8 & Hfk & Hrd).
    destruct (rel_lit rb rk 1 kb kk (Z.of_nat w)) as [d| | |] eqn:Hrel; try discriminate.
    destruct (rel_lit_inside E _ _ _ _ _ _ _ Hrel) as (<- & Hd & Hkk & Hrn & Hst).
    split; [unfold flat, estart in *; cbn [a_base a_off] in *; destruct Hfk as (?&?&?&?); lia|].
    pose proof (rdn_rd1 base w (adenot E (SA rb kk)) _ (Z.to_nat d) Hrd ltac:(lia)) as X.
    rewrite w_add_nat, (flat_u E _ _ Hfk) in X.
    replace (estart E (SA rb kk) + Z.of_nat (Z.to_nat d))%Z with (estart E (SA rb rk)) in X by lia. exact X.
  - destruct len as [l0| | | | | | |]; try discriminate. destruct HK as [Hfl Hz]. rewrite elenZ_lit in Hfl, Hz.
    apply (LIT kb kk (l0 mod 2 ^ 64)%Z (fun x => x = Some (Z_to_bv 8 0))); [intros x ->; discriminate | exact Hfl | exact Hz | exact H].
  - destruct len as [l0| | | | | | |]; try discriminate. destruct HK as (Hfl & Hlen & Hz). rewrite elenZ_lit in Hfl, Hz, Hlen.
    apply (LIT kb kk (l0 mod 2 ^ 64)%Z (fun x => exists b, x = Some b)); [intros x [b ->]; discriminate | exact Hfl | | exact H].
    intros i Hi. eexists. apply Hz. exact Hi.
  -
    destruct img; [|discriminate]. cbn [andb] in H.
    destruct rb as [z| | | | | | |]; try discriminate. destruct z; try discriminate.
    destruct HK as (Hlo & Hhi & Hnone).
    apply andb_prop in H as [H Hrom]. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
    rewrite estart_lit0. split; [unfold flat; rewrite estart_lit0; lia|].
    unfold rd1. rewrite (Hnone rk) by lia. destruct (seg_rom segs (Z_to_bv 64 rk)); [discriminate|discriminate].
  - destruct len as [l0| | | | | | |]; try discriminate. destruct HK as [Hfl Hz]. rewrite elenZ_lit in Hfl, Hz.
    apply (LIT kb kk (l0 mod 2 ^ 64)%Z (fun x => x = Some (Z_to_bv 8 fc))); [intros x ->; discriminate | exact Hfl | exact Hz | exact H].
  - destruct len as [l0| | | | | | |]; try discriminate. destruct HK as [Hfl Hz]. rewrite elenZ_lit in Hfl, Hz.
    apply (LIT kb kk (l0 mod 2 ^ 64)%Z (fun x => x <> None)); [intros x Hx; exact Hx | exact Hfl | exact Hz | exact H].
Qed.

Lemma know_bytes_cov_sound : forall img E base kn rb n rk,
  know_ok segs E base kn -> know_bytes_cov segs img kn rb rk n = true -> (1 <= n)%nat ->
  flat E (SA rb rk) (Z.of_nat n)
  /\ forall j, (j < n)%nat ->
       if img then rd1 base (Z_to_bv 64 (estart E (SA rb rk) + Z.of_nat j)) <> None
       else base (Z_to_bv 64 (estart E (SA rb rk) + Z.of_nat j)) <> None.
Proof.
  intros img E base kn rb n. induction n as [|n IH]; intros rk Hkn H Hn1; [lia|].
  cbn [know_bytes_cov] in H. apply andb_prop in H as [H1 H2].
  destruct (know_byte_cov_sound img E base kn rb rk Hkn H1) as [F1 B1].
  destruct n as [|n'].
  - split; [exact F1|]. intros j Hj. replace j with 0%nat by lia. cbn [Z.of_nat]. rewrite Z.add_0_r. exact B1.
  - destruct (IH (rk + 1)%Z Hkn H2 ltac:(lia)) as [F2 B2].
    split; [unfold flat, estart in *; cbn [a_base a_off] in *; lia|].
    intros j Hj. destruct j as [|j'].
    + cbn [Z.of_nat]. rewrite Z.add_0_r. exact B1.
    + specialize (B2 j' ltac:(lia)). unfold estart in *; cbn [a_base a_off] in *.
      replace (bv_unsigned (edenot E rb) + rk + Z.of_nat (S j'))%Z with (bv_unsigned (edenot E rb) + (rk + 1) + Z.of_nat j')%Z by lia.
      exact B2.
Qed.

Lemma kn_readable_sound : forall E M0 allkn base kn rb rk n,
  know_ok segs E M0 allkn -> know_ok segs E base kn -> (1 <= n)%nat -> (n <= 8)%nat ->
  kn_readable segs allkn kn rb rk n = true ->
  flat E (SA rb rk) (Z.of_nat n) /\ exists bs, rdn segs base (adenot E (SA rb rk)) n = Some bs /\ length bs = n.
Proof.
  intros E M0 allkn base kn rb rk n Hall Hkn Hn1 Hn8 H. unfold kn_readable in H.
  assert (PT : flat E (SA rb rk) (Z.of_nat n)
               /\ forall j, (j < n)%nat -> rd1 base (Z_to_bv 64 (estart E (SA rb rk) + Z.of_nat j)) <> None).
  { apply orb_prop in H as [H|H].
    - apply existsb_exists in H as (K & Hin & HK).
      eapply kentry_readable_sound; [exact Hall | exact (proj1 (Forall_forall _ _) Hkn K Hin) | exact Hn1 | exact Hn8 | exact HK].
    - exact (know_bytes_cov_sound true E base kn rb n rk Hkn H Hn1). }
  destruct PT as [Hfl Hpt]. split; [exact Hfl|].
  apply rdn_defined; rewrite (flat_u E _ _ Hfl); [destruct Hfl as (?&?&?&?); lia | exact Hpt].
Qed.

Lemma kn_overlay_sound : forall E M0 allkn base kn rb rk n,
  know_ok segs E M0 allkn -> know_ok segs E base kn -> (1 <= n)%nat -> (n <= 8)%nat ->
  kn_overlay segs allkn kn rb rk n = true ->
  flat E (SA rb rk) (Z.of_nat n) /\ RiscvSemantics.store_ok segs base (adenot E (SA rb rk)) n = true.
Proof.
  intros E M0 allkn base kn rb rk n Hall Hkn Hn1 Hn8 H. unfold kn_overlay in H.
  assert (PT : flat E (SA rb rk) (Z.of_nat n)
               /\ forall j, (j < n)%nat -> base (Z_to_bv 64 (estart E (SA rb rk) + Z.of_nat j)) <> None).
  { apply orb_prop in H as [H|H].
    - apply existsb_exists in H as (K & Hin & HK).
      eapply kentry_overlay_sound; [exact Hall | exact (proj1 (Forall_forall _ _) Hkn K Hin) | exact Hn1 | exact Hn8 | exact HK].
    - exact (know_bytes_cov_sound false E base kn rb n rk Hkn H Hn1). }
  destruct PT as [Hfl Hpt]. split; [exact Hfl|].
  apply store_ok_of_all; rewrite (flat_u E _ _ Hfl); [destruct Hfl as (?&?&?&?); lia|].
  intros x Hx. unfold wview.
  specialize (Hpt (Z.to_nat (bv_unsigned x - estart E (SA rb rk))) ltac:(lia)).
  replace (estart E (SA rb rk) + Z.of_nat (Z.to_nat (bv_unsigned x - estart E (SA rb rk))))%Z with (bv_unsigned x) in Hpt by lia.
  rewrite Z_to_bv_bv_unsigned in Hpt. destruct (base x); [discriminate | exfalso; exact (Hpt eq_refl)].
Qed.

Lemma find_readbase_In : forall i scs a n sx,
  find_readbase i scs = Some (a, n, sx) -> In (SCReadBase a n sx (EVar i)) scs.
Proof.
  intros i scs a n sx. induction scs as [|sc rest IH]; cbn [find_readbase]; intros H; [discriminate|].
  destruct sc as [| | | | |ra rn rsx rv|]; try (right; exact (IH H)).
  destruct rv as [|j| | | | | |]; try (right; exact (IH H)).
  destruct (Nat.eqb j i) eqn:Hj; [|right; exact (IH H)].
  apply Nat.eqb_eq in Hj. subst j. injection H as <- <- <-. left. reflexivity.
Qed.

Lemma x_filter_nil : forall ss ss' scs sc,
  x_filter segs ss ss' scs = [] -> In sc scs ->
  x_dischargeable segs ss ss' (find_readbase (s_next ss) scs) sc = true.
Proof.
  intros ss ss' scs sc H Hin. unfold x_filter in H.
  destruct scs as [|sc0 rest] eqn:Hscs; [destruct Hin|]. rewrite <- Hscs in H, Hin |- *. clear Hscs.
  assert (Hf : forall l f (x : sidecond), List.filter f l = [] -> In x l -> f x = false).
  { intros l f x. induction l as [|y l IH]; cbn; intros Hn Hx; [destruct Hx|].
    destruct (f y) eqn:Hy; [discriminate|]. destruct Hx as [<-|Hx]; [exact Hy | exact (IH Hn Hx)]. }
  pose proof (Hf _ _ sc H Hin) as X. cbv beta in X. destruct (x_dischargeable segs ss ss' _ sc); [reflexivity | discriminate].
Qed.

Lemma x_discharge_sound : forall E0 E base ss ss' rb sc,
  know_ok segs E base (s_know ss) ->
  eagree (s_next ss) E0 E ->
  x_dischargeable segs ss ss' rb sc = true ->
  (forall a n sx, rb = Some (a, n, sx) ->
      exists bs, rdn segs base (adenot E0 a) n = Some bs
                 /\ ev E (s_next ss) = Z_to_bv 64 (extz sx n (bytes_le_to_Z bs))) ->
  sc_denot segs base E sc.
Proof.
  intros E0 E base ss ss' rb sc Hkn Hag Hd Hrb.
  pose proof (facts_of_ok segs E base _ Hkn) as Hfk.
  unfold x_dischargeable in Hd.
  destruct sc as [| fa fn | | | oa on | ra rn rsx rv |]; try discriminate.
  -
    destruct fa as [fb fk]. destruct fn as [z| | | | | | |]; try discriminate.
    apply andb_prop in Hd as [Hd Hcov]. apply andb_prop in Hd as [Hz1 Hz8]. apply Z.leb_le in Hz1. apply Z.leb_le in Hz8.
    cbn [sc_denot a_base a_off] in Hcov |- *. rewrite elenZ_lit.
    destruct (kn_readable_sound E _ _ base _ fb fk (Z.to_nat z) Hfk Hkn ltac:(lia) ltac:(lia) Hcov) as [Hfl _].
    rewrite Z2Nat.id in Hfl by lia. rewrite Z.mod_small by lia. exact Hfl.
  -
    destruct oa as [ob ok]. apply andb_prop in Hd as [Hd Hcov]. apply andb_prop in Hd as [Hn1 Hn8].
    apply Nat.leb_le in Hn1. apply Nat.leb_le in Hn8.
    cbn [sc_denot a_base a_off] in Hcov |- *.
    destruct (kn_overlay_sound E _ _ base _ ob ok on Hfk Hkn Hn1 Hn8 Hcov) as [_ Hso]. exact Hso.
  -
    destruct rv as [|j| | | | | |]; try discriminate.
    destruct rb as [[[a' n'] sx']|]; [|discriminate].
    apply andb_prop in Hd as [Hd Hcov]. apply andb_prop in Hd as [Hd Hn8]. apply andb_prop in Hd as [Hd Hn1].
    apply andb_prop in Hd as [Hd Hvars]. apply andb_prop in Hd as [Hd Hlt]. apply andb_prop in Hd as [Hd Hj].
    apply andb_prop in Hd as [Hd Hsx]. apply andb_prop in Hd as [Ha Hn].
    apply saddr_eqb_eq in Ha. apply Nat.eqb_eq in Hn. apply Bool.eqb_prop in Hsx. subst a' n' sx'.
    apply Nat.eqb_eq in Hj. subst j. apply Nat.leb_le in Hn1. apply Nat.leb_le in Hn8.
    destruct (Hrb ra rn rsx eq_refl) as (bs & Hbs & Hv).
    cbn [sc_denot edenot]. exists bs. split; [|symmetry; exact Hv].
    replace (adenot E ra) with (adenot E0 ra); [exact Hbs|].
    unfold adenot. rewrite (edenot_evars_lt (s_next ss) E0 E (a_base ra) Hag Hvars). reflexivity.
Qed.

Lemma cap_rd_sound : forall K i E1 base rom ss' ms',
  (forall E'', eagree (s_next ss') E1 E'' -> st_okR segs E'' base rom ss' ms') ->
  exists E', eagree (s_next ss') E1 E'
    /\ (s_next ss' <= s_next (cap_rd K i ss'))%nat
    /\ st_okX E' base rom (cap_rd K i ss') ms'.
Proof.
  intros K i E1 base rom ss' ms' ALL.
  assert (SAME : exists E', eagree (s_next ss') E1 E' /\ (s_next ss' <= s_next ss')%nat /\ st_okX E' base rom ss' ms').
  { exists E1. split; [apply eagree_refl|]. split; [lia|]. intros E'' Ha. exact (ALL E'' Ha). }
  unfold cap_rd. destruct K as [|K']; [exact SAME|].
  destruct (rd_of i) as [rd|]; [|exact SAME].
  destruct (bv_eqb rd 0) eqn:Hrd0; [exact SAME|].
  destruct (esize_le (sr_get (s_regs ss') rd) (S K')); [exact SAME|].
  set (e := sr_get (s_regs ss') rd).
  exists (eupd E1 (s_next ss') (edenot E1 e)).
  split; [apply eagree_upd|]. split; [cbn [s_next]; lia|].
  intros E'' Ha''. cbn [s_next] in Ha''.
  assert (Ha1 : eagree (s_next ss') E1 E'').
  { eapply eagree_trans; [apply eagree_upd | eapply eagree_le; [exact Ha'' | lia]]. }
  destruct (st_okR_parts E'' base rom ss' ms' (ALL E'' Ha1)) as (Hregs & Hmem & Hlf & Hkn & Heq).
  destruct (st_okR_parts E1 base rom ss' ms' (ALL E1 (eagree_refl _ _))) as (Hregs1 & _).
  exists (ms_regs ms'). cbn [s_pc s_regs s_log s_know s_resv].
  split; [exact Heq|]. split; [|split; [exact Hlf | exact Hkn]].
  apply regs_ok_pin; [exact Hregs|].
  cbn [edenot]. destruct Ha'' as [Hv _]. rewrite <- (Hv (s_next ss')) by lia. rewrite eupd_at.
  exact (Hregs1 rd).
Qed.

Lemma sym_stepX_sound : forall K E base rom ss ms i ssx scr' w,
  fetch_word segs (Z_to_bv 64 (s_pc ss)) = Some w ->
  is_ecall w = false ->
  decode_any w = Some (i, 4%Z) ->
  sym_stepX segs K i ss scr_nil = SOk ssx [] scr' ->
  st_okX E base rom ss ms ->
  exists E' ms', eagree (s_next ss) E E'
    /\ (s_next ss <= s_next ssx)%nat
    /\ RiscvSemantics.step segs ms = MachineOk ms'
    /\ st_okX E' base rom ssx ms'.
Proof.
  intros K E base rom ss ms i ssx scr' w Hf He Hd H HX. unfold sym_stepX in H.
  destruct (sym_step segs i ss scr_nil) as [ss' scs scr2|] eqn:Hst; [|discriminate].
  destruct (Nat.leb (s_next ss) (s_next ss')) eqn:Hle; [|discriminate]. apply Nat.leb_le in Hle.
  injection H as Hss Hfil Hscr. subst ssx scr'.
  set (i0 := s_next ss) in *.
  pose proof (st_okX_R _ _ _ _ _ HX) as HR0.
  destruct (st_okR_parts E base rom ss ms HR0) as (Hregs0 & Hmem0 & Hlf0 & Hkn0 & _).

  assert (HV : exists E1, eagree i0 E E1 /\
               (forall E'', eagree (s_next ss') E1 E'' -> scs_denot segs base E'' scs)).
  { destruct (find_readbase i0 scs) as [[[a n] sx]|] eqn:Hrb.
    - pose proof (x_filter_nil ss ss' scs _ Hfil (find_readbase_In _ _ _ _ _ Hrb)) as Hdis.
      fold i0 in Hdis. rewrite Hrb in Hdis. unfold x_dischargeable in Hdis.
      apply andb_prop in Hdis as [Hdis Hcov]. apply andb_prop in Hdis as [Hdis Hn8]. apply andb_prop in Hdis as [Hdis Hn1].
      apply andb_prop in Hdis as [Hdis Hvars]. apply andb_prop in Hdis as [Hdis Hlt]. clear Hdis.
      apply Nat.leb_le in Hn1. apply Nat.leb_le in Hn8. apply Nat.ltb_lt in Hlt.
      destruct a as [ab ak]. cbn [a_base a_off] in Hcov, Hvars.
      destruct (kn_readable_sound E _ _ base _ ab ak n (facts_of_ok segs E base _ Hkn0) Hkn0 Hn1 Hn8 Hcov) as (Hfl & bs & Hbs & Hlen).
      exists (eupd E i0 (Z_to_bv 64 (extz sx n (bytes_le_to_Z bs)))).
      split; [apply eagree_upd|].
      intros E'' Ha''.
      assert (HaE : eagree i0 E E'').
      { eapply eagree_trans; [apply eagree_upd | eapply eagree_le; [exact Ha'' | exact Hle]]. }
      destruct (st_okR_parts E'' base rom ss ms (HX E'' HaE)) as (_ & _ & _ & Hkn'' & _).
      unfold scs_denot. apply Forall_forall. intros sc Hin.
      eapply (x_discharge_sound E E''); [exact Hkn'' | exact HaE | exact (x_filter_nil ss ss' scs sc Hfil Hin) |].
      intros a' n' sx' Hrb'. fold i0 in Hrb'. rewrite Hrb in Hrb'. injection Hrb' as <- <- <-.
      exists bs. split; [exact Hbs|].
      destruct Ha'' as [Hv _]. subst i0. rewrite <- (Hv (s_next ss) Hlt). apply eupd_at.
    - exists E. split; [apply eagree_refl|].
      intros E'' Ha''.
      assert (HaE : eagree i0 E E'') by (eapply eagree_le; [exact Ha'' | exact Hle]).
      destruct (st_okR_parts E'' base rom ss ms (HX E'' HaE)) as (_ & _ & _ & Hkn'' & _).
      unfold scs_denot. apply Forall_forall. intros sc Hin.
      eapply (x_discharge_sound E E''); [exact Hkn'' | exact HaE | exact (x_filter_nil ss ss' scs sc Hfil Hin) |].
      intros a' n' sx' Hrb'. fold i0 in Hrb'. rewrite Hrb in Hrb'. discriminate. }
  destruct HV as (E1 & Ha1 & Hscs).

  destruct (sym_step_soundR segs E1 base rom ss ms i ss' scs scr_nil scr2 w Hf He Hd Hst
              (Hscs E1 (eagree_refl _ _)) (HX E1 Ha1)) as (ms' & Hstep & HR1).
  assert (ALL : forall E'', eagree (s_next ss') E1 E'' -> st_okR segs E'' base rom ss' ms').
  { intros E'' Ha''.
    assert (HaE : eagree i0 E E'') by (eapply eagree_trans; [exact Ha1 | eapply eagree_le; [exact Ha'' | exact Hle]]).
    destruct (sym_step_soundR segs E'' base rom ss ms i ss' scs scr_nil scr2 w Hf He Hd Hst (Hscs E'' Ha'') (HX E'' HaE))
      as (ms'' & Hstep'' & HR''). rewrite Hstep in Hstep''. injection Hstep'' as <-. exact HR''. }
  destruct (cap_rd_sound K i E1 base rom ss' ms' ALL) as (E' & Ha' & Hle' & HX').
  exists E', ms'. split; [|split; [lia | split; [exact Hstep | exact HX']]].
  eapply eagree_trans; [exact Ha1 | eapply eagree_le; [exact Ha' | exact Hle]].
Qed.

Lemma sym_execTX_go_sound : forall t K fuel first stops ss ck base rom,
  itab_sound segs t ->
  sym_execTX_go segs t K fuel first stops ss ck = ck \/
  (let r := sym_execTX_go segs t K fuel first stops ss ck in
   s_resv r = None /\ (s_next ss <= s_next r)%nat /\
   (forall E ms, st_okX E base rom ss ms ->
      exists E' mr, eagree (s_next ss) E E' /\ msteps segs ms mr /\ st_okX E' base rom r mr)).
Proof.
  intros t K fuel. induction fuel as [|f IH]; intros first stops ss ck base rom Ht.
  - cbn [sym_execTX_go]. destruct (s_clean ss) eqn:Hc; [right|left; reflexivity].
    split; [apply s_clean_None; exact Hc|]. split; [lia|].
    intros E ms Hst. exists E, ms. split; [apply eagree_refl|]. split; [apply mst_refl|exact Hst].
  - assert (Hstop : (if s_clean ss then ss else ck) = ck \/
            (let r := (if s_clean ss then ss else ck) in
             s_resv r = None /\ (s_next ss <= s_next r)%nat /\
             (forall E ms, st_okX E base rom ss ms ->
                exists E' mr, eagree (s_next ss) E E' /\ msteps segs ms mr /\ st_okX E' base rom r mr))).
    { destruct (s_clean ss) eqn:Hc; [right|left; reflexivity].
      split; [apply s_clean_None; exact Hc|]. split; [lia|].
      intros E ms Hst. exists E, ms. split; [apply eagree_refl|]. split; [apply mst_refl|exact Hst]. }
    cbn [sym_execTX_go].
    destruct (negb first && existsb (Z.eqb (s_pc ss)) stops)%bool; [exact Hstop|].
    destruct (itab_lookup t (s_pc ss)) as [i|] eqn:Hl; [|exact Hstop].
    pose proof (Ht _ _ Hl) as Hen. unfold itab_entry in Hen.
    destruct (fetch_word segs (Z_to_bv 64 (s_pc ss))) as [w|] eqn:Hf; [|discriminate].
    destruct (is_ecall w) eqn:Hec; [discriminate|].
    destruct (decode_any w) as [[i' sz]|] eqn:Hd; [|discriminate].
    destruct (Z.eqb sz 4) eqn:Hsz; [|discriminate]. apply Z.eqb_eq in Hsz. subst sz.
    injection Hen as ->.
    destruct (sym_stepX segs K i ss scr_nil) as [ss2 scs2 scr2|] eqn:Hstep; [|exact Hstop].
    destruct scs2 as [|x l]; [|exact Hstop].
    set (ck' := if s_clean ss2 then ss2 else ck).
    specialize (IH false stops ss2 ck' base rom Ht).
    assert (ONE : forall E ms, st_okX E base rom ss ms ->
              exists E' msA, eagree (s_next ss) E E' /\ (s_next ss <= s_next ss2)%nat /\
                             msteps segs ms msA /\ st_okX E' base rom ss2 msA).
    { intros E ms Hst.
      destruct (sym_stepX_sound K E base rom ss ms i ss2 scr2 w Hf Hec Hd Hstep Hst) as (E' & msA & Ha & Hle & HstepA & HstA).
      exists E', msA. split; [exact Ha|]. split; [exact Hle|]. split; [|exact HstA].
      eapply mst_step; [destruct (st_okX_R _ _ _ _ _ Hst) as (rr & -> & _); reflexivity | exact HstepA | apply mst_refl]. }
    destruct IH as [Hck|(Hr & Hle2 & Hrun)].
    + subst ck'. destruct (s_clean ss2) eqn:Hc2.
      * right. rewrite Hck. split; [apply s_clean_None; exact Hc2|].
        split.
        {
          unfold sym_stepX in Hstep. destruct (sym_step segs i ss scr_nil) as [ss3 scs3 scr3|]; [|discriminate].
          destruct (Nat.leb (s_next ss) (s_next ss3)) eqn:Hle3; [|discriminate]. apply Nat.leb_le in Hle3.
          injection Hstep as <- _ _. unfold cap_rd. destruct K; [exact Hle3|].
          destruct (rd_of i); [|exact Hle3]. destruct (bv_eqb _ _); [exact Hle3|]. destruct (esize_le _ _); [exact Hle3|].
          cbn [s_next]. lia. }
        intros E ms Hst. destruct (ONE E ms Hst) as (E' & msA & Ha & _ & Hms & HstA).
        exists E', msA. split; [exact Ha|]. split; [exact Hms | exact HstA].
      * left. exact Hck.
    + right. split; [exact Hr|]. split.
      { unfold sym_stepX in Hstep. destruct (sym_step segs i ss scr_nil) as [ss3 scs3 scr3|]; [|discriminate].
        destruct (Nat.leb (s_next ss) (s_next ss3)) eqn:Hle3; [|discriminate]. apply Nat.leb_le in Hle3.
        assert (s_next ss <= s_next ss2)%nat; [|lia].
        injection Hstep as <- _ _. unfold cap_rd. destruct K; [exact Hle3|].
        destruct (rd_of i); [|exact Hle3]. destruct (bv_eqb _ _); [exact Hle3|]. destruct (esize_le _ _); [exact Hle3|].
        cbn [s_next]. lia. }
      intros E ms Hst.
      destruct (ONE E ms Hst) as (E' & msA & Ha & Hle & HmsA & HstA).
      destruct (Hrun E' msA HstA) as (E2 & mr & Ha2 & Hmr & Hstr).
      exists E2, mr. split; [|split; [eapply msteps_trans; [exact HmsA | exact Hmr] | exact Hstr]].
      eapply eagree_trans; [exact Ha | eapply eagree_le; [exact Ha2 | exact Hle]].
Qed.

Theorem sym_execTX_sound : forall t K fuel first stops ss E base rom ms,
  itab_sound segs t ->
  (forall E', eagree (s_next ss) E E' -> st_ok segs E' base rom ss ms) ->
  let ss' := sym_execTX segs t K fuel first stops ss in
  exists E' ms', eagree (s_next ss) E E'
    /\ (s_next ss <= s_next ss')%nat
    /\ msteps segs ms ms'
    /\ (forall E'', eagree (s_next ss') E' E'' -> st_ok segs E'' base rom ss' ms').
Proof.
  intros t K fuel first stops ss E base rom ms Ht Hst. unfold sym_execTX.
  assert (HX : st_okX E base rom (clr ss) ms) by (apply st_okX_clr; exact Hst).
  destruct (sym_execTX_go_sound t K fuel first stops (clr ss) (clr ss) base rom Ht) as [Hck|(Hr & Hle & Hrun)].
  - rewrite Hck. exists E, ms. split; [apply eagree_refl|]. split; [cbn [s_next clr]; lia|].
    split; [apply mst_refl|]. intros E'' Ha. apply st_okR_ok; [apply HX; exact Ha | reflexivity].
  - destruct (Hrun E ms HX) as (E' & mr & Ha & Hmr & HX').
    exists E', mr. split; [exact Ha|]. split; [exact Hle|]. split; [exact Hmr|].
    intros E'' Ha''. apply st_okR_ok; [apply HX'; exact Ha'' | exact Hr].
Qed.

Theorem sym_execTX_ex : forall t K fuel first stops ss E base rom ms,
  itab_sound segs t ->
  (forall E', eagree (s_next ss) E E' -> st_ok segs E' base rom ss ms) ->
  let ss' := sym_execTX segs t K fuel first stops ss in
  exists E' R, eagree (s_next ss) E E'
    /\ (s_next ss <= s_next ss')%nat
    /\ regs_ok E' (s_regs ss') R
    /\ log_flat E' (s_log ss')
    /\ know_ok segs E' base (s_know ss')
    /\ msteps segs ms (mkst R (Z_to_bv 64 (s_pc ss')) (mem_denot E' base (s_log ss')) rom)
    /\ (forall E'', eagree (s_next ss') E' E'' -> st_ok segs E'' base rom ss' (mkst R (Z_to_bv 64 (s_pc ss')) (mem_denot E' base (s_log ss')) rom)).
Proof.
  intros t K fuel first stops ss E base rom ms Ht Hst.
  destruct (sym_execTX_sound t K fuel first stops ss E base rom ms Ht Hst) as (E' & ms' & Ha & Hle & Hms & HALL).
  destruct (HALL E' (eagree_refl _ _)) as (R & Heq & Hregs & Hlf & Hkn).
  exists E', R. split; [exact Ha|]. split; [exact Hle|]. split; [exact Hregs|]. split; [exact Hlf|]. split; [exact Hkn|].
  rewrite <- Heq. split; [exact Hms | exact HALL].
Qed.

End XSound.

Lemma wbytes_out : forall bs m (a x : word),
  (bv_unsigned a + Z.of_nat (length bs) <= 2 ^ 64)%Z ->
  (bv_unsigned x < bv_unsigned a \/ bv_unsigned a + Z.of_nat (length bs) <= bv_unsigned x)%Z ->
  wbytes m a bs x = m x.
Proof.
  intros bs m a x Hnw [H|H].
  - apply wbytes_below; assumption.
  - apply wbytes_above; assumption.
Qed.

Section CarrySound.
Variable segs : list Segment.

Lemma kentry_ok_frame : forall E M (wa : saddr) w (V : word) K (ka : saddr) (kl : expr),
  flat E wa (Z.of_nat w) ->
  kentry_ok segs E M K ->
  match K with
  | KWord a w' _ => ka = a /\ kl = elen w' /\ (w' <= 8)%nat
  | KZero a n => ka = a /\ kl = n
  | KBlob a n _ => ka = a /\ kl = n
  | KImg lo hi => ka = SA (ELit 0) lo /\ kl = ELit (hi - lo) /\ (hi - lo < 2 ^ 64)%Z
  | KAlign _ _ => True
  | KRange _ _ _ => True
  | KWr _ _ => True
  | KDisj _ _ _ _ => True
  | KFill a n _ => ka = a /\ kl = n
  | KUnk a n => ka = a /\ kl = n
  end ->
  ((estart E wa + Z.of_nat w <= estart E ka)%Z \/ (estart E ka + elenZ E kl <= estart E wa)%Z) ->
  kentry_ok segs E (wbytes M (adenot E wa) (word_to_le_bytes w V)) K.
Proof.
  intros E M wa w V K ka kl Hfw HK Hshape Hdis.
  pose proof (flat_u E _ _ Hfw) as Huw. destruct Hfw as (Hw1 & Hw2 & Hw3 & Hw4).
  destruct K as [[kb kk] w' v|[kb kk] n|[kb kk] n bk|lo hi|ae am|re rlo rhi|wa0 wn0|da1 dn1 da2 dn2|[kb kk] n fc|[kb kk] n]; cbn [kentry_ok] in *;
    [ | | | | exact HK | exact HK
    | destruct HK as [Hf0 Hs0]; split; [exact Hf0|]; intros d m Hd Hm;
      eapply store_ok_mono; [apply wbytes_grows | apply Hs0; assumption]
    | exact HK | | ].
  5: { destruct Hshape as (-> & ->). destruct HK as [Hfk Hz]. split; [exact Hfk|].
    intros i Hi. rewrite wbytes_out; [apply Hz; exact Hi | rewrite length_N_to_le_bytes, Huw; lia |].
    rewrite length_N_to_le_bytes, Huw. destruct Hfk as (?&?&?&?). rewrite u_small by lia. lia. }
  5: { destruct Hshape as (-> & ->). destruct HK as [Hfk Hz]. split; [exact Hfk|].
    intros i Hi. rewrite wbytes_out; [apply Hz; exact Hi | rewrite length_N_to_le_bytes, Huw; lia |].
    rewrite length_N_to_le_bytes, Huw. destruct Hfk as (?&?&?&?). rewrite u_small by lia. lia. }
  - destruct Hshape as (-> & -> & Hw8). destruct HK as (Hkw8 & Hfk & Hrd). split; [exact Hkw8|]. split; [exact Hfk|].
    rewrite elenZ_elen in Hdis by exact Hw8.
    rewrite rdn_wbytes_out; [exact Hrd | | |].
    + rewrite length_N_to_le_bytes, Huw, (flat_u E _ _ Hfk). lia.
    + rewrite (flat_u E _ _ Hfk). destruct Hfk as (?&?&?&?). lia.
    + rewrite length_N_to_le_bytes, Huw. lia.
  - destruct Hshape as (-> & ->). destruct HK as [Hfk Hz]. split; [exact Hfk|].
    intros i Hi. rewrite wbytes_out; [apply Hz; exact Hi | rewrite length_N_to_le_bytes, Huw; lia |].
    rewrite length_N_to_le_bytes, Huw. destruct Hfk as (?&?&?&?). rewrite u_small by lia. lia.
  - destruct Hshape as (-> & ->). destruct HK as (Hfk & Hlen & Hb). split; [exact Hfk|]. split; [exact Hlen|].
    intros i Hi. rewrite wbytes_out; [apply Hb; exact Hi | rewrite length_N_to_le_bytes, Huw; lia |].
    rewrite length_N_to_le_bytes, Huw. destruct Hfk as (?&?&?&?). rewrite u_small by lia. lia.
  - destruct Hshape as (-> & -> & Hsz). destruct HK as (Hlo & Hhi & Hnone). split; [exact Hlo|]. split; [exact Hhi|].
    intros i Hi. rewrite estart_lit0, elenZ_lit in Hdis.
    rewrite wbytes_out; [apply Hnone; exact Hi | rewrite length_N_to_le_bytes, Huw; lia |].
    rewrite length_N_to_le_bytes, Huw. rewrite u_small by lia.
    assert ((hi - lo) mod 2 ^ 64 = hi - lo)%Z by (apply Z.mod_small; lia). lia.
Qed.

Lemma Forall_app_intro : forall {A} (P : A -> Prop) l1 l2,
  Forall P l1 -> Forall P l2 -> Forall P (l1 ++ l2).
Proof. intros. apply Forall_app. auto. Qed.

Lemma kimg_piece : forall E M (wa : saddr) w (V : word) (lo hi lo' hi' : Z),
  flat E wa (Z.of_nat w) ->
  kentry_ok segs E M (KImg lo hi) ->
  (lo <= lo')%Z -> (hi' <= hi)%Z ->
  ((hi' <= estart E wa)%Z \/ (estart E wa + Z.of_nat w <= lo')%Z) ->
  kentry_ok segs E (wbytes M (adenot E wa) (word_to_le_bytes w V)) (KImg lo' hi').
Proof.
  intros E M wa w V lo hi lo' hi' Hfw (Hlo & Hhi & Hnone) H1 H2 Hdis.
  pose proof (flat_u E _ _ Hfw) as Huw. destruct Hfw as (Hw1 & Hw2 & Hw3 & Hw4).
  cbn [kentry_ok]. split; [lia|]. split; [lia|].
  intros i Hi. rewrite wbytes_out.
  - apply Hnone. lia.
  - rewrite length_N_to_le_bytes, Huw. lia.
  - rewrite length_N_to_le_bytes, Huw. rewrite u_small by lia. lia.
Qed.

Lemma Forall_one : forall {A} (P : A -> Prop) x, P x -> Forall P [x].
Proof. intros. constructor; [assumption | constructor]. Qed.

Definition zf_kind (mk : saddr -> expr -> kentry) (byteof : option byte -> Prop) : Prop :=
  forall E M a n,
    kentry_ok segs E M (mk a n)
    <-> (flat E a (elenZ E n)
         /\ forall i, (0 <= i < elenZ E n)%Z -> byteof (M (Z_to_bv 64 (estart E a + i)))).

Lemma zf_kind_zero : zf_kind KZero (fun x => x = Some (Z_to_bv 8 0)).
Proof. intros E M a n. cbn [kentry_ok]. tauto. Qed.

Lemma zf_kind_fill : forall c, zf_kind (fun a n => KFill a n c) (fun x => x = Some (Z_to_bv 8 c)).
Proof. intros c E M a n. cbn [kentry_ok]. tauto. Qed.

Lemma zf_kind_unk : zf_kind KUnk (fun x => x <> None).
Proof. intros E M a n. cbn [kentry_ok]. tauto. Qed.

Lemma kcut_sound : forall mk byteof E M0 M M' allkn wb wk wn kb kk len,
  zf_kind mk byteof ->
  know_ok segs E M0 allkn ->
  kentry_ok segs E M (mk (SA kb kk) len) ->
  (forall x : word,
     (bv_unsigned x < estart E (SA wb wk) \/ estart E (SA wb wk) + elenZ E wn <= bv_unsigned x)%Z ->
     M' x = M x) ->
  Forall (kentry_ok segs E M') (kcut mk allkn wb wk wn kb kk len).
Proof.
  intros mk byteof E M0 M M' allkn wb wk wn kb kk len Hkind Hall HK Hout.
  apply (proj1 (Hkind E M _ _)) in HK. destruct HK as [Hfl Hz].
  unfold kcut.
  set (ws := mkAlu ALU_ADD wb (ELit wk)). set (ks := mkAlu ALU_ADD kb (ELit kk)).
  assert (Uws : eqm (bv_unsigned (edenot E ws)) (estart E (SA wb wk))).
  { subst ws. rewrite mkAlu_denot. unfold estart; cbn [a_base a_off edenot].
    eapply eqm_trans; [apply u_add_eqm|]. apply eqm_add; [apply eqm_refl|apply eqm_u_lit]. }
  assert (Uks : eqm (bv_unsigned (edenot E ks)) (estart E (SA kb kk))).
  { subst ks. rewrite mkAlu_denot. unfold estart; cbn [a_base a_off edenot].
    eapply eqm_trans; [apply u_add_eqm|]. apply eqm_add; [apply eqm_refl|apply eqm_u_lit]. }
  pose proof Hfl as Hfl0. destruct Hfl as (F1 & F2 & F3 & F4).
  apply Forall_app; split.
  -
    destruct (lin_ge0 allkn [(kb, kk)] [(wb, wk)]); [constructor|].
    destruct (lin_ge0 allkn [(wb, wk)] [(kb, kk)]) eqn:H1; [|constructor].
    destruct (lin_ge0 allkn [(kb, kk); (len, 0%Z)] [(wb, wk)]) eqn:H2; [|constructor].
    pose proof (lin_ge0_sound segs E M0 allkn _ _ Hall H1) as A. cbn [xt_den] in A.
    pose proof (lin_ge0_sound segs E M0 allkn _ _ Hall H2) as B. cbn [xt_den] in B.
    constructor; [|constructor]. apply (proj2 (Hkind E M' _ _)).
    assert (HL : elenZ E (mkAlu ALU_SUB ws ks) = (estart E (SA wb wk) - estart E (SA kb kk))%Z).
    { unfold elenZ. rewrite mkAlu_denot.
      assert (eqm (bv_unsigned (alu64 ALU_SUB (edenot E ws) (edenot E ks))) (estart E (SA wb wk) - estart E (SA kb kk))) as [q Hq].
      { eapply eqm_trans; [apply u_sub_eqm|]. apply eqm_add; [exact Uws|]. destruct Uks as [q Hq]. exists (-q)%Z. lia. }
      pose proof (u64_range (alu64 ALU_SUB (edenot E ws) (edenot E ks))) as R.
      pose proof (u64_range (edenot E len)) as RL.
      unfold flat, estart, elenZ in *; cbn [a_base a_off] in *. lia. }
    rewrite HL. split.
    + unfold flat in *. unfold estart, elenZ in *; cbn [a_base a_off] in *. lia.
    + intros i Hi. rewrite Hout; [apply Hz|]; unfold estart, elenZ in *; cbn [a_base a_off] in *; [lia|].
      left. rewrite u_small; lia.
  -
    destruct (lin_ge0 allkn [(kb, kk); (len, 0%Z)] [(wb, wk); (wn, 0%Z)]) eqn:H1; [|constructor].
    destruct (lin_ge0 allkn [(wb, wk); (wn, 0%Z)] [(kb, kk)]) eqn:H2; [|constructor].
    destruct (lin_ge0 allkn [(ELit 0, (two64 - 1)%Z)] [(kb, kk); (len, 0%Z)]) eqn:H3; [|constructor].
    pose proof (lin_ge0_sound segs E M0 allkn _ _ Hall H1) as A. cbn [xt_den] in A.
    pose proof (lin_ge0_sound segs E M0 allkn _ _ Hall H2) as B. cbn [xt_den] in B.
    pose proof (lin_ge0_sound segs E M0 allkn _ _ Hall H3) as C. cbn [xt_den edenot] in C.
    rewrite u_lit0 in C. unfold two64 in C.
    cbv zeta.
    set (we := mkAlu ALU_ADD ws wn).
    assert (Uwe : eqm (bv_unsigned (edenot E we)) (estart E (SA wb wk) + elenZ E wn)).
    { subst we. rewrite mkAlu_denot. eapply eqm_trans; [apply u_add_eqm|]. apply eqm_add; [exact Uws|apply eqm_refl]. }
    destruct (split_lit we) as [hb ho] eqn:Hsp.
    lazymatch goal with |- Forall _ [mk ?ha0 _] => set (ha := ha0) end.
    assert (Hst : estart E ha = (estart E (SA wb wk) + elenZ E wn)%Z).
    { subst ha.
      destruct (lin_ge0 allkn [(hb, ho)] [(wb, wk); (wn, 0%Z)] && lin_ge0 allkn [(wb, wk); (wn, 0%Z)] [(hb, ho)])%bool eqn:Hh.
      - apply andb_prop in Hh as [Hh1 Hh2].
        pose proof (lin_ge0_sound segs E M0 allkn _ _ Hall Hh1) as C1. cbn [xt_den] in C1.
        pose proof (lin_ge0_sound segs E M0 allkn _ _ Hall Hh2) as C2. cbn [xt_den] in C2.
        unfold estart, elenZ in *; cbn [a_base a_off] in *. lia.
      - unfold estart at 1; cbn [a_base a_off]. rewrite Z.add_0_r.
        destruct Uwe as [q Hq]. pose proof (u64_range (edenot E we)).
        pose proof (u64_range (edenot E len)) as RL.
        unfold flat, estart, elenZ in *; cbn [a_base a_off] in *. lia. }
    assert (HL : elenZ E (mkAlu ALU_SUB (mkAlu ALU_ADD ks len) we)
                 = (estart E (SA kb kk) + elenZ E len - (estart E (SA wb wk) + elenZ E wn))%Z).
    { unfold elenZ at 1. rewrite mkAlu_denot.
      assert (eqm (bv_unsigned (alu64 ALU_SUB (edenot E (mkAlu ALU_ADD ks len)) (edenot E we)))
                  (estart E (SA kb kk) + elenZ E len - (estart E (SA wb wk) + elenZ E wn))) as [q Hq].
      { eapply eqm_trans; [apply u_sub_eqm|]. apply eqm_add.
        - rewrite mkAlu_denot. eapply eqm_trans; [apply u_add_eqm|]. apply eqm_add; [exact Uks|apply eqm_refl].
        - destruct Uwe as [q Hq]. exists (-q)%Z. lia. }
      pose proof (u64_range (alu64 ALU_SUB (edenot E (mkAlu ALU_ADD ks len)) (edenot E we))) as R.
      pose proof (u64_range (edenot E len)) as RL.
      unfold flat, estart, elenZ in *; cbn [a_base a_off] in *. lia. }
    constructor; [|constructor]. apply (proj2 (Hkind E M' _ _)). rewrite HL.
    split.
    + unfold flat. rewrite Hst. pose proof (u64_range (edenot E len)) as RL.
      unfold flat, estart, elenZ in *; cbn [a_base a_off] in *. lia.
    + intros i Hi. rewrite Hst.
      rewrite Hout.
      * replace (estart E (SA wb wk) + elenZ E wn + i)%Z
          with (estart E (SA kb kk) + (estart E (SA wb wk) + elenZ E wn - estart E (SA kb kk) + i))%Z by lia.
        apply Hz. unfold estart, elenZ in *; cbn [a_base a_off] in *. lia.
      * right. pose proof (u64_range (edenot E len)) as RL.
        rewrite u_small; unfold flat, estart, elenZ in *; cbn [a_base a_off] in *; lia.
Qed.

Lemma kzero_cut_sound : forall E M0 M M' allkn wb wk wn kb kk len,
  know_ok segs E M0 allkn ->
  kentry_ok segs E M (KZero (SA kb kk) len) ->
  (forall x : word,
     (bv_unsigned x < estart E (SA wb wk) \/ estart E (SA wb wk) + elenZ E wn <= bv_unsigned x)%Z ->
     M' x = M x) ->
  Forall (kentry_ok segs E M') (kzero_cut allkn wb wk wn kb kk len).
Proof. intros. eapply (kcut_sound KZero); eauto using zf_kind_zero. Qed.

Lemma kfill_cut_sound : forall c E M0 M M' allkn wb wk wn kb kk len,
  know_ok segs E M0 allkn ->
  kentry_ok segs E M (KFill (SA kb kk) len c) ->
  (forall x : word,
     (bv_unsigned x < estart E (SA wb wk) \/ estart E (SA wb wk) + elenZ E wn <= bv_unsigned x)%Z ->
     M' x = M x) ->
  Forall (kentry_ok segs E M') (kfill_cut c allkn wb wk wn kb kk len).
Proof. intros. eapply (kcut_sound (fun a n => KFill a n c)); eauto using zf_kind_fill. Qed.

Lemma kunk_cut_sound : forall E M0 M M' allkn wb wk wn kb kk len,
  know_ok segs E M0 allkn ->
  kentry_ok segs E M (KUnk (SA kb kk) len) ->
  (forall x : word,
     (bv_unsigned x < estart E (SA wb wk) \/ estart E (SA wb wk) + elenZ E wn <= bv_unsigned x)%Z ->
     M' x = M x) ->
  Forall (kentry_ok segs E M') (kunk_cut allkn wb wk wn kb kk len).
Proof. intros. eapply (kcut_sound KUnk); eauto using zf_kind_unk. Qed.

Lemma kcut_store : forall mk byteof E M0 M allkn (wa : saddr) w (V : word) kb kk len,
  zf_kind mk byteof ->
  know_ok segs E M0 allkn -> (w <= 8)%nat -> flat E wa (Z.of_nat w) ->
  kentry_ok segs E M (mk (SA kb kk) len) ->
  Forall (kentry_ok segs E (wbytes M (adenot E wa) (word_to_le_bytes w V)))
         (kcut mk allkn (a_base wa) (a_off wa) (elen w) kb kk len).
Proof.
  intros mk byteof E M0 M allkn [wb wk] w V kb kk len Hkind Hall Hw8 Hfw HK. cbn [a_base a_off].
  pose proof (flat_u E _ _ Hfw) as Huw. destruct Hfw as (Hw1 & Hw2 & Hw3 & Hw4).
  eapply kcut_sound; [exact Hkind | exact Hall | exact HK |].
  intros x Hx. rewrite elenZ_elen in Hx by exact Hw8.
  apply wbytes_out; rewrite length_N_to_le_bytes, Huw; lia.
Qed.

Lemma in_sides_eq : forall allkn kn b1 k1 n1 b2 k2 n2,
  in_sides allkn (disj_sides allkn kn b1 k1 n1) b2 k2 n2 = kdisj_apart allkn kn b1 k1 n1 b2 k2 n2.
Proof.
  intros allkn kn b1 k1 n1 b2 k2 n2. induction kn as [|K rest IH]; [reflexivity|].
  destruct K as [| | | | | | |c1 m1 c2 m2| |]; cbn [disj_sides kdisj_apart]; try exact IH.
  destruct (sub_itv allkn b1 k1 n1 c1 m1), (sub_itv allkn b1 k1 n1 c2 m2); cbn [in_sides];
    destruct (sub_itv allkn b2 k2 n2 c2 m2) eqn:E2, (sub_itv allkn b2 k2 n2 c1 m1) eqn:E1;
    rewrite ?E1, ?E2, ?IH; reflexivity.
Qed.

Lemma in_sides_x_eq : forall allkn kn b1 k1 n1 b2 k2 n2,
  in_sides_x allkn (disj_sides_x allkn kn b1 k1 n1) b2 k2 n2 = kdisj_apart_x allkn kn b1 k1 n1 b2 k2 n2.
Proof.
  intros allkn kn b1 k1 n1 b2 k2 n2. induction kn as [|K rest IH]; [reflexivity|].
  destruct K as [| | | | | | |c1 m1 c2 m2| |]; cbn [disj_sides_x kdisj_apart_x]; try exact IH.
  destruct (sub_itv_x allkn b1 k1 n1 c1 m1), (sub_itv_x allkn b1 k1 n1 c2 m2); cbn [in_sides_x];
    destruct (sub_itv_x allkn b2 k2 n2 c2 m2) eqn:E2, (sub_itv_x allkn b2 k2 n2 c1 m1) eqn:E1;
    rewrite ?E1, ?E2, ?IH; reflexivity.
Qed.

Lemma ranges_apart_p_eq : forall kn b1 k1 n1 b2 k2 n2,
  ranges_apart_p kn (mk_sprep kn b1 k1 n1) b1 k1 n1 b2 k2 n2 = ranges_apart_x kn b1 k1 n1 b2 k2 n2.
Proof.
  intros kn b1 k1 n1 b2 k2 n2. unfold ranges_apart_p, ranges_apart_x, mk_sprep. cbn [sp_rng sp_h1 sp_D sp_Dx].
  destruct n1; try (rewrite in_sides_x_eq; reflexivity).
  destruct n2; try (rewrite in_sides_x_eq; reflexivity).
  unfold ranges_apart. rewrite in_sides_eq. reflexivity.
Qed.

Lemma prune1p_eq : forall allkn wa w wv K hints,
  prune1p allkn (mk_sprep allkn (a_base wa) (a_off wa) (elen w)) wa w wv K hints = prune1 allkn wa w wv K hints.
Proof.
  intros allkn wa w wv K hints. unfold prune1p, prune1, prune_zf.
  destruct K as [[kb kk] w' v|[kb kk] len|[kb kk] len bk|lo hi|e' m'|e' lo' hi'|[eb ek] en|c1 m1 c2 m2|[kb kk] len fc|[kb kk] len];
    rewrite ?ranges_apart_p_eq; reflexivity.
Qed.

Lemma prunep_eq : forall allkn wa w wv kn hints,
  prunep allkn (mk_sprep allkn (a_base wa) (a_off wa) (elen w)) wa w wv kn hints = prune allkn wa w wv kn hints.
Proof.
  intros allkn wa w wv kn. induction kn as [|K rest IH]; intros hints; [reflexivity|].
  cbn [prunep prune]. rewrite prune1p_eq. destruct (prune1 allkn wa w wv K hints) as [[kept scs1] hs1].
  rewrite IH. reflexivity.
Qed.

Lemma ranges_apart_pc_eq : forall kn sp b1 k1 n1 b2 k2 n2,
  ranges_apart_pc kn sp b1 k1 n1 (base_range kn b2) b2 k2 n2 = ranges_apart_p kn sp b1 k1 n1 b2 k2 n2.
Proof. intros. reflexivity. Qed.

Lemma prune1pc_eq : forall allkn sp wa w wv K hints br2,
  match kbase K with Some kb => br2 = base_range allkn kb | None => True end ->
  prune1pc allkn sp wa w wv K hints br2 = prune1p allkn sp wa w wv K hints.
Proof.
  intros allkn sp wa w wv K hints br2 Hb.
  destruct K as [[kb kk] w' v|[kb kk] len|[kb kk] len bk|lo hi|e' m'|e' lo' hi'|[eb ek] en|c1 m1 c2 m2|[kb kk] len fc|[kb kk] len];
    cbn [kbase] in Hb; try reflexivity; subst br2; unfold prune1pc, prune1p, prune_zf, kzero_cut, kfill_cut, kunk_cut;
    rewrite ?ranges_apart_pc_eq; destruct (expr_eqb kb (a_base wa)); reflexivity.
Qed.

Definition br_cache_ok (allkn : list kentry) (c : list (expr * option (Z * Z))) : Prop :=
  Forall (fun p => snd p = base_range allkn (fst p)) c.

Lemma br_lookup_ok : forall allkn c b r, br_cache_ok allkn c -> br_lookup c b = Some r -> r = base_range allkn b.
Proof.
  intros allkn c b r Hc. induction c as [|[b' r'] rest IH]; cbn; [discriminate|].
  apply Forall_cons_iff in Hc as [H1 Hc]. cbn in H1.
  destruct (expr_eqb b b') eqn:E.
  - intros H. injection H as <-. apply expr_eqb_eq in E. subst b'. exact H1.
  - apply IH. exact Hc.
Qed.

Lemma prunepc_eq : forall allkn sp wa w wv kn hints cache,
  br_cache_ok allkn cache ->
  prunepc allkn sp wa w wv kn hints cache = prunep allkn sp wa w wv kn hints.
Proof.
  intros allkn sp wa w wv kn. induction kn as [|K rest IH]; intros hints cache Hc; [reflexivity|].
  cbn [prunepc prunep].
  destruct (kbase K) as [kb|] eqn:HK.
  - destruct (br_lookup cache kb) as [r|] eqn:HL.
    + rewrite (prune1pc_eq allkn sp wa w wv K hints r) by (rewrite HK; exact (br_lookup_ok _ _ _ _ Hc HL)).
      destruct (prune1p allkn sp wa w wv K hints) as [[kept scs1] hs1]. rewrite (IH hs1 cache Hc). reflexivity.
    + rewrite (prune1pc_eq allkn sp wa w wv K hints (base_range allkn kb)) by (rewrite HK; reflexivity).
      destruct (prune1p allkn sp wa w wv K hints) as [[kept scs1] hs1].
      rewrite (IH hs1 ((kb, base_range allkn kb) :: cache)) by (constructor; [reflexivity | exact Hc]). reflexivity.
  - rewrite (prune1pc_eq allkn sp wa w wv K hints None) by (rewrite HK; exact I).
    destruct (prune1p allkn sp wa w wv K hints) as [[kept scs1] hs1]. rewrite (IH hs1 cache Hc). reflexivity.
Qed.

Lemma zf_piece : forall mk byteof E M (wb : expr) (wk : Z) w (V : word) (kk l0 i0 len : Z),
  zf_kind mk byteof ->
  flat E (SA wb wk) (Z.of_nat w) ->
  kentry_ok segs E M (mk (SA wb kk) (ELit l0)) ->
  (0 <= i0)%Z -> (0 < len)%Z -> (i0 + len <= l0 mod 2 ^ 64)%Z ->
  ((kk + i0 + len <= wk)%Z \/ (wk + Z.of_nat w <= kk + i0)%Z) ->
  kentry_ok segs E (wbytes M (adenot E (SA wb wk)) (word_to_le_bytes w V))
            (mk (SA wb (kk + i0)) (ELit len)).
Proof.
  intros mk byteof E M wb wk w V kk l0 i0 len Hkind Hfw HK Hi0 Hlen Hil Hdis.
  apply (proj1 (Hkind E M _ _)) in HK. destruct HK as [Hfk Hz].
  apply (proj2 (Hkind E _ _ _)).
  pose proof (flat_u E _ _ Hfw) as Huw. destruct Hfw as (Hw1 & Hw2 & Hw3 & Hw4).
  rewrite elenZ_lit in Hfk, Hz. rewrite elenZ_lit.
  unfold flat, estart in *; cbn [a_base a_off] in *.
  destruct Hfk as (Hk1 & Hk2 & Hk3 & Hk4).
  pose proof (Z.mod_pos_bound l0 (2 ^ 64) ltac:(lia)) as Hl.
  rewrite (Z.mod_small len) by lia.
  split; [lia|].
  intros i Hi.
  rewrite wbytes_out.
  - replace (bv_unsigned (edenot E wb) + (kk + i0) + i)%Z
      with (bv_unsigned (edenot E wb) + kk + (i0 + i))%Z by lia.
    apply Hz. lia.
  - rewrite length_N_to_le_bytes, Huw. lia.
  - rewrite length_N_to_le_bytes, Huw. rewrite u_small by lia. lia.
Qed.

Lemma ktrim_sound : forall mk byteof E M (wb : expr) (wk : Z) w (V : word) kk l0,
  zf_kind mk byteof ->
  flat E (SA wb wk) (Z.of_nat w) ->
  kentry_ok segs E M (mk (SA wb kk) (ELit l0)) ->
  Forall (kentry_ok segs E (wbytes M (adenot E (SA wb wk)) (word_to_le_bytes w V))) (ktrim mk wb kk l0 wk w).
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#$lVp%1p%2p%3p%4p'2g09YBS10g01c`S11g01abS12pB1000!s+%S13g01a@g01@lS14g00_dS15g004DS16Q!s%$g004iS17O1O1S18O1S19O1!s4%:p-!sr&g01_fS1;Q14Q15Q!sc'Q!sR,<O1S1=O1S1>Q1:!tP'?Q11g000OS1@g0000Q1>Q1@Q1@g09Z^f9f8O2g09\KS1Af8g04HES1Bf6f5O2g005kS1Cf4O1O3g09]jS1Dp,4segsf9f8f;Q1Bf7f3O2g02Z`S1Ef2O1O2O4f0Q!sQ,:f9f<Q1Bf8f4O2Q1Ef3!sL%g03I5!sO-;f:f=Q1Bf9f5O2S1FQ1E!tL$!sR$0MaS1GQ1A!ss%:f6O2S1Hg04IaS1If<Q1Ef5O1O2S1JO3S1K!ua$Gg007ZS1Lg00:<S1Mf0O2S1Ng00F>S1Of0Q1If=Q1Ef6!t9$2O2f?f=g00dhS1PQ1=g00R_S1Qg04FdS1Rf>Q1Bf<f8O2S1SO2f!s]%1O1!w?%i201ipB1120S1TO!y,&Q!u3%;Q1FQ1If;!uS,3!tw%Q1NQ!t^%J!tS$>f<Q!tN$Q1QQ1R!v9%;f7O2S1U!tD5!t?%O2S1V!vr-<f;f>Q1H!v;+O4!sU%f3f;f:Q!w',4f0O4Q1V!tX$KQ1Tg09_NS1WQ12!sw-=g09_oS1Xf<g09aCS1Y!th':O2!ye$b^S1Z!ys%O3!yQ$cfS1[Q12g00CYS1\g00;fS1]Q12O1g00hES1^f7g02<US1_f:Q1Qf7g00N<S1`f6g003Ig003fS1a!{`$!|@&bQ1aQ!{d%cO2S1dO2O2S1eO2S1f!{&$FZS1gQ12f?Q1UQ1Eg00iBS1hQ1ff7!v^$2g00:ZS1i!t\$O3Q!s0&n010!s#$2!|I%\Q!u#&Q1^g02;ZS1jf7Q1Qf:Q1Cf9!yT%S1kQ1eO2Q!tD+Bf;Q1k!{`$Q1hQ1e!s4$O1O2Q!tBBO3O3f0Q1Af>Q1SQ1If>Q1Ef7!yL9If@Q1E!tV%S1l!yZ$Bf@!yZ0AQ1Bf?f;O2S1mO2S1n!y]9g00oG!t/$l!s+$AfAQ1mf0O3i211zpB0121f1Q1`f9Q1dO2S1og09dCf@f9O2O6Q1Af@Q1Bf>f:O2Q1oO3!t{$LQ1MQ1nO2!s4$OQ1n!se$!sB-`f:!sx&pO2!s;$Q!sL$!s4$!xN$O2Q!zT3BQ1XfAQ1YfBQ1Bf@f?!sM%Zf>f=!zE%Q!z@$!x51f<Q1_f?Q1Qf<Q1`f;!t0&S1qO2S1r!x5+D!s|%<!x4,rf<!x3I!t@1Q1jf<Q1Qf?Q1Cf>!yJ'sQ1q!t;2Q1s!t<,q!s4$!yJO!vk%RfCQ1BfA!u{$2!w<,R!t3%Bf>!tN%t!wL5=!wL&u!wL,tQ!s4%d!ss3EQ1BfC!w;%S1v!ss5>!ss&w!ss,vQ!s4%d!x?8FQ1XfEQ1YfFQ1BfDfC!x?'BfA!x?>@Q1_fCQ1Qf@Q1`f?!x?+xO2S1y!w&+H!s|%@!w%,yf@!x?[@Q1QfCQ1CfB!x?'zQ1x!t;2Q1z!t<,x!s4$!x?O!w/$GQ1BfE!ux$2!w+5A!w+&{!w+,R!tK%FfB!sY%{!w9-!s`-B!s`&|!s`/IQ1BfG!w@'|!t@+!wq2JQ1XfIQ1YfJQ1BfHfG!wq'FfE!wq>DQ1_fGQ1QfDQ1`fC!wq+}O2S1~!v\+L!s|%D!v[,~fD!wq[DQ1QfGQ1CfF!wq&20Q1}!t;2Q20!t<,}!s4$!}2U`fD!w1+!vq'!t,$JfF!s<%`fE!sH+dO2g09eg!vz1MQ1XfLQ1YfMQ1BfKfJ!vz'IfH!vz'!vt0GQ1_fJ!u\&`fF!vt'21O2S2!s0$3!ub&O!sy%G!ua+22!x&$!vwX!x7$JQ1CfI!vw'4Q!tC%5!t>0Q24!t?,1!s4$!t@H23Q1\g009=S26Q1\f0O2S27g00DYS28!t`$^fHQ1_fKQ1QfHQ1`fG!uu+9O2O2f0!vN%!sU+JQ1_fM!u1&`fI!sU+:!sU,!{U2QQ1XfPQ1YfQQ1BfOfN!wY'MfL!wY%S2;!v?-f1!uv&S!sV%K!yq,_fNQ1QfKQ1`fJ!tJ+<O2S2=fK!z3Ki223HltpB1122f1!uT,IQ1_fLQ1QfIQ1`fH!t0+!#8D$2?g00D9S2@O!#?3$@Q1G!sd,1f0O2Q!sC%Of2f1!#FH&S2AQ1O!sF%S2B!sX,!sJ$!sX$S2C!#Ft%2CQ1Of3f2!sd'g03M?!sc%f1n20!uC'1!uD$000i231mpB0123i241n!s1$4S2D!tr&2A!u`$3!s+$4S2Ef0fKQ2=f!vA$O!s2$!|[$g]S2F!x'1RQ1XfQQ1YfRQ1BfPfO!x''NfM!x''GfT!sC%L!wp/OQ1QfLQ1`fK!vf+HO2S2I!xe$1O2g02EoS2JfOQ2H!s5$FQS2K!#;m$!s;&!vK$@Q2IfOO3O!#7'&2HfO!sB-Q2HO3!tg%_fPQ1QfMQ1`fL!tF+LO2S2MQ1@g006KQ1bQ1cO2S2NQ1OQ1MQ1bO2S2O!#48&cO2!s?'dO2S2P!x6'Q!s/'R!sQ'!s_$Sg00PeS2Tg00QA!t,%f1O3pB!wf%52Ha!w\$5S2UQ2SQ2T!sf'!t-$V!#Dy,5S2Wg00P4S2XfO!#98%LQ1M!uh%V!#6++Q!sd&YO2S2Z!#SR-g00QeS2[fP!#5~%0RF!vK&1dQ1MO3O1S2!~5%@fQQ1Qg005NS2]Q1dg002lS2^!t-&O2Q2YO2O3!t%+2ES2_!sD$Q26g012VS2`g013<O2Q2PeS2aO3!|$$ZQ1OQ2Y!sn&g00ToS2bg00UKS2cfR!u7&deQ2df0Q2TQ2Sf6f0f1O2i261!vS%6S2e!vS$V!v?$6S2ff7Q26Q2`g05?G!wN'O2Q2OeO1S2gQ2Q!uc$ig00;:S2hO1Q1]Q2hO1g00JPS2iQ1@f!#L:$<dS2jQ1@!sB$=BS2kg00=fS2l!s;'>QS2mg00?0S2nQ2ng00?PS2og00@0S2p!yo%Z:S2q!s1%L9S2r!tP$7O2S2sg00@[!s6$MO2S2tO3S2ug00WgS2vQ2sO4g00AeS2wO7g00BEQ!tK&Q2oO2S2xg00Bgf0f2Q26Q1\Q2@!{e&\g00E3f0f2!#3P%dg00E_!t:%f1O3O4S2yi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!wE$:!|r$!yS%Qf0!u9$f0!x~$12:f0fXO1i2;7__arith!sh$;i2<6__sat8!s6$<i2=!s6%7!s6$=i2>2z!sR%>!t',T!t'%TO3ei2?2H1!sG$?i2@2H0!s2$@i2A1H!s1$Ai2B!sz%6!s6$B!t$%!t>'C2z5!s2$Ci2D2H!s2%D!t:,L!t:%LO3!s:,M!s:%MO3g08WCS2zQ1?Q12p-0i2E1K!ui$E!sV$?O1S2{g01SUS2|!sJ%!s?$2O1g01U@p-0!s%%g01U^S2}O4S2~O4S3!#[2-TO2S31Q2zQ1;!t:+!t5%!#3q%3!xV%;O1Q2|!sI2Q2{Q30O4S33!sz,O!su%]g01^gS34O1Q1;Q3!#:&&35!sv$]Q34O1O1S36!s~$;Q!t7-33O4S37Q1Dg08X>S3!sW+Q35!sn'9!s^$!s=+Q36Q37O4S3:g08XkS3;Q39Q!s4$YaS3<!sR07Q3<!tC&33!s2$!uO130!s;$!vt%~g09iM!s1$}g09j>O3O4!s$&3Q1DO4!uq&g01ZNS3=!t9'!v0'2O8fTQ3=Q1;fTO2O8S3>Q1XfSQ1Y!#:Z$RfQ!#:w&!#;&$3S3?!sX$?Q3?O2S3@fV!sO%NO2S3A!#;-+QQ1QfNQ1`fM!#9f&3BO2S3CfNO2O1S3DO2!sc&!sQ&MO2S3EO2S3FQ3DO2Q38Q13!vn$0Q11Q!#dH&!wW$0!xh&1Q1!wh%1O1!z$'O4S3GO4S3HQ3;Q13Q3H!vV$!sl13G!s;$!sg+!za$8ZXS3I!sl&O4O3S3JfVQ3AQ3F!yW$1!{{$0i2F5a_off!w`$F!tP,|!sF%!|L%!ta&0!ta%KQ1B!uJ$!sj&!sa%!yO'L!uE'!sA,!s|+3KO4S3MQ3;Q3LQ3M!u/'!sQ-3K!s;$!tJ+0O1Q3I!tJ&!y$%BO4S3NfR!x/$1fRO2S3OfNQ3Eg01Y4S3P!#5&'!}d$Y_S3Q!u<%3EfNf0O6O;Q3D!s%$=Q11!wl$O:O;i2G5lemm!#:8$Gf0g09joS3RfUfTfSfRfQfPfOfNfMf!#=>$hQ2MfMO2fKfJfIQ2JfPQ2LO2S3SQ!#@z'!s9%!#47%2MfP!#@z-LfP!sB-Q2L!#@z$S3TQ3C!s;$NQ2RQ2UQ2WQ2X!#>3%S3U!#>v%P!#>v1!#<e%3VO2S3W!#>v-S3XQ2[!#??&3YQ!#>b'RQ1QQ2]Q1dQ2^!sh&O2Q3V!#>X+S3ZQ2_!sB$Q2aO3S3[Q1GQ3WQ1OQ3V!|&+\Q2bQ2cfS!t4&]eS3^Q3]!#>?%eQ2fQ!#=X%iQ!#=P1<FS3_!z,&!#=I$Q2k!#;r+mQ2n!s%$oQ2p!v8$tg00KRS3`Q2tO4Q2wO7Q2xQ2y!#;P$!#;D$!#;;$!v?'!}S$af!#9f$;!#9E$!#9Q,>Q3ae!#:6$!#:0$!#:'$!#9y4!#9s$!#9m%3SQ!wu83UQ3XQ3YQ3ZQ3[Q3\Q!v&;!#K5$!v04VdS3b!s|$iQ1@f!w$$cf1Q!vE&O4S3dQ!#@m+JnS3e!vO9!vf@!#@[$!#gn%2S3fg00A>S3gQ2s!vv&g00L\S3hQ2n!w]EQ3gg016gS3i!s7$sQ3fO3S3j!ss&O8!wm;!#?z$i2H4__x2!s4$H!v<&2B!#I+&hf1!v%%kO!#sk+12:!s+$Hf0fYf:f=O3!xR<!sn+6fUO2S3lO2!xc~!xc:p-0!xf'!s%%gQ2hg00HOS3mg00I;S3n!#EG$GfS3o!s1%1GS3pQ3pg001fS3qO1!wy%rQ!sS$Q!sN$Q3pQ!sA$2S3s!s9'qO2S3t!#nA$0IdS3u!#ST$2hO1O3S3v!z6'Q!z1%!z#%!z<-4O2S3wf3!z<,O4!}_+!z69g02GMS3x!sB90XNS3y!znZg00WBS3z!#of+O2S3{Q3gQ2q!u6$f!{?&3z!{?+|O3S3}!#31'!t3@sQ2vQ3{!zq'7Q!ty9g00Y2S3~!sB7f6O6S40!t7H!td'!t9%!|vH!u]$2tQ3jO3Q3`Q3|!|nJ!|f%i2I4__x3!s4$Ii2J4__x4!s4$Ji2K4__p!#JB$K!zi3!#:x'3Q1Q!}C&41!#:e&f0f3!#;$%f4!s9'Q41!#Ts&!#a4$MQ3kO2f3!}y7!s+$I!s+$J!s+$K!#a~%QfYQ1`fX!#9S$42O2f\O2f\Q42!~S$;O6!~S=!tF+lO2Q1`fT!#:S%!~YTg009WS43fOO1!#9N&CfO!yy$44Q2JfQQ3BO2!vF,!s6'8!zN$CfQ!#>@,3BfQ!sB-Q3B!#X<+RQ1QfOQ1`fN!t{&O2Q!#>R4!#=i%45!#>R%Q!#>R1!#<{%46O2S47!#>R/48Q2[!#>s&49!#>R+S!#>R/S!#>R&46!#>R,4:Q2_!sB$!#>R$4;Q1GQ47Q1OQ46!#>R&4<!#>R%!w7%S4=eS4>Q4=!#5i6!z%3!#4E4!s+%!#41$f2Q3wO4S4?f1!#4T%3O2S4@!#4HCQ!#4C8!~C:Q!}{C3f!}{$|!#34B!~0Hs!#=$+!#4j&!yq$AO3S4B!~H0!tdG4B!#3a6!uv:!tnGuQ!#=n$3fQ2sO3S4C!#4-1Q!#5e97O6S4D!#4NJ!#4F$!#4>$!#46$i2L4__p!#>V$L!yD6!}#$!#3{'1f2!|v-1Qf0!y4%E!#YE$!sJ%Q4E!|~&2K!#3&&Qf1Q1MO2Q1h!#fD$S4F!#4Z$f6!#4^H!s+$L!#4d']Q1Cf\!x4%GQ1QfZ!t-$O2Q1Of]!s7&`f!#_2$S4HO2S4IO2Q4Hf]f:fZf;O7!#5/;!u-/V!#F`$4J!#@l$VO2S4KO2fY!#6w&fYQ1CfX!tY%LQ4J!#5XWi2M4cstr!s4$MOCO2!s\%O4!s-$!s4&!wm$!#]_%Q2?g00a\S4MO3g09l]!#hY0PQ1XfOQ1YfPQ1B!#hN%2Q1ZfLfK!#hY$O2S4N!sz%i2N1bn0112N01020100f0O1!tK-NQ25!tE$7!tN&!#qN$HQ!#mw$CfJ!#qN$Q29!#oo4Q1j!#s;$MQ1CfL!sP':!#oj/!#o<>Q1j!#q,$NQ1CfM!#ra%4OO!#rI'<Q4O!#o8J!yc$!#o1-Q1jfIQ!#]}$CfK!tn'>O2S4P!#nb$2DQ2Ef0Q4OQ2<!#lz%!s3%O2Q!#lv$!#lH'Q1j!#o~$OQ1CfN!t|'Q!t|,HQ4Q!t|&43fN!#;=-!sU$g02FkS4R!#sC$P!#;U,S!#;M-MQ!s6%!#_x$j!s6&S4TQ4S!}`-4SfM!sM+4TfM!#;W&j!#s#$QQ1CfP!t-%UO2S4VQ1!#N7nQ!#Mk+!#7VI4CO3S4WQ2vQ3f!#Q@A!#59-!#4e&!#c%&0!#LK$0O2O2!#my$!#LF/:fY!|x&!~f8!sl'UQ3lO2f6O3!~7T!s+$M!sq,LQ1hQ4QfL!#>;$Q!#d~1h!we%2S4XO2Q4TO3Q!#e+,!u-$!#cM%Q31Q3>Q3?Q!#_R'Q4VO2S4Y!y{&3B!s7$O1S4Z!#_92hQ4V!#yP$S4[O2S4\Q4Z!#_@'3HQ3JfVQ4YQ4\!#]t-!tO$!#\m-Q1BQ!#\%$OQ4VQ4[Q!#[s/Q!#[n&4[Q4V!#[o%4ZQ4Z!#[o%4Z!#[o$!x+$Gf0Q!#[a94X!|E$LQ4T!#[b'!#D^%44Q4RfNQ!zx%]!|',!s9%!{\'VQ4U!{y/UfN!sC-fN!#[l%4!~j$OQ1QfRQ1CfQ!}s'_!{y345Q48Q49Q4:Q4;Q4<Q!#Bb;Q1!#QM2Q3mQ!#QC&]Y!s-%^B!s-&c!#Mu%Q3sO3Q3tO3S4`Q3uO2S4a!sf2Q3rQ4`O3!sE&b!#Q7+O3!#Co14?!#Q6'4@f4!#Q+M!#CbQ!#AyB!#P`'4AQ3{O3S4c!#PPM!sS+!#DB<!#P0If!#P0TtQ3`Q!#YmK!#BU:!#Oe;1Q1Q!$$[$S4d!#Oe+Q4d!#Of3f!#Oe-!#Ob$!#O^L4GfZO2!#A|'fZ!#OQEMQ4K!#@hU!#5W%!}c-]Q4^Q!|^]!vX-!#9\2!#Y]+4@O4S4e!{>C!zhA|!zh,!#_X&4!#:''!#`HL!#IS%4fQ3|O3!yQV!uh-Of2Q1Q!#~1$O!$&T'hQ41f!x|$!xq;f0f:Q4HfZf>!#E%%!#`U>Q!#Fw$`fU!#Gf%g!#Hw$S4h!xp~!xpf!x`-!#?NE3j!#N6&}Q2sO3!#N32!wgW!#JV$h!wh%!w`&!#?d$!wd%!w^4!w\%:!#e3>!sz$4KQ4hO2Q4g!wI~!wIL!#P95!#:6$4b!s/'a!#:%=!#9|'2!#9|+!#:;'3w!#:;~!#VwH!~T&!#V4$8O2!#:F%i!#W5`4iQ3`!#lq+!tWHs!#VjM4D!tNG4W!sy,!#:_ZB!#V-HQ1Qf2!#Uz$j!#B[-j!$=R$!#VS%0!#V-'f6!#S[%3!$_r$Qf1Q4FO2!#51>!#:|-!s+$!#U|'Q!#U]$hf:fZ!#6,$hQ4I!$[N$f]!#V&$ZQ4GO2!#;N&!#UrR4KO2S4k!}P$!#Ui&4LQ4kO2!}\\!#USG4PQ4MO3Q!#Tn&!#Ti/1!#Ti2O6i2O3Hk!#hZ$Oi2P3Hk!#hu$P!#M4$!$@w'1012!#S3%!sF$Ai2Q3Hk!#[h$Q!sS+1!sS;R3Hk!#i[$R!sS=i2S3Hfk!tk$Si2T2_!yz%T!s+$S!ta=i2U3HK'!s_$U!s+%!$G#3:Q1Xf9Q1Yf:Q1Bf8f7!xj%Z!$g^$!$a%%m>f<f8f4f3f7f6O6O3ei2V2H!{A%Vi2W3Hfw!s3$Wi2X5Hkind!s5$Xi2Y2l!ug%Yi2Z2kk!s2$Zi2[1V!s1$[i2\1!sc%\i2]2w!sH%]i2^2wb!s2$^i2_1M!s1$_i2`1E!s1$`i2a6byteof!s6$ai2b2m!sd%bo").
Qed.

Lemma zf_frame : forall mk byteof E M (wa : saddr) w (V : word) kb kk len,
  zf_kind mk byteof -> flat E wa (Z.of_nat w) ->
  kentry_ok segs E M (mk (SA kb kk) len) ->
  ((estart E wa + Z.of_nat w <= estart E (SA kb kk)) \/ (estart E (SA kb kk) + elenZ E len <= estart E wa))%Z ->
  kentry_ok segs E (wbytes M (adenot E wa) (word_to_le_bytes w V)) (mk (SA kb kk) len).
Proof.
  intros mk byteof E M wa w V kb kk len Hkind Hfw HK Hdis.
  apply (proj1 (Hkind E M _ _)) in HK. destruct HK as [Hfk Hz]. apply (proj2 (Hkind E _ _ _)).
  pose proof (flat_u E _ _ Hfw) as Huw. destruct Hfw as (Hw1 & Hw2 & Hw3 & Hw4).
  split; [exact Hfk|].
  intros i Hi. rewrite wbytes_out; [apply Hz; exact Hi | rewrite length_N_to_le_bytes, Huw; lia |].
  rewrite length_N_to_le_bytes, Huw. destruct Hfk as (?&?&?&?). rewrite u_small by lia. lia.
Qed.

Lemma prune_zf_sound : forall mk byteof E (anybase : word -> option byte) M0 allkn M (wb : expr) (wk : Z) w (V : word)
                              kb kk len apart hints diffbase kept scs hs',
  zf_kind mk byteof ->
  prune_zf mk allkn wb wk w (mk (SA kb kk) len) kb kk len apart hints diffbase = (kept, scs, hs') ->
  know_ok segs E M0 allkn -> (w <= 8)%nat -> flat E (SA wb wk) (Z.of_nat w) ->
  kentry_ok segs E M (mk (SA kb kk) len) ->
  (apart tt = true ->
   ((estart E (SA wb wk) + Z.of_nat w <= estart E (SA kb kk)) \/ (estart E (SA kb kk) + elenZ E len <= estart E (SA wb wk)))%Z) ->
  (diffbase tt = (kept, scs, hs') -> scs_denot segs anybase E scs ->
   Forall (kentry_ok segs E (wbytes M (adenot E (SA wb wk)) (word_to_le_bytes w V))) kept) ->
  scs_denot segs anybase E scs ->
  Forall (kentry_ok segs E (wbytes M (adenot E (SA wb wk)) (word_to_le_bytes w V))) kept.
Proof.
  intros mk byteof E anyb M0 allkn M wb wk w V kb kk len apart hints diffbase kept scs hs'
         Hkind Hp Hall Hw8 Hfw HK Hapart Hdb Hscs.
  unfold prune_zf in Hp.
  destruct (expr_eqb kb wb) eqn:Heqb.
  - apply expr_eqb_eq in Heqb. subst kb.
    destruct len as [l0| | | | | | |];
      [ injection Hp as <- <- <-; eapply ktrim_sound; [exact Hkind | exact Hfw | exact HK] | .. ];
      (destruct (Z.leb (wk + Z.of_nat w) kk) eqn:Hle; injection Hp as <- <- <-;
       [ apply Z.leb_le in Hle; apply Forall_one;
         eapply zf_frame; [exact Hkind | exact Hfw | exact HK |];
         unfold estart; cbn [a_base a_off]; lia
       | eapply (kcut_store mk byteof E M0 M allkn (SA wb wk)); [exact Hkind | exact Hall | exact Hw8 | exact Hfw | exact HK] ]).
  - destruct (apart tt) eqn:Hap.
    + injection Hp as <- <- <-. apply Forall_one.
      eapply zf_frame; [exact Hkind | exact Hfw | exact HK | exact (Hapart eq_refl)].
    + destruct (kcut mk allkn wb wk (elen w) kb kk len) as [|c1 cut] eqn:Hcut.
      * exact (Hdb Hp Hscs).
      * injection Hp as <- <- <-. rewrite <- Hcut.
        eapply (kcut_store mk byteof E M0 M allkn (SA wb wk)); [exact Hkind | exact Hall | exact Hw8 | exact Hfw | exact HK].
Qed.

Lemma word_slice_bytes : forall w' d n (V : word), (d + n <= w')%nat -> (w' <= 8)%nat ->
  word_to_le_bytes n (ext_val false d n V) = firstn n (skipn d (word_to_le_bytes w' V)).
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#%Ekp%1p%2p%3p%4p%5p'2g0000S10Q!s%$g01@lS11g00_dS12g004DS13Q!s%1g004iS14O1O1S15O1S16O1!s4%7O1S18O1g000mS19g09nXS1:f2f1O2f3O2Q19f4g001GS1;Q!s%7g001fS1<!sx%=O1S1>O1S1?O1S1@!s<%AO1S1BO2g00b<S1Cg00;fS1DQ11Q12Q!t_%S1EO1S1Fg09noS1Gg09olf5f4O2S1Hg002lS1Ig00d>S1JQ18f2O2S1Kg003IS1Lg003fS1M!um$!ue&Ng005NS1OQ1M!t5$S1Pg005kS1Qf4O1O2S1RO2S1SO2S1TO2S1UQ1Fg00DYS1V!s1$9b^S1Wf4g01]KS1Xg00a\S1Yf5f4f3O!tm$Zg0:0CS1[Q1Ef4f0O3O3i201lpB0120Q1CQ1FQ1Gf3Q!t4%\!s6$V!s+$Zf0O3!sO%g002ES1]Q1TQ1LQ1NQ1OQ1PQ1Qf3!t|%^O2S1_g006KS1`!sH$^g0073S1aQ19f5Q!w/&7ZS1bQ1Qf5O1Q1PO2S1cg0086S1d!yT$00OS1eQ19Q1QQ1bg008[S1ff5!s[&g009=S1gQ1e!s8&O2S1hQ1B!t`$!s>%!s~$iO<f0O4S1jQ1cQ!tV$Q1:!x%'kf6O2!t/%R_S1l!tb+!wH+mQ1Qf6!s2%nQ!tm$Q!th-Q1fQ1kQ1mg00mcS1oQ!{i'!sL$eQ1eg0:0bS1p!sW$!s%%lg0:1BS1q!uG+Q1hf4!tE&!u6'!tR+rOBf6!tV&!sC,!tc&sO<f2O4S1tQ1ng009WS1uf7O1!uM%:<S1vQ1Qf7!sU%wQ1u!sn%bQ!s?%!sn&xQ1uf8!s?/8!s?%yg00:ZS1zg00;:S1{O1Q1DQ1{!wM$<FS1|Q1e!s3%dS1}!s3'=BS1~g00=fS20!s;'>QS21g00?0S22Q22g00?PS23g00@0S24!vN$0@[S25!u]$vO2S26g00A>S27Q!s<&NO2S28O4g00AeS29O7g00BEQ!t6&Q23O2S2:g00Bgf0f2Q1gg00CYS2;g00D9S2<O2Q1VQ!s6$E3f0f2O2Q2<O3dg00E_!tJ%f1O3O4S2=i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3g00F>S2>!vf$!tz$?f0i247__arith!sL$4S2@i255cstr1!s8$5i26!s5$0!s5$6i274cstr!s4$7i284Hdn!sB%8i293Hw!s3%9Q!{C&tQ1nQ!xk'!xW,!xH,y!v}%FZS2AQ1{g00G:S2Bg00GfS2C!ul$<O2S2Dg00HOS2Eg00I;S2FQ1eQ2DQ!sJ&=O2S2GO3g00IdS2HO2O2Q1z!y&$O3!y4-JPS2IQ1ef1O2Q!y1,JnS2J!wt,1Q!xz$Q23Q1~!s=8!y/$Q!xw$KRS2Kg00L9S2L!t\$4O2S2MO4Q29O7S2Ng00L\S2OQ22O1!sxCQ!ss$M>S2P!s7$5!#3A'2QQ2MO3S2R!t%+SO8Q2:Q2=!xw%!xk%!xb%i2:4__x1pB012:!sk$bQ1vf0O2!|`'OQ1Pf1O2O2pB1000pB112:f0Q1Qf9O1f!s?$2124!x|%!xs%!xk%!xc%!x\%O4!w?$MaS2T!t%%g00N<S2UQ1TQ1_O2S2VO2Q2>Q2V!s6$O2g00N\Q1NQ1RQ1MQ17O1S2W!#5e$f6Q1B!tt&!#3i%!uu$X!#5D7!#47,s!#6m&iO<f1O4S2YQ2X!#6b+6f5O2S2Zf7!t+&l!sa+!#7Y&2[!#4I+2\!#6]82ZQ2[Q!#6X6Q!#6S0Q1q!tl/!#6Z-OBf7!t8&!#6?+!tE&]O<f!~E$^Q2\!|9/!|W/9!#5o-9!s_%_g00OCS2`Q!#>1$8O2S2a!#;b2:O!xa$O2S2b!si&2a!y',!sS1;!t$%cO2S2d!sK,I!t0&:O2!sX3<!sX%eO2S2f!yr0000S2gQ!#<w$!sy%hQ2?!tR'e!y9%!tR5=!sx%iO2S2j!sv3k!ta'NO2S2lg00PeS2mg00QAS2n!so0>!so%of1O3pB0000i2;2Ha!|1$;S2pQ2lQ2m!v$02oO2S2q!|10;S2rg00P4S2s!v&,;O2Q2jO2S2tQ2fO2S2u!uQ'tO2S2v!s4'j!vf+2U!se,=!vi5?!t~%wO2S2xO2Q2q!vn5y!vn'!v=$z!vn-o!vn+2x!s\3{!u`&!v?2@!t?%|!v?,!v9'}!v97|O2S2~O2S30!v<031g00QeS32!uR&>O2S33Q!sR%4g00RFS35Q1VQ1eQ2~Q1vO3O1!s6&!sY%?O2S36!|S$O!v63A!tu$37O2S38Q1IQ36Q38O2O2Q2U!s3,O3!ue&39Q1]!s>'S3:!v5&38O2Q!#4a&!wR$!tH$@O2S3;!tB3B!|D%S3<O2S3=!vz%3=Q3<!wZ,S3>g00S<S3?Q3;!sA$S3@!sO$<Q1v!t<%2>!t%3C!uE%AO2S3B!tV,!s6$CQ3BO2S3D!yJ%3D!sn$!t?,Eg00ScS3FQ!sQ+G!vf&3B!vv$S3H!vw'!z%'!sM$I!tU3D!uX'JO2S3K!sc$!t5'Lg00TIS3MQ3IQ!sG%N!t5'J!sP$!x;'!u4'CO2S3!x$4E!t2'PO2S3QQ3O!t2,Rg00ToS3Sg00UKS3TQ3OQ!sO%UeS3VQ3UQ32!u<,DO2S3W!t03F!t0'XO2!sd&YQ!z&+3P!z&2!ss'EO2S3Z!ss3G!ss'[O2S3\!zL&3X!z2$\Q3X!z2+!s3'!uE,]!z2$!s>%S3^!z2'X!z23!tP'FO2S3_!tP3H!tP'`O2S3aQ!tX%b!z=&b!s6$!x|,cQ3?Q!sL+d!sJ$[!z8/3`!tB0G!#3z4I!t?'eO2S3fQ!tG%g!z=&g!z=2hQ3FQ!sL+i!w+'`!z8&j!w,-!tB'H!tB5J!tB'kO2S3lQ!tJ%m!z@0nQ3MQ!sB+o!t8'e!z;3!t5'I!t55K!|v%pO2S3qO2S3rQ!t@%sQ3r!t8,tQ3SQ3TQ!sE+ueS3vQ3uf0Q2mQ2lf>f0f1O2i2<1!#92$<S3wQ2l!#<18M!tE%xO2S3y!vY$!sW$zf?Q1gg012Vg05?G!#:c&O2Q2?eS3{O1S3|!sy&3x!#;c:N!vZ'}!w\,~f3!tx&D!tx%!ts&40!ts<Q!ts$4!s'$2!ts+43fEQ!tX$44!s^&41!tX;R!tX&45!tX+46Q2@i2=7__sat13pB212=i2>!s7&!#E5$>i2?2z!#KK$?i2@!sC&!#Jj$@i2A6!s7$9!s6$A!sM%Q2?ei2B3H!sM&Bi2C2H!sI%Ci2D2H!#Es$Di2E2H!#F,$Ei2F2H!#F?$Fi2G2H!#FQ$Gi2H2H!#Fc$Hi2I2H!tw%Ii2J2H!tr%Ji2K2H!#H/$Ki2L2H!tF%Li2M1H!s1$M!tn-@i2N!u=&!sZ%N!s+$>!s+$=i2O!sC&!tC%O!s+$!#H-;Q!#FE$!#D=C2_Q2bQ2gQ2hQ2kQ2pQ2rQ2uQ2yQ2zQ2{Q2}Q31Q34Q39Q3:Q3>Q3@Q3EQ3GQ3LQ3NQ3RQ!#6f%YQ3]Q3^Q3cQ3dQ3hQ3iQ3nQ3oQ3tQ!{t-3wQ3zQ3|Q!z3'40Q43Q44Q46p-0p-!#GC-!s%72AQ1{Q2BQ2DQ2EQ!#O?+!s/%!#OE$@O2!s71?O2S47!s4'>O2S48O3O3O3Q!#Oc$S49!t%&!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/T!#X]'!s$~!s$v!#Z[,VdS4:Q1eQ!s+/!#Zm$8O2f4Q!#a/%O4f2!sD0:O2f6!sD,O4f1!sj69O2f5!sj-3!s>&7O2S4;O4O4!#[x&Q!#[s9!#\2WL!#^B$WBS4<!#kR$2S4=g00WgS4>Q26!#[4&4?Q!#\2H!#\t$3!ss+@Q4>!s<'6O2S4A!sy&O8!sx+!uHQ!tYT4<!#n$,4B!tf%CQ!uV1D!t^\!#_:C7Q4=!t6+E!t4'g00XNS4F!szYKQ4@!sz+Gg00Y2S4H!s[7f<O6!w4]g00YVS4I!wP:O6!wRI4AQ4>g00Z:S4J!u:$P!s=$=Q4CO3Q4@O3!y,c!xzF4<Q!{M'!xr$K!xr2L!yoO4<Q1!#`F$4M!{J-3!t11N!uM+S4O!{W[L!w'N!uF,O8S4P!{:~K!vV+Q!t4+!{5^!#i&&!uZBM!tJ0!u\%R!vw[!{=:L!{=LNQ4>Q!{80KQ4AO3Q4M!{8-S4S!tpZ2!s_,4E!#4P|KQ28!x<+T!{lJ!w}%!xt,UO8S4V!tq~!#nR$Q!}6'BO2S4W!w,+!vG,Q!vG~Q!~0+!t1C4U!vfP!#;]+O8S4X!t+C!syGW!txJ!{IA!{C$4WQ2MO3!wM$!#5>$5O2S4Y!t0hY!s}$Q!vvK!#3i8!#;C9=O6!tLB@!#=7/!tN-!w%AR!u'$5!s2$WO2!x+-!s$?!#v/:!#v#$i2P4__x!#Y%$Pi2Q4__x!sB%Qi2R4__x4!s4$Ri2S4__x5!s4$Si2T4__x6!s4$Ti2U4__x7!s4$Ui2V4__x8!s4$Vi2W4__x9!s4$Wi2X5__x1!#k0$Xi2Y4__p!#w\$Yi2Z4__p!t[%Z!#SVG1VQ1ef2!#_g$4Z!s6'f8!#]w&!s8&3!#^w,f;!sU&[!sI&2>Q1vf4!#c1,f4O2f=!#Zw&!s]&5!s]$g00[AS4\!sA0;!#dZ$f6f=O2f5!#dG+!sF&:!t@&]!s6&=f:!sH+4[!s;'!sK&^!te0<!te/?O2Q2>f?f=!#bu+Q4^Q!t]2=!t]&>f?O2f@!t]/!#^L$OQ1Pf!#mY%!t4$;!st+!#^q&f@O2S4_!s^6>!s^-A!tT,_!s^&!#zj&vfD!#q>0!sI'lfA!vE$@!sO$fAQ1P!uZ$fJQ2>f@fA!t-$1b!t=&@O2!{V$!sq/!s+z12:!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Zf0!#ie5QO2S4`!#az2S!#az&aO2S4bQ45O2S4c!v|%4c!s6$Q1IQ!sA&Q2UQ4`Q4aO2!s9$aQ4`!sm&Q1QfTO1Q45Q4c!#b}%f8f9f;f<f>f?fAfBf4f2f1fHfIfLfMfNOL!~h$!#_{$=!#`@,?!s+$@!s+$!#b_&1bQ3p!wN$e!s8$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#a_$I!s+$J!s+$K!s+$!tF%!#aw/!s+$!#al/!s+$!#aaAO5!w1$S!vv&2WO2S4dO2Q1CQ1!#j?04!#j?46O!#~X&4e!sB35!sB,f!#3n&FQ1Gf6!$,$$Gf6!t&,5!t&57!sf'O2O3i2[1zpB012[g0:1ef5Q4eO!#x|%g00dhQ18Q4fO2O2g06NBQ4f!$+J%7!$+J-7O!$+J%4g!$+J8!$&B'2]!$+J-2O4Q4g!$+G+7f6O2S4hf8O!$+G,!t+$!$9E&4iQ!$98'4j!$+G84hQ4i!$+GJ!ti-!$+S-OBf8!t8&!$+G+!tE$O<f4O4Q4j!#fn,!#g4/:O!$+A,:O1O2Q!$+9'9O2S4kQ!$'J,4k!s1+2fO2Q2v!~Z/!$#<&eO2!$#9,i!#lj'!$%H/!#5|%!$#6'2w!$##2!#~|/!$#u/12;!t:'W!t:0W!t:+4d!#mg+l!t=7W!t=@4dO2S4m!t@0!$'>$!$#y&4n!tb$!sV'nO2Q3!#4b0!#}d%!$#?%!vG7|!u3/37!u3+3<!vG>3A!u0@3B!vG232!#}}&Q35Q3HO!#zf&3I!#z:&JQ3K!#5o$!#}@%!#;2-]!s;'!tk'!s1$!#z+&3Q!s?%3QQ3P!#<=,3?!#|x&!sD$P!#yG/X!t9$W!#{,$4o!vd%4o!#xv/Q3F!sI'!t~'X!#w^-3\!#x9,Q3MQ3ZQ3[!sS,[!#x313_Q3`O2Q3_!s[,!#wY$!s?%S4peQ4p!vM$!#z:$!vM$j!vM,l!vM'eQ3m!vM&!#yR$!vM2!s;%!vM'e!vM0s!v/&sQ3k!vM2!#y1$!sD$k!vM0q!#7&/J!#5~4L!#;H&qO2S4rQ3!s-$s!vv&s!vv4!sI&!uO'q!vI/!#|e-KO2Q3yO2S4tQ4!sW$!w80!s<+!s_$4q!#|E:LO2Q3}O2S4u!su$Q4u!wJ2!s?&S4veQ4v!#s+'!#yo:P!#6P$wO!#yl'Q!#{<'4w!~b,!uk+!#sm'2lQ!~4$12<Q44Q4lf6!#{<%I!#{<-!tH<W!tH%x!tH,fJQ3{!#6C'4!#|b;X!wj'y!}V+!#Hf:!#kD$!#u/+!#t_$;Q1!$;,$4z!s?&48Q2DO!#tn&S4{!#k~&{!si=!s%5BO1S4|O1S4}O1S4~O1O1S50O1S5!#^J$5!#vF04}O2!tF053!t=&!s/>!tX251O!s{2|O2S54!s~15!sl'!s/=!uj5!tJ5!sJG!s/6!tLj!t^H!t:F!t$Y!w>'g00[^S56!w8$!w>$5!x3%S57!sH+\GS58!wZ-~O2S59!sM$!#|R+!sH$g00]!z{%MQ!$]f3!s%~!s%f7!$_A$!s$~!s$92Q59O3O3S5:!{I%!w;&]YS5;!s1%^B!s-&c!#q<&5<!s\$Q!sH$Q5<!~#'AO2O3S5=!|;->!x{'>!yGN!z7G!}q30!}q+4z!yY&?!tT+@!s[3!z1%!y{'!yT%!y]$!uM$!v%-Q54!s/'=Q47!#wn%!s|%A!uIO!sS+@!u[N!t$H!w%4!|~5!s/~!s/~!s/Q!#~R~!#~R}!s$7!#~f&Q!#~a:5O2f7!#~a54;f3!#~ZC6!sc27!s>&4O2S5B!#~Zz!#}P%!#ut'5C!#dHIMQ4>Q!#}}d!t>-!#}3~7!#|7+!t>,!#h1O9!#h1B2M!t50S5D!$%4^!#tb85C!#|yO!#tb0@!#|t$2M!#|tM!#zlD!#ysD!#w_D!#v7[!#tt,4G!uDF!#tfC!#qIa4@!$dJ$_A!w>$8Q18O3S5E!#o[`2NQ5D!zwE2N!z_G!t[+!#o,>!#o#@!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!#mt$!#mc<VQ1ef1!#kD$5F!s6'f5!#ki+!#mo&8!sK&G!#X+&>Q1vf3O2Q2Tf:Q2>f3f4!#Qh,!s\%4!#Pm$!#kk18!#kk%5f:O2!s\$!#mJ07!#QK,f:f7!sE+5GQ4]!tO09!#TW,f<O2S5HQ2>f<f:!tZ-4]!tP3:!tP&;f<!#oU$!t1+!#ls':!se+!s9+=O2S5I!tZ'H!s<&>O2Q!#mD&!t3'bf<Q4d!tj%!t`'=O2!s7&IQ2>f=!sG$!#[z0!s+h!#l9NY!#ky7WO2S5J!#Rk2Y!#Rk%5KO2S5LQ4yO2S5MO2Q1IQ!s6&Q2UQ5JQ5KO2Q5LQ5KQ5JQ4yQ5M!#kU/DfEf8f2fMfSfTO!#j]$4i2\!$L[%!#il$\!#i~,?!#j8,!#kp<!$X}7M!#Yq4O!#hq&!#X0$5N!#UV$5N!wY&!#lV~!#lV8\i2]!us&!#l[$]!s+$!#lm<2O6i2^3Hl!tz%^i2_2Hb!s2$_!{J$FQ1Wf3Q1XQ1Yf4f3f2O4O2S5OQ1\O3eQ!%&3$3Q1UO3g0:3DQ1Hf3Q1Tg00k9S5PQ19f3Q1H!#kJ'3O1g02;ZS5Q!$qp$iBS5RQ!%#^1O2S5SO2!#kl83!sn&!#ig+3O1O2Q1HQ5SQ!%#i953!#jp,!s=$!tO$Q5Rf1f0O2O2i2`1mpB012`i2a1n!s1$ag0:5S!%$59rOBO<!$ysLg02Fk!tB%!#k9%Q!$p['5TO2g02FQS5U!$f5&vQ5T!#_J'!t|&TO2S5VQ5TO3!#4b'5T!#aj$!sO&VQ1vO3!zW$!uY'Q!$pi$Q!$qE+Q1e!#7v2!#I\$!#N}'48!#NS&!#Q8'GO3Q5?O3S5W!#N_%!s[,5W!s7%!#JA,!#H175Bf2!#G?,1!#G?%3O2S5X!#G=Cg02GM!#<]N!#D/96!$,:E4>g016!yy$4=Q4YO3S5Y!$,J+!$;>V5!$/^$!#Ho&Q5C!$-=/!#@4W!$1c$Y!$1c'!$/>'!#E2H2M!$E005Z!#>r[!#>`3!{1$f4!#>_'5Rf2!xX%[!z}/!$gY%5FO!$$F&lf4!%:C+b!s['\!#:AKYf!#=p%!{b&=!{b%<!{b'!s1$!s?&f1!|+&f2f6O!#5v$4i2b2z!$`m$!#5e$C!#6HA4O4O6g0:6:S5]Q1Ef4Q1Gf5Q1KO2O3g0:6Xf5f4Q1KQ!#5k$4!#{<$b!#3S'!#{z%!#5I8!#3z,!$}m/<!%-yOQ!~G82GQ!#Ze'!%-C4!#R5/2O2f1Q!}^F!$:KG=!$:Kl2MQ4=!{f&!#P&3!{9S!{&-bQ1vf!zT,1f3O2!s6$!zKC!%-T'!#6y0f2f4O!y\%4!yhG!#<s%5O!#<X'!yt+Wf5f2O2!#Wt$ei2c3Hw!$8A$ci2d3Hd!#:_$di2e1V!s1$e!#:p$i2f1d!s1$fi2g2w'!s2$go").
Qed.

Lemma kword_cut_sound : forall E M (wb : expr) (wk : Z) w (V : word) kk w' v,
  flat E (SA wb wk) (Z.of_nat w) ->
  kentry_ok segs E M (KWord (SA wb kk) w' v) ->
  (Z.leb (kk + Z.of_nat w') wk || Z.leb (wk + Z.of_nat w) kk)%bool = false ->
  Forall (kentry_ok segs E (wbytes M (adenot E (SA wb wk)) (word_to_le_bytes w V))) (kword_cut wb kk w' v wk w).
Proof.
  intros E M wb wk w V kk w' v Hfw HK Hov. unfold kword_cut.
  destruct v as [z| | | | | | |]; try constructor.
  apply orb_false_elim in Hov as [Hov1 Hov2]. apply Z.leb_gt in Hov1. apply Z.leb_gt in Hov2.
  cbn [kentry_ok] in HK. destruct HK as (Hkw8 & Hfk & Hrd).
  pose proof (flat_u E _ _ Hfw) as Huw. pose proof (flat_u E _ _ Hfk) as Huk.
  assert (Hfw' := Hfw). destruct Hfw' as (Hw1 & Hw2 & Hw3 & Hw4).
  assert (Hfk' := Hfk). destruct Hfk' as (Hk1 & Hk2 & Hk3 & Hk4).
  unfold estart in Hw1, Hw2, Hw4, Hk1, Hk2, Hk4, Huw, Huk; cbn [a_base a_off] in Hw1, Hw2, Hw4, Hk1, Hk2, Hk4, Huw, Huk.

  assert (PIECE : forall d n, (0 <= d)%Z -> (1 <= n)%nat -> (Z.to_nat d + n <= w')%nat ->
            ((kk + d + Z.of_nat n <= wk)%Z \/ (wk + Z.of_nat w <= kk + d)%Z) ->
            kentry_ok segs E (wbytes M (adenot E (SA wb wk)) (word_to_le_bytes w V))
                      (KWord (SA wb (kk + d)) n (mkExt false (Z.to_nat d) n (ELit z)))).
  { intros d n Hd Hn1 Hdn Hdis. cbn [kentry_ok]. split; [lia|].
    assert (Hfp : flat E (SA wb (kk + d)) (Z.of_nat n)) by (unfold flat, estart; cbn [a_base a_off]; lia).
    split; [exact Hfp|].
    pose proof (flat_u E _ _ Hfp) as Hup. unfold estart in Hup; cbn [a_base a_off] in Hup.
    rewrite rdn_wbytes_out; [ | rewrite length_N_to_le_bytes, Huw, Hup; lia | rewrite Hup; lia
                            | rewrite length_N_to_le_bytes, Huw; lia ].
    rewrite (adenot_shift E (SA wb kk) (SA wb (kk + d)) _ _ d Hfk Hfp) by (unfold estart; cbn [a_base a_off]; lia).
    rewrite (rdn_slice segs M w' _ _ (Z.to_nat d) n Hrd) by lia.
    rewrite mkExt_denot by lia. cbn [edenot].
    rewrite (word_slice_bytes w' (Z.to_nat d) n) by lia. reflexivity. }
  apply Forall_app_intro.
  - destruct (Z.ltb 0 (wk - kk)) eqn:Hlt; [|constructor]. apply Z.ltb_lt in Hlt. apply Forall_one.
    replace kk with (kk + 0)%Z at 1 by lia. change 0%nat with (Z.to_nat 0).
    apply PIECE; lia.
  - destruct (Z.ltb (wk + Z.of_nat w - kk) (Z.of_nat w')) eqn:Hlt; [|constructor]. apply Z.ltb_lt in Hlt. apply Forall_one.
    apply PIECE; lia.
Qed.

Lemma prune1_sound : forall E (anybase : word -> option byte) M0 allkn M wa w wv K hints kept scs hs',
  let V := edenot E wv in
  prune1 allkn wa w wv K hints = (kept, scs, hs') ->
  know_ok segs E M0 allkn ->
  (w <= 8)%nat ->
  flat E wa (Z.of_nat w) ->
  kentry_ok segs E M K ->
  match K with KWord _ w' _ => (w' <= 8)%nat | _ => True end ->
  scs_denot segs anybase E scs ->
  Forall (kentry_ok segs E (wbytes M (adenot E wa) (word_to_le_bytes w V))) kept.
Proof.
  intros E anyb M0 allkn M wa w wv K hints kept scs hs' V Hp Hall Hw8 Hfw HK Hkw Hscs.
  pose proof (flat_u E _ _ Hfw) as Huw.
  assert (Hfw' := Hfw). destruct Hfw' as (Hw1 & Hw2 & Hw3 & Hw4).
  unfold prune1 in Hp.
  assert (Hdiff : forall ka kl,
    (let apart := ranges_apart_x allkn (a_base wa) (a_off wa) (elen w) (a_base ka) (a_off ka) kl in
     if apart then ([K], [], hints) else
     match hints with
     | true :: hs => ([K], [SCDisj wa (elen w) ka kl], hs)
     | false :: hs => ([], [], hs)
     | [] => ([], [], [])
     end) = (kept, scs, hs') ->
    match K with
    | KWord a w' _ => ka = a /\ kl = elen w' /\ (w' <= 8)%nat
    | KZero a n => ka = a /\ kl = n
    | KBlob a n _ => ka = a /\ kl = n
    | KImg lo hi => ka = SA (ELit 0) lo /\ kl = ELit (hi - lo) /\ (hi - lo < 2 ^ 64)%Z
    | KAlign _ _ => True
    | KRange _ _ _ => True
    | KWr _ _ => True
    | KDisj _ _ _ _ => True
    | KFill a n _ => ka = a /\ kl = n
    | KUnk a n => ka = a /\ kl = n
    end ->
    Forall (kentry_ok segs E (wbytes M (adenot E wa) (word_to_le_bytes w V))) kept).
  { intros ka kl Hm Hshape. cbv zeta in Hm.
    assert (Hkl : ranges_apart_x allkn (a_base wa) (a_off wa) (elen w) (a_base ka) (a_off ka) kl = true ->
              Forall (kentry_ok segs E (wbytes M (adenot E wa) (word_to_le_bytes w V))) [K]).
    { intros Hap. apply Forall_one.
      pose proof (ranges_apart_x_sound segs E M0 allkn _ _ _ _ _ _ Hall Hap) as Hdis.
      rewrite elenZ_elen in Hdis by exact Hw8.
      eapply kentry_ok_frame; eauto;
      destruct wa, ka; cbn [a_base a_off] in *; exact Hdis. }
    destruct (ranges_apart_x allkn (a_base wa) (a_off wa) (elen w) (a_base ka) (a_off ka) kl) eqn:Hap;
      [ injection Hm as <- <- <-; apply (Hkl eq_refl) | ].
    destruct hints as [|[|] hs]; try (injection Hm as <- <- <-);
      [ constructor | | constructor ];
      (apply scs_denot_cons in Hscs as [Hd _]; cbn [sc_denot] in Hd;
       destruct Hd as (_ & _ & Hd); rewrite elenZ_elen in Hd by exact Hw8;
       constructor; [ eapply kentry_ok_frame; eauto | constructor ]). }

  assert (Hzf : forall mk byteof kb kk len,
    zf_kind mk byteof ->
    kentry_ok segs E M (mk (SA kb kk) len) ->
    match K with
    | KWord a w' _ => SA kb kk = a /\ len = elen w' /\ (w' <= 8)%nat
    | KZero a n => SA kb kk = a /\ len = n
    | KBlob a n _ => SA kb kk = a /\ len = n
    | KImg lo hi => SA kb kk = SA (ELit 0) lo /\ len = ELit (hi - lo) /\ (hi - lo < 2 ^ 64)%Z
    | KAlign _ _ => True
    | KRange _ _ _ => True
    | KWr _ _ => True
    | KDisj _ _ _ _ => True
    | KFill a n _ => SA kb kk = a /\ len = n
    | KUnk a n => SA kb kk = a /\ len = n
    end ->
    prune_zf mk allkn (a_base wa) (a_off wa) w (mk (SA kb kk) len) kb kk len
             (fun _ => ranges_apart_x allkn (a_base wa) (a_off wa) (elen w) kb kk len) hints
             (fun _ => let apart := ranges_apart_x allkn (a_base wa) (a_off wa) (elen w) (a_base (SA kb kk)) (a_off (SA kb kk)) len in
                       if apart then ([K], [], hints) else
                       match hints with
                       | true :: hs => ([K], [SCDisj wa (elen w) (SA kb kk) len], hs)
                       | false :: hs => ([], [], hs)
                       | [] => ([], [], [])
                       end) = (kept, scs, hs') ->
    Forall (kentry_ok segs E (wbytes M (adenot E wa) (word_to_le_bytes w V))) kept).
  { intros mk byteof kb kk len Hkind HKm Hshape Hpz.
    destruct wa as [wb wk]. cbn [a_base a_off] in Hpz.
    eapply (prune_zf_sound mk byteof E anyb M0 allkn M wb wk w V kb kk len); try eassumption.
    - intros Hap. pose proof (ranges_apart_x_sound segs E M0 allkn _ _ _ _ _ _ Hall Hap) as Hdis.
      rewrite elenZ_elen in Hdis by exact Hw8. exact Hdis.
    - intros Hm _. eapply (Hdiff (SA kb kk) len); [exact Hm | exact Hshape]. }
  destruct K as [[kb kk] w' v|[kb kk] n|[kb kk] n bk|lo hi|ae am|re rlo rhi|wa0 wn0|da1 dn1 da2 dn2|[kb kk] n fc|[kb kk] n].
  10: {   eapply (Hzf KUnk _ kb kk n zf_kind_unk); [exact HK | cbn; auto | exact Hp]. }
  5: { injection Hp as <- <- <-. apply Forall_one. exact HK. }
  5: { injection Hp as <- <- <-. apply Forall_one. exact HK. }
  5: { injection Hp as <- <- <-. apply Forall_one. cbn [kentry_ok] in HK |- *.
       destruct HK as [Hf0 Hs0]. split; [exact Hf0|]. intros d m Hd Hm.
       eapply store_ok_mono; [apply wbytes_grows | apply Hs0; assumption]. }
  5: { injection Hp as <- <- <-. apply Forall_one. exact HK. }
  5: {   eapply (Hzf (fun a n0 => KFill a n0 fc) _ kb kk n (zf_kind_fill fc)); [exact HK | cbn; auto | exact Hp]. }
  2: {   eapply (Hzf KZero _ kb kk n zf_kind_zero); [exact HK | cbn; auto | exact Hp]. }
  -
    destruct (expr_eqb kb (a_base wa)) eqn:Heqb.
    2: { destruct (ranges_apart_x allkn (a_base wa) (a_off wa) (elen w) kb kk (elen w')) eqn:Hapx.
         { injection Hp as <- <- <-. apply Forall_one.
           pose proof (ranges_apart_x_sound segs E M0 allkn _ _ _ _ _ _ Hall Hapx) as Hdis.
           rewrite elenZ_elen in Hdis by exact Hw8.
           eapply (kentry_ok_frame E M wa w V _ (SA kb kk) (elen w') Hfw HK); [cbn; auto|].
           destruct wa; cbn [a_base a_off] in *; exact Hdis. }
         destruct (Nat.eqb w 1 && Nat.eqb w' 1 && expr_eqb wv v)%bool eqn:Hb;
           [|eapply Hdiff; [exact Hp | cbn; auto]].

         injection Hp as <- <- <-. apply Forall_one.
         apply andb_prop in Hb as [Hb Hv]. apply andb_prop in Hb as [Hq1 Hq1'].
         apply Nat.eqb_eq in Hq1. apply Nat.eqb_eq in Hq1'. apply expr_eqb_eq in Hv. subst w w' wv.
         cbn [kentry_ok] in HK |- *. destruct HK as (Hle & Hfk & Hrd). split; [exact Hle|]. split; [exact Hfk|].
         subst V.
         destruct (Z.eq_dec (bv_unsigned (adenot E (SA kb kk))) (bv_unsigned (adenot E wa))) as [Heq|Hne].
         + assert (adenot E (SA kb kk) = adenot E wa) as Ea by (apply bv_eq; exact Heq).
           rewrite Ea. apply (rdn_wbytes_hit segs (word_to_le_bytes 1 (edenot E v)) M (adenot E wa)).
           rewrite length_N_to_le_bytes, Huw. lia.
         + rewrite rdn_wbytes_out; [exact Hrd | | |];
             rewrite ?length_N_to_le_bytes, ?Huw; try lia.
           all: pose proof (flat_u E _ _ Hfk) as Hku; rewrite ?Hku in *; destruct Hfk as (?&?&?&?); lia. }
    apply expr_eqb_eq in Heqb.
    destruct (Z.leb (kk + Z.of_nat w') (a_off wa) || Z.leb (a_off wa + Z.of_nat w) kk)%bool eqn:Hd;
      injection Hp as <- <- <-.
    + apply Forall_one.
      eapply (kentry_ok_frame E M wa w V _ (SA kb kk) (elen w') Hfw HK); [cbn; auto|].
      rewrite elenZ_elen by exact Hkw. unfold estart. cbn [a_base a_off]. subst kb.
      destruct wa as [wb wk]; cbn [a_base a_off] in *.
      apply orb_prop in Hd as [Hd|Hd]; apply Z.leb_le in Hd; lia.
    +
      subst kb. destruct wa as [wb wk]; cbn [a_base a_off] in *.
      eapply kword_cut_sound; [exact Hfw | exact HK | exact Hd].
  -
    destruct (expr_eqb kb (a_base wa)) eqn:Heqb; [|eapply Hdiff; [exact Hp | cbn; auto]].
    apply expr_eqb_eq in Heqb.
    destruct wa as [wb wk]; cbn [a_base a_off] in *. subst kb.
    destruct n as [l0| | | | | | |];
      [ destruct (Z.leb (kk + l0 mod 2 ^ 64) wk || Z.leb (wk + Z.of_nat w) kk)%bool eqn:Hd;
          injection Hp as <- <- <-; [|constructor];
        apply Forall_one;
        eapply (kentry_ok_frame E M (SA wb wk) w V _ (SA wb kk) (ELit l0) Hfw HK); [cbn; auto|];
        rewrite elenZ_lit; unfold estart; cbn [a_base a_off];
        apply orb_prop in Hd as [Hd|Hd]; apply Z.leb_le in Hd; lia
      | .. ];
      (destruct (Z.leb (wk + Z.of_nat w) kk) eqn:Hle; injection Hp as <- <- <-; [|constructor];
       apply Z.leb_le in Hle; apply Forall_one;
       eapply (kentry_ok_frame E M (SA wb wk) w V _ (SA wb kk) _ Hfw HK); [cbn; auto|];
       unfold estart; cbn [a_base a_off]; lia).
  -
    assert (Hdb : (if (hi - lo <? 2 ^ 64)%Z
                   then (if ranges_apart_x allkn (a_base wa) (a_off wa) (elen w) (ELit 0) lo (ELit (hi - lo))
                         then ([KImg lo hi], [], hints) else
                         match hints with
                         | true :: hs => ([KImg lo hi], [SCDisj wa (elen w) (SA (ELit 0) lo) (ELit (hi - lo))], hs)
                         | false :: hs => ([], [], hs)
                         | [] => ([], [], [])
                         end)
                   else ([], [], hints)) = (kept, scs, hs') ->
                  Forall (kentry_ok segs E (wbytes M (adenot E wa) (word_to_le_bytes w V))) kept).
    { intros Hq. destruct (Z.ltb (hi - lo) (2 ^ 64)) eqn:Hlt.
      - apply Z.ltb_lt in Hlt. eapply Hdiff; [exact Hq | cbn; auto].
      - injection Hq as <- <- <-. constructor. }
    destruct (a_base wa) as [z| | | | | | |] eqn:Hwb; try (apply Hdb; exact Hp).
    destruct z; try (apply Hdb; exact Hp).
    injection Hp as <- <- <-.
    assert (Hws : estart E wa = a_off wa).
    { unfold estart. rewrite Hwb. cbn [edenot]. rewrite u_lit0. lia. }
    assert (HK' := HK). destruct HK' as (Hlo & Hhi & _).
    lazymatch goal with |- Forall ?P (?A ++ ?B) =>
      assert (H1 : Forall P A);
      [ destruct (Z.ltb lo (Z.min (a_off wa) hi)) eqn:Hlt; [|constructor]; apply Z.ltb_lt in Hlt;
        apply Forall_one; eapply kimg_piece; [exact Hfw | exact HK | lia | lia | lia]
      | assert (H2 : Forall P B);
        [ destruct (Z.ltb (Z.max lo (a_off wa + Z.of_nat w)) hi) eqn:Hlt; [|constructor]; apply Z.ltb_lt in Hlt;
          apply Forall_one; eapply kimg_piece; [exact Hfw | exact HK | lia | lia | lia]
        | exact (Forall_app_intro _ _ _ H1 H2) ] ]
    end.
Qed.

Fixpoint kn_words_le8 (kn : list kentry) : Prop :=
  match kn with
  | [] => True
  | KWord _ w' _ :: r => (w' <= 8)%nat /\ kn_words_le8 r
  | _ :: r => kn_words_le8 r
  end.

Lemma prune_sound : forall E (anybase : word -> option byte) M0 allkn M wa w wv kn hints kn' scs hs',
  prune allkn wa w wv kn hints = (kn', scs, hs') ->
  know_ok segs E M0 allkn ->
  (w <= 8)%nat -> flat E wa (Z.of_nat w) ->
  know_ok segs E M kn ->
  scs_denot segs anybase E scs ->
  know_ok segs E (wbytes M (adenot E wa) (word_to_le_bytes w (edenot E wv))) kn'.
Proof.
  intros E anyb M0 allkn M wa w wv kn. induction kn as [|K rest IH]; intros hints kn' scs hs' Hp Hall Hw8 Hfw Hkn Hscs.
  - cbn in Hp. injection Hp as <- <- <-. constructor.
  - cbn [prune] in Hp.
    destruct (prune1 allkn wa w wv K hints) as [[kept scs1] hs1] eqn:Hp1.
    destruct (prune allkn wa w wv rest hs1) as [[r scs2] hs2] eqn:Hpr.
    injection Hp as <- <- <-.
    apply Forall_cons_iff in Hkn as [HK Hrest].
    apply scs_denot_app in Hscs as [Hs1 Hs2].
    apply Forall_app. split.
    + eapply prune1_sound; eauto.
      destruct K as [a w' v| | | | | | | | |]; try exact I. exact (proj1 HK).
    + eapply IH; eauto.
Qed.

Lemma carry_sound : forall E (anybase : word -> option byte) base log kn hints kn' scs hs',
  carry log kn hints = (kn', scs, hs') ->
  log_flat E log -> know_ok segs E base kn -> scs_denot segs anybase E scs ->
  know_ok segs E (mem_denot E base log) kn'.
Proof.
  intros E anyb base log. induction log as [|[a w v] older IH]; intros kn hints kn' scs hs' Hc Hlf Hkn Hscs.
  - cbn in Hc. injection Hc as <- <- <-. exact Hkn.
  - cbn [carry] in Hc. cbn [log_flat] in Hlf. destruct Hlf as (Hw8 & Hfa & Hlf').
    destruct (carry older kn hints) as [[kn1 scs1] hs1] eqn:Hco.
    rewrite (prunepc_eq _ _ _ _ _ _ _ [] ltac:(constructor)) in Hc. rewrite prunep_eq in Hc.
    destruct (prune (facts_of kn1) a w v kn1 hs1) as [[kn2 scs2] hs2] eqn:Hpr.
    injection Hc as <- <- <-.
    apply scs_denot_app in Hscs as [Hs1 Hs2].
    cbn [mem_denot].
    constructor.
    + cbn [kentry_ok]. split; [exact Hw8|]. split; [exact Hfa|].
      pose proof (rdn_wbytes_hit segs (word_to_le_bytes w (edenot E v)) (mem_denot E base older) (adenot E a)) as Hh.
      rewrite length_N_to_le_bytes in Hh. apply Hh. rewrite (flat_u E _ _ Hfa).
      destruct Hfa as (?&?&?&?). lia.
    + eapply prune_sound; eauto. eapply facts_of_ok. eauto.
Qed.

Lemma wbytes_nth : forall bs m (a : word) j,
  (bv_unsigned a + Z.of_nat (length bs) <= 2 ^ 64)%Z -> (j < length bs)%nat ->
  wbytes m a bs (Z_to_bv 64 (bv_unsigned a + Z.of_nat j)) = Some (nth j bs (Z_to_bv 8 0)).
Proof.
  induction bs as [|b rest IH]; intros m a j Hnw Hj; [cbn in Hj; lia|].
  cbn [length] in Hnw, Hj. cbn [wbytes].
  destruct j as [|j'].
  - cbn [nth]. rewrite Z.add_0_r, Z_to_bv_bv_unsigned.
    destruct rest as [|b' rest'].
    + cbn [wbytes]. rewrite bv_eqb_refl. reflexivity.
    + cbn [length] in Hnw.
      rewrite wbytes_below; [rewrite bv_eqb_refl; reflexivity | | ];
        rewrite (u_add1 a) by lia; cbn [length]; lia.
  - cbn [nth]. assert (Hu1 : bv_unsigned (a + 1) = (bv_unsigned a + 1)%Z) by (apply u_add1; lia).
    replace (bv_unsigned a + Z.of_nat (S j'))%Z with (bv_unsigned (a + 1) + Z.of_nat j')%Z by lia.
    apply IH; lia.
Qed.

Lemma know_ok_unk_intro_pt : forall E M (a : saddr) (n : expr),
  flat E a (elenZ E n) ->
  (forall i, (0 <= i < elenZ E n)%Z -> M (Z_to_bv 64 (estart E a + i)) <> None) ->
  kentry_ok segs E M (KUnk a n).
Proof. intros E M a n Hfl H. cbn [kentry_ok]. auto. Qed.

End CarrySound.

End AX2S.
