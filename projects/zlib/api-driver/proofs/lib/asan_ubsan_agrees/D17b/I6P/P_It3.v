(*                    (P callee kits,          ): I6SF/S_It3 carried to the dsl plain image (Src_zlib_checksum_fuzzer_dsl, AddrP)
   by                  (inflate_table is efl <-> P relocation-only). *)
(* I6SF (       ,           ): the FLUSH side's copy of          , on IK6P (the flush image's table addresses).
   I6S/S_It0 / 3 / 4 / 5 / 6 are shared with the dsl side (I6U/T_It1 .. T_It7), which needs IK6, so they stay on IK6 and
   the flush cone (I6S/S_It7, J6S/Itab6) uses these copies. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface InflateState Inftrees InftreesCoverage ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6P Require Import Base.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK Require Import ZTac ZArr ZArr4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.IK6P Require Import IDefs ISpecs ITac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6P Require Import P_It0 P_It1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_P_It3 () := KReplay.lz_vm "#&fNI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel8Inftrees4ItSt00I4ELinuxProcessSemantics5Riscv7Prelude4tree00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes4list!sF?prod!t+?8positive00C9!v#Z2IK4ZMem3mem!uk;?!s<25State5Model!tIbTSet!s'$!u|25Logic2eq!v>>6option00I45stdpp9bitvector;definitions2bv00K!wi=N02K!w%F!sKH3C!vaP8m_haltedK!uZC2C<!w+Z4D17b3I6P5P_It33FXG5S7IT36cregsN!t#u5sregs!y,_5ZStep6zget_lC:!to_4IK6P5IDefs3kS8!ssa!ud+05tr_hb!vZu4cmem!wYwpure!#3p<bool00C!#6Lj;ItableModel:it_trip_ok!t-x7itm_ctx!xHllensA!stlroot!stl3mxA!#4x=Z!#4SH1K!xvA1!#9C`Arr7mem_arr!une:i6p_code_06R_segsC56Stdlib6ZArith6BinInt1Z3add!v;@3!z>l6ZIface7arr_getC!#?ls7t_count!yOk7tr_tbl1!#4_uKst!ygC2I!{fkitc!#?We8realize!#:Be4zcfg!smgupd!#A973and00!{[<2le!{Z@1!s`>t!#<Hk6N_LENS!svl7N_CODES!tooWORK!#JMk<Inflate!#CL$codetype00K!t/~ype01!t/~!t/$!#5zl@!#4z&Coverage7it_room!#I`8or!{L>6modulo!x}l:STATE_SIZE!szl9DEXT_ADDR!tumROM_LO_ALL!v9<4land!#J;upregs6!uAl3kA7!ssnT0!tho0!#=Wt8it_match!uko3C;!xVm4EXAn!tlo2!tlpBS!tlpS2!sso3!sso4!#FP<sub!sC=pow!tUo5!ssoP!ssnG!ssoT!ssoA!#B<<3mu!#W_nA!z0oA4!sso!yNoT6!#70t5t_sym!tso1!tsxle!#5FnA!vhv6t_drop!vio5!ttxused!#4|n1!ttxhuff!tto0!ttxnext!zVo2!ttxcu!#\[b!vj17!#@ZolowS!#3:xow!#rWc6mem_w!#`9e!#ZA$6work1A!ted7mem_u64!wOo3isD!svrL!svpEXA!svo2NE!z5u8it_extra!uppBSA!tyu7it_base!t$l!#fv%3!#iQ^!#4u>work!#4uk4ZSEP!#3}wtbl!vqs7arr_len!#Wpt;xaddr_facts!#5;j=!#u#%!s|b!w&?min!t|k4tr_w!tsu4x_ty!s}l!#y%2ex!#G9$!#aI;shiftr!sFBl!vbocC!#kg7no!#r_u5x_max!s~u:x_lens_of!zuv6!t'%!$6St6ItStep00!#8rxstepK!u'|!#J\u7x_!|<$!zO88eq_ind_r!#=7n:NE!}I+!tC76!tC%!}E<:!}E%_1_l!#81uwork1_range!#w2`Call<mpost_s!w$$!#zx<list02I4!ug&9micromega:ZM!s1';!u|%!tU$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@!sbA!wT7!sD,!wF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!$6'<uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI21!t?D3Op2!spG!z-=!v=%1!v|<8B!uJ&C!zQ@CZ!sT$Checker_soun!$A\2!$DR+1!srA=!sr0C!y{<4find!urE7!$+^d8two64_eq!#5Ed:wb!#5B%2!sse5mpost!tcf!#7&$refl!sse6framed!#;Un9pow2_le15!}]F5!y%E4!$2afget!sme9zget_zupd!zdfzu_opimmK!$MwC1!}R84True01C!se@4BvWfK!$Sv?5Instr5aluo!#Bn^!xw+!$?<,ERF_i!$/q$!#Br$_x4f8!t1rE!t1~!t1&D!t16!#7J<prod!$Cn`!y8%7!y8$32!x,N3!x,~!x,&c!x,~!x,&c!x,~!x,&c!|EA8bv_swra!#r-f4ITac=zsetreg_lemma!#JD;sym!#70n6sllw_!$Eou;incr_loop_!$JR<6to_natK!$BX;!#CMF3!t,<=pow_lt_mono_r!#B[H5!t{=of_nat!sF34Znat5Z2Nat2id!#@l5;ZifyClasses;rew_iff_rev!$%3=ax!snB5mkrel!#Qv8!t,%fl!siEappI!#K~?!#Hs68ZifyInst@!v-%_!x2%_eq!uG<8max_spec!x<F6!wmI1!xcBe!xc&!#6bealooku!#}NnS!$=onS9!#Xok!#gs%5loopZ!#a1j9!~g$body!tvtshl32!tvk7!st$_!#\]u<it_!u{%ack!t}k?!s{/_eq!s~k8tr!s~$!vvl:!tt$!#\K$!#6Y;eq_dec!#4;16Specif7sum!$dO%!#60;opp!sC<9land_m1_l!sI<;!sI$nonneg!{^l!sz$le!#9o7!#5L27!$NT75False!un>8eqb_sp!vX4!#7m+7reflect!v[?eqbC!#F%;neg!$A;=b2z!tk=!uw$0!w=>!vA%comm!}{ltr!$27e!sv,<wrap32_smal!#osk6tr_sy!$m}u4mx15!#J&M5!#Glq!#J&3514!t1rE!t1~!t1&D!t17!{h<lt!|,=8lt!}UB8BoolSpec!}V>9mod!z?k!wuC!#T$~!t1z!wu68!#C|d;zu_shifti!#4Kf!w=C!#S8~!t1z!w=6c!w=e5zu_op!#4qM:!wc~!wc%20!wc~!wc%!t1t!wc520!vsN7!vs~!vs&!#8f~!#8f$2!#8f~!#8f$!t1g!#D[%zext32_x2!wA~!wA&!#82~!#82$2!#82~!#82$2!#82_4ZTac=s!#Ccp!w>C!#83~!#83$2!#83~!#83$2!#83_4ZArr9zu_lh!%,vs!w:73!#7b~!#7b$3!#7b~!#7b$30!#uXD5!{ud9zadd_0_r'!#=]frd_l!#j_@9bv_sign!$[rb!#6C+!~/%16_cases!#a~C!$1P%4!v{>3Pol!#uG~!#uG$53!#;T~!#;T$3!#;T~!#;T$!t1t!vG6!#:Z~!#:Z$3!#:Z~!#:Z$!t1t!vG6!#9c~!#9c$3!#9c~!#9c$!t1t!vG54!#8p~!#8p$4!#8p~!#8p$!t1t!vG6!#4R~!#4R$4!#4R~!#4R$4!#Zh<?!$GI%mul_pow!#HW~!#HW$4!#4{~!#4{$4!#4{~!#4{$4!#4{~!#4{$4!#4{~!#4{$4!#4{~!#4{$4!#G`aMem5zu_sh!w6~!w6%5!#5j~!#5j$5!#5j~!#5j$5!%e'dBstore_ok_of_!$q^$!#D[5!$NG:3!$&_A6mkapp2!sLB3inj!$&d>7Inj_Z_Z!%c@J>Riscv!sE+8!uY'!#Ikd3w64!#P'c;!%Vy%_updC8!ssZ7CatExec6wbytes!v9K6BvBase=Z_to_le_!sc%!uHc5zf!$CTa!sm$=!v7'frame!#LKJ5!sOK7!#4Kedisj!#y?;6length!t5d=!$z7%!u~%!sud<!~5%!stj>!tk$16_!|d$d!svd!$|t$16!yTd?!yT'ext_mo!#Syk8tr!%^$%!$##;andb!t=\!$t]>in!s~t6!#V?$!#x<=e!#x<>e!#x<$!#7U'!sH&4Zdiv?Z_mod_plus_ful!$%K<7mod!wio:!#Xc%mod!$+v@ref!$yNxs!%e9m!s~&;!%f9%!t&$!|'c8cell!v>$!#_&b;zu_branch_b!#p~F;!sS&cond0!#K8~!#K8$5!#O&~!#O&$5!#O&~!#O&$54!|o+4Bool!s'$>negb_false_iff!{P<6eqb!$`FcStep=!$&t'_u6!$\-e5zcond!yKT!#b{~!#b{$5!#Q]~!#Q]$5!#Q]~!#Q]$5!%~yk6tr!%Icd!su1st!%r8vsmem!ttobrk!#:S<eqb_n!$Dtl9lensA!%wC_!{FL!#V\~!#V\$5!#V\~!#V\$5!#dY~!#dY$6!#Um~!#Um$6!#Um~!#Um$6!#dY~!#dY$6!#<U~!#<U$6!#<U~!#<U$!#T{fzu_lhu_arr'!w<~!w<&!#:F~!#:F$6!#:F~!#:F$6!#d}~!#d}$6!#5G~!#5G$6!#5G~!#5G$6!#5G~!#5G$7!#5G~!#5G$7!#5G~!#5G$7!#5G~!#5G$7!#5G~!#5G$7!#5G~!#5G$7!#I<e2wb!ske4zalu!$/c@;bv_un!$/e$I!$}Q<0!$lP79F!#M=$n!#Vbk>negshift48_mod!#N^5=negb_tru!#N]$!vBd6zalu3!%blu=it_not_enough!t-l!%M6-8itm!%i[`!u45tCovPre7N!$dX%!t$t1N!szl9!sz$Main6HtyC19!t$rLoop2CN!%8}9x!%IHm!t>-IS!yBx7itm_st0!}`k3mn!&KUk4cn!&LJl4tblA!yyv7used_eq!#Sgj7PIc_mod2PI4Hmx'!u%v4IS0'!vvk5work!wll9!st$_len!%+sj!vn'3PIc".
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Unset Lia Cache.
Definition lowS (z : Z) : Z := if z =? 4294967295 then -1 else z.

(* [comment removed for export] *)
Definition EXA (ty : codetype) (p : Z) : Z := match ty with CODES => p + 808 | LENS => AddrP.d_inflate_table__lext | DISTS => AddrP.d_inflate_table__dext end.
Definition BSA (ty : codetype) (p : Z) : Z := match ty with CODES => p + 808 | LENS => AddrP.d_inflate_table__lbase | DISTS => AddrP.d_inflate_table__dbase end.
Definition EXAn (ty : codetype) (p : Z) : Z := match ty with CODES => 0 | _ => EXA ty p end.
Definition BSAn (ty : codetype) (p : Z) : Z := match ty with CODES => 0 | _ => BSA ty p end.
Lemma EXAn_ne : forall ty p, ty <> CODES -> EXAn ty p = EXA ty p. Proof. intros [] p H; [congruence|reflexivity|reflexivity]. Qed.
Lemma BSAn_ne : forall ty p, ty <> CODES -> BSAn ty p = BSA ty p. Proof. intros [] p H; [congruence|reflexivity|reflexivity]. Qed.
Definition NE (ty : codetype) : Z := match ty with CODES => 288 | LENS => 31 | DISTS => 32 end.
Definition isL (ty : codetype) : Z := match ty with LENS => 1 | _ => 0 end.
Definition isD (ty : codetype) : Z := match ty with DISTS => 1 | _ => 0 end.

Lemma NE_ext_len : forall ty, NE ty = it_ext_len ty 288.
Proof. destruct ty; reflexivity. Qed.

(* [comment removed for export] *)
Lemma mem_arr2_lo8 : forall M base n f i,
  mem_arr 2 R_segs M base n f -> 0 <= i < n -> mem_u8 R_segs M (base + 2 * i) (f i).
Proof using.
  intros M base n f i H Hi. pose proof (mem_arr_get R_segs 2 M base n f i H Hi) as G.
  change (Z.to_nat 2) with (1 + 1)%nat in G. rewrite Z_to_le_bytes_add in G.
  unfold mem_u8. eapply mem_is_app_l. exact G.
Qed.

(* [comment removed for export] *)
Lemma pow2_le15 : forall k, 0 <= k <= 15 -> 1 <= 2 ^ k <= 32768.
Proof.
  intros k Hk. split. - change 1 with (2 ^ 0). apply Z.pow_le_mono_r; lia. - change 32768 with (2 ^ 15). apply Z.pow_le_mono_r; lia.
Qed.
Lemma sllw_1 : forall k, 0 <= k <= 15 -> bv_swrap 32 (Z.shiftl 1 (k mod 32)) = 2 ^ k.
Proof.
  intros k Hk. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l. pose proof (pow2_le15 k Hk). apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.ZTac.swrap32_small. lia.
Qed.
Lemma sllw_m1 : forall k, 0 <= k <= 15 -> bv_swrap 32 (Z.shiftl (-1) (k mod 32)) = - 2 ^ k.
Proof.
  intros k Hk. rewrite Z.mod_small by lia. rewrite Z.shiftl_mul_pow2 by lia. pose proof (pow2_le15 k Hk).
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.ZTac.swrap32_small by lia. lia.
Qed.
Lemma srlw_small : forall a b, 0 <= a < 2147483648 -> 0 <= b < 32 ->
  bv_swrap 32 (Z.shiftr (a mod 4294967296) (b mod 32)) = Z.shiftr a b.
Proof.
  intros a b Ha Hb. rewrite !Z.mod_small by lia.
  assert (0 <= Z.shiftr a b <= a).
  { rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 b ltac:(lia) ltac:(lia)).
    split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; [lia | nia]]. }
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.ZTac.swrap32_small. lia.
Qed.
Lemma mul_S_sub : forall a m, a * Z.of_nat (S m) - a = a * Z.of_nat m.
Proof. intros. rewrite Nat2Z.inj_succ. ring. Qed.
Lemma mul_S_ge : forall a m, 0 <= a -> a <= a * Z.of_nat (S m).
Proof. intros. rewrite Nat2Z.inj_succ. nia. Qed.

Lemma wrap8_mod : forall z, wrap8 z = z mod 256.
Proof. intros z. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Section S7IT3.
Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z) (p pb sp ret vgp vtp zc : Z).
Hypothesis C : itc ty lf lens_ofs codes nx bits cf wf p pb sp ret 192 zc.

#[local] Abbreviation PR := (pregs p lens_ofs codes pb sp vgp vtp (cty ty)).
#[local] Abbreviation cA := (arr_get (cntA lf lens_ofs codes)).
#[local] Abbreviation cntAr := (cntA lf lens_ofs codes).
#[local] Abbreviation mx := (mxA lf lens_ofs codes).
#[local] Abbreviation mn := (mnA lf lens_ofs codes).
#[local] Abbreviation rt := (rootA lf lens_ofs codes bits).
#[local] Abbreviation work1Ar := (work1A lf lens_ofs codes wf).
#[local] Abbreviation X := (itm_ctx ty (lensA lf) lens_ofs nx (rootA lf lens_ofs codes bits) (mxA lf lens_ofs codes)).

(* [comment removed for export] *)
Definition pregs6 (R : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l R l kSP = sp + -192 /\ zget_l R l kGP = vgp /\ zget_l R l kTP = vtp /\
  zget_l R l kA1 = p + 168 + 2 * lens_ofs /\
  zget_l R l kA3 = p + 160 /\ zget_l R l kA4 = pb /\ zget_l R l kA5 = p + 808.
Ltac open_pregs6 H := unfold pregs6 in H;
  let a := fresh "LSP" in let b := fresh "LGP" in let c := fresh "LTP" in
  let e := fresh "LA1" in let g := fresh "LA3" in let h := fresh "LA4" in
  let i := fresh "LA5" in destruct H as (a & b & c & e & g & h & i).
Ltac close_pregs6 := unfold pregs6; split_conj; zreg.

(* [comment removed for export] *)
Definition cregs (R : tree Z) (l : list (positive * Z)) : Prop :=
  pregs6 R l /\ zget_l R l kA7 = rt /\ zget_l R l kT0 = mx /\ zget_l R l kA2 = it_match ty /\
  zget_l R l kT3 = EXA ty p /\ zget_l R l kT4 = BSA ty p /\ zget_l R l kS2 = 1 /\ zget_l R l kS3 = -1 /\
  zget_l R l kS4 = 2 ^ rt - 1 /\ zget_l R l kS5 = sp + -136.
(* [comment removed for export] *)
Definition cregsN (R : tree Z) (l : list (positive * Z)) : Prop :=
  pregs6 R l /\ zget_l R l kA7 = rt /\ zget_l R l kT0 = mx /\ zget_l R l kA0 = it_match ty /\
  zget_l R l kT3 = EXAn ty p /\ zget_l R l kT2 = BSAn ty p /\ zget_l R l kS2 = 1 /\ zget_l R l kS3 = -1 /\
  zget_l R l kS4 = 2 ^ rt - 1 /\ zget_l R l kS5 = sp + -136.
Definition cregsB (R : tree Z) (l : list (positive * Z)) : Prop :=
  pregs6 R l /\ zget_l R l kA7 = rt /\ zget_l R l kT0 = mx /\
  zget_l R l kT3 = EXAn ty p /\ zget_l R l kT2 = BSAn ty p /\ zget_l R l kS2 = 1 /\ zget_l R l kS3 = -1 /\
  zget_l R l kS4 = 2 ^ rt - 1 /\ zget_l R l kS5 = sp + -136.
Definition sregs (st : ItSt) (R : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l R l kT6 = t_sym st /\ zget_l R l kT1 = t_len st /\ zget_l R l kA6 = t_drop st /\ zget_l R l kT5 = t_used st /\
  zget_l R l kS1 = t_huff st /\ zget_l R l kS0 = p + 1384 + 4 * t_next st /\ zget_l R l kA2 = 2 ^ t_curr st /\
  zget_l R l kS7 = lowS (t_low st).
(* [comment removed for export] *)
Definition cmem (M : mem) : Prop :=
  mem_wr R_segs M (sp - 192) 192 /\ mem_wr R_segs M p 7176 /\
  mem_arr 2 R_segs M (p + 168) 320 lf /\
  mem_arr 2 R_segs M (p + 808) 288 (arr_get work1Ar) /\
  mem_u64 R_segs M (p + 160) (p + 1384 + 4 * nx) /\
  mem_u64 R_segs M (sp + -184) (isD ty) /\ mem_u64 R_segs M (sp + -176) (isL ty) /\
  mem_arr 2 R_segs M (EXA ty p) (NE ty) (it_extra ty work1Ar) /\ mem_arr 2 R_segs M (BSA ty p) (NE ty) (it_base ty work1Ar).
(* [comment removed for export] *)
Definition smem (st : ItSt) (M : mem) : Prop :=
  mem_arr 2 R_segs M (sp + -136) 16 (arr_get (t_count st)) /\
  mem_arr 4 R_segs M (p + 1384) 1444 (arr_get (t_tbl st)).
(* [comment removed for export] *)
Definition spure (st : ItSt) : Prop :=
  t_work st = work1Ar /\ ZSEP (t_low st = 4294967295 \/ 0 <= t_low st < 32768) /\ ZSEP (t_drop st = 0 \/ t_drop st = rt) /\
  0 <= t_next st /\ nx <= t_next st /\
  (forall j, 0 <= j < 16 -> 0 <= arr_get (t_count st) j < 65536) /\
  (forall j, 0 <= j < 1444 -> 0 <= arr_get (t_tbl st) j < 4294967296) /\
  arr_len (t_count st) = 16 /\ arr_len (t_tbl st) = 1444.

Ltac open_cregs H :=
  unfold cregsN in H;
  let hp := fresh "HP" in let a := fresh "LA7" in let b := fresh "LT0" in let c := fresh "LA2" in
  let d := fresh "LT3" in let e := fresh "LT4" in let f := fresh "LS2" in let g := fresh "LS3" in
  let h := fresh "LS4" in let i := fresh "LS5" in
  destruct H as (hp & a & b & c & d & e & f & g & h & i); open_pregs6 hp.
Ltac open_sregs H :=
  unfold sregs in H;
  let a := fresh "LT6" in let b := fresh "LT1" in let c := fresh "LA6" in let d := fresh "LT5" in
  let e := fresh "LS1" in let f := fresh "LS0" in let g := fresh "LT2" in let h := fresh "LS7" in
  destruct H as (a & b & c & d & e & f & g & h).
Ltac open_cmem H :=
  unfold cmem in H;
  let a := fresh "Wf" in let b := fresh "Wp" in let c := fresh "Hlens" in let d := fresh "Hwork" in
  let e := fresh "Hnext" in let f := fresh "HslD" in let g := fresh "HslL" in let h := fresh "Hext" in let i := fresh "Hbase" in
  destruct H as (a & b & c & d & e & f & g & h & i).
Ltac open_smem H :=
  unfold smem in H; let a := fresh "Hcnt" in let b := fresh "Htbl" in destruct H as (a & b).
Ltac open_spure H :=
  unfold spure in H;
  let a := fresh "WK" in let b := fresh "LOWR" in let b2 := fresh "DROPR" in let c := fresh "NX0" in let d := fresh "NX1" in
  let e := fresh "HCr" in let f := fresh "HTr" in let g := fresh "CL" in let h := fresh "TL" in
  destruct H as (a & b & b2 & c & d & e & f & g & h).
Ltac close_cregs := unfold cregsN; split_conj; try close_pregs6; zreg.
Ltac close_sregs := unfold sregs; split_conj; zreg.
(* [comment removed for export] *)
Ltac kauto := first
  [ assumption
  | lazymatch goal with
    | |- cregsN _ _ => close_cregs
    | |- sregs (tr_st1 _ _) _ _ => fail
    | |- sregs _ _ _ => close_sregs
    | |- pregs6 _ _ => close_pregs6
    | |- pregs _ _ _ _ _ _ _ _ _ _ => close_pregs
    | |- zget_l _ _ _ = _ => zreg
    | |- zget _ _ = _ => zreg
    | |- m_halted _ = _ => assumption
    end ].

Lemma work1_range : forall j, 0 <= j < 288 -> 0 <= arr_get work1Ar j < 65536.
Proof using C zc ret sp pb p cf bits nx ty.
  intros j Hj. pose proof C as C'. open_itc C'. unfold work1A. rewrite itm_work_eq.
  apply (sort_k_work_range _ _ _ _ _ 288); [|exact Hj]. intros i Hi. rewrite workA_get. apply Hwf. exact Hi.
Qed.

Lemma rt_facts : 1 <= mx -> 1 <= rt <= 15 /\ mn <= rt <= mx /\ 1 <= mn.
Proof using C zc ret sp pb p wf cf nx ty.
  intros H. pose proof (mxmn_facts _ _ _ _ _ _ _ _ _ _ _ _ _ C H) as (A & B & D & E & F). cbv zeta in F.
  destruct (Z.ltb_spec bits mx); [destruct (Z.ltb_spec mn bits) | destruct (Z.ltb_spec mn mx)]; lia_std.
Qed.

Lemma mx15 : 0 <= mx <= 15.
Proof using. unfold mxA. apply mx_range. Qed.

Lemma xaddr_facts :
  ZSEP (p + 7160 <= EXA ty p \/ EXA ty p + 2 * NE ty <= p + 1384) /\
  ZSEP (p + 7160 <= BSA ty p \/ BSA ty p + 2 * NE ty <= p + 1384) /\
  0 <= EXA ty p /\ EXA ty p + 2 * NE ty <= zc /\   (* [comment removed for export] *)
  0 <= BSA ty p /\ BSA ty p + 2 * NE ty <= zc /\ 0 < NE ty <= 288.
Proof using C ret sp pb wf cf bits nx codes lens_ofs lf.
  pose proof C as C'. open_itc C'. unfold ZSEP in *. destruct ty; cbn [EXA BSA NE]; lia_std.
Qed.
Ltac xaddr := pose proof xaddr_facts as (XS1 & XS2 & XA1 & XA2 & XB1 & XB2 & XN).

Lemma base_range : forall j, 0 <= j < NE ty -> 0 <= it_base ty work1Ar j < 65536.
Proof using C zc ret sp pb p cf bits nx.
  intros j Hj. pose proof (work1_range j) as W.
  destruct ty; cbn [it_base NE] in *; [apply W; lia_std | apply lbase_range; lia_std | apply dbase_range; lia_std].
Qed.
Lemma ext_range : forall j, 0 <= j < NE ty -> 0 <= it_extra ty work1Ar j < 65536.
Proof using C zc ret sp pb p cf bits nx.
  intros j Hj. pose proof (work1_range j) as W.
  destruct ty; cbn [it_extra NE] in *; [apply W; lia_std | apply lext_range; lia_std | apply dext_range; lia_std].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma here_s : forall st Rb l M MD T,
  m_halted MD = None -> cregsN Rb l -> sregs st Rb l -> cmem M -> spure st ->
  0 <= t_sym st < 288 -> 0 <= tr_w st < 65536 ->
  (it_match ty <= tr_w st -> tr_w st - it_match ty < NE ty) ->
  (ty = CODES -> tr_w st < it_match ty) ->
  (forall R', cregsN R' [] -> sregs st R' [] -> zget_l R' [] kS10 = tr_op X st -> zget_l R' [] kS9 = tr_val X st ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x4bc)) (zupd R' []) M MD) T) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x470)) (zupd Rb l) M MD) T.
Proof using C zc ret cf.
  intros st Rb l M MD T Hh HC HS HM HU Hsym Hw Hwm HcB K.
  pose proof C as C'. open_itc C'. open_cregs HC. open_sregs HS. open_cmem HM. open_spure HU. zkeys. xaddr.
  pose proof work1_range as HWr. pose proof base_range as HBr. pose proof ext_range as HEr.
  assert (MT : 0 <= it_match ty <= 257) by (clear; destruct ty; cbn; lia).
  unfold tr_w in Hw, Hwm. rewrite WK in Hw, Hwm. box Hwm. clear HtyC HtyD LOWR DROPR.
  zrebase.
  zstep Rfd. zstep Rfd. zsetreg (2 * t_sym st) ltac:(symmetry; apply zext32_x2; lia).   (* [comment removed for export] *)
  zstep Rfd.                                   (* [comment removed for export] *)
  tstep Rfd.                                   (* [comment removed for export] *)
  zstep Rfd.                                   (* [comment removed for export] *)
  destruct (Z.ltb_spec (arr_get work1Ar (t_sym st) + 1) (it_match ty)) as [Cw1|Cw1'].
  - zbr Rfd false.                             (* [comment removed for export] *)
    zstep Rfd. zstep Rfd.                      (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K Rx) end.
    all: try kauto.
    + zregv. unfold tr_op, tr_ov, tr_w. cbn [x_ty itm_ctx]. rewrite WK. destruct (Z.ltb_spec (arr_get work1Ar (t_sym st) + 1) (it_match ty)); [reflexivity | lia].
    + zregv. unfold tr_val, tr_ov, tr_w. cbn [x_ty itm_ctx]. rewrite WK. destruct (Z.ltb_spec (arr_get work1Ar (t_sym st) + 1) (it_match ty)); [reflexivity | lia].
  - zbr Rfd true.
    destruct (Z.leb_spec (it_match ty) (arr_get work1Ar (t_sym st))) as [Cw2|Cw2'].
    + zbr Rfd true.                            (* [comment removed for export] *)
      unbox Hwm. specialize (Hwm Cw2).
      assert (Hty : ty <> CODES) by (intro HH; specialize (HcB HH); unfold tr_w in HcB; rewrite WK in HcB; lia).
      rewrite (EXAn_ne _ _ Hty) in LT3. rewrite (BSAn_ne _ _ Hty) in LT4.
      zstep Rfd. zsetreg (arr_get work1Ar (t_sym st) - it_match ty) ltac:(symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.ZTac.swrap32_small; lia).   (* [comment removed for export] *)
      zstep Rfd. zstep Rfd. zsetreg (2 * (arr_get work1Ar (t_sym st) - it_match ty)) ltac:(symmetry; apply zext32_x2; lia).
      zstep Rfd. zstep Rfd.                    (* [comment removed for export] *)
      tstep Rfd.                               (* [comment removed for export] *)
      tstep Rfd.                               (* [comment removed for export] *)
      rewrite <- (EXAn_ne _ _ Hty) in LT3. rewrite <- (BSAn_ne _ _ Hty) in LT4.
      lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K Rx) end.
      all: try kauto.
      * zregv. unfold tr_op, tr_ov, tr_w. cbn [x_ty itm_ctx]. rewrite ?WK.
        destruct (Z.ltb_spec (arr_get work1Ar (t_sym st) + 1) (it_match ty)); [lia|].
        destruct (Z.leb_spec (it_match ty) (arr_get work1Ar (t_sym st))); [|lia]. cbn [fst]. symmetry. apply wrap8_mod.
      * zregv. unfold tr_val, tr_ov, tr_w. cbn [x_ty itm_ctx]. rewrite ?WK.
        destruct (Z.ltb_spec (arr_get work1Ar (t_sym st) + 1) (it_match ty)); [lia|].
        destruct (Z.leb_spec (it_match ty) (arr_get work1Ar (t_sym st))); [|lia]. reflexivity.
    + zbr Rfd false.                           (* [comment removed for export] *)
      zstep Rfd. zstep Rfd. zstep Rfd.         (* [comment removed for export] *)
      lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K Rx) end.
      all: try kauto.
      * zregv. unfold tr_op, tr_ov, tr_w. cbn [x_ty itm_ctx]. rewrite ?WK.
        destruct (Z.ltb_spec (arr_get work1Ar (t_sym st) + 1) (it_match ty)); [lia|].
        destruct (Z.leb_spec (it_match ty) (arr_get work1Ar (t_sym st))); [lia|]. reflexivity.
      * zregv. unfold tr_val, tr_ov, tr_w. cbn [x_ty itm_ctx]. rewrite ?WK.
        destruct (Z.ltb_spec (arr_get work1Ar (t_sym st) + 1) (it_match ty)); [lia|].
        destruct (Z.leb_spec (it_match ty) (arr_get work1Ar (t_sym st))); [lia|]. reflexivity.
Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma entry_write : forall M base n f i op hbits val a0 a1 a2,
  mem_arr 4 R_segs M base i f ->
  mem_arr 4 R_segs M (base + 4 * (i + 1)) (n - (i + 1)) (fun j => f (i + 1 + j)) ->
  mem_u8 R_segs M a0 op -> mem_u8 R_segs M a1 hbits -> mem_u16 R_segs M a2 val ->
  a0 = base + 4 * i -> a1 = a0 + 1 -> a2 = a0 + 2 ->
  0 <= i < n -> base + 4 * n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.ZStep.two64 -> 0 <= base ->
  0 <= op < 256 -> 0 <= hbits < 256 -> 0 <= val < 65536 ->
  mem_arr 4 R_segs M base n (zfupd f i (code_pack op hbits val)).
Proof using.
  intros M base n f i op hbits val a0 a1 a2 H1 H2 Ho Hb Hv -> -> -> Hi Hn Hb0 Ro Rb Rv.
  eapply mem_arr4_fill; [exact H1 | | exact H2 | lia | lia].
  apply mem_arr4_pack; try assumption; rewrite ?two64_eq in *; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma fill_loop_s : forall trips f t n st Rb l M MD T,
  f = 2 ^ tr_hb st * Z.of_nat trips -> (1 <= trips)%nat -> Z.of_nat trips <= n ->
  m_halted MD = None -> cregsN Rb l -> sregs st Rb l ->
  zget_l Rb l kS6 = f -> zget_l Rb l kS11 = - 2 ^ tr_hb st -> zget_l Rb l kRA = tr_hd st - 2 ^ tr_hb st ->
  zget_l Rb l kS10 = tr_op X st -> zget_l Rb l kS8 = tr_hb st -> zget_l Rb l kS9 = tr_val X st ->
  0 <= tr_hb st <= 15 -> 0 <= t_next st -> 0 <= tr_hd st -> t_next st + tr_hd st + f - 2 ^ tr_hb st < 1444 ->
  0 <= tr_op X st < 256 -> 0 <= tr_val X st < 65536 ->
  mem_wr R_segs M p 7176 -> mem_arr 4 R_segs M (p + 1384) 1444 (arr_get t) -> arr_len t = 1444 ->
  (forall R' M', cregsN R' [] -> sregs st R' [] -> zget_l R' [] kS8 = tr_hb st ->
     mpost R_segs M M' (p + 1384) (p + 7160) 0 0 ->
     mem_wr R_segs M' p 7176 ->
     mem_arr 4 R_segs M' (p + 1384) 1444 (arr_get (snd (loopZ n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6P.P_It0.fill_body (tr_here X st) (2 ^ tr_hb st) (tr_hd st) (t_next st)) (f, t)))) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x4f8)) (zupd R' []) M' MD) T) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x4d0)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf.
  induction trips as [|trips IH]; intros f t n st Rb l M MD T Hf Htr Hn Hh HC HS LS6 LS11 LRA LS10 LS8 LS9 Hhb Hnx0 Hhd Hfit Rop Rval Wp Htbl TL K.
  { exfalso. lia. }
  pose proof C as C'. open_itc C'. open_cregs HC. open_sregs HS. zkeys.
  pose proof (pow2_le15 (tr_hb st) Hhb) as PI.
  set (I := 2 ^ tr_hb st) in *.
  pose proof (mpost_stable R_segs M (p + 1384) (p + 7160) 0 0 ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(rewrite two64_eq; lia)) as HST.
  assert (HAG : framed (fun X => mpost R_segs M X (p + 1384) (p + 7160) 0 0) M) by (apply mpost_refl).
  assert (Hf1 : I <= f) by (rewrite Hf; apply mul_S_ge; lia).
  assert (W1 : wrap32 (f - I) = f - I) by (apply wrap32_small; lia).
  (* [comment removed for export] *)
  destruct (arr4_hole R_segs M (p + 1384) 1444 (arr_get t) (t_next st + tr_hd st + (f - I)) Htbl ltac:(lia)) as [HT1 HT2].
  clear Htbl. zrebase.
  zstep Rfd. zsetreg (f - I) ltac:(symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.ZTac.swrap32_small; lia).          (* [comment removed for export] *)
  zstep Rfd. zsetreg (tr_hd st + (f - I)) ltac:(lia).                            (* [comment removed for export] *)
  zstep Rfd. zstep Rfd. zsetreg (4 * (tr_hd st + (f - I))) ltac:(symmetry; apply zext32_x4; lia).   (* [comment removed for export] *)
  zstep Rfd.                                                                      (* [comment removed for export] *)
  zstep Rfd.                                                                      (* [comment removed for export] *)
  zstep Rfd.                                                                      (* [comment removed for export] *)
  zstep Rfd.                                                                      (* [comment removed for export] *)
  match goal with
  | Ho : mem_u8 _ ?Mc _ (tr_op X st), Hb : mem_u8 _ _ _ (tr_hb st), Hv : mem_u16 _ _ _ (tr_val X st) |- _ =>
    pose proof (entry_write Mc (p + 1384) 1444 (arr_get t) (t_next st + tr_hd st + (f - I)) _ _ _ _ _ _ HT1 HT2 Ho Hb Hv
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) Rop ltac:(lia) Rval) as Htbl;
    clear Ho Hb Hv HT1 HT2
  end.
  apply mem_arr_arr_set in Htbl; [| rewrite TL; lia].
  assert (EH : code_pack (tr_op X st) (tr_hb st) (tr_val X st) = tr_here X st).
  { unfold tr_here. rewrite (wrap8_mod (tr_hb st)). rewrite Z.mod_small by lia. reflexivity. }
  rewrite EH in Htbl. clear EH.
  replace (t_next st + tr_hd st + (f - I)) with (t_next st + (tr_hd st + wrap32 (f - I))) in Htbl by lia.
  zstep Rfd.                                                                      (* [comment removed for export] *)
  destruct (Z.eq_dec (f - I) 0) as [Hz|Hnz].
  - zbr Rfd false.                                                                (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx ?Mx _) _ => eapply (K Rx Mx) end.
    all: try kauto.
    rewrite fill_last by first [lia | rewrite W1; exact Hz]. cbn [snd]. rewrite W1, Hz in Htbl. exact Htbl.
  - zbr Rfd true.
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx ?Mx _) _ =>
      eapply (IH (f - I) (arr_set t (t_next st + (tr_hd st + wrap32 (f - I))) (tr_here X st)) (n - 1) st Rx [] Mx MD T) end.
    all: try kauto.
    all: try (rewrite Hf; apply mul_S_sub).
    all: try (rewrite arr_len_set; exact TL).
    all: try (destruct trips; [cbn in Hf; exfalso; lia | lia]).
    intros R' M'. intros. eapply K; try eassumption.
    * eapply mpost_trans; [exact HAG | assumption].
    * rewrite fill_more by first [lia | rewrite W1; exact Hnz]. subst I. rewrite W1 in *. assumption.
Qed.

Lemma op_val_range : forall st, t_work st = work1Ar -> 0 <= tr_w st < 65536 ->
  (it_match ty <= tr_w st -> tr_w st - it_match ty < NE ty) ->
  0 <= tr_op X st < 256 /\ 0 <= tr_val X st < 65536.
Proof using C zc ret sp pb p cf.
  intros st WK Fw Fwm. assert (MT : 0 <= it_match ty <= 257) by (clear; destruct ty; cbn; lia_std).
  unfold tr_op, tr_val, tr_ov. cbn [x_ty itm_ctx]. unfold tr_w in *. rewrite WK in Fw, Fwm. rewrite WK.
  destruct (Z.ltb_spec (arr_get work1Ar (t_sym st) + 1) (it_match ty)); [cbn [fst snd]; lia_std|].
  destruct (Z.leb_spec (it_match ty) (arr_get work1Ar (t_sym st))); cbn [fst snd]; [|lia_std].
  split; [rewrite wrap8_mod; apply Z.mod_pos_bound; lia_std | apply base_range; lia_std].
Qed.

Ltac trip_facts TOK :=
  pose proof (trip_ok_facts _ 288 320 1444 _ TOK) as (Fsym & Flen & Fdrop & Fcurr & Fhuff & Fnext & Fused & Fmin & Fw & Fwm & Ffit & Flook & Fcont);
  cbn [x_ty x_max x_lens x_lens_ofs x_table x_root x_mask itm_ctx] in Fsym, Flen, Fdrop, Fcurr, Fhuff, Fnext, Fused, Fmin, Fw, Fwm, Ffit, Flook, Fcont;
  rewrite <- ?NE_ext_len in Fwm; rewrite ?Z.shiftl_1_l in Ffit; box Fwm; box Flook; box Fcont.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma fill_s : forall st Rb l M MD T,
  m_halted MD = None -> cregsN Rb l -> sregs st Rb l ->
  zget_l Rb l kS10 = tr_op X st -> zget_l Rb l kS9 = tr_val X st ->
  spure st -> it_trip_ok X 288 320 1444 st = true ->
  mem_wr R_segs M p 7176 -> mem_arr 4 R_segs M (p + 1384) 1444 (arr_get (t_tbl st)) ->
  (forall R' M', cregsN R' [] -> sregs st R' [] -> zget_l R' [] kS8 = tr_hb st ->
     mpost R_segs M M' (p + 1384) (p + 7160) 0 0 -> mem_wr R_segs M' p 7176 ->
     mem_arr 4 R_segs M' (p + 1384) 1444 (arr_get (tr_tbl1 X st)) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x4f8)) (zupd R' []) M' MD) T) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x4bc)) (zupd Rb l) M MD) T.
Proof using C zc ret cf.
  intros st Rb l M MD T Hh HC HS LS10 LS9 HU TOK Wp Htbl K.
  pose proof C as C'. open_itc C'. open_cregs HC. open_sregs HS. open_spure HU. zkeys.
  trip_facts TOK.
  unbox Fwm. pose proof (op_val_range st WK Fw Fwm) as [Rop Rval].
  clear Fwm Flook Fcont LOWR DROPR Hprom HtyC HtyD Hlf Hcf Hwf HCr HTr.
  assert (Ehb : tr_hb st = t_len st - t_drop st) by reflexivity.
  assert (Hhb : 0 <= tr_hb st <= 15) by lia.
  assert (Hhd : 0 <= tr_hd st <= t_huff st).
  { unfold tr_hd. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 (t_drop st) ltac:(lia) ltac:(lia)).
    split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; [lia | nia]]. }
  pose proof (pow2_le15 (tr_hb st) Hhb) as PI. pose proof (pow2_le15 (t_curr st) ltac:(lia)) as PF.
  pose proof (pow2_le15 (t_curr st - tr_hb st) ltac:(lia)) as PQ.
  assert (EQ : 2 ^ t_curr st = 2 ^ tr_hb st * 2 ^ (t_curr st - tr_hb st)).
  { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  zrebase.
  zstep Rfd. zsetreg (tr_hb st) ltac:(rewrite Ehb; symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.ZTac.swrap32_small; lia).      (* [comment removed for export] *)
  zstep Rfd. zsetreg (- 2 ^ tr_hb st) ltac:(symmetry; apply sllw_m1; lia).                    (* [comment removed for export] *)
  zstep Rfd. zsetreg (tr_hd st) ltac:(unfold tr_hd; symmetry; apply srlw_small; lia).          (* [comment removed for export] *)
  zstep Rfd. zsetreg (tr_hd st - 2 ^ tr_hb st) ltac:(lia).                                    (* [comment removed for export] *)
  zstep Rfd.                                                                                   (* [comment removed for export] *)
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ =>
    eapply (fill_loop_s (Z.to_nat (2 ^ (t_curr st - tr_hb st))) (2 ^ t_curr st) (t_tbl st) (2 ^ t_curr st) st Rx [] M MD T) end.
  all: try kauto.
  - rewrite Z2Nat.id by lia. exact EQ.
  - lia.
  - rewrite Z2Nat.id by lia. apply Z.pow_le_mono_r; lia.
  - lia.
  - intros R' M'. intros. eapply K; try eassumption.
    unfold tr_tbl1. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6P.P_It0.it_fill_eq. unfold tr_incr, tr_fill. rewrite !shl32_1 by lia. assumption.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma incr_loop_s : forall m c n st Rb l M MD T,
  0 <= c < 2 ^ Z.of_nat m -> Z.of_nat m < n -> c < 65536 ->
  m_halted MD = None -> cregsN Rb l -> sregs st Rb l -> zget_l Rb l kS8 = tr_hb st ->
  zget_l Rb l kS6 = c -> 0 <= t_huff st < 65536 ->
  (forall R', cregsN R' [] -> sregs st R' [] -> zget_l R' [] kS8 = tr_hb st ->
     zget_l R' [] kS9 = loopZ n (incr_body (t_huff st)) c ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x514)) (zupd R' []) M MD) T) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x500)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf nx.
  induction m as [|m IH]; intros c n st Rb l M MD T Hc Hn Hc2 Hh HC HS LS8 LS6 Hhuff K.
  - (* [comment removed for export] *)
    cbn [Z.of_nat Z.pow Z.pow_pos Pos.iter Z.mul] in Hc. assert (E : c = 0) by lia. rewrite E in *. clear E Hc Hc2.
    pose proof C as C'. open_itc C'. open_cregs HC. open_sregs HS. zkeys. clear Hprom HtyC HtyD Hlf Hcf Hwf.
    zrebase. zstep Rfd. zstep Rfd. zsetreg 0 ltac:(rewrite Z.land_0_l; reflexivity).
    zstep Rfd. zsetreg 0 ltac:(reflexivity). zstep Rfd. zsetreg 0 ltac:(reflexivity).
    zbr Rfd false.
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K Rx) end.
    all: try kauto. zregv. symmetry. apply incr_last; [lia | apply Z.land_0_r].
  - pose proof C as C'. open_itc C'. open_cregs HC. open_sregs HS. zkeys. clear Hprom HtyC HtyD Hlf Hcf Hwf.
    assert (HA : 0 <= Z.land c (t_huff st) <= c) by (split; [apply Z.land_nonneg; lia | apply land_le_l; lia]).
    pose proof (shiftr1_half c m Hc) as HH.
    assert (HH2 : Z.shiftr c 1 <= c) by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 1) with 2; apply Z.div_le_upper_bound; lia).
    zrebase.
    zstep Rfd.                                                        (* [comment removed for export] *)
    zstep Rfd.                                                        (* [comment removed for export] *)
    zstep Rfd. zsetreg (Z.land c (t_huff st)) ltac:(symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.ZTac.swrap32_small; lia).   (* [comment removed for export] *)
    zstep Rfd. zsetreg (Z.shiftr c 1) ltac:(transitivity (c / 2 ^ 1); [rewrite Z.shiftr_div_pow2 by lia; reflexivity | symmetry; apply srliw_small; lia]).   (* [comment removed for export] *)
    destruct (Z.eq_dec (Z.land c (t_huff st)) 0) as [Z0|NZ].
    + zbr Rfd false.
      lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K Rx) end.
      all: try kauto. zregv. symmetry. apply incr_last; [lia | rewrite Z.land_comm; exact Z0].
    + zbr Rfd true.
      lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (IH (Z.shiftr c 1) (n - 1) st Rx [] M MD T) end.
      all: try kauto. all: try lia.
      intros R' HC' HS' L8 L9. eapply K; try eassumption. rewrite incr_more; [exact L9 | lia | rewrite Z.land_comm; exact NZ].
Qed.

Ltac close_cmem := unfold cmem; split_conj; assumption.
Ltac close_smem := unfold smem; split_conj; assumption.
(* [comment removed for export] *)
Ltac close_sregs1 EL := unfold sregs; cbn [t_sym t_len t_drop t_used t_huff t_next t_curr t_low tr_st1]; rewrite ?EL; split_conj; zreg.

(* [comment removed for export] *)
Definition Kst1 (pc : Z) (brk : bool) (st : ItSt) (M : mem) (MD : Model) (T : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.TSet) : Prop :=
  forall R' M', cregsN R' [] -> sregs (tr_st1 X st) R' [] -> zget_l R' [] kS8 = tr_hb st ->
    mpost R_segs M M' (sp + -136) (sp + -104) 0 0 -> cmem M' -> smem (tr_st1 X st) M' ->
    tr_brk X st = brk ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs pc (zupd R' []) M' MD) T.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma count_s : forall st Rb l M MD T,
  m_halted MD = None -> cregsN Rb l -> sregs st Rb l -> zget_l Rb l kS8 = tr_hb st ->
  cmem M -> spure st -> it_trip_ok X 288 320 1444 st = true ->
  mem_arr 2 R_segs M (sp + -136) 16 (arr_get (t_count st)) ->
  mem_arr 4 R_segs M (p + 1384) 1444 (arr_get (tr_tbl1 X st)) ->
  Kst1 (addr! (AddrP.f_inflate_table + 0x578)) false st M MD T -> Kst1 (addr! (AddrP.f_inflate_table + 0x638)) true st M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x4f8)) (zupd Rb l) M MD) T.
Proof using C zc ret cf.
  ltac2:(KReplay.run1z (kr_t_P_It3 ()) [] "#@Qip%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np'2p'3p'4g0000S10g001IS11g0026S12O!s0$TS13g0034g003TS14Q12O2S15O1S16g0049S17g005>g0064g007:S18g007TS19g0086S1:g008YS1;g0097S1<Q!s%1g009\S1=O1O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1D!th$:Af1!s/$;8S1EQ1DO1O3g00;ZS1Ff5f4O2g00=3S1Gf7f6f5O3Q18Q12g00>KS1Hf7f6g00?TS1I!s`$@aS1Jf8!sn&AoS1Kf6!t1$CFf:O1Q!uL$D^S1Lg00E>g00F^p,2tyg00H;S1Mp,2lfO1p,8lens_ofsp,2nxg00II!sB$!s@05codesp,4bitsO4S1Ng00JW!sO;O3S1OO6S1Pg00KcS1Q!vb5LAS1RQ!v^%SO1S1TO1S1UO1!s$%S1VQ!s]4!s%$R!s+$!wE&WO1S1XO1S1Y!s^'Z!s,%[!se-R!s/1RQ!s^%\O1S1]!sU%^!tG'O1S1_f;O5g00LfS1`!w%$MFS1a!sx'!tJ&bg00NOS1cf9g00OcS1dp,2spg00P@S1e!u&1!y:$fO1S1g!se%hO1S1iO2S1j!t#$!yV$kg00P^S1l!xl%R6S1mf<O1O2O6Q!tP&!vQ$nQ1cf:Q1dp,1p!vH1!u[+RQ!v9%o!uR,!tI%pO2S1qQ1_Q!t7'SPS1rQ1Pf=O2O2O6g00T`S1s!t$4R!vl1R!sD1!x7$tO1S1u!t:'vO1S1w!s2%xO1S1yO1S1z!t],g00V7S1{f>f;f:f9O6Q!tF<!s%%w!uF1O1O1Q1`f?f<f;f:O6p,1Cg00VWS1|!{[$!{7=2nx!{<&p,2cfp,2wfp,1pp,2pb!x<$p,3ret!zJ=!x{&}O1S1~O1S20O1S2!us%22O1S23p,2zcO>Q!t\m!sz&g00WeS24Q1cg00XoS25p,2fxQ1c!x#=!s+%vO1S26O1S27!vb'S28!s1,9g00Z6S2:fAf@O2f?f>O6f=O3f0!yH%[=S2;g00[XS2<g00\4S2=f0O2S2>g00\RS2?f0g00\nS2@O2O2Q2;Q2<Q2=!uw$f1O1O2Q2?!s4+!w&:!s%/BO1S2A!xi1S2!s<$CO1S2DO1S2EO2O2pB1000i201ipB1120Q1!tO%>Q!tf&^>S2F!tf3c!tf0c!tfK!s%42D!ts1!s$3S2GO1S2HO1S2I!t~,!ty:_O!tv3w!tv0!s4%Q!up/!sp&!sV&!z&+O2Q2<Q1d!#7[62Q2@!sF%2=!s;/<!s3'Q1VO2!tk1!sN,O2S2J!sS$2lf!t01f1O!{o$K!vh$!zJ+!|H%2LO1S2MO1S2N!w},11s!u8$!#:h%`_S2O!#:^&b@O3!v&%!tg,QQ1tO1S2P!vE%18Q12!|Y&Q1QQ!t3%QO3!u4$J!uZ$KQ2Q!vL01!v\,Q18Q!t?,caO3!t<3AO1S2R!sV+2<!s<$=O1!#;k&!vW%!tP%2N!vv,2nx!wK,!#<`$eB!t8$!x>%FO2g00fdS2S!u='2pb!#87-hO1O2!#>a&!sD4!z@%RQ1f!z++2O3O2!#?8'g>S2T!sU%kO2Q2=O3Q2?!tj$1p!ti,1pg00g^O2S2U!#4o$!u+,zcQ23O2p,2s!sX+g00i2!tP$!}E$VO2S2W!s_,!sR$!|XT2H!|Q=O!yT$XO1S2Y!uU'Q2T!t7&!uQ,S!w@$Ug00jE!wM&W!ua%!v3-kYS2Z!#89&!#=P$!z]$O2!s;%!z0'!vE$!s7$!}1%!#8j=!uRD!u1$[!uWAO!u[$\!~]&g00l7S2]frfq!{O-Q1Hfrfqg00mPS2^O3Q1N!u#%!sE2n]S2_O3Q1O!sE8ojS2`O3g0117S2a!zS'!sQ612RS2b!sQ$3_!#:s%1pO2S2c!sU850S2d!sU$6=!sU0e!sU87NS2fO3!|a'!sJ88[S2gO3!wt$!sJ;9hS2h!tE$;5S2ig01;RS2jQ1bQ1NO2!t-+2S2k!|_'!sd,;oS2lO3Q1jO3O2!s$1Q24Q1cQ!#<^,29Q2:fsfrO2fqfpO6foO3flQ2]ft!#6v$!tm-uftQ!wo9!s@$!wj8!s@$`O3Q!w`;!sG$bO3Q!wK4!s@$dO3Q!w64!s@$!w1=!sE$!w+=!sE$hO3Q!v]1!s=$!vX=!sg-vfu!u~:!s@$!u~8!s@$!u~?!sG$!u~8!s@$!u~8!s@$!u~=!sE$!u~=!sE$!u~5!s=$!u~9!yV;wfvO2fuftO6fs!#BK$!st'xfw!vJ:yfx!vJ:!s@$!vJ?!sG$!vJ8!s@$!vJ8!s@$!vJ=!sE$!vJ=!sE$!vJ5!s=$!vJ;!se-zfy!ub:!s@$!ub?!sG$!ub8!s@$!ub8!s@$!ub=!sE$!ub=!sE$!ub5!s=$!ub7!y+;{fzO2fyfxO6fw!y+1|f{!v-:}f|!v-A!sG$!v-8!s@$!v-8!s@$!v-=!sE$!v-=!sE$!v-5!s=$!v-9!sc-~f}!uFA!sG$!uF8!s@$!uF8!s@$!uF=!sE$!uF=!sE$!uF5!s=$!uF5!xL:p+01@f~O2f}f|O6f{!xO0p+01A!sI$!us@p+01B!sR$!uy9!sF/!v#7!sF/!v,<!sK/!v3<!sK/!v94!sC/!v?7!sm1C!sU$!uG=!sF'!uG;!sF'!uG@!sK'!uG@!sK'!uG8!sC'!uG3!x^>D!s^$O2!v-,O6p+01@!xj4E!sU$!uz=F!sK$!uz=!sF'!uz@!sK'!uz@!sK'!uz8!sC'!uz5!sk1G!sS$!t}=!sF'!t}@!sK'!t}@!sK'!t}8!sC'!t}1!ww>!s\%!ww%!ub%!ww%D!ww4I!sU$!uX=J!sK$!uXB!sK'!uX@!sK'!uX8!sC'!uX3!si1K!sQ$!t[B!sK'!t[@!sK'!t[8!sC'!t[/!w3>L!sZ$!w3%!u>%!w3%H!w34M!sU$!u6BN!sP$!u6B!sK'!u68!sC'!u61!sg1O!sO$!t4B!sK'!t48!sC'!t4,!vB>P!sX$!vB%!tm%!vB%L!vB4Q!sU$!tgBR!sP$!tg:!sC'!tg/!se1S!sM$!se:!sC'!se'!uL>T!sV$!uL%!tD%!uL%P!uL4U!sU$!t@:V!sH$!t@/!t}1W!sK$g01=<S2mO3!#W|$spQ1eQ22!#Ow$n!s]>>IS2oO3p,3vgp!sN>?VS2p!sN%t!sN?@cS2q!tU$!#l?7!#l-'S2rO2S2sg01B0S2tQ1b!#`j/O2S2u!t6>BMS2v!ue&!t3&ZO1S2wO2S2x!s_>CZS2yO3p,2pb!w22!sJ+DgS2z!t'1!u8+!#hH'~O1S2{!uB%|!s,%}!s,%~O2S30!#AfIX!tH$!y>%!x[%!y>%TO3fQ!tm0Y!sU$Q!xT$!xB7Z!sK$Q!x=?!sI'!x8>!sI'qO3Q!wH7!sF'vO3Q!w/7!sF'!w&:!sE'zO3Q!vB3!so1[!sU$!uE@!sI'!uE>!sI'!uE;!sF'!uE;!sF'!uE:!sE'!uE3!x_>\!s^$!x_%!v+%!x_%X!~w4]!sU$!ux@^!sN$!ux@!sI'!ux;!sF'!ux;!sF'!ux:!sE'!ux5!sm1_!sS$!tx@!sI'!tx;!sF'!tx;!sF'!tx:!sE'!tx1!wp>`!s\$!wp%!u]%!wp%\!wp4a!sU$!uS@b!sN$!uS=!sF'!uS;!sF'!uS:!sE'!uS3!sk1c!sQ$!tS=!sF'!tS;!sF'!tS:!sE'!tS/!v~>d!sZ$!v~%!u6%!v~%`!v~4e!sU$!u-=f!sK$!u-=!sF'!u-:!sE'!u-1!si1g!sO$!t1=!sF'!t1:!sE'!t1,!v7>h!sX$!v7%!tj%!v7%d!v74i!sU$!td=j!sK$!td<!sE'!td/!sg1k!sM$!sg<!sE'!sg'!uK>l!sV$!uK%!tF%!uK%h!uK4m!sU$!tB<n!sJ$!tB/!u%1o!sK$g01F4S31O3g01GAS32p+020!#D`6!sW+HYS33!sW$IfS34!sWEK>S35!sW$LKS36!sWEMdS37!sW$O1S38!sWEPJS39!sW$QWS3:!sWES0S3;!#B_%qQ2tQ!s<$T=S3<!sc'2O2!sg>UVS3=O3Q2jQ1bg01VcS3>!sa,3!s\9X<S3?!tv$YIS3@g01ZZS3A!s^'1!#>$-!{b?20!s}$!y=%!xX%!y=%lO3p!{R$!tM-21!sX$Q31O3Q!xO%2!v;62!s@$1Q33O3Q!xE%3!sM?5O3Q!x;%!sM@7O3Q!x1%!sM@9O3Q!x#%!sM@!wz2Q!wu%3!wu:!s]+!wp+Q!wk%3!wk5!sR+?O3Q3@Q!w\%3!w\7!t213!sc$!vU/4!u87!sM'!vU,!sM@!vU,!sM@!vU,!sM@!vU94!vU;!s]'!vU34!vU6!sR'!vU04!vU3!{1>!z$&!zV%p+021O!#3%%!#5H125!sU$!w0/6!uk7!sd$5!w0/7!sM?!w0,!sM@!w0,!sM@!w097!w0;!s]'!w037!w06!sR'!w007!w05!t017!sa$!v+/8!u67!sM'!v+,!sM@!v+,!sM@!v+98!v+;!s]'!v+38!v+6!sR'!v+08!v+1!z4>!x_&!z/$!vw%!z4%4!z449!sU$!v_/:!ui7!s|$9!v_/;!sM?!v_,!sM@!v_9;!v_;!s]'!v_3;!v_6!sR'!v_0;!v_3!t-1;!s_$!u[/<!u47!sM'!u[,!sM@!u[9<!u[;!s]'!u[3<!u[6!sR'!u[0<!u[/!y:>!w2&!y:$!vL%!y:%8!y:4=!sU$!v6/>!ug7!tu$=!v6/?!sM?!v69?!v6;!s]'!v63?!v66!sR'!v60?!v61!t+1?!s]$!u2/@!u27!sM'!u29@!u2;!s]'!u23@!u26!sR'!u20@!u2,!x@>@!u]%!x@$!uy%!x@%<!x@4!s{%!ue/B!ue7B!sR$!ue;C!ue;!s]'!ue3C!ue6!sR'!ue0C!ue/!t&1C!s[$!ta;D!ta;!s]'!ta3D!ta6!sR'!ta0D!ta'!wF>D!u2%2!uN,!wF%!#u]32E!sU$!u<;F!u<;F!sb$!u<5G!u<6!sR'!u<0G!u<,!t$1G!sY$!t$5H!t$6!sR'!t$0!$@$$!#Ob=2!sb%!v<%!tk%!v<%!#sz32I!sU$!t[5J!t[6J!sW$!t[2K!t[';g01\2S3BQ1c!sO%2i!#j9$23O2S3CQ23O4Q2;Q!sI,!#fm:!$@=1LO1S3DO1S3E!t<$1S3F!s/%!s5'G!t$%1aQ1b!tN,sQ1[!$\\$6!sD530Q1V!$W+&1]:!$Rz=wfO4S3HO2S3I!sq$g01^IS3J!t9,x!yr/!$H9%O2S3K!ui&!sQ,!#mG,!um0\O1S3L!uI,MO2S3Ng01_RS3O!$'A&!stH!$\G$3P!s,%QO2S3Rg01`bS3S!so0!v00g01b2!$AY-3Tg01cBS3U!s[&g01dQ!s2$Q!v+%V!$[a%!sj/el!sj0WQ!se/g<!se/XO6!#>^&!#<1CL!z'%2!zG,!{9%HO3p!#3J$!yl'KQ!z&7L!z&$!y?7L!y?@L!y?&!xh&!wB,LQ2xQ!xN4LQ3NQ!wu;LQ3RQ!wI>LQ3T!vM,Q!v}4LQ!vm/Q!v^7!uh-M!uh<M!uh@M!uh;M!uh8M!uh?M!uhBM!uhBM!uhA!yF>Pp+02!#{+$2N!sq$!yF%!#{+$!vC+O!vC<P!vC@P!vC;P!vC8P!vC?P!vCBP!vCBP!vCC!su1Q!uO@Q!uO;Q!uO8Q!uO?Q!uOBQ!uOBQ!uO?!xj>Tp+02!#~J$2R!so$!xj%!#~J%!t0-S!v&@T!v&;T!v&8T!v&?T!v&BT!v&BT!v&A!ss1U!u/;U!u/8U!u/?U!u/BU!u/BU!u/=!x1>Xp+02!#}=$2V!sm$!x1%T!x14W!ub;X!ub8X!ub?X!ubBX!ubBX!ub?!t6-Y!ti8Y!ti?Y!tiBY!tiBY!ti;!wK>\p+02!#|%$2Z!sk$!wK%!#|%$!ti+[!uD8\!uD?\!uDB\!uDB\!uD=!t4-]!tQ?]!tQB]!tQB]!tQ9!vm>`p+02!#z~$2^!si$!vm%\!vm1_!u+?`!u+B`!u+B`!u+;!t2-a!t2Ba!t2Ba!t27!v6>dp+02!#z6$2b!sg$!v6%`!v61c!teBd!teBd!te9!sk1e!skBe!sk5!uP>hp+02!#yO$2f!se$!uP%d!#4t3g!tFBh!tF7;Q18g01hVS3Yg01ijS3!}]$lO1Q3H!#NS&kCS3[Q!$lB&!#Nu%l!$sc%R!s%u2MO1S3\O1S3]O1S3!%$n-3_!s,%`O1S3aO1S3b!#O/-!s$9S3!$KD%2<Q2=!u7,O2Q2?!uF12CO1S3d!#6s%1!{=$!ur/6!sR'2=!#R;'!s;,1NO3!s]'!t:&<!t:-!$rV$2nx!s=3!$tF/Q1kO2O2S3e!sm,1lQ12Q1mp+02nO1f1O3S3f!u6&f!$v</i221jpB112!t%7_!t%%g!t%2g01lQS3h!t-0i!t-&iQ!$x63!#W:+g01miS3j!tn,!uL%1!$@g+!sC%!t'%!sC&_!#tw0!~<@lp+02!$#n$2jp+02!$#n$2h!#Nw$aQ18Q3YQ!zx%n!zx,Q!zs5oO1Q!xz7o!xz1!sM$!xrBo!xr7o!xr>o!xr9o!xr-!x`:31!wX'k!tt&k!${v4!sj+!xI3!w?%!sj,l!sj&l!xD?Q!x?/o!x??o!x?<!wG630!wG930!wG0!sM%!wGA!sJ$!wG3!s;$!wG:!t2'!wG2!s=,!wG>2!v['m!tt&m!wGU!sj+n!sj&n!wGK!tq&!wG9!sC'!wG2!|^=30!w}%!|^$np+02!$'7$2l!#;t$!wz42!wz:2!wz12!wzF3!wz73!wz>3!wz93!wzF5!w6'o!tt&o!wzU!sj+p!sj&p!wzL3!wz?3!wz:!vR74!vR74!vR>4!vR94!vRF6!uf'q!uf&q!vRU!sj+r!sj&r!vRL4!vR?4!vR6!{L>4!w-%2p+03!s'$!$'R$30!{L56!u,&!w,56!w,>7!w,97!w,F9!vA's!vA&s!w,U!sj+!%'U$Q3t!w,L7!w,?7!w,8!uq18!uq98!uqF:!u,'u!u,&u!uqU!sj+v!sj&v!uqL8!uq?8!uq4!yv>8!vK%!yq$!yB$!$'<$3!$'<$!vL/:!vL9;!vLF=!u`'w!u`&w!vLU!sj+x!sj&x!vLL;!vL?;!vL6!uZ3<!uZF>!tn'y!tn&y!uZU!sj+z!sj&z!uZL<!uZ?<!uZ2!x~>!xB&!x~$!s7$!$'$$3!$'$$!v51>!v5FA!uI'{!uI&{!v5U!sj+|!sj&|!v5L?!v5??!v54!uA@B!tU'}!tU&}!uAU!sj+~!sj&~!uAL@!uA?@!uA0!xN>@!uo%!xN$>p!|f$!xN$!$'6%!ut=D!u0&40!u0%40!utUE!sj'1!sj&1!utLC!ut?C!ut2!tS@F!tS'2!tS&2!tSLD!tS?D!tS-!wG>D!u#%!wG$Bp!{D$!wG$@!wG+!u-:H!u-'3!u-&3!u-LG!u-?G!u-0!se7H!se?H!se+!uk>H!t7%!uk$Fp!xx$!uk$!$&f-!t@/J!t@?K!t@+g01oAQ!#EE'!%Fu'!$&%3!s%5}O1S44O1S45!#Y_546O2S47Q3TO!%GB%Q3TQ2tQ1b!#\k+O2S48O2S49Q1qO2O2O1S4:!t]047Q3W!si,WQ!sW%;!sW-<!x\,3TO2S4=!s7&49!%HI%S4>!sJ-WO2S4?!sJ';!sJ+@!s9$?!sJ$!tp,Q2<!#^l,1VO2S4AO2S4BO2S4CO2S4DO2S4EO2S4FO2S4G!xt%4:Q4G!x@>Mp+03L!x@%K!wy%!x@$I!x@$!sd&;Q4<Q4F!sm>Qp+03P!sm%Op+03N!sm%M!sm%!sd%;Q4=Q4E!sm>Up+03T!sm%Sp+03R!sm%Q!sm%!sd%;Q4>Q4D!sm>Yp+03X!sm%Wp+03V!sm%U!sm%!sd%;Q4?Q4C!sm>]p+03\!sm%[p+03Z!sm%Y!sm%!sd%;Q4@Q4B!sm>ap+03`!sm%_p+03^!sm%]!sm%@Q4Bg020_Q1PQ1VQ1[Q1!sM$e!t:%6!y#$!yN+!sm$e!y&%?!s5,!y&$!xa%!sR%!$}Z%!$O5$!sW'<!s5,Q2N!sW12=!#K+%!sR,!s5'!sk/!sY0i!sv-!sc-S4H!$65$!sr->!tF?:!uK1!s5'!#:8%!sO-<!sO-!sg/8!sg18!sg6!sR&g0225S4I!sW0!s5+!sW93MS4J!sW1J!tq9ag024ZQ1PO1S4KO1S4LQ!sa22i!s8&fO1Q4LO2g0261S4MQ4K!~8&!%Yt'!s}$!sY$1dQ1d!uv,g027QS4O!vJ-!wF-!sz$81S4P!xu,!wU,O2Q!s?-4H!s8$1_O!#9++g028QS4Q!uZ+=O3g029^S4R!#7o&4!u9&g02:7!ug&SO3!#QO%?!t|$!z[$g!#k`%=!y0%T!%]Q$2!#;a1Z!sQ'4TO3S4U!xO21dg02;O!t6&VQ4UO2S4W!wS&WQ1[!wL-!uQ'!t%$g02<l!s^&XQ4WO3S4YO!zR$4Y!zK&!s$%!#<n'000Q10Q18g02>ES4Zg02?`S4[Q1P!ul%2g02A:S4\f!$d;%SQ!v8,Af1O1!#\t%gO1!v2$!sD,<!sD%<!sD-!ub7BU!u&$Q3Af!%%|$4]!uc&]Q!#jT%4^!s],!xU,!sU%!}%%f2!|~+S4_!s:$!tF$h!tP$!sP%!up3i233st'pB112!#dr1!s$,!t~0!xU%fO!#4A/f!#4ACfO!#4A/f!#4A>!sR,!s5'!sk/O!#4A6f!{y+!sJ$S4`!{j&!sr,>!tF?:!uK1!s5'!#4A9fO!#4A8!sg,8!sg6!sR'!#4,$!sR+!s5+!sR8J!sR1J!tg8!#3}'!sO+!#3}'g!#3}%Q!#3mBfO1Q!#3h'!vm2!#3J0!vw-!#3c1`O!#3c3Q!#3^$f!#3^%Q!#3Y1!tm$!#3O7h!#3O0a!#3O=hO1Q4aO3S4b!v]21dQ4VQ4bO2S4c!va&c!#3E=Q4XQ4cO3S4dO!#3;$d!#3;AQ4ZQ!#31'gO2Q!#3+Dh!#3+?h!#3+-!~S%!~'/i!~'>!}|?!#@@=fp+03e!#@@$dp+03c!#@@$b!#V;$!~W1hO!~W0h!~WDiO!~W0i!~W?!sR,!s5'!sk/O!~W7i!zh+!sJ$S4e!z^&!sr,>!tF?:!sR-?!s5,!~W:!sO&!~W4!sg,8!sg6!~W1!sR+!s5+!~W=!sR,J!tg8!~W+!sO+!~W+j!~WKi!~W/!vm2!~W7!s?64eO!~W;i!~W:j!~W<k!~W1f!~W>kO1Q4fO3S4gO!~W8gO2S4h!va&h!~WChO3S4iO!~W%i!~WOj!~WHk!~W@k!~WAl!~W\!}N9j!}N1j!}N?j!}N1j!sk1O!}N7j!y_+!sJ$S4j!yU&j!}N1j!}N?j!}N1j!}N<j!}N:j!}N1j!}N?j!}N1j!}N?j!}N1j!}N<j!}N4k!}NKj!}N/!vm2!}N7!s?64jO!}N;j!}N:k!}N<l!}N1k!}N>lO1Q4kO3S4lO!}N8lO2S4!$$]%4m!}NCmO3S4nO!}N%n!}NOk!}NHl!}N@l!}NAm!}NX!#<}=jp+03i!#<}$hp+03g!#<}$f!#<},!~%1l!~%1l!~%?m!~%1m!sk+m!~%<m!z:+!sJ$S4o!z0&m!~%1m!~%?m!~%1m!~%<m!~%:m!~%1m!~%?m!~%1m!~%?m!~%1m!~%<m!~%4n!~%Km!~%/!vm2!~%7!s?64oO!~%;m!~%:n!~%<o!~%1p!~%>oO1Q4pO3S4qO!~%8qO2S4!$&L%4r!~%CrO3S4!&4{%4s!~%On!~%Ho!~%@o!~%@40!~%Z!|s4n!|s1n!|s+n!|s<n!y++!sJ$S4t!xz&n!|s1n!|s?n!|s1n!|s<n!|s:n!|s1n!|s?n!|s1n!|s?n!|s1n!|s<n!|s4o!|sKn!|s/!vm2!|s7!s?64tO!|s;n!|s:o!|s;!yd$!|s-u!|s=!sQ$4uO3S4vO!|s8vO2S4!$&e%4w!|sCwO3S4!&:K%4x!|sOo!|sG40!|s?!sD'O!|s:1!|sV!#;t=np+03m!#;t$lp+03k!#;t$j!#Qs16!ti'!}N,!~N%4!s?+O!}N6!t}%6!s0&O2S4y!yU%!s5%!}N+!sN$!}N;!sR'?!s5,!}N9!sO'!}N3!sg-8!sg6!}N0!sR,!s5+!}N<!sR-J!tg8!}N'!sO,!}N'42!}NJ!s{$!}N'!vm3!}N6!s?74yO!}N:!u%%!}N5!tm%!}N83!}N1z!}N>!{K$zO3S4{O!}N8{O2S4!$-^%4|!}NC|O3S4}O!}N%}!}NN42!}NH3!}N@3!}NA4!}NX!|>42!xO+!#i?%~!xE&2!|>12!|>?2!|>12!|><2!|>:2!|>12!|>?2!|>12!|>?2!|>12!|><2!|>43!|>K2!|>/!vm2!|>7!s?64~O!|>;2!|>:3!|><4!|>050!|>>4O1Q50O3S5!w]3!|>%5!sh$!vM$?Q52!|>B52O3S53O!yL$53!|>O3!|>H4!|>@4!|>A5!|>T!#:d<4!w/$1O!#>v$!#<w$!#@K%!#:d,!|q'4!y&+!$Jt$!xu%4!|n14!|n?5!|n15!|n<5!|n:5!|n15!|n?5!|n15!|n?5!|n15!|n<5!|n46!|nK5!|n/5!vj+5!|n;!s?6!wQ+!se4!}+:5!}+:6!}+<7!}+14!}+>7O1Q54O3S55O!}+85O2S56!vN%56!}+C6O3S57O!}+%7!}+O6!}+H7!}+@7!}+A8!}+V!{e46!{e16!{e<6!{e:6!{e16!{e?6!{e16!{e?6!{e16!{e<6!{e47!{eK6!{e/6!z~+6!{e;6!{e>!se4!{e:6!{e:7!{e<8!{e18!{e>8O1Q58O3S59O!{e89O2S5:!vN%5:!{eC:O3S5;O!{e%;!{eO7!{eH8!{e@8!{eA9!{eR!#9i=!#4d%!#=y$p+043O!#?N%!#MO0:!te'!|@-8!|@<9!|@:9!|@19!|@?9!|@19!|@?9!|@19!|@<9!|@4:!|@K9!|@/9!{Y+9!|@;9!|@>!se4!|@:9!|@::!|@<;!|@1<!|@>;O1Q5<O3S5=O!|@8=O2S5>!vN%5>!|@C>O3S5?O!|@%?!|@O:!|@H;!|@@;!|@A<!|@T!{71:!{7::!{71:!{7?:!{71:!{7?:!{71:!{7<:!{74;!{7K:!{7/:!zP+:!{7;:!{7>!se4!{7::!{7:;!{7<<!{71@!{7><O1Q5@O3S5A!{79AO2S5B!{7&B!{7CBO3S5C!{7&C!{7O;!{7H<!{7@<!{7A=!{7P!#8O=!#4}%!#<]$p+047!#8O$6!$g&24<!{j:=!{j1=!{j?=!{j1=!{j?=!{j1=!{j<=!{j4>!{jK=!{j/=!{'+=!{j;=!{j>!se4!{j:=!{j:>!{j<?!{j1D!{j>?O1Q5DO3S5E!{j9EO2S5F!{j&F!{jCFO3S5G!{j&G!{jO>!{jH?!{j@?!{jA@!{jR!zx4>!zx1>!zx?>!zx1>!zx?>!zx1>!zx<>!zx4?!zxK>!zx/>!z9+>!zx;>!zx>!se4!zx:>!zx:?!zx<@!zx1H!zx>@O1Q5HO3S5I!zx9IO2S5J!zx&J!zxCJO3S5K!zx&K!zxO?!zxH@!zx@@!zxAA!zxN!#7b=!#4A%!#;n$p+04;!#7b$:!#I318!ta'!{S-@!{S?A!{S1A!{S?A!{S1A!{S<A!{S4B!{SKA!{S/A!zl+A!{S;A!{S>!se4!{S:A!{S:B!{S<C!{S1L!{S>CO1Q5LO3S5M!{S9MO2S5N!{S&N!{SCNO3S5O!{S&O!{SOB!{SHC!{S@C!{SAD!{SP!zJ4B!zJ1B!zJ?B!zJ1B!zJ<B!zJ4C!zJKB!zJ/B!yc+B!zJ;B!zJ>!se4!zJ:B!zJ:C!zJ<D!zJ1P!zJ>DO1Q5PO3S5Q!zJ9QO2S5R!zJ&R!zJCRO3S5S!zJ&S!zJOC!zJHD!zJ@D!zJAE!zJL!#6u=Bp!~}$!#;#$p+04?!#6u$>!#6u0!zn%D!z}1D!z}?E!z}1E!z}<E!z}4F!z}KE!z}/E!z>+E!z};E!z}>!se4!z}:E!z}:F!z}<G!z}1!$f~=!sQ$5TO3S5U!z}9UO2S5V!z}&V!z}CVO3S5!$w]%5W!z}OF!z}HG!z}@G!z}AH!z}N!yt4F!yt1F!yt<F!yt4G!ytKF!yt/F!y5+F!yt;F!yt>!se4!yt:F!yt:G!yt<H!yt1X!yt>HO1Q5XO3S5Y!yt9YO2S5Z!yt&Z!ytCZO3S5[!yt&[!ytOG!ytHH!yt@H!ytAI!ytJ!#5q=Fp!~M$!#9y$p+04C!#5q$B!#5q1J!t]'!zO-H!zO<I!zO4J!zOKI!zO/I!yh+I!zO;I!zO>!se4!zO:I!zO:J!zO<K!zO1\!zO>KO1Q5\O3S5]!zO9]O2S5^!zO&^!zOC^O3S5_!zO&_!zOOJ!zOHK!zO@K!zOAL!zOL!yF1J!yF4K!yFKJ!yF/J!x_+J!yF;J!yF>!se4!yF:J!yF:K!yF<L!yF1`!yF>LO1Q5`O3S5a!yF9aO2S5b!yF&b!yFCbO3S5!'Ub%5c!yFOK!yFHL!yF@L!yFAM!yFH!#4m=!#3t%!#8s$p+04G!#4m$F!#d;&!yy+L!yy4M!yyKM!yy/M!y:+M!yy;M!yy>!se4!yy:M!yy:N!yy<O!yy1d!yy>OO1Q5dO3S5e!yy9eO2S5!%kp%5f!yyCfO3S5g!yy&g!yyON!yyHO!yy@O!yyAP!yyJ!xg7N!xg/N!x$+N!xg;N!xg>!se4!xg:N!xg:O!xg<P!xg1h!xg>PO1Q5hO3S5i!xg9iO2S5j!xg&j!xgCjO3S5k!xg&k!xgOO!xgHP!xg@P!xgAQ!xgF!#3`=Np!}<$!#7d$p+04K!#3`$J!#3`$!yB4P!yB/P!x[+P!yB;P!yB>!se4!yB:Q!yB:R!yB<S!yB1l!yB>SO1Q5lO3S5m!yB9mO2S5!%m-%5n!yBCnO3S5o!yB&o!yBOR!yBHS!yB@S!yBAT!yBH!wC1R!wC:S!wC<T!wC1!$eU=!sQ$5pO3S5!$eU85qO2S5!$eU%5!$eUB5rO3S5!$eU%5!$eUN4S!wCHT!wC@T!wCAU!wCD!}]>Rp!{n$!#5_$p+04O!}]%N!}]$!wv/T!wv:U!wv<V!wv1t!wv>VO1Q5tO3S5u!wv9uO2S5!%fy%5v!wvCvO3S5w!wv&w!wvOV!wvHW!wv@W!wvAX!wvDg02CoS5x!uE$Mp,2ty!vZ%1!uH$!'Xa'!#Bg%WO!#By2XO1!'Y/,2f1!t4'i241zpB0124f9!%RJ+g02DM!sU'6!t27V!t24W!t21!%SN-!t:%g02EdS5y!u<$!#7e2!u&%12!#8X5X!#8X-X!#7q'X!vN%S5zf0!#8F9!sS2S5{O2S5|!#8L%!um&6!&\`-!tV%S5}g02F@S5~!s=-!v$$!tl4W!tl/W!t?+!sn$O2Q5}!tj:!sQ4!#:2&!v?%5|!v'9Y!t=/Y!sj+Y!t=&!uA/!s:&!v<$!uf-0!sK&!v'$60Q5~Q5{!uS15z!so0!w0&Q6!sp'g02FdQ!&2s1VO2S61O2S6!~25Hf1O3S6!%_b%63!#X5%!{J-2g02HBS64!&9`$4WQ1j!&\E744O1S6!%\e%S66O2S67Q2=!t<$2!%KA$IQS68g02J1S69g02J]S6:g02KIS6;!sI%L2S6<!s1&[S6=Q6=g02M:S6>!t#%?O2S6@Q!sV$Q!sQ$Q6=Q!sD$2S6A!s9'>O2S6BO3S6CO3S6Dg02MYS6EO2S6Fg02NES6GQ69O!uw$HQ13!s3$g02NeS6I!tP%OCS6JQ12O1f1Q!s;$Q!s6'2Q!sK+aS6KQ12f2O2S6Lf!sJ+O4S6MO4O4g02P?S6N!s<$g02P]S6Og02QAS6P!s;'QlS6Qg02RKS6RQ6Rg02RkS6Sg02SKS6TQ!sQ&Q6QQ!sG$Q!sB%oS6U!tW%TZS6V!s1%U=S6W!w=$Q!%ac&<!s%=RQ1T!%ae4!%am'6XO2Q!su%2VO2O3S6Yg02U`S6Zg02VGS6[!t:$\O2S6\!uf$VjS6]O7Q1EQ6RO1Q6O!u67Q!uM9Q!uH$Q!uC$Q6\!tJ'3O2S6^O3Q6ZQ!t@&=O2S6_O4Q!t;1!s|@!ss%!s`$`!sq$!t5%_!s@&1i!uY%a!s|&O8O8g02WJ!sz,SO2S6bg02Wlf0f2g02X^S6cQ1LQ1`O!+'B$Lg02Y8f0f2O2Q1`O3dg02Y!}S%=f1O3O4S6di254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#3F$9S6e!u5$2Q2<Q1dQ6X!wt$S6ff1!#<O$1df!vd%!s7'2=!s:%1iO2S6g!#;$58!s+$9S6hf0p,2zc!+=B$!%aD&^O4i2:7__arith!tr$:Q!#;U$!#4V$!tP%i!td&67f0!#5E&S6j!w=$!}:%!}5'Q!|X%!~%$kQ!|@&!ySY_!xJ$!x[%YO2!x<&S6l!y=J!y+166!y+%mQ!{Z$ZCS6n!yd,1bO2S6oQ1CO3S6p!yP+Q6bQ6d!xK%!x?%!x6%!x-%S6q!v7%f0!tq$!wj&1!t;$Q6i!#7-/8S6r!wJ$!wE%\O2!w5&2\g02ZfS6sO6!vm5!#48$!vh,!ui@!{u%`!|]'!u3:!yP&2=O2f0!tS%S6t!xe&!xZ&>!xS%!t^hp!t^I6i!t^,Q2\Q6sO6S6uO:g02\1S6vQ17g02]>S6w!#:j%Xf0Q1jQ!#:E&O7i2;1M!u1$;!s?05g02^FS6x!s_'!sD06g02_SS6yQ17Q!t'+Y!t'5<1X!t'$!#At%2g02`\!#?`+\!#HU/6z!|-8!{|Cg02b2S6{!|@V!#9#'!tO&|!wE$!#6\&S6}!}$NNO2S6~!sa'70O7S71!}0,!tmW`!}1%bVS72!t>'|O3S73!t5+4!siA7!#91$!te'!}XF75Q1!#L+1f0O2S76!}m&NO2S77O2S78!#B;+2if!x8/79!~:%79!#LO%!~507:f0!xo&]O1f`!~7'!#ML3!#6P$6zO2S7!$`N%7;!&Bs%!#P3%\p+04[O2Q11!uz%!}K%1H!t+$!sH$Q2{O3!s;$8Q12f0Q1Jp+04_O1O3!}k%p+04Ug02c9S7<!t#&!sb%O2Q2{O2S7=g02d@S7>!s~2O6!#M}%7=!s~&^O1O3!tU0^!sZ$Q20!tU1!&~p&4`O1!tZ02DQ!tU+!sb%O2Q2!wK$?Q!tP%!sy-!tP,?!sy,_!sy%!tU0_!s_$Q44!tU1!#H,-aO1O2!tX/F!tX,!se%O2Q44O2S7@!tX&!s|-!tX,@!s|0`!s|%!t[0`!sb$Q1S!wa2!',f24b!#KY%!tc-K!tc,!sm%O2Q1SO2S7A!tc&!t+-!tc,A!t+6a!t+'!tk0a!sj$Q1X!ww2!tA$c!wr1P!t[,!s]%O2Q1XO2S7B!t[&!st-!t[,B!st&b!wm4b!sZ$Q3\!tK28p+04d!tK1U!tK,!s]%O2Q3\O2S7C!tK&!st-!tK,C!st&c!tK4c!sZ$Q1f!tK26p+04e!tK1Z!tK,!s]%O2Q1fO2S7D!tK&!st-!tK,D!st&d!tK4d!sZ$Q2L!tK2!}V$f!tK1_!tK,!s]%O2Q2LO2S7E!tK&!st-!tK,E!st&e!tK4e!sZ$Q1A!tK22p+04g!tK1d!tK,!s]%O2Q1AO2S7F!tK&!st-!tK,F!st&f!tK4f!sZ$Q1]!{t2j!tD'S7Gp+03@!tG,!sY%O2Q1]O2S7H!tG&!sp-!tG,H!'vx$!t@/g!sS$Q1o!~k2k!t@,Ip+03B!t@,!sY%O2Q1oO2S7J!t@&!sp-!t@,J!'xW$!t@/h!sS$Q1Y!uZ2!'{M&!tE'Kp+03G!tE,!s^%O2Q1YO2S7L!tE&!su-!tE,L!'|D,!tJ/i!sX$Q1t!tJ2!#:O%3S7M!tM'Np+03L!tM,!sa%O2Q1tO2S7O!tM&!sx-!tM,O!sx,!tM0j!sX$Q1?!w32e!ul,Pp+03Q!tE,!sY%O2Q1?O2S7Q!tE&!sp-!tE,Q!+-[$!t@/k!sS$Q1RQ3DO1S7R!tH2c!tH,Sp+03V!tH,!sa%O2Q7RO2S7T!tH&!sx&7R!tH/T!+4v$!tH/l!sS$Q1!#4m1!+;2,!tG'Up+03[!tG,!s`%O!#S\%7V!tG&!sw-!tG,V!+<'/!tN/m!sZ$Q1}!xY2O!tG,Wp+03`!tG,!sY%O2Q1}O2S7X!tG&!sp-!tG,X!+B{$!t@/n!sS$Q1T!t@2N!t@,Yp+03e!t@,!sY%O2Q1TO2S7Z!t@&!sp-!t@,Z!+JC$!t@/o!sS$Q1@!#4Z10!t@,[p+031!t@,!sY%O2Q1@O2S7\!t@&!sp-!t@,\!'hd$!t@-50!sS$Q2M!t@0!'iS%!tB']p+033!tB+!s[&O2Q2MO2S7^!tB%!sr/!tB,^!'jG&!tD/1!sU$Q3D!yb2x!tB,_p+038!tB,!sY%O2Q3DO2S7`!tB&!sp-!tB,`!'n0$!t@/2!sS$Q1~!t@2u!t@,ap+03=!t@,!sY%O2Q1~O2S7b!t@&!sp-!t@,b!'r[$!t@/3!sS$Q1W!vx2!'w'$!tC'c!#720!s\&O!s^$2S7d!tC&!ss-!tC,d!'wx'!tF/4!sV$Q1>!tF4g!tF-e!#730!s\&O2Q1>O2S7f!tF&!ss-!tF,f!'~2'!tF/5!sV$Q1!+g[%!w,1n!tH,g!#7-0!s^&O2!s`+2S7h!tM&!sz3!tR,h!sz$g02eLS7i!#sj,fIQ6GQ15O1S7j!u9,!v^$g02fWS7kQ1;!+gC$7lQ1!&xi'<!#b=0!+wH-R!#bC3!s8'!&x5$!s$IS7mg02g:S7ng02gVS7oQ7lQ7mO!+_^$2h9S7pQ!tn&WO1S7qQ1QQ7RO1S7rQ7nQ7oQ7qQ7r!sX$S7sQ7kQ!sK%1}O1S7t!sK-t!sK&u!sx'~O1S7vQ1Q!u+$S7w!sS'vQ7w!sS&xg02heg02jHg02kkp!{S$!xV%3!vi$7O1Q1!$&d51dQ29Q1nO2S7yQ2:fJQ68Q15g02mNS7zQ14!y%$<!&{}$7{Q1d!#>e,2S7|O4Q7jO!&d:$!y-'6!zW%!yU&g02mnS7}!tD,!+jl,!+uq,7~fI!tM%Q!tH+!t@$!u;/!tH+80!tH&S81!yI2!w#$!y<2R!yH4R!y,31!y`17RO1!s$KS82!w^'lQ82!y2'o8S83!x]-]O1S84!x],84!x0%85!sK-TO1S86!sK-6!sK&7Q7sg02odg031Gg032j!xX/!#TV&!xV:7~!xV%88!xV-!w/,3Lg034MS89Q7lQ4Pf0Q2T!wB,8!wB1:Q2R!#tJ$O4!wy68:!y+'!y-A354S8;!y-6!}o127O1S8<O1S8=!w</fIQ3LQ!u$'!#WO+TQ80!to+S8>!#g3&i!y_/!#Xm'8?O2S8@Q!y]4g036JS8AQ12Q8>Q8@g036fQ8?Q75Q!#Y,+58O1f{!#Y,+O4g0389g039WS8B!tB,O1S8CQ8@Q2R!s8$Q2:!{W53LQ8@O4Q81O3S8DO2S8EQ!#5k3!~;8!#[E'!ud1!%=A/O2S8!$zB%8F!sP%f0!vG%!w[+:7S8G!sr&8@!sS&!#VC'!uD+2O2p-0Q!#a[V!#_g;}g03:RS8H!sE7f3O6S8I!#pwK`!#av08J!#_UBi2=4__p!#oE$=S8K!uV&2;Q76!#ns+f!yL$L!#ne3=S8M!$FK$8FQ3dO2Q8FfKO3!y/%g03;6Q1bQ8?!w~-!#ho`|g03;]S8NQ6o!#htC?!#3$+b!#hy,8KQ!u,'!yF,2NO2!{D0!u;&S8O!x_C!#d/A8N!wY,!wTA!w@$?Q2i!#P&,2S8P!#qz$1128!}8/O1!}6&6!}6$<DS8QQ8CO1S8Rg03<!#9;-8O!,6H$3=BS8S!{E$RQ2!$kN$g03=mS8TQ2=!{R/S8U!sH$g03>JS8VQ1!$,k&12f0i2>1x!u+$>!s9%Q1!sP$oS8WQ2?f1!|r$1i2?1y!sM$?!sS&8RQ8Ug03?MS8Xg03@2S8Y!t&&12Q8QQ8Q!#D9$!sV%!s1-8YQ6c!sK%f0O1!}v&>S8ZQ8CQ8UQ8X!sD$!su'8B!sd0Q!s:$TQ!,2y$!s<%g03@Q!vF-!ze-!t8$!v-0[O<O<Q2RQ2R!sE&2RO2O<g03A>!v\2Q2S!$7Z%!s>2!#DG$8U!s;-3!#hG'!tM,2=!sR/2=!&gx%!wl/!&v]%2p-0!s%%!um&!$&9+!$%w1!$&/9Q6M!$%x/8\O4S8]O4!#o^C3A`S8^!#5EN!#5=94O6S8_!#oSBg03BDS8`!$#q&tO2S8!#~s'7!tBR5O6S8b!#poC8`!#wF+S8c!t7$!$&AB!tVP6O6S8d!tVA8a!#pU1!#8^I_Q8N!#r~&R!#}$'O8!#8eB!s+$9!#8c$i2@4__p!|?%@i2A4__p!#@^$A!z93!{[$f!#Mg'f1O3S8eO2S8fQ2;f3!#N$+=O3S8g!#pW$;f5Q2<f!#tr$O2Q2?f!t~%!$%S:!#9r$!s+$@!s+$Af!,5M-!|-&!%Ee%<!s5,!|d%!}J/!sJ%!s2+f1f2f}O7!#6W$i2B2z!#8U$Bi2C2H!s2%CO4g03BkS8h!#:{%1Q!#]}$8i!#|mc!#:wJ2=!#:r/S8j!#@$r8IQ70!z$K!#x6%!z$$8i!z$-!y~F=S8k!#?]'f1Q7!%`x%79!sq$!#?[6l!x^78!x:-!#=Y/O5Q2<!#CV+!tn$2!vMv!#}BK3dO2S8m!~+_EO2S8n!#4F'o!w0I!w,/2<f0!#zj'?f!$p>$S8p!w65!w31!#H:19!#H:2qO2Q8qfL!wD'i2D1H!s1$Dp+051Q8GQ2]Q8EQ7jO2S8rQ!$Qt'1H!s=%!,,r+S8s!sE7!,$3&S8t!sE7!+z{1S8u!sL7!+u]&S8v!sE7!+q'&S8w!sE7!+m=/S8x!sJ7!+jE/S8y!sJ7!+hC&S8z!sB4!+hB&S8{O2S8|O2S8}O2S8~O2S90O2S91O2S92O2S93O2Q8G!sj4!+c3&S94!tM7!+]q,S95!sH7!+YI,S96!sH7!+Uk&S97!sE7!+Ry&S98!sE7!+Ps+S99!sD4!+Pr&S9:O2S9;O2S9<O2S9=O2S9>O!#O~&1HfIQ8DQ1!#_j&S9?Q7g!sD&2nQ7g!#C:&nO2S9@Q7<fI!sU+2S9Af0!#`F'19!s+$2g03CRS9B!t$/2f0Q9Ai2E1en10112>00021012E0!#ay$e!sl&9?!s5&7<Q8E!t:/CQ7>!t~2!tJ4Q9BQ7j!s\/Df0Q9C!tC41!t4&94eQ8GQ95Q9>!v43>O3S9EQ7e!s?%!xa%Q7e!v2%!xp&2S9F!v5&>O2S9Gf1!td8!sw%!u~$G!uy5!ye'!u|+E!s8,!v#&!t+$H!uz,>!uu>!sR$If0Q9H!up5!t$,95!us%6Q9=!us3WO3S9JQ7c!us,tpQ7c!us,t!us$K!us&WO2S9Lf2!us<W!us%L!us9t!us/J!s8,!us&!t+$M!us,W!us>!sR$Nf0Q9M!us9!t$%96!us%7Q9<!us3~O3S9OQ7a!{q'uQ7a!{q'uO2S9P!um&~O2S9Qf3!um<~!um%Q!{]7u!uj-O!s5&!ug&!s~$R!ug,~!ug>!sR$Sf0Q9R!{N7!s}$97!ud%8Q9;!ud23DO3S9TQ7_!ud'xQ7_!ud'xO2S9U!ud%3DO2S9Vf4!ud;3D!ud%V!ud7x!ud-T!s5&!ud%!s~%W!ud+!#rP/!ud2!sR%Xf0Q9W!ud7!s}$98!ud%9Q9:!ud22MO3S9YQ7]!{?'2pbQ7]!{>'2pbO2S9Z!uh%2MO2S9[f5!uh;2M!uh%[!{=72pb!uj-Y!s7+!ul%!t&%\!ul+!#vZ/!ul2!sR%]f0Q9\!{;7!t#&99e!{13@O3S9^Q7[!#aB&0Q7[!#TW&0O2S9_!{1&@O2S9`f6!{1<@!ua%`!xK630!u_-^!s5&!{1&!s~$a!{1,@!{1>!sR$bf0Q9a!xK6!s}%9:eO4!s$,Q8r!x[$8sQ93!ut3TO3S9cQ7Y!s?'NQ7!#X_&1NO2S9d!ut&TO2S9ef7!ut<T!ut%!#:^61N!ut-c!s5&!ut&!s~$f!ut,T!ut>!sR$gf0Q9f!ut6!s}%8s!s&&GQ8tQ9!#=a3}O3S9hQ7W!s?'OQ7W!uh'OO2S9i!uh&}O2S9jf8!uh<}!uh%j!uh7O!uh-h!s5&!uh&!s~$k!uh,}!uh>!sR$lf0Q9k!uh7!s}$8t!s&&GQ8uQ91!uh3\O3S9mQ7U!#4m&!$gQ'7U!#4t&!$g>+S9n!uv&\O2S9o!,nn$!uv8\!uv%o!#4{6!#GO+!u}+m!s<1!v+&!t4$p!v+,\!v+>!sR$qf0Q9p!#516!t+/8u!s&&GQ8vQ90!v327RO3S9rQ7S!v3'cQ7S!v+'cO2S9s!u}%7RO2S9tf:!u};7R!u}%t!u}7c!uv-r!s5&!uo%!s~%u!uo+!$3J/!uo2!sR%vf0Q9u!uo7!s}$8v!s&&GQ8wQ8~!xu3?O3S9wQ7P!uh'eQ7P!uh'eO2S9x!xg&?O2S9yf;!xg<?!uh%y!uh7e!uh-w!s5&!xY&!s~$z!xY,?!xY>!sR${f0Q9z!uh7!s}$8w!s&&GQ8xQ8}!uh3tO3S9|Q7N!s?'!#P{%7N!~N'!#j,'9}!ur&tO2S9~f<!ur<t!ur%~!~S7!#Nx&!uw+|!s:/!u|&tO2S:0!u|,t!u|>!sR$1f0Q:0!~]7!t&,8x!s&&GQ8yQ8|!v%3YO3S:2Q7K!s?'!#PO$Q7K!v%'!#z3':3!v%&YO2S:4f=!v%<Y!v%$:4!v%7e!v%2:2!s:/!v%&!t0$5!v%,Y!v%>!sR$6f0Q:5!v%7!t&,8y!s&&GQ8zQ8{!v%3oO3S:7Q7I!{n'kQ7I!{n'kO2S:8!uw&oO2S:9f>!uw<o!uw%9!{n7k!ur-7!s5&!um&!s~$:!um,o!um>!sR$;f0Q::!{n7!s}$8z!s&%!u_2]O3S:<Q7G!s?'jQ7G!x]'jO2S:=!u_&]O2S:>f?!u_<]!u_%>!xX7j!u_-<!s5&!u_&!s~$?!u_,]!u_>!sR$@f0Q:?!xN7!s}$8{!s&$!#@l-!#@r%1FQ8EQ7jO2e!#WV5!+y@+!#p%$S:A!#V35!+q^+!sL'B!sL7!+jv'!sL'C!sL7!+e0'!sL'D!sL7!+`<'!sL'E!sL7!+\B7!#~z&S:FO3S:G!s_7=O!+Ye/!#sy%:HO3S:I!sT4!+Yg-!sQ$1S:JO3S:KO2S:LO2S:MO2S:NO2S:OO2S:P!#Xx4AO3S:Q!s9$8!$B_%2!#dv&!$:e&:R!s\&!wY+Q:!#uS&!wl,2!z[&AO2S:Sf@!z[<A!z[%S!z[6!xb-!zb+Q!s<1!zi&!t4$T!zi,A!zi>!sR$Uf0Q:T!zi6!t+0:A!zN$:BQ:P!vI22LO3S:V!vI04!vI4!#E}&!#wk+:WQ8[!#N<%!w[$XfA!v:;2L!v:%X!v:74!v:5V!s<1!#NF%!t4$Y!#NF+L!#NF=!sR$Zf0Q:Y!v:7!t+/:B!v:%CQ:O!y]3fO3S:[!v:06!v:4\!v:'!}D'Q:\!y]'6!y]3fO2S:]fB!y]<f!vI%]!vI76!vI5[!s<1!y]&!t4$^!y],f!y]>!sR$_f0Q:^!vI7!t+/:C!vI%DQ:N!vI23\O3S:`!vI08!vI4!#ZG&!#4A'Q:!#ZN&!#4T+!vI&3\O2S:bfC!vI;3!#Io$:b!vI78!vI5`!s<1!#Wz%!t4$c!#Wz+!#Io=!sR%df0Q:c!vI7!t+/:D!vI%EQ:M!yl3XO3S:e!vI0:!vI4f!vI'!#7>&Q:f!vI':!yl3XO2S:gfD!yl<X!vI%g!vI7:!vI5e!s<1!yl&!t4$h!yl,X!yl>!sR$if0Q:h!vI7!t+/:E!vI%GQ:L!vI3SO3S:j!vI/!#9x48O!$hT/S:k!sl&:FQ:k!vR&:F!vK+SO2S:lfE!vK<S!vK%l!vK6:F!vD-j!s5&!v=&!s~$m!v=,S!v=>!sR$nf0Q:m!v=6!s}%:G!v6%IQ:K!v6244O3S:o!v6/!#<O-!v0%!v-+p!v-'HQ:p!v-'H!v-'44O2S:qfF!v-;44!v-%q!v-7H!v--o!s5&!v-%!s~%r!v-+!$nD/!v-2!sR%sf0Q:r!v-7!s}$:I!#E2220O3S:t!u}/!#>x'!$Jg$!uz+u!uz'JQ:u!uz'J!uz'20O2S:vfG!#:`;0!uz%v!uz7J!uz-t!s5&!#:R%!s~$w!#:R+0!#:R=!sR$xf0Q:w!uz7!s}$:K!#EM1Q1G!|Y$!#At$O3!vA4{O3S:y!vA/1J!#3s3z!s\'J!#3s'z!#Hq&J!#3s12{O2S:{fH!vJ<{!vJ%{!vJ6!st,!vQ,y!s<1!vX&!t4$|!vX,{!vX>!sR$}f0Q:|!vX6!tB6!#ED'1IO3!sG1!#:u1LO3S:~!v]/8F!vV'!v@&8@!$:,'!#:@2!#A-$!#:m$LO2!v/68@!v$-~!s5&!#:9%LO2S;!#TQ+3!#A#=!t8&;!#TN6!t1/!uo'g03D\O3!sB%fn!$}8'1Ff0Q7jO2!yn&9f1!ym$!se+f2!vU2!,7<$!sE+3!t'%EiS;1O3g03G6S;!tw$2Rg03HLS;!#K2&;O1!$&Q4!&Xf/O2O4!$]9'!sl'Q!sg+<O1O1S;4g03I^!$'J+!sq'!&QH0;5O2S;6O4!x:+!sx6=!sx%7!td3=!$+71;8O4S;9f!$fS'!tr&!s]%!t9%:!t7-9!t:-7f0O4!yY2!sD,4Q;:O4S;;O2Q;6g03K4Q;5!$Pq1=O1p+01A!$Pt,6g03LD!v7,!uz,O2g03Mc!sA9!yf+;;g03O;S;<!sB'3S;=eQ;=g03PL!v>,!tt$8!$JF-!vJ2>!vJ3>!$Ll$;>fQ!$3|'4Q!$QV';!%,f%;9Q;8O2!%Ka'!wd5>!yG$;>!x2/1Hf7Q7jQ;1O3!wU,f2Q!u?%!+6k$!|C+Hf6!sS'!sG,O3!t@<?!za7?!uW3?!t_%!%Kl%<!#<{'!sX+!&H+0;@O2S;A!$Sk+f1!t[&?O1f2!'xb%!v:%!s='!vA&!s5'Q;?!$Fq$h!z-$@Q8iQ8jQ8kQ!$8M8!&CY$!s2+p+01E!$8P0;AQ1QQ2BO1S;BO2Q1dQ2ZQ2i!tB&A!u8/!v;&!s{%!sF+O2!$,'$Q_S;C!s=&!&;V%2g03R?S;D!z''!sC/3S;EQ4RQ;!&6'$!sK2C!sK+F!sK$FO1!v=,!tp/D!tp6D!w6%!&Rv%;G!s=/O2!%\W'!sg,!t8%H!~+'=!xE'!t<'8P!si&F!t$%I!t$&I!s=/!xE'!#I7/EO1!y:2!sX6!$<fsJQ8IO7S;J!%:JB8J!$=8G_!%9bK!s+$!$<B+Q2>f!vP$KQ2;Q8LQ2<f1f!uq&!$<B6?!v>,Q2E!x@+FO1f}O3S;L!z{%Q2Zg03R_!xi+1S;M!w9,!z8$S<S;N!s:-1O6!xa&EO1f0O6i2F2E!$Ri$Ff0!%_F$;HO!$<|$!z#4E!~'1O!t</S;P!y$&P!s=/Q!#=A$!y`-!$UZ%!$J4$<Q2=f2O2S;QQ8LO2S;R!%a_%2S!vJ$>!$\Z&Q2Zf2!vU/S;SQ;R!sC,3f!%`j,g03S_!t8%f0n20010!s#$12!s-%0i2G1b!un$Gi2H1a!s1$H!t|&;S!wT$G!s+$Hf0!ux,F!|y6FO1!$L\+!{#4!$SQ$kf1!$SQ,;T!$aMZ!$`uE!#ZR$<!wl+U!$D<&;VQ!$aj/!$TQ98_Q;V!{LLB012@!uu,;KQ2Sf3!x:$!{D5!$NY$!#<%%=!vt,!&B%0;!+%5%!v|%G!{l1GO1f~O4!#7f%!#7n$Dg03TDQ!zN/!#3UZg03UVS;X!v89cO6S;Y!$U>B!#3y,74!$S[I!#35&8gg03V:S;Z!{K'[!#3<$f2!{o,if!#v7,!$Rm;!$Hn%!zv,!#=01F!#EE12!sQ,f1f6!w&'!#7?[!u}-!$h?D!u{0;KQ!$g{6Q!#5P&O4O4i2I3N!#4h%If0O1i2J1n!~H$12100021112E1112J!s\$!#<&9B!~/6B!zE%\!#4~%\!s=/O2g03VWS;]!#=<02g03W9S;^Q;Fg03W\S;_!sH2S;`O2Q!s=+!#<c%2Q1LQ;^!#<~/!&KS'!#CB%L!#?E$X9S;af1O1!#@1%!|/,;WO2S;b!|],O2S;cQ2=n!#5O&20000Q2ZQ1dg03XWS;d!sp%!#yl';e!s}&;W!t$,O2S;f!s}1gO2O3f1!u#0!&F^&S;hQ!$s,$!t8$!#Bi'!t4+Q;gO2Q2=g03Y4Q;gO1O4!u\/Q;aQ1`O1Q!u4<Q;d!sH%!u0-i!s}$O3e!#:g1h!%MO';gQ!#G^+!v[-H!#ML$!u<%!&HB0;j!{y+HO1O2!#L`3;f!sz/f0!sS/!vi'j!t6,!st1!#Lt2gO2Q;bg03YV!xF2O6!sp$M!sJ&N!vT%6!vT4{!vTD{!vT1k!vT0!|S&K1rn10212G12K!|U6G!s+$K!tL%g03Z9S;l!{L+!t9';!wg0f!uf$S;meQ;m!%no%1m!{j'!#4<$D!#SR$2p+02!#xR&!#Dg%!#4%T!%WGD!#C{E!$YK'1kO2S;n!%VjL;oQ12Q!%VF$8L!$Y<$!+~k$!%V-/;p!#R4'F!#K_$JO!%V12!%r?'!vN%E!vN+E!#Q]$!+lo%;!+lo&g03[IS;rQ!%~Q&!#850S;sQ!#H4q!veMVO2S;t!#?t'uO7S;v!%\8d!%f_,|O3S;w!$dU'!sa?;w!$^t,I!$bx+!xLF!~[$!%w%/d!%[l/;!+dP%;y!+Wg48S;z!#}$'G!xd%O!xd-!|e'\^S;{!x,';sO3S;|eQ;|g03]m!tH-!&jo%1!&jo&Q!%x,&5E!%c:-Q6eQ!%lh34Kp+04L!#>#&!#5+%6iQ6jQ6qQ!%ht-4!zX+!%eg&Q6tQ6uO:Q6v!%d[-5F!%d[2!vT$!%e[1Q!%eV&5F!%eV0Q!%eQ05G!st8!#9i%!wH%]fB!#`D$!$&\,!s9$!-hX9!sA%!-bm7!sA%!-`N>!sH%!-X76!sA&!-`P7!sA%!-`Q<!sF%!-`R<!sF%!-`S4!s>%!-h`8O!%4j6Q!%7C0RQ8=O1S;}!%2g+S;~Q2:fC!vq$p+05H!zg%6!w9%3fAQ2]fD!w85E!w8=E!w8=E!w8DE!w8=E!w8=E!w8BE!w8BE!w8:E!w8B!si-F!v/=F!v/=F!v/DF!v/=F!v/=F!v/BF!v/BF!v/:F!v/>!z?5!ys%G!ys+Lp+05!&E<$5J!&:],1HfH!v]=I!v]=I!v]DI!v]=I!v]=I!v]BI!v]BI!v]:I!v]@!sg-J!uj=J!ujDJ!uj=J!uj=J!ujBJ!ujBJ!uj:J!uj<!yG;K!yG+Pp+05!&@~$5N!yG1L!v@=M!v@DM!v@=M!v@=M!v@BM!v@BM!v@:M!v@>!se-N!uMDN!uM=N!uM=N!uMBN!uMBN!uM:N!uM:!xe;O!xe+Tp+05S!xe%R!xe1P!u{DQ!u{=Q!u{=Q!u{BQ!u{BQ!u{:Q!u{<!sc-R!u%=R!u%=R!u%BR!u%BR!u%:R!u%8!w|;S!w|+Xp+05W!w|%V!w|1T!uW=U!uW=U!uWBU!uWBU!uW:U!uW:!sa-V!td=V!tdBV!tdBV!td:V!td6!w;;W!w;+\p+05[!w;%Z!w;1X!u:=Y!u:BY!u:BY!u::Y!u:8!s_-Z!tGBZ!tGBZ!tG:Z!tG4!vY;[!vY+`p+05_!vY%^!vY1\!tuB]!tuB]!tu:]!tu6!s]-^!s}B^!s}:^!s}2!ur;_!ur+dp+05!+]d$5b!ur1`!tSBa!tS:a!tS4!s[-b!s[:b!s[0!u-;c!u-+hp+05!+Im$5f!u-1d!t1:e!t12!td-f!sA$!-kN6!sA&!-f09!sD&!-a\9!sD&!-]z6!sA&!-[+6!sA&!-Xz5!s@&!-k06!vM9g!vM+lp+05!+8F$5j!-nG/fh!ur=i!ur@i!ur@i!ur=i!ur=i!ur<i!ur<!se-j!u#@j!u#@j!u#=j!u#=j!u#<j!u#8!wq;k!wq'60p+05!+%S$5n!{@1l!uU@m!uU@m!uU=m!uU=m!uU<m!uU:!sc-n!t_@n!t_=n!t_=n!t_<n!t_6!w4;o!w4+4p+06!'rv$62!w41p!u5@q!u5=q!u5=q!u5<q!u58!sa-r!t?=r!t?=r!t?<r!t?4!vL;s!vL+8p+06!'ds$66!vL1t!tm=u!tm=u!tm<u!tm6!s_-v!sz=v!sz<v!sz2!ug;w!ug+<p+06!'Vx$6:!ug1x!tP=y!tP<y!tP4!s]-z!s]<z!s]0!u,;{!u,+@p+06!'I0$6>!u,1|!t3<}!t32!th-~Q!$kQ/6F!#>K3!sH%!$kM'!sH<!$kI'!sH<!$kE'!sH<!$kA'!sH<!$k=76!-HY7!sX&!$k61!sR&3!sM3!$k/-!sJ$1!#:&-!yh<p+01@!wd+Dp+06!'>{$6BO3f|!t4+p+01A!w22H!uZ3p+01B!w52I!sK=!w8,!sK>!w;,!sK>!w>,!sK>!wA9I!wA7!s[,!wD3I!wD2!sP,!wG0I!wG7!t-1C!vG2J!u07C!vG2!sK>!vG,!sK>!vG,!sK>!vG9J!vG;C!vG8!-M\5!sP&!vG0J!vG3!zf>D!zf+Hp+06!#lq$6F!#3L/p+01E!vx2L!ua7F!vx2M!sK=!vx,!sK>!vx,!sK>!vx9M!vx;F!vx8M!vx6F!vx5M!vx5!t+1G!ux2N!u-7G!ux2!sK>!ux,!sK>!ux9N!ux;G!ux8N!ux6G!ux5N!ux1!yp>H!yp+Lp+06!#ln$6J!yp4I!vQ2P!u_7J!vQ2Q!sK=!vQ,!sK>!vQ9Q!vQ;J!vQ8Q!vQ6J!vQ5Q!vQ3!t&1K!uQ2R!u+7K!uQ2!sK>!uQ9R!uQ;K!uQ8R!uQ6K!uQ5R!uQ/!xz>L!xz+Pp+06!#lI$6N!xz4M!v&2T!u]7N!v&2U!sK=!v&9U!v&;N!v&8U!v&6N!v&5U!v&1!t$1O!u&2V!u&7O!u&>V!u&;O!u&8V!u&6O!u&5V!u&,!x+>P!x++Tp+06!#kh$6R!x+4Q!u[2X!u[7R!u[>Y!u[;R!u[8Y!u[6R!u[5Y!u[/!s~1S!t[>Z!t[;S!t[8Z!t[6S!t[5Z!t['!w6>T!w6+Xp+06!#jz$6V!w64U!u4>\!u4;V!u48]!u46V!u45]!u4,!s|1W!s|8^!s|6W!s|5!-=h$3!v0>X!v0+\p+06!#io$6Z!v04Y!tU8`!tU6Z!tU5a!tU'!tA$!#gW$S<0!&jz61\Q7jQ65O!&I7/;!w@$!&c'01!&c'+!s[$O2Q65O2S<1!&I4$!sp,!$C2'<!$cs%6!&c#31!#go$!&l?66!&b}01!&b}+!s[$O!&l8%<2!tE&!sp+!tE,!$tx%6!&by31!#h7$!&l/96f!vV%!tJ%f!&R`+!s]$O!&l&%<3!tG&!sr+!tG,!wJ-e!wJ&!tL/_Q!${F$!&MC0!xN-g!xN%!tO&5!tO,!#io$!$|&$<4!tO&!su+!tO,4!su0!,NG$!tR1`Q!%#z$!w?1!}+4h!}+'!tZ&:!tZ,`!tZ%1SO2S<5!tZ&!s}+!tZ,5!s}6g!~'+!tb/a!sc$!&kl66i!wW-?!tR,a!tR&XO2S<6!tR&!sm+!tR,6!sm&h!wR4b!|E$!&kc66j!tB-!&qy+!sX$!&k^&<7!tB&!sm+!tB,7!sm&i!tB4c!to$!&kZ66k!tB-I!tB,!#mO$!%6w$<8!tB&!sm+!tB,8!sm&j!tB4!#ml$!&kQ66l!tB-N!tB,d!{S&LO2S<9!tB&!sm+!tB,9!sm&k!tB4e!to$!&kH66m!tB-S!tB,e!u^&AO2S<:!tB&!sm+!tB,:!sm&l!tB4f!sS$]O3Q7Gfo!t$,f!t$&]O2S<;!t$&!sS+!t$,;!#pl$!sy/g!sL$oO3Q7Ifq!sy,!#n]$!%LW$<<!sy&!sS+!sy,<!#r#$!sy/h!sL$YO3Q7Kfv!sy,h!sy&YO2S<=!sy&!sS+!sy,=!#u&,!s~/i!sQ$tO3Q7Nf{!s~,i!s~&tO2S<>!s~&!sS+!s~,>!#xv,!s~/j!sQ$?O3Q7Pp!#['$!t%'j!t%&?O2S<!&zn%!sV,!t%,?!#}T$!s|/kQ!%[h$3Q7Sp!#QV$!s|'!#mf$!%\,$<!&z:%!sV,!s|,@!&i$31l!tJ$\O3Q7Up!#I\$!s|'l!tz&!}q$!&yS%!sV,!s|,A!&h]:1m!sS$}O3Q7Wp!#Dx$!t''m!t'&}O2S<!&x{%!sV,!t',B!&hA31n!sL$TO3Q7Yp!#<Q0n!s|&TO2S<!&xT%!sV,!s|,C!&g}31o!sL$@O3Q7[f!&j>+!s>$O!&g`%<!&x&%!sS,!sy,D!#dw$!sy-20Q7j!&g\$7]fb!sy+2!%+o%2MO2S<!&wX%!sS,!sy,E!#f4&!s{/1Q7j!&g;$7_fg!s{,1!#6g%DO2S<!&w0%!sS,!s{,F!&fv32!%-0$~O3Q7afl!sy,2!uq&~O2S<G!sy&!sS+!sy,G!&fW323!sL$WO3Q7c!~d-!s>$O!&f7%<!&w]%!sS,!sy,Hp!&f5524!sO$>O3Q7e!~g-!s>$O!&em%<I!s|&!sS+!s|,Ip!&ek525!sO$!&ei'7g!~j-!sC$O!&eN-<!&xI%!s]2!t3,J!#|I$!&eG,;~fJ!&VR$7:p+079p+078!&^t6!&e2=!&_$,!/-6'<!//U$!s$:S<L!&^c+<L!&^c%3_DS<MQ!&dE-2{O1S<N!&^A+<N!&^A$<O!sK$v!#5>&!&d:+!#5O&!sM%Pg03`0g03aSg03c6p+077!w&&;<p+07!&^g=;!&^g%<Q!$CL$!&]u4;dg03dYS<RQ2Tf0Q2\O2S<SQ2T!tg+!s9%TO2O1!&dO-7;!w;$O!t`$9!$d|'!&^B:RQ;}O1S<!0eS+<VfJ!tQ%Q!tL$!uE-!tA%W!v%,O1Q;d!$l$'!sJ%=O2S<XO1S<Y!xp6!v@6!y[%!sn/>!sn+ZO1S<[!tZ%f!&TS,!#>\+Q!$n/&!tL+!$mK1!s>'3Q<XO2Q<Z!$mn47?!$mn0;lp+07A!$f7$;ep+020!#Mf,;df!up&<R!sg&!$p</S<\O1O3i2L2EHpB112L!$m,07@!$m,&<]!tA8i!tA+g03e6S<^!t69_g03eXS<`Q2?!sH7Q!%1l,!sE+O2Q<\O3S<a!u6,!+L,0<bQ1LQ!s|/!+E%0<c!t#5!%/~$<d!x=,!$nm$df1O1O3f1!ss,!%%d0<e!&]9bQ8`Q6|!&I;B!tf%!u''!tN'3!&]<'!u-3!s-$!$ls&Df0O1!uk5!%'g$<fQ!%$o<!&Ub2!&Ux?1Q6kO4O4!%%K-O4S<g!$hUC!v@B!%%6'!#Ag$h!vK'!'V{^<h!&T[0<i!&G~I|!s^0!$~GD!u-$!#9c%f!|G'j!x?22=O3!$~/4!#WJ&7G!$}S%3!x\<{!x\2n200212G!$s9%11000!s'$i2M2b!yL%M!s+$G!s[$L!s+$E!$vb&<]O1!~:8k!#3U+<_Q<aQ!||+<cQ!|N0{!|N1<e!%#Y9!y5b<hQ8N!|O-!%'LB!%+28<iO6!&ZGY!$o1E!zp,!&kdO!~w/O8!%,IQ!'gB$!#6I'<jQ!%,S'<kQ2;Q;Qf3O2S<l!wz&2=!#3]+!zI2!%,X<7GO!%,X27!%1m/O2!${g&!{''p+028O5!{04{!#4f:<f!&Xvd`!'XEE!u}+2=!#6W7{!|yS!|s:J!s[$!$||:+01l!&kr%!$}'&<Wg03f<S<m!#>R-\Q12!uU$8Q69Q6:!'jP3?O1S<nO2S<oQ6CO3S<pQ6EO!}8+O3!#8<O!s66LO4O4!&g4-O4!~&c!&XD';BO2S<q!#89J!%CK^!}U+!t6/!${`d!#EF$r!t&+S<s!&dzJ!xI&2<f1!v#$Q!%DQ,2O2S<t!s:%;Q!&d,%\O!%8@<9!%N=37!%QH2<u!yp&>!$zZ$np+01o!%<>+O6!#M5-<V!'%U47{Q<Y!',G&<vp!#MQP!',G1!',D33`!#M@2!1&$5!sA'x!#M[,xO2dO3Q7pQ85Q<OQ7xg03f_g03hBg03iep!#LhN<V!#Lh%y!#Lh73LQ7|O!''v6<[!v9+z!#LX?g03kHS<{!#L]5RQ!#LU-|!',x6Q1d!u;/e!#E{'}O4Q<vO3S<~!w`X!#R6-!wx1!1$b2!s$;S=0!w],=0!w]%!'1r-65O1S=!#Qh'qQ=!#Qc%=2Q!'7T+}O1S=3Q2R!sN&!s2$!sN&4g03lVg03n9g03o\!xI/!{]%!xI?|!xI%=5!xI845!'1i'2R!'o\$=6!'1S6!wK/>!wK0=7O4Q<zO3S=8!xrB41?S=9!#RQ8!wB'8<O1S=:O1S=;O1S=<!w0,=!y25!u6$!u|-2RO2S=>O4Q<~O3S=?!y,L!}[2!y35!s/%uO1!s$GS=@!y,-@!#XA%42GS=A!'7Y,SO1S=B!y2-B!xb&CQ85Q=Cg0433g044Vg0469!xh0:!xhB==!xh&D!xh81XQ2ZQ=7f0!x]7!vv/>!vv&O4Q=8O3S=E!#W{@!~D:!x8/F!x85!t^%<}!uO,O2S=GO4Q=?O3S=Hp!#6y_R!xD1<Q!/<n-!s$?S=I!x8-I!x8'7\S=J!wk$2Q7kQ=3Q1QQ3\O1S=K!}z,=K!x>&Lg048Hg049kg04;N!x8%!#[E<!{b%M!tS,NfJQ3LQ4OQ2TQ=>Q2\O2!t,$S=OQ2!-cP$4!vW-PQ!vP5!%F%$=OQ=Pg04=1S=Q!#3G0!%?a~!%?aGQQ2GO1S=!}|$S!#?H+=T!#QDG!%?i/=RO!%:'1!#v9&!#>L%3B!%jt,4Q!'E>,!w4$!#5W4=PO4Q=HO3S=U!zLFR!z74!z^2!s5$2}O!z@BO1S=V!zB-V!#>:'=CQ=CQ<Og04>Cg04?fg04AIp!#>:N=N!#3,%W!#3,:!'A^$!%IX$=7!}V&!+3}$=X!'>C%!#8~6!zT/!,44$4!t+6=XO4Q=EO3O3S=Y!#d]URQ!|6/ZfJ!u&0=G!uy,O2O2S=[!#sD$!x15!|,&[Q!%j007!#]/-!#6v,O!v{-O2S=\g04BlQ=\!'+7+!#L7A!s%$<nO1S=]O1S=^O1S=_O2S=`!sR&<oQ6BO3S=aO3!#LR%!ss7=^O2S=b!s:1]O2S=cQ6DO3!sc+!#M7&!#M94!#M%?4!s65KQ12f4O2S=dO4S=e!#^^&!s^C!s6%!sd$3O2S=ff4!#M}-!#N%G!%iO_[Q!z\$O2S=g!#M55!#`WV!#`Q${O2S=hQ6ZQ!#ODb;V!%ICAUQ6ZQ=h!u5M!vP:!'6-A=gQ8NQ!'&>'!#PTD!vEA!#81$e!#81%iO2!%L</;UO3S=j!#Ws'!tg@jQ8NQ!#8o,!#\4$!#Q:Hi2N4__x!#3Z$Ni2O4__x4!s4$O!#\X/1!%l<-!%r%$!%k:$Q2<f4!#Qv'!%lC$!{3$kQ2<f3f5!$C%%f7Q2?f5!+vA0=iQ1df4f5O2S=!/K|%=l!#:L2!#]<<!'7]$N!s+$O!#]N-!,`b&!#6j$Q<u!s5,!#I-,!#5/->!#5/5!sc$p!0RF&!#S6$p+036O9!#;r,18!%Wb$1lQ=[O3eQ!#IL,=Z!#Cc6!#[F$4Q=!xU$mp!#HeP<!#<96!#CV-!#CSKn!#<7,n!#SK-!#Hc+oO1S=o!#Hc,o!#CK%pQ85g04D;g04E^g04GAp+077Q=mQ16!#}a&jQ!#<X:Z!#<X%qQ2:fL!#Mx7f0!#;}/?!#9Q$r!#<&8!wh$!#<i7=r!#<Z7!%]G%<!t%&!#O'-s!xn&?!#=?8!#J--?!#J-+!tH6sO!#V#6!#y>-!#w}%!#{h,!s$+S=t!#>@&!sQ$!$o&$7:!#>@'!uz8mO4Q=YO3S=uQ16g04Hd!#Pr;RQ!#Pj$vO1S=!#Yc'S=x!wW:Q1jQ!wF&=tO3S=y!tk,!ti$!zy:!za2!#D=,!0,V$!z`=z!z`-z!z`%<O!z`'vQ2=!$%3+2=!zX&{!z5$k!%^{-!x8%!wy,g04Iog04KRg04M5!}2+2Q=y!z|-!ug$!zA/@!y6%|O2S=}!sI$8!$Dd+!sQ1A!sQ%~O2S>!%gd+!#A;%!#w-8L!%xw/>!#ipJ!#9'$ag04NXS>!t/%o!#99$>3O3S>4Q8`Q>4O!#j9@!#8e-S>5!ty&!#tp%d!'i%%iO2!u\%f1O2S>6O2S>7Q>7O3!#7<-S>!#J}+AO1!1SO%!#61$!~[$}!wt$g04O;S>9Q=}!%iL-d!&=</!|d6}!~^;o!}<9|!~^D@!~^0>:!~^&@!~^E@!~^?>:!~^D@!~^=O3S>;!&AC,M!&AC:2=O2Q=}!&@=,d!%m2%1{Q2=Q1HfMf0Q3LO3!%m62!s`5g04PFS><!sY$85O3g04QNS>=Q7vQ={O2S>>!s['i2P2z!%w?$PQ;oQ!%iL+7@!#Pd$D!%ar+!%c>&!#7s,Q2?!#6E,!/j2%>?eQ!s&'!}D%>;Q16Q89Q1;!1m^$>@!#5@$!&69$4R6!#=5'mO!'Xu+!s;$!&<3$!uS%89Q!s`%nO2S>A!s0%!'Xx,d!sB&!sU&>AQ2i!sk%2EO2!$\[&!t+-o!t+-f1!z@%!sv3o!sG,!su&o!su+!sO&1e!/nR$>Bf!uw$CQ2<f2!#|r&2f0!t@+20!t@/!sI&3O2!'ZK0!#M+/g04SLS>D!s1%T!~6%!{Q,EQ6@O3S>FQ6C!#M0%S>G!#M3+S>!'[A+!#4@-!#H&P!'Y~CQ8`Q!&-++>I!#JM^8b!#Hkg>BO2S>J!&7g/!#MkF!u=+O7S>K!'XgP!s+$@!x<08f!#}^%4!yF%!y4&f3!#rk>!#G1$!s+$@f0!yR&!'OI$!s3+3dO!yW$2f4!zz$21O!tf%:!tT$!$2m%!{0,20!z7,!{0%20!{0,!z97Q!+ex'!z=$Q>EQ6AO3!#Tt$>L!#T73!z#e!we@8m!we0!zQG!+Pr$;UQ8nO!+Po&!ys->K!#x8P!vk&!#<&$M!#>{'2i!'S1%!~r->B!sL%NQ<t!&5e59f0!x&+!$2O&!w},n2!$$&$!$$80!yT$NQ2<!#4Y&2O2!#hn;!#D<+>OfQ!#:c265f!#o};!#A>1!$;{$>P!#I+;23!#<&8P!#=LCD!#=L0Q!#=L%D!#=LDD!#=L?Q!#=LCD!#=L>O3S>Rp+07Ap+07@p+07?!#w$Z!s212!wV$S!#GY>!s$/S>T!#Ge+>T!#w5'!#kl$7qQ2P!#O?+2P!#Ge$>U!#l1+!t>%V!#l1+>!#eE$S>Wg04TVg04V9g04W\p+07>Q>R!#Gc,!w_%Q!#Of9>O!#Of$>XQ2:fS!ws8!#w1$>V!#w1$>Y!wv765f4!zHJ!&KC$>Z!zH=5!x~9Z!zHDF!zH1[!zH&F!zHEF!zH@[!zHDF!zHC\!#PR&Cp+07B!#PR$A!#PR:65f3!vmJ!$DG$>]!vm=!w_9>]!vmDE!vm1^!vm&E!vmEE!vm@^!vmDE!vmC_Q16!#tY>vO1S>!$-G'S>afSQ45Q1eQ2[O1S>bQ>bQ>\!wW,!wU$!&7p%>bO2!$0R-!sd$!ud5>bO4S>cQ>\O3S>d!sr3!$W$P!#4-03aO1!s$ES>e!#3_,e!#\$'7s!s%$xg04Y?g04Zbg04\Ep+07@Q>dQ16!uD&>c!z765!z7J!&?2$>f!z7=6!xm9f!z7DG!z71g!z7&G!z7EG!z7@g!z7DG!z7AO3S>hQ16Q!$+`7RQ!z1/ifU!t;6!&<K%!t>'H!t>+S>j!uj,!tv+!wh86!whJH!v]%k!wh=7!vF9k!whDH!wh1l!wh&H!whEH!wh@l!wh8>j!wT:O3S>mp+07!{C$D!}9$!$/uZ!s5/tO1S>nO1!s$GS>o!}<-!#en$Q=AQ=CQ7s!$/V$]hg04_Kg04`np+07BQ>m!}<,!y5>I!y5-p!y5K7!y5JI!x&%q!y5=8!wk9q!y5DI!y51r!y5&I!y5EI!y5@r!y59p!y5>s!#8x>!s%+xO1S>!xd$uO1S>v!xK,wfW!uT-!wb-J!wb-x!ud/yp+029O!$T<&JO1!u&7y!x3A8!x3JJ!tB%z!x3=9!vi9z!x3DJ!x31{!x3&J!x3EJ!x3@{!x39x!x3>|p+07Gp+07Fp!~L&27!#MK-!wm$!uE5!wH+O4Q>|O3S>}!sp2!#==Q!sG7!#J$N~!#31,~!#J$'7sQ<OQ>Wg04bQg04d4g04eWp+07DQ>}!#315!uR+K!uR$!vm5!zk2K!zk,?0!#3OJ9!zBJK!y7$?1!zB=:!sp8?1!zBDK!zB0?!#x`&K!zBEK!zB??2!vS8?0!zB<O3S?3!#>8>!#39+?4fY!t'64Pf:Q>V!vC9!x<&L!x<IL!x<-5!x<K:!x<JL!w1%6!x<=;!vr96!x<DL!x<1!$6v&L!x<EL!x<@7!x<95!x<>O3S?8p+07Ip+07Hp+07G!#>xH!#I%9!s>+65O1S?9O1!s$IS?:!~r,?:!#I;1=2g04g:g04h]g04j@p+07FQ?8!#>}84Pf;!yzCM!yzIM!yz-;!yzK;!yzJM!xo%<!yz=<!xX9<!yzDM!yz1!$,W&M!yzEM!yz@=!yz9;!yzB>!#Q_@>uO1S??!x{,@f[!wS&4Pf<!x:$S?A!#QI$2tQ1df<!uU,Q1Q!#R-$?BO2S?C!to7A!xy>N!xyIN!xy-D!xyK<!xyJN!wn%E!xy==!wW9E!xyDN!xy1F!xy&N!xyEN!xy@F!xy9D!xyBGp+07Kp+07Jp+0!'d%+tf!'3L&!}p$!#~-,!x_%!%;h+2Q!xW%H!#~E$>b!%FM+!w<$!$LY=!#k'>!$$;%!,MQ1!vW,IO3!s;&!tM%JO3S?KQ8`!sZ&!sf&_Q?J!sP+!tj%O!$$zF!uf07|!t3&!yB$2tf0!s6$!ub+!$Lb$f=!+X1&Q?Ag04kcS?M!|=$!$n=c!$iK'!#6E&]!,F+C>VO!+H='!$eV2!~/$!yC6CO4Q?GO3S?N!y,3!#EhD!#Ee4<Q3]O!#9`CO!#9`,O!#9`+kQ7qQ!$U9'!s2$!#h-$?PQ?PQ<Pg04lLg04mog04oRp+07HQ?N!#h4+32p+07O!#h6<?@!#h6$?QQ2:f]!}o4A!$-W%Q!#3b2!vS/!{u%>!{u2!sQ84Pf>!#;OBP!#5THP!#5T,R!#5TJ>!#5TIP!|p%S!#5T<?!#428S!#5TCP!#5T0T!#5T%P!#5TDP!#5T?T!#5T8R!#5T?O3S?U!#iy&Mp+07L!#iy$K!#iy:7{Q?H!xJ;=!xJCO!xJIO!xJ-V!xJK=!xJJO!w?%W!xJ=!y<9?W!xJDO!xJ1X!xJ&O!xJEO!xJ@X!xJ9V!xJDY!#@u;RQ!#@m-Zf]!~K%!#39%!-+50?[Q;{!s='?U!yB,!y@$Q;rQ?[Q;xQ!&q7+7Q!$4O$Y!&q72!so/[O3e!#7:/Z!#407!sX+O4Q?UO3S?\!tP3!#V'G!s/$!$uK=?]!#7,,]!#7,'<O!$uK&515g052Xg054;p+07JQ?\!#U[6!u&'Q!{T:!#6/$?!#6/I?!|cCQ!|cIQ!|c-^!|cK?!|cJQ!y?%_!|c=@!{A9_!|cDQ!|c1`!|c&Q!|cEQ!|c@`!|c9^!|cBO3S?aQ16g055^!$Ir=>tO1S?bO1S?c!yz,df_!w+5Q1df@!uZ/e!v36!yk'R!yk=?e!y_@@!y_CR!y_IR!y_-f!y_K@!y_JR!ux%gO2S?h!yb;A!x@9g!ybDR!yb1i!yb&R!ybER!yb@i!yb9f!ybDO3S?jp+07Op+07Np+07M!$OM<R!y{1!s;5!#Xb,2{O1S?k!#5E:!s$3S?l!#5U,l!#d2%5Q<OQ={Q?hg056eg058Hg059kp+07LQ?j!$O5>S!w'%mO2S?n!sI$!$O5;T!wG$2S?o!#?^+cQ12Q?nO!t%$?n!$Gt$>9Q?n!$L=K!|i%A!xa/p!|i>S!|i>p!|i@A!|iCS!|iIS!|i-q!|iK!{t:n!|L;B!sV9m!|LDS!|L1!#sE&S!|LES!|L@!#sE8?q!#70EsO3S?t!$O,,`!$O,??n!$O,>`!$O,=!s`2><!sT$85O3Q>>!sF'pB212Pg05;N!'05$7O!1]`$Q?hQ6?p+054!$Jh1g05<bS?uQ6B!$C`,BQ6@!$CG%O2S?v!$JP,?w!$CO~1!%OS&!$JM+?xQ8_!+s]K!#Vr&6^O3S?yQ6Z!$Xj+!$HzO!vE+!$O+%!#Ed$f!z8$zf!v5${Q2<!$Ce%3O2S?|!xB$df1!$Y@-!sP$}O2S?~!$Cp6!$iM-!zj-!,2z'7S!$YX%p+03W!'78'!'ps%!$RQ%2>O2S@!$I8+@Q@0O3S@1eQ@!,,o&!$^n-S!'>k&!|J$3S@2!sa'p+02?Q@2O3S@3eQ@3!sd'!$xv0!-CD/!}=&TO!$xv+!s2$S@4!s}/CQ@4O3S@5eQ@5Q8!0i'%!#735!&7R%S@6Q8Q!%FB$@7O2S@8Q1d!1ep%2S@!'j@%1dQ@6!,}4$@:Q!s<$!,3A+<Q1!,1F+!s4$!vU$W!%A}$0O2O!,:#$!,32&@8Q@:g05=N!sQ&!s%0d!st/!s1:d!sS&!vU$g05>!#4w$!s1$W!y3$!%3L$O2i!wT$B012Q!s+$JQ@6Q@6!w7&@6O2Q@7Q1bQ8XQ!,4_KZQ6?Q1b!w|'bO2O<OBQ@9Q@9!t$'9O2O<!{F,!~/g!$UYB!$wm$!,x{+@;O7S@<!%ReI!#b+$4Q6oO3S@=!$vJ+?y!~F$!~=bf!%H4%2NO2S@!|Y$?!yp&?~!vb$!s1$|!z6$!}zC!{|&!{1&!-BH$!s2+!~#+Z!%G~'4i2R6heq_v!#c@$Ri2S!s6$c!#ap$Si2T7!s6%s!s7$T!ti'hQ@7O!x=%eO!+u^$Lg05?;!#8I&g05@;S@@Q?hO1Q6?O4Q1`O3S@AeQ!s&'!#Ax$?s!#Jo$AAQ1cQ1bp+07QQ!$k-4!~5&BQ?o!#Ao+Q1dfB!#=-,@Cp+07GQ>5Q!$gO,U!$gO2!$b/0U!#T^2<!1Qr'g05BNS@D!tc%@@Q?oO1g05CVS@EQ8BQ1bO1Q@C!%iV$jQ1kg05DSS@FQ@B!tu-@CO3O6g05EZS@G!u_$np+07RQ!3Ot,Q1r!-J[$7U!#42$H!}L$E!|e$dfC!#AJ,2S@I!u`$!%/'@g05FiS@J!s1%GRS@K!}Q'S@LQ=!wX$M!#<g%=bQ6BO!%-C&S@N!ss2Q!sn$Q@L!%0%+=_O1S@OO2O3S@P!sn'cQ=a!sn+!sk&!st5!%/n'<o!$Zr,!tO$S@Q!tT+R!sg'R!t]4PQ!sN+!%0A-!#AW'@S!%0L7=e!%V1-f1Q=fO4S@!'isZ?xQ!#3X$U!$b6Cl!%-~`Y!%0#+1~O2S@V!#5%'W!t$aV!vn$VQ!-@L'!,Mk'@X!t$f!u&&!%{Y'@Y!#o6%46!|G$6ZQ!uB-Z!t@a`Q8NQ@Y!su+[!$f/C!%e-[!#Cc'S@\!#t}A4Q8NQ!%Z'-@]!tGX!#9x$!so+S@^!uMu!x}&!wk'1p!~>%!$hxH@_!u`2!tWY!tQ%_!#wn&!tW%n!-I^'1_O2!~B%`!v-0!'sD;!%6AA@!x>1!s$-8!s$,!#=xKN!s+$!%4T<?zQ!#>%$a!#>;%YO2S@bQ2<Q6ff5O2S@!%xr$df6!-G7$3O2S@d!s:+46O2f7O2S@e!,AU$!s3%fQ2!-^/0!sS$!#J-,7!#91$g!$uv$@g!%`G%S@h!#K0&dQ@g!#?]$2\O2S@i!sy2f8!x~$S@j!sj&jQ!3M;'!sg'!#Gx$n!wk$S@kO2S@l!%Lw$2Sf:Q2<Q@lQ@gO2!s$,!%6O=!%6[O!#IJ7!&Wr%S@m!#B/%qO2!'\a%1p!#AW6p+06Wp!&Rn&Yp+06!s:$[O;!#>`$g05H;S@nQ@6Q8Qg05IBS@oQ1:Q1;Q1?O1O1S@pQ@IO2O1Q1qQ@kO4eO:Q1a!v7$cQ!#?9$RQ@@Q@6O1Q@IO3!#>J%@HO6Q!#>c%bp+07S!1j[2Q@m!#>U+D!#>U0qp+04[!$rF/!#>[9!#=f5@!#qd$3S@r!#=<,C!#=c2!#=Z-<pO3S@s!sE8@MQ@s!sa:@PQ!%GT'S@t!sE4rQ6D!#?%1t!#=|6!#=y8d!%GB35!%FL%5O2O4S@u!#>8'!#>5B!#=nE!#6hX8N!#;_&!~j$v!#4q'!,S@87O6S@w!%G&b!#8%&!%1C'@v!#6F$x!#?C+3DO2S@y!t^'!#<|a6Z!#<|-z!#A[~!#A['!u3j!vK%y!#AM4!#?9B!#=s<!#=FS@z!#:XAY!#<^f!xm%!#<5D!zY98O6!t,G!#<MA!#<OTi2U4__x5!s4$U!#<]%B012@S@{!#5Y8@a!%-p$Q2=f4O2f6!#Zg&f4!#;j%5O2S@|!sA,2=!s9%}!%Jm$!-XW&6ff!#[K'f:!#=<$!1}#%!#<p17!#<p-8!#7L$!1PV%@~!#<+4~!#<m+!ss/!t<%?f9!sX3f9!t%&:!t%$A0!#<Y'=Q2<QA0Q@~!#<YU!#<_BU!#<e$!s+$@SA1!#<n=!-nf%SA!#Q0$!1H&$4A!3iE$!#:v,W!sV,!#<z'[p+03cp!1$h&h!#=+1O>!#U$%@nQ@mQ8QQ@oQ@pQ@qO2!sy%48!#<h+b!#<h+SQ@@Q@mO1Q@qO3!2$+5!#<o-!2:;3QA2!#<o+E!#<o/A3p+04]Q@{Q!v3@!-t4&A4!v3&T!v39T!sV,!-_C+!v-+mp+041!#@42!v3-A2!v3,A3!v3%T!v3;TQ@@QA2O1QA3O3!2'Y5!v3/!2<S+QA4!v+,F!v+15p+04n!}?3!#TH,!#S~D!#S_f!#S#D!#RGD!#QOD!#PzD!#8gm!#O/T2~O2SA6O3SA7!#O2GA7!#O2lA7!#?Z+;tO3O3SA8!#Nzg!sm%!#Nz~!#Nz'@aQ@bQ@cQ@dQ@eQ!#N/$!#MS$!#M@6!w7%!#7_$QA!#7`3!s9$!~q$1VO2SA:O2SA;!#M@0A;!#M@~!#M@2!&{W%SA<!#4C%0!#M@4Y!#47,]!#3{+p!&v'&!s:$^!#M@&Q@nQA4!#42,5!#42$0QA:!#427UQ@@QA4O1QA5O3!2F[-!#4'-V!2L#,QA<!#4,+G!#4,0=p+053!#4,~!#4,~!#4,~!#4,~!#4,9rO2SA>O3SA?!#4,H?!#4,m?!#4,+!#\1%[O2SA@!#48$A!#48hA!#48~!#48_!wB$!0</%AB!#484B!#48&!v4$CO2SAD!#481D!#48~!#482!'/4%SAE!#G5%s!#484Z!#48,^!#436p+06_!#48/<!#48,=O2O1Q2sQAC!#487VQ@@QA<O1QA=O3!2Xx/g05IbSAF!#uD%WQAE!#41+H!#410G!2I-/p+04d!x;0!#Z3:=cO3!#Xq,AH!sP=bO3!#X|3!sV,F!s/&!$064=`!$06'!#YQ4SAI!%ys8!#YM/3!#pL$AJ!#pb1!%ac+AK!#6`~!#6`X!#5t~!#5tP!$bz'3QO2O3SAL!#5qHL!#5qmL!&1M+1?O1SAMO2SANO3SAO!#5nH!-2wA!sm%!#5n=!#5jQ!#5d0!#5a$!#TA$4O2SAP!#Rw%5!#jZ+AQ!#TG54!#TG$@|O2SA!0&D%AR!#j2&AS!#5u,R!#j2,AT!#6^24!x+$SAU!sj&U!#6^4UQ!vt%V!#6S'7Q2<QAVQAR!#6SI!#6G6!#6A>[!#40&W!#CS%R!#6A%!sF,!#6='_!#CE28!#63,E!#63,G!#CE$RQAMO4eO8!2WF$!#60%WQ@@QAEO1QAGO3!2WV2!#6,'XQAW!#6,+I!#6,0!2c#0p+04i!x\0!#4D,!#3`~!#3`~!#3`~!#3`6M!#3`$Y!#3`HY!#3`mYQ!#3M$Z!#3MhZ!#3M~!#3M$APQ!#32$!~]%!~J8!~#$[!~J&[!~J5[!~J&\!~J2\!~J}!'Ge%SA]!~J&N!~J1\!~J-`!#AW2!~J/W!~J-X!~J%N!~J8X!~J$WO1QAXO3!2f22!~J+YQA]!~J,J!~J1^!2jX$!#[i~!#[i~!#[i~!#[i~!#[i>w!#32$!$'rHA!$'rmA_!#32%!$'WhA`!#NI~!#NI_wO2SAa!#3E%a!#3E4a!#3E%b!#N>1b!#N>~!#N>2]!}Z'c!#A0%x!#N>4]!#3[,a!#3V+p+06`p+06!s:$b!#N>/]!#3e,^!#N>$x!#3e7YQ@@QA]O1QA^O3!2v`&g05K1SAd!#3c%ZQAc!#3c+K!#3c0e!3-Y%p+05;O7!3-r$!t+&Z!t+$cO1QAeO3!3/&+!t$+[!v16^!t$'f!tB,L!tB1g!$OH$p+05@!tA2[!tA$fO1QAgO3!36b&p!3@3%7\!t?6_!s}'h!t?,M!t?1ip+02F!#P^5!#OS5c!$Xc+Aj!sM=b!#Oz7!#BSo!#6iO!-Y%P!#3p@a!~s0!sSA!$Nj%!-K>,8b!&zfM!#?O?!#Ks$3O2SAk!#Ks%4!#Ks$!wd$l!&'Q&!s@$3!/Wf$Am!~|$m!#x<%4!x7%!1dD%1dQAn!$OU&f3!/T}$2!#z1$!#?GP!#M9-!zM1`!z3'o!tB,o!~|&=O2!#?W0`!~z-d!~f$p+06c!-V'&O5!+j217]f!+k$8!|L%\!|L$hO1QAiO3O2g05L?!s`'!tU$dfN!$O-,Ap!#YZG<o!#Y00!%~,3!{TE!zF:?x!&'s1!{pf@\!z<f2;Q?zf3O2QAkQAl!x\&An!y>S!$a$&a!$a$%!xk/a!xk-e!xf$p+06d!xk'!t^,!$9G;@O3!&1l+!&&eW!$Z?-!#DAC@^!vvP!vp-@?!#V{%!#<4$6g!}U&!&6P$!#V3'!vt@!$Yt7aO!$Yt+!vn4b!',V&O6g05MO!#9]+]!|7$oO1!#9%%ApO2O3QAoQApO4!sK&^Q@@!~?6!/M5&1!#9e+O!#9e-O3Q1DQ19Q@pO1!uB%Q17!#de'!}w%1kQ@F!$Yo/c!u@-c!$Yi$Q!s}-3O6SAqg05NX!#r>$f1!sn9d!sn-d!sn%!%9r-3!sS%g05OiSAr!sX+SAsf!wt$!,Zi+!,3?$5Q:SAtQ;_!sz&f!$j@$g05QX!tD,!293'7fO1!#4%%S0SAu!&3/%R!%=7,1SAv!u%0!sy%3SAw!$o}0SA!tW%!%Ch$T!,-m&_f!uV'g!u0%yQ1dfU!#5--z!t-0gO1f2O3SA{!$q,2EO2SA|!'KE%!s3$}!$xl'!u|&k!tQ,!sP$!tT&!v1/!t-%2QAtg05TGSA~!&@u+!tq$Q<R!sQ-!-~g%Q!v;+S!v;/Q!tt8!td+;]f!w0/!'J#+!s=03Q;_!sN1SB0O2QAy!'J7-f!+1m%7!'g8$!w-1f!yQ$X!vt-B1!vt0jO1f5O3SB2!t~6!vG9!sY%2SB3QAtQ!vE/j!vE1jO!&D<&!vF/V!vF0!tF8!,9S+f4!sr&iO1O3SB4!&~b/!t/$!{S$!ul,dfZ!ud/!&]@$SB6!uB9l!{n%!u?3l!sc%7!uB,l!uB+SB8!uE/X!{z0B9!v|0!t,%3!uY8i2V2H!31u$V!y,$2!#?w+!vm/!&H''!vm,!u{$LQ1`!s+$!uq$!uW1f0Q!tt$!t]5!uW-3!z`=Gg05Td!tX,k!xG%`!tm0k!tm1k!%#y%!vg0!sJ$O3QB7!'Nf&!sg-m!sg1!1x%%!#31-df]!x;/:!zT51`QAtf1!wo,o!vD&SB;!z61[!wo1<!v80o!v8+o!v8<f1!u40!1qt$<^!tF4=!'QF%!s>1Q2<Q1k!t3-2QB;O3SB>!u2+80!sj+?!'R5+!sA%1!sA+@!sp/81!v8%A!vS0a!vS/B!{h&C!vV5Q1`!,SU$!vD,!,VJ+2SBDO1SBE!vG/83!vG'83!}H%F!vJ<!u1'2!u1+!-:c&2TQBD!te&!,Sw$!u3-b!u3,!sI&IQ!#7w3!s]/BI!,Bv,!&O>,2_!&M|-a!s8$!&O>22_!sG,!ux+!&G4+!t-&Q2T!sC&`!$|<,!u`&`!t?,`!t?/b!s8$!t?+!sG$a!sG/c!s8$!#7Y/dfd!ut2!tI,b!tI4SBJf!&J4&c!t$/fp!3Dg$!vK%p+02e!w+07|!t&2f!xd/K!w=&LO3i2W3c0s!vz$WSBM!$z8%!s^+e!s^/N!te%2fg!,\E$X1B!s_$Xi2Y1A!s1$Y!$|D$!,Z+'10!,Nh$000i2Z2H!,a@$Z!&Kz3`!vt,!wO+2!&H80!sO%a!v|,!sO&a!sO&Q!vK%!sO'c!vK,!sO&d!sO'!zb&!uW&!v&%OQBMQ1!%_I\!#a-$73!$0g%?I!&KQ$3!%_'+!%/7'8nO3SBPQ?IO3SBQ!#Tn'!%_%H1dQ8PQ2t!y]'!u6&R!${b$2i!#AY%!#Dz-!#Hr$!&KP$f!%_>'!su+BNQ!se'B!#GI-!,mN&1dQBK!sI$SBS!tW,A}!y=,g!zy2SBT!~-3L!s`+f0Q!sE-!z/%BL!zl%BS!sf$g05UFQBK!u[/3O6!uX%!{6%!u[1f0!&Rs%Z!z[%!zV%!zQC!zK,!&NH'1!&NH0TQBH!t`+k!#5'$!%b`C!'W=9!yV@8n!'\x06!%bq;!~C&EQ2=O3!'U^'!%b}/BEg05VLSBUQBD!%@r,!#8q9Q1!2WQ$BEQ!#8<9ei2[2H!%0p$[!'b^'k!#8N+O2SBV!,dPC!$0A51Q;T!$020!$0>/BW!#WYC!vt?;nQ!$xt+YO2SBX!|}'!#SVB!#XX8!/'qBBXQ6!/6l88_!#TDI!&\K3!w1$f0O2Q@?f4!#T'9!&\3+!#:r-!#=o-4!#=o'!4Bs%!#9Y%Y!#T]38!1q@%!s2'f1p+04!'[,2!yc<{!ycC!y],!'Yd-1!'Yd:i2\2H!}b%\!z:%?!#C$+!#E#$B=QB>Q!#B3'B@Q!#Ag'!tu9{!#AM%!tt=f1QBG!{8=!zWbBXQ8N!']],!zLY!#:0@|Q6ZQ!{W,!,m-0!zL]?f!%FG&{!zLF!yu%!ya+!%AF,!yp$5!yp0SBZ!w|A!#4XE!#4R,BVQ!swE!zls!zf,!sUH!#Q`+k!#Kh'kO!#ZX$W!sA-O1!#:s%Vf5f0f4O7i2]2Ej!s:$]!'lX&B4O1Q;]!s]&!#Tv%!'yX+!s=/3QB3!,hy$!t2+f6O!,hx0!s@%lO1f7!#FD/!#Mn,nO1f9O3SB[!#>7%\!w-/f1!#T#2!#Mk%R!}x-!#S|&]!#Km-Z!#EO-^O1SB_QB[!#VI?!sy&mO1f8O3SB`!#eq5>L!#e[1SBa!#:DE!s6+k!'dO0!$Cn/!s[58]!'dtcBXQ!/K|'>nO2SBb!#3:I!#?lVBbQ8`!#3:+!'pU,!#37K!#g{38!#Z[%f2f!w6$c!#@B+4!#gpC!z28oO1f:O3SB!#IH$!~76!z0/!#T9'!~F$<QBd!y\9:!sV,f1f5!#4B&!uE$!'vI'B`O!%NE&B\!#PO+!{[0Q1{Q!{3$!zq=!#3[$!'mR21!,kP:i2^3N!~J&^!s[K!39C-!#b;$!,aA$6!vs-!u$$B0Q1dfT!#VQ-eQ!#fc3Bf!w3+Ax!u='!#ht'XASBg!t=0!vl&fO1QAvO4f1O3g05YY!sK:f!sM$5!tl/Bfg05[5Q1bO1SBhO!xv-!t:>uQ2i!#i,2!sF,O3!#[k-!te%QBh!uC&!tH'!#kr1f!#AE+!st$Bef1O4Q!ta1!#kk$!#jB%!sy'!#7X$!s+$2O9i2_2Hq!s4$_i2`2M!s2%`Q17QAq!#n9+!#mI&AsO6!|&-`f0f1f>O2!sP5!tQ/c!uR$6QBU!#6I%P!#6I-iO!#6+&!vH5d!vH+d!vH3!wV$i!#81%!-mb,4Q!s_'BjO3SBkeQBkQ;Cp+02Q!#O{,!-:U&!s>13SBl!|d$l!sK4R!sK/m!sK$mO1!&,Q5!%y~-!%p,+BnQ2:ftQ!%fE4A!&R66!%f6&g!%f6<Az!%f6?U!%f6Bg!%f6HgO!%f6'Bo!#T;,!%f6?UO!%d<6!#uj4!#q?$BpO!%vZ;V!sp8B!%ib6!%fP0gO!%fP-Bq!%\9%g!u30!%fP7!uh$!%fP:Bq!vS8Bo!%ovEO2f5!{w%6p+07!,Fq,p!#r+/3SBr!#b5/T!#_Q-V!s8$O3O2SBs!#\y/T!sJ,!|x&T!#5n%O2SBt!sB&!+?I+3fU!t2,U!t2/W!s8$!s^%u!$#7;>FQ!'&k,H!'WuI8\!#@A1!#Se,!#@$_!#S\%gO2SBv!+-]/SBw!#SeZ!'3GGB!%8+&!%grJ!/eb%!tn,x!#@[Z!wv%!+<b,SBy!/b}-!#z`$Bz!xI+!-7++3!$%mD!y0$W!'1h'WfYf3f1!#?p/\!#di3U!y],!zE&U!zE-{!#Z3I!#Z,'!s</;T!#Z'0|!+=c0!yaO!y%\!#^t@mQ6Z!x~,!#RBj7MQ2;Q>Mf2O2!#YhJfY!xX,!s8+!wV%W!wV&!xB%!x@8!'2$9!#3e&!t$+g05\?SB!'k|&{Q1cQBnfv!#;/51dfW!#79-~O!#;><i!#;><B~!&H>$C0O!#;A9W!#;ABi!#;AHi!#;A+C1!#;AJWO!#;AH!34~$C2!#;A<X!sp8C!uO9!#;A-i!#;A/C!+|/%!t@%O!#;A?i!#;A>C3!vS8C1!&+9FC4f7p+07ep+07d!&+6?!&:D?1!&Jn-!++L%SC!3[u5!s$5SC!06U'lQC!06U%C7g05]LSC8!+Wj+!'U3+q!xn$!sN$9Q!++S$44O1SC:!u2$UO1SC;!sS&C:QC;!sS&<g05^>SC=g05_aSC>g05aDSC?p+07cQC4!&,3+2tQB1!{8&@Q!#7x%LQ;aQ;_!#]o%SCAO1Q1{!&S@+LQ!+{x%LQ;af0!sD&!s8%f1!%kR$CB!$8S&!s<$0!s<$!s[,1!sy+1000SCCQCB!sD,2!sD0g05bgf0O1!-QM8!td$GQ1LQCCpB112Gf0Q;_!{U$dfY!#yV,!u]%D!$&S%!$A$&!tD&!-RY%SCE!ty%Bc!u7-2!sC$3SCF!sU,!0wP$CG!sU$!u>'HQBc!sI,3f2O2SCI!sI-g05cI!-Sl>!uE$!%v7%SCJ!tv&C!+Vl$Q!s+$JSCKf0!x&$5!uK&LQ2=Q!#AZ'?vQ!$O%:>F!$O%5SCM!#Au-!'~0CBx!#?OH!&XC%!+PV'CN!#9wB!~4$!'DQ%!x0&1!x04OQ!+Oy/!&X0$[f4!%pr'!'DH$!0xu&\Q2TQC@!$qW$CPg05ciSCQQ!{W%!$E=8KQ!&Z\&CR!'I4+!#EB$!vK^!$_q[?KO!$QNF?K!%g12CS!w9J!$6J'COO2Q2?QCO!$\m%!w/2Yf2O!-m`,!#38-QCP!#:Q'T!}x$e!sE02T!&8cAB1!#=+=j!#;~9C@!#<y:X!#<yBj!#<yHj!#<y,U!#<yJX!#<yI!3@Q$CV!#<y<Y!#;W8V!#<yCj!#<y0!-Q[%!t@%!#<y@j!#<y?W!wN9U!&8fDCXO3SCYQ7{!&8f&w!s2$!&8f6\!$1$%=!zF&O1SCZ!yl/g05e9SC[QC8!#`J%!&9$'wf0Q7{!$:73!sL&`!sL-1=!sL3O3SC\!z|0!t1%><!s}%sO3!s2'C9!uL%]!sU%!{|$P!#<O%CX!#<U,!$+H&!+k$,!#\+$C^Q12Q8g!#<J%!$HM%!#yu%1!$42,8P!#bO%=O3SC_i2a2c!#8{$!/nB'=!#M>&3O6!#\y%!#o,$!#a|&!s:+!sl&`Q;C!x_&lO1!-GA$!-p`'!s>03SCaQ4RQC!$Q1$!sK2m!sK+b!sK$b!#]1@!#]4$bO1SC!#]9+Cd!,`W$!~s51df\!{,/!&NC>n!#I0<C!&NC@\!#32Bn!#32Hn!#32,!&NCK\!#32I!37e$Cg!#32<]!}h9!&N@Dn!#320h!#32%n!#32Dn!#32?h!#328!&N@FO2SCif!#4x%6p+07i!,@t,!tK,!z9%jQ!#On'`Q1cQCdf|!yd6B:!yU>o!#O_=:!yU@]!yUCo!yUIo!yU-k!yUK]!yUJo!xJ%l!yU=^!x39l!yUDo!yU1m!yU&o!yUEo!yU@m!yU9k!#O\Gnf=p+07k!yX$!#O\H!s%8!sG-!,$4@!s$1SC!'F$,C!++p%Cpg05fASCq!+Ti%!+,H%WO1SC!0f1,C!0f1%CsQ7kQ!#OY$3FO1SCt!#OY,!0f1%Cug05g3SCvg05hVSCwg05j9SCx!|D$QCn!&t&,4!$MQ'!#OU'_Q!,#h$7<f~Q1}O!+^t&SCy!#L&%!#:<-O!s`02!%a|%81O!,#-$Q<SO2SCz!s`5!tI8f!0`{$!#ED$SC{O2SC|!tDD!tA+!#Ns$}!sW/CJQCK!&<0&!$Op$!sc%2Q!$$m,!$gMD>I!#I0'>I!#dOH!t5&8eQBz!#ca4f0Q1O!te&2O1f!zc$~!#K{0QC{QCQ!u$&!$Ge>!#gpPJ!0Dq0<s!#J5F2;Q2>!0D4%!+M'+!y1&D!#a:/!uQ$p+02Z!#J;+SD1O6!y6,0!y6&SD2QCQ!x{1!u_U!+PD,!uCI78Q!u%4!y8+p!2uF%!u0+3!#LH+_QD2Q!zV$D!&DW$eQ7<f}!,=E$D5fkO6!s7%2LO2SD6ft!sb/!#LbC1df!&ld,SD7!#:><80!#:><D7!#:>?^!#:>A!t%<!#:>0!x3%!#:>$D8!#:>J^!#:>H!tR$2SD9!#:><_!sp8D9!#:>B!y~%!w',!+-i%!t@%!#:>?!uh%!#:>:D!+-i8D8!#LyDD;O3SD<!/c5&D6!#Lr=!yX/D<!0&c&D5!sY:O2SD=!zi&!#L0+q!#M;2}f0Q2L!#M;:!sL/1}!#M;5D>!t16><!sW$7u!#M;$}f0QCs!uf%?!sU%!#M;&nQ16QD;!#M;,!1cr$!}c$!$2['CA!#V:%!#64'!0-/$D!4Ke%!$'6$!6zW&!6h00!sD&3Z!s`'!|S%2O!,d0$3!sz,!ux2!s>+!#9I'!$>C&!#9D%!$>D3!s>'3!#::/!sP$O2QD@Q!$>F383!sX'!uh2;_Q!%$t$2SDA!#dZ%O2SDB!ucN5!uc+5!uc25!uc:!sN$!$>9084!#H&&DC!#Pq%!sR,!$\h$!$7o'DC!/2_'!#_:46A!+%@,!&O++!#b^,DD!#w,78]!$R$/2!#v^L!$=DV;U!$>Z+1UO2SDEO!#c?%DF!,/%DDF!$=th!,,a'DGQBz!$=kK!yV+!yK$!,&h$2SDH!yLN6!yL+6!yL26!yL:!5ka$!#@b'6O1f1f7!#wv/!,'X60!$<O74Q!|E&!0AO-!{|-!sF+!#l/$!~u/1!1}5$2SDIO1SDJ!~x+4XQ!1|J$!u^/1!u^+1!u^'SDK!sq,!ua8!sQ$!$7N%g05k\SDL!&X`$8!$U4+!sK$SDMeQDMp+07b!,S>%@!#>68`!#:1-N!#>6=2!#>6=N!#>6?`!#>6B2!#>6H2!#>6,O!#>6J`!#>6I2!ux%!+/S=a!#<l8!+/SC!#9#$!w',!+/S%!t@%!#>6@2!#>6?!+/S8DO!#QNFDRO2SDSf@Q!0_g$D!-a7$SDTQ!,sQ,!s=%!0_g,DU!sE7!0_g'DV!sE7!0_g2DW!sL7!-b5&SDX!sE7!-^?&SDY!sE7!0_g0DZ!sJ7!-X[/SD[!sJ7!-Vw&SD\!sB4!-V{&SD]O2SD^O2SD_O2SD`O2SDaO2SDbO2SDcO2SDd!0_g1!sj&!0_g'De!tM7!0_g-Df!sH7!0_g-Dg!sH7!0_g'Dh!sE7!0_g'Di!sE7!0_g,Dj!sD4!0_g'DkO2SDlO2SDmO2SDnO2SDo!0,m,!#3y$D!#W]$!w8&p!0_j29@Q7<!sP%!sM'2SDqfe!#6{+!#EL-!ss,2f0QD!/qU6!0_X-Dp!0_X+DS!t0/r!,am%!to1!tC6Df0QD!/qW6!t#%DeeQ8GQDfQDo!up6>O3SDs!0_N59F!un,>O2SDtff!ui<!0_C$D!0E}5p!0_C1Dsp!0_C-DS!t+&u!ue0!0_F8If0QD!0E{5!sx,Df!uc%gQDn!uc6WO3SDv!0_>59K!uc,WO2SDwfg!uc<!0_3$Dw!uc9!0_3-Dvp!0_3-DS!t+&x!uc0!0_68Nf0QDx!uc9!sx%Dg!uc%hQDm!uc6~O3SDy!0_-29P!u`,~O2SDzfh!u`<!0^~$Dz!{'7!0^~,Dy!0^~+DS!s~&{!uZ0!0_%8Sf0QD{!zy7!su$Dh!uW%iQDl!uW53DO3SD|!0^y29U!uW+3DO2SD}fi!uW;!0^q%D}!uW7!0^q,D|!0^q+DS!s~&~!uW/!0^t9Xf0QD~!uW7!su$Di!uW%jQDk!uW52MO3SE0!0^l49Z!uY+2MO2SE1fj!uY;!0^b%E1!zl7!0]P%!s_%E!s7,!u]%!t&%2!u]/!0^e9]f0QE2!zj7!sw&Dje!z`6@O3SE3!0^]29_!z`,@O2SE4fk!z`<!0^U$E!0JE63!0^U,E!#8a$!z`+!s~$5!z`0!0^X8bf0QE!0J36!su%Dk!0^M0DT!x?%UQDd!ug6TO3SE6!0^P29d!ug,TO2SE7fl!ug<!0^H$E7!ug6!0^H-E6!0^H+DS!s~&8!ug0!0^K8gf0QE8!ug6!su%DU!s&%8GQDVQDc!u[6}O3SE9!0^C29i!u[,}O2SE:fm!u[<!#ZV$E:!u[7!0^;,E9!s5&!u[&!s~$;!u[0!0^>8lf0QE;!u[7!su$DV!s&%8GQDWQDb!u[6\O3SE<!0^699n!ub,\O2SE=fn!ub<!0;6$E=!#416!0^#4E<!0^#3DS!t4&>!up0!0;98qf0QE>!#4?6!s|/DW!s&%8GQDXQDa!uw57RO3SE?!0]z29s!up+7RO2SE@fo!up;!0]r%E@!up7!0]r,E?!0]r+DS!s~&A!ub/!0]u9vf0QEA!ub7!su$DX!s&%8GQDYQD`!xT6?O3SEB!0]m29x!xM,?O2SECfp!xM<!0]e$EC!u[7!0]e,EB!s5&!x?&!s~$D!x?0!0]h8{f0QED!u[7!su$DY!s&%8GQDZQD_!u[6tO3SEE!0]`79}!u`,tO2SEFfq!u`<!0]S$EF!}k7!#Ld&!ue+E!s:/!uj&!t0$G!uj0!0]V7:1f0QEG!}u7!sz,DZ!s&%8GQD[QD^!uo6YO3SEH!0]N7:3!uo,YO2SEIfr!uo<!0]A$EI!uo7e!uo3H!s:/!uo&!t0$J!uo0!0]D7:6f0QEJ!uo7!sz,D[!s&%8GQD\QD]!uo6oO3SEK!0]<2:8!uj,oO2SELfs!uj<!0]4$E!1#75Q2!0]4,EK!s5&!u`&!s~$M!u`0!0]77:;f0QE!1#%5!su&D\!s&%!uR5]O3SEN!0]/2:=!uR,]O2SEO!#t+'!uR5!0]#$EO!x>7!$nC,EN!s5&!uR&!s~$P!uR0!0]&7:@f0QEP!x47!su$D]!s&$!#?>-!#?D%1FQDSQ7jO2!up'!#Yy+!$M{+2Q1H!#_6%A!#_65BB!#_#=3!$1O=B!#_#?a!#_#B3!#_#H3!#_#+EQ!#_#Ja!#_#I3O1O2SER!#_#<b!sp8ER!#_#C3!#_#/ES!#_#%3!#_#D3!#_#>ES!vS8EQ!$7~HETQ7!-rJ%!xO,!-TN/Q!sI&3O3f0!sA9!-dV'!sd=!-^}'!sI=9O3!xx-!sI8!-VU7!va&2SEU!s\9!-T%1!xS'V!#s9+!sQ+!-T&-!sN$1SEWO!-jz,!$NF$0124!#^W531O3SEX!#uu-SE!#`x633O3SEZ!#f4,3SE!#`Y635O3SE\!v|&!sO&]!sO77O3SE^!w&&!sO&_!sO79O3SE`!#i',3SEa!sO7;O3SEb!w662!w6'cO3SEd!sb7=O3SEe!w<0!#hj$EfO3SEg!sW4?O3SEh!wB,2!wB%iO3SEjO2SEkO2SElO2SEmO2SEnO2SE!#`98AO3SEp!s<$8!%NU$!{@-!x&&!/th%!wn+!#{u'!#881!0f\$!#8h'A!$M77!x]-!#8I'p!s<1!#8P%AO2SEq!#8P/!0fi7:Uf0QE!#aQ4!#|h/eQE!#C>$E[QE!#`H52LO3SEr!v#/!#5;+!v#&SEs!#8w3Es!#zC/!v=%!#VM'LO2SEtfv!#;c:!$&d%E!1#w6!{U-!vG+r!s<1!#VW%!t4$!#a$/!0fv8:Zf0QE!1#}6!s|0E!#@}$E]QE!#a+6!zR$v!vG06!vG4w!vG'!}A'QEw!vG'6!vG51fO2SExfw!#?+;!0fq$Ex!vG76!vG5v!s<1!yh&!t4$y!yh0!0ft7:_f0QEy!vG7!s|/E]!vG%_QE!#ah53\O3SEz!vG08!vG4!0{:&!#49'QE{!vG'8!vG53\O2SE|fx!vG;!0fo%E|!vG78!vG5z!s<1!#_x%!t4$}!#_x/!#R_7:df0QE}!vG7!s|/E_!vG%aQE!#bX51XO3SE!0V>/!#:x,!#420!#7-'!#42:X!#420X!#428l!v#5~!s<1!yH&XO2SF0!yH0!0fP7:if0QF!0VX6!s|0Ea!v#%dQE!#c$51SO3SF1!v#/EU!yA+F!#7e&EcQF!'bp%QEc!|T/SO2SF3fz!|T<!0f4$F3!v26E!#Uz,F1!s5&!u|&!s~$4!u|0!0f77:nf0QF!#at4!su'Ed!uu%gQEj!uu544O3SF5!uu0V!uu,!$6o&EfQF!'e,&Ef!uu-44O2SF7f{!uu;!0e{%F!#`|6Ef!uu-5!s5&!uu%!s~%!#`|/!0e~8:sf0QF!#`|6!su%Eg!#My520O3SF9!ul0W!ul,!/}D&EiQF!'m>&Ei!#9Z-0O2SF;f|!#9Z;!0em$F;!ul7i!ul-9!s5&!#9L%!s~$<!#9L/!0ep7:xf0QF<!ul7!su$Ej!0ee2!$-A'!2{Y$!1[Z,EXQ32g05lkSF=!sK,SF!0W%$!sN,ZQ34Q!s<4\Q36!s<5^Q38!s<5`Q3:!s<5!#CH2!sH%!&2H$!sL,!#C2+!sF'!#GC&!#Bt&!s>%1!#G32eQ1GQF>!#CN$O3!x}7{O3SF!1{W$!x}&1J!#9+2F@!s_'J!#9+&F@!'m;&J!#9+42{O2SFAf}!y:<!$iO$F!#`m40!sw-!yA,?!s<1!yH&!t4$B!yH0!0h`7:}f0QFB!yH6!t:6!#Ft'!0d~+!sG&fBQ8G!&Jp$f@!6ZA3f@!&L3'SF!11n$!%GW&@!&th/SFD!sD2!'&@+SFEQ!6@W&f@!&N2&SFF!s</!&[/0SFG!sC0!&fp/SFH!t:3!'8`2SFI!sF0!'<52SFJO2SFKO2SFLO2SFMO2SFNO2SFOO2SFPO2fCQ8GQFCQFPfD!s1$DQFOfH!s1$EQFNfI!s1$FQFMfE!s1$GQFLfF!s1$HQFKfG!s1$IQFJfJfK!#Y14Kf@O1eQ8G!tz/!%KM3!zE%O6!'TS'f@!'kd78!|,%6f>fL!6Be0!s|21m!}#'!sz<3h!sI+O2eg05n:SFQQF>f@!#[/+!$I'+L!$H}&_!#V>,!$G#%!$Z;;!sJ%f4!$XL'!sp+DAQD@!sa&e!$>:%2!$o4,L!$>T/!$:=&!$JH04SO2SFR!sl+1!$s<%oQSFS!vO,!sD%O9i2b2E!,TF$b!$Kl%!+Sb6CdQCtO2SFTQ2:f}QD<O2SFUf>p+07l!$hw$kO3e!sc5!sX&f0O2SFV!sWF!t<%>=QC:!$a<%CtQ7n!#5c$Q!si6!u,A!so%Cu!sd$2:f|QCnO2SFW!$dV%!sn%jO3eODi2c2L!2]b$c!$I\&CjO1Q!%;t0Cd!sl$!$e?/CpQ!$cd$CsQCuQCvQCwQ!$biICy!%31-!#7B%!$a1,Cz!sF5!sm7|!smB}!%4@/2Q!%2&-CE!%4?$4RQBcO1SFX!%2%%4RQCFO1!sM'G!%41-FYQFX!s@'I!%4,/60`!%1hC!+&G%SFZ!t\&FYpB1!s>$1!s>$[!$cW8!$MP,!$cWD!$M+9>IO6SF\!$L,'F\!$csODGQBz!$K}'!$Ko4Q!$ci6D1O6QD2Q!$_O,D4!$|c%!$_:%!$_0/D=!$}$/D>!s51?!$|o0!$VZ+p+03Mf5!0Zj$!3HH/!vf%!$||&SF]!3HH<!sQ$F]O3SF^!sI&!&Wq+!$Md-F^O2SF_!%/g$F_!3HP>!$NO+F_O3SF`O2Q2<QF`!3HW/!u&32!u&1!5Vw=!#@Z$aO3SFb!u&AbO2SF!5W#%Fc!u&JcO3SF!5W-%F!5W--!%\B@!$~/,FeQETfA!$ra$6p+07!4nO%!ue-!4r}/!ub>5O1!s[,5!s[/O3SFf!uvAfO2SF!'n5%Fg!uvJgO3SFh!uv&h!uv0!to76!to/6!to3i!toAiO2SF!'o:%Fj!toJjO3SF!&A>%F!3^u+!#:35e!#qK%E!#qK51dfe!#mU,Fl!#qZ=7!#qZ<Fl!#qZ?e!#qZB7!#qZH7!#qZ+Fm!#qZJe!#qZI7!ux%n!#qZ<f!sp8Fn!#qZC!2[c0Fo!#qZ%7O!#qZC7!#qZ>Fo!vS8Fm!%`|HEp+08!/r?$8!4f7%!{>48!{>/!2T[03!{;@!sk/9!sk/9!sk3SF!6JA%Fp!{aJpO3SFq!{a&q!{a-!t\H:!t\/:!t\5!3^N%Fr!t\JrO3SF!3^U%F!3^U&!}=>I!}=9i!y8/t!}=>;!}=>t!}=@i!}=C;!}=I;!}=-u!}=Ki!}=J;!ux%v!}==j!{s9v!}=D;!}=1w!}=&;!}=E;!}=@w!}=9u!}=II!~F%!}=$!4^}%!{'E<!{'/<!{'5!6F0%Fx!{'I!t7==!t7/=!t73O3SFy!{a&y!{a'5y!6b3'8>O1Q3Y!#3_-!+\5$!sv%!4]80F!-`m$B012Hf5Q3H!&{Q$6!#4E0H!se,>!#4>3!tI/?!tI&!vk>!tZ/!15l0F{!vf%!5<M%F!5<M&!tl&2!tl&A!15u-!vc8HQ!uM%SF!6CI%F}!wY'!t{/@!t{/!wlN!u8/!15l/SF~!wg&G0!wg%G0!3AX'!u:0B!u:+!y4PHQ!vB%O3SG1!t0&1!xq-12!snL!tx$SG2O3!|I$!#KD$4f0!'_H$G2O1SG3g061ASG4!s;+2!u-4G3!tV&!57U&!#P#&!v@'!//H012Q6!&H2$4f=!#6[%BO1p+02l!3aO$!s:+!#Eq$!st2C!st3!zf1f0O3SG5!$'^&f4!su&C!t1%m!{?5!sF+!{2%!t<1D!t<4!z69G5O2SG!51#%G6!zv/!tR,D!tR%n!z}F!sW+!wk%7!t#&7!{++!tu1E!tu9!s9&!x'&6O1SG8!ws&8!zU/4f!$2O&E!tq%o!xT3!si%!t{@E!#gu%1SG!'{m%G!3J<&!,QZ-Fep+01T!#<}8t!#8x,G!%DA=8F!#<}<G!%DA@t!#<}BF!#<}H!,oR+SG!,DHKt!#<}I!,r|$G!,DH<3!,hn8G!,DHC8!,r|0G!,DH%8!,r|D8!,r|?G!,DH8G;!$qqFG>fTp+08Bp+08!,mJC!%m$=RQ!%leIG?!%D2+G?!,W%+uQ?PQ=4g062Sg0646g065Yp+08@QG>!,$L5!zv%!#Bn,SG@!zv>G!zv>@!zv@u!zvCG!zvI!,lJ+SGA!zvKu!zvJ!,ot$GB!zv=!,k|8GB!zvD!,ot0GC!zv&!,otD8!,ot?GC!zv9A!zvHDQ16!--48!s%+yO1SGEO1SGF!z<,Gp+01V!tF32LQ4P!y?&!,m7<!z0%v!v'/H!z0>H!z0>H!z0@v!z0CH!z0I!,r<,GI!z0Kv!z0J!,r<$GJ!z0=!,lw8GJ!z0D!,r<0GK!z0&!,r<D8!,r<?GK!z09I!#L#F3SGLfVp+08Dp+08C!#6&WR!s>33\O1!s$KSGM!#69,M!,rG%JQ7uQ7uQ=Lg067<g068_g06:Bp+08BQGL!#695!{U/I!{UBw!wP/!%1J>I!{U>!%1J@w!{UCI!{UI!,t\,G!%1JKw!{UJ!,t\$G!%1J<3!,pA8G!%1JD!,t\0G!%1J&!,t\D8!,t\?G!%1J8GO!{UJR!,B2=!#6Q-Sp!8J[$!-|8&!yq+!,q=&SGT!%I0$=KO2SGU!vv&!sK+O2SG!#796GT!zS;!,uF-GW!zS>J!zS>W!zS@x!zSCJ!zSI!,wM,GX!zSKx!zSJ!v[&Y!zS=!,pR8GY!zSD!,v|0G!1F+%8!,v|D8!,v|?GZ!zS9X!zSJ[fXp+08Fp+08E!-yU%GUQGVQ=Q!xb,!'HT/!s%%!%HR$>GQ>HO3SG\!&@6?5!s<1Lf5!%HE,5Q@uO!-wA/!sb9!s6+=d!sU$!s{1=f!s{2!&A0,SG]O4SG^!#{FCu!&`4v8aQ8`!-ua,6SG_!t6C!/Wx-!&IcV_!'$W+!%K7%TO2SG`Q6|!+}M'SGa!&Ckv!&,#$G!&p:'@wO7SGb!t9+=T!'cKa!+RK&!zR6!'?L&3f5!&|[,SG!&5J$2f5!%z7$G!/X:%f3Q!'|9$!#a;+SGeQ2;Q@}f9O2SG!'d>$}!-uz$!-uVC!%MX6!+PF5!#zc$!#X>$K!#[c&1O!$3q%K!&w~'!s0$!sL+!}C%KO1f8fLfOp+035p+04S!'c'&O2O4!,zm-!#9?&!#8W5VO4QG[O3SGg!~^07!-u9L!s%/!s;$!,DaHSGh!#BS,h!,c;+!%nj&2!/p%,2!/p%%GiQ7ug06;eg06=Hg06>kp+08DQGg!$2L,!&uG$!$4I5GS!,c4$Gj!#pR%Z!v36!-u/,!w1%!,|#$G!-;u72LQGk!s=8!#=D'L!#D7Az!#8]-!#{~>L!#<b=!#{~@z!#<bB!-$-H8!-$-,G!#{~KzO!#<bH!w,&!#{~<3!,y|8G!#{~D!-$-0G!#{~&!-$-D8!-$-?G!#{~8G!#{~G3O3SGpO3O2fZp+08H!#qp$G!$Y6+!yi4!zS/!-/P9!z7/K!z7By!v2/q!z7>K!z7>q!z7@y!z7C!-4UH8!-4U,Gr!z7Ky!z7J!-4U$Gs!z7=!-018Gs!z7D!-4U0Gt!z7&!-4UD8!-4U?Gt!z79r!z7L!/#c$6@NSGv!&5P:!#[&$!-bH+Gx!#61<Q30Q!#5x%GpO3SGy!{<&!{:$!&%I<!#U&6!-02>SG!/#Y,G!/#Y$SG{!#TZ&{!+_v+!#62'g06A[g06C>g06Dap+08FfcQG!/#003!#8B0!--G$G|O2SG!/#02!sQ2!-$w$G~O2SH!/#0B!-~sQ!+4r&A6O3Q>3O3SH1Q8`QH!|C$!'DlC!#An$!tY&!u7$!{d$df0Q2~O2Q>6O2SH2QH!'D['!#@>$!$sY'NO1!81:$!#??$Q1dQG!-~Z$Q>9QG!-~UL2LQG}!#4\7G|O!#4s?M!#4sA{!|n-H!&Yq5!#4s'M!#4s<H3!#4s?{!#4sB!-68H8!-68,H4!#4sJ{O!#4sH!zo%H5!#4s<!-1/8H5O!#4sB!-680H!0K/%8!-68D8!-68?H6!vS8H4!#4sIO3SH7!$w6&!$^v$[!s5$!$^P5!zq$G!/&a>!se$!%zF8!sc7><!sW'!%yx$>!sI'!$J8$!#KZ5!#Rx,!#Q7f!#PIf!#O^D!#Nm,;v!#Nm~GcQGdQGeQ!#N$01V!#N$tM!#N$3M!#N$'M!#N$'M!#N$'MO1f:fNfQp+037p+04U!#N$&SH!4J/,!#JK,!$'z+L!t;&O2SH9eQ!s&&p+03c!sH-H8O!$IF4H!sx-3SH!6+&%H!'dZ$O2SH;eQ!s&'!#:k$H7!#qs;RQ!#=_,H!z{$\!#6u5!tI2NO1O3!#7F7H0!s=8G~!s=8!#7t'N!#7tA|!#3o-!#|n5!#7t'N!#7t==!#7t?|!#7tB!-A3H8!-A3,H>!#7tJ|!#5`7!#7t4!#?:$H?!#7t<!--'8H?!uO8!#7t-!-A30H@!#7t%!-A3D8!-A3?H!&]s8H>!#7tKO3SHAf\p+08Jp+08I!#rhM26!#D_;H!/n1'lQHB!$%N-!#Vi$=!%sZ'!sN&!s7,!#E4$HCg06FDg06Ggg06I!tk$HQHA!#r_8!|Q2O!|Q<!#Dx4!-2w$HD!w%72LQHD!s=8!|k+O!|kB}!xf/!-GL6A!tV-!x;72tQHE!|k@}!|kC!-6~H8!-6~,HF!|kK}!zW8!|k5!w,&G!|k=!-6~8HG!uO8!|k/!-6~0HH!|k&!-6~D8!-6~?H!-;78HF!|kPIQ!-ih@zO1SHJ!|G,Kp!96;$!yy$!{=2P!#:3$L!|9,SHM!w+&HLO2SHN!zi6HL!{$8!{p5!-A5$HO!{p;O!s=8!{p+P!{pB~!wk/!#y>6A!tV-!w@72tQHP!{p@~!{pC!-E<H8!-E<,H!%O5K~!y\8!{p5!w,&R!{p=!-6}8H!%O5D!-E<0H!%O5&!-E<D8!-E<?H!%O58HQ!{pPTf^p+08Lp+08!%]S&2tQHL!%+T%!{;-UO!#SD,!vZ%!{q2Q!{q%VO2SHWf!#UX/!'s\Z!+}<+_!'sQ$!-SP'!4t?%oQ1;!tq%3!-SSV!44>$!-SL$HUO!'s2,QHV!'s0'HMQ?MQ!~B,!'ogC!#rmE!0RCD!#G&%!wH'!'oG/!#o;,!#4L&!~d5HNO4QHTO3SHX!xV0!#o;[!9OR$!s$ASHY!#?N,Y!#o641QQ1\O1SHZ!#o>+HZ!#?I%[!#o>$Jmg06LPg06N3p+08JQH!&qS-u!s+$!#o>5HK!#o>$H\!#o>%`!v66!#o>,!{$2R!{$%]O2SH^!#6q:^!s=9]!s=8!#7x4!-<E$H_!t,;_!s=8!#7x'R!#7x@p+01!-6d-H!&=h5!#7{'!-@O=H`!#7{>!t4%!#7~A!-@RH!uG%!#7~%a!#7~I!tN$!#5m7!#8%4!w6&b!#8%<!sp9Hb!uR8!#8%-R!#8%0!2pR%8!-@RD!x4>3LQHc!vV8Ha!#8%MO3SHdO3O2f`p+08!7jp$8M!#pb=HW!zN9V!s=8!{>5!-K>$He!{>;e!s=8!{>+Q!{>E!-Hg-H!/;&6A!tY-!v`72tQHf!{>C!-HjB8!-OKH8!-OK,Hg!{>N!-HmI!w6'h!{>=!sp9H!-IB7!{>0!-ON0H!-Hj%8!-OND8!-ON?H!-Hj8Hg!{>RjQ16Q!#qd7RQ!#I,-k!#8O<Q2uQ!#80%HdO3SHl!|6&!|4$Q!#pV-!,DI,!$]z0!#8u$mg06OVg06Q9g06R\p+08LfhQHl!#pd/2u!#9h8!-9l$HnO2SHoO2SH!%bn/1dQ2s!s_'!$_G>T!sm%qO2SHrO2O2!#q511!'R\;L!,i/3!#qEK!#qK'>O3SHsQ>3O3!,g1,YO!+7e/Hs!#CT,!s8$;U!sK&!#C@I!#d}-!uN,!#r,,!#=p%rO2SHtQ>6O2Q?}O!sC$Ht!ve+!0V4$!vC'!#da2f0QHq!w0-p,1pO!0h8'dQHp!#rU'Hp!#rUNH!'az52LQHo!s=9n!s=8!#6u4!-OA$Hu!#6u:u!s=8!#6u'S!#6uD!-5$-H!$wz6A!tY-!~?72tQHv!#6uBB!#6uB!-NvH8!-Nv,Hw!#6uM!-NI8!#6u4!w6&x!#6u<!sp9Hx!uR8!#6u-!-O;0Hy!#6u%!-O;D8!-O;?Hy!vV8Hw!#6uOO3SHz!#sk0a!#sk?!#4j<!#5D${!#l&$|!#t9Aa!#t9=!sc2!#t9$a!#t9/!sI$!}t$PQ1!#p{1!'aEE!$Ga4!$H$'G!4NdD!$Ct]!0:rOA@O!'Iu'H}!#v/oH}!#u?^!w93!$u1,f0f!{L$!,nz%H~!$tm&!#uW$!sP/3f4O2SI!8>r%I0!$v@'!#uWP!''R$!#u?$!-O]'!s0$Hn!z]-f>fTfW!,4u&SI!2uj,H!7\R%H!7\R&SI2eQ!s&&p+07gQHmQI1!#tr,!#>w$HmO1SI3!u7&!5[~&SI4eQ!s&'!#>n$HzQ!&v\OUO!&v\%I!7/%$!$}wGZ!s`'!#7]$UO!&mQ0U!&jn2!$x/E!sj$SI6O2O1SI7!#?d'!&w+'TO!&w+8!s>&!&w+,!sP'O2QI5Q!&w+4VO!&w+5!&vjOX!uq+X!uq'SI8!t,&X!utV!sm&SI9O1SI:!&w=3W!u%&SI;!#~3/!'u64!'Vw$!+u<8!#4N/!#4D/3!s6'kf3!'n^/3!sO;!s6,L!%]m$!sQFAJ!%^@%!'v3^!+75-3\!#:P$]O7SI<!$V#YI<O6!$U0_=!1-y0!sr+8bO!+|Nd!#I?%f!%jD'f1f3!$SO,!s;&3Q2=O3f6!#5%K!&y<<`!~fRY!{s+Y!~f2Y!{pV!sj'1SI=!&y^$!#6n$Y!#6n'YO1f1fZf]!+~>'B0!'#},I;!1bJ$3YQ3HQ3Y!u\6!5ak$!uWE!$<k'!uODQI=!#4`%HQ!%4>&I9O!#36,p+05Z!#Ib+!#3z$HQ!#3<<QI:!+:D:0!+9g;!vJ%TO1fX!t:2!%dh-!5zP%!&|>0T!%dk%!xl-!&|87T!x]+T!v42T!x]9HrO1SI>!#BG+!%tp'TO2QI>O3SI?eQI?p+08F!#eL%!#H232LQI!$vk5!#T:'!#DU$I6O2SI@!#L99I@!s=96!s~;!#M@1UO1O2SIA!t,;A!s=8!#M@'U!#M@D!-A3,SI!&F[>U!#M@<IB!#M@BD!#M@BU!#M@HU!#M@+IC!#M@M!$&[5!#M@7!w6&D!#M@<!sp9ID!uR8!#M@-U!#M@/IE!#M@%U!#M@DU!#M@>IE!vV8IC!#M@QO3SIFO2SIGfcQ!&~p$I!2r/$SI!%u[$!~9%H!s=%!&~p,II!sE7!&~p'IJ!sE7!&~p2IK!sL7!&~p'IL!sE7!&~p'IM!sE7!&~p0IN!sJ7!&~p0IO!sJ7!&~p'IP!sB4!&~p'IQO2SIRO2SISO2SITO2SIUO2SIVO2SIWO2SIX!&~p1!sj&!&~p'IY!tM7!&~p-IZ!sH7!&~p-I[!sH7!&~p'I\!sE7!&~p'I]!sE7!&~p,I^!sD4!&~p'I_O2SI`O2SIaO2SIbO2SIc!&E]1cQIFQ1!&~p'Id!&~p;c!sM+2SIep!:SR$!tL'!#]M,!sv-2f0QI!4_MBId!&~s+IG!t3/!5Ce%!tr2!tC6Df0QI!4Ko6!t#%I!&EQ$IZQIc!us6>O3SIg!&~s>c!&}m$Ihp+01J!ul<!&~v$I!3yD4!&~v3Ig!&~v/IG!t/&i!uh0!&~v<Ii!uc5!sx,I!&a`$I[QIb!uf6WO3SIj!&~v>c!&}p$Ikp+01K!uf<!&~y$Ik!uf9!&~y-Ij!&~y/IG!t/&l!uf0!&~y<Il!uf9!sx%I!&GX$I\QIa!uf6~O3SIm!&~y;c!&}y$Inp+01L!uc<!&~|$In!{47!&~|,Im!&~|+IG!t%&o!u]0!&~|<Io!{&7!su$I\!uZ%]QI`!uZ53DO3SIp!&~|;c!&}|$Iqp!:Z}$!uZ9!'##%I!'1]7!'##,Ip!'##+IG!t%&r!uZ/!'##=I!'1S7!su$I!&IG$I^QI_!uZ52MO3SIs!'##=c!&}{$Itp+01N!u\;!'#&%I!'1U7!'#&/Is!'#&-IG!t,&u!u`/!'#&=I!'1S7!sw&I^e!zi6@O3SIv!'#&;c!&~&$Iwp+01O!zi<!'#,$I!'1I5!'#,/Iv!'#,+IG!t%&x!zi0!'#,<I!'1C5!su&I_!'#,0IH!xE%IQIX!uj6TO3SIy!'#,;c!%%\$Izp+01P!uj<!'#0$I!'1S6!'#0-Iy!'#0+IG!t%&{!uj0!'#0<I!'1S6!su%II!s&%8GQIJQIW!u^6}O3SI|!'#0;c!&~0$I}p!:c2$!u^:!'#3$I!'1Z6!'#3-I|!'#3+IG!t%&~!u^0!'#3<I!'1Z6!su%IJ!s&%8GQIKQIV!u^6\O3SJ0!'#3Bc!&}}$J1p+01R!ue<!&SU$J!'1f5!'#66J0!'#63IG!t7&2!us0!'#6<J!'1p5!s|1IK!s&%8GQILQIU!uz57RO3SJ3!'#6;c!&~6$J4p+01S!us;!'#9%J!'2,6!'#9-J3!'#9+IG!t%&5!ue/!'#9=J!'2,6!su%IL!s&%8GQIMQIT!xZ6?O3SJ6!'#9;c!&~9$J7p+01T!xS<!'#<$J!&O~6!'#<-J6!'#<+IG!t%&8!xE0!'#<<J!&O~6!su%IM!s&%8GQINQIS!u^6tO3SJ9!'#<@c!&~2$J:p!:gk$!uc:!'#?$J!'2+7!#M3&!uh+9!s:/!um&!t3$;!um0!'#?<J!'267!sz,IN!s&%8GQIOQIR!ur6YO3SJ<!'#?@c!&~5$J=p+01V!ur<!'#B$J!'2<6!#O['!ur+<!s:/!ur&!t3$>!ur0!'#B<J!'286!sz-IO!s&%8GQIPQIQ!ur6oO3SJ?!'#B;c!&~B$J@p+01W!um<!'#E$J!'297!'#E,J?!'#E+IG!t%&A!uc0!'#E<J!'297!su$IP!s&%!uU5]O3SJB!'#E;c!&~E$JCp+01X!uU<!'#H$J!'236!'#H-JB!'#H+IG!t%&D!uU0!'#H<J!'236!su%IQ!s&$O!&M;1!'#H$IGQ!'#H-I7Q!#y9$!t2&!'#A&d!#`D4!#hxEVO1O3SJEO2O1SJF!#a27!#bz-JEO2SJG!#as9JG!s=9E!s~;!#bz1VO1O2SJH!t,;H!s=8!#bz'V!#bzD!-g>,SJI!#_H5A!tY-!#^D62tQJI!#bzBE!#bzBV!#bzHV!#bz+JJ!#bzME!#`f7!#bz4!w6&K!#bz<!sp9JK!uR8!#bz-V!#bz/J!4:9%!t@%!sc5!#bz-V!#bz>JL!vV8JJ!#bzSO2SJ!2aa$!'&k+!2_83Q!sI&!'&k6!sA&!'&k+!sd<!'&k+!sI<!'&k+!sI<!'&k8!//n&JN!s\9!'&k2!xa&!#~x,!sQ+!'&k/VO1O1SJPO!'&kD!#`C$31O3SJQ!$%@/JR!#a2533O3SJSQI7O3SJT!sH75O3SJU!vu&!sq&V!sO7!si$W!v{&!sO&X!sO79O3SJY!#m0,3SJ!#d#63;O3SJ[!w/6!/VC&J\O3SJ!#c[63=O3SJ^!w50!#ll$J_O3SJ`!sW4?O3SJa!w;,U!w;%bO3SJcO2SJdO2SJeO2SJfO2SJgO2SJh!#d,7AO3SJi!s<$8!#xD-!ye$!w{&!'&d-!tg$!t_'!#;T1!'&d-c!'&d@U!#@~/i!s<1!#;l%AO2SJj!#;l/!'&d<J!5/G4!$0p/eQJReQ8GQJTQJh!v#52LO3SJk!v#/J!4Oq2I7!uq;!$=//c!$=/:I7!uj-k!s5&!#YU%LO2SJ!#aJ/!'&$=J!#aJ5!su&J!'Vw$JVQJg!x]6fO3SJm!u\/!#42,!uc%SJ!'&Z&!|V+QJn!'%y/!xs%!xW+!yz$op+01[!#A`;!'%|$J!51=6!}e-!v<+m!s<1!y$&!t7$p!y$0!'%|<J!5156!s|0J!'U1$JXQJf!vJ53!}g$q!vJ08!vJ4r!vJ'!#3Q&QJr!'%|/!vJ13\O2SJsp+01\!vJ;!'&#%Js!vJ78!vJ5q!s<1!#bx%!t7$t!#bx/!'&#<Jt!vJ7!s|/J!'S#$JZQJ!#Gu6XO3SJu!vJ/!#:4,!#3M0!#6I'!#3M:X!#3M0!'&#>!v#1u!s<1!yK&XO2SJv!yK0!'&#<Jv!#3M6!s|/J!#mx$J]QJd!v#6SO3SJw!v#/J!6?4+Jx!sX&J\QJx!v/&J\!|Z/SO2SJyp+01^!|Z<!'&&$J!5506J\!v--w!s5&!v#&!t%$z!v#0!'&&<J!55$6!su%J!#hz$J`QJ!#sZ544O3SJ{!ux0!6CH+J!52S&J_QJ|!ux'_!ux-44O2SJ}p+01_!ux;!'&,%J!#aA6J_!ux-{!s5&!ux%!t%%!#aA/!'&,=J!#aA6!su%J`!{j620O3SK0!uo0P!uo+K!2qz&JbQK!,HR&Jb!uo-20O2SK2p+01`!uo;!'&0%K!{x7J!#l,,K!s5'!#9T%!t%$3!#9T/!'&0<K3!uo7!su$Jc!'&0;UO!'&01JQQ32Q!'&''UO2SK!:|>1JSQ34Q!s<4UQ36!s<5WQ38!s<5YQ3:!s<5!#Bg2!sH%2O!'&'/!#BQ,!sF'!#F[&!#B;&!s>%!'&'8K4!#Bm$O3!x{7{O3SK!'2p/!'##$!#93-K!$c$'J!#93&K6!'&'/!#9302{O2SK7p!;9e$!y8:!'&-$K!'m-7J!#623K5!s<1!yF&!t7$!#b>/!'&-=K!'m<7!t:5!#F>'!'&-,!sG%!'}C$!'%s$c!'&-4c!'&-+K9!x-$!&}:&c!'&-0K:!sD2!'&-,K;Q!'%S'c!'&-'K<!s</!'&-1K=!sC0!'&-0K>!t:3!'&-3K?!sF0!'&-3K@O2SKAO2SKBO2SKCO2SKDO2SKEO2SKFO2ffQ8GQK9QKFfg!s1$:QKEfk!s1$;QKDfl!s1$<QKCfh!s1$=QKBfi!s1$>QKAfj!s1$?QK@fmfn!#[o4Kfc!'&-2cQ!'&-4!zH$O!'%2,c!'&-8U!|0$6fafo!'&-1!s|11m!}&'!sz<3h!sI+O2eQFQQK4fc!'&%GV!$Q|+!&zU,FZQ!&xe,!sJ%fWO!'&%6I5!sa&!'&%&UO1fY!{g&!'&%0!$=_&!$Um04S!tL+!{f%LQ!'%y'U!s?'!1kf%!'%s>Hk!%&1$KG!#`>%a!#]`4!$DY%{O1SKHO4SKIQHzO3O!-,'$8!3:P$8NO!'%h6!s~-1LQ16Q1{f0!t1&KIf0!+Q>3!s{Qg06T?SKJQ7uQKHf0!td8!uu%OI!u}&!#5E$_!$+o$KKp+01HO!:Jy5!%,<'!0D83!#a[$!#5p-Hj!$-E&KK!#5p6!sQ1!#O5/_!#O59O2O4QHj!uH$_p+08!:e+$8L!v18!t{-!w-4!u--g06UDSKLQ7p!$ed5_f0Q1~!+V?A!sO'!$f54O3O4!x@8!u5P!x;&!tq$!$fr$_f0QH[O3!s5-7uO!#^:%!t,6!x^&BO=!{_?<!{_&M!tH&]!xT64P!x%1I!x%1]!$jA;!2l',VO2!x9%I!t{$]p+08!3Ig$8J!{D9!t`,!x9?QKLQ83!wc6]!+[M9!#tI&!wk:!tgP!wk+8!w\']!w\&g06VKSKNQ=3QHCO2!wl+!t-3!wl'!wj>Gx!wj&O!tG&[!}@7!#mP0MO1O3SKPO4SKQQH7!tJ$[p+08!:tt$8H!uR9!t1,!#4V4Q!vO8!s{P!vO&P!v'&!sb3!#4Q7Y!$2W$KRp!;t9$!t/5!&'#'Y!#4QDGu!$4,&KR!#4QAGu!{N1Y!#4Q>Gu!uH$Yp+08!3Xq$8F!v+8!t{-!{>C!#4L7Yf0Q1@!#4LEY!#4LP!u0P!#4L4Yf0QGi!#4L'Y!#4L2!t,3!#4LGGG!{`&S!tH&W!#4L6O!+gr2GR!x#1W!#4O;!+hW%=K!1VT$KT!x:%R!u%$Wp+08!:&^$8D!{@9!tf,!x:C=J!wi6W!#4R8=K!wl<!tbP!wl+=J!w]&W!$y-&!#4H$=LO2SKU!wk+!t+3!#4KEFe!wi&V!tE&U!#97DGD!#i<0U!#i<:!2S7%GD!tl$Up+08!3jE$8B!ur9!tS,!#9&WUf0Q1A!$|v4R!wV<!tbP!#8}4Uf0Q?P!wV,4O2SKW!wV+!t+3!wV'i2d2W!0>Q$di2e2W!#H'$ei2f2W!%|m$fi2g2W!%N[$g!sP%!s+-!sp%fpB0!s8$012e!-@O'!-@1&!-@O0\!s+$f!sLHg!sL?212H!yf>Cd!yf&XQ!'KCGKX!'JO5SKYeQKY!'JV;KXQ!'J<9h3N!'J=%h!-0l&1121!,|/51i2i3EC!uH%i!uH>Bn!uH&Z!3yA$CYO2SK[f8p+07f!tM%e!uR9!sX%f0O2SK\!sW3SK]eQK]!u[=!sd$vQC!yk$^!,[1%!se%d!ue&j3C1!0DV$ji2k2C!&yO$k!-$W'rO1Q2SQBsQBtQ!7cx'2TQC!#6;&=O3O1fUQBuQ2!,nu&V!,nu-X!s8$!7gb-2TQC!/RH$SK_!sh&SK`f!,iR&X!se/[p+02Y!-Q;-ZQ12!ss0?L!tZ/SK!5&a$WSKb!,yZ%Z!#PH%!,y0,!s9$3SKcQ4RQK!-k6$!sF/[!sF&d!sF$dO1!t@02t!$-/$2!,B`,Q?BO2!v30!,sN,\!su&!#S[0!tx&a!#ZX&!1Oz7!s%~!s%E!:p;F!s$cSKf!v<$!'&]%K!4uc$2p-0f0Q;Zg06W5Q;Zn011240003!-My'!#3|&ESKgQ7n!6^w$6!sZ&QQ;Z!|H%!7VD$[!#4O$!x65!wS$!x4<ep+02]!-OT'!4xa'Ke!3[6'!x|+]!sn2SKi!zj&8g!0V8%4SK!6Rg'!,YY6CR!-wp%BO3SKk!+yH2Kl!,2jM!5,7E!%#U8BxO6SKm!sdD!5&v+!so:CNO6!%#GK!%#;&;[QBy!&SL+KnQ!3#W+tQ!/'d$!wu2!-QZ-!%#E?!,v?+^!,Pw$Ko!s3$f1f:!x0$!-KE'2TQKi!,=O%m!s1%!w~0AjQKlO3!wUp!w9E!&YuCNQ!6Te'!x,NCS!&0zM!wn-Kn!2yC$3d!%7t$=k!2,o&!%8Z$!wv%4!{}4!'Fy%Kp!,1N%!x$J!ws-f5!wu%!tm%:O3!}V&I!#=LBf\!-ZXQ!,|:$B{!uL&!,|=$V!#:}+!,Wi%V!,we%Q!#:g$!sO'X!#:g+!sO&Y!sO'!#3C%!-E_%!zL%qQKb!#3\-Q1dQK!0ph,SKr!,X>$!{^$!#3Q'!#3T=<oO3QKk!%60H8]!/b2:!{CC!zyF!%CmU!26/$!,-/'!0lG1!|1VDEQ8`QBP!|1J!&e7@mQ!0S~/Ks!#5eB!%q|FVQ12QBQQ8nO3!1FH$!-`@0!&;[S!%6j,7M!%6R+2;Q>Cf!-n]'f3!5=d$!zE%tO3!{%%!sG,!zN,2if4!zC%!~5,!zR,!#72D!~61!/1F-f]p!;=U$!s/&f7f[f1f2!%5\&!#=I%Kr!#=<+g06X0QKr!--<:!#7<C!w|-!zwQ8IQ8o!0?>D!#7X@!1LR'RQ2B!#AC$uO2Q6ZQ!-ky,!%>i?QQ6ZQ?I!y6'7!#7kQ!xT%0O2!0iO$8p!#7e'KuQ1dQK!'>P-KvO!sX$K!'/c,O2!#<Y><Q!;m6$!;Bq%[!2E<$!0iE+2O6!#77X!-ji9!#Cc3fV!#Cb=!,^Y1BnfvQ!-%J1C7Q!-#l$C9QC<QC=QC>Q!,~q0!,~76!,}l'f!,}I$SKw!}-&!s<%0!'qA$!s[+1!s[&!sK%SKxQKw!sD,2!sD0g06YG!,~7FKx!wO$!,~7%!#N%$2!#wE'2TQC!#MO'Q!'q&0!#@[O;Y!,PvF;[Q<k!y;/!tQ%!wk%[!y{/y!#>c%z!tk$!,z^=!v>%CT!,H>0Z!s51\!s51]!,H<0!,nQ3C^QKj!#PE%W!#PE4W!#O-%{Q4RQK{!#PE3X!sF&|!sF$|!#PE2!#>?%!&$='!,nz+!#P=0Y!sm&}!#P=/4RQC_!#Jf%!#PB,3bO1SK~!#MZ/~Q!#M$1Q!#Lt>i!t/$!tc7e!}e$!#Ll5}!#Ll'B^!#?n+!#6}T!#G;f!#KND!#6A?7!#<Q8!#G0S!#Kl+if!&C[,SL0!#KgW!-cq$!#64$1f7!#66$!#Kd,B!#L0$Q<m!s1%!wF~!wFB!,_C<!#;gF!7v`E!2v%0!weG!w\,!3F1-!-1V$!#Kd'L!%^k%L!-^o%!%^k;!/$c$!wM-!3E|,!t>$!#K<00!#K<4!,yn14RQC`!-jc$!s?%l!$-\'!%;5&!s>03!$/-'!sP+!$/0$!s:%!/:Q&SL1Q!%[R-!sD%!:%}'!#38%!%MB%f1!%M2/0!%M2I0!%M2'0O!%M200!,JA9!sN$!%[3'!tb%!;FK&SL!7$v&!-j@4!%YJ%!s6EB|!$5|%!%Yj_b!-6S0L3!#3}C!#3r8L3O!-iG,I!#3QJSL!1;q&8gQ<kf!-O/:=SL5!%W~41`QDJO2Q!,NnH!$5i%1!-hR%!5_F&B0!%Vb,L!uN$!$S$$!x5+!$aV$!-gx;0!5TJ7!$ES'7l!-cg'lO1O3SL6eQL6p+07^Q2:fz!#q`265QK!%qN5!$l4&7m!$k-9Kz!s=84Pf[!$l%A!sy<!$l%0!}$+O1SL7!$l%If!2N>5!$k~6!/Eg$SL8!$k~;2!-%O8L8O!$k~A!-,i$!#BI'L9!$k~$!t@%O!$k~>!uh%!$k~:L9!vS8L7!'TsFL:O2SL;f;Q!%Ol$L;!%Ol$L<Q!$e\-!s=$!%Ol,L=!sE7!%Ol'L>!sE7!%Ol2L?!sL7!%Ol'L@!sE7!%Ol'LA!sE7!%Ol0LB!sJ7!%Ol0LC!sJ7!%Ol'LD!sB4!%Ol'LEO2SLFO2SLGO2SLHO2SLIO2SLJO2SLKO2SLL!%Ol1!sj&!%Ol'LM!tM7!%Ol-LN!sH7!%Ol-LO!sH7!%Ol'LP!sE7!%Ol'LQ!sE7!%Ol,LR!sD4!%Ol'LSO2SLTO2SLUO2SLVO2SLW!6VM-zQL:!%Oi,LX!%Oi7fz!%NY,LYf!$U58!sp-2f0QLY!$,,6!%Oc,LX!%Oc+L;!t0/ZQ7>!ti2!t@6Df0QLZ!$Ny5!s|%L!%25$LNQLW!ug3>O3SL[!%O]:fz!%NQ$L\fa!u`<!%OW$L!6{N4!%OW3L[!%OW/L;!t+&]!u\,!%OT<L!6S04!%OT,L!%1u$LOQLV!uZ3WO3SL^!%OQ:fz!%NE$L_fb!uZ<!%OK$L_!uZ9!%OK-L^!%OK/L;!t+&`!uZ,!%OH<L`!uZ9!su%L!%1]$LPQLU!uZ3~O3SLa!%OE7fz!$HN$Lbfc!uW<!$Gx$L!6Si6!%O?-La!%O?+L;!s~&c!uQ,!%O<<L!6SP6!sr%LP!uN%QQLT!uN23DO3SLd!%O97fz!%N3$Lefd!uN;!%O3%L!%Yu7!%O3,Ld!%O3+L;!s~&f!uN+!%O0=L!%Yh7!sr$LQ!uN%RQLS!uN22MO3SLg!%O,9fz!%M{$Lh!,\A9!sh%!uP$!%Y^7!%O#/Lg!%O#-L;!t&&i!uT+!%N|=L!%YY7!st&LRe!zE3@O3SLj!%Ny7fz!$BB$Lk!,[{9!sf%!uK$!%YC5!%Ns/Lj!%Ns+L;!s~&l!zE,!%Np<L!$vn6!sr%LS!%Np0L<!x,%=QLL!u^3TO3SLm!%Nm7fz!%Mg$Ln!,[v9!sf%!u^$!%Y>6!%Ng-Lm!%Ng+L;!s~&o!u^,!%Nd<L!%Y;6!sr%L=!s&%8GQL>QLK!uR3}O3SLp!%Na7fz!%M[$Lq!,[h9!sf%!uR$!%Y66!%N[-Lp!%N[+L;!s~&r!uR,!%NX<L!%Y36!sr%L>!s&%8GQL?QLJ!uR3\O3SLs!%NU>fz!%MA$Lt!,[j9!sm%!uY$!7&a7!%NO4Ls!%NO3L;!t4&u!ug,!%NL<L!7&d7!sy/L?!s&%8GQL@QLI!un27RO3SLv!%NI7fz!%MC$Lw!,[x9!sf%!ug$!%YC6!%NC-Lv!%NC+L;!s~&x!uY+!%N@=L!%Y@6!sr%L@!s&%8GQLAQLH!xB3?O3SLy!%N=7fz!%M7$Lz!,[v9!sf%!uR$!,cX7!%N7,Ly!%N7+L;!s~&{!x,,!%N4<L!,cU7!sr$LA!s&%8GQLBQLG!uR3tO3SL|!%N1<fz!%Ly$L}!,[f9!sk%!uW$!%X|7!%N'2L!7+q2L;!t0&~!ua,!%N$<L!%Y'7!sw,LB!s&%8GQLCQLF!uf3YO3SM0!%M}<fz!%Lm$M1!,[q9!sk%2f0QM!%X}6!#Mf'!uf'M!s:0!uf&!t0$2!uf,!%Mt<M!%Xv6!sw-LC!s&%8GQLDQLE!uf3oO3SM3!%Mq7fz!%Lk$M4!,[p9!sf%!ua$!%Xk7!%Mk,M3!%Mk+L;!s~&5!uW,!%Mh<M!%Xh7!sr$LD!s&%!uI2]O3SM6!%Me7fz!%L_$M7!,[I9!sf%!uI$!$uL7!%M_,M6!%M_+L;!s~&8!uI,!%M\<M!$u;7!sr$LE!s&$!$pi2!%M\$L;Q!,M~3!#X{$!%Mc0CiQ!%DB/7nO!%Bn2!sI&!%DB6!sA&!%DB'!sd=!%DB'!sI=!%DB'!sI=!%DB7!-\j%2SM9!s\9!%DB1!-^\%M:!%DB-!sQ&!%DB-!sN$1SM;O!%DBD!#Tq$31O3SM<!#`[,3SM!#Zt633O3SM>!#^],3SM!#ZX635O3SM@!v|&!sO&!#ZC637O3SMB!w&&!sO&!#Y|639O3SMD!#aT,3SME!sO7;O3SMF!w66!:xh%SMGO3SMH!sb7=O3SMI!w<0!#a;$MJO3SMK!sW4?O3SML!wB,m!wB%MO3SMNO2SMOO2SMPO2SMQO2SMRO2SMS!#Xb4AO3SMT!s9$8!%DF,!yi%!x#&!%DF,!td%!t\'!~;2!$Z0&fz!%DC?!vc%!~I+T!s<1!~P&AO2SMU!~P,!%D@<MU!~P6!sy0M!#G6$M?QM!#Ni3LO3SMV!uv/!yz%!uv-SMW!~t4MW!#j9-!v4&!#OB$LO2SMX!,df9!tA%2f0QM!7/m;!v>2V!s<1!#OL%!t4$Y!#OL+!%Ds<M!7/b;!v>+!#E2$MAQMR!y63fO3SMZ!v>06!v>4!#Ow'!}+'QM[!%Dw-!v>/1fO2SM\!,e59!tA%!v>$!#\a5!~5/!v>+Z!s<1!yV&!t4$!#\i,!%Dn<M!#\i5!sy1M!#CJ$MCQMQ!v>23\O3SM^!v>08!v>4!#X-&!#3s'QM_!%Dk-!v>/3\O2SM`!,ea9!tA%!v>$!7Zx78!v>5^!s<1!#XR%!t4$a!#XR+!%Db<M!7Z{7!sy/M!#A:$MEQMP!yV3XO3SMb!v>/!#:Q,!#3f0!#6_'!#3f:X!#3f,!%D\=!uv2b!s<1!y6&XO2SM!#]r,!%DY<M!#]r6!sy0M!7-y$MHQMO!uv3SO3SMd!uv/M!4%j'SM!#?U&MGQM!7nh%QMG!|9+SO2SMffu!|9<!%DP$M!#]<40QMG!uz-d!s5&!us&!s~$g!us,!%DM<M!73241!sr&M!&%&$MKQMN!ul244O3SMh!ul0!3m>'SMi!ul'JQMi!ul'!7'L%z!%CD$Mj!,W99!t+%!sx$!7^%6M!7'L,Mh!s5&!ul%!s~%k!ul+!%DA=M!7]v6!sr%MK!#G:220O3SMl!uc0;!uc,!,S~&MMQMm!uc'M!#8|'0O2SMn!,VU9!t+%!sx$!#\;6MM!uc-l!s5&!#8n%!s~$!#\;+!%D5=M!#\;6!sr%MN!%D5:7mO!%D51M<!%D5-7mO2SMpO!#En/M>Q34Q!s<4@Q36!s<5BQ38!s<5DQ3:!s<5!#BS2!sH%!%D51!#B=,!sF'!#FN&!#B#&!s>%!%D58Mp!#BY$O3!xo4{O3SM!%V?/1J!#8R3!%V?&!sA%mO1QMr!%D2-!#8R-2{O2SMs!,Y:9!tA%!y+$!%V96!st,!y3,q!s<1!y:&!t4$t!y:,!%D%<M!%V66!t76!#Ev'!%D%+!sG&f=Q!%D%';!%D%4;!%D%+M!8-I$!%?5&;!%D%0Mv!sD2!%D%,MwQ!%CN';!%D%'Mx!s</!%D%1My!sC0!%D%0Mz!t:3!%D%3M{!sF0!%D%3M|O2SM}O2SM~O2SN0O2SN1O2SN2O2SN3O2f>Q8GQMuQN3f?!s1$vQN!,GG%MwQN1!,GG$MxQN0!-R8$MyQM~fA!s1$zQM}!,K+$M{QM|fEfF!#R<4Kf;!%D%2;!%D%4!z?%O!%C,,;!23o8m!{|$6f9f!<y91!s|21m!|v'!sz<3h!sI+!%D%%Mpf;O2e!$:w+m!$:w9!;G#'L1!$:h-!00:'!$:e$L!}J%L!$:M$DI!%Bp%!$9C0!-q3&3SN4QL4Q!$5v'L!$5p%!,Fi${!$5N'2O!6mn0!$5N/N4!$5N%LQ1{!$5G90!$5G?!%Dq+7m!%Dq2i2l3ECN!s3$l!s+$!$y&;C;O2SN5Q!$xxGN5Q!$xo4e!t%;!,G`/;!,G`+!si6!trA!,G`%<!sd%!$yY8m3HNZ!sm$mi2n3N!$yZ%n!$|MDo2EC!s2$oi2p4Hcn!9K9$pi2q5Hcnt'!s5$qi2r2M!$|u$r!s+$Di2s3HA!wZ%si2t2W!9L<$ti2u2W!9L6$ui2v5Hnex!s{%vi2w4HslD!s4$wi2x4Hsl!,Ld$xi2y5Hlen!${p$yi2z5Hwork!s5$zi2{4H!sn'{i2|5Hbas!vX%|i2}4Htb!xZ%}!u6%!s+$!vr9?!%%4%N6Q2:f`Q?tO2!0gh%PQ@@Q?nO1SN7!0gT&!#9M,?tQ65!#H0&`!s2$!#9T4O!/aV$7!%IL$7!%J58!tJ&f0O2SN8!tL+!tD,!%/]/f`f0Q65!%/A4!t8I!t/7!2Vk%<O!$E5$!sm2!v\%OD!vd?!47u%N9Q2:f^!$?=5!%=k1?a!v[-^!v[:!$=}/?aO!2y=%!2cK$!tn%!%Hd8!tU'!%3Y<65!%=E7f^!vz8!#i;+!%3[8!tdQKJQ<O!%<y'!tA$<OO3Q!4'&$7xO2SN:!%3X&!t%7!wW&!%<x+7<f\!#[I$N;fR!%BO6!3&^$\!$C_5!w_3Y!#]-&N!,h,6!$Sk'O4Q?!4QX'!2u|$!to%!%HQ8!tN'!wX=1A!wX9\!%808!%J4A!tdQKJQ?P!wX,\!%82&!wX%<PO2SN<!wX/!t%3!wX4!|384!|3&=Q2:fZ!$Fr8!wR0>!/Pn,Z!/Pn:!sX24!|e+Z!s2$!#4B74Q?>!uB'Jp+07!%II$7!%J,8!u#'!x'=7{!x'9Zf!/Qu>!sL/45!%FvJ!u&QKJQ7s!xI,!t_$!/RW%Zf0Q=2!%Fp+!t#7!xG'!xE>>w!xE&>Q2:fX!v96!%B'1?3!#5R,X!#5R:!3v-%?3!ti'Hp+07!%H^$7!%Ie8!tP'!wnC!%B$3fX!#5M8>V!wK?!t_M!wK+8!w?$X!#5H&!%Az$>WO2SN?!wM/!t%3!|nH>i!wO&@Q2:fV!$NW9!wO->s!|n-V!|nG>s!#_<,V!#_<9!w~$>s!uB'!3[v$!uB%!%Iw8!u#'!#5s=XQKLQ=A!w~3V!|nHVf0Q1X!|nO!u&MKJQ=C!tk&><!t_%!|n&Vf0Q=C!|n1!t#3!|nGa!xE&AQ2:fT!#65D>h!xE-T!xE<!#?B,>h!tn'Dp+07!%I6$7!%J<8!tU'!#5cTT!ws:!#?BD!tdM!#5E1T!wU'!#?70!sv3!#?76!-S~$SNBf!%Z`7!4+#$R!$Wg8!wT0_!$,Z&NB!#5=<>_!tj'!3{L$!tj%@!ub8!tI'!wH=45!#5=8Rf0Q1Y!#5=Q!t_MKJQ=2!#5=+Rf0Q>UO3Q!#520!sv3!wC'i2~3HSR!s5$~i304HS16pB213!#N%$W!tG6OQ2:fN!#F[589Q>@!#VV'!t@%!#tt&A!#`@%!$\F6>0!$^@:0!sV8=~!$^@CA!$^@/N!,45%!4S#$!$^@@A!$^@>N!,458!$aj-A!$aj'!$^T8!wU$>p+07!<fh$7<!#T-@=!%fU%NDQ2:fM!w=H@!w=+!:{{$2SNEO4SNFQ>;!tQ'=!tJ%!tQ$;!~=9!t@&!{Y4NF!zu;!s{M!#KV$NE!za,!sb3!za&H!~|,K!$3&$NGf@!~|7!4`e$!55S6!#7R1=u!$4R&NG!#<jA=u!3&d,K!3&d9!yC$=u!u?'!4v91e!tx=!#3S<3!%fX8fKf0Q1]!#<jBK!3'y7!#3v>!u&MKJQ85!#8;+Kf0Q=p!#<j$K!3+j%!#4#-!t#3!#8D+Q7<fJ!6$R$NHfI!x@8WQ!9@@6!4yU-!ws0U!#A_,J!#y5$NI!xPCU!#G?&NH!xI82!4jS%!uF%:!u?%!uF$8!vG9!u'&!xK'!t0$!u73g06YhSNJ!xQ6J!u>&!wn11!sM8!#Ge31O3!t}&!s=-101!u3S!#B@$!tn%><!t;%=C!xU%!s3$<OO3O3!v7>!xQ$!#5#7F!#5#%K!xK83!%kq6=H!#Pq,J!#Pq9!%4T$!%kc%=H!wxM!tX'!wx,H!}F9!%kd3fJ!ti&!ws3!%kb$!tT$!wOY!tb'!|}+=J!wB&HQ=2O3QKUO3!u\>OBQNIfD!|d8D!|d;!#Kq1=?!#5S,J!399:!sX2!}8&!}-7!w_%?!|YND!w_3?!u+6!#Kk7J!u4&!|TE?!|{6!x'%?!|T\D!|T/!#Kn'!t;$!3;c$!s3&!#Kp$!v2>OB!wB%2LO2SNLfA!x?85!x?8!#G=4<~!$:7&N!-rB6!%pV%<~!whN5!wh2<~!tU6!#G>7J!t]&!wh3!%pU$!tT$!w[2!tbR!#G@1!t>$!%u+$WO3!u\>OBQ!#:/:<y!#4b:!#:%1<v!#9L>!#On/<v!w5M!tN'!w5,v!#>xJJ!tb&!#>y3!#Op+!tY$!w:Y!tg'!#>\1!tC$<O!#Or%!ua>OBO=!w<=Q!w<8!5vK-!wB/!6@U$!wB<!%`;$!5x/4!u[FQ!wD27j!tb6KLQ<M!wD5!6B;%!wD3!#gx+!tY$!#Bz6!tgM!#T7'<M!wD%7j!wD&<O3!ua>OBi313LSPpB2131i323LG!s3%2i333LT!s3%3i343LA1!s3$4i353LA3!s3$5i363LA4!s3$6i373LA5!s3$7i383LA7!s3$8i393LT0!s3$9i3:3LA2!s3$:i3;3LT!st%;i3<3LT!st%<i3=3LS!sM%=i3>3LS!sM%>i3?3LS!sM%?i3@3LS!tC%@i3A3LT!#R$$Ai3B3LT!u+%Bi3C3LA!s@%Ci3D3LT!sZ%Di3E3LS!sM%Ei3F3LS!tw%Fi3G3LT!tP%Gi3H3LS!uF%Hi3I2L8!s2$Ii3J2L9!s2$Ji3K2R!sd%K!wv5;~Q<0!1w9'!=#,$6]O3epB013H!s+$G!%R>10!%R>1D!sL$F!sLHE!%|X1!sL9D!sLHC!sLHB!sLHA!sLA37!s+$6!uZH5!sLH4!tfH3!sLH2!sLH1!uZB@!s+$?!u4H>!t@H=!sLH<!sLH;!sLH:!sLH9!sLH8!sLCi3L2HP!sR$L!sR?212si3M3HST!}>$Mi3N3MXR!s3$Ni3O3ESY!s3$Oi3P3H!&'&$3P!s`$a!s+$Li3Q2HL!s>$Qi3R2!3G5$3Ri3S3I1!#4#$Si3T2I!s}%!t8%J!s2%i3U2EI!s2$U!t}$J!s+$Ii3V2HS!s2$Vi3W2HC!s2$Wi3X2R1!s2$XOCO=Q!8rt%!#3E3!9l7$!9gg7!9j0'!#;V,81Q!8sJ>!#<+181!#i?,I!0J>;R!$An%!9h~$O2p!9z4+6p+052!#:G7!u0'!#<0'81!u<6NJ!#D]5I!u>&!#<03!sM6!#ig4O3!tx&!#@m5!u-N!#@m$!tn%><!t;%87O!s3,7sO3O3!v2>OBQ!8dm%!t34!9w-$!9u_9!wi+!8cq$X!#E'A!#>&'!uSF!tF'!#@eC!#E'4!7[V$L!#E'?!#@e9!tgN!#mv1!tC$7u!#E'&!ua=!#r@$3!}j%!#=T$!#>w$!}o%!#>5$!#>H$!#@,%!s+$!#=Y$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$!t:%C!s+$D!s+$E!s+$F!s+$G!s+$Hi3Y3LS!t5%Yi3Z1!#3=$Zi3[2P!#3n$[pB212s!s2$Mi3\3HWr!s3$\i3]4Ff!:_8$3]!s+%i3^3Fwm!s3$^i3_5FcontpB013_i3`5Flook!s5$!-Y<%n21!#6|>]!#7JG^!srCi3a2Fw!sR$a!#7vDb4Fmin!sT$b!sTEc5Fused!sU$c!sUEd5F!$=U$013d!sUEe5Fhuff!sU$e!sUEf5Fcurr!sU$f!sUEg5Fdrop!sU$g!sUEh4Fle!v7%h!sTEi4Fsym!sT$i!#;_ADi3j2XN!sR$ji3k3XB2!s3$k!s_+!#?n9i3l3XB!#:D$l!sSEm3XA!t$%m!sSEn3XA!t$%n!udEo3XS!t$%o!zLEp3XS!t$%p!sS?212!=Jm>!=M-%2p+03Ip+03!,R=$3GO3ei3q2TL!t1$qi3r2C!s2%r!ulEs3HT!yW%s!tj+!sS<t3HC!sS%t!ulEu3NX!ul%u!vnEv3NX!s3$3v!sSEw5DROPR!sU$w!sUEx4LOW!sT%x!u,Ey2WK!sR$y!t$B|!s+${!w%C!s+$x!sLH!uBD!s+$v!sLHz!sLHy!sLHu!sLHt!sLA!#Pg~!#Pg~!#Pg~!#Pg~!#Pg~!#Pg{!sL?!#Pg~!#Pg~!#PgI!sL$!#Pa=i3z5Hret!#9l$zi3{4Hre!#?@${i3|5Hpro!#<n$|i3}5Hspal!s5$}i3~4Hs!9y3$3~i405Hz!sR&40i413Hsp!s3$1i426Hpcei!s`$42i433Hp!tp$43i444H!s{&44i453Hpb!s3$5i465Hro!sz&6i473Hnx!s3$7i486Hbits!tN$48i495!s6$!s5$9i4:4Hty!uv$4:i4;4HtyC!s4$;i4<7Hlens15!s7$<i4=7Hcode!ss&=i4>6!s7%!s6$>i4?5Hof!sE&?i4@4Hof!sC%@i4A3Hwf!s3$Ai4B3Hc!s3%Bi4C3Hl!s3%CfHfGfFfEfDfCfBfAf@f?f>f=!@>L$f9f8!@G{$f4f3f!|<%Ii4D4C_lfi4E4C_cfi4F4C_wfi4G5C_ofsi4H6!s/$2i4I7C_!u&$i4J8!s1&2i4K8C_!uc%i4L5C_tyCi4M!s/$Di4N6C_bitsi4O7!s0%2i4P4C_nxi4Q6C_roomi4R4C_pbi4S5C_pali4T4C_p0i4U7C_!xH$i4V4C_spi4W6C_zromi4X5C_sp2i4Y6C_s!s^$Z6C_p!sC$[5C_reti4\6!s/$2n>0!s#0!zi'I114D14E14F14G14H14I14J14K14L14M14N14O14P14Q14R14S14T14U14V14W14X14Y14Z14[14\i4]2C'pB214]i4^2KB!wd$^i4_2KS!s2$_pB012}!s+$pi4`3TOK!s?$`i4a2HU!s2$ai4b2HM!s2$!zl$3Y!s+$V!s+$Wi4c2Hh!sD$ci4d1T!s1$di4e2M!zR%!+I2$;i4f1!{a%fi4g2R!{`%gi4h2s!}<$4ho").
Qed.
End S7IT3.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End FXG.
Ltac open_pregs6 H := unfold pregs6 in H;
  let a := fresh "LSP" in let b := fresh "LGP" in let c := fresh "LTP" in
  let e := fresh "LA1" in let g := fresh "LA3" in let h := fresh "LA4" in
  let i := fresh "LA5" in destruct H as (a & b & c & e & g & h & i).
Ltac close_pregs6 := unfold pregs6; split_conj; zreg.
Ltac open_cregs H :=
  unfold cregsN in H;
  let hp := fresh "HP" in let a := fresh "LA7" in let b := fresh "LT0" in let c := fresh "LA2" in
  let d := fresh "LT3" in let e := fresh "LT4" in let f := fresh "LS2" in let g := fresh "LS3" in
  let h := fresh "LS4" in let i := fresh "LS5" in
  destruct H as (hp & a & b & c & d & e & f & g & h & i); open_pregs6 hp.
Ltac open_sregs H :=
  unfold sregs in H;
  let a := fresh "LT6" in let b := fresh "LT1" in let c := fresh "LA6" in let d := fresh "LT5" in
  let e := fresh "LS1" in let f := fresh "LS0" in let g := fresh "LT2" in let h := fresh "LS7" in
  destruct H as (a & b & c & d & e & f & g & h).
Ltac open_cmem H :=
  unfold cmem in H;
  let a := fresh "Wf" in let b := fresh "Wp" in let c := fresh "Hlens" in let d := fresh "Hwork" in
  let e := fresh "Hnext" in let f := fresh "HslD" in let g := fresh "HslL" in let h := fresh "Hext" in let i := fresh "Hbase" in
  destruct H as (a & b & c & d & e & f & g & h & i).
Ltac open_smem H :=
  unfold smem in H; let a := fresh "Hcnt" in let b := fresh "Htbl" in destruct H as (a & b).
Ltac open_spure H :=
  unfold spure in H;
  let a := fresh "WK" in let b := fresh "LOWR" in let b2 := fresh "DROPR" in let c := fresh "NX0" in let d := fresh "NX1" in
  let e := fresh "HCr" in let f := fresh "HTr" in let g := fresh "CL" in let h := fresh "TL" in
  destruct H as (a & b & b2 & c & d & e & f & g & h).
Ltac open_cregsB H :=
  unfold cregsB in H;
  let hp := fresh "HP" in let a := fresh "LA7" in let b := fresh "LT0" in
  let d := fresh "LT3" in let e := fresh "LT4" in let f := fresh "LS2" in let g := fresh "LS3" in
  let h := fresh "LS4" in let i := fresh "LS5" in
  destruct H as (hp & a & b & d & e & f & g & h & i); open_pregs6 hp.
Ltac close_cregsB := unfold cregsB; split_conj; try close_pregs6; zreg.
Ltac close_cregs := unfold cregsN; split_conj; try close_pregs6; zreg.
Ltac close_sregs := unfold sregs; split_conj; zreg.
Ltac close_cmem := unfold cmem; split_conj; assumption.
Ltac close_smem := unfold smem; split_conj; assumption.
Ltac close_sregs1 EL := unfold sregs; cbn [t_sym t_len t_drop t_used t_huff t_next t_curr t_low tr_st1]; rewrite ?EL; split_conj; zreg.
Ltac kauto := first
  [ assumption
  | lazymatch goal with
    | |- cregsN _ _ _ _ _ _ _ _ _ _ _ _ => close_cregs
    | |- cregsB _ _ _ _ _ _ _ _ _ _ _ _ => close_cregsB
    | |- sregs _ (tr_st1 _ _) _ _ => fail
    | |- sregs _ _ _ _ => close_sregs
    | |- pregs6 _ _ _ _ _ _ _ _ => close_pregs6
    | |- pregs _ _ _ _ _ _ _ _ _ _ => close_pregs
    | |- zget_l _ _ _ = _ => zreg
    | |- zget _ _ = _ => zreg
    | |- m_halted _ = _ => assumption
    end ].
Ltac trip_facts TOK :=
  pose proof (trip_ok_facts _ 288 320 1444 _ TOK) as (Fsym & Flen & Fdrop & Fcurr & Fhuff & Fnext & Fused & Fmin & Fw & Fwm & Ffit & Flook & Fcont);
  cbn [x_ty x_max x_lens x_lens_ofs x_table x_root x_mask itm_ctx] in Fsym, Flen, Fdrop, Fcurr, Fhuff, Fnext, Fused, Fmin, Fw, Fwm, Ffit, Flook, Fcont;
  rewrite <- ?NE_ext_len in Fwm; rewrite ?Z.shiftl_1_l in Ffit; box Fwm; box Flook; box Fcont.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ItCovBits ItCovPre ItCovMath ItCovStep ItCovLoop ItCovMain.
Module PIc_mod.
Definition PIc (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (st : ItSt) : Prop :=
  ty = CODES -> exists j, 0 <= j < N (lensA lf) lens_ofs codes /\
    IS ty (lensA lf) lens_ofs codes (rootA lf lens_ofs codes bits) nx j st.
Section PI.
Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z).
Hypothesis Hc : 0 <= codes <= 288.
Hypothesis Hl : forall s, 0 <= s < codes -> 0 <= arr_get (lensA lf) (lens_ofs + s) <= 15.
Hypothesis HtyC' : ty = CODES -> codes <= 19 /\ bits = 7 /\ forall s, 0 <= s < codes -> arr_get (lensA lf) (lens_ofs + s) <= 7.
Hypothesis Hb : 1 <= bits <= 15.
Hypothesis Hmx : 1 <= mxA lf lens_ofs codes.
Hypothesis Hrj : itm_reject ty (mxA lf lens_ofs codes) (it_left_check (cntA lf lens_ofs codes)) = false.
Lemma Hmx' : max (lensA lf) lens_ofs codes <> 0.
Proof. intro H. change (mxA lf lens_ofs codes = 0) in H. lia. Qed.
Lemma pic_complete : ty = CODES -> kraft (lensA lf) lens_ofs codes 15 = 2 ^ 15.
Proof.
  intros Ety. pose proof (left_eq (lensA lf) lens_ofs codes Hc Hl) as LE.
  change (it_left_check (cntA lf lens_ofs codes)) with (it_left_check (count (lensA lf) lens_ofs codes)) in Hrj.
  rewrite LE in Hrj.
  revert Hrj. generalize (mxA lf lens_ofs codes) as mm. generalize (kraft (lensA lf) lens_ofs codes 15) as kk.
  intros kk mm Hrj. unfold itm_reject in Hrj.
  destruct (Z.ltb_spec (2 ^ 15) kk); [discriminate|].
  rewrite Ety in Hrj. cbn [codetype_eqb orb andb] in Hrj.
  destruct (Z.ltb_spec 0 (2 ^ 15 - kk)); [discriminate | lia].
Qed.
Lemma pic_init : it_not_enough ty (itm_used (rootA lf lens_ofs codes bits)) = false ->
  PIc ty lf lens_ofs codes nx bits
    (itm_st0 (mnA lf lens_ofs codes) nx (rootA lf lens_ofs codes bits) (cntA lf lens_ofs codes) (tblA cf) (work1A lf lens_ofs codes wf)).
Proof using Hc Hl HtyC' Hb Hmx Hrj.
  ltac2:(KReplay.run1z (kr_t_P_It3 ()) [] "##?zp%1p'2g007:S10g00D^S11g06[1S12p,2tyg06\Qg00IIp,2lfp,8lens_ofsp,5codesp,4bitsO4S13O1S14O2g00V7S15O3Q!s}$`_!sr&0b@O3g06]og00H;S16!s|$O1!s~82Hcp,2HlO5g00[=S17g00[XS18g00\4S19g06_IQ!sl?O3S1:O2Q18Q1:!s;+2O2g06`]!te$!sf@!uT&p,5HtyC'f1O7Q18!sD'g00KcS1;g00LAS1<Q1<g0097S1=Q1=g009\S1>O1O1O1S1?!s/$2g06b7Q!uqIp,3HmxO6!u6$;Q1>O1Q1:!sj$cMg0026S1@Q1@Q17!s%$8Q19f0!wH$\RS1Af0!sU$!sW%gS1B!uhEQ13p,2nxf0g06e=g06fZ!xj;O!sQ%Q13g06gf!sM=g06i3S1Cp,2cfO1g01]:!yg=2wfO4O6S1DO8O2i201jpB0120Q19g03:!ub,Q19O2S1EQ1A!s4$!ub$Q!u]O!s]$DO8Q1@g02NES1Fg02J1S1GO1g002TS1HQ!s3%2OaQ1@f1O2S1Ig02P?S1JQ1@!sB$P]S1Kg02QAS1L!s;'QlS1Mg02RKS1NQ1Ng02RkS1Og02SKS1PQ!sQ&Q1MQ!sG$Q!sB%oS1Q!t`%U=S1R!xP$!xm%O2g02U`S1Sg02VG!s@$>O2S1TO4g02VjS1UO7g00;8S1VQ1N!tV$b2S1W!t;7Q!tR9Q!tM$Q!tH&!w&$XQ1SQ1XO4Q1UO7!s^BXg03;]Q1T!sU&O7O8g02WJ!s[,OO2S1Yg02Wlf0f2g02X^Q11g00LfS1ZO2Q10!s6$2Y8f0f!xF$ZO3dg02Yd!te%f1O3O4S1[i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yk$4!sr$!|m+f0O2!yu$!yj&f1O2O2pB1000pB1124!|b$f1O2i257__arith!s~$5g06j@!#3UH!~?,2Hbg06k[S1\O8!uj$@Q14g01;R!tb$=!xe%1Q13O2S1]O3g02E!ux%!u2%0Q11Q!#7V%!u5%5O3i261z!uW$6f5Q1]f0O6!sQ1Q1]!sR&g06m3!|AG!}v'!|H$!uB&g06nKS1^!}m%1!uQ42Co!z}'=!s%1!#5f$!s$&S1_!wO%!t<'f0O2!u6%p-!v3%F!}=$Q!}E&Q1IQ!}4&Q1K!zK9!{Y8g03:R!s?7f3O6!{>BT!{k$!{|%_O2!{D&S1`O7Q!||&Q1`O8Q1YQ1[!zM%!zA%!z8%!z0%i274__p!z>%7!uU'7f1Q18f0!t$%2Q18f1!s2$!z;/!s+$7f0!#5U$!#:o+!#91/O3!zN'1mi!t&$!wd'O2g06oY!s4'6Q1\f0O>i283Hne!s\$8i292HU!s2$9O4O4i2:2N!u<%:i2;3C19!s3$;i2<2NR!s2$<i2=3Ety!uH$=g070k!yf$!#82=!yW+Q1DO7e!s`$8o").
Qed.
Lemma pic_step : forall st st', PIc ty lf lens_ofs codes nx bits st ->
  it_step (itm_ctx ty (lensA lf) lens_ofs nx (rootA lf lens_ofs codes bits) (mxA lf lens_ofs codes)) st = ItCont st' ->
  PIc ty lf lens_ofs codes nx bits st'.
Proof using Hc Hl HtyC' Hb Hmx Hrj.
  intros st st' HP Hs Ety. destruct (HP Ety) as (j & Hj & HIS).
  pose proof (HtyC19 ty (lensA lf) lens_ofs codes bits HtyC' Ety) as C19.
  change (it_step (itm_ctx ty (lensA lf) lens_ofs nx (itm_root bits (max (lensA lf) lens_ofs codes) (min (lensA lf) lens_ofs codes)) (max (lensA lf) lens_ofs codes)) st = ItCont st') in Hs.
  rewrite (ctx_eq ty (lensA lf) lens_ofs codes nx bits Hc Hl Hb Hmx') in Hs.
  pose proof (trip ty (lensA lf) lens_ofs codes Hc Hl Hmx (pic_complete Ety) (rootA lf lens_ofs codes bits)
                (Hroot (lensA lf) lens_ofs codes bits Hc Hl Hb Hmx') nx (fun _ => C19) j st Hj HIS) as TP.
  unfold trip_post in TP. match type of TP with context [it_step ?c st] => assert (Hs2 : it_step c st = ItCont st') by exact Hs; rewrite Hs2 in TP end. destruct TP as (HjN & _ & HIS' & _).
  exists (j + 1). split; [lia | exact HIS'].
Qed.
Lemma pic_w : forall st, PIc ty lf lens_ofs codes nx bits st -> ty = CODES ->
  arr_get (t_work st) (t_sym st) < 20.
Proof using Hc Hl HtyC' Hb Hmx Hrj.
  intros st HP Ety. destruct (HP Ety) as (j & Hj & HIS).
  pose proof (HtyC19 ty (lensA lf) lens_ofs codes bits HtyC' Ety) as C19.
  destruct HIS as (Hsym & _ & _ & _ & _ & Hw & _).
  rewrite Hsym, (Hw j Hj). pose proof (LWr (lensA lf) lens_ofs codes Hc j Hj). lia.
Qed.
End PI.
End PIc_mod.