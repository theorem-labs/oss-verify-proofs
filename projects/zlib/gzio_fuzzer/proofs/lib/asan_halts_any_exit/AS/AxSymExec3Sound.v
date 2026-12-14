(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AxSymExec3Sound.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 506 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 13 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import PropExec CatExec CatSim SeqExec StoreOk SymExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import SymStepR AxSymExec3.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_AxSymExec3Sound () := KReplay.lz_vm "#+84I47Corelib4Init9Datatypes3nat00!sE,7Numbers7BinNums1Z!sD/!sc$5Peano2le00K!s}@2!sEA1C56Stdlib6ZArith6BinInt1Z=mod_pos_bound!sM<3div!sC=powK!uM?2!sD=8positive!sKI3!tS=mul!sC<6of_nat!sF<>pow!u|$nonnegC4!sN&9micromega;ZifyClasses7rew_iff!su<2le!siB5mkre!t~44Znat5Nat2Z6inj_le!xE25Logic2eq!x@5!sb-9i!u?'!w\@1!yJ<4list01I!u:5:ZM!uE,!tF$Proof!zw4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#4`=!sF%1I!{B;0!tZA=!tZ0C!yQ<4fi!#5$=2lt!{fB2K!{fM3!wnD5Psatz!s{P2!s{K6!s{N1!}@@2!|zF8!zRI3!{DE!#:T<6option!t^8!sk25!y^83and00!#8_<modulo!#;]<pow_le_mono_!yz79SatDivModCZ_div!#6o%!#97<!sW0mod!sW1!u:84True!u;>:pow!t?'!sJ;7div_modC!vC8no!#;Z<3add!#>u@neg!#>u15!ua$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!v$=1C99OSSVerify6!{5$s4zlib;gzio_fuzzer3libCasan_halts_any_exit2AS9LiaFastAS9zify_done!{t@3!#?yF!#7II1!|hF5!sJF3!sJF7!|DE!smG!#7H85False!#;N7!#4K71!sOK5!sOK7!sOK4!u~>3Pol!#A9-!#AW5!#4pE7!sg>N02C:!zo`:AxSymExec33AX25ext_Z!#<EA2!~H88eq_ind_rC45stdpp9bitvector;definitions8bv_swrap!~W,N!~W+Nat1N!#H50!sC2!#H5&!t2@;bv_unsigned!sPA7Z_to_bv!vdq6wrap64!#51;4la!#>u=6shiftr!sd=ones!#6R<ltb!t%B!#L3<3sub!ygrtwo64!#KqA;!#L\%_re!#Oi<4of_N!z89!sa%fl!#M$Dapp!#R|=N!#DF7!si/6!si$2!ts34Znat3N2Z7inj_mu!tX,!sG/7nat_N_Z!u;86!|M%C3!zm%7tactics<f_equal_help!tkB3inj!sI68ZifyInst7Inj_Z_Z!smB9and_morph!v'Ceq_iff!#Hs;:comparison!#Hy=!sL/2!#5B?1!zYb?!zY,Sound4AX2S:!}b%_mod!xD8!#RN$8inj_succ!z]=succ!#7tD!~s=:pow!t1$_!~Y=8ltb_spec!w:<8BoolSpec!#C[=9mod_smal!~g=7mod_!#B|>7mul_1_!sh=?!#3q$_mul_pow2!t\=land_!#5&?!sr%r_div!sr%!xvv8u_lit64a!#5Vp9zext_fast!s~q8!s~$litI!#:~?2bv00!#FRa8PropExec6v_sraw!suk9u64_range!#5g;sym!xZw>mod32_of_mod!#=>=7!z/%!zW=Bdiv_le_upper!#Ko$!#DgJ3!#DgB2!sGC3!#5ewu!~x%_id!t,w=swrap32!#4,%!t0v7!}~&C4ELinuxProcessSemantics5Riscv7Prelude4sext!sQA3Sem5alu32K!sN@5Instr5aluop08!szFlow32!}Rlw!}R%!#90<e_tran!{2=6mod_l!}B-7!#>N&MorphismsBsubrelation_proper!sU?:respectful!#Ur8!#iW>AP!t-$_instance_0!t9-Program6Basics4flip!sD=impl!tu?F!uL/!u%7!sY5@!sY1f!sS@5flip2!sH?Iiff_flip_impl_!t'-!s\5?R!sA'!s6%8symmetry!sQE<eq_S!sT%ic!t^??eq!xM&_proxy!wk<Dmul!#]Z'!#\\%r!#=4wtwo64_eq!#<4p7ext_va!#@T<9bits_inj'C!#BP:4and!#N0<7testbit!v3w<!t&&_mask!tP<3le!tm=;lt_ge_cases!#jK8or!#cj>leb_g!#`o<A!#D+&_!vf$low!#Jq'4Bool!s'$<andb_false!#Fy=!t9$le!sF>tb_ltC;!w-u5ZBits@!w4'drop!uA:;!uA$tru!u@Atb_!#A'99F!u}$!#ml>!xd+tru!v,=9div!#IZA!#HG$!#Jl$!#:K8?!s<2<MemImageType7Segment00I!}Jp3env!#x;=!#k}&!tDr6kentry00!~F<7nat_ind!tFq4expr00!#A@wknow_ok!#vC<prod!tJd!#K_2erange_f!#q/C!#~[=!tg$1!#_{qedeno!#NEq:find!#L3%!t|qclampi!s{q;lin_trivial!t}rlin_of!#SBqlin!#P/7!y@,3fst!sC=s!$35>eq!#cqq6zdiv64!s{smod64I!#KAL0!wKtt_sham!|Hsmask_cove!#;p<3max!sC<4log!#\D<3min!v#rz!#mg$64!z/=orb!wpHmul!wp$!u4'5!u3$8PeanoNat3Nat3le!z^r7two64m!#dtw@!#5^+!$10$!#@l77!#iC%!#g2G1!sLH3C5!#L6'!#gP%6PosDef3Pos7!sP%!#3F<7CompOpp!y^<8min_spe!#fw<8max!sH$!#{5E6!|Rr!#3x$_eq!{o>opp!vB@!$&c?7pos_su!#sX=eqb!#NUd!yj8?!#8M'!yi&!t2v4tden!t#w<!#;W$!u0}3eq!#dJw4l!v0z2uE!$<=9x!#:Rr3l!#8Kr6two64z!#77qones!s|t9!#>p$_eqK!s~p!#Kp$!#Hcq2ev!ttw2!#fQH64!#7ZE:!sJ<!$Gt$!#t<w;mod_wrap_hi!#hEM!#=rw7u_add!#FWc!#5}8!u^+neg!#|+D6!v&N2!v&zsub!v&y?!#H8'!#9+%!#=L?mul!v'N3!v'{ll64!$5y@9bv_!$6I&!#Bd99andb_prop!}FF!#pAk?!tg+!#^g$!vmN4!vm|t64!tVN5!tVw8!tV$u!$9v?xo!#Nt<7log2_up!tjw:lxor!#PD$!vEN6!wuzxor!vD><pos_div_eucl!$JR73and!$d#=;!$#D%mono!udN7!z[{rl!#5Ox>u_sra64!$P7B3l!z4?max_l!$?ec!{x9lor_ge_l!t'~!#v6x9l!|=V9!tXw6u_!|<@;lan!$Vp&!v$yand_le_!$#r85proj1!tG~!#rp>;log2!$j-'!#;HC9!#7?<pre!#T{<:ones_equ!$p7=!#}h6!{]x=!v5$highmask!#I{v3!s{w4!s{w5!s{w6!s{w7!s{w8!#4JM:!#:{yan!#LPzu_addw!#E9&!#XO91!tIzsubw!$;r|<u_sll!t/'!$%E48or!#IM$!#3u;!$A7$t!$A7-!#5|=e_lt!$9|%!uDzrl!vM~!t/$a!vM+!#WHB7mul_divK!#mhL!#UVzmul!#K^I!tV%2!sRN3!sRN!}Xx9!uV$hu!uXP5!sRN!#KEw8u_div!u'Q7!sRN8!u'zremu!#Y6yu_ext_sx0!$4g&!#Y6=;of!$X{$!%0B>7!%0B%!sG+!#wN5!$9N&!uGv>!uG,high!wWzext_zx!wW~z!wW+!#>zo8blob_v!$-Hr2eb!yOApred_double!$g1<!$vz+0!#4ay!ut$!w~d!us2;xinside_a!#tcc!t$25de!szt6ealig!#rHrxt_di!$r/q7lin_ge!xzx6estart!#Hgp5saddr!#?6x5elenZ!t$w=!w,&!#|d|!y4$!#~py!{4%!#lj&!#:196divid!$I-+!%-#3:!sG%_al!#:v<<!sJ&!$Zo@9pow_add!#]0c!yr29xt_nowrap!#8_qlin_te!$jHsxt_con!s}s6lsub_e!#4kt!$%2s:srl_exp!#7fs7has_sr!#=Wq>!~c+cale!~dx<!#8r$!#3m|;deand!~iB:mod_!~m2!sJ3Amul_lt!#`]$pos_r!%Jd';setoid_ring<Ring_polynom!#|Z%!%$Y+!sP/:!t/%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK7!sPL5!sPL4!sPL3C!sPD>mk_monpol_lis!#Jl=quotrem!wHE3Mon00!sNFPol!wn:!sN2eq!sLE:norm!wi%!yfBe!yf-!#4oqa_bas!#5lq5a_off!}^xalu_srl_!$LMd!#I^:lit_mo!#H\rmkAlu!v0x!t$$_!$Xy$!$Z>;neg!$Kcq:coeffs!#I1t:lin!#@=w5un!#=Atldiv_terms!t#q;lsplit_divc!t$q<!v~,_!$\Cr!$b%$!#77<!$OD&!{nv@!uM-!#>e{@!x],!t3&!$51i5v!#Bve!~~9eqm_!%Fsh!#608eqm!#m9|;!}j$!#BvA9div_add_l!$:w@C!u}&_!%JL-!x/j7!#:7%!#7%;8list_i!zVy<e!$S}l!#:X4S!#JPr;!#92+!${M<8sub_diag!%H%4divBZminus_mod_idemp!$'t=7mod!%Cu6!sG,add_0!$2/xA!ub-!{-B!tU$!#?ad!tU88eqm!%-w$!t'v7eqm!%=Qz!t&$ad!v3x>!#<R$mod_co!#:5x9u_add_!$[By9eqm_u_l!%-,x@!$2O-!%0D?;le_antisymm!#31p>!tR'_!wr$!u]w?and_low!u\+!u7p=!t+&!u6h!#ET3!#DS'!t#q4mkM!#\jrlowbit!#GMq>lin_!t$&_kn!#>>@5bv_eq!%aVAbv_wrap!#>Vj=!sv&!%Vo%!tJ@@!#@-&!#@''!{Tv;and_!{Q$id!#<H2:Znumtheory;Z!#i%%!#:-y>pow2!#_3%!#}dy<eqm_!&3Q$!%V@x!#5v0!#I6y@!~B,!#LF|D!#6d0!#VL%!#H>;add_assoc!vt|!#75&zero!t3w=!#3:&!vq}!#4H0!t7}C!#9W/!x%Clog2!${e@7add_1!#Gu=A!|b'!%Cj+!sQ;?!sH$above_!%++?6eq_d!%cl36Specif7sum!&1u$!uNBl!$%$tmkAnd!&%e=lan!{ri!#N54A!#oQy!t$$!y>B!&-&$!#o,%r!#X4mmu!%[Kz!$4`$!txkm!txf!yb8K!s{ris_!#E-s8!~<$log!uwuluK!xnw:mkM!{:'!t,v>!v/'!%5B&!#DqBdivu!#6`<eqb_n!#E`B@!sm&!#D<~S<!wY%!#mU&!uMCmodu!~kn!&%K>;lt_!%cI'!vGDmodu!#`bx!$<GtmkMdK!%Pcp9sym_state00!%U2J>Riscv!sE+=machine!smC!$K@/instr!%THr8sidecond!t#s7scripts00C!vBY:fetch_wor!y&r4s_pc!tcZ8is_ec!$WGC7DecodeC:d!s-$_any!v|stepres!%V^s!{B%epK!t}y!$mZxscs!#6S%!%b~u9Step!s5$6st_okR!%uRH5bvm!#X$dSymStepR5mkstR!v[xmem_!%ZZu5s_log!wW~und:resv!u3w6s_res!#wiw7regs_ok!u#vg!#xdw8log_fla!w%uknow!#</Y>!#</&result!#9[[4stepK!tRi1K!#=\L!#5^w;facts_of!yut8!t$'!#<xrse!$TIq!#B{,1!#7OH6bv_eqbK!&7PC1!#G@@4BvW!v>r6sr_up!#A5rridx!~&tnext!&0<kregup!$1enlui!&<Umaddi!#=oj9stepR!tof7!wW&:!tn%!#zEz;!#:]%!zVf!t-9!#qM%64_u!#6NM!%F5k7v_auipc!xNk;!xN%!szg!xP';!tq&_lit!vAN3!vAk4btgt!v>k>!v>%jal_link!vAj8btgt!v>R!$vtxconc_expr!$8=v6sr_ge!#Bwq9!u%+!#Ojy!}bc7Seq!#70%jal!#jNk4getr!{=k:!{=+!tnl9jalr_tgtZ!|3j<!sw'!#8zz=!#7r+mod!#]zF;branch_!#]#$!}sN5!%2OD<!t&&take!$Pgq5sjum!#UBkC!yR%!t}'k_gen!t&yft!t&$!v&p=decide!t1&!t&q;enum!t$x7sc_dirs!#5Ip!#e3+1!#6Jr!#e3%!%mGq8sc_reads!s}uhint!#WFwC!z/0!$+%|A!z;-!t4}8sc!#vX}!#dW'_cons!&/sHsize!#72O6!#a'~ndC!#hq&!wK%_load!tlN7!tl~undD!tl2store!tmN8!#88j?!#88$opimm_gen!&VP>Mtrans_co_eq_inv!&X7$m!sE&!&WaD=eq_Tran!%7;$!t8?NReflexive_partial_app!t9>!&Zt,r!sa,!&]sCI!sS,!s]0xy!s\?J!sR,eq_dom!sc,!u{E<eq_!uT+!#T{jsext64!#L8Q9!&e4Iz!#ZRe!z,'B!z,%shift!z0'!uzjz!uzW:!uOk<!|V'_gen!tON;!#@/qmkAluwK!uMkA!~}-32!wun<sext32_!&j^$!#Jtv!v$&!#:g$!wXN<!#T'q!tV%!wWkD!|O1!wZqz!wZ~A!$4H'w!wYT=!v\k!#\5%op!vV%!tQN>!tQk!#`x%fenc!#>/N?!#4Wq!tN$i!tON@!sRNA!sRNB!uOk=!uO%mul!#Qde!#hC8mkMd!#3WTC!#VDqmkMdw!#D-qmul!#3Q%!vV{!~T&!#JkF6awidth!#JlOD!#H~~ndA!#Jl2r!tjNE!tj~!tj6sc!&\WHmoop!w&PF!u>~undB!u>2amo!u?Hcsr!u?RG!sRNH!tRG4ffmt!tQPI!sRNJ!u}Hfma!u}RK!}CHfari!t#RL!sRNM!tSIsgn!tSRN!t#G9fminmax!t&RO!u'Icmp!t#RP!t#G7fcvt_ty!t$PQ!u%Imvdir!t#PR!sRNS!$Eup!%^_%0!#4Fv:Carry!s6$7zf_k!%1\y4!$;9e!#6V8!&{R$!&y1/5Lists7ListDef6Forall!'DIc7CatExec6wbyte!#g:q6a!$Wm%!yz9!$<&A@word_to_le_!tk%!%71:3ap!&Fjw9elenZ_lit!zc~ound@!x<%_app_intro!t>~ound:!t>&on!#^3E>flip!#^5,!sWEimpl!sW-!uB~und8zf_piec!+%=,!|99!#pVq5ktrim!zR23Nat3add!{YK6BvBase!#|4$!{N:!sz$subC!uV;firstn!$`G'!&ty6!&mx5!'Xj,7inj_add!#W1iA!uD0!%$?zD!um%_!vY1!u{?!&pT5!u{-;!'[g$b_max!w1;5skip!#M}wC!t$$!uC1".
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#$UZp%1p%2p%3p%4p'2g0000S10Q10g000OS11g000mS12f1g001GS13Q!s%7g001fS14O1O1S15O1S16O1S17O1!s9%8O1S19O2g002ES1:g002lS1;!s~$3IS1<g003fS1=g004DS1>g004iS1?!sf%@g005NS1AQ1=Q1>!s%'!sD&BO1S1CO1S1Dg005kS1Ef3O1O2S1FO2S1GO2S1HQ1<Q1@Q1AQ1DQ1Ef2!sH%IO2S1Jg006KS1K!sH$Ig0073S1LQ12f2Q!u/&7ZS1M!s_&Q1DO2S1Ng0086S1OQ10Q11Q12Q1EQ1Mg008[S1Pf2!sV&g009=S1Q!sK$!tI&Q19!tX$!s;%!sv$RO<f0O4S1SQ!t&$9WS1Tf3O1!sz%:<S1UQ!uS,Vg00:ZS1Wg00;:S1X!t7$;fS1YQ!s3&<FS1ZQ11!s3%dS1[!s3'=BS1\g00=fS1]!s;'>QS1^g00?0S1_Q1_g00?PS1`g00@0S1aQ!y%$@[S1b!u+$UO2S1cg00A>S1dQ!s<&@O2S1eO4g00AeS1fO7S1gg00BEQ!t9&Q1`O2S1hg00Bgf0f2Q1Qg00CYS1ig00D9S1j!w;$DYS1kQ!s;$E3f0f2O2Q1jO3dg00E_!tR%f1O3O4S1li204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00F>S1mQ1U!u&&nf0i237__arith!sL$3S1oi244cstr!s7$4i253Hn0!s3$5Q!wq$Q!wl'V!v?%FZS1pQ1Xg00G:S1qg00GfS1r!t~$4O2S1sg00HOS1tg00I;S1u!sA$sQ!sJ&5O2O3g00IdS1vO!uk$W!xA$O3Q!xK,JPS1wQ11f!yd$!xH+JnS1x!w0,^Q!x9$Q1`Q1\!s=9a!tC$cg00KRS1yg00L9S1z!s<$?O2S1{O4Q!x6%|g00L\S1}Q1_O1!sxCQ!ss$M>S1~!s7$b!{R+20Q1{O3S21!t%'22O8Q1hQ1l!x-%!wz%!wq%i264__x1pB0126!sk$MQ1Uf0O2!s0%!~5%f1O2O2pB1000pB1126f0Q1Ef5O!vB$!x?%!x4%!x,%O4!w,$MaS23!so%g00N<S24Q1HQ1JO2S25O2Q1mQ25!s6$!zT$N\Q1@Q1F!#4<0C!#5D%26O1S27Q!#3F$3Q19!tt&!}o$!uu&8Q!#3<3Q1Pf3!sL+!#32&3!#32-RO<f1O4S29Q28Q1Tf4O!v%&Q1Ef4!~u$2:Q1Tf6!s?/6!s?%;g00OCS2<f5!#5c27O!vY$S2=O2S2>!v}&5!v},!sU18!sw%?O2S2@O2S2A!sN';f7!sS39!sS%BO2S2C!wg0000S2Dg00P4S2EQ1;f6Q!sv%FQ!tX%G!s~&2FO2Q!t4+24Q1;f8!t73:!u;'HO2S2IQ!t<7JQ!#83$!u2%KQ1n!sz'B!xV%1UQ2H!s\3L!uU'!tk$Mg00PeS2Ng00QAS2O!tT0;!ue%Pf1O3pB0000i272Ha!zz$7S2QQ2MQ2N!vw02PO2S2RO2S2S!z}-7S2T!t~'!sH$U!t~,!t>+<!t>%V!u5+!v42=!v4'W!uL3X!tX&!u72>!sw%Y!u7,!u1'Z!u17YO2S2[!},07S2\g00QeS2]f;Q2WO2S2^g00RFS2_Q1kQ11Q2WQ1UO!{R$kQ11f<g00R_S2`Q1AQ2[Q1;f<Q2[O2O2Q24!s2+O3!u5'aQ1:!s=&S2b!x&'[O2Q!~''Q24f=!v-3?!uU%cO2S2dO2S2e!~?&eQ2d!yG,S2fg00S<S2gf=!s@$S2h!sN$dQ1U!t3&m!t'3@!w3'iQ24f>Q2iO2S2j!|V%2j!s`$!t0,kg00ScS2l!sP+m!v;'i!v;$S2n!s7&1;f?!t;3A!u@%oO2S2pO2S2q!s[$!t+'rg00TIS2sf?Q!sF%t!t+'p!sO$!s4'4f@!t%3B!u>'uO2S2vf@!s},wg00ToS2xg00UKS2yf@Q!sM%zeS2{Q2zQ2]Q1;fA!s{3C!s{'|O2!sY&}Q!x~,u!x~0Q1;fB!sh3D!sh'~O2S30Q!yC&|Q1;Q30Q2|!yD&!s3,!u-+31Q1:!s>'S3!~J+|!yF1Q1;fC!tE3E!tE&33O2S34Q!tM%!#8g%35!s6$!xD+36Q2gQ!sL+7!yJ$~!yJ/33!t7&D!t73F!t7'8O2S39Q!t?%:!yU%3:!yU13;Q2lQ!sL+<!vV&33!yQ%3=!vg+Q1;fE!t:3G!t:'>O2S3?Q!tB%@!yY/3AQ2sQ!sB+B!t0'8!yU1Q1;fF!t,3H!z[$3CO2S3DO2S3EQ!t8%FQ3E!t0,GQ2xQ2yQ!sE+HeS3IQ3HQ1oQ1nei283H1!#>E$8i293H1!#>X$9i2:2H9!s2$:i2;2H8!s2$;i2<2H7!s2$<i2=2H6!s2$=i2>2H5!s2$>i2?2H!#>B$?i2@2H!#>T$@i2A2H!#>f$Ai2B2H!tG%Bi2C2H!tF%Ci2D6__sat!sB%Di2E!s6%!s^%Ei2F!s6%!sz%Fi2G!s6%!t>%Gi2H!s6%!tZ%Hi2I!s6%!tv%Ii2J5cstr!t=%J!s+$!#@=%Q!#>6/!#>#+2;Q2>Q2DQ2GQ2JQ2KQ2LQ2QQ2TQ2UQ2XQ2ZQ2\Q2^Q2aQ2bQ2fQ2hQ2kQ2mQ2rQ2tQ2wQ!}q&}Q31Q32Q36Q37Q3;Q3<Q3AQ3BQ3GQ!w`$p-0p-!#@H$!s%5pQ1XQ1qQ1sQ1tQ!#FV26O2S3JO3Q!#FT$S3K!sX&!s/B!#F{&!s$'!#G',V^S3L!zT$!s+-!#G=$7O2S3Mf7Q!#Lq%O4f2!sA&5O2S3NO4f!sX14O2S3Of3!s5&!t}$PO4O4!#H,&Q!#H$:!#H?V!#H/$>g00W<S3Q!#R-%O2S3Rg00WaS3SQ1c!#GF&3TQ!#HDH!s}%!}/$UQ3S!s7&3Q!#S9+O2S3V!s~&O8S3W!t$,!uUncQ1dQ3R!u6+X!t4'g00XHS3Y!sc7g00XlS3Z!sB7f9O6S3[!tEA3U!tE2\O7O8!uWYg00YPS3]!sY83TO6!wXI3VQ3Sg00Z4S3^!v9$~!s=$R!wa,!xl0_O3Q3UO3!wh-`!wh{yQ1e!vI+a!t4Bg00ZW!s?7O5S3bQ!#O{L!wf/cO8O8S3d!uX[g!s_C22!thMd!|<-!#DW$3!v='O8!y]F!t-@{Q1yQ20!sv&!srC!|-9Q!|%::O6!#3tH!uN+f!|6$!uT+7!vCI21!yJ$b!s2$7O2!v;-!s$,!#Tu:!#Tm$i2K4__x!s4%Ki2L4__x3!s4$Li2M4__x4!s4$Mi2N4__x5!s4$Ni2O4__x6!s4$Oi2P4__x7!s4$Pi2Q4__p!#Uw$Qi2R4__p!t0%R!#:N?kQ11f4!#Ah%g!s6&7f4!#@0&!#DU$f5O2Q23f9Q1mf8f6!#Bd+!sX&6!sh$g00[;S3h!sA22`Q1Af7f8O2f9!#Ei+!#Mc-f9!#N[0!#ON1f5O2!#OF&f8!sQ3Mf5Q1D!tp%>Q1m!t9%!#Tj%!se$7O2!wt$!s^/!s+D126!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$Rf0!#Go/!#eJ3J!#EJ&iO2S3j!sE3I!sE'kO2S3l!#V|'24fHQ!sZ%mO2Q3mQ3jQ3ifHQ3kQ3l!sa&f8f;f<f=f@fEfFO@!z2$3Q1MQ3C!ut$e!s8$!#DU$!#Dg%!s+$;!s+$<!s+$=!s+$>!s+$?!s+$!sn%A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$!#CD/O5!uE$G!#S?&7O2S3nO2!#[o%4!#[o-4O!#[o%3o!#[o84!sL+!#[o&4O!#[o12O4Q3oQ1Tf5O!#[S,5!sN%Tf7!s</7!s<$2<!#Yx%!zT&6!wI,C!s1,I!z?3K!uF'!#YE,7!#W6'3n!sV2!#Vt-27!#Ve2!#Vb/!sb0!sC$EQ1;f9Q2RO2S3pQ2H!tf+3pO2Q2S!z@0!#V{$!w8'VO2O!#[X1!#GG/!u?&Y!u?0c!u?+2i!u??o!u?@2p!u?3]!#UK%Q2_Q2nO!#4:&?!#R3&pQ2q!#XI$!#Tm$!#3?,1:!s:&!tg'p!#Q{/v!s?%2vQ2u!#4X,2g!#TX%!sC$u!#QH-2|Q24fA!#Rz%q!vq%3q!#P~/Q2l!sH&!#O_&|!#Om-30!#PH,Q2sfBQ2~!sR,~!#Vp1CQ33O2fC!sX,xQ2y!s=&S3reQ3rQ2]!#R=&Q2_Q3=!vC'Q3!vD'38Q3@!#UI%!#Q]$!vE0!s;'!zH'8!vF/3F!s?%3FQ3>!vF0!#QD&!sD$>!#Ti/D!yo&GQ!#4S$sQ!#R<$t!vR&t!vR3Q!sI&!u0'D!v#/1;Q3j!sp$!v[1!s<,!s[%k!#Sw4I!#6;2K!#6;&uO2S3vQ3iO2Q3v!w#1Q!s?&S3weQ3w!#O-B!#O$'!#N}$3Q1!#h2$3x!s?&3JQ1s!#NP$vO2S3y!#Ns&y!si=!s%59O1S3zO1S3{O1S3|O1O1S3}O1S3~!t>$40!sl03{O2!tF04!u$'!s/>!tX23!z[$!s7/zO2S4!s~23!sl'!s/=!ua4g00[X!s~$!t+$40!sy$!sB+\AS44!sE$!#Ru&3|O2S45!sJ'Q1sQ!sH$g00\j!s7$!#m}-!s%~!s%l26!#or$!s$~!s$92Q45!#U{&S46!wI'2!wD+]SS47!s1%^<!s-&]!#G:&48!ze'8O2O3S49!s6'7O2!#Vx&!y-$:!y}<!{i5!z[G!z#P!tL>!s/6:!se4!t:F!t$G!~K>!w@,7!s+$8!w]$Q49!va-;!sv';!tBN!u2G!~G3}!~G+3x!~<1<!sa'!voX!se,!voj!v15!w%5!s/~!s/~!s/R!#`}2!s$~!s$~O!#c/,Q!#c&43P!#bx13O!#bn,!s+&Mf3!sJ-7Q3N!#blz3fQ!#bM/4=!#Y+I{Q3SQ3_!#U_'!#ZfY!t>L!#Z>'B!#7Z$>!u-0!tN\!#cRFf!#ZY2!#ZB:[!#[PD!su-S4?!u/^!#b}94=!#b}K_!x0$!#bx-fQ4>O3Q1{!#bc,!#]FC!#glZ!#iOJ!tv%!xXe!#hW+!x-;!#cGFU!xz'!#h/H!#f@D!#d0[!#f5CQ!#erQf!#cxNx!v`\V!#d7Jc!u4P_!#f-j3f!$9u$_;!t+$eg00_^!#FY$3S4@!#fE`1|Q4?!#3PD1|!#3PF!t[+!#e_2!#ekL!#ec$!#e[$!#eS$!#eK$!#eC$!#e;$!#e3$!#dzA1!#Qa,f1f5!#T<+!s8$2!sE/!$#-$S4A!sI'mQ1Uf3!#cP$:Q1mf3f4!#ST,3gQ!#e318!#e3%5f:O2!sR$!t=17!t=/:f7!sE+4A!s;'!tR&B!tR09!#V#,f<O2S4CQ1mf<f:!t]-4B!t]3:!t]&;f<O2f=!#fj9=O2S4D!s?%!sE04C!s;04C!sW&>O!#_w&@!#fz4<Q3n!t|%!tr'=O2!s7&DQ1mf=!sG$!#f{Q!s+G!#gGO!#gA1K!#We2M!#We%4EO2S4!$+}3L!sE'GO2S4HO2Q1;Q4FQ4G!#^b$KQ4EO2!s8$EfKQ4GQ4Hf2f3f5f6f8f9!#gA%?fDfHfIO!#f5$3!$1p2J!sv%3uO2S4I!#[G$4I!v^&ei2S3H1!$'m$S!s+$!#grd!#glAi2T!$+K$!$-O$Ti2U!s6%!tH%U!s+$!#h4/!s+$Ci2V1!si%VQ!$Eq,`<g00aPf3f2f1O4S4J!uZ&J!uZ,W2Hn!~H$Wi2X1z!s1$Xi2Y1!s<%Yi2Z2lo!s2$Zo").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#,Fmp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2g00CYS10g0000S11Q11g000OS12g00MaS13g007ZS14g00:<S15f0O2S16g00F>S17f0g003IS18g003fS19g004DS1:g004iS1;O1O1S1<Q19Q1:!s%4!sE&=O1S1>O1!s4%?O1S1@O2S1AO2O2S1Bg00b0S1CQ!tg$N<S1DQ10Q12f4g00bNS1Eg00c5S1Fg00_^S1GQ1>O1S1Hg00cRS1If2O1O2Q1Dg002lS1Jg00d2S1KQ1GQ!tA%Lg00d\S1MQ1Lf1!tI%NQ18Q1<g005NS1O!u=$!t#$Pg005kS1Qf3O1O2S1RO2S1SO2!sW%Q1OQ1PQ1Q!tF%S1TO2S1UO2S1VO2Q1Vi202sxn0112000020101S1WQ1AO2!u]%DYS1XQ12!u`&5Q11Q12f3g00eBS1Yg00fWS1Zg00g5S1[f2!tC,4!tC%\O2g00gUS1]Q1RO1S1^O2O1S1_!s{%g00h3S1`Q1ZQ1[f3!sg,5!sg%aO2Q1]Q1\O1S1bO2S1cg00hPS1d!v%$;O1g00i0S1eQ1\!s9'!vY%fO2Q1YQ1cO1Q!t|$R_S1gQ1eQ1cQ!sf,Q1\O2S1h!ty$iMS1iO2O1n010!s#$!v<$i211ni222n0!vP$1!s?%11122Q1_!vd00S1jf0O3i231zpB0123Q!yP$Q1Df1!v~$S1k!s6$!v|%jQ!yd+5Q1EQ1FQ1HQ1I!xG'l!sF$Jf0!xH'!t~$mO2Q1SO2S1nO2Q1n!tR-000!t5$O3!tM%S1o!tP%f1Q!s1'Q1Jf1!sg&p!t[-!xY1!v^$Zf0Q!w~'q!sH%Q!wy$f1Q!wZ%rQ!w3+r!w3$Q!w-&rQ1hO2Q!vq7!vf6q!vf1!v53!u~'2Q1mO2S1s!u5&tO2Q1t!uv6S1u!uy'!wH+Q1pQ1U!{I$!ui<f0O1!u^+f1!uS'f1!uR-f1!uQJ0!uQ$!sz$!uU3!tl-T!tl's!xS%!#5=$v!}A'6KS1wQ1<f1g009=S1x!sV'Jf3!y,'aO2!~\'f!yO$yO2S1zO!u_&f0Q1zO3S1{eS1|Q1{Q!sl&a!sH+!s3$3S1}eS1~Q1}g009WS20f6O1Q14Q15Q1Qf6!zU$21Q20f8!s?/8!s?%2g00OCS23f7!#4:29!}R&24O2S25!sa%f7O2!sk'!sU1:!sU'6!sH,Jf9!sM3!~P'27O2S28O2S29pB1000!s+%S2:g00P4S2;Q1Jf8Q26O2S2<!vJ&!s3$=O2S2>!t3&2<!t`1f!t#$?!s;,!w?$:!tV3<!tV'@O2S2A!sb&!t^$BO2O2!tb1CQ!xA$Q1!sT$DQ17!t%$<O2S2E!t7'@O2!s?'A!sg3F!sK'!sY$Gg00PeS2Hg00QAS2I!t&%f1!y{$000i242Ha!z/$4S2JQ2GQ2H!si'!t'/!sF$K!tl'!uS'=!xK%LO2S2MQ!tp,!sF'>!sF%N!u#,!v;1?!sF%OO2S2P!uA3Q!t\&!u+&!sZ'@!sZ%R!u;,!u5'S!u51!t9$2RO2S2T!u@3U!u@%f;O2S2V!u0+f!vT$W!t{/f!xs$X!tk3Y!tk/f>!t[5Z!t[5f>O2S2[!tZ3\g00QeS2]f?!v>3A!ub%^O2S2_O2S2`g00RFS2a!#4V%2_Q15O3O1!}c&@Q1g!se$!sn1B!sn%bO2S2cQ1Jf@Q2c!~x%D!s2+O3!uS'dg002ES2e!sB&S2f!v1&!s4%gQ13!{\+fA!t<3C!t<%hO2S2iO2S2j!xn%2jQ2i!{Z,S2kg00S<S2lfA!s@$S2m!sN$iQ15O2!t3$!#343D!|^'nQ1DfBQ2nO2S2o!}=%2o!s`$!t0,pg00ScS2q!sP+r!vX'n!vX$!#8>&JfC!t83E!t8'sO2S2t!sU$!s~'ug00TIS2vfCQ!sF%w!s~'s!sO$S2x!t%'DfD!t%3F!t%'yO2S2zfD!t$,{g00ToS2|g00UKS2}fDQ!sM%~eS30Q2~Q2]Q1JfE!s{3G!w=$3!s'$2O2S3!#8S%fCO2S34O2S35Q!yP+34!yP0Q1JfF!sx3H!sx%6O2S37O2S38!yu/fDO2S39Q1JQ38Q39!yf&!s3,!uK+3:Q2e!s>'S3;!yc&39!xS&!#6>,G!tR3I!tR%<O2S3=O2S3>!tL&EO2S3?O2S3!#5f%3@Q3?!xk-3AQ2lQ3>!s<$S3B!sJ$?!yq4fFO2S3C!tN&H!tN3J!tN%!ub$!tA$FQ3!vo$G!z1%3G!z113HQ2qQ!sL+I!w5'C!y,%3J!w6+Q1JfI!t=3K!t=%KO2S3LO2S3M!tt&GO2S3NO2!zE/3OQ2vQ3MQ3NO2S3P!t:'N!t:&Q!zA+Q1JfJ!t:3L!t:%RO2S3SO2S3T!t:&HO2S3UO2S3VQ3T!t=,WQ2|Q2}Q3TQ!sE%XeS3YQ3Xg00:ZS3Zg00;:S3[O1g00;fS3\Q!s3&<FS3]Q12!s3%dS3^!s3'=BS3_g00=fS3`!s;'>QS3ag00?0S3bQ3bg00?PS3cg00@0S3d!#A8$@[S3e!uW$5O2S3fg00A>S3gQ!s<&!yK$hO4g00AeS3iO7S3jg00BEQ!t9&Q3cO2S3kg00Bgf0f2Q1xQ10g00D9S3lO!#A;$0g00E3f0f2O2Q3lO3dg00E_!tH%f1O3O4S3mi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q2Ef0i287__arith!s<$8Q2Eei293H10!s7$9i2:2H9!s2$:i2;2H8!s2$;i2<2H7!s2$<i2=2H6!s2$=i2>2H5!s2$>i2?2H4!s2$?i2@2H3!s2$@i2A2H2!s2$Ai2B2H1!s2$Bi2C2H!tF%Ci2D1H!s1$Di2E6__sat!sM%Ei2F!s6%!si%Fi2G!s6%!t,%Gi2H!s6%!tI%Hi2I!s6%!te%Ii2J!s6%!u%%Ji2K!s6%!uE%Ki2L!s6%!ua%Li2M5cstr!th%Mi2N4cstr!s4$Ni2O5heq_k!s5$Oi2P!s5$u!s5$PQ!#FS%~Q1}Q!#F2%!#E{+22Q25Q2:Q2>Q2CQ2DQ2FQ2JQ2KQ2MQ2QQ2SQ2UQ2VQ2YQ2ZQ2\Q2`Q2dQ2fQ2kQ2mQ2pQ2rQ2uQ2wQ2{Q!#7F$35Q3:Q3;Q3AQ3BQ3HQ3IQ3OQ3PQ3WQ!|?$p-0p-!#Jk$!s%9g00FZS3nQ3[g00G:S3og00I;S3p!sD%GfS3q!s1%1fS3rO2S3sg00]SS3t!s>%^<S3u!s1&]S3v!#Re%S3wQ!sa+GS3xQ3xQ3rO1O1S3yO2S3zO3S3{O3g00HOS3|Q!tC$Q3s!s^%Q!sY&yO1S3}O1S3~O2S40!sW$IdS41O2S42O2S43Q!u9$Q!s/}3o!tl'{Q3sO3Q!tG%4!sN'4!si=!sJG!sSP4!sSa!sJ}!u<~!u<@ZQ3[O1O3!s$~!s$4Q!#9k+V^S45Q12Q!s+-g00JPS46Q12f7O2S47f3Q!#:9%O4f!sR+!sG$9O2S48f5!sG,S49O4f1!sx/!sR&8O2S4:f4!sR/;f9!sD&6O2S4<O4O4Q!#;A+JnS4=!#:%+aQ3b!s%$cQ!s=:3_!s=9!#;V%L9S4>!s1%W<S4?Q1!#N_$4@g00WaS4AQ3fO4Q3iO7S4Bg00L\S4CQ3bO1!t&@Q!s}$Q1=O2S4DQ4A!s7'>O2S4E!sy&O8Q!ss'!uMmQ3fQ3gQ4@!u-+F!t4'g00XHS4G!sc7g00XlS4H!sB7f;O6S4I!uhBD!tE0!uT{!vf%4?Q4?!#hG%O2S4JQ!wq1KQ!wlO:!ss$!#i?'4!#Cn$4M!w~-!sC&2S4N!x'c!tkLE!uK0!yC~Q4J!vX+O!t4,G!suWg00KRS4PQ4M!sz+Q!u_BM!tR0!ua]g00YPS4R!w=:O6!w?JNQ4Ag00Z4S4S!~|%M>S4T!sB$JQ4EO3Q4MO3!w_~!w_$4PQ3h!vc+U!t4Bg00ZW!s?7O5S4V!upI!tC%!#3A,WO8O8S4X!uX[j!s_C!t]G!}8%;O2S4Y!th+Z!t$,FO8!}C]!vuCQ!vZR!|X,[!te^!vWi!zp$!#OA%PO2S4\!#5H0!#5E%]O2S4^!{6+!tH,O!u8_!tnF!#6I&S4_!t4D[!wLP!#<P&S4`!u:G!syG^!sy+a!{;l4LO2S4b!t$+c!t$`4YQ4A!xd&4\Q4b!xA6!v|:!#8984_Q!#>O9<O6S4dO7S4e!t&,ZO8!s$?Q3kQ3mpB212!#R6$!#R+$7i2Q4__x1pB012Qi2R4__x2!s4$Ri2S4__x!#r@$Si2T4__x4!s4$Ti2U4__x5!s4$Ui2V4__x6!s4$Vi2W4__x7!s4$Wi2X4__x8!s4$Xi2Y4__x9!s4$Yi2Z4__p!tL%Zi2[4__p!tL%[!#Q'C!#gk%7!#\,$4f!s6&3f7!#[J&!#`H$!#Fj$gQ13f;Q17f4f9!#^@+Q!s^+;f4!s^,!s8$8!#eJ,f:!t5&h!t%0!#aJ-f=O2S4iQ17f=f:!t1/hg00[;S4j!t,07!#b}$f;f<O2f>!#b`+!#kR-f?O2S4k!s?%!#]p%4l!#lq+!uR$m!t\&@O2S4n!sR/Q!sR-!#_1$!t7$2Q!sM1S4o!sv&;O2S4p!s3&!sv$q!s3&BO2S4r!t'1kQ4k!uD&=!t,&@O2O3Q13Q4kfHO2Q!u21!s+t12Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[f0Q17fL!$+a%!#fX,L!#b]2N!#EW$sO2S4tO2S4u!#b]%JO2S4vO2S4w!#n`$LQ!sG%xQ4vQ4uQ4t!sf&Q1QfMO1Q4wfLfJf2f5f8f9f;f<f=f>f?f@fDfEfFfGfKOJ!}V$8!wC&IO2S4ye!s:$!#_E%!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#_$$I!s+$!tN%K!s+$L!s+$M!s+$N!s+$O!s+$PO4!#t'&yO2S4zQ2eQ1Jf4!v[3!#|^$4{O2O2S4|!vX&!s3$}!#}Z&DQ4|Q4}O2S4~!#cP%2f1Q4~O3S50eQ50!sP&4{!sE+3Q4{O3S51eQ51Q20f7!#}c-7!tD$52Q20f9!s?/9!s?%3Q23!#|9%Q4m!sE&2!#}a+2AO2S54!z0/Q2;Q28Q2?O2Q29!sN'B!yS2;!uv&2L!ug$5!#vP&9O2S56O!#|61!#`X/!#x7$:O2Q2EQ4p!#x&/<O2S57!sc3!#x#,=!#x#2!#w|/2XO2S58!|I-4!#{h%2R!t>%!sN&^O2Q2g!t4;Q2h!t5Ai!#y%0Q2]!#w?%!#r,+2c!#xW0A!#q`%2iQ1J!#v]&59O2Q2j!#5n-e!sB&!#x-&i!#qI-!#vU$7Q2oQ2n!#6},2l!#vM%!sC$n!#pa-2sQ1D!#uk&5:!x5%5:!#p2/Q2q!sH&Q!#u|+J!#u>&5;!#oI,Q2v!s>&!u^'y!#9+$5<!#oB'fEQ32O2fE!s[,|Q2}!s=&S5=eQ5=Q2]!#t/&!#uZ,9!#uZ03>!vT&3?Q1J!#sA&O2Q3@!vR0!s@'!#tv&?O2S5>!vV,!#rz$7Q3GQ3C!vV0!#rw&!sD$C!vW/3NQ1D!#r&'5!$,-%5?!vX3!sI'Q!#r<+J!#qG&!vW1!s<,!uS%U!vX&@!vX+Q1JfK!#3`2M!~%%!}`$BO2S5!#{_%fIO2S5DO2Q5C!w01Q5CQ5DO2S5EeQ5E!t;$!#a0$!#_r&!#^C%!t#$F!#^?&!#EEZ3gQ!#MO+5G!#C7'5G!#Bs<!#Bk$!ul$7Q!$Cw%5H!s3&1!|m0Q!$;Z&fKO2S5IfIO!#oN$8!x]&4vO2!#9-p!#8zAi2\!#ov$!t>%\i2]7!#qF$!#ox$]!s+$!#9C63!#B%+!wB$JQ17f1Q4}!#6D$KQ1!#Aq%!$:O%0!$:O%7Q1Yf3!$:O-4!$@k/ef5!$AM+S5L!#~9$Yf4!$:k-!sY/f!{'$!$:wL3!$:w/0!$=N-0!$@]/!#:0%Mf3O2f3!$@>7f8Q!$:y-!$3K3!si&NO!$;0+3O2S5OO2S5PO!$:f+5PO3S5QeQ5Q!sx&5N!sE+4Q5NO3S5ReQ5Rg00j!#3k%f5g00kLS5S!u',!$:r$5TO1S5U!#G6'!$5N,!sG&VO3g0086S5WQ!#Ho,O!wj$0i2^1x!{?$^!s>-!#[#$kjS5X!s~&1f0O3O1i2_1y!sU$_!s[%S5Yf5f5!uA%f5O2S5ZQ5UQ5Vg00lHS5[g00lmS5\!tK'2Q5SQ5S!tL$!tG'!s1,5\!v4'Sf0O!|c$!s>%T!sy%mKS5]Q5\!s%&!sz+1F!s}&5SQ1Og00n1!vF$P!w}'PO2S5^!vW&!v=&Q5[Q11!sn-IQ1Q!tj1g00nRf8!sW'!ss&!v{+_O<OBO<O<!#x\-0f:!#@e-:!sQ%`Q23f9!#@W,!#?^$a!#;m&@!s>'Q55!#?32;Q2A!#@^$54!sK'!$?`,!zQ$!$>s%Q2!zB$S5b!zE&:O2S5c!#@lDQ2O!#?U/R!#:9'2_!#@k<Q2b!#?]@cO2S5d!#5q,!#@l%f=!t<-f>O2S5e!#B5/?!u%5!#B2,@!tD@!sh%@O2S5f!#A,4!#@;%!#A,+i!#A,0B!#A,&nQ1J!$7Z&5gO2Q2o!#A,0!#@O+15!s1&!#=U&!#@E$7Q5:Q2s!#A,0!#@E%!#@w%!#A,,yQ2z!xD%2z!#@{3!#@P%!#@B'33!#@q1!#@9$!sD'2!#S+,Q1DfFQ37O2fF!#@n1!s=%S5heQ5hQ2]!#?|'!#@n+?!#@n1F!#@n&CQ1J!#?r&O2Q3G!#@n1!#@4+15!s1&!v<+!#A/%5?Q3N!#@k1!#@%%!#@]%!#@k,UQ3V!v=%3V!#@`4!#@6%!#@$+J!#?9&!#@`1!s<+!sM$5D!#@`%i!s7&4wQ4u!#@&14uQ4vO2S5jeQ5j!#XQ$!#XT>!#z[$!$%&+t!s+$!$%h%Q3}O2O3Q3sO3S5kQ4!~}$l!s[&5l!#{8-!#A2+!#yy2Q4<!#xu-!#yj+:!#y`/5m!#y`47f8!s_-!#zW,O4!#B5B!#BL]D!#BL'n!#^]+!#_J9!#_G8:O6!#`{A^!t80!#r~~g!#d~,5o!uGDI!#rLG!sx,p!#vJ^!#l,N!#g2$S5q!#iI}!#z<&!#Cp&r!u]+s!tDD`!sH,WO8S5t!#i/a!#g62N!#g6'S5u!t$C!zx/!#g[O5sQ4d!#hA,5u!#g,H!#K8$!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Z!s+$[i2`4__p!#gM$`!#4bD!#L5$3O2S5vQ13f9Q17f5f4!#6e,!sI%6O2!#f3'9f7!#7,-GQ2HQ5a!#=L/!#=w$5O2S5wQ5aQ4p!sE1!#Fw%!#c,$5O2O3Q4gQ13Q4mf@O!#gu,!sG$8!#9Z+!s+J!#biT!#bc%!s+$`!#bi$N!#bi0fN!#Iv2P!{A%xO2S5yO2S5zO!#B}0NQ!s>%{!#@'%LO2S5|O2S5}O2Q5zQ5{Q5yQ5}Q5|fNQ1QfOO1fLf5f;f?fDfGfJfMO!#O]$8!v3&KQ4sO3!#PU~!#PU3!s+$\!s+$!#P@/O!$BE$!#PB%!tn&3Q!#Kw-!#bL$5~O1O3g00noS6!$ng$!z<$!#=J$1Q!#lO$!#Ol%!#PG&5!#PG16!#PG,6!s'$!#PJ%5!#PJ-!s\/f6O2S63O!#PMKDQ1e!s+$gf4Q1JQ1v!$IA$64O2Q1vO2Q!s0%!$iD,!u5$!y#'0O1O!|f%DQ2<!sX%12Q4zQ5K!ud04Q1Yf2!ud/3!ud24!ud/!#Rb%!#S`%!ua'!sY/!}i%!u^8S66!uaA!#Am$O!ua&7O2Q5OO2Q!s0$!ua%i2a2Hu!|&$ai2b3Hk2!s3$bi2c1!$Fo$ci2d1!$G1$d!}o'Q1Q!$Ce$2S68!v5&1Jf7Q2!vn+!v<,!$nR&!tB%S69!y8+f0!t}03!w`$!}@$68O2S6:!u0&;O2Q6:O2Q!s0$!wk/g00oKS6<!#5L&D!wB%!uz0!se1S6=O1Q1AQ1AQ!s^,!#5j'D!tx%6=!#P'&!sC,!sI+O2S6>!#V?+2A!t+$S6?!#56'2Q6?O3S6@eQ6@g0073S6A!|U+1DQ55!sZ&B!#UB'!s>'!#49/5O2S6CO2S6DO2O3S6EQ!#UO7!#R=$!s9+5Yf3f3!#Tu%3O2Q6BQ!#jT0!t-&!sa-!$eQ$1O2O2O2S6F!sO<5O1S6GO2S6HO2S6IO2Q5]!vJ+!s%-DQ!#Ul8!s1/D!sS'x!#WL$ohS6J!s:%g010KS6KQ1Df1f0O2O4O2i2e1m!sc$e!s+$1!vi$F!wT&6F!wI'!s=%O3eQ6:Q6I!tp:8!tpF8!tp/Q!tk'Q6KQ18!tf,!ta01<!s%$!y7%<O2Q68Q6H!tR:O!tRFO!tR=O!tR9S6L!w~$PQ5^!}d'Q6G!#Xr%!tL,Q!s%$!tD9!#Xo,!#Z[,S6MQ3rQ1!#[l%!zb&NO<OBOBS6OOBO<f0O4Q6EQ6A!#bL+4O2S6PQ17f4!{b&QO2Q13Q!s;+D!z8%Rg010oQ6PQ6Q!sC,IO2g011X!s>$PQ1xp-0Q6!#_r$!s1%Q6PO3eO3!|0-7!uF07!s=&5XQ17!vU&!$%L$!#^=&6Sf4f4!|F&4O2!yS&6OO<O6f2O4Q6R!uK$7Q1!}x%!s1'!~s$T!tI>6S!vQ$5Q6N!s|-f4O4Q6TQ20f@!#\T-!$nP$6UQ23f?Q2_O2Q4kQ5d!#Sw&9!#[FC6C!#[F-!s4$6T!sZ1!#[>,6C!#Yx?!uU%V!#Bd,4Q2;Q5;!s@$!tc';O2S6WQ6V!#Aa+38!xE&!#6A0!tp$3!uY$X!ts,36!vn+3=!sY1S6!$p+/Q3D!$p,36!$p,03E!#[q0S6[Q2]fG!t%$!#X^,=!#[t0H!#X]&EQ3FO2Q1DfH!sr$!#[q0!s:%!t{'EO2S6\!$hF-fIQ3LO2S6]!sL%6]!s6$!#[~-!sH%Q17Q3L!#Xg/SQ1DfJQ3SO2S6^!v}%6^!#\03!sH%!u='S!#XF$6_!#5U&C!#\>1KQ5B!#5s+B!#\>-4xfL!#\71!$&=%6`eQ6`!$m4%M!#GL2O!zc%aO2S6bO2S6c!x}%!v{+6D!#\[05{!v|&6DQ1JQ5{!y3&Q1D!s3'S6d!#\f0!s>$Q1xg012>g012dO2S6eQ6Te!#o2,Q6d!w/&d!sz'!#[2$1Jf!$ti3Q!u-%fO2S6gO2S6h!tI&ieQ6iQ!#tZ5!#tPD!#V%:Z!#QwC3gg00_;S6j!tH$hg013J!$Ga+!#Pu+!#RhE!$OF+6k!#uPG3Q16Q17!%1j+!y{$!y>'f1!yl&l!|X-Qf0fIfDO!#uX'!|F'5!#L'&!#Kq~!#Kq+Ni2f3Hk!#uF$fi2g3Hu!s3%gi2h6heq_!s6&!$i~$!#L5&!#aw$S6m!#Ep&5!s+$!sB$0!#Df+0!#Df1!#EH%c!#;<&!sN&!z:$!sO12f3f0O!w2%CO!#sp'AO2S6nO8!#J?%g013hS6of2O1O6!|/&!#JZ&DQ6=!#Ff%!#=f$!%&-$b!sz$c!s+$d!#Kf-Q3xf0!#CD$!sm$DQ28!#HU2!#F,&5bQ5OO2S6pO!#F,,pO3S6qeQ6q!sP'!t%-5!$VC%6r!sY+4Q6rO3S6seQ6sQ!#F['5!s^06O1O1S6tO2S6uO3S6v!sM3gQ!$4#$!%;X-O3S6w!#FeJ5f5Q5ZQ6u!#F#52!x6%!t%+!#={&x!tC&O1S6yO1S6z!#FA;!#B{H!#BJ-6tQ6z!#BEN6M!vI&Q6y!s^'!sa'3x!sa&6xg015GS6{f6!vQ+!#B{&6!vV$<!#tk$!#BY$w!$6f&!$6W$B!#?B-B!y=$23!$1]'4Q15f!z]$|!sL&!#oc$!s1%!x+$}!#>x0;Q5g!#tb-5g!s1,cO2S6~!#>A+5!#K9%f;O2S70O2S71!#@L=6XQ6YQ6ZQ6[!#sa%>!#@W$4k!#<]%!#rc/!#@W1fA!#sPEAO2S72O2S73!#>`-Q2]!#='&!#>]+L!#>]0J!#>]&SQ3TO2Q6^!#>V0!#='&!#>V$SO!%#s/!#<r%S74!sI%74!s6$!#>S-!#=<&7!#=9%!#>S&4tQ4x!w&%4x!#>I3!#=D$!#=d&t!#=r-6c!#>F1MQ6b!sR+6b!#5c$75!s7&5zfN!#>I1!#^%%76eQ76Q2]Q6h!#r]$2aQ3JO!%'s,P!#<W2RO1O2S77O2S78O2S79!v]'NQ1JQ79!#s5%Q1D!s3,!#>;-!s;&!vn'NO2S7:!vq/Q1JfQ!tE3S!tE%!z-$<O2S7=!%#B$7>!w>&>!s6$!w>-Q!sI&Q!#tG$!w?-5D!t4&R!t43T!t4%?O2S7@O2S7A!$4`$7!$?O%7B!wn3Q!sI&Q!#tL'!%'8$S!t%3U!t%%CO2S7!sy$EQ4vO!#uP2!s<+!xe%v!x9&F!t&'!u,$T!t&3V!t&%GO2S7HO2S7IQ5IO2Q7I!xf1Q!s?&S7JeQ7J!$OOD!#u|%oQ5kQ!$x-8~O1S7KO2S7LO3Q4!%3v$7M!s`&!s/0!$rD-!#v4>7f9!#v40!$pY/;f3Q!$p00!#s?t!#of+7N!#s?cb!sx0!#s<]!#tsEQQ!#tFH!#sS\!$`0l4\Q4J!$ZJ45oO!$c^]!$_8+!#t6F!$_E,!sH;a!#tzoS!s/$^!$b|&!#gZ'7O!{}$!$]MH!zR/!u+:e!#K#I\!wU$!$A\'7PO!$]XM!#K9$!s+$!#uQLY!s+$!#uW%!$\XE7Q15f2O2Q13f:!$\3$3O!#uF27!#=&,f:O2S7QQ17f:f8O!#uQ27Q!#?M0!$ZA0!%?C%!s{$;!#?x15wQ4pQ4i!s;07QQ7!$H/%!#jf+gf;!#Fz0!sx&:!tu%7QfC!#9E$1Pf:!t41!s+V!$Z#gV!$Z#4V!#9\2X!uE%S7RO2S7!#;#%fMO2S7TO2S7UO2S7VQ1DfVQ!sJ%WQ7SQ7R!sc&Q!$Z'%7UQ7TfVfM!#v8%!$Ys,fUO!$Xk$!$Yu$PfL!$Gj~!$Gj5!s+$!#v;5i2i6heq_!#QQ%i!s+$!#vI'!ty$3O2Q6!{3%8Q1<g015kQ65O1S7XO!{3%X!sD+f5O2S7Yf0!#tH'!#nv+8Q1<O1S7ZQ7Zf4Q7X!#nu'!z3'ZO2!#Ob+1Jf=Q2PO!t$'4O2S7[O2S7\!#?/&f3Q7\O3S7]eS7^Q7]!#hC&uO2Q6veS7_Q6v!#OX+6!#OX/7O1O1S7`O2S7aO3S7b!sM3gQ!$GF$!#OX17c!#OXJ6f6!#ew%6O2Q7a!#O_4!#OG$!tY&dO1S7e!#OGm7`Q7e!#OGT7O1Q7d!#OG=Q6{f7!v;+!#OB&7!#OB2S7fQ7c!$E70C!#OE-!%RI$7gQ23!$@<&7hQ4r!#O6&sO2Q6W!~w/S7iQ2;Q2t!#N{$7jQ6}!sT&70!~H/33Q57O2S7k!#et17l!#hP536O2S7m!#f^,<O2Q6\!s`1n!#fV0K!#fV37o!#fV0LO2S7!$,L+!sI$q!#P9%?O2S7rQ2EQ4q!#JS%7!#hK1S7s!#P?/B!t?5t!#PB5BO2S7uO2S7v!tI1wQ2]!#f+&7xQ2aQ6_!#P='K!#L^%5BQ5CO2Q74!#LN+S7yQ2e!#Oz'z!#R<&B!#:?,!#O[%7Q4xQ4t!#:?+S7{Q2l!#e|&7|!#P1%!#K~,6bQ1D!#OS%S7}!x4%7}!#KY/S7~Q2q!sK'80Q!#Om+{!#K2,S81Q2v!#On&8!#gj'!$^u%8!$E,,OQ6gO2S84fO!sd,5!#PW%!sC'6eS87Q86Q2]!#OG&S88Q2aQ3Q!#P]'7=!#P9&UQ1J!#N^&O2Q7!$q:,S89Q2e!sC'S8:!#P7&!s4$;!ve,!#NR$7Q7BQ5!#nM,S8<Q2l!#NU&S8=!#OX&!#T#,vQ1D!#N%&S8>!vg%8>!vg18?Q2q!sL,@Q!#ND+J!#M_&!vp0AQ2v!#Mx'8B!vq'I!vq&C!#O&/U!#<L2W!#<L%8!u+$EQ5|O2S8FQ8!$c6'S8G!#O,%!sE+HeS8IQ8HQ!#iV@!#EzF!%1i$16IS8J!s=&7OO3S8K!s-$!#Er&!#hMD!|3$0!$-t%!#`8,!#8k,3!#hC'NO!%OS$!#hA&M!s^&M!#GC,8L!sa/!#>M~!#>MK!s+$!#>C/O8!x9$!$TQ&!$1{$S8Mg016l!s8%Q!#<i$!#<Z$!#8@97gQ7hQ7iQ7jQ!#7#17mQ7nQ7oQ7qQ7rQ7sQ7tQ7wQ7xQ7yQ7zQ7{Q7|Q7~Q80Q81Q82Q85Q!}L%88Q89Q8:Q8<Q8=Q8?Q8@Q8AQ8BQ8GQ!yYG!#KR:P!#K0H!#O_$8K!#Rd&!#JsAS8N!yb$4Q1Pf0O2S8O!#7`&ef!#?M/!#7_,QS8Pf0fNfJO!#o-'!sZ$8!#Dt~!#DtN!s+$!yM13!#m>'7[Q8MO3!#C_/>Q2TO2Q7YO2S8Q!#CU'4Q8QO3S8ReQ8R!sW&7aO2Q7beQ7b!#CO+!$7A-xf8O1O1S8SO2S8TO3S8U!sM3gQ!$^D&!#CO/8V!#COJ7f7!#CO%7O2Q8T!#CO:!tY&WO1S8X!#COm8SQ8X!#COT8O1Q8W!#COA!$aY'5_!#k_/8V!${-&53Q20fD!#C@-DO!#k_$Q5c!$2U%~Q2G!sF'JQ57!s=$!#Pz123!$u=&8Y!sR%fDO2S8Z!#Ag&2!#CI'38!#AB18[Q2;!#C]'8\!sN'3O2Q5!{y'1DQ3>Q2[!tH3S8]!#C|51ef?!y%/S8^!#S@,ef@!sC/!#=F%!#:}%efA!yc0!t<2_!#DX/1efB!#8G-`!#CN38a!#CN4Q8`!~h24S8b!#Dl%A!#n#%r!#?,&4!w13!#Df,D!#n#?39O2S8c!t6/!v>&4s!$0f/a!u{+5y!t<=Q6f!$0n@g!uJ1Q2]Q3?!y[%!#o2'!#}u$3S8d!#BD'3C!#BD%1<Q1J!s5$!yw$!xb$!s3%S8e!#kZ0!s>$Q6eQ2E!$&`/8e!uA%8e!sk'!%k`%N!sn&feQ8fQ2]fQQ7!tg07!tg'g!#G_'R!tf&7@Q7A!t^$fRQ7@O!$0U1!s:%!#I`&@O2S8h!#q$/SQ7!{s$!%#u%8i!s6$!vK'Q2l!sH&Q17Q7!#D#/7HQ1DfTQ7HO2S8j!#C~%j!#lB2!sH&!u@'!$%=$S8!%6/%Q8E!#k{0fUQ8!$bL+8!$bL%8l!sf'WfVO!#q50!#Xn%8meQ8m!$0X%W!#D?2Y!|z'nO2S8o!#Kz%NO2S8p!w0/8p!t?&q!#qn-X!su3Z!su'rO2S8s!y:'!s{$OO2S8tQ1JQ8sQ8tO2S8u!yG%!s6&!yD1!s;&!wi&!s1%!#qu0Y!tL3[!tL'vO2S8w!tF&PO2S8xO2S8y!x:&yQ8x!x:0Q8w!s9$!sD$x!x;/!si%QO2S8z!tE&Z!tE3\!#3|&S8{Q8zO2S8|!xd&|!xd3Q!sI&!vu'z!vu&}!vs+Q1Jf[!t13]!t1,~!tb&RO2S90O2S91!y@1Q8~Q90!t1+90!t1%9!#[a'!u<$\!t13^!t1+9!%|Z&SO2S94O2S95Q93!yu1Q93Q!sB%6eQ96!#e;E!#;4$!#rJ&!%kC-7KO1S97O1S98O2S99!#re597O2S9:!#r]+9;!ss&!s/+!%j\+!%lG-xQ98O1S9<O1S9=O1S9>O2S9?!sR09=O2S9@!$k$+40O3S9A!#sL$!#tB7!$Q;$9B!t`+!$kt3!sQ'9>O1S9CO2S9D!$l829@O3!s:&40g00\A!$KT$\jQ1!$I9%3sO3O3S9E!t[$41!t8+!ux0!%hl4!#uT=!#uO%f4!%/2%:O2S9FO4f2Q!$lW8;!sO&;O2S9GO4f3!sB'8f6!$m=,9H!#v2]!$l?[=O6S9!#uxBJ!$lB~!$lB2!%_F'9J!uJC!$ipN4!~f$S9!#LP&!scA9K!tZ0!uiH!trb1:!tr+L!trILQ3g!%_1+!%RmE!s=:R!u/Vh!%fC0!%baJD!#Wq'!%Ze&hQ4NO3S9MQ9L!%bZd!$q/PQO!%]a~!%]aK4\Q4@!#yT49J!tm^!$r6EQ!#UpN!|V,!%m\$9!%]{'9!%_5HW!vM`!yO&!yI+Y!#|{K!#|NF^!srJ!$t'_!#6~8>O6S9P!$JOP!%qb,!s$9!#~Opi2j5__x1!#Lr$ji2k!s5$!$Y{$k!s+$!#~mL!s%$!$u4$<Q17f6!$u4/!$s|$2WQ17f<!%\;/13!%Nr$f;!#LW&8dQ!%[=8!#wd%f=!#G;-GQ2H!#~Z1S9Q!$#E2!#NF%7!%4~%!sT/Q4mQ5eQ4q!s;1!$8c%f;!tG&8!$#5$4Q1Pf=!sr+=O2S9R!u;$ifG!#E6&f<f=!tp'!s+h!$#PZj!s+$k!s+$!$#\/^!$#\4^!#F{2`!#JX%9SO2S9!&>9&UO2S9!s'$VO2Q1Df^Q9S!#Ky$9U!#B{$9TQ9S!sh&Q9VfUQ9Uf^Q1J!sH+!#WI'U!#X'/9Wf5f;!%Zv%AfIfKfPfQfSf]O!#`z$!#h{%!sf,T!#XN0!$no%fTO2S9X!yg%3ei2l3H1!&9r$li2m3H1!#c,$mi2n3H1!#j#$n!s+$!#c-~!#c-9i2o!%Id%!tW%oi2p!s7&!tu%pi2q!s7&!u;%q!s+$!#ca;!vC05L!v7%7Y!v,&!$%a-Q61O2S9Y!s7$!s[%!$v#&6!$v#17!#[e,9Z!w5%Y!$Lh$!$v#&!sY/!%$J$!$v#%S9[!$v&0!z1$!$U2&6f0O2Q2?O2!s/$!$xD0!$Uk$O!tX+9YO2S9\!u#7f0O2S9]!te'!tBA!uv&9ZO2S9^!tN&Q!s0$1AO2S9_!tR=2!~T$`!vS9!ty-^!vD9!u\%!v7&a!ts2!tF4!wc5!uY,!w@/!tm-?!wA-!t,C2=!u=89^O2S9b!vj+!tu=g017Pf5!w_$g0182S9cQ17!s8&Q14Q9Yf5O!%#Q%9Y!zA$9bQ10Q!sO%!&To'ef8!~l1d!sf&d!$8u$!tr,f1Q1Y!%b~$!ux'9Q5c!uk&S9eO1S9f!xm>!&aC'ef:!tB1gO2S9h!$'A$9iQ!s6%j!%Pw&1Q17f8!sc,9!sc1kO2!$|O+9!#6a%!#w?,!tP-!&a='e!$9i0S9lO2S9m!$+Z$9l!{w2S9n!$3v,D!uz%DQ9jO!$|4B9Q9jQ6>!yl'h!tg,:Q1ef0!t:$!y3,!#oq&!$-E&9o!wI'f9Q9oO3S9peS9qQ9p!$]95<!$]9%9!$]9+;Q9rO3S9seS9tQ9!$]<,<!sa0=O1O1S9uO2S9vO3S9w!sM3gQ!${d$!#iT/3S9x!#p9J<f!$x]%f<O2Q9v!t#'!#p92!tY&yO1S9!$]'n9uQ9!$]'U=O1Q9y!#p9A=!v;+!$4b&=!v@$!$4b-9{Q9xQ20f>!#p>-!&ea$9|Q20fI!s?/!&YW$9}Q23!$px%S9!$\@%fHO2S:0Q7!%uU%Q3TO2S:1!#@M-S:2Q2;Q3MQ5fO2S:!%dr'MO2Q7!#cD,5CQ7uO!#ng2:4!#o}8C!|D0:5!#o}/D!#:K,:!$tv+!}%+E!sF/7!tB58!#p'2F!sW/9!#p'3::!#p'5:9O2S:;!#p-1:<!u:&5x!#ny/f!tt+78!#ny=7;!#ny?7<!#ny1!#qB$G!t9%:!$HE%Q5D!#qB=J!t0@4v!#p'3!#mO%S:=!#nD,@!#e8$:>!#nD'S!#nD&DQ7EO2Q8i!#I>+S:?Q2e!#mw&:@!v%'!s4$!%$E+Q!#mQ$7Q8jQ7H!w~,S:BQ2l!#mv&:C!#n1&!#i&+8DQ1D!#mF%S:!${m%:D!#hY/S:EQ2q!sK+FQ!#m`+S!#gu,S:GQ2v!#ma&:H!sJ'R!uh&!&``&1DfWQ8nO2S:JfW!sd,K!#nJ%!sC'LeS:MQ:LQ2]!#lt':N!#m},!$ay$S:O!#m}'8w!vj&8xQ1J!#kp&O2Q8y!vr/PQ2e!sC'S:Q!#mM&xO!#mM,!#k]$7Q8|Q8z!v&/RQ2l!#k`&S:S!sJ$z!vq/90Q1D!#jw&S:T!vr&T!vr2UQ2q!sL,VQ!#k:+J!#jN&!v{0WQ2v!#jg':!%cj%Q94!u{&Y!v|+Q1Jf]!#K{2_!#8^%2S:ZQ9XO2S:[Q:Z!t,,\!#kq%!sE+]eS:^Q:!#8&&!%o?3!#fQ$6Q12f!s}$_f1!#f[+!$7ON!$7D%S!s8'NO3S:`!%LU-!#U5F!tu&!|a%!$ux$gf0f1O2S:af1O!$7J'!#P?$!$yB+efV!#610bfUO!$y,0T!su&TQ9WO2S:c!s-$!$7`~!$7`Fo!s+$!&dR$!#Lb<9ig018VS:dQ9hQ5cQ!#@&$!#?R$!#;8/!#;%+9}Q9~Q:2Q:3Q!#9^1:5Q:8Q::Q!#7V&fEO2S:e!%dE+FO2Q7:!#6D-S:f!#6G/H!#8v4g!$$f0U!#8k2h!#8k%77O2S:i!#8n+7;O2Q8h!t=1j!#8i0!%2T3S:k!#8l0D!t>3lQ:=Q:?Q:@Q:BQ:CQ:EQ:FQ:GQ:HQ:KQ!#4G$:NQ:PQ:QQ:RQ:SQ:UQ:VQ:WQ:XQ:\Q!|L$!#uBS9D!#u#6!#QX$4!{4$mO2S:n!#tv3z!#t6$:o!sf1!#u;6!s%29CO!'<Z$:pO1S:qO1S:rO1S:sO1S:tO1S:uO2S:v!#t?39O3Q9BO3S:w!#sw'O2S:x!tl&!s/+!ta+7L!s/&9A!#t[%!uL&y!uG,!u9G:uO1S:zO1S:{O1O2!sL0:r!s7+99!u'37L!u'&O3S:|!#uU%!u/'}!%d59u!s+$v!&Us+O2S:~!t='{O2S;0!#wC'!vG2!sN,qO2S;1!sN+!sE+9:O3Q9EO3S;2!t_-S;!&aI&!s/+!to;!t2,z!y@$!v+0tO2S;4!sV:pO2S;5O3Q!tI26!wVB;0!s/'1Q!ve2!tz'n!s/4!y-+y!sA3!ua6!sJ'!tY+!sw?!t$=!sJ>!uR<4Q!{70!tN=!uPF!sJK!&fqx!$tE@4Q9GO4f2Q9H!#}`,5m!#}I'9Ff;!%k2-O4S;7!$tUv5r!%8$0;8!#m7I^Q4A!#zV,8S;9!#sHY!tAK9L!&_v1S;:!#vRZ!v1B3g!t6,!t1,G!sr[!#rV+9I!#yj]!$y9Ea!w|D!$z3/;;!#{I^!#}e8;8!#};KM!#};25rQ9LO3Q!&X\,O8S;<!tp[B!tWO!yp0=!tA[F!wjC9O!{MBNQ!&l62S;>!t]D!&aY~!&aYD!$#E'E!#{v5FO8O8S;?!tp|!&ZV,7N!t;%@!x-[!$'^O_O!&`/~!%{N,;A!t4D!$%-,Q!uz%B!sZD`!xj`!#~c%!&`#';C!suc3g!$#Z+!sr`!#:u$9!$7I';D!tia!$'E$!&a_';E!suC!%&9E!~}9;AQ9PO7S;!#3OC!yWF:`!#Tx'!sS?:`!%2x3!s$G!%'Uuj!s+$!$'rW6m!#V4%6f9!#YU';G!s;&!&4o$!s3&!$P`%;H!sL'I!%a=$!#\;+f5f8!&_x$!sI%!$&=%!sF&5aQ17f9f!&Tv,!tJ'!t5%!$+^1!$nl%f7f?O2f:!$+],;!#`<%f>!$IV-!$'H%qQ17f@!&`<$!s@&!$,5%!$+J0!$,21!#vm%7!%HF&;J!sT35eQ9R!s;09QQ5e!#VG%CO2S;K!s3&EO2S;L!sR04!'Jp%f=fBO!vK$>f!%n[+A!$,v%@!$,v,D!t^+!&7?%;LfN!#a'-1gfCfDO2S;M!sQ%;MfE!#i}2!s+~!s+1!$-\s_!$-\+DQ1Jf_!#a\2a!#^B%;NO2S;!$SS&VO2S;PO2S;Q!zY&JQ;OQ;PO2Q1Df_Q;NO2!s8$N!sk&Q;QfVf_Q;PQ:bfUf2f3f4f5f6f9f;f=f>f@fA!%/G%LfQfRfTf^OP!}m$8!wU,:c!wL%:cQ9UO2!$ij~!$ijF!#_WGO3O6O8Q!%XR&9O1Q6of9O1O6i2r2HlpB012r!'c\$4Q9kf8O!#{d+Q9e!wj%9n!#`7m:eQ:fQ:gQ:hQ:iQ:jQ:kQ!#]zl!#5R+!#gK8:_f!&Wo&3O2O4S;R!#gFISQ12!#gF%:`Q5rO3S;S!#Cl%7O!s7$O3Q4A!#9W-!#8ZJ!#7[,!#jW$gQ1eQ:af!{g$T!$+h,f!%ac$:a!#gi0!}L%f0!{L'O!$3K$8!sv1!zy%!$-~/!$~a$:c!#gg~!#ggl!uD/!$+0%!uD/!&M}$Q9h!$5X+!sQ%!$'1$S;U!sT/70!#3f$V!w>-!%b?$ef;Q57O!$-%%;!'uQ$S;X!$+L'f0!sF&!#k}&<!#k}/;YO!$5:8DQ;U!tY&Z!tD,!t#'f0Q!s`4S;[!sc&;UQ;[!$t=&1!#9R':Q71O3S;\eS;]Q;!&Tm&9vO2Q9weS;^Q9w!$'O+=!$'O/>O1O1S;_O2S;`O3S;a!sM3g!$#]%!$'O1;b!$'OJ=f!&'_%f=O2Q;`!$'O:!tY&cO1S;d!$'Om;_Q;d!$'OT>O1Q;c!$'OA>!v;+!$'O&>!$'O3;eQ;bQ20f?!$'6-!'ij$;fQ20fJ!s?/!'\X$;gQ23!%u$&;hQ4y!#nL&S!#;z%5Q5C!#>I0S;i!'Qs0;Q4uQ34!sW+4uO2S;jQ8c!t='DQ5{!'^m/!s+%!#oF%:6O2S;k!#B%+:!{Y$7!s1$!%HN1S;l!$&m2G!$&m,;m!#o]3;n!$&m5;mO2S;o!#oh1;p!#r=%FO2S;q!#r=+GO2Q8;!tV1r!#r=/I!tF5s!tF05!#p}2;t!#r=&;O2S;u!#r=,?O2Q:A!t=1v!#r=0G!t>5w!#r=0H!t>3xQ2]!$&3&;y!$&|,!%wq0fT!$&y&HQ7IO2Q8!&ra,S;zQ2e!$&:&;{!$&y&HO!#E#,!$&0$7Q:DQ8!%79-;|Q2l!$&0&;}!$&h&!$r7,RQ7W!y]%7W!#~x0;~Q2q!$&E&<0Q!$&7'8o!#~o-<1Q2v!$&'&<!#5N&8!'kD$S<!%:n,XQ8rO2fX!sa,4!$&i%!s@%S<5eS<6Q<5Q2]!$%n'<7!$&i,x!vV0Q8!%{I&8zQ1J!$%d&O2Q8|!v_-<8Q2e!$&%'<9!$&f&z!v`0T!v`&TQ90!u|-<:Q2l!$%v'<;!$&X&!$&f,4Q9!s4$4Q95!va1<<Q2q!$&''<=Q!$%u+J!$%8&!vj0>Q2v!$%Q'<?!sS&9X!vk&!&Yv&9VQ9!'f5+<A!$n}&TQ9UO2S<BeS<CQ<B!#5l+!#Ah2!#AQV;SQ4NO3!#AN+!%|S&Q1LO3S<D!#A\&!s[/4YQ5rO3Q!sD$!#Arh;Tf1O!#>[/1AO2S<EO!sH&!'fG%!#<Z&!#B%5!#K7$WO2S<!&<I'efW!#>$/<G!$yu$!#BJ3!$''$UQ:bO2Q;PO2S<H!s3%!tQ-U!#K~%A!$'G~!$'Gn!w$0U!$F9$!uF-:!%L+%iO2O3S<IeQ<I!#Bg/!v4%;!#@u$57O2!s0$S<J!sl$S<K!x5-Df!&rZ$!#BS&!sa$<!wO,=!wO1LO2Q2XO2Q!s0$!x[%M!#B^4<J!sB&N!t9+f0Q!sP/xQ12Q<N!tG%<K!sU$g0199S<O!se$!yf+!#Bk&kO!$G#+7kO3S<PeQ<!&o`&;`O2Q;aeQ;a!#Be+>!#Be/?O1O1S<QO2S<R!#Z0'>!#Bb/?!#Bb3<S!#BbJ>f!&F{%f>O2Q<R!#Bb:!tV&TO1S<U!#Bbm<QQ<U!#BbT?O1Q<T!#BbA?!v;+!#Bb&?!#Bb2Q<SQ!&=E%6UQ20fK!#BP-KO!%}3%J!#B<,fJO2S<!&;]&5BO2Q;j!#>8-!#BI26c!'zh%!sW$6c!s1+3!+2;/!%wp%!#BN87!$D[-:!st$7Q15Q!#AG/!$D[21efH!#BH,<W!%|}DQ<W!tQ0124!#T9/!#BK$I!t\%<V!tT&5I!tT=fL!tD@5|!t<22]!%1|&2aQ8k!#@r'U!#=A&DQ8EO2Q:DO!%4+/!%2&&!#=2$!s1$!%Q#'W!s?%7WQ7R!uU,Q2l!#@,%!#@X%!$D^-nQ:J!wd%:JQ!%3m2!#@<$Q!#@''8s!#bm-2v!#?w%!sD'rQ1!&rN/YQ8vO2fY!sX,|Q2}!s=&S<XeQ<XQ2]!%/>'2aQ8}!#@C+~!v$&90Q91O2Q:T!v$0!%-j+!v%$!s1%!v%'!#?P$7Q95Q9!$kg-2l!$Bk+7!$BL%!#@/'XQ:[!v&&[!v&3!#?m'<!&r;,!#?/%!v31!s<,!sM$9U!v4/;QQ;O!v-1!#`J&S<YeQ<Y!#?i3!$'u%!$'l+!${5U<D!${52!#?B9!uR'A!#B$%Z!#i&'f!%h#$8Q2aQ<ZO1!#a2~!#a2j4O6Q;W!&:v'DQ;ZQ:d!#W#$Q!#V%$!#Ur$!#QX/!#QI+;gQ;hQ;iQ2;Q3TQ72O2S<[Q:1Q7v!#5#+!#Pq%!~y1S<\!#5v/;kQ;lQ;nQ;pQ;qQ;rQ;sQ;tQ;uQ;vQ;wQ;xQ;yQ;zQ;{Q;|Q;}Q;~Q<0Q<1Q<2Q<4Q!#Ih$<7Q<8Q<9Q<:Q<;Q<<Q<=Q<>Q<?Q<AQ<CQ<B!$@2S!$63:!s/&5!s/&99Q9:O3S<]!$4:%!$<T%<^!sq&!s/+!sz;!$<8';1Q!sl4_!sl'!s/=!$?]440!$?]/<`!tPB!$;l%sO2!$;+%!tM+a!s`,9?Q:mO2S<b!tO'!s/>`!t|4!sJ>a!swF!s\P!t$~!t$@!$:|~O1Q!$:3D!$8eD!$7l[!$5fD9IQ!$59H!$3iD!$2pD!$1[f!$03D!$/@D!$+ff!$+9bN!&+=/!t<D!$'dC!$'7f!$&pg;S!$&pG;S!$&pS!$&l~!$&lT;GQ;I!#C8$f4O2Q13f>Q17f8f!#BM-!#G0$5Q!$%k6<!#DD$f6f>O2f9!#DA,!#Q6&!$'X,=!#By-!tD%<O2S<cQ13!&Hj$f?f=!tH-4lQ4oQ2EQ4iQ<c!#=g-Q2WQ6|Q;K!s;04q!tE'f@O3Q14f=f<!#D&&f?Q!$%'$>!$%',BO2Q;JQ13Q;KfL!#F2-!#U5$AfBO2fCO2S<!&[d%<df!#MF3!s+~B!$$wt`!$$w+!%0U&`!$$z2b!#Wl&eO2S<fQ<FO2S<gO2Q1JQ!s6&Q1Df`Q<eO2!s8$e!s^&Q<gfWf`Q<FQ<GfVf2f3!$$k1!$$i$MfRfSfUf_O!#D[$!$$i,<H!w2&HQ;PO!$$i~!$$ipQ1DQ;V!#\b$<OQ;U!#x%,!#F`O<[Q!#F0~!#F0@Q1!%r9V!'XA,!#M&96kO6!&b0F5HQ6l!#3o'!{n/f0Q<F!$gg,!#k%';PQ!#k%$!#Lv~!#Lvn9m!#Lv,9fQ6oQ9e!$/,$s3Hg!&`@$sf0O1i2t1bn200212t000010211000!s'$i2u2b!#Or$!'&I$tQ9`g019ZS<hQ2=O1O6Q9\Q<hQ9Y!s3$63g01:;S<i!$'H'6!%sK/!&s2%2=O2S<j!#6<'5Q<jO3S<keS<lQ<k!sZ&8TO2Q8UeS<mQ8U!#b-+8!#b-/9!#`V$nO2S<o!#8^'8!#b-/9!#b-4p!#b-J8!'YD&f8O2Q<o!#b-:!tV&qO1S<r!#b-nnQ<r!#b-T9O1Q<q!#b-A9!v;+!#b-&9!#}j3<sQ<pQ!'U~%5`Q20fE!#b1-E!#_q$tQ8YQ8[Q8\Q!%qo18^Q8_Q8aQ!%op&Q3RO2S<!#yd,5AO!#Z|&4t!#Se2!#yl06a!#yl3<!#yl06b!#_g0S<x!#`t%CO2S<yQ2EQ8ZQ5>!t51z!#`r/F!t45{!t403C!t43|Q2]!&45&<}Q2aQ8!#zo+O!#]y%6gQ6hO2Q8!&6i-<~Q2e!&4/&=!%$b&6g!#>r/DfPQ78O2S=1!vK%=1!s6$!tU'S=2Q2l!sK+!#zk$8!#^5-7<Q1D!%p,%S=!$%b%=4!#^?/S=5Q2q!sK+6Q8g!#5^%7A!#BA,S=7Q2v!%%^&=8Q:>!sM&8ifS!sL,9!#a@%!#~1%=:eS=;Q=:Q2]!&3f'=<!vJ$C!#aF+E!vK&5|Q1J!&3%&O2Q8F!vS-==Q2e!&3F'=>!vT&5|!uf%7V!ui$UQ7T!uT/?Q2lQ7S!s<$S=@!sJ$T!#dV/pQ1DQ8oQ8pO2S=!#@\%=A!vD2BQ2q!sL,CQ8!#DM%Q8u!vE0DQ2v!%%;'=EQ:O!sN'yQ8w!sN,F!&5f&!#}{%=GeS=HQ=GQ1!&/3a4Z!#;_F8OQ5!$I]+!&5$$RfNO2S=!%K0'4Q15fQ!#Ah~!#Ahp62Q!#:$+Q61Q!#9S$!#9D$!#5,9!#4vI<uQ<vQ<wQ<xQ<yQ<zQ<{Q<|Q<}Q<~Q=0Q=2Q=3Q=5Q=6Q=7Q=8Q=9Q!{a%=<Q==Q=>Q=?Q=@Q=BQ=CQ=DQ=EQ=FQ!xc%8NQ8PQ!wA1Q1efQ!#:e-!#F8~!#F8oJQ2=Q1<O2!#@#+i2v2H!&{@$vi2w2H!'Ba$w!zP$!&yE5i2x2n'!s>$x!,+3'101020111121f2f1O!'ku$MO1!#A8,!|}%11Q!$Sd$!&za$!'E1:EQ5~!$%a,e!#|:%!'C[2f3!$@@1x!sL%O!&{j'!&|$&!t5$t!tv%0!%R,$a!s+$!&{s1ZQ1pQ1]Q1TO1O2g01:d!s8$TQ20!&|c$!#<^&!,:_$!%>A/!%v0-s!#d:0z!$ub,!#`Y&!'+fN!+H4+!$fDOY!%iW-!&;f@=!'>,$6!uX'OQ1P!,<e$!#4=-S=Kf0Q!&yD$f3!#Ht&i2y!'xv$!#E}$y!s+$!&Ym$N!z9%[f1Q1R!vp$;G!s2$Q20!'KU$!vo'3!vo4=JQ!t='7!t=/!t3;kQ:df1Q1A!w]4!'0w~!'0w3Q<!%tg+S=L!x$+=L!'0;GBQ13Q!'{w&!{E$2!#8_14!v%9!u{%Ng01<0S=Mf1!'+a$KQ1LQ1M!s+$W!z@$=MQ1W!'+~+g01=Mf4f3!}r$4g01>e!s5,O3ei2z2H!'x?$!,=Y$^!s+$1i2{2lo!s2${!s+$0o").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#%KFp%1p%2p%3p%4p%5p%6p'2g01@<g00_^S10g004DS11Q!s%1g004iS12O1O1S13O1!s/%4O1S15O1S16O1S17Q17g000OS18g00DYS19Q!s1$N<S1:g00d2S1;Q16f1O2g003fS1<Q!sh%=O2f0O3g00F>S1>Q!sN%3!sN%IS1?Q1<!t[$!tS&@Q1<g00W<S1AQ!s%,!sD&B!s,%CO1S1DO2S1E!so$b0S1F!tt$1@_f4f3O2S1GQ17Q!tx$!tC&0!sR$2lS1H!s8&5O2S1IQ1?Q1@Q1:f3!t[$!uu$JO2S1KO2O2O3i201bpB0120g01Anf4O1g00MaS1Lg007ZS1Mg00:<S1N!t$&4O2S1OO2Q1>Q1O!t0'=O2S1PO2!tW$no!ti$:!sF$!s@$Q!s7$9!s='IQ!tT%RQ1:f0!s3$O3i211s!tZ$1g01C@!sS'Q!sF$!su'!s^$Sg01C\Q1OO1O4f3f2O6!t+'SQ1KO3Q1F!se%f4!sY&T!tP-;Q16g00d\S1U!s1%bNS1VQ10!vA&Wg00g5S1XQ1VQ1W!up&7O2S1Y!xd$2!s$%Q1HQ1Y!w+,5!uA%2S1ZO2S1[O3i221z!uK$2!tb'H!s{06O2S1\O2S1]!sn'TO2S1^O2!u$2Q!t{$!sc%!tQ'Q1[O3!t,1\!s]>Q1Hf0Q1Z!u6,!se+g006KS1_!tP%g00P4S1`!wq$!x0$aQ1MQ1NQ1IO2!s1'!s?$b!s4':!v%$=O2O2pB1000!s+%S1cQ1`!v9&S1d!sU%!z_%e!sb'!sA$f!sp+f7!s9&gO2S1h!su1iQ!tt&!tM$j!zF$NQ1@O2S1kQ1b!s7'P!tV3l!t-'!sQ$mg00PeS1ng00QAS1o!sz%f1!v0$000i232Ha!v<$3S1pQ1mQ1n!si'!t'+S1qpB1!sI$r!tg'!}v$sQ1k!sT'D!|=&NQ1E!td3t!t#'!tO%D!tO,!tI'u!tI1!sh/!sF$vQ1`!yd&;O2S1w!v[&x!sX'wO2Q!v|-!sR&!v]$y!sR&zO2S1{!th1|g00QeS1}!sW&<O2S1~!sW%20g00RFS21!z&'JQ1NO3O1S22!s9'yg00R_S23g005NS24!sL$HQ!tD&O2Q1zO2O3!t?&25g002ES26!sH%g009=S27g012>g012dO2S28!vh'!tU$9eS2:O3S2;Q1LQ1{!sC$z!}='2<g00ToS2=g00UKS2!#7L&>O2S2?!sj&@eS2AQ2@Q1}f>!s:&BQ!u='f?Q23Q!u2'f?!u1+:!s2&S2C!u;/DQ26!s@$Q!tg%E!tg$!wA$2C!xv%2C!to+FQ2=Q2>f@!sq&GeS2HQ2GQ!w<+BO2S2!}<&2JQ!w7,=!w7+K!#8[/CO2S2L!u''=Q1HQ2L!}O&Q1:!s3'S2M!u,/NQ26!sA%Q!w%,=O2eS2OO3S2P!u=-M!u=&M!s|&S2Q!u=%!tP&DO2S2R!t4&SeS2TQ2Sg00:ZS2Ug00;:S2VO1g00;fS2WQ!s3&<FS2XQ18!s3%dS2Y!s3'=BS2Zg00=fS2[!s;'>QS2\g00?0S2]Q2]g00?PS2^g00@0S2_!#=_$@[S2`!v;$NO2S2ag00A>S2bQ!s<&@O2S2cO4g00AeS2dO7S2eg00BEQ!t9&Q2^O2S2fg00Bgf0f2Q27g00CYS2gg00D9S2hO!yC$!s6$E3f0f2O2Q2hO3dg00E_!tM%f1O3O4S2ii244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q1kf0i277__arith!s<$7Q1kei282H8!s6$8i292H7!s2$9i2:2H6!s2$:i2;2H5!s2$;i2<2H4!s2$<i2=2H3!s2$=i2>2H2!s2$>i2?2H1!s2$?i2@2H0!s2$@i2A6__sat!s6%Ai2B!s6%!sR%Bi2C!s6%!sn%Ci2D!s6%!t2%Di2E!s6%!tN%Ei2F!s6%!tj%Fi2G!s6%!u-%G!vR$!zG&f0O2S2j!z@,1:f2f1O2S2kO2S2l!zL$kf1!#:9+:f3f!#;%$26f2f1f0O3f1n20010!s#$12!s-%0!#6j,0i2H1!#8@$H!tN&2jQ2l!#6m,!s+%Hf0f5!~o$`Q1\!{O&m!tJ'\O2Q!#;]/!{{$8O2S2n!#;g62oQ1`f6!~`$!#;d%6O2S2p!#7[-f8!#3$%qO2S2r!sg/Q1jQ1lQ1pQ1rQ1sQ1tQ1uQ!#8e%~!s}-Q1~!#8X1!#5Z'sO2S2t!s|1}!#7O&!#5b'Q2!#5c/!se'O2Q2s!#3S+Q26!s@%Q2:O3Q1LQ2t!wh$s!sT+!#33,?O2S2u!tU&veQ2vQ1}!#6Y%!#7'+@!#7'/@!#7',!#68&w!tO0!s=$!tN+!#4f%w!#4f%w!tV0fA!sh&xeQ2xQ1}!#5x&Q!#6W'2R!#6M0R!#6M-!#5?&y!ux2RQ1=Q2O!tP0y!tP&y!sg'!v$/EO2S2z!st&{eQ2{Q2UQ2VO1Q!#5{%Q!#5v%Q!#5q%Q2Z!#4T+\Q2]!s%$^Q2_!u+$aQ!#5>+!uX$|O4Q2dO7Q2fQ2i!|w$!}E%!};%6Q29f!~>%7Q29e!s0$!#3f$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$GO!~z%@S2}O4!#9j&^O2g01E?Q1YQ1ZQ2mQ2o!#B7&:!|4&S2~O2S30Q1kQ1h!s`'?Q1@Q!|-$31!|q232!#BD0:f9!so%33!#BN334!#BN0!s}$33O2S35!#BY136Q1`!}P'37!}s&8O2S38!}s0:!sI&9!tf3:!}s?!}T'3;!yV'?!#CP7@O2S3<!sR&=O2S3>!t41?!{<$u!~'23<!~'0!sh&O2Q3=!{11!s@$!|[+3>Q1>Q3=!~'7AO2S3!}H&3AeQ3AQ1}!|o&!~',B!~'0B!~'-!s2%S3B!~'1B!~'53B!|Y%3B!~'1!#B9$S3CeQ3C!um$!|`&3DQ!#A_1FO2S3E!~803E!~8-!s3&S3F!#A_,3G!v0$E!~;'S3H!tc-F!tc&F!#AP&3I!v>0GO2S3J!s}&KeS3LQ3Kp-0!}e$!~J1g00JPS3MQ18f1O2S3NQ!#AG+JnS3O!~Y7g00XHS3P!~u9!#34@g00KRS3Qg00L9S3R!vH$!u;$S!#3>%S3Tg00XlS3U!sp7f3O6O7S3Vg00L\S3WQ2]O1Q3TO8!#3x:i2I4__x1!}2$Ii2J4__p!s4%J!v6&!v|'f0O!#>3$3X!s7&!s3$Y!}H-I!s+$Jf0Q!#Z-'!x{$ZQ1PO2Q3ZfE!#3z%!}b&!sK&IO2S3[O2!#5H~B212Gi2K!#@t$!#C0$Ki2L!s6%!tB%L!#5E%30Q32Q34Q36Q37Q!#3+=3;Q3?Q2BQ2DQ2EQ2FQ!#J]'2I!~N2!#J3+J!#J3&J!#J3-!vI$\!#:d1L!}16\O2S3]!{O$\!~d12R!sm&^eQ3^Q3DQ3GQ3HQ3IQ!{Q$!{N6Q!{?,Q!{:9!#;+F!za-_Q!z7+_!z7=!z/%S3`!#Cl%!#E?$!#9--!sE$af0!#Z}+H!uS&bO2S3cfCO!#Fj$7!#9w/1:fG!v3&S3d!yj~!yj'!s+$K!s+$LO4!{>'[!#<5$`Q2n!#;`&~O2S3e!s7$`!#ZJ&S3!#9D'Y!#F579O2S3g!#F563h!#=,&gO2S3iQ1kQ2r!v&&!#;q/!sT$j!#<p/39!#<f4k!#<f6!tN$l!#<f2mQ1`!#=Y'!sX&!ty%o!#<f/;!sI&p!t\3q!|`;g00OCS3rQ3<!x?,!#Ul$!xA%s!{l'<O2S3t!t|02CO2S3u!#H>+H!}<$!sB%wO2S3v!ve5wQ1`!#<k&S3xQ3t!#Hq0!}}%!s\3yQ1}!#Fz&3z!#<J+A!#<J/A!~A,!#Fe&3{!#:l-|Q26!s@$!#WT$3}!~E-{!#:k%{!{5+~!#<S%!#==%40eS41Q40!#<V&!vN'!#X-'4!s'$3!#W\+42!#W\%!#?j&!#<n'!sb'D!sb+4!#=$%44!#=$,44O2S45!u:-46!#=$%!sA%!}D'44O2!#P@-Q3J!t3,E!t3+8O2S49!u`%49Q48!w1,S4:g00S<S4;Q3J!sA$S4<!sO$!#VM$!t,$>!s|,F!s|+=!|O,HO2S4>Q4=O2S4?!y1%4?!sf$!t7,@g00ScS4AQ!sQ+B!vP'!#[-$!#@H&HQ3[Q3dO!vf%!sf'Cg00TIS4D!sD'S4E!w$'d!sf0:Q3ZQ3cO2Q3Z!sf,!#\u%!sB'S4GeS4HQ4GQ1}Q3Z!x]&I!#9B+!uR%KO2S4J!#9L/4J!z1,!s3'S4K!wv/LQ26!sA%!z3%4M!wn,4K!wQ&K!vj+N!#Ax/LO2S4!#lv%4PeS4QQ4P!#^l+MO2S4!#NP%4S!#Cx2NO2S4T!#Cx/4T!#Cx,!s3&S4U!t~/V!t~$T!#Cx'4W!t~-U!t~&U!#Cx&4X!t~0OO2S4!#6j%4ZeS4[Q4ZQ3`Q!#9Q0P!uH&\O2S4]fK!#9Q:O!v5+^O2ei2M3H1!#:p$Mi2N3H1!#;'$Ni2O3H1!#@z$Oi2P3H1!sx%Pi2Q3H1!#ZT$Qi2R3H1!#OY$Ri2S2H!#:A$S!s+$!#:SR!#:GMi2T!#A/$!t+%Ti2U7!#\=$!t[%UQ3fQ3hQ3iQ3jQ3kQ3mQ3nQ!#7^<Q3sQ3wQ3xQ3yQ3zQ3|Q3}Q3~Q!#4O$43Q46Q47Q4:Q4<Q4@Q4BQ4CQ4EQ4FQ!{Q%4IQ4LQ4MQ4NQ!ym%4SQ4VQ4WQ4XQ!x#$p-0!s%+Q!#]8%!s%0g00FZS4_Q2Vg00HOS4`g00I;S4a!sD%\AS4b!s1&jS4c!s]$<Q!#z_3!s%~!s%f5!#|?$!s$OS4d!sKE!s$CS4eO1O2S4fQ!vd$Q!vu'GfS4g!s1%1GS4hQ!s%@g001fS4i!sy%jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO2S4tg00]SS4u!t@%^<S4v!s1&]!#}h$2S4wQ!t`$Q4qO2S4xO3S4yO3S4z!u'%!u7'!sJ%kO2S4{!s4'lO2S4|O3Q4|O3S4}O3O3!s\1!uv+zQ4z!sE>a!t2-rO2S4~Q!tY$50!sW1!tI+jO2S51O3Q51O3S52!t&<g01FLS53!s1%G5Q18Q12g01GV!sM$vQ!{@&!v,$Q12!s9'NO2O4S54O3O2S55!t7$!u6;!t,$Q54O2Q4{!sM5!|L-!y/$1O2!vu1hQ4sO1S56O2!s9'iO2S57O3S58!su3!sG%oO2S59Q50!sE259!tR$!s:3!sr%:!u047Q!w~%!s$5g00IdS5;O2S5<Q4_Q2VQ4`!tY7!zp'56O1S5=O1S5>!u[$59O3!te-!xT/nO2S5?!sh-i!zM$5@!tK%Q!tF%A!tF&!tO+!s8+!tX3!uG+5Q!x|%S5B!sH=7!sH%C!wn7@!wd+59!sr+D!x@:!$/@&O2S5E!ua4u!s+$!|p'5>O2O3Q4~!uY%S5F!s{:3!v[%:!|=<{!y}&S5G!sB6!xY%H!x<1!vo$!vc<!vJ+!v1+5G!tJ3!zG-!v,+5F!uj'E!t~$!t@>!#SV%!sJ1O3!#\6,V^S5I!ss$!s+$!#\B$4O2S5Jf2!s;07O2S5Kf5!#h7&O4O4f1!sI&!s:&f3!sS&6O2S5LO4O4!#ToB!#\~XQ3QQ!#\t%!x|&2S5M!#U>&5NQ!#\t99O6S5OO7!#U^+!td:!#VlU!t^&1!t^+Pg00WaS5QQ2a!ti+R!tI+!ssJA!sy+!{Y&SQ5Q!#W{+O8!uBZ!tXRBO2S5TQ!uC1U!tL\!tA@5PQ2b!t6,!t1,P!sr[5!vM'!y/;:O6S5V!vm^!#\wE5P!vW+W!uJ`!{f%!uJ,!uwAS!tJ0!uY]g00YPS5X!yd:O6!yfJSQ5Qg00Z4S5Y!#AP$M>S5Z!ws&5TO3Q5SO3!{FM!#3Hb1!#9I-!wi+[!yA;;O6S5\!#3Jx!tf%2c!{`4!wX;ZW!s?7O5!wRI!t=$g00_;S5]!s7$cQ16O3S5^!wE+!{x|!wG,3O2S5_!w@+`!t?C!vaG|!va35[O8S5a!uE]e!s_C5[!t;,W!vWG!~CGT!xyIQ!#3Y-!|6P3T!{O;<O6S5b!tIE!#4,@MQ5QQ!xL+!#3&K3QQ!~r+3!~m/!s$=!#l>@i2V4__x2!s4$Vi2W4__x!$Ex$Wi2X4__x4!s4$Xi2Y4__x5!s4$Yi2Z4__x!sl%Zi2[4__x7!s4$[!#t;$i2\4__p!t$%\i2]4__p!t$%]i2^4__p!t$%^!#UzC!#u$+2O2S5cf7O!#f<&2!#`:,f8f!#qA+!s8%3!sE$S5d!sH'!s6&e!sL'>f4!#bx,f5f:O2f<!#bF&!#oK%5!#dG,f;O2S5fQ1>f;f6!#bq+!t/&6!t/$g00[;S5g!sA223Q24f7f;!t2%!tz,!t&':O2S5hf?O!$&\$q!sF&5f!#iW'f>O2S5i!s?%!se'kQ5i!ty&<O2S5j!sE1!s^$?O2Q5!$7x+!sO%kfF!vh+?f@O3Q1Mf>Q24f?f>!#ja2!s+n!#yo&V!s+$W!s+$X!s+$Y!s+$Z!s+$[!#z;$!s+$\!s+$]!s+$^!#zM-RO2S5l!#zM$1>Q4!#v^$!u[$:Q5lQ4]O2S5m!xS&>!#h5+QO2S5!$8m$S5o!s-$Q5mQ1H!s\,pQ4\fPQ5oQ4]Q5lf2f8f9f:f;f<f>fDfFfHfJfKfMfOOI!|d$7Q1MQ5nQ24Q4^Q5nO2!#t~&M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#a{~B212L!s+$T!s+$UO5!vC$HQ2nQ3eO2Q2nO!$R2':!$Qu'Q3g!#d{&gO!}5$qO2S5rg00iMS5sO!$S<+f0Q!$X]'!{0$tQ31O2S5uO!$S905q!sZ+Q1:f0Q!sm$!sM,g01H7!sL$!#w4$!wi$v!#gg%!tu%!#vu,5t!#vk65w!#vk%2!t~$x!$P'+33!xx&NQ!#u~/!s\$y!#vs0p!#vs35z!#vs6p!tN0!sN${Q1`!$45&5|Q5h!#vf/!$2Y&!tL1}!#f'<rQ3@Q3uO2S5~!u?'@O2S6!~?&Q3vO!#vD-L!ti'{O2S61!t:462Q1`Q!$3A&63Q60Q1fQ3]!sL14!$=5%61O2S65!#tF+61!#tF0!$=H+!tE%BO2S66!$=S%66O!$=S+!s3%!#mD'67!$=S%66O2S6!$Ly&66O!#t<02zQ42O2S6!#t&%69!s6$!#rq'6:Q4;!sL,;!~l$2!#s}-44Q45!vC%45!#sV06<Q4A!#ui'6=!uK&44!#sQ2!#u+$!#sQ-6>Q4D!#uE'6?!sa'8!sa/4?Q4>!sY,@!#oX%!#tj&6AeS6BQ6AQ1}!$%C%S6C!#zB+H!#zB/H!#s7&3b!vf/DQ26!sB$!#s'$6!$Rf,3b!vR%3b!#ot&6!$Rf&!$aP%6GeS6HQ6GQ1}!#t4'6!#tn,4O!#td0O!#td-!#se%6J!t^/KQ26!sA%!t_&L!t_,6J!x3&!#uS&S6M!v2'!$/8%6NeS6OQ6N!t`$!#sn%6P!#tP+4Y!#tF0Y!#tF-!#sG%6Q!t`/R!t`$Y!#tF'6S!t`-Q!t`&Q!#tF&6T!#tF/PO2!sz&UeS6VQ6U!#@C;!#aN2!#b8$mO2!#]B&@!#a-%!#]/-!#^@+H!s^'y!#_[3!#d},!#``&5?O3!su&!sy,!#]y,!$2U'!#]h42O2f5!s2&3O2!#]P,!sL/5O2S6W!#]y-f5Q5J!#]]]!#PT<7O6!#PQ[5U!#GmI!#^`'3O1O2S6X!#HZ/O8S6Y!tQ~!tQ$S!#[y/O8S6Z!#P^y2b!#MD+S6!#NJ+!#Lf:!w^98O6!t8A6X!t82\!#_k^!#YD9U!#YDJ5_!xA$Y!s2$!#MF$TQ3SO3Q6X!#MK,S6]!#O+_!#NO%!#TR'6^!ugDT!sHC!wi/!|cQ`Q!#fBF!vVC2bQ!#XC+0Q1CO1O3S6!uZ,`!yYDT!vTD2bQ!#YB+7!#QlT!#Qd$!#Q\$!#QT$!#QL$!#Q0$!#Q$$!#Px$!#Pg<LQ5c!#O@$9Q18!#Om$3S6a!#Nl&f3!#PZ15!#=g$5d!s<'>!$\#%Q1Lf:Q1>f8f7O!#Ow27!s~&bQ!#Ou98f5O2f9!#Ou-Mf5!s~$2p!t3&:!#@R$3o!#P%$>f:Q1E!s:%5h!s6&PO!#Nnd!#NVB!#NJ/!#ND-SO2S6c!tS$S6d!#C;+6c!$0X+!$yM$S6eO2S6fO2S6gO2S6hQ1>Q6e!sC&iQ6gQ6fQ6e!sb$HQ6cQ!sS%jf8!#N7%?fJfKfLfNfOO!#Lk$7!#=^+5pO2S6kQ1>Q5p!v4&ei2_3H1!$co$_!s+$!#NMv!#NASi2`!$1:%!$2|$`O2Q5rg01IVS6lQ5qQ5vQ5wQ5xQ5yQ5zQ5{Q5|Q5}!$W^0!#JQ,5~Q62Q63Q64Q65Q67Q68Q6:Q6;Q6<Q6=Q6>Q6?Q6@Q!#EE$6CQ6DQ6EQ6FQ!#D,$6IQ6KQ6LQ6MQ!#B]$6PQ6RQ6SQ6TQ!#A-0!#ZN;!#{_8|Q57!#@N44t!$$3:4d!$$-$|!s[6!#B1$pO2!#A34S6m!tO&!s/+!#B:+?!s/'1!#Ba>!tW0!zV$n!#|$&=!#|$$!sM-6n!$#D-6nQ!#~x/!#yd2!#Bm75Jf2Q6W!#B_35Kf7!#BU,3Q!#y4~Q3Q!#ow+!#9BG!#Ce<5V!sdE!#BDD!#AK[!#@vD5\Q!#@1H!#>aD!#@S:N!s_+!#j~F!#>z~!#>zG!#iIE6!#nB`5PQ5QQ!$#w'!#?-h!#@$,oO7S6p!#?46!#?:cZ!s+$[!#?F5B!#i8K3Y!#i-$LQ1ef9O2Q6b!#>I%9f6!#>;'5eQ6a!#?H/9!#?H$>!#hA$:!#?H3:!#?~%!#?E09!#?E%;f6!#h<1!$jH$5k!#>:-Q1Mf7f:O2!sD$>!#h7%!#gT+=O2S6qf!%/}$f>!#?d%!t7$=f>!$]B$6qQ1>f=!sB$!#g`u!#gZd6dQ6hQ6!#jI$:Q5l!#T~%r!#f{$!#?_,fQQ6rQ6jf2!#?[,F!#?]+fPOH!yR$7!uo$!#?T'!up$!#fn$!#?M~!#?MQ!s+$`O2O6!#C4$!%9W%5rO2O2g01K8Q5rO1O!#AV$!$^M%i2a2H!%%V$aQ1]Q6lQ1\Q1aQ1cQ1dQ1i!#?j;1xQ1|Q20Q25Q2;Q2<Q!%1c$!$db42JQ2NQ2PQ2QQ2TQ2S!$k_8!$c7E3V!#4jCo!sH+!#3&$!~lF!$j/&3XQ1>f1!#HB+cQ1>f2!{P9!$j313J!$j%%JfBfCO!t9%!#F-,3!sz$>Q3E!yU0!$xS~!xw$XQ1]Q1T!xo$;G!s3%Q2}O3O6Q1Rf0O6i2b3Hs'!s[$bi2c1!{Y%c!#d<&!ya%GO!%B3$!%E/':f2!#`b%O2O3eg01LTQ1WQ16g01M?g01Mgg01NSS6sf4O1Q6sf3!#AV$g01O;!%GZ$O6i2d2Hx!wN$di2e2H!%EA$e!s+$1i2f1y!s1$fi2g1!sN%go").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#%{Rp%1p%2p%3p%4p%5p%6p%7p'2g0000S10Q10g01@<g00_^g004DS11Q!s%1g004iS12O1O1S13O1S14O1!s4%5O1S16O1g01Anf0O1g00MaS17g007ZS18g00:<S19g00d2S1:Q16f0O2S1;O2g00F>S1<Q1;g003IS1=g003fS1>!tH$!t@&?Q1>Q!t8%@O2S1AO2!sb$2lS1BQ!sy%1O2Q1=Q1?g005NS1C!sZ$4O1S1Dg005kS1Ef3O1O2S1FO2S1G!si$0OS1Hg006KS1IQ1?Q1Fg009=S1JQ1HQ!t,+2!t,'Q1CQ1DQ1Ef4O1O2O2S1KO2S1L!su$DYS1MQ1Hf0Q1LO3S1NeS1OQ1Ng009WS1Pf5O1Q18Q19Q1Ef5!t^%QQ!tJ&!uT$RQ1<!sF$?O2S1S!sT'@O2!s?'AO2pB1000!s+%S1T!sK'!sY$Ug00PeS1Vg00QAS1W!t&%f1O3pB0000i202HapB0120S1XQ1UQ1V!si'!t'/!sF$Yg00OCS1Z!v%&6O2S1[!v+38!v+'\O2!sq'[!s1,!sS19!un%]O2S1^O2S1_!sN'!w6'8!w65:!s[%`O2S1aO2S1b!u}1!vc']O2Q!vU,`!vU,!su1;!su%cO2S1d!sp3!v/%W!sW0<!sW%e!vf,!v`%!v]1!t3%eO2S1fO2S1g!vk/g00QeS1h!u[&9O2S1iQ1d!yR$RFS1jQ!yU$Q1dQ19O3O1!s6'!sV$:O2S1kg00R_S1l!th$f!vQ$kQ1f!{z&N<S1m!s8,O3!tN%g002ES1n!s@'!v2'!tr$oQ17!u6'm!t:&;O2S1p!vS3=!uz%qO2S1rO2S1s!sq&sQ1rO2!ve'g00S<S1tQ1p!s>$!sI$rQ19O2!t9$<!s~3>!s~%uO2S1v!tS,<O2S1wQ1vO2S1x!yd&x!sn$!t9/cS1yQ!sN&!vO'v!v_$!s4'!ym'=O2S1z!tL3?!tL%{O2S1|O2S1}!sc$!t/+TIS1~Q1zQ1|!t/,|!sJ$S20!s7'!u''>O2S21!t23@!t2$22O2S23O2Q21!t//oS24g00UKS25Q21Q23O2S26eQ26g00:ZS27g00;:S28O1g00;fS29Q!s3&<FS2:Q1H!s3%dS2;!s3'=BS2<g00=fS2=!s;'>QS2>g00?0S2?Q2?g00?PS2@g00@0S2AQ1Hg00@[S2B!uN$9O2S2Cg00A>S2DQ!s<&?O2S2EO4g00AeS2FO7S2Gg00BEQ!t9&Q2@O2S2Hg00Bgf0f2Q1Jg00CYS2Ig00D9S2J!vm%!s6$E3f0f2O2Q2JO3dg00E_!tM%f1O3O4S2Ki214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1Sf0i247__arith!s<$4Q1SeS2Li252H4!s9$5i262H3!s2$6i272H2!s2$7i282H1!s2$8i292H0!s2$9i2:1H!s1$:i2;6__sat!sA%;i2<!s6%!s]%<i2=!s6%!sy%=i2>!s6%!t=%>i2?!s6%!tY%?i2@4cstr!s4$@i2A5heq_q!s5$AQ1OQ1NQ1Pf4!#9;-4O1O2Q1Pf6!s</6!z-%MQ1RQ1TQ1XQ1YQ!#7j'7O2S2NQ1^!#7H'2N!#7S+a!s1,BQ!#4O%S2O!#6m8`O2S2P!#6p,cO2Q1o!#:?/2Q!#6Q0q!#6B2S2R!#6E0r!#9|12SQ1h!#4k+!#5~'f!#5~1pQ!#5o%r!u2$!#4,$O2Q1s!#5b+Q1n!#4G/!t=%S2T!#5],x!sB&xQ1v!#3s+Q1t!#3n+<!#3k%!#5%'|!~b$!#3+$S2U!vc%2U!#4]/Q1y!#3O'!#3A+B!~R,V!#4%,Q1~!s?'!sP&23!#3|%W!#3|2!}F$X!#3|2A!xt%YO2S2ZO2S2[Q2X!t,+24Q25Q2XQ!sB%\eQ2\p-0!s~$!s%,g00FZS2]Q28g00G:S2^g00GfS2_!sD%1fS2!xt$ag00HOS2bg00I;S2c!u%$aQ!sO+GS2dQ!s%&`!#Dp%2eO2O3g00IdS2fO2O2S2gQ!t=$Q!s/07Q28O1O3O3O3Q!#5T+V^S2h!t7$!s+%!#5`$f2g00JPS2iQ1Hf4O2O4f1!sI'!s:$3O2f5!s2&5O2S2jO4O4Q!#6;+JnS2k!#4{+>Q2?!s%$@Q!s=;<!s=9A!tC$CQ2Dg00L9S2l!vw$1g00W<S2m!#Ff%O2S2nO4Q!#6J$og00L\S2pQ2?!t]$XHS2q!tFWg00KRS2rQ!tF%2mQ!tA0s!tA+t!spBsQ2DQ!tq+O7O8Q!tm&Q!vGrrQ2E!te+u!t4Bg00ZW!s?7O5S2v!sc,!tCF!wE,wO8!uU]G!s_D!tZDg00M>S2x!s7$!#<`$DO2S2y!x4,!#M7+2zO2S2{O3!u5&!tM,o!u=H!v8F{!v8+|!sug!{h%!~J$}!t$+~!t$Dq!t?b!vP&2S30!tD'3!|j$lS32!sk7f7O6!vn/!t8F!wy%yQ2}!wV+S33O8!s$,Q2HQ2KpB212!#>e$!#>[$3i2B4__x1pB012Bi2C4__x2!s4$Ci2D4__x3!s4$Di2E4__x4!s4$Ei2F4__x5!s4$Fi2G4__p!sl%G!#7u4!#;9$f3!#:V%8Q19f5O2S34Q1<f5f4!#:K-!#=%+f6O2S35!#>@0!#>2'CQ1Df5!#<X$!t,$7O2S36!sT034!sp&4O2S37Q17Q35f:!#?R+!sk$6!tM,!s+D12B!s+$C!s+$D!s+$E!s+$F!s+$Gf0!t]$:Q16fAO2S38Q1AO2Q1mQ38!#;r2C!y0%9O2S3:O2S3;Q3:!s?&!sU$EfBO1f5f7f8f<f=f@O<!x#$!uN&Q2YO2S3<e!s;$5!s+$6!s+$7!s+$8!s+$9!s+$:!#DM$!#DC$!#D9$!#D/&H!#D?$!sf%Hi2I5cstr!#E6$I!s+$@!s+$AO4!#@L&GO2Q1nf1Q1Kf0O3!#O4-!s;$O2S3=!wa%3=!s6$O2g01E?!v9&4O!#Ss3!#Dm$3>O2S3?Q!#W^&QQ1Pf7!#E=-7!sN%@g00P4S3AQ1BQ1[Q1\O2S3B!s|3!sT&CO2S3DO2S3E!sp&3B!xu,!#V?,mQ1bQ1^!y%,S3F!s/'G!#FX/2PQ2QQ2RQ2SQ1Z!#Ce&S3H!sq'p!s|,vO2S3I!s4'}!#YC13J!#FX&uO2S3K!{L-{!#D_'23!s\3L!#F`/2Y!#F`33M!#F`/2ZO2S3N!{2-0S3OQ1h!#D9'3PQ1jQ2W!#F['2X!#F[%2ZQ1B!#C>'3QO2Q2[!#F^+S3RQ1n!sF,S!u''!s4$T!#UC5@O2S3U!wt3B!wt%VO2S3WO2S3X!yZ&XQ3W!wZ/YQ1tQ3U!s<$S3Z!sJ$W!#GA-3:Q3;!wG%3;!#G6/S3[Q1yQ38Q!}&%\!ub&3:!#Tn7BO2S3]!tw3D!tw%^O2S3_O2!#Gh,S3`Q1~Q3]Q3_O2S3a!t,'_!#Gn$3b!#Gn2!zZ$c!t03EO!#]t$3dO2S3eQ3c!t0,f!#Gn%3cQ!sE%geS3hQ3gQ1h!u0,!{U$i!s~3F!s~'jO2S3k!sg&l!#LO+3!#[O$S3m!#LR+!sy'EO2S3n!sy3G!sy'oO2S3!#L~&3jQ1BQ3pQ3j!#7L$m!s3,!uA,qQ1n!s>'S3r!yN&3j!#8z,!vH$!tP'F!#3?4H!tM'sO2S3tQ!tU%u!yP&u!s6$!xk,v!yP$!sL'w!sJ$o!yP0s!t?0GO2S3x!tB3I!tB'yO2S3zQ!tJ%{!z/&{!z/2|!z/$!sL'}!w/'s!z/3!tB'HO2S3~!tB3J!tB&40O2S41Q3y!z7142Q1~Q!s?&S4!t#'3y!x>%44!z7-!t8'IO2S45!t83K!t8'6O2S47Q!t@%8Q47!t;,9!zB&!sE+:eS4;Q4:!#>>%!#MS%!#MM&!#Le%1O2S4<!#La&!#BTR~Q!#Aj93!#Aj0~!#A$<!#@x$!#@8$S4=!#@;&!#?}&!u@$>!#lI$!s7$!u#$?!#62,!#>>$GS4@!#>%-KO2S4AQ1AO2S4BQ4AfJO!#Yg$!#=A&!sN%JO2S4CO2ei2J3H1!#<R$Ji2K2H!#==$Ki2L2H!#=O$Li2M2H!#=a$Mi2N2H!#=s$Ni2O2H!#=E$O!s+$!#>9Y!s+$Hi2P!#>?$!sf%Pi2Q!s6%!sp%Qi2R!s6%!sz%R!s+$!#>V%!#:W%3>!#=G43@Q3EQ!#;{=3HQ3JQ3KQ3LQ3MQ3OQ3PQ3RQ3SQ3YQ3ZQ3[Q3\Q3`Q3aQ3fQ!#58$3lQ3qQ3rQ3vQ3wQ3|Q3}Q42Q43Q49Q!z@$Q2L!tl$J!s+$!xs%!s8%M!s+$N!s+$!vXf!s+$P!s+$Q!s+$!v:2!v1~!v1Rp-0!#Hf6!s%'!#XA%^Q2aQ2bQ!#Y=0Q!#Y8+eO1O1S4DO1S4EO2S4FO3Q!#Y9%4G!sm&!s/0!#Y9-S4H!~m,!#Y7-!#Xr,8O2S4If4!#YL&O4f2!sA&6O2S4J!#YL-jf3!sB&7O2S4K!#YE-!#UwrDQ!#W^+4L!#3r+!#P/b4O2S4M!t$+N!saA4M!tX0O7O8S4O!#V4Z!#X6BQ!#Ws-tO8O8S4P!#WI{33!sH+4L!t;%Q!t;Z31!s_Dt!sH,!#YpH!#V&D|!#VLY!#:s9:O6S4R!yaB!y[%3O2S4S!y1$!#ZJ'!#Vu$4T!yq+U!#;i-!{l\!sw-V!uf[1!ui;;O6S4W!tv-!#Wm0!#Ws@!#=q,C!#W[$!#WS$!#WK&S4__x6!s4$Si2T4__x7!s4$Ti2U4__x8!s4$U!#>[$i2V4__p!#X[$V!#6>A!#W$$6!#F3,!#4w$XQ1<f8!#4L$Y!#X279O2S4Z!#O?-!#X223!#6\$[!t3&:!#oz13!t?':O2S4\Q4\!sE34ZQ17f>Q1<f!te$!#Pa&!tJ%]Q17Q4ZfAO!#Xd0!#F?,!s+V!#XvBS!s+$T!s+$U!#B0$!s+$Vf0Q4B!#In/4A!#Eu2M!{@%^O2S4_O2S4`!sH3L!sH%aO2S4bO2S4c!#KG$4AQ4_O2Q4_Q4`!sO&Q4cQ4b!t5$!t%$f;f=f>f?fEfFfGfHfJOC!yw$!#CP&4aO2!#Yh$!#?G~!#?GEO4O!#]w&!#YU$PJQ1mf3Q3?O2S4df3!#EL%5O2S4eg01Pl!sD$Q!$31'4eQ3DO2S4fO!#rO%f3Q4fO3S4geS4hQ4g!#@K,1Pf9!#Z%-!$/{$4i!#@^/3Af8Q1df5O3S4j!sS'd!yu,mf!$+4$!#M6'4k!#XN&eO2S4l!{h-q!zk'Q1v!#XN14m!#x00{!#XN34n!#x00|O2S4!#xu+!sI$pQ1Z!#v@'4q!sQ'z!t}+23O2S4r!s4&3Q!tT3s!u2&2!}\$tQ1SQ3<!#Q}&WO2S4u!sW1v!u,039!u,5w!u,03!~P/!sF$xQ1h!#XK'4y!#Ti,W!#z:%S4z!s9'8!#T=&:Q1B!#XD&O2Q3;!#T5,4{Q1n!#Xa'4|!u6'!s4$}!#T8/!#X#&4~!wa%4~!s6$!x;+50Q1t!sL+51Q1<!#XJ%2S5!#Sj'dQ3e!#S3%e!#S3053Q1y!#X$'54Q3m!uA'k!#RL-55Q1~Q3i!#V8$56!sK'j!#RL$57!#RL+3nQ3oO2Q3n!sd,8!#Y9&!sB%S59eS5:Q59Q1hfD!s:&;!vy-o!vy'5<!|7&E!vx'sQ1BfEQ3s!#X6%!s2+!t=,=Q1n!s=&S5>!v}'!s4$?!#dk/F!#Tl$5!$<&%5@!s6$!v<,AQ1t!sK+B!vj$y!v{&C!v{&40Q1mfG!#TE$5D!w,%5D!w,2EQ1y!sK+F!u\&40!v\&G!#W<'fHQ46!#Vg05HQ1~!s>&S5I!sb'6!sb&J!w@+fIQ4bO2fI!sa,K!w>%!s@&S5LeS5MQ5LQ!#V15!#V#E!#Bs,!#UKC!ts$>Q!#T|0f0fKfHO!sO%!#6L&J!#8/~!#8/M!s+$AQ!#7,9!#6v14jQ4kQ4lQ4mQ4nQ4pQ4qQ4sQ4tQ4vQ4wQ4xQ4yQ4{Q4|Q50Q51Q53Q54Q55Q56Q58Q!{f%5;Q5=Q5>Q5AQ5BQ5EQ5FQ5HQ5IQ5KQ!ws_!#MyE!#wA'5N!xH+5N!xHG!#@a$!{4$O!s3&1!#67/Bf0!#>e2N!#]~%5PfJ!xq,!}R$4_!xr~!xrUO4g01E`!#=F$Q4e!#Yn&C!$6D&2MQ1Pf8!#=4-8O1O2S5QQ!#p2$!$6;'\f2O3S5RQ3F!$6i0!#<r$cO2S5S!#<r,eO2Q2T!#:c/5T!#<j0u!#:c35U!sH&3I!#:[/5VQ1Z!$4@&S5W!t3'wO2Q4o!#<b&V!#<T15X!tl'{O2S5Y!tl,22O2Q3!tl2Z!#<Q0V!tl5[!#<Q0W!#<Q15\Q1h!#o5'5]!#8V+2Z!#8V%!#8f&U!#8T&WQ1B!#=+'5^O2Q3X!#8Q-_Q1n!sF,`Q4u!#8G+!#ni$<Q3;!#=5%!s['aQ1t!#=-'5b!sJ$:Q!#h|-_Q!#<x$8Q4~!#811cQ1y!#<x+dQ!#n9+B!#<O&!#7}/eQ1~!#<h+f!#<h+1m!#<W&Q3i!sV,g!#<2&!#<s&heS5iQ5hQ1h!#lB'5jQ1jQ57!vP,t!vP'o!tW$!#kQ$O2Q3u!vM/k!vM$!#kn%5l!#;y&oO!#m/,!#k7$<Q3{!#<_%!sc'm!vU$!#k7%5nQ!#lE%!vU-yQ1m!#jJ'5o!#;k%o!v`2pQ1y!sL,qQ!#jb+B!#io&!v`0rQ1~!#j0'5sQ!#<6+!#L9$C!#;<%t!#<B$5t!sa,u!vk&!sB&S5veS5wQ5v!#cT~!#cTQ!#3o05QQ!#3K45SQ5TQ5UQ5VQ5WQ5XQ5YQ5ZQ5[Q5\Q5]Q5_Q5`Q5aQ5bQ5cQ5dQ5eQ5fQ5gQ!yR%5jQ5kQ5lQ5mQ5nQ5pQ5qQ5rQ5sQ5uQ!v1$!#T<>!#bB?4K!#b82j!#b--!$<w%3Q4J!#b%F!#__D!#^lD!#]yE!#\gDw!#\gp9O6Q!#[tF!#[G^4R!#[+?!#[&X!#Zz$!#Zr$!#Zd$!#Z\E<!$3U%!#ZY+7O2Q1<f7!$28-!#8~%4X!#9`-Q1SQ4[Q4]!s;1!sk$3O2Q4XQ17f<Q4YO!#Yj&8!t7%4Xf?O!#Yg08!#YgY!#YaN!#Y[+!#th'LO2S5x!#th$5y!#KO'Q1BQ5xQ5PO2Q4_O2S5zO2Q1m!s;'S5{Q5P!#Y%%Q5zQ4_Q5x!#B3%!#Y9%EfFfHfIfKOA!x+$!#Y7'^!#Y7~!#Y7OS5|!#7H&!$eU$2O1Q4eO2Q4eO3g01QL!y>%p-0i2W1y!v_$Wi2X1x!s1$Xg01R;S5}!sM+!xt'M!{^%!s@$!z<$!s7%g01RbS5~O4S60O4Q18g01S;Q!sh11!$ME&!sh9Sf!{9%p-0g01TDS61O4S62O4S6!$=Y$g01TbS64!s{;!sr,UU!sJ$!s6%O2S65Q60Q63Q!sc$!tF-!s-+65Q5~Q62g01VBp-0Q5~!|p&61f0!#HE$012W!s+$Xg01VdO4!~4$1[!w-/1[O2S66g01WZ!tR-g01XE!t8&6Q1[f0O6!s]$\!sX&7Q67g01Y!uS$67O2O=i2Y5lemm!$gI$Yg019ZQ4e!ss$Y`!t@+!#Gb%!#:h~!#:hPQ4=Q4@f0Q5yQ5xfKO!#~s04A!|8~!|8OQ5!#[Z'DO2!#QB73A!$;A$f3O3Q!$j=+mQ2OQ1a!#6H-!#Qk-!#Qec1h!#DT&Q!#Z8&Q3z!#Z9-!#D7&O2Q3{!$YJ0!s@&Q!#Y{-!#D;$<Q5o!#Yq/Q1t!#D8&Q!#Ya-48!#HL%8Q!$Y+2!#DP&!#YD,!#Ce&!#Dd,Q1~!s<+!#Y2'4cQ4`!sH+!$08%`!#Dl$68eQ68Q!#T2W!#S],!#T=@!#SZ$>!#sM&69Q2r!#TM+!#T?F5O!vo$!si%!#T:DO!#T:%6:fG!#Z,/!}q&5PO2ei2Z3H1!t?%Z!s+$!{~e!#TF^:O5O2O5O5!xp$dQ4eO2g00b0S6;!v_$mQ1mf4!#k&$6<g00iMS6=O2S6>!sF$!#c+%f0Q1mf5!$E[$6?!$G7&f0g00i0S6@Q1\!wT/!#qc$f0Q6@Q6=!s@/BO2O2O2i2[1z!wR$[S6CQ!t\%6<Q!s2+1A!tN/Q6?Q!tE,!s4$!#rn%6?Q6@f0!t1,!s$%!t%%!#m^%!$G1$!u>$4Q3BO3S6DeS6EQ6D!#6`,1Pf:!#WE-!$us$6F!#mS29Q1ff6O3S6GQ1g!#3M'f:!$qf/S6H!#Ui&qO2S6I!#WW,!$=Q%!#la%!#Ae-S6J!$Fs02!#Uq36K!#Cq&r!zo-0S6LQ1Z!$Fh'6M!t;&21O2Q3N!#3B&^!t>3N!#m5&YO2S6O!tt,3VO2Q4}!sT1P!#W_0^!tl5Q!#W_0_!|e00S6RQ1hf?!#Vc$6SQ!#lv&f@!#lu-f@!#lt&1m!s2+!#QA'6TQ1n!s=&S6UQ!#lo0fA!#VN$6V!w+%6V!#ln06WQ1t!sK+XQ!#lb-1mfB!#V\$6Y!yu&Y!#Sx06ZQ1y!sK+[!#W%,BfC!$C]%!#Sv+6\Q1~!s>&S6]Q!#lc,!#l2%fD!sS,^!#hI%!#lL%6_eS6`Q6_Q1hQ3x!#U:$6aQ1jQ44!#WT+~!vW&40Q41!#G%$3~Q40!vQ1bQ1n!s>'S6c!z=&!#Uv$!#pK,45!#U3$6d!v[&d!s6$!uu,eQ1t!sL,fQ1<!#jv%!vd'4b!sn$!#VG%6g!ve&g!ve2hQ1y!sL,i!#9L&bQ!$D`,4`!vj0jQ1~!#{g&S6k!sK'_!sY/5{Q5x!sY,l!#WZ&!#J2%6meS6nQ6m!$8}H!$8w'_!t8$DO2!s70!$k9&2Q2a!$j`$fO2S6o!se2g00[XS6p!sY$!s7&]SS6q!s1$1G5S6r!tF$2g01GV!sG%^<S6s!s1&]!#6;'tQ12Q!s>$!vm%4S6uO3!$:d24EO1O1S6vO1S6wO2S6xO3!u0&!tD$Q6t!sZ&6vO2!sB+4F!u?&S6y!s;'g00\AS6z!ul1!s%-6w!t;%{!$n:$O2S6|!sm$!$<S+!sd$g00\jQ!#=J%1!s%~!s%u5!uQ&!s$~!s$82Q6|!$??%6}!x056|O3!x>4{O2!sW%~!zN'70!zN&!zW+!s85!s/~!s/~!s/7!$Bm-!s$MS7!sY+!#`'>J!#`'2!s=%If8!s=,!#`=-!#`a&5!s\-3!sQ/S72!$CUv4Mg00WaS73Q2C!#t_&74!#H$I!$lF&2z!~,$75Q73!$;\+!$qy[!tNL{Q!u-/O8S76!tAZ!$>+F!$Ep&!t1,!#aI8!$@7B75!su0!u/%7!u/Yg00YPS78!vf:O6S79!vkI4TQ73g00Z4S7:!ul$x!y7%Q2{O3Q75O3S7;!xIc!tQ@30!x>0S7<!xvJ}!z6$S!s^+=!z9]<!{aO2mQ1!%El$7>!u12?!tQ]!x;:<O6!x8JSQ73Q!x3/30Q7>O3!$ul-!x0]!$M@N4NO8O8S7@!sZD!uGE!${L+7A!su`2}Q2r!#4U+!srD!~D:W!t4EDQ!${1'!$K7g!st+!u&Z!t1D!v50!#34A2Dg00_;!sa$EQ16O3S7B!ud6!tYW!~/$!#ZA'!sj[2rg016IS7C!{k&69!%'+,!y9E!s^%7B!s^/!#7V$!s$;!#rJi!$N6%!s+$!$N-CMQ1Hf5Q19O3S7D!s6&8f3!#_{+!s8$!$:1%7EQ7E!#Lc%7FQ36Q17f;Q1<f:!#qm-S7!#`w%f8!s^$g00[;S7H!sD'I!s|,lQ1C!$Md$f;O2S7J!tG+!t\+5f8O3S7K!s>'E!s>&<!tb&L!tx07!s<&MQ!t>'!s?&:!t;&8f=O2f7!#d--!$PU,>O2S7!$x%+!t}$O!sh&;f<O3S7PQ18f9f;O2Q17fC!ut%;O!$Ou+<!#Q[$7NQ1<f>Q!%WZ$!#]y+=f=!#]n'=Q6@f>!#\C-!s<'Q1A!#]e,7Q!#\]&1!#ugL!s+G!$Pn^!#XX'LQ6:O2S7RO!$Kb+!#vT%NO2S7S!#cj2P!#cj%7TO2S7UO2S7VQ7UQ1B!sr+WQ7TQ1BQ7SQ!sL%XfLQ7SQ6:Q7Rf2f3f5f6f8f9f<f=!$Pm$fKfMOG!|B$4!#``+1mfK!#TD$7YQ7Y!#`j'7YQ6@Q5P!wC2Q7YQ!w4'!$@J~!$@JR6=g01ZNO6Q6>g01H7Q6<Q!#b99!#b&16GQ6HQ6IQ6JQ6KQ6LQ6MQ6NQ6OQ6PQ6QQ6RQ6SQ6TQ6UQ6WQ6XQ6ZQ6[Q6\Q6]Q6^Q!#[e$6aQ6bQ6cQ6eQ6fQ6hQ6iQ6jQ6kQ6lQ!#X>L!#M_'!#XG'!#W[,!#Px&!#WQ$!%7\$Q6uO3Q6xO3Q6yO3Q6}O3Q!#Q0,Z!t#37ZQ!#N$5!#Ls[!#JqJ!#L1$!#=L+!#A\C!#K8D!#IQZQ!#I0J!#G]$!#Hj~!#J=&!#F_-[!t4+!#H=^!sl-!#GXt[!#GX\4T!#GXU!#FeD!#F8g!#D4c~Q!$h#/!sd:!$5%^!znC2DQ!#DZN~!#H9F!sw-!#C#~!#C#S!#Br,!#@?+7FQ7GQ!#A}'5Q!#Am-EQ!#Aa+MQ!#AT'!sT+!#A>&9!#A>37OQ!#@k&:!#@?$4\fC!#@e'=!#l2,!s3%<f=!#@l%S7\Q7\!#?xg!#@+k<Q7RQ6:O2Q!#?C$!#?9$7XfLQ6:Q7S!#?-L8Q19Q7!$9r%7Y!uj&!$R4~!$R4R2O6!#BO$g00d\Q16Q6<O!$iB$K8Q6<O1O6i2\3Hl!u+%\i2]2H!%b;$]i2^2Hm!s2$^i2_2Hw!s2$_i2`1!sI%`i2a2Hv!s2$a!#B9,!t@%1[kg00aPf2f1f0O4O2S7]!%54&;!#D&2!#|''!s?31!#DC&^O2!#C++]Q6@Q7^!#C+3]Q!#}y&ei2b1v!|\$bi2c1n!s1$ci2d2lo!s2$do").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#'b?p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g000OS10Q10g00MaS11g007ZS12g00:<S13f0O2S14g00F>S15f0g003fS16g004DS17Q!s%1g004iS18O1O1S19O1S1:O1S1;!s7%<O1S1=O2S1>O2Q11Q12Q13f2O2Q15f2g003IS1?Q16!su$!sm&@Q!sZ%AO2O2g006KS1BQ1@f2Q!s-$!sE&CQ15Q13Q1@O2S1D!t&%!sB&E!sB'AO2pB1000!s+%S1F!sN'!s\$Gg00PeS1Hg00QAS1I!t,%f1O3pB0000i202HapB0120S1JQ1GQ1H!si'!t'+S1KpB1!sI$Lg00:ZS1Mg00;:S1NO1g00;fS1OQ!s3&<FS1PQ10!s3%dS1Q!s3'=BS1Rg00=fS1S!s;'>QS1Tg00?0S1UQ1Ug00?PS1Vg00@0S1W!x=%@[S1XQ10Q13O2S1Yg00A>S1ZQ!s<&!ue$[O4g00AeS1\O7g00BEQ!t6&Q1VO2S1]g00Bgf0!wb$9=S1^g00CYS1_g00D9S1`!wX$DYS1aQ!s;$E3f0!x?%`O3dg00E_!tT%f1O3O4S1bi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1Df0i247__arith!s<$4S1ci256__sat0!s9$5i26!s6%1!s6$6Q1CQ1FQ1JQ1Lp-0!tT$M!w:$Q!wB,JPS1dQ10f1O2S1eQ!wB,JnS1f!v,,TQ!w3$Q!w-$XHS1g!sB7Q1R!s=9W!tM$Yg00KRS1hg00L9S1i!s<$8O2S1jO4Q1\O7S1kg00XlS1l!sp7f3O6S1m!wt$L\S1nQ1UO1Q1kO8Q1]Q1b!vt%!vh%!v_%i274__x1!zs$7i284__p!s4%8S1o!v9'1Q14f1O2!}J&!v-$p!|:+127!s+$8S1qf0Q15f5!|i$f5f4O3!wZ%!wM%!wC%O4!}$'?!}`$O2S1r!yB$QeS1sf4!s?&!z[$t!wq/!~2%f5O2Q!}{'f6O2S1u!sx07O2S1v!~+1!}D'IQ1@f8!}k,!}e%!}b1!sk$!w@$w!sk-!sM$!y>4Q!y/,Q!y&9!xfCQ1ZQ!xQ-xQ!x#&g00YPS1y!szVjg00WaS1zQ1Y!t#&O6!xt=!xl%!s`$5Q!#8#&{Q1a!{c$Q13O3S1|g00[;S1}!vt/!xl%f0Q1wf5O2!xZ5i29!}/%!sB%9i2:!s6%!y-%:O3!t5&4g00R_S1~g005NS20Q1tg002lS21f4Q1tO2S2!#82$N<S23!s:&O2O3g002ES24f5!x%&4O2S25f1O3!#9>'Q23f5Q25O2S26O2Q15Q26!s6$O2Q21f6!sa&!sG$7O2Q10Q23f7!s=&6O2S28!s=%1^!sC&8Q1vO2S29O2!u;&0Q29O3S2:eQ2:!sO'1f9Q1wO2S2;!sO+2Q2;O3S2<eQ2<g00P4S2=f:!t<&9O2S2>!|}+:O2S2?!z[0!s9$@!sH'Q23f<!s@&;O2S2AO2S2B!{g1g00OCS2Cf;Q!s`,!sU%!#;V&!s^%E!s4'1f=!s{&<O2S2FO2S2G!|d3!}S4=O2S2H!}V,>O2S2I!}V0?O2S2J!#<\12K!}Y0@!}Y3S2L!}\6@O2S2M!}\1S2NQ1sf@Q2J!yF$RFS2O!w?%Q2J!{5$O1!wO&AQ1~Q20Q2MQ21fAQ2MO2S2PO2Q23!s5+QO2O3!ug&24!s=&!uH&!sH%R!z#0B!tk&!vm$SO2S2T!z1&TQ2SO2!t}'g00S<S2UfB!s=$!sH$SQ13!#A6%!{5'BO2S2VQ23fCQ2VO2S2W!x-%2W!sS$!su/cS2X!sM&!uh'V!uh$!s4'1fD!s}&CO2S2YO2!sE$!sh+TIS2ZfDQ!s@%!sZ%Y!~a%2[!s7'3fE!sk&DO2S2\O2S2]fE!sm/oS2^g00UKS2_fEQ!sJ%`eQ2`p-0!s%%!|[$!s%3g00FZS2aQ1Ng00HOS2bg00I;S2c!sD%]SS2d!s1%^<S2e!s1&]S2f!#DD$2S2gg00GfS2h!sC%1GS2iQ!s%'g001fS2jO1O1S2kO1S2lO1S2mO2S2nO3Q!s]$Q2jO2S2oO3g00IdS2pO2S2qQ!th$Q!s/8!#8h%O3!s$%!#?0,V^S2r!s{$!s+$!#?<$4O2f2!s2&6O2S2sO4f1!sI05O2S2tf3!s5&7O2S2uO4O4!#9iC!#:$V!#?X$7!vd+vQ!#97-S2w!#:8&!snIg00W<S2x!#Hz&2yO2S2z!s{$!sI$!sA'2S2{!#:D&8!t2,!uPP!tkQ2xQ!tf-|O2S2}!uc0!tV\!#>&E2v!vp+~!t4,!#Da9!#Co89O6S30!t;A2z!t;0!uJ_!#?i82wO6S31!w>I2{Q1zg00Z4S32!#Pc%>S33!sB$vQ2}O3Q2zO3!wFM!#A7@Q1zQ2}!st&!sra!{5%9O2S34!s}$z!s}g!v/$Q!v&$Q!u}+1jO3S35Q34!v$+!t3C!yZ/!tU:!#KTWQ1hQ!}M+S36!zI;:O6S37!v'F!tT\!#33+!#UM'38O2S39!tl+:!tl;;O6!ti/!t;?!wK%1jQ2vO3S3;!zn$16I!ws&!wY-O8!s$5!#H%@i2;4__x2!s4$;i2<4__x!sB%<i2=4__x4!s4$=i2>4__x5!s4$>i2?4__x6!s4$?i2@4__x7!s4$@!#Nc$i2A4__p!t$%Ai2B4__p!t$%B!#<W@Q1|!#A:%6f!#>?'!#Eu'13O3S3<!s6&8!#>b,S3=!#JE%3O2S3>Q11f:Q15f8f4O2S3?!#?u&!#IO&!#?e%!#JV%S3@!tE'!#BY$f5f:O2f!|n$A!tV24f!#J?+8!s2/!sa&7f6!sa%O3!tb&8!#Ar$2?f@O!#\4,=O2S3BfB!#@b+0f:f;O2g00i0S3Cf<f=!#Cl+!s+\!#Ri&;!s+$<!s+$=!s+$>!s+$?!s+$@!#S5$!s+$A!s+$B!#S>$FQ1=O2Q15fGQ1A!#IU-G!#BN%FO2S3DO2S3E!#L#$GQ!s5%FQ3EfFf?!s7$f@f2f3f5f6f=f>fBfCfDfEOD!#N^$!uy,?!s|&EO2S3GO2S3HQ3CfFf>O2O3ei2C2H!#O5$Ci2D2H!#Ns$Di2E2H!{G%Ei2F2H!{Y%Fi2G2H!#Yh$Gi2H1H!s1$H!#Ov-!#Ol$!#Ob$i2I!#Or$!t1%Ii2J!s6%!sR%Ji2K5heq_q!s5$Ki2L!s5$r!s5$L!u<,1Q1vO2Q3Cf8f0!#Ow%noS3!}q%!{4$wO2S3J!{\$a!#9t$fWS3Kf:Q3CQ1AQ2>O2S3LO2f0O3i2M1z!|Q$Mg00b0S3M!s`$~Q20Q1wf2O2f1O2S3N!sw+Q3Kf0Q3LO2Q20f3!sv&OO3i2N1x!sr$N!#PG+!#Ov%3P!zM'f1Q3PO3S3QeQ3Q!#PG+:!so&R!sO+3Q3RO3S3SeQ3SQ2=!#O4&2DQ!#Nw+3f=Q2F!#J7+!|b&2Cf<Q2!ym+f<O2S3T!s['!yp$U!#Ob+>!y2&!|I$V!ss4!#O_4>O!#Z4,?O2S3WQ2R!s[1!#OG,A!#Yz?2S!#Yp2s!#N6&!#O2+M!#O20B!#O2&SQ21!#Mj%S3XO2Q2T!#O$0!#N-+!t9&!#N},W!s?%2WQ2!ul-Q2U!#Mm'5!#Mj%!#Nd&2YQ23!#MI%S3Y!v~%3Y!#NZ/Q2X!#Mk&!#M]+1!#M/&3Z!#6_,Q2Z!s>&!sN'\!#O$/3fFQ!}c%[fF!s[,^Q2_!s@+\eQ3\Q!#89+!#]J1!#K&-2O2S3]f1!s5&3O2!#J}-!#;x?!#@K$;Q2{O3!#@\,5!s7$!#@N'!#;_>!#;W$!#;O$!t}-!u_$!#81$!#eT$3^!#g^$!s9$1f0O2f2!xA&!#6q1f0f@!zx&!v$$_fA!#bb&!s~0@!#66%`f?!t#'Q3Df@O2f?O2O3e!sZ$C!s+$!#66$E!s+$F!s+$G!s+$!#50;!s+$I!s+$J!s+$K!s+$L!tP,3Jf1O2Q3NO3Q!#4W$1~Q3O!wT%aQ!#3^1!#4R$@!#]C$0f4!s2%3!#4R&1]AQ3KQ3a!#40$3O!sf$4Q3MQ1_g01]dS3bg01^BS3c!#<d&!~h$!#=I$d!tZ%c!t7'AO2S3e!w?%fO2Q1_!t\$_f0Q3cQ20f6Q2F!wI'i2O1b!tX$Og01^cf;f1!#4p&!#<^'f4Q2BO3S3geS3hQ3g!sH'G!sH+6Q2GO3S3ieS3jQ3iQ2=f>Q3VO2S3kQ2I!#[=/>O2S3lO2S3m!#5K+!#[7$!#\E13nQ2Cf?Q!sT%oQ3W!sW'J!#5_&Q2P!s[3p!#565!v4$q!#59+BO2S3r!#3K&Y!si3s!#5D/D!#]e33t!#5G0!~f$u!#5J-S3vQ1s!#3_'wQ2OQ2[!#5E'E!#5E&\Q3ZO2Q2]!#5;+S3xQ24!#3e'y!tt'!s4$z!#5D+3[!#5#$3[Q3G!vZ,S3{Q2U!#3T'|!sI$G!#5J-3DQ3E!#5@%E!#5@/S3}Q2X!#?~'~!{/'D!#\u1HQ3_O2!#E/-40Q2Z!s>&S4!u]&Q3_!#5T1I!xr&HO2S42O2S43fI!sk,4!#5a%IQ!sC%5eS46Q45Q1oQ!#n^&J!#n^$J!s^%!~z%!xB$IO2S47!~Zy!{^%!{B%3kQ3nQ3oQ!z$23qQ3sQ3tQ3vQ3wQ3xQ3yQ3{Q3|Q3}Q3~Q40Q41Q44Q!uJ$!#ti8!#nQF!#NL9m!#S^D!#xt'=O2S48!#NB&49!#N#,49!#M$B!#L+$!#sf'f1Q!#~5$5f1!t$&:!{q-!#sf%f0!wm&JO2S4;!x-15fI!s`$!x'~!x'q!x$Zk!#R,+k!#r1G4Q!#wR0f0f@f?O!#qc%Q3W!vPxO5!#9&$Q3fQ3bg01`DS4<f;f1O2g00h3S4=!xZ&O2O3!#:J$Q3bQ4<f<f2O2Q4=f2!sF&!#9x'Q3bQ!#:a'7!#8l$4>f6O2f3O2f0!#:e$4>f3!#;f'Og01`aS4?f2f<O2g01aFS4@Q15!s7%Q12!t?%O2Q!s=%3f=!s=%=f3!#:=%!tG18!#9D$4Af7!#<1$!u-&>!s2$4=f4!uN'!t]%Af4O2O3!#4&$4f>!tT$C@S4BQ1_Q4<f?f5O2S4Cg00aPS4DQ!#A>%!#5Z$!sI$1f0O2S4EQ4DO3!|6$f2O2S4F!#D-%15!#Aa%4G!s[,!#Kn$4H!s[$!#5w&IQ4F!sI,3!sm%J!sI-g01a`!#BD%0n20010!s#$12!s-%0i2P1y!v{$P!#LI&!t~$4I!yx$P!s+$N!y~$6!#>#&Q!#>#'9Q2QO3S4KeS4LQ4K!sH&3X!sH+;Q3XO3S4MeS4NQ4MQ2=!#oa&4O!~a&CO2S4P!#<'&YO2S4Q!s4']!#<z14RQ2C!#<6&4S!sh&DO2S4TQ3u!s]'1!#;7&4U!sg3V!#>N5FO2S4W!#>N+!s`$X!#<X%4!#?n24Y!#>N/I!#>N34Z!#u55IO2S4[O2S4\!}y-0S4]Q1s!#;%'^!#M&+42!#M&0J!#>c%4[Q21fJQ!ss%_!#u6$!s5'`!#>w,4aQ24!s@+b!uE'[O!#M:-3fK!to&JO2S4cO2S4d!#?0$4dQ4c!#>L,4eQ2UfK!s;$S4f!sI$cQ!#u:3KO2S4gQ23fLQ4gO2S4h!#?D$4h!#?D04iQ2X!sK+j!um'g!#]H$4k!#?G+M!t%&LO2S4!}f$m!#?T/nQ2ZfMQ!sA%o!so'l!so&p!#?W+N!so&MO2S4qO2S4rfN!sn,s!#?W%NQ!sC%teS4uQ4t!}{'!#N:7!#N0$!$7@$O4S4v!$+s`j!#mo04!#ot+4w!#<yG;!}y'GQ!#3Y&!#Mr-f0fOfEf@!#<]-DfN!#<\yS4x!t7&HO4!#4Y&DQ4C!#MC%!s4$!#8a7;!#UK$4yf:O2f7O2Q3bf0Q4=f7!#790yf7O2S4z!#8s&S4{!#9y%!t%-f0Q!sH,Q!#7T$!#Lo$:!#~6$4|f6O2Q4Dg01b@f:f@f6Q4xO4O4!te,4|f9O2f6O2S4}Q4DO2g01bkS4~Q4}O1O6Q4<f!$,9$50f0O!vA%Hi2Q3Hij!tK$Qf!xf$2!#9X&!#9-$CQ1`Q!#8x2EQ1`O3Q12!#8K%51!#8o&2!#7y$!sO'H!sO$!{'&52Q5!si+J!s@-g01cK!#8Z@R1m!ts$Ri2S1n!s1$S!te&52!yU$R!s+$S!#8_%!#8C$!#8#$4OQ4RQ4SQ!#6`14WQ4YQ4ZQ4]Q4^Q4aQ4bQ4eQ4fQ4iQ4jQ4nQ4oQ4sQ!|y?!|dfh!|d-53!|d+53!|dIS54!tj'2!#=6%55!wQ%2O2S56!|y5S57f0fEfO!||/2fNfD!||z!|y41`!|y/1`Q4{Q4?f6!#hk$!#AZ$!s3&12Q1=f6!#As,7!s?/7!#Au7<!#=a$58f;O2f8!#Au$1`Q4=f8!}\058f8!#Ao+!sB%!{c'=f9!#JG$59!{m7=!#Ag%5:!{v&5!{v';!{v'5!{v1=!sG'<!|#0=Q5;!sI,!#Ad$5>!|02k!|0?!|'%!{~1=!{~2:Q1=!#A`&]!#A>'=Q2]O3S5?eS5@Q5?!sH&4U!sH+?Q4UO3S5AeS5BQ5AQ2=!#T$&5CQ4X!#U=&_O2S5!$7M&43!#@&15EQ2C!#T#&5!$K|%fHO2S5G!sZ'!un$!#@'&4_!sh3I!#AW5JO2S5J!#AW+KO2S5K!#?8&lO2S5L!sl1M!#AZ/M!#AZ35N!#AZ/4qO2S5O!|R-0S5PQ1s!#=m&5QQ2OQ4p!#AE'N!#AE&qQ21!#=H%O2Q4r!#A8,5RQ24!#=d&5S!t~'!s4$T!#A;/O!#>W%NO2S5UO2S5!{>$WQ15Q5VQ5U!#@F,5XQ2UfO!s;$S5Y!sI$U!#A>4OO2S5ZQ23fPQ5ZO2S5[!|\%5[!#A>05\Q2X!sK+]!#@<%5!#go$S5^!#@M&1fQ!t%&PO2S5!#Yi15`Q2ZfQQ5!xh$a!sl'!#Yi$S5b!sl'3fR!sl&QO2S5cO2fR!sk,d!#A8%RQ5cO2S5eeS5fQ5e!#7:6!#R@D49!#VFM!t1$>Q!#V+0f0fIf@O2S5g!sR$4Q15fH!#UtLi2T7__sat6!#6E$Ti2U!s7&!#6P$Ui2V!s7&7!s7$Vi2W!s7&8!s7$Wi2X!s7&!#6}$Xi2Y!s7%7!#ux$Y!s+$!#7&=59!#7&-!#@}43Hf>O2f;!#6>&f0!#66&3Hf;O2S5h!#@l'5i!#Sg&!#7'&>Q2\O2f=O2f:O2S5jQ!#A+,!s`/kg01dKf>f=fDf:Q!#47$!#3s$5CQ5EQ5FQ!~]25JQ5MQ5NQ5PQ5QQ5RQ5SQ5XQ5YQ5\Q5]Q5`Q5aQ5dQ!y=&!#`$+S!#`$$S!yu%!#`$,RO2S5l!#;GLT!wo%!wd%!wY%!wN%!wC5!uJy!#?xZ!#`$9kQ4wO7S5m!#?j+m!#IPO11Q14Q4G!#3w%pQ4F!#7k,!#I`,!~G&SO2S5nfL!#LY$!wP%1Q5KQ15!#Od'!w[$oO2!#@$N!w_~!w_H54Q5!#3$$SfD!#B@-RfH!u>zO7Q3bQ5jQ!$]i$1f6Q5j!#Ip$=f:!#@U%p!#Iq-Z4Hi6!$21$Z!#Ir%Q1=f8!#A6'59Q!#[m45:!#[d$!#E,&Q5!#_k&5<!#[I-5qQ56!s@'>!#[@0fU!#@ZC!#[;05q!#[;1:Q1=!|a|!$Y3p48Q1h!$Y3,5r!|l,r!|lCS5s!ta$!w`$0!#Fr'1!|d1S5tQ!#9}+!sH$!y}|!#S:5!#9;,4DQ!#8U'4DQ5kg01E?fEQ2\!wu&2=!#^@&5!#^S%fFO2S5v!#Du&DO2S5w!#A7+!#Da$!#D:2xQ2C!#E\'yQ4XQ!#EQ'21!#]K%!sZ3z!#Dn5IO2S5{Q1DQ4;!#Bd&gO2S5|!sb1}!#Dd/L!#Dd4~!#Dd0l!wh00S60Q1s!#\A&61Q2OQ4kO1S6!#H4&M!#Dd&lQ4m!#^y$!#E7$!#Dd,63Q24!#EN&64Q5L!#DY+4r!#^Z%r!#EG%!sZ'5Q2U!#E@&66!sI$qQ13O2S67!#DE%5UQ5V!#D1%V!#D1068Q2X!#E%&69!#CC&U!#CC$6:!#D1+!#DU%6;!#D&-6<Q2Z!sA+=Q!#Db+3!#D@&6>fQ!sV,?!#Cm%!sC'@eS6AQ6@!#=V1AO2fSfP!#6Y'!#=Lr!#8e'uQ5xQ5yQ!yS25{Q5}Q5~Q60Q61Q63Q64Q65Q66Q68Q69Q6<Q6=Q6?Q!u4&!#3]W!$e='Q1x!#E{G{!{%%!~~3f0Q5ofOO!#qE&!{N%5c!#3&rLO4Q2I!#k2&[!#PP'>Q3[O3S6BeQ6B!sE'F!sE+@Q3FO3S6CeQ6CQ2=!#}M&5GQ!#Ot+`!~+1Q2C!~D&Q47Q4\!~Z,K!#gB/!sT&!~W5KO!$8X,LO2Q5T!sX1!~M-N!$8U?!|%%D!~M/Q1s!}%&!#jT,q!|B&EO1S6!#p+$0fO!~U&5UQ21!|v&O2!}E$!{{'Q24!s?&!x#'!t?$G!~Z,!#N~$5Q5[!|w$!ur'Q2U!}1&!sC$Z!~T&H!~T'_Q6!$f?%6>Q!$8W2!}7%Q!#N]+1!#N9%Q!$8T0!s;'!~v%c!uZ&I!~E,SQ5oO2fS!s[,!~?$!s=%S6JeQ6J!$Iv;!$]N%bQ!$_@&\AS6K!s1$1FLS6L!sK$!#=M$6!$ZH&6MO2S6N!sZ%Q!$_o%1G5S6!$3{$8g01GVS6P!sE$gQ18!si'!v>$QO4O3S6R!$_J&i!s%4mO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO2S6YO3S6ZQ2oO3S6[O3!t['!sy;iQ6XO1S6\O1S6]O1S6^O1S6_O1S6`O1S6a!uQ%b!uL/Q!uG'Q!uB%6M!s2$QO4S6cO3S6dQ!tW%e!tM06WO2S6f!s4'SO2S6gO3S6h!$aK%2pO2S6i!wD2Q!w?$Q!vw+6e!uU&j!uU,d!vq&6b!s:+6Z!sC4fO3S6k!s7-gO!yL$l!tN0m!tN&!tW+!s8+!t`1g00\jS6nQ!xs&7!s%~!s%u<O1!s$~!s$:S6o!ye%p!xC'[!xR02n!y3'VO2S6qO3Q6qO3S6r!wf%!x}/!w>-!s|$1O2!s{-!{V%kO2S6s!sb5!tM'!y72!tJ&^O2S6tO3S6u!s]'!zs+UO2S6vO3S6wO3S6xQ6x!t,C6uQ6hO3S6y!ub:\O2S6zO3Q6zO3S6{O3S6|!ue>!s%~!s%~Q17!$h&%!s%~!s%}|O1S6}!{GC!s$yS6~!s,$70O1!s$~!s$G2S71!zQ'L!s+$dO2S72Q6{!{n4!sP+72Q6y!sE@2o!|T=!t6&OQ1!$o}'Q6cO3O2S73Q!~y7!s`'73Q6[!sE-!~G&e!s+$f!#3=$2S74!sU-yO3S75!}3;!wG$!#3m&!}t&]O2S76!sV't!s/'k!sF'TO2!$uL'!uu82nQ2n!#56<!$f[$!xp%!tL42lO2Q76!uZ474Q6t!v56fO3!s4-g!tg'!s$;Q2pO2!#<}9j!tF$!vx1gQ!#4g:@!u/,c!u5,6`O2S77Q6uO3S78!y[88Q78!t65!wj473!sN/!x?,s!s:52o!u|+2o!tB&!unF!#A1%!#B~&6aO2S79O!yz%!sX?dQ!sM%j!sM'!${S1!tD+!$/m0!s+0uf4!$/y+f2!s2-!sU+tf3Q2s!${H]!$xvJ!$x^$34O!$z6~!$z631:O2S7:!$z%h!$yTE!$raE!$vB&S7;!vPE!$yfh!$yJJ!$w5$!$vA17:O3Q2}!$y@Nf!v;[1[!v;+<!t4Bg00ZW!s?7O5S7=!y:JYQ1hg00_!#m%$[g00_^!#Fd$3S7>!ug+!ui~!{x,S7?!t4D!yuF!$0k'7@!u{NQ7:!s^+A!ugH!$2FBz!sy,!sr`39!%#`Pk!sHD!}q93:!tVE!}D0!uLa!|x/5Q39!%$,~!%$,$7?!taEZQ!{\,!%#gZ36Q30O7S7B!sg,!#6+[3;!v5+!u2@;!u22S7C!%#;6!%#CH!#xt$!s+$<!s+$=!s+$>!s+$?!s+$!$~k%!$~IF4!#\:'3=Q3>!#^G'f8O2S7DQ!$}v,!$}`'7Q!$}P-GQ1K!s2&7!#a;&7O2S7EQ3B!#a>0!tB&<!$}o';!s2$7DQ11Q3BQ15f=f:O2!#cU'=!$Cn&f:O2!$zD$!#em%<!#{^$3WQ15f?Q!%Zo$!s8%fDO!$L'-0f>f?O2S7F!#`K$7F!sT&!tj/!s+n!$~RO!#kL$T!$;1$21fU!#}@%TO2S7GO2S7HQ23fUQ!s3%IfMfUfTQ7GfN!$~1'9f;f=f>f?fOfPfQfRfSO!#hC$4!u}0MQ5nO2S7J!u~&J!u~&ei2[2H!$/a$[!s+$!#i;@!#~PN!tN+3H!tD%3H!wr'3cQ3`!x6%_Q1^Q1_f0O2S7K!xj$!$HH&AQ3_!$-v%0O3!$/},!sD$CQ4[!$qx$!sD%!#vE%f1O3i2\2Ht!w+$\f1!s\0BQ42!ye%S7LQ1`O3g01g5S7M!sh+!s<$S7!#{{&1p!$&c%!$c7$rO2O2S7!#ah$2f4!u/%PQ3cf4f1O2S7QQ1_Q!uA-f5f2!u95f7f4!u1/f1Q4DO3i2]1E!u0$]!u0-f6f3O2S7R!$@p$!t{+1`!$[j%!tx%4!$#F+3c!$@r$!$AI%!#gl%Q21f3!u:$!#L1$!#fk&!#s>&7S!sQ02!zP&1!|o%!sX0!t6,3!%`6'S7!#lk%Q7T!so-!t;9g01gTf!$Kp$3f1!$$Q9!s+%12Si2^1!%d_$^!ue,7S!}1-S!s+$^f0f8f5!%&`+T!{a&!$B$+LQ7UO3S7VeQ7V!sO&7H!sE+NQ7HO3S7WeQ7W!#oM%;O2Q1DQ3T!#mR%3V!#p$2!#oN,>!#oN93m!t|-0Q2=fX!w#&WO2S7XO!%'4&!s0+!sE&XO2S7YO!%2B,Z!s@&YO2S7Z!#q^32CfYQ!sX,f!sb,7Z!sm,1f[!sm&ZO2S7[!#rME[O!#rM,\O2S7\!v0&!so%]O2S7]!v:>^!%_5E^O2S7!s'$_!vO01sf^Q7]!#rl-7]Q!$^B/_!#rf%7^Q21f_Q!sm%`!#~G$!s5%!#rp0!s:%!u:&!s1%!$C|,`!t`&_O2S7aO2S7bO2S7cQ15Q7bQ7a!#s+0`!s8$!sC$a!$Cv4`O2S7dQ23faQ7dO2S7e!wR%7e!#s=3!sH%!u['dQ!$vN0b!sx&!t`$fO!#sR2bQ!s;%!sc%f!sc03fc!sc&!u@$gO2fc!#sY1cQ7gO2S7heQ7h!%>W>!#Y?2g!#U~&n!#^?'!#Uu/!#Ug>t!#UgC!s8&f3!sY'sf6!sM,!%RH{YQ1Z!#Ly-i!#DjC!%E588O6!t8B!%F:&3!#v}$7j!tH0!%LWc7:!$5W/!srC7A!sHDi!sHDB!#J0Z@Q!%JG0k!#GJo8!s+$A!s+$!%Fy?!%F1$7Q15f6f4!}Y-12f5!#<M$!%me%f6!~L&u!#8z$!s0$=!sG$!#5b-!s+>!#DjH!%D85d!$Y}%5fe!%D81e!~I&dO2S7kO2S7lO2S7mQ7lfJQ7kfefdfFf5fEfHfafbfcO?!vi$!$HX&EO2ei2_2H!$Li$_i2`2H!$@H$`!s+$!#Db:!#DVAi2a!$M7%!x/%ai2b!s7&!x:%!xL%!#Dx%f1O4!#?~/8Q!%k>$!#?</g00N\Q1@f:!$t8'7IO!$7~+7IO3S7neS7oQ7n!%Ao+V!vC&UO2S7pO2S7q!s\+OQ7qO3S7reS7sQ7rQ2Cf;!%Bp$7tQ!%j'+!%kG'Q21f=!%6}%!xN/S7uQ2HQ2KQ2LQ2NQ2=Q21f>!%6>$7v!%|6$7!$<]&7vO2Q1!$Z-&!uj%@!${H$7x!sR$!t+3yQ2=f[Q7[O2S7z!x+&[O!#?,0!sC${!y7/]!s@&\O2S7|!s}5}Q2Cf\Q7{O2S7~Q7!$2>&7|O2S80!uj,!#=-$!se281!#?$5^O2S8!#?',_O2S8!#O@%Q7d!si34!#>|/a!$>/385!#?#/7f!sg-!sF$6!tF&BO2S87Q1DQ4PQ3z!t418!t40E!t459!t403G!t43:Q1s!#<#&8;!#@-,g!#@-0d!#@-%!w=%cO2S8<Q21fdQ8<O2!#@5$!s2'!#Hd'8=Q24!s=&S8>!vJ&!s4%?Q11Q7mQ15Q7lQ7k!wK,S8@Q2Ufe!s;$S8A!sI$k!#?}4eO2S8BQ23ffQ8!vD$C!y9%8C!#?}/S8DQ2X!sK+E!uX&8B!$3r$8F!#@-+g!t%&fO2S8GO2S8H!#@1,S8IQ2ZfgQ!sA%J!so'G!so&K!#@:+h!so&!vu$LO2S8Mfh!sn,N!#@@%hQ!sC%OeS8PQ8O!$aM%!v}$Q!$8I,c!wS1!$aX'gQ!$aX$g!wI'!s2'!t9,!$a_&!tX$SQ5|!#DV/O!$D:$8!%qr%8T!$Da%!sd'U!$aG$!sK%VQ15!$ys%!wP'4qQ23fP!$DL$8!%qi%8!%qi0S8X!$a=$!sK%YQ6E!w8,Q!$:+$8!%J;-S8[!$a$%!sA$\Q!$DU+3fR!$D:$8]!$`k,8^!$`k+!sC$_eS8`Q8_Q1sQ21fS!$:&$1@O2S8a!vv,1@!x$&bO1S8c!td,T!$a[$8!{\+@Q21Q8d!#4q%Q23!s3'S8e!w4/fQ24!sA%Q1^g012>g012dO2Q1DeS8gO3S8h!wH,8e!w>&e!t$&S8i!uA%Q21fU!$;%$8j!t8&keS8lQ8kQ1cQ1Dei2c3H1!#XQ$ci2d3H1!%Vc$di2e3H1!$FZ$ei2f3H1!#:<$fi2g3H1!#:Z$gi2h3H1!$`x$hi2i2H!$a=$ii2j2H!$aZ$j!s+$_!s+$!#<$@!#Yd$!#Y^Fa!s+$bi2k!#<%%!tx%ki2l!s7&!u>%li2m!s7&!u\%mi2n!s7&!#=b$n!s+$!#ZV&!#;f$!#;6$7tQ!#:X17wQ7yQ7zQ7}Q7~Q!#82182Q84Q85Q86Q87Q88Q89Q8:Q8;Q8=Q8>Q8@Q8AQ8DQ8EQ8IQ8JQ8NQ!}k%8QQ8RQ8SQ8UQ8VQ8XQ8YQ8[Q8\Q8^Q!zG%8aQ8fQ8hQ8iQ!x3%!$[&&TfX!$@k$!$[&&WfS!$H#&c!s+$d!s+$!s8%!&8D$!$TZ$!&7q$i!s+$!wn~!s+$k!s+$l!s+$m!s+$!wB0O5Q12Q2@Q28O2g01h:f:Q1v!#Ws+VQ7pO2S8m!#@1'NQ8mO3S8neQ8!#@d,W!#68%VO2S8!{e$p!sY+PQ8pO3S8qeQ8q!#?}0C!#?z&8rQ2IQ!%[''7x!#=/2s!#@R%?!%[U$8t!#Bm%!}G%t!#@O4AQ3l!#3D%!#Uv12=!#?J%Q7\Q!#?<+3!#?<7Q2Cf]Q7|!t:'f]!tD+7!s1-!$Kn2!#?o4_O!#?l,`O!#UZ'f!s`3!#>X,b!#Wd?7g!#>U0!t7&C!t7%4!#\&'G!t0>F!t0:5w!t$1s!#>N%!#7++8<!#:|0e!#XY&kQ21!#>E%O2Q7l!#XO0!s?%!us'!s1$!#6U'C!#6U%CQ8BO!#X8/!#>D$!sC$B!#:g-8GQ23!#=q'u!wV%8uQ!#X-2!sH%Q!#>&+1!#=[%!#Wq1!s;'!uX%L!#Wq1i!{K&hO2S8vO2S8wfi!#Wt1iQ!s@%xeQ8x!$Ow%gO2Q!$[8'O!$[8+21!#=;%O2Q8!%a>1!s?%!$[2/!#=?$5Q8W!$[2/!$OV$4qO2Q!$Zy-!$Ya$UO2S8y!v6&yQ!$OU5UO2!#=@,1!#<{%Q!$OU3ZO2!$Zf/!#=4$S8z!$OJ6!s@${eQ8{Q1s!#<c&Q!#=B'8j!#=80j!#=8-!#;~&|!v/0!s>%Q8gO!&;@,8|!v0&|!sg+!#<t&VQ5nO!#>{&}eQ8}!#T#'!#tZ<!s%1!&1`&G:S8~!#\Z%79!$5a2!$4=%_O2O3Q6v!#\v'S9!#]H4q!#]Q,o!$5@2!sV+!s/>!tV/6wO3!s7,!$5u'!$NB,!$7U+9!s:+77!tR'u!sZ-q!$6{-!$S}+[X!sg$!$Qt'jO1O2!$7v/2o!t?&!uE&o!uJ&!wS$!$6g7!#_|>!%fz,;O2f<!#_},4!s>&8O2S9!#`B$!$7B'!sN-!$78-!sz4<O2!#`R-f5!s>&9O2S92O4!#`z'!#a2&<!sG&:O2S93!#a+`!&FkV[!$6m06S94!#]:+!#`kD6}O2S95!$4921[!&$G,:O1O2O3S96!&5|+2yO1O2S97!$4Yd!$9[Q;O2S98!ul$j!tI~!tI0!v?%!$:s~!$:s'!#f%8>O6S99!tsB8!$:a~!$:a6!$4%$!$:a195O3Q98!$:a~!$:a%ZQ!&/k+9:!vxZ?O6S9;!#i~I!{\%!tH0!uW^!$<eCQ!$<J,7@O!$;a]!$7OC!$:_P95!xK+!$:\b!#3W&!#my%9<!$<G/!t&`97!}l$!%fn$!$g&'9=!t&K!%/2;!{{DZQ9<!y6+!v>a!&8S19O1!%{%$!u7F!{z/!uYP7?!|<;@O6S9>!$:M^!t#:AO6S9?!t#-5mO!$9J=!$9Lfi2o4__x!#q0$oi2p4__x9!s4$pi2q5__x1!#L`$qi2r!s5$!&aR$ri2s!s5$!&9n$s!s+$!#qw/i2t4__p!%/i$t!#E+S8b!&9#+9!$:E&:!#G6'f<!%K?$!#Fy'!&:H'<f!s;,!s8%3!#Kf,f<!#I%-!#s&$4O2S9AQ11f@Q15f>f5!#It,!s\%5!si&}!s<3~Q20f6f>!&#[&!t#09O2S9BQ11fC!t#%:!t#/!#QY+!sO%C!s?%!sE&7EQ9CQ3r!s;012f>f!&\[+@!$1n-1Q2?Q15f:f!#IY$!t$%@O2S9D!t^&!&;W%9D!$x-$!s0$MO!$<d-f!#U]3!s+t!$<;No!s+$p!s+$!%4S$r!s+$s!s+$!#vs/!s+$t!#vy$s!#vy't!#vy1t!#QQ%sO2S9EO2S9F!sE/X!#Zf$9GO2Q21Q21!s8+H!#NY$9GQ9HQ9FQ23Q!s:'7ZfYQ9EftfsQ7pfX!$=Z%8f9f>f@fIfNfOfVfWfpfqfrOO!}Z$!$=^+f!#Qe$fWQ7GO2!#^Z~!#^Zx!$/#,:!&<u$!|9$!&<j%1!#w?%!~4$!#Rr&!$_P%!$90,012Mf!v+$0O6!sO+Q!&vx&9I!{P/!#_\&XQ7XO2S9J!{w+PQ9JO3S9KeQ9K!#_\+!$63$S9!#WZ'fRQ9LO3S9MeQ9MQ8rQ8s!#[]%!tg$!#\n&!yR$5!y3$!$8h>C!#[d94Q!{\-0Q2=!uG'!z0&!#Z@$!#_v&9IO2S9N!t402=!$5r&!t_%^O2Q7_Q7c!sL1C!$5G&83!#^3&a!{>,1!$3~%!#_bCa!ur/bO2Q8?!uj<d!#_Z@k!#_Z7E!t/%5v!#_Z&_!vt>H!#_Z:H!t$1s!#^5&2OQ8FO!#_O&g!#8z%8GQ8HO2Q8u!#\$0!#^&%!#w\%!%G{&!#X~$!&f[%8MQ8L!#\00!#^8&5!#^5%!#_H'vQ8!{M$2Q8w!#\-3!#^+$!#Zt&v!#^n/1fj!#4C%iO2S9OO2!#\C1jQ!s;%!sU$9O!#_S1k!sc&jO2S9PO2fk!#\U1kQ9PO2S9QeQ9QQ1s!#^C'!%03&Q!%03+8ZO2Q8y!vG1!#^;&!%/y,8]!uz&]!%/y3!#^A%!%/n-8z!v7&z!v74S!%/n18d!us2!#tZ$Q!%/Y-!#s?$fU!u^2!#sV%9ReQ9RQ1s!|z+!#_5'13!#_5/!#3c'SO2!}3$!#_,-!sC$!#_,'9NQ15Q9I!#^}0!sg+TeQ9T!#@p-!#@vG!#]A'6l!#^H%U!#]^&U!#[Z-!#[PC92f5!#ZM,:Q2u!#[?,!#ZC&:Q9!#[?<93f:!si0!s2,!$=/,4!$=/g!#Z;KY!#S`+96Q7j!#SU~!#SU'97!#Jx3!#SRO<!$>OB!#WI$!t5+!uD~1Z!&`N,9V!uGZ=!$@pH17Q2|!#Up&!&l<+!#Up~!#Up,!#T^F7!#T^j7jQ1zQ!#SJb7AQ99!$C7E;!#RACV!tP[@Q9;!#UZ^!#Rd/9?!#QYx!s+$o!s+$p!s+$q!s+$!$Cs0B012ti2u4__p!&dh$ui2v4__p!&dh$v!#7DS!#Q&&!#9+-f:!%~D$!#OM17O2Q11f<!#N<$8!#;$,!#Pd$>!s?%5!#Oc32!%FU+0!#Pc'9!#O;09CfAO2Q9CQ9B!s6&E!#?\$9CfGO2fI!sj/!s+V!#NN`!#NB5!s+$u!s+$vf0Q1}Q15fu!#NQ'v!#NQ%5fZQ!$@E0v!#@Y%uO2S9WO2S9X!sE/Z!#Ie%YO2Q9SQ9YQ9XQ7XQ9IfZf[Q9Wfvfuf3f8f>f@fNfXfYfrfsftO!%{s$4Q1}!#Ms~!#Msu!s+$]i2w6Hsmal!sN%wi2x3Hp!sa%x!sI%!s+$FO!#Z'$!%sQ$_Q7R!$a}%^!$d0$O2S9Z!sH%n0112O00020100f0O1!sn-Oi2y2Hk!sP$yi2z1!s1%!&d?$0i2{2H!&+S${!s+$^!s+$S!|I'pQ!$dt$7P!tU'Q!%b~,!y,$z!zA4^!s+$S!%]~%!$fR$D!$>%$9[!#NR$!%oB+!%}P$012Of1Q4Df0Q1=Q9[!%|J&!$YX'fCQ4dO3S9\eS9]Q9\!#Ox+!%[q%9^!sR+EQ9^O3S9_eS9`Q9_Q2=!%[R&9a!#M%%MO2Q5OQ5W!u6/S9bQ2C!%[J&9c!sR&NO2Q6!$Jh&6;!#LV0S9d!#N=5PO2S9e!#N@+QO!#Ke&5o!sf3f!#MA/S!$FY39g!#NN/5n!#NN0S9hQ1s!%P5&9i!$--+5oQ!$--/T!#J<&nQ!$>9$nO2O2Q7U!$=o,9jQ24!$eh&9k!u''nO!#Mj,!$Ns$5Q7I!#X6%!sb'lQ2U!$ot&9!$Fp$!&Vf/7pQ!$5n$2Q8m!#J_/S9nQ2X!$6;&9!&=W&7p!#M9-8p!#Jp,S9pQ2ZfWQ8!um$q!sJ'o!sX/9JfX!sW,r!#J}%!#Vk&seS9tQ9s!%\`4!#GA$!&dgH!#?y$!&SB'!#;l:Q1Ef!$?h$4Q1E!#4Y$!#45j!$>V&!|$%!{Z%9aQ9bQ9cQ!z^29eQ9fQ9gQ9hQ9iQ9jQ9kQ9lQ9mQ9nQ9oQ9pQ9qQ9rQ!v:&!~i%!%v9S7C!#?5'7CO!%urR!y~$3!$fv%3^!$y8,!#9:%0!&6s%9u!sJ%9u!$y-2!%vC-7ZfSfCO!%v9,!sm+R!#\?%v!sn&v!$vv&!sR$!whrf@!wjx5sQ5tf0fOfFO!%cA'2Q1=!&C[+!u?rO6O6Q7N!&CG0_p-0!#>d%H!#:4,000i2|1e!xS$|Q2^!&%U$6Q1}Q7MQ1}f0!u+&!tU%\i2}2H!yB%}!#;N%\!#9w&L!#;N$!#;C%\!#;C9\!s+$!#eu$!%er%!%xC%4DO2Q4~!%xA&!%x7-!sx$Zf0O!$u@-211000!s'$i2~1o!sQ$~Q!&Cb-!s^$Q!s^=!sY&!&kX+!&k4%f0O6i305HmaskpB2130!sK$KQ3dQ3e!&z6$g01h]!s7%f1O3O6i312HipB0131i321!s1%2O!#FY&2>f3!t-,!tp%f9f4O6Q3Cf9f1!s?/i331r!tI$3i341q!s1$4i353Hm!wG$35i363Hdm!s3$6i372Hp!s2$7i382Hx!tL$8i392Hj!s2$9i3:1!s1%:!v8$No").
Qed.
End ZBits.

Lemma erange_f_sound : forall segs E M kn fuel e rlo rhi,
  know_ok segs E M kn -> erange_f fuel kn e = Some (rlo, rhi) ->
  (rlo <= bv_unsigned (edenot E e) <= rhi)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#H|#p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p%\p%]p%^p%_p%`p%ap'2p'3p'4g00;fS10g01i@O1g01j?g01@<S11g00_^S12g004DS13Q!s%1g004iS14O1O1S15O1S16O1S17O1S18O1S19O1S1:!s|$kSS1;Q11Q12Q16O1O1O1pB1000Q!tK$l5O1g0000S1<g01mLQ!s-%mS1=g000OS1>Q1>g01oBS1?f8f7f6f5O4g00DYS1@Q1;g020^S1AQ!sQ$O2S1BO1S1Cg021>S1Df4f6f3O3g022US1EQ1Bg0237S1F!sY%f2f1O4S1GO2S1HO3g00MaS1Ig007ZS1Jf3g00d2S1KQ1:g023WS1Lf9f4O2O2S1MO2Q1JQ1Mf2O2O2!uU%!s+%i203rhipB1120i213rlo!s3$1i221e!s1$2S1Ni234fuelpB0123Q1=!tg%Q1?!uf%f4O4Q1@Q1CQ1Dg001fS1Of5f3O3Q!u$&noS1P!sG%Q1Of6f4O3!s5$;Q1Bp-0f0g00[;S1Qg00PeS1Ri241on101124000210!s#$S1Si252e0!t[$5S1Tg00ToS1UQ!vZ$Q!vU+3f2O4O2S1Vf0O6Q1Qg01g5S1WQ1IQ1Jf4Q!vP$Q!vK$5!vK%X!vK&Xf3O2O2f0O2i262H0pB2126i271H!tG$7i283Hkn!s3$8!s+$!t`%1!s+$2Q1<Q1N!vI09!y5%!vI2GS1Yf5O1f7!vM-24lS1Zf8f4O2Q1Cg009=S1[Q1Cf0O2S1\!si'Z!u1%f0O3!vi%!s?,;f7!s?'@!w0+Q1Cf1Q!y{'6ES1]f0O1O2!sE+g00CYS1^!s1$27ZS1_g0294S1`f8O1!{v$L\S1aQ!{-%b!s`-2:IS1cQ1Df:f<O2g02;aS1d!uv$0Q!{i&=O2O1S1eQ!sw&3g02<>S1f!sD$!s=,O3!sX'>!un$Q!tb'<[S1gg02=8S1hf1O1Q1h!u;'!xp0g00i0S1if1g005NS1jQ!sW%g00iMS1kO2S1lO2Q1if0Q1lO!yF$Q1bn0!z'&2!z0%mi291pi2:2loi2;2hin200112900012012:12;S1nQ1bi2<1x!zu%<!zu%!sM$!sy01S1o!tz%!x=%p!y>$Cf8!u742>MS1qf0O1Q!s,%!{8%rQ1bg02?bS1sQ1Cf!x,,Q1Df=f?f1O3S1t!v`3!sK-@fBf3O3S1u!w,90h3S1vg00R_S1wf3!tx%xQ1k!w-4Q1wf4f1O2S1yQ1x!tq%z!so'1`DS1{Q1kQ1y!sa6iQ1y!s{&iQ!t-&!wM8!s41i2=2p0i2>2bli2?2bh!wY&=!wY$112>12?S1|Q1b!wT/!sH%i2@2ali2A2ah!x90112@12A!s[590!v]/!vw=!vl8Q1{f0f!v5$}!uw5f4!vz%~Q1if3!vf$20!vc$21!sf'v!s?'!wB6Q1~!v_&wQ20!v_K!vM823!vM8!vAk>!}w%@NS24f3O!uT,Q1j!}[$3IS25g003fS26Q13Q!#=^%27!vA$28O2S29!zB9jf2Q!sG%:Q29!v^%;!u{4!}X$B1s!}X2B!u[9S2<!xyrg01]dS2=!xA$Q25Q27Q26g00W<S2>Q!s%/!ur'?O1S2@O1S2AO1S2BO1S2CO2S2DO2S2EQ1vf0Q!s3%FO2!vr&!y?526!sx$!s-'!v?%G!wI'}!#6:4:<S2HQ2HO4S2IO2S2J!sy4H!st1K!z/?S2LQ!sH01!zC;MQ2K!zCJ!sO4!wc[2L!tZ9N!tZ~!tZ;!w+4g02AfS2Og02C?S2P!#74$O1S2QO4O2i2C2z!vj1012C!u6$R!z~20!#5V%D1z!#:b2D!~450!~4KQ!~/'!y[32lS2S!}P+TQ2Sf1!s3$!yH%U!t?5!}A30!}A'V!tkd!#6J&1!|=&WQ!tO%!zf2X!~R5!~~<Y!~~n!xe2P!#<C$Q!xS%!xM3!z]%Z!xM8!v^7!tvC=!#>a4>f@f2!#Be8Q2=Q2=Q1gQ1wg00N<S2[f3Q1kO2S2\!~t+2S2]!#5;$g02C\S2^Q2]!s>%_O2Q1{!x~&_O2S2`Q2Sf0!s3&aO2O2Q1gQ2`Q!s3'!v>2[!s`&Q2[!s]&!#;=$!tn'1gQ1iQ1kQ2\O2S2b!#6l&^Q2bO1S2cO2S2dO2Q1vQ2c!u&$9O1S2e!t<71if1!tA&d!sF%if0!tH&!s7$!#<aD1!yX9f!w`:b!s%5i2E1bi2F1mi2G1ni2H3op0i2I2a0i2J2b0i2K2sxi2L1ki2M1in0112E00081112F1012G3012H12I12J!s1D4012K12:12G125!s4&L12M12GQ1p!#55kD:S2g!#5,%!{S6!#4z$h!sa5f!#A_%i!{kE!#55$!{E-=f?f0O3S2j!#8Z2i!sb6?S2k!#4/7!x&5i2N1r!sO2N01i2O2op!wX$O000:01!s$5Q!#IF4!#EBR2=!|f$HQ1wf4!s:$>Q1gf1!#Ax$lg02DWS2mf1O1f1!#5Q2nO2S2o!{z%1wf3!sf&2lQ2mf0O1f!#=k3pO2S2q!#@X'Q!#@3$rO2S2s!}m8oQ2q!|;9!#<o7tQ!#Eh~!vgC}!~{$0Q!uB&21!u+A!#7>'uQ!#Gn~!#:s6Q1jf1!wM'[f0Q26Q18O1S2vO2S2wO2S2xO2S2y!uC$!#Ge8!sG$zQ2y!wg8S2{!#;`M|!#5-B!uYR!#GZ$!uY+!uL$}O2g02EoS2~!wo$HQ!u_$30!sQ&sO2S31!zE8S!uf'32!#9{%x!#?{%33!up534!upM35!xBi31Q!tY86!tYN7!wK>!#483!s#%!s0&g02FLS38!#4=e!#4@&f!v|$9!s3&1O2S3:O2S3;!z}&!#Vb$3<!#Qy$!za7!#Vd$3=Q3<!wq%>!}FI3?Q!#A^C!}FA!zqF!u|?3;!z?5Q3=!#R$$2SQ!uk'!#5nC!uH+@!uHf!uE==Q1C!#8L%C!|h'[f!#V[$S3AO2S3B!|a83AO!|^&3A!uF:!#@i9P1d!#@<,012P!#@<o!|-9C!v;d!u~6HQ2gf1Q1iQ3A!#G1+!v+O!v#~!v#:D!v#8!#3%'8!u&&1!s&'!tv$^!v#&<!#3'2!#JZ$0O3S3E!~t;3:!#W`%S!#7y%1j!vK$6O1S3Fg005kS3Gf!vZ&S3HQ27O2S3I!~z6f1!#D7%3J!#3}/2=g02G8S3KQ1YQ1OO1f4O2Q3Kf4!s7$!s%8OO1O1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3R!tT%{Q3If!#9W%vf0Q3HO2S3SO!#`57iQ1k!sH&Tf1O2Q1wQ3T!#Fr&!y011!#J[G3U!z~;i2Q2n!x-%:!sw%1012Q!wr5!wg@!u@$3!#[>7g!{F$!#[G+2S3V!#N-&!s9,W!#IF%!#5#6!uA2X!t4<!y5+3FQ3Gf1!y$%!t5/YQ!t8'S3Z!v-7!t$I2!t$5[!t$-\!vm4!s7$K!ww&1!{w,!#LP5GXS3]!sn%^!t^K0!t^3Q!vo-!tG'000S3_i2R1a!s<$2!#3=&D!#3=$112O12R12E!s1:0!s1+41!#3=,R!s4&!#3=&!#9b0N01!s85!}L37f6!uh%`O3!#vs%8!#vs+?f9!~8%aO2Q1JQ3af7O!#z@$127i2S3Hfr!s3$Sf1!s~$!zf+!#u:&=f9O2Q1p!#u;+!tO%]!y;%!t^39f8!t^%b!t^+:!t^,Af;!t^%c!t^&c!to%!t^%!tW&0!tQ3@f<!|2$!tQ4Q1G!tR7<f;O4O2O3g02HnfEfDfCfBf>f3f2f;f1O9!th&3!th,Df>!th%d!th&d!#}b$g02JSS3e!tE$>!s+$!~5%>f0!vL->f0f!#Rm6DS3fg012>S3g!sR&3gf4!s-%Q3Wg02K0S3hg012dS3ig02KVS3ji2T1yi2U2y'!z0$T0003001012U!s'$!sh+Q3jg02L<!#Q4%3kQ3j!sYDiQ!t9$LaQ3kO1S3l!sX9i2V2x!tO%<!sB,V!s'$f4f4Q3W!sC/00!#TY&!$#4%!v&$!$#'$!}F4Pf4Q2HO2Q2gf3!}'$S3m!#7K$!x<1>f=!yh%nf1O6!xp$>Q3mf=O3Q!w^H1!w^9oQ!wY/6!v<&2HQ3h!v?$!vd:S3p!sQ-jQ!w7>S3q!sQ-i!s%$!w0:S3r!w,:6Q2Hf6!w,^5!w,$S3sQ2g!wy$!#;R&!w,1?f>!w,%tf2!w,,sf?!}+&!sr$6!sr$f@O3Q1P!s:&7!x5%!}g&>Q2gf7!x>&ufA!~d+1!|z,JfD!|z%v!|z&vfBO!$/^,0121!ss,6!ss$!tB-3u!t;$IQ1JQ2Pf9!tN%3vO2S3w!sv&0!sv%0120g01AnS3xQ1LfIfCO2S3yO1!sf'H!te&3yO2S3zO2g00F>S3{Q3z!#Rf&eO2S3|!~l&MBS3}f8Q1iQ3|!#:e-~O2g01aFS40Q1IQ3{f8Q3~O2!u@,!s6%S41f8O3O2!tQ&3~f8!sL+41Q3~O3!#:1$gf9!sh&>g02MdS42f;!ud%!t2+!s6%S4!wk-!s9'!|n$!t6,2Hf;O2S45!t9'4f;!t8'Pf<!x4'g006KS46!up+47Q3{Q2!#DJ%48!vU&!sB%9!sB&3|O2S4:!$4h-S4;!sQ'!s_$<Q1Rg00QAS4=!t'%f1O3pB0000i2W2Ha!wv$WS4>Q!sS$!sd&!t%%?!s{'@pB1!sL$Ap-0!s%+!{U&!s%'g00FZS4Bg00;:S4Cg00HOS4Dg00I;S4E!sI%GfS4!{e$3PO2S4GQ!s?$Q!s:&LO2S4H!s4&1OO2S4IO3S4JO3S4Kg00IdS4!sK$MQ4BQ4CQ4DQ!t%']SS4N!s1%^<S4O!s1&]S4P!yG'4Q!t8'!t&$RO3S4S!tQ1MO2S4TQ!tF%UO3Q!t>%V!t>2Q!s^2!#H0&2S4W!sc&X!sc+Y!sc'!u+3Q!uw3NO2S4Z!sg&[!sg+\!s^'!sp+!t^+\g00:ZS4]Q4C!$2~$!s$/Q10!s>$g00V^S4^!t9$^!v8%JPS4_Q1>f4O2S4`f2g00<FS4aQ1>O1O4S4bf1!sT%Q!sO%5O2S4cf3Q!sJ-dO4g00<dS4e!s:$g00JnS4fg00=fS4g!s;'>QS4hg00?0S4iQ4ig00?PS4jg02NFS4kQ!sQ&Q4hQ!sG$Q4jg00XHS4l!sB;lS4m!sB7f7O6S4ng00=BS4o!se:@0S4p!v%%L9S4q!x5$!v&$rg00WaS4sg00@[S4tQ1>!~?&u!ue$AeS4vO7S4wO7Q!tn9Q!ti:8O6S4xQ!td9Q!t_$Q4rQ4sQ!t`&!w;$yO4Q4vO7O7O7Q1aQ4iO1Q4f!sj9!vj8!tuR9O6S4z!tuB!to$!$'Y&2S4{!u,,2>!$-f,4|O2S4}!u:+!tZR:O6S4~!tZB{Q4sg016IS50!xC%_;S51!sB$!x-%7O2S52Q1:O3S53!s<'!#9C'54O3S55!w/O!u<:!tv@ug00KRS56!xN'3!tO+7!tJ&S58!skA57g00A>S59Q53!s[+:!u$zyQ56Q!tk-;!tkCQ56Q!x\+S5<O7S5=!ti,!tRWr!tR2>!tRH{!sV+?O7S5@O8!s$%g00BE!se,jO2S5Ag00Bgf0f2Q1[Q1^g00D9S5B!#>e%^g00E3f0f2O2Q5BO3dg00E_!yY$Hf1O3O4S5Ci2X4__ffpB212Xi2Y8__varmap!s8$Yi2Z5__wit!s5$Zi2[4__x!$GB$[i2\4__x!#Ay$\i2]4__x3!s4$]i2^4__x4!s4$^i2_4__x5!s4$_i2`4__p!sl%`i2a4__p!sl%ai2b4__p!sl%bi2c4__p!sl%c!#=b=!#@z$f!#@E%f0Q2HO3S5DO2Q1If!#F$%f0f3!#@[%!sU%8!s>&3f5!#A:%f9!s9'!#BA+!#AP'3O2S5EQ3{f3Q!#Cq$!#F5%6!$IV$Jf4!#S@$S5F!$Kb&f5O2S5GQ1Jf5f6O2S5HO2S5I!#A;-!s+212[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$cf0!#DS%?O2Q3{f?!#DA%!u,$@O2S5JQ3{f@!#Hh$?f@f5!#H8+QfK!u'%Kf3f4f6f7f<O=i2d7__arith!xj$di2e6__sat2!s6$ei2f!s6%3!s6$fi2g2z1!s2$gi2h2H!s2%!sd%C!$N6$Q1IQ!#HM&!#Fk%WO2O2O2e!sG$7fAf0O6!x]$!s210O!su%6!s0,i2i2Hb!s2$i!sL%!s+$Si2j3fh!s9%ji2k3flo!s3$k!#R]$!#OP'1!#^5$D12D!sF$9!$Hn$!#VP&:f6O2Q1b!$N83!#kU&_Q1`f7O1O1!#hw0cQ1Df9f;O2Q!$MK%e!sP'3Q!$M6-7!$M6&n!#m[4!$K23Q!$J}'7Q1r!t@$!$JR5<f>f1O3S5L!#p$;Df?fAf3O3S5MQ!$H#9!#{hU!t@=5MQ!$Egl5LQ!$CSC!tYA!$?}k!t5AN!t5~!t5-R!#t-D!$>RH5LQ!$=1C5LQ!$;pC!t}A!$;/~f=f?f2O3Q!$72Nn0!$6X~!$6X,!v6AhQ!$5RW<f>f0O3Q!$5&K!sJ2N01!uw$!$4wM!u>At!#3U~!#3U+u!#3Un!$/HK5LQ!$,'C5LQ!$'t]Q!$'o3!u~@!$&-r!t;A!$$yn5LQ!#~3F5LQ!#{Yp2jQ!#wS<!sz$!#wM@2jQ3XQ!#u37!#tFD3_!s7$!#rx~!#rx/!#f=26f5!#oZ$Q1oQ1CQ!$hN+!#@_,9!#@_9;f=!#@_19!#@_39!#@_N!$ic4!tT-;!tT:=f?!tT2;!tT4;!tTU!$jx3!#BJ&<!#BJ=AfC!#BJ$N!#BJ=DfF!#BJ$O!#BJn!t@<5O!#BJnN!#BJE!tY@!#BJl!t5@N!t5~!t5-!#BJlN!#BJEN!#BJE!t}@!#BJ~fBfD!#BJ~!#BJa!v6@!#BJYAfCf0O3S5P!#BM~!#BM3!uA@t!#3X~!#3X+u!#3Xn!#BMLN!#BMEN!#BMq!u~?!#BMs!t;@!#BMoN!#BMHNQ!$?$sBfD!|E%Q!#BX`5Q!#BX~!#BX~1>f;f:O4O2S5R!$$z'<!#_h+Cf=!#_h$S!#`C$5S!$4q$!$6@&l4Hlin!s4$l!$6A8!#Ap,=!#Ap9?fA!#Ap1=!#Ap3=!#]#QO!$6'/f1O2S5T!ur3=f<!#EL&!uo$>!uo,Ef?!uo%U!uo&U!v$%!$7Q,lf0!ua<@!ua:BfD!ua2@!ua4@!uaP!$8f-H!uW3@f?!xK%V!$34<3ff3!t4%!$0^6V!sy3Af@!sy%W!%4b$@Q1>f!$-^$!t/;of5!t/=!t+14f3!$1T6BfA!tC%X!$5[+f4fB!uq&>f5fCO3S5Y!$02$!$4}$!s@%6fDO!$1;5MfG!xN%Z!xN&ZfEO!$1;2!sv2!$?E%!sY-!$0v,!xg&F!xg%^!#o`$f0O2S5[!tY$^!sH&GO1O!#IR%^!s?0I!s?,!yf,f!y\7LfN!y\2J!y\4!s8$O3S5\!y_J!~_05K!uZ&K!$@A%5!#l\$li2m5Htriv!s5$mf1!u90HO1O1S5^Q5B!u=,b!x<3:f!%%s$5_O!$5'$!sK%TQ1UQ5R!%;Q%Q1WQ5]f0O!#lC$!#j`$!%=v$m!tB&5^g00aPS5`O!#j#4!vG$KfM!vG2I!vG4I!|}AQ!tt$5\!s{$!#QL'!t+$MfO!t+2K!t+4!s8$O3!#P`4!sh$OfQ!sh2M!sh4M!sh/!#Ot3!u':3t!x;+@!{[,UfO!x;%!$G6%5a!#5<&b!xL'n3Hl!$G9$n!#7v8!u-$QfS!u-2O!u-4O!vv'!#72,!#?9,1Q1m!#FW2:12;Q5W!u1+B!u1,WfQ!tx%!$Ga%5cfA!#76'l!u#&0!ty6TfV!ty2R!ty4R!ty&!#6J-!#7s$gQ1hf2!%=W$!$Ig6Q1if2Q!%=M$!sM$kO2S5dO2!$wu$5d!$Z2;!{y1DfC!{y%e!{y&>Q1h!$f$$!#9U1gf0!sA&!t[84Q1jf!$_+%5f!tV%3Q5f!tVJFfE!tV%gO!#{/$Df0Q2S!$|g&5hg02NjS5i!tO$6!vK35h!v#&!tj83Q1j!sI$!sq$j!tk%2Q5j!tkJEfD!tk%k!vCDQ2Sf5!t7&lf0!t]85!t]$l!sL&m!t]%4Q5m!t]JGfF!t]%n!vJ-5hQ!v;;2Sf4!t;&oQ5h!x,<Q5o!sM&p!x-+p!tb;5gO3!w@$lQ5oO2Q1^Q!#9f+!tB$6!ss&qQ5l!%H=&^!sH08!sH&rQ2Sf7!s3&s!%Hi0!#:&&!u$49Q1jQ2Sf!%;:&!sc$t!u/%8Q5tO2S5u!vF%v!vqDKfJ!sQ%w!~b+L!~b,af[!~b%xO!~b%x!#~^&y!#4m&o2Hc!s2$o!#:8+gQ5sQ5qO2S5z!#:7/!uB48!wD$r!u;&{!u;%7Q5{!$JR8JfI!t|%|!#B<>!sS&9g02PCS5}!vN&:!vN/~!{&&>Q!sF+;!sF-60O1S61f:Q26g02P`S62!$RO%63O1S64g02QAS65!s<'!$MH$!$Rb71>Q!sq$65f0f1O2S67Q4PQ!so%8!s^9n!#9W&!$N[/!#C[;5vQ5w!#DM+Q5ufJ!#DN>!vA&;Q6!u}4<!u}/9O1S6:f<Q64Q!uYC!sM$7Q!uHj!yB5:Q5~O2S6;!{k%5~!y:9LfK!y:$6<!$Tm,6;fL!zE&!sr$;Q60O2fM!#5,+if<Q69O!$Pf,!s9$!v2%!$r3$S6!s-%O2S6>fNO!#Fc5ef_!sF%?!|?%6?!#>?$!%YR&p3l!$,W%p!t[09!t[06!ui%IQ1JQ1if>!tT&>!tT&@!tT&Q!t4-0O2O2i2q3l!$-l%q!vW'I!}L&2l!}A,!%\-$3!$LQ%6A!s;&!#G2+^Q1g!sJ$2S6B!s^$S6C!%^D%6C!sU&3f2!sj'g02Qb!{q%!$XM%!#3z$12!s-%!xD%F!s+$GS6D!yJ'ApB1!s>$1!s>$Ef0Q6@Q6=f6!wt+!s6$O3g02RBffQ1DfbfdO2!%Y=,!#3b$Dfefgf2!#?;%fef3f2f1faf0O!$8z$W!s+$;!s+$:!s+$R!#@4/`O1O3S6F!#@7/!s;&Gf?f>f=O8!xa&?Q1wQ6Fg02SfS6HffQ6!#LL$6I!wY&I!$`n$g02U?fgfa!s1$V`g02X8S6JfgQ1`faO1!s>$YQS6K!sL%!s6$Zh!uR->Q6JfiQ1`fc!#=}$wQ6KfifcO2!#?a$3|O2S6LO2O3i2r1q!uR$r!yV,B!yV&B!~8/MO2!zu,!ss$O2S6N!u4&NQ1ifAQ6MO2O2O2!#Cn%!t['kQ1`fe!t[-kfeO2Q!tQ%Q1`ffO1g02[!#FJ'e!yk'_f0O1Q!#J]-cQ1DfkfmO!#Da+f!#D\-f!#FR%!~C1HfG!~C%O!}<+IQ1w!si,2O3Q6Hfp!sn,2!$<q$S6P!uZ&PfH!|T$!}>&!sc-3!sc%q!sc,!$>&&!ue%qf!vf$jf6!wB&Q!#Wy+Q1ifK!w7&K!w7/R!w7/rfl!t[%!#[+%6SQ1ifJQ6R!w7%i2s2Hq!{}$s!s+$!%eg$!#[>$m!wU&!vt,!v7'e!$v3%!w%6nfp!w%-!sW,!%go$6T!w9-Q6T!w:$!#>R0w!sc63f2O4S6U!vN%s!sh-U!w4'V!uW&V!#>x$!w45!st,4f3O4S6W!st%t!st-W!wE0tfn!wE%9!$Aq%O3Q!$_U$ufoO2S6X!$_U46XO2S6YO2Q3{Q6Y!$BR'!wW'vfp!t~%ZQ1>Q2SfP!sI$!$Mc$QeS6[fQQ3|Q1[!tb$!s]'xfr!s]%\!uQ'f1Q6\O3S6]eQ6]!sV&2SfR!yA&^!sO/^O3S6_eQ6_g00OCS6`!sN&!u2%fRO2Q4?!u?&2SfT!sk&a!%kz0Q47Q4;Q4>Q4AQ6`fV!sM&b!sm&VO2S6c!sp0X!sI&d!sp1S6eQ6[fW!sD$g00RFS6f!wz&3|!$G0$6gO1S6h!u<&X!x:$jQ3|Q6d!%HG$!t&'iO!#8n,02ES6j!sB$Q1[Q3gQ3iO2S6kQ4:eS6l!|N+2HQ6i!wn&i!wn+Ug00UKS6mf!x&%S6neQ6nQ6[!s7+oQ!tc+Z!tc,2SfZ!sG&p!tm%!s5'q!tm,S6rQ6j!s@$Q6lO3S6s!t\-q!t\&q!t\&S6tQ1UQ6mf[!sq&ueS6vQ6uQ!$\x%!$\h&!$[r&Q!$[f+YPS6w!$OkT53Q4sQ4u!$TP&6S6xQ5AQ5!$G4$X!$My$!$Mp$Q6gQ1Q!uP'yf!%ng$dQ6heS6zi2t2H4!s9$ti2u2H!$HB$ui2v2H!#[A$v!$H<,6!#[S&21!$H#%fi2w!$H|$!sl%wi2x!s6%5!s6$xi2y6heq_p!$H'$yi2z5heq_!s}%z!#?j'Q!wl0Q!xZ'2[!s2+O3S6{Q!}2:yfs!wT%|!|a+2Q6|O3S6}eQ6}!}2,S!wm&~!sO/~O3S70eQ70Q6`!sI&!|>&SO2S71!|>0U!si%72!}0=g00P4S73!|L&S74!su&WO2S75!su-!zr'!}2276Q6`!|L'77!sd&XO2S78!sd,6p!s]39Q6oQ6rQ6sQ6tQ!zG%6[!z['7:!{~,\!w80\!sG&;!w;%!s5'<!{~-7=Q6j!s@$!{~%7!$on'HQ7<O2S7?Q3{Q7<!|%'7@!|%&]!st&AeS7BQ7AQ6z!z2%!z+%!y~G!yt%!yj'{!yz%!sN%{!yp%!yg+6{Q6j!x3$!y<3zft!tg%C!xk+3Q7CO3S7DeQ7D!sV&6a!sE-6aO3S7EeQ7EQ73!#6t%!wU&T!#79/[!#6j%!y+26`!yG&!s[&UO2S7F!yg0!y;'G!#7q=73!#53&7H!sp&YO2S7I!tP0!xV'J!y-3KQ6`!#5D&7L!sg&ZO2S7M!sg,7;!s]3NQ7:Q7=Q7>Q7@Q!x'&[!x?&!yb,^!yb0^!u}&Q2[!s2&S7O!y_,Q6j!s=$Q!#8707OO2S7P!yY$O!sh'!yV%_!sk&QeQ7Q!#6VB!$bUBQ!$ac/7R!#68;4:!#6+&S7SQ4:eS7T!s6$!zuG!zo0!ze%i2|!zu%!sH%|i2}!s6%8!s6$}!s+$!{,,!v7+2[!#4c&7U!#9t$7U!|q+V!{R;{fu!sH%W!{3+4Q7WO3S7XeQ7X!sV&72!sE/2O3S7YeQ7YQ73!zu'!zk0!#>N&!{K3bQ6e!zn3!z,%Q!yx%7?!{|3[!{|/[O2S7Z!{|0!#3<&[!t:3!#4M&!z>,]!z>,7[!z7%!sd'\!z71]!z76\!vt&\!z41!zy']eQ7]Q6!{2,^!tG,_!{_0!zf'!%bS%!s5'`!#6C-aQ6j!s@$!#6C%b!tW-`!tW&`!xM+c!tZ&!s8%S7deS7eQ7dQ!zIa!z?%!z587Vg00b0S7f!#5a$!yk$!ub$U!ub+f0!uW%!zE'!#eX'2f4fF!#xq'T!sW,4O2S7gQ2[!#6?%!#M:$!zp1}fw!uk%h!zQ+6Q7hO3S7ieQ7i!zp'G!sE/GO3S7jeQ7jQ74Q76Q77Q79!zH3\!z%/\O2S7k!zR$P!zR3]!sO/]O2S7l!#5u,_!zH27^Q7aQ7bQ7cQ!w]%6[!wq+m!y<,a!y<0a!sG&n!vc%!s5'o!y</pQ6j!s@$!y<&q!y<-o!y<&o!y<+r!y<&b!sq&seS7tQ7s!$iF5!s%5!$|w2!#N@$!%Fr03RO1S7uO1S7vO1S7wO1S7xO1O2!s\07x!s7,!$}f'N!s+$QQ4ZO3S7y!s='H!sF1O!s+$PQ!&<^3!s%~!s%f9!&=j$!s$OS7z!sKE!s$CS7{!wD%WO3g00\AS7|!#QV$\jS7}Q!$ww$!sK%S7~!%%~$80O!%%H-4LO2S81!xo97wO2S82!x34!sC%vO2S8!sj$!sE$!tJ$Q7~!%'C&QO2S84!sE+4R!s/'Z!s/'TQ!t[85!t[&!s/,1!s/4!sJ8!%'{@Q!%'v,!%'N/8O2S86f4!%'N+f2!sG0:O2S87f6!sG,O4f1!sp69O2S88f5!sp-3!sG0;O2f7!%+^,89O4O4!#@C+!$|HnQ!$|C'2>Q4|!xs$8:!#A%&8!$zVA8:!#AY/!$|;E!s=96x!s_,!%%tE?O2S8<Q4sg00Z4S8=!{6%M>S8>Q!#RT%{O3Q8:O!ti+8!%$$xQ!%#{-!v^'?!v^+@!%&~:=O6S8A!vO~!vO&yQ4sQ!v?$Q!v:,!%,D'5!t~%BO3Q8?!vJOf!vJ\!%0d&S8C!t4D!suE!#Hl+8D!v0J!s^$8B!s^+EO8!ug~Q8<!t8+F!t4C!u:Q!%'1+8G!u:H!%++A4s!v5,!|;~!|;%6O2S8H!u7+I!#3nAH!#3nR!st@!{u$4}!}o,!&;%'O2S8JO3S8K!|F-H!|I&4rQ5!#8}$!vC~y!yK$K!t1'!u?AK!yx0!v5b!xq%!yl+!zIJrQ4s!%3++O8S8L!%2Q&!s$/!#SA:pB012[!s+$\!s+$]!s+$^!s+$_i2~4__x!%&`$~i304__x7pB0130i314__x8!s4$1i324__x9!s4$2i335__x10!s5$3i34!s5$1!s5$!%1A$`!#FpG!#Gq&!#=t$MQ3{f:!#Oa&6y!#I&%8Q1wQ7gf!#^@,Q1IQ45f=!sM/7!#LR+<O2f=!sT/!t2$7O2S8N!#Jc'f>O2S8O!#Je/4!#aF+!#?-$!#K]0!t7&f>!#Qk$8OQ3{f>!u#'!sD$Q1wf<!$jf$wf?Q1jf8!#J%$8!#t<,f<Q1wf=!tP%R!#LT$8R!$?&$!t3&;f<O3S8SQ8S!tQ/!s+\!%39B~pB113!sP$31!s+$2!s+$3!s+$4!sJ$`f0Q3{Q2[fe!uJ&!#_j%2[fd!s8&UQ8TQ2S!sH&fEfdQ6Hp+01MfKO2fLfeQ2S!sT&fDfQf2f3f5f6f7f;f=fFfGfHfVOG!z}$d!v'&PfCO3!#b]$!#Smq!t/&Bf5O3Q7fQ!$Lb/!x1%!u5%@!#~w$Q1wf8!#|A'!#yP&YQ8QO2!%ch$Jf9Q1ifX!s9$!#Z<%12s!#~<&!s~'>Q6Hf~!$Rj$Q1wf7Q!#zM&!#T9/!tI%yO2O2S8V!y4+8Q8VO3S8WeQ8W!#jp+!#bu%8X!sO/XO3S8YeQ8YQ7HQ7KQ7LQ7N!#TF2^!#Su-^O2S8!#[I-!#SR&!#e#4_!s^/_O2S8[!#TU,n!#TU2mQ7pQ7qQ7rQ7tQ7sQ6[!#S2%!#TR+c!#TR/c!|m'2[!s2&S8!#\81c!#\848\O2S8]Q3{Q8!#\;1!zh'^eQ8^!#4B5!#NC2TQ4JO3S8_!#M0%`!sH4!#NQ'TO3Q4!w6$a!sS&b!#M#+S8c!#Lv:`f2Q4c!#L>-!#Kc$f3!#Ky%6O2S8d!#KmG!#=0D8JQ8<O3S8e!#<s+4{!#F>&7Q53O3S8f!#<v~!%F|%8e!#<vHe!#FY/!t`/!tIV50!tO&8fO3!#Co/!u%B{Q56!sd'yQ!v?-O7!#<q\!#<i$Q!#;a5!#30&!%DO$8gQ1wf2!&8J$3!#`F'I!$:H%w!%Dj%8h!#9D%h!&m'$!#4R+!sa$!%El$S8iO2!%Eg'Q1if5Q8iO!&mK3!#9,Ff0!#5w%OfMO2fNfffGfFfgf?fJO!#jm$d!tS,fQ1jfE!tS&jO2fF!tS%FQ1ifeQ8jO!%Cq,!#89q!w0$sfCf0f9O!sd%7i352D2pB2135i362B!s2%6i372B1!s2$7!sD'82D!s8%8i392!#|4$39i3:1!tk$3:!u],O!$30%O!$30,8kO2Q6!$^1%6ZQ1ifNQ8k!ug&i3;2H!ua$3;!sn,N!sn&N!sn/lO2Q6Y!sn&YQ1ifMQ8l!vW+0!#9c&!$>o$!&nu$mi3<2t!s>$3<i3=1c!s1$=!$=r$i3>1l!$VB'1!$n4$D13>fNfDf6f1O4!th$>!t+-r!%GP,0!$p}$2!$D8%p!we,i!s+$o!s8%fN!%H|,N!%I05!s0-!s@$!$]<$o!{q$^Q5z!$5U/bQ5|O!$^54w!$^5-y!$^57o!$zC%1!$mP$!%R_$!tw-E!s+$l!s+'!s^+ni3?3hi!#Fd$?i3@3lo!s3%@!%JUNcQ1DfNfPO!$YD0L!$YD3L!$[?&!%J~,bQ3n!ul53t!ul/b!ul8n!$Hb&1!$pd&!up/n!s+$4!sV-m!vD47!sR&m!vD%fD!x1-D!%NG@!s@%!t+-!$@\$p!vVO!$m+,:O!$m+8<f>!vt2:!vt4:O!$ogO!wB-=Q1Cf;!%2L=@fBf1O3S8m!%2L=CfEf3O3S8n!%2Lm!t@=8n!%2Lm8m!%2LD!tYA!%2Lk!t5AN!t5~!t5-!%2Lk8m!%2LD8m!%2LD!t}A!%2L~fAfC!%2L~!%2L`!v6A!%2LY@fB!%Mp~!%Mp6!u>At!#3U~!#3U+u!#3Un!%2IK8m!%2ID8m!%2Ip!u~@!%2Ir!t;A!%2In8m!%2IG8m!%2Iq5P!%2>aP!%2>~!%2>_!$z|$1=f>!#A'$!$\u$!'7y,F!&>>$!'7y,fBfD!'7o'!#O0%!&>H,G!'=+%8o!#O8%of!#N_8!s+%1!s+$RQ1!&ib$!tQ7G!tS%!tQ+8n!tI:H!tI'p!tI&p!tIK@!tI:H!tK%!tI+5O!tI:I!tI'q!tI&q!tIJ!#C'/0!#C'=EfG!#C'$r!#C'=HfJ!#C'$s!#C'n!t@<8s!#C'nr!#C'E!tY@!#C'l!t5@N!t5~!t5-!#C'lr!#C'Er!#C'E!t}@!#C'~fFfH!#C'~!#C'a!v6@!#C'YEfG!#C'~!#C'7!u>@t!#3U~!#3U+u!#3Un!#C'Lr!#C'Er!#C'q!u~?!#C's!t;@!#C'or!#C'Hr!%NNtFfHf0O3S8t!#C6`8t!#C6~!#C6`!%=/8G!&f`$S8u!#?e%u!#}'$pB1127f?!xe$!#?O$rQ!%IC@!w$$>!s+$^Q3g!s5&3gf2!&U0AQ5B!s%$`n!vT'!&Ss%Q1vf2g02\TS8vO2!sH%!sA%20000f2g00fWS8w!sM$]iS8x!&eg3!wQ$!%&w3!%5Y4q!'S5$!s,$O4O2Q!%K--!s>&!%K3@!uw<3!uw_3Q!ur93Q8wf3Q!uh`2!uh%2!uh'!%LS,!s>&!%LX+Q1qf3O1fCO!%,B'qf4!%;I+!s6$5O1!%Ld4g00d\S8yQ1:f6!z+%z!z+&z!%Lj5!ss+4!t<35!t<&!#mD$qf6O1Q!sq-0O2S8{O!%M,&!$U\$2[f5!#q5%|!sc+f0!s^%!sT+D!sT/!#n4$}!t9,2[!${h&8~!%=i$!sh$~!u1%!se$!$#C17!#}x$!$0K,Q2[!$x6%S90O2S91!$#?0[!$/]%!#~T+9!#~T/!$xr&Q90!#~J09!#~J-91Q3{Q90!#~?0!$3$$S92eQ92Q1>!$be4_Q1>f1O2S93!#|^+!#{+[4r!$<6&94Q94O7!#xx@!w]-!x2$95Q95!#41%[!'?0$!$k^$S96!#j~%d!w`,;!sA&7Q97O2S98Q98!#vO&!#v=A!sk&8|Q8}!y\&}Q8!vX$e!#5y%!zt%5O2O2g01K8S99f5!%BB$!zN$g02_?!s8%!#m5N!uf&A!t40!#70$9:!tY%9:f@!tX&!sR01LfHg02`WS9;!&s6&S9<!s[&<!s[&!tI%!z[%!#mj$<!#sN,V!#p`/CQ1S!#3%$S9=Q1U!#5P'QQ!'g7'!%M#%g02alS9>fI!#Q\$S9!%6y%9?!%M+$!#q@'!uY39>fH!uX'@!sZ&@!uX@c=S9A!uX,B!s[&B!uX5G!uX%sQ1=!#Rw,!#Ri5GfIf1O3S9C!#Ri=JfLf3O3S9D!#Rim!t@=9D!#Rim9C!#RiD!tYA!#Rik!t5AN!t5~!t5-!#Rik9C!#RiD9C!#RiD!t}A!#Ri~fHfJ!#Ri~!#Ri`!v6A!#RiYGfI!#Ri~01Q5e!%6r'Lf2O2S9EO1S9!&Qa%Q!%6u'9EO2S9G!$it$9G!#=5%S9H!sc&M!sc%IO1S9J!sc4IO2S9K!sc&K!sc+LQ1s!#5C/!x^1KfMf5O3S9M!#5C=NfPf7O3S9!%vu3!$#d$vQ1x!#?~$!'nt&Q1{Q3|!'no=!sT%i!s_'O!'1vK!'LL09O!#5kk!uw<!ul;}Q!'mu'!'ml:!u\%wQ20!u\aP!u\~!s1%Q24f7O!'L|,2!#Dz$Q!'lq5S9Q!t55B!w<u!#9]m!t5@N!t5~!t5-!#9]l!x3C!'g<M!t9dX!xy~!xy-!#;;q4!s7-DfLfNf6O3S9R!~H8!'f%,Q2[!$Ct&9S!&m%,9T!'dK+9T!s9%UO!'ew+9UO2S9VQ2Sf0!s3&W!#N:$gQ9VQ!s3'!#3J02[!s`&Q2[!s]&!#3H$!td'!'ew$3|Q9SO2S9X!tR-XO1S9YO2S9ZO2Q1vQ9YQ!'eoB9Z!sF%!'eo'!s7%!#4dB1!'B:99[Q!#?%~!#?%Y!y|@!#?%YKfMf4!#?%~Q!%Ti0!#M{%dRS9\f1Q1LfPf6O2S9]!s2%5O2S9^O3O2S9_!#M$%_!%To$!#`A%5!#>Q&!u<-JfLf4O3S9`!#>I=MfO!|9%aQ!#<jc5n!$[d&Q2[Q1w!#O@+O!u9%bO2S9c!s=/4O2S9dO2S9eO2!#<M%!#Un&I!#Yl'!ua'012DS9f!xc$!%{e,9Rf0O3S9g!uP'!$#a&NfPf8!%zj$S9h!vA2f1!v5>RfTf;O3S9i!v5e6<!xZ+M!v73Tf:O2S9jO2S9k!s=/9O2S9lO2S9m!v7&S9n!xi&nfL!#D:$!+?B$7i3A3He!$bm$A!%|58DfPfRf:O3S9pQ1pO3S9q!sB'!u{-1!u{0SfUf<O3S9r!u{Q!%]D0NfMO!xU$s!u}+O!u}3Vf<O2S9tO2S9u!s=/;O2S9vO2S9w!u}+!%qE%9xfN!{h,!us&!%}%1!u:%=O3S9yQ3JO3S9z!|86TfV!sK%{!#G6;w!+3[%9|!zd&!#DM2f5!#_1$}Q9|!#7|,!#G^$9}!#7N6Q9}!#G^'!s~&!#E$Y!wc8!wO3QfPO4S9~O2S:0O3Q1DfUfWf>O3S:1!|_01DfVfXf?O3S:2!|L$:!&+}1DfXfZfA!|j&:4!|jD!vg-9!vg$:5!vg;:!vg$:6Q:5!vg4:6!vg8:6!vg+!s~&!vg~fVfU!{8$:7!{8+W!{83^fDO2S:8O2S:9!s=/CO2S::O2S:;!{8':!#`V%:<fV!~7$:=!~7'B3He!$mx$B!~7;Zf\fCO3S:>!~7%:?!~79!wH-:!wH%@!wH;;!wH%AQ:@!wH5A!wH9A!uB&B!s4$@!wKa!w61XfW!w6%C!w6+Y!w63`fFO2S:!w;$E!s=/EO2S:!sB$G!w6+H!w6&HfX!#3H1B!#3H4]f_fFO3S:I!#3H$:J!sB'!vp'!ur&!vg6<f!x=$KQ:A!vg5K!vg9!#UA$Q:B!v\F!vH3[fZ!vH%LO3fPfIf=f<fZf;O5S:M!vY&=!v<,cfIO2S:NO2S:O!v2&Of<!zB%P!sg$4f3f[f2O5S:Q!sg&!+OM,dfI!sS%!$wD%:R!+OM$S:S!z%&>!'b>$!v=$!&+Z-!sC$?f5!sC&!&+V1!sD$Af7O2S:T!sG-!w>,!&+K5wfCf9O2S:UQ1wfBf!}2$V!v-%W!wA1UO2S:X!wD7U!#3O+!%go%:Y!wOVbfa!tG%Z!zq+c!zq3jfPO2S:[O2S:\!s=/OO2S:]O2S:^!zq+!#C}%:_fb!zq,i3C2C!#>6$C!&,W+!v[$@f6!sb+`!&,]=:VQ:T!ty%a!u;3af`!s@%b!&,GECf9!s0&:fD!&%hD!sL%!&%gi2Q:WQ:Z!#}P,:Vfa!&+1EEf!#R]$>f<fF!u'F!sL$!u'l!{#5Df:O2S:cQ:U!z3%!wW1cfb!wW%d!#}I,:cfc!#}E+wfEf;O2S:efdO3S:f!#|7&wfFf<O2S:g!s5$!sa%gfeO3S:h!za&1!za3nfTO2S:iO2S:j!s=/SO2S:kO2S:l!y}+m!za&mffO2S:n!#}x1!tY+!tP&IQ1JQ1wf!%,8$:oQ!sg-!&Ko-!#Jo$!td/m!tM%pO2S:q!s=/RO2S:rO2S:sO2S:t!t6,:o!#}Y+1wfGf=O2S:uO!#}b8!wV&!s%-!$zj2Z!${4$:v!$z_$:w!${V6XO3S:x!sH&y!${%,:zO3S:{!${+<8dO4S:|f1Q4!s0$}!%G]v!'@y%yO4S:~!#}P$;0!%7~GJ!#~$&;1O7S;2!${A|!%>\+;3!$ynF!'Dk+;4O7S;5!${J_!$~3%rQ57O3S;6!us$!$~G&4yO3S;7!${[G;7!%;V/!${P$S;!${S_S;9Q!zg5!~#&f3O2S;:Q1Jf3f5O2S;;O2S;<Q;<!}0,2!sL%=Q8g!}0%!$|+$6f7O2S;>O!${-US;?f0f?!#W{&Q1LfpfUO2S;@O2S;!#~',pfVO2S;BO2S;Cf@fJf;f<!${Q&!$'<-Q2[Q:tQ3|O2g018VS;D!s6%!}i/!'Eh;!}M6!%Z,'XO3S;E!%T:&;F!sS4RQ!'Y@+;G!%S{-S;H!}t3bf!$/y&!vt$IO4S;J!}nZ58!%N0:6O6S;KO7S;L!%F\}rO4S;M!|W&NQ4nO7S;O!t?[xQ;0O7S;P!sg[zQ;3O7S;Q!sgBg02e:S;R!sB6!uk5g02e^S;S!}Y-!%Hk,g00ZWS;T!sq5;SO5S;UO6!#3a_!w/%;6!#4]'V!#3HA6!%JZ1!%Eka`!s+$!'fC$b!s+$!'O<=!#z8%f1O2S;Wf4O2S;XQ1IQ;Wf6O2S;Y!'O'$!#3k$ZQ1If:!s3&!#Ig,;!%CI$!#Ec%!#{4&8hO2S;\Q3{Q8h!#PD$!#3|2!s+5!#46<!'NR:fJQ;C!#>@$@Q;AO2S;]Q3{Q;C!tc%3{Q;!#Qy%;^f?fIQ;AQ;CfRfSf;f<f8O=!#4I4O3O6fe!$7[,e!$}vJ3!&D5$^Q:`!%'5/!#Kk-V!#P-4:YQ1iQ!#M%%!#K]7Q:bO3Q:X!#N+0!sw%c!#M~3!s>%g!&SBHQ:u!v?&_!s4$g!s4&!#JC$;a!tZ5!#F=1ffe!sQ%!+#T+g!#C|$:nO2S;c!#LD&D2C!#XC$D!#LD+!ty%eO2S;d!#L>=;`!tj$e!v@-!tS1efd!tS%e!#LCD!sY&Gf!$ez%f>fH!#JDE!sL$!#JDRS;fQ5}Q3|O1S;g!uD'gQ:o!&PME!sN&!#K`c!+|Z&;aQ;b!#Me,;`fe!#MeD!uu&I!$Og%>f@fJ!vMF!sL$!vMUhQ!vE/1wfJf@O2S;i!vNI;i!vNn!|:6!%t[$S;jQ;_!zF7gff!zF%k!#O2,;jfg!#O2+iQ1wfIf?O2S;l!su$fhO3S;m!&S}'Q;!&={$S;n!s7$!sk%nfi!|o+!#O93rfXO2S;oO2S;p!s=/WO2S;qO2S;r!#O9&;s!#DF$;sfjO!$N02!tU+!tJ&!#E+$!u&$LfBO2S;!#C;$S;uQ!so-!#OA5i!to0qfWO2O2S;v!s:/!#dG$;wO2S;!$3b&!tC';u!#OC,!tO$KfAO2S;!$3]$!#OKK!#NP,!#N0D!#LdD!#KCa!%G%$;6Q53!%Gg$!s7&!%JX%;z!#K@Hz!sa,8K!%a0$!%Gu}!#K$/iQ;=!wq&iQ8!#8}&{!xy&{!sG$>!wi-!#K1Pf0fCfM!y:,tfYO2S;!t2$}!s=/ZO2S;~O2S<0fDfNf?f@!#K-:!yq&g02f>Q;x!#K$M;G!s/'F!#U?,<!s'$2!#U?8!%Q3%2Q4`!%QJ,;I!%wD-S<3O4S<!%v5Z;KQ5:O7S<5!#HIZn!#TTD!&8l-<6O7S<!%R&w8JQ!'r$/<8Q4xO7S<9!#Lww}!$W:0<:Q4z!%TSD!#KBIQ!#K='53!#Up/Q!#Jwc!sw%!#Jw'!#JtF!#Wy$53!~|5!#K#~!#K#/f4Q3{!%Sy%S<;O2S<<!'s7$!s3%=!#:m%5f3O2S<!&$W$<?Q1IQ<>f:O2!#DU/;>!#K,03|Q8h!#I[$8hQ1wQ3|!#3}:!#K2fQ<0!''O$JQ;}fCO2S<@!#L\%<0O2S<A!s4&;}O2S<BfDfNQ;}Q<0fVfWf?f@!#K592O6fi!#K%,i!#K5KD!v>&;d!%OD1;eO3S<C!$Zw+!$Zk$!#D+$S<D!$Zn%;c!$ZB+!s}/n0!%OJ83D!sR$E!sR-C!sR44!sR&!yq%Ei3E4IHe!s:%Ei3F4IHe!%UV$F!sn-B!s2$?!s+$>!%LHNDfWfYf@O3S<EQ1bO3S<F!v#,!#B}1Uf!#o|$<GO3S<H!v>3:7!v>%I!v>&:=!v>8B!#D`&!%Ot63B!sV$4!sV-A!s2$!s+%!%RLO!$7/$7O!%Q}$S<!#zB'bQ5wO3S<K!u836<!u8%L!u8&9o!u88A!u8@A!u8%!#<\%9\g02g^S<MQ9bQ9dO3O2g02hJ!s5&2!zk'!tk'!$<Y'!$9X;9aQ!$L[c!$9M1iQ9cQ!$8}+!$8]-!$8P'!$8;M9i!tpe!$803iQ9kQ!$7`+<!&mp%<N!$7`%<O!#S1$p!$7Y6!$7@B9r!u$P!$6v3iQ9uQ!$6N+<!&m%%<P!$6N=!$654!$6&:{f0f5O2S<Q!#Ml4f5f0O2S<RQ1i!+ny%<S!}]%T!sf'v!s?'U!#v^4Q<!&gG&wQ<!&P1$O!$2Fn:0O3Q!$5b'!$5J'!$55K{f0f:O2S<V!ur6!$1'$<WQ1if9!uY%X!ur%Y!ur,!s?&Z!ur7W!ur,X!urv!$4{2iQ:9Q!$4S+<[!y=&[!#O2%<\!y@-!$4L2!$43@{f0f;O2S<]!vF6;!vF%^!vR%!v,$_!vF%`!vF,!s?&a!vF7^!vF,_!vF`!$3v3iQ:EQ!$3N+<b!v1&b!$3N=!$352{f1f<O2S<c!ur6<!uM%d!u~%!w+$!#_Y$<f!ur,!s?&g!ur7d!ur,e!urKQ:LO3Q:MQ:PQ:QQ:SQ1{f4f?O2S<h!#bf1f5f@O2S<i!#bg2f7fBO2S<j!'7+GC!#D-$kQ1ifBf9O2S<l!u^%m!u^,!s?&n!u^7k!u^,l!u^M!$1C2iQ:\Q!$0s+<!%Jb%<o!$0s-p!$0m1{f6fAO2S<p!'7D@Bf7O2S<qQ1ifA!uf%r!tt$:bO3S<s!$0`DQ5}f:O!'3j+f;O1!$0jF!sQ-!$-jk<m!$0o%S<t!ui$>Q<lfaO3S<u!$0uD!u@8F!u@M!$1+~ifD!z#%v!zX%:!yc&!$0s$S<w!ue'vfcO3S<x!s6&1ifEf:O2fdO3S<y!'5a+F!#52$z!s5$!sQ'Ff=O2S<{feO3S<|!#`l/iQ:jQ!$0W+<!%#}%<}ffO2S<~!#`G1!tM-<O2S=0!tP$=1!tP&<{!sE$!#Za%fH!tG$=2Q!s}-!#`R7:qQ:sO2S=3!sf,=2!#`$-fGf>O2S=4O!$0EP!&+:5Z!#}T$=5!#}3$=6!#}3/=7!#`WM!#W2\!&%a'Q5;O7S=8!#aH~!#aH'!$,e&=9!#`h+!$,e&=:!#UMG=:!sa-}Q8JO3S=;!#aNkS=<!x:61IQ<>!$,g$!%&{$==!#ab-!$,d%=!zX$!&&k$=!%+U%=?Q1i!$,m%=@!#abVS=Af0f@!#w|'?!$,E@=!$fQ$Q;D!s1%!#a>G!#`u,!$'~D!$'DD!#_'\xQ5?!&He~!#^S+=B!#^Sx!$72%yO4S=C!#^V+S=D!$&Re=9!u5+E!|5B9!$&R~!$&R@;XQ<=!+R9%Jf3f4O2S=FO!+Q_+!|;$G!#^9/!|1%!$&>11i!&3z%=H!#^@$=!+k'$!#^8x;CfIO2Q;]!#]x&CO2Q;^fJf?!$&/~!$&/,<p!$&/5v!#Ax%=I!#D;6q!#D;+r!#D;<!$&8$<n!#FP0v!#>0$f0O3S=J!#FP,v!#<M$!$Q-F!#;a$<!$RF'wQ<{!#=a$=!'Md$=L!t\5!$%{/<}O2Q<~O2S=M!#EL,!$%u,vfDf;O2S=N!#EL>wQ<z!tS+=!%$3,!$%dNQ5}f>!#C3-?O1!$%nF!sQ-!#C3RQ3!%H5$>!s/$ifHf?O2S=O!tCF3|Q=O!#~Im=L!$%q0=K!$%qN!vZ8J!vZMJ!vZeJ!vZ%P!vZJP!$%}}wQ=!#FR%=Q!s4$4!zP-!$%n-=Q!$%n-!|_$I!#EB$!#[7$fhO!%O8'wQ=!'E5'!sX0JfAO2S=!'+i%=T!$%|3iQ;pQ;rO2S=!':0%=!'H/%=V!$%W5!t\1@!$]@&!tY,=T!sG$!#A7$!sM$LfA!#I<&=WQ!t+-!$R/8iQ;vQ;wO2S=X!uI,!#HH$W!$Qg-Q1ifKfB!t&&!#HMK!#GnO!#F}~!#HC$=Q!#='%!$%G%!s7&:!$%G$=Y!#FzHY!sa-;!$%G~!va%!#Fc-wQ=>!#6]+?!xW&!&EC%=Z!s<$@!wi-1!$%GRDfM!#sO%C!$$w@!yF&g02ifQ=X!#F_G!$Ky,!$#wD!$#XD!$J-D!#}p\z!$$DD!$UB-=[!#FCv}Q59!$X:,=\!#FC%]!{l_g02kGQ1>Q53O2!#FM/!#FJF!'L1+!#FJ~!#FJ2<<Q;YQ<?Q!$ID,!#F&4;gQ!#Ey,2H!#EyyfNQ<0O2Q<@Q3{Q<!#@r$Q<B!|J-!#|s~Q1^Q=N!#Ey$<CQ!#|O'=M!#|O~!#|O$!s2$!s+%!#|?`<FQ<HQ!#{C'<\!#{C~!#{C=<JQ<KQ!#za'<O!#zahkjS=^!#za/lV!#zaW>Q!%@g$6O1Q!%Fbc!#ze1jQ9c!,mt'Q9e!%<|%S=_!#zxe!u/';!u/g!#z|3jQ9k!u1-m!u1+`!#A3'!+1$%=a!#{7%=b!#LE,!#{7M!u?'<!u?R!#{;3jQ9u!u&-w!u&+c!u&+!,Or%=d!#{NJ!tk'=!%M>/!%jV$!#G23jf3Q28O2Q2:!#QU4000!uR8!#z0$24!#Jr$;!#8k$1[!s1'f0O2S=!'i@$!sC&24f?!+<E$S=f!tt'!sE0A!sE'g!uA2f!,uR07!-3%$=h!uF;8!uF%=h!uFO!#y\2jQ:9!w^,:;!w^+i!w^+j!w^&j!#yo%=k!wa%i3G2Hs!wg$Gf1!u_5BO!#TZ$>f0O2O3S=l!ug'!u\15Q27f1O2S=mO2S=n!uf==mO2Q=n!uf:!sW0fWf!%#a$=oO3fLfEf9f8fVf7O5S=p!uy&!%27,_fEO2S=qO2S=r!ug&rf8!ug%sg02n2f`fE!'mK%=t!sh$@Q!#3S$:G!vU$!&@u$IQ!,/A&2eO2S=!'R4$=v!sX0!tF+afFO2S=wO2S=x!sl%4O3S=y!#\p'!#]Q$zQ3{f4!wd+{!u8&[!x3&!sv+bfHO2S=!x#$}!xG,!sF-GO2S=~O2S>0!su'>1!x['>2!ur%>2fZO!'v:%!u&4c!'t&%!t|$6O3S>!um$8NQ3{f7!s{+4!&y`%8!wX$!t}$_!t}3ffLO2S>5O2S>6!{6%!tV%7!tV&7f^O!#N,+!yJ%>!yJ&8O2S>!sY'!#\E1Q1jf?!sN&9O2S>9!#PN&!%-h3jfA!sO&;O2S>:O2S>;!sR-!#\k?jfC!sc&<O2S><O2Q1jfBQ>!s5$!,YB$>!,w{4!#{R4jQ:\!sp&=O2S>?!v%+!%q/%>@!#{\$S>A!#5q,!%,N0jf@!sj&!u<$!#Qg&S>C!#]L>!t~$:O2Q>;!#{g'!#{dE2H!sg&!t@%>O2S>DQ2H!+3<$oVS>E!+2~%>FO1S>GQ4PQ!s1%H!#Xe?!sl%>HQ>G!#Xe_!#yh&>>!%,s0>=!%,sH!uX3?O2S>I!tj$GQ!u:CI!u:q!wz5DQ>!t_$J!zC%>?!#{~/!ua'J!%,s-jfEQ>D!#{y$!#Zm&jfFQ>IO!#Zl-jfF!uh&@O2S>KO2S>Lfe!#Zl1jQ:j!sM&AO2S>MO2S>N!z-&!%:+%>OffO!#Zv9!t[$I!t[0>L!s@$!#UC$jfHQ>MO2Q!ss-!#Ze-46!tp$Q73Q:s!#6j$>P!#61$Q:sO2Q49!s4&!#4j-ofTO2S>QO2S>R!#4Y%!#M&-S>S!t$&!uK$TQ!,Yy&fBO2S>UQ!,Z<%!un$CO2S>V!sg3W!,YG%4=Q27fD!,Yn+!u/$WS>X!,Yh/!sq%DO2S>Y!sq-!sP$Z!'{c0[Q;r!u`&[Q!'zy'2e!,\i$1S>\!v{'!ue'sfXO2S>]O2S>!'ij&2eQ2SQ>^!%\n&2[!s3'S>_!'Zr,>`Q6j!sA%Q6k!uo'eO2eS>aO3S>!'a@,>_!#Q0$>_!#8M'!'a@%Q;}!t&&deS>eQ>d!'j-g2!#Um&>f!'j-<8!'y4'48eS>g!s3$!&,5/S>!s5%!#QS%S>!&wq$!&|R/Q>PQ>SQ>TQ>WQ>XQ!w\2>[Q>`Q>bQ>cQ!uV$!#Tm%!u\3!&0s-!#Z+O;N!%#s:3O6!#Yo,;N!#W2G`S>j!#V`&!#?I&0O2S>kf1O2Q;W!#Us3`S>lf0Q3{fI!#>2$IfAO!'|g$d!sg&HO2S>m!&16AS>n!v|5O4!yp&!#3n$o!#Na%>N!~i0I!|5&!};$pO!$/=-jfHQ>pO!#el-73Q:l!z4&q!~q'l!~q2;A!sH&rO2S>s!}z1t!~c&!t>$u!~c,!~P$v!u$'Y!~Y3w!~Y0E!~Y5x!~Y6EO2S>y!~Y3z!~Y3!}Z+{Q!~F+;}!~20!|y&!~2%!}-+|!~2/}Q6j!sA%Q!}{%~!}{-|O2S?0!}~$|!}~'?1!}~&!#3Z'u!#DI$S?!#D0$S?3eS?4Q?3!$\H6!s%$!$3D1!'_d'!'a9%1FLS?5!s1%G5!sZ$4g01GV!sb$OQ1!,ZK,Q14!s9'HO2O4S?6O3O2S?7Q4WO!'`p284Q4R!s:6IO3S?8!tW2Q4R!s@&9!'`t/!u5984Q4H!t%+!ss9HO3O3S?:!sq-!$5|+!%4-7!s1%cf3!%?%$?;O!$hIDf!#d3S!'W]&!#6C'?<!#f=C!%0X54jO5S?!,Z~+8DO8O8S?>!#hEC!s=9>f!s_C!'Wc-!#8sE!$hz'??!th%@!t/C??!#jQY8F!$j+$?A!#k:Z!wvE!#k7+?!$2W$S?C!t<Z!%Bl<!$2O%S?D!'?#a!'WT+7O3S?EQ56!s:'{!s:&F!#kAG?F!sa-y!sa$!#kL,S?G!#kQa!#t'%!#;c$!s+$a!#4x<<Q4@!#6J%?HQ48!#RT$!#TU&?!,\}/!s?&3O2S?!&2>+f8O2S?Kf9O2S?LQ1IQ?Kf;O2S?!%[$&5f7O2S?NQ1Jf!#RD$?OO!'@2'j!$<x%?PQ1jf8!s2%Q!#GI$?QQ1jf9!,^{$O!#lmD!#=~0!'RS?!#m#&!'R;$!#8['wf\!#8[$!+Ci%?SQ3{fJ!#8h%TfJQ?RfP!sV/]!sV%U!#;D%JO2S?VfQf4f7f9fBfYfGO>!#?C&!ui'P!sT&IO2S?WO2!#VC/vf\O2S?XO2S?YQ?WO2S?!#xc%?ZQ1jfO!s;$O2!&J@I!#@,-Q>OQ;DQ>NQ3|Q>qQ>tQ>uQ>wQ>xQ!#=:1>{Q>}Q>~Q?1Q!#;V,!,e:6!#9G7!#:E4ZO3!s'$O3!sJ-IO3S?[!#::?!'vN'13!s%~!s%~!s%'!-xO1!s%~!s%hB!'{J@!s$yS?\!sKE!s$~!s$%2S?]!z<&?7!#A0'^!{H4T!'|r2!zi'!u<$2!sP-W!si%_!#B@&[!s^0!t<+!'}w%uO2!|%$!'}y4!|],T!sx%`!si384!t<+aO!'||-!#C9B_Q1>f2O2S?!#CC,`f3Q4cO4S?c!#CCD!#Ab[!#C8D!#Bw,58!#A5$d!sZD!#AW~!%Q=$?e!sgZ?B!#B@%f!#A&ZNQ<6O7S?g!sgC!%Q_C!$-LT?F!$L:/Q!%Q7i?E!#AyHE!$M`1S?h!#Al+!#Ate!$-M0!#;>:?H!#R]%=z!#A^/!#A}-5O2S?i!sE0?IQ?LQ!#AU&Q2Hf6O2S?jQ3{!&ey%O2S?kQ1If>!#Aj$9O2S?lO2!#j9/:!s=%m!#mE$!$Nd1jf9f:O2S?n!#]_$?!#t5$!#AzK!#B4T!$0//!$0%$QQ?UO2Q?SQ!#Ap+?VQ?U!,yD%!#AU$ZfGf?OA!#AY/2HQ?Z!u0&!+E\$!#@zUO3O6i3H2HppB213H!$Opa>C!%-j1:bO3S?o!%'R3!$hf$?p!$,]%>A!$,]7!$0m48O!$0m/!#ff/efJ!y,%q!#Ea%rf1O6i3I3Hsr!sv$Ii3J3Hsv!s3$J!'ZF6!#qf$!t'$Rp!$1l2G!s2$B!%+3'!#{>+@O1Q1!%>?%3S?s!$1b/=k!uS8G!$021D!$02/!'rE$!$1bo=b!$1bg307S?t!$1b-30c!%,E_!&P3c!$1^,1!&wA$vg032?S?u!u+$bO2Q!s1&!/-7$!#\J%Q2H!#wJ1!%,qe!uDd!$1s/!uF'!u6'j!uA,l!uA@S?!-N{%?v!$2/$pB!%-=^!uLO!$2$/!u73t!u7,v!u7Bw!u7&w!%-df!-|%$4!/:T$?xQ!/Cn,<UQ!/CK'<QQ2JQ!/BdA?yQ!/BdF!vP8!%-0b!u>%9!u>&z!u>0Z!u>-V!u>G{!u>_!$2v-!xT2:8!xT+::!xTB|!xT&|!$32$!xT-!%,xO!v6%:!v6$!v30a!v3-]!v3G}!v3I!%,A/!uv3D!uv,F!uvB!-8{%?~!%,hL!ub%;!ub&W!ub,g!ub-c!ubF@0!ub4!%,14!t<%>!z0%@1Q?xO!$0I0!sG%?!sG&2Q1vf5!s3$!$0I2!sO%A!sO&3Q1vf7!s3&4!$0I8!uA%n!uM,1{f8fCO2!uSE!uP6!$0O-!wx3[!wx,]!wxA@5!wx%@5!&7?0K2C0!w~$K!$0o'!ug%@!uZ&6Q1vf6!v8&S@7!$0o/!uT$=I!x/-j!uZF:bO3g032gS@8Q1vfB!t9&9Q1vf8!s3&:!,,7$!,5/&@9!tG,^Q@:!s4$!#bK%!$k$'!yr%!sN-?z!#Gf,fd!v^31LfkfQO2S@;!vg+!s:$PO2S@<!vpB=!vp&=!,0f$!$99%!$lA$!tX41vf<!s;-!#>6$:j!t]$!tk$h!tk+f0!tY&>Q!tPB>!tP&>fgO!#yL,!t&%l!t&7!$,7-UO2S@?O2S@@f0!t6@A!t6&A!t60!u4%>R!u+&!$cA$!$o[1JfA!$:%4fLfC!|H8!|?/CfNO2S@B!yfF!$AH1mf!%7J$@!#5B+n!v{,6f5O2S@D!ue>E!ue&Efm!#531!$9|-!$dW$S@F!{x/2G!t\3lfk!t\%G!$9c?!t\&!$5n:S@HQ2GQ@C!$8,,!sY&fl!$82?!t#DI!u'6nfmO4O2!$6_,!t;'n!ua&!s8,oO3S@J!$50%!vs'1>!sL2pO3S@K!wU&1!wU,!#RK$@L!wU>MO2S@N!wX$MfqO2S@OO!$6h0!tM8!#P~$!s7&@!%Xv%@M!$6Z-S@PQ1vf9f8O2S@Q!z{0@Lf0O3S@R!zx0<f;!zx'!t-0!uF$f1!u<>!,8R%@!&l+-@TO2i3L1C!ys$LS@U!yv/;f:O2S@V!yv$S@W!+sO4`!#7:$!+=v+;Q@XO3S@YeS@ZQ@Y!sY3|fbO2S@[O2S@!,4{+=Q@\O3S@]eS@^Q@]!$,&$Q2CO2S@_!$,''!s7$!$5u&DO!$,%0@`!$,%-Q2C!$,&3@a!$,&0!sh/!sF$b!#nd/!$6;C!%5/V4Q56Q54!#z=&@cQ@c!'=W<!xR2!w~-dQ@dO2!$6t&!s+$!$2Z&@!#Wu$!+yQ&3M5heq_!s5$3Mi3N!s5$y!s5$NpB013L!z/'VQ5`O3S@fQ!x&%!wR%@_Q@`Q@aQ!v>1!$dm61!%ln?4Q4`O4S@g!%lq-2!%lq,@h!#g-D!#b-6=\g033J!#b36O5S@i!#aw-!$#Qm{Q!&Ci-Q;K!%4:\nQ<:!$lHvrQ59Q4{O4S@j!#d}i!{%%!$kf'S@k!$/hG!{Y,lO7S@mO!$lBf!#dj5!#4j&!%<S$@n!#_@%IQ1Jf2f4O2S@of5O2Q1If7Q1Jf4!'BI$!s`,3f4!#c|1!#6Q'O2S@p!#3E&!}C,qO2!#ceW!#c_%S@r!#c\$\f!&6w%BfQO2fBfCfRf[f7fMfNf?O:!~K5!~H/!~?%!~6/!#a>%0!#a>&!#ba$3L!sV$Efp!#c/,p!#c;S@F!&766fBfM!#K,8Q@GO3Q@BQ!%S-1DfO!&6l4fF!ux$!#C#5!t#5S@s!#>|2qfp!#A%$!'Z3+r!#<p$!#=P%!#B,&!&65-fE!#HD$u!#B,/!/?h2fpfo!t&%v!#B,@H!#A#<wQ2JQ@t!#B$-Hfp!#A{@!su6S@x!sx'y!tw6rfq!tw%z!#A|-HfrO3S@{!s6,sO3S@|!#@N&H!|T'!sB$!v^,!#Ah,>f=O2S@}!#?R=~O2SA0Q1JQ@~!,34%A1!#Ah0!t@2!|x%HQ@!#U/%@~!#A^/A2Q1vf=f<O2SA3!yZ0@}f0O3SA4!yW-vf@f?!%:K%A5!t+-SO2SA6!#A>&!&~W'3LSA7!#A1-?f>O2SA8!#A1$A9!+XU7d!uO%!%@$&>f?QA:O3SA;eSA<QA;!s\6A!$TV$SA=!s\+AQA=O3SA>eSA?QA>!#<`d!#|T$`O4f4Q<3!#<CD!$~$-!#xxPKQ<8!%HQ~!$<x+A@!#{]$AA!#;mm!&Zm%!#;\G@lQ@kO7SAB!#:Z~Q@n!#9r&f5!#:>$1O2SAC!#Vi$=Ff7!#:K+{!#:K1@qQ@p!#:'aAD!#:'$Gf!&jh$fVfFO2fFfGf`fUf7fQfR!#:'V!u&&A8!#E;$AEQ!|1%!{Y@!#HSw!$Cj%!#@P'AFQAF!#HSD!%'q$SAGQAG!#HI9AH!uzA!#=#At!#<s,t!%'3S@u!#=#-2KQ!#:@0@H!s:$!#9l$@K!s?-y!s?$!#8t$@{Q!#8Z8!#SL%tO3Q!#7p1!sG1sO3!#Ri1A2Q!#7X'!#7K$!#78$A6Q@T!#6}+If1QA9!y'~!}w$!#N'A@q!#Mn<AJ!xK/SAK!xN5Q!{<~4jQAFQ@l!u7AAGQ@q!u7;L!u71Mp!z_~!z_/!%29_9O!%2932!,Ex$<!#hH&kO2SANg033nSAOQ:k!#<0=!#6j%!$CT';E!$9s1SAP!#<B2!#Qv%1Q?bO!,6V[!$b784O6SAQQ;3!%\Ky9Q!/6^$52Q12!$An$3SAR!$5s8!#63?rQ59Q!s`+SAS!#;HO!+|m-If2Q1J!-$3%ATO2SAU!#BX+2!#kE$A!#\d$Q3{!s8&!#:g?`SAW!#:U$CQ>^O2fBQ>^f>f5O!,ac$!#:F;O2O6!y]'iO2SAXQAOQ:i!yXE!y=4!#BS$!#Ws'AY!y@ZAQQ5>O7SAZ!y$t57!x30!xm1ASO8SA[!xCOQ!w<'!&J|,sfYO2SA\O2SA]O2SA^fLQA]f?f6!wSGi3O2Cb!~j$Oi3P2Ca!s2$P!$3=@3K!#3J,K!#;W&7!#;W1!$|]0!#;W$!$zN/!#:c&!$zS/!#;f$!$x;/2H!$x;,2H!$vW,!#;z6eO3SA_!#M^3QAXQAN!#o]>A`!#Lz$A`!$x';!t2'd!#<e31!#Mk,!so-!-K`/!#wm'p!#wm+r!#X\$^!s%$!sg'!u&$!0'`%!ty9!%:f%Aa!#Xg+O2SAbf0QAKQAM!#9P0!x^$E!$;=YK!%D,;K!s~%!s2$!%D,i!yS+<GO3SAc!yV4!&@n$Ad!wW2UO3SAe!y\3=of1O6SA!$yH'HfWO3SAg!s6,XO3SAh!ye>YO3SAi!ye5!x-%=|!x9+=~!#wd@A!%8~%Aj!$m~$!yu>!tc$k!yx?!sr,!yx81LfafGO2SAl!tn,w!z%-!y@%JQA!#?j1SA!+lM&Y!y7-Y!yCL!%Hj~!%Hj'!y;+5wO3SAn!y;3!&Dq%Ao!vu2KO3SAp!y;3!#Zf1MfLO4O2SAq!yR%r!yB,MO3SAs!s6,NO3SAt!yR>OO3SAu!yR;1LfX!#XF$v!$#t-Xf=O2SAw!ydB!'P<%AxfP!ydB!tu$y!yd?!sr,!yd;W!tc%z!tw/W!#[e${!ym'!yQ+O!yE-O!yQL!$C%S5FSA|!$C%/62!$C%`!'k#b!$C%5!&IK'!x8;!$Blg!u/c!$Bl8!&Ib&!zC=!&11%A}!$B\g!u<N!$B\8!&Iv&!u#=!#cu%A~!$BL`?y!$AA~!$AA%?{!$@6b!&Fg&!v-<B!%,E$QB0!$?~Z?}!$>vM!&E<&!t^=1!t^&1!$>fF@!$=^5!$S/,KO2SB2O2SB!&8H$!s@'f!s@%4O2SB!%&t$vf@!#`v$!#i^,=I!#p4&=!$?~/!$3}1:fEO2SB6!$3}TdfcO!tR$!x%,eQ!$3R,d!uw2!$3R+<n!$3I1:d!#H82GQB7!#H85c!sN0IQ2GQ;ef1O6QA_!sQ2fO3SB8!$1]BgO3SB9Q1IQ!$1$'hO2SB:!#:01!sp4@PQ!$0O'!$0B$@Uf1Q!$-t';rO!$-c+;rO3SB;eSB<QB!#lU&A]!sH+=QA]O3SB=eSB>QB=Q!$&s$!#[t1@fQ!sf%!sJ%!#lYQ@h!$j%-!&oq-B?O4SB@!$&%V!#VO@yQ59!#kY+Q!$&8]5<!$%fa=B!$%f{57O4SBA!#S%5!$$EhQ!#~-&Q!-z~$Jf@fFO2f@fAfGfPf5fBfCf=!#k%:!#`@Og!#@|,gf!#}zR<n!#}z79fD!#}z9!~V$B6Q!#}z1;!uV$!#}z2=fHO2SBB!#}},!#}a4hfg!#4C$!#7f+i!#}a$!~1&!#}a7<fGO2SBD!#we$BE!#4H&JQ;k!#3x/wQ2JQB!$?{/H!#3J$F!#He0!#|M3ifh!tg%G!#Uo0iO3SBH!s6,jO3SBI!#|M8k!uJ%!#{p'!-N+$BJ!#4X0!sc-!#jj57!#jV$!$;n1vf[O2SBKO2SBL!#4E'?QBLO3SBMeSBNQBM!s\&?U!sH+AQ?UO3SBOeSBPQBO!#yv[4!#yv&!$7P'!#^[,!#z0~K!#cN@!&KW%!'RL&!#3KD!#yfD!&BK,!#xjhQ!#w&&EfT!#3#$KfDO2fDfEfUfJf5fFfG!#3#JQAEQ!x[%!x?%!#tR$!#3KOk!#3?,kf!#tFRBD!#_m1!}92HQ2K!}9'B9!#Rk2!|m&BHQ!|S9!#>5%kO3Q!|F2!sG1jO!#tFE!#t2%!vM0J!vqFL!vq~!vq0!#pX_6O!#pX;!s>$!#^piAcQAdQAeQAfQAgQ!#]b1!#]P6=}Q>!$Tn?B!%;|%BQ!#]@5!#]-?!s`-!#VH1!#6%$AlO2SBRQ=x!#V11!#\\~!#\\aAnQAoQApQArQAsQ!#[71!#Z}6!ub&vO!-\9&!#ZkBB!$OS%BS!#Zk5!#ZY?!s`-!w79zO2SBT!s4'{O2SBUO!#ZM~!#ZM;7NSBV!#ZM/8:!#ZM`!+E?b!#ZM+g039WSBW!#ZL'!#Z3f!tmc!#Z3/BW!#Z,&SB!1JZ%BX!&$S%BY!#Yoa!txN!#Yo/BW!#Yi&SB!%E/%BZ!$tva!%l>02HQ2O!1-`$0O2O1SB[O!0~59!u:8!$t7]!tW:9!tW'\!tWR!#Z@-BW!#Z:&SB]!vW&]!&#,%B^!#Y|T!t{;:!t{'_!t{<!#ZH/BW!#ZB&SB!#ts%B`!$qiG!tO:!+0@$BaO1SBb!%q=$!#ZP2!$Hc<!#6O$!+y2,!0RJ/?!s-&5!0RIBBc!sP&6!0RHBBd!sP,!0RG@Ben!xP'!%tV/f?f5f?!sB/0000Q3pQ3qQ!0R|:Q5`!+{892HQ!0`{&g03:5Q1wQ2P!+,6$SB!$g+'O!/7Q$!s4+!#\u1!#7O%0!&R51SBg!w~<>f4!yO%!&/k%!#NK0^f!0c#$Bi!0Sl,Bhf]O3SBj!#E&/!t/8BfO1SBk!t%7_f^!t%%lf3!#ON-_O!#~?,`O3SBm!#Ev6!u3$!+/I$BnO1SBofaO3SB!&-X&1!{I$!&{c$SB!,DT%Bq!$u:'!#FN3!sw$!+1$$BrO1!tI%s!tI&B!%{Y$!#<{'!sv,!#<{,g03:VQBn!#P<+i!/CF%Bt!s:/N!s:%uQ42!u8'v!0S$+B!0Se,Bn!0T%-f8fB!sA/B!-vc%B!yA$!+2Y$BxQ1>!&Mc7!w^&!s%%!&u,%b!&u,58a!'s7&By!%Iq=@hf1Q@g!$6vE!0GyP!$KAB9!-5~+!$^NA!-;P$!-=M'Bz!0Gc<!#R;B!-6Q%!0JhN!'ss^!$8?C!-B^-B{!%c,D;N!$4i$B|!$M7eB!%F`<!{'+2f3!zh'f1f3O3SB}!{,$f4!s<+2O3SB!$&%$!'q5&@o!{R%5EQ=FO2SC!$MCY!s+$!%E%%HQ:jO2SC1Q3{Q:j!&5A%Jf=fGO2f=fGf3Q:jf4fQf:!#UP/!-n9&3Q2z3pB213Q!s8$uSC2QBvQBwQ!||PByQ!-'`5!%S?,!'Y/$`O4O4SC3!|fq;KQ!{g?!#Zy@<!$UH/!|9H!$Uu'C4!|<~!|<K!~d,C5!t[-!{u~!{u,f4Q!{b&Q1Jf3f2O2SC6Q!{`21Jf2!,0>$Q!{[g>!'0\%{Q:!'8l$Q3{!+8B$!{X'lf4fPf9!{X7!{R17O5fa!#P;,a!#PGB!&U9xB^f!&U9~!&U9KBYf!%JUg<5SC8!#S'/<a!&U9c!+p5c!&U9-SQ9cQ=_!&Tvl!tld!&Tv0SQ9kQ=`O2SC!-AG$QC9!#S-%C:!#L3,!&T[Y!t|O!&T[0SQ9uQ=cO2SC;!tg&;!&T@W!#Gx1S!&T/'!'Zx$C<!tp8!&Sy7=eQ!&ST'!&S>7!t:4!&R{%2S!&SN%!tA%=!tA:!&Rt/SQ:9Q=iO2SC!%9?%C>!#RR%C?!uz-!&RS%!&R5+!tS6=m!tS'=mO2SC!/o3$CAQ=oO3Q=pQ=sQ=tQ!&P+$=yQ!&O?-SQ=}Q>1O2SC!,;M%CB!&NT'>3Q!&Mw9SQ!&M`%SC!$xF$QCC!&M[/!#R#=!yi+!s%%Bf?Q2I!s1%Q>!#M5/f@O4SCDg03>=SCEf1Q>:O2SCF!sk-BQ!s?$!#6^$O2SCG!s|&0!sp,5}f1!${K$4SCH!s>/Q1wf!#P:,SCIO1SCJQ1wQ>Df1O2O4SCKQC!$I-$N!#Qc+9!s'$!{P3r12Ni3R2b'!#kJ'!sV+113R!u\,CD!u:1F!u++!to/CJQ1i!tX-LQCL!tXM!t01G!#Pf+1Q5}!vM$4!s]7SCM!u401!t2%3Ri3S2a!uP%R!sB+3S!s'$!1&q4r!#St=!{,6?Q>!|Z&>!s0$SCNO4O2QBif6!#RZ'CNf]!&Mk@!ys4A!ys-:!ys0BO4SCO!yU%><O2SCP!vP4!wZ:wQ>I!wZ'QQCQ!wZM!y-A:QCO!tR1P!tR<i!tR-RQCR!y-N!xO;!xIz@Q>9O2SCS!xV&!s3$T!xL%lf7!xL,S!#X$-SfAQ>BO2f`!#v=+S!&VC%SC!&Ra$@!s<,!x/$VfaO3SC!,Jy&1Q2SQ:\!&Qz$C!#gP%CX!#X/<!tB$!t-$Y!tE-CV!t;$!#X$$S!&Rr&CZQCXO2SC[!s|&!&PF4<Q73QBu!%h'$C\!#Xh&u!&PF7@!u8$]!&AI%!#FX-SC^!&C-2!#Xy'l!/sJ%C!&M&$SC`!&C?+:s!&C?/!&Qw%O2Q2[!&R+'Ca!&C?,CbQ6j!sA%!&C?$Cc!#Zo+Ca!#GT$Ca!&C<&Cd!&C<%!&G-&CeeSCfQCeQ!&Lu6!s+$!$^y/QC\Q!uR2C`QCbQCcQCdQ!sq&jQ!&J8&C!t5$fCf;!&J8'>U!%o$G!&Iw+<O2g03>cSCgQ!x%'Q2S!&X'%SCh!sF$?>SCifD!yS%f0Q73Q:!&GA%Cj!v/&:^!x62!wJ&!x'3k!x|&>O2SCl!&I]+!t=$mQ>o!sU1n!&IU/A!%CQ3Co!%CQ/>M!t>-!sF$p!&IK3!&W&$SCq!&IK,A!&IK0A!y2'>r!y#/rQ6j!sC%!y#&sQ1IQ>sQ3{Q>r!xw+!/Nl%Q;!&q%$SCueSCvQCu!$nt,!$s>1!$h2[5>QAQ!#QX,5>!$fuNSCw!$l=-QATf2!#X;$1!#Q,$x!#P\9`SCyf0Q1JQA]fLO2QA]fMfC!-NM$2dQ1JfLQ;p!%vPV5QCiQ:\!zA$f0QCjQCkQClQCnQCoQ!x>2CqQCrQCsQCtQ!w%d!$kn,!veSz!$me,UQ!vU?{f0Q!$jh&!vN/Q;pfK!vNX!-Rb%H!#S{NQ!%x'$pB013I!s+$!%wu`!%wY1C?f!%wY~!%wYKC:!#T&h?cSC!$[V0@O!#T&d!,C~b5nO3!#Snh!tXc!$['0!vV+1MgSC}Q9jQ9lO3O2SC!$Xs%C~!#S~%D0!#S~e!u4N!$Z{0!tw&QC}Q9tQ9v!tr$D!$V#%D1!'%K\AVQ!#Sr$!$TU1!tu6!#T'X!t4$@4Q!#Se$!t4G!$Zd/!uo-:8Q::!uo%!#8I$QD2!#T%%D3!#T%>!tQ+A!tQ5!#SqD!tQ/=|Q=~!tQ%4!tQ&4!#S|1@1Q!%Cp/!$KJ1@3!&y-D!#@d$<O2QC!'$5$D5Q!&xr@!vE0[Q:]!tr%6!tr&6!&xk%D7!vE-!$YA+@6!$YA-!t[2CUQC!,%[$!&xHB!#O%3C!#O%,D!#O%/DO4SD8!#O%%IO2SD9!#O%Mp!#MU%D:QD:!#O%jDQD8!tR0D9!tR<i!tR-;QD;!#O%~!#O%ND5!%#B&CW!#SsOE!wp-I!wp0FO4SD<!wp&KO2SD=!wpNV!vD'>QD>!wpkIQD<!wp1=Q!wp>!tR+?QD?!#Ss~!#Ss]CZQC!$,{$!%'z/CZ!%'z-S!&}742S!&}73!s9%!wp$@!&},/!#3&/iQ:k!#3&$!%tU%DA!%'v<S!&|{4D!s@$!#Sa'!#L=$SDBQ!sv-!'Xe42SQ:!24k&C!2?M%!sl'DBf!&qm'2SfG!sx&C!sk+!%wJ%f!tH-DB!sy$j!#cX$DD!tI&DQ!s]0!&~J&!&wP$!%5{-!&ww=!sM0!&tH8>oQCg!tU0!u%%!$i4%DE!tU$QCifH!sC%f0!&[k5!%BN:6[Q!&pR&DF!#Of+BL!#Of/BL!#Ur,!s3&SDG!#Oq,DHQ6j!sA%!#Oq$DI!#Ur+DGO2SDJQ3{QDG!#O|&DK!#O|%?!#Q6%DLeSDMQDLQCwQ!#Md&!#Wp'yf_O2SDNO2SDOfRO2QDOfSfI!#Mx-R!sU,xf^O2SDPO2SDQO2SDR!#JgS!s+$}i3T!/gW$9pB213T!#NM%j!yQ$!w1PDFQDHQDIQDKQ!u^&zQC{!#ye$SQDOO2fRQDO!uJ0QDQfQ!#LtU!u3%!u%'!#M$&QCaf9O6!}[1pQ:r!#I;%Ak!s5%!z\6!u@/!'#U6!#}P/!%>@3!$l@$!$^c&!#U1Y8C!%DZ:5!'#k/!$_=S5>O7SDS!$^&+[!$$bU!%Wd:!{k&f!{Z$T!$1L$If5QCxO2SD!%Ce&2E!%C['3!%C[6!$$P<!&j2+1JfPQ?!001%BL!&j'$DVQBLfOQ?YfXfFf>!/'p'!&j`-u!0JE%DW!tJ$!&NtW!&Nha@6!$_2$?oQ!&ND'D7f!&NDWp!#TtyD3!#Tt~!#TtLD0!#Tt\!sV%!#MX,!$USE!,p7b!$US/CNSDX!$USo!tmc!#T[/DX!$US'D!/11%DY!#TK&Z!#TKX!$US'!txN!#TG/DX!$US'D!+Lr%D[!$USpP!,as$Q!$UK8>!$UK~!$UK$P!+Mg$Q!$UC8>!$UCHDX!$UC'D\!vG&\!#Tl&]!vJ-!$UCXBaQ!$U58!%0W4DX!$U5'D^!tX&^!$U5VP!,Z`$Q!$U&C!$Pq4BfQ!$Pc%!$PL%!$P?-!#Nn3!$UG-A!s-&7!-OgB!sM%8!$UDA!sM,!$UA?n!xK'!s<&!$U>%Af7fA!sB/0!-P;M2P!,W-$SD_Q!$Re%!$RN/D_!#yL,Br!#w~,Bn!s+$!$R,+DX!$R,'D!$ZP%D`!#x|5!$Qj8P!,S`$Q!sa-!#L%-!#IZ$BxQDXQBtQBuO2SD!%PI%DaQBoO2g03CkfCf9QDag01PJSDbfCQBtQDa!#ls0!#Gf5lfR!{l%cfEO2QDcfFf8!#E?&p!#=t,g03DL!tQ%!#C{0!#vg'QD!/N\$QDcfO!#vi&!si/SDd!sa;C!/PT%C_fN!sa9eO4O5QDbf9QBu!uP>C_f;!so%<f7!u?:Ei!u?&DdQ!t#%O5g03GFQBn!s@&C2QC7O5O4!$BA~!$BAJD]f!$BA~!$BAKDZ!#m=hHdSDf!#m=/IP!#m=B1!2NH&!#:Y'MQ!-'}~!-'}\!#Aj?!-'}V9D!-'u^!$Di-8w!#B@&SDgQ9fg03Jk!s9'g01RbSDh!#TL&g!1oj%!s4$9!0x|%2H!sR$O2!w}$K!'5U&9]O2SDi!s4'^O2SDjg03LnSDk!sw'!0Od%D!,8g$f3O3Q!sC,j!sC&!$U^$f2O3O4Q1JQ8wQDi!sE%Di!tC$M!,Tp,Q!1p[%Dl!s:/!-_{$Dm!t,-!$N3%D!,:K%4!tJ0m!sC&m!tg+!tJ,l!sE%!s'$1!1jy&!zS+DfOfQf9O3!zJ~!zJS!,{t-!38y&!ya+p!tw~!twQ!#nH$!tg%!t{-:!v|0RfTf<O3SDn!u-~!u-W!#FC3!~`-Dn!~`;:1!~`Zi!~``!$lO1OfNO!1<[-PQ8wQBTQBUO2SD!+h8%Do!0oH'127i3U3H18pB113U!#GJ%!w{-;!ty-y!#7=~!#7=R!wq+!1?Y4PfO!#u5$!&>F,B!xD-Bf0f0!1=#;!#E#%f2O2Q:0f!%AD&Bf2Q9~!tD&Bf3!t=,RfQO4!#7/%!tT-SfRO4SDq!vp3@!{m0XfZfB!#3k~!#3kSp!yT+UQ8!,GI,\!2Gh$!s7/A!#8}$SD!'ys%DrfT!s7%!'|P$Ui3V3r1!/y^$V!u|0?!u|0WfYfAO3SDt!v#~!v#S!yk$DqO2SDuO3!/9~5!u7-Yf[fC!x5=SDv!u7~!u7:<G!x8'Q2H!w},]!+dx%Dw!#;b%w!'11%Q!#>_'8wQ!-2^0!xU&x!sM$!#>x':9!#>x'!sA%!s5%8wQ=r!sd,_!-&|$O2Q!+$2&8wQ!-/U0!/>V$DyO2Q!s'$!z=%ZQ8wQB!#lQ,a!$f+$O2SD!-vI%DzfYO2O2i3W3Hl2!z3$Wi3X3Hl!-$0$Xi3Y3Hnn!s3$Yi3Z2R!sL%Z!#5G%!#rT$!xF$Dv!#VY,!vQ0^Q!-o#,D{!vV&{!vV7!up0Q9;!2bl&SD|!v[1=rO2SD}!v^'|!v^0!v=0Q9;!1:%$!sG$:E!sL+!v:0Q9;!2k+'D~O2Q!s'$1Df^f`fHO!3Y]$!-;r,_fafI!1Ak6DfafcfK!1AD;!#;F0^Q1!-QR096!$XM,E0!#w<%2^QE!$YF$E1O!-QH+E!s8$2Q2Sf0!s3&!0s=%gQE2Q!s3'!#U71[!s`&!-P-$E1!+_b&!tZ'!-QH+6O2SE4!tR-4O1SE5O2SE6O2Q1vQE5!#u?&!t42!-QH+E6!sF%!-QH'!s7%!tB%!$/e-!-QHG!#548B!/{$'f`!#6t/gfMO2SE7O2SE!2eL,gQ9;f:!y''SE!}@&E9!1-L%E:!{F%!#c?7!xW+cfe!1-B$!1Dm;!xM42[f!,Se$SE;!xW/<!w'-<!s9%=!xW/=O2SE>!xW&!s3$?!xW+>Q!s3'!xW7=!xW+=!xW<E;O2SE@!tR-@O1SEAO2SEB!xW&A!xWEB!xW3B!xW_:!+eC+b!}e$!%,h-Q9;f<!x-,!$c{%EC!1,#$!x'00!w}3ffhfPO!1Gq5!wo2!+V5$SED!wo/E!vC-E!s9%F!wo+2QEFO2SEG!w|&!s3$H!wo+GQ!s3'!wo4!s`%!vf&F!wo=DO2SEI!tR-IO1SEJO2SEK!wo&J!wo=2!t9&!1$#%!x$,K!woJQB7O3fYfRf3f2fcf1O!&Wx%f3QD!#Rg%Dc!#;6$Q2[f!+YO$SEL!u]$^Q1w!&1p+O2!%If$!w<-!&s;+O!3L[$!vv&!$iR%EMQ2Sf5!s3&N!vv+MQ!s3'!'-R0!s}%CI!$kX$1{QC@!st%=mO2SEO!sg'C@Q!s3%!$=j0!tg/4!tg/5Q27f3O2SEP!tq+9QEPO2SEQQ2Sf8!s3&R!tq+QQ!s3%!$>dE[f:!t1&4O2SES!vh%9QESO2SE!$pV$EU!y35f5O2SEV!y2-VO1SEWO2SEX!y2&W!y2=:!tH%EX!y2'9!tE&X!y2G001!&e+$!x|%mQ8wQ<0!}g,tQ9;fG!}g,!#s0%EY!%c/$!}g,!1G<,!wF/3!wF4!sm$Z!wF+8QEZO2SE[Q2Sf7!s3&\!wF+[Q!s3%SE]!$AK=!ug%P!w8%!x3%O!%=^5kfj!wL%^!$ApQ:!$<~+!u;%6O2SE_!tO-Hf;O4SE`!$pT%!sK$7O2SEaO2SEb!$=:MB!$;f%EcQEcn0!$=:gE_QE!#`S-BQEb!tR<i!tR-dQEd!tRM!$=:R!#Uz1!s+$N!#QU3!$=:&EUQ@G!#QN'>QETfk!$o'Q<!x6,Ea!x+0=O4SEe!$B6%8O2SEf!wzN:!vN'gQEg!wzkaQEe!wz1fQ!wz>!tR+hQEh!wz~!wzP!}^5;!|'&5O2SEiO2SEj!#4o%i!}k&@C!$BQ,EjfmO!$BQ'[f<QE_O2f!0+_&!s:$=QEaO!$BQ-[f=!x3&kfo!#52'1Q8wQDQ!#52+xQ9;fK!#52+l!#52%l!1;h$!$BY6!tO$a!tO0Ek!tH$!#MS$[!$qN%Q!ss-!#uS-@8!#5q+9!#5q,>!#;z%CNQ2S!u4+m!tf%nQ1gQCNQEmO2SEof5!uI&@Q1^QE!&&V,^QEo!s4$O!'>R,!t>+:!t>/9!t>&TQ!$xx$9O2SE!um$!su/1gQCTQEp!&zk1[f@Q>BO2!vo$O!vo,yQ9;fL!vo,!%KA%Eq!v7&!#E,$!'>c+!ti+<!#C0-r!+Kf$1{QCYQ!$uM$:!s_%!ti3VQ!$sp$<!sC,@8!sy&>!ud/?O2SEs!sy$hQ!$u>$!1hk$Et!'B@0Es!vl0t!vl4!t'%?!t'/!'@s2{Q!$u3$D!$|u$C!s0$!v`4!$I9$!#Lb/~!&rl%E!-jt,~Q9;fQ!vq,!'Uq%EvQ2[fD!sj$!vq0!tn%!3BW,Q>K!tn4DCQ!$K]$M!tg,6DQ6Ef0Q1wf!#G^/wQ>V!3d6$!}F%wQ>V!sU-2SfKQ>yO2SExQ2SfJ!s3&yf8!sZ,xQEyO3g03NgSEzQ1wfG!#D{0J!$R9$2SE{!$J=%G!0O$&^Q1wf!'%a,O1SE|O!%I#&GQE|O3SE}eSE~QE!1;P&6q!sH+IQ6qO3SF0eSF1QF0Q6`!+#I%SF!#Zd%fOO2SF3!#W9%?!,#/%2HQ2SfQ!#4]%KO2SF!,Gr%!$?P+SF5!sv&VO2SF6Q!sl+F4O2SF7!so5LO2SF8!so5!0~T0!u{%MO2SF:!$u@+N!'9q+!sr$!u-$!15+2F<!$uO/P!$uO3F=!+?~5PO2SF>O!$uY0F?Q73!0~A&F!,pe%faO2SFAQ4?Q8]!tH1BQ6[fUQF>O2SFC!+K{+F>!+K{%!wZ&V!$MJ&!tI$QO2SFDQ2SfVQF!|9%2[!s2+O3SFE!t/'FQ6j!s@&SFG!v&&F!2h~$!uE'[fW!t#&RO2SFHO2SFI!vW%FIQF!+v%,SFJg00S<SFKfW!s@$SFL!sN$!&q^$Q1I!t1$!ss$SO2SFMQ2[fXQF!w_$!,gN%FN!+v~/SFOg00ScSFP!sP+Q!u~'M!1Jv$FR!s7&2SfY!t-&TO2SF!t3$T!sK$!st'Ug00TISFVfYQ!sF%W!st'S!sO$!sq'[fZ!sq&UO2SFXO2SFYfZ!sp,Z!/V&%ZQ!sC%[eSF\QF[!13y$!sa%!{,$]O2SF^!x,-]!u,&_!x0+]!x00!|[$`Q2Sf]QF`O2SFa!x3%!s5%!$R\,Fb!14U$!sL%c!x0'!s4$d!x30^!t&&!ty$eO2SFf!x3&fQF!$~\,SFgQFKf^!s;$SFh!sI$e!x-5YO2SFiQ2[f_QFiO2SF!&Vm%Fj!x-2kQFP!sK+l!uz'i!uz&m!x%,`!t%&ZO2SFnO2SFo!x%0pQFVf`Q!sA%q!so'n!so&!&T2'[fa!so&[O2SFsO2SFtfa!sn,u!x#&aQ!sC%veSFwQFvQ6[f!'uP$SFx!/\D+o!wb&!/\D$!10V&Q2[!s2&SFy!wX/zQ6j!s@$!11C$F{!wM,FyO2SF|!vq$!-7E&SF}!t]&p!st&~eSG0QF!,1G,!&tJ3!&26,!%VI'!3,5-G1f3Q93!1#}-!%Ve&!sM02!s5/O4SG!%VyBg03OLSG4!$S,8E!%W@;!&~:D!,-&+G5Q8IO7O7SG!&=}+>f!$RvN!vY,DhQDTQ40Q>kQ;!-<J$G7Q48!#7>,!$R8/SG8f0!#?+-p+01`p+01F!sc%9!s@1Q9;fr!#?5$SG:O2SG;QG:QG9foO4SG<!$8l$Q48ei3[3H1!%\<$[i3\3H1!$4m$\i3]3H1!&-K$]i3^3H1!&j`$^i3_2H!$[F$_i3`2H8!s2$`i3a2H!0V4$ai3b2H!$8g$bi3c2H5!s2$c!tH$!0X-i3Ti3d6heq_m'!s6$di3e5heq_j!s5$eQ!#>l$!#>P$F2QF5QF6Q!#<s1F:QF<QF=QF?QF@QFBQFCQFFQFGQFJQFLQFOQFQQFUQFWQFZQ!#6L$F^QFbQFcQFgQFhQFkQFlQFpQFqQFuQ!}o%FxQFzQF{QF}Q!|J$!%Z,3!|P?!'L:'B?O4SG=!%_|'<3f4Q?bO4SG>!$\'D;N!$[OB!|F;@!|F;8FQ8EO!3/z\8E!&II0;N!%^4^SG?!vv3>kQDhQ=zQ40QDTQ5E!{o%@Q1IQ=zf6O2SGAQ5E!#@f-!}1;!s+$!%]m%SGB!$C=$G!,#x%!|e+`fIfofp!$\<'8[!&O,$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$bp!|-v!s+$d!s+$e!%=''!#9|$GO2O2!1a['!#HU,Q6q!#HV/G!1Vg+HQGCO3SGDeQGD!|_~!|_L!|Y=!#9&CQ!#7m,7R!#7mXG7Q!3HA,!#7Z3EQ!#6h+:!x~~!x~R!$tM'Q2Hf!#GZ$fI!#>6&GF!,5g'f[!/v@$G!#^S$!#R1&P!#MR$!#:'1Jfo!sf%!+hH$G!1y,%GIQ2[!#MP%O!#Xo&D!#YJ%!sf%!/pB$!$eG$GJ!s>$JQGI!$H@$012DfVQGGQ99f[O1O6SGKQ!#~_$!tM/Ifn!sg%LQGGO2!s'$SGM!t76!#hC%>!sk6K!1pB%GNf0O2QGN!tP+XQ2[f\!v,&OQ99f\!tZ%P!sm&GHQGOO2QGHO2SGQ!tF6]!tF'!$&--!tL/Lfq!tL%R!#\:$!$&'+GRO2Q>k!v^,fZ!#HE$!t^%SQ99f]!t^%T!t,0GNQGS!sr2N!#RV'!sA%O2SGU!t~6^!vF+IQ>kQ3{f!/z'&SGV!tU%SGWf\!#I<$!tX%XQ99f^!tX%Y!#E7+GX!#IJ$GX!sh+Z!uq0M!1s|%G!&QQ$!'L93N!1j8%G!'fG+0QG\O3SG]eQG]!#VD/P!#4l0!1tN+OQG^O3SG_eQG_!sY'!0|s&SG`!sO+QQG`O3SGaeQGaQ6`fW!#Q4$75!#GX&!xT$!1t<%!#OE$FMO!#UC1!s_&H!s_0MO2SGc!s4'T!sX2!#Ur4UO2SGdQ48Q6cQFd!sT/SGe!#UY/X!#UY3Gf!#UY/FeO2SGg!#4^,WSGhQ73f!$K_$!sM%fiO!1g70!-'^$SGi!uU3[f]!sz$!#PQ,e!#UX0!+z=&FiQ2Sf^!#N'$Gj!#Km$!s5%!0%:0!s:%!#P>&!sT$k!#P>/_!#M~$G!$LE%Gl!s6$!th'QFK!sH&Q3{!#NB%!#P-&FsQ2[f`!#Ms$G!/-V%Gm!#O|/QFP!sH&!uG's!#T'/S!#O&'\O2SGnO2!#Op,QFVfaQ!s;$!sU%G!#Oj%G!&}c'[f!4B?%f]O2SGpO2SGqfb!sh+!1XP&!s@%reQGrQ6[fd!s[&^O2SGs!w7/G!tn%SGtO1SGu!w=&e!#Te/_O2SGvQ2SfeQG!+79%[!s2+!wD/!s:%!wD&GvO2SGw!wD0f!sy&`O2SGxO2SGy!wN&yQGx!wN1f!s8$!sC$x!w'$SGz!#TY/aO2SG{Q2[fgQG{O2SG!zB&G|!w[4!sH%!uk'{!uk&}!w^,h!s{&bO2SG~!w^4hQG!3a?+G~!sf%H!,:g+f!&:H%fcO2SH1O2SH2fi!w^2iQ!s@%3eQH3Q6[fv!|E%!#TA'w!#TA/w!#TA,!s2%SH4!w71wQ!1153H4O2SH5Q3{QH!,eq%!01t&!-^G$SH6eQH6!'U+6!s%7!&5e2!11$'WO!+bW%H7!&5s$H8!sS&!s/~!s/J!'GH'H9!+Z[-!s$5!#Vz=89!1Xa2c!1XE386f;!sJ-!#W<&88f6Q87O4!13=G!s=:w!#M3+!#Ve?{!2%>/SH:!1OZ|9!/+t$H;!t9&<!&6dB8A!s{B!1Km$7O2!t''!&9D&!u:\!vUK!1V$$@O2SH=!&;]/!tI~!tI&y!2-80!t>[!wEE!#]6EH=!&4rGH=!wgk!21b:wO6SH>!v`I8<!1[B24rQ4yO3QH=!1[2MH!+d^C8;!sHCG!&z5Z8I!%6;:>!%6;G!~rF!-:i'!sr_!-go%7Q54O!261$r!s}4!&;D?0!wf&!sf'!1SX,!s$9!#ZdW!+}G,30!s+$!12~$2!s+$3!s+$!1R}&B!+}e?!s%25!&ms$>f3!#>3%!1}Y%!#@t$f1O2SH@Q1If=Q3{!%#A$!#?_'!s_%!#?2$SH!2O{&<f8!#=Z'H!%%]$>!3|r$3SHB!s?%SHCQ?IQ!1RH+!$TJ$!s~05!sY&D!2::+H!&yu$>f;!#?0$f6f9O2SHFf?!#>w,!u0%6O2SHGQCmQDhQCm!#OH'f<O2SHHQ8!$A6%IQCmfE!#LJ'<f=!#}H+rf;!s3+1i!$&~-f=!t='!s+h!#_:<!1SJM!s+$!,$;%2[f!-/|$SHI!#L',Q2[fn!#CQ%hO2SHJO2SHKO2QHKQ2[fmQ!s8%LfhQ8wfJQHIO2QHIfmfJQ2S!sF+MQ2Sfn!s3$fiQHJf6f8f;f<f>f?fPfQfLfKfRfTOI!{B$!'NQ&!&X?&fgO2SHN!vm-h!1T4%!#aG~!#aGR!s+$M!u1%g03P0SHO!u6&NO2SHP!'I=$!#Ur%HOQF;O1SHQ!u`$!uf$8wf2f0O2SHRQ2[f2QF>O2O3SHSi3f2m'!}m$!/Uz%g00gUfO!$J3$H!0K-$Dg01:df1fO!#UK5O!2:G%HT!z{+1QHTO3SHUeSHVQHU!#UN/Q!#UN/H!22Q+PQHWO3SHXeSHYQH!22T&8!#VK+RQ8\O3SHZeSH[QHZ!2?]$FHO2SH\Q78Q!#Ta'2SfZQFS!#UB2SH]!sZ&MO2Q7!+>D&FSO2SH^!sb0X!#U~3!#UL4VO2Q48Q75!#Rh&e!sY3!#UN,Y!#UN2!#UK0iO2SH_!}@-WQ73fj!#UH-j!#UH1!-Yu%!#UE3!#TL%6fQFmO1SH`!v]&!22_&FnQ2S!#TQ&HaO2QGl!#L_0!#TK+2H!sM&!,P@,G!$z-%GmQFs!#P\0!#TD%!#Tv%!w_$c!#P\%GnQ2[!#T$%SH!,mH%Hd!#PR3!#TJ%!#T<+S!#Sp&He!#P=1!s>%!sN&Gp!#7O%!'YA'[fcQGsO2SHgfc!#P31!s@'heQHhQ6!#So&!#Ta,v!su&i!#Xu'f!v^&GxQ2S!#S?%O2QGy!v[1!#SX+2H!s1$SHj!v[-!&M&$QG|QG{!v[1!#SD%3{!#SA%!#Xa&G~Q2[!#Rz%SHk!vX&k!vX4!#SD%!#S6+S!#Rj'l!vX2!s>%!sN&H1!ua&!$&+'[f!#W<&dO2SH!wx$ofj!vb2jQ!s@%peQHpQ6!#SE&!#So+x!#So/x!#So,!#S&&q!vY1x!#So5!2Q|%Hq!#Sl0!$%8$SHreQHrQG?Q!#rR&2[f!-D1%Hs!s-&tQ8wfKQHsO2QHsfKfifRfMfL!1Tm+!|n$h!%Oi%!#8K~!#8KXO3QHQg03PNfOO1O6fP!%7O$2!%3O&>Q8wf0fO!v|%0QHPO2!,{z,f1QF;O2SH!4=h-[fV!$8'$Hvf!%aS+!$8A&O!#lt+6!sf%Q!#7r$!#7B$!#6~$H\QH]Q73f5!#6P$!vf%5O2SHwQ!#6O+[f7!#6O66`!$5\&HxQ7!$-e'XO2SHy!#73+[QF]O2SHz!#7r2{!#795W!#79%8QGk!t;0!#71-Z!#71@!{;$|!sd+!#71%k!#71-k!#711m!#719!#6G%6fQFrO1SH!#^I%f`!#71&sQ2S!#64%O2QGm!{v1!#6M+2H!#d@$H!,UK,HdO2SI!{[$HdQG!#e71!#6F%!#6x%HO2SI1!#3W&pQG!$ID%Gq!#3M3!#6T%!#6F+S!#6+&I!#`>2!s>%QGt!#3?+d!#bp$I3fd!#351!s@'4eQI4Q6[!#6#&!#6q+x!#46$I5!#6q'g!#6q&{Q2S!#5w%O2QG|!vF1!#68+2H!#c'$I6!vF-k!#3I%kQG~!vC1!#61%!#6c%!#6q+H1QH2!#6g%2!v@4!#6<%!#6-+S!#5b%!v=2!s;&!#6d%!#h5%I7!vK,!-+:%feO2SI8O2SI9fk!vU2kQ!s@%:eQI:Q6!#6:&!#6d+y!#6d/y!#6d,!#5z%I;!vL1y!#6d4I;!u|%I;!#6d0!#I3%I<eQI<Q6[fK!u$&iO2SI=!x+/I=!uV&>O1SI!#N/&L!#iZ/jO2SI@Q2SfLQI@!tu'!s2'!tr/!s:%!x@&I@O2SIA!#iZ/M!sy&kO2SIBO2SI!+Zi%ICQIB!xT1M!s8$!sC$B!{q&D!#iZ/lO2SIEQ2[fNQIEO2SI!1f5$QIF!xk4!sH%!uk'E!uk&G!xy,!#Hk&mO2SIH!y'4OQ!s;$!sf&H!sf&!-#G+!,MG'nO2SIJO2fP!y$2PQIJO2SIKeQIK!$3rHG>!#e%'B?!'Uq/IL!#djD!#Z`D!#Z>^!$3&/H>!$3&_IM!v-3!#T4$0O2SINQG@QGAQH?!#Ty'!s+8!$2x>IO!#?L&p+01!/cH$SI!-Rt%8wfRQIPO2QIPfR!x5&pO2SIQfXfTfS!#?W'!,r`+!sJ$oO2SIR!xy&SO1SITei3g3H1!$<m$g!s+$Ui3h3H1!$<h$hi3i3H1!$<i$ii3j3H1!$<j$ji3k3H1!%ob$k!s+$!#@_~!#@_Ei3l7__sat!$?@%l!s+$!#@p2!#37$1!#;`&;Q2S!#@F%O2QHuO2O3Q6!#@C$!#Q=5P!+O|%I!'Qq+2QIUO3SIVeSIWQIV!#Q=/R!#Q=/I!+h?+QQIXO3SIYeSIZQI!+h?&8!s~,SQ8!s~$[eSI\QI[!#@W%MO2SI]Q7I!#A0,Sf[!#@_$I^!#@L1I_Q73f6QFSO2Q?jQ!#A$+[f8QF]!#Ad6!$OR%I`Q7M!#@;&]O2SIa!t>,\!$N>$Ib!t>3cQ6`!t$&Q?K!se'!sR$d!se,:!$NM/!tI&!#BE4YO2SIeQ48Q7MQH~!t81f!#BK/\!$$~3Ig!#BN/GnO2SIh!}5-WSIiQ73!#B4%SI!&P&%fm!#BT$F|!t>1kQ6[f>!#@}$6fQGoO1SI!$OQ%!3-p$1jQGpQ2Sf?QGp!#9m&!s2%SI!#BR1!s=%!#?2&!sH$n!#9p/@!#AC%!}k$pQ3{QIo!s9$!#9i-!sK%Q3{!#~:%2SIq!#B\&vQ2[fA!#AD%!%8\%Ir!#9_3!sH%QHi!#9Q+B!#P^$Is!#9J1!s>%QI5!#9<+C!#A>%tfC!#951!s@'ueQIuQ6[fg!#A;$6fQH0O1SIv!vY&h!vY&H1Q2SfhQH1!vY'!s2'!vV/!s:%!vV&H1O2SI!$#|0i!#P=$I!#R{%Ix!s6$!vS/!sH%Q3{!#Ac%2SIy!vS&I8Q2[fj!#AB%!%;?%Iz!vS4!sH%!#<L&8!#6Q%!+]3'S!#BQ'fO2SI!yt$}!vk2kQI!$bq'QI!2~{%I~!vy,lQHNO2SJ0fl!vy2!s@'1eQJ1!$U#$HJ!#A[-HJ!su%J2O1SJ!#5J&!$U:&I=Q2SfoQI=!w/'!s2'!w//!s:%!#AQ&=O2SJ4!w/0p!#Ag$J5!sL%J5!#B>%!w/,p!#B<'I!4FN$SJ6!w/'BQ2[fqQIBO2SJ!-<z%J7!w/4!sH%!vD'B!uM&8!w/,r!#B$$J9!v}2!s>%Q!#Ah+[fsQI!tR$:fs!vo2!s@';eQJ;Q6[p+01A!#F~0p+01B!#G%-!s7%!#G+'!s5,SJ!2AW-6j!s@'!#G21J<!vV&<!#G2/!#>-,J=eQJ=QIMQ!#>M0!2'~%J!%3y%J?Q8wfTQJ>O2QJ>f!0hg%frO2SJ@fZfVfU!#>P:qO2SJA!vY$O1!#;j$!#>C%!s+$h!s+$i!s+$!$Rc$!#>#~!#>#K!s+$li3m!#>,%!$VT$m!s+$!#>,8!$gc&F!yJ$!#W7$O2QHv!#>,,D!#>,5QfvO2O2SJ!zC+f3QJBO3SJCeSJDQJC!#>,/S!#>,/J!#pw+RQJEO3SJFeSJGQJF!#>,&!#iD+TQ8TO3SJHeSJIQJH!2s5$FS!2s5$!#=N-\!#=N9!#>B%JJQ7ZQ!#=C'F!34|1SJKQ73!#=9,!#=-+[!#=-86`!#>,%Q7kQGg!#<>&j!sM5!se%Q8MQH_!#>'+<!$<D/!sT&!#>'4[!#YJ%kQIn!sQ1!#=},^!#YJ?GsO2SJL!sd+!#YJ%!$cI$!#=t%o!#YJ1!#a#&!uB1!#<n&Q!$;M'!&eJ&!$;C$!#<F%JMO2QIr!#680!#<@%!$;41!#<C%J!$qF%JN!$;&3!#<M%!$:w'G{QIt!#9y%t!#5p3!#<N$Q!$:U-DQ!$:K5D!#f,2[fEQH1O2fE!#5\1!s=%SJOeQJOQ6!#<9&Q6fQI7O1SJP!v%&j!#9?&8Q2S!#;R%O2QIz!u~1!#;k%!#98%8O2SJQ!v10!#;I$SJR!v1&R!s6$!v1/!#;k%3{!#;h%2SJS!#Y2&NQJ!+1'%J0!v<4!#;i$!#;U&N!#9-%T!s7'M!vC2!#x8$QJ2!vC,n!#;;%Ufn!vF2!s@'VeQJVQ6!#;P&!#WJ,@!#6P%SJ!$q-%fq!vQ'BQ2S!#:t%O2QJ7!vQ1q!#VA'2H!#;b%X!vQ0!#;5&!&9>%JY!s6$!vQ/!#;?%3{!#V4%2SJZ!#<c&HQJ!1D5%J:!vQ4!#;K$Q!#Uz+SftQIJ!yg4!s;&!ua&!#?P&[!vX,uQIRO2fu!vU2!s=%SJ\eQJ\!#<S%C!#<S4D!#<S2D!#<S0!s5%SJ]!#<S3D!#<S5]!vF&]!#<S3!#<4&^eQJ^!#<S4!16K$SJ!%|@%8wfVQJ_O2QJ_f!%Am%ftO2SJ`f\fXfW!#<P:sO2SJa!vC&b!#<S~!#<Sw!s+$mi3n!#<Y%!$l<$n!s+$!#<Y2FEQ6jf4QFHf:!wK/2[!s;$O2SJc!wU&c!$|B%Q6jfYQFM!$,P$!sW-!#RG%Jd!sW&d!$Rq%!sW&Sf<!sW5SO2SJe!sW&e!#}-%QCif!#m/$f=!#=w5UfzO2O2SJf!#<w'7QJfO3SJgeSJhQJg!#=w/W!#=w0i!s\+VQJiO3SJjeQJj!$Ue+!014%Jk!sO+XQJkO3SJleQJl!2UH$!#;{$Z!#;{,[!$xQ&Jm!#<T4!$y]%JnQ8[QH|!#<W+a!#{o/!s+%SJoQ73!#m8&8[!sT&F!zV$pQI0!t+073f=!$Qh%JQ2!/P$$JqQI!$[L&I!t]6!#|Z%JrQF!/uM&GpO2SJs!s['!ta4tQ6`!#R`&CmQJ!3<+%QJM!#>dC`!#>d$FA!#5{%G~!sY3!#>l,c!#>l?H1!sa-!#>i%t!#>i-t!#>i1v!#>i9!#<#$Q6fQHmO1SJ!#>q&F!#R8&nQ2SfF!#Q?%Q2[!s2+!#8J-F!#QM'2H!#Qz$Jv!{I0G!#<3%!%gr%Jw!#<g%!si&FK!sH&Q!#R#%!}$$x!#8J&|Q2[fH!#<`%y!#8T%y!#8T3!sH%Q!#Q?+SfI!#<:$!#8T0!s;&!#<A'2[fJ!$58$J!#8F1!s=%SJzeQJz!#Qd$I=O2Q!#l''!#QN'@!#QN%!#ky'!s2%SJ{!#QQ3@O2Q!#kq1p!#;w%!#>o%J|!#kg3!sH%Q!#k\'!#kR$q!#<A%!+NA%J}Q!#Q;5!#PZ0SfrQ!#k:5r!#<02[fsQIJO2!#Q#6!v2$~eQJ~Q6!#;z&QI!vm&fv!v2'QQ2SfvQI!,W8%[!s2&SK0!v21!s=%!#>x&QO!%4L0wQJAO2SK!#Y1%K1!s6$!v:/!sH%!vW$A!uw$!vB&J@Q2[fxQJ@O2SK2!vB%K!#t[4!sH%!uo&J!#A7$!vM,yQJa!vM4!s;&Jb!vM,zQJ`O2fz!vM2!s=%SK3eQK3!#>y%H!#>y4I!#>y2I!#>y0!s5%SK4!#>y3I!#>y4K4!vJ&4!#>y3J!sn&5eQK5!$|tN<3!,In-f1QILO4SK6!$scC!%,bR58!%,5%!#p>Y5>!#p>05>O8SK7!'[Q[!vB2DhQ5EQ40Q;WQDT!v{%IQCx!,Ew$J!,FC%K!%-?+!#7J&!#p@<K9f0Q1Jf[f~O2SK:Q8wf[!xf&!&Yc%K;O2QK;f!s:$@f]f{!2\m%dQ1Jf~fZO2ei3o3H2!#@t$oi3p3H2!#V\$pi3q3H2!#mp$q!s+$!#CK~!#CK2!#C9S!s+$ni3r!#C?%!%0b$r!s+$!#C?05Q1JQI^Q2S!$/f'QCif8f[QF]f!#ok6Vf{O2O2SK<!#@d'8QK<O3SK=eSK>QK=!#Ak/X!#Ak/K?!s\+WQK?O3SK@eSKAQK@!#An+!$?8$SK!#Yn+YQKBO3SKCeSKDQKC!#@d%i!#@d$!#A='FtO2SK!%&j/Q6`!#B,&KF!#=q%`O2SKGQJ!,LD'Sfb!$-Z/!s+%SKHQ73!$/G&KG!#A@+G!,Lk1Q73!#m3&8OQJsQIp!tR3!$>^%K!#3h%fbO2SKJ!#A4+2S!$-;%!tR3KQ6`!#W6&5J!tO'vO2SK!sb'Is!#ApCa!#Ap$KJQIw!sQ1!#Ah,d!#Ah@n!#Ah4u!#Ah-u!#Ah$H5!ur1!#A#&Q!#VA'G!#VA/G!#VA&Jw!#:t0!#@_%!#V6-J!$m;%Jy!#V+3!#@J%!#Uy-2[!#@8%SK!$8H%KM!#:Z3!#@Z3S!#@C%!#:O1J!#U|4KQI=O2fK!#:O1!s=%SKNeQKNQ6!#@X&Q!#Uf'p!#Uf/p!#Uf'!$381!#@@%!#U[-J}!uv&}!#UQ3!#@6%!#UF-!#V1$HO2SK!-u;%KO!uv4!#@F3S!#@/%!uv2!s;&!#UB-t!#UB$t!uv2!s=%SKPeQKPQ6!#@D&!#Xq,Q!t&$!$6@'!$oS&JAQ2S!#?s%O2QK1!v-1!#@4+2H!s1%!#=F+2!#=F%2QJ!#nF1!#@&%!#@\%!#@j,aQ2[!#?m%SK!+BP%KQ!v>4!#@73S!#?x%!v>2!s;&!#A:%`!sD$SK!%N6'[f!$2#&uO2SKSO2SKTf{!vY2{Q!s@%UeQKU!#@z%I!#@z4J!#@z2J!#@z0!#@2&V!#@z3J!#@z5V!vZ&V!#@z3!18{$SKWeQKW!#@zB!#@Xu;N!#@XI!&s$,!#@<$X!#@<s>k!#@<&DUQ!#@+PYf0Q1Jp+01Af\!#\>$\!wp&M!w$&ZO2QKZ!#@&$\f^f|!#@+'K!%7U%o!s+$!-Ar$!#?i~!#?io!s+$!#?^;2S!#nH&HzO2Q2Sf9!#n%$!|u%!#Xj%1>QGj!|R&!#md$Q1>QFtQ1>QHd!zQ1!$z@1TQH7!-So3!+#J6;IO4SK[!%F?C3!$j__!1/y%!$jT3!3>L$!%>4V1J!&[+$SK\!#Ga$1O2SK]!#6V%3f4O3SK^QK^!zm2!zs8f0f4!37l%8fH!$Nz%!37d&5f!&G`&>f!+rM$!s=$!#p#+f0!3$]$O3Q1Jf7f1!#ID&7!#7O&!-h$%K_!sG%5O2O2i3s3HqhpB113si3t3Hqa!s3$ti3u2Dx!s2$ui3v2xqpB013!$+g&@!tG'sf5O2f3!tG'6!5CT$Jf7!s/$!u#%7!u#,!$H|'~!u#$5O2O3i3w2h!t,%wf?f8fK!%rl&!$YF+{f8!uV,!se$!4?w&!s%7!zG27yQ8_!-e&94R!+8d+!+8a=!17U$!#P]$c!33Y'!vn$!+/;$Ka!%#EC!$r;?J!$vG,<Q4{!33@L!${$D!s},r!s}j}!s}0!-qk,!#RRYA@!t?D!%Yy/Kb!#S#-@!$t_lQ!yi9!}:%Q1wf6f2O!%p+'f4Q1w!|{%!s9+6Q1wf8!{x'IQK_Q?OO2Q!5QC_!$pd%f0f1fifFfjf7f9f8f2fCf5ffO;!#33$i3x2PQpB213xi3y2D!#:6$y!uR$!3-x$t!s+$uf6f0f>f8f7O9i3z2Ex!sP$zi3{2h!#94${i3|3a!%YF%|i3}2x!s?%!#9e$wi3~2a!#;Q$~!s+$!31y$s!s+$!#:a$!#oe33yi402DapB214!#T~$uQ8wf1fPO2f0O6i412H!tZ$4!&mh$!/lM&2[f!65P%fMO2SKcO2SKdQ8wQG[Q7`O2SKe!#Ds%eQ2[fRQ!sI%fO!29E+Q!sW+2[f_!4Kw&K!1;f%KgQ!sT&!tf$Z!s+$!yW$3!yc$3WQGJ!%KC'!te,!%sc$!t#$L!%KP0Q9;!sS$!%H&$K!39M%KhQ2[fN!-td+i423H!w-%4!#XL$Hi433Hj!v?$4!&rj$!vu$27i444Hpow!s@$4!s:'52_HpB0145!s+$4!'1QA!4M}$!342$o!sRCfo!&rP,o!&r\5!s0-!yr$U!s~%!{u$^QE]!+x]4!&:j-4O2SK!62%&2^QKiO1SKjO2SKkO2Q1vQKj!&:j<!&:Y%K!6G$%if8Q2[f8!s7&!&:j7QE^O3QEWQ1>!tW06O!&?p&vf!/RZ&Q!-Fz2!sS'7O2!&?R%vf1!sS&!&?:3!sT+9O2!&9c$!6o+$!sT-!&>^>1if?Q2[f?QES!uU'>Q2[f>!s7&SK!-=I$KmQ!'V\3!,y|/!&&v+!%Pg%K!&U>$Ui463HchpB1146!&<}-!u1+8O2Q!&<k$vf2!'E7&Ko!&<I=!tt-P!u,'=Q!&1+$P!w\+!,zhA!sq$f?Q5}!ux&iO2SKpO!0'B+Q2[f@QE_!#]m$qf@!0&0E!sM%!0&/kKm!,|?0Kl!,|?A!uL%A!u4&A!u4$SKr!uL2BQEaO2SKsO1SKtfB!uOG!sM$!1/W|f@!w5&i!xn%u!z[%K!4g0&!,~,/KufrO!%,b,AQKr!#q=$!%VZ&ifBQKsO!/Pd-ifB!ur%>!/_<$Kv!,~F/!&/\-}!4T@%K!s:/Q9;fP!#6i+!,IB%Kx!$UI$!#<V&!&7@,!tg$!wL%a!}F$!tn,Kv!sG$IQ!0Fy$DQ!&0H$9!{4$!t%-!&7N1!|B+>!&7F%SKyQ!-NZ$eO2SKz!&7-0Ky!&0s-Kz!&3@7!sv$?!&6~&!&1K-vf9!s~$!&3+-1ifEQ!&31$!#]i$!&2\,!u?-!&6T%!&2c1!t9$AO2!&6K$!t91<!t9-!&2V'!sW$DO2SK{Q>D!&2Q,!s6$O3!yT'!-Pz,1f0!sm'3{!#ME$!wa%SK|Q3{!sF&!sU+!sG$!sU$SK}!#Y>%K}Q3{!+K1$!s8%g01c!5hA%!4_FEK!%gO&K|pB!4_F,L0f0f@Q2!4X0$!5l3$eO2QEz!u_&G!&4#,AO2SL1!/I{&!#k5,!sP$HO2O1SL2!u@&>fBQL2O3SL3eSL4QL3!#kf/I!#kf/L5!s\+HQL5O3SL6eSL7QL6!s\&7!$7f'fJQ7JO3SL8eSL9QL8Q6`!%ei%SL:!ty&PO2SL;Q!&3_-RQ!&3U5L<!sd%F4O2SL=QL!62O&F8O2SL>!se/Kc!se5?!#ik5IO2SL@!&4<+JO2SL!$+j&F4!si3B!#j'/L!$[Z3LC!sG&L>!#G^,WSL!'[h&!ub$E!t>,!#}&+FH!t;3F!t;0S!t;5G!sG&Gc!t;1HQ73!3^=&L!#md&dO2SLJ!$--/f!sI&K!tH3LQ6!&2q'LMQ6fQFR!#ea'Y!#RN%FSQFTO2QJe!#ay+SLN!$6@&O2SLO!uR'!s4$P!#b/+F!$?F%FY!$|@/SLQQFK!$aW&LR!sI$X!#ei-F]Q2[!$|:&L!+}&%LS!#ei/SLTQFP!sK+UQF!,GY&Ib!#eh,SLVQFV!$bH&L!&40'`!$$&/!%am&f]!s^,X!#ea%!s@%SLYeSLZQLYQ6!&1?'L[Q!%3w'!${l'nQFoO2QJ!$`9,SL\Q!${h$nO2SL]Q!%3h$KE!uc$t!$6o/SL^!${X$FsO2SL_Q!%3[1!#tO$SL!'?I%L`!v42a!${]%!sK$b!%3a/c!$6&$!v;/c!${`%pO2SLd!$|6,[fdQGs!'f$$!sS'e!v0&!s@%SLfeSLgQLfQ6!$Lo&SLh!$x:+r!#hk-fr!#hh+!s2&SL!4\k,SLjQ6j!s@$!&2+$L!%e;,L!w3$lQ3{QL!$;R$O2SLm!$/m'!st%neSLoQLn!#8=&!&2+F93!&1N-f3QG!43$/!&$~%3QG2O4SLpO4SLq!#iTZ;!&$J;IQ8@O7O7SLr!#VJ'!&1=Q!&0[6cp+01!1|$$Ls!s@1Q9;fu!&0[%LtO2SLuQLtQLsfrO4SL!#fj$dQ48!%3'}i47!$#}$65pB2147i48!s7&!sH$48i49!s7&7!s7$9i4:!s7&8!s7$:i4;!s7&9!s7$;i4<!s7%7!#Qj$<i4=!s7&1!s7$=i4>!s7&2!s7$>i4?!s7&3!s7$?!u9$!#hu%i4@6heq_j!u1$4@Q!#<#$!#;O$!#;3$L:QL<QL=Q!#9r1L@QLBQLCQLDQLEQLFQLGQLHQLIQLLQLMQLNQLOQLQQLRQLTQLUQLVQLWQLXQ!#3p$L[QL\QL]QL^QL_QLaQLbQLcQLdQLeQ!}2%LhQLjQLkQLmQ!{e$!&1GO!#ip&!%bu-!-A+$f1QG=O4SLw!&1Dd!{=-!$|`Q@Q;KO7SL!47$+!&0g`!%<$'L!$C&%!{^+^fLfrfs!$N@'7l!%;f~!{V$!s+$!{/%!z|%:!s+$;!s+$<!s+$=!s+$>p!zV4!s8$@!+Ek+pO!&/_6iQ3|Q6q!#CX$y!#C6'CQLyO3SLzeQLz!#D3-Q7J!#D40!%oH'fIQL{O3SL|eQL|!{Z~!{ZX!{T=!#7UD!z[-!&0BQGEQ!#6$+:!yE~!yE^!y?'3Q!&/l'!&/b-1ifPQ2[fPQ>yO2O2Q!&/K,1ifOQ2[fO!sB&O!#Ps&DQGKQGMQGPQGQQGTQGUQGYQGZQ!&%c-!#KM'O!ya%}!ya/}O3SL~eQL~!#Jl&o!sE+PQ7oO3SM0eQM0!&7+;73!#FX%!#Fx%fO2SM!4l~-[f!09I$SM2O2SM3!#F{-!$y@$!$&,/!$y8'!#@=$!1m:&QM!$y13!$%o,M3Q3{QM2!$%g/!$T]&M4eQM4!zV&H9!+K~N!%d+D53Q57!%dl]53Q4rO3SM5!%do1!{fG!|}'@!s+$!xS$1O2SM6!#b&'>QM6!53@+!#mn-f0fZQFS!$g^$!%]>03|QFMO2fY!42=&!#>m1A!'}<$!#=o$Ai4B!s6%!#=n$!'Xq$!s^%!$$3,!#6-$4@!t40?WO2!%\5,!s;&VO2SM!#xp$!|&'VQ!%JX$4O2SM8O2SM9QH!2?'%HRQ1ifUQ!%Jd$!':o$M:!|3'3f!,yp&!'%%'!t/%;O!+-%,M9!%KT+!sb,!%KM&?VQ!%\A2!w2$Q!|_$M!$An+KQM<O3SM=eSM>QM=Q!%2'$!%1g$I]QI_QHxQ!%Jb7RO2SM?Q48Q71QL!4;#/SM@!#QR/U!#QR3MA!sG&Hy!xW-WSMBQIeQIfQIgQIiQIjQ!%-v$!$['%MCQ!%-q'b!#|F&pQHeO2QG!4~0-MDQ6j!$A$&MEQ!%-[-Hg!#Pk$Hg!%-N/SMFQFK!%I;&MGQ!%-I-I3!x%%I3!#MK0MHQFP!%I&&MI!%-E/e!$p^$!#MK,MJQFV!s>&SMK!%-H/fQG{O2ff!sS,L!~s&!s@%SMMeSMNQMMQ6!%X5'MOQ!%-F'!1hs$jQH1QHlO2QH!#4,,SMPQ6j!%X6&MQQ!%-3-H!4b]%Ho!%-%/SMRQFK!%We&MSQ!%,|-I!'9;%I9!v-2TQFP!%H[&MUQ!%,j-l!$AU$!v-/VQFV!s>&SMW!$[<,[fmQHNO2fm!sS,!#S]&!s@%SMYeSMZQMYQ6!%j]'M[!#7<+{!#7</!'B_'Hs!v5/\Q6j!sB$!#PI$M]!v5-!xu$^QHtO2SM_!tK&!1Z6$SM`eSMaQM`!#GZB!#G'D!%DeD!#G'D!#Fd,!%DIaMb!$nG,f!2x_$SM!4;w%MdQ8wfNQMcO2SMeQMcfNQHNfTfPfO!$n@-I~!$n$&!#G'~!#G'c!s2$!%B34?VQ2S!#6u%O2QM;O!%'++4Q!%A[2iQ3|fR!#6W$!$l4+LQMfO3SMgeQMgQ!%&R$!%&6$!%@0$!%&63S!%&68I`QIc!%%g%D!%%g$!&BI+[f:!&BI99!&BI$8P!%l[/;!%l[5!#8$/GdQGeQGfQGh!#84%\!%%L%l!#JM%!#5s$h!sh1!#89,_!$O#9K!%%L3p!#Bb-p!$Nw$Ll!u?1[fA!$<]$!%[Y'!%4r&!%[Y$B!%[Y&2[!s2&SMi!#BT0!s=%Q!%[X-!%>6$nO2SMjO2SMkQ3{QMj!%[b3!sK%Q!%[W-2[fD!#9K%!'${%Ml!$H~3D!%[a4E!vW&m!$I%1E!%[a4F!#9C%nfF!sP+!#4&$!s@'oeQMoQ6!%>#&!}#${!#eV'k!v@&I|QI}O2QJR!v/1!%$b+2!$Qg%!v7+J0!$Km%0QHN!v&1!%$_%!$R4%!%[I,JQHL!#@e%L!v$4!%$f3S!%$L&Mp!v$2!$k\&!#DK&J{fo!uv2!$kU%MqeQMq!#aq$IB!uv%J8!uv+!#as&IEQJ9O2QJY!uv1!%$/+2H!%WK%!uv+:!uv&:QI!u@0K!%$+&!$R4%!uv,IJQ!$Q=$JO2SM!%E}%M!%E}4t!$Qr2S!$k:&!u}1!$kO&S!sN&K0fv!u}2!$kH%MseQMs!$N`%D!#KY0p+01EQ!$N`1E!#;I&J>O!$NS2E!$NS4!%<~$?O!$NK,F!#8U%teQMtQ!#8y/p!$j1'SM!$Z1%8wfWQMuO2QMufWQIQf]fYfX!#8v'IT!%#s~!%#sI!#9=Ti4C!#a'%4!s7$Ci4D!s7&!#bl$DpB!#9_A!%=e'4Q!%=e$!4H2$M8!#9_,8Q!%=52iQ3|fS!#9_$v!#9_'MQMvO3SMweQMw!#w=/T!#Z//Mx!sY+SQMxO3SMyeQMy!sY&LK!sE+UQLKO3SMzeQMzQJJQ!%<`$\!&UM%k!#9w/^!#9w9]!&UB%l!#9w/_!#9w6!sT%e!sT%!%#j'H!5L4273!#:^%Q45!%?6/=!%?69<QFXO2QHHQ!%UP->!&}5%!sT0!#LL4X!#;>%IQHb!sQ1!#;3,[!#;39J!$eR+!s;$!sx$_O2SM{Q48QKGQI6!s{/SM|!s~0b!#MF4}!%>g0!%#\-!sF$~Q73!#o6%!#<A%s!$~|1!}L%!vE3!#:n&Q6fQHf!#6C'!#3C&GsQMm!#<N$!#:I$!#6J0!#:]%Mh!#3=+M!%#'%Mn!$gr/QFK!#:^%Q!%U3%!%}P,xQ2[fG!#M,$N!%;[%N!%;[4G!%Tn2Sf!%o-$!#6B1H!%?A2[fI!vQ$fI!#6I1!s=%SN1eQN1Q6!&5i&Q!%Q&'n!#9C&=QMpO2QJU!uw1!#:T%!%Pi-J!%pr%J{!%P_3!$e\&!%PT,J!ww&J!&U=4!$eS&!%P<,!$e8%!ue1!$~]2KOfr!u^2!$eZ%N2eQN2Q6[ft!%%:1u!u^'@!#:8%!%%:'u!%n55u!%%77v!%%7$N3!uv%N3!%%73v!%%77w!%%7$N4!xg&4!v$4w!%%74x!%%76x!%%74y!%%7$y!v/2!s=%SN5eQN5!#PO$J`!{l%KRO1SN!$T+&!#PT&KS!#PT$K!$?n$KT!v01!s?%!#?;%KSO2SN7!v;0|!$I/%vO2SN8O2SN9!vE&9QN!%/m1|!s8$!sC$!%/m%N:!vP&!sk%wO2SN;Q2[f}QN;O2SN!2|O%N<!vZ4!sH%!v/&N;!vP$SN=!vh,~!s{&!}3$>!vr4~Q!s;$!sf&!':3$SN?!w$+p+01!0jr&yO2SN@O2!s:$!w81!sM%N@O2SNAeQNA!#@G%M!#@G4N!#@G2N!#@G&!t<%!0dq%NB!#@T3N!#@T4N!%Ef%N!%X:'!t]+!5Jq$SNCeQNC!#@\4!5Vd$SND!#@\'`QNDO2QNDf`QN@fffbfa!#RT-N?O1ei4E3H2!#>H$Ei4F3H2!#>f$Fi4G3H2!#xx$GpB!$e#~!$e#G!#SYi4C!s+$Di4H!#A=%!#|r$Hi4I!s7&!s~%IpB!#ANJ8!#AN%8!#44&!s2'O3Q6jf4QKc!%C&5KcO2SN!#IS%NE!$7K%!$37$HP!%C&5HPO2SNF!sW&F!&2-$!%C&&;!%C&6!|{$!3WW%NG!%q,&!%C&&>f=Q!%BR2iQ3|fWO2O1SN!%zp'fQQN!|V$IeQNIQ!%#c$!%#=$JnQ!%A%$`!#@M$KG!#@M,[fb!#@M66`fa!$i<$FA!%X^,Sfc!%X^6JrQJtQ73fb!#BT$KJ!%C@/d!%X=673f@!%${$5J!%${+M!&ol3`!se&QLJ!%$k/f!%$k5Q6`!#TL&>U!%$h+!%U_$pO!#C&D^!#C&$8[QHj!sQ1!#B&,a!%Yh@{!#B#0!t$&e!t$%M1!#7x%HN!t[3!t0-h!%$B@J!t0273!&,H%!sG%fy!#C-$M!$j?/Q6[fJ!%Bu$!%Bm'K!#f_&nQ2SfK!%Bm,K!%Bm5!s:%Q!%Bb1L!#ep$NJ!{%&J!%Bb3!sH%Q!%BW1M!#ez$N!6Du%NK!#9^3M!%BW4N!%BW6N!%BW4O!%BW$O!#=:1!s=%SNLeQNLQ6[fs!#@C1t!#@C/t!#@C,t!#@C5t!#@C7u!#@C%M!v/&M!#@C3u!#@C7v!#@C%!'##%NN!v/4v!#@C4w!#@C6w!#@C4x!#@C$x!v/2!s=%SNOeQNOQ6[fy!#@C$!#@;'z!#@;/z!#@;&2[!s2+!v//!s:%Q!#@71{Q!#@,$P!v/&P!#@,3!sH%Q!#?z'!#?p$|!#?p%!%$U%N!%$U4!sH%Q!#?b-}Q!#?X5!s;&!#?J,f~QN@O2f~!v/2!s=%SNReQNR!%o^'!uL$!%'p'K!'OX$O1SNS!#?J+!#a}&N8!%oq'N!#9c&!s5/!#?G1B!#Bx'2H!vF&T!v\/p+01C!v#&!5`$%NU!s6$!v_-!sK,!v\'HO2SNV!vm'!#B4&D!u~$SNW!vp&W!vp3!sK,!vK-!#[1%N@!vv3!s>-!sQ%N!%Fd$SNX!w/+p+01!1$i&zO2SNY!#CS$F!#CS4FQNYO2SNZeQNZ!wB&G!sa%!wM$O2SN[!wO/N[!wO&!wL,H!wL&!s\+!}A$\!u;&HQN\!wY-!s5'!wY2!s=%!wY'\O2!wV3I!t,,CO2SN]O2SN^!wC&^QN]!wc4I!s;$!sF$]Q!#Q^,!sn+DO2SN_!%-h'N_O2SN!$G=%N`!wm7!sK%!v$'_!v$$!wx0K!t+,EO2SNa!x,7KQN!5nG'QN!%_|%Nb!x,0L!so,FO2SNc!x0%L!x05LQNcO2SNdeQNd!x0&Y!#H]4Z!#H]2Z!#H]0!5mY%Ne!wa4Z!#H]5!%]v%Ne!#H]3!5ng%NfeQNf!'IRV2!$>|/Ng!$GTs58!$GT%!#vk'!%Jq\Q!%Ig&lp+01PO2SNhQ8wfl!vt&!5h{%NiO2QNi!sL%Qfnp+01M!%Im,!sc$fkO2ei4J3H3!#K1$Ji4K3H3!#K1$Ki4L3H3!$EI$Li4M3H3!$-w$Mi4N3H3!$/<$Ni4O3H2!#Im$Oi4P3H2!#J$$Pi4Q3H!#JA%Qi4R3H!#JT$4R!s+$E!s+$F!s+$!#LF~!#LFI!#L4`!s+$H!s+$Ii4S!#L/%!ss%Si4T!s7&!s~%!&VB3!#L@'!%2{&[QF>O!,u7%!%}K%!%Kb&Df>Q!%K22iQ3|fX!#JK$j!#JK'RQNjO3SNkeQNk!#fa/Y!#fa/N!0U#&>fXQNlO3SNmeQNm!sY&G!%fl+ZQGiO3SNneQNnQKFQ!%JF$!#Jc6[!#Jc86`!#KQ%QKJ!%|C+2Sfd!':#%!sT0KIQKKQ73fc!#Jc$!#Fx$cO2SNo!%g%,[fe!%g%5Q73!#xU&L1QJpQMk!tY3e!%fs-eO2!#Jl/g!#Jl66`!#x,&>vQ!%fi'M!%gF2!#K;-M{QM|QM}QM~!#JE%f!#JE$!tE%g!#9|'H!5|Z1!#JL/i!#JL?I=!sa-!#JL%z!#JL-z!#fT1|!#fT9K!%Kw1!&P0&!%Kw$L!%Kw&NJ!#DB0L!%Kw4N!4&A%NK!%Kw3M!%Kw7!#IX$SN!4ft%Np!#D83!#Iz3S!#Ic%!#D81O!%Kw4P!%Kw$!&Nk5=O2SNqeQNq!#cg%!%Kw/!#cg'BQ!#cg$!$m4$NM!#c`3!%Kw2N!#{>%NN!%Kw3v!%Kw7!#IG$SN!#x[%N!#x[4!#Ii3S!#IR%Q!#cV3!%Kw2y!%Kw$!#cV5RO2SNseQNs!#cV$!#IS$!#Fr%!#cN'N!xn${!#Fl&NP!#cN2!#IR$!#FT,N!$gj%NQ!#FG2!#IH'!#F9/!#I6%SN!&+&%N!&+&4!#IX3S!#IA%Q!#bZ3@O2Q!#Ew1@Q!#Em&!#bB8YO2SNueQNu!#@c%!#I+%!#E`+8!#E`3C!v=';!#@s%!#Ho$O2QNU!#@f3!#I3+2H!#e4%!vK+W!vK&W!uY$!#E/1!#H{%!vH&!#E/+N@!uQ&!#Hn$SN!$tb%Nv!#Dz6E!v43!u#$!#H^$!#Db4!s>&!up&Y!#EP/!#I'-f{O2SNw!vw%G!vw5GQNwO2SNxeQNx!%i:'N\!vw0\!vw4!%iJ&N]!%iJ'!#H@$QN^!vw4!#HG+2H!s1%!vw,`!vW&`QN_!vw4!#H,%3{!#H&%!vw+a!u[&!#G`$SN!%s?%Ny!vw7!#H,%!#Gw+!u#$!#GM$!vw5!s>&!up&c!vw5M!#HX+GO2SNz!vz%M!vz5MQNzO2SN{eQN{!vz&Z!#HX4[!#HX2[!#HX0!#Gh&|!vw4[!#HX5!$1{%N|!#HX3!6=A%N}eQN}!#HXB!#H6u;N!$hd&N~!#H9+!%Rn[Q!%Qt,Rfm!#l:$m!vR&!618%O0O2QO0p+01Qfmfop+01N!#H6'Nh!#Cd$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#GF~!#GF~!#GFI!s+$S!s+$!#G0D!$?f%!#G:$!+-0%S!$?N&!#8R$!$+z$!s3,S!s3%FXQ1>Q73faf0!#Et$;W!#A7+c!'9[-!{[&!sR$1!sR%DT!sR/3O2SO1!sU5?f2!&'R$5E!sU,Af4O2!$--5[fdf3!$%i%?!$%i'!'U~%f4Q2Sfe!+h6$Q2[!s1%SO3!#<W0!s<$!':t%!t?+ff5O2!2l^$O5Q3{QO4!';1/FK!sI%Q3{!8:f%!#5>$f6Q2[fgf6O2SO!,ig%O6!#<e3!sG$!t|&!sD$3SO!&p5'Sfhf7!#<p3!s:%HB!#5/'fif8O!'T|5f8O2SO8eQO8Q6[fFf9!#8g,!8:3$3SO9!vL+!%j_%f:Q2SfGf:O2SO:!vO%!s4$!vL1!2I}$3{Q!5ki$!vS0!87n$O!#=$%O;f!#@31!sF$Q43!vI&<Q2[fIf<O2SO!#{|%O!#{|4!sG$!ty&<!u3&!#c>,Jf=!vI4!s:%!sY%!&q[%O!+GD,Kf>O2SO?!%k24!s?%@eQO@Q6[fof?!vY/?!sq&A!vY+!%kB%f@Q2Sfpf@O2SOB!vY%!s4$!vY1!s9$!vY&@!vY2qfAO2SO!&r1%OCf!&&31!sF$Q3{f!&&1-!%9\$rfBO2SO!,bM%OD!v`4r!-h[+f!&W^%OE!v`,s!0bu$!v`0!s:%!sY%C!sY&F!v`,tfD!%kq6fDO2SOGeQOG!-Y]8!#:V%!%WZ1!'ZY'!t5$HQ4I!%Wh3SOI!#\_8`!622'8d!62$-SOJ!5dk8cO4O4SOK!'XMZ!'QqB!0Ic%OL!%U1$OM!$UG+!-^VX8?!s{'!sx&N!'RD]!t]Fz!'RBC!t]1O!t]~jQ!85$B!/w6$!t]-P!t]H!x4@r!'Tt3!2cy%OQ!%[cN!uS/!t>?=9Q4sQOQ!'Q5/SOR!%[If!-d&0SOS!}N?!#4H$2O2SOT!0N[$3{!2[D$!#3T'?JQ1If9!s?%!+J-,!#<,$f;Q3{f4!'Oz53!#6#%!2[e$OU!%d&%H!#w8&=HQ1j!1Og%OV!#3^&!s+/SOW!s;2!%\TG!-eI0SOXf0!#6s+wfFO2SO!+fS%!s:%S!s:%Z!s:/v!s:%[O2QO[QOZfHfFQOYfwf5f;fAfPfY!1O,+!uF$1ifv!s`%EO2SO\O2Q1jfEfGO2!'MG&!$2l~!$2l2A!s+$!$p+%!tq,aQ2[!#CQ$!tn%0!%aD%73fbf1!#b/$!#C;-d!#C;$]!#C;4bf2!sU%!#C;-d!#BM$^!sU5@f3!$->$=z!sU,B!#BQ$_!#Cj4Af4!#<v-!8PM%!#<s&!#y7%f5Q2S!sk%O2QO_!#<j0!s>$Q?i!#<c/C!zL%`O2SOaQ3{QO`!,DY$!s^&FK!sI%!#C^%!#<f+7Q2[fDf7O2SO!3&7%Ob!#<f3D!#C81SfEf8!#<Y3E!/#++f!&qu%Oc!#<Y+Ff9O2SOd!$\14!s?%eeQOeQ6[fjf:!vC/:!sq&f!$\<2f;Q2Sfk!#Bz$Q2[!s1'!vL/!s9$!~n&;!#@81l!#C7$!#e:%O!60S$!vP-!sF$!#Ce%!vP,=Q2[fmf=O2SO!%ap%Oh!vP4!sG$Q!#C2+Sfnf!$#|4!s:%!uK%!$@T%O!$qc'!#C<%SOj!$\c4!s?%keQOkQ6[fqf!&^j-!8:G$3SOl!$\n2fAQ2Sfr!#Bq$Q2[!s1'!vP/rf!&+|'fA!vP2s!#C#$!'Ok%Omf!$-U1!sF$!#CU%!vP,CQ2[ftfCO2SOn!vP&n!vP4!sG$Q!#Bz+Sfu!/\I$!vP0!s:%!uK%D!u]&!%CZ&O\!$],4!#4d$peQOp!#9#>!#Bs,!#B/[!#AWG!#?K~!#A&$!#B41!#<lv!vh@!#<_+5!#<_:7!#<_/!#;Uf!#;R-TfGO2SOq!#;>-w!s:%r!s:/x!s:%sO2QOrQOsfJfGQOqfT!#;R%RfZ!#;R4SQ!#<?$jfFfI!#;I~!#;I;!%+C0!th,>Q2[f>!,@j$Q1jf1!#@$%73!#Wu$QNo!#:r+O3!#:i4cf3!sL%!#:i-e!#A9-!sR,!#:f$L1QHwQOa!sD06!s[&Q6fQHD!#40'!%~p%f6Q2Sff!#:;$Q2[!s1%SOt!#430!s<$QHG!#4+/g!#:E$u!#4+%uf7!#4+0!sF$!#:s%!#4++8Q2[fh!#Bn$!#iy%O!#iy3!sG%Q!#:M+Sfif9!#4+3!s:%O9!#7I+jf:O2!'Xm4!#Vz$weQOwQ6!#VM%!#7F+!$RO$!v9+!#iE%f<Q2S!#U{$O2QO!'%#0!#V;%!#7=$<!#7=1J!#:+$!'0l%Oxf=!v71!#VD$!#:Z$!v7,>QO!3+Y%O?!v-4Kf>O2Q!#:'+SfLf?!v-4!s:%OA!v-,Mf@!7C^$!v-0!s<$SOyeQOyQ6!#9m%!v-,A!v-1!-e<%fB!#U&$!#vS$O!'7R1!#9a&Q!27K$!v-,O!$`z%OnfC!u}1!#9X$!#:/$!u},DQ2[!#9M$SO!'3c%O!'3c4!#9n$O!%V=,vf!$^44v!'q},!'J=%O!%,C&OYfw!v52!#I+%|eQO|QOSQ!#IJ0xfHO2SO}!#4b-U!s:%~!s:/y!s:$P0O2QP0QO~fIfHQO}fx!#4v%Qf[!#4v4wQ!#5c$jfGfH!#4v~!#4v<!&;B/!th,bQ2[!#HT$!tn%!&43&!%96%j!4;a%P!/\Y+f0!%mL$O2O2SP!s]$JQP2Q1ifdQO^O2SP!#:#%!-@<+!so%6O2SP4!so+Q1jf4!s;%5!%:$+!sc;4O2SP!7k{+QP5!sf%7O2SP!'6<%P7!%nL,D!,uI%P1QP!$b6%P4QP6O2g03Q2SP8f5f6f3Q73!#Kg%P9QLJQ=zQO!&Oc/SP:!sJ%!tQ$;QLJQHw!{e't!#7T0SP<Q73!#KY%P=Q>UQ?!-k7&O!'DX2P>Q6!#Jk&P?Q6fQO7!}M+!&y;%f7Q2S!#J0$O2!si$!{<'SP@Q6j!#Jl%P!%gw%!s3%B!#4^/Ef8O2SP!#aY%PCf!$IC,SPDQFK!sI'E!#7h%!}e,9QO!'mW%O!'mW0SPFQFP!#Jk%PG!#7L+O:!}\-SPHQFV!#gC%PIQO!#y]&O;f!sK-J!}X&!#g-$PKeSPLQPKQ6!#JT&PM!v<$=!v<+m!v<&=Q2S!#It$O2QOh!v</NQ6j!#JX%P!%gL%!#f]$!v9-nf>O2SP!$LW%PPf!#~/,SPQQFK!sI'R!#7j$!v9-?QO!+oq%O!+oq1PSQFP!#JT%PT!#7W+OB!v90UQFV!#f{%PVQO!+pA&OCfq!sK,W!v9&!#ff$PXeSPYQPXQ6!#J=&PZ!v9$E!v9+!$Rq%fCQ2S!#7'$O2QOn!v9/[Q6j!#JA%P\!v9&C!v9/Oz!#7|%z!9$g$!s_']QFK!#7d%P^!#7u%!v0,EQ!#WW$JQO\!v02_QFP!#J=%P`QO!%=i,wfF!#8#/SPaQFV!#7S%P!#}^%fF!sH$!v@'s!$Rv+SP!7%D&!#E7$PdeSPeQPdQ1!2DMV!%<8,!2CqDQ1>QIN!2CT1f0fIf\O!,z{$dQ!2C7%!#89~!#893!&LO/SPfQP9QP:QP;QP<QP=QP>QP?QP@QPAQPDQPEQPFQPGQPHQPIQPJQ!}4%PMQPNQPOQPQQPRQPSQPTQPUQPVQPWQ!zE%PZQP[QP\QP]QP^QP_QP`QPaQPbQPcQ!wO+1!-r<V5!+;D+!-r<JSPg!t=&AT!-r37SPhf0fLfK!-+L+Q1JfJ!-r$'!wo~!woBO5QP8f6f4f3Q!wz~!wzIPgQ!vH$JfL!#E5$!vH'KfI!vH~!vHKO4Q1ifcQO1!&@~$Q!&0k'!#Rc$!&0V$ifdQO]O2f2O6i4U2E!$L|$Ui4V2E!$L{$Vi4W2E!$Lz$Wi4X1!$+&$!&@8$!%Tr$!&BtM!sb$!&Bn-QM7!#?U$`f1fJ!%SW%!%S+LM?QM@QMAQ!%R27MCQMDQMEQMFQMGQMHQMIQMJQMKQMLQ!%ON$MOQMPQMQQMRQMSQMTQMUQMVQMWQMXQ!%Lj$M[QM\QM]QM_Q!%KWi!%k\f!%KW,!#qDY59!9#m&eO!2HU'Pi!#ZtB;NQPi!+Bm+!&_hh>k!'j2%=uQ={!#4G'!s+5!#Z,<`f0QMdQ!%MK%fgfUfPfOfVO9p!}U&I!$nm$ff!&?I%!%MV~!%MVo!|$~!|$p!{z=!$\|6!%}g%1QLp!'rYD!$;-,!sH:!20b,?g!&_RZG7Q1IQ;WQ<!#kf%DTQ3{f!%gk&SPj!zNAf0!z?+Pp+01O!0rx&!#Dk'fMO2SPkQ3{f!%'`$!zF~!zFsO4!+1i0!s+$!3`N,SQ!&SG,HO2SP!0C~$PmQ!&S>,1ifRQ2[fRQ!sE'nO!&SE,PmQ!&S3,!sB&!tN$!&S3H!%p%,YO2O2Q!&Rq,1if!$T/%!sB%!t&+!&Rq&!s2$3i4Y4Hj6!$aa$Y!ub,!&Rj&pB0!s>$!&RdD46!1,1C!&R874!$t_$^QKo!2/$1@v!%j:%!2-},@!6\D-Knf!-D'&!sw0!,YF%!-_\+3!sL%4!x;%Ei4Z2!&&$%Z!s^,!6_j55!t+&!6_j%i4[1j!s]$!{$%f!s+$F!si,!-FNU!ud&Df`fbfJO!6_@2Bi!uz5Bl!uz-E:!uz7!-G#9!0>|&!-_H,3W!s+$X!s+$!xW$3!v2/F!ts%!5o@,!-$9<!5m`+P!%g+%P!,A3'!-$9=A!-$9'P!'s/$40Q!-$-'!s9%!{<%!-$-4A!-$-GA!-$-'PqO2Q!s'$!vq2:Lf4O!5qE0\!t>$!,YS,cQ9Af6!&M&'P!#o;%Pr!,&@$!wM2!vuA!5p]8!4<F3ZfYO4O2SPsO3SPt!w=6bg03SBSPu!8#j$O3SP!'e|$P!'G@%P!-048!uN0Puf4!8&A$!sa%!-0=2OO2SP!%M;&P!-0@0!sm+d!28R%Pz!s:-QPuf5f4f3O3SP{!s_&Pz!wp,!6H5,eQPu!:_u%!tV&|O2Q!s'$!{g54O6SP}!ww0`Q8wQ!-$:0Pu!:]K%!-2$%SP!#f@%P~!-$>$!w{Ki4\4e2_2pB014\i4]4e2_1!s4$!#Cs$Of!86s$3!xC,!wv<TWSQ0!wv+Q!zY%Q2!wv%Q2!wvEQ0!wv0Q3!wv'!wk+!s9%!w,+!wZ1Q0!wZ+Q4!wZCQ0!wZ0Q5O2Q!s'$!wDEQ0!wD2Q!$KU%Q6!wDQ!w<%!w4838!w4CUlSQ7!w4,!&X]$Q!%GW%Q9!w4F7!w41:!w45:!w4?7!w4,;!w4D7!w41<O2Q!s'$!w4F7!w43!1~Y%Q=!w4~!w43WASQ>!w4,!,fc$Q!$K<%Q@!w4F>!w41A!w45A!w4?>!w4,B!w4D>!w41CO2Q!s'$!w4F>!w43!$Ll%QD!w4l1^Q1<!s%$!#8p<\f[O4O2SQEO3SQF!w\6dg03XVSQG!vv%f1O4SQH!u&%!,_}%QI!w^7!vJ2G!vw%!:nT$O2SQJ!w`'!sX%B3O2SQ!+4T&!sD%!w>+>6!sr,fQQG!w>%f3O4SQL!sP&>6!sU+!w22G!:q^+!tI%MO2Q!s'$!#=]2bf4O6SQN!x,0!-4s5QG!:o6+!x/'!'>R%QO!-4y$!#8iL^2e!#8g$!#UH$!-},$!8=M$K!8=q%0O4!x='>Q1<Q!wp<YkSQP!wp/!#v\$Q!'ru%QR!wpFP!wp3!,?O'!we,S!we?P!we/T!weDP!we3UO2Q!s'%!wOEP!wO5!,ln%QV!wOQ!wC-M!s+$L!wI3n0112201!-K|$D11!6I3G1!6I382!6I30f0f=f;f:f9!8CJ$3Uf4f0f3O7i4_3E!-PZ$4_!/,07!#I%$V!#J--=Q1Cf9!-Ni/QfSf;O3SQW!-Pz~!-PzQ!9P55QW!-h<;{!5m;[QfSf:!5m;N!/#}$Dn!sf$!5i2'y!-JU6UfWf?!-JU0!-UA1f2!w9~!w9ef2!-`l;>!w8Y<E!w0N!#:11Tf!$i+$QXO3Q!-YG$2!/#&$!-IL>Dt!-ID/!wG$A!uM0!-Bu,!-D[-!3MK%Q!%4m,SQZ!'%7+QZ!s9%[O!-IL+Q[O2SQ\Q2Sf0!s3&!,Ok%gQQ\Q!s3'!-IL5Q!7~>%!s]%O!-D[8QYO2SQ^!tR-^O1SQ_O2SQ`O2Q1vQQ_!-ILCQ`!sF%!-IL'!s7%O!-ILY!zg~!zgE!x51!~6-[f]fDO3!zdP!//n/!-[9$:;O2SQ!/#k%Qa!19-3!-KY;Zf\!tN$!-KY-!z:$D!z+9!8Qy%Qb!z+/c!xX-c!s9%d!z++3QQdO2SQeQ2Sf2!s3&f!z++eQ!s3'!z+4!s`%!{J%Qd!z+=bO2SQg!tR-gO1SQhO2SQi!z+&h!z+=3!t9&i!z+'!t@'i!z+J!#5Y~!#5YKQ1Df\f^fEO3SQ!:d@2!vy3HQ2g!4dL$O!0eD;!sY3!#B+$!z`5!#5T2Yf!4bF$QkO3Q:IQ1!-]T0^f`fG!-]T8`fb!-]o+!#8-0!0gmEg!0em%!uGM7!uG:B!42$+_!#DK%B5O2SQ!&9[%Ql!0:?&!/9Z;!uJ+bfdfKO!-ZG>!u@7;!u@Nf`f!4c7$Qm!u,+aQ!#]/-h!0^C%Q!0^k,hf!8[u%SQ!-sc%Qof`!uL4!#353efgfN!#351!u87<!-CR$O2Q:dO3fXfQf>f=fbf<!-Tf'!'m]&@;O2SQ!%@n%Qp!$9x$!sX$4f!$Oi$!sX'4QC!5hg%C!-hj%!'7X=!/;&-@QBcQBdQ!0h-;@f@f5!sB/0!/9nN!uh$?f!wK$!:j:$;b!0fA,Qq!4=j0!0f>8gf@f5!vR&;kf3O6QB!$\B'HfhO3SQr!-Da&!0es-g!4cf%Qs!49y/8w!49v'Q!%>{%Qt!49n;2g!4ax$!49f,Qs!t3$!#Nd&!sk-!'3n-3}!tM%Q!0\}'C!0e&,QsfCO!0e&-C!sA/8!#V;$Q2g!4^S$Q1!0Z~8!$zeT!vw$3RO2SQuO3SQv!sH&84Q4JO!30;&SQ!5dw&Q!5e$3!sY+4GQ4X!sY-x!sY'x!'TL-!,UHBd!&z>/!'~60!$|6'6!${b%!$`VC!0fdPxQC4!0\|=z!$x,C4sQ!7ym'!'eTFC!47tCB{!sHC!%;-9;N!&|l;CQ8F!,~8^FQ4~O7SQy!sgZ!,N29;O6SQ!$}hE6!w&/!tQq<O6SQ{QA@!t#-!0_u&O!'WPi2!4815i4`4__p!'Oj$`!~,F0Q1If6!0`Q&f!%6M%f1!:'-$O2Q1J!s3$2SQ|Q@o!'kS+HwQ8!-e_%IQ?Kf<O2SQ}Q!30q&!30;$Q~!s}%@!#49$9O2SR0!sY%8NQ?!2\},!s+H!$flU!s+$cpB114`!%c7$I!/`T$1Jf>QBLO2QDVQ1J!1J4$Q3{!4jn$f=QBLfHQ?Yf3Q8wQ?Y!sR$f4fTfUfVfX!uW$!$yR$di4a!%_=$!+,u$4ai4b!s7&!$=3$bi4c3z!+wL$4cpB213g!4:AP!/G8i!#?;'_fafHO3SR!7Z90!#C736!#H[$!#A50]f\O4O2SR2O3fRfKf8f7f\f6!#>t'8QB!&gV%B3!$US%!#>t;f9!#>3L!:\{$QBl!'K1+f8f^!#>$B!9B}$QQm!/TU$!,0^'HfaO3SR3!#=y4f<fb!#=o0QpQC]O2SR!$Z+%R4!'KI%R5!#=r4f;fa!#=k&f!#eV$!#=j&!sf-!#=j,SR6!#<u4Q!#<f>RQ!:I{+R7!sE&R7!#;g-SR8!#;f'!1Z4D!#8nx?B!#6Z]?B!1ZKa5;!#6}1SR9!$AN_B!,\[9K\QDhQ;WQ40Q5EQ=z!#5o&Hw!%F2$!0oj%5!%G}%1IQ=zQ5GO2SR!-2Q%SR;!$B1R!#5>$!#5+$@Q:!,FA%:!'=+%R<Q:sQ:qf?Q8w!4xK'R=fL!5?1%!0p%%i4d!#4[$!#4N%!&xE$afb!#4B,b!#4NE!#4H/!$2%72!$2%%!/SZ4!$48cTfV!82l$b!#YJ1>!#V%7!#V+00!#V+~!#V+':2!#cf:QDuO3Q<E!sU$\Q:4!#TU/:>!#TM8!ss;!/dW/!$4-$:!z#$!0hz%R>!/dW$SR!0hz-!#SU8Qj!#SM<!;=J8QP!/jy+[Q8w!1M{&SR@!tM&@!1Mb'!#RS:R1!#RK?f!73]$R2O3fQfJf3f2f\!/$+/?!$}g%?!7RT%!#9t=4!#9tM3!#9t43!#9tE4!#9t1!#9g77fbO3Q!#9C76!#9C,7Q!#8xC!#8D~!#8DF?BQ8C!#J4^C!'?`$R!1^?+!#7\~!#7\%=z!-IO%QGAQ!#71`;!42|$R<!#6s$f:QR=fK!#6s0!#6h_!1Ye-!#D2]Yf[!7<v$!$CD/=oO!$CD3:C!$CD,R!0S48!#8AY!s\8!9A1%!/|F2!s^%!sX8!$Ft%3U!sV'213Wp!$KQ+Y!#^8%9\g03[@SRB!/dg/[l!/dg2n0112R01!6eu8f2!wW%3Zi4e2R!#I\$!73w&!$Cv&9\f3Q9EQ1LfLf1O2SRCO3O2SR!$1,%RD!$n^$!s^31LfLQ!$AI%R!$DP%RE!sR&!v$,4^i4f2e!$=h$f!s>$!$=h5!xF&!74d2!7&7@!7Sbk!t5Au!t5n!7SbL9C!7SbD9C!7Sb_5eO3Q9FQ9HQ9JQ!7&p?!6n]@!wOm!t5@u!t5~!s1%Q!6y4&!;L>L!x>L!tBC!;JhM!uUc!;JHM!yt]!6ry61LTSRFQ12!;Q8$RG!s<%M?SRHf1g01NSSRIQ9]O1SRJQRIQ9^O1SRKO3!#4B$!'$R%RL!6s<@!/qM@!zmc!0aY_!tT%i!tTe!0aU5RFQ!vq$QRHQ<M!v]$jO1SR!s1%lO1SRN!vh'!$=&%RO!04F%RP!#Fi,!04FV!uFN!0ag5!u16tO1SRQ!s1$vO1SRR!u1'!'l^%RS!3Y9j{Q2HQ1wf5Q2nO2SRTO!;]~&4Q2pO2SRUQ!;]K8RTQR!6X1%!+-V1!#wG/!5`<~!u7/:!u7&V!u7+9!u7&W!u7;VQRW!u7c!0d54!x=5:!~O$X!s1$:O1SRY!x='!%_u%RZ!06b%R[!#OW=!3X}C!v%';!v%&\!v%+:!v%&]!v%;\QR]!v%M!2A%0!ul;DO1SR^!s1$FO1SR_!ul'!&Q>%R`!3XpP!uU'<!s:$>Q6BQ2mf2O1f!1a|1O2SRa!ur+;!sU0!;f`5O2SRb!v7;aQRb!v78!2Bn5g!#\+$SRcQ!24U/g!3Mp$!+9101g!47_$!+8q2!ua0!s:%>f!1wX'{Q2!5X9$RdQ1i!7[c%f9!ti1!s63O2SRe!v-+B!sz88O2SRfQ1i!7\}%f8!sz28!sz5g!vS;eQRgO!$2B6!0j-6!yP6[O1SRh!s1$]O1SRi!yP'!%:p%Rj!3ZH/4g3CeqpB114g!+:~'1g!+QT$SRk!+-J$Rf!w\0Rd!wV2!u}$;O2SRlf0O3SRm!w]<F!va,i!7]9%f<!v>5n!w:+E!w2&RlQ1i!7]P%f;!sX5o!vp;nQRo!vp9;!0at+f!vp=pO1!s-$r!#}0%2SR!$,3%Rpfe!vj/h3C!<F<$4h!vj,!v:$:O2SRq!vk&q!vk&Rm!va3=!{:%SRr!v^<IQ1if?!$xb&RsO2SRt!vI&H!vz/!,SG%Ruf>!vK5v!;iB$Rw!vN6sQRv!vN9!2>,/!vN;;B!vN%;@!vN,!+8a%Rxfh!u,%y!vQ'i4Chi!v_$4i!vR2<O2SR!+8D$SR{!v/<HQRuO2SR!uc$}!v$&GQ1i!/h,%O2SR~!ue%S0!ue6|QR~!y5:kO3Q2=Q!v~%R|!sk&1O!+Fu4!t['JQ1i!/`y%O2SS!s'$3!sd$s!sd&4!+G-6!se'LQ1if!'$Z&SS5O2SS6!uI&KQ1ifA!sB+7!sv&8!+GPGwfMQ1if!,Yr%S9O2SS:QS5O4O2SS;!ur5!/]X/!xY<~O1SS<!s1$|O1SS=!x_&S!#ed%S>!2At%S!#ed-C!xW+!ur+S7O2SS@Q1vQS2!uP&AO2SSB!+Go=S5QS7!x%$!/\mB>Q1>fMQS!6gY'if!,H8%SCfN!+DnE!sM%!+DnjSSDQS;!/Yr0S5fkO3SSE!+GECOQ1i!8ce&S!xP+if!'HN%SGf!5LkF!sM%!uHmH!z26NQSCO2SSIQS!5+d$!/W//SIfmO3SS!#@<$!sW$OQSF!/Ua$SSK!'jd&wfPQSGO2SS!4oF$!sc%L!/W-/!z`;DP!#4;$1Lfxf]O2SSM!#4D'S!&x+%SN!-zj%SO!#hn-SSPQ!tS+S!4pi-wfRQ1if!5\w&SSQQ!sr-0O2SSR!#{B'SSQ@8!~@,QQ1if!7]b'STO2SSU!{]$L!{]&V!+G+0SU!#5X$SW!s7'!3`H%SXO2!sM,!|U&Q!+D=&SY!s?'vQST!;}9$!s?%Z!u=,SQ1i!/$]'!vb=N!vb+yf^O2SS[!vb,\O2SS]!uq$\!tM$SS^!+G^-!un'TQ1if!+xT&SS_!t]+`!tv-_!tv/a!%[i&wQ@\Q1i!#av+|faO2SSbO2SS!8w_&SSd!wh0WQ1i!%4S'!wZ%eQ!6{F&VQ1if!,66$!sb%f!wu&D!38'<6Q27Q2rO2SSg!&aM'!s7$!%Sl$!u1$!#jq-SSh!&aQ-Q2r!'I-3Si!&aU/!sh0!sF$j!|Z'!s%-!6TU~!6TUT!6xr+0Q1!8x#'O3SSkQ!6x}-!8u$'!sE'l!&5I&!t,@Sl!sl-}!6Tw&J!5S9$Sm!6T|~!6T|1wf2Q1i!;;x,w!8u'&!#6t$nO2SS!$L%%SoQ1wf6Q1i!8$c%!s$%!$7VRf0fRf!751+p+01D!#Aw%Sp!s=2!+Vv$SqfSf]fNfOO8SSrp!#qD'!+{fB!~[<@[!~[%Sb!~R,sg03]HSStQ@[QSbQSd!|E<SgQShQSiQ!{18!$1m4:v!+t4:GQ:x!+t4>!{rF!2bWR!z5&yQSmO3!3<d3AO1O3SS!-oB&!3<d1!tQj!/M0%!|T2}Q!9?i0;UO6SSv!$2iZ!+s^D5!7'nH!+~~$!+t3+SwO7SSx!tfx{!,$90B{O7SSy!#4z_!w3%SkO4SSz!#4KFkQ59QS!5W;4!#46q!#;g'1wf3Q!#3p${!#;q+!#>@0{!#</'|Q1IQ=GQ1Jf!$?N&!6$S,!09A%I!#9r%S!%=w%S!#SM&!#~b7!#4gNSf\f]QSpQSqf7f8fNfO!3V^F!#4@&g03^iSS}!uz->Q1wQ!+c[/!1C<%S~O2ST!5gP$!sH%iQS~!#7P'jf0Q2}O2ST1!%jI$012LQ2}!#4d0!#=w$vO2ST!&xF+!s7&3!#=z&}!#=z1T4!#=z0v!#=z3T5!#=z0}!#=z1T6!#6/A!%e4>!z\?;6!&K:+Sk!967&!#4p&RGO3ST7QT7!#3O-!+6bSw!3Ig%T8!wC%f0Q1i!92Z'Q1jQ2}!uj$!%nb%!yQ+f0!#:_/F!$[O$ST!/YS0Ff!9-9%ST!yQNpB!,7S+O4ST;O5!$%/$3O!s+$!3EMBC!+wxC!1+~@SB!%Lf1E^O!%Lf4G!$,L,S!$,L3ST<!sz%!$<x%!2b;4!wn%!$/T,4!&,:$^QR!9-B$ST!$%W'!#Y'&!#Xn$:u!#K1$T>!#X]7:u!#f38!#X]0:!#3/$ST?!#X]4!#XA$;l!sH&@!#XA5!#W}$;!<Is$STA!#WlFS:Q;tO4O2STB!tm5@GO3Q!#Vf<!#V[$;i!t?&CO2STD!#V[@;y!#V[Mf!sD%>fD!#VOF!sL%!6BsjSTEQTB!#VN0;tfkO3ST!2v0,!#TR4SIQ1wfMf!v+$G!#TQ-SJ!#R[3!~P'PfFO2STHfoO3Q!#S:1TI!sN,OfE!#Tz%T!45_&THQ!#Rn$!#RR$T!#Lb$STK!#RR&!#RD'TK!#:d$TL!#:D$!#R--1wfQfGO2STM!#P?,TN!sN$!#QB&1wfRfHO2STOO2STPO2f0Q!#P|-1wfTfJO2STQ!sl/R!#Q,%!#P^'!#PF-!#{;%TS!#P>C!#7n,!$gTK!9o],:xO!4pP4STT!#Fm~8K!#@]/!#FOr!#B1&!#GNw!$g;%JO4STU!#ES$TV!#G>$TW!#EVZxQ;1!$C/D!#SG-z!$cFu!yT;!{/+8g!#D:91w!#lx$!6%m+!sJ0g!#DE$!s:&If9Q1Jf6f8O2ST!#\J&J!&7,%TYQTXO2f<!#DE=!#DKI!s+$!$DA,!#Se&]Q1i!:4#%O2Q1wQSqQ1iQSp!#[$&T!#~0%TZQ1wf\!1,'$!s9$fSQSpO2ST[fRf\!#EJ%Sf]f7f8fKfNfO!5ua6p!#>}9QSsQ!#R:Q!wk<!}h~!#QW-8J!#QW$!}s1ST\!z{C!#PCD!5~wV!}A&!}>&]!t[&^!}>]SwO7ST_!uDDy!}A~!}AG1w!&AK%T`!#9J-aQS|!}+,!,P4$Tb!}/14!}/%cO2Q5F!|v|2HQT!4u?%TZ!#OP%STdQ!|H$!#Np2!|HU!#H9~!#H97T!3-E%!#GTV!sR3!t5%4i!sP,4!$<I$^QRq!t5%!#}Q1!#}=:;lO2STeQ!#|M6;l!#|M70!#|M&!#{a&p!#{Y&!#{A::oO2STfQ!#zs6:o!#zs7!#I<-TeQ!#zh<;iO2STgQ!#zL=;tO2SThQ!#ywHTG!#yc&Ti!#I1S!t?&yO2STjQSAO2STk!#I1=;t!#xf8SDQTi!#GL&!#vgFfE!s0&F!#vQF!sL%!#IJll!#vP6fDO2STm!#vO7TmfmO3STnQ!#H?/!#tu9TO!#td$!#tZ,To!#tZ+TMO2STpQ!#t>2T!6k~$STqQ!#t06TO!#5L'rQ!#sr/fIO2QS\O2STsQ!#s'5T!#tj'TtQ!#r\'!#r52fM!#r,%TuQ!#qmE!#=:3!#7g5!#HU2!:9',OH!#HU5!%/}7!3AA$cO4f5Q4!4#7E!#<ESAR!#e2/!#<B%!#=Ut!t6%!#fo+!3OuF!#H1\n!#H1G!#Ho=4!sd/!#>2h!&k$I!zy+Df4!#HL4D!#^U$w!#Z$%x!#>=+2f6!#HC,8Q?N!|T$f:!s0$!#>8e!&kV3!#H0'fSO2Q!#Gm1Q1i!:lf%!#Gu+]QSqO2STyQ!#Gx1EfH!#Gv~!#Gv-!}S:!:I='W!%;d,IO3!}^K!'l}+?b!:B\,9!-9r/!}uE!}/|!3Y~P!#Gz,AQ!{_R!&?n-!#8$$w!zT%!zk13!zk&f5!zKF`f0QTdfR!yA'!&6'%!#Dk~!#Dk^k!#Dk\Q!#e34TfQ!#e$6:o!#e$%STz!#Bm?!#dx6TgQ!#dm7ThQ!#dbHTG!#db'{!#BWSTjQ!#dW$|!#BL@!#dW7TEQT{!#BL&!#be-!#@g4TmQ!#b\0!#@Q1TI!s51oQ@8QTpQ!#an+TqQ!#a`&TrQ!#aA$TsQ!#a,%TtQ!#`f'!$2m$ScO2ST!9,E&TuQ!#`a9!#qE-!#4Z-;9Q;?Q!$&@O!#5\-T}!t4G!%?D;!#ao4!7|v'!#@\6U!,v|D!#@S'!7YE+!'F5'T~!#5dC!#VfC!6x?D!2}[D!#UVD!%J0<!3-fG!7y:G!#~,,SU0!#?Wa!%E:5!xc<!#7:%vQ;=!#`~-IQDTf5O2SU1!s3&7O2SU2!#VW$TYO2SU3!'A?$!s3%4Q1IQ!7y$'!#UY%U5!#?]]!%DA5f0QTyQT[Q3{QS!6sg%3{!#`[&!#?:,7feff!#?8T!#~U0!#~9$T0Q!#}w0H!|s0T2QT4QT5QT6!~5<!|m&!#|`e;!5pA'u!#|RTSU6!uV18!uV$8Q1j!$#&&!#|>2SU7Q!#{j\!#<g~!#<g6|!#ZT~4h!sJ:h!sJ-!2M_$^QRk!,v<8!#YY$!$iG%:!$G#$O2Q:a!$bk5b!#=Y$!sZ&U!sZ&V!sZ'!#YX7:c!sM&!$lQ&!#Y]9:g!sN&e!sN0!#>1>:uQ:!3pm$U8!#?W5!%HI+g!$]J<iO1SU9!s1$kO1SU:!$=R%U;!#J[$U;!4i$%U<!#>{:!u6&!$d'%:c!#3q'=!#?3=:gQ:eO4!6|aD;f!#Y/:QU8!6yy&:h!#[&=;h!sh<Tz!6v^0:o!6v^,;lfhO3SU>!#?w%;i!}_,;i!%c9/!$XF;oO1SU?!s1$qO1SU@!v}'!2Cb%UA!%c_5!t@3IQ1JQ;tQ!s[-!,p?1TjQTC!#Z]1j!#Q`-T!6Jw$!#Ze-Th!sG0A!#9]'1JQTG!uI<A\!$Cn$>]!$Cn'UB!tf&BQ;tO2!#[74m!#S=1vQTm!#:y,!#C6'!%Uu%SUC!un,TMf!'+F'TH!um+D!#8%A1!#A|?!#Ai+T!#P^'SUD!sP&!s/+:y!s/'w!%da;!#rLXTV!#O]0;!$>K{g!%\f$!#5S%IQ@o!#>]%EQUE!#V1+!4m`$!:BN+Q1w!'Xa$O!$=y:!$=sFJfTQ@X!$<v+{!&7~$SUFfKfUfCfFfG!&i1&p!#:k9!zH<?X!zH%B!;p[%O2QStQ?XQBKQUC!y6T!xm5!yH+84!$Jr-!$K64v!#HF5!y;R!#H$E!$J1a4}O3!$'xbT]!#WTG!$I@D!#wg,!#H&c!{i=Ta!#460`!#460Tb!{|+1J!'LQ$Q!#w>%Q!#GN_!{g/KfTfUQ@XQUFf5f6!{Z&;!{ZB!$FM4?UQ?RO2SUGQ1wQUG!#G%3!#FuFU6QU7f0QS~QKw!$?-%!#DtG!#DhU!6y2X!#Dh&U=!wb%!6y2-U<!%GY7!#E+Ng!#D`9!3'2$!43/&1!$sB3?!s:$>QRcQ2mf5O1f5!$v&3UHO!$z%&>!sU04O1f4!sU5I!#Df'!#AQ0UHQUI!#y/9!&'g-!#5n:>5!#5n%4!#=8+J!#=8%J!&+/-e!%HN'!22EuR[f!22E~!22EKRPf!22E[!sV%!y''!%=SH!%D3b!%=Sh!tTc!%=SA=^QRMQ!%=C'U!+l>%UK!$A-%UL!#JK,!%=CV!u6N!%=CA=^QRQQ!%=3'U!-of%UM!%=3i<QQ1vQ<S!~''<T!}m4!%7E/0!%<Y~=Q<V!t]$X!t]+Y!t]_!%<#@=^QRXQ!%;o'U!$u1%UN!%;o%U!7|l-!%;oR<]!u?$_!u?+`!u?I!%;=A=^QR^Q!%;,'U!7}'%UP!%;,O<c!tk$!#TY&Q<f!#V+5!5lA5<hQ1vQ1i!0KB$!#V69<i!sK&?f6!sK+!#V43<j!tQ$r!#V+<<!-KS5!%8%A=^QRhQ!%7q'U!+q<%UQ!$^~%UR!v?-!#U[/<p!u'&!4W`$!#UY&S!#BN$<sQ<tQ<uQ<wQ<xQ!7l4'!7l'$!7km,!ta8U9Q!#W>+!4AI$QUT!2ps5!7kb7=2Q!s[-!#S?1BD!vd$!$dS$SUU!#SJ&!4JR%^QUU!#S?3BB!#R'1=4!#R',!tC&R!v|:IQ@?O1SUVQRIQ>QO1SUW!uQ'!3H+%UXQ=!1j9%!t2'{f?fJ!#SK3=S!#SK3=U!uo,1ifMfB!$/l$Q!'Yj&L!'O3$!#SL'!$b1:=<Q=Af0fGfPQ?RQ?UfFfQfBfC!7GP6pB!#Nm?=^QU?Q!#XJ&g03_CQ;oQ;qQ=U!#Tu_=5!#NS<!-h5,!$rcW!#mR9<8!7g\^=BQ!7Gjw=;!$T@T!7gKD!7fvH!$o=~!$o=%!~{$!2`I$Cx!}A%ACQQ|O2!{s-@!};/!|E'5!$0R-Q!$FV$=!=8B$Q=?!#4U%!#OJaGfPfQfF!|5&BfC!tD$!#kiA!$l:y!+76$!7LZ+!$knSi!$kn%UYQUY!$kP3!uY$!#PFB!#P8S!2pc`US!2pc4UR!#P8I!7Ip~!7Ip,UO!#L{~!#L{LUL!#L{~!#L{'>Q1!3F/+!%hyb!3F/l!tXc!#M'A?t!#M'0!$<,%UZ!#M'&!%[~-!3F5Z!u:N!#M/A?t!#M/0!'eM%U\!7He`z!#7,$!$KX2jf3Q2xO2Q2z!#X%8!uM7!3Fe]1!7EL&xO2SU]!tc;8!tc%U]!tcO!#M+@?t!#M+0!2p#%U^!#M+&_!vy-!3GG81!7GY-!&m%$2vO2SU`O2SUaO2SUb!uH=UaO2QU!%^O9!3H3J!uH3IQ=|O1SUc!s1$~O1SUd!uX'!'K|%Ue!3HN11!7CL-Q2[f8!u=&!&im$!u7%!%_j-!7CT-Q2[f9!sV&g!sV+!%[U1!7C\-Q!1z@$!sW$hO2SUiO2SUj!s]-!#M4/!vX5C!sn,<!sn$O2SU!<;J%BQUkO2SU!-rE$U!#MpT?t!#Mp0!+;\%Un!#Mp&o!#Mp71!7Cs-Q!23n$!uX$p!v1+SUq!#|V=!u2%iO2QUj!y$$!7C{WQ2[f>!v2+rQ!7AQG!sN&!7AQc!-or&Um!5H=0Ul!7CeWQ2[f?!uB+s!uBJs!uBq!wl5D!tl,=!tl+tO2SUu!z[%Ut!&g~'!$$@,Uu!7D#2Ur!7D#4U!|y$!#Ck'!7D#'Q2[f@!yh&!s'$wO2SUx!3F'5!{22!#TA/!+ud%Uy!7D3@Us!tg0Ux!s@$!#Qa$jfH!t`,A!t`&zO2SU{O2Q!t0-!3s$3QUv!3<x%!s5&zO!%6T-[fB!st&|!%MW+!t7'C!sA&}O2SU!/oh=Q2[fD!sR%V0!,0G?!t%%V0O2SV!/o~5!t?%Q>vQT3!tp,E!t%&!#KQ1!#JA;6[f!%8~$!+{y+2!0o#$O1SV!x{&!+9Z&!sA$SfI!yj&Q2[!s2&SV4!+9f1Q2v!7D/,!sI$5eSV6!#MS-V4O2SV7Q3{QV4!sz'!'|'$J!sZ&8eQV8!3v`+SMO2SV!-uy%!7F81S[O2SV:!tx'eQ2SQV:!&zP&2[!s3'SV!0]l0!s>%Q>a!ti0;O2SV<!ti$!7]v&!ti%!t<&1Lfz!2P;%V=!s~&>eQV>!3vj&!+4rS!s+$!$;u;!~;&IN!tr,2[!/E1%V?O2SV@!t{$?!/Ci%!sG&3!&GT%6j!&9>&!-vL;!zC'!#u9$RSVA!tB,V@!z<-E!s+$RSVBf0!|n$!3Hb%!|B&|O2SVC!|E,U}!|;+V!+u=1SVD!|%0V2!%?p3VE!{z7!w=$F!{z1SVGQ73!|j+!<8N&DO2!|/0F!sF&I!tY3J!|2?!{M'KQ!{z+J!{z0J!{z-!z{'L!+-b,VMQ6j!s@$QV6O3SV!x7-VL!v@%VL!sk&SVO!{n&K!sq&PeSVQQVPQ6!{--R!{i,V=!{^1=!{^/!z^'S!t^/T!{a$=!3PN'VU!t_-!,rW%VS!sm&SVV!{d&@X!ss&WeSVXQVW!'n84!$O&$!#VbH!+m@%!'ul$!u`$Y!#VmAQV5!7N`'V5eSVZp!|}v!+#I%7!-aJ'UwO2SV[!+=X'Q:jQU{O2!#9n/!2TG&!{j%\!#d]/jfHQV!,UD$!#d^&!|E%VCQVDQVEQVGQVHQ!zF>VKQVMQVNQVOQ!x|%VRQVTQVUQVVQ!wT$!$~l<!/Lm4|Q1>QQu!7Ei-!s:,IO3SV]Q!7E^/!sf1V]!7&N24G!7&2%!$UQJ!s+%K`!1NG2!&w},!7FLF!7&/[!;u-D!z{D6Q!zp+SV!$dG+8IO8SV_O8SV`!t2C!7'%E!7&_^z!&f'^4~!sd-!7Al-!%-_d!1CM$!%-eD>Q?HQ?jQT3Q!;mJ1!#8g$H!/pI/SVa!1B7&P!+f1&8P!+A_&TXQ!&t[&1JQOVQ1j!6Qh%V!+i5%VbQ1jf:!$?T?!s+;!#f_CpB!1@S&2!1@;/!%UM%SVcQ3{fP!#6`%dQ!0r2$vO2SVefPQS~fVQKw!#;K&!sK$ffWf9f;f<f?fHf_fMO@!wM$!7A>,!2[Y'[fO!st&gO2SVhO2Q1jQ@\QVhO2SV!,Q|%ViQ1jfU!s;$O!7#9'!#@]rUyg03`d!3i%$fAf:!#5d;!#r3:!#5dK!%FFG!79m1!<8l+zO1O2SVj!79\,!$}6%!s^%_!s^1~Q!7BF$!sC%a!s/'`!sL0?]Q?8O!79l94ZQ4WO3SVkO3SVl!sK=IO3O3SVm!sB4H!$tK'!s$3!$t[FOJ!#7%2!7:2g!#5^D!s=:!7U8EI!#4Q+!7Tc$Vn!#6Qd!7TDD!7SPD!79,D!$gd:~!9d,$Vo!sgC!#x-S!79L$!#x-:!#;6>!78`$!#wJ+8!s$3!%@BkB!+m>B?HQHwQT3Q?K!#8a08Q?KQ!78Z4!'-O$:O2SVpQQ}Q!78H$?Q!78?0?!$U`-!77w$2s!#8SQ!#8_S!%%q4JfWQKwO2SVqQVcQVdQ!#8M+VfQKw!;}h%!#8@$`fMfE!'-6&Q3{QV!%[u$!#7^w!#w6$!787eUq!#vh5o!#vhI!3hM~!3hM,U_!t^8!3hM~!3hM7U[!#vhjbQ5nO3SVr!%fW26Of0O6SVs!'jH/I!#`?5A|QRJQ!&\T'V!'Eg%Vt!&\T$!tx3QVrQ!s|FBV!s|1!;3'%Vu!s|`C8!s|1!+qw%Vv!s|:1!#z-Q!&bec!#z-k!tXd!#z-AC|!#z-/V!76X%Vw!#z-%VxpB!#z-b!u:O!#z-AC|!#z-/V!#fr%Vy!#z-\2=!/cs%}O2Q2~Q!?55$!#pE%V!'2<%!#kP0!4n}$xO2Q32O4O2SV{!#zJ~!tu-7!%y1$V|!tx,!&Ga%V}!tx:!#z\%!4oc$!?7+&V~!#zfhC|!#zf/W!-Ww%W!5vY%SW1!wY-!#zf82=Q!uE%!?/o$U`O2Q!uC>Ua!uC'Ua!uC&W!#zaiC|QUcQ!#zQ'W!'@f%W3!#zQ12!75M&!yH&!u/&fO2!s>&sO2SW!'8L%!$wU1vf?!s^3!$w:$f!$8w$SW5O!$wf7vfA!s_3h!s_%A!s_&6O!$wwG2SfCQUk!vd%!#zQ%W7!vg%8!#zQ8SW!>vu&c!xr:!#zT,W!0nu%W:!#zT%W;!xr-!$w{0vf@!uK3p!uK%!$<W$SW!:KF$W!$x4>!u=%i!uG%A!s0$!#zc'SW>!#zf>!$D01!4FA/UrQ!4F1&U!tY$?!sV-!2~/AV\!'`/$SW@QW@n0!2|[C1!2~/E!t_%!tR/W?!tR<i!tR-AQWA!tRM!4A?~2QW8!7U9&W!,C}&W7faO3SWC!#}<>!wp4!4FA,UsQ!4F1&UwO2SWD!wpMU~!vD'EQWE!wpks!4F12WD!tR<i!tR-FQWF!wp~!wpP!|t5DQUtO2SWG!#3J%!$#R0SW!5t@&WGfcO3SW!,~q,!$#X+SW!73N'S!$#[%SWK!t3$@!s<,!x5$LfeO3SW!7{P&1!#7Y9!$#L,W!$[d%WN!4F\@!$#L&SWO!t[&W!%\z,2SfHQU{O2SWPQ!sy-!/r_2vfF!#<}$WQ!#4o,v!#4o$FQ2!$WE$WR!%%j0WQ!$J]-WR!$UQ31vfG!#5l$!sN-!t-,z!t-%G!t-&!$K>/SfIQV\O2SWS!vK:VQ!$Ua'W!$WW%WT!uh%!s_%UO!$Uk/vfI!tZ=V0!tZ%J!tZ0!#x}$V2Q73!8E9&!tk$H!6-^$49Q?!#SV/Q73!#wc%QE{!#wy/!$#G%W!8G<1!$t4/!#x&=M!s{%!#x#'N!#x#/N!#x#,!s2%SWW!$${0N!#w|&!v~'HQWWO2SWXQ3{QWW!sh'!#wy$!#eZ%WYeQWYQ6[QS~!$$^71Lf~!'VO%WZ!#x+/WZ!#x+,!s3&SW[!$$d0!s>$!$$d1W[!#w~$W[!$$a0A!#yH%W\eQW\!$$PzVAQVBf0!x3$Q73!8?C&!tj&>!4v}2!4LU%!xB273fG!wv%!#}u$G!#}u$V7!xhWN!xh2O!xh0O!w~'Vg!x^1O!x^5VgO2SW]Q3{QVg!x^1!#l0%W^eQW^Q6!wx+!x^,A!$-30A!$-3-!wa+!,Y~0!s>%!xM3!-+_%W_!xM1!yf'p+01A!&qs$!s{&`eQW`Q!#|1~!#|1,VFO2g03bE!~u'IO2SWaQ1vf!&a=%Wbf1O3Q4!#3]&Wa!#5Z/b!#5Z&!sG+!?Rs'!y&%SWc!$bw2fM!#`a02SQD!3'_%QWVO2SWdO!$CU&!s{0WV!s\&g03baQ?!3&?%!$3{$WeQ2sQ73!4Sb'Wf!wJ&BL!{,2!$3t%!{,1SWg!#5V&LO2SWh!$8t/!$'{%Wi!$8t4!$+P$SWj!sx5k!$8t2!#5-$SWl!$/{3Wm!$/{5WlO2SW!0g51SWoQ73!tE+!-i5%fL!}+%WX!tQ1q!}/<6[fQ!|{2R!|{0R!#6e,!s2%SW!1A{1R!#6e5!&bh%Wr!}&1S!sh&seQWs!50/-p+01B!#>3$!#6s9p+01C!7Sb$SWt!#6v0t!#6v-!s3%SWu!#6v1t!}O6!,PC%Wu!}O1Sp!sj&veQWvQ1!,7HaH<!#kIBSWwQ!$78$H!$78-[SWxf!3gR'[fX!v]&yO2fB!#^b%d!zI3!#:u&SWz!#xsz!-O>%!7+U&!$G['!+:R'W{Q27O3SW|QW|g01Q!#B}$>p-!uO%T!s+$<g01R;SW}!sC/00!,pb%O1Q!s@$p-!s7,DhO4SW~O4Q1Jg01S;Q!sc112T!sc<g01Sf!#nz'g01TDSX0O4SX1O4SX!,'?$g01TbSX3!s{;!sr,U!5:y+!ui$X4QW~QX2Q!sc$!u'/!s-'X4QDhQX1g01VBp-0QDh!#pV%X0!$e$$!x{$T!s+$<g01VdO4O8O8!~d${g01WZ!tB-g01XE!ua&{Q27f0O6!#39&iO2SX5QX5g01Y4Q1>QX5O2O=i4j5lemmapB014jf0g00N\!x&-QVLQ73!4b%'X6!|8&?R!#6=$V!%sX/SX7!#6,%!t@%8!#6,+WjO2SX!??K&W!<iL1SX:!#5l/WW!#5b3X;!#5b6W!#6^/!sN$<Q73!#6R&X=QPkQT3QW]!t=1>!#5X>!#5-%X?!#5[+S!#5[/S!#5[,!#4q%X@!$<c,XAQ6j!s@$!$>C$X!,LG,X!+b|%X@!}N'XC!#5d%T!sq&DeSXEQXDQ6!#4m+X!4gk,Sp!#5E/!#4L%!#5E$!#4Y&X!4gk-XHQ6j!sA%!$>C$X!-7c,X!-~R%X!4gh'XJ!#?w5E!&l4%XK!t/&LeSXMQXL!#E]zX6QX7QX8QX:QX;QX<QX=Q!x#>X?QXAQXBQXCQ!v]%XFQXHQXIQXJQ!ty%!#7`W!#}PM!2_8%!&%v$XN!#}EH!7QU%!9`H'XO!#8mB!~T'!#A:%f0!#A9%SX!8oK$!}r%f!$P[0!;pG%Y!y{&Qf@!#9$'!sZ,QWy!#z0|!t=%!0?r$7QWeO2!xSH!$2w:6[!|@&!}],U!}]0U!}]-!s2%SX!/Uh1U!#@:4X!+d'%XR!#@:0V!sh&SeQXSQ6[Q!{p&!}N,T9!}N0T9!}N-!s3&SX!/<+0!s>%!#?m1XT!tP&T!#?m0!}E/G!&b[$!s{&UeQXU!$5\M!$3G$VjQ4GO3!&tj6!$CM=8d!2+M/XV!2jq+;I!$3HD!{qA2!&2>0!$ADYIQ4x!sd\G5!$B&G!$1hu!$M;%y!%S8b!t3A{Q59QT7!$2uT!,Ep$!<{&'Su!2ey,!$2z~!$2z:1JQ!98'$Q1IQ?jf7!s0+9!s0$f;Q;!/D-&!#6$&7!#Q-0V!&#b%3{f6Q!$pM$!%'dB!s+/!$2V[bQG!$Ub%!~2/I!7v:$SX!:7t%3{f!#[G$f[QXWQ2[f[!#42%X!3#f&QXXO2QGLfAfSfjfXfBfGO?!w8$d!t,3H!t,'YQ1j!#J>+Z!sz&ZO2SX[!uw&!,=n$!,@XF!#8QM!s+$!1$&,27!+n{%Of!'u4&^Q1vfN!#Ua+g03cMQ2SQ?Y!#9#$?YQ2sg01E`!s9%!s+$fQWgQWhQWkQWmQWoQWpQ!#RC=!#\L1!#CH&\!#9>+T!#9>/T!#9>,!#C&&!1cJ,SX^Q6j!s@$!#Cu%_!#7r,!-aL%X]!#Cu'`!#9G%!#:1&aeSXbQXaQ6!#CE,c!#9M+XK!#9M/!#9m%!#9M$!#Bl'd!t^/eQ6j!sA%!#Cu%f!t_-!1_~%Xd!#Cu'g!#9V%!#:B'heSXiQXhQWwQWxf0QX[fD!#Pn7XQO2SXj!#>ryp!yG-!xT`X\QX^QX_QX`Q!w2%XcQXeQXfQXgQ!ub$!#3p;!#<%7!$HS'?7!$Xu&k!$IE$XkO3!$Ii:?7!8\v??5!s+$6O2!8fX&!$Kq57!8^G'Qu!sM>6Q!=Ih,QV]!$KL;G!sk1Vm!sN:IQ!uP&!s?5!$KL8!#?8L4c!=[q/!+T^6;If5!62_%!$Ki~!$Ki&!$ZID!$K@g!8^,C!8]f^!#@S0!#=oB6!#=o+!1+U,!$Iom!#=mH?HQ=zQT3Q8N!#<Z-QVa!$Ii%HG!s>0?iQ!$I_$1IQ8N!-@v$Jf8QVbO!$IEV!#=gB!#=a23{QXY!&3G'!#<[0!'Ur$X!2jb$SXmQ3{f!#rb%XnQXZfZQXlQX[QXYf9f=f>f?fDfRfifj!$Zz+J!#Ik1!s{&oQ1jQXjQXoO2!#6z~!#6z%O5!#6|G!#Ng:!#6|^!7X%4!s+%d!&>K5!#KAC!s=9G!&uz+V_!=dt[G5Q4n!+;@^4xO7SXp!sgZ4zQ5>!%OLu!-[v$!$Ub'SXq!#JPS!sc-r!#3QtSXs!yS<5EQT3Q?!/Xp0GAQ!3`L$8!#JD$:Q!:6z$!#ET&5!#t7/!s5&!#3@pSXt!#I~$aQXYO2QXmQ!~q,f`QXYf=!~h$WfA!&?a&Q3{QX!'4E$!~N~!~N'p!#He'!$Si,211000!s'$!sN$!-,t$SQA!@hE%QV!@D]$!v^$!2m0%SQ<!#no&WcO2SXuO2SX!0|Q,2SfOQWd!$vB-2SfN!s9$O!$vB+!-5&$!s@$XuO2QX!$#A%XvQ2SfM!s;$!/?H$NQ<0QXuf1Q73!9@7'XwQ<BQ49QDJ!x#/SXx!#i#&VO2SXyQ48QV7!#Fa/VL!#Ox2SXz!#h|0!/:w3SX{!#h|/X5!#ht2|Q73!%##&X}QLAQT3QX9!t51~!#^FH`QE!9iv+!#wf%O2O2SY!,Fl&E!$Sn%!#jW+rO2SY!%+q,SQA=!#IJ&@O2SY!sf$!-I61SY4!#wK2@!$$6%Y1O2SY5!%2|+Y1!-BM/QA!%$H&Y2QY3!$%k%=QY!&`h$!#L%&Y6Q6j!s>'SY!wP'Y2O2!#L1+2!#xv2!#xT$Y8!u7']O2SY9O2SY!-vz%Y:QY9!x5,SY;QFKQY8!s<$SY<!sJ$9!-22,!sp'RO2SY=!t@3C!'WO%Y>QY=O2SY!-F`%Y!-F`0SY@QFPQ!sL+!-5f&Y=!-24-2SQS!@fQ'[!#bE%O2SYBO!-2~/YCQFVQSqQYBO2SY!3:,%QYB!ss0!tw1E!'EP%YEQWzO2QY!2>7'SYF!#O\%!sB&SYGeSYHQYGQ6!#yP'YI!#Rr+Y!#Rr/Y!#Rr&XQ!x,/JQ6j!sB$!#Rh$YK!#Q/,!/<;%X!z_'SY!0Ne&!#W%%YMeSYNQYMQ6!#X?$eO2SYO!#~:8J!3f#%YP!#R|/YP!#R|,!s3&SY!tr0RQ6j!sA%!#R|$YS!ts,Y!ts&YQ!#R|&YT!#eT5K!3hs$!t+&UeSYVQYU!55\-G[feO2QG[fff\!5XZ-eQGR!#YV&!-FbwpB!#YzN3r!5Y/$<0fM!#64$XwQXxQXyQXzQX{QX|QX}Q!#49IY0QY4QY5QY6QY7QY;QY<QY@QYAQYCQYDQYFQ!yz%YIQYJQYKQYLQ!xb%YOQYRQYSQYTQ!vm&!5Y}+fQG[O2SYWfeQG[!vp0QGRfd!vp~!vpWO!56l&!$BN1S<Q!'y=&g03d2Q;~Q;|fGf@!w=~!w=R!#B+'!%3#A8`Q:z!#m@B7!#U-0!%1~&!s=-!$yqK!s=;!%9,D!=|t+YX!#F7+!#Gn;!sx@!/#D$!,'#-!-e=Z!%3[D!%3--!>%6G!uU/!sH9!,&N[?BQQzO7SYY!sgZQ{!#Kg\!+bL5;S!#K~:!/+x&YZQXq!'Ha}!#pT_T7!#YXt!%6+6B!&f:F!s%'?i!&~3$3{!+;$$!#@V&!$|q%!%6?0Q!-St$8N!%6<'N!%6<%f?Q5H!#Mh'!$P+&f8!$fG%!$C>18!$P^,!-T4$}!#ZYw!%6S5!#NK$!s+$cf0QYW!#Zc2M!1RO%Y[!#qG'!$HA$!#E_+G[!#CA+_!#@U%\O2SY]O2SY^O2QY^QY]f_QY[QY\!#:]$;fDfIfWfnf\fJfKO!x^%dQ3{QGR!uw$!#:l~!#:lQ!#>O~!#>OQ1!$15VX!-BP+Xr!$0$F3{f!A,Z$Q3{f1!#UU0!$/m%SQG[QY]O2fH!#o}/S!x-$!x~'^!#NH'!#Te+!#@0~!#@0M6O6i4k3Hs!s=$4!-L5$H!#UL$!s+$!%|0~Q1^QW=!%+F4W;!%+F~!%+FTW1!%+F~!%+FLVxf!%|0~!%|06!+cTc!%%$l6!%%$~HQC}!%%$/Y!,Qj%Y_!%%$%Y!#8{$!%%$`6!%%$l}!%%$/Y!,a{%Ya!%%$\VzQ!%$?~!%$?%V}Q!%#Lk}!%#L/Y!%NQ%Yb!%#L%Yc!u}-!%#L8V}Q!$~ek}!$~e/Y!-mN%Yd!$~e1W4Q!$~<-W5!$}k0W!11>$!$|I@}!$|I/Y!#?p%Ye!$|I%Yf!uo-!$|I+W<!#B=$W>QWBQWCQWHQWIQ!$q0'!$p~$!$pg@}!$pg/Y!-I>%Yg!$pg5!$pS7WPQ!s[-!%p`>!$'I9!:/s0p!#;=3!$hE'!%h8-!sr;!9jl2!$dI&!#<UMO!$c}+!%`}'!67m$U{O2SYh!ur-S!#iR+!$p_$!uq$!#iK&WPQY!&o&%YhQ2SfG!si$!68J,U{!64?'!%a<o!#]G-KwfVO2QK!'Q=$!#]G,VQ@\!$IJ{!66r'!uY}!#\3%VqfVQKw!uR0Q@\fU!$Kv|4QYgg03eS!%Wd~VWQXsQXt!uY$!%I}3Kwf;!%[6$fE!#sP-@\!#sP|!%IrkW<!#DR4Yf!#DR~!#DRTYc!#DR~!#DRLY`!#DRc!%GRHDf!%GR/Y!%aD%Yi!%HP_RB!s|1!+kV%Yj!s|9!%-P%!,6aCp!,6[6!tF-f3QRIQ9EO1SYkQRIQRCO1SYl!tU'!4Hl%Ym!,6m=!-L@%Y!&5t%Yn!,6m5p!,6g6!-E5'!#@#$!=_<3!,5X?!=_<r!t;A!=_<n9C!=_<G9C!=_<U!,6<338!v|0!,1GB!s@%!=7&82=Q!AR[$3!3BU'!AR0B!=6R&Yo!u?5!ws`!u2S!AR0:3|O!AR0&!uI$!&B]3!9W:9SYp!uHf!uE=!5x5&!&Hp'H!-+f$Yq!%9>52!sB&rQ!-5D$b!u?:SYs!,8R,!,T}71!AN~~!AN~&!v/d!u|6!AQ|+!-1b/Yt!v&7000SYu!v&~!v&b!~?>!,:_63g4SYvQ1:f1Q9]Q9!7d'$Y!%Vy%Yw!,:5]!}od!:x#69eO2SY!3p3%!6GNe!tsd!:wk89mO2SY!3qX%Y!-VS%Yz!#Xe&{!#XeX!u'%r!u'P!:wW89wO2SY!1O{%Y!/KF%Y}!&{ii!'/o&f5O2SY~Q3:O2SZ!7~T$j!='6%Z!+O1+!&GA3!='8$Z2QZ1!}78!#6T6!v08!&|Ne!uB+:O2!u?&3!u?&9!u?%4!u?=!;ot$Z5QZ4!u?c!7L8/!:x-&:;O2SZ!=iD%Z!/KW%Z7!#Zi%Z8!x8-!&|}R!un+;!un+9!un&!;v/$Z:!un=!7vt$Z;QZ:!unM!;r43j!,dr'Z!=gX%Z!-c-%Z=!&}TO!uB+<O2SZ!,5s$!/y2$Z?O2SZ@Q1vQZ;!uF=!<~m$ZAQZ;!uF8!&~:7!tD+!t2$BQY~O2SZ!&[3&!<|n+O!5dB7!s`$@O2SZD!s3&6O2SZEO2SZF!sj&!<}=+!%]<5!sk+BO2SZG!s3&!-iJ$ZH!sh&!7s_$ZI!sk0!v[,f!&Y,7f9O2SZJQ1j!7s-%Z!;ST$ZLQ!%]I7!#_{'!:ue':^O2SZ!2l0%Z!%O<%ZN!#_p%ZO!#_p7!uJ/AO2SZP!s3&!u9$QO2SZR!uM&!<|S+O2SZS!#{|+!%]G3ZKQZIO!&XvUf:Q!&VGF!sM&!&VFRSZT!~c%!'W&5ZL!&Xe0ZK!&XeQf<!u1I<!u1ZU!u1<!&XT5f:O2SZVQZJO!&X:3ZV!&X:1f;O2SZWfdO3SZX!&X?,!~8%Y!s5$!sa%Y!:u-8:lO2SZ!0mR%Z!6[}%Z[!#e`5!t-+!s}&IQ!&W^%f>O2SZ\Q!sd-!5[=5!zX$GO2SZ]!s3&=O2SZ!{_$_Q1vQZ!>zL%Z`!%W:0Z_!$'k-Z`!%H^&!sG+!t++HO2SZa!s3&!tc$b!$+P2Q1j!7j~$!#Ag$5!%WF+1j!<Wh%Z!}N'@@Q>RO2SZ!2AY%Z!#j@%ZeQZ\O!%W0-!tP+JO2SZfQZD!tF7J!;TI'!sB%!+8O&fLO2SZgQZGf!5Z-/Zg!uo0G!uo4!sd%M!t:2!s;$C!uS4N!/yP$!uP$<0Q;}!tZ&SZ!#gU%ZhQ1j!+]8$!uS0!sw%O!t47F!s;'!#bC,!$28;!&:Z29!$lS&!&8|:T!&:S&!s?3H!&I$'!$lI>!;p&D!$kcD!'w3f!<sTD!:HT-!&4yB6!08z+SZi!$7Qa!$7?5SZj!x0<?HQU1QU2QU3QU4Q1JQOUQOVO2SZk!$5i]!$5W5SZlf0Q1JfT!#^[+z!9oT%Z!#_-$fJQV!3xg%Z!:Fh%3{QV!#W,$fIfSQV=QZmf1f\f]fEfF!'v56!|&%!'Uq&Q1j!+eI$!$[x'1jQDQQV9O2SZ!<as-j!+BC$f!&S0-R!#P%$O!'8g5!$;1>!$wx74G!0G-%!&A}:!|#9W!'ee%O3SZo!|$=!'7bD!&QSE!zg?OQ!$qz+!;~5&Zp!zu+q!t'C!$hG[;0!&PI^;3!&PI0!$B~d!=$%%!%Ay$Z!/St,!tO9ZiQZq!%40~!%40>?HQ1JQP6QOU!#9[$Hw!$hd%QTY!0UD&TY!0T?'^QY~!#9Z-!:km&!|;$s!#9J%sQ1jf:!09Z%2!$Atn!%485QUF!8a#%Q@Xf!1AQ%@!?|X%Zt!'jk&!'jZ%1f3f]fFfGf5!%3k&!~y02[QZ!;H1%;D!s1%!~25Q!~%ER!:iU%!s:2WO3Q!:|n$!&]?7!sO+!#;:+!'px$?9O!&]?=<4!~9~Q!#9z'!~'+!#</~!#</'!$L~RZpQ!:\q<!:[V-!#;{_!#;f7!#8k$1f2O2QP!-Ah$Q5Ef!s0,!-]w&!&I1$P!#E]32H!}6%3{QO!?q;&!#<Jd!$~\$U!,Q-$Q!{q0!{m%^f9!'jq6O3O!#}N'!$BlLi4l2CcpB014l!sX$C!$CF~1^QZ!'@P5ZO!#}rI!'@P~!'@P,Z8!t^8!'@P~!'@P7Y{!#}r\!#Bk%Yv!#jI%!;cB&4O2g03!<^}5!#}F<!sj'if!#k,,Z!$rx%Z!&GhT!sv'jR!sv/!$w>%Z!&Gb^!#l,'p!#l,mSQ!#kznp!#kzoSQ!#ko&Z!#o]%Z!&GX&Z!&GXY!#ko'p!#koZSQ!#kd&Z!&G>%Zy!#kdfZ!-x`4SQZ!#TU%2SQ!#k]&!#zkJ!#k=wZ3!ts75!ts,4!tsh!88'1!#jf'!#qe%Zz!#jf&!#qe-!#jfOZ9!u?7!>QZ%Z|!s4$:!uBR!#jE0SQ!#j:'!#q|%Z}!#j:LZ@!tn7!4Gi%Z|!tc8!#ib4Z!su$!#i7'ZF!#hZ0ZH!&FGFQZ!3Y1%Z~!s4$!3XO%[!BKt$[1!tV6!#h%/SQ!#gv&[2!v#%[2!#gv%[3!v&-!#gv+ZR!#g>=[0!sy$I!wc,!7dqRQZT!&@e+3|!$#V/ZVO4S[4!&@v$!u'%5!sh-!&@vA!2V;$O4S[6Q[!+s?$!&?JGS[7!$$1'!&@y63|Q[4!tU0[5!tU;M6O4S[8Q[8!tNO9!&@u~2Q[1!#j80[0!#j8B!w{5U!w{=YO4S[:Q[5Q!vgF:Q!ud~!ud$!|Q6!=o@%[;QZ~!#jm4[;!7bq/QZ!%]A$fdO3S[<!&CP'!#hh'[!7er$!sb%=!#jn0SQ!#jc&[!,vP%[>!#jc5!s}+!sr&!#Ij$SQZ!17R%[?Q!sf-!#je1Z]QZ^!#j;1]!#gJ/!A1W$S[!1#G&!s<%!&4?/Zb!#K5/SQZ!7<V%2SQ!#i`&[!+Ff%[AQ[?O!#g3-Zf!sr0P!s4%!%:n&Q1j!=AI%[B!s{+1j!/+|'[!,zt%[!-PH%[D!s[&!=@U$[!2@$'CiQ[BQ!sU$!$KG/7Sp!#Kd,S[F!#_LD!#hE4!#^Y>!#g[fRA!#]T]n!#]T_!%m?E!#\t,!#gfq!#gZ:!%Ew$!:I&$Q;;!%iQ&;;!%iQ$!y`$3!:et%!#gol!#[X$DWf!#|<%?2fD!#S^$?!#o_%[GQ?2QDWfEfOf1fWf@fAf4O!5z;%!z#/!$Uq$[CQ!z`$Q!z51QZjQ!#h}&OQD!1lT$fEQ?2!t=%D!@Tr%[HQ[GfDfN!tD&1fWfXf@!%G;+!t@1O!/xq$!$og~!$og+ZR!#SG4[3!#SG~!#SGU{!#SG~!#SGLZx!#SGkk>!#SG/kj!#SGUmH!#RO,[!2vz%[I!#ROZ=Q1Cf6Q!$Et~!$Etc!$r,\!79U%!uT~!uTe!$s%5!xZ'n4S[J!87?%!x]$!+>5%[!+>5&[!+>5V!v3$<!v3~!v3Q!$sz5!uv$Q[J!88>%!uq$!+?,%[!+?,H!uZ$=!#OL%!$Nw73QQbO2QYr!#OK8!v9~!v98Q:0O3fFf?f3f2fPf1O5S[!'SE%!?LO-Yf!/x6$[!-ZM%[O!'XK$S[P!-jU,=!#VL-!uu86!uu%2Sf5!$Qk=[Q!v#~!v#:QX!#F++!/qh,!&lp$2S[!&4P%[!,5q&S[!%Lq%fV!yU31Lf]fCO2S[T!s2%!sU$!>Ez$[!/oa%[Vf!$o|%!77X&!?7O0[Q!7;';!77X-[!1aw%[!@dC&S[X!$V;&YO2S[YQ!'qp12HQ9S!$>q$S[Z!#V,+!sA%8!<5|%S[[!xC'!#V8:f<Q8~!x:%;!s0$S[!/:F$[]!#Wc9!vM%\!vM3:N!64d%7O2S[!#9X%!%#y%[_!69S%[`!#VK7!&X3'!$ID&S[!#KM$S[b!u7'!u/4;!u]$Q2Sf:!?,?$4O2!/&g$!&u>N!6tW,2!?2V&S[cQ!6tQ&90O2S[d!#V^L96!#V^&eQ[e!#U6L!#Rr?!t_%!#V[/d!tR<i!tR-fQ[f!tRM!#V_~2Q[]Q:L!#V_-\fZ!#V_Pf>!wt,9!8oU,2Hf?O4S[g!6~S%[!?6e&[hO2S[i!x+ME;!vX'jQ[j!x+j90Q[g!x+1i!tR<i!tR-kQ[k!x+~!x+P!}75=Q2[!-:g%S[lO2S[m!#3W$[!Cna&QE!#Y7-mf\!#Y7,f>Q[c!3Wi$!&u]+?!|~$!t1$!sM'?Q!x3%nf^!#Y9,!#4'1E7!#4'%;O2S[!:kz$[!-Z+%[pf_!#YQ3!tT-90!tT0[!$6y,2SfA!?:i$[qQ[pO2S[r!sy&!#Yd-!$G0%!ta$!tU%:O2S[sO2S[tQGW!1/I$!AOR$S[uQ99f:!3{Q-HQ[!&^}%[!2eF&!#rY+!0'J'[oO2S[vO2!tn0B!7Dr$[wf!%m[-A!s<&x!tt+!?B4,!APc$S[y!so,[wQ2SQQnf0O2S[!#l1%[zQ!sg0!#ZW$[q!td&!v6%!=nv%[{Q2Sf@!s;&|!%+0$A!sM%!#Z303!7B}&[}QJq!2$e/!<mQ%[~O2S\!#Tx/S\1Q6!7>n'\!3A=,!5?&&!31#$!-^?&Q[~!%c~,\3Q6j!sB$!31#$\4Q1IQ\0!w8$!-2n&S\5!%ej%!7<A%\6eS\7Q\6Q!%HKX!&Qz+!&c<E\8Q1>QXP!&c<2\9!&Q2$!55|%\:f=!#Nc%!&9D'[!-[D%S\;!%%M&!%%;AS\<!wZ0[}Q\1Q\2Q\3Q\4Q\5Q!un%!%02,:jfGO2Q:jfHfD!%02-GQ:q!tEJ!#Xg$E8!y=$Q!tRK!%/'%C1fGQ:j!tK0Q:qfF!tKLO!2k5&!{$+[yO2S\!$]l%\=Q[!xw$eQ[vQ99f;!}Y$[pg03n`QE7Q[!<;L&!|H%IN!{~%S\>Q\<!wT&[y!sg2O3!~F%!#3?&!t3'pB213Zf^!#Yt,^!#Z$S[a!,W-$\?QPt!'Kw2!#<Z$S\@!#ZA&`!#ZAI3!#ZA0!#6r%W!#Cw38Q!7Vx&2O1O2S\!AwE$\!,,6%\B!#xP$e!t5$Z!tA,!?G++<H!#G@8!0V_+\!1-B%\C!}]+D!u_3!:M~%\E!#XI/X!t~3=qQ!0W-&3!t~%!Af8$\G!t~&G!>&A$!vD1!u/0!0T|:QkO3S\!uC7a!/:2&\!0Ba%\!6[,'\J!wx6!u?$K!u?0!#H86!0T|${O2S\!:JN$\!#R@%\M!0WK1!u;4!0EZ:!uK'!u=:!%+Z%\!25-%\!2j}&S\OQ!u#KQ!tx$P!u#%!+c3%\Q!u#Z!%,Z'!u#;!$eC$\!#OX%\!#OX'\S!u#M;O2S\!7J/$\!B+2%\U!u#{!#TJ$\!4W=%\!4W=&S\W!u#MBO2S\!0$g$\!1bK%\Y!y%[!0K]6:LO3S\Z!u86cQ!0K4%\!'0R%\!2-$&S\\!{Q3R2!{Q%]!uN0^!uN3B2Q!0Fi$LO2S\!#Pc$\!#Pc%\_!6`_$!uN>!#n7$!0HvF!uH;!0Hd$\!23N%\!A5h'\aQ!u2LTO2S\!>bA$\!7Tp%\c!u2C!0F_~!0F_A1f<!#8P%!#kY-!#j%c[!+Wtd!#iWC40=!#iW,\!%QG%\d!#iWb!%,I~!%,Ia!#iWe!uT~!uTd!#iW<40iS\e!#iW,\f!x]&f!#iW%\g!#iW]!v3~!v3O!#iW;\e!#iW,\!$ju%\h!#iWgHQ2gf2Q!%6B;!v9~!v99!$@b$[NQ!#hwO!0>=$!u==S\i!u@~!u@:QXO3Q!#hD9\eQ[TQ!#h2%\!%J$%\j!#h2@\i!#h2$[XQ!#gN'!#g9$!#f|C!0<s$Q1iQ8~!2[[,2S\!;a<$\l!xi5!#g&;\eQ:NQ!#fx%\!%J^%\m!#fx%\n!#fx1!#fX;!0@r$!tc$!CJ:,!#f^H!0;S-<!s-%Q1iQ[l!%>X,\o!8OhG!s^$c!s^/p!8OyGQ\p!8OzX<f<Q\o!sC/0!#_v>\l!#d|0\k!#d|0!0<l:<Q\o!#`,62Hf\O3S\q!s6,]O3S\!0<z9?!v>$h!yL1s!#`2;\e!#SH$!y3%!'uh%\t!#`$<gf>Q1iQ9!7o3-!#`5-\!0=L0!sy-!#`$-!%?f'>6Q[!sI$!sZ$>k!#^h%gf@!t4$7!u>1!>z`-!#UI%!6<L-HQ2[QE8f0O2S\!$UL%\vQ!s]06j!tB$h!#^;2!$JN$QHH!#^8+EDO2S\!&,906!7zd&!#^$+>!#^$/!A'?'ED!'&v0>!2Nt-\wQ3{QE!5Ud'!#]w$!#_N%\xeQ\xQ\8Q\9f0Q\;!#C~&!#\J'EL!#\@Ky!#u<-!w7&hO2S\!1Un%\z!s6$O2g01Pl!#aO%73!#b#'\{!v+'8!vo%2HQ96!s1+2[QBtQE!2C+,!#`j&!$=J13!#a['}Q8O!w'-LO2S\!5{T0]!w-$!v+&]1!w1,@!w10!0t{'E!+P}-]2Q6j!sB$!#b3$]!w7%~!w7$!/+s&S]4!w:&!#`2%]5eS]6Q]5Q6[Q:jQ\:O2S]7!&Oc+\:!&Oc0@!tZ'2[!/<U&]8Q2SQ@@Q]!3#c&!s3,!tm,9Q6j!s>'S]:!x@&]!$ps%!vt+;CQ2[!/:T&];O2S]!1o-%]<Q]!w6-S]=QFKQ;C!s<$S]>!sJ$;!&O`/[!/96&]?!t&$vQ]?O2S]!/zd%]@!&OK0]AQFP!sL,!'i=&]?!&OK1;pQ2[!/9~&]!2D10S]DQFVQ;pQ]CO2S]!2D\&]C!&OC1A]Q2[!/5y%S]FO2QA!4F|+]G!&Kq%A]Q]FO2S]HeS]IQ]H!8[0'[HQDWfX!%oc%dQ<A!#`R$!&-HX!%g{5Q\{Q!{42\}Q]0Q]1Q]2Q]3Q]4Q!yR%]7Q]9Q]:Q]=Q]>Q]AQ]BQ]DQ]EQ]GQ!u-%!~5'2[!/71%S]J!&z%4[!/9e'!uDr!8Q<$2[!~?'!~6%3}fA!#z?$!#<G,]KO!0Mm,AQ]!3[\'Q2g!s6&S]LfA!%3W'JQ]K!2-z$!xZ%LQ]KO!0Mz'B!#vC$!#7y-Q1>Q73Q:\QED!#3Z':\O2Q\0!{r,Dc!~A%!#3h/!#3e2!$Z>%L!412,]8!sY2!wfG6!wA'!#3}+!5NI/!/</+]!2p}1!5N65]!$yv%]!55#'!#3|$!$Zt%]MeQ]M!%09-!%+MG!-Fq+!-<A&84O3S]N!&|z'LO2S]O!,do3!AZN&]N!0Q=/]P!sP&!sY+!s85!sk+]NQ4K!s`+Q!s`4Q!,eU2!%6a'!&Mm7!-=v'!7#j/XV!7WN0!&M`YH:!$Lw+!&F@A!:-F-!6zV\!t>J8BQ!6{ng!2P%^!;sR%S]RO!6{9sH:!&JZK}!2M@58BO3!&}J0!tmD!0W8P!&Rp;!-nK%!0WT=!2P[D4s!>4U+5!}N$S!%4c&]T!02iF=[!$USZNQ]R!t-E!&RO^!5,>/!sd:!%'16YZ!%&_0!0UU2O!%4VvB012!%#h$!0USE!6zc'1f4!#7|'!6zJ&!2<,$3!27:-Q!6z0'7Q1wQHFf!+xW-!0VI$;!sH&5!:Hh'f<!s9'Q1if!#<\,O!0V_'5!%6/&!<`A%!%V\$Q1IQ8M!2a'%fBQ1!>7y$2O!'CT0;!%+w,8MQ1J!%66&!#;N-!s+V!%6LU!s+$!0Vk+DRQ3{QD!3_/$Q1JQ1iQ2[!/NU%S]U!#?_-V!4hy%fQQ]!7yC,[QDQQ]UO2S]W!$b5$!s6&fQ!s0%f>Q]Wf5f6f8f9f?f@fAf[fNfGO!:k/$!7p//Q?UQ2[f!@2J']!,UO%]X!0lq$!&LKR!#B]-!&,l9!:;o&!s+$!#Ns%!#N\3uO2S]!#s&%]YQ\!'ET$Q[t!$3f,!#Tp0>5Q[sO4O2g041U!s5%!#R~+\>Q\y!#E-%[u!sq2O3O6!$${[!$$m$!$$W'\n!$$Wm\eQ:8Q!$$I%]!,CK%]Z!$$IF\DQ!$#Z?\eQ=qQ!$#L%]!%Vn%][!$#LR\HQ\J!#xP@!#_a$!#~I%]!,Ca%]\!#~Ie!#}tB!tH&!#}j$]!:b'%]]!#{ie!#}=B!tH&!#}3$]!,BU%]^!tHgW!tHH!#|T$]!#z+%]_!#|Te\ZQ\\!#yO@\eQB2Q!#{Q%]!/}M%]`!#{Qp!#z|B!tS&!#zr$]!&M_%]a!#zr~!#zr~!#zr\\g!#zrb!ul$F01080!&72P!wP$!0Fj$R!BxE$]!&O4%]b!&6r>!$/=$]!$#o%]c!&6rY1bQ!By]'!$'^,5kf!/EU+!tM%F!tM&!&93'YvQRGf4Q!/fz$Mf3O2!-$Q$9IO1O4O3O2S]!#}Q%]d!@b4$!w,,!uK2!s|23QYkQYl!sl'!%d3%]e!v0?!$0F$]!#y4%]f!v0K!$/F5^Q!@nV;IfKf0O3S]g!@nV`]g!@nV]5gO!@LR&Nf1O2S]hO!B\F3]hO2S]!+0%%]!4yw&Q!$[j%!u\'0!ti&5!u\0LfNf3O3S]!16Y3!%wu&!DX^6!DOm$7!#kE%]k!D'b$]!<pL$!DX:3Q!DX5,7O2Q3Kf7Q!DWP+]l!$`;$!t5%]kO2S]mO!%n}4wQ!1;]$!sH%n!'cU$wQ]nf0!%7x:!#u`-!8irLS]o!xI>!v^-!vS@!u:$!DWJ=]!DW7-]pQ3!BsR%!u'G!sy73V!si+S]q!uL41!tW<!xD25!xD'r!tn/s!DBe$]t!tq&!v9,1!DVn5!t80fIfH!td%u!#ss'!'Nk%g01[kS]vf1f6f5Q1LfQf!sP$w!sW%!0+^%]x!?{g$!#|:%!&5/'!wV$!@EJ0KfMf2O3S]y!{6U!1ra%S]z!{6&{!{6E6!{6%6!{6/{!{60zO2S]|!{6?!sH$}!{6+}!{6s!{38!&9U$<!vi00!vi0MfOf4O3S]~!viU8!vi&^0!vi%^1!viE8!vi%8!vi-^1!vi/^0!s2%!vf:^0O2S^2!vf'^2!vf~!vf,!A`f$!{;$K!#76&vQ5Bf1f6Q1LfRf5O2S^3!{7$^!t\$JQ^4!1vR$!{72]oQ!|2$]~!wI$!1E4,NfPf5!1E48PfRf7!8{bQ!x#=!8r`%S^5!x#&6!x#E<!x#%<!x#/6!x#05!x#A!v@$7!x#+7!x#t!$6S5!wk$Q1Of:Q1LfVf9O2S^!D_m$^!4hE%^9!1E7%^!:a@>!wO+RfTf9O!8zZF!wE==!wE';!wE&<!wEE=!wE%=!wE/<!wE0;!wEA;O2S^=!wE+=!wE_D!96k+Q!w03<Q1LfXf!t=$!DY-$^!'J+%^?!;?p'!w,,0!w#3UfWf<O!8y\8Z?Q!5[h$!vq4>!vq'@!vq&!1t#$1H!vq>>!vq%>!vq/A!$|%$!t5%^@!vqA@O2S^!9<`$1wQ^!8k|%!vqDQDuO3fF!DeL%R!0wU/!#G$'[f>O2S^CO2S^!#us%^D!tk&2=Q39Q!5^<$!v$4@!v$'E!v$$!u8%!&:j0Y~Q!=1H$!sc4AO1O2S^FO2S^G!sf+f!%Q2/2=QZQQ!<}#$!sg4C!tL'!DX&%^I!sg,!$:S=f8!1R-$S^!{j?D!ww%D!ww-!tP5D!u9%KO2S^L!tS$!#dq&vf7Q^!$Dr$^M!xD=LO2S^N!#e]$wQ^Nf7!xDIQk!{{+Z!{{3EQ1LfafD!#C@%^!%'0%^O!98V$pB!$|,52=QZEQ!'_g$!u\4B!u\%PO2S^Q!wo+S^!%T-/3`!%X$$!$<H;f8!$:#3!$7W$5S^SQ^JQQk!$:&+f7fX!$x#>f:!ss=TQ3bQPs!0~l,9fZ!tv&>f:f[O3S^!85C%!@8u%!s@$;!$sc$!vs$1!vs3IQ1LfefHO2S^!:=o$^!4/F%^Wf]O2S^XO!$9|0!t12!s}$=Q!s\-!%MD2>Q!=2M$!wF4H!{N'Y!wC&S^Z!%Mm1>!%$z$^!}/'^Z!s7$O2Q1IQ[!5+:$^Q!5[U$!t-4I!t-'\!t-&!%N0,!1Vz'!v$+JQ1LfffI!yu'!#a$%^]!1W5%!%N9'!C;h%^!%,/+f?!tL6!8mZ%S^_!}|&!-_['!&-R%!#4T&if!|<$!8r]&!tl$!:4#+!3PR&012DS^!0;i6!t@+!D_{$^cO2S^d!+LT+!sF+P!sF%e!#R]$2H!u$3Q!sF%fO2S^gO!$9C0^!0<I0!sZ+R!sZ%!'c34^j!+M15^iO2S^kO2S^!4s`+!sT$mQ6`Q^g!+#q$!sY%^gO2!sj$!sg%!w#4S!tI%nO2S^o!w&&!<ZT1Q6[Q^!#Sz$!,my,!7ou%^qO1S^!8]Y&^!6[}&27Q^p!$92$!s}+s!+AV0!s>$Q6kQ48eS^!5g;'!u'$!'=y$Q^s!z2'!$6<$!u22T!y3'u!t0&veQ^v!#6E&!$vS4!63OD5!=^H+5@!#xVNS^w!tF,1I!2fk$!|o%CxQK8O2S^!:Z0:]S^yf0f!9`I,rfUO2S^zO2S^{fJfF!$tC+!{?$!sQ-q!9P?%^!#t|%^!5c-$!$B5H!s+$!''l&!~$2MQ^!@L;$^}g0432!s7$g009WS^~fMO!5db%Q3GfMO1O2!|b6!|3$!|P+^f!|A+^k!yx2!{|/^n!,vR?^o!sb-12W!{Y$!z\&^l!{Q0!y-'_0!{76!zT%Q!zy,u!zy,_0!zy&!sg'1!zy2u!tw$!zr0_1!uU%_1!zr@U!zr&_2!t%&3eQ_3!+4K:g00G:S_4Q4Z!$65,I!&0S%L!t5$APO!/<E>!85%/`!+1E-!$4=[!=hTOG5O8!$1N[!,V8D!'\SC!&<i'tQ1>Q3FO2S_5!-tm/!$2?H!']F$J!'Us,!u{DB!$-^Y4n!/>w1!$-^L!&2i?!;Ji$5!'XiO!<$I%O8S_6!$/Ee!BW`6!~<%!'~J0S_7!#<j1!$-r$QPB!~$0HwQ;Z!#?%%@!0/~%3!-Ng%!sO/!s+8!'~XCf0!#Y^-1LfsfVO2S_8O2S_9O2!~;3W!~;':!s4&fJQ2SQ_:!#3r$_9f5f6f9fGf:!&3g&Q3{Q^!#J\6V!sr'!#TI$!#7xUi4m4cstrpB214m!&4l$!%_k;00!%_k2\!$&`,\!%+iS^R!/;#7!#M`3C!#M`$C!#RY-I!0C}&vf6Q^HO!#RY?HO2S_<!%e^$wQ_<f6!#M;9!#KH$^MQ!&d~4!ta1E!ta%E!#OC?E!we'=!we$f9!u$'8Q_!#Fi%O!&eI3!t61G!t6%G!t6@!9GX%S_!+DO$!3WR%1vf:Q_>O!#R0F!vJ-YO2S_?!&F3$wQ_?f;O2S_!;9T$_A!vP5R2!#I`'^!#Kc$^XO2S_B!#P5,Df1!uZ>F!uZ%F!uZ@F!uZ'C!uZ%:!uZ'9Q_C!s@%!0;9>!uV+_>O2S_E!'c}$wQ_Ef!?U+&QEO!&f=C!s%=<!$MS$2!>]:$44Vf0O1O1S_!,=Y$G!#T#$1012G!sK%Q>EQ16f0O2S_GO1S_HQ4PQ!s1%I!$f[9!#oc%g045?!+rB$2S_J!;vL$!sV0!%H/$Q2HQ4Pf0O!;;p&!$ft2<!s'$Q3|Q26Q62!ta$!Dy1$!s1~!s1~!s1~!s1~!s1~!s1~!s1~!s1\1!2NU%!s$~!s$@S_KO2S_Lf0O2O1S_MQ65Q!s5%S_N!}[0112U!s'$!1m=%>f=!#4P%!#5O1J!#5O&OO2S_!/~&F=Q_!0uUl5Q_AQR2!$rC,_@f\O!&s4C!#6$A!#L}$!#5r8_HQ!#5XBQ!#5Lh_MQ!w]<!t~&!$sk$!w]5!9O0%S_QO2S_R!w]F?Q_R!w]n!#=W;\O2S_Sf=O2S_TQ1wQ_Sf<!#;&%Bi!$vl,_T!$v%$@!sf&_Pf>O2f!D:&&!s:%Rf?O!-O/-!t5+_O2f?O2S_Uf!/?x+1Q^!&?'%^}!9k''!#TR&1!t9-R!t92_!-y<-w!w99MO1O2S_VO2S_WO2fAO2!t=/!&vA4!#?M0L!#?M$L!#Dt-`!43=$S_X!#b;$^_O2S_Y!#dJ0_X!&1y-_Y!#dG,!#@c-!t9-M!t9%M!#@`0_W!#@I$!#rK$!sy-1vf@Q_W!&t01!u|:N!u|%ZO2S_[O2S_\!3]1$!#Z80NQ1LfjfM!#e:%_!#e:%_]!wD$!:,''f0!u9;O!u9%O!#Bs6^cO2S_^!uD%C!uD6!-]n&^eO2S__!&wf,!t31Q!t3%Q!t3&S_`!t6&!#b~%fEO2S_a!&x40_`!wU0a!wU7!t2-R!t2%R!u?'!tx/!t:%!#[_$!&wB+!wF2^oO2S_bfG!w+5SQ1LfofR!w+'!$@_%_c!w+$b!&p$$!w+1!th-T!th%T!th<!#[F%fI!v_-!sf-!{o$dQ3KfV!si$S_e!vH2d!vH0e!vH4!ss-W!tO13KfW!s{$!zQGX!#5b$O2S_f!|u$!vE2XQ1Lftf!Ef[&_!'gp%_g!vE$f!Ctp$!vE-!te-Y!te4Z!te/!$A1$!uE,!#Qg$!sC$g000mS_hf!6JH-_iQ_h!sK&!sZ+!6JH,_!#V_%Q_jQ_hf!6JH/45`!s`%!6JHE_k!tj&_!CyW$!6JH&_lf0!uR+\f2O3Q_h!s7,O2Q_kQ_lf0f^Q3Rf3!sF$!s2$O!6no'!'$[+!ud-QK!,:A%S_mQ1J!uY01{!uY0!7e:%Q_nQC!5Mc%g01cK!uSK!tV&_m!uP/!$+h7`!#4Y$!|N$p!#cQ%qfT!59w$JQ_q!{i$K~QL0f0fU!se3b!#<Q&rfA!#ZQ$UQ_r!&ya+!zL:c!zL,!6<00@fbO2S_!8Ue$_u!#9gDd!sp,vfX!$Iw$Q!0^o%Q_v!$Y;$!#s9&g0073S_wQ_hfc!}F&xQ1J!ta&!#b4%yg0086S_z!#A>$Q_hQ3GQ1Jg008[S_{fc!sV'!,G<$!uF'S_|Q3RQ3!7mV&3FO2O<S_}f4O4S_~Q_yQ!tJ$!yc+!$L'%!#Ag&!uE'S`0Q!tL4Q_{!s^'!sW+!,Hd%!$Ae'`1fd!sl&!tj,!v@%<f7O4S`2Q`0Q^~fe!#lf-e!sc%3!#vM>h!xW&`4!#vJ5i!sC%!#vG8j!s`'5!#vD1`6!#vD8k!t]%7!#vD3`8!#vD5`7O2S`9!#mc0S`:Q6`Q`5!{8%`!6RK&`5!#vD@l!tz'<!s_&=!u&3>Q6[Q`9!sE&?!#n6+`<Q!#n6'`=!#n6$!sm+!,Di-`AQ6j!sA%Q^tO3S`!,Dj,`!,Dj%`!$3<$O2S`C!#n?8m!w:&!t/%DeS`EQ`!D8k&!s%%!#v62!A$_\?Q!>m#d=Q1>QM5!60n$!/ay'M5Q4{O3S`!>l|H`F!sa1y!16A/!#iGR!vL0^x!#3q+M6!$6B&M!?x:$`!%f;%`G!s;&!#Q|%!#hR@f0fb!#55/L!+Xa%`Hfc!x?3o!z:'If_!3L%1!#5S:n!sY'JO2S`Kfb!u&%`K!tC0K!,2t%`LO2S`!%f?%`M!sP%!#Ix$!#hd;!+:?<!#h\$i4n3Cn0!s3$!s?$4n!u&,_sfWO2Q_!&og%_u!s;&!9Cg%e!#?j2cQ_tO!$mM$6C!s4$Q!#64$!#4e/!#4V1`4Q`6Q`8Q`:Q`;Q`>Q`?Q`AQ`BQ`CQ!{{$!$vb;!#wE&Q_4Q84!#w@/!C`^$!$7B$`N!sM&!s/+=6!s/&8`!%,52!$$4+a!||Z!4P~H!>}U'!&SbE!s=9!D0ZW2!%+X0!%&5J{!%&5252Q4rO3Q8<!%&5N!#zfe!CVfI!#zf~!#Bz$5Q8J!#z[4OM!tmH!wj@4!0TY0!#z[X58!'8FG!E`/-!v0W}Q!4WS-!srC!2:p-!u,:>Q!4X?$!%'Rr!-ckL!4U~'!#=Y%Q^q!8P;'!#>k$f4!#>j'f2!$D=%!$,m&!#{w4!#tA$!#{w1!#De+!,G2%Q?j!4#'+!>~C$Q1Jf7!#q<%3{f!&]1%Jf8!+Ug&Q~Q3{!%&pc!%&jG!-d[6`H!%&['!%#U$`I!#@]%OO2Q`O!#;\%fbfcQ`IQ`HQ2S!sJ'!CR1':flf_f<f>!-S?'!#B'%SQ`J!sQ$Q`!,HX%`LQ`J!#;3]!#;+-g00jaQ1I!#IE-cO2S`PQ_!$8?%!#IP0!#JA$`QQ_yO2g010oQ!sR$Q!s9$!#IfH`1!#KB+_|O<Q_}O6!#;jhQ1!&3CWO!~\arQ56Q_!EpJ&S`R!~=CXOQ`RO!1S4E!}?$!|2,!#O|%!#OI$!wc1!#Cp$Jf2!#No$2!{D5f0!zH':!;{#,!xP4nO!+}D%!s2%!su&!z&fO4O4O6i4o2Cd!s8$o!sn,4!CAy$7i4p3Cn!3h7$p!s9'q3Cn1!s9$q!sX'0!sE$014q!$+g11!$+g1D!sL$!':I$D!sRHo!sR11!sR:f`!$,[,`!$,gK!<~8&_!0vq%QF!$yJ+!CC#$!#oh&QQ1WQ_Bf!$|`6!<{3`!%2G1i4r3IH!xO$4r!s_-!$~mT1!$\Z&OfQ!D`N$!2I,/AqO3!ud39s!ud-^!;sc]!sV%Q1<Q!@sm-!t3%!=Uz$!$}=/M!#I+0Yf2O1f8Q1Lf!0Oa$`!3<[$`!'K:%`T!%u{$!tn72:!#rY'G!w+%1!#]>$O1!tc'!$m<,!$q#,!$pt?]|O!$uW@z!#Y$-U!$sg$`VO!$uZ]!$t|4!3g,%!t8/W!$u~+`X!$u~5]q!v$$!$u6-Q6OO3g047ff5f4Q1LfP!#QD$Y!#gi+!$T%-`!sM$`!3ez$`ZQ2[Q2!->V&`YO2Q]rO2Q3HO!$2-'Q`ZQ3!%?y%`Z!Ere'!t'96f5Q!$uy%`[!t'0]wO2Q]z!t0&!t',[Q]!'RS%`!FO`%!#@/&!$ns-`f7f6Q!$nj%`!%9M%`\!$nj$!#h@%!tX18f7Q1LfSf6O2S`!/Sm$!uc0]O2Q^0O2Q]k!t^-!si/9f8Q!zj'^Q1iQ^!%lq,S`!%6m%`^!u,0!sh0:f9Q1LfUf8!xE'`!xx69!xx5!%4w%``!t&$!v/&!$m7-`f;f:Q!$m,%`!%0}%`b!$m,$f0!tW3<f;Q1LfW!$5='!tT5;!tT3!sz%!sl/=f<Q!$j>$!te%3x!s?&>f=Q1LfY!#z@$S`c!%+94`cO2S`!,\f%`d!%+9'!$x6>WfY!2fT$!$s2@^!80'$!~/>^!9=e,!%$]c!vY5?!x/5e!t5,!%$~L^E!si/f!~l-g!~W5!&gF$!wg11f@Q1Lf\f?O2S`!;J|$`f!x752fAQ1Lf]f@O2S`i!x@%~!{%+!%16+!sT$3fBQ1Lf^fAO2S`!:]e$`!9$|%`k!x8+!zb$X!s`04fCQ1Lf_fBO2S`!&/B$`!%|~%`m!#k@$i4s2R0pB114si4t3Hb2!s3$ti4u3Hb1!s3$upB!&#S&!$y?/Q!B3P%=!y<FG!y<D!:J@,S`n!y?g^@!z72S`o!y':!;%/$!wn0Q1Of?Q^C!x6%e!x64Q1Of@Q!xV&!x-<Q1OfAQ!xT%S`!8n4%`!1EK&Q!3Jp%AO!:zU3[f]fB!$}q8]f_fD!$}qY^\!wOD!G4>-`q!vW&r!wRb_C!wR4s!v2%t!wU6!&,35!vl+GQ1Lfcf!:q1%S`!#cD%`!;f$%!zj%p!$}%?_fafFO!$}%N_O!vUC_O!uW4v!vRJ!$I5/!ud2IQ!$nh%`!'R5%`!?Sj%!u^0!${Z3bfdfI!${ZA_!#7`$!ENg3!uJ-!#7`,S`x!uM&y!uM5QQmO3fSf!%I=$_!$z?8h!E5w%`!&aN%`z!$z<4_!#=c%!$yu8_!%Mq&!$yS8__O!$N#8^!{T>g!w}4{!w6%|!uY2!0dH5!wl+RQ1LfnfQ!zR'!$5h%`}!'B+'!wr'!$wT7_^!v7%~!$'-+CQ3`!0ck1!$v_$!@^=-f7!3GP0!$v4$!0bz-f9!0by+f:fhO3Sa0!$v46!0bv4!uS+VQ^z!uM$a!#SF%a1!,LC%a!$9Q0!t$2!st$=Q!s\-0O2Sa3O!$v-5_!su$4!$8C&!$uY'a4!$0?,!$uY0_!%bZ-!$u:1!u-$WQ_!#C$$a!>~D%a5!$u4'!$t~1!#?80Y!#?8$!t,'!$tp1vfYO2Sa6O2Q^bQ^~fZ!#}B-!3as$a7!#}B>!GCY$a8O2Sa9!#}E5^O!#}E=_!tk'!#XV-Sa!-B\0_o!#}33a!-B\0_p!#}$1a<Q^wQ^yf0!%Nh'1Lf|!/^x%a=fG!<Jb+!s+$!$]f94m!wN3ZQa6O!#s=$9C!s4$!vT'!vE2a9Qa:Qa;Qa<!#f;2!,hS,!1#VDG!AYFZ;K!$fO0!$dy$!'E<Y!u825EQ1If5Q;!@sZ,vf4!15W'!%l_$4!#ff9!'Dn=!$d'$GQa=O2Q!$2P$fFQ_pQa=f5fCf6!0<jBp!$bVX!0ZH``~!$bV/!#9w:_!#9w,a>!#DC'!0r]B!&CF,!wK0!s%&<Q1>fRQ!$Lm|5!>c-'O1Sa!Aq#%Qa?Q^!As6F!sN&!@n%S!uf%3~!=DyBa@!sQ-!=Dz@aA!sQ-!=D{@aB!te;iQ^!%QK-aCQaCQ3~!sU/0!&Ey<5Q`|!@rS0`{!@rS3!>hd%5SaD!yc9!t@$!yS'!#;g$BFQ!3[h9!z9$2!#>W2aEfiO3Q!#;;1!sZ/^u!sZ2!3[e,aE!t0$!#JA&a1O2Q!#;R,^~fU!#9>-U!sj%}!tY$!;?#-aF!#K3$!&5?&Q!s7'!tW+!s7&SaGQaF!&5B,3~Qa!,pv&>QaGQ!FoD,!t5$:!u42Q1>!#:e>Z!#:E%!#:_4[!#:_>\!#:_6!#:\/a8!/vlE!#<,$H!#:d0!'YAD4SQ4J!+-=1Y!$+R-Sa!5=y+!=:Gu!&'TL}!&'T$a!$zi'!&+S<n!s}H!FcI+Sa!3HhE!,XlD!/S:E!#sdDa!$%>3!&'2+!+-iq!=:Q&!#Fr$!1tj%!{Y+!&%h&!F]s&!FxL,=zQPj!#L<%if5!sZ-2QR:!#=G7!#=MC!s+$aSaL!#af$3~Q1iQa!>}y-a!6O=%aM!}D%!#Dh$QaHf5!#BA2]Q1Lfyf\!#57$f6f7fKfM!=;F:!%~a:4m!#=kZ!#q@Bp!#q9m\f^!COi$b!#>}D=!vm/N!#8P'SaO!&[HM!yZ01!#?$,G!#?$}!#>s/Y!#>sIY!#>sUa@QaAQ!#=S>_!$KI-aPQaP!#=SOt!&\N0`s!&\N0!#=G;P!#:d%QO4!&\R+\qQ!&\87`v!&[y5!|,+KQ1LfgfJ!xl'!7KQ%aR!&[~;`r!&[j,`!-%c-HQ!se-!$cv-^~fJ!#=X-J!#=X&!#Y/%!#=H+!s7'!t9&yQ`x!#==0`x!sD/!#==1^_!#==A^dQ^hQ^jQ^m!#5[5!#:},!3K$D!#:}}y!#:}%S!#:}+!#:4F!%6kD!#:4hS!#:4xSaTQ!#8A,a!'3]%!#Et%Q!%JB$Q^kf5Q`}f6f7f@fB!#7nU!&5yX!$#v85!$#v44s!s+$t!s+$u!sh%!#sT+`g!'Vl%!#jN1Yf1O1!#j+'Q`!,7V%!sJ22O1fBQ!#oP$!{F&!#jv7Y!CbY$Q!#o@%a!+Do%a!+Do&!#8'aE!#8'~!#8',_C!#8'H_C!#8'taNQaN!#7sN!#dt;L!#8q-!%y$$Sa!36@$Qk!<>R,aW!%Zq0aDQaOQPs!4j+$!#L0$H!%ZG+Q2Hf[O3!#Nc;^Y!#Nc3X!%Z_9!yH$9O1!#jp+a!&@C%aYf]!#8U9aQ!tM-aXQ!#8U/!se,!#8U1H!#8U-H!#8U'q!#8U2q!#8U/rQ`q!#8U1q!sD/!#8U'!#:,$!#NW4_V!#NK-_Z!#N?'_^!#N'=^e!#N'?__!#Mx0Q!#4o1!6DA%!#Z:%Q!%Y/$Q__!#Ez2Yf@O1fPQ1LflfO!#E~,<f>!#56U!%@CQ!#4^6!s+$!$4P9:!&9C&!t=$!sc0!#^V>0!t='5!$;k'1!sL5!,LO$0!&7[&!#G]+1!u%%!&7I'!1L}&]v!4YU$Q]!>D+$a!&E5%aZ!$u4$!sV31LfN!';K&a!&D^%a[!sR&!us-!zq%!&=bF!#7~$3_!F'h%!&1x2!GZA:3[!}K&!'fI$a]!ug$!GY~&!,9B84:gSa^f1g04<>Sa_!C@o$!4[c$O2Sa!&@9%a`!,9K/!+E&&3^!'46$!#8J<26g04=Og04>8SaaQ!s%$!sl$!/41%Q!s;'Qaaf1Q62f1Q13f3!/1G$O1SabO2Qabf0!#65+!#8&+!xu&!/1i%i4v3mulp?100014vQ14Q_KO2O1!?b:5!&}$&3^!/rC%!~Z&3]f!?d4/@yQ3^Q]u!&|c0IO3Sa!5bu'HfJO3Sad!#6853]!4AX$!#5x/a^Q5BQa_!C?B%ae!%p-'a!$-@%a!'4|%!#5|53]!5#/$!t9$3!51i$!#5|'!se,!#5|-3x!tA,Sf8O2Sa!3='$4Sa!&9A5ahO2SaiO2SajQ3{Qai!#={&!#5]-!$LQW!#D]-!&]=;!#D`E!G=x-!$L&EGVQ!54|$!$K|$!:3:,!#V5$f0!w`3!>n#$ak!FRC&!#Sj&!#lG57Q1IQaj!w>$i!t'&e!s:1]!s:$fK!#6:,K!#DVF!~X'!~M8YQ!#Sh&!}<C!#B`F3!#B`~!#B`,3H!#B`H3H!#B`t`WQ`W!#B`L2Qa]!~{1a\!~{4`X!~{'acQ!~a8`V!~a:`Q!~X/!4N>%al!~X<]t!~X-`!=St-HQ!se-!~X-g04>]Q!~K&!$C>0!tO&g!Gi~'amQ`!'RL%am!$C-0alQ]!'jv%al!$BE,!#39,!st%_fUf:O2!GiB'a!#K;%anQ2gQ`_!|+&!$BU0!sb+Vf;O2!FOI&Q!$C_&!sK0!}F+!$B4'!sd+Xf=O2!Gi8$Sao!#5+5oO2Sa!$7z%a!$7z'^~f<!#Dp-<!#ly,^!#ly/!#E$2a!#E$/2g!s7'SarQa!#E31a!#E3+a!#E3-oQ!#E37^F!%lR/P!#E3'^H!#E3>K!%lR@LO!#l,B!#WU,!$z}E!#WUR]T!#VuI8C!#Vu~!#Vu']!#Vuy!#I%/!'Zw%!#Ne%Q!&-@$Q^L!#I%'!{#+afFO2!FKp&!9$#%:!#H|T!#:2$p!#Gk<1!#GE2!#:6T!#Gq10!||'!#G;'a^f4Qa_fNf3O2f2!4,^$Sa!$Qu%as!#Gq>!'Yt$a!'=r%at!#Gq4!&]$~!&]$@3!#JS%!91\$!+EY32l!$[j>!D}7%!+DY,2S!sV@S!sV4!HqC5i4w2I!8t>$w!s8$3!#Ma$0123i4x2!Hq}$4xi4y1!vQ$4yi4z1!1|$$zi4{4seg!#N3${o").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#,<lp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g00;fS10g01i@O1g01j?g01@<S11g00_^S12g004DS13Q!s%1g004iS14O1O1S15O1S16O1S17!s7%8O1S19!sy$kSQ11Q12Q16O1O1O1pB1000Q!tE$l5!sJ$mmS1:g000OS1;Q1:!s%$;Q1:g01oBf9f8f7f6O4g00DYS1<g00CYS1=g04@;f7f6f5f4f3f2f1O7g00D9S1>O3!sm$<Q1=!s/$=f0g020^S1?!t-'=g04AUS1@f9O1!sN$=g00h3S1Ag00:<S1Bf0O2S1C!sC'1]dS1DQ!s%$g02<[S1Eg00N<S1Ff:g003IS1Gg003fS1H!vJ$!vB&Ig02D:S1Jg04BiS1Kf<f;O2Q!sL&!vv,W<S1L!s]+MO1S1N!s2%OO1S1PO2O2S1QO2Q1BO2g01`DS1RQ1Bf2O2O2Q1Rf2Q1QO2O2g04D>S1Sg00FZS1TQ!uq'O2S1Ug0237S1V!s9%f8f7O4S1WQ1TQ1UQ!s>+6Q1B!wA$:ZS1XQ1UO1S1YO3O3S1Z!t7&!v='4ESS1[f<!sj31g00i0S1\f:f0O2O4Q1YO3!sL'W!s4$O3!sl%Q!sg%Z!sj7R_S1]f:!vS$4O1O2S1^!ss&O3Q!tH:2PCS1_f0O1!sQ&S1`!s-$g00aPS1an010!s#$20!zX$!s7/1!s7Gi201xi212e'i221sn20011!st$121!s%$2S1bQ1a!s%5i232n1i242nni251ni262opi271ai281bi292sxi2:2loi2;1ei2<1ki2=1in011230008111241012530126127128!s1D4012912:12512;!s4&<12=125Q1>!v@$MaS1cg007ZS1dg04FiS1ef<g04HDS1ff6f5!zP%gQ1ef<Q1ff9f8!s9%hO2Q1dQ1]Q1hg04IZS1if<f1!yI%]Q1gQ!s7$4O!zy$O2i2>1HpB112>f5!}Y$!}u%b!t\$Q1@f:O1Q1Ug009=S1jQ1Uf0O2!sM$UQ1@f;O1f0O3!{O+!s@,=!s@'!sx%!~b,f!~X&Q!~D'Q!~?'Q1EQ1Ff?Q1GQ1IQ1JQ1KfAf@O2Q!}='k!}=&Q!}8%7!}8'7Q1k!s2%S!zP3=f<O4S1l!s>3;!|v$!{2&S1m!sh+!{{'A!{B4Q1\f?!|_6l!|_4AQ1m!se6]f?!|Z,!|W0AQ!|3&Q!|-f!{v7!x@&c!y7$efBQ1f!#5h$O2S1n!s9+?f>!s9%oO2S1p!ye'oQ1ifBg02`WS1qf6O!yj,n!sA$f:!s]%rO2O2!yh%i2?3Hde!s3$?f1!y73@O1!v:-f0O4!yD,!s%%AQ1Bf1!wY,!y=1@!y=0BfA!y=-s!y=18!y='8Q1s!y=:>f=O4S1t!s>3<!y=1u!sh+!xY'B!sX32Q1\f@f1!y=4t!y=4BQ1u!se6]f@!y=:!t;7_f1!#6i'!yYl!yE&A!#;-%!t~$jQ1=!#=6$v!wo'!sF$3O2!~I%=!s=05!s='!xB,!~Z,!x:1E!x:0GfF!x:-w!x:1=!x:'=Q1w!x::CfBO4S1x!s>3A!x:1y!sh+!wV'G!sX37Q1\fEf6!x:4x!x:4GQ1y!se6]fE!x::!t;7_!|i$!x:y!~Y'JQ1ffDfC!v}%z!s9+!w=$O2S1{O!#9='{Q1ifJQ1qf>!~Q-z!s<$fBO!#9=%S1|!~Q'@2Hs!s2$@f1!x|04O2S1}!tY&!~D/!xx1D!xx0FfE!xx-~!xx1<!xx'<Q1~!xx:BfAO4S20!s>3@!xx021!sh+!x<'F!sX36Q1\fDf5!xx320!xx4FQ21!se6]fD!xx:!t;7_f5!xxf!w4$;!s%$c!wU+f1!#=[$!#?W$F>S22f2f1O2S23!#JL$S24Q22!sN'!s]'!sJ$!s]$S25!#Ju%25Q22f3f2O2S26!s;%g01ck!sc%f1n20!tb'!#:0$000i2A1mpB012A!s+$!#?a$;Q24!yQ$A!s+$5f0Q1Bf7f2O3Q22!#>,%!y/&IfH!y/&!sa$!yZ1H!yZ%f0O2S27!yK1@!yK'@Q27!yK:FfEO4!s;3D!yH/!sb+=Q!#5b+!tS1I!tS&!vu$8!tS1A!tS'AQ28!tS:GfF!tS5E!tS1!sb$!#6y1!tT1K!tT&3O2S29!tT1C!tT'CQ29!tT:IfHO4S2:!tl4!|N1;!sh&!#8><[fN!sj3>Q1\fLf=!#6Z3!sG'JfIO4S2<!|o4!sq'2!#KE3H!tf1=!tB6]fL!}=:!tp7_f=!}=k!#6~&QQ1ffKfJO!|B$>!s9+NfM!s9%?O!#6~&2?Q1ifQQ1qfE!#6~+2>!s<$fIO!#6~&2@!#6~&B2Hc!s2$B!#6~+!y%1J!y%&!s^$A!y%1B!y%'BQ2A!y%:HfG!zW5F!zW1!sb$S2B!#8=5[fM!sc3=Q1\fKf<!#6Y3:!xh4MQ2;!se6]fK!xB:!t;7_f<!xBU>O3g032gS2C!vm0L!vm&4O2S2D!vm1D!vm'DQ2!s2$S2EQ1SQ2=!s6$S2Ff1!y0&!vA$2E!vO/2F!s4$O2!#7b,!tG-M!tG&5O2S2G!tG1E!tG'EQ2G!s2%!wO-!xA4KfJ!xA5I!xA1GO!#Ja2RQ1ffLfK!uO%H!s9+OfN!s9%I!{-,IQ1ifRQ1qfF!{--H!s<$!{p%O2O2f0!u^6O!u^&7O2S2J!u^1!uR&RfGQ2J!u^ENfM!u^5L!u^0!t:%8!sr,!x]&!tY$Q!sE&9O2S2K!tY1!}C$S2LQ1RfIQ2KO2S2M!xM2L!xM0M!xM8!t7$R!t7&:O2S2N!t71!u^5RfJQ!sL%!wf0WQ1ffQf!#As$2O!s9+TfS!s9%P!wf,PQ1ifWQ1qfK!wf-O!s<$fO!wf8!tw$T!tw&<O2S2Q!tw1L!tw6!zs'=O2S2R!w&/!su$V!sE&>O2S2S!su&S2T!sx&NO2S2U!vs2T!vs0U!vs5!t$$W!t$&?O2S2V!tw+!tk/Q1BfO!vd4\Q1ffVfU!vQ%W!s9+YfX!s9%X!vd,XQ1if\Q1qfP!vd-W!s<$fT!vd5!th$Y!th&AO2S2Y!th<!vK+!#CU2E!#CU,!s:$;f2f1O3S2Z!#CS&[!s>&!#Z0/E!#CV/\!#CV&\!sR&3f2O!#D<%g02Qb!#CV>!#CQ6[!#CQ2Ff\!u`&!#5a%]Q1Bf2!u''Q!s6$!uV6R!uV0d!u+%!uP'^Q1d!#E}0R!uM0_!uM'_Q1d!#E}&`!#E}+K!uMKS2a!uP'^!uP/S2b!#E~$Vf3!tn$!s2$O2Q2aQ2bf0fX!uk&HO2S2cf:!u;%XQ2cO2Q1[fc!#4>2SQ1\fafR!#AM;_f!#eZ-!#EX-[fd!sS3TQ1\fb!~P$!st9`f_!st+!#Dy1[ff!sT3VQ1\fd!{t$!su9bfaO4S2d!sx0!su%!#D?2g!sb3cfb!#7E4a!#7E0!sC1WQ1]fe!#>95S2e!t18WQ1_fV!#><W!~q,jQ1ffdfc!{,%f!s9+gff!s9%g!~q,gQ1ifjQ1qf^!~q-f!s<$fb!~q'S2h!#CG&C2H1!s2$C!#CG+[fe!u?3UQ1\fcfT!wO<af`!v+-i!#3W/=!xM22!yM4`!w<?VQ1]fd!#BO9!yI7_fU!w9D>O3Q2e!{63h!st3dfc!y:5b!t|?XQ1]ff!t|6!{T4j!sa3ffe!t;5d!t;?ZQ1]fh!t;<!{o1[fk!sf3[Q1_fZ!vKH!zM+nQ1ffhfg!y_%j!s9+kfj!s9%k!zM,kQ1ifnQ1qfb!zM-j!s<$!z|%!sY%l!zM'D2H!#fM$D!zM/i!u-3efd!vH5c!vH?YQ1]fg!}q8m!zk0!w^6ZQ1_fY!vD3>O3g04K4S2nfnfmfl!v}8\fifZ!t=+S2o!sJ3gff!sC+pfdf5O8Q1dg04LVS2qfmQ2pO2Q!s0%o!va$2nfo!t@%!sr3hfg!v55f!v5/S2r!sF3\Q1]fj!v84S2sfef2!t\$Q2qfnQ2s!tW%nQ2r!tW'p!tY%!sz3]Q1_f\!#w8+2tQ1Yff!su-oQ1Y!su%oQ2tO!#zl$N1fq!sy'fgO6!z3$!z6%BQ1KfnfmO2S2u!yw%2u!u'$8O1S2v!sh&ORS2w!#;I$Q2uO2g00d2S2xQ19g023WS2yfpfm!z8'!t/3ofnO2S2z!t/&zQ!t#%Q!sz,zO2Q!su$Q2yfqfn!sn-!|+$rQ1fflfk!{>%{!s9+!t$$O2S2|!|+,|Q1ifrQ1qff!|+-{!s<$!|[%O!#CF%!tq-qfpO2S2}!tq&}!tq41Kfrfq!s:%!tw't!s7%O2Q1jQ1;!#]l%sfrO!#]l$S2~!#@a%;fYQ2~O3S30eQ30g02MBS31Q1KftfsO2S3!sX%g01aFS3!~v$22Q!s<&!#B:%1J!s7'S34Q32!#GH'dQ1PQ32!sO+34Q1PO3!th%!tb$uftO2S35!sd&6Q1;g006KS37!uS&vfuO2S38O2!#`5$Q1IO2S39!vA,wfvO2S3:!sH,!v7'xfwO2S3;O2!#CZ&!$-,&d!sp,<g00PeS3=g00QAS3>!sc&yfxO2S3?f1O3pB0000i2E2HapB012EQ3<Q3=!so'!t?$3?O2S3@!t9-!sN$7Q1If^O2Q!u&'f_!tx1f`O2S3A!tq2!t-%!t\$fa!tR,!tL;faO2S3BO2S3C!tN/g00P4S3DfxQ3A!zJ&BfxO2Q3C!sf'Ffz!sk&bO2S3E!vM3g04P2S3F!vw,{fzO2S3GO2S3H!z6,}fz!{%$8O3g02ZhS3I!#H?&!#HS$!sO'~f{!|,$3Jg005NS3K!t&,|f{O2S3LO2S3Mf0O2O3i2F1z!up$FO2Q!s{:p+01@f|!s~%NQ!sy/}!s='O!sv%!sq%S3P!|y+f7O2S3QQ1df7!#m$%f0!t29Bf!#l;$!t/-!tI%~O2S3RO2!t2%S3Sg00QeS3Tf~!v}&fO2S3UO2g00RFS3V!{}'UQ1BO3O!#;I$;!st$Q1]!t0+fgO2S3Wg002lS3X!sF%3W!|U%F!s5/!#Mj+02ES3Y!sB,!z/&!s1$!#3f+!sc$A!t4&hO2S3ZO2S3[!sV%3[Q3Z!x{,g00S<S3\!sZ%3Z!sK&Z!#Pa%!~w$!sp%iO2S3]!t,&BQ3]O2S3^!z<%3^!sV$!s{/cS3_!sP,!v3'!#No&!s4%!ul$C!t-&jO2S3`O2!sH$!sn+TIS3a!sM%!sC%!s`%`!sL$S3b!#4\&!td$!#rh%fkO2S3cO2S3d!s=$!sv/oS3eg00UKS3f!sZ%!sP%geQ3gp-0!s%%!zK'!s%2Tg00;:S3hg00HOS3ig00I;S3j!#59$GfS3k!s1%1GS3lQ!s%-g001fS3mO1O1S3nO1S3oO1S3pO1S3qO2S3rQ!sn']SS3s!s1%^<S3t!s1&]!$5h&3uQ!t6$Q3pO2S3vO3S3wQ!sY$Q!sB,o!zp%xO3O3g00IdS3yO2S3zQ1TQ3hQ3i!t?%!sV'lQ3qO1S3!}`$|!sB'w!s/'x!sN'nO2S3}O3O3O3Q!sy%~!sy4|!s]4mO2S40!s[,41!s[4!ux&Q3vQ!sP02!sP4!td+}!sP$S4!sS,4!sS640!sE+5!sE'!u}+!u3'!t_+!t>+!sr+!s\+!u',~!sn4!sw>!s\Y!tU=!s\TXQ3hO1!wz%!s$_Q10!sp$g00V^S46Q1;Q!s+4g00JPS47Q1;f7O2S48f7g00<FS49Q1;O1O4f7Q!s291!su1!sj$4O2S4:f3!sM-2!sG05O2f7!s2&6O2S4;O4O4O4g00<dS4<!s\$g00JnS4=g00=fS4>!s;'>QS4?g00?0S4@Q4@g00?PS4AQ4=Q!sL&Q4?Q!sB$Q4Ag00=BS4B!sB:@0S4C!uz%L9S4DQ1;Q1L!$DT,4EO2S4Fg00WaS4Gg00@[S4H!sN$BO2S4I!u-$AeS4JO7S4Kg00L\S4LQ4@O1Q!tG9Q!tB$Q!t=,!#3-$4MQ4G!s<-5O1S4NO2S4OO4Q4JO7O8S4PQ!t'+!uh8!s=<KQ!tdO!xx$Q!t_$I!tL+!tI[!t>@Ig00A>S4RQ4F!t8&S4S!t9'g00XHS4T!x/:XlS4U!sB7f9O6S4V!tJBMQ!tE1W!u\]g00YPS4X!wC:O6S4Y!wHJOQ!z$$Z4S4Z!z[%M>S4[!sB$FQ4QO3S4\Q4MO3!w`~!w`&KRS4]Q!{X&IO2S4^!vL+_!tDBg00ZW!s?7O5S4`!v'JIQ4]!wi,O8!ub{!xx$!uR,a!t4D!u+F!~%+L!~E+1S4bO1S4cO2S4d!t=+e!t=,S!uZFg02NFS4f!tQ9T!u#V!ty'4E!#4:$g!v-$!xe%PO2S4h!tz&!snH4O2S4iQ4GQ4g!x$'7!tg<!}w9:O6!t:B!t/%!tg'!t1%!w{_d!sv$i!u_+!srBT!y-\!v2'S4j!ut;;O6S4k!uHcM!#7g/S4l!su,!u4]!v?'S4m!wgE]!wg,S4n!}w%!s$3g00BE!sn,AO2S4og00Bgf0f!#Y7$=Q1>O2S4p!#ak$g00E3f0!$EO$>O3dg00E_!z9$Bf1O3O4S4qi2G4__ffpB212Gi2H8__varmap!s8$Hi2I5__wit!s5$Ii2J4__x1pB012Ji2K4__x2!s4$Ki2L4__x!#Ql$Li2M4__x4!s4$Mi2N4__x5!s4$Ni2O4__x6!s4$Oi2P4__x7!s4$Pi2Q4__p!t0%Qi2R4__p!t0%Ri2S4__p!t0%S!#LHB<Q!$IP$!#N\'f2f4!#MN&!s8&3!#N3$4r!s6&8!#Ni,!$;u%4O2Q1cf:Q22f4!$V5$!si05!sY$g00[;S4s!sA07!#R|$f6f:O2!sa$3!#Y+/!#U%$8!#YH2!#Yv&;!#Rm&f9!sI3!#]w%f:!#]v,!t5$!#]i$f>!s9'!#]_,!s7$<f7!#jT+Bf<O2S4tf!yd$u!sI&:!vQ&!sJ':O2Q1d!t9&!tW1!s+V12J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$Sf!#^M$Kp+01Hp+01GO2S4vQ2v!#[u%PQ4!s1'!#V1&!#[Q%fmO2S4wO2S4xO2!#TS%FQ4wO2fmQ4v!s5'Q4xfAf2f3f5f6f=f>fBfCfEfXODi2T7__arith!{p$T!v>,@O2S4yQ1df@!vA&ei2U2H9!sO$Ui2V2H8!s2$Vi2W2H7!s2$Wi2X2H6!s2$Xi2Y2H5!s2$Yi2Z2H0!s2$Z!{O$>!s+$0!#}:$!#}8/!$WD%i2[3Hal!sY$[i2\6__sat!su%\i2]!s6%!t9%]i2^!s6%!tU%^i2_!s6%!tq%_i2`!s6%!u5%`i2a2z4!s2$ai2b2H!s2%bi2c5heq_j!s5$!#h~+fY!yE%Y!$K7&4zeQ4z!#b>%Z!#fh%34!zP+ZQ34O3S4{eS4|Q4{Q31Q!#e?&4}!{Q+!s:'!#X}&6Q35!#f?15!sD/!{^'S4~Q1JQ38!sx%50!sF$7Q1IQ3:O2S51!}#+Q3!}$+Q!#dN/000S52!#cq-Q1KfzfyO2S53!#c{2S54!#eL553O2S55!#eL0S56!v7&_O2S57!~Z,`!tX,B!tX38!#eK/b!tN59!tN03EO2S5:!tF1;Q3Dfy!t'$S5<!tC&yO2Q5:!|P+f{!|M&cO2S5=!~[3S5>Q3FQ3MQ3Jf9O3S5?!#cz%3!w0$@!#d0>Af}!wd$5A!#d0/~!s=%!#d,/5BQ39!#cl:Cp+01@!#co6A!s@+!#co%5CQ3Tp!#bH'S5DQ!#ca+W!#ca3A!#ca%3Z!#37%!#b&$O2Q3[!#7p+S5EQ!#cF$!sE%S5F!w~'Z!z[,BQ3^!#be%^Q3]!vh,S5GQ!#c0$!#b]%5H!sL$]!#c3-3`!#4}%!#ag$S5!$>Q%5I!#c%/S5JQ!#c#$!sN'KQ!#b+'!u9%!#aP$!#;&,S5LQ!#bk$!#ak%5M!sW'c!#;a$5N!s7&!tQ%!$\R%flO2S5OO2!s:$!st,PQ3eQ!#bd$EQ5OO2S5QeS5RQ5Q!#ZP&!#Yf&!#XI&Q!#Ws%Q4aQ4oQ4qpB212G!s+$H!s+$I!xn$!s1$TS5SQ39e!s3$U!s+$V!s+$W!s+$X!s+$Y!s+$!#6;I!sR$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$cQ!#4Y$4}Q4~Q!#3Z$51Q52Q54Q56Q57Q58Q59Q5;Q5<Q5>Q5?Q!{w+5B!|~&d!#l+&5CQ5DQ5EQ5FQ5GQ5HQ5JQ5KQ5LQ5MQ5PQ!v`$!#@y&!vf37Q1;f1O2S5T!vk,!#H^Pm!#H1:3O6S5U!#H1-mO8!wn;!w2$J!#C@$S5V!t~'!#8h&0O2S5W!$9N$!s7$!u&$X!#>Y3QS5Yf0Q1dfnQ1PO2fnfDO3!t1$T!s`&mO2!xr~!xrIO4!#ut/!~z$g04P!$A[&[O2S5Z!#4B%35!#{?-wft!#5T$[g03^i!#5|/!sV&8O2S5\Q3Kf0!sv&\O2!#5l+!#5A&\Q35!t8%]O2S5^g00noS5_!sp,1]Q5]!sI%`O2!t6,5\f0!st'g00oK!tT'GQ1IO1S5aQ5aQ35Q5`!#}5&;!wq%Q5aO!#}I&36!#=_'[Q36O3S5beS5cQ5bQ31!#<e+d!#=_,8!#=_-50Q38!#=_18!sD/!#=_'5eQ1JQ3!#E^$S5fQ!#=_+;!#zU,Q3?!#<&'!#<^/!#zL1Q3G!#zM?3H!#{h7`!#{h-a!#=<+E!#{^=c!t7@5=O2S5g!t:1Dfz!sz$!t7&zO2Q5g!#=0+|!y&&d!y&$!tH2FQ3OQ3Nf:O3S5h!#3{'O2S5i!#=&+3S!#<N&j!#8A&RQ1]!yi$RfeO2feO2O3!#<g:Dp+01!$WH$5k!#<j2B!sC+!#<j&l!#<j%!#w7%!#<g+Z!#<g3B!#<g&]!#:T%!#;a$O2Q3^!#MY-Y!sB,!wK']!#<a-5I!s?%5IQ3`!vD,!#<^%!#v{%!#<M%!#<[,cQ3d!w>%3d!#<N/!#<K%!#<2%!#;^'!tr%!#;4$!#PL-!#<E$!s>'!{4%O!#QD,Q4xp+01F!sW,!#<$&!#K`$S5meQ5m!wt&!#8C3!#mB,!wJ$nf!#<@'O4!#8U+!#[bE!#dm$16IS5o!s='!#]8$!#lP%2S5pO3S5qQ5p!#d}'!#8RE!#3X'!~}$0!ys%f0f1O2f1!x8&!#Ou'f0fo!yT&Jp+01IO2S5rO2!s|$T!#5r&!sF$Ip+01HO2S5s!zo&5sfnO2fnO2O3!#8f~!#8fH8Q3KQ5^Q5ZO2g04Q=Q1IQ5]f[Q!#5n$5dQ5eQ!#4o%DfvQ27O2S5t!~J&!#Q{+!$ih$!~R'x!$aH%!~K/S5u!#5Z&?O2S5v!#5]+53!{~,H!s\3w!#5`0L!#Jb4x!#5c0M!#L#2y!#5f%3O2S5z!#5i+4O2S5{!tG&2G!tG3|!#5o/6!tF5}!$2R56!um0!sM$~Q5hQ!#4}'5j!sV'\Q3R!%-O$!#B8%!#4#+2NO2S60!#4&+2N!#4&;!tF%;O2S61!#44'6!$:l%F!s5/!#Fz'62!#4A'61O2S6!$p~%!s4$!$-J2CQ2QO2S64!wj%64!s6$!#I@'65!#4T'!sN%6Q22Q2Q!#4W-2R!$+Q'2RO2S67!yC%67!#J4068!#4g'!sN%9!uu'RQ!$-83EQ!$[w&!uM+:!#4x'2SO2S6!#8['S!se/!#Yf&2V!#J2$!#5,'S6<!#50-2VO2S6=eS6>Q6=!#`Q'!#`T3!#~7'!#}}&!#5P2!#5V,3O2S6?f2Q4:!#|]$!#5]4!#oks!#5w$MO2S6@!#f9&6A!#g`C!#H386O6S6B!#mKG5O2S6CQ4RQ!tF+!#u1G!#olP!tu97O6S6D!tuA5p!#m6/!#o7=!uc@h!#jc/!tAH!#oIN!wp/!#nwr5p!u++!ve98O6!#pG\mQ4V!sd/!t^Fq!v7'!#mb'!#=RF!s+$L!s+$M!s+$Q!s+$R!s+$Si2d4__p!#lL$d!}}<!#i4$!#hb%!%$r%4!#B0-3Q1cf6Q2!#Xz,P!#P/$<!#l+%!#i5&!sq%!{e$EQ1cQ5{f9!s[%5{!%Jq$!#8O%f5!#8~1!s+;!#hX<!#hF/!s+$d!#hL$5r!#h=&fA!#KM$6FQ22Q5r!#LA%!#81,HQ2YO2S6GO2Q2YQ6GfAQ5rf5fBfDfEfGO=!w;$T!#:X+5s!%&7$!#X+~!#X+H!#?$%]O2e!#@B55tQ5uQ5vQ5wQ5xQ5yQ5zQ5|Q5}Q!#=-43Q!#<w'60Q62Q63Q65Q66Q68Q69Q6:Q6;Q6<Q6>Q6=Q5VQ5Yf0Q6FfAfE!#UL'4y!v3~!v3Of[O2eO5O6O4f2O5Q2wQ5ZQ5[O2!$u:$g04Q`S6HfvQ!$V;1rfq!$Wl4pQ!$Wl-6IO2S6JQ!se7fQ1]ft!$Wv46!$y0$6L!$^P$g04S8S6MfvQ1\g04TOS6NQ6IO1Q6NQ6KO1O2g04UfS6Og04W;S6P!sE&P!sE&S6Q!}x'R!#ZD%!#C%,:S6RO4Q1>Q1?!sJ$0!s/':O2O1S6S!tT%XPS6TfvQ6QO!%7w&6Mfx!#I#%6!%+T3tfs!v=5r!v=1U!u<%!$[e2Q1]fv!v86V!uD%Wf1O2f0Q!u-+!$f:'=g04YiS6Xf0O1!u=&!u6$Q6Tfxf0O2Q6Mfz!u&$!u,:vfu!u,5t!u,1Y!u,8jQ1]fx!u,6Z!u,%[f3!#M>$!u1&i2e2c3i2f2t3!%Jy2e12f!$k66g04[?S6\fxQ6WQ6O!xS$U!x[&!v=$O3!$dD/1!s41i2g2c2i2h2t2!tB3g12h!sT1S6]f<O!$yL,6!$}A/6]!s4$!#88%!$bu$DQ6Hfw!v93sfr!vs5q!vs1^O2!sb8gQ1]fu!vu6_O!$%?&!tK'!zS'w!xI&6^!|4&_O1O2!vM'^!vM&!s;$S6`Q!{f1!yF+wQ6`!{Q/y!yJ<uft!uU5s!uU1a!yJ8iQ1]fw!uS6b!tk%c!{Q=Q!{L9y!{L'{!{L?wfv!u$5u!u$1d!u$8kQ1]fy!u$6eO1O2!{I2!{=KQ6\fyQ6c!wi'a!wi&b!{8E!{+E!zq0HfxQ6U!yN&!%'?-6HfyQ6a!zC%yQ6b!yt<zQ6[!tw'Y!tw&!~A&f!yb;zQ6f!yb/|!w`<xfw!w`5v!w`1g!w`8lQ1]fz!w`6h!tk%i!ybT|!yb'~!yb?zfy!u$5x!u$1j!u$8nQ1]f|!$oS4!y_a|Q6i!wf'g!wf&h!y_m2CQ6Hf{Q6dO2S6k!s3&eO2S6l!%0R06k!z90l!#6+36Hf|Q6g!y~1!s;%h!s;4}!v\3yfx!w>5w!w>/!{M36Hf~Q6j!t%3p!$`F$!so1oQ1]f}!wb5!sy&1i2i2_HpB012i!s+$D!#B~6!s/%pB212D!sR711!sR9!tj'JQ!$tn%\\fzfyfxfwQ6^!#Zl%]O2S6mfpf0f2fTO:Q2wQ6mQ2qfyQ6^!}v$!$$?2qf{!~C%!#q=,_O!#q=/!#DF$ef{Q1f!$lU$O2S6n!s9+xfw!s9%o!#J>%]Q6oQ1if{Q1qfoO!$p0'6n!s<$fsO!$p0,!tX-}!yY$!tX%3BO2!u^$^=f~f{flfkfjO5!#vi+k!uC0cQ1cQ5WQ1df0flO2O2g02V`S6pQ3NQ1\!$h&1mO!#l#&2O2i2j3rho!ue$j!tz%!t3'l!t3=!si$Q6pQ5A!t-3A!$s9$!t-'!t#'!vh+!sJ$Q1f!$0-$O2S6q!s</!$iZ&6r!vn,rQ1i!sG&qft!vq-q!s?'fx!vt/!u4$n!u4=p!u4+k!u43D!$sy$!u44!sp:q!sp'!sj/Ep+0!#`1$!t+3Efr!t+5!v80EQ1f!$/L&S6s!s<-p!#q-/S6t!v>,t!u}&EQ1qfx!v>-s!s?'!vs%O!z4,!u<0s!u<7G!v,$!u<7G!{l%!u<'!ss'X!%8t$t!ss7H!tT$!ss7Hfu!ss$1O2!y;2I!uk&C!vm+S6u!sB2F!s~+S6v!v/,v!un&IQ1qf|!v/-u!s?'p!vg'O!$zJ0!#Ws$df3fv!u>7!$?D$!u>7K!zA%!#XM$!$50>Mp+01!%E5%]!sl3M!$t$%6!#4B/Q2vO2S6wO2S6xO2O3i2k1q!yT$k!vQ0M!v5&!x&$!%bF$6y!sB2!#q4&O2S6z!vQ,z!v8&MQ1q!v;%!vT,y!sB'p!w4'O!#4n2!u:-Op+01L!uW:O!zH%f8O2Q!uB%g01AnS6{!sG&P!t7$O2S6|O1!w]+!sj&6|O2S6}!#js%}Q6!%h$$!sc+Qf~O2S6~!s`6~O2S70!s`%70!s`'!%#>,!tK+OO!$~C%7!#]?+uQ71O3S72eQ72Q31!sV&Q!s[$O2S73!#[g$!$%;'!s7'!v=%1J!s7'S74Q73!$%F073!sO+7!%#@2p+01R!t9$O!%_p+!#rp$!y'$75!#rp+2v!#rp'6w!#qO176!#rp/2v!#qP377!#qP/!sh,S78!#qL%79!tI&!tf%Up+01T!{V%!%$V+p+01V!sE$!s@$!$/i,!sC&W!sH$O2S7:O!$$j3!$Ay/p+01X!sY$O2S7;!$~|DQ7!%%Z0!$']+|!$']-}!tf1!yK$7<!tY=p+01@!tLE!sM$O2S7=O2S7>!tT1D!u>$Q7<!}%&B!uN&Q7>!sj'Fp+01Y!sr,AO2S7?!vB5FQ7=!|c0\!s_$!|f$SO3!#4'>]p+01!$@4%KQ7!%|U$!#@z%!#4e@^p+01[!s`'!tr+BO2S7@!sm/!|@&?Q1BO3S7A!#3,:`!t^$O2O2S7B!sz0DO2S7C!sz%Q!%'5,p+01_!tZ$O2S7!sL$E!sy0a!sC&O2f[!u~Ab!sr$!uD0!t/&`!s@&S7FO2!v=Mc!sb$!uD%G!sz3a!sC&S7HO2S7I!vM6D!vM$!vJ;e!u&$!t}7c!s@&S7JO2S7K!t%%S7L!#{]%b!vu,!sG$MO!$0k,7MQ!#{g2cQ!#{g,p+01KO2S7N!#y5%cQ7N!#4J$F!s5/O!$1&0!s=%!|p&7NO2S7O!#76+!sa%d!t0,LO2S7PO2S7Q!#7E%QQ7!$VI,!#{q%d!s;$!sF$PQ!%'12p!#9'%7!#{{&eQ7RO2S7S!|}%7SQ!$1a5!sK%!v''!#{u5f!t+,!u=$TO!$1y5fQ!s>%!sl%TQ!#{|3g!sl,OO2S7UO2S7V!s@$O!$2;3gQ!sF%WeQ7W!#|-<!s%;!${i$i!%&6'\AS7X!uG$!%%$'!s%5{O1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1O2S7_!%#B&!%&R07[O2S7`O3!%&8/7YO2S7aQ3|!$|3%!sC%!tY%!sq,!sR%\O2!s|-|O3S7b!s[8}O3!s4%g00\jS7c!ui$HQ!&Bg3!s%~!s%f8!&Cy$!s$~!s$4S7dO1S7eO1O2!vo,40O3S7f!%$x'3yO2S7g!y\2!sV'!w4+L!s%~!s%z4c!vBE!s$yS7!#_V$7i!vf&!vr&`!{j1ZO2S7jQ!{_%S7kQ7_!{i5!wH'7d!sy%l!{t'1FL!s-%G5Q1;Q4bg01GV!t,$t!w|'4!xj$14!s9'BO2O4O3O2S7m!tZ1]O2!}=&n!tR5!tB&Q7mQ7k!sE@!st&^O2S7o!uC=13!s%~!s%~!s%$!|`$!s$~!s$F!~-+m!%8P'!w,/i!~M,!x=7!wL~!wL~!wL213Q!|t$!s$~!s$H2Q7f!#:A&!{q-oQ!{f%!s$1!#6l%p!#6l%!#6u'!s8K!%:>8!$;M8!$;Y3:O2S7qf5!%8n,<!sG0<O2S7rf8!sG,!%99-!sO-;O2S7sf<!sp1!s[-!tY2;f4!sQ-3!s='8f<!sw&9O2S7t!%:+$!$=7C!%7/~!%7/,!yy$4EO1S7u!#6y$v!%7<iS!$>QY>O6S7wQ!%6'^Q!%5bO!$On$Q!%5X'7vO3!%5Uh!%4pBQ!%4UOg00_;S7x!s7$^Q19O3S7y!$;%,!$<HZ!wN9?O6S7z!y[H6O2S7{Q4RQ!t^,!%/G~!tD%NO2S7|!$EY&7}!saA7|!tnS!stC!yO'!$V:$7{!|a,4N!|Y%~O3!ym'iQ7yO3!$VB,!v;{7~!$DiG7~!$C8/!v,i\!uTKS!uv[e!zl;@O6S80!vw]!%6$;AO6S81!%6$b!zv%!#3n$!s+$7{g02kG!yV$pO2O3Q4I!y4Ml!#3=Ii!%7G082!%5v6!$GDaN!s+$O!s+$Pi2l4__x8!s4$li2m4__x9!s4$mi2n5__x1!#bD$ni2o!s5$!%4^$oi2p!s5$!#sA$p!s+$!$HG/!s+$d!#V6S!%4O'3f6O!%4q04!#Ww,f=!#XM-6EQ1cf?Q22!$Gz0!sR&6!s_%!%4b19!#\O$f7f?!#oN$!#XQ+<Q78!sR'cfBQ22f9!#ko'!#qV&=O2S83Q22f=!sB+!t#$>!#n+$f;fA!#pK$7!sF&O!%3r,BO2S84Q1dfBf9!sc-@Q3Kf<fBO!&L5+=!tD/CO2fI!s7%84fK!#fB&!tA$]fAQ1_!&T%$!#\T%!s|+!ux$7A!#f>-!s+t!%5HN!%yh$m!s+$n!s+$o!s+$p!s+$!$LF;!#bJ$kp+01jO2S85!$LU&p+01Q!$LJ-!#c<-mp!#gY&S86O!$Ll0i!#^R+QO2S87O2S88O!%6;&iQ87O2fVf=!t0%!s}4!%|c$89Q85!sV&6Q87Q88p+01ZfN!%6d'FfKfLfMfRf<fefffhflf{OO!}i$!$g]%f!#d5$ei2q3H1!$,I$!~>%!$Jm=012Zi2r2x!}_%r!$JmD!%6iHs3Hd!%5J$s!s+$!$KH;i2t7__sat!u$&ti2u!s7&1!s7$u!s+$!%#}1rg00b0S8:!~W$B!s+$<Q!#h=1T!w]&O!#wh6!sC$!{L$!|1$!#wk$!#y|/U!#y`%Op!#df$O2S8;!sB2!#u&&O2S8!#oy&]Q8<!#y`%U!#y|%I!#y|+8;!sB'p!#fk$!s$%S8=i2v2Hq!zn$v!w#$k!uJ6Sp!#wQ$!uJ8!sC$!$t>$<!#k&%!#uX$S8>!#nD$!#lh<!t]$R!t#$!$2d,!$,f$!#lR&8=fK!sd9Wp!#vB+!sd,z!sd%!tB&!#kv&f0!#ku%S8?!w7$!#h2%!&<:&BO3Q2wf2f3!#wa'8@Q2wf1f!#4B'Q1F!&<O$!sU$S8!#4I%Q8AQ2w!$Yt$!s8%g04_]f!&\L$3!&<h;!s+%12!#:i$7!u#&8?Q8@!#4N,!#y6$7f0!xI&G!#w8%S8B!#|p+7!$}O%8C!#6>'|Q8CO3S8DeQ8DQ31Q7;!#|U2;!#|U2!%S1%8EQ7;!#|U1;!sO+8E!#|U5Yp+01XO!#|U+75Q76Q77Q!#{>1\p!#5-$S8FO!#{A3]!sH$O2S8G!#{D7^!sK$O2S8HO!#{D>7D!#yg?7E!#{,6p!#v<$!tb+p!$'6$!tU/p!$+H$S8I!#{6@G!#{6HGO2S8JO2S8K!t]1D!uc$Q8!&Pm&!tZ$^O2Q8K!#8W/`!sr,!v/$!#{35IQ7Gf]!}<Adp+01aO!#ux5b!s@&S8L!#ww<7!#C2$F!#ur+!td+I!|:&O1!#wD:g!tO$!#4;$M!tM3e!sC&S8NO2S8!%|h%!#wD%!#u&%!#w7+PQ!#w72e!#w7%7R!#;a%!#tc$O2Q7S!#vx3!#u#%!#vx%RO2S8P!#vx2!#t]$S8!#vk%8Q!s6$!#vk1!#u&%22!#u#%!#vk&7UQ7V!x@%7VQ!#vQ5!#tm$!uE'UQ!#vQ3h!vx,!}^$RO!#vQ5hQ8!#w?+8!#w?/!#=x$i!#v74!#>q$S8SeQ8S!wo$!%%I1!%:\E!#KdBR!%Yo,8T!#J}+!%h?882O6!#JMB!yb$2Q!%:\%8U!#5P%1!#Gb0!|i-J!#8s&p+01SO2S8VfgO2S8!#@-$T!{$6!w%'O1!$dS$!#@jG!#@8B!sR$!$dSF!%Zx$!#?s5fgO4Q2wQ8!~y$U!$&>3p+01W!#;\$7<O!$Gy4p+01[!#?5%!$3Q+S8X!sB2!$2`&O2S8!%PK$Q1]Q8Y!#?5%[!#?Q%O!#?Q,X!sB'!w'&O!$:O2p+01Y!tj&?!~/$!#B0%!|q$Rg00iMO2S8Z!sX+!#;C$S!u<'g018V!sR$Q6wg00N\!ws&BQ1P!#;[+8F!#:m%[!{u'!sJ%8[O3S8\eS8]Q8\Q31Q8G!sP&^!#;d+!s:&!x~'J!sK,_Q8G!#;d08G!}#,_!#;d'S8`!s^$H!s^&aQ!#;^77HO2S8b!#;R+8L!#45+K!#7y0S8c!$7M5dp+01cO2S8d!$9P38e!$7P58dO2S8f!#;L0S8g!#;O+IO2S8h!#;R/JO2Q7O!t\1i!#;@2!%-k48j!#<j0P!tD3kQ3FQ8OQ8MfaO3S8l!#:I>hp+01e!v|%m!#8}2f!sC&S8nO2S8o!#:O0S8p!t$?!zr$!&R<$8q!t$3g!sC&S8rO2S8s!t$/S8t!%Rb=k!u+$!s}%u!s}3i!sC-v!$3D%8wQ5!#W0$>!#3Mq!#L<0!{c%8^Q8`Q!zY58bQ8cQ8eQ8gQ8hQ8iQ8jQ8kQ8lQ!ve+8t!#Q{%M!{G$!ux%8w!%Lx9!%Ln[5UQ4n!#]H-n!%LSH!%LP'f1Q1df0Q!#L0&df1!s2$!#8g-!#Tq$!#T_%!{U$Q!%0:$QffO!$v#%!w[~!w[&O5Q1dQ7!'7^'PO2S8xO!$GQ&8_!#4w-CQ8_O3S8yeS8zQ8yQ31!#3r+{!#4w,H!#4w-8aQ8H!#4l1H!sD/!#4l+|Q1JQ7D!sx&}Q!$F{'!su$!#I1+P!#4]'8x!#Hc=1P!#G<?!sb012E!#6$5!#4e$~!#6$,!$;1+8o!#6$19!tL18r!#4H391!tO1s!#4H192!#5f+LO2S93!#5f/M!#7L+T!tJ34!#5n2O!tL55!#5n0U!tL36!$B]2hp+01gO2S97O2S98!#3n/j!sC&O2S99fdO3S9:!#5E+8w!#4Z%9;O2S9<!#5_>lp+01i!sp%=!#4`2j!sC+!#4]%9>!t$'?!#GS'p!$BP$Q2!|P$`!#b%%!#5x:np+0!'E/$S9@!t>3l!sC&S9A!tA,B!%:3;!&=2-!&<R'!%:FB!#|?$f4!s6&6?f4Q4:!#|n/5n!#|h-!#|JE!#G3?FQ4]Q!#vd+2Q1OO1!#qo~!#qo%!#sD+!$r'$!#H[%9CQ6B!tF~!tF&7uO2S9D!u\'6D!#oXbi!&0#/!srDm!sH,!%7f<!t?C!#x-/O!%7[h!{36df1Q!#8G$cQ5{f5!s0+!%Dv$!#\Z$Q5{!#k'+5!|~$f5!|{&!#4=-!s+8!%6_C!#i3-!}Y$mO2S9E!$XH$9F!#>9%T!#8l$9G!s3%9E!#MP+TO2S9Hp+01dfAfifkfzf|O;!#<:,!#M>si2w!#fD%!%QQ$w!#<Q4!s+$!&y>'Q8Zp+01RO3e!#4B$g00d\Q19p!#bv&g01K8!s4%1O6!#4m5^!#Lq%R!#Lq$!su+!#JV%i!sJ4!sH&S9IeQ9I!#Lj$p+01!#S~$!x>%]!t10`p!$V7&p!$Vj$S9JQ1]Q7Bp!#^n%9!#pd&]Q9Kf0!#NH$9J!tM&!sf$XO!#NH%!#7V$g03>!t:7_!t1&!t:%XO2S9L!sJ8\!sJ'[O2S9MO2S9N!tQ'Mp!#Sf%9O!s6$L!se5W!t]'Q!#@K$8{Q8|Q!#?L$!#>85L!#?X-7J!#>5+f!#?X=8N!#?X@O!#?X1!#>+'J!#a=1K!#>%+P!t>=p+01M!#bW@R!t@3FQ8oQ8mfb!#`0'8t!#T{3Q99Q3KQ98!#K=/9P!x,6jp!#_5&p!#Oz$!wF$!{5$f!#<s+9>!#{$H!#<B1!$P5'rO3S9Q!s='v!$F@/3lQ3mO1O2S9R!$LS$9SO!#<yJ:!$;,+!#=+%9!$:8%8O2S9T!$:s6!s+$7tf6!$:y,5!$;,89!#=Z-!#=\bM!$0n24O!&A#,6!uy%U!$0n+IQ7yO3S9V!#>$ck!thA9U!&D`0!t6[9C!$-0:<!%M<^!$/-;=!s|H!wZ@!$-},4iQ5pO3S9WQ4IO3!$/D24O!w|&6CQ4F!z_$!$/E7!w/@W!s|-MQ6C!$=#,!$-ol!s+$l!s+$!'Ox$!$-20!~#H<Q!'^u%!%NB$8O2Q!#wC%1cf:Q1df9!&;D$!#?7+9O2S9Xf<!s:%9Xf>!#9Y'1]!&;s$S9Y!#iV%!s:$9Q1\f7!'>X&!$'R%dQ1]!$-`$Q1]!sD%S9Z!#@/_!$&x@!&9N59A!$&Q-R!#Rm%!u\$WO2fW!s<%9A!#K]4!#;'+p+01jQ9@p+01g!sO5hO2O2fJfSfgfifoOA!xT$!#V1~!#V1%!xP&!#tS1EO2S9[O2S9\Q1cQ23Q22Q3Kf3Q8J!#{t$2!s0$O2S9]!#:h%2!s>'I!sH%1!s0$O2Q!'W[&S9^Q9]!&Aa$!#{l'g04`AQ8I!#{4%4f0!#{4A!';K09\Q9^!xb-!';T,]f9f3O2S9_fR!#XO&aO!#XO,DQ8aO3S9`eS9aQ9`Q31!#WU'9b!#{-,D!#XO/}Q7D!#z{1D!sD/!#XO'9cQ1JQ7!#gl%9dQ!#f=8JO2S9e!#W;,d!#@++O!#Uo2f!#@/0n!#Um4g!#@20o!#Um2h!#@5+KO2S9i!#@8/LO2Q8P!tB1j!#@32!#AM3S9k!#@60T!tD3lQ3FQ8sQ8qfcO3S9m!#@1%9!v9$n!s4'!zG'7UO2S9o!#UI-89!#U2+85!#T{+p!sI$!#acS!#sH,8T!#6eBS9q!tQ$U!#s5%1!uU0JS9rQ!#ra&!}h~!}h'!zk%9bQ9cQ!yl59eQ9fQ9gQ9hQ9iQ9jQ9kQ9lQ9mQ!w-23KQ1]fDf>O2!#y/$3Kf]!s0$!#Cn'p!$o$Q!#Cz37j!s/'a!#Cl&!&p9&!#D/+}!#DO29RO3!$^O%!$Yh/!#D,B!#CW-r!#CW/4Q7q!$XS,9T!#Ci-S9s!#DE9!#Dj$=!&k6$!ss+=Q7s!#DG,7tf=!#DGn!#D2'M!#D2$t!#DW29DQ9UO3Q!#D9e!#YsD9U!t1'7z!#B=m7{Q4OO3!#B20g!#BI%IO3O3S9u!uo$[Q!#BD%MO3S9v!ugK!#BW?t!t$,4i!$XX-!#][}Q!t1'!$O']7}Q!$Nhd!w8-9D!s/&6@!&c2&!$n+&S9w!#FT'!xv$u!w@g6@!w@,5p!w@9!u3@!s`$9W!s`$Q4RQ!y#+!$OPt!s+$!#G_-n!s+$!%GU$pi2x5__x1!#SU$x!s+$!#H$U!s%/<Q!&YX$]!#G/$<!#H4-Q83!#Gh$!#[]$]Q9Z!#G]%:!#Gj%!#GW$3Kf5f4O2!$O\,3Kf3!&\O$!#Hl+?O2fB!#H}->O2fD!#Hp-=Q1^!s}&!s8&;!#IC$!s2$>!tC/!te'f;Q3Kf8f9O!$NH%!#9X$!s7$f:!tk%;f!%8G3!s+J!$MAlx!s+$!&\/;mp+01lO2S9x!#In-S!#In&fX!#IQ%!s/%S!#ID/o!sc&O2S9yQ9x!sC5g!#G;$!s=3]!#JI&h!sB5i!sB'kfaQ8VfBfHfKfTf`fGfhfjfofAOH!#?f~!#?f-O!&['$>Q22!xL%2O2fQ!#=3$1?g04`lS9z!}w%!s-&O2S9{!#B}$!s-%T!{P&!s-$!%W_$;Q9[!si$;!$p#&Q10!s4$g04aVg04bES9|f0f1g04c4S9}Q1;g04c^S9~!sf$~!s7%dHS:!}'%4O2Q!s1&!&:M&O3S:1g04e!&Fl$!%Wy'3!sO'!'#4':!sR$3!s}%Q!t<$Q:1Q:!sR$!sB$4Q3eQ!&jp+4e\!sh$B!s}'Q!%6M%\Q1_Q1Eg04fMS:5f1O:!%pi&?!u%%fnO2g04gV!vM&!uk$h>!su$Eg04hdS:6!t'@Q:5Q9|f0Q:3O<Q!sSL4O<O4i2y3lm!&lC$y!&l}$O7i2z7fv_lis!xr%zi2{8hyp!s8,{!#4;%!~D$Q9_!%$8,7C!#30$3KQ9_!s4%7CO2S:7O3S:8eQ:8Q!&KN$!sc%1]f:f4O2S:9!sl-9[O!wl%df0Q3KfT!#P`%!{D$FQ!#67'8UQ1cQ2`Q1dQ3Kf4f!#5_%3f!$Ej,S::!sF&3f1!#Qz%!%Q/&d!#QH$S:!&L3&:;!sR&5f3!sR%!sG$!#Qk,iQ!+Mt$f0O4!$Mx>i2|1!$`y$|!s+$!#Qu0!u3%:!&_f-!+1^$!#Q~-!#6z$5O2!v9,!v%$!#R3%9dO!#R3,FQ9dO3S:<eS:=Q:<Q31Q7!$'\%:>!#R3,!$'\/1J!sK,?Q7!$'g17!$'g+:?!#R>+:@Q1JQ8L!s^&AQ!#kA8NO2S:B!#R>,n!#R>+s!#R>1:C!#R>/97!#Px3:D!#Px/98!#Px1:!#kM,MO2S:F!#R>/NO2Q9o!tB1G!#R>2!$,?3S:H!#S\0!#kN1S:IQ3FQ8vQ8ufeO3S:J!#N$&?O2S:K!#kW+9!x{%FS:L!u{'7!$$j09y!#RG+9x!#RG':MQ9qQ9r!$Dq-UO2fiO2!#8H~!#8H-Q!yh%:>Q:@Q!x^5:BQ:CQ:DQ:EQ:FQ:GQ:HQ:IQ:JQ!ux+:L!#?H+F!+JV$!{:+_!u~':M!|,,!&LJ85nf1Q6?!#N$a9WQ4RQ4M!#EXP!#G_$WQ9w!#g<%!sf'!#EJN!uW,!#<4$!&Lg$!#cx'Q1]!$[?&!v=+3!#Vs0!s+$!#AB%f0fcfDfJfA!#=3%!$8z~!$8z'!s-$>!#85%:9!#7U$9[!zp$6!sC'dQ:7Q3KfRQ7!+4|%!#_p$}!#4c-EQ8}O3S:NeQ:NQ31!#^s&!#4],F!#4]-9dQ7F!#4R1F!sD/!$[g':?!zd38~Q90Q91Q92Q93Q94Q95Q96Q9:Q!$4F'9?!wM+Q9=p!#ev$p!$3\%!s=%!$4`3f!#C&&e!#Cd1!sD$!&Z&%!#YO'B!%IN[!#Y@+7b!$3s+!#Y@'!#v'$!#Y$Y!#X3-!%1`-!#vS26Q7q!#vI/9s!#X\-<Q7s!#XWf!#Q_$[!s2-dQ7{O3!#V8%O!}6&!sG%Q!s7$S:O!#Q]f!#S&-!#r?%S:P!s=1@!#WS-Q4GQ!tIji!#WB,d!uK$!#WB`9CQ7w!#vm^!#[>dM!wn$!v=h!&IG%!v=$!#\2%!#7eX!#V?$!#v}&:PQ6@!#v}5!#VH~!#VH&!s+$!$73=!s%;d!#IL&]f:f6O2f7!s&%!#Sm$!+F}%!#V,'Y!#9M%6!#V,2<f8!#V,,!s9&9!#V,&4tf?O2Q4uQ1d!#W:%!sO%7!sO%=!sO%!$1-$Z!&HE$!#IF%;!$qH$!#UCQ!${Xsf0Q9FQ9Gfbf!$8f$Q9EQ9HfC!#7L-20!#84%!#7j$i!sB5j!sB'dp+01l!sG5!%|H$?fafH!$9d%BOE!#<|C1!#<|hi2}3Hq!#D8$}i2~3Hq!$y?$~O4Q1cQ!$5r$!$5e'!$7>$!$5_&S:Q!#:;$e!s?'!$8~%S!#Rg$Rf0!'tG%!$7U4g04j<S:S!$`>%!$q>&S:TO1O!&uK$kQS:UQ!s7%S:V!si4Q!sd+!$qS':W!sd%Q:UQ!s2%S:!+7l+:XQ:R!z#%:VQ!u3-!$b;,_Q:TO2S:Y!s6,!u`$Z!sl,Z!sl,Y!sl,i302UnpB2130i313HqkpB0131i322!s2&2!$~C=333Hk!wB$3!$Tf$>i343Hqa!s`$4i352!s2&5!#Bw>012vf4f0f3O7!sm'62Ue!t#$6i372U!xi$3!'@i$!$|&%!sx+1!sx8>i384H!&'x%38!tN7!s/%!zo-j!ttB>i393Hs!s3$39!tO7!sy'2127i3:2Ht!sR$:i3;1!s1%;!#EyA>i3<3Hnw!ug$<!s9$si3=2Hp!s8$=i3>2Hj!s2$!u'%[i3?4Hal!td%?!u_?!t,%@1C!se$@i3A1B!s1$Ai3B1A!s1$B!v--!&3V&2mQ1aO!&=h'aQ1>O3S:[Q5_!s7'=Q1=p-0f0Q4sQ3=n01128!+,9&!ss$;Q3eQ1>f0O6S:\Q4sg01g5S:]Q2lf0!#O@%!&Qp-D!sk&1020101!'HP$!sL$D!s+$8!sR-C!tx'i!tx%:[Q!t2$Q:]Q2h!t,8C!t,4G!sL&!v=$28i3C4Hnn!s:$3!s:%Zi3D3Hn!|A%D!sy'!{e+!t,$3D!s+$3!wOB!w-$3C!tY$B!sRCi3E4Hdi!{`$3E!sZI!ua-B!v<'B!v<6@!v<8B!v<45!sL&B!v<'F1!zE%F!s7$@!si4@!yF'}!tD51|!tD8@!xa<!t,%!xa/?!s+$!#^_$1!v'-12|!#9`&;12F!sj-?!s+$|!sj-4f0O1g0000S:^!to1!#6^%f>Q1ff8!#?I$S:_!s9+!#lK%S:`!#6d+`Q1if>g02c=f2O!$q]':_!s>$!%>y$O!$Zn%!ur/i3G2v3pB013G!t`%2?bS:aQ1:Q1:!tf4!+u^33SB!,/$$!%+Y&r!t49H2b!t4%Hi3I2a!s2%Ii3J3o!'Os$3J!%/p&Q!tLNTW!tLF!tF%!t@%!t91g02FLS:b!t>LUl!t>`Q!t9NWA!t9a1=Q:^Q:^!t<7!yu$DQ1ff>!+sN$S:c!s9+A!&d1$S:dO2S:e!yx'dQ1ifDg03XV!,4d&O4!y~+c!sD$!#E_$S:f!tz<Ii3K3n!xz&Ki3L3lo!s3%Li3M3s!'Vz$3M!#fu+!u?&1;Q!|65!tl6Yk!tl2!t[>Ki3N3i!t[&Ni3O3k!s3&O!tT3!~|$;01!,-p$F1112531!,-Z+!s1C41!,-p/1!,-p-f0O!%KB$>i3P3Hkn!tK$Pi3Q2n2!s2$Qi3R2k!s2%Ri3S2b!s2%!$sH$3i3T2k!si$3Ti3U2b!s2%Ui3V2!st&Vi3W1M!s1$Wi3X1E!s1$Xi3Y4segs!s4$Yo").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#1q^p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3p'4g00;fS10g01i@O1g01j?S11g01@<S12g00_^S13g004DS14Q!s%1g004iS15O1O1S16O1S17O1!s4%8O1S19O1S1:g01kSS1;Q12Q13Q!sJ'pB1000Q!tK$l5!tK$mmS1<Q1<g01oBf5f4f3f2O4!s8$0DYS1=Q1:g023WS1>f6Q!sS$f0g00CYS1?!s`%]dS1@g02<[S1Ag00i0S1Bg00iMS1Cg00N<S1Df0Q1CO2S1EO2S1Fg003IS1Gg003fS1H!uV$!uN&Ig02C\S1JQ1FO1S1KO2S1LO2g00h3S1MQ1KQ1HQ!uh%NO2O2Q!tY'`DS1OQ1Kg04BiS1Pf5f4O2S1QO2f4!sL%Q1@g052WS1Rg027ZS1Sg0294S1Tf4!tO%UO1S1Vg05L1S1Wf5Q1Lg02<>S1Xg000OS1Y!vd$20^S1ZQ1YQ1<O2S1[O1S1\Q!so&3S1]O3O2g055gS1^g0237S1_!sV$\Q1Bg02;aS1`!s7'!s]+aQ1DQ1aQ1L!uS%]O4O1Q1Z!sL$\!u:$?!s5+O2S1bQ1UQ1_!s7%g00:ZS1cQ!t^%d!sf$g05a9S1e!uC$Q1]O3n010!s#$20!y+%Q1[Q1<f1g05bRS1fg03g^S1gg02`WS1hQ1GQ1IQ1JQ1BQ1CQ1Df2!xB&iO2S1jO1S1kO2S1lO1g05J]S1mf7f6Q1kO3O3!t1,2Q1fQ1gQ!sz84!sz$O2O1S1nO2O1Q1mf9f8Q1nO3O3S1og05\\S1pf;f7!sa06!t]&q!sd%rQ!vz/:!vz%s!y%$6i203rtsi212p0i222l1n10112!v0&20121122i233dtsi241pi252l0!sM%3!sM&1124125i261xn200112600!sc%3120!w+-101!w:01!zN+Q!|E$R_S1tQ1E!{B$5O1O2S1u!v?-uO1S1vO2S1wO2Q1MQ1vQ!{e/Q1O!s9$QO2Q1hg00:<S1xO1Q1;!za%g05ceS1yf5f4Q1vO3Q1hf0O!tV+Ug04ocS1zg03[@S1{f4f!vR$|!si/e;S1}!si5!z[/!y|$w!y|$!yn-Q1zQ1{f6f!x4$~!x}0!s@$8f5O3g05_]S20!xK+tQ1q!v1,O1Q1sf4O5!wt:71l!s@%7!s@,4125!wb00127120i281v!sT%6000210128!wk3!sFC!x3-@!w[$xQ1EO2!wS$t!u7$EO1!xA-21!w{+VO2!vw+Q!vr&21!vr$g00fWS22f0Q1Df1!{y+Q1|!t_40Q1|!~'1!z3<101Q1|Q1~!s%-!wA$7f4O3S23Q23i291bi2:1ki2;1ni2<2opi2=2a0i2>2b0i2?2sxi2@2loi2A1ei2B1in0112900081112:1012;3012<12=12>!s1D4012?12@12;12A!s4&:12B12;O2g02dRS24Q1{Q1>!yZ$2!s/%0O2O3O3f1Q1Yg04N1f8f7f6f5f4f2O6g00MaS25Q25g007ZS26!wi$QO2Q26Q1Q!wT&g04ORS27!|~'QO2g00d2S28Q19Q1>!vA$2!s$%Q!sv$Q!sq&Pf6f5O2S29!sz%29!xP'!su+!sA%!sp'8f5!sn&1=Q1:Q1>f9!~j/Q1jQ1l!~B&k!~B5kQ1Pf7f6O2S2:O2f6!sc-RQ1SQ1Tf6O1O1S2;O1S2<Q1Wf7Q1lQ1X!#5f+6O1O3S2=O!vi$^Q!#:7,!#66/!sN&>Q1DQ2>!tg$O2Q2=!#:27bQ2;!#:#'Q1d!sN$Q1e!tM%2=!#9m=Q1o!#8p>r!#8Y&;f:Q1r!#9G$pf=Q1hf8O1!#8V/8!#8V$2?!sZ%!uC-<!uC%@!#8S$!#3J7!#8-7!#8%^!~f$i!~a/A!#7|+2AO1S2BO2S2C!x`%2B!x`42BQ2:O2!v+$!#7w-Q1yf7f6Q2B!#7r22;!#6l&Q1hf2!ul%D!#3t/!s_4!#7h07Q2C!ww$!#7h48Q1h!#@9$!#7j4:Q1h!yI%Q20!wd1tQ2?!#7o/2@!#7o;!#7jK!#7evi!#7e/i!#7e0E!~;+<!#7e1!vo$E!vo$Q!#7`&3!#7`+2D!#7`52D!#7`LO2Q!#5W'9f6!#5W$9!xN'!#5\$0!#4F/8f7O2S2F!#4F%F!#4F31Pf9f8!s:%!#4L&;!s7%O2Q1Df5!u6$!uZ$!|n&f0!|c%Yg002ES2Gf!ss+NO2S2Hg009=S2I!s[/Q1Df7!}K&JO2O1S2K!#5U%Yf0Q2KO3S2LeQ2Lg006KS2M!tl&=f<!#7D$0F>S2N!uN$IO2S2O!u\,>f=!u8%!sE%!uO'?f>O2S2PO2O2!#Lh$!#Ln%!s_&!sm$Qg00PeS2Rg00QAS2S!sc&@f?O2S2Tf1O3pB0000i2C2HapB012CQ2QQ2R!so'!#80$T!t60!sK$M!v4,UQ!u$,N!tz+2HO2S2V!s\%S2W!s/'X!t/'!t]%N!tT,!tN%S2Y!tQ0!sn%Z!tL/S2[g00P4S2\f<!x3%!sR$f<O2S2]!tZ'!wX$^!s4'Df>!zn&!vO/g04P2S2_!vy,BfAO2S2`O2S2a!yP,DfAO2O2f8O3g02ZhS2b!xs$Y!xW%!sO,EfBO2S2c!xG$5NS2d!t&,C!sB%eO2!#=q$i2D1z!um$DO2Q!sx;Ff!u@$fO2S2gQ!sv/D!s@%hO2S2i!sy%!st%Q2Vf0!sq6HfE!ye%!sk-F!s:%!se%S2jg00QeS2kfB!vN$g00RFS2l!sq&1CQ1xO3O1S2m!{J&CQ1t!sx$Cg002lS2nfC!w1&Q1D!s2&S2o!tm%!ze%G!s=$Q2Ig012>S2pg012dO2S2q!{R'CO2eS2rO3!~U,2o!yu%2o!t-&g00ToS2sg00UKS2tfD!t;&ueQ2uf0!y]$Qf;f0f1O2i2E1!{L%ES2v!y|$Z!yh$ES2wf<Q2IQ2pg05<^!|S'O2S2xQ2OeS2yO1S2zQ2Wf3!s|&@!s|%!sw'{!sw$6!}^0Of!|0$|!z5&12EfAQ!sq%}!uJ'|!~=5PfOO2S2~!zl,S30Q1cg00;:S31O1Q10Q31O1g00<FS32Q1Y!s3%dS33!s3'=BS34g00=fS35!s;'>QS36g00?0S37Q37g00?PS38g00@0S39!#5T$@[S3:!x^$xO2S3;g00A>S3<g00_;Q1YQ!sD&IO2S3=Q19O3S3>O4g00AeS3?O7S3@g00BEQ!tI&Q38O2S3Ag00BgS3Bf0f2Q2IQ1?g00D9S3CO2S3D!yj$?g00E3f0f2O2Q3CO3dg00E!#CJ$xf1O3S3EO4S3Fi2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wit!s5$H!{}$i2I7__arith!s<$Ii2J6__sat4!s6$Ji2K!s6%3!s6$Ki2L2z!sR%Li2M!sB%2!s6$Mi2N!s6%1!s6$N!sL%Q2Vei2O2H!sL%Oi2P2H!sH%Pi2Q2H0!s2$Qi2R1H!yV$R!s+$6f1f0O2n20!#;c&12!#<D%i2S4Hdiv!s_$Si2T!tE%!so%T!tK-M!u'%!uA'U5heq_j!s5$U!|Z0J!|Z&JQ2HO2O2e!sB+f1O2S3GQ2Nf1!sC&S3Hg00lmS3IQ12!#B2$2f1O1Q25!wy$2f2O1!u5$3!#3{'f3!x/$!s/$1O2O3S3J!#`6&!sI'2f1!sI%!#4/%!ss&3O1!sA$!#37%S3KQ3J!sB&4O1!t$$!sB&g05fXf2!tJ%f0!v[0!s-%0i2V2b!}_%Vi2W2b1!s2$W!s+$;S3LQ!uM43K!}f$V!s+$W!s+$;S3Mf0Q19g00d\S3NQ19f9O2S3OQ!s3%3O2S3Pg00b0S3Q!|X$5g<S3R!sP+S!#7;'f0!#7=%!sa%!#N>$!#7e&!sc$Q!s^%!s{$T!#7s+!s<%:O2f0!sV21Df9!#;v$3U!t6/!sX%4!t-41Df3!sV$!t',1Df:!s9$!t',S3V!t^'UQ3V!}j$YQ3UO2Q1DQ3U!sU$g05NUS3W!tO$Q!#AW49!#7>$3XO2O1S3Y!#AW'2Q3YO3S3ZeQ3Z!#?=%2PO2!#?:+2T!#5w4Af@!vN$!#A31!#??,2`!#??2!#?<0a!#@_2UQ2XQ2YQ2[Q2\!#>j%!{u&>O2Q!#?/-@!#?/5Q2_Q2iQ2gf:O3!#=a;GfD!#<n3E!s:%!#=U-!#>K-2j!#=i&!#<q&2HQ1xO3S3[O1S3\!#>#7JfGO2S3]!t:2H!s=%^!t='Q2k!#;y%Q!#=e'E!#=e'Q2nfE!#=`,!s2%S3_!#=`0E!sQ$!#=?/3_!wz%3_!se'2sQ2tfF!sh&`eQ3`!#=5%vQ2wQ!#<H-!#<76QfPO2S3a!#4:$b!#<:$Q!#<3'3a!y:5RfQO2S3c!#<3-dQ1cQ!#<--Q!#<%%Q!#;|+YPS3e!#:T+6Q37!s%$8Q34!s=99!{w$>g00WaS3fQ3;O4Q3?O7O6Q3AQ3FpB212!s+%G!s+$HQ3[g00[;S3g!tj%f!#7p$IS3!#9`$J!#7m,L!#8#,!#9X&3\e!s0$O!s+$P!s+$Q!#9AH!sR$S!s+$!#9/;!s+$UO3O6!#3|&U!~L$X!#8^$3eQ3Tg05gbS3if3O1O6Q3SQ3if9!s2$!#50%P!~w$i8S3j!#4x%!sB,OO2Q!s=%9O2O6O!#<k$R!t=$:!#5k%8O2!s0&!xe$kO3g01AnQ1>f@f=O2S3l!#9x$!~3&!t$%lO2S3m!z?&m!#:_%!#WU&BQ1Cf4O2!y>%!#6[$nO2Q1Mf3!#L>$3o!#WE$2IQ1?f0O2S3p!td$?!sj05!sj+4O2S3q!sj%4!sj&r!#6@$!s[$!sa47!sa+6O2S3sO2S3tQ1Mf6!sd&u!sd'!#_%&E!#Ty$f!#U%'Of7Q2eO2fB!#^^5BO1O1S3vO1S3wQ1WfC!t=&7O2S3x!#^h/BO1O3S3y!#^hB!sN&z!xt$zQ3x!vs$3y!#^h93v!#^h/3y!#^h$CQ3xQ3y!#^h?!#^Z/!#;|${!#^\$EfDf9!#p|@f;!#_1&GfFf;!#_0&IQ1hfDO1f=!uK0H!uK%|!#^pK0!#^pG0!#^pAf8!#Yk,3}!#4a&JQ3}O1S3~O2S40!yf$Q3~!#^o33~!xh$!#^o7CfBQ3~!#^o23v!#]W%BQ1hf>!uk$4!s_/}!s_5!#^o0CQ40!w~$!#^o4DQ1hf@!#^o8FQ1h!yP&42Q20!wN+!#^r$f>!u~-43O1Q3|!#^t~!#^tZf8O!#^s+!#a%$!u,,4!wg'3wO2!vr444!#^r+f9!zZ$4!tP50Q41!#^jU2c!~z&!xC%2O3O3i2X2HcpB112Xf1!#4'56!#4''5O2S45!#4f$5!u<&S46Q3CO3g032gS47Q3tQ3uf0!#=s$!st%3t!sI$!s4'u!s4$O2!sG,!t:+8O2Q3x!#O&%!sC'Mf7!#[n$3CO3S48!#5<+F!#54+8Q2hO2fC!#545CO1O1S49O1Q1WfD!uC&8O2S4:!#51/C!z7%;!#51B!sN&<Q1DQ4<Q4:!x=$4;!#51949!#51/4;!#51$DQ4:Q4;!#51M:!#4Y&FfEf:!#5-A<O2S4=!sV%HfGf<!#51&JQ1hfEO1f>!uK0IO1O3!#5-~00!zH/f!x-&hf?!#f-,!x}2:O2Q3{!x}4:!x},Q!#Fr%!y`,!#@U$!sX,Y!#O}/4>!s;&!#Q/+!s[$!#Pd$!yw%?!#F$%4!#<y$Y!#PJ$S4@!#PM&2Qb!t4%f1!#PK8Y1mpB012Y!#P>%4A!tv&4>!|w$Y!#P,%4Bf0!ua&=O2S4CQ4=f!#R2&YQ!s6$!uZ6M!uZ/2N!u3%!uW'DQ2N!sF&!sU+!uT/E!uT'EQ2N!#Sw$!uN'1ck!uN?!uI1F!uI'D!uI1Gf0f>Q1Nf3!tk%>!ws$g03NgS4H!ud&@!#ls$6Q1xf?O2Q3Q!#CJ+AO2!~=$!~C'O!~C,AQ1PfMfLO2O2fL!~I6L!~I%I!~I%M!{q&AO2S4J!~I0L!}y%K!~IC!sN&L!~I$LQ4J!~I%K!~I;I!~I1K!~I%MQ4JQ4K!~INCO2S4M!}t%OfNfC!~LBEO2S4N!sV%QfPfEO3O3S4OQ1pfSQ1hfNO1fG!uQ0R!~O~!~O51>fOfL!#E}$!#Ql%9!#UM1fAO2O1S4P!zy&Yf@Q4PO3S4QeQ4Q!sT'DfH!#O{$4R!sO+BQ4RO3S4SeQ4S!#n&&PfNfMO2S4T!#Ut$3!#UM63a!#UM93b!#UE>M!#UE-M!#UE1O!tn&U!#UH2MQ1IfGO!#WR+fH!#Q=0fIO2S4V!#WM<fJ!#WL?!sk%JO2S4W!#WV2!#nq,UfTO2S4XO!#u@,W!s:%YO2fK!#W7=XfUO2S4ZO2S4[!#V%/V!s@%\O2S4]!#WC:!st2YfV!#?'$^!sq0W!s='_!#nb/!sc%1BQ2H!u`&KO2S4`O2fL!#95$!t/4[fXO2S4aO2S4b!t20YfX!#Y<+S4cQ2kfU!#X$1V!#X$/V!#X$,!s2%S4d!#X$0V!#X$44dO2S4eQ2NQ4d!#X'0W!sk&feQ4f!#n:':!#m</4g!#X'1fSO2S4h!#m5';!#m5$4i!yh&S!yh2!xD$jO2S4k!#8q&l!#Y-+wQ2}Q2Wf6!tK&E!tK1m!#YP5ef!uH$nO2S4oO2S4p!tX&F!tX&q!up'n!#YZ4ffeO2S4rO2S4s!#:S+tp-0!y8'!s%,g00FZS4uQ31g00HOS4vg00I;S4w!sD%]SS4x!s1%^<!s-&]!#H7'yg00GfS4z!s@%1GS4{Q4{g001fS4|!#8y$}O2S4~O3Q!sM$Q4|O2S50O3g00IdS51O2!#[H&O3S52!#pU,V^S53!t%%JPS54Q1Yf2O2S55f1Q!s@$!s+'!sA$5O2S56f6!#\/&O4f3!sG06O2S57f4!sG,O4O4S58!#\Y,JnS59!#\B6g00XHS5:!#\uU;g00KRS5;g00L9S5!vg&W<S5=Q16!vj$5>!#]7%!srA5>Q3<Q!sh$Q5=Q5=!$KO,5?!sp%@!#^%&7S5Ag00L\S5BQ37O1Q!uQ9!u5CQ5;!tA1!t>$O2!t6&S5CQ!t/^g016IS5D!t:$>!t7&!uL'2S5EO3S5FQ3f!sA'!xV$G!vM'!tHB!wwY!uh0!tW'H!uf+Ig00XlS5J!sk7f8O6S5KO7S5L!tl+!xCA!ur+GO3S5M!ub$E!t<+NO8!s$%!#c@:i2Z4__x!#pP$Zi2[4__x!#3h$[i2\4__x!#8/$\i2]4__x4!s4$]i2^4__x5!s4$^i2_4__x6!s4$_i2`4__p!sz%`!#3C7!#tK+4O2S5OQ2Nf4!$>j$S5PQ5O!#9E-f3O2f2!#7],!}e%Qf9O2S5R!sQ04O2f5!#8C&!s+81!#~d%[!s+$\!s+$]!s+$^!s+$_!s+$`f!$0L$PfgffO2S5S!#LE$!#of$b!#8j$5Tf[Q5Sf\!#7t%[O2S5Uf;fKfNf^O;!w%$Ii2a7__sat7!#y&$ai2b!s7&!#f;$b!s+$Li2c!s=%69!s7$ci2d!s7&8!s7$d!sN'e!s=&6!s7$ei2f!s7&5!s7$!#|-$L!#=$5QO2S5VO2fRO3!#h?ff!tO'g!tO&7!s7$g!t}-c!s+$!uY%ai2h6heq_k'!s6$!#j:$U!tw6@O2S5WO2fAO3g00noS5X!sJ,4JO2S5!#@A':Q1>fP!#KO+BQ4TO2S5ZfM!#KL5M!#5G$[O1S5\Q1WfN!tB&BO2S5]!#KO/M!#9O$^!#KOB!sN&_Q1DQ5_Q5]O2O2Q5^!#KO95[!#KO/5^!#KO$NQ5]Q5^!#KOMD!#Vr&PfOfDO3O3S5`!#KO=FO2S5a!sY%RfQfF!#Vu&TQ1hfOO1fH!uN0S!#KL~!#KL6PfM!#m;'0O2S5b!#^D$i2k'!zV$iQ3LQ!#}O%!sN%!y&&5]O2S5cO2S5d!s?%g02PCS5eQ5]O1S5!}|$g!#|z-Q!sU%h!y^'!#}[1Q5eQ4MO1S5iO!#}d9Q!s|%j!sh+!s=&!ze&MO2S5k!#}q7Q5c!#}B0!#}o&Q!t<$!sU5f!#~I$5l!t:,1DQ5k!#}u25mQ!|9&DQ1t!s^$d!#cg&!si&nO2S5o!tM%5mg00oKS5p!sZ$!ti&O1!s-$o!sY$!v|$!sE+Y!#Gv%1D!u<&5o!#Ob&!sD,!sJ+O2!#PU2CO2O1S5q!#P+,5qO3S5reS5sQ5r!#PX+J!#6d%t!sR+DQ5tO3S5ueS5vQ5u!$#H&~O2S5wQ2OQ3d!#F4%5x!$?@0PfSfRO2S5y!$?I35z!$@t55yO2S5{!#Nf0S5|!#Pz2!#P]%5!#zZ%fOO2S5~!#Q$/Q!#Jw%!v:/S6!#Q$&IO2S61!#Q'+J!#Hf'4`!sZ32!#P|/L!u@463!#Q#5LO2S64!u?265Q2_Q4_Q4^fMO3S66!#Om;ZfWO2S67O!$#c0X!s=%8O2S69!#P`0S6:!st,4c!zX&6;!#875MO2S6<O2!zj$eQ6<O1Q5nO2!#P@9]fZO!$&P2[fZO2S6=!#P='6>Q2k!#N~&6?!#P@+X!#P@/X!#P@,!s2%S6@!#P@+S6AQ2G!s@$Q2rO3S6B!#PF+6@!wl%6!$+k&S6C!#PF%Y!sq&DeS6EQ6D!#PI$!#P84UO2S6FO2S6G!#Na$S6HQ!#P7'U!#P71VO2S6I!#NR'6J!#P49!#O{45SO2S6KO2S6L!t7'MQ!#On'5S!#On4hfgO2S6NO2S6O!tB,P!wW$!$&P1!#M5$1O2S6Q!#Lz&!#F1AMQ3fg00Z4S6RQ1Yg02kG!s?$GO2g00M>S6SQ!$?;+!#qS'6TQ3>O3O3!#L]'!#FR8!z-$Z!yT,!#DH$0!y{'f0!yz+!#D=$f0!w'&]O2S6UO!#C,$I!#@A$!#@M,L!#@_,d!s8-!#B$$!#BT64h!{@+4hO1S6V!tG&!#B[P1!#B[>!s+$!#BP;!s+$!#BF%O8!#6Z%2HO2O8Q5lg0199Q5f!#8o,Q!#7'$!#6]$5wQ5xQ5zQ!#5N15}Q60Q61Q62Q63Q65Q66Q!~S+6;Q!$46&6>Q6?Q6AQ6BQ6CQ!{w1!{V%!{1?!zg%6PQ!$/m%!wTU!$0#h!w1U4O6Q5jQ3iQ5fO1O6Q5h!s3$c!$/w,5g!$/[&Q5f!$/s,5d!s>,c!$/t:Q5Y!#A`&!yu$J!#q_$!#ks%5g!#kl/Q!#GC+CQ2|O2S6WfN!#GC5NO1O1S6X!#ki$OQ4M!#G6/NO1O3S6Y!#G6B!sN&ZQ1DQ6ZQ4MO2O2Q6Y!#G696X!#G6/6Y!#G6$!tM$6Y!#G6>4O!#Fl=GO2S6[!#Fl$SfRfG!#Fl&UQ1hfPO1fI!u+0T!#Fl~!#Fl6QfN!#k:15ZQ1?Q!$3h'6W!$3=1OfEQ3a!$2n2T!x8%f1!xW,!xB-Q!xB%\!xB%RQ5a!xB0Q!wr%]!xBC!sN&^!xB$^Q5a!xB%]!xB;\!xB1]!xB%!tM$6]!#LRMHO2S6_!x4%TfSfH!#p{;4W!sL%VfUfJ!xZ'XQ1hfSO1fL!uD0W!uD%`!x]~!x]4TfQO2S6a!}l,5a!$'o+j3HlepB112j!$'p+OfD!#F\$6b!#|@8O!#yd/6!#yd/6cQ!#56&!sU,!#yd,6!#GR%Q6dQ26!#yd2K!#ydK6e!te&6!$-$$!#yd&6ff0fFQ3cf1!tk%FQ3cO2g01C@S6gQ1:!v:,UfRO2S6h!v:,6[!#5$%6hg05igQ6hfG!#Jl2HO2O1S6i!#J@'GQ6iO3S6jeS6kQ6j!sW&4U!sH+IQ4UO3S6leS6mQ6l!#Jb%4XO2S6n!$K/+4\!#HW+_!#HW2o!#J{/68!#HX4p!#HX/69!#HN2q!#Jg2T!#Df%r!#D0%TO2S6sQ2^Q4e!tK1t!#JX%NO2S6uQ2OQ5~!#D[/PO2S6v!u&3w!#J[/Q!u%5x!u%05V!u%3y!#tU/\f[O2S6zO!#tU,^!s:%{!#\P$S6|!#Js;_f\O2S6}O2S6~!#IE/]!s@$70O2S71!#Jv17!#t[<`f]O2O2S73!st0^f]O2S74O2S75!st/S76!w/&RO2S77!#K57bf_O2S78O2S79!s~0`!s@%:O2S7;!#K>%7<Q2kf\!x6%7=!#K>+]!#K>/]!#K>,!s2%S7>!#K>,7?Q2G!s@$!#K>$7@!#K>+7>!zS%7!$i4&S7A!#K>%^!sq&BeS7CQ7B!#K>:ZO2S7!vk$E!#J,%7F!#K>+!sD$G!yd&5!#{j'S7H!#K7K1PflfkO2S7IO2S7J!#uc&S7K!#K=+7I!#K=4mflO2S7LO2S7M!tH,N!w_$!#K=1!#K3,!#nW]!#lx&S7O!#k5'7OO8S7P!#J{@S7Q!y?$!vR$!zi$RQ3G!|=-ZS7Sf0fbfRO!$a+$!#JmZ!t1%XO2S7T!#FI~!#FI;Q!#6F$!#6&$6nQ6oQ6pQ!#4n16rQ6tQ6uQ6wQ6xQ6yQ6|Q!}d+76Q2NfRQ1NO2!|v%7<Q7=Q7?Q7@Q7AQ!zo1!zN%!z0?!y`%!y0x5GQ3<!#Q1&NO2S7U!y;+V!y;,VO8S7W!y;CX!y;$Nf0!sq&!s3$!%5+$S7Z!yE1[!yE$S!yEcNfX!t-$!yB~!yB=g05kG!#6=%6hO2S7\Q6[g04PWS7]Q6[Q5{Q7\g05knS7^fGQ5y!yvj5Q77Q26fRQ74!$+i$!y~s!#XJ5!#~_$5f!$\#'O4S7_!z>c5;!#wi,7`!#zEB!#4j,!#zP97OQ7`O7!#xV>!zp%!s+$[S7a!ug&26!$,H$Q3G!#v{+2O2S7b!#EC$3!#c^2!{4%!s+$[S7cf0Q1PfnfmO2S7dfbfKfR!#R+%!{H\5Q7TQ26fXQ1PfdfcO2S7eO2!{Y~!{Y?O3fIO5O3O5!uN&!$pk$!tB%j!#O-&bg00aPS7fO3Q1TfPO1g02[BS7gQ2IQ7g!#Hr&7g!#N%%!#OG$!#][$\!s@,SO1!#Oa0W!#OW1f1O!z`$WfUQ4V!#OO'f1O3S7h!#OJ>!sI%iQ1DQ7iQ4VO2O2Q7h!#OE9!t8%!#OI/7h!#OI$!tG$7h!#OIG4`!#Nq$WfVfK!#O?;6<!sL%YfXfM!#O?&[Q1hfVO1fO!u9,7!#Tnv!#O%'4Y!#Yf,V!#Nx+k2Hl!{X$kf1!ww3V!vC&!w$%f0O4S7jO3!#TO,!sC'2f1O4S7kO1S7lO1S7mQ1WfXQ64f1!w~%!#Uo,!se53f2O4S7n!xm'YQ6<f2O3!$bX6!s`15f4O4O1S7oO1S7pQ1Wf[!#DZ%OO2S7qf4O3S7r!#Vt2^!#Vt&!yh2f6Q1Df6Q6vO2O2f5!yX<!tQ,6!sL%S7s!yh/f5!yg%\Q6vf5!yf3S7t!#V4=RO2S7u!yM%^f]fR!#V4<j!sL%`f_fT!ys'bQ1hf]O1fVf<!yh`0!yh@6{!#RN,v!yh,l4Hcd!#6J$l!$ZU/!x$14f3O4S7v!xb'Z!us&NO2S7wf3O3O2S7x!#Us$47Q7pQ7r!$Z\07p!$T,-7r!$Z\4RQ7sO1!$TS/W!wY+!s=,!y%$_!xy37Q1Df7Q5V!xy$6O4O!us-}!#XW,V!$U~4!ub18f7O4S7yO1S7z!t^4_Q4hf8!t^'!$Q#,Q1BQ79Q1DQ79Q4jO!%=E%!#dJ,c!u&3;Q1Df;Q6F!u&$:!u&%!#|P'9!#T'%T!#W12UO2O1S7{!#Vg'TQ7{O3S7|eS7}Q7|!#zw+!#P1&~!sR+VQ7~O3S80eS81Q80!$LT+bfaO2S82O2S83!%;a,PfcfbO2S84!#M_17eO2S85!#UT186!#WX/4n!#UU387!sH&4p!#UM/88!#WP2a!u5%89!#>O%!to$:!#{9/c!sI&;O2S8<!tX1=!v`&[O2S8>!#{?+\O2S8?!uB&6UO2S8!$Z3%S8A!s/'B!#Wk/^!u<5!$MI6^O2S8D!#Wu18E!#Wu/ifhO!w'$F!#UU+k!s:'Gf_O3S8H!#V|;lfiO2S8IO2S8J!#V#/j!s@%KO2S8L!#Wu18M!sw<mf!zj$S8N!st0kfjO2S8OO2S8P!#Vu%8!#@t$DS8RQ2O!#Wn7of!%QA%dQ7M!s]'SQ2kfi!wo&T!#WT+j!#WT/j!#WT,!s2%S8U!#WT,8VQ2G!s@$!#WT$8W!#WT+8!#zd%8U!#WT&8X!#WT%k!sq&YeS8ZQ8Y!#WT:gO2S8!y@$!$<X$ES8]!#WT+!sD$^!#^:/hO2S8!#`>'S8`!#W^NyfxO2S8!{7$!|k$c!tC'd!#Wa+8!%#D5zfyO2S8!}1$f!tK,g!%#GB!#WLC3<Q3=!#{6A!xd$!s1$IS8!#v#Z2O!#V\~!#V\<!#5q$!#5K$83Q86Q87Q!#3z189Q8=Q8>Q8BQ8CQ8EQ8HQ!|K+8!~K&f_O2S8i!{g%8SQ8TQ8VQ8WQ8XQ!yz1!yY%!y1?!x^%8gQ7QQ7Sf0fof_!#Zgg!y8$j!w1~!w1=S8kO4Q4kg02U?S8lfcf`O2g02V`S8mg02X8S8nfcQ1Tf`O1!sA$YQS8o!sO%O2Q5X!#FT%aO1Q7gQ8mQ8nfef0O2Q8ofefb!#Ou$0127f0!#=R+<f;O4S8pf:O6!s[&dQ8p!s\%dfa!t''1!$9l%f=g02SfS8qfef<O2S8rO2S8s!~A&WO2S8tO2S8u!#5B'f0Q!%NR$!sH$XO2S8vO2S8w!#fn'8x!$;T+1tQ1Df=Q!sl%yQ1DQ8r!s4&zO2!s0$Q!sW,x!#6Q+!sc%8w!uj%vO2Q!t1,!sU&8y!sU/f0!sM=8x!#>R%8yO2!tS$y!tI%3W!tk$!#?I2!%;5$8{O2S8|!un&WQ8{O3S8}eS8~Q8}!#?L+!%6'$S90O2S9!#Ds$YfYQ90O3S92eS93Q92!#od&nO2S94!#od,r!#5;'6K!#?2195!#od0!%S{496!#od0O!#<j197!#?:2!$^{$S98!|6&dO2S99!#?:/f!sI&:O2S9;!t`1<!#?:%^O2S9=Q2OQ8i!#8e/`O2S9>!u?3?!#?4/!$gS3S9@!#?45aO2S9A!uH3BQ2_Q7J!#<b+nfkO2O2S9CfbO3S9D!#>&+8S!zR&9EO2S9F!#>D;pfm!sj%G!#>D+7!v9$H!#o2/9I!%=f+!ts%bO2S9J!%Sc%!#>R7rfo!t&%K!#?H/pfoO2S9LO2S9!#>i&9NQ2kfl!wF$!#>f+m!#>f/m!#>f,!s2%S9OO!$dn/m!$dn49O!y}%9O!se'!#>]$n!sh&PeQ9P!#>Z:jO2S9Q!#mu&!#>T+!s>$R!xm0kO2S9S!#=/'9T!#>TN|f{O2S9UO2S9VO2S9W!t@'!#>Q&9U!#>Q4}f|O2S9XO2S9Y!tH'!wN$!#o1s3<!#o1,9Z!$[@+e!#ivX!%?Z/S9[!#amB!yn$N!#oq&9\!y7&1!z=$Q!%?z&!|>-!$;y+rO2S9]fM!#<Kb!{d'8_!%FL$9^O1S9_!#<W~!#<W<9`!%@y$tQ8yQ1xO2g05O6Q8yO1O6Q8zg05OWfffefdfcQ8tf<f`f2f3O9O6Q8ug05Q=f=!#:1$Q9`O4O6Q1D!}q,e!~=%aO2S9b!#:U$9cg05mQQ8sQ9bfWQ8|Q8}Q91Q92Q94Q95Q96Q!#6u198Q9<Q9=Q9?Q9@Q9BQ9DQ!#4<'9I!#fq+!t=$dQ26fb!#n{$9eO2f0Q2k!#J2%!~t,k!~t0k!~t-!#Ii%9f!~t1k!sQ$q!~t0f!~t&f!~t1!#40$!$pZ'8!$o5/9!~~-!#Iw%12Ef9Q2xO1S9h!uA&hO2S9!#8j0iO2S9jO2S9!$pS%!%_z'>!t01lQ2wf?!sw&m!$ph-C!sO1n!tY-fO2S9o!t\&D!sc&p!sD'e!#3?4{fzO2S9qO2S9r!#4a+s!#3BX!#m4-!sH:V!#mVE!#nrE!#v#+9tO7S9uO8O8S9vQ3AQ!%`/%3DQ3EO4S9w!|8$!#3Q97RQ7ZQ25Q!#m|%!z1&xO!#n$5S9yf0fpf`faO!%_G$!#3IY!s+$!#3//!~usf0O5!%Lo'9cQ8y!#]A%YQ8w!#=7&:Q1>fg!#]%2?Q1Df?!zm&YO2S9!y9${O2S9|f>!#_=%!$]e+!#3/&g!#A~$}O2S9~f0O!$\u-5X!#^c+!sW+f!tH3>Q8wO2f=O4S:0O1O2S:!s'$!#_+-f0!tI,9~Q!te$:3!t9+9g05AWQ:2!ti0ffcO2S:4O2S:5!t3$S:6g05C7Q:2Q8nffQ:0O2S:7Q!s>$DU!s8&!#Ac21tf?Q8qfgf>O2S:8O2Q1tQ9~Q2df0!$]H$:9O2O3i2m1q!t`$mQ8m!sK$|Q!sV$:3O2!#l%%!sy'AQ8qfi!%[^$Q1t!u-,iffO2O2S::Q!s}%g03^i!t`2Q1BfCQ1DfC!#]_$:;O2Q8qfkfB!sw'1BQ8GQ!s?$!sn%!th%f1!#Ik2]O2O1S:<!#ab'\Q:<O3S:=eQ:=!#Ie+!#Gh%:>!sO+^Q:>O3S:?eQ:?!#I_%8KO!%^K,8O!#4,'!$0v%!|m+!#IY/7L!%,o?!$0|+!#G4$!#IS1Q9GQ9JO!%/w%Q9G!s1+!{7%!xw$@O2S:A!s>'DQ9K!sD&dO2S:!vU$!tm1\!#9q&9R!#JE/!#8s$S:!s'$D!sZ1M!sw&Q2OQ8j!#8S/fO2S:EO2S:F!#6p%:G!v$5fg!v#:8\!uw1\fLQ:E!u_'fLO2S:HQ8\!tv,NQ8_!uL5!#bp,sfrO2S:IO2S:!#Jv,u!s=%KO2S:Lfi!%1D=vfsO2S:MO2S:!#a}0t!s@%OO2S:Pf!%1DHwft!{_%Q!sq0uftO2S:RO2S:S!#K[/:T!{v0OQ1DfOQ9jO2S:U!{v%wfN!{v-:QQ!s?$2df>!%Y^%!$`U9yfv!tZ%V!tZ0wfvO2S:WO2S:X!tZ%Q2kfR!xQ&lO2S:YO2!#D\+:Y!#D\$:ZO!#S#&S!#@N&!sY$mO2S:[Q2nfSQ:[!#@X&!s2'!#@U-!s:%!yi&:[O2S:\!#@`+1DfT!sy&nO2S:]O2S:^!sV%:^Q:]!xx,g00S<S:_fT!s=$!sH$]Q1xO!&;R$!$st&oO2S:`Q1DfUQ:`O2S:a!z+%:a!sS$!su/cS:b!sM&!uo'`!uo&c!vy'nfV!t$&pO2S:dO2!sH$!sk+TIS:efVQ!s@%!sk%d!#IW$!xT&DfW!sh&qO2S:fO2fW!v@,!%5&%:!|v$geQ:gQ2kfy!#Dl1z!#Dl/z!#Dl,!s2%S:h!w=1z!#Pb4:hO2S:i!vW$h!#Do0{!sk&jeQ:jQ2k!yh+p+01Dp+01A!yn%k!u@&uO2S:l!yI0l!#S[%!zR2p+01Ep+01B!sh%m!y^0!zV$nQ2nQ:mQ:n!uK&!s3,!uI-!s;'!ya'!yF$o!ya/!tB0Fp+0!uZ%S:p!t<&wO2S:!wK$!#Zd%:rQ:q!y&,Q:_Q:p!s9$!sD$q!yu5xO2S:s!t;3G!vF$!t;%tQ:sO2S:u!z5&u!z50Q:bQ!sI&!vW's!yD/2n!t#0H!v]$!t#%v!tQ&yO2S:w!zF0Q:eQ:vQ!s<%!s|%w!zB1!s|0I!v?$!s|%!#86&zO2S:yO2Q:x!z[1Q:xQ:!tB$zeQ:z!#K+'G!#IQ-!#W%2}O2S:{!#K3&S:|fHQ2y!%L+'!sE$}!#9^/~O2S:~!#IM';!#K3+N!t71wfO!sq&!#K,+S!tZ>Q1Pp+0!s'%OO2S;1O2S;!&+X'S;3fT!tj-Q;1O!#KA2p+01Q!sk$O2S;4O2S;!#y>'S;6p-0!s%+Q!#8r%!s%74uQ31Q4vQ4w!s5$x!s+$y!%<3&{!s%'}O1S;7O1S;8!$TY%50O3Q!%<E0!$;s2!s+-!#pZ%f4!$m[%8O2O4f2Q57O4!%<T1!sQ'5!sQ&9!sQ$!%<Q07O2f9!%<N0!#MsB!#ZN]!%;0&S;9!#N=B!%7R9;O6!#NUA!%8T'4!%;A+S;:!#JK$!tR-O7O8!%:'C!s=9!u4\<!u4DE!trT!sv@6RQ!#Qa%HO3Q3f!s7'!%=/$6O2S;;Q!$s?$!vW&?O2S;<Q3>O3S;=!$s=+!tTB!v1/!%@Ba14Q!wu%S;!%BB&S;?!%>v|;!#a,&!w|;=O6!%@F~!%@F$;:O2S;@!tYB>!tY0!xiGD!xo'EO3!xt3!sB$;;!sB%!x[-!%@N&!%@T@!#Wb$!s+$[!s+$\!s+$]!s+$^!s+$_i2n4__x7!s4$ni2o4__x8!s4$oi2p4__x9!s4$p!s+$`i2q4__p!#8;$qi2r4__p!#H&$ri2s4__p!%AB$s!#7>J!#ey$6O2Q25f:Q2Nf9f7!#=I,!sF%7!sF%<!%a7$8!sF-!#ID&f2!%{9$tf5Q2df6!#Hz'!sh&!&Z;%1xf;O2S;A!#a~+8O2f@!#?P$;AfB!#=\'!#J@$7!sF$9!#J-&f:f8O2Q2df;!t0+!tX%!s+J!%BHHn!s+$!#`/$!%Qc$`!s+$q!s+$r!s+$s!%Bl&p+01Rp+01QO2S;!&V=$Q2N!#?\/T!sF&O2S;C!%5<$!#I{'!#E-%!#?~%S;DO2S;E!sH-Q;CQ!s<%FO2Q;F!sP$Q;DQ;BfZQ;CQ8q!t2$fjO2Q;Efkf>fGfYf`fup+01Cp+01IOD!zU$Ii2t!%Co%!#^Y$ti2u!s7&!#k5$u!s+$L!#]B,!#^p-!#]l$!#]x$L!wp0aQ1Dfa!#@`%{O2S;GO2S;HO2!tn&J!#~p%!#O?$!v</Jp+01G!v<%IQ!sY$2dfP!xP+ei2v3H1!$Lz$vi2w3H1!u4%wi2x3H1!u0%xi2y3H1!%&I$yi2z3H1!#`+$zi2{2H!%FA${i2|2H!%F<$|i2}2H!%DO$}i2~2H!%F=$~i302H5pB2130i312H!tJ$31i322H!tI$3!&Ao%!s+$!%&M~!%&M$!w\%!&DS$!$~N'i332HqpB013!#[q'!#n{:!#]u%!$t^':0O3Q8qff!$w_+:0O3!wh$:6O2eQ8mQ:7!s2%O5O3Q:1g05FXQ19Q:1O2!#n>$:5Q8vO2f0O6i344Hmo!u8$34i352Hs!s2$!vf%5i362Hp!s2$6!$C5%78!$Ll,j!#Cw$g05ZRS;JQ78fTQ8k!$2+iNf_!$ab,!$2%kXQ7[f0fof`O!$_Kce!$_K~!$_K@O4O6i373Hcd!ye$7i382_H!s2$8!{17!tJ%!sc$l!tg$!#Rj$?Q7xQ!$W8$?Q1bQ7o!$N;/4!$N;$[Q!$Og$!$T{2bQ2IQ1bf0O2S;K!sw$bQ7t!$W^'!sm%!s<$!t,&z!t,07!t,%^Q7uf7!t,3!$Pw0a!$PL-f1!$O\76F!$O+$af`fU!$OR;8t!sL%cfbfWO3O3S;LQ1pfeQ1hf`O1fYf?!$OUfO!$~4,af^O2S;M!|L&6VO!$OK$393HsppB1139f1!vO6!$Ll-;!$KN$!v`0:!v`%aQ6Ff:!wg5!sP&!$Vs%;N!$M-4!#_u'dfaO2S;OO2S;PQ1DQ;PQ6IO!$MB4eQ;L!$Lz-g05o2!#{M$fbfafVf_!#iu2WO2O1S;QO!$LY+;QO3S;ReS;SQ;R!#ix+!$tp%;T!sR+XQ;TO3S;UeS;VQ;U!#i{%7eO2S;WQ2OQ4t!#R=&!&a@05S!$2'3;!&a@&6L!#?I,CS;Z!$4;2!$L+%;[!#A,%cO2S;\!#ht/e!sI&]O2S;^!#@G-S;_!#hw%!sB$`!$LO+!xv$a!#VL/_O2S;b!#gk0S;c!#i%/!&KA3S;d!#l,/9>O2S;e!uK1fQ2_Q8PQ8NfaO3S;g!#g?29CQ2dQ7J!#ge0S;h!#~~&EQ8:!#f<7qfnO2S;iO2S;j!#f?/ofn!#>X$k!$3@%;lQ2k!#~x&;m!#a_+l!#a_/l!#`u&:C!#DT+S;nQ2G!sB$!$Jy$;oQ25Q:DQ2NQ:!&aJ&S;p!#aS%!$3|%;qeS;rQ;q!$3=49jO2S;sp!#YG%t!$39+i!#YB'!$3W%!tN$u!$3+E9rO2S;v!sz'w!$2s,q!s{,!%&&'S;x!$E&'qfa!#:#a8^!$/G~!$/G<;yQ!}r%!}L%;WQ;XQ;YQ!|Y2;[Q;_Q;`Q;cQ;dQ;fQ;gQ!yw/2Nfa!#>$,;lQ;mQ;nQ;oQ;pQ!x41!wu%!wZ?!wC%;x!#>$'qfb!#>$dg!#>$~!#>$@S;zO9!#9@%;O!$aa,I!#B]$S;{Q;JQ;OfVQ;yQ;z!$30$!#7T&d!#;e,I!#;?$bfafVO3O3O2Q;{!#;l+!#9m9>f=!#9m3!'$4%dQ8vf=!#9m<0f3O4S;|!#=_-g!#=Q79z!tj%efdfY!#=Q06!sL,5U!sL%gfff[!$e}&iQ1hfdO1f]fCf5f8!#=NN!#=:'9!$bf,9z!$bf&!#=/%3!v:<=f<!v:4<!v:%!$7z$!v:<Q1df2O4S;}O3f1pB0139!ug$!#>><Af@!t;4@!t;%gQ5Uf@!t;=4uQ1[!z^$3S;~f6O4S<0!xhDCfB!t?4B!t?%iQ6UfB!t?C!&;]$<!#?d$<2!xu/l!xu88D!xO%jfif^!xO'lQ1hfgO1f`fF!t#&6f5O3S<3f3!x\:!xG+8I!xG,8D!xG27!uq<BfA!uq4A!uq%!$mt&\O2S<4fA!u{C2f1O3S<5Q1dO4S<6O3f6!x^HFfE!tR4E!tR%lQ9>fE!tH=<3Q;~O4S<7O3!sz0GfF!sz%!$sN-!sF-HfGO4!$yV&?!sG6JfI!sG,!$nQ+!$xW$Wfq!v;&eO2S<8fJO3O2!#J~%!u\,f2!uJ0KO4S<9Q1efrQ:EfK!voC<f;O3S<:!s5&7f6O3S<;O4S<<!yy/uQ1pfsQ1hfnO1fgfM!sW&=f<O3S<=!s5&8f7O3S<>O6!yK+:K!yK-!%Dq%O3S<?!yN%pB112li3:3Htr!s9$:!$qW+!vJ-IfHO4O1S<@!$nh/@Q1RQ3C!vO%pQ:BfIO3S<A!vH2!v@-JO4!u{3;f:O3S<BQ<3O4S<CO3Q5XQ1bQ<9!sd$!#MC%p-0f!$|d%p-0f1Q2RQ3g!|A%!&RW'!s#%!#L2%4!#L2&712!#cn$AQ2sQ<<f0O6Q3gg01g5Q<?f0!#<E%R!{3%!#Pc$!s2$!#JK$?Q<@!uG,!un'7fO1Q!ub4efqQ!yE%Q<CO3g060WS<D!y#&Q<:Q<;!tN$!$tA+W!sC$Q<:!$t/'!#}d&8qf0fL!#]O$8qf0Q<=O2S<E!s3&>O2S<FO2O3i3;1E!x-$;O!$uD-WfsQ8[Q<=!t%9M!t%-!wS%>f=O3S<G!$/7$!s<'9f8O3S<HO2S<I!#FQ%13;!z_,vQ1pftQ1hfoO1fhfNQ<GQ<H!zG/M!zG-_!$uu4WfuQ9j!t>&?f>O3S<J!u+9P!u+4Af@O3S<K!u+'<:O2S<L!tx-!&HC-lO!$>'55eQ:Y!te%!#Os$!$?8/!%cF$9SO2S<M!#PT-!sx%mO2S<N!$vS,!%s#%!sF&O1S<OQ<OflQ<M!#P/&:!#Gh$Q<OO2S<P!#Pw2lO2O1S<!#Pw+kQ<QO3S<ReQ<!#Pt,s!#JE$<S!sO+mQ<SO3S<TeQ<T!$;n&aO2Q2OQ9s!tD&!#Pk-9U!$8T99W!#NC-!#Pe2!',\$!#K8%xO2S<UQ2^Q:i!#Od-!#PJ%rO!&D6,sO!#~$/ftO2S<!#Jq+<W!tr5fu!$=H?:lO2S<X!t|1_!$#//Ap+01@O2S<YO2S<Z!#g+/C!sC&O2S<[fv!$9{4:k!#P#-p+01Bp!$0m'<\!#P,%<!#pp$DS<^O!$9p3:m!si3!tD$BO!&Bw+<_!sf'`!x:&w!z8&:!%rb3:t!su3Ep!$/4&!$8z'!tr$!$4B0!tB$!#Qd-!s7&!$4H&!s5,S<aO!$2$-!s@'!$4N1<!$sF%<a!$4K/!uW$!sn&beQ<b!#Qv4!$,N%12ES<c!#Qs+~!y51!w~+d!y8,e!#R$E!$+Z%!t+$f!#Q}+;!%#G2;!$Bk,S<g!#tc8!&AC+Q!&@2+!#yg;A!#z1C!&==C5N!sHD!&:qJGQ3fQ5F!#y81!#y2^!s+$!&:$9!&9e42O2f3O3Q!&9Q&f4!s?&5O!#vA@!&9QQp+01Sp+01RO2S<h!&9W,p+01N!zJ$p+01GQ<h!yq,GO2S<ip+01Hf;fvfyp+01J!&9c&!#Q{,!#SnN!u^%}Q!%}q-|O2S<jO2!&8yo!s+$!%uDJ!#O}+SO1O2S<kfYO6!#:a%rO2fi!#Su-yQ1hfrO1O2Q<kO3S<leQ<lg062<f{fzfyfxQ1hfsO1flfR!#<w%BfAO3S<mQ<=fwfu!#:s2m!#:s$nO2S<o!vD&lQ<nO3S<p!#:r+t!#3>%qO2S<r!sN&nQ<qO3S<s!#:q&eO2S<tQ2OQ;x!}u'u!#:w0X!#bJ3<v!#bJ0YO2S<w!#9/-S<x!#;02!$C]$S<y!#4P%yO2S<z!#do/!$Bi%<{O2S<|!{//S<}!#;K%sO2S<~!#;N+t!#48':l!#db1=!#;D0v!u>4=1!#;G0nO2S=2!u>0=3Q2_Q<\Q:kfwO3S=4!#:1%<`O2S=5!#:?3p!#9H2!|G$CO2S=6!#9K&!#:?%=7!u:&wO2S=8f0!#9c%!&+-$S=9!#9f/A!#9f2A!#9f0!s5%S=:!~o,S=;!#9i%A!$e#&S=<!#9l+=:!v[%=:!#dg&==!#9o+!#:_%=>!#9k$9gQ:|Q9hQ!$@,&9lQ2wQ!$cz,9nQ;3Q9pQ;6!v/$!$bv<!%^I$!$a$<S=?Q7Sf0p+01Ffu!#`?`!s+$!$`T~UQ<oQ<pQ<rQ<sQ<tQ<uQ<vQ!{i2<yQ<}Q<~Q=0Q=1Q=3Q=4Q!yW+=7Q2Nfw!#d#&=9Q=;Q=<Q!wW%!wJxW!wJC@Q7[!wJ'v!wJ~!wJhf0f2g05S;S=!'a%$tfRQ8qfzQ<m!|4$!s2%!'WR$8ofz!}+%BQ8l!s2%!%,[%zQ1TfwO1O2Q=B!%-^-x!%-^-|f!%-^%|fyO2S=CO!%-a5SfRO4S=DfQ!%-a'{Q=D!s_%{fxO2S=E!%-d'8qf|fSO2!s2$mQ1tfU!t3'}fzO2S=F!t3&Df0!#Ny%|!#9$%Df!%H0$!s9$<J!~%%Gf3f|!$sd$!su$TQ=GO2Q=C!%0#+tfU!sp&}!sp&EfDO3S=HO2S=I!s?/@f?O3S=JO2S=K!#3}$YQ8mf0Q8of~f{O2S=L!to1!t,$=IO2Q=KO2S=Mg063eS=N!s=$Q=KO3!tk%=MQ=FO2!%9g$!$,E&!s+/O3O@i3<4Hbk!zE$3<i3=4HsumpB013=i3>4Hdts!s4$>!$$~A=p!#WG3!'pL%1020101f0fD!'I3$213:!sZ$!sT$39i3?4rts'!s4$?i3@2r!#f&$@!tB&!#Y?%1!#bW&4!y%$O!#fO%i3A4d!se'Ai3B2d!s@%B!se?1O1i3C2R6!t^$C!u4-!#:f$3!uf-124!$3q&7!tI+2!sV$212!$>Z$l!ud3!&9S%l!u`%!#@K+ZQ1!%[N&!%V7+!$35+7kO3S=O!&'j?!sJ%PQ1DQ=PQ64!yO$=O!%Tm97l!#]}-!sN$Q1e!tE%=O!%[CG7w!#gX$ZfYfN!$'z;6v!sL%\f[fP!#g~&^Q1hfYO1fR!u6-y!%[Ds!'0,-67!#qw,4!#Zn&e!wm$ki3D2!{9&Di3E1c!s1$E!x\9D!x\-2k!s+$!#`<$j!x\:!%b1$9Q5d!$7b$F4Hneg!yC$FfBf0O!$;P$R!#FX%GO2f>!#FX-!&7P'Of@Q1PfLf!~t$fK!yK,!&2L'KO1O1S=Q!#ci$LQ5W!&2L/KO1O3S=R!&2LB!sN&S!yd$SQ5W!yd%R!yd:=Q!yd1R!yd%!tM$=R!ydH5]!y>%NfMfB!yd35`Q1pfRQ1hfMO1fFQ6^!&1p~!&1p2NfKO2!wP&hfG!#xL%=TO3ei3G3Hj!#6L$Gi3H4Hj6!$@O$H!xC%i3I4Hpow!s:$!#=i$!#f5$!$8@$I!#6@AX!yp$X!x{$?Q46!#f:%JQ1tf7!++[0Y!'8$%!'?&&f0O2S=UO2Q1Mf!%tq$O!%be4AQ1tf9!sp,!sb&1!sS%M!%uE%!%be6!s`$;!s`-3nO2S=VQ3o!%bJ2I!zh%f!'F0,4Q1PfGfF!t6%!'@L5GfFf!';v$!+10-!{K$F!{K%WQ4!'<R0!sY3!'@E0GQ3q!{s0FO1!z#1!'@T&HQ!'@#$O!'@T5JQ1h!s`%S=XQ20fMQ1hfHO1f:Q4L!'@?~!'@?[<O2S=Y!'@B+<O!'@B-=Z!y1+RQ=WO1S=[O!vv4Q=ZO!'@J+=!'@J$2!t[40Q42!~K1!#7591>fIfF!|d%IQ!'DG%!$<H%J3Hc2pB113Jf!'@C1tf:!zi4!$;-%M!%-$%O2S=\!%db'!zM$!%db0=V!#rr-3o!%db4!t7$<!{@/qO!':F/3r!%dh1J!{?,5Q3^!{9:HfGf5!{99G!{9%]!y|&GQ1h!'?q$!wO0!sg3!{G1HQ45!{G0G!{G;!w8$E!{G9K!#5:&3S=^Q20!#5K$IO1f;Q5_!{G~!{GJ!yY+3]!w@&!vH%!'?M343Q3s!w~'48Q4AQ!'=&$tfA!{f/_Q3{!'=/,!s6$O3Q4FQ4Gf0f;!';6,;!#`3$4HQ1tfD!+'i0]!#qj/EO!$BY0S!y7,>Q3aO2S=`!y:8QfPf>!y:9P!%m?$!wl$PQ1h!':_%=a!y:0!sg3!y:1Q!|C&>O2S=b!yD0P!yD;RQ!'9Z$!yD7TQ!&Mb$O3S=cQ20fWQ1hfRO1fD!#?7/VO1O3!yS~!ySS1>fSfPO2S=df!':T8tf!+E6,O1S=eO!#t`&=Q=eO3S=feQ=f!#aj2F!sT%g!sT+EQ=gO3S=heQ=h!#ak+!'9\$S=!&F;-=iO3S=jeQ=j!#_j%@!#t7-A!#_g'5]!#_g0!#_d/C!#t&?4!%2L2!&1'[1!#jS&4`!vH,fS!#rV&!&13if9!sH$QfJ!%C'/=k!#pI+<4O2S=!%}[$EfK!'4Y$=mQ8A!#lb2!#o~-!$tN52!$t@/!s|$n!'1k0f!&cy&3O2S=oO4S=p!&?qf!$n-&!'0X$!$n'&=q!$q&fEQ6TO3S=rQ3fQ!'-}b5I!$m$:6O6O7S=s!#rEI!$l}&6T!$lx$!&5J'!#rN]!#rB3!|F%!wr$t!zn'tf2!#8M-uf1!#>\$5Of6O2S=v!{?+f3!{>-4!#rZ9!#rT<!'+s+qfpO2S=!#bR%^Q=wffQ8DfQfTfhO!$dO$!#J:$!$bU$!$g?@!#r+GQ1BQ5V!u6-Y!#r#~!#r#6!$dv5i3K6heq_j!#\I$K!ty,!#:4$=O2S=x!u'-E!$5s%!sJ$=b!#D&-!%H?,T!#<K+?Q3cO2S=y!#<K7RfQf?!#<K26\!#:j%QQ!#Pn$O3S=z!#<B/!s^3!#<B0!%:?&?!&^O$!#<05SQ!'&>$O3S={!#<34UQ1h!&_G$Q20!&]I+EQ6`!#;y~!#;yQ6aQ!'&n$!yD$iQ=`Q!#P[-=y!#P11!'U%%TfS!#PN+!wx'!&:V%f1!wm8UfTfBO3S=|!#A=6TO1O1Q=c!wh0!sY&!wh:UQ!'1P1T!#@z:V!#@M%!#@z6!w_$!s`$S=}Q20!&9z+!'/]0Z!#@z~!#@zU!&:W'1B!u~$!#@c'!$Gw'!&bR0@!'%4$=~!#Ga$6eQ6ff0fBQ4X!#6&$6!s2$O2Q!&`T-4Z!t4,4M!t41Q1>!v\$!xY$O2g064HQ4ZfC!#BN/K!#BN/>!&c>&YfCQ>0O3S>1eS>2Q>!%Mz3L!sW%3!sW+KQ>3O3S>4eS>5Q>4!#BT+S!#BT$>6!sR+MQ>6O3S>7eS>8Q>7!#BW%FO2S>9!#BZ+G!#BZ'6!&aE2>:!#B]/I!#{C3>;!#B`0!&_A2>!%of%Q6=O2S>=!%OH+!&_F$!tE$71!tE3>!#~{/74!tF5?!tF075!tF3@!#~x2Z!v=&AQ7G!#~n+7~!tI3B!&5]&O2S>CQ2OQ6!+73%S>D!v+0W!td5E!td08tO2S>F!tg1G!$:m+82O2S>HQ;PfXO3S>I!$d83!'UR,84!#~70O2S>J!#~w35Q2dQ8!&aF0>K!xW&QO2S>L!$dh7hfeO!t\$MQ2dQ4s!$:e%>NQ2k!'C[&>O!$dT+c!$dT/c!$#'&8;!#~v,>PQ2G!sB$!$dT$>QQ25Q8<Q2NQ8;!#~k&>R!$dT%!%U}%>SeS>TQ>S!$9\-;!&mV$ES>U!$9T+`!yW+!%uK+S>V!%pONrfqO2S>WO2S>XO!$9[&>Y!$9[+>W!$+I+!%W/'S>Z!#I2$!#Hy-9!&aF+>[Q=mQ9d!s_'@!s_,\!$e;'dfWO!#{U-!#AVf!v7%!uE$]!#AI~!#AIGp!#A?$!#5-$!#4[$!#45$>9Q>:Q>;Q><Q>=Q>>Q>?Q!}h2>AQ>BQ>CQ>DQ>EQ>GQ>IQ!{W+!{9$fQ!$ex,>NQ>OQ>PQ>QQ>RQ!yX1!yL%!y1?!xa%!xE-!x1%>\!|:$!%iRT!%i0+9t!#IhBS>^Q1YQ7YQ26!#hc%!#HQ-S>_!yD$X!yDvfW!$gj~!$gj9!yA=7]Q4MQ4]Q4[Q7^fCQ4\!yU|5Q>!ux$QQ!&YZ$!y]~Q>\Q7aQ7cf0Q:WfdfQfW!&[r/!x;h5Q>]!xA%8KO2!xC~!xCQO3fLO5!&\3?=~!#rZ%yfTfSfAO!#gA%O!#AE$!s1%f0O2S>!$Md$!sC&=|!#HI$;!#:o&!s>&1yfWfVfDO3!#Hi0Z!#G~'f1!#HM6W!#bd,W!#Kq%O!#hu0XfWfEO3S>a!#H^9XQ4N!#H^/W!#H^:YQ1hfUO1O3S>b!#Ha4[Q1h!sc%Q20!$#=+K!#H^/]!#H^~!#H^>!$#c41B!up$!#V|'>c!#o[&L4HlowpB113Lf1!wr5!vr&g022UQ1Y!xW%dO3g065!$&<$ZfYfXfFf1fV!#G}/N!#G}0!#cM+FQ>eO3S>feQ>!#cM3O!sT%!#cM+NQ>gO3S>heQ>!#cM&4!%b+'fPQ4dO3S>ieQ>i!'=r/!%'{%4!#cP,Q1Pf_f^O2S>j!#F_+;!#cZ<Q1Pfaf`O2S>k!#cd?!#@C$>kO2S>l!#co1!#Fj1!&|k$!#>L%]O2S>m!#Fq+90!t[3MQ!&?b$Q2OQ7T!#B2&z!u&=fZ!tx:7E!te1_Q4oQ9~f[!$Y~->N!#Eo&nO!$YR4:Q2dQ6K!#F@-Q25Q6sQ26fT!#}I'!sX,8GQ2dQ8F!#F1&oQ2k!%/+%!#F-+f!#F-/!&'D'9!$E~,Q2G!s?$!$Xc'9;Q2NQ9!$Em&!#E}%g!#E}%peQ>p!#Ez-:A!#D+$Q4iQ;\!#D%&B!#D%+q!#EpE:S!#Ds&!#EY+:RO!%^N2fvfuO2S>rO2S>!'t?'!#Ej4<8O2S>t!sx&=mQ:GQ!#@_@!&%L%!#@;=uQ9yf0fgfZf[O!&$h-!#:di7GQ26f!#}Q&!#:d~!#:dMf0O!#uI$YQ1DQ4bQ5aO2f1!%9q2!&4y,\fYO2S>vO2Q6[O2S>wO2S>x!#v9/]Q1hf3O!&_l03QQ1Yf!#a=,3PQ5b!{r,I!s:$kO2Q>wf0!$5d-\Q!+xV&Q>xO3e!#7I%>v!#7I+6[!#We0g05^9S>yQ>v!'9:/tfO!#6Z0z!#r&,>zO3S>{eS>|Q>{!#6]2P!sW%}!sW+OQ>}O3S>~eS?0Q>~!#WY+!'W0%?1!sR+QQ?1O3S?2eS?3Q?!&I<%fJO2S?!&I;+fK!#WY+4!#To1?!&I:/fM!#TS3?!&I91<!#6J0S?!#Xv%Q>jO2S?8!#8%+7:!tE+>!$U=2?9!#7{/82!tF5:!tF0>H!tF3;Q2\!yV,!&QQ%S?<Q7wO2S?=!s_&?<!#8%&Q7qO!%TO,9b!&nX%!tg1>!#8l2!&MU%??Q8i!$XH/!$fu&!sf1@!wJ&YO2S?AQ2OQ7H!sB'!&c;0\!uj5!#8g&=l!ub1DQ2_Q6KQ::f]O3S?E!#8V2!u~+jfg!u~%FQ2dQ6O!#85%?G!{v%O2S?!&cD,>o!#9R%?I!yA&VO2S?J!#9#$8QQ2k!#7h&?K!#8m+h!#8m/!%wB'1D!s2&S?L!#X#,?MQ2G!s@$!#X#$?N!$Wt+?LO2S?OQ2NQ?L!#X2&?P!#93%!&bs%?QeS?RQ?QQ2kQ;j!#x4$?S!%wr+<4!%wr09K!to&6UQ2nQ9KQ6U!tp&!s3,!tn,TQ2G!s>'S?UQ8!';o,!#4R-sfp!tn%VQ8!vh$!#X;%?W!s6$!#:Y'?XQ:_Q!sL+YQ2NQ8D!%wB-;b!t#0tfq!t#%ZQ;bO2S?[!zg%?[!%w2/S?\Q:bQ!sL+]!ue&;b!%w81:LQ9>O!%vo-S?^Q:e!s?'S?_!vH'>!%vu1:NQ9AO2Q:N!sa,`!%vW&!sB%S?aeS?bQ?a!%vZ%!+e0,9!#=#'S?cQ2!'iC&kO2S?!#Z~'!|%$!%E}%S?f!%v7'F!#}n/?gQ2wfG!#}Z$?h!%v=-L!sO1iQ2QQ<w!tF'jfM!s[&k!td'X!#>Q4~f}O2S?lO2S?m!w$,n!$#L'Q!t31o!#?\,[!u[,pfR!t;&!#?f%fm!t:+:!$&z'S?r!&ax,!%?s'i3M!%`U%!$Cp$M!#<>,L!#<P,a!s8-!#>QB9d!s6%|!s+$}!s+$~!t+$!$E2$!$Pj$!%^GP!#>fm!uZ&!#^21|Q>{Q!#;4$!#:f$?4Q?5Q?6Q?7Q?8Q?9Q?:Q?;Q?=Q!#7H1??Q?@Q?AQ?BQ?CQ?DQ?EQ!#5:'?IQ26fVQ1NO2S?s!#5-'?KQ?MQ?NQ?PQ!#3a$?SQ?TQ?UQ?XQ?YQ?\Q?]Q?^Q?_Q?`Q!{U1!{A%!zx'!zg$Q!z`-?iQ?jQ?kQ!yd'?oQ?pQ?qQ?rQ>^Q>_!xu$cO!#]8,!xjie!xj~!xjy!%][$N3Hv!tq%NpB013Li3O2v0!s2$O!#V6$!#Rb/VfUfCO3Q5B!s9$O!%;#$!$8k$!#WK$?!#Cn+[!#yY%0Q=}!#WD/YfXfFO3S?t!#WD9Y!']z2X!#WD:Z!#xO%!#x|6\Q1h!s`%S?uQ20f_Q1hfZ!'\93^!#WD~!#WD+O!#x\'a!#x\,a!#W2,?v!$A:'!#Fa-!#wq-1S?w!$:6,?wO3S?xeQ?x!#F^2N!sT%y!#ve,?yO3S?zeQ?z!#F[+!&xi$S?!'%n+OQ?{O3S?|eQ?|!#B4%HO!$:d,!'Oa+!+L6/!#T+2K!$:d@`!#E/0!#WL&0!t8-!#WZ%!#97,>j!#D$2!#FN/7:!tB@!#X//!#W75!'+F$Q8?!#EF+;T!t=3!v-$VO2S?}Q2OQ>]!to&8!'ZO2?~!v,0Y!#EM3@0!tl09zO2S@1!to/S@2Q2_Q85Q:5fZ!%2D49~Q2dQ4of!&Dq6>n!x?&[Q1BQ4h!y]-!$=w%?GQ2k!#u$%!#E<+e!#E</e!#E<&;]!#W'0e!#W'-;^Q2NQ;]!#W'0!&mH%@3eQ@3!#hn+[Q4iQ>\!#VfFP!#>0&!#Vf,!&MJ+:!&gx+@4!#VU4:BO2S@5!#VU+99!s_&<8O2S@6!sb'7!$?L=!$>\D!$=zh!$<6$S@8!$<9/!t$C!$=CK!%0b$!$=I$!$?5$!$=CeS@9!vX3!$=<-!$WK,f2O3Q!$=/&f3Q1Bf4!zN/!|G/!{g-!$=/;S@:!$=2$8!%]V%fQ8aQ:EfnfYf\fp!$=%xfaQ1BQ9z!u0/!#tC~!#tCN!#83&>c!$<`&f!'RU$!#Ym+>bO2S@;!#Yf+!$8\,!&\~/fTO!$R[,!sX-!$N$-g0517S@<f[!$6Y/4!si&NO2fKO6Q?v!$j>,>a!#?4'!#p20?t!#p29}f[fZfH!#p22^!#p26!#?'0\!'MV-Q1Tf[!#?'$S@=!#?-4]!#nw%!#?-6_Q1h!sc%Q20!'E0+O!#?'/a!#?'zO!'EB31B!uP$!$8S0i3P3HlbpB113P!#n}4}f\f[fIO3Q!#nq%7OS@>f`f_f^f]f\fJf1fZ!#?]/R!#?]/@?!#>^'JQ@?O3S@@eQ@@!#?]2S!sT%A!sT+RQ@AO3S@BeQ@B!#?]+!$4V%@C!sO+TQ@CO3S@DeQ@D!#<U%M!#?]-!,VK+7q!#?]=P!#>A?!'pe/12C!&%\]!'Wn,!#l\,!&%di!#:l';tQ=mQ;uQ!#iH&kf^f_O!#iHu;aQ26f^!#Nr$@E!#iK~!#iKT!$fZ%YQ1DQ6~Q4W!#iN%25Q!,Ka&4W!{s$2!sR073Q4`!+V=+7bQ2Nf2!s:$!z8&:Q!&$q$!#iY%!||&!%~n'1BQ64!||1S@F!$c/'!t3%9Q6<!$Pp$Q25Q5QQ2Nf5Q7w!t3$!#kA1;P!z~$S@GO2S@H!#k0/eQ1hf7!#k076!#7s+!#6_$7O2!#k75!sA$6!tF$@Gf1!%nM1!,h~$2Q@H!#k>+!%o?'1BQ7!,yu,S@I!uc%JQ>yQ;OfO!~}0W!~}1!,cj+OQ@KO3S@LeS@MQ@LQ!'5,$!'4\,fRO2S@NQ2OQ4!#eG%S@O!}{0!%U73S@P!sG&6G!#GH0Q!#JX%5SO2S@R!$BY,!#37+8F!#Hj1@S!#JV/8!#Kr3S@T!#3>/8L!#3>0S@UQ2\Q8GQ6IO2S@V!sN'GO2Q>F!s4&1DQ8NQ8!#ie4@W!#KB2!#fm%@XQ8^!#ie/!#ec%@Y!si3!,M6%faO2S@[Q2OQ>!&i{%S@\!vl0d!uT5]!sG&@5!uL1^Q2_Q;kQ;jfeO3S@_!#K9+9!#{W&@`O2S@a!#KS2?!&g3,=w!%B^1@bQ;a!#{V-:LQ2dQ:!&%5%S@cQ2kf!,`W$S@d!#KT+p!#KT/p!#ij,!s2%S@e!#gz,@fQ2G!s@$!#ij$@g!#gy+@eO2S@hQ2NQ@!#LD&S@i!#Kr%q!st&jeS@kQ@jQ2kQ:V!#Jb%l!&b^,BQ!&b^7!%:w$O2S@!&bX&<8Q2nQ@mQ<!,n5$1D!s3,!u#,nQ2G!s>'S@oQ@6!#i{8{fx!t,%pQ:EO2S@!&$l%@q!s6$!#Lw+rQ:_Q!sL+sQ2NQ:E!#i{-8[!t#0|fy!t#%tQ8[O2S@!&b/%@!&b/0S@vQ:bQ!sL+w!uv&8[Q!&b58!%<8$O2S@!'+>$!#j4-@yQ:eQ!s?&S@zQ9^!#6L+!sg+~f{!sg%{Q9jO2Q@{!sg,|!#j:%!sB&S@}eS@~Q@}!#j:4!$Zz$sO2SA0O2SA1!#gj%A2Q2}Q<W!#b+<2!&`o6Fp!&dY$SA!'pK&!ss$4Q!#im'A3!#W\1!s_%Gp!&d<&!vr+A5!#c/'2QQ<X!ss'6Q!#iM'uO2SA7Q:o!sY'8!#iH'wfjO!#cQsR!#i=~!#i=x!#9]4@NQ@OQ@PQ@QQ@RQ@SQ@TQ@UQ@VQ!#6x1@XQ@ZQ@[Q@\Q@]Q@^Q@_Q!#52'@bQ@E!#4d$@cQ@dQ@fQ@gQ@iQ!#3&$@lQ@nQ@oQ@rQ@sQ@vQ@wQ@yQ@zQ@|Q!zN1!z,E!yZ%!y&-!xv%A8!#i3'wfk!x`t26fj!$GE,!#i:~!#i:wQ3HvrpB013Qi3R2Hv!s2$R!tY7!s/%!si$!%Eo$P!u,$8!#i`3}fZfYfG!#i`0ef[Q6_!#Pa/Z!#hf&bQ!&Gj'@=f!&Gj6ef^Q4`!sd0]!sd%f!&GSKzQ1{f`Q1hf\!#Qa8bQ1h!#iF$Q20!&G<+R!#Qa/d!#QahO2Q@FO3p!&G#7efaQ7w!ud0`!vJ&;NO3!}iN!#A]1!#b1%A!'i2&fO2Q2^Q?O!#AR/A:!#AR%`!#PO$8:!#76%9!'04=fc!#PH9:A!#AZ-Q2_Q9HQ9Gfd!#eg-;!&NY$!#eU+@!%oy&eQ1BQ6U!#eU4!#Am%ZQ2dQ>!'%f,n!#eg1o!#A9/o!#A9,!#Af%A;!#eq0o!%o[4A;!#:2$A;!#ey0!#A{%A<eQA<f!%oX4YO2SA=!#dq%!$]&'lO2SA>Q:!#EF%!#fHE!#~&%!#fH/?l!#;n7@f~O2O2SA?!wr'!#fY5]!su+=m!tc&nO2SA@!#gA&`O2SA!x#&Q@9Q!#ag&=!,_<$fpQ=6Q:dfxfcfffz!#agykQ1BQ:@!#ag~!#ag`WQ@I!#ag'X!zT':Q!'?2$zQ1{fcQ1hf_!}t$2SAB!#PE%:4!#au<^O2SAC!#R8+!s[-f0O3SAD!#R;'@<fe!#4h/!#av&XO2SAEfUO6!|M$v!#gr,!#b-+1!#R:,!tz$a!#`+%O3O2Q@J!#5z+!#4E&dQ5!#aL0c!#4E&!&@x=!t%$d!#6L%!#6v-6!sB&fQ1hfb!#6v&!&@d'V!#6v/hO1O3f8!#6vNO!&@r31BQ7u!#a32p!&@z1efc!vP$!u]-b!u]'!&@B;efgQ4j!s[0f!s[&!&?V4efiQ6I!sS0h!sS'!&>j=!vK$!v=$e!vK'!&>`'Y!vK0k!vK$3!vK:O!&>a31BQ8t!v6:!&>i'efhQ6F!u+0g!u+'!&=r;eflQ9z!s[0k!s['7O3Q<DfmQ7D!sG0l!uT$<;Q<5!&5Q3!sS$<;!&2H7!sk0m!{,&1tQ<F!&2E%1!#PK'!&5O4nQ5UQ<>!t#En!t#-I!&3\-4f3O3SAF!t3/!x9,qQ20foQ1hfjO1f\!wu0!sy$QAFO!zq,;i!wa,<!#_$1!&5^0pQ6U!tP&:!,l@%!u8Bq!u8-L!v9&;!u+0!%Bi-gO!'LZ9>!td1!#4A%!&4y'!&4q$gQ1BQ;!%-8,SAGQ!&4m/tfg!#^K/AH!#^K'_QAHO3SAIeQAI!#jJ2h!sT%J!sT+gQAJO3SAKeQAK!sT&A;!sE+iQA;O3SALeQAL!#@o%b!#@o$>q!#@^5e!#@^9>t!#@^0MQ1IQ:!$Xh%!#RO%Pf!%v%$AM!#=:'8b!#Ar<Q8!t;;9o!t;1!#CU0v!#@y%6Q1xfvO2SAN!#^;/!-BV%AOO2SAP!tL1!uv$p!u+-fqO2SAQ!#Cq&!%AX>s!t|:A1!#Cq2?m!&67/Af}!#@'$RftO!'I1;p+01B!#@U&SQ2dQA?!#^M/ATO!$[Z3<[Q2dQ<Z!sO1!,:|%fuQ1BQ:[!#Dt4<_Q2kf~!#Db0!%zy%!%zc0@!#Dh+!s5,SAV!#Dk/!s@'!#Dn2V!#Dn%V!#Dn/!%{S,AWeQAW!#Dq4<j!#Xs+X!#Dq+!-@6+:!,03'SAY!$zuMp+01Op+01NO2SAZO2SA[!#E;4AZ!t7+;2!#E#3<cQ=mQ<e!#DP-!t$%Tp+01SO2SA\!$tZ$!u`$A!,C1%!s4$O2SA]p+0!yf$vp+01K!#Duy{Q1BQA0!#Du~!#DuYO8Q<Nfd!#m~-tQ1hfmO1!']h'AGO2O3SA^eQA^g0698fvfuft!&OG+`!#9C/rO1O3SA_Q<=Q<>frfp!#6k/h!#6k0`O2SAa!vG&`QA`O3SAb!#6j2i!sS%cO2SAd!sS&hQAcO3SAe!sS&@eO2SAf!sD&jQ@eO3SAg!#3p%!sa$hQ2OQ@7!zm'i!#3[/f!#k,3Aj!sG'!#K|$E!#4A,!sF$k!#6|%AMO2SAlQ2OQ8!'p}%SAm!#6`/9q!t,5!'hv$RQ;v!s}1o!#6f2w!}Z&pQ=8!#6_/!&2H$!#6$0SAq!uj&qO2SAr!#6_+rO2SAs!|]&A!$k$1SAt!v,0t!t~5u!v,0<!%5]2AvQ2_QA?QASfuO3SAw!#5z%AUO2SAx!s4&<^QA@f0Q2kf}!uN&y!#S4+~!#S4/~!#S4,!s2%SAz!#5G+SA{Q2G!s@$!&1%$A|!#5J,!%6z%A!'Q~&SA}!#5M+!#6=&~f!&+]&!#4P';G!#5I'B0Q!'ny'{!#48'!#5j%000SB1!&,4<!#5I7Np+01MO2SB!#gp&!t6$3Q!'nS'B2!t7+!#5h%!t7$4!$S%'H!$S%/B5Q:|fI!'o@$B6Q;0Q!&21,@frO!%&pq!s+$!&,wx!#RM<AaQAbQAdQAeQAfQAgQAhQAiQAjQAkQAlQAmQAnQ!|I2ApQAqQArQAtQAuQAvQAwQ!zG/2Nfn!%0n&AyQA{QA|Q!y=%!y0-!xt%!xY?!x-%!wj'!wY$Q!wR&!&29+@fs!wR~!wR~!wR1f0f2Q!&2X&QA_Q8qfu!&2M'!s2$>!s2%o!'d\%B7Q8l!s2%!&1S%u!#8w&2QB7O2Q1Tfs!&2S$1!+^s,!#N~$vQ:@!#J]'!$9y$!%zL+=JQ<BO4!#K5;!+Y:$Q!&\~'mO2Q<E!#K0,!&49%f2!&44&!'7c%!'7f+f3!'7e${!#LS%CfBO3SB8!uf'{Q<G!s2$=!#8n$135!s+$=!s+$9!#ac%!uG-yQ:E!#L~+7j!uH1B8Q<G!uH>Q7n!uI0=H!&\4&=J!#MZ/!uP%}Q7nO2Q=F!&5T-~!-yL$!&5T&5f!&5T$!zc%|O2SB9O!&5W2~!uu&FfEO3O2SB:!s<%<KO2SB;O2SB<f1f~!&5],4QB<O2Q=L!&5]-5!sv%!#7&$!sy%GfF!sy%=!s?+<mO2SB!y^%!&5T+p!#I9+!tl/!s|$B=O2QB>O2SB?Q=N!s8$QB>!&5O&B?QB9!&5O2!x[5Q7vO3QB:O2QB;!u2&epB0!sY$0!xC$!&2r&3Dp!&,<B!-X:$!$7S$7!tA%O3O@!s0$<!sv-!&6FM3?!s+$!&5\H!s+$A!s+$!&5N5!-xB&!&5N%S2DF!th$S!sc,!&5NX3Pi3T1o!t:$3T01021112D!&/y+3P!s+$T!&0?0!sg$!u&%L!sb>L!sb%!tg$!&1%AfF!&0l3KO2fB!#Fn-R!%5t&Of=Q2~O!%xI8PfOf=O!%r57O!%6O,OQ1h!&0K$!$^1/!sd3!$F%0PQ=!-HU0OO!$^-3=z!#s5-={Q20!%X:$QO1fC!#HN/UO!%qa~!%qaWRfOO2!w3&!v>%!&6|&213G!s+$!&0=%!s2$!&05S3J!sL$!-aJ$?Q=\!%<Y%tQ1Jf;O!$Q@,!vE$@Q1@Q=YQ1Of!&/~'!&%k$!&0'1!&&`&=O2Q1Of!/4?+RQ=]!#iC%!&/|1!sY'?!sY%!-PU$O2SB!&7K,IO!/E`$BA!%_>2!,i$%f!-H^0KfJf!-Di-AO2O1Q=X!wI40Q=X!&'E0!wL/MfJ!wL%MQ!&/&%!$JZ%U3Hc!#9+$Uf1!uB6>!uB%2!uu-!u?%H!u?%O2SBB!&'9'B@QBAf!&'9/B!&w,/BA!&'94!t9'@!t9%!-Gn+!s],!tD+J!tD%!&'I1N!vQ0LfK!&&H%!vQ%B!vQ%^!vQ5O2Q=T!#cX-!tY'B!tY%6!tY65!&,w+!sR%DO2SBCQ1Of8!$Gg$BD!$Ev&!uj&C!ux0D!ux5!sn$E!ui2Of!/5y$!ub2S!ub0QfPf:!ub-G!ub%a!ub8!x|%=d!sm&!&#k$!#fR1!tY$G!tY4<!tY-!&&<%Q1xfJf!'\j+JO2!%bN'@!&&W'6!s2$O2Q4HfM!'oh'1JfM!}I%!$m&$BO3!$Uu9!$'W%C!$&K&!$U}5\f[fE!$&k2_!$U}0!v<%S!v<$?u!v<>6}!sd&!$mW$!#nK+!$Sa7]f\fF!$Sa%Q@>fa!$S^'Gf1f[!#Wq&tQ1JfS!#4:-SBEO!%3v+BEO3SBFeQBF!#X~/T!#X~/BG!sY+LQBGO3SBHeQBH!'Ti/!#UT$O!#e2-P!#Pb'5!-9x>R!$j_@u!#UH0!'>x]5Q?JQ?sO!'>yp!#aO'?cQ=mQ?f!$b~/!'uo@;8O2SBIO3!sE'!s<%7O2SBJQ5!#K>$!'usS3Q=oO4f2!-2x,!,34,!,:Ic!'j_&;>!$fS-!$g]B!'o&D9tQ!'m||!,53'BK!&#r:5!'mt/!+Eb$!$hwU!&#61!|E$0Q=uO3Q=tQ9xQ=vQ25Q5OQ26!#9j'!|'/!s+2!$ha6!%~d%<!,>n$Q1JfuO1Q<YfifQfWfXfw!#g|&i3V!%,N$!#GR$3Vi3W!s7&!sH$3W!sN$Li3X!s=&!#JR$Xi3Y!s7&!&W?$Y!sN'Z!s=&!#L=$Zi3[!s7&!%-W$[!sN'\!s=&!%}M$\i3]!s7&!#Gx$]!sN%Q25Q8?Q26f!#jR$!$[Ig!t'%3\i3^!tB&!&[3$^!tp,3Zp!uL+3Xp!v$+3V!sm$!#V{/i3_!&#h$!sl%_!$[d373Q6[!$[d46!+8@$!$[d0!#rN$;MO2Q6_!$[l46_!#@|$!#9E&b!#9:%3!+~k$!#8}'78!sD'f[!#<;1!t5$?<!$]G$!$[f1!$\s%!#{1$AE!#{&'!#k=%22f7fYO2SBLO2SBMQ!$0E,!-%;,BM!$1H+!#LP$!sZ$NO3SBO!+Kf%22Q:5!ud&BNO2SBPO!%HI'!#uM&!tD+8fZO2SBQO2!$\v,!-#r,B!%>0$SBR!|c/22Q9~!sq/!,wQ$!#ub+!sg+!,uy&B!/%5+!s}$!,{n$!so%f0O2SBT!sb1fY!sW32HO2Q!sM,g06:`SBUfY!-}<$!#g0$!#eS$JfYO!&/m$2Q2Nf!+e?%g015kSBV!sF'1!y<,!sa/Z!sa$!#t9$!,0u&Q!s\%Z!s\'Q2N!,67&!#>'%[!#>'-!vl%!s|0\!s|$!,\V$f]!s|0]!s|+!vT%!s<%^!#Px$YQ2Nf_Q=U!#XT1!sG$!t@,g06;C!s]+O6i3`1BpB013`!s+$8!$GJB!vF%6<!+r<-9~!%Hw$BW!yV-2Q>Mf[O2SBX!#BB$[!xe+8g01]A!xC&!yn$!sV$BW!vl$!+V+$3!,i,$@g01^BSBZQ::f1O2QBZf\f1O2SB!#NZ%1=Q1?f0QBZQ22!|h$FQ5VO2f]!}s$!$+2+!sx'QBZQ1DQ::Q6vO2SB!su$Q!su0!sL&?Ff2!tA%]!&P_$!$eX+g01`af1fPO2g01aFSB]Q2N!s7%Q26fP!&X{%!s=%2f!/Y#$fQf!#3C&!t2'8Gf3!t2%^f3O2SB^O2!ts,8GQ7uO2!sI%^!#~_%2Nf3fR!xu&?!sk$Jf4O2SB_!u838Nf5O2SB`QBZf`!s2%a!t/$f0QBa!v<-2I!s\'_QBZf_!sw%b!u;%!tZ%JQ4hO2f4!y\%dQ8JfSf4!#FI/_!#FI0c!#En'SQBcO3SBdeSBeQBd!#FL/`!#FL0f!s\+XQBfO3SBgeSBhQBg!#xP2a!sW%!&GT+`QBiO3SBjeSBkQB!,fi&?L!sH+bQ?LO3SBleSBmQBl!$r,/!%?a-2\Q?ZQ5UO2SBn!#Fj%?ZO2Q=l!#vi'Q:N!%KH%!#v3/Bo!$0O&IO2SBpQ2OQ@4!sC'q!#xQ/>r!#vQ3Br!#H//!%]|+!#vQ%Bs!#xY2r!#6;%tQAs!#xY+<!$ui1SB!-53%flO2SBvQ2OQ?r!sB'!,g10o!td5!,g10:!%6j1SByQ2_Q8fQ@tfpO3SBz!$/32@xQ2dQ9r!$/3$SB{!#4W$O2SB!,g;3@{!sR$V!$/_/B}Q2NfFfe!%d50ARQ2dQ?m!s~'~Q2k!+Jz&C0!#y<+{Q!#y<-{!#y<&<{!#y2,C1Q2G!sB$!$gS$C2Q25Q<|Q2NQ<!sY'SC3!$MA%|!t4&4eSC5QC4Q2kQ:m!'GJ$C6!$gH+9SQ1xO3SC7!$gK':!$i<&:!%ON$p!$Mo$C8O!+Je$!s6%!ti/9Q2G!sN,:Q?!/B-+!sX$t!+QZ$C!$O=%C;!+R1%!sf'<Q:_!sL,=Q2NQ:[!$g+-:]!sn$vQ:]O2SC>O2Q26QC>!$fs0C?Q:b!sL,@!uF']!uY&A!#8P&nQ:!$N3%CB!$fh-CCQ:e!sB,DQ!+Qh'1DQ;IQ:dO2SCEQ;I!sY,F!$fZ%!sE+GeSCHQCG!$_2'<cQ2}Q!'AL&!$_232QfK!#{i/CIQ<ffL!%OX$CJQ<g!$_J+XQ?qQAYf<!s`&V!s`1K!#}\1p!'EJ&!#}O%CLfW!s~&M!sN%!sH&Q!$R8,p!+M4&!uY'!,\@:!,\'d3<!#Mv,C!+mS+CO!#MSH!tg&2!+L<%!#;/$!{n$P!#Lt4!#zu$Bfbf^O!%#x%i3!-Qd%4!#K2$ai3!-Qd%4!#K2$!#z{%i3!-Qd%4!#f?$c!#Ig,!#lO$!#J#$Y!s8-!#JE$[!s8-\!s+$!#L,'NfRfq!$cP~!$cP/!#LH&!s+$!#L=K!u`&!u}$3!#|X$!#LO/!s+$_!$cb$d3HltpB013df0O1Q26fRf3!&BV%?QBbQ7fg06<Of_f4!yf7!&1:D!,#U,7O!+~gF9\!,oP1f0f`fEO!$$g%!#<t%;]!#<t'_Q;]O3SCQeSCRQCQQA9QA:!%Ty5!{yx@8!#Vq/!{v\6Q1tf!$<p,!|'$!{z9f:Q1JfeO1f6!{|'!~k$JfdO1f9!z^'!z4+!#o]&!/Av%hO4O4!#C`%7fQBb!$Z>%!s4$!#Cz19Cf!'@8%!#Dv+9CQ6FO2f6O2SC!+fQ-!#G=&!sm-f0Q1@QCSQ7f!sM?Q7f!%,g,!#Dm$7f!#F;/NQ4jO2f5O2SCT!sC$g01bkSCUQCTO1O6!sR$`!s]%CUQB`!s;$Ba!#wG+i3e3Hg!#|[$ef0O!-,P+10211000!s'$!|/$T!#Iz%B\f\!wS%g01h]SCV!s9$f1O3O6!sJ&::!sJ'QCV!s4$!sE%i3f2Hi!t=$f!uQ$BO3f8f!/E|+BYQBQ!+x3'22f9f[O2SC!#Li,1DQ22f!t/$SCX!-SS1g018VSCYQCWQ2H!y`'!#=]&2!/Vc$!#JX%7bQ3GO2SC!,ru%QB]Q3GQ7RO2!sV,!u;$!#9<+[QCZ!sC,3f2!sC,g03J!/'v&!/Wk7!x:%!s+$E!th&C!#]l$!'jB$Ef0f:f\!#Ih/\!#Ih/C\!~A+PQC\O3SC]eQC]!#Ie/!&P|-1SC^!sY+UQC^O3SC_eQC!+3;3^!sT%!+if'f]QC`O3SCaeQCaQ!#3M$!#F]$XO!#i[,Y!#<e'7DO!#i[<[!#i[?5U!#Fl0Q?}Q?~Q@0Q@2Q2\Q;j!,CX$!sT%;jO2Q@!#o9'DQ?V!tK$!tM3MQ1IQ9L!t|-Q=w!t}+!&G}%!t}8Q:I!t~@:J!t~2!#JO1!$m;$!v@&oO!/$\0q!$D-5!vx&i!tz%9T!v`6l!$SF:=!tX1_Q:XQ:Vfm!$S24@!'aU,AMO2SCb!#IK%C!-UH%O!$S%3@pQ2dQ8b!#JH-QB]Q:HQA@!#JG&B{Q2k!$Fp%!#J/+x!#J//x!#J/&A!,@21x!$RY-APQ2NQA!,@&1!'R{%CdeQCdQ2kQAS!%-_$9!%qT&<[!t;&9jQ2nQ<[!%,z$Ce!#Ie$!s6&!tG0!s;'Q9k!#I_0kQ9QO2SC!,5i%Cf!s6$!ww'Q:_!sI'Q2NQ9Q!#IY-9S!sh$!#Ki&g!xs%CgQ!+lW3!sI%QC!$dX$YQC8Q!+k{1!#KP$Q:Z!sH';Q:t!u6,!%sn$!#K5&heQCh!#H{'B0Q2}!$A3'!#H{3CIQB3QCJ!$A3'!%qi/w!#H7&Q?qQ<z!|=&:y!u5'!#I,$!#Ht-A!$ry+!#H`-!&v9+!#H`'BO2SCi!{b+!+Yv+!,}}76Q!#qoN!#p+9!#oW<3O6SCj!#@/+g02NFSCk!t+9!sj94O6QBKO7!#@hG`!s+$q!um,25Q7Rf1O2SClQB]f3Q3G!#3`/!#@o$!+YT%f0Q9iQ2Np+01KQ2H!$Xp$Kp+01I!&I+-!#Fa$3!$Ei,!#IagB]!%MT$Q1x!%8u$!#Ij~!#Ij~!#Ij-!#D[$!#7~&CWO2g06=8QCX!}i$g06=XSC!#5$%!s<&3SCnQ2lQCnO1O2Q!sD+22f;f]O!%;}$SCo!sJ$o!/]v/2f<f^O2SCp!#3b%p!+Zd%!#nz'Cp!se&q!#l'&x!y@+Q2Nf!,6^$O2SCr!#73&eQBdQ!#`O$!#_|$!#_`@BnQBoQBpQBqQBrQ!#^,1BtQBuQBvQBwQBxQByQBzQ!#\/'B}!#6%,xO2Q2VO2SC!%x|%B~QC0QC1QC2QC3Q!#ZQ$C6QC9QC:QC<QC=QC?QC@QCCQCDQCFQ!#VcOCIQ<fQ!#VK>CKQCLQCMQCN!,g-C!#|<\!,Ni'Q3@!,gJ=Cs!,gJ&!zC,!}LtCs!}=~!}=~!}=0Q22f=f_O2SCt!'N-$g2HzpB013g!#T4$lQCqO1g06>8f=f_!{[~!{[85~!{H~!{H[!#<&9!#W#D!,K:<!#;U-!#WCE!#:t$SCu!tY&Cl!#WO1!#:]$SCv!#pf$kQCiO2fkfeO!%^L,!|$z!#:H$[!#:F~!#:F~!#:F/!{V~!{V8AQ!#7x~!#7xZCuQ!y`&p+01N!#A9'!s5$L!yi~!yi':}!#cn~!#cn~!#cn/!|%$JQCtO1g02D:SCwQ1Jf=O1!#y[%!#Xp$UQ22f>f`O2SCx!#W</`!#W<0!&-0+TQCyO3SCzeQCz!#W</a!#W<0!&-:+YQC{O3SC|eQC|!#W<2b!sT%!&Nq+aQC}O3SC~eQC!&Nn&@!0,c+cQ@YO3SD0eQD0g02MBSD!uK$B!uR%dO1!#~t%!,<g$!s?2!#Ba%w!s?3SD2!s9&!$Iw&!v`$fdO!t''!sc+!sP%d!sP%O2!ss&C!sO%e!sO%Y!,a8/!#UQ$\!#UQ$>m!#MI%8!#YD>_!#WD?;bO2SD3!#Um0\Q:Q!s{$!#OM&QO2QD3!#RU,VQ9>!#Y;9>!+;b-!%-6%!tt$C!%,w?!/Zi:8c!tj1!#Y30u!#VE$A7!#Y+/w!#Y+<o!tk-!%,t$!#Qh$f!v`>r!v`@!%-G/!#YL%9!%,B0@f|O2O2SD4fs!#Y`-B~!#He$O!#Y@&A!&c>&22fR!,O7$!#6Z$<]!$n}%!$ud'rO3!$o/'eQA~Q2k!#xW&Q2lQCA!#z|+!#YR&:`QCB!#zq%!#x@$!#X20!s;&QA!,,%+QCE!#KC%EQ:d!#X#0!#xN%Q2N!,K1%!#zZ'fQ!,Cp1Kp+01!#KQ$D5!,K'$D6!yu%D6!#X>3!sI&!u5'fQ1!,Eo;L!#R/$!t#$7!wQ$!#Xh1!s<+!sd$9]Q1!,Ee;Mp+01!'x?$D8QA0O2QD8!#Y:1!s?&SD9eQD9f!%bk3!#WV%1!03u,!#Wq%!#X+2!z_-!#;6<!#zz0QA\O!#zx'QCJ!sB&A\!t+1!$z#%Up+01TO!#hC,!#Z^4!+?j%!#Z^%!t}+@!sw+A!{C+!#Zh4<!ub,!#Zh-G!ub5H!xN-!#E[W9[!$KuB!,jf,9Z!$JhDQ1!$@h+1!,u\-!$E#$Q!-XV$!~p/!#Ez$f0Q22fnp!,3I$fafd!#?0&i3h!#{w%!$F8$h!#<G,L!#<Y,c!s8-!#<}$X!s8-!#=C$Z!s8-!#=g$\!s8%!~|,^p!+H}&!#?L~!#?L-!#?Fc3hi3i3z!ta&ii3j3H!s3&!$l=$!#?f6!$C12QCxO1SD:O2QCx!#4I%x!$B9+D:O!$Ci8Q22f?faO2SD;O1SD<O2QD!$0l%D;!sg-<!#@`%!#Y~-@fbO2SD=!sU&=!#Y~+!t02AfcO2SD>O1O2QD!-r'%22fBfdO2SD?!$D2-QD?!$D3&g00N\!s?,22fCfeO2O1O1SD@Q1NQ8!&wx&9!$<@+eQ9fO3SDAeQDAQ!#@I$!00<$ff!#@I3!s?0!#@I-!s?/SDB!s9&!#@I0fO!t''!#@I+B!s\'!#@I-E!sO%g!#@I&2\!%^+&A@Q2^Q@h!#<S/!%k83!+HQ8!$Zv1BI!s/'J!$Zi&~!$Zr/4{Q4|!tQ$!$Zt$O3SDC!$Z{&!ss+DC!$[41!$[6?57!/f|/2Q56!,Q|,=nf3!'\4-!#S[Y!,IyF<!#\='!sS?;<!/fK+17!'\_'!$\%D!#iH:!u#V;@!$4\/!$51AHQ3fQ!,Jt'O7!']6;K!soG!'\[+!ujF!$6rB5;Q!/ex'!sr`=r!,|w/!&HjH!$/H$!s[+!+RN~Q!#gc$=t!$K^$5O2!#3L,f5!$L_'Y!sC$!#3%$f7Q4!,w,$26!,K@%26!%+K$!$w;,NO2SDDQDD!#<A1!#<M1!s+$!+R}HJfm!#3s$K!t0%C!s2&Q<Sf5!sE,Q22fKfmO2SDEO1SDFf2f6f=fP!+Rp&!t|%!sP&J!+c,$!#Qf,DG!u3$!$215i3k!0_<$!$`'$ki3l2z!$_~$l!s+$!%$8$hO!#9~,D@O2!,K9%MQ!$VF&Q22fDff!tG1O!%T\-!sL'Efg!sL5!#D#-!sO'F!%V{$!$WD0!#6y/!#N:-!s]+G!%Gn$!uu/H!#Lj?!uL&H!t,0!#Ne1f1!,dV'4!,cg-!tD+Ifk!uL@DG!#Dm1!#8`4!#8W,!$l7@!$B_bEQ5;Q3>!~kJCO!#F5M!-1S\3<!ta,O7SDI!#3$L!~S'6!0f:%QCPQ7b!~c-!#@y%!}gAf0!z?,DF!x70DEf7f8fAO!/n:$!%+$$!0V5$!0VG$!0VS5i3m3Hp!+5h$!+E+$!$]gIi3n3Hl!}4%ni3o3Hn!#m/$of0O1i3p1s!%/0$3p00!%3?$A1112!~i$3pi3q3Hln!s3$qO3QBX!#mv$r3LO!#FX$ri3s3Hkj!s3$s!$cr$!vU%Y!s0$!#^7/Y!|X1!%a>+MQDJO3SDKeQDK!#^7/Z!#^7/D!$X9+RQDLO3SDMeQDM!#^72[!sT%N!sT+ZQDNO3SDOeQD!&Bu&5!,BU+\Q5TO3SDPeQDP!#Xf%U!#3w$?J!}1&8t!#37<fX!~s@8!&MZ2!t0%S!t0%6!%Pn&6F!t0>V!t0@6IO2SDQ!t31\!$AP&!sK&9CO2QD!#SG'DQ9G!uL$!tD3MQ1IQ7!$7`/7d!#41';k!#67=9!-0F@9!-0F@!-N0&A>!#]S/n!#]S<f!ts%8`!vP6i!tY:;s!tQ1_Q:PQ:Nfj!#\w':!%c35!&<S'xfu!#77$dQ>sf!'?u1?d!#q_$!$#}+YQCcQ2k!+cx%!$7E+u!$7E/u!$6p&1D!s2&SDR!$7O0u!%c&4D!'>@%DR!$7W0!%h3$SDSeQDSQ2kQ@{Q<8O!,~S,<!$5F$!#^P'D4!#^P&EQ2nQD4!&AZ%Q1D!s3,!#^X-!s;&Q:F!$$a,DQAR!&@|$D!0n3%DT!s6$!#:K':_!sI'Q!&B7%!&BE,_!sh$!$9R$SD!}6$6QDU!#^L3!$9u'!&A:&Ce!#]z1!$9R&!#]z%j!#]z-CfQ:k!#][1!$9k&DVeQDV!#][4:s!#Zw'2}Q<U!{q&!$7S%!#]GN!#\x$K!#_?%SDWO!#]V5D!#gI+!s\/L!sa$O!#]V9=!sm'?qQAN!tp'!$dT'!#]D':|QCMQ;!#\fYDI!#=5'DI!#\BFCrQ3H!}#-Z!$Y9$Hp!&Cb$pB!#zf~!$}x$=8Q2Nfw!}K&!$66~!$66~!$66/!$Np+R!${2%BSO2O3SDXeQDXeQBPg01K8SDYfY!/dp,BMO2QDYQBL!s;/OO2g03[lQ:4QBN!/do/AC!&,h$!$~P&e!$~P%6!-er$O!&'6'a!sD'f^O1O!+V%+3!vX$!&?Ec[fZfD!&?E/@<f^!'X_/!%M_%!%Lv30!%MZ2i3t4Hj!x_&ti3u3H!%&;%!%Z`$Ri3v3Hk!sF%!1+`$!%H$$u!s+$v!uAA3U!sL$8!s+$U!sRH!%uI$?QBB!%HT$@<fLQ!+EK-!uQ%U!%Ny/!uM,!y2$29i3w2!u>&w!sV$J!%OQ83J!sV'x2!+,m%x!w>$X!%P%9X!sV'y3Hu!}\%yi3z3Hbk!s3$zi3{3H!03i$3{i3|1!#D=$!|r%i!t&$Si3}3Ha!+cY$}!%Kb@!x{%2:f0O1g0000SDZQ@<f7Q1{f4g02c=f0!v4'2;!sM%2?bSD[Q1<Q1<Q@<f;Q1{f8g03SB!1-[&!sW&V!s+$!1-;$<!sB'Q!sb8TW!sbGg02FLSD\!sg6Ul!tKI!sb7WA!sbH1?QDZQDZ!se&=Q1{f:g03XVf3!sK&4!sg&!$XL$;!s+$@!s+$?!sJ,!so&1YQ!w4%!so+Yk!so4!si%B!s+$:!so3!y\$A01!1ZL$D1!1ZL,E129!s1D!1ZL>!#47+5g06>[!tD%!#Yo$!%Ns&!#Z4%>f5f!#47&i3~3HknpB013~!v%-Ei402!s>%40i414base!s4$!%[U$;i424segs!s:$2o").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#-{vp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g00;fS10g01i@O1g01j?g01@<S11g00_^S12g004DS13Q!s%1g004iS14O1O1S15O1S16O1!s4%7O1S18O1S19g01kSQ11Q12Q!sG'pB1000Q!tE$l5!tE$mmS1:Q1:g01oBf5f4f3f2O4!s8$00OS1;Q1;g00MaS1<g007ZS1=g00:<S1>f1O2S1?g00F>S1@f1g00iMS1AO2O2S1Bg00DYS1C!si%d2S1DQ18g023WS1Ef9f6O2O2g00fWS1FQ!sD$Q!s?$3O2O2f2O2O3S1Gg00b0S1HQ19g02dRS1Ig03[@S1JQ1Ef:f4O2!s/$g02`WS1KQ1Ff3g00N<S1Lf2Q!t`%O1S1M!sy%NQ19Q1CQ19f0Q1IQ!so%;f8O2S1O!s2$Q1Kf3O1O2O3O3i201bpB0120g00lmS1PQ11f0O1Q11f1O1Q1<!sv$1f2O1f1f0O3!s6$;Q1D!vq$2!s/%!sv$S1Q!wQ'!sI'2f1!sI%2f0O2!sc&1f3O1!sA$3!sV%S1RQ1Q!sB&4O1!t$$!sB&g05fXf2!tJ%f0n20010!s#$12!s-%0i212b2!u=$1i222b1!s2$2i231n!s1$3Q!uO5RpB1121!s+$2!s+$3f0!wp$!vV,5O2S1Sg00d\S1T!sC$Ff4Q1Lf3!wC$S1UO2S1VO2S1WO3S1X!sd'OQ!sV$f3O2S1YO3S1ZQ1H!v4$!y$+SO2S1[!s4'WO2S1\O2!sJ$CQ1;f0!sA'!t_'<f9O2S1]!t&&4O2S1^O3O2O3i241z!ub$4!t64OO2S1_!s4'YO2S1`!t6-!sP-Ef<!z{%S1a!s:'!um'5Q1Lf4!um&bO2S1c!z<$2f0O3!tH1LQ1V!sO$!t21af0O2!t<-]O2S1d!s4'^!st$!sp2U!sh2!t&$c!{_&S1e!s<$d!yr%!ut4[!|O%!sg+eQ1Ff0Q1b!sT,g01AnS1fQ1S!{S&=Q1>Q1[O2Q1@Q1[g003IS1gg003fS1hQ13Q!#4S&iQ1hQ!#4K$jO2S1k!~U&2ES1l!vI$g006KS1mQ1iQ!sJ%n!s}$>Q1iO2S1o!t>'!sB$p!sB'kO2S1q!|&'r!s/'s!sT'!sb$tg00PeS1ug00QAS1v!t3%!|d%!{}%52Ha!u^$5S1wQ1tQ1u!si'!t1$x!t$'y!{f$5S1zf1g009=S1{g012>S1|g05<^!tE'O2Q1oeS1}O1S1~Q1rg00:ZS20g00;:S2!|h$0Q21O1g00<FS22Q1;!s3%dS23!s3'=BS24g00=fS25!s;'>QS26g00?0S27Q27g00?PS28g00@0S29!#6n$@[S2:!x>$>O2S2;g00A>S2<g00_;Q1;Q!sD&iO2S2=Q18O3S2>O4g00AeS2?O7g00BEQ!tF&Q28O2S2@g00Bgf0f2Q1{g00CYS2Ag00D9S2BO2Q1CQ!s6$E3f0f2O2Q2BO3dg00E_!tZ%f1O3O4S2Ci264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q1qf0i297__arith!s<$9i2:6__sat3!s6$:i2;!s6%2!s6$;!s<%!yF'AO2S2DeS2EO3!{'-b!{'&b!|>&!|%+f6Q1Lf5!s_&FO2S2G!~m9>f8!|x$2H!}r+FQ2Hf7O2Q1Lf6!si&IO2S2J!}96!sq-=f7!sq%Kf6O2Q!tE%L!tE+f0Q!sh/{!x8$L!tB%2KQ2GO2g06@0Q2Kf6Q2FO3O6Q1LQ2G!tR$g018VS2M!s6%g03>cS2N!v$&2G!v$%!sR&!tB$;!vG-Ff1f0!}s%1aFS2O!s?%!#:}$?O2S2P!#:w%2OQ1?!sD&0O2S2QO2!sl,2f1O2O2!|d&2RQ2P!sC,3f2!sC,g03Jk!tD%!#:r8!#='$i2<1!}x%<!u'&2!#:U$0!s+$<f0f7Q2IQ1nQ1sQ1wQ1zg00P4S2Sf8!ub&!tz$!{J$T!t['!wz$U!s4'Lf:!s9&VO2S2W!tp%!tv'0QeS2Xf9!w+&0RFS2Y!y@'AQ1>O3O1S2Z!x4&:g00R_S2[g005NS2\!#5\$2lS2]!t6&O2Q2VO!#=w'Q1l!s?$!xb$|g012dO2S2^Q!{8$_!{8%2W!x-$!#9L$!tV$ToS2`g00UKS2af;!u8&beQ2bf0Q1uQ1tf6f0f1O!#>X$<S2cQ1tQ1x!vY%S2df7Q1}O1S2eQ1rp-0p-0!w%$!#4n$!#4v,JPS2fQ1;f1O2S2gQ!#4v+JnS2h!#3Q+6Q27!s%$8g00XHS2i!sB7Q24!s=99!tM$;g00KRS2jg00L9S2k!w1$4O2S2lO4Q2?O7S2mg00XlS2n!sp7f3O6S2oO7S2pg00L\S2qQ27O1g02NF!tJ9mQ!sr:4O6S2rO7O8Q2@Q2C!#5-$!#4z$!#4q$i2=4__x!#BT$=i2>4__p!s4%>i2?4__p!wJ%?!w',1<Q2Q!vn%s!|d%f3!|''!wg$=!s+$>!s+$?f0!zk,@!xY&t!~2$fA!s5$fAf?O4!#6:&@!#6&$5!s6$@i2A!s6%!sF%Ai2B2z!#6f$BQ!~J+=O2S2!#;e'Lf<!t5&vO2O2ei2C2H1!sZ$Ci2D2H0!s2$Di2E1H!s1$E!#79$!t1%!tG%O!#7c$Eg03cMQ2Gf6!#4I$KPf6Q2F!}l/Q2Sf7!t@&w!t`&7O2S2xQ!}_/!}<%S2yO2S2z!}_/S2{Q2X!~S&S2|Q!}H+9Q2[Q!}>$Q2]!sh&O2Q2y!}9,S2}Q1l!sB$Q2_O3S2~!wg$z!}'$y!sY&S30Q2`Q2a!#36&31eS32Q31!}#%2cQ2dQ!|['!|X6Q!|I,Q!|D9Q2pQ!zi&Q2m!z0=!z$%!yx%S33!t='sQ1?!yY5S34f0Q1@!yP&f@f>!w`&9!wn%!wz-B!wB&<O2S35e!x_%!xY%!xT;!x51wQ2{Q2|Q2}Q2~Q30Q!v?9Q33Q!te&Q1Lf?!vo&!#<>%37Q36f:!ttCQ1L!#5O&38O2S39!u#HO4!u%X!}o'!#5w6V^S3:!sA$fQ1;f!yC$;f1Q!#D+%O4S3<!xiD!#6&9r!#6,AlQ2<Q!#5{%!#Hj%2S3=!#6$&3>O7!yj+3>!yjCi2F4__x!#4^$F!yx%!up,1<f2Q1@!#9M$!#4-$1f2!#4f5F!z9%!#4f&f@O2S3?Q1A!z<$4!xF=@!#4#%!x8I5O4O3O6i2G2H!#DH$Gi2H2Hx!s2$HQ1_f1O6Q1`g01K8S3@f3O!s7$\Q3@Q1V!s3%!#C$$ZO2g03[lS3AQ1OQ1YO2!sC,XO2Q3AQ1SQ1WO2O6!u9&EQ1CQ19Q1N!#Q[+:!#DK$Ef:Q1Kf2!#Vi$S3BO3e!#Ws%6@TS3Cf8f4Q1MO3O2S3Dg06AhS3Ef;f:f9!sB&f5O7O6!#L0$i2I3HM!#9L$Ii2J1k!s1$Ji2K2!s=&Ki2L1x!s1$LQ1:!wz'BQ1G!tv&3DQ3B!#5L&!w{-J!s+$K!s+$!sa%!sd/!#Ws%!#FF%;f4!xj%!#FZ,;!#Zx-!v2'Ef<Q3Cf:!u]+!#Tw-5!vB%<!vB-!tfE!s~'8!tq%f1Q3Cf7f2f5O3S3FQ3Fg02?bS3GQ1:f2Q3Cf9f4f7O3S3HQ!s%;!sr%0!s-&8Q3Cf;f3Q1K!uY$Lf1!#3i%IQ1Lf0!s3&JO2O1S3KO3!sV%6f9O3S3LQ3Cf=f8f;O3S3MQ!s%,Cf>f9f<O3S3NQ3Ni2M3op0i2N2a0i2O2sxi2P2loi2Q1ei2R1in01!#G5$81012J101233012M12N122!s1D4012O12P12312Q!s4&J12R12!u'$:f5f8O3S3OQ3Cf<f7f:O3S3PQ!s%,MQ3Mi2S2b0i2T2m1!ta$S!ta'T!tapi2U2op!t0$U000:0!s#51Q3Hg02FLS3Q!xP%!xv'!x~+L!s%$!xn'M!s%3!xZ1<Q2AQ1:g02<[S3RQ2FQ1gQ1iQ1LQ3IQ1j!#>5$SO2S3TQ3Cf?!y-'g00i0S3UQ1AQ3SO2Q!y#'V!y#%?f:f=O3S3Wn!#LI&!x9$Q3WQ3CfAf<f?O3S3XQ!s%,CfBf=f@O3S3YQ3Yi2V3op1i2W2a1i2X2i0!y$-1!y$/V12W121!s1D!wE;X!y$$NQ3Cf@f;f>O3S3ZQ!s%,XQ3X!tJ$2!tJ'R!tJl!zL%!wf&!t3$M!xl4!v`&!x8-NQ3N!zK14!t`%1!z&$L!z5,W!s1<!t`AOQ!{p6Y1m!tD$N!u~'Y!{i/W!tDe!#4N5!{x+8!u~'!s#'!sF$OQ3O!sI$<!v$5U!v$$S30!s1$N12S!s<&N!s<1!tb?!#7]-8!#iD$Ef8f4!#j_&Z5MERGEpB112Zf3Q1;!#93><Q1Kf4O1!#983<!#98+S3[!#9;-=!#6_$!#;r+\!t_,=Q1Kf5O!td&=!#9C'S3]!#9FE3E!#<Z%7Q1Kf1O1f5f4O7pB012Z!s+$4f0O1g0000S3^!uN@g02c=S3_!uS+!u;-!u$13_!u$&!trS3_!tr8Rf0O1!#5I$!#=PA@g03SBS3`f6!sl$3S3a!wO4@!wO/b!wO/A!#5/$!wO,c!uM,AQ3`f7f6!#<x$d!wV%A!wV-e!ubGG!u4?BQ3`f4f7f6O3S3f!u/4B!u//g!u//C!#6q$!u/,h!u/,CQ3`f5f8!#>c$i!u/%C!u/-j!#@#N?!#9q%1Q3Cf=Q3`f1f4f3O3S3k!#>Q$lQ!s%;!#:1$3!#:9'!w3$6Q!#?I&?Q3`f3!w$'mf=!s=%AQ3i!#9A$nQ!s%,C!vL%6f9!#=x$o!#9M$pQ3p!#?<~Q3Cf>Q3`f2!yv'qf<!tv%@Q3f!#9O$rQ!s%,nQ3n!#7m,1!#?:r!#?4@!#51-?Q3k!xk%?f;O2S3s!xf&!#5+%!zV=AQ3`g02g^S3t!we'u!z\4A!z\/v!z\/B!#<e$!z\,w!td,BQ3`Q3t!{['x!tp%B!z]-y!#3JH?f>f=f<!su&3f2O3S3zf:f9!#3R&!uYFkjS3{!uY'|!#5<$!uA,!u-5{!u-'}O2Q!txW{!tx'~!txQ307S40!tx&41!txD40!tx&42!txY40!tx&43!txR5FS44!tx'5!txE!#5W&46!txZ4!tx'7!txR7NS48!tx'9!txE8!tx':!txZ8!tx';!txR<5S4<!tx'=!txE<!tx'>!txZ<!tx'?!txR?cS4@!tx'A!txE@!tx'B!txZ@!tx%!tuQ1MgS4C!tu'D!tuEC!tu'E!tuZC!vo'F!voRHdS4G!tx'H!txEG!tx'I!txZG!tx'J!txOQ1J!ts'K!tsD1J!ts'L!tsK!#D6@C!s|&8f4O3S4M!#:K3C!#:K,4N!#:K-D!#Q]$!#:K'4O!t{,D!s}&9!uO%P!#:K$D!#:K+4Q!#B&N@!#A@%!#U3&=!#;n$7!#AH'@!v;+3O3f>!s;%BQ4Pf@O3S4RQ!s%+3C!uj+:f6O3fAO3S4SQ4S!#AD~!#C<&!x[%2O3!#C:+4Mf?O3S4TQ!s%,RQ4R!#AB~!#@|-!vY'5f1!#`#$Ef@f<O2S4U!#A,,!#~g$!y^=!x_+!#O;&3!y`4D!y`/V!y`/E!w\$!y`-W!tm,E!ws'!#OE&3S4X!tu%E!ye-Y!{pJ!#BH+!y`%0!wK$f8!#`q&U!#Z\%!#Gx'!|+%!$>$&3S4Zf!sC&CQ4Xf3O3S4[Q!s%+3C!v%+;Q1Kf6O1O3!|j%\Q4\!yz~!xC0!#33'!vA'!xH&B!$8,$O3f=Q1;f2f8Q1Uf0Q1lf3Q1AQ!$/\$!$;:1EfCf8O2S4]O2S4^Q!$;8/f0!xS29O!xO$_Q1bO2S4`O!$9}?4_f0O2Q!sM/{!sA'^Q1UO2S4aO2Q1`Q!#kx+!t;%!ub$4]Q1Y!uT$3A!s3&2O6!#5<44Z!zN$4aO3eO5!t9$J!#S3$^Q3EfDfCfBfAQ4ZQ3_f0O1f>!#7f%3!#SY03EfHfGfF!zV+<Q1Kf7!y1%b!#L^$1f0O3S4cfB!sj&!$Az%!s+$U!sG'!sz84bg03TWS4d!sn,e!snCQ!sn:UlS4f!sn,g!sn[WAS4h!sn,i!snB2A!vs$^!sq&JfIfHfG!vM&>Q1Kf9!vM%jg03XVS4kf3!sc&4S4lfD!t+&!$1n$!y,%P!s+$O!sO,!t4&1;!x/&!t4'!s{$YkS4m!s{/n!s{+!su%R!s+$J!s{3!}T$Q01!#6q$4!}T+U12<120!s1D!}T?!t:$!#ZD$T!z7'!#6NG!#\6%!#6N$!#66,!#5{8!#\@%3O2Q!#5jG3EfBfAf@!#:<+!#\J%O3f=f<!#@S&!vZ%!#\LKH!ss&=Q3a!#8X5H!#8X-o!#8X-IQ3CfG!#8X,p!u[,I!yY+3d!#4~&I!#8Q,q!ueIFf!~M$!vP,`!xo%O3S4rO3fAf@!ul'i2[2m!{E%[!x$%!{Q2!v&Q4d!#_S'4s!x?'!uu,!ub94d!#_2'4t!xF%!u_Z4d!u_,u!u_1!uY?Q!uYPf!uY,v!uYLf!uY,w!uYaf!uY,x!uY{h!uY,y!uYLh!uY,z!uYah!uY,{!uYL!#7:-!u\>J!t5&?Q4k!u#%f4O4S4|!}{6J!}{/}!}{/KQ3CfI!}{-~!v1,K!t0&@Q4kf8!v3&4S50!~0'K!~0,51!vAI!#=#24k!$]:$f1O4S52O3fC!#:Q'!vC%Y!s+$!#9QF!vKIm!vK-53!y''!v3,!ux:m!ux/4!ux$!uj\m!uj/5!uj6!#;@O1!#s<+<120!s1D41!#;@/1!#;@-f0O!#>g$Z!#tJ%10:01!s$5!sN,!wj-L!{/2!#oBGQ4s!#SP$!#nr+!#n_04tO2Q!#nFHE!#U7$f;Q4uf9f8!#8j+\2a!#8j$\!s+$W!tx3Q!txHv!txBw!txLQ!t8?BQ4f!#p@'56!tC%!#p$+!#om04f!#om'57O2Q!#o_SQ!#T[-4!s-+3Cf?!#7J$6f5!#Rb$S58Q58!$'++CfAQ57f?O3S59Q!s%2!sn%!$'8&@!$'8$Q!$&m$Cf3Q!$&P&!u8$!#cZ$!#U6$5:!$&Y15:Q3CfEQ4ff9f<f;O3fCO3S5;Q!s%+3CfFQ4ff:f=f<O3fDO3S5<Q5<!$&X~Q!#W]$f!#qe&f@O3S5=!#Pe$4ff8f;f:O3fBO3S5>Q!s%,;Q5;!$&u~!wK+!$&uA!wu,=Q5=!$&u~Q3C!#>z$!#sg%!#sd+56f>O3S5?Q!s%,!u1+!$'5{C!#A5$!#x3&5@f;O3S5AQ!s%4!$'L<!#Tq-?Q5@O2Q!#t'N4fg03g^S5B!|o%O!#b,?4fQ5B!~p%!#b&j!sy%!$;l$5C!#;L$!#aj+!#aW0!sR%!$9,$5DO2Q!#aI`5!xj%!s|%3f6!#a=$S5EQ5E!#3e-BQ5D!|d%FQ!s%2!#3e0A!#3e/D!#3e,!u2'7!}A,G!#3f2G!#3F&Q5B!$=B$!#3G$HQ!s%+3CfG!sG&:f=O3fEO3S5IQ5I!#3h~!#5v&Q!y;$!#5w'J!#5f&Q5B!$?Y$!#5g$KQ!s%,HQ5H!#3j~!wP+!#3jB!wz+JQ5J!#3j~Q!#:P%Q5B!$DH$!#f5+5C!#:C$LQ!s%,!u2+!#3ky!#f50!te%1f!#Dg$!#f+/!$69B!{$&!#f&%f8O!#V\A!sT+5O1f9O!#V\K!#36@F!s~,6O!u>$S5!#n?4F!$J-8!|o$E!$J-5G!s|,7O1f5O3S5N!#Jz$GQ!$J@VC!#3p'!#=3%!vX-2!#=9&OQ5O!#3m-DQ5M!~y%PQ!s%2!#3m0C!#3m&RQ1L!$h7&!$D5$CfF!#3|,!vL-8O1f6!#3X&Q!#4%2QQ3CfH!sT,:!xP%fFO3S5RQ!s%+3CfI!sL,;!xH%fGO3S5SQ5S!#43~!#3s$5N!#3j$T!#5a,!#aU%f7!#5f&UQ!s%,RQ5R!#4/~!wj+!#4/B!x<+TQ5T!#4/~!{?/C!v@,3O1!#qd+Cf?!{7+12Zf5!~[B!|/1Q!#qf;G!#U7,5!#qf/H!zZ%!#U7'5!#33,H!ze0!#3:%!ty'H!#U3,X!#N<H!#kb%!},0Q!$BA$O3f@f?!#RC/4!#e1E!uv2!#e6/!u^-!uK>!#e;,!u=`!#e@'!u=3!#e@LK!}x0!#eE8K!x7/Y!x7/LQ3CfJ!x7-Z!uj,L!t$,<O1!#eJ,L!x3-[!utG!$Bi?M!t5,=O1Q3fO3S5\!u:4M!u:/]!u:/NQ3CfL!u:-^!u:,N!t',>O1Q3iO3S5_!u=%N!u=-`!#8^NJ!$Bw-!#6f0Q3kO3S5a!#6j$bQ!s%2!#8@$!$Bu&G!#8H+2v!#8A'Jf6!#8A'J!wI2mO3fHO3S5c!#8B2c!u{$Q5_fJO3S5dQ!s%+3C!w%/?O1Q3oO3fKO3S5eQ5e!#85~!#9Y4Q3q!#9Z$Q3CfKQ5\fIO3S5fQ!s%,dQ5d!#83~!wU+!#83@!#6x-JQ5a!yK%JfF!#6j/!#NO?!|P3u!}R6L!{>/!$K0/M!vA$!{>-!#ZA,!|C3x!}R'M!{;-i!#4HH!#v8'!sx'9O1Q3zO3fE!#v4'Z!u]O!#gS&!uE-!u2?}!#6F$!t|`~!t|\41!t|P42!t|e43!t|]5!t|Q6!t|f7!t|]9!t|Q:!t|f;!t|]=!t|Q>!t|f?!t|]A!t|QB!t|M!#?W@!#<A2`Q4@!$><$O3S5j!#573N!#N}8OQ3CfM!#N}5O!t-,?!t-+9f5!t-%!$S^%OQ!#O/VK!#<g%!#[y&H!#N9/=!$qD$5l!#<y'Kf7!#<y'K!vn1!$Gg&3O3O3!#:b$m!#=&2m!#<j$5k!#<[$nQ!s%+3C!ve/@!sv+:f6!sv$LO3S5oQ5o!#=3~!#?G6!tT$6f!$80$H!up%LQ5j!#?<$pQ!s%,nQ5n!#=<~!y%/!#Fb2!tt$!$?U$!#;=%KfG!#=,/!$?TB!y{9Q!#Ly'!#=>4O!#=>-q!{0/P!x=$!#=>,r!u0,P!xT8Q!#M''3S5s!u8%P!{8+S5t!}[J!#>h+!{6%0!{60!%?B%5u!$t6+1U!%LL$5vO2S5wO2S5x!xQ$!$@N'!$t4$5wO!$t4&O3S5y!xu%!~V7Q!$@f&O3S5zf!sU${!{o3{!{W%5s!#j7$|Q!s%+3C!wQ/A!s~+!$A1+!$A3%5}Q5}!{t~!z-0M!~J8!wg'!z3+M!$AB'HQ1;Q5vQ1;Q3RQ36!w8%!%FE$!wZ${Q2A!%I'$CQ2AQ3RQ2t!sK&1!ym$!$'&%!sE+1LfB!x-&~!sO&3!sO+!xg+S!x_%!#KP$Qf=!x30!s\%4O2S60!%IZ%O!$EP%Q!uW,C!uW+=Q!#R<$!x:$6!#Th+!x<1!vF/SQ6!$p<%S!sT'!$r#%]2Hm!zg$]f1!uK0!%>`$S62!tm&2O2O2S63Q2BO3!}e'<!sY+f1!vT$!sC%C!$EH$!%]@+64!s;&1!v5'!s[%!%^#$2BO3S65!sR%Q65!sR&!%]e/2Qb!t1%f1!%Io;!$+Z%!tk&64!uN$Y!s+$3f0Q1LfC!uK&6Q60f1!ty'Q!s6$O3Q1lQ2yQ1jQ!%Vz%L!s5%!#3i$!%Vt'LQ2V!}T%67O2!%P\&!%#$'8!sB&8O!%59-000!%VI&v!t&'v!sP&9!%V|+!u8$5!%Vs0!t$$69!su0125Q2S!t;'Q39Q1p!tn,5l!t$&:!tP22Sf!%O3$S6;!%6b%GO2S6<!%Af/I!sI&=O2S6>!sg/S6?Q2S!#<o%Q2u!s],36O2S6@!t<1X!#51%!%B5+?!%B5/!%=W$O2!sd$!xZ'Q1l!s?$Q!%L4&6@Q37O2!%A|%!%FG%6AeQ6AQ2XfL!t12M!t10M!t1'1L!s2&S6B!t;1M!t;/!uD%6BO2S6CQ1@Q6B!sh'!tN%N!sk&DeQ6DQ2XQ1LfD!tQ%!wQ$!%OM+jQ1>O3S6EO1S6F!s<'LfE!sh&G!tw'jQ2]Q6G!z$+L!s3'S6H!ty0!s>%Q2^!z3'!sJ$IeS6J!u40HO2S6K!u4$H!s|'!u4$Q1LfF!tM&L!se&MeQ6Mf!%Oc&>!%Oc/6N!zI$=!{H06=!s`&O!zQ&12<f?!%O{$6!%Ti&6OO2S6Q!|+31LfJ!tN&R!th&!za'!%Fv4!%A=$!%A8+!%Of@Q2<!%][&!tl$S!%@Z%!%@H:Q6If0!%?9,A!%>h,BQ6Iei2^2H!sS%^i2_2H!se%_i2`2H!%M<$`i2a2H!%=l$ai2b2H!%ES$b!%?<$!s+$!%?t/i2c!%Ml$!tH%ci2d!s6%!%M<$d!s+$;!tX-A!xG-f5O2S6TQ1@f5!yC+mQ1if6!$SR%!#4?$!{m$6Q67O3S6UeS6VQ6U!sP&7O2S6WQ1oQ2T!wc/f9O2S6X!#360S6Y!#4c-f:!#4W2S6Z!#4Z4f:O2S6[!#4\0S6\Q2S!#4H+]!sX&5lO2!#4j/36!sH&^!tZ3_Q2S!#4J'`!v1&IO2!#4j/K!sF&aO2S6b!sg1cQ2S!%JS&6d!sg&?O2S6e!sj,62O2S6f!s`1gQ2X!#4$'h!#3r+A!#3r/A!#30&62!}m,S6iQ1l!sB$!%P4$6jQ1<Q6f!}U$!%t<&S6k!#3f%!#?3%6leS6mQ6lQ2X!#3z'n!tH,O!tH0O!#5<,!s2%S6o!tR/pQ1l!s@$!tR&q!#34,o!#:c$6o!tZ+r!tZ&P!sq&seS6tQ6sQ2XQ!#3>'uQ!#5'-!#9M&v!#5'0v!#5'-!#;6&w!th/xQ1l!sA%Q6JO3S6y!ti-w!ti&w!sm&S6z!#4w+H!tA&{!s}&|eS6}Q6|!#4z$!#4i3!#;0$~O2S7!zR%<S71Q6PQ6<!{o0HO2S72O2S7!tr'74!#4Jg=!#4?B1o!#4?=1o!%LK$^!s+$_!s+$`!s+$a!s+$!#3y;!s+$c!s+$!#3e5i2e6heq_i'!s6$eQ!#33$6WQ6YQ6ZQ6\Q6]Q6_Q6`Q6cQ6dQ6gQ6hQ6iQ6jQ6kQ!zc%6nQ6pQ6qQ6rQ!yA%6uQ6xQ6yQ6zQ!w]1!w<%74!%T|,f!%Am$fIfCO!%Tm-!uy2!}g$EO2S75!v'x!s+$eO4!x~0!&#}%6CHQ1if7Q1j!#6k&8!#6k'7Q68O3S76eS77Q76!#6k%8O2S78!#Di'f9O2S79!t+&!#5x/!y}$:!#6k/;!#6k37;!#6k5;O2S7<!#6k17=Q2SQ5u!|$%7>!#6k&u!#6k12t!sH&?!tZ3@Q2S!#=A&7A!u6&JO2S7B!#6n/!#B\$S7CO2S7D!sj1EQ2S!#64&7FQ3?!s`,5!}>$G!sV1HQ2X!#K>&7I!#5B+B!#5B/!#Bn'5~!#3N,7JQ1l!sB$!#58$7KQ1<Q7GQ1@Q5~!#50&7L!#50%!#J#%7MeS7NQ7MQ2X!#67&7O!tH,P!tH0P!#6d,!#5q%7P!tR/QQ1l!s@$!tR&R!#4y+7PO2S7SQ1@Q7!sn'S7T!t]&Q!st&UeS7VQ7UQ2X!#6,'7W!#6g+6{!#6]0{!#6]-!#5^%7X!ta/YQ1l!sA%!#6]$7Z!tb-XO2S7[!tb$X!#6`&7\!#6`%!#Cm&7]eS7^Q7]!#6V4!#5}$_!#6L&`Q!#D,&fH!#M/0fIO2S7aO2S7!#=&%S7c!#6Sa!#Cq$h!%]R&7d!#6cI@!s['!%{3$7e!#6s=7e!#3n}Q!#31$78Q7:Q7;Q7=Q7>Q7@Q7AQ7EQ7FQ7HQ7IQ7JQ7KQ7LQ!zh%7OQ7QQ7RQ7TQ!yC%7WQ7YQ7ZQ7\Q!wp1!wY%!w1d;Q2jQ!#Gw'S7f!v|=p!#:a>p!vl~!vl~!vl3!%kn\!%f'9o!%f'F!wF-g!%es,7g!%l_I7h!%sK'f1Q1@f0!#3C'@f1!s2$!#9:,!%lt&7if0Q7BfJfD!#=0>@fF!sh$!#=,~6!}r$g!#L4%Q1kO2f;fA!#_'/8O2S7jO2S7kf9!$yW&LQ!%tH$k!#TR%S7l!#=P'8Q7lO3S7meQ7m!#X&%k!#X&$1x!#;,+?!s<$!#Zn2m!#L\%!#=x+;O2S7n!#5Q/<O2S7o!#[Q<f=!#[EDf=O2S7p!#[G4!%x$$kO2S7q!uR$!#7@&q!#>$1!#c,$!ux'!t\3!%vQ0N!sO&!uH$NO2S7r!v'0P!t@&sO2S7t!sp0!#<5$k!#XV/k!#XV$7uO1S7v!#<H2k!#<H%!v}$Q7s!#Z:0P!sG$^Q1qeS7w!#Rj$7tQ1@Q7s!sZ'!#<1'!tc$xeQ7xQ2XfG!tV%!t@+H!t@0H!sd'!#Jg$!sa$y!tJ1HQ1kQ!tC'!vu&y!#:v$7y!tK1I!sh&zeQ7z!#[[%J!w5,!#M@/K!sR&!#=a07!#=a-!s3&S7|!#[E07!#=^'!ta-|!ta&|!sg'!#M7'L!tP,S7}eQ7}!#[,'<!#[,-Q2df=Q1}O1Q1rf3!sI&B!sI0!#Mb1!y+$~!#[D'C!sd%7r!{`0OO2S80O2S8!&JK'!#64W!%twE>!#5r&82!%{Q+!suW!#Ni$!&+`'83!su,!&,lWQ2jg016IS84!s7$>Q2lO3S85!#@6'!sf?85!uT0O7O8!#8<B!y|$@f0!y|%8!#63$!&Ms$87!yM,3UQ1kf2O2S88!yW%88!{:&!~//!#8Z$f0!x@&PO2S89fHfI!#8[&i2f7__sat7!#>6$fi2g!s7%6!#8w$g!s+$Bi2h!s=&!t|%hi2i!s7&!u;%i!sN%!tp2Q7aO2S8:!tq&:!tq&!#9]Yi2j!tB&!#`M$j!tH-hi2k!sC&8!s7$k!s+$!u5%fi2l!u]&!#`7$l!s+$e!}=-k!}=&k!#IS%eQ!&Pq%6CoS8;!&J[%GO2S8<Q1IQ4@Q1EfWfAO2S8=!sE&<O2S8>O3S8?O2Q19!#3<&DQ18!&I=1EfXfBO2S8@O2S8!#;L&6XO!xB$BO!$rc$0!tT'5@IQ8=Q8>O2S8C!t%2Q!tn+HO!&PA$2Q!si2;Q1LQ2\!sV'!tw$D!tZ'TQ18g00g5S8E!sH'=O2S8FQ1L!s7'!tH$!#iN%8HO2S8I!tz%JO2S8!#`F$!t6$C!%8z$!tO+!%8^&6v!sE+!t[%f0!tO/Q8EQ8A!t?,!uG%!%O/$!#5p$!s$%!t7%!t+41LQ8I!tS1!ui&6{!wA%!s]82v!sU5!sr$!t[&!#BD%S8L!si&!sp<7j!uU6!so'6:!seC!tW/6:Q8L!sF,!#WT$9O2Q8GQ3@f<!%;b$!#A6%8HO3Q1fQ8@!&NJ-8A!}%&A!#;o'!z6'Yf!$fn$1;!tI']!#3#&Q6^!sA+!v1-7oQ3J!u0'1Ff1!zl&7oO!&Q4-2Xf0Q7<!#C=&!t>'ZfD!y?%MO2!y4,MO3S8NeS8OQ8N!sY&7?!sH+<Q7?O3S8PeS8QQ8P!#C3%!zT$R!#C6+!zS$S!#:T/?O2S8T!#X^18U!#C9/@!#Z:38V!#C<5!}Q$W!#Z:18XQ2SQ6!#i]%8Y!sX&66O2Q1pQ6K!tG1Z!#B|2!#V&%8[!u9&Q!#ix1S!sF&\O2S8]!ss1^Q6;Q6?Q2X!#dl%!#X9+I!#X9/I!z''6=!#AK0I!#w@/>Q1@Q6=!sS'!#AC$!#[|%8_eQ8_Q2XfV!t92W!t90W!{>+L!s2&S8`!tC1W!#wH48`!z^&`!tK1X!sh&aeQ8a!#Bh%!#j]%8b!#Bk16o!#YD0o!#Ba,!s3&S8c!#w$1o!#Ba48c!tZ&c!#Ba07P!sj&deQ8d!#BZ'=!#va/8eQ2df>!#v=$8f!#B`-C!sO1g!#Bc2RO2S8h!#Bc&S8ifD!sm&j!y2&RO!#Y}0SO2S8k!zO'S8lQ!#BpW!#AL+g00YPS8m!#C?Vg00WaS8nQ2;!#BM'oO6S8p!#@rHQ!&Ot%8q!yn&1Q1>O3g00[;S8r!#@U=TO2S8sfMO!&7d$9!#=i,!&V?$B!#>@,!&F2'!#L?'!sj$MO2S8t!#LI$8uO1S8v!#R[^!#?q/!tL-!#?f%!s+$!#?[%i2m6heq_u!&9f$m!$0@'0!{5&7<!#79$7<!|f'!s2'O3Q1lf1Q7of5!{$/1L!s;$O2S8!#q%%8w!#7D%Q!&T~+]f2Q7pO2S8xO2S8yQ1=Q8x!#Ds$zg01E?!sG$Q8RQ8UQ8VQ8X!#4k/1~Q1rf4!zb&{!zb&B!zb2CO2S8|!zb,}!#m>-9!#FU%~f9!&C01!#V&$!#V<$!#VH5!tcAQ8{Q8}!{scQ83!zxG8qQ87!zV8DO2S90f=!zV0!uOBS91O4g01E`!wC$f2Q91!ucG!&B='g00FZS92Q21g00HOS93g00I;S94!sD%\AS95!s1&jS96!s]$hQ!&sR3!s%~!s%f7!&td$!s$~!s$92S97Q!v^&1FLS98!s1%G5!vf$4g01GVS9!&e=%^<S9!#iO0Q14Q!s9&>O2S9;O4S9<O3O2g00GfS9=!s`%1GS9>Q9>g001fS9?O1O1S9@O2S9AO3O3Q!x=$!tX%Q!ta'Q!t\$Q9<O2Q!so$Q9>Q!sb$2S9B!s]5!sI+@O1S9CO2S9DQ9B!sM3!y9%iO2!s7'D!sa'?O2S9E!t^>AQ!sE'!s?2B!s?&!s$,g00IdS9FO2!}l'O3!}n+!&LhE!#UuYj!#m{+S9G!#VlAg00ZW!s?7O5!s`,!t@F!#UX'8O8!#X/C!#WO9mQ2r!#g_,!#Xm\!&OM'!u9JlQ2jg00M>S9HQ1;Q3=Q2lO3!uI-!#i9G!&O~4tQ1y!#By&<!&]c%!#>W%!s0$=f3Q2\f4!$Gx$!#>O1!#6}'!s+$!&PI+8~Q90f9f3f:f=O6!#70LO5O4Q1<Q8yQ8zO2!#M3+3!#8,%!}v$IO2S9JQ!#M818T!#Pr$kO2!&{3$!#XL$8TO2O2S9K!#OS2\Q9IQ9JO2S9!&l;/!sP,g05ZRQ1Ef]fGO2S9Mf>!#Mo/9MO2S9N!#MG'3Q9NO3S9OeS9PQ9O!#j[+!#Kq&9Q!sS+?Q9QO3S9ReS9SQ9R!#Mt%@O2S9T!#Mt+A!#=q1BO2S9U!#Mq19V!#Mq/C!#Mq39W!#Mq/!#>Z+!#Mg%9!#Mg$!$3^%9!#Mg'LO2Q1pQ7[!t=1ZQ2Sf8!sm$S9[Q!&kf'9!wG$!#AE&:!u%&EO2S9\!yU3S9]!&ll1OCS9^f!#DK&FO2S9_O2S9`Q7nQ70!#Ay+=!#{|$9a!sx3bQ2S!#MA%S9c!v`&V!#OC1!#LM%9dO2S9e!sg1fQ2S!$&n&9g!sg&L!sg/8b!tC3h!$H3$7aO2S9i!#Fb+7a!&mz%!x_+!#M@%!uU$!z6$j!$HP$9!#MI&!s2&S9k!$#f,9l!$H]$!s@%m!x|&9jO2!#ES/!#r6&KO2S9nO2S9oO2S9pQ1@Q9oQ9n!wG,S9qg00S<S9rf@!s@$S9s!sN$nQ1>!s~&!sv'LO2S9tQ1LfAQ9tO2S9u!xS%9u!sS$!s{,vg00ScS9w!sP+x!v%&9!#I[%9y!s7&2]fBQ8!sJ$z!sA$!sj'{g00TIS9|!sF+}Q8u!~F+fCQ7~O2S9~!$4T$!s[$:!&f\&!sC&:1eS:2Q:1Q2X!#Ty&:3!#SB+T!#SB/T!#SB,!s2%S:4!wE-:5Q1l!s@$!$,h$:6!w=,:4!}T%:!',4$O2S:7!tZ&U!sq&8eS:9Q:8Q2Xfa!s:&:!tZ,b!tZ0!&{6+L!s2&S:;!tZ/<Q1l!s@$!tZ&=!tZ-;!tZ&;!tZ+>!tZ&!',M$S:?eS:@Q:?!#U&%Y!s=&A!~T%:B!#pr/Z!sD&C!#U7/:C!#U7,!s3&S:D!tr/EQ1l!sA%!$/U$:F!ts-D!ts&D!sm&S:G!#p{+[!tA$!sz&HeS:IQ:H!#UJ'D!#Ty/:JQ2dfE!#Lw$:K!#UJ-K!sO1L!#UJ2]O2S:M!#UJ':NfL!sm&!&pa&]!#6s1^O2S:P!{P+:Q!#Mf-_!u#$f_fY!#Mc&i2n!#i`%!s7%ni2o!s7&!#K\$o!s+$!#S$$!#QT$!#Q`$!$<N&XO2S:Rei2p3H1!sj%pi2q3H1!sf%qi2r3H1!#jf$ri2s3H1!#mR$si2t2H!#<Z$ti2u2H!#kP$u!s+$!#S^~B!uN+n!s+$!#Tx$mQ!#;P$!#;%$9TQ9VQ9WQ9XQ9YQ9ZQ9[Q!#8V0Q9`Q9bQ9cQ9fQ9gQ9hQ9iQ9lQ9mQ9qQ9sQ9vQ9xQ9{Q9}Q:0Q!~H%:3Q:5Q:6Q:7Q!|~%::Q:<Q:=Q:>Q!{\%:BQ:EQ:FQ:GQ!yq-!y`$Q!yY-:LQ:NQ:OQ:QQ7hQ7if!&j'&_!xV1!ud-!x@>@f!$8#$!v/%!'/r$q!s+$r!s+$s!s+$!'/{$!wm~!wmAO!$aT$9!$c6%9M!#nP&2PCS:SQ9I!$c6$!#m>%3UQ9NQ1LQ9NQ9IO!#m,$3g02JS!sk$!#AX%O1!$d-+^fHO2S:T!sh&:SQ8T!sz%S:U!s},!#B8$:TO2S:VQ1LQ:V!#CI%O2S:Wf0!&#V1:UO!#jv&:W!tS%0noS:X!sI,!tQ+_fIO2S:Y!tQ-WO1O2S:Z!$hu$!&&D,!#o{,!td+1Ef`fJ!tX%[!tj$[!#3#%AO2S:\!u~&!#kT'f!&'4,:YO2S:]!s4'Z!sl%^Q3AQ:Y!s6%!uO':^!tM3:]!t<$]Q8W!t2,Q!uZ0!sQ&!'57$6Q!t[%S:_O!#mb0Ff7!sX0:SQ9UO1S:`!sV%a!'@d-f0Q:_g06E=Q:_!#FK%:[O!$X,+:[O3S:beQ:b!#Fj,!#Dt%:c!sP+BQ:cO3S:deQ:d!#Fg%CO!$1j,D!#6o'9\!#B>0!#FW/F!$1]?9_O2S:!#CX+!$1V%!$A{%Q6>!$1D/6a!#9y%!t<02Sf;!so$!#EJ/1L!#EJ&:f!tm3!#4i-^!#D6%Q8S!tb'!v$$!#Dx%Q2]!#BN&:h!tG5!#k&$Q7rQ2UQ7S!sE1X!s`&!#E6+!#C3$3S:i!#E9'!$XZ&9tQ2]!#Bd&:jO2Q9u!#l}0!sB%!w:'!s1$!#Dz,!#BZ%:!#}#%:k!s6$!u$'Q9r!sH&Q1@Q!#f?$!#Db&7~Q9~O!#DN$~!#DN/Q9w!#C#%!u6&7~!u6&l!#DC+DQ80O2S:m!#DC,Q9|!s>&!sN&80!sD$!#@9+EQ89O2S:nfE!s[+!#A0$!s@'oeQ:oQ2X!#Bu%!#B^+V!#B^/V!#B^,!#Je%:p!vW1V!#pV4:p!vE&p!se'!tK%!#q@%:qeQ:qQ2XQ9d!zH&!#BE&:A!#B;0A!#B;-!#Bu&r!#pL0!s>$!#pL1:r!tP&r!sg'!#B2$!#C#'seQ:s!#B$'@!#AW0tQ2dfA!#A9%u!#B$-G!sO1v!#B$2\O2S:w!#B$&fH!sj&!$:F%f\!yx+!#BM%000!'5_$!#W#,!s%792Q21Q9!#]w1B!#^{,!s%%CO1S:yO1S:zO1S:{O2S:|!#^V&g00]SS:}!sY$:!#aR%]!$Kr&:~!st,:{O1S;0O2S;1!#_<':|!#^l'Q9FO2S;2!tf4!sg';0O1S;3O2S;4!sB'!#_l$S;5!sf+6!sf&!so+!s8+!sx+!t|%!tj/9>Q;3O1S;7O1S;8O2S;9O3!t&$!s}&:!st':!#`R+!s$,!#`\+:Q1;!s+0!'-q$7O2S;;f4!s5&9O2S;<O4f2!sL0!tG$=f5!'/?,;>O4f!s~'!s=&f3!sV&6O2S;?O4O4S;@!$HbZ!#`cEk!xF%W<S;AQ;A!'QX%O2S;B!#b?&;C!'=w:;O6S;DO7S;E!#`aC!#nw9!#w\U6SQ!#wW-O6S;F!#a<I!'2J$!vz$GQ8ng00Z4S;H!yA$!$1V$S!'2o,3!v/,S;I!v4%JO3S;KQ;B!#ar,S;L!#d>Z!whE;G!$<TG;G!'4{/;A!u8$!u2&M!u2%N!$<q'S;O!wwZ!v~F!vS'2S;P!wp0S;Q!wnI3=!s^$!$@P&!#h=E!s=9!t>K!vU&5O2S;R!ys18!vFx;Q2<Q;P!v6+S!$C$d!#j0+S;T!}g;<O6S;U!uM^!}f:;QO6!#kOK8nQ!}%/;PQ;RO3Q3=!|a-!w<[m!#mqcj!w^/V!uKJ!s^%R!s^+W!#p2G!|YFIO2S;X!vQ$!#76+Y!#3tZ!y'9=O6S;Z!}HD!zp/!#qyE!#r_;82O7S;[!sgC!{zh!$Kw%l!ys$S;\!#6IH\!$Kw5!s$7!#s6Fi2v4__x!#Ow$vi2w4__x4!s4$wi2x4__x!&TN$xi2y4__x!'@C$yi2z4__x!%N%$zi2{4__x!t$%{i2|4__x9!s4$|!s+$>!s+$?i2}4__p!t<%}!#DYG1<Q6T!#@D$]Q6EQ!$3{&S;^!#IY%8!#H2'f:O2S;_f7!#c5,;`Q1<!%&g$f8!&X]%;a!sa&5!#Kh$;b!s6'f4!#HY+!#Rb%!sH%c!t;+!s6%d!sL'@Q!'R/$!t4$xf@!#L}';d!tz+!sb&7!tw%f9f:O2f8!#Im,2!#Gx&!u7$eQ3!%<W%!se0<f!y;$fQ1<fDQ1@f:f;!#Jk$<Q;e!s7$!$Dv'!td$=O2S;g!#Jd+3U!sj$2S;h!sJ%;h!$QE8!s+_!#x{0v!s+$w!s+$!']5$!'kW$z!s+${!s+$|!#yM$!s+$?!s+$}f!#TG,SQ:PO2S;i!u&&i!s6$!uY$LQ:!%3P%;j!#N8$2]!s9'Q1AQ:;Q;jf^Q2]!sl&Q:PQ;ifSf8f9f;f>f?fAfBfDfKfQfTfWO!'X@$9i2~!%2Q$!|@%~i30!s6%!|V$3!#ea$!#aC$!#{7$!#z}$!$S`/fLQ!$[f$gQ1if!#Zv%S;!#Sy%;k!$Sm/!#aZj!$f^@@p!u4,~!s+$!#aT&!&`4,Ff6!#\02:\O1!u6%Q:_O!&bq%g05g<!sG$`O2S;l!sc$!zg$0!#}0&|O2S;m!#\\&S;n!$On+:`!$9\$;oQ;n!#^$&LQ2[Q:`!~'$!$sF&!sK$pO2S;q!s3&rQ!so+;q!s2$!$L:0afK!w1%sO!$~z+;sO3S;teS;uQ;t!$Nn&w!sH+CQ6wO3S;veS;wQ;v!#][%DO2S;xQ1oQ75!#YC&_!|>1S;y!#]Z/G!#}33;z!sG&7!|5/5S;{Q2SQ!%<S%S;|!yQ&6RO!$g~07C!#]`5S;}!$K|2!#zB%;~Q8SQ:gQ9p!sW0<0Q9^!#y^&<1Q6e!#]Z&nO!#}l&:j!t42<2Q2S!#s2&<3!#4U%Z!#|a1\!#Xg%!sa14Q2S!$}[&<5!sa&P!sa2R!sF&6O2S<7!sg18Q2X!#]B&<9Q8!$h5&!#ta&7~Q2]!#\c%O2Q9!%$;-<:Q1l!#y$&<!$FJ%!#]5%!#^H,!#]#%<<!}M%<<!s6$!u@'S<=Q9r!sK+>Q1@!#]4%!#^N&89Q:!v]&:n!#{v0<?Q9w!#]8&<@!#]s&9!#]s-2]f!'K`%fQO2S<AO2!#{u-<BQ9|fFQ<!vA$C!s[&<!'n[$S<D!}j'LfGQ8hO2fG!sa,E!#]<%!s@%S<FeS<GQ<FQ2X!#]P&<H!#^g+X!#^g/X!#^$&9d!vr/IQ1l!sB$!#z=$<JQ1<Q9eQ1@Q9d!sY&S<K!tH&!#yv%<LeS<MQ<LQ2Xfe!s:&N!tH,f!tH0f!#`1,!s2%S<O!tR/PQ1l!s@$!tR&Q!x>,<O!x4&!%<Z&S<R!tZ&g!sq&SeS<TQ<S!#{i%]!s=&!%Zi%<V!#{i/^!sD&W!#`T/<W!sS&X!tt$!s6,Y!tu/ZQ1l!sA%!#{l$<[!tv-Y!tv&Y!s`&\O2S<]!#{o+_!tG&^!sF&_eS<`Q<_!#`p'E!#`G/<aQ2dfF!#`+$<b!#u?-!#`_1a!z^&!s\$cQ!#{W'aO!#{W0bO2S<d!{1,e!zk$!$I-=!#F/?!#8}$2kG!sl$lO2!#Mq%7dQ2>O3O3S<fQ8nQ!$kx,!$QQC!|M%[Q:Sf0O1Q;pO2!$k7%!+/Y%!$Il/cO2S<gO!#|?$!#w~:!#vA$!$jk%!t0/Q:w!t1&S<h!#:{%:wO2O3!#xB~!#xBcQ;rQ2MQ;qQ1kQ!#;>$!#:z$;xQ;yQ;zQ;{Q;|Q!#9@1;~Q<0Q<1Q<2Q<3Q<4Q<5Q<8Q<9Q<:Q<;Q<=Q<>Q<?Q<@Q<BQ<CQ<EQ!#3b$<HQ<IQ<JQ<KQ!~R%<NQ<PQ<QQ<RQ!}0%<VQ<ZQ<[Q<]Q!{<-!{'$Q!z|1!za%!z<E!#Uc9!$tVC!$t%fQ<f!#NuG<f!$snW86Q!$sZ-!{X%2!zM+!#G<%<i!$s_><gf[f\O!$$d@!{d2!#4Z'!#JJ%<h!#F//!$$u~!$$u^3O6Q;og0199Q:`!#Du,!{g~!{g~!{g+!%8kB!$aUW>!#hw1!%9%;7u!#R&'!%92/!y\C7v!$/;~!$/;eO6Q;lg05gbQ:`O1O6Q:ag05i8!#LG&!$';+a!#8G%9U!$&{9:SQ8|!#M?$S<!$so,2\Q90Q2]f9Q90!sD%kQ1Ff9f!+B{43Uf8Q1L!$Gb%O!$'`,<k!$'>+!#L`2bfL!s~%!%62-<lO3S<meQ<m!$qq&X!sE+DQ7XO3S<neQ<n!#LZ%EO!$'7,F!#>O'6~!#3\0!#L[/H!$'797_!#41,!$'+$!$&m$Q6b!$'+0B!#LJ5!%82$72O!%82$!sR$7aO!#Kk&9kO2S<o!tc1!$',0!$&&%3!+:0%!$%8%!s1%z!t;5!$??&!uq$[!#Kh-<!$Ma1Q8[Q8^Q2X!$$z&2YQ:l!$'#'D!#DX%80Q:mO2Q<<!$#D0!$$v%8!$xT,!#J]$@Q:nQ8!%mW,Q9r!#JZ%!#K,%!#K;,<AQ1L!#J5'p!u0%<p!$&m3!sH%Q!#JF'2]!#J+%!$&\1!s;'!#Kg$h!$&\1HQ8kO2fHO!$&Y0!s=%S<qeQ<qQ2X!#JR%!#IN+Y!#IN/Y!#IN&:A!v11Y!$&O5!$R3%:!%`<'!tA%!#Q=&reQ<rQ2X!#J?%!tA,g!tA0g!#Ji,!#Iv&!%:Z1g!tK5<s!tK%<s!tK1h!sh&teQ<tQ2X!#In&!#JP+<^!#JF0!#I4&u!tQ$!s6,v!$'w0!s>$!$'w1<v!tS&!%Po%<wO!%9',!$w6$!s@&xeQ<x!$@8<!#Iw'!#IE%12<!#Im+!+G-&>Q<g!{N+-!s%0Q1!$'JH!$$h1:zO2!$$U/<y!sX&!s/8!$$g1!$$c>!$#o%4Q;=!$$T,;;f6!$$J+!$$G-fQ1;f5O2f3!sF/!$$AZ!#na8:O6!#p=GMO2S<zQ2<Q;J!#nic!#rPE!#|@&S<{Q;D!t9F!#GM9o!#snH!#z;$!#q<+8S<|!tA~Q!#|y+!#{V+S<}!tA[p!u\JP!#xq2!#qw&<~Q;R!#xt'S=0O8S=1!t]Z!xNGX!t9+!#LY+!$uw$!yiX;U!xND!%BX/=3!yiE=0!t[[VQ;Z!t-E!#O%-!t-P=2!~+;>O6!$l2a<z!$+O/!ynI<~Q8n!#xa%!$#[%!{<+!#x/\!s+$v!s+$w!s+$!+8U$y!s+$!+dF${!s+$!#wI%!s+$}i314__p4pB0131i324__p5!s4$2!#8oJ1<f8Q1@f4!+X,$!#uw%:!#?O&f2!#?N,!&{h$!#;Z&!s8$3!#ck$=4Q;b!s?04!s?&5!#v^:5f6!#v^1;e!#;,$f6!#AU'1<f@Q1@!+nR&!si&!+J1%f7f8O2f:O2O3S=6!#v`$!$KX$!sm$9O2S=7Q1<Q6e!#GQ$!sd$?f;!#fX+\!#vk$Q3Uf>!&g:$!#Dv-!s+b!#vdT!#v^/pB1131!s+$2!$];$!$EP%1@fY!$p0%!#Hp%fY!#_%%dO2S=8O2S=!#Ej%1L!#AJ&=:!#Gf,Q1Lf!#Aq$S=;O2Q1AQ=:fdQ=;Q=9fY!#D:$=8O2Q=8f;f>fAfBfEf1fWfXfZf]f^f_OI!{/$!$Y7I!w6&Q:MQ2]fRQ:!&te$3UfR!#mx$!s7%!#`<~!#`<f1Ff8Q<jO2f1O6Q;mf0!$up%Ei332H!sw$33!s+5Q1LQ9!%VF%2M!s1%!$_<A!#s?1:Q9\O2Q;eQ:e!x3,<Q6~!#NX3!$_d$2S!&'K%!#Dv%K!#MI$6C!sR02X!#O+'!$oZ'!~S%!#MF'>!#r$&aQ2]!#to%O2Q1L!#t{&=!#MW1!#Oo%7bQ1<Q<oQ1@Q9k!$p/%!tq'r!#u;%!sC$j!#MO-9nQ9o!u+%9o!#ME3!#PC%:i!t{&:j!#M>1!$Rs%!$nd':kfB!#M+1!#t\%==eQ==Q2X!#u6%!#Ki+S!#Ki/S!#K&&8\!u^1S!#K_-8]Q1@Q8\!#KW0!$nK%=>eQ=>!#o6%!$ml%=?!#Ka1:p!#Ka/:p!#S|%Q1L!s3'S=@!#K^0!s>$!#K^1=@!vu%=@!sg'!#K[$8`!sj&AeQ=A!#ne'A!%]Y2B!%]Y0!$P@4YO2S=B!#Kp+!$/?&!#p@%!sN+ZO2S=C!#Kz3!#:'<!#Kw99<Q!$MF0!sM:9!s2$~Q14Q9;O4!s[B!#Lr$;7O2!#M49yO2S=DO3S=EQ;5!$PR'!$R7;!$Q-,;1!%15'!t}<!$P/-;8O1S=FO2S=G!sk+=E!sk/S=H!sn3=G!s/'D!sP1I!sP&!sY+=I!$Pe6!#O+/!$OHD!$MwD!$KJD!$IjD!#KTD!#J[\!#m`C;WQ!$EqH!#JP[!$CU-!s_:!$Dn+;TO!$CJE!$Bj[;ZQ!#J<~!ub$!#NcA!#p|0!t6C!#rih~!#riH~!$B`I!#IYq|!#I_4!#68G;]Q;`Q;aQ=!&U:&7f6!#8y'=5Q;c!#9,&@Q!&FB$Q1<Q79!$@]-c!#H}+=6!s/&79Q2TQ;!%03/Q!$@0,<!$BO$!tC&<!#Hk%:f;O2f=O2!#:8$2uQ1@!%xb%!#8t&f<O!$1^,2\f=f>O2S=J!#:]%J!$@Gt0!#HgY!$@MAP!#;7%[O2S=KO2S=L!u:&LQ=KO2Q<wQ<uQ1AQ<^Q<vf[Q=LfPQ2]fP!sF%=K!$@<5NfOfQfT!#H6/~p!$@&2!&##1!vm,Q8sQ2]fIQ8sO2O2S=M!tb&M!$?|~!$?|S!,%?%9J!#GC+J!#GCP9^!#GC62]!#GC8!&-E$2X!sD&!#Fu+6~!#Fu0=!#Fu&2Q9aO2Q:f!#D+0!#G]%7!#BX-!$9X%=<!#GK%!sT&9r!#G:&1@!%8a%!#Fl'jQ9!#O1%9k!#Fl3!#GJ&!to$!#GM$!#Qr&:h!#Fw1!#G@29ufA!#Fw1!$sS%=NeQ=NQ2X!%d2%!#Fw+R!#Fw/R!#FJ&<!&[]1R!#Fw-<7Q1@Q<6!#Fw0!%6q%=OeQ=OQ2XQ:4!#Fm1=?!#Fm/!#G5%!#Fm$!s3&S=P!#Fm0!s>$!#Fm2!$JH%=P!#Fm0!#GY'QeQ=Q!#kC%tQ2dQ!$p-0F!%}6>XO!$6J'fG!#G>$:R!#Fc%!#G%%!#FY$Q!#FSL9D!s/'B!#C=0R!#C4&R!#E:8!$o4%!#Dt;=F!%&j%=S!#Er07Q!$p`+!s^,;4!#GE%S=TO3!#F^A=G!tJ/!t/5=GO3Q!sn1!#mFT3Q!$nt%!$nU/!#mS'4!#m3+f9Q!$nX$!$nU|<z!#>f&!#k\]!$m+J;B!#h~+;KQ<z!$bfN!#B\9C!tAD!$kt';AQ1!&nK$!#oWKh!vvU!$a{$!$kQ+=U!v;JNQ8n!$h&+!$ep[!t>-8o!$jt~!#lb,V!#F0B<{!usD!sx/!$jVt=U!$jVJ!#q~$!$jV/XQ2lO3Q;N!$jVd!%[J,=2!sl\;W!sl,V!$iva!#v%$!~f,!}>Y2m!yIBl!$pH/!t6\;T!x+D!#N+9;[!#LH~!#LH3!$g2C!#\<$3O2S=Wf9O2Q!$g,'7Q2[Q;_f5!#>U-<Q2xQ1@!#l~$!#KO'7!#nx-;!#nx,;d!#nk+!#m6$!#Kc%f:!#B[,!s^%:!sk%!#o&1!$h[%f;f7O2f>!tZ/t!$fU'Q;eQ;g!s^0;f<!#@G$;eQ1=!$fY-35Q!,/b$k!#Hy$XQ=X!#?A%!s+g!#L_[f0Q<\Q<XQ1LfOQ=CO2Q1AQ<WQ=CQ<YfZfOQ2]!s@&!#L012f1fJfLfPOF!yJ$9!#Ix,!,2T$!$e2?2]!$4'&=!#b5%=Y!#K~~!#K~E!#Kx/C!zj$LQ!%ax$1LQ!%b~+Q1LQ5~!#Ec%O!&3501Ff3!&1'%!%GY%3ei342Hq!t7$4i353Hm!u$$35i363Hdm!s3$6Q8Ef0Q6^O2g01;G!s2$Q!&1'$!&0g$!%tZ-8YQ!&-o1!$:q$!&-4&!&];&!&'J,=!#H\/!%Af%O2Q6O!#HQ0!s@$!#HQ'!&yP$6O!#HI0!$cu&=ZeQ=ZQ2X!#nH&!#K/'L!#K//L!vB'7C!#K/0L!#K/-7DQ1@Q7C!#K/0!'#3%=[eQ=[Q2X!$9{%!t9,Z!t90Z!sd':!t92Z!$:A5!#yC%:!tA2!$?0$S=\eQ=\!#Jw$8eQ2dQ!&,M,8gQ8iQ8jQ8l!#ZZ2!$I]2!#G6/;!$4q-!%6X;3O2!#F{^!,L\;5!$&4G!#<h9C!s_C7f!sH,mO!%q8\;W!u6;6!u61m!#:dW!#_b&!#_Y2<Q2Qf3O2Q=WQ1pQ=!,V%/Q1<Q=Wf6!sE$!#7'K!,OG,@fT!#}u&Q1L!%DU&S=]!s<%9dfTQ=]f>fDfNO!%Zn$!&0>H!#]<&Q1L!#UF&!}c%!#4~$!&05~B!#640i372!&0;$3!wH%!,PJ%Q6vf3O6!&AL/8JQ3@Q8I!s3%DQ3@fG!+VI-!&E@$!+eU%@Q8K!&B&+!sI&8;Q8<Q8!&AZ%FQ8FQ7kO2S=^O3eQ8?g05GJ!&HZ&O6g03g4Q18Q5B!s^$?O4g06FY!s3&!+WI5W!'=j+G!'=j'AQ!'IP$O3!'FQ%!t=$O5i384Hp64!ut$8i392Hp!s2$9i3:3H!&xE$3!#9q$]!v5%!zE$]Q!'<S$63g00aPO3Q3EfSfRfQ!'Fi-B!tN+!+X'+O3S=_Q!'v4%M!'RO%]!'CX%1020100!+=W$!tA+0i3;2!tY&!$QJ$!'fn%!'Fd$5xQ!'Ep&5zQ1Kf0!'@<@NQ5zO!'fx+0!#WD$O3e!tY$!+Zk-OfNfM!s}%!+Zk%I!u#&!+Zk4!us'=_Q4c!uO+!+ZOD!s^/e!s^CQ!s^9g!s^Zi!s^B!+Yw1UfTfSfR!xN,D!xN+!+Z++O3S=`Q4lfO!t%&!+YtO!t1'=`Q4n!si+!sc%X!s+$!+Yb~!+Yb>R!'sWE!'P\9!'s_'!'ZG%!'PD+!'P1E!'si'3O2Q!'OxG3EfMfLfK!'U'9!'ss'O3fHfG!'suYS!'JX83a!u]+!&W2-S!'S;,=aO!'L$,TQ3CfR!'S;+=b!v0,T!z$93d!v+&!sI$!'S4'=c!v:IQfPfO!'Ym9Q4r!v6$LfK!v6'i3<3si!|$$3<i3=3si!|;$3=!|;2!vT^4s!#7>+!v<,!v%F4t!v%&!usiu!us3!ul%!ue9Q!ue]v!ue[w!uepx!ue~!ue/y!ue[z!uep{!ueN!+[,IU!t9,E!t9+?Q4|!~d8U!~d/d!~d/VQ3CfT!~d-e!v;,V!t2,F!t2+@Q50!~d,V!~d-f!vII!#@:?5!'Zl$N!#;e'Zi3>2si!vI$!#HV$!#:nF!vWU53!yA,!v?,!v+G4!yA'!uvh5!uv3!uj-!+[?~!+[?C!vr?!'p#2D!#<^&!'p#HE!#<P$!'q}_F!'q}\H!t|QI!t|fJ!t|]K!t|QL!t|e!+b~$3!'nQ%!u,-!z7$!+aBI!}s&Li3?3o!,{F$3?!#=XO!'nA1!+q5'!+5e,!+5R=!+q/%!+5DHE!u}%!+C61Q4uO3fDfC!#4I+@3m!-A`$3@i3A3m!-Aa$3A!sF$!#:aP!uU3v!uUQw!uUfx!uU1!uN%!uGly!uGQz!uGf{!uGL!#<dI!|l3!+06'!+:m+!+:Z=!+p0%!+:IG3EfK!}E%!sj,:O1Q52O3fFfE!zB,B2mb!uJ$B!s8$!#;ea!uX2!+op'!uXJ4!uXf5!uX1!uL-!#;G~!#;GC!s+$Y!#QBE!+TH&!#Q3$!+THJ!#P|$!+THN!,'~,!si+1!+S5$!,'~_!ss&af<!u0'!+{a:!sP&df=!u+%!+{VQ!se%4r!+]Y$!,':,3C3m!+qO$3Ci3D3ma!#6V$DpB!#O_S!uF'4s!uFK4t!uFau!uF3!u?%!u89Q!u8Nv!u8Lw!u8ax!u8{y!u8Lz!u8a{!u8N!,&7K!t&&|f>!u;'!+~]:!sP%50f?!#5f$1!u;I!,<a'!se%2!+fB$!+~C+i3E2ma!u;$!#g3$!#8;a!uI'53!uIL4!uIa5!uI3!u=-!#LM~!#LM_!+qL%ifS=g!+qLI=g!+qLP!,VE,!sd%!,Z6Q!to$jRS=h!toKh!to`h!toXk>S=i!toKi!to`i!toXmHS=j!toKj!to`j!toXn4S=k!toKk!to`k!toW40=S=l!toKl!to`l!toYiS=m!toKm!to`m!to5n0112Y0108!#S5AB!s+$Ei3F2mo!s2$F!#<aO@Q4y!uV%!,3];zO!,5WU{!,5W-!s+$!,5Q8!#<CIBQ4!,s@%!,47:50O!,4+I3Ef@!wF%Q52f;f:!tu0<!s+$!#;waBQ53!t}B4!t}W5!t}4!#;Y~!#;YE21!$5E%9Q1Ef5g06Gg!tN%!{t$!ug+5f2!#g/$5f!#}b&i3G3Hkn!zr$G!u0$!#y~$<i3H2!s>&Hi3I4base!s4$Ii3J1E!s1$Ji3K4segs!s4$Ko").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#&Mup%1p%2p%3p%4p%5p%6p%7p%8p'2g00;fS10g01i@O1g01j?g01@<S11g00_^S12g004DS13Q!s%1g004iS14O1O1S15O1S16O1!s4%7O1S18O1S19g01kSS1:Q11Q12Q!sJ'pB1000Q!tH$l5O1g02FLS1;g01mmS1<Q1<g01oBf6f5f4f3O4g06I<S1=f2O1Q1:g000OS1>O1g009=S1?Q1:Q1>O1f0O2S1@g00DYS1A!s='Q1=f3!sD$3!s9%Q!sB15!sB'AQ19g023WS1Bf:!sR'<f1g05bRS1Cf8f7f6O3S1DQ1;Q1<f7Q1Cf7f6f5O3S1EQ!s%0<Q1<f5!sn+g06JQS1Ff0O1g06KhS1Gf:g03?cS1Hf8g02`WS1If0O1O4S1JQ1Di201xi211kn10112000021012100Q1DQ1Cf:f9f8O3S1KQ!s%,Cf;f:f9O3S1LQ1Li221bi231mi241ni253op0i262a0i272b0i282sxi292loi2:1ei2;1in011220008101231012430125126127!s1D4012812912412:!s4&112;124!vA7Q!v<%Q!v7&[@S1Mf8Q1Ig00i0S1Ng003IS1Og003fS1P!zP$!zH&Qf0O2Q1P!s7%2O1S1RO4S1SQ1D!v\:!vQ/LQ1L!uf~4i2<2op!t0$<00080!s#11i2=1z!tv2=01O2g03g4S1TQ18f7Q1Bf:f6O2S1U!s2%5O2S1VO4O3i2>2HapB112>f1!{O56!||$2UQ1>!|9%WO3g06M=S1Xf;!{C&4pB012>!s+$0!wS%!sk04!}-$L\S1Y!s:$O3!{q$AQ19!t^$!|#&0Q1Cf0!|#'ZQ!s%0!xd;JQ1Cf1!|r'[!w{7[Q1Cf3!{Y'\Q!s%,Cf4!{Y']Q1]!zy~4!u;@SQ!u0<!t}/!tr~!tr$!z#=O2Q!yc%0Q1UQ!yQ%f6Q1Xf9g03g^f5f4O4!s6'if!s61jR!s61k>!s61mH!s6'<!y+0<!y+&!xb7g03n4S1^f7f1O3S1_!v^7_Q1CQ1^f9f3O3S1`Q!s%,!s>$:f4O3S1aQ1a!vv~4!v\'Q1^Q!}9'!|[$b!vf$4!uU$!uR&!|D'@!|R0Ff1!#9h$S1c!#:/5F!#:K&S1d!v`,?!#:,,Q1Gf>Q1Hf<Q!#8|&!uz&;Q1If4O1O3!v`5!u/0Bf?f;O2S1e!t'&!s]%2S1f!#3P$?2HppB112?!#3P4Ff4O1Q1WO3S1gg06N\f5f!u%&hg00MaS1iQ1ig007ZS1jg00:<S1kf!t/$lg00F>S1mf1Q1PQ!#>q$nO2O2S1o!t6$>g00N<S1pf5g00iMS1qO2Q1OQ1Qf1O2O3O2S1rQ!t2$Q1jQ1kf!sd$sQ1mf2Q!ss't!ss%Q1pf6Q!si-2O2O3S1u!v{,BQ1Gf@Q1Hf>Q1If3O1O!xV1BfBf>O2S1v!sU&If7!vM%w!xd$0!tX,!s_$mf4!tU+x!tU,9!tU/5!tU%yg00b0S1z!#?c$dRS1{Q1HQ1BfEfAO2S1|!s2$Q1If6O!uu$S1}!u/$AQ19f0!tu0FfBO2S1~!s2$Q1If;!tu$20O4O3pB0122Q1z!w%$5g<S21Q18f:O2S22!xT'>f0!tp&7O2S23!s^&=S24!sa%Q1pf:!sI%!u[$S25O2Q24f0Q22g05gbS26f:O1O6g00d2S27Q18g00d\S28!t?&O2S29g05i8S2:!s:'6S2!#9A$>Q29!tS&6O2S2<O3S2=!tM&23!ty'9Q!vJ+GfCO2S2>Q!t0%8O2O3g00CYS2?!vx%<[S2@f0Q1kO2S2A!sO%g00^]S2B!#>r%S2Cg06P?S2DQ18Q!su+<O2S2EO3i2@4div0n0112@000!|p$!v@'g01C@Q2?Q2@!ts$!t7$Fg00aPS2G!u'$>!y?$A!sK%!|B$2Q2G!ty$RFS2H!wH&2f1O3O1S2I!#GU%!s@+!|u$!#='$!sj%2f1!sj&!sQ%S2JQ2I!sF,3f2!sF0g06Pe!tH%f0n2001!#8e%2!#8n%i2A1y!uG$A!#>C$!u/&2J!~n$A!s+$0!y;+8O2S2KQ1kg006KS2L!s;&Q1mQ1kQ1QO2S2M!|'&9!s>,!sc$!z8$NO2!ti%!to'0P4S2Of=!|<$S2P!sc&=O2S2Q!s3%!sA&R!s4'pf?!s9$!sq1S2SQ!t_%!t7$TQ!tW+;O2S2U!tZ0!xR$VO2S2W!sj1X!t3'!uA$Yg00PeS2Zg00QAS2[Q1Qf=f1!xs$!s\$012>S2\Q2YQ2Z!sb'!t1$!u8$]!tr-!sP$^g00QeS2_f@!uM&`!x^+Q1qQ1k!xz%a!xq&Ag00R_S2bg005NS2cQ1qg002lS2dfA!u}&Q1p!s2&S2eO2!y4,fg002ES2g!sE$Q1?g!t~%hg012dO2S2i!v5'qO2eS2jO3S2k!#57'Q2eO2S2lQ1mQ2e!t<&S2mg00ToS2ng00UKS2ofB!tL&peS2qQ2pf0Q2ZQ2Yf5f0f1O2i2B1a!vL$BS2rQ2Y!vI0AO2S2sO2S2t!vF$BS2uf6Q1?Q2hg05<^!wX'O2Q2MeS2vO1S2w!xM&!sd$x!xM0BO2S2y!wB'S2zf9Q!s[%{!s[&!sH$|!s[0CO2S2}O2S2~!s^&30p-!{x&g00:ZS31g00;:S32O1Q10Q32O1g00V^S33!sK%JPS34!~4$O2f1g00<FS35!#Gc$4S36g00<dS37Q!#R2%JnS38g00=fS39!s;'>QS3:g00?0S3;Q3;g00?PS3<Q38Q!sL&Q3:Q!sB$Q3<g00=BS3=!sB:@0S3!u9&@[S3?!uG$kO2S3@g00KRS3Ag00L9S3B!sA$!#M{%2S3CO4g00AeS3DO7S3EQ1YQ3;O1Q!t:9Q!t5$Q!s}$A>S3FQ!sx&4O2S3GO4Q!sn%HO8S3I!ss,!uK;XHS3J!t79Eg00XlS3K!sE7f4O6S3LO7S3M!t4'g00YPS3N!su9!uE@Gg00WaS3OQ3@!u:&O6O8O8g00BE!s`,<O2S3Pg00Bgf0f2!z}$?g00D9S3QO2!#7L$g00E3f0f2O2Q3QO3dg00E_!wY%f1O3O4S3Ri2C4__ffpB212Ci2D8__varmap!s8$Di2E5__wit!s5$Ei2F4__x1!|n$Fi2G4__x2!s4$Gi2H4__p!sB%H!{5+Q1!~2$!#C,$!{T'S!~V$sf3O2S3T!#:<&Q1kO3S3Ug00[;S3V!#6--!#52,F!s+$G!s+$Hf0Q1mfD!#>p$3WfD!|q&DO2S3Xf1f?O5S3Yi2I7__arith!u@$Ii2J1H!s1$Ji2K6__sat1!s6$Ki2L!s6%0!s6$Li2M2z!s]%M!#6@,!t5$?O2S3Z!#6J&3[ei2N2H2!sS$Ni2O2H!s{%Oi2P2H!sw%P!s}%!t;'Q!t;%!sZ%Q!ta%O3!s-&4S3\!#<c&GQ2FO3S3]g00noS3^!s<'?!#@D2H!uu%_!#?M%9O2S3`O3S3a!sS$9f0Q2CQ!#?s$!sL+=O2S3bO3S3c!#?n72g00lmS3dQ11!#KN$1f1O1!#?`%11f2O1f!#^1+>Q27!#>d&7f3!#H0$S3e!x7%!sI,!#?O%7f2f0O2!sc&1f3O1!#@=$!yI'fQ3e!sB&4O1!t$$!#?a'5fXf2!tJ%!#?c:R2b!zf%Ri2S2b!zd%S!s+$4S3gQ!uM43f!yw$R!s+$S!s+$4S3hf0!vS$aQ3cQ!#H'%5@IQ3_Q3`O2S3i!#Gi&>Q27Q18f0O2S3j!s3%!w9&1BfIfEO2S3k!wB&>O2S3lO3!#<@$!#Gu+Q2d!s`&3_O2S3m!s4'bO2S3nO!#H++!t/'!#ET%g5S3o!sS'kO2S3pQ1pQ29!|7&qO2O2O2S3rf!#E>'!#HU&!{?$!yJ$s!t,,3rQ2dQ3p!wk%!sW021!t4$oQ3m!t2$!tC%!v+$t!t=&uO2S3vO2S3w!sy+f0!sx%Q2NO2S3x!#J/'3y!#J/'Q3vQ25O2Q!s:+!#Jy$!tl$z!tl,1pf0!t9$f:!sm,{!#Jv+9!sl$S3|Q!s<'f9Q3{g018VS3}f9Q1nQ2PQ2SQ2TQ2XQ2\Q2^Q2`Q2fQ2kQ2mQ!#?S-rQ2uQ2wQ2!t-$31Q!#=<-Q!#=+$1O2S3~Q!#<n%!#9q9Q!#9l:!#;<@Q3AQ!#;++40!#9MBQ3FQ!#<|%nO2S41!sa+2O7S43!#;g'43O8Q3PQ3R!#8_$!#8S$!#8J$!#8B$!sk$!#QK&0O2S44Q1m!wD&S45O2S46Q1o!#7V-f0fCf>O!#58$I!#5N$!#5Z,M!sw,?O2S47Q1mf?!#RG%e!#6=$!#67,J!#6=-!#63$O3Q3|Q!x6$25!#Hi$!t^&8!#Hj'!s7&9!#Bg%25!#:+'4:!s/';!#H'%2[!sh%!#HM34<!#HM/!yk$4=!#HF/4>Q2O!#JU%S4?Q47Q2RQ2l!#:e-S4@!#J_%<O2S4AQ2MQ2Q!#DQ/>O2S4B!#K>14C!to/f?!tn5D!tn03Z!#J314EQ2_!#Gi&4FQ!#Is'CQ2bQ2cQ1qQ2dfC!#Id,!s2%S4G!#Id,4HQ2g!s@$Q2jO3S4I!#I>+4G!#NK$4G!#I;&4JQ2nQ2ofD!sq&KeS4LQ4K!|\,!#Hs&2}!u#$12BQ!#HC'CO2S4M!v;&3X!w},Nf3!#Iq%;!#Iq$!#Il%4OQ2YQ!w]$!s5$Pf<!#Ha$4QQ4:!}h8!}^D!|2-!}i:!}<Hg00_;!s4$!}D%QO2S4RQ18O3S4S!#Cy&7S4T!}>G46!w=$lQ1mf1!zK$!x]0Ff0fHfC!}-'i2T!#?P$4!s6$Ti2U!s6%!#?R$U!}B%!}T92xQ1mfA!t2&!}JH!s{-TO3O6!#7P'Q3|!#7Q$9O3eQ3zQ26f9O1O6Q3tQ!#ZS$9O2!sW+3uf9O3!#7[%:!#8A-Q!#;$'1BfJfF!z'%U!#XK$5O2Q2dQ4U!|^&;O2S4VO2S4W!#:]13xQ!#9>0!~4%XQ!sP,g01AnQ3k!#@|%!|j%p!{N%3p!v4&g01E?Q4UQ4VQ2O!#<~-f;!ti%Y!#42%!}U'4YO2Q49!#4N&pQ3n!#5L%!~T1[Q48Q4;Q4<Q!#3d$!}w'\Q2|Q!#WT-!|p']O2S4^!sl1_!#3y%?O2S4`!#WZ+@O2S4a!#5m&s!tK3b!#3y/B!#3y4c!#5i0yO2S4d!#3|0eQ2_fE!tj&f!#3|+F!#3|/F!#3|,!s2%S4g!#3|-hQ2g!s@$!#3|%!#f#+Q4g!#3|%g!#3|'j!#3|%!#46$S4keS4lQ4kQ2_!wc0D!tB%!w`$m!#IV,n!#IL&4n!#BA4fE!t3%o!u8'n!z+$o!x-&Q1p!s3'S4p!u:/qQ2g!sA%Q!#X`+nO2eS4rO3S4s!uJ-!yx&4p!s|&S4t!uJ%!tX0F!u6-ueS4vQ4u!#Xc'8!#5p0w!#X^2IO2S4x!#6s&S4yQ!#W^'I!#_;1JO2S4z!#6}+{!#6}'>!t31|Q4Pf?!#6q%}Q4:!#Or%!#6tT!#6i=!#T=83O6S4~O7!#@_+0!#6GB!s+$HS5!#Yw'iQ44f1O2Q1l!#6K-!#P}$S51f0Q1m!#4#+]fY!wb$5!#3{%52fCO!#6Q$!#@y$T!#5`,!#6]7!|F%!sv'VfR!sv%3O2ei2V2H!#7V$Vi2W2H!t#%W!s+$N!s+$!#7,Mi2X!#8@$5!s6$XQ4ZQ!#3c14\Q4_Q4`Q4bQ4cQ4eQ4fQ4hQ4iQ4jQ!|N%4mQ4qQ4sQ4tQ!z+-4wQ!yU%!y0'!xw$Q!xp/!xs76!xsD!#Z^BQ!#Yr+Q3HO8!x`HG!xf'4!tj-SQ3T!#WS%!#7'1!#Vw4S55!#Vz$N!#:l$N!|5&NO2f4fIO!w&%!xqJ!|u-GO2S56O2S57!#<V$V!s+$!xaZ!s+$XO4!#3Y&WO2g03ba!z-,KfG!z-%8Q2VQ25O3Q2W!{H0LfH!sH%9Q2cQ2]!#;6%!sJ$d!sM,MfI!s=$4BO2S5:!#H0,!s+%!#R0+59Q2]O2S5;!#<h'f0Q5!#Ny'Q1?Q1>Q5;!#6G$5;!#Oj%}!s1%g03>cS5<!uJ&!sM%m!sM+2O!#<6&S5=!#=C&n!#<X1!#6?-?!#6?'!#;B15>!|&/g00OCS5?!uh,OfK!v7%@!x&&@O2S5AO2S5B!tk'@O2Q2t!~C'!vM-QfM!sc%CQ2y!tI5DQ2O!#;y&5E!#79%EO2!#>,/!#H1&!sa1F!#>#%!wN$GQ2MQ4N!sB'H!#=d/E!#=d35I!#mv5EO2S5J!#E2/>S5K!#<7+1BfSfO!uE%LQ3XO2S5!#^i,3X!#<9%!#<6/1BfTfP!s[%N!#<5%5J!y6$NQ5J!w[%p!s3'S5O!#<5,5PQ2g!sA,!#MQ&!s4%R!#<1+!xX+1BfUfQ!t;%S!uM&FO2S5TO2S5U!yX&UQ5T!vn,S5Vg00S<S5WQ5S!sA$S5X!sO$TQ1kO2!t6$mQ56!tv$3Q!}m%YO2Q1jQ5Y!sJ$!ss,Zg00ScS5[!sQ,\!v/&56!v?$!v='!y<-WfS!u'%]!u'&HO2S5^O!#dZ$!t%'_g00TIS5`Q5]Q5^O2S5!#BA%Q5^!#e+$5b!#G^+!t++Xf!ue$S5cQ4xO2Q5c!sz,d!#?Q%!sB&S5eeS5fQ5eQ2_fN!zW&g!#CR+O!#CR/O!#CR,!s2%S5h!x//iQ2g!s@$!#CR$5j!w{,5h!wU&h!#CR&5k!#CR%P!sq&leS5mQ5l!#CR2M!~%+S5nQ!#C?7N!sx%!#C?05!#C?-!s3&S5!#C?-5q!z0$oQ1nQ4rO3S5r!u$-!#C0%5!#C0'5s!#C05!|0&!#^S%5ueS5vQ5!#<,&|!#Bz2R!yT&12BS5wQ4}!~d&R!#Bw1SO2S5x!z#,y!#Bw'E!#Bw/5zQ4PfF!#Bw$5{!#Rj\0!#B=MQ1>Q44!#B&1!#a1$!zE+ffb!v8%|!uH&WO2S5}O2fKO!#[{-X!#:r,!#B$=!t$-_f[!xD%!s}$PO2S5~O2O2ei2Y3H1!#kb$Yi2Z3H1!#kc$Zi2[2H9!s2$[i2\2H8!s2$\i2]2H7!s2$]i2^2H6!s2$^i2_2H!#>'$_!s+$!#=F@!#=@Ai2`!#C%$!t+%`f0Q5=Q!#:#0Q5BQ5DQ5EQ5FQ5GQ5HQ5IQ5KQ5MQ5PQ5QQ5VQ5XQ5ZQ5\Q5_Q5aQ5dQ!}s%5gQ5iQ5jQ5kQ!|Q%5nQ5qQ5rQ5sQ!zN1!z3%!yf'!yU$Q!yN$p-!#zM+!yZ83!s<$!s+%!#z1$f2!#dF%3O2O4f1!s>'O4!#D-e!#ds\!#y~%g00W<S60!$I'%O2!#Z%%!#K-:5O6!#K',!teRE!s|;6!s|1HO8!#FKJi2a4__x!#Av$!$%4$Hi2b4__p!~\%b!wy4S!#eL+3O2S61!$8q$iQ61f6!#3h&f3!#G,3!#G36!$IS$H!s+$b!#G<$WQ1n!#5k%|!#M/%|fWQ5}f4fLfRO!|d%!~6J!#=s$~!#\h&Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$!}Bf!s+$`!#B'%=O2S62!#Y++>O2S63!ti&!#e>/000S64!#[I+3lO2S65!v-&jQ1kQ65!#Ee=@O!#Ee8!~a1!#E],PfLO2O2S66Q2s!t2,6O2Q4d!#5k5R!#;J%67Q2}O2S68!t722O!#Yv%!ub&FO2S69!#EP/H!#EP5!vH&CO!vE-DO2S6:Q5R!sO1!#EZ,F!#EZ2!#EW/5TO2S6;!z6->Q2_!#D$&!#E9+5J!#@u$6<!#E<'5S!#E'&TQ2d!#CH'6=O2Q5U!#=q+Q2g!sC'!z$'!s1$!#=s'Y!{-&YQ56!uj,Q5W!#CO&!#D3&!#DA,^Q1p!#Bk'6>!vi%6>!#DA/Q5[!sI'Q!#B}'2d!#BP&!#Ch,Q5`!s<,!sM$4x!#D`-!#CZ-YfU!xL%?Q4zO2Q6?!u_,nQ2oQ!s?&S6@eQ6@Q2_!#C#%!#CQ+P!#CQ/P!#CQ,!#B^%6A!v]0!s=$Q2jO3!vT,6A!v6%6!$8H'!#CH$Q!sh&BeQ6B!x9$!#BL$!#C3+5t!#By0t!#By-!#Ar%6C!x-2t!#Bv&!tP-C!tP&C!sg'!#Bp4P!|z+S6DeQ6D!#Bj45!#^\'!#B`+SO!#B`0!#JS,!#;r3fIQ2vO1!s`&W!s`2X!|S-!#7H1!s%-g00FZS6EQ32g00HOS6Fg00I;S6G!sD%]SS6H!s1$1G5!sZ$4g01GV!sD%^<S6I!s<$!$\s&Q14Q!s9&kO2O4S6JO3g00GfS6K!s[%1GS6LQ!s%Ig001fS6M!$eE%6N!s/%O1S6OO1S6P!s4'QO1S6RO1S6SO1S6TO2O3Q!u;'\AS6U!s1&jS6V!u$&60!s%~!s%~!s%$!$a;%6W!v0'!s$~!s$:S6XO1O2S6YQ!xJ$Q6SO2O3S6Z!w@%Q!w;$Q!w6+!$jw3!s%~!s%f7!uxE!s$sS6[O1S6\!|X$!vr&RO2S6]O3S6^!vu'!s?%Q!sJ,MO2S6_O3!s$%g00IdS6`O2S6aQ!~;$Q!s/,F!wc~!wc~!wc2!s%1!vP$!s$~!s$F2!vo%g01FL!vw$JO2S6b!wh'OO2S6cO3O3S6d!wH96[!|\%e!s?'!sc+NO2S6f!sc%g!sc1!sS/!xo$S6h!xO~!xO~!xO@13Q6X!wLF!s$~!s$$!xT&!w_'PO2S6iQ6cO3S6j!#9h&!sJ'Y!s/'i!wb$S6kO3!w~4fQ!xH%!x&%l!s/%Q6`O2!}g4!yN+!xP+gQ!sXAH!s+$IQ1>Q!$[9'!u2'LQ6T!$_E%6m!sW'!#7`'^!ye&!t$&S6n!t''n!#3O9i!s5'mQ6]!s_%!v'2!v?$k!sz-o!sq'o!#U?&!v$'!s$'!#UO84Q1>f4O2f2!s806O2f7!#UU+!#Uc$!#V%/3!sV07O2f5!sV/!#V1E!#T$9!#S}89O6!#V&A!#U|$5O2S6pQ!$P;+3Q60!{]$!#={%q!#V8,!#UuE8!#W\UCQ!$OC-S6r!$RGI!u#$60Q!tr%S6s!sn$!$>A&O8!t{Z!tNRWO2S6t!u90!tI\!#Z|CFQ3C!vF+u!$6}B!#[sE6s!#[\'!sS?6s!tJ0!uY_!$UZ86rO6!w=JGQ3Og00Z4!#G}$M>S6v!y^&6tO3Q6sO3!wO~!wO%A!z=,!%%9%!w\'w!tA+6uO8S6x!tQZ!#h`,!s_;!$[XK!xX$t!tq+yO8!v8~Q4R!yj'!tmN!$>$+!thD!vq\!|@/!uTWGQ3FQ!z'+4S!y~+S6z!ubI6tQ3F!ub/!udFy!sHC4T!uM`6pQ3O!~:,!srD!#3r86w!#:%::!#g$/6z!#g$$!s$9!$-cKai2c4__x!%/i$ci2d4__x5!s4$di2e4__x6!s4$ei2f4__x7!s4$f!#gn$!#gf8!s%0if7Q1mf3f!$+G$3U!#\7%8!$Y[+!s8&3!#]M,f7!#]y-!#h>$4!#_`,f:O2S6{Q1m!%2m$!#^v'!sd%5!sq%!$`u&!s<+2bQ2cf6f9O2f;!#[m,!sz%7!#Yw&f7!sv,!s@$6O!#cv&8!s0+<O2S6|!#b\'!#cB%!$Np&Q!tk$!tx+}!s<'}!u%$Q2cf;!$/R+f?!$/8463Q1iQ2UQ1m!sQ-!u>$?f=!#]c$47fE!sg%>Q2c!sl&!#k\9!s+e!#lF6c!s+$d!s+$e!s+$f!#l^4Y!#iV-1pf]!#`v%~!#`G$!#b}'hfdO2O2S7!$wO&YO2S71O2!#bL$Q70Q!s4$6~fYQ71Q70f<f?f@fBfCf5fGf3f1fLfMfNfSfTOG!{Z$I!#lC,`!#l',M!#lI,!#lU$MQ!$4H-`f\!#aO$c!t[&Q!$Iq%O2ei2g3H1!#yu$g!s+$!#n5d!#n%Ai2h!#xK$!#y]$!$gY$PO2O4O3O6i2i2Hu!s:$i!s+$Ji2j2Hr!s2$jQ3oQ3pf:O2g01;G!s2$Q2O!$`@&!w_&29!#n78EO!#n08?Q4@Q4AQ4CQ4DQ4EQ4FQ4HQ4IQ4JQ4LQ4K!$&`2A!#e$'!$&]8B!xl%2!#fb/72!#fb,!s3&S73!#fb0!s>$!#fb173!~,%73!#fb<C!#fb+74eQ74!$?U'2YQ6;!#fZ%2{Q69Q57!t>&50Q!$C0%fH!sb$fH!$Bu1!#tQ06:!$<[_O3O6Q3qf0O6i2k3Hk'!s>$kQ3wQ26Q3vO1O6!uL/Q3v!ue%:!s3+6Q3nf2!sM+3cO2S75g06QF!s6$_Q3b!$SO,!sL&iO2Q75O3eQ3ag05GJ!$hY&O6O!$Dg$JQ2@Q2KQ1kO2S76f0O!$$&$JQ4Y!u#%l2Hb!s9$l!t&$9Q1}!%1t,!%2F+:O1O2S77O4O3e!s<&GfCQ1HfA!%2f&4O2g06R5S78fFfEfD!sF1f?O8O6i2m2HmpB012mi2n2Hk!s2$n!%+n$!$l//!s/&!tm$!#;'$?!s+$1!%D23F!%NG$!%D,&S79Q1Xf>Q1^f:!%6='!sh%i2o1o!%:%$o01021112=00f0O!$,$$?!s+$o!sS$3!%M-$000S7:Q1Xf;Q1^f7g02c=S7;!%;-$!sP$4!sP%2?bS7<!%?@$Q1Xf?Q1^f;g03SB!$nc&S7=!sZ&R!s+$!$nF$<!sE'Q!se8TW!se,>!se@1;!se6Ul!se,?!seUWA!se,@!se@2?Q7:Q7!%B:$XfAQ1^f=g03XVf3!sK&4S7A!sj&!$$m$!s2%9!s+$8!sM,!sr&1>!s+$!sr-Yk!sr/B!wG'!s+$;!s+$1!sr3n0112:0108!x\$!%B['<12B122!s1D!%HG@Xf9g040=!%E;PSQ1Cg040iS7C!%E;%7!%Oz67DQ1CQ7C!%E;%7EQ!s%+!s>%!%E;$7FQ7F!%E;~!%E;'7CQ1UQ!%E2A!%Dt'!%D^@Mf<Q1R!%DZ$7C!%DZH7CQ1eQ!%DC$pB!%D=,gQ1hQ!%Bc%tQ!%B'6Mf>Q1IQ1!$Nn&3O!%TK/O!u[1vQ!%B%+xQ1!$t4$!$|X$M!#5q,Q1NQ2<!%U;/7GO2O3S7H!%AJ47CQ1~Q!%A3/2;Q!%?/;M!%>/'!t5$K!t5-2!|~%19Q2AQ2>g06SVS7IQ1!%>c$EO3!%>Q8Q3\Q3]Q!%#%8M!$~R'Q1NQ3s!t>,S7JO2S7KO3S7L!%#1'3_Q!tA%!#:A%S7M!%##8Q3gQ!$|0&7LQ7M!$|0&6T<!sl$KO2S7N!$|0+!${~'!t-&kQ!${k71pQ3mQ!${U>fWS7OQ3!$0w/!vk$N!uS/!$KS$7Q!vw$2S7R!${b3!${X-7R!tG$!${X<7OQ!$}G'!uQ%SO2S7TO2S7U!sn+f0!sm%!${M$7V!sq'S7W!uU,7T!$6B$!s:+!t0&!wU$X!sr/7P!sg,Y!sg-J!sg&YQ3}!s4%Q!$SH'!sm%ZQ1m!sN'S7[!$2+%9!$2+$!#M@&Q4V!$334>!#JJ$7\Q63!$3+/@!$QV67]!t%&;O2S7^!t+$!%:}&!%?l/!sS$_!$33/>!$Qg37`!$36/!$v1/!sF$aQ2_!%?Y&7b!$/K+B!$/K/B!$/K,!$j|%7c!$Iu,7dQ2g!s@$!$Kv$7e!#FC,cO2S7f!v]$c!$Ky&7g!$/W%!$v>%7heS7iQ7h!$uK-4!#NS$BS7jQ2wQ30Q2{Q4N!$^l~!$^l0!#]BCg01!#o?$3G!$tb&!#4''3S7k!#Z{-!$_[K!$_X3!yF%Nf!#70-2!#R8?!%7^%E!#IR$EQ5Jf1f@!$_[/J!#Hu,!$J@01NQ5A!t9/!#Ir$!$>_FJg06UJS7lQ7JQ3sQ25!%+el!$N7,!w^?7kQ3F!#lj+!%'5EmQ1Nf0!ug,f0!$5%%Ff0Q2}!#Fs%!%&w7mQ1NQ3Z!$3@,3Z!$xOIg00N\S7mQ1Q!%0-]!vD4!#sN$!vII!#m]$!#ez+!vI:Q2Mf!#K$$IS7n!u}62M!uhH!uXX!$p's~Q42!#h^KGQ3AQ!%2-'!$p:I7o!$p:'f1Q45O2Q1jf1!}B$!}f4HS7pf0Q4MfCf>!#T0=1j!%1j%!%1hH5O5O4Q1iQ7ZQ7[O2eO3Q7XQ26Q7JO1O6Q7S!#Sc%7J!%#4,7SQ7J!%#5&Q7PQ1!%#6,7OQ!$~}-1p!$}d$O2S7q!#<D+rQ3^!#qE$gUS7sf:O1Q7r!sx'V!sx,4XQ!s^,Q2g!#={$Q7\Q7]Q7^Q7_Q7`Q7aQ7bQ7dQ7eQ7gQ!#8r0!#8f'54Q55Q3Y!v]-!#\o$Q!v]'!$F8$AO2S7t!va;!%&s1!#:a,V!#Y~%VQ2N!#;N$!uE%qQ!#@6058Q2V!#@~-?!sM%!#[A%q!$kp'!s1$!#?I,qO2S7u!t2$!sK%S7vQ2O!w$,!%1e%Q4UO!#^+'V!s1+1p!$mL&!#>_2xQ2O!%WH&7yQ4aQ2RQ7f!sK1zQ62Q64!#?2/@!#?24{!$KB0A!#?22|!$ii/Nf!$hs$3ZO2S7}Q3[!xg&5@!$K@&AQ2dQ5@!sq$!vA%!s3+!#?A+~Q2g!s>'S80Q7tQ!$i7-!$O=%S81!wj%81!s6$!tj'S82Q5W!sL,3Q1mQ2s!$KT-2y!tH$!$n#$S84!vt%84!$ho085Q5[!sL,!#\V'y!$Mp$87!s7&68!$hJ-88Q5`Q!$PY&8!%F:'}!$Kf1!$m-&8:Q5L!sd,;!$h4&!sE'<eS8=Q8<Q2_fI!xD%8>!#C<+J!#C</J!#C<,!s2%S8?!vy-8@Q2g!s@$!#C<$8A!vx,8?!vm&!%`0&S8B!#C9%K!sq&CeS8DQ8C!#bO%O!$J3+!%%>%12BS8EQ4!%a4%fJO!$IT0K!v}/F!#bs,Q!#jq-[fW!u;%!sZ$LO2S8GO2S8HQ8GO2Q8HfA!#66/!~W2!t_$6>!#67&!$XSR!~x6!s+$XQ7lQ7qQ4VQ25Q7wQ7xQ7yQ!|Y+7{Q7|Q7}Q7~Q80Q82Q83Q85Q86Q88Q89Q8;Q!x8%8>Q8@Q8AQ8BQ!vn1!vZ%8F!#Fo_!$+>9L!#{#F!$,8+8I!#;z,8I!#FMX1if2Q1m!$k<$!xz$f1!%#0/!#FC5!zK%HO2Q8G!xZ%!#f5$!#8396>Q5^!xZvmQ1Qf;Q1n!xY<2_!#L:&8J!}G,D!}G0D!}G'4]!}=/KQ2g!sB$!}=&LQ1iQ4^Q1mQ4]!}5+M!}5&!${<%8NeS8OQ8NQ2_!#4E+PQ2HQ87!$[+'67!tO&2}Q68!#6b$!#4<%!tP/QQ2g!#4T+RQ2~!~h-:!~h&:Q3!$T>,S8SQ5W!#4H+TQ1m!$zi%!$[,'JQ5O!#6L$5O!#6L1UQ5[!$z@'8VQ6<!u$'=!#6>/WQ5`!$]3'8X!#99&T!#6>-5YQ53!sY,Y!#63&!$y>%8ZeS8[Q8Z!|g4Q!#FM%!y]1!#FM&!yUn!yJ:8JQ8KQ8LQ8MQ!x:%8PQ8QQ8RQ8SQ8TQ8UQ8VQ8WQ8XQ8YQ!u<;oQ7p!|;'fLO2fLfG!#5j?!#rT%!u^r!#EL,uQ7vO2eO3!#p\%jQ!#\O$!#D?$O2g01:d!#wl$!#CwX!#8z%3WfDf?!ub>4a!#CtIO6g03P0Q2NO1g03PN!%{R$Q7Q!#rd$p3Hm!#Op$pQ7UQ26Q7T!#te37TO!#te+!s3$!#te17MO2S8\g06UoQ!#te;7NO2Q8\O3eQ7Lg06V^!#a6&!#te,!#tZ5!s3$!#tT&7H!#d~,|Q!#tF5MfAQ7GO4O2Q!#t=-!s=%!#t9$pB012!#t9$!#t,21!#t,C!#si&7C!#si3!#sdN!#oD%;Q7Cf7Q!#sZ4!#rn17Cf;Q!#sHO!sX%!#s;N!sX%?!sXT!#ryQ7Cf=Q!#rjZ!sc%!#r[~!#r[G!t&$301!&:0/1000!tT%>!xx/012=01!xx+>!xx%!{6&1Bf6g06Wnf4!u0%!#nJ+f3!sD$f2O2!s/%1!$,+$ei2q3Hkn!t8$q!vc-B!w@%i2r2!sD&ri2s4base!s4$si2t1!#@Z$ti2u4segs!s4$uo").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#-Hvp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g01j?S10g01@<S11g00_^S12g004DS13Q!s%1g004iS14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g01kSS1;Q11Q12Q!sM%O1pB1000S1<Q1<g06YBS1=g06Z\S1>g06[cS1?Q1=g00;fS1@g06\OS1AO1g06]hS1BQ1B!sy'!tA$CO1S1Dg00DYS1EQ1;Q1D!sT$_@p,4segsg00d\S1FQ19g06`BS1Gf7O1O2O2g022US1HQ1Df0O2O3Q1Eg00CYS1Ig06aUf1O1g00aPS1J!sD$Q1;g020^Q1?g000OS1KO2S1LO1S1Mg06bUS1Nf2O1Q1HQ1Lg0237S1OQ1?Q1Kf7g003fS1PQ!vZ%QO4!tD+6cFS1Rg06d^S1S!u2&f8f:f5O4g06f5S1Tf7f6f4O3O3g06gMS1U!sO'=f>f7!sO$hkS1Vf?f>f=f<f;O5g02ZhS1Wg06jPQ!xJ$W<S1X!xA$!x9&YO1S1ZQ1:O2S1[Q1[g00MaS1\!uj$>f=g06k<S1]f0Q!vi$Q1Gf>O1O2g06lJS1^fAf@g06mhS1_!s@$3f?g06o<S1`fAg070eS1a!sZ%O5O3Q1\g072:S1b!sE$3VS1cf>O1f0!sC'4kS1dfAQ!sw&2g01oBS1e!uj'!t@$76HS1f!sG$4O2O2O2i204regspB0120Q1WQ1>!s%$\!w/$77]S1gQ1>O1g078eS1h!sw'>O2g079aS1iQ1>f0O2S1jO3Q1VfBfAf@f<f0O5O2i213ms'!t/$1O2f0Q1[Q!vJ+?Q!vE1@O1O2Q1^fCfBQ1_!s6$3fAQ1`fCQ1a!sF%!v1&Q1bfCQ1cf@!v#+Q1dfC!s^'2Q!uu,!su$f!s=$!up&!tR,@Q1]f1!tR,A!tR'D!sr%A!tR$BQ1`fDQ1a!sF%!tR-DQ1cfAO1f1!tR+D!s^'!tR/!su$f!s=$!tR$!w42Q!w/&Q!w&,BO2Q!vs'FfEfDf@!vs%!vl/!u:$BQ1]f3!u:,C!u:'FfEQ1_!s6$3fDQ1`fFQ1a!sF%O5O3g00b0S1k!tU$]f4!si,D!si'GfFQ1_!s6$3fEQ1`fGQ1a!sF%O5!u6'bfHQ1cfEO1f5O3S1l!v%&HQ1_fE!v%2HfGQ1f!s=$4O2S1m!v+G2!v+-JfIfHfDf0O5S1n!v/,!#62$i222m!{:%!xV%bfGQ1cfDO1f4!wk+G!uL'!th/!uc$f!s=$4!y=+lQ1m!tnDQ1]f7!v],G!v]'JfIQ1_!s6$3fHQ1`fJQ1a!sF%O5!uJ+n!xD1bfJQ1cfGO1f7!u$+KQ1_fH!u$2KfJQ1f!s=$4!t~&dfLQ1_fI!sP2LfKQ1f!s=$4!uEH;!uE,K!uE'NfMQ1_!s6$3fLQ1`fNQ1a!sF%!uE-VfNfMfLfH!zo5dfN!sh'!tl/OfNQ1ffL!tl%?!tc$MQ1NfG!#8p&Q!#8k'0Q!#8^,Q1RQ!#8T+1fOfJO4Q1TfLfKfIO3O3!ucHA!uc,Q!uc'TfSQ1_!s6$3fRQ1`fTQ1a!sF%!uc0TfSfRfN!uc1i232HspB1123i242Hd!s2$4fKQ11Q1ZO1S1o!#=8&!#>t$YO1S1p!#9^$qO1S1r!u~,J!u~4g07:iS1sf1f0O2!v2<Q1sf2f1O2fRfM!v9%OfNfLO3S1tO3Q1^fVfUQ1_fSO1O3S1uQ1<Q1`fWQ1afTO1O2S1vQ1;Q1:O1S1wg07;US1x!w:'XfWQ1ffUO1f8O5S1y!xE-XfWg07=5S1z!sJ&O1O4S1{Q!s7%V!uc%|Q1@g01l5S1}O1g02JSS1~!u=$B!s+$RQ1Bf0f0fSi251si262ssi273scsi283scrn0112500023012612712800i291e!wZ$9S20Q1Tg07>LS21fWf7g02`WS22g00d2S23!xp$!#A6$0hPS24g032?S25Q1qf6O2Q1P!wr'X!#>P&26O1S27O1S28O2S29O2O2O1g00R_S2:Q1GfWO1Q1QO2S2;O4g00:ZS2<Q1AO1fRO3Q1T!yX$QO3S2=f4O6!x1$BfR!s9%>Q!v%&@!sY$!v-'!s4%f0f1Q!ss&!ux:!us'?Q1TQ21fXf8Q22Q!ud-Q24Q!uZ%7O2Q!u=%@!u=%Q!u8%X!u8+AO4!t>'fS!u3%UfTfRO3S2Bf5!u3&!ty&!sO'TO3S2C!u>'=!u9'=f0f2g07?_S2D!t8&Z!t8+EQ1I!y-%mmS2FO1g07A9S2GQ1Zf:g07AfS2HQ1Zg00:<S2Ig00ToS2Jg07BIQ1ZQ2IO2dO3S2KO3S2LQ1cfZ!sm$BlS2M!s5,DAS2Nf:O1!v6<9!v6+O!v6%S2PO3n010!s#$20001Q1_!u4%f!s}&ETS2Q!s9%afZO1O6!wh91!wh%!we&Yf9!tU<8!tU+R!we0Y!vS+SO4S2T!w?/Q1TfVfUfSO3S2Uf6!wh&=Q2TfV!#35%=Q21fZf:Q2PQ2EO4fWO3g00noS2V!sD&[f;!te<:!te+W!te0[!te+XO4!xf$!y15XO3S2Y!{X&XfWO3S2Z!#7YGO!#7Y+_O1O2S2[f;f`f:!#7B'S2\Q1Vfbfaf`f3!#7E0!#>j$!#>p&:3s!#E|%:S2]!tv7!tg$^Q2V!s@3!}N,!#K%'_f`f0O4S2_!uN&Y!u]%`!uNHP!uN,`!uN%af<faf;!uN-bQ1VfcfbfaQ21f`f@!wb<?!wb+c!wb0`!wb+dO4!v97i2;3HscpB112;!sA$7!uY-^f_!uw'O4S2eQ2Zg03^iS2f!uX,!wE-Q21f_f?!tu<>!tu+g!tu0_!tu+hO4S2i!tx/Q1]Q1IQ1[Q!~r%>Q!~G%jfNg07FiS2kfNf>g07H8S2l!t;,=!t;+mO1S2nO3S2o!~'00g07IFS2p!wR,^!wR%q!t]&rf:f_f9O5S2sg03>cS2t!xA<NQ2q!sV'O2S2uQ1iQ1>Q2s!#=H$V!z`$_Q21f^f>!vC4mO2O2S2vO1S2w!v7&^!v7+xO4S2yQ2sO5g07J!wi+!tC,fWf>f=!~d$<O<Q2fQ1[!#NG-!vg3?Q2H!#6>$Q2JO3S2zO3S2{fOQ2kfOf?Q2lQ2gO1!#5X10Q2pQ2[!te&|!}C'!#OK0Q2i!#B>&bfaQ1_!s7$S2}O3f`Q1`fbQ1a!sK&!#M},bQ1c!s<$!#OR,bQ2}!#Ds/!sw$f!sc%!#OO%!#R9&!y=1!uF$~fNQ!xe3S30Q!x6&!v4$30Q!xX,!s7&!u@,y!y%$31Q1^!{J$1_!s:$S32O3S33f_Q1`fa!uF$!sQ&4!uI-a!uI$yO1Q3!uJ,aQ32!uJ0!s~$f!sg%!uJ$S35g00oKS36Q1w!tv3O4!s5&31Q33f_O4f9Q34Q36Q1<!sV%!#\H%37!s_-O3!s]/O3f_f_!sZ'<Q37!sZ'8!sZ+O2!sX+O2f:Q33!sV$:!sV$8!sV'9!sK%O1S3:Q3:Q2rQ31g009=S3;Q1:Q39!sQ'<Q3:O2g07KgS3=!{I03>!wX$!se&O3eO8Q3;!t8$3O2!s3'f_O2S3?!s5&wQ34!sB$2t!w3&IQ1@Q2FO1Q2~Q1c!t,$!#>D$!s0$Nf>O1Q2w!#=m3!wd01_!~g&3@!wk4!s@$4S3AO2S3Bg07M9S3C!xV$f^O1fNf>Q2nQ2wfFg07NYS3DQ2mO1!uS&!~K&vO2Q2nO3e!s=%g023WS3EfaQ2w!sA'!uM%3@Q3AfBfAO4S3FO4Q35eO4!s$%i2<1H!{c$<!s+$;fXf0fPO7!s:%fXf0O6!s2&0O1pB2!s0:i2=2fk!s2$=i2>3H!s3&>i2?2rv!s2$?i2@3mem!s3$@!s|$3!s+$4i2A3imm!s3$Ai2B2rd!s2$B!#K{&oQ!#LSCP9S3G!#LSB3G!#LS0tO3Q!#L8%v!{]$yQ1{Q1|Q1@Q1}O1!#Eb&BQ20!#BW%Wf7!#6x3:Q29!#I8%!#3V$O1Q2;!#G%,RO3Q!#I'%!#Hw3!#H@?:Q2@!#H$%!t$,!#H'2!#Gx%!#Ga:Q2DQ!#GM&!{@&!#Fc&Q!#F^'Q!#FY9:Q2O!#H?%!tO'S3H!#FS@Q!#FNi:Q2R!#F6%!us,SO4S3I!#F9/!#F-/3I!#F-43H!#F-'Q!#F%?:Q2W!#Ei%!t@,XO4Q2]Q!#C]@2_Q!#C?1!#B\E:Q2c!#CG'!t='!#BG9!#B@/2eQ2ZQ!#A{Q:Q2g!#G,'!t<'hO4S3J!#Af9jfNQ!#AT'PeS3KQ2qQ2mO2S3LO3S3M!#=p2!#@~+3NQ!#@y0!#@]'3N!#@]G:Q2m!#B0+3OO2S3PO2S3QO1S3RQ2xO4S3SQ3NO5g07R5!#@`_!#@E,3KQ2[Q2gO2S3T!#@K4!#@@:3J!#@@13JO1S3U!#@@/!sK%!#@@23J!#@@13U!#@@6!sc$!#@@7~fNQ!wS3S3V!#@30V!#@32V!u3-S!w+%W!#@3,3SO1S3XO3S3Y!#@3,!sQ'Z!#@323SO1Q3V!#@3-X!#@36!sg$!#@3%[Q!#@-/V!#@-0VQ3WQ3Y!#@-&Z!#?R%!#?z%V!#?z-!sQ&!#?z/!#?n%V!#?n+VQ3W!#?n$Y!#?n%!#?b%VO1S3\Q3\Q2r!sp$;Q3<Q3\O2Q!#?=/W!#?=/Y!#?=$!#?3,Z!#?3U3R!#?34VO3Q3BQ!#>V23LQ3RfFQ1k!u2$PQ1:!tk%f0Q3TO3i2C1b!y1$Cg01C@S3]!sO$LQ3Pg07SI!#Ag&2mO2O!#l7&3QO2Q3DQ3OO1!#6F%:Q3EfaQ3RO2Q3L!uk&FO4Q3[!#>{'!#>vf!#>p$!#>i$!#>c$!#>\4!#>U$!#>O3!#dA$XQ!#d9%3^!#AY%!#>a<T\S3_!#>aC_!#>ak;O1!#5%2!#`u%25Q3^f6!#7,%2!#>hZA!t/8X!t/+7!t/6!#>oJ!s}4Z!s}+9!s}'S3`!#?=MEO1S3a!#6O3!#>ykS!v+8Y!u,+8!v+,S3b!#?$=b!#?$5aQ3`!#?$:X!tG8[!tG+:!wM/!#?/kd!tD8`!tD+?!tD,!#?6lhO1S3c!tF6_!tF+>O2S3d!y7'eO4S3f!#?FCQ2rO3S3g!#YU3UHS3hQ2q!t'&=O2S3iO2S3j!#?P+k!#?P;k!#?P;xO1S3l!u?6^O1Q!t0%mO2S3nO2S3oO4S3pQ3kO5g07VU!#?Pj2|!{t43hQ2[Q3dO2!#?M:f!#?M2fO1S3q!#?M0f!#?M7f!#?M2q!#?M7f!#?M?!wj2S3r!#?M0rQ!wb,!s7&!u3,p!#>z$s!#?M-pO1S3tO3S3u!#?M-!sQ&v!#?M3pO1Q3r!#?M-t!#?M7p!#?M+w!#?M0!tq'!#?M%rQ3sQ3u!#?M&v!#?M0!sS%!#?M%!sQ&!#?M6rQ3j!#?M%rQ3s!#?M$u!#?M0rO1S3xQ3xQ3j!sp$!#?M$xO2!#=i&n!#=i-!#=5%eO2O!#;R$CQ!#=g$!s?&oO2Q3nQ3DQ3mO1O4Q3jg07WlS3y!{1/!#=j+jQ3s!#@P/u!#@P3v!#@PVl!{-5r!#@P82rQ3lfF!u>&2!y2'2xO2Q3>O4!#?d/lO2!~w$!#?d+w!#?d~!#?dN!#?g&27O1S3zO1S3{!#?e+L!#?e6Y<S3|f2f!}:&!#?g;|f3f2f1O3fTfO!#|y$QfPfNO3S3}O3Q1^!#|;$_fUO1O3S3~!#|y%YQ1afV!|E$40!{U$!#|l'ZfYQ1ffWO1f:O5S41!|>-!sB$z!sE&O1O4S42!s7&XO1O1S43!#@{&g07YhS44!sa'\f[f0g07[LS45Q1cfYO1f7O2S46f!#Dy/\g07\aS47f0Q46O2O2!s<$!s2%3Q47f1Q!sh%ZO1f8O2S48O2Q2FQ3;Q2F!w=%EQ2FQ47f2!sQ&[O1f9O2S49O2!vr$2F!sK,4!sK&]O1f;O2S4:!sK&!w6%2FQ1Rf1!#?%%_f>Q3cg00N<S4;g00fWS4<Q2:g05g<S4=Q19!tR$25Q3zf<O2S4>O2g00^]!$=M,4?!s:$3I!#~@&!s=$!s3$8!w]%@!#Bj/ZO3g07^9S4AQ!s%4i2D1xi2E1zi2F1ni2G2opi2H1ai2I2sxi2J2loi2K1ki2L2i0n0112D00081112E1012F3012G12H12C!s1D4012I12J12F129!s4&K12L12FQ1Tf[fZfXO3S4B!vd&!xH$bf!x;&b!w7&_O1f=O2!{B%!#twEQ!#8m'fa!vC%Cf;fb!#wG-4DQ1Vfdfcfbf^f0O5S4E!$/i-M3HcepB112M!$/p&N2Hg!s2$Nf1Q1K!y-,5!tu&^O1f<O2O2S4FQ22f0O1!}C,!y'-Q4;Q!xy$Q!xt%1O2Q4>O2Q4?O2Q!x?5Q1T!{}$YO3S4G!vH/cQ22f2O1!vM%c!tV&`O1f>O2S4HO2S4IO3Q!$-Q8]!$'>?!u%&a!#DJ%:!vl&!#j7$4JO1!u=33!{3+!tK$K!uG:\!uG%^f]f[O3S4L!~5+Bf\!s9%M!#Kl:bfA!t[,b!t[+N!t[54!t[+?O2S4O!t[:]!t[%_f^f\O3S4Pf2!$+w8^O3S4Q!#LK<!tM26!tM+AO2!tJ/S4R!#;H/GQ1ZfCQ2KO3Q1cfd!#;R'!s0$NfCO1!uh,d!uh+SO1S4T!#Lg6!sJ$f!se%Q!s4%afd!#LgJcfB!t=,c!t=+U!w#55!uX+@!uX1O4S4V!vV/Q1Tf`f_f]O3S4Wf3!#M+'4Vf`O!#M+,dfCQ4TQ4RO4fa!#M+-efD!td,e!td+X!td57!td+B!td3!$+59b!tP&BfbfaO3S4Y!#3iGY!#3i+i!#3i$ZfCfjfB!#3i,[Q1Vflfkfj!$+2>!s:$:!ti7!uz'!$'}Cifjf0!#@w%Bfc!uJ%!u;FZ!u;,jO1O2fDfkfC!$>`/mflfkQ21fjfI!wJ,j!wJ+\!wJ5<!wJ+GO2S4]!wM&S4^!{h&_!#PME!uS,hfi!uq'O4Q4Y!#Pb/!w&-Q21fifH!ts,i!ts+`!ts5;!ts+FO2S4a!{$3b!$'v>G!}f$fXQ2kfXfGQ!$'4-h!x|%c!tI&dO3S4e!#Q:3_QS4fg07`_S4gfX!tS%h!t`&EO2S4iO2S4jfBfifAO5S4!#QH2!x70XQ4c!sQ'O2!#Qa%4!#Qa'kfjfiQ21fhfG!v>,h!v>+lO1S4m!vA3:O2Q4i!#4k0nO4S4oQ4!#Qm$al!wk'!tO,fafGfFfE!~Q$DO=!$'{DHQ2zO3fYQ2kfYfHQ2pQ4Z!th$!#5634fQ4gfY!yo%pQ4aO2!}+'!#R214b!#R2&lfkQ1_!s7$S4qO3fjQ1`flQ1a!sK&!#Ot,lQ1c!s<$!#R2,lQ4!#R20!sw$f!sc%!$'s<G!$'s$4rfXQ!xo3S4s!#R?/4sQ!xY,!s7&!u@,o!yh%tQ1^!{N$1_!s:$S4uO3S4vfiQ1`fk!uF$!sQ&w!uI-k!uI$oO1Q4s!uJ+kQ4u!uJ0!s~$f!sg%!#R?$4x!#R?/!tq+!#R?$4sQ4tQ4vfiO4fAQ4w!#R?/!sS&O3!sQ/O3fifi!#R?/!sN$!#R?$!sL$O2fBQ4v!#R?/4sO1S4yQ4yQ4jQ4t!#R?%4yO2fPfFO!$$S&4hQ3Efk!#A9%hO1fF!#D`&!#Re$Efl!sC&iO1fGO2O2!#Rw'Q4gfZfHO2S4zf0!#Rx&f0!s\%22f;!vw%{f8!#KI'4pQ4{!t,+!wu$f<!sz/!s9$g07c?S4|f0!~;&!t3$}!tL%!xQ$!}+2=O2Q4}!#4=/!#TY+!t:-Q4^!t;4Q4|!tW&!sl'!#Kg$!sd%g07dQf<Q4]!tJ,_O2g07eeQ4^O1O6Q!uu$6i2O3Hg!#R0$O!s+%!uk'j!s`'nO2!$+Y'!w`%!#U\-4v!$/E,i!s2+wQ4w!#Uc,k!#AA-4r!x#&!#A7%!s0$!$SM$4m!~h5!{3/1_!#6u&~!{:4!s@$4S50O2Q3C!{u$!y4$XfGQ4dQ4mfP!#V8%4d!uR'lO2Q!$2$$!#5z&!#VD-kQ4mO2Q4d!$/6'4~Q50fLfKO4O4Q4x!#VP8bf0fZ!#VP'b!#VPL012M!s+$!x7%N!s+$Ef0O1g0000S5!{j$2FQ4Fg02c=S5!#KB04AQ!#JU25!#JU&4I!#?K%!sM$1RQ1Rp-0f0g00[;S53g00Pe!#JF9S5!uW%9S55Q2JQ!#IA%53g01g5S56!#?kGS!#<&+c!x3$57f=fdf<!#?n/ffefdf`f0O5S58!#>y+f0O2!vF@F!vF%2?bS59Q2F!#U$/9!~p&bO1f@O2S5:O2S5;g03SBS5<!#YP&!vh0WO3S5=!vk,gQ5<f4f3f2O3!#NF$g!s|&dO1fBO2S5>O2S5?!w//!vO%1Tfbfaf_O3S5@!vZ&Q!vUJW!vU,g!vU%AfAfhf@!vU0jfifhfd!vU%B!vU7S5C!vX5i2P2e!sS%Pi2Q2e!#JD$Q!s+$G!#\_'!vo2!vW$TWS5D!vW-!vI2D!vI-!v1$!tM7!tG%!tA7g02FLS5E!tF5UlS5F!tF=F!tFaQ!tA7WAS5G!tA=G!tAb1IQ51Q51!zp0;Q!yd%Hg03XVS5I!#`h$f0O4!zd/5@O3S5J!t^,iQ5If5!t`&4!zf%i!zf&fO1fDO2O2S5K!~l254i2R2e!#Kk$R!zr&dfcfaO3S5L!zr:!#Lh-f!$dx2O2S5M!}i@9!s+$F!s+$J!s+$!u\-!v5&1KQ!#5M'!v'$YkS5N!v'0!uu2N!uu0!u`1!}E%!uF-!toAFi2S1i!s1$S!s+$K!tt3n0112901!#^w&112F31!#^a+!s1C41!#^w/1!#^w&S12Ff0f7f2O3!tq$N!s+$9!s+$M!#hKLi2T3rs!~4%T!s+$B!|q,7gG!#h_/1XQ2!$~B$5OO!$%H,NO!#ha5h9S5P!wu/!#hc:5P!wU%f1O4fVfQ!#he$SfRfPO3S5QO3Q1^!#gp$_fWO1O3S5R!#he%[Q1a!$?g$S5S!#he0\f[Q1ffYO1f<O5S5T!#>P,!sB$z!sE&!#>U$U!s7&Z!uV%V!$&b'!#|l;5O!$&D+Q1KQ1I!uQ$Ig07heS5Wf;Q4gfM!#MU$gfMf9O2O3f0O3S5X!sT+Q5Wf=Q4gfOf<!sO%Of;!sO'!#ckI4Cf9fbf8!#8@/dfcfbg07iTS5Y!#p}%Kf2f5Q4Ji2U1t!zY$U!#B#&!}H$!$lk/V2HtpB112Vf1!tz,<Q4gfNf;!tz%Nf:O2O3S5Zg00D9O3!#TC/!u$;PQ2af8faf7!#Xs+5[!$#p+5Yf`f4O2S5\!#T+1fO!#zd%!wF%:O2S5]O2S5^f7f`f6O5S5_!#S#>OQ2[!sQ'O2S5`!#S&%5_!#S&&!$#~$5Yf_f3O2S5aQ5_O5g07j!$wp'!sk,fX!%&X$f:fWfVf9f0O?!#RG7fP!u/$a!u/&;O2O2!uy'!#Qh15\!#Qh&cfbQ1_!s7$S5bO3faQ1`fcQ1a!sK&!#OE,cQ1c!s<$!#Qh,cQ5b!#OD/!sw$f!sc%!#Qh/fO!#Q>+5_Q!$bz/Q5!#jZ$5c!#~X,5aO1S5dO3S5e!#~[,!sQ'f!#~^25aO1fOO3S5g!tk&bQ5dO2S5h!#~d4!sl$4S5iO2S5jO2!#Q7-fOQ!x[%O4!s4&cQ5ef`O4f6Q5f!#Q5-!sQ&O3!sO-O3f`f`!#Q3-!sL$O2!sJ'O2f7Q5e!#Q1-fOO1!s,'5^Q5c!#Q1%!s9%O2S5k!#NO/!$-4+!zZ%lO2S5mQ!#|k2f4!#|j9!#3x$5mO2O2Q5mQ3DQ5lO1O4Q5^Q!#|m$!t''!#Q;'!tf$!#N7-5e!#N7,`O2S5n!#N:'5f!#N:&5gQ5jfG!s1$hQ5ifCfB!#Kz&!#K~'V!~\'ZQ1J!~A2!}m3Q2!xC$o!}n52|!}Y,p!}Y2!}=,p!}=5Q2hO2S5qQ5p!}>$lD!}>a2pQ2a!#^/$5r!}:;!#Y7$5s!}=/oO1S5tO3S5u!}@/!sQ&v!}C4!sV$w!}F1t!}F8!#Yd%S5x!}I:p!}I3q!tC%y!}I/qO1S5zO3S5{!}I/!sQ&|!}I4q!}I'}!}I,zO2S5~!}I6q!}I$60O2S61!}I4!xK%!}I+yQ5{!}I'|!}I22|!}I-yQ5{!}I82|!}I+y!}I%{!}I;2|!sn$k!#TX%!$k6&!|#&!sD$!|#0{!{c$!{u/|!{u+}Q61!{u&~Q60!{u9n0112C01020101!#TO$012V!s+$U!|8$X!#=P:5`!#=7'!{H-!#=2&3Q2h!#=,@!#j@,Ug07m`S62f2f;!$#x,:O2!s4-9O2S63O4Q1;Q1IO1!uj$!s1%f!x;$!#Ww$!sC&62f3f<!#ze,;!ss+^!t%%S65O4!{:%;!#@S&!sc,5f>!#yr,=O2S66!s7-<O2S67!sf'!#D6$!sl%!s/+!ti&!#E#$I!tq%8!sC1Q62f6f?Q47f!t''a!#{0%69O2!s>3!tT$:O2O4S6;Q68g07o<S6<!sj$69Q6:O4n1!$$o&210!wE$!s85Q1TQ5Yfb!wt&0f6Q4N!wt3!#yG0@!uR%g080VS6=f\O1Q4A!so&c!so&1f7Q4U!so3g00FZS6>Q1Ag081lS6?f1fA!uN&c!#WN%6@!s7-?O2S6!$_g,O3g083ES6Bf0g084]S6Cf^O1g0864S6Df^O1O3O3i2W5dirs'!uj-002012U12W!v#64L!#EqISQ57f;fd!$&O-6EQ!#ZV-!$&3&X3Hdb!s3$Xf1!yo5!wr-Q68!yT,!wY01!wY8S6F!w\04PO!$%?:_!$%?C!w~-2!w~8!#{7/4Wf0!$$b'^f]O3S6G!$$b75Yfd!s~&3f8Q4S!s~<_O3Q1Tfaf`f^O3S6H!$%m'!#y+1`!u],!$$54!t9%5f:!#@<%f!#rb&6I!tH1S6J!#Uq%Q1_!s,%f!s,$2Q!s4%aff!$#;<!vX1e!tE&4f9Q4X!wn5K!u205@!$&b'=Q6K!#}7'=Q5YffQ6JO2fc!#~\'5Yfg!t,&6f;!uL&g!uL+L!vn4!#~D8dO3S6M!wx&dfcO3S6N!{RH[!#_n+kO1O2fCfl!#~D-6OQ1Vfnfmfl!#~DXc!#~DJkfl!#~D,efd!}dJ\!u8,l!u8$Dfm!#~D1ofnfmQ5Yfl!w2&;f@!w2&l!w2+P!#:aK!#}{4jfk!#}{,6Nf=f9!#qo+m!#5D%j!#qo$S6QO!#oa'IQ5WfIf0Q4gf[fGO2O3f:!#p?1!si2FO2S6R!si3Q3Efn!sL&kO1fHO2S6S!#pO$!sx,g087KS6T!u/'mflf?fHQ6QQ6Rf9f@f8O!#sU%FO2fRfF!#pf$gfZfG!s7$GO1O6!v5&!#m1&df0f\!#m1'd!#m1O!tg%X!s+$Uf0O1!#6A14f=!uL&_!#<y$!s4-;O2S6UO4g00L\S6V!s[$!#=:A!#>-'7f5Q66!#<g$5Q67O2O4Q68Q6<!sF$66Q67!#<Q6!~t&!#WA&0f5Q4J!#5N;\!#<?,Q6=f[!#<:'6FQ6>Q1AQ6?f1f!#;X&b!#;X&W!s7->O2S6X!#;i-Q6Bf0Q6Cf]O1Q6Df]!#;Z$!#;QJ1Tf]f\fZO3O3Q6!#B9'Q!#B537f@Q47f7Q6W!vH%7Q6X!$XO%!#B&89fB!#nY-dO1fAO2S6Y!sf%!s>/@O2S6Z!st,!#B8@!wa%:fC!sh&e!#n]%6[!s7-!t9$\O4S6]!x$<f!x$+:Q!#9-2!x$-a!x$2`!#A<-!#7[&1f;Q!#7L5!xG-E!tl&g!#ht$S6^!s7-CO2S6_!xG8b!xG%b!xGQ5@!#64IWQ5Af?fhf>!#6$+!#pp-!#@o&Y4Hdb!s4%Y!#@p6!wV$7f:Q6[!xO%:Q6\!|Y&!#@~1!w>'1!w>8S6`!wA1Tfcfbf`!#tm$!#A-7c!#=TF!wp'2!wp9!tA'bO3Q5Lf0O6Q4Y!#@z:h!sr&3f<Q4l!sr<c!u5%efdfbO3S6af1O6Q6M!#@fD>Q4\!#@W2b!#8F%Q1_!s,%f!s,$2Q!s4%afj!#@WJi!t6&4f=Q4`!wG5c!#?6-Q1Tfffe!#?2$d!#@b-cff!#@b-jQ6bO2fg!#@b-!$%P$Kf6f?!#<V%k!#<V'e!#@bIhO3S6f!#>M%hfgO3S6g!{BH_!#>P+oO1O2fGfpfF!#@b,hQ1Vfrfqfp!#@bXg!#@bJofp!#@b,ifh!}TJ`!u8,p!u8$HfqfG!#@b/sfrfqQ5Yfp!w2&;f!%NI&p!w2+i!#@b]nfo!#@b-gfA!#@b-q!#4t%nO1fKO2S6jO2S6k!#?z/M!#@e$_fK!#@e:!sl/JO2S6lO2S6m!sl1Q3Efr!sO&oO1fLO2S6n!#@h2!wW$!s{'7fCQ!t`%o!#A^1M!$5+$!sv/!u5$p!tq2!st4!th$q!st3!sr&7fDQ6n!$3v&!sm-!#BH+qfpfCfLQ6oQ6qf9fDf8O:Q6mQ!$[B+!sI$Q6lfDO6O6Q6k!sB5j!sB&4gf^fJO2fVfJ!#C$&^fK!s7$K!#C$5hf0f`!#C$'h!#C$UY!s+$!#C$68fAQ47f8Q6@!#8Q$8Q6A!#8Q$!#Bp:6<f9fBQ6YQ6ZO4!#M~10!#M~7!}3+`!#=-1_!#B0+`!#<g-D!xQ&f!#<V&r!s7-BO2S6s!#<g7a!#<g$a!#<gP6HO3Q6]!#B$:<!}U$6rQ6s!#Ar;<f=fF!tr&hO1fE!#Fj'h!$$p%!#A^6!$_X$5Yfj!v]+!#9<4!v]-e!v]2d!#@e-!#7^&1f?Q!#7O5!v|-IQ6S!tl&k!$?6%!vk7f!vk%f!vkR!#Ob2!#Q<-h!#4r3123i2Z4Hdb3!s4$Z!#@74<f>fG!t~&i!#MZ$!s4-E!#@?8!vp'1!vp8S6t!vs1Tfgfffd!#@?=g!#=<F!wJ'2!wJ9!tA'f!tA%hfgfeO3!#ZO,f!t\%!#@P8!#R_&3f@Q!#RP4!#;#/1TfifhffO3S6u!#@P$f!#@PDB!#9z%n!#9z%!#@\2v!#8=%Q1_!s,%f!s,$2Q!s4%afn!#@\Jm!tB&4fA!tB&m!tB8O2S6w!#?<-Q1Tfjfi!#?8$x!#@h-wfj!#@h-nQ6vO2fk!#@h-o!tD&6fC!tD&o!#<\'y!#@hIl!t3&BflfkO3S6z!#>SGc!#>S+sO1O2fKftfJ!#>S/vfuft!#@bXk!#@bJsft!#@b,m!uD%!u5Fd!u5,t!u5$LfufK!u50wfvfuQ5Yft!w+&;fH!w+&t!w++{!#@b]rfs!#@b-zfE!#@b-u!~q&rO1fOO2S6|!#>,1Q!#@_$cfO!#@_:!si/NO2S6}!si3Q3Efv!sL&sO1fPO2S6~!#ZF593!u+'uftfGfPQ6|Q6}f9fH!#ZC&bfNO2fZfN!#>A&bfO!s7$O!#>A5lf0fd!#>A'l!#>AUZ!#>A9<f<fEQ6^Q6_!#>36!#9c,c!#=B+t!#9D-!#\o%!#997e!#99$e!#99=Q6aO3!#:k&!t>$!#s8%!s1%!$uB&!s@'6=fe!$,H&@!#8x&!sB,g!sB'!u50f!#;m,!~c'1fCQ!~T6!uO-MQ6nQ6p!uO8j!uO%j!uO@x!#;P2!#L&,l!{`1S70!#;S&[5Hdir!%zc$[!$4v%!uW,f!~>&!wl/4AQ6u!$>R46xf0!$@r'70!$K51!y,%[!v+$!t,&!t81!uY$>Q1I!$Jg1!ve%!#L$&2fDQ!#Kq4!ve,2fN!|?&pO1fM!#=Q'p!#J'$!v{31Q6Cfk!v{%k!v{%Q1Tfmflfj!#=3<Q6Bf3Q6Cfm!s`%mO1O3S71!#:%Fq!#<D'E!#4]%q!#:%9!uK,3fO!u=&q!#32$!s4-M!uK52Q6Cfl!ti%l!ti%2!uN%nfmfk!#>@-Q7!#:R$!#>A01!%yt3!tY+5fQQ6~!#4B,O!tN1S73!u|Gr!#=#'F!u|&r!u|D4!#5,&!t>14Q7!zY$TfofnflO3!#s4274fnO!#s/C6fHQ!#8~2S7!u]$t!#?i$!s,$f!s,$2Q!s4%aft!#?iJs!#A,'G!uh&s!#?i:76Q7!x7$4Q6Cfn!x7%n!z\,pfofmO3!#?t,76fpO!#?t,tQ75O2fq!#?t-u!tO&7fI!tO&u!w9;!#?q0!wG+8fT!xg&vO1fS!zE+vO1fR!xu37fr!t`&BQ6Bf8Q6C!xR$6DfrO1O3fqO3S78!#>MGi!#>M+yO1O2fQfzfP!#>M/|f{fz!#@\P!uN+7f!#Ke&u!u@%!s4-Q!uN1!vq+!yr'7!|C,!#>x'yfz!#A++Q6Bf9Q6C!x]$6Dfs!sm$rO!#A?Hj!up,z!up$Rf{fQ!up0}f|f{Q5Yfz!xO&<fN!xO&z!xO:!#A<MxfyQ77O4Q78fKf:!&'2$i@S79O1Q1<Q10Q1A!uz,\Q1U!$Kr$!v}%!#7r%4Q1\g08:YS7:!$Pj+Q1U!s3&1O4!tV'S7;Q1\Q7:!$La+!sz+f0O4O2!s]+!t1&2f1O3O4S7<!sh%Q7<!sh&6!sN%!sh%!s3%2!t8,g08<6!t4'f0O5f1n20!$dj&1!vJ$000i2\1l!v6$\!s+$5i2]1E!s1$]i2^4bas!&3B$^i2_!vS$!s4$_Q1@Q!vD97;!w3$\!s+$5!s+$]!s+$^!s+$_f0!wD'{f|Q6?f;f!#r@&yO1fV!z_+yO1fUO2O4S7=!#Hk'!~t$\Q7:!sk/7=!u{$!s9/!#FZ'O2!sV1|f}Q6?f<fX!t5&zO1fW!tC+z!tQ%O4!sx0|f}!#GT,1!#FA&YQ4gfkfXO2!s/%WO2O3f=O3f0!t@-~p+01@Q6?f>fZ!t5&|O1fY!tC+|O1fX!tC3!s\$p+01A!tI/!#H,%p+01B!sd&~O1f[!$o+-!tj$]!#Hp$o!sA$3fA!#Hp3!si3Z!si5!sL&!#sn%!t_$O1f\!#`l'!s{+f1Q4gfnfZO2f!$SI$6!s7%[!s7$[O1O6i2`2_!%r/$`i2a3Hbr!s3$a!z]$2!z[0!s/&pB2!}l$212<!#I:1rf0fj!#I:'r!#I:U[!s+$W!s+$U!tR&10112\!$=p$2112C12\f0f2!#Cr%[!s+$\!sk-Zi2b1o!s^%b01021!$>Y$!s[-Z!s+$b!s[-Y!sV@Y!sV4X!sV88!sV&X!sV%i2c5Hcond!s5$ci2d2t!%u>$!s8%!$[TIe3rs!w0%!~U%Ti2f1c!s1$f!$Zk+g08=YS7>Q1I!$[g%!%E8-PO!$[U48>ES7?!#4>-Q!$[W;7?!#6D&f1O5fXfSO4Q2BO3g08?1f\f[fZfYfI!#5X&f2fVfU!&EZ%QfPf1f0fMfAf=f<OG!u\5!uO%!s+$Bi2g6signe!%w|$gi2h2sz!s2$h!t|07>!u`6!$^768@cS7@!$^7F7@!$^735Q!u\$AO!uX$XfWfG!uZ+!uV,OfN!uZ$Kf?f;f:OF!uZ:e!u`-h!t`-59!uBKCBS7A!uBHA!uB8Q!$`8$!$`&$5TQ5UQ!$_A,!#aR8W!#EG?S7BQ!%9Y$[f8g06KhS7C!#jH$5Q!%HG%7O2S7!%88$5Q3zf6O2O1S7EO4!%v0%!#9C%V!#EH$XfWfUO3S7F!&EQ,V!s9%G!%?$:\f9Q7Cf1f:!tG&\!%J;%7H!tG,7!tG%IO4!#@B%\!#@B%S7J!tV-W!tV%YfXfVO3S7K!%d1$Y!#IL<2x!#Py%!%>;,;!&8K$7LQ!%Rj6;O1Q7Cf3f<Q65!tp,9!tp%MO4S7N!%>E6^!#J6$!sl$Q!s4%af^!%>EJ]f:Q7C!$#Y$3!tD,8!tD%O!v6+]!v6+PO4S7Q!v9+X!v9%ZfYfWO3S7R!%d;,7Q!%FS$!%>5&^f;Q7NQ2xO4f[O!%>5,_f<Q7Cf4f=Q6U!tT,:!tT%SO4Q2hO!%=n:\O3Q4M!#Vy0EQ!$z$'!#HcCS7T!s}7[O3S7U!#bGHcfdf0O4S7!$Z$$Bf]f\O3S7W!#H4GT!#H4+dO1O2S7Xf<fe!&B+-7YQ1Vfgfffe!%Av$AQ7C!#tG$ZQ22Q4OO1S7ZO4Q4S!%<bObf!$&%'O4S7[Q4M!$\,/!vh-!%Dd$@Q7Cf8fAQ6A!tG$KO1S7\O4Q4UO4S7]f!$\F0!{l$!&=K,!{g$^fRQ2kfRf?g02dRS7_f@Q4gfRf>O2S7`g01LTS7aQ3z!%/I$3S7bO3S7cO3S7d!%|C2!%=&,b!v^%e!zj&ff:fcf9O5S7g!$hC>RQ7e!sQ'O2S7h!$^+%7g!$^+&efdfc!%K_$?Q7Cf7f@Q6X!zi,=O2S7iO1S7jO4S7kQ4NO4S7lQ7gO5g08Cn!w8'!t:,f[f@!&lJ%ZfYf<O>!%<1D@!%9c$7mfSQ2kfSf@Q7_fAQ4gfSf?O2S7nQ!vW+>O3O3S7o!&A;657!vB&p!$Of&Q!$_H07]O!$i\%ffeQ1_!s7$S7qO3fdQ1`ffQ1a!sK&!$]O,fQ1c!s<$!$_<,fQ7!%<F0!sw$f!sc%!%<F7{fRQ!xV3S7!%gR07rQ!xN,!s7&!u3,l!xw%sQ1^!zz$1_!s:$S7tO3S7ufcQ1`fe!u9$!sQ&!$aU-e!u<$lO1Q7!%gR+eQ7!$aS0!s~$f!sg%!%<9$7!%gR0!tq+O4!s5'sQ7ufcO4f9Q7!%gR0!sS&O3!sQ/O3fcfc!%<9/!sN$O2!sL+O2f:Q7!%gR07rO1S7xQ7xQ7fQ7!%gR&7x!%5E'!%SY'7y!vq$:!sO%!$_n-7u!$ho,cO2S7z!$_x'7!%fh-e!#;1/{Q!$CQ$!#:|%!s0$Nf?O1Q7k!zG4!v}01_!}v'{!w+4!s@$4S7|O2S7}Q3C!wj$fbO1fRf?Q7cQ7kfJ!#MR%7_f@Q3EfeQ6XO2S7~!s3%7jO2O3S80Q!$lX,7o!#N7+!u~%`Q7~O3S81g08EFS8!%<j+O1S83g08F@!s3&4!}3%3EffQ6AO2S85!zB&4KO2S86O3!sH%7nQ86O3S87g08G0S88Q59!s~$:Q1:!#Vy%8!&E?&8!t>$59O1g01R;S8;Q1:Q89Q83Q!s2%1:!s2$3O4S8<O4S8=Q7_g08GkS8>Q59Q8!s{+?Q8;!s8%!s{'Q8=O4S8@g08HXS8AQ8?Q!s4$INS8B!sR&8=Q8B!tE'<!s2&!tE$g08JES8C!uz&DO4S8EO4O4!uc$O4S8FfAg01Y4S8GQ59f!v7$HQ85Q7ng01WZS8I!sq'1X!vw'J!vC$5f0O6S8KQ86!s%$G!sO$6O2O>Q7oQ7o!s9&7oO2O9i2i5lemma!x0$ifJf>O1!$rI/7iO2S8L!x1+Q87!wX'f0O3S8M!$r@+!vx$!yR$7`Q8LO3O2Q7bg08K4!#81%O6!#qU%:Q80Q7cO3e!yq&kO2g06R5S8N!zw-!#8u&7jf8O8O6!|A%7{Q7|fFfEO4S8OO4Q7!%nX9\f0fT!#SJ'\!%nXy!#N#%!s+$G!#KK6!%nk%6O1S8PO!%,,A8LFS8Q!#KXF8Q!#KX^!#K+-Q!#K#%!#Jq%3Q8P!#Jq$!#Jn6!#Jc%!#JWG!#JI%!sw$7!sw&!#J73!#J+S!#IwK!tF$9!tF%S8R!#It~!#It&!tA$8!ua'PO4S8S!#Ib/!#IW/8S!#IW48R!#IWG!t7$:!wk'hO4Q7TQ!#H>@7VQ!#Gx1!#G=B!t4%?!t4&!#GAG!#G%T!t3%>O2S8T!t6%UO4S8U!#G08!#F{,!#3r&g08M2S8VQ8P!#Fm&8WO3S8XO3S8Y!#;y2!#FS+8Z!#FS1!#F7'8Z!#F7E!u-$=O2S8[O1S8\O4S8]!#F7$8^Q8ZO5g08M]!#F7b!#F&37nQ!uc+!#Ey$8_!#>X4!#En:8U!#En18UO1S8`!#En/!sK%!#En28U!#En18`!#En6!sc$!#En;!wW3S8a!#En/8a!#En18a!u3-!&Jo$8b!#En,8^O1S8cO3S8d!#En,!sQ'e!#En28^O1Q8a!#Ao,8c!#En6!sg$!#En$8f!#En/!tq+!#En$8aQ8bQ8d!#En%8e!#En/!sS&!#En$!sQ'!#En5!sN$!#En$!sL$O2f:Q8d!#En/8aO1S8gQ8gQ7fQ8b!#En%8gO2Q!#E_-8b!#E_-8dO2O8Q!#EU,8e!#EUU8]!y{4!vd$!#D}58XQ8]!#D}0!#Ds&8\!#Ds$hQ!#Ds,8_!#?+'81Q!#D`$83Q!#DN&!#DD'8TO2S8i!#DD-iO3S8jQ!#D?$!#C&/Q7_Q8FfAQ!#Ar&Q8KQ8i!s%$!#AM$iO2O>Q8_!s%$!s9%_O2O!%G|$!#AD68[O2S8k!#AD,jQ!#A8<kO3O2Q8Wg08O8!#32%!#A8-hQ8X!#A8'8]O2Q!#A378\!#A3'8OO4Q8f!#@|~!#@|7i2j5shamt!s5$j!s+$!#A,Do!#@xAPJS8l!#@xGl!#@xu!#d|+6O2S8m!#@ze!#dV+7O2S8n!#@|~!#@|0!tH%^!%/5%8oO4S8p!#@~~Q63!tC&]!#g=%8q!#A$'r!#A$=r!#A$5p!#A$C!t9%_!%0p%8s!#A&z!t6%d!$ph%8t!#A+y!t5%c!$qf%8u!#A''v!#A'K!#`~$=O2S8wO3S8xO3S8y!#@z=z!#@z;z!#@zA!t|%b!%30%8{O4S8|!#@v%}Q8zO5g08Q6!#@vv4gfS!vB%~O3S90!#@uMv!#@u2vO1S91!#@u0v!#@u7v!#@u191!#@u7v!#@u?!wR2S92!#@u/92!#@u192!u3-}O1O2S93!#@u-}O1S94O3S95!#@u-!sQ&6!#@u3}O1Q92!#@u,94!#@u7}!#@u'97!#@u/!tq+!#@u$92Q93Q95!#@u%96!#@u/!sS&!#@u$!sQ'!#@u5!sN$!#@u$!sL$O2f:Q95!#@u/92O1S98Q98Q7fQ93!#@u%98!#@u193!#@u-95!#@u296!#@uV!&O>4!vd$!#@u6xQ8|!#@u9{O2S99O3!#@u-90!#@uB3EffQ8uO2S9:!#@t,9:O3S9;!#@tK9:Q9:!#@a%9:O2S9<O>Q90Q90!s<'0O2S9=!#@z2!#@#$wQ99O3S9>!tr09;!se$8Q!#_2+<!tp$O1!tgBO8!tf$!#\g$nO2S9?!tn$~Q!#]_&Q8JQ8~Q9:f0O6S9@O;!t|&!tq0=!$Nj%:Q8x!}-%!w3&|!#Ar;{!#Ar097!#[p~!#[p<!$$7-!#Ai4!$$:4!&KJ68RKS9A!s[&!&KJ=9!$$^%!&KJ'3}O3Q!&K/$!&Jy$41Q42Q!&J8+!$$69U!$$6@9!#B6&Yf8g08S7S9Cf0g02g^S9DQ46Q!$#w$S!#A8,!&`>%!$#l+TfSO3S9E!#B?:Zf9Q9Cf1Q9DQ48Q!$#P$E!sx-UO3Q1TfWfVfTO3S9F!'E7:VO3S9G!#BT<7J!#BT4\!#3#'\!#BT+9Cf3!t]$!#Ct':O2Q7MO4S9H!#BR6\!#BR$!si$Q!s4%af\!#BRJ[f:Q9Cf2!tA$9Q!$#:$XO4S9I!#F&2!#BE+9I!$#?$!#BE&\f;Q9HQ7JO4fY!#BE-]f<Q9Cf4!t+$:Q7S!#CK%!#~j9ZO3S9!%mD$BfZfYO3S9K!#B=/!&Ie-!#~yD9L!t47!s}$M!#~yHafbf0O4S9N!td&[!ts%O!#~yGRQ7ef<fc!#~j-9P!#AB1AQ9Cf9Q9DQ5:Q!#~c$N!#~cO`fa!#~c,9QQ9K!&<J0!vR,Q!&J#%9Cf8!y{,a!#Eg%9RQ!#~j$JO4S9S!#D[;PQ2kfPf?Q7aQ1CQ19g01M?S9TQ9Dg01NSS9UQ4gf!#_]$9VO1S9W!#{>&Cf=O3S9XO3O3S9!wR$Z!{;01Q5rf:faf9O5S9[!#~W>PQ2a!sQ'O2S9\!#EJ%9[!#EJ&!&j9,?Q9Cf7!ul$HQ7jO4S9]Q2dO4S9^Q9[O5g08TM!vs'!t%,fY!#E;%XfWf<!&;O@7mfQQ2kfQf@!v;+Q!v6$Q!v1%Q!w/%_O1S9`!v1,>O3!v-%!&oj21Q2pQ4C!#x[$9b!&R\&!#Ed19S!#Ed&dfcQ1_!s7$S9cO3fbQ1`fdQ1a!sK&!#CN,dQ1c!s<$!#Ed,dQ9!#]D0!sw$f!sc%!#Ed9PQ!x03S9d!#Ed0d!xB-!s7&!u3,!#_0$9e!%`z,9^O1S9fO3S9g!%`z,!sQ'h!%`z29^O1Q9d!u=+cQ9fO!%`x59!#_[+9i!#Ed0!tq'!#Ed%dQ9eQ9gfa!#Ed$h!#Ed0!sS%!#Ed%!sQ&O3fafa!#Ed0dQ5!'#F%!sL$!#Ed$g!#Ed0dO1S9jQ9jQ5rQ9e!#Ed&j!#~K'!'M?'9k!#Ay%!sO$!#Es/g!#~K,aO2S9l!#E}+h!#E},c!#E}4`!#9|'`!#E}+9!#_t4!v}01_!'P%%9m!w+4!s@$4S9nO2S9oQ3C!wj$f`O1fPf?Q9YQ9]fH!#FU&!|45IO1Q9UQ3Efc!#~S$1!|&%p!#Fk/a!#~W19V!&5Z$!#Fv/!t'43EfdQ9RO2S9qO1S9rQ9UQ86O1S9sO3S9tO3!s\4`Q!sB%uO3S9vQ8>Q1D!#~U$12CS9wQ8;!s8%!tX$DO1S9x!#~;$9yQ8AQ9wQ9yQ8B!sK&83Q8DO4O3S9z!t:+O2S9{Q9tQ9u!#Fl%1D!s%%!#~g%9|!s/'}Q!#G+'!tF$9|Q9x!tR'DQ9xQ9xO4S9~O4S:0Q9TQ!$#Z$9}!sh&:1!$#Z%!sq-:0O4S:2Q8AQ:1Q:2Q!$#P$9}Q:0!u1&9|Q9~!u='!t6$8C!ue%:3O4S:!#Fw$3Q9TO4S:5Q9DQ8G!sk$DO2Q9rQ9`!vZ$:Q1Di2k1v!v_$kS:6!$%l&DQ83!u3%:7!tX$6Q:7!$$j&!t@$:3!vW$:8Q9UQ9qQ9_!#IZ/9_Q9qf0O6O7Q9sQ9sQ8G!s`$sO2O>O7Q9aQ9a!#Kj&a!#ec,H!#ec'!y=$8LO1S:!wK%!yt%v!y,5!$m_$!#eu2!sL2WQ:9!sM$2Q9Xg08Ug!$$;49pQ9Y!#f%%cQ9]O2g08W;S::!|g-!#:Y,!$$<-9mQ9nfDfCO4S:;O4Q9i!#KJ8Zf0fR!#KJ'Z!$$<~!&-B+!#f,MX]S:<!#f,F:<!#f,jg08YIS:=!$$&-1Z!$$&%3!#f-Y:=!$$$-1Z!$$$%3!#f&~1Q:=!$#~-1Z!$#~%3S:>!#e~x:=!$#|-1Z!$#|%3!#ez$:?!#ez<:?!#ez4:>!#ez9:=!$#z-1Z!$#z%3!#evn:=!$#x-1Z!$#x%3!#erm:=!$#v-1Zf>O2S:@!t4%UO4S:A!#eqE!#3a+f@Q9UQ7`O1S:BQ8VQ1Z!#H$&:CO3O3S:DO3S:E!#D{1!#f0,:F!#f0::F!#f07:=!$$&-1Zf=O2S:GO1S:HO3S:I!#f2$:JQ:FO5g08Z^!#f2o!ut-A!ut$nO1S:K!ut,!#Gk&:L!#Gk3!#fF;:A!#fF1:AO1S:M!#fF/!sK%!#fF2:A!#fF1:M!#fF6:A!#fF>!wh3S:N!#G`/:N!#fF1:N!u3-JO1O2S:O!#fF,:JO1S:PO3S:Q!#fF,!sQ'R!#fF2:JO1Q:N!u=+eQ:P!#fF6:!'J?'S:S!#G`/!tq+!#G`$:NQ:OQ:Q!#fF%:R!#G`/!sS&!#G`$!sQ'!#fF5!sN$!#G`$!sL$O2f:Q:Q!#G`/:NO1S:TQ:TQ7fQ:O!#G`%:T!#fF1:O!#GQ-:Q!#fF2:R!#fFU:I!#6V3!vd$!#fF5:DQ:I!#fF+!}|4~O1S:U!#Et%eQ:H!#Fq':V!#Fq-:L!#f^;!|&385O1S:WQ9U!yD&:@O2O1S:XO3S:Y!#Fc0fAQ:KQ!sA%ZO3S:[Q8>!#F4%9zQ9{Q:YQ:Z!#En%!#Dc/Q9TQ:5!#gE$:WQ:KQ8>!#C=%!#C&$!#gZ&O7S:\Q:XQ:X!#Br%:X!#Br%:LQ:L!#Br%:L!$%W7D!u?-G!u?%]!#Bz+:[!uD4!#ByBf@Q:BQ:]!#Bx%:Cg08\;!#5'%!#Bx,:VQ:D!$%{':IO2g08]Ofe!#5a$:HO4!#f|+:S!#f|~!#f|<!$%gj_0S:^!#B`G^!$%gk9!$%g'!$%Y]9!$%Y'!$%K~!$%K$9!$%K'8oO4S:_!#B=x9!$%='!$%/+:`!#B3=`!#B35_!#B399!$%/'!$$yr9!$$y'!$$kq9!$$k'!$$]+:a!#AjR:BQ9UQ8wO1S:b!#6`$cO3S:d!$$g<:e!#A];e!#A]79!$$g'8{O4S:f!#AM%gQ:eO5g08_\!#AM|:K!uW$~O1S:hO3S:iO3S:j!$$fL:a!#AF2aO1S:k!#AF0a!#AF7a!#AF2k!#AF7a!#AF?!$aM2:l!#AF0l!#AF2l!u3-!&do$:m!#AF-gO1S:nO3S:o!#AF-!sQ&p!#AF3gO1Q:l!#AF-n!#AF7g!#AF+q!#AF0l!#AF0lQ:mQ:o!#AF&p!#AF0l!#AF-!sQ&!#AF6l!#AF+lQ:m!#AF$o!#AF0lO1S:rQ:rQ7fQ:m!#AF&r!#AF2m!#AF/o!#AF3p!#AFVf!#AF4l!#AF9cQ:f!#AF9!#A>$99O1S:sO3O!$$o/:j!#A7H!#A/$9:O1S:tO3S:u!#A#7!sA$vO3S:w!#A#3uQ:v!#A#H:\Q:tQ:t!#@e&tO2S:x!#@h$jQ:j!#@h&jO2S:y!#@k1!$%:1:w!sW$!tZ2vQ:iQ88!#`z+9~!u;$!$%O'!tp;O8Q:K!tf'KO2S:z!tz$h!#C+2!$%d$9@O7S:{O;!u1+!t~0!$%U+:c!$%U-:fO2Q!#]A+!$%U=:q!$%U~!$%U[!&dJ$5O1O1S:|Q!s%%!#Ag1!%/z7a3S:}!%/zH:}!%/z9Q1^!&cU$_fY!#ZO$!'N1&]!'c0&2S;!'N11^f]Q1ff[O1f>O5!#4K,!s?$z!sB&O1O4!s4&\!'JK$!$&n?Y!%JGF]Q7PO2S;1!#?q24O6Q2Z!#C+75Yf^!'T4$!#|p,Q4!'gO$9J!#Bs=d!#nT&!#n,$!#mr%Q2Q!s4%af`!%LOHq!$#H-Q4G!#Ao,5q!&4H$!s3%of]!%K\-aQ4JO2S;2Q1=Q4QQ6G!#~5G!#Kr&!'@3$O2S;3f;ff!&Gl-;4Q1Vfhfgff!%clX]!%clJefff!%cl+_!'Bg$!u;F!'wh+ffO1O2f<fg!$$V,Q1VfifhfgQ!&CT$I!%I/Odfe!$$A+Q6G!#D,/!v:-Q5YfeQ4XO2S;5!#Ct1fTQ2pQ7X!#ur$;6f:fef9O5S;7!#~r>TQ7X!sQ'O!';i&;7!#CR&!#FM$5YfdQ4SO2S;8Q;7O5g08a_!u4'!si,f]fA!#C@'\f[f<!&]N:UQ2pQ;3!t{$!x{'!#BZ1;5!#BZ&hfgQ1_!s7$S;9O3ffQ1`fhQ1a!sK&!#@D,hQ1c!s<$!#BZ,hQ;9!#@C/!sw$f!sc%!#BZ/fT!#B=+;7!%-,0Q;!'VX$;:Q1^!wT$1_!s:$S;;O3S;<feQ1`fg!te$!sQ&=!th-g!th$8!+O'&!th$gQ;;!th0!s}$f!sf%!#B,$;>!#B,-fTQ!xI%O4!s4&:Q;<feO4f9Q;=!#B'-!sQ&O3!sO-O3fefe!#B%-!sL$O2!sJ'O2f:Q;<!#B#-fTO1!s,';6Q;:Q!&gV'T!wh$!#},$!'NC&!#B7%!sP$!#B7-;<!#}&,!&fL+wQ;=!#B>,gQ!$O8%!vB/!'N}$O2S;?!vI4!s@$4S;@O2fLQ2tQ;?Q;@fHfGO4O4Q;>!#<R8^f0fV!#<R'^!#<Rs!%Bn'l4suc!%EH$li2m4pr!%Bz%mi2n2f!+<8$n!#;|0!$?GHc3S;!$?GE;!$?G]!$>s$5YfYQ2S!#:O,!$>W,!$>K95YfZQ2E!sZ-UO3Q!$>-%!$=oB!$=W$!$<zU!#=30[Q2XO2S;B!#Y92!#;5+;B!$<h,5Yf\Q7JO2!$<c,;1Q9LQ!$:}@9NQ!$:_1!$:3-5YfbQ4N!#8^E!$9a@;2!#8?2P!$8$-;C!#841!$7d';C!$7d05oQ;CO5g08c!#7i'!$7EQfQQ!$6;;;2O!$6;0;2O1S;D!$6;/!sK%!$6;2;2!$6;1;DO!$6;5!sc$!#7]0P!#7],C!v:&sQ5ufaQ!&o015wfPO3Q5xO2S;E!#6Y/P!$4a-!sh,O4f9Q5!%4,/!sQ&!#6Y$!sO&!$4^4!sL$!#6Y$PQ5!%4%$5!%4%/!#Gn$!s,%5rQ5s!#6Y+P!vd$!$4Q-5!%3v/5!%3v$!$4G,5v!$4G0!$3%%O3Q9ofHQ:;O4Q;E!$%D~!$%DR!#56'F!#566e4S;F!#5-=FfNfIO4Q1TfKfJfHO3S;GO3Q1^fRfQQ1_fOO1O3!#J]%SQ1a!vs&1w!~+$!'?W0NfMfK!%kn%!'?TLC!#DD+SO1O2f3fTf!+sR0!%Tz$P!~\1!%vn-!vU,S;H!vX/!v>C`S;I!v>>I!v>&!v3$!t$25E!#i|JfLS;J!#i|F;J!$,^l6WnS;K!#j%e;K!#j%~!#j%0;K!#j%/;L!#j%x;K!#j%4;M!#j%<;M!#j%4;L!#j%9;K!#j%z;K!#j%y;K!#j%4;N!#j%Cg03g4S;OQ19!$xO%wO4S;PO3S;Q!#iv<;R!#iv:;R!#iv7;K!#iv/;S!#iv$;TQ;RO5g08g8!#:}&!#ivf!uG%!$|[$~O4S;U!#icL;NO!#ic0;NO1S;V!#ic/!sK%!#ic2;N!#ic1;VO!#ic5!sc$!#ic;!w>3S;W!#ic/;W!#ic1;!'OS+Q;!,$g$;X!#ic,;TO1S;YO3S;Z!#ic,!sQ'[!#ic2;TO1Q;W!u=+eQ;YO!#ic5!sg$!#N\%\!#ic/!tq+!#ic$;WQ;XQ;Z!#ic%;[!#ic/!sS&O3!sQ/!#ic5!sN$O2!sL+!#Nb$Z!#ic/;WO1S;]Q;]Q7fQ;X!#?/%;]!#ic1;X!#NR/Z!#ic2;[!#icU;S!y{4!vd$!#ic5;PQ;S!#ic'!}5+~Q99O4!#iS-;U!#iS:!{I'85Q9:O4!{Y/9:O4S;^Q88Q5!uh$1:!$Jx+;_!s/$HS;`Q1EQ5E!$Ii%:Q;_!$j>$O4S;a!sv%O1S;bQ8>Q5EQ;`!$I`%;cQ8;!s8%!sh+;aO4S;dQ8AQ;cQ;dQ8B!sH&;a!$H:%;_Q8<Q8EO4S;eO4O3Q;bO4fAQ8GQ5EfAO2S;f!$l}29<O>Q;UQ;U!#jP%;UO2S;g!#jP@;^!sW$8!uL/!v?'O2!v6,!v&$!uI$h!u@-Q!ui,h!sF'i!ui'h!ui2j!ui$iQ;j!ui'h!si$!uX0;f!$md$!$mY'9@O;!uM&!uB0!#jl+;P!#jl-;SO2g08h!$mEF;\!#jn~!#jnZ!#BILinS;k!#BIGk!$I%mjZS;l!#BG'!$HuZ;l!#BE'!$Hi~O1Q;l!#BC'3S;m!#BCyl!#BA'!$HQ%;n!#BA=n!#BA5m!#BA:l!#B?'!$HEo;l!#B='!$H9n;l!#B;'!$H&%;o!$,>M;OQ1C!$8m%bO4O3S;pO3S;q!#BA=r!#BA;r!#BA8l!#B?'3S;s!#B?%tQ;rO5g08kn!#B?n!uP2!#|%$hO4S;uO3S;v!#BMMo!#BM2oO1S;w!#BM0o!#BM7o!#BM2w!#BM7o!#BM?!wJ2S;x!#BM0x!#BM2x!u3-t!#Az$y!#BM-tO1S;zO3S;{!#BM-!sQ&|!#BM3tO1Q;x!#BM-z!#BM7t!#BM+}!#BM0x!#BM0xQ;yQ;{!#BM&!'H:/!sS'!#BM%!sQ&!#BM6x!#BM+xQ;y!#BM$!'H>/Q;xO1S;~Q;~Q7fQ;y!#BM&~!#BM2!'H:/;{!#BM3|!#BMVs!#BM4x!#BM9pQ;s!$,24!}L+UQ:s!'j@$!#BX,v!$,,C!{b+WQ:tO4S<0!$,$-!|$/!sD$1O3S<2!$'O2<0Q<1!#?y&!$et+12CS<!&f-$HS<4!#C1/DQ<3!$'x$O4S<5!t8%O1S<6!#@F%<4!#@F%<7!#@F%!sh-<5O4S<8Q8AQ<7Q<8!#@F%<4Q<5!$e_%<3Q9~Q:4O4S<9!v7$<6!#@W%!$-^2!$-S%;vQ;v!#C%&vO2S<:!#C%@<2!sW$!v&21Q;u!$-S%!uY'!vf'!#C>+DQ!v7$!uV$;!uM-Q!uv,;!sF'<!uv';!uv2=!uv$<Q<=!uv';!si$!ue2!$/S$!$/H'!$/-%!ud%!uY0!#C@,p!#C@/sO2g08mF!$IT&8{!$IT-;}!#C3~!#C3Yg08nfS<!&7o$I!$-sGoSS<!&7oI<!&7o<90?!&7oc!#sy'o2r!&FB$oi2p2aq!s2$pi2q2w!#p/$q!t~0!ue3!uh-R!uh691oS<@!u@,!&V^$!uj<@!uD-1O6fZfUO4Q9F!ul$2[f^f]!up$Kf7!sP-XfW!ur-1f0fOfCf?f>OH!x@Fo!uh%!ub&!tx0g094K!ui?T!ui757S<A!u?/f0O7!uk>A!uC01O7f\fWO4Q7K!um$5cf`f_!uq$Mf8!sR0!&;-&!us%1f0fQfEfAf@OI!uoS!s+$G!u+3g097TS<B!#y\5!#K[698@S<C!#K[F<C!#K[D!#k=12U!#k5QK!#k5+[!#k5%\!#k51!yf%X!#k5G<D!vr/i2r3cs!&HT$r!vy4!#O9-!v\NlS<E!v\HE!v\9!tq1!tj%i2s4u!,<3&s!tr9g099XS<F!twK:CS<G!twHG!twL!&E01t3f!%\A%t!vj/!tqMoS<H!tqHH!tqR!|W/t!vb0;[!to,!s%&!,$['4O1O1O1S<I!#3DA<GS<J!#3DMJ!#3D=Q1^f`f_Q1_!'Hi$!#u4%a!#R@&!#u464G!|uRQQ4Cf3fb!|i/!+`U-!|]9!v{/i2u2r!z_%ui2v3rs!s?%v!w64!zx%!y-%!#4[6=3!wH0!w3/!#:<7=`S<K!#:<KK!#:<;Q1^!$D,$_f[!w/-_!$,X&!w/77R!w/ROQ2[f3f`!#4r1!,]6$\!#4rF!w;/!w5%!w$B!v81!vy+!vv/!}48>LS<L!}4HL!}4Lu!tt5!}40?8!}41!#Bg>9?eS<M!uS-!#Bg>M!#Bg9Q!$JL$!$J>$!xK3F!xKRM!#:K+]!#:K%^!xW2!#>D$Z!#:KHN!v^4!xT=!u}-g09@Q!vfNAAS<O!vfJO!vf;!t{^Am!t{NBZS<P!t{JP!t{vCFS<QQ<Q!|T6!t~8D4S<R!t~JR!t~N!|X0i2w3sr!$>r$wi2x3ds!u4%x!u42D`!w1-!~\@EMS<S!~\HS!~\L!v|0i2y3di!#BU$y!t7-!tn5!$@Z69F9S<T!s[&!$@Z=<T!tj&!$@Z;!#Ex2=!~SRI!~S,Y!~S&Z!~S2!#ON$V!#8+W!#6&0!uf&i2z1wn0112S010S2112B12A!s-33!s-%T12A4112f!s1$e12A5112h12g!sE0h!sE+4!+Au$!sB-!s4+j!s40e!t02!sM;5112n12m12l!s:%!s^-0101!sT1!sb5z12p12o!s:%6!s7312e7!sY%!s=3!sp0r!s4,s!s4&t!u40t!uw+!su&!sE+e12v12u6!s=5u!sm0u5!sH3!s7Ix12w!sj+4112y!sH+3!t-,fCfBO2i2{3Hkn!y#${i2|3Hlf!s3$|!y2$!&m^9012<i2}5H!-=C'}!sUCfC!#Z%,!sRB!s+$0!sL+1!sL,!'47$!sL-;!{I/i2~2H!#6y$~i302H!uA$3!sV%zi314scr'!s:$!#qi$8!s+$!#[s$:!s+$!+JV$!|e%6i323rom!sW$!s9%^!s+$]o").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#$lVp%1p%2p%3p%4p'2g09FeS10g01mmS11g01l5S12pB1000!s+%S13g01kSg01@<S14g00_^S15g004DS16Q!s%$g004iS17O1O1S18O1S19O1!s4%:p-!sr&g01j?S1;Q14Q15Q!sc'Q!sR,<O1S1=O1S1>Q1:!tP'?Q11g000OS1@g0000Q1>Q1@Q1@g09H;f9f8O2g09IbS1Af8g04HDS1Bf6f5O2g005kS1Cf4O1O3g09K;S1Dp,4segsf9f8f;Q1Bf7f3O2g02`WS1Ef2O1O2O4f0Q!sQ,:f9f<Q1Bf8f4O2Q1Ef3!sL%g03Ln!sO-;f:f=Q1Bf9f5O2S1FQ1E!tL$!sR$0MaS1GQ1A!ss%:f6O2S1Hg04IZS1If<Q1Ef5O1O2S1JO3S1K!ua$Gg007ZS1Lg00:<S1Mf0O2S1Ng00F>S1Of0Q1If=Q1Ef6!t9$2O2f?f=g00d\S1PQ1=g00R_S1Qg04FiS1Rf>Q1Bf<f8O2S1SO2f!s]%1O1!w?%i201ipB1120S1TO!y,&Q!u3%;Q1FQ1If;!uS,3!tw%Q1NQ!t^%J!tS$>f<Q!tN$Q1QQ1R!v9%;f7O2S1U!tD5!t?%O2S1V!vr-<f;f>Q1H!v;+O4!sU%f3f;f:Q!w',4f0O4Q1V!tX$KQ1Tg09LYS1WQ12!sw-=g09M:S1Xf<g09NHS1Y!th':O2!ye$O]S1Z!ys%O3!yQ$PeS1[Q12g00CYS1\g00;fS1]Q12O1g00h3S1^f7g02D:S1_f:Q1Qf7g00N<S1`f6g003Ig003fS1a!{`$!|@&bQ1aQ!{d%cO2S1dO2O2S1eO2S1f!{&$FZS1gQ12f?Q1UQ1Eg00i0S1hQ1ff7!v^$2g00:ZS1i!t\$O3Q!s0&n010!s#$2!|I%\Q!u#&Q1^g02C?S1jf7Q1Qf:Q1Cf9!yT%S1kQ1eO2Q!tD+Bf;Q1k!{`$Q1hQ1e!s4$O1O2Q!tBBO3O3f0Q1Af>Q1SQ1If>Q1Ef7!yL9If@Q1E!tV%S1l!yZ$Bf@!yZ0AQ1Bf?f;O2S1mO2S1n!y]9g00no!t/$l!s+$AfAQ1mf0O3i211zpB0121f1Q1`f9Q1dO2S1og09QBf@f9O2O6Q1Af@Q1Bf>f:O2Q1oO3!t{$LQ1MQ1nO2!s4$OQ1n!se$!sB-`f:!sx&pO2!s;$Q!sL$!s4$!xN$O2Q!zT3BQ1XfAQ1YfBQ1Bf@f?!sM%Zf>f=!zE%Q!z@$!x51f<Q1_f?Q1Qf<Q1`f;!t0&S1qO2S1r!x5+D!s|%<!x4,rf<!x3I!t@1Q1jf<Q1Qf?Q1Cf>!yJ'sQ1q!t;2Q1s!t<,q!s4$!yJO!vk%RfCQ1BfA!u{$2!w<,R!t3%Bf>!tN%t!wL5=!wL&u!wL,tQ!s4%d!ss3EQ1BfC!w;%S1v!ss5>!ss&w!ss,vQ!s4%d!x?8FQ1XfEQ1YfFQ1BfDfC!x?'BfA!x?>@Q1_fCQ1Qf@Q1`f?!x?+xO2S1y!w&+H!s|%@!w%,yf@!x?[@Q1QfCQ1CfB!x?'zQ1x!t;2Q1z!t<,x!s4$!x?O!w/$GQ1BfE!ux$2!w+5A!w+&{!w+,R!tK%FfB!sY%{!w9-!s`-B!s`&|!s`/IQ1BfG!w@'|!t@+!wq2JQ1XfIQ1YfJQ1BfHfG!wq'FfE!wq>DQ1_fGQ1QfDQ1`fC!wq+}O2S1~!v\+L!s|%D!v[,~fD!wq[DQ1QfGQ1CfF!wq&20Q1}!t;2Q20!t<,}!s4$!}2U`fD!w1+!vq'!t,$JfF!s<%`fE!sH+dO2g09R`!vz1MQ1XfLQ1YfMQ1BfKfJ!vz'IfH!vz'!vt0GQ1_fJ!u\&`fF!vt'21O2S2!s0$3!ub&O!sy%G!ua+22!x&$!vwX!x7$JQ1CfI!vw'4Q!tC%5!t>0Q24!t?,1!s4$!t@H23Q1\g009=S26Q1\f0O2S27g00DYS28!t`$^fHQ1_fKQ1QfHQ1`fG!uu+9O2O2f0!vN%!sU+JQ1_fM!u1&`fI!sU+:!sU,!{U2QQ1XfPQ1YfQQ1BfOfN!wY'MfL!wY%S2;!v?-f1!uv&S!sV%K!yq,_fNQ1QfKQ1`fJ!tJ+<O2S2=fK!z3Ki223HltpB1122f1!uT,IQ1_fLQ1QfIQ1`fH!t0+!#8D$2?g00D9S2@O!#?3$@Q1G!sd,1f0O2Q!sC%Of2f1!#FH&S2AQ1O!sF%S2B!sX,!sJ$!sX$S2C!#Ft%2CQ1Of3f2!sd'g01ck!sc%f1n20!uC'1!uD$000i231mpB0123i241n!s1$4S2D!tr&2A!u`$3!s+$4S2Ef0fKQ2=f!vA$O!s2$!|[$TPS2F!x'1RQ1XfQQ1YfRQ1BfPfO!x''NfM!x''GfT!sC%L!wp/OQ1QfLQ1`fK!vf+HO2S2I!xe$1O2g02MBS2JfOQ2HO2g01aFS2K!#;m$!s;&!vK$@Q2IfOO3O!#7'&2HfO!sB-Q2HO3!tg%_fPQ1QfMQ1`fL!tF+LO2S2MQ1@g006KQ1bQ1cO2S2NQ1OQ1MQ1bO2S2O!#48&cO2!s?'dO2S2P!x6'Q!s/'R!sQ'!s_$Sg00PeS2Tg00QA!t,%f1O3pB!wf%52Ha!w\$5S2UQ2SQ2T!sf'!t-$V!#Dy,5S2Wg00P4S2XfO!#98%LQ1M!uh%V!#6++Q!sd&YO2S2Z!#SR-g00QeS2[fP!#5~%0RF!vK&1dQ1MO3O1S2!~5%@fQQ1Qg005NS2]Q1dg002lS2^!t-&O2Q2YO2O3!t%+2ES2_!sD$Q26g012>S2`g012dO2Q2PeS2aO3!|$$ZQ1OQ2Y!sn&g00ToS2bg00UKS2cfR!u7&deQ2df0Q2TQ2Sf6f0f1O2i261!vS%6S2e!vS$V!v?$6S2ff7Q26Q2`g05<^!wN'O2Q2OeO1S2gQ2Q!uc$ig00;:S2hO1Q1]Q2hO1g00JPS2iQ1@f!#L:$<dS2jQ1@!sB$=BS2kg00=fS2l!s;'>QS2mg00?0S2nQ2ng00?PS2og00@0S2p!yo%Z4S2q!s1%L9S2r!tP$7O2S2sg00@[!s6$MO2S2tO3S2ug00WaS2vQ2sO4g00AeS2wO7g00BEQ!tK&Q2oO2S2xg00Bgf0f2Q26Q1\Q2@!{e&\g00E3f0f2!#3P%dg00E_!t:%f1O3O4S2yi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!wE$:!|r$!yS%Qf0!u9$f0!x~$12:f0fXO1i2;7__arith!sh$;i2<6__sat8!s6$<i2=!s6%7!s6$=i2>2z!sR%>!t',T!t'%TO3ei2?2H1!sG$?i2@2H0!s2$@i2A1H!s1$Ai2B!sz%6!s6$B!t$%!t>'C2z5!s2$Ci2D2H!s2%D!t:,L!t:%LO3!s:,M!s:%MO3g08G0S2zQ1?Q12p-0i2E1K!ui$E!sV$?O1S2{g01R;S2|!sJ%!s?$2O1g01Sfp-0!s%%g01TDS2}O4S2~O4S3!#[2-TO2S31Q2zQ1;!t:+!t5%!#3q%3!xV%;O1Q2|!sI2Q2{Q30O4S33!sz,O!su%]g01i@S34O1Q1;Q3!#:&&35!sv$]Q34O1O1S36!s~$;Q!t7-33O4S37Q1Dg08GkS3!sW+Q35!sn'9!s^$!s=+Q36Q37O4S3:g08HXS3;Q39Q!s4$INS3<!sR07Q3<!tC&33!s2$!uO130!s;$!vt%~g09V:!s1$}g09VkO3O4!s$&3Q1DO4!uq&g01Y4S3=!t9'!v0'2O8fTQ3=Q1;fTO2O8S3>Q1XfSQ1Y!#:Z$RfQ!#:w&!#;&$3S3?!sX$?Q3?O2S3@fV!sO%NO2S3A!#;-+QQ1QfNQ1`fM!#9f&3BO2S3CfNO2O1S3DO2!sc&!sQ&MO2S3EO2S3FQ3DO2Q38Q13!vn$0Q11Q!#dH&!wW$0!xh&1Q1!wh%1O1!z$'O4S3GO4S3HQ3;Q13Q3H!vV$!sl13G!s;$!sg+!za$8JES3I!sl&O4O3S3JfVQ3AQ3F!yW$1!{{$0i2F5a_off!w`$F!tP,|!sF%!|L%!ta&0!ta%KQ1B!uJ$!sj&!sa%!yO'L!uE'!sA,!s|+3KO4S3MQ3;Q3LQ3M!u/'!sQ-3K!s;$!tJ+0O1Q3I!tJ&!y$%BO4S3NfR!x/$1fRO2S3OfNQ3Eg01WZS3P!#5&'!}d$XES3Q!u<%3EfNf0O6O;Q3D!s%$=Q11!wl$O:O;i2G5lemm!#:8$Gf0g09W\S3RfUfTfSfRfQfPfOfNfMf!#=>$hQ2MfMO2fKfJfIQ2JfPQ2LO2S3SQ!#@z'!s9%!#47%2MfP!#@z-LfP!sB-Q2L!#@z$S3TQ3C!s;$NQ2RQ2UQ2WQ2X!#>3%S3U!#>v%P!#>v1!#<e%3VO2S3W!#>v-S3XQ2[!#??&3YQ!#>b'RQ1QQ2]Q1dQ2^!sh&O2Q3V!#>X+S3ZQ2_!sB$Q2aO3S3[Q1GQ3WQ1OQ3V!|&+\Q2bQ2cfS!t4&]eS3^Q3]!#>?%eQ2fQ!#=X%iQ!#=P1<FS3_!z,&!#=I$Q2k!#;r+mQ2n!s%$oQ2p!v8$tg00KRS3`Q2tO4Q2wO7Q2xQ2y!#;P$!#;D$!#;;$!v?'!}S$af!#9f$;!#9E$!#9Q,>Q3ae!#:6$!#:0$!#:'$!#9y4!#9s$!#9m%3SQ!wu83UQ3XQ3YQ3ZQ3[Q3\Q!v&;!#K5$!v04V^S3b!s|$iQ1@f!w$$cf1Q!vE&O4S3dQ!#@m+JnS3e!vO9!vf@!#@[$!#gn%2S3fg00A>S3gQ2s!vv&g00L\S3hQ2n!w]EQ3gg016IS3i!s7$sQ3fO3S3j!ss&O8!wm;!#?z$i2H4__x2!s4$H!v<&2B!#I+&hf1!v%%kO!#sk+12:!s+$Hf0fYf:f=O3!xR<!sn+6fUO2S3lO2!xc~!xc:p-0!xf'!s%%gQ2hg00HOS3mg00I;S3n!#EG$GfS3o!s1%1GS3pQ3pg001fS3qO1!wy%rQ!sS$Q!sN$Q3pQ!sA$2S3s!s9'qO2S3t!#nA$0IdS3u!#ST$2hO1O3S3v!z6'Q!z1%!z#%!z<-4O2S3wf3!z<,O4!}_+!z69g02NFS3x!sB90XHS3y!znZg00W<S3z!#of+O2S3{Q3gQ2q!u6$f!{?&3z!{?+|O3S3}!#31'!t3@sQ2vQ3{!zq'7Q!ty9g00XlS3~!sB7f6O6S40!t7H!td'!t9%!|vH!u]$2tQ3jO3Q3`Q3|!|nJ!|f%i2I4__x3!s4$Ii2J4__x4!s4$Ji2K4__p!#JB$K!zi3!#:x'3Q1Q!}C&41!#:e&f0f3!#;$%f4!s9'Q41!#Ts&!#a4$MQ3kO2f3!}y7!s+$I!s+$J!s+$K!#a~%QfYQ1`fX!#9S$42O2f\O2f\Q42!~S$;O6!~S=!tF+lO2Q1`fT!#:S%!~YTg009WS43fOO1!#9N&CfO!yy$44Q2JfQQ3BO2!vF,!s6'8!zN$CfQ!#>@,3BfQ!sB-Q3B!#X<+RQ1QfOQ1`fN!t{&O2Q!#>R4!#=i%45!#>R%Q!#>R1!#<{%46O2S47!#>R/48Q2[!#>s&49!#>R+S!#>R/S!#>R&46!#>R,4:Q2_!sB$!#>R$4;Q1GQ47Q1OQ46!#>R&4<!#>R%!w7%S4=eS4>Q4=!#5i6!z%3!#4E4!s+%!#41$f2Q3wO4S4?f1!#4T%3O2S4@!#4HCQ!#4C8!~C:Q!}{C3f!}{$|!#34B!~0Hs!#=$+!#4j&!yq$AO3S4B!~H0!tdG4B!#3a6!uv:!tnGuQ!#=n$3fQ2sO3S4C!#4-1Q!#5e97O6S4D!#4NJ!#4F$!#4>$!#46$i2L4__p!#>V$L!yD6!}#$!#3{'1f2!|v-1Qf0!y4%E!#YE$!sJ%Q4E!|~&2K!#3&&Qf1Q1MO2Q1h!#fD$S4F!#4Z$f6!#4^H!s+$L!#4d']Q1Cf\!x4%GQ1QfZ!t-$O2Q1Of]!s7&`f!#_2$S4HO2S4IO2Q4Hf]f:fZf;O7!#5/;!u-/V!#F`$4J!#@l$VO2S4KO2fY!#6w&fYQ1CfX!tY%LQ4J!#5XWi2M4cstr!s4$MOCO2!s\%O4!s-$!s4&!wm$!#]_%Q2?g00aPS4MO3g09YD!#hY0PQ1XfOQ1YfPQ1B!#hN%2Q1ZfLfK!#hY$O2S4N!sz%i2N1bn0112N01020100f0O1!tK-NQ25!tE$7!tN&!#qN$HQ!#mw$CfJ!#qN$Q29!#oo4Q1j!#s;$MQ1CfL!sP':!#oj/!#o<>Q1j!#q,$NQ1CfM!#ra%4OO!#rI'<Q4O!#o8J!yc$!#o1-Q1jfIQ!#]}$CfK!tn'>O2S4P!#nb$2DQ2Ef0Q4OQ2<!#lz%!s3%O2Q!#lv$!#lH'Q1j!#o~$OQ1CfN!t|'Q!t|,HQ4Q!t|&43fN!#;=-!sU$g02MdS4R!#sC$P!#;U,S!#;M-MQ!s6%!#_x$j!s6&S4TQ4S!}`-4SfM!sM+4TfM!#;W&j!#s#$QQ1CfP!t-%UO2S4VQ1!#N7nQ!#Mk+!#7VI4CO3S4WQ2vQ3f!#Q@A!#59-!#4e&!#c%&0!#LK$0O2O2!#my$!#LF/:fY!|x&!~f8!sl'UQ3lO2f6O3!~7T!s+$M!sq,LQ1hQ4QfL!#>;$Q!#d~1h!we%2S4XO2Q4TO3Q!#e+,!u-$!#cM%Q31Q3>Q3?Q!#_R'Q4VO2S4Y!y{&3B!s7$O1S4Z!#_92hQ4V!#yP$S4[O2S4\Q4Z!#_@'3HQ3JfVQ4YQ4\!#]t-!tO$!#\m-Q1BQ!#\%$OQ4VQ4[Q!#[s/Q!#[n&4[Q4V!#[o%4ZQ4Z!#[o%4Z!#[o$!x+$Gf0Q!#[a94X!|E$LQ4T!#[b'!#D^%44Q4RfNQ!zx%]!|',!s9%!{\'VQ4U!{y/UfN!sC-fN!#[l%4!~j$OQ1QfRQ1CfQ!}s'_!{y345Q48Q49Q4:Q4;Q4<Q!#Bb;Q1!#QM2Q3mQ!#QC&]S!s-%^<!s-&]!#Mu%Q3sO3Q3tO3S4`Q3uO2S4a!sf2Q3rQ4`O3!sE&b!#Q7+O3!#Co14?!#Q6'4@f4!#Q+M!#CbQ!#AyB!#P`'4AQ3{O3S4c!#PPM!sS+!#DB<!#P0If!#P0TtQ3`Q!#YmK!#BU:!#Oe;1Q1Q!$$[$S4d!#Oe+Q4d!#Of3f!#Oe-!#Ob$!#O^L4GfZO2!#A|'fZ!#OQEMQ4K!#@hU!#5W%!}c-]Q4^Q!|^]!vX-!#9\2!#Y]+4@O4S4e!{>C!zhA|!zh,!#_X&4!#:''!#`HL!#IS%4fQ3|O3!yQV!uh-Of2Q1Q!#~1$O!$&T'hQ41f!x|$!xq;f0f:Q4HfZf>!#E%%!#`U>Q!#Fw$`fU!#Gf%g!#Hw$S4h!xp~!xpf!x`-!#?NE3j!#N6&}Q2sO3!#N32!wgW!#JV$h!wh%!w`&!#?d$!wd%!w^4!w\%:!#e3>!sz$4KQ4hO2Q4g!wI~!wIL!#P95!#:6$4b!s/'a!#:%=!#9|'2!#9|+!#:;'3w!#:;~!#VwH!~T&!#V4$8O2!#:F%i!#W5`4iQ3`!#lq+!tWHs!#VjM4D!tNG4W!sy,!#:_ZB!#V-HQ1Qf2!#Uz$j!#B[-j!$=R$!#VS%0!#V-'f6!#S[%3!$_r$Qf1Q4FO2!#51>!#:|-!s+$!#U|'Q!#U]$hf:fZ!#6,$hQ4I!$[N$f]!#V&$ZQ4GO2!#;N&!#UrR4KO2S4k!}P$!#Ui&4LQ4kO2!}\\!#USG4PQ4MO3Q!#Tn&!#Ti/1!#Ti2O6i2O3Hk!#hZ$Oi2P3Hk!#hu$P!#M4$!$@w'1012!#S3%!sF$Ai2Q3Hk!#[h$Q!sS+1!sS;R3Hk!#i[$R!sS=i2S3Hfk!tk$Si2T2_!yz%T!s+$S!ta=i2U3HK'!s_$U!s+%!$G#3:Q1Xf9Q1Yf:Q1Bf8f7!xj%Z!$g^$!$a%%Yef<f8f4f3f7f6O6O3ei2V2H!{A%Vi2W3Hfw!s3$Wi2X5Hkind!s5$Xi2Y2l!ug%Yi2Z2kk!s2$Zi2[1V!s1$[i2\1!sc%\i2]2w!sH%]i2^2wb!s2$^i2_1M!s1$_i2`1E!s1$`i2a6byteof!s6$ai2b2m!sd%bo").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#%Ekp%1p%2p%3p%4p%5p'2g0000S10Q!s%$g01@<S11g00_^S12g004DS13Q!s%1g004iS14O1O1S15O1S16O1!s4%7O1S18O1g000mS19g09[9S1:f2f1O2f3O2Q19f4g001GS1;Q!s%7g001fS1<!sx%=O1S1>O1S1?O1S1@!s<%AO1S1BO2g00b0S1Cg00;fS1DQ11Q12Q!t_%S1EO1S1Fg09[PS1Gg09\Mf5f4O2S1Hg002lS1Ig00d2S1JQ18f2O2S1Kg003IS1Lg003fS1M!um$!ue&Ng005NS1OQ1M!t5$S1Pg005kS1Qf4O1O2S1RO2S1SO2S1TO2S1UQ1Fg00DYS1V!s1$9O]S1Wf4g01[kS1Xg00aPS1Yf5f4f3O!tm$Zg09\dS1[Q1Ef4f0O3O3i201lpB0120Q1CQ1FQ1Gf3Q!t4%\!s6$V!s+$Zf0O3!sO%g002ES1]Q1TQ1LQ1NQ1OQ1PQ1Qf3!t|%^O2S1_g006KS1`!sH$^g0073S1aQ19f5Q!w/&7ZS1bQ1Qf5O1Q1PO2S1cg0086S1d!yT$00OS1eQ19Q1QQ1bg008[S1ff5!s[&g009=S1gQ1e!s8&O2S1hQ1B!t`$!s>%!s~$iO<f0O4S1jQ1cQ!tV$Q1:!x%'kf6O2!t/%R_S1l!tb+!wH+mQ1Qf6!s2%nQ!tm$Q!th-Q1fQ1kQ1mg00mKS1oQ!{i'!sL$eQ1eg09]CS1p!sW$!s%%lg09]cS1q!uG+Q1hf4!tE&!u6'!tR+rOBf6!tV&!sC,!tc&sO<f2O4S1tQ1ng009WS1uf7O1!uM%:<S1vQ1Qf7!sU%wQ1u!sn%bQ!s?%!sn&xQ1uf8!s?/8!s?%yg00:ZS1zg00;:S1{O1Q1DQ1{!wM$<FS1|Q1e!s3%dS1}!s3'=BS1~g00=fS20!s;'>QS21g00?0S22Q22g00?PS23g00@0S24!vN$0@[S25!u]$vO2S26g00A>S27Q!s<&NO2S28O4g00AeS29O7g00BEQ!t6&Q23O2S2:g00Bgf0f2Q1gg00CYS2;g00D9S2<O2Q1VQ!s6$E3f0f2O2Q2<O3dg00E_!tJ%f1O3O4S2=i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3g00F>S2>!vf$!tz$?f0i247__arith!sL$4S2@i255cstr1!s8$5i26!s5$0!s5$6i274cstr!s4$7i284Hdn!sB%8i293Hw!s3%9Q!{C&tQ1nQ!xk'!xW,!xH,y!v}%FZS2AQ1{g00G:S2Bg00GfS2C!ul$<O2S2Dg00HOS2Eg00I;S2FQ1eQ2DQ!sJ&=O2S2GO3g00IdS2HO2O2Q1z!y&$O3!y4-JPS2IQ1ef1O2Q!y1,JnS2J!wt,1Q!xz$Q23Q1~!s=8!y/$Q!xw$KRS2Kg00L9S2L!t\$4O2S2MO4Q29O7S2Ng00L\S2OQ22O1!sxCQ!ss$M>S2P!s7$5!#3A'2QQ2MO3S2R!t%+SO8Q2:Q2=!xw%!xk%!xb%i2:4__x1pB012:!sk$bQ1vf0O2!|`'OQ1Pf1O2O2pB1000pB112:f0Q1Qf9O1f!s?$2124!x|%!xs%!xk%!xc%!x\%O4!w?$MaS2T!t%%g00N<S2UQ1TQ1_O2S2VO2Q2>Q2V!s6$O2g00N\Q1NQ1RQ1MQ17O1S2W!#5e$f6Q1B!tt&!#3i%!uu$X!#5D7!#47,s!#6m&iO<f1O4S2YQ2X!#6b+6f5O2S2Zf7!t+&l!sa+!#7Y&2[!#4I+2\!#6]82ZQ2[Q!#6X6Q!#6S0Q1q!tl/!#6Z-OBf7!t8&!#6?+!tE&]O<f!~E$^Q2\!|9/!|W/9!#5o-9!s_%_g00OCS2`Q!#>1$8O2S2a!#;b2:O!xa$O2S2b!si&2a!y',!sS1;!t$%cO2S2d!sK,I!t0&:O2!sX3<!sX%eO2S2f!yr0000S2gQ!#<w$!sy%hQ2?!tR'e!y9%!tR5=!sx%iO2S2j!sv3k!ta'NO2S2lg00PeS2mg00QAS2n!so0>!so%of1O3pB0000i2;2Ha!|1$;S2pQ2lQ2m!v$02oO2S2q!|10;S2rg00P4S2s!v&,;O2Q2jO2S2tQ2fO2S2u!uQ'tO2S2v!s4'j!vf+2U!se,=!vi5?!t~%wO2S2xO2Q2q!vn5y!vn'!v=$z!vn-o!vn+2x!s\3{!u`&!v?2@!t?%|!v?,!v9'}!v97|O2S2~O2S30!v<031g00QeS32!uR&>O2S33Q!sR%4g00RFS35Q1VQ1eQ2~Q1vO3O1!s6&!sY%?O2S36!|S$O!v63A!tu$37O2S38Q1IQ36Q38O2O2Q2U!s3,O3!ue&39Q1]!s>'S3:!v5&38O2Q!#4a&!wR$!tH$@O2S3;!tB3B!|D%S3<O2S3=!vz%3=Q3<!wZ,S3>g00S<S3?Q3;!sA$S3@!sO$<Q1v!t<%2>!t%3C!uE%AO2S3B!tV,!s6$CQ3BO2S3D!yJ%3D!sn$!t?,Eg00ScS3FQ!sQ+G!vf&3B!vv$S3H!vw'!z%'!sM$I!tU3D!uX'JO2S3K!sc$!t5'Lg00TIS3MQ3IQ!sG%N!t5'J!sP$!x;'!u4'CO2S3!x$4E!t2'PO2S3QQ3O!t2,Rg00ToS3Sg00UKS3TQ3OQ!sO%UeS3VQ3UQ32!u<,DO2S3W!t03F!t0'XO2!sd&YQ!z&+3P!z&2!ss'EO2S3Z!ss3G!ss'[O2S3\!zL&3X!z2$\Q3X!z2+!s3'!uE,]!z2$!s>%S3^!z2'X!z23!tP'FO2S3_!tP3H!tP'`O2S3aQ!tX%b!z=&b!s6$!x|,cQ3?Q!sL+d!sJ$[!z8/3`!tB0G!#3z4I!t?'eO2S3fQ!tG%g!z=&g!z=2hQ3FQ!sL+i!w+'`!z8&j!w,-!tB'H!tB5J!tB'kO2S3lQ!tJ%m!z@0nQ3MQ!sB+o!t8'e!z;3!t5'I!t55K!|v%pO2S3qO2S3rQ!t@%sQ3r!t8,tQ3SQ3TQ!sE+ueS3vQ3uf0Q2mQ2lf>f0f1O2i2<1!#92$<S3wQ2l!#<18M!tE%xO2S3y!vY$!sW$zf?Q1gg012>g05<^!#:c&O2Q2?eS3{O1S3|!sy&3x!#;c:N!vZ'}!w\,~f3!tx&D!tx%!ts&40!ts<Q!ts$4!s'$2!ts+43fEQ!tX$44!s^&41!tX;R!tX&45!tX+46Q2@i2=7__sat13pB212=i2>!s7&!#E5$>i2?2z!#KK$?i2@!sC&!#Jj$@i2A6!s7$9!s6$A!sM%Q2?ei2B3H!sM&Bi2C2H!sI%Ci2D2H!#Es$Di2E2H!#F,$Ei2F2H!#F?$Fi2G2H!#FQ$Gi2H2H!#Fc$Hi2I2H!tw%Ii2J2H!tr%Ji2K2H!#H/$Ki2L2H!tF%Li2M1H!s1$M!tn-@i2N!u=&!sZ%N!s+$>!s+$=i2O!sC&!tC%O!s+$!#H-;Q!#FE$!#D=C2_Q2bQ2gQ2hQ2kQ2pQ2rQ2uQ2yQ2zQ2{Q2}Q31Q34Q39Q3:Q3>Q3@Q3EQ3GQ3LQ3NQ3RQ!#6f%YQ3]Q3^Q3cQ3dQ3hQ3iQ3nQ3oQ3tQ!{t-3wQ3zQ3|Q!z3'40Q43Q44Q46p-0p-!#GC-!s%72AQ1{Q2BQ2DQ2EQ!#O?+!s/%!#OE$@O2!s71?O2S47!s4'>O2S48O3O3O3Q!#Oc$S49!t%&!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/T!#X]'!s$~!s$v!#Z[,V^S4:Q1eQ!s+/!#Zm$8O2f4Q!#a/%O4f2!sD0:O2f6!sD,O4f1!sj69O2f5!sj-3!s>&7O2S4;O4O4!#[x&Q!#[s9!#\2WL!#^B$W<S4<!#kR$2S4=g00WaS4>Q26!#[4&4?Q!#\2H!#\t$3!ss+@Q4>!s<'6O2S4A!sy&O8!sx+!uHQ!tYT4<!#n$,4B!tf%CQ!uV1D!t^\!#_:C7Q4=!t6+E!t4'g00XHS4F!szYKQ4@!sz+Gg00XlS4H!s[7f<O6!w4]g00YPS4I!wP:O6!wRI4AQ4>g00Z4S4J!u:$P!s=$=Q4CO3Q4@O3!y,c!xzF4<Q!{M'!xr$K!xr2L!yoO4<Q1!#`F$4M!{J-3!t11N!uM+S4O!{W[L!w'N!uF,O8S4P!{:~K!vV+Q!t4+!{5^!#i&&!uZBM!tJ0!u\%R!vw[!{=:L!{=LNQ4>Q!{80KQ4AO3Q4M!{8-S4S!tpZ2!s_,4E!#4P|KQ28!x<+T!{lJ!w}%!xt,UO8S4V!tq~!#nR$Q!}6'BO2S4W!w,+!vG,Q!vG~Q!~0+!t1C4U!vfP!#;]+O8S4X!t+C!syGW!txJ!{IA!{C$4WQ2MO3!wM$!#5>$5O2S4Y!t0hY!s}$Q!vvK!#3i8!#;C9=O6!tLB@!#=7/!tN-!w%AR!u'$5!s2$WO2!x+-!s$?!#v/:!#v#$i2P4__x!#Y%$Pi2Q4__x!sB%Qi2R4__x4!s4$Ri2S4__x5!s4$Si2T4__x6!s4$Ti2U4__x7!s4$Ui2V4__x8!s4$Vi2W4__x9!s4$Wi2X5__x1!#k0$Xi2Y4__p!#w\$Yi2Z4__p!t[%Z!#SVG1VQ1ef2!#_g$4Z!s6'f8!#]w&!s8&3!#^w,f;!sU&[!sI&2>Q1vf4!#c1,f4O2f=!#Zw&!s]&5!s]$g00[;S4\!sA0;!#dZ$f6f=O2f5!#dG+!sF&:!t@&]!s6&=f:!sH+4[!s;'!sK&^!te0<!te/?O2Q2>f?f=!#bu+Q4^Q!t]2=!t]&>f?O2f@!t]/!#^L$OQ1Pf!#mY%!t4$;!st+!#^q&f@O2S4_!s^6>!s^-A!tT,_!s^&!#zj&vfD!#q>0!sI'lfA!vE$@!sO$fAQ1P!uZ$fJQ2>f@fA!t-$1b!t=&@O2!{V$!sq/!s+z12:!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Zf0!#ie5QO2S4`!#az2S!#az&aO2S4bQ45O2S4c!v|%4c!s6$Q1IQ!sA&Q2UQ4`Q4aO2!s9$aQ4`!sm&Q1QfTO1Q45Q4c!#b}%f8f9f;f<f>f?fAfBf4f2f1fHfIfLfMfNOL!~h$!#_{$=!#`@,?!s+$@!s+$!#b_&1bQ3p!wN$e!s8$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#a_$I!s+$J!s+$K!s+$!tF%!#aw/!s+$!#al/!s+$!#aaAO5!w1$S!vv&2WO2S4dO2Q1CQ1!#j?04!#j?46O!#~X&4e!sB35!sB,f!#3n&FQ1Gf6!$,$$Gf6!t&,5!t&57!sf'O2O3i2[1zpB012[g09^Ff5Q4eO!#x|%g00d\Q18Q4fO2O2g06E=Q4f!$+J%7!$+J-7O!$+J%4g!$+J8!$&B'2]!$+J-2O4Q4g!$+G+7f6O2S4hf8O!$+G,!t+$!$9E&4iQ!$98'4j!$+G84hQ4i!$+GJ!ti-!$+S-OBf8!t8&!$+G+!tE$O<f4O4Q4j!#fn,!#g4/:O!$+A,:O1O2Q!$+9'9O2S4kQ!$'J,4k!s1+2fO2Q2v!~Z/!$#<&eO2!$#9,i!#lj'!$%H/!#5|%!$#6'2w!$##2!#~|/!$#u/12;!t:'W!t:0W!t:+4d!#mg+l!t=7W!t=@4dO2S4m!t@0!$'>$!$#y&4n!tb$!sV'nO2Q3!#4b0!#}d%!$#?%!vG7|!u3/37!u3+3<!vG>3A!u0@3B!vG232!#}}&Q35Q3HO!#zf&3I!#z:&JQ3K!#5o$!#}@%!#;2-]!s;'!tk'!s1$!#z+&3Q!s?%3QQ3P!#<=,3?!#|x&!sD$P!#yG/X!t9$W!#{,$4o!vd%4o!#xv/Q3F!sI'!t~'X!#w^-3\!#x9,Q3MQ3ZQ3[!sS,[!#x313_Q3`O2Q3_!s[,!#wY$!s?%S4peQ4p!vM$!#z:$!vM$j!vM,l!vM'eQ3m!vM&!#yR$!vM2!s;%!vM'e!vM0s!v/&sQ3k!vM2!#y1$!sD$k!vM0q!#7&/J!#5~4L!#;H&qO2S4rQ3!s-$s!vv&s!vv4!sI&!uO'q!vI/!#|e-KO2Q3yO2S4tQ4!sW$!w80!s<+!s_$4q!#|E:LO2Q3}O2S4u!su$Q4u!wJ2!s?&S4veQ4v!#s+'!#yo:P!#6P$wO!#yl'Q!#{<'4w!~b,!uk+!#sm'2lQ!~4$12<Q44Q4lf6!#{<%I!#{<-!tH<W!tH%x!tH,fJQ3{!#6C'4!#|b;X!wj'y!}V+!#Hf:!#kD$!#u/+!#t_$;Q1!$;,$4z!s?&48Q2DO!#tn&S4{!#k~&{!si=!s%5BO1S4|O1S4}O1S4~O1O1S50O1S5!#^J$5!#vF04}O2!tF053!t=&!s/>!tX251O!s{2|O2S54!s~15!sl'!s/=!uj5!tJ5!sJG!s/6!tLj!t^H!t:F!t$Y!w>'g00[XS56!w8$!w>$5!x3%S57!sH+\AS58!wZ-~O2S59!sM$!#|R+!sH$g00\j!yi$MQ!$]f3!s%~!s%f7!$_A$!s$~!s$92Q59O3O3S5:!{I%!w;&]SS5;!s1%^<!s-&]!#q<&5<!s\$Q!sH$Q5<!~#'AO2O3S5=!|;->!x{'>!yGN!z7G!}q30!}q+4z!yY&?!tT+@!s[3!z1%!y{'!yT%!y]$!uM$!v%-Q54!s/'=Q47!#wn%!s|%A!uIO!sS+@!u[N!t$H!w%4!|~5!s/~!s/~!s/Q!#~R~!#~R}!s$7!#~f&Q!#~a:5O2f7!#~a54;f3!#~ZC6!sc27!s>&4O2S5B!#~Zz!#}P%!#ut'5C!#dHIMQ4>Q!#}}d!t>-!#}3~7!#|7+!t>,!#h1O9!#h1B2M!t50S5D!$%4^!#tb85C!#|yO!#tb0@!#|t$2M!#|tM!#zlD!#ysD!#w_D!#v7[!#tt,4G!uDF!#tfC!#qIa4@!$dJ$_;!w>$8Q18O3S5E!#o[`2NQ5D!zwE2N!z_G!t[+!#o,>!#o#@!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!#mt$!#mc<VQ1ef1!#kD$5F!s6'f5!#ki+!#mo&8!sK&G!#X+&>Q1vf3O2Q2Tf:Q2>f3f4!#Qh,!s\%4!#Pm$!#kk18!#kk%5f:O2!s\$!#mJ07!#QK,f:f7!sE+5GQ4]!tO09!#TW,f<O2S5HQ2>f<f:!tZ-4]!tP3:!tP&;f<!#oU$!t1+!#ls':!se+!s9+=O2S5I!tZ'H!s<&>O2Q!#mD&!t3'bf<Q4d!tj%!t`'=O2!s7&IQ2>f=!sG$!#[z0!s+h!#l9NY!#ky7WO2S5J!#Rk2Y!#Rk%5KO2S5LQ4yO2S5MO2Q1IQ!s6&Q2UQ5JQ5KO2Q5LQ5KQ5JQ4yQ5M!#kU/DfEf8f2fMfSfTO!#j]$4i2\!$L[%!#il$\!#i~,?!#j8,!#kp<!$X}7M!#Yq4O!#hq&!#X0$5N!#UV$5N!wY&!#lV~!#lV8\i2]!us&!#l[$]!s+$!#lm<2O6i2^3Hl!tz%^i2_2Hb!s2$_!{J$FQ1Wf3Q1XQ1Yf4f3f2O4O2S5OQ1\O3eQ!%&3$3Q1UO3g09__Q1Hf3Q1Tg00jaS5PQ19f3Q1H!#kJ'3O1g02C?S5Q!$qp$i0S5RQ!%#^1O2S5SO2!#kl83!sn&!#ig+3O1O2Q1HQ5SQ!%#i9aH!#jp,!s=$!tO$Q5Rf1f0O2O2i2`1mpB012`i2a1n!s1$ag09ah!%$59rOBO<!$ysLg02Md!tB%!#k9%Q!$p['5TO2g01aFS5U!$f5&vQ5T!#_J'!t|&TO2S5VQ5TO3!#4b'5T!#aj$!sO&VQ1vO3!zW$!uY'Q!$pi$Q!$qE+Q1e!#7v2!#I\$!#N}'48!#NS&!#Q8'GO3Q5?O3S5W!#N_%!s[,5W!s7%!#JA,!#H175Bf2!#G?,1!#G?%3O2S5X!#G=Cg02NF!#<]N!#D/96!$,:E4>g016I!s4$=Q4YO3S5Y!$,J+!$;>V5!$/^$!#Ho&Q5C!$-=/!#@4W!$1c$Y!$1c'!$/>'!#E2H2M!$E005Z!#>r[!#>`3!{1$f4!#>_'5Rf2!xX%[!z}/!$gY%5FO!$$F&lf4!%:C+b!s['\!#:AKYf!#=p%!{b&=!{b%<!{b'!s1$!s?&f1!|+&f2f6O!#5v$4i2b2z!$`m$!#5e$C!#6HA4O4O6g09bOS5]Q1Ef4Q1Gf5Q1KO2O3g09bmf5f4Q1KQ!#5k$4!#{<$b!#3S'!#{z%!#5I8!#3z,!$}m/<!%-yOQ!~G82GQ!#Ze'!%-C4!#R5/2O2f1Q!}^F!$:KG=!$:Kl2MQ4=!{f&!#P&3!{9S!{&-bQ1vf!zT,1f3O2!s6$!zKC!%-T'!#6y0f2f4O!y\%4!yhG!#<s%5O!#<X'!yt+Wf5f2O2!#Wt$ei2c3Hw!$8A$ci2d3Hd!#:_$di2e1V!s1$e!#:p$i2f1d!s1$fi2g2w'!s2$go").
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
