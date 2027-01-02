(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AxSymExec3Sound.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 506 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 13 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec CatExec CatSim SeqExec StoreOk SymExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import SymStepR AxSymExec3.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AxSymExec3Sound () := KReplay.lz_vm "#+RJI47Corelib4Init9Datatypes3nat00!sE,7Numbers7BinNums1Z!sD/!sc$5Peano2le00K!s}@2!sEA1C56Stdlib6ZArith6BinInt1Z=mod_pos_bound!sM<3div!sC=powK!uM?2!sD=8positive!sKI3!tS=mul!sC<6of_nat!sF<>pow!u|$nonnegC4!sN&9micromega;ZifyClasses7rew_iff!su<2le!siB5mkre!t~44Znat5Nat2Z6inj_le!xE25Logic2eq!x@5!sb-9i!u?'!w\@1!yJ<4list01I!u:5:ZM!uE,!tF$Proof!zw4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#4`=!sF%1I!{B;0!tZA=!tZ0C!yQ<4fi!#5$=2lt!{fB2K!{fM3!wnD5Psatz!s{P2!s{K6!s{N1!}@@2!|zF8!zRI3!{DE!#:T<6option!t^8!sk25!y^83and00!#8_<modulo!#;]<pow_le_mono_!yz79SatDivModCZ_div!#6o%!#97<!sW0mod!sW1!u:84True!u;>:pow!t?'!sJ;7div_modC!vC8no!#;Z<3add!#>u@neg!#>u15!ua$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!v$=1C99OSSVerify6!{5$s4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS9LiaFastAS9zify_done!|+@3!#@1F!#7YI1!|xF5!sJF3!sJF7!|TE!smG!#7X85False!#;^7!#4[71!sOK5!sOK7!sOK4!u~>3Pol!#AI-!#Ag5!#5$E7!sg>N02C:!{#p:AxSymExec33AX25ext_Z!#<eA2!~h88eq_ind_rC45stdpp9bitvector;definitions8bv_swrap!~w,N!~w+Nat1N!#HU0!sC2!#HU&!t2@;bv_unsigned!sPA7Z_to_bv!vt~AX26wrap64!#5a;4la!#?M=6shiftr!sd=ones!#7&<ltb!t%B!#Lc<3sub!z/~AX25two64!#LYA;!#MD%_re!#PQ<4of_N!zX9!sa%fl!#MhDapp!#Sd=N!#E-7!si/6!si$2!ts34Znat3N2Z7inj_mu!tX,!sG/7nat_N_Z!u;86!|m%C3!{5%7tactics<f_equal_help!tkB3inj!sI68ZifyInst7Inj_Z_Z!smB9and_morph!v'Ceq_iff!#I[;:comparison!#Ia=!sL/2!#5r?1!zir?!zi,Sound4AX2S:!~&%_mod!xT8!#SF$8inj_succ!zm=succ!#8\D!#3;<:pow!t1$_!~y=8ltb_spec!wJ<8BoolSpec!#DS=9mod_smal!#3/<7mod_!#Ct>7mul_1_!sh=?!#49$_mul_pow2!t\=land_!#5J?!sr%r_div!sr%!y-~!y-'8u_lit64a!#6-~X29zext_fast!t6~AX28!t6$litI!#<-?2bv00!#Gzq8PropExec6v_sraw!t,{9u64_range!#6o;sym!yR~!yR+>mod32_of_mod!#>f=7!{7%!{_=Bdiv_le_upper!#Mo$!#FWJ3!#FWB2!sGC3!#6}~!#6}'u!#48$_id!t=~!t=+=swrap32!#5U%!t@~!t@'7!#3N%C4ELinuxProcessSemantics5Riscv7Prelude4sext!sQA3Sem5alu32K!sN@5Instr5aluop08!szFlow32!~Z|w!~Z%!#:x<e_tran!{r=6mod_l!~:-7!#@N&MorphismsBsubrelation_proper!sU?:respectful!#XZ8!#l?>AP!t-$_instance_0!t9-Program6Basics4flip!sD=impl!tu?F!uL/!u%7!sY5@!sY1f!sS@5flip2!sH?Iiff_flip_impl_!t'-!s\5?R!sA'!s6%8symmetry!sQE<eq_S!sT%ic!t^??eq!xM&_proxy!wk<Dmul!#`B'!#_D%r!#>|~!#>|'two64_eq!#=l~X27ext_valI!~<:?!s<2<MemImageType7Segment00I!ts~X23env!#rl=!#fV&!tT~3AX26kentry00C!tW;7nat_ind!tV~AX24expr00!#9q~!#9q'know_ok!#qL<prod!tZt!#EP2erange_f!#lHC!#yt=!tw$1!#Zt~X26edenot!#8Y79False_ind!tR~AX2:find!#FC%!uc~X26clampi!t3~AX2;lin_trivial!uE~AX26lin_of!#Nj~X29lin!#K#7!zg,3fst!sC=s!$/u>eq!#`%~AX26zdiv64!t3~!t3$mod64I!#EqL!#WN<3leb!x@~!x@%t_sham!w{=4and!tT~!~S$mask_cove!#[@<3max!sC<4log!#YW<3min!ve~AX29z!#kb$64!{b=orb!y'Hmul!y'05!uC$8PeanoNat3Nat!y-~!y-&7two64m!#b_~!#b_'@!#8A+!$/k$!#9w77!#g>%!#e,G1!sLH3C5!#H1'!#eK%6PosDef3Pos7!sP%!#5A<7CompOpp!#O9<min!#c36!$1L%or!~Y>8max!sb$!#yzE6!}T~AX2:!#65$_eq!|q>opp!vl@!$%p?7pos_su!#r5=eqb!#Jjt!zL8?!#;&'!zK&!tB~!tB'4tden!t7~!t7+<!#>d$!uP~!uP23eq!#bO~!#bO'4l!v`~!v`/2uE!$<R9x!#Jf~3AX23l!#:e~3AX26two64z!#9Q~X27ones!t4~!t4%9!#Be$_eqK!t6~!#R+&!#NW~AX22ev!u<~!u<+2!#eNH64!#:2E:!sJ<!$II$!#tq~!#tq';mod_wrap_hi!#gRM!#A+~!#A+'7u_add!#KTs!#8E8!u~+neg!#}9D6!vJN2!vJ~!vJ/sub!vJ~!vJ-?!#M$'!#;l%!#@d?mul!vKN3!vK~!vK0ll64!$86@9bv_!$8^&!#F^99andb_prop!~NF!#pF{?!tw+!#ta$!w5N4!w5~!w51t64!tfN5!tf~!tf+8!tf$u!$<S?xo!#Sv<7log2_up!tz~!tz+:lxor!#UV$!veN6!xM~!xM/xor!vd><pos_div_eucl!$N#73and!$gT=;!$$q%mono!utN7!{C~!{C0rl!#6w~!#6w+>u_sra64!$T+B3l!zt?max_l!$C&s!|p9lor_ge_l!t;~!t;4!#wc~!#wc'9l!}EV9!th~!th+6u_!}D@;lan!$[M&!vH~!vH-and_le_!$%w85proj1!tW~!tW5!|&=;log2!$o''!#=hC9!#9/<pre!#Zk<:ones_equ!$u4=6ltb_l!$^f<!$$E6!|u~!|u,=!ve$highmask!#N3~!#N3&3!t3~!t3+4!t3~!t3+5!t3~!t3+6!t3~!t3+7!t3~!t3+8!#6ZM:!#>'~!#>',an!#QH~!#QH-u_addw!#II&!#_791!tY~!tY/subw!$@_~!$@_0<u_sll!t?'!#7/&4Bool!s'$8or!#N5$!#5u;!$FT$t!$FT-!#8D=e_lt!$>Y%!uT~!uT/rl!vm~!vm7ra!vm+!#]XB7mul_divK!#w2L!#[V~!#[V-mul!#PVI!tf%2!sRN3!sRN!~`~!~`,9!uf$hu!uhP5!sRN!#P,~!#P,'8u_div!u;Q7!sRN8!u;~!u;/remu!#_F~!#_F,u_ext_sx0!$_$&!#_F=;of!$``$!%8w>7!%8w%!sG+!$%h56leb_le!#Eg=!sF%!uw~!uw'>!uw,high!xO~!xO/ext_zx!xO~!xO3z!xO+!#B&~28blob_v!$;e~!#q8$b!zgApred_double!$p><!%$_+0!#6a~!#6a,!v<$!xft!v;2;xinside_a!$Cd~3AX25de!t2~!t2%6ealig!#|X~AX26xt_di!$|T~AX27lin_ge!z&~!z&,6estart!#MO~X25saddr!#Bn~!#Bn+5elenZ!t8~!t8+=!wm&!$0d~!$0d0!z<$!$38~!$38,!|\%!#vJ&!#<m:divid!#=5+!%:+3:!sG%_a!#[{=<!sJ&!$d4@9pow_add!#dxs!zj29xt_nowrap!#;G~X28lin_te!$uU~!t5$xt_con!t5~!t5$6lsub_e!#6{~!#6{$!$5b~!t3$:srl_exp!#:N~!#84$has_sr!#A7~AX2>!#4S'cale!#4T~!#4T'<!#;j$!#5m~!#5m0;deand!#4YA:mod_!#4]1!sJ3Amul_lt!#i5$pos_r!%XY';setoid_ring<Ring_polynom!$0J%!%5f+!sP/:!t/%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK7!sPL5!sPL4!sPL3C!sPD>mk_monpol_lis!#P+=quotrem!wHE3Mon00!sNFPol!wn:!sN2eq!sLE:norm!wi%!yfBe!yf-!#5w~X26a_bas!#7+~AX25a_of!$bO~AX24sx32!%>Y4divAZplus_mod_idemp!%6G=;add_simpl_r!$]|<neg!$YJ~AX2;coeffs_divk!wa~AX25un!#;f~!#;f$lspli!#Lt~!#Lt%4mkM!#QM~AX25mkS!#<o~3AX2>!#z7&_!vV$!#?:~X27lowbits!vU~!vU%Alu!#@F~!#@F%!uD&_k!{:~3AX2=and_low!wi&!#:1;!$aP'!$B@>5bv_eq!%StAbv_!%UQ0!t93mod_mod!$B<z=!tO&!%I6%!t{@@!%Uq%!%VH+!#CZ~!#CZ&and_mask_id!#8W2:Znumtheory;Z!#PK%mo!te~!te,>pow2!#Du%!#hf>7add_0!$7\~!$7\+A!#9V,!#G'A!te$!vI~!vI/<eqm_!&%H$!%K?~!%K?+;eqm_!%]]x!#e}8eqm!#}6~!#}60;unli!#Z-&!}f@C!}f'!}i~!}i7@!$6A-!#lIu!tCF!#SUt!tC9!#A:+!#RD~!#RD0D!#?/0_!%1&$!tG~!tG'7eqm_sym!#`%<add_assoc!x`~!x`1low!x_$zero!tC~!tC+=!#?q&!x]~!x]1?!u]/!|[~!|[/;mkAlu!yp~!yp2D!#Ck0!v{~!v{2C!#Cw/!ug&!{E<log2_spec!#<F@1!$HR=9!uY$inj'!sj=testb!#EU=;lt_ge_cas!%a$=A!#<`&_!t@$lo!%PH<?!sH$above_log2!$:15<andb_fals!$K#>!$KJ$!v?@6eq_d!%%G36Specif7sum!&4U$!wJBl!#y;~!#y;$mkAnd!&+U=!ua$!#5Bv!#Mz5!#dl~!#dl,!t8$!{jB!&1:$!#dH%r!#K\z5v_mul!t+~!#>^~!#>^,7!%`&%!u@{7alu!uB$!vH{m!wN$!|x~!|x'K!t3~AX26is_!#Yk~!t3$8pow2_log!vO~!vO&luK!z~~!z~+:mkMd!#>E~!#>E0>!v_'!#LLF7bv_divu!#<6<eqb_n!#YxB@!sm&!#M8~!#M83<!x1%!vx&!u]Dmodu!#5c}!&09>;lt_!%h#'!vgDmod!vg-!#5K~!$9`~!$9`$mkMdK!%]`~X29sym_state00!%b_J>Riscv!sE+=machine!smC!$Jy/instr!%ae~3AX28sidecond!t7~!t7$7scripts00C!vbY:fetch_wor!yj~3AX24s_pc!tsZ8is_ec!$X0C7DecodeC:d!s-$_any!wD~!wD$tepres!%d3~!ye%!|:$epK!uE~!uE-!$qk~!$qk+scs!#8S%;!t<~!t<'Step!s5$6st_okR!%|@H5bvmap!#7trSymStepR5mkstR!w3~!w3,mem!#@Zw!#902s_log!x?~!x?6:resv!uS~!uS+6s_res!#ju~!#ju'7regs_ok!uG~!uG'g!#l$~!#l$'8log_fla!wi~!wi&know!#?7Y>!#?7&result!#<C[4stepK!tRi1K!#@dL!#7^~!#7^';facts_of!z]~!z]%8!t8'!#@$~X24sse!$Tj~!#Fk01!#9oH6bv_eqbK!&AfC1!#K`@4BvW!v^~!}&%r_up!#Dm~AX24ridx!#3B~X26s_next!&9z{regupd!#R&}lui!&Gc}addi!#A?z9stepR!u7v7!xO&:!u6%!#^Fu!#5z8!#=U%!{~v!t>9!$$|%64_u!#8~M!%Q-{7v_auipc!yF{;!yF%!t2w!yH';!u9&_lit!vqN3!vq{4btgt!vn{>!vn%jal_link!vqz8btgt!vnR!$},~!$},+conc_expr!#|lw!#;v5ge!#G/~AX29!uI+!#V2~!#V2,!#3Rr7Seq!#9p%jal!#vl{4getr!|e{:!|e+!u6|9jalr_tgtZ!}kz<!t/'!#<&~!#<&-=!#:j+mod!#fRF;branch_!#eG$!#3cM5!%;8D<!t&&take!$MW~AX25sjum!#\Z{C!zJ%!uE'k_gen!t:~!t:-ft!t:$!vZ~X2=decide!tA&!t:~AX2;enum!t8~!t8,7sc_dirs!#7i~!#nk-1!#8z~!#nk,!%~0~!uG$c_reads!t5~!t5&hint!#^~~!#^~'C!{G0!$={~!$={0A!{S-!tD~!tD28sc!$&X~!$&X1!#nG'_cons!&DVHsize!#9bO6!#j3~!#j34C!#s9&!w{%_load!t|N7!t|~!t|6D!t|2store!t}N8!#:hz?!#:h$opimm_gen!&g>>Mtrans_co_eq_inv!&h}$m!sE&!&hOD=eq_Tran!%@t$!t8?NReflexive_partial_app!t9>!&kb,r!sa,!&naCI!sS,!s]0xy!s\?J!sR,eq_dom!sc,!u{E<eq_!uT+!#[Szsext64!#Q@Q9!&vBIz!#azu!zM'B!zM%shift!zP'!vBzz!vBW:!uo{<!}>'_gen!t_N;!#C#~X27mkAluwK!um{A!#4,,32!x]~<sext32_!&|t$!#OL~!#OL&!vX&!#<g$!x@N<!#Z;~!$DO&w!x?{D!}w1!xB~ec<z!xB~!xB7!$Bx$w!xAT=!w4{!#c]%op!w-%!taN>!ta{!#i0%fenc!#@oN?!#6W~!t^'i!t_N@!sRNA!sRNB!u_{=!u_%mul!#W4u!#qK8mkMd!#57TC!#\T~!$Hj%w!#GV~!w+%!#51%!w-~!w-0!#3|%!#N{F6awidth!#N|OD!#L~~!#L~4A!#N|2r!tzNE!tz~!tzFsc!&v}Hmoop!wJPF!uN~!uN6B!uN2amo!uOHcsr!uORG!sRNH!tRG4ffmt!tQPI!sRNJ!u}Hfma!u}RK!}sHfari!t#RL!sRNM!tSIsgn!tSRN!t#G9fminmax!t&RO!u'Icmp!t#RP!t#G7fcvt_ty!t$PQ!u%Imvdir!t#PR!sRNS!$U5~!%k8'0!#4f~!#4f&:Carry!s6$7zf_ki!&v;~!&v;,!$Hau!#7>8!'A7$!'>N/5Lists7ListDef6Forall!'[Gs7CatExec6wbyte!#mj~AX26a!$iM%!{&9!$IrA@word_to_le_!t{%!%Sx:3ap!&\K~!&\K'9elenZ_lit!{k~!{k7@!x|%_app_intro!tN~!tN7:!tN&on!#c{E>flip!#c},!sWEimpl!sW-!uR~!uR68zf_piec!+Bk,!}A9!#x6~AX25ktrim!{J23Nat3add!|QK6BvBase!$,L$!|F:!sz$subC!uf;firstn!$rg'!'8D6!'0Q5!'qX,7inj_add!#[QyA!uT0!%KC~!%KC-D!v5%_!vy1!vC?!'3M5!vC-;!'tu$b_max!wQ;5skip!#Q,~!#Q,'C!t8$!uS1".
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#$UZp%1p%2p%3p%4p'2g0000S10Q10g000OS11g000mS12f1g001GS13Q!s%7g001fS14O1O1S15O1S16O1S17O1!s9%8O1S19O2g002ES1:g002lS1;!s~$3IS1<g003fS1=g004DS1>g004iS1?!sf%@g005NS1AQ1=Q1>!s%'!sD&BO1S1CO1S1Dg005kS1Ef3O1O2S1FO2S1GO2S1HQ1<Q1@Q1AQ1DQ1Ef2!sH%IO2S1Jg006KS1K!sH$Ig0073S1LQ12f2Q!u/&7ZS1M!s_&Q1DO2S1Ng0086S1OQ10Q11Q12Q1EQ1Mg008[S1Pf2!sV&g009=S1Q!sK$!tI&Q19!tX$!s;%!sv$RO<f0O4S1SQ!t&$9WS1Tf3O1!sz%:<S1UQ!uS,Vg00:ZS1Wg00;:S1X!t7$;fS1YQ!s3&<FS1ZQ11!s3%dS1[!s3'=BS1\g00=fS1]!s;'>QS1^g00?0S1_Q1_g00?PS1`g00@0S1aQ!y%$@[S1b!u+$UO2S1cg00A>S1dQ!s<&@O2S1eO4g00AeS1fO7S1gg00BEQ!t9&Q1`O2S1hg00Bgf0f2Q1Qg00CYS1ig00D9S1j!w;$DYS1kQ!s;$E3f0f2O2Q1jO3dg00E_!tR%f1O3O4S1li204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00F>S1mQ1U!u&&nf0i237__arith!sL$3S1oi244cstr!s7$4i253Hn0!s3$5Q!wq$Q!wl'V!v?%FZS1pQ1Xg00G:S1qg00GfS1r!t~$4O2S1sg00HOS1tg00I;S1u!sA$sQ!sJ&5O2O3g00IdS1vO!uk$W!xA$O3Q!xK,JPS1wQ11f!yd$!xH+JnS1x!w0,^Q!x9$Q1`Q1\!s=9a!tC$cg00KRS1yg00L9S1z!s<$?O2S1{O4Q!x6%|g00L\S1}Q1_O1!sxCQ!ss$M>S1~!s7$b!{R+20Q1{O3S21!t%'22O8Q1hQ1l!x-%!wz%!wq%i264__x1pB0126!sk$MQ1Uf0O2!s0%!~5%f1O2O2pB1000pB1126f0Q1Ef5O!vB$!x?%!x4%!x,%O4!w,$MaS23!so%g00N<S24Q1HQ1JO2S25O2Q1mQ25!s6$!zT$N\Q1@Q1F!#4<0C!#5D%26O1S27Q!#3F$3Q19!tt&!}o$!uu&8Q!#3<3Q1Pf3!sL+!#32&3!#32-RO<f1O4S29Q28Q1Tf4O!v%&Q1Ef4!~u$2:Q1Tf6!s?/6!s?%;g00OCS2<f5!#5c27O!vY$S2=O2S2>!v}&5!v},!sU18!sw%?O2S2@O2S2A!sN';f7!sS39!sS%BO2S2C!wg0000S2Dg00P4S2EQ1;f6Q!sv%FQ!tX%G!s~&2FO2Q!t4+24Q1;f8!t73:!u;'HO2S2IQ!t<7JQ!#83$!u2%KQ1n!sz'B!xV%1UQ2H!s\3L!uU'!tk$Mg00PeS2Ng00QAS2O!tT0;!ue%Pf1O3pB0000i272Ha!zz$7S2QQ2MQ2N!vw02PO2S2RO2S2S!z}-7S2T!t~'!sH$U!t~,!t>+<!t>%V!u5+!v42=!v4'W!uL3X!tX&!u72>!sw%Y!u7,!u1'Z!u17YO2S2[!},07S2\g00QeS2]f;Q2WO2S2^g00RFS2_Q1kQ11Q2WQ1UO!{R$kQ11f<g00R_S2`Q1AQ2[Q1;f<Q2[O2O2Q24!s2+O3!u5'aQ1:!s=&S2b!x&'[O2Q!~''Q24f=!v-3?!uU%cO2S2dO2S2e!~?&eQ2d!yG,S2fg00S<S2gf=!s@$S2h!sN$dQ1U!t3&m!t'3@!w3'iQ24f>Q2iO2S2j!|V%2j!s`$!t0,kg00ScS2l!sP+m!v;'i!v;$S2n!s7&1;f?!t;3A!u@%oO2S2pO2S2q!s[$!t+'rg00TIS2sf?Q!sF%t!t+'p!sO$!s4'4f@!t%3B!u>'uO2S2vf@!s},wg00ToS2xg00UKS2yf@Q!sM%zeS2{Q2zQ2]Q1;fA!s{3C!s{'|O2!sY&}Q!x~,u!x~0Q1;fB!sh3D!sh'~O2S30Q!yC&|Q1;Q30Q2|!yD&!s3,!u-+31Q1:!s>'S3!~J+|!yF1Q1;fC!tE3E!tE&33O2S34Q!tM%!#8g%35!s6$!xD+36Q2gQ!sL+7!yJ$~!yJ/33!t7&D!t73F!t7'8O2S39Q!t?%:!yU%3:!yU13;Q2lQ!sL+<!vV&33!yQ%3=!vg+Q1;fE!t:3G!t:'>O2S3?Q!tB%@!yY/3AQ2sQ!sB+B!t0'8!yU1Q1;fF!t,3H!z[$3CO2S3DO2S3EQ!t8%FQ3E!t0,GQ2xQ2yQ!sE+HeS3IQ3HQ1oQ1nei283H1!#>E$8i293H1!#>X$9i2:2H9!s2$:i2;2H8!s2$;i2<2H7!s2$<i2=2H6!s2$=i2>2H5!s2$>i2?2H!#>B$?i2@2H!#>T$@i2A2H!#>f$Ai2B2H!tG%Bi2C2H!tF%Ci2D6__sat!sB%Di2E!s6%!s^%Ei2F!s6%!sz%Fi2G!s6%!t>%Gi2H!s6%!tZ%Hi2I!s6%!tv%Ii2J5cstr!t=%J!s+$!#@=%Q!#>6/!#>#+2;Q2>Q2DQ2GQ2JQ2KQ2LQ2QQ2TQ2UQ2XQ2ZQ2\Q2^Q2aQ2bQ2fQ2hQ2kQ2mQ2rQ2tQ2wQ!}q&}Q31Q32Q36Q37Q3;Q3<Q3AQ3BQ3GQ!w`$p-0p-!#@H$!s%5pQ1XQ1qQ1sQ1tQ!#FV26O2S3JO3Q!#FT$S3K!sX&!s/B!#F{&!s$'!#G',VnS3L!zT$!s+-!#G=$7O2S3Mf7Q!#Lq%O4f2!sA&5O2S3NO4f!sX14O2S3Of3!s5&!t}$PO4O4!#H,&Q!#H$:!#H?V!#H/$>g00WLS3Q!#R-%O2S3Rg00X1S3SQ1c!#GF&3TQ!#HDH!s}%!}/$UQ3S!s7&3Q!#S9+O2S3V!s~&O8S3W!t$,!uUncQ1dQ3R!u6+X!t4'g00XXS3Y!sc7g00Y<S3Z!sB7f9O6S3[!tEA3U!tE2\O7O8!uWYg00Y`S3]!sY83TO6!wXI3VQ3Sg00ZDS3^!v9$~!s=$R!wa,!xl0_O3Q3UO3!wh-`!wh{yQ1e!vI+a!t4Bg00Zg!s?7O5S3bQ!#O{L!wf/cO8O8S3d!uX[g!s_C22!thMd!|<-!#DW$3!v='O8!y]F!t-@{Q1yQ20!sv&!srC!|-9Q!|%::O6!#3tH!uN+f!|6$!uT+7!vCI21!yJ$b!s2$7O2!v;-!s$,!#Tu:!#Tm$i2K4__x!s4%Ki2L4__x3!s4$Li2M4__x4!s4$Mi2N4__x5!s4$Ni2O4__x6!s4$Oi2P4__x7!s4$Pi2Q4__p!#Uw$Qi2R4__p!t0%R!#:N?kQ11f4!#Ah%g!s6&7f4!#@0&!#DU$f5O2Q23f9Q1mf8f6!#Bd+!sX&6!sh$g00[KS3h!sA22`Q1Af7f8O2f9!#Ei+!#Mc-f9!#N[0!#ON1f5O2!#OF&f8!sQ3Mf5Q1D!tp%>Q1m!t9%!#Tj%!se$7O2!wt$!s^/!s+D126!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$Rf0!#Go/!#eJ3J!#EJ&iO2S3j!sE3I!sE'kO2S3l!#V|'24fHQ!sZ%mO2Q3mQ3jQ3ifHQ3kQ3l!sa&f8f;f<f=f@fEfFO@!z2$3Q1MQ3C!ut$e!s8$!#DU$!#Dg%!s+$;!s+$<!s+$=!s+$>!s+$?!s+$!sn%A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$!#CD/O5!uE$G!#S?&7O2S3nO2!#[o%4!#[o-4O!#[o%3o!#[o84!sL+!#[o&4O!#[o12O4Q3oQ1Tf5O!#[S,5!sN%Tf7!s</7!s<$2<!#Yx%!zT&6!wI,C!s1,I!z?3K!uF'!#YE,7!#W6'3n!sV2!#Vt-27!#Ve2!#Vb/!sb0!sC$EQ1;f9Q2RO2S3pQ2H!tf+3pO2Q2S!z@0!#V{$!w8'VO2O!#[X1!#GG/!u?&Y!u?0c!u?+2i!u??o!u?@2p!u?3]!#UK%Q2_Q2nO!#4:&?!#R3&pQ2q!#XI$!#Tm$!#3?,1:!s:&!tg'p!#Q{/v!s?%2vQ2u!#4X,2g!#TX%!sC$u!#QH-2|Q24fA!#Rz%q!vq%3q!#P~/Q2l!sH&!#O_&|!#Om-30!#PH,Q2sfBQ2~!sR,~!#Vp1CQ33O2fC!sX,xQ2y!s=&S3reQ3rQ2]!#R=&Q2_Q3=!vC'Q3!vD'38Q3@!#UI%!#Q]$!vE0!s;'!zH'8!vF/3F!s?%3FQ3>!vF0!#QD&!sD$>!#Ti/D!yo&GQ!#4S$sQ!#R<$t!vR&t!vR3Q!sI&!u0'D!v#/1;Q3j!sp$!v[1!s<,!s[%k!#Sw4I!#6;2K!#6;&uO2S3vQ3iO2Q3v!w#1Q!s?&S3weQ3w!#O-B!#O$'!#N}$3Q1!#h2$3x!s?&3JQ1s!#NP$vO2S3y!#Ns&y!si=!s%59O1S3zO1S3{O1S3|O1O1S3}O1S3~!t>$40!sl03{O2!tF04!u$'!s/>!tX23!z[$!s7/zO2S4!s~23!sl'!s/=!ua4g00[h!s~$!t+$40!sy$!sB+\QS44!sE$!#Ru&3|O2S45!sJ'Q1sQ!sH$g00]:!s7$!#m}-!s%~!s%l26!#or$!s$~!s$92Q45!#U{&S46!wI'2!wD+]cS47!s1%^L!s-&m!#G:&48!ze'8O2O3S49!s6'7O2!#Vx&!y-$:!y}<!{i5!z[G!z#P!tL>!s/6:!se4!t:F!t$G!~K>!w@,7!s+$8!w]$Q49!va-;!sv';!tBN!u2G!~G3}!~G+3x!~<1<!sa'!voX!se,!voj!v15!w%5!s/~!s/~!s/R!#`}2!s$~!s$~O!#c/,Q!#c&43P!#bx13O!#bn,!s+&Mf3!sJ-7Q3N!#blz3fQ!#bM/4=!#Y+I{Q3SQ3_!#U_'!#ZfY!t>L!#Z>'B!#7Z$>!u-0!tN\!#cRFf!#ZY2!#ZB:[!#[PD!su-S4?!u/^!#b}94=!#b}K_!x0$!#bx-fQ4>O3Q1{!#bc,!#]FC!#glZ!#iOJ!tv%!xXe!#hW+!x-;!#cGFU!xz'!#h/H!#f@D!#d0[!#f5CQ!#erQf!#cxNx!v`\V!#d7Jc!u4P_!#f-j3f!$9u$_K!t+$eg00_n!#FY$3S4@!#fE`1|Q4?!#3PD1|!#3PF!t[+!#e_2!#ekL!#ec$!#e[$!#eS$!#eK$!#eC$!#e;$!#e3$!#dzA1!#Qa,f1f5!#T<+!s8$2!sE/!$#-$S4A!sI'mQ1Uf3!#cP$:Q1mf3f4!#ST,3gQ!#e318!#e3%5f:O2!sR$!t=17!t=/:f7!sE+4A!s;'!tR&B!tR09!#V#,f<O2S4CQ1mf<f:!t]-4B!t]3:!t]&;f<O2f=!#fj9=O2S4D!s?%!sE04C!s;04C!sW&>O!#_w&@!#fz4<Q3n!t|%!tr'=O2!s7&DQ1mf=!sG$!#f{Q!s+G!#gGO!#gA1K!#We2M!#We%4EO2S4!$+}3L!sE'GO2S4HO2Q1;Q4FQ4G!#^b$KQ4EO2!s8$EfKQ4GQ4Hf2f3f5f6f8f9!#gA%?fDfHfIO!#f5$3!$1p2J!sv%3uO2S4I!#[G$4I!v^&ei2S3H1!$'m$S!s+$!#grd!#glAi2T!$+K$!$-O$Ti2U!s6%!tH%U!s+$!#h4/!s+$Ci2V1!si%VQ!$Eq,`Lg00b0f3f2f1O4S4J!uZ&J!uZ,W2Hn!~H$Wi2X1z!s1$Xi2Y1!s<%Yi2Z2lo!s2$Zo").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#,Fmp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2g00CYS10g0000S11Q11g000OS12g00MaS13g007ZS14g00:<S15f0O2S16g00F>S17f0g003IS18g003fS19g004DS1:g004iS1;O1O1S1<Q19Q1:!s%4!sE&=O1S1>O1!s4%?O1S1@O2S1AO2O2S1Bg00bPS1CQ!tg$N<S1DQ10Q12f4g00bnS1Eg00cUS1Fg00_nS1GQ1>O1S1Hg00d2S1If2O1O2Q1Dg002lS1Jg00dRS1KQ1GQ!tA%Lg00e<S1MQ1Lf1!tI%NQ18Q1<g005NS1O!u=$!t#$Pg005kS1Qf3O1O2S1RO2S1SO2!sW%Q1OQ1PQ1Q!tF%S1TO2S1UO2S1VO2Q1Vi202sxn0112000020101S1WQ1AO2!u]%DYS1XQ12!u`&5Q11Q12f3g00ebS1Yg00gGS1Zg00geS1[f2!tC,4!tC%\O2g00hES1]Q1RO1S1^O2O1S1_!s{%g00hcS1`Q1ZQ1[f3!sg,5!sg%aO2Q1]Q1\O1S1bO2S1cg00i@S1d!v%$;O1g00i`S1eQ1\!s9'!vY%fO2Q1YQ1cO1Q!t|$R_S1gQ1eQ1cQ!sf,Q1\O2S1h!ty$j=S1iO2O1n010!s#$!v<$i211ni222n0!vP$1!s?%11122Q1_!vd00S1jf0O3i231zpB0123Q!yP$Q1Df1!v~$S1k!s6$!v|%jQ!yd+5Q1EQ1FQ1HQ1I!xG'l!sF$Jf0!xH'!t~$mO2Q1SO2S1nO2Q1n!tR-000!t5$O3!tM%S1o!tP%f1Q!s1'Q1Jf1!sg&p!t[-!xY1!v^$Zf0Q!w~'q!sH%Q!wy$f1Q!wZ%rQ!w3+r!w3$Q!w-&rQ1hO2Q!vq7!vf6q!vf1!v53!u~'2Q1mO2S1s!u5&tO2Q1t!uv6S1u!uy'!wH+Q1pQ1U!{I$!ui<f0O1!u^+f1!uS'f1!uR-f1!uQJ0!uQ$!sz$!uU3!tl-T!tl's!xS%!#5=$v!}A'6KS1wQ1<f1g009=S1x!sV'Jf3!y,'aO2!~\'f!yO$yO2S1zO!u_&f0Q1zO3S1{eS1|Q1{Q!sl&a!sH+!s3$3S1}eS1~Q1}g009WS20f6O1Q14Q15Q1Qf6!zU$21Q20f8!s?/8!s?%2g00OCS23f7!#4:29!}R&24O2S25!sa%f7O2!sk'!sU1:!sU'6!sH,Jf9!sM3!~P'27O2S28O2S29pB1000!s+%S2:g00P4S2;Q1Jf8Q26O2S2<!vJ&!s3$=O2S2>!t3&2<!t`1f!t#$?!s;,!w?$:!tV3<!tV'@O2S2A!sb&!t^$BO2O2!tb1CQ!xA$Q1!sT$DQ17!t%$<O2S2E!t7'@O2!s?'A!sg3F!sK'!sY$Gg00PeS2Hg00QAS2I!t&%f1!y{$000i242Ha!z/$4S2JQ2GQ2H!si'!t'/!sF$K!tl'!uS'=!xK%LO2S2MQ!tp,!sF'>!sF%N!u#,!v;1?!sF%OO2S2P!uA3Q!t\&!u+&!sZ'@!sZ%R!u;,!u5'S!u51!t9$2RO2S2T!u@3U!u@%f;O2S2V!u0+f!vT$W!t{/f!xs$X!tk3Y!tk/f>!t[5Z!t[5f>O2S2[!tZ3\g00QeS2]f?!v>3A!ub%^O2S2_O2S2`g00RFS2a!#4V%2_Q15O3O1!}c&@Q1g!se$!sn1B!sn%bO2S2cQ1Jf@Q2c!~x%D!s2+O3!uS'dg002ES2e!sB&S2f!v1&!s4%gQ13!{\+fA!t<3C!t<%hO2S2iO2S2j!xn%2jQ2i!{Z,S2kg00S<S2lfA!s@$S2m!sN$iQ15O2!t3$!#343D!|^'nQ1DfBQ2nO2S2o!}=%2o!s`$!t0,pg00ScS2q!sP+r!vX'n!vX$!#8>&JfC!t83E!t8'sO2S2t!sU$!s~'ug00TIS2vfCQ!sF%w!s~'s!sO$S2x!t%'DfD!t%3F!t%'yO2S2zfD!t$,{g00ToS2|g00UKS2}fDQ!sM%~eS30Q2~Q2]Q1JfE!s{3G!w=$3!s'$2O2S3!#8S%fCO2S34O2S35Q!yP+34!yP0Q1JfF!sx3H!sx%6O2S37O2S38!yu/fDO2S39Q1JQ38Q39!yf&!s3,!uK+3:Q2e!s>'S3;!yc&39!xS&!#6>,G!tR3I!tR%<O2S3=O2S3>!tL&EO2S3?O2S3!#5f%3@Q3?!xk-3AQ2lQ3>!s<$S3B!sJ$?!yq4fFO2S3C!tN&H!tN3J!tN%!ub$!tA$FQ3!vo$G!z1%3G!z113HQ2qQ!sL+I!w5'C!y,%3J!w6+Q1JfI!t=3K!t=%KO2S3LO2S3M!tt&GO2S3NO2!zE/3OQ2vQ3MQ3NO2S3P!t:'N!t:&Q!zA+Q1JfJ!t:3L!t:%RO2S3SO2S3T!t:&HO2S3UO2S3VQ3T!t=,WQ2|Q2}Q3TQ!sE%XeS3YQ3Xg00:ZS3Zg00;:S3[O1g00;fS3\Q!s3&<FS3]Q12!s3%dS3^!s3'=BS3_g00=fS3`!s;'>QS3ag00?0S3bQ3bg00?PS3cg00@0S3d!#A8$@[S3e!uW$5O2S3fg00A>S3gQ!s<&!yK$hO4g00AeS3iO7S3jg00BEQ!t9&Q3cO2S3kg00Bgf0f2Q1xQ10g00D9S3lO!#A;$0g00E3f0f2O2Q3lO3dg00E_!tH%f1O3O4S3mi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q2Ef0i287__arith!s<$8Q2Eei293H10!s7$9i2:2H9!s2$:i2;2H8!s2$;i2<2H7!s2$<i2=2H6!s2$=i2>2H5!s2$>i2?2H4!s2$?i2@2H3!s2$@i2A2H2!s2$Ai2B2H1!s2$Bi2C2H!tF%Ci2D1H!s1$Di2E6__sat!sM%Ei2F!s6%!si%Fi2G!s6%!t,%Gi2H!s6%!tI%Hi2I!s6%!te%Ii2J!s6%!u%%Ji2K!s6%!uE%Ki2L!s6%!ua%Li2M5cstr!th%Mi2N4cstr!s4$Ni2O5heq_k!s5$Oi2P!s5$u!s5$PQ!#FS%~Q1}Q!#F2%!#E{+22Q25Q2:Q2>Q2CQ2DQ2FQ2JQ2KQ2MQ2QQ2SQ2UQ2VQ2YQ2ZQ2\Q2`Q2dQ2fQ2kQ2mQ2pQ2rQ2uQ2wQ2{Q!#7F$35Q3:Q3;Q3AQ3BQ3HQ3IQ3OQ3PQ3WQ!|?$p-0p-!#Jk$!s%9g00FZS3nQ3[g00G:S3og00I;S3p!sD%GfS3q!s1%1fS3rO2S3sg00]cS3t!s>%^LS3u!s1&mS3v!#Re%S3wQ!sa+GS3xQ3xQ3rO1O1S3yO2S3zO3S3{O3g00HOS3|Q!tC$Q3s!s^%Q!sY&yO1S3}O1S3~O2S40!sW$IdS41O2S42O2S43Q!u9$Q!s/}3o!tl'{Q3sO3Q!tG%4!sN'4!si=!sJG!sSP4!sSa!sJ}!u<~!u<@ZQ3[O1O3!s$~!s$4Q!#9k+VnS45Q12Q!s+-g00JPS46Q12f7O2S47f3Q!#:9%O4f!sR+!sG$9O2S48f5!sG,S49O4f1!sx/!sR&8O2S4:f4!sR/;f9!sD&6O2S4<O4O4Q!#;A+JnS4=!#:%+aQ3b!s%$cQ!s=:3_!s=9!#;V%L9S4>!s1%WLS4?Q1!#N_$4@g00X1S4AQ3fO4Q3iO7S4Bg00L\S4CQ3bO1!t&@Q!s}$Q1=O2S4DQ4A!s7'>O2S4E!sy&O8Q!ss'!uMmQ3fQ3gQ4@!u-+F!t4'g00XXS4G!sc7g00Y<S4H!sB7f;O6S4I!uhBD!tE0!uT{!vf%4?Q4?!#hG%O2S4JQ!wq1KQ!wlO:!ss$!#i?'4!#Cn$4M!w~-!sC&2S4N!x'c!tkLE!uK0!yC~Q4J!vX+O!t4,G!suWg00KRS4PQ4M!sz+Q!u_BM!tR0!ua]g00Y`S4R!w=:O6!w?JNQ4Ag00ZDS4S!~|%M>S4T!sB$JQ4EO3Q4MO3!w_~!w_$4PQ3h!vc+U!t4Bg00Zg!s?7O5S4V!upI!tC%!#3A,WO8O8S4X!uX[j!s_C!t]G!}8%;O2S4Y!th+Z!t$,FO8!}C]!vuCQ!vZR!|X,[!te^!vWi!zp$!#OA%PO2S4\!#5H0!#5E%]O2S4^!{6+!tH,O!u8_!tnF!#6I&S4_!t4D[!wLP!#<P&S4`!u:G!syG^!sy+a!{;l4LO2S4b!t$+c!t$`4YQ4A!xd&4\Q4b!xA6!v|:!#8984_Q!#>O9<O6S4dO7S4e!t&,ZO8!s$?Q3kQ3mpB212!#R6$!#R+$7i2Q4__x1pB012Qi2R4__x2!s4$Ri2S4__x!#r@$Si2T4__x4!s4$Ti2U4__x5!s4$Ui2V4__x6!s4$Vi2W4__x7!s4$Wi2X4__x8!s4$Xi2Y4__x9!s4$Yi2Z4__p!tL%Zi2[4__p!tL%[!#Q'C!#gk%7!#\,$4f!s6&3f7!#[J&!#`H$!#Fj$gQ13f;Q17f4f9!#^@+Q!s^+;f4!s^,!s8$8!#eJ,f:!t5&h!t%0!#aJ-f=O2S4iQ17f=f:!t1/hg00[KS4j!t,07!#b}$f;f<O2f>!#b`+!#kR-f?O2S4k!s?%!#]p%4l!#lq+!uR$m!t\&@O2S4n!sR/Q!sR-!#_1$!t7$2Q!sM1S4o!sv&;O2S4p!s3&!sv$q!s3&BO2S4r!t'1kQ4k!uD&=!t,&@O2O3Q13Q4kfHO2Q!u21!s+t12Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[f0Q17fL!$+a%!#fX,L!#b]2N!#EW$sO2S4tO2S4u!#b]%JO2S4vO2S4w!#n`$LQ!sG%xQ4vQ4uQ4t!sf&Q1QfMO1Q4wfLfJf2f5f8f9f;f<f=f>f?f@fDfEfFfGfKOJ!}V$8!wC&IO2S4ye!s:$!#_E%!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#_$$I!s+$!tN%K!s+$L!s+$M!s+$N!s+$O!s+$PO4!#t'&yO2S4zQ2eQ1Jf4!v[3!#|^$4{O2O2S4|!vX&!s3$}!#}Z&DQ4|Q4}O2S4~!#cP%2f1Q4~O3S50eQ50!sP&4{!sE+3Q4{O3S51eQ51Q20f7!#}c-7!tD$52Q20f9!s?/9!s?%3Q23!#|9%Q4m!sE&2!#}a+2AO2S54!z0/Q2;Q28Q2?O2Q29!sN'B!yS2;!uv&2L!ug$5!#vP&9O2S56O!#|61!#`X/!#x7$:O2Q2EQ4p!#x&/<O2S57!sc3!#x#,=!#x#2!#w|/2XO2S58!|I-4!#{h%2R!t>%!sN&^O2Q2g!t4;Q2h!t5Ai!#y%0Q2]!#w?%!#r,+2c!#xW0A!#q`%2iQ1J!#v]&59O2Q2j!#5n-e!sB&!#x-&i!#qI-!#vU$7Q2oQ2n!#6},2l!#vM%!sC$n!#pa-2sQ1D!#uk&5:!x5%5:!#p2/Q2q!sH&Q!#u|+J!#u>&5;!#oI,Q2v!s>&!u^'y!#9+$5<!#oB'fEQ32O2fE!s[,|Q2}!s=&S5=eQ5=Q2]!#t/&!#uZ,9!#uZ03>!vT&3?Q1J!#sA&O2Q3@!vR0!s@'!#tv&?O2S5>!vV,!#rz$7Q3GQ3C!vV0!#rw&!sD$C!vW/3NQ1D!#r&'5!$,-%5?!vX3!sI'Q!#r<+J!#qG&!vW1!s<,!uS%U!vX&@!vX+Q1JfK!#3`2M!~%%!}`$BO2S5!#{_%fIO2S5DO2Q5C!w01Q5CQ5DO2S5EeQ5E!t;$!#a0$!#_r&!#^C%!t#$F!#^?&!#EEZ3gQ!#MO+5G!#C7'5G!#Bs<!#Bk$!ul$7Q!$Cw%5H!s3&1!|m0Q!$;Z&fKO2S5IfIO!#oN$8!x]&4vO2!#9-p!#8zAi2\!#ov$!t>%\i2]7!#qF$!#ox$]!s+$!#9C63!#B%+!wB$JQ17f1Q4}!#6D$KQ1!#Aq%!$:O%0!$:O%7Q1Yf3!$:O-4!$@k/ef5!$AM+S5L!#~9$Yf4!$:k-!sY/f!{'$!$:wL3!$:w/0!$=N-0!$@]/!#:0%Mf3O2f3!$@>7f8Q!$:y-!$3K3!si&NO!$;0+3O2S5OO2S5PO!$:f+5PO3S5QeQ5Q!sx&5N!sE+4Q5NO3S5ReQ5Rg00k!#3k%f5g00lLS5S!u',!$:r$5TO1S5U!#G6'!$5N,!sG&VO3g0086S5WQ!#Ho,O!wj$0i2^1x!{?$^!s>-!#[#$ljS5X!s~&1f0O3O1i2_1y!sU$_!s[%S5Yf5f5!uA%f5O2S5ZQ5UQ5Vg00mHS5[g00mmS5\!tK'2Q5SQ5S!tL$!tG'!s1,5\!v4'Sf0O!|c$!s>%T!sy%nKS5]Q5\!s%&!sz+1F!s}&5SQ1Og00o1!vF$P!w}'PO2S5^!vW&!v=&Q5[Q11!sn-IQ1Q!tj1g00oRf8!sW'!ss&!v{+_O<OBO<O<!#x\-0f:!#@e-:!sQ%`Q23f9!#@W,!#?^$a!#;m&@!s>'Q55!#?32;Q2A!#@^$54!sK'!$?`,!zQ$!$>s%Q2!zB$S5b!zE&:O2S5c!#@lDQ2O!#?U/R!#:9'2_!#@k<Q2b!#?]@cO2S5d!#5q,!#@l%f=!t<-f>O2S5e!#B5/?!u%5!#B2,@!tD@!sh%@O2S5f!#A,4!#@;%!#A,+i!#A,0B!#A,&nQ1J!$7Z&5gO2Q2o!#A,0!#@O+15!s1&!#=U&!#@E$7Q5:Q2s!#A,0!#@E%!#@w%!#A,,yQ2z!xD%2z!#@{3!#@P%!#@B'33!#@q1!#@9$!sD'2!#S+,Q1DfFQ37O2fF!#@n1!s=%S5heQ5hQ2]!#?|'!#@n+?!#@n1F!#@n&CQ1J!#?r&O2Q3G!#@n1!#@4+15!s1&!v<+!#A/%5?Q3N!#@k1!#@%%!#@]%!#@k,UQ3V!v=%3V!#@`4!#@6%!#@$+J!#?9&!#@`1!s<+!sM$5D!#@`%i!s7&4wQ4u!#@&14uQ4vO2S5jeQ5j!#XQ$!#XT>!#z[$!$%&+t!s+$!$%h%Q3}O2O3Q3sO3S5kQ4!~}$l!s[&5l!#{8-!#A2+!#yy2Q4<!#xu-!#yj+:!#y`/5m!#y`47f8!s_-!#zW,O4!#B5B!#BL]D!#BL'n!#^]+!#_J9!#_G8:O6!#`{A^!t80!#r~~g!#d~,5o!uGDI!#rLG!sx,p!#vJ^!#l,N!#g2$S5q!#iI}!#z<&!#Cp&r!u]+s!tDD`!sH,WO8S5t!#i/a!#g62N!#g6'S5u!t$C!zx/!#g[O5sQ4d!#hA,5u!#g,H!#K8$!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Z!s+$[i2`4__p!#gM$`!#4bD!#L5$3O2S5vQ13f9Q17f5f4!#6e,!sI%6O2!#f3'9f7!#7,-GQ2HQ5a!#=L/!#=w$5O2S5wQ5aQ4p!sE1!#Fw%!#c,$5O2O3Q4gQ13Q4mf@O!#gu,!sG$8!#9Z+!s+J!#biT!#bc%!s+$`!#bi$N!#bi0fN!#Iv2P!{A%xO2S5yO2S5zO!#B}0NQ!s>%{!#@'%LO2S5|O2S5}O2Q5zQ5{Q5yQ5}Q5|fNQ1QfOO1fLf5f;f?fDfGfJfMO!#O]$8!v3&KQ4sO3!#PU~!#PU3!s+$\!s+$!#P@/O!$BE$!#PB%!tn&3Q!#Kw-!#bL$5~O1O3g00ooS6!$ng$!z<$!#=J$1Q!#lO$!#Ol%!#PG&5!#PG16!#PG,6!s'$!#PJ%5!#PJ-!s\/f6O2S63O!#PMKDQ1e!s+$gf4Q1JQ1v!$IA$64O2Q1vO2Q!s0%!$iD,!u5$!y#'0O1O!|f%DQ2<!sX%12Q4zQ5K!ud04Q1Yf2!ud/3!ud24!ud/!#Rb%!#S`%!ua'!sY/!}i%!u^8S66!uaA!#Am$O!ua&7O2Q5OO2Q!s0$!ua%i2a2Hu!|&$ai2b3Hk2!s3$bi2c1!$Fo$ci2d1!$G1$d!}o'Q1Q!$Ce$2S68!v5&1Jf7Q2!vn+!v<,!$nR&!tB%S69!y8+f0!t}03!w`$!}@$68O2S6:!u0&;O2Q6:O2Q!s0$!wk/g010KS6<!#5L&D!wB%!uz0!se1S6=O1Q1AQ1AQ!s^,!#5j'D!tx%6=!#P'&!sC,!sI+O2S6>!#V?+2A!t+$S6?!#56'2Q6?O3S6@eQ6@g0073S6A!|U+1DQ55!sZ&B!#UB'!s>'!#49/5O2S6CO2S6DO2O3S6EQ!#UO7!#R=$!s9+5Yf3f3!#Tu%3O2Q6BQ!#jT0!t-&!sa-!$eQ$1O2O2O2S6F!sO<5O1S6GO2S6HO2S6IO2Q5]!vJ+!s%-DQ!#Ul8!s1/D!sS'xQ12g010hS6J!s:%g011KS6KQ1Df1f0O2O4O2i2e1m!sc$e!s+$1!vi$F!wT&6F!wI'!s=%O3eQ6:Q6I!tp:8!tpF8!tp/Q!tk'Q6KQ18!tf,!ta01<!s%$!y7%<O2Q68Q6H!tR:O!tRFO!tR=O!tR9S6L!w~$PQ5^!}d'Q6G!#Xr%!tL,Q!s%$!tD9!#Xo,!#Z[,S6MQ3rQ1!#[l%!zb&NO<OBOBS6OOBO<f0O4Q6EQ6A!#bL+4O2S6PQ17f4!{b&QO2Q13Q!s;+D!z8%Rg011oQ6PQ6Q!sC,IO2g012X!s>$PQ1xp-0Q6!#_r$!s1%Q6PO3eO3!|0-7!uF07!s=&5XQ17!vU&!$%L$!#^=&6Sf4f4!|F&4O2!yS&6OO<O6f2O4Q6R!uK$7Q1!}x%!s1'!~s$T!tI>6S!vQ$5Q6N!s|-f4O4Q6TQ20f@!#\T-!$nP$6UQ23f?Q2_O2Q4kQ5d!#Sw&9!#[FC6C!#[F-!s4$6T!sZ1!#[>,6C!#Yx?!uU%V!#Bd,4Q2;Q5;!s@$!tc';O2S6WQ6V!#Aa+38!xE&!#6A0!tp$3!uY$X!ts,36!vn+3=!sY1S6!$p+/Q3D!$p,36!$p,03E!#[q0S6[Q2]fG!t%$!#X^,=!#[t0H!#X]&EQ3FO2Q1DfH!sr$!#[q0!s:%!t{'EO2S6\!$hF-fIQ3LO2S6]!sL%6]!s6$!#[~-!sH%Q17Q3L!#Xg/SQ1DfJQ3SO2S6^!v}%6^!#\03!sH%!u='S!#XF$6_!#5U&C!#\>1KQ5B!#5s+B!#\>-4xfL!#\71!$&=%6`eQ6`!$m4%M!#GL2O!zc%aO2S6bO2S6c!x}%!v{+6D!#\[05{!v|&6DQ1JQ5{!y3&Q1D!s3'S6d!#\f0!s>$Q1xg013>g013dO2S6eQ6Te!#o2,Q6d!w/&d!sz'!#[2$1Jf!$ti3Q!u-%fO2S6gO2S6h!tI&ieQ6iQ!#tZ5!#tPD!#V%:Z!#QwC3gg00_KS6j!tH$hg014J!$Ga+!#Pu+!#RhE!$OF+6k!#uPG3Q16Q17!%1j+!y{$!y>'f1!yl&l!|X-Qf0fIfDO!#uX'!|F'5!#L'&!#Kq~!#Kq+Ni2f3Hk!#uF$fi2g3Hu!s3%gi2h6heq_!s6&!$i~$!#L5&!#aw$S6m!#Ep&5!s+$!sB$0!#Df+0!#Df1!#EH%c!#;<&!sN&!z:$!sO12f3f0O!w2%CO!#sp'AO2S6nO8!#J?%g014hS6of2O1O6!|/&!#JZ&DQ6=!#Ff%!#=f$!%&-$b!sz$c!s+$d!#Kf-Q3xf0!#CD$!sm$DQ28!#HU2!#F,&5bQ5OO2S6pO!#F,,pO3S6qeQ6q!sP'!t%-5!$VC%6r!sY+4Q6rO3S6seQ6sQ!#F['5!s^06O1O1S6tO2S6uO3S6v!sM3gQ!$4#$!%;X-O3S6w!#FeJ5f5Q5ZQ6u!#F#52!x6%!t%+!#={&x!tC&O1S6yO1S6z!#FA;!#B{H!#BJ-6tQ6z!#BEN6M!vI&Q6y!s^'!sa'3x!sa&6xg016WS6{f6!vQ+!#B{&6!vV$<!#tk$!#BY$w!$6f&!$6W$B!#?B-B!y=$23!$1]'4Q15f!z]$|!sL&!#oc$!s1%!x+$}!#>x0;Q5g!#tb-5g!s1,cO2S6~!#>A+5!#K9%f;O2S70O2S71!#@L=6XQ6YQ6ZQ6[!#sa%>!#@W$4k!#<]%!#rc/!#@W1fA!#sPEAO2S72O2S73!#>`-Q2]!#='&!#>]+L!#>]0J!#>]&SQ3TO2Q6^!#>V0!#='&!#>V$SO!%#s/!#<r%S74!sI%74!s6$!#>S-!#=<&7!#=9%!#>S&4tQ4x!w&%4x!#>I3!#=D$!#=d&t!#=r-6c!#>F1MQ6b!sR+6b!#5c$75!s7&5zfN!#>I1!#^%%76eQ76Q2]Q6h!#r]$2aQ3JO!%'s,P!#<W2RO1O2S77O2S78O2S79!v]'NQ1JQ79!#s5%Q1D!s3,!#>;-!s;&!vn'NO2S7:!vq/Q1JfQ!tE3S!tE%!z-$<O2S7=!%#B$7>!w>&>!s6$!w>-Q!sI&Q!#tG$!w?-5D!t4&R!t43T!t4%?O2S7@O2S7A!$4`$7!$?O%7B!wn3Q!sI&Q!#tL'!%'8$S!t%3U!t%%CO2S7!sy$EQ4vO!#uP2!s<+!xe%v!x9&F!t&'!u,$T!t&3V!t&%GO2S7HO2S7IQ5IO2Q7I!xf1Q!s?&S7JeQ7J!$OOD!#u|%oQ5kQ!$x-8~O1S7KO2S7LO3Q4!%3v$7M!s`&!s/0!$rD-!#v4>7f9!#v40!$pY/;f3Q!$p00!#s?t!#of+7N!#s?cb!sx0!#s<]!#tsEQQ!#tFH!#sS\!$`0l4\Q!#G:,!#q/+oO!$c^]!$_8+!#t6F!$_E,!sH;a!#tzoS!s/$^!$b|&!#gZ'7O!{}$!$]MH!zR/!u+:e!#K#I\!wU$!$A\'7PO!$]XM!#K9$!s+$!#uQLY!s+$!#uW%!$\XE7Q15f2O2Q13f:!$\3$3O!#uF27!#=&,f:O2S7QQ17f:f8O!#uQ27Q!#?M0!$ZA0!%?C%!s{$;!#?x15wQ4pQ4i!s;07QQ7!$H/%!#jf+gf;!#Fz0!sx&:!tu%7QfC!#9E$1Pf:!t41!s+V!$Z#gV!$Z#4V!#9\2X!uE%S7RO2S7!#;#%fMO2S7TO2S7UO2S7VQ1DfVQ!sJ%WQ7SQ7R!sc&Q!$Z'%7UQ7TfVfM!#v8%!$Ys,fUO!$Xk$!$Yu$PfL!$Gj~!$Gj5!s+$!#v;5i2i6heq_!#QQ%i!s+$!#vI'!ty$3O2Q6!{3%8Q1<g017;Q65O1S7XO!{3%X!sD+f5O2S7Yf0!#tH'!#nv+8Q1<O1S7ZQ7Zf4Q7X!#nu'!z3'ZO2!#Ob+1Jf=Q2PO!t$'4O2S7[O2S7\!#?/&f3Q7\O3S7]eS7^Q7]!#hC&uO2Q6veS7_Q6v!#OX+6!#OX/7O1O1S7`O2S7aO3S7b!sM3gQ!$GF$!#OX17c!#OXJ6f6!#ew%6O2Q7a!#O_4!#OG$!tY&dO1S7e!#OGm7`Q7e!#OGT7O1Q7d!#OG=Q6{f7!v;+!#OB&7!#OB2S7fQ7c!$E70C!#OE-!%RI$7gQ23!$@<&7hQ4r!#O6&sO2Q6W!~w/S7iQ2;Q2t!#N{$7jQ6}!sT&70!~H/33Q57O2S7k!#et17l!#hP536O2S7m!#f^,<O2Q6\!s`1n!#fV0K!#fV37o!#fV0LO2S7!$,L+!sI$q!#P9%?O2S7rQ2EQ4q!#JS%7!#hK1S7s!#P?/B!t?5t!#PB5BO2S7uO2S7v!tI1wQ2]!#f+&7xQ2aQ6_!#P='K!#L^%5BQ5CO2Q74!#LN+S7yQ2e!#Oz'z!#R<&B!#:?,!#O[%7Q4xQ4t!#:?+S7{Q2l!#e|&7|!#P1%!#K~,6bQ1D!#OS%S7}!x4%7}!#KY/S7~Q2q!sK'80Q!#Om+{!#K2,S81Q2v!#On&8!#gj'!$^u%8!$E,,OQ6gO2S84fO!sd,5!#PW%!sC'6eS87Q86Q2]!#OG&S88Q2aQ3Q!#P]'7=!#P9&UQ1J!#N^&O2Q7!$q:,S89Q2e!sC'S8:!#P7&!s4$;!ve,!#NR$7Q7BQ5!#nM,S8<Q2l!#NU&S8=!#OX&!#T#,vQ1D!#N%&S8>!vg%8>!vg18?Q2q!sL,@Q!#ND+J!#M_&!vp0AQ2v!#Mx'8B!vq'I!vq&C!#O&/U!#<L2W!#<L%8!u+$EQ5|O2S8FQ8!$c6'S8G!#O,%!sE+HeS8IQ8HQ!#iV@!#EzF!%1i$17YS8J!s=&7OO3S8K!s-$!#Er&!#hMD!|3$0!$-t%!#`8,!#8k,3!#hC'NO!%OS$!#hA&M!s^&M!#GC,8L!sa/!#>M~!#>MK!s+$!#>C/O8!x9$!$TQ&!$1{$S8Mg018<!s8%Q!#<i$!#<Z$!#8@97gQ7hQ7iQ7jQ!#7#17mQ7nQ7oQ7qQ7rQ7sQ7tQ7wQ7xQ7yQ7zQ7{Q7|Q7~Q80Q81Q82Q85Q!}L%88Q89Q8:Q8<Q8=Q8?Q8@Q8AQ8BQ8GQ!yYG!#KR:P!#K0H!#O_$8K!#Rd&!#JsAS8N!yb$4Q1Pf0O2S8O!#7`&ef!#?M/!#7_,QS8Pf0fNfJO!#o-'!sZ$8!#Dt~!#DtN!s+$!yM13!#m>'7[Q8MO3!#C_/>Q2TO2Q7YO2S8Q!#CU'4Q8QO3S8ReQ8R!sW&7aO2Q7beQ7b!#CO+!$7A-xf8O1O1S8SO2S8TO3S8U!sM3gQ!$^D&!#CO/8V!#COJ7f7!#CO%7O2Q8T!#CO:!tY&WO1S8X!#COm8SQ8X!#COT8O1Q8W!#COA!$aY'5_!#k_/8V!${-&53Q20fD!#C@-DO!#k_$Q5c!$2U%~Q2G!sF'JQ57!s=$!#Pz123!$u=&8Y!sR%fDO2S8Z!#Ag&2!#CI'38!#AB18[Q2;!#C]'8\!sN'3O2Q5!{y'1DQ3>Q2[!tH3S8]!#C|51ef?!y%/S8^!#S@,ef@!sC/!#=F%!#:}%efA!yc0!t<2_!#DX/1efB!#8G-`!#CN38a!#CN4Q8`!~h24S8b!#Dl%A!#n#%r!#?,&4!w13!#Df,D!#n#?39O2S8c!t6/!v>&4s!$0f/a!u{+5y!t<=Q6f!$0n@g!uJ1Q2]Q3?!y[%!#o2'!#}u$3S8d!#BD'3C!#BD%1<Q1J!s5$!yw$!xb$!s3%S8e!#kZ0!s>$Q6eQ2E!$&`/8e!uA%8e!sk'!%k`%N!sn&feQ8fQ2]fQQ7!tg07!tg'g!#G_'R!tf&7@Q7A!t^$fRQ7@O!$0U1!s:%!#I`&@O2S8h!#q$/SQ7!{s$!%#u%8i!s6$!vK'Q2l!sH&Q17Q7!#D#/7HQ1DfTQ7HO2S8j!#C~%j!#lB2!sH&!u@'!$%=$S8!%6/%Q8E!#k{0fUQ8!$bL+8!$bL%8l!sf'WfVO!#q50!#Xn%8meQ8m!$0X%W!#D?2Y!|z'nO2S8o!#Kz%NO2S8p!w0/8p!t?&q!#qn-X!su3Z!su'rO2S8s!y:'!s{$OO2S8tQ1JQ8sQ8tO2S8u!yG%!s6&!yD1!s;&!wi&!s1%!#qu0Y!tL3[!tL'vO2S8w!tF&PO2S8xO2S8y!x:&yQ8x!x:0Q8w!s9$!sD$x!x;/!si%QO2S8z!tE&Z!tE3\!#3|&S8{Q8zO2S8|!xd&|!xd3Q!sI&!vu'z!vu&}!vs+Q1Jf[!t13]!t1,~!tb&RO2S90O2S91!y@1Q8~Q90!t1+90!t1%9!#[a'!u<$\!t13^!t1+9!%|Z&SO2S94O2S95Q93!yu1Q93Q!sB%6eQ96!#e;E!#;4$!#rJ&!%kC-7KO1S97O1S98O2S99!#re597O2S9:!#r]+9;!ss&!s/+!%j\+!%lG-xQ98O1S9<O1S9=O1S9>O2S9?!sR09=O2S9@!$k$+40O3S9A!#sL$!#tB7!$Q;$9B!t`+!$kt3!sQ'9>O1S9CO2S9D!$l829@O3!s:&40g00\Q!${z$]:Q1!$I9%3sO3O3S9E!t[$41!t8+!ux0!%hl4!#uT=!#uO%f4!%/2%:O2S9FO4f2Q!$lW8;!sO&;O2S9GO4f3!sB'8f6!$m=,9H!#v2]!$l?[=O6S9!#uxBJ!$lB~!$lB2!%_F'9J!uJC!$ipN4!~f$S9!#LP&!scA9K!tZ0!uiH!trb1:!tr+L!trILQ3g!%_1+!%RmE!s=:R!u/Vh!%fC0!%baJD!#Wq'!%Ze&hQ4NO3S9MQ9L!%bZd!$q/PQO!%]a~!%]aK4\Q4@!#yT49J!tm^!$r6EQ!#UpN!|V,!%m\$9!%]{'9!%_5HW!vM`!yO&!yI+Y!#|{K!#|NF^!srJ!$t'_!#6~8>O6S9P!$JOP!%qb,!s$9!#~Opi2j5__x1!#Lr$ji2k!s5$!$Y{$k!s+$!#~mL!s%$!$u4$<Q17f6!$u4/!$s|$2WQ17f<!%\;/13!%Nr$f;!#LW&8dQ!%[=8!#wd%f=!#G;-GQ2H!#~Z1S9Q!$#E2!#NF%7!%4~%!sT/Q4mQ5eQ4q!s;1!$8c%f;!tG&8!$#5$4Q1Pf=!sr+=O2S9R!u;$ifG!#E6&f<f=!tp'!s+h!$#PZj!s+$k!s+$!$#\/^!$#\4^!#F{2`!#JX%9SO2S9!&>9&UO2S9!s'$VO2Q1Df^Q9S!#Ky$9U!#B{$9TQ9S!sh&Q9VfUQ9Uf^Q1J!sH+!#WI'U!#X'/9Wf5f;!%Zv%AfIfKfPfQfSf]O!#`z$!#h{%!sf,T!#XN0!$no%fTO2S9X!yg%3ei2l3H1!&9r$li2m3H1!#c,$mi2n3H1!#j#$n!s+$!#c-~!#c-9i2o!%Id%!tW%oi2p!s7&!tu%pi2q!s7&!u;%q!s+$!#ca;!vC05L!v7%7Y!v,&!$%a-Q61O2S9Y!s7$!s[%!$v#&6!$v#17!#[e,9Z!w5%Y!$Lh$!$v#&!sY/!%$J$!$v#%S9[!$v&0!z1$!$U2&6f0O2Q2?O2!s/$!$xD0!$Uk$O!tX+9YO2S9\!u#7f0O2S9]!te'!tBA!uv&9ZO2S9^!tN&Q!s0$1AO2S9_!tR=2!~T$`!vS9!ty-^!vD9!u\%!v7&a!ts2!tF4!wc5!uY,!w@/!tm-?!wA-!t,C2=!u=89^O2S9b!vj+!tu=g018`f5!w_$g019BS9cQ17!s8&Q14Q9Yf5O!%#Q%9Y!zA$9bQ10Q!sO%!&To'ef8!~l1d!sf&d!$8u$!tr,f1Q1Y!%b~$!ux'9Q5c!uk&S9eO1S9f!xm>!&aC'ef:!tB1gO2S9h!$'A$9iQ!s6%j!%Pw&1Q17f8!sc,9!sc1kO2!$|O+9!#6a%!#w?,!tP-!&a='e!$9i0S9lO2S9m!$+Z$9l!{w2S9n!$3v,D!uz%DQ9jO!$|4B9Q9jQ6>!yl'h!tg,:Q1ef0!t:$!y3,!#oq&!$-E&9o!wI'f9Q9oO3S9peS9qQ9p!$]95<!$]9%9!$]9+;Q9rO3S9seS9tQ9!$]<,<!sa0=O1O1S9uO2S9vO3S9w!sM3gQ!${d$!#iT/3S9x!#p9J<f!$x]%f<O2Q9v!t#'!#p92!tY&yO1S9!$]'n9uQ9!$]'U=O1Q9y!#p9A=!v;+!$4b&=!v@$!$4b-9{Q9xQ20f>!#p>-!&ea$9|Q20fI!s?/!&YW$9}Q23!$px%S9!$\@%fHO2S:0Q7!%uU%Q3TO2S:1!#@M-S:2Q2;Q3MQ5fO2S:!%dr'MO2Q7!#cD,5CQ7uO!#ng2:4!#o}8C!|D0:5!#o}/D!#:K,:!$tv+!}%+E!sF/7!tB58!#p'2F!sW/9!#p'3::!#p'5:9O2S:;!#p-1:<!u:&5x!#ny/f!tt+78!#ny=7;!#ny?7<!#ny1!#qB$G!t9%:!$HE%Q5D!#qB=J!t0@4v!#p'3!#mO%S:=!#nD,@!#e8$:>!#nD'S!#nD&DQ7EO2Q8i!#I>+S:?Q2e!#mw&:@!v%'!s4$!%$E+Q!#mQ$7Q8jQ7H!w~,S:BQ2l!#mv&:C!#n1&!#i&+8DQ1D!#mF%S:!${m%:D!#hY/S:EQ2q!sK+FQ!#m`+S!#gu,S:GQ2v!#ma&:H!sJ'R!uh&!&``&1DfWQ8nO2S:JfW!sd,K!#nJ%!sC'LeS:MQ:LQ2]!#lt':N!#m},!$ay$S:O!#m}'8w!vj&8xQ1J!#kp&O2Q8y!vr/PQ2e!sC'S:Q!#mM&xO!#mM,!#k]$7Q8|Q8z!v&/RQ2l!#k`&S:S!sJ$z!vq/90Q1D!#jw&S:T!vr&T!vr2UQ2q!sL,VQ!#k:+J!#jN&!v{0WQ2v!#jg':!%cj%Q94!u{&Y!v|+Q1Jf]!#K{2_!#8^%2S:ZQ9XO2S:[Q:Z!t,,\!#kq%!sE+]eS:^Q:!#8&&!%o?3!#fQ$6Q12f!s}$_f1!#f[+!$7ON!$7D%S!s8'NO3S:`!%LU-!#U5F!tu&!|a%!$ux$gf0f1O2S:af1O!$7J'!#P?$!$yB+efV!#610bfUO!$y,0T!su&TQ9WO2S:c!s-$!$7`~!$7`Fo!s+$!&dR$!#Lb<9ig019fS:dQ9hQ5cQ!#@&$!#?R$!#;8/!#;%+9}Q9~Q:2Q:3Q!#9^1:5Q:8Q::Q!#7V&fEO2S:e!%dE+FO2Q7:!#6D-S:f!#6G/H!#8v4g!$$f0U!#8k2h!#8k%77O2S:i!#8n+7;O2Q8h!t=1j!#8i0!%2T3S:k!#8l0D!t>3lQ:=Q:?Q:@Q:BQ:CQ:EQ:FQ:GQ:HQ:KQ!#4G$:NQ:PQ:QQ:RQ:SQ:UQ:VQ:WQ:XQ:\Q!|L$!#uBS9D!#u#6!#QX$4!{4$mO2S:n!#tv3z!#t6$:o!sf1!#u;6!s%29CO!'<Z$:pO1S:qO1S:rO1S:sO1S:tO1S:uO2S:v!#t?39O3Q9BO3S:w!#sw'O2S:x!tl&!s/+!ta+7L!s/&9A!#t[%!uL&y!uG,!u9G:uO1S:zO1S:{O1O2!sL0:r!s7+99!u'37L!u'&O3S:|!#uU%!u/'}!%d59u!s+$v!&Us+O2S:~!t='{O2S;0!#wC'!vG2!sN,qO2S;1!sN+!sE+9:O3Q9EO3S;2!t_-S;!&aI&!s/+!to;!t2,z!y@$!v+0tO2S;4!sV:pO2S;5O3Q!tI26!wVB;0!s/'1Q!ve2!tz'n!s/4!y-+y!sA3!ua6!sJ'!tY+!sw?!t$=!sJ>!uR<4Q!{70!tN=!uPF!sJK!&fqx!$tE@4Q9GO4f2Q9H!#}`,5m!#}I'9Ff;!%k2-O4S;7!$tUv5r!%8$0;8!#m7I^Q4A!#zV,8S;9!#sHY!tAK9L!&_v1S;:!#vRZ!v1B3g!t6,!t1,G!sr[!#rV+9I!#yj]!$y9Ea!w|D!$z3/;;!#{I^!#}e8;8!#};KM!#};25rQ9LO3Q!&X\,O8S;<!tp[B!tWO!yp0=!tA[F!wjC9O!{MBNQ!&l62S;>!t]D!&aY~!&aYD!$#E'E!#{v5FO8O8S;?!tp|!&ZV,7N!t;%@!x-[!$'^O_O!&`/~!%{N,;A!t4D!$%-,Q!uz%B!sZD`!xj`!#~c%!&`#';C!suc3g!$#Z+!sr`!#:u$9!$7I';D!tia!$'E$!&a_';E!suC!%&9E!~}9;AQ9PO7S;!#3OC!yWF:`!#Tx'!sS?:`!%2x3!s$G!%'Uuj!s+$!$'rW6m!#V4%6f9!#YU';G!s;&!&4o$!s3&!$P`%;H!sL'I!%a=$!#\;+f5f8!&_x$!sI%!$&=%!sF&5aQ17f9f!&Tv,!tJ'!t5%!$+^1!$nl%f7f?O2f:!$+],;!#`<%f>!$IV-!$'H%qQ17f@!&`<$!s@&!$,5%!$+J0!$,21!#vm%7!%HF&;J!sT35eQ9R!s;09QQ5e!#VG%CO2S;K!s3&EO2S;L!sR04!'Jp%f=fBO!vK$>f!%n[+A!$,v%@!$,v,D!t^+!&7?%;LfN!#a'-1gfCfDO2S;M!sQ%;MfE!#i}2!s+~!s+1!$-\s_!$-\+DQ1Jf_!#a\2a!#^B%;NO2S;!$SS&VO2S;PO2S;Q!zY&JQ;OQ;PO2Q1Df_Q;NO2!s8$N!sk&Q;QfVf_Q;PQ:bfUf2f3f4f5f6f9f;f=f>f@fA!%/G%LfQfRfTf^OP!}m$8!wU,:c!wL%:cQ9UO2!$ij~!$ijF!#_WGO3O6O8Q!%XR&9O1Q6of9O1O6i2r2HlpB012r!'c\$4Q9kf8O!#{d+Q9e!wj%9n!#`7m:eQ:fQ:gQ:hQ:iQ:jQ:kQ!#]zl!#5R+!#gK8:_f!&Wo&3O2O4S;R!#gFISQ12!#gF%:`Q5rO3S;S!#Cl%7O!s7$O3Q4A!#9W-!#8ZJ!#7[,!#jW$gQ1eQ:af!{g$T!$+h,f!%ac$:a!#gi0!}L%f0!{L'O!$3K$8!sv1!zy%!$-~/!$~a$:c!#gg~!#ggl!uD/!$+0%!uD/!&M}$Q9h!$5X+!sQ%!$'1$S;U!sT/70!#3f$V!w>-!%b?$ef;Q57O!$-%%;!'uQ$S;X!$+L'f0!sF&!#k}&<!#k}/;YO!$5:8DQ;U!tY&Z!tD,!t#'f0Q!s`4S;[!sc&;UQ;[!$t=&1!#9R':Q71O3S;\eS;]Q;!&Tm&9vO2Q9weS;^Q9w!$'O+=!$'O/>O1O1S;_O2S;`O3S;a!sM3g!$#]%!$'O1;b!$'OJ=f!&'_%f=O2Q;`!$'O:!tY&cO1S;d!$'Om;_Q;d!$'OT>O1Q;c!$'OA>!v;+!$'O&>!$'O3;eQ;bQ20f?!$'6-!'ij$;fQ20fJ!s?/!'\X$;gQ23!%u$&;hQ4y!#nL&S!#;z%5Q5C!#>I0S;i!'Qs0;Q4uQ34!sW+4uO2S;jQ8c!t='DQ5{!'^m/!s+%!#oF%:6O2S;k!#B%+:!{Y$7!s1$!%HN1S;l!$&m2G!$&m,;m!#o]3;n!$&m5;mO2S;o!#oh1;p!#r=%FO2S;q!#r=+GO2Q8;!tV1r!#r=/I!tF5s!tF05!#p}2;t!#r=&;O2S;u!#r=,?O2Q:A!t=1v!#r=0G!t>5w!#r=0H!t>3xQ2]!$&3&;y!$&|,!%wq0fT!$&y&HQ7IO2Q8!&ra,S;zQ2e!$&:&;{!$&y&HO!#E#,!$&0$7Q:DQ8!%79-;|Q2l!$&0&;}!$&h&!$r7,RQ7W!y]%7W!#~x0;~Q2q!$&E&<0Q!$&7'8o!#~o-<1Q2v!$&'&<!#5N&8!'kD$S<!%:n,XQ8rO2fX!sa,4!$&i%!s@%S<5eS<6Q<5Q2]!$%n'<7!$&i,x!vV0Q8!%{I&8zQ1J!$%d&O2Q8|!v_-<8Q2e!$&%'<9!$&f&z!v`0T!v`&TQ90!u|-<:Q2l!$%v'<;!$&X&!$&f,4Q9!s4$4Q95!va1<<Q2q!$&''<=Q!$%u+J!$%8&!vj0>Q2v!$%Q'<?!sS&9X!vk&!&Yv&9VQ9!'f5+<A!$n}&TQ9UO2S<BeS<CQ<B!#5l+!#Ah2!#AQV;SQ4NO3!#AN+!%|S&Q1LO3S<D!#A\&!s[/4YQ5rO3Q!sD$!#Arh;Tf1O!#>[/1AO2S<EO!sH&!'fG%!#<Z&!#B%5!#K7$WO2S<!&<I'efW!#>$/<G!$yu$!#BJ3!$''$UQ:bO2Q;PO2S<H!s3%!tQ-U!#K~%A!$'G~!$'Gn!w$0U!$F9$!uF-:!%L+%iO2O3S<IeQ<I!#Bg/!v4%;!#@u$57O2!s0$S<J!sl$S<K!x5-Df!&rZ$!#BS&!sa$<!wO,=!wO1LO2Q2XO2Q!s0$!x[%M!#B^4<J!sB&N!t9+f0Q!sP/xQ12Q<N!tG%<K!sU$g01:IS<O!se$!yf+!#Bk&kO!$G#+7kO3S<PeQ<!&o`&;`O2Q;aeQ;a!#Be+>!#Be/?O1O1S<QO2S<R!#Z0'>!#Bb/?!#Bb3<S!#BbJ>f!&F{%f>O2Q<R!#Bb:!tV&TO1S<U!#Bbm<QQ<U!#BbT?O1Q<T!#BbA?!v;+!#Bb&?!#Bb2Q<SQ!&=E%6UQ20fK!#BP-KO!%}3%J!#B<,fJO2S<!&;]&5BO2Q;j!#>8-!#BI26c!'zh%!sW$6c!s1+3!+2;/!%wp%!#BN87!$D[-:!st$7Q15Q!#AG/!$D[21efH!#BH,<W!%|}DQ<W!tQ0124!#T9/!#BK$I!t\%<V!tT&5I!tT=fL!tD@5|!t<22]!%1|&2aQ8k!#@r'U!#=A&DQ8EO2Q:DO!%4+/!%2&&!#=2$!s1$!%Q#'W!s?%7WQ7R!uU,Q2l!#@,%!#@X%!$D^-nQ:J!wd%:JQ!%3m2!#@<$Q!#@''8s!#bm-2v!#?w%!sD'rQ1!&rN/YQ8vO2fY!sX,|Q2}!s=&S<XeQ<XQ2]!%/>'2aQ8}!#@C+~!v$&90Q91O2Q:T!v$0!%-j+!v%$!s1%!v%'!#?P$7Q95Q9!$kg-2l!$Bk+7!$BL%!#@/'XQ:[!v&&[!v&3!#?m'<!&r;,!#?/%!v31!s<,!sM$9U!v4/;QQ;O!v-1!#`J&S<YeQ<Y!#?i3!$'u%!$'l+!${5U<D!${52!#?B9!uR'A!#B$%Z!#i&'f!%h#$8Q2aQ<ZO1!#a2~!#a2j4O6Q;W!&:v'DQ;ZQ:d!#W#$Q!#V%$!#Ur$!#QX/!#QI+;gQ;hQ;iQ2;Q3TQ72O2S<[Q:1Q7v!#5#+!#Pq%!~y1S<\!#5v/;kQ;lQ;nQ;pQ;qQ;rQ;sQ;tQ;uQ;vQ;wQ;xQ;yQ;zQ;{Q;|Q;}Q;~Q<0Q<1Q<2Q<4Q!#Ih$<7Q<8Q<9Q<:Q<;Q<<Q<=Q<>Q<?Q<AQ<CQ<B!$@2S!$63:!s/&5!s/&99Q9:O3S<]!$4:%!$<T%<^!sq&!s/+!sz;!$<8';1Q!sl4_!sl'!s/=!$?]440!$?]/<`!tPB!$;l%sO2!$;+%!tM+a!s`,9?Q:mO2S<b!tO'!s/>`!t|4!sJ>a!swF!s\P!t$~!t$@!$:|~O1Q!$:3D!$8eD!$7l[!$5fD9IQ!$59H!$3iD!$2pD!$1[f!$03D!$/@D!$+ff!$+9bN!&+=/!t<D!$'dC!$'7f!$&pg;S!$&pG;S!$&pS!$&l~!$&lT;GQ;I!#C8$f4O2Q13f>Q17f8f!#BM-!#G0$5Q!$%k6<!#DD$f6f>O2f9!#DA,!#Q6&!$'X,=!#By-!tD%<O2S<cQ13!&Hj$f?f=!tH-4lQ4oQ2EQ4iQ<c!#=g-Q2WQ6|Q;K!s;04q!tE'f@O3Q14f=f<!#D&&f?Q!$%'$>!$%',BO2Q;JQ13Q;KfL!#F2-!#U5$AfBO2fCO2S<!&[d%<df!#MF3!s+~B!$$wt`!$$w+!%0U&`!$$z2b!#Wl&eO2S<fQ<FO2S<gO2Q1JQ!s6&Q1Df`Q<eO2!s8$e!s^&Q<gfWf`Q<FQ<GfVf2f3!$$k1!$$i$MfRfSfUf_O!#D[$!$$i,<H!w2&HQ;PO!$$i~!$$ipQ1DQ;V!#\b$<OQ;U!#x%,!#F`O<[Q!#F0~!#F0@Q1!%r9V!'XA,!#M&96kO6!&b0F5HQ6l!#3o'!{n/f0Q<F!$gg,!#k%';PQ!#k%$!#Lv~!#Lvn9m!#Lv,9fQ6oQ9e!$/,$s3Hg!&`@$sf0O1i2t1bn200212t000010211000!s'$i2u2b!#Or$!'&I$tQ9`g01:jS<hQ2=O1O6Q9\Q<hQ9Y!s3$63g01;KS<i!$'H'6!%sK/!&s2%2=O2S<j!#6<'5Q<jO3S<keS<lQ<k!sZ&8TO2Q8UeS<mQ8U!#b-+8!#b-/9!#`V$nO2S<o!#8^'8!#b-/9!#b-4p!#b-J8!'YD&f8O2Q<o!#b-:!tV&qO1S<r!#b-nnQ<r!#b-T9O1Q<q!#b-A9!v;+!#b-&9!#}j3<sQ<pQ!'U~%5`Q20fE!#b1-E!#_q$tQ8YQ8[Q8\Q!%qo18^Q8_Q8aQ!%op&Q3RO2S<!#yd,5AO!#Z|&4t!#Se2!#yl06a!#yl3<!#yl06b!#_g0S<x!#`t%CO2S<yQ2EQ8ZQ5>!t51z!#`r/F!t45{!t403C!t43|Q2]!&45&<}Q2aQ8!#zo+O!#]y%6gQ6hO2Q8!&6i-<~Q2e!&4/&=!%$b&6g!#>r/DfPQ78O2S=1!vK%=1!s6$!tU'S=2Q2l!sK+!#zk$8!#^5-7<Q1D!%p,%S=!$%b%=4!#^?/S=5Q2q!sK+6Q8g!#5^%7A!#BA,S=7Q2v!%%^&=8Q:>!sM&8ifS!sL,9!#a@%!#~1%=:eS=;Q=:Q2]!&3f'=<!vJ$C!#aF+E!vK&5|Q1J!&3%&O2Q8F!vS-==Q2e!&3F'=>!vT&5|!uf%7V!ui$UQ7T!uT/?Q2lQ7S!s<$S=@!sJ$T!#dV/pQ1DQ8oQ8pO2S=!#@\%=A!vD2BQ2q!sL,CQ8!#DM%Q8u!vE0DQ2v!%%;'=EQ:O!sN'yQ8w!sN,F!&5f&!#}{%=GeS=HQ=GQ1!&/3a4Z!#;_F8OQ5!$I]+!&5$$RfNO2S=!%K0'4Q15fQ!#Ah~!#Ahp62Q!#:$+Q61Q!#9S$!#9D$!#5,9!#4vI<uQ<vQ<wQ<xQ<yQ<zQ<{Q<|Q<}Q<~Q=0Q=2Q=3Q=5Q=6Q=7Q=8Q=9Q!{a%=<Q==Q=>Q=?Q=@Q=BQ=CQ=DQ=EQ=FQ!xc%8NQ8PQ!wA1Q1efQ!#:e-!#F8~!#F8oJQ2=Q1<O2!#@#+i2v2H!&{@$vi2w2H!'Ba$w!zP$!&yE5i2x2n'!s>$x!,+3'101020111121f2f1O!'ku$MO1!#A8,!|}%11Q!$Sd$!&za$!'E1:EQ5~!$%a,e!#|:%!'C[2f3!$@@1x!sL%O!&{j'!&|$&!t5$t!tv%0!%R,$a!s+$!&{s1ZQ1pQ1]Q1TO1O2g01<4!s8$TQ20!&|c$!#<^&!,:_$!%>A/!%v0-s!#d:0z!$ub,!#`Y&!'+fN!+H4+!$fDOY!%iW-!&;f@=!'>,$6!uX'OQ1P!,<e$!#4=-S=Kf0Q!&yD$f3!#Ht&i2y!'xv$!#E}$y!s+$!&Ym$N!z9%[f1Q1R!vp%W!s2$Q20!'KU$!vo'3!vo4=JQ!t='7!t=/!t3;kQ:df1Q1A!w]4!'0w~!'0w3Q<!%tg+S=L!x$+=L!'0;GBQ13Q!'{w&!{E$2!#8_14!v%9!u{%Ng01=@S=Mf1!'+a$KQ1LQ1M!s+$W!z@$=MQ1W!'+~+g01>mf4f3!}r$4g01@U!s5,O3ei2z2H!'x?$!,=Y$^!s+$1i2{2lo!s2${!s+$0o").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#%KFp%1p%2p%3p%4p%5p%6p'2g01B<g00_nS10g004DS11Q!s%1g004iS12O1O1S13O1!s/%4O1S15O1S16O1S17Q17g000OS18g00DYS19Q!s1$N<S1:g00dRS1;Q16f1O2g003fS1<Q!sh%=O2f0O3g00F>S1>Q!sN%3!sN%IS1?Q1<!t[$!tS&@Q1<g00WLS1AQ!s%,!sD&B!s,%CO1S1DO2S1E!so$bPS1F!tt$1B_f4f3O2S1GQ17Q!tx$!tC&0!sR$2lS1H!s8&5O2S1IQ1?Q1@Q1:f3!t[$!uu$JO2S1KO2O2O3i201bpB0120g01D>f4O1g00MaS1Lg007ZS1Mg00:<S1N!t$&4O2S1OO2Q1>Q1O!t0'=O2S1PO2!tW$oo!ti$:!sF$!s@$Q!s7$9!s='IQ!tT%RQ1:f0!s3$O3i211s!tZ$1g01E`!sS'Q!sF$!su'!s^$Sg01F<Q1OO1O4f3f2O6!t+'SQ1KO3Q1F!se%f4!sY&T!tP-;Q16g00e<S1U!s1%bnS1VQ10!vA&Wg00geS1XQ1VQ1W!up&7O2S1Y!xd$2!s$%Q1HQ1Y!w+,5!uA%2S1ZO2S1[O3i221z!uK$2!tb'H!s{06O2S1\O2S1]!sn'TO2S1^O2!u$2Q!t{$!sc%!tQ'Q1[O3!t,1\!s]>Q1Hf0Q1Z!u6,!se+g006KS1_!tP%g00P4S1`!wq$!x0$aQ1MQ1NQ1IO2!s1'!s?$b!s4':!v%$=O2O2pB1000!s+%S1cQ1`!v9&S1d!sU%!z_%e!sb'!sA$f!sp+f7!s9&gO2S1h!su1iQ!tt&!tM$j!zF$NQ1@O2S1kQ1b!s7'P!tV3l!t-'!sQ$mg00PeS1ng00QAS1o!sz%f1!v0$000i232Ha!v<$3S1pQ1mQ1n!si'!t'+S1qpB1!sI$r!tg'!}v$sQ1k!sT'D!|=&NQ1E!td3t!t#'!tO%D!tO,!tI'u!tI1!sh/!sF$vQ1`!yd&;O2S1w!v[&x!sX'wO2Q!v|-!sR&!v]$y!sR&zO2S1{!th1|g00QeS1}!sW&<O2S1~!sW%20g00RFS21!z&'JQ1NO3O1S22!s9'yg00R_S23g005NS24!sL$HQ!tD&O2Q1zO2O3!t?&25g002ES26!sH%g009=S27g013>g013dO2S28!vh'!tU$9eS2:O3S2;Q1LQ1{!sC$z!}='2<g00ToS2=g00UKS2!#7L&>O2S2?!sj&@eS2AQ2@Q1}f>!s:&BQ!u='f?Q23Q!u2'f?!u1+:!s2&S2C!u;/DQ26!s@$Q!tg%E!tg$!wA$2C!xv%2C!to+FQ2=Q2>f@!sq&GeS2HQ2GQ!w<+BO2S2!}<&2JQ!w7,=!w7+K!#8[/CO2S2L!u''=Q1HQ2L!}O&Q1:!s3'S2M!u,/NQ26!sA%Q!w%,=O2eS2OO3S2P!u=-M!u=&M!s|&S2Q!u=%!tP&DO2S2R!t4&SeS2TQ2Sg00:ZS2Ug00;:S2VO1g00;fS2WQ!s3&<FS2XQ18!s3%dS2Y!s3'=BS2Zg00=fS2[!s;'>QS2\g00?0S2]Q2]g00?PS2^g00@0S2_!#=_$@[S2!#9A$NO2S2ag00A>S2bQ!s<&@O2S2cO4g00AeS2dO7S2eg00BEQ!t9&Q2^O2S2fg00Bgf0f2Q27g00CYS2gg00D9S2hO!yC$!s6$E3f0f2O2Q2hO3dg00E_!tM%f1O3O4S2ii244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q1kf0i277__arith!s<$7Q1kei282H8!s6$8i292H7!s2$9i2:2H6!s2$:i2;2H5!s2$;i2<2H4!s2$<i2=2H3!s2$=i2>2H2!s2$>i2?2H1!s2$?i2@2H0!s2$@i2A6__sat!s6%Ai2B!s6%!sR%Bi2C!s6%!sn%Ci2D!s6%!t2%Di2E!s6%!tN%Ei2F!s6%!tj%Fi2G!s6%!u-%G!vR$!zG&f0O2S2j!z@,1:f2f1O2S2kO2S2l!zL$kf1!#:9+:f3f!#;%$26f2f1f0O3f1n20010!s#$12!s-%0!#6j,0i2H1!#8@$H!tN&2jQ2l!#6m,!s+%Hf0f5!~o$`Q1\!{O&m!tJ'\O2Q!#;]/!{{$8O2S2n!#;g62oQ1`f6!~`$!#;d%6O2S2p!#7[-f8!#3$%qO2S2r!sg/Q1jQ1lQ1pQ1rQ1sQ1tQ1uQ!#8e%~!s}-Q1~!#8X1!#5Z'sO2S2t!s|1}!#7O&!#5b'Q2!#5c/!se'O2Q2s!#3S+Q26!s@%Q2:O3Q1LQ2t!wh$s!sT+!#33,?O2S2u!tU&veQ2vQ1}!#6Y%!#7'+@!#7'/@!#7',!#68&w!tO0!s=$!tN+!#4f%w!#4f%w!tV0fA!sh&xeQ2xQ1}!#5x&Q!#6W'2R!#6M0R!#6M-!#5?&y!ux2RQ1=Q2O!tP0y!tP&y!sg'!v$/EO2S2z!st&{eQ2{Q2UQ2VO1Q!#5{%Q!#5v%Q!#5q%Q2Z!#4T+\Q2]!s%$^Q2_!u+$aQ!#5>+!uX$|O4Q2dO7Q2fQ2i!|w$!}E%!};%6Q29f!~>%7Q29e!s0$!#3f$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$GO!~z%@S2}O4!#9j&^O2g01GoQ1YQ1ZQ2mQ2o!#B7&:!|4&S2~O2S30Q1kQ1h!s`'?Q1@Q!|-$31!|q232!#BD0:f9!so%33!#BN334!#BN0!s}$33O2S35!#BY136Q1`!}P'37!}s&8O2S38!}s0:!sI&9!tf3:!}s?!}T'3;!yV'?!#CP7@O2S3<!sR&=O2S3>!t41?!{<$u!~'23<!~'0!sh&O2Q3=!{11!s@$!|[+3>Q1>Q3=!~'7AO2S3!}H&3AeQ3AQ1}!|o&!~',B!~'0B!~'-!s2%S3B!~'1B!~'53B!|Y%3B!~'1!#B9$S3CeQ3C!um$!|`&3DQ!#A_1FO2S3E!~803E!~8-!s3&S3F!#A_,3G!v0$E!~;'S3H!tc-F!tc&F!#AP&3I!v>0GO2S3J!s}&KeS3LQ3Kp-0!}e$!~J1g00JPS3MQ18f1O2S3NQ!#AG+JnS3O!~Y7g00XXS3P!~u9!#34@g00KRS3Qg00L9S3R!vH$!u;$S!#3>%S3Tg00Y<S3U!sp7f3O6O7S3Vg00L\S3WQ2]O1Q3TO8!#3x:i2I4__x1!}2$Ii2J4__p!s4%J!v6&!v|'f0O!#>3$3X!s7&!s3$Y!}H-I!s+$Jf0Q!#Z-'!x{$ZQ1PO2Q3ZfE!#3z%!}b&!sK&IO2S3[O2!#5H~B212Gi2K!#@t$!#C0$Ki2L!s6%!tB%L!#5E%30Q32Q34Q36Q37Q!#3+=3;Q3?Q2BQ2DQ2EQ2FQ!#J]'2I!~N2!#J3+J!#J3&J!#J3-!vI$\!#:d1L!}16\O2S3]!{O$\!~d12R!sm&^eQ3^Q3DQ3GQ3HQ3IQ!{Q$!{N6Q!{?,Q!{:9!#;+F!za-_Q!z7+_!z7=!z/%S3`!#Cl%!#E?$!#9--!sE$af0!#Z}+H!uS&bO2S3cfCO!#Fj$7!#9w/1:fG!v3&S3d!yj~!yj'!s+$K!s+$LO4!{>'[O2g01HPQ2n!#;`&~O2S3e!s7$`!#ZJ&S3!#9D'Y!#F579O2S3g!#F563h!#=,&gO2S3iQ1kQ2r!v&&!#;q/!sT$j!#<p/39!#<f4k!#<f6!tN$l!#<f2mQ1`!#=Y'!sX&!ty%o!#<f/;!sI&p!t\3q!|`;g00OCS3rQ3<!x?,!#Ul$!xA%s!{l'<O2S3t!t|02CO2S3u!#H>+H!}<$!sB%wO2S3v!ve5wQ1`!#<k&S3xQ3t!#Hq0!}}%!s\3yQ1}!#Fz&3z!#<J+A!#<J/A!~A,!#Fe&3{!#:l-|Q26!s@$!#WT$3}!~E-{!#:k%{!{5+~!#<S%!#==%40eS41Q40!#<V&!vN'!#X-'4!s'$3!#W\+42!#W\%!#?j&!#<n'!sb'D!sb+4!#=$%44!#=$,44O2S45!u:-46!#=$%!sA%!}D'44O2!#P@-Q3J!t3,E!t3+8O2S49!u`%49Q48!w1,S4:g00S<S4;Q3J!sA$S4<!sO$!#VM$!t,$>!s|,F!s|+=!|O,HO2S4>Q4=O2S4?!y1%4?!sf$!t7,@g00ScS4AQ!sQ+B!vP'!#[-$!#@H&HQ3[Q3dO!vf%!sf'Cg00TIS4D!sD'S4E!w$'d!sf0:Q3ZQ3cO2Q3Z!sf,!#\u%!sB'S4GeS4HQ4GQ1}Q3Z!x]&I!#9B+!uR%KO2S4J!#9L/4J!z1,!s3'S4K!wv/LQ26!sA%!z3%4M!wn,4K!wQ&K!vj+N!#Ax/LO2S4!#lv%4PeS4QQ4P!#^l+MO2S4!#NP%4S!#Cx2NO2S4T!#Cx/4T!#Cx,!s3&S4U!t~/V!t~$T!#Cx'4W!t~-U!t~&U!#Cx&4X!t~0OO2S4!#6j%4ZeS4[Q4ZQ3`Q!#9Q0P!uH&\O2S4]fK!#9Q:O!v5+^O2ei2M3H1!#:p$Mi2N3H1!#;'$Ni2O3H1!#@z$Oi2P3H1!sx%Pi2Q3H1!#ZT$Qi2R3H1!#OY$Ri2S2H!#:A$S!s+$!#:SR!#:GMi2T!#A/$!t+%Ti2U7!#\=$!t[%UQ3fQ3hQ3iQ3jQ3kQ3mQ3nQ!#7^<Q3sQ3wQ3xQ3yQ3zQ3|Q3}Q3~Q!#4O$43Q46Q47Q4:Q4<Q4@Q4BQ4CQ4EQ4FQ!{Q%4IQ4LQ4MQ4NQ!ym%4SQ4VQ4WQ4XQ!x#$p-0!s%+Q!#]8%!s%0g00FZS4_Q2Vg00HOS4`g00I;S4a!sD%\QS4b!s1%]:S4c!s]$<Q!#z_3!s%~!s%f5!#|?$!s$OS4d!sKE!s$CS4eO1O2S4fQ!vd$Q!vu'GfS4g!s1%1GS4hQ!s%@g001fS4i!sy%jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO2S4tg00]cS4u!t@%^LS4v!s1&m!#}h$2S4wQ!t`$Q4qO2S4xO3S4yO3S4z!u'%!u7'!sJ%kO2S4{!s4'lO2S4|O3Q4|O3S4}O3O3!s\1!uv+zQ4z!sE>a!t2-rO2S4~Q!tY$50!sW1!tI+jO2S51O3Q51O3S52!t&<g01I<S53!s1&eQ18Q12g01JF!sM$vQ!{@&!v,$Q12!s9'NO2O4S54O3O2S55!t7$!u6;!t,$Q54O2Q4{!sM5!|L-!y/$1O2!vu1hQ4sO1S56O2!s9'iO2S57O3S58!su3!sG%oO2S59Q50!sE259!tR$!s:3!sr%:!u047Q!w~%!s$5g00IdS5;O2S5<Q4_Q2VQ4`!tY7!zp'56O1S5=O1S5>!u[$59O3!te-!xT/nO2S5?!sh-i!zM$5@!tK%Q!tF%A!tF&!tO+!s8+!tX3!uG+5Q!x|%S5B!sH=7!sH%C!wn7@!wd+59!sr+D!x@:!$/@&O2S5E!ua4u!s+$!|p'5>O2O3Q4~!uY%S5F!s{:3!v[%:!|=<{!y}&S5G!sB6!xY%H!x<1!vo$!vc<!vJ+!v1+5G!tJ3!zG-!v,+5F!uj'E!t~$!t@>!#SV%!sJ1O3!#\6,VnS5I!ss$!s+$!#\B$4O2S5Jf2!s;07O2S5Kf5!#h7&O4O4f1!sI&!s:&f3!sS&6O2S5LO4O4!#ToB!#\~XQ3QQ!#\t%!x|&2S5M!#U>&5NQ!#\t99O6S5OO7!#U^+!td:!#VlU!t^&1!t^+Pg00X1S5QQ2a!ti+R!tI+!ssJA!sy+!{Y&SQ5Q!#W{+O8!uBZ!tXRBO2S5TQ!uC1U!tL\!tA@5PQ2b!t6,!t1,P!sr[5!vM'!y/;:O6S5V!vm^!#\wE5P!vW+W!uJ`!{f%!uJ,!uwAS!tJ0!uY]g00Y`S5X!yd:O6!yfJSQ5Qg00ZDS5Y!#AP$M>S5Z!ws&5TO3Q5SO3!{FM!#3Hb1!#9I-!wi+[!yA;;O6S5\!#3Jx!tf%2c!{`4!wX;Zg!s?7O5!wRI!t=$g00_KS5]!s7$cQ16O3S5^!wE+!{x|!wG,3O2S5_!w@+`!t?C!vaG|!va35[O8S5a!uE]e!s_C5[!t;,W!vWG!~CGT!xyIQ!#3Y-!|6P3T!{O;<O6S5b!tIE!#4,@MQ5QQ!xL+!#3&K3QQ!~r+3!~m/!s$=!#l>@i2V4__x2!s4$Vi2W4__x!$Ex$Wi2X4__x4!s4$Xi2Y4__x5!s4$Yi2Z4__x!sl%Zi2[4__x7!s4$[!#t;$i2\4__p!t$%\i2]4__p!t$%]i2^4__p!t$%^!#UzC!#u$+2O2S5cf7O!#f<&2!#`:,f8f!#qA+!s8%3!sE$S5d!sH'!s6&e!sL'>f4!#bx,f5f:O2f<!#bF&!#oK%5!#dG,f;O2S5fQ1>f;f6!#bq+!t/&6!t/$g00[KS5g!sA223Q24f7f;!t2%!tz,!t&':O2S5hf?O!$&\$q!sF&5f!#iW'f>O2S5i!s?%!se'kQ5i!ty&<O2S5j!sE1!s^$?O2Q5!$7x+!sO%kfF!vh+?f@O3Q1Mf>Q24f?f>!#ja2!s+n!#yo&V!s+$W!s+$X!s+$Y!s+$Z!s+$[!#z;$!s+$\!s+$]!s+$^!#zM-RO2S5l!#zM$1>Q4!#v^$!u[$:Q5lQ4]O2S5m!xS&>!#h5+QO2S5!$8m$S5o!s-$Q5mQ1H!s\,pQ4\fPQ5oQ4]Q5lf2f8f9f:f;f<f>fDfFfHfJfKfMfOOI!|d$7Q1MQ5nQ24Q4^Q5nO2!#t~&M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#a{~B212L!s+$T!s+$UO5!vC$HQ2nQ3eO2Q2nO!$R2':!$Qu'Q3g!#d{&gO!}5$qO2S5rg00j=S5sO!$S<+f0Q!$X]'!{0$tQ31O2S5uO!$S905q!sZ+Q1:f0Q!sm$!sM,g01Jg!sL$`Q!$=X%S5v!#gg%!tu%!#vu,5t!#vk65w!#vk%2!t~$x!$P'+33!xx&NQ!#u~/!s\$y!#vs0p!#vs35z!#vs6p!tN0!sN${Q1`!$45&5|Q5h!#vf/!$2Y&!tL1}!#f'<rQ3@Q3uO2S5~!u?'@O2S6!~?&Q3vO!#vD-L!ti'{O2S61!t:462Q1`Q!$3A&63Q60Q1fQ3]!sL14!$=5%61O2S65!#tF+61!#tF0!$=H+!tE%BO2S66!$=S%66O!$=S+!s3%!#mD'67!$=S%66O2S6!$Ly&66O!#t<02zQ42O2S6!#t&%69!s6$!#rq'6:Q4;!sL,;!~l$2!#s}-44Q45!vC%45!#sV06<Q4A!#ui'6=!uK&44!#sQ2!#u+$!#sQ-6>Q4D!#uE'6?!sa'8!sa/4?Q4>!sY,@!#oX%!#tj&6AeS6BQ6AQ1}!$%C%S6C!#zB+H!#zB/H!#s7&3b!vf/DQ26!sB$!#s'$6!$Rf,3b!vR%3b!#ot&6!$Rf&!$aP%6GeS6HQ6GQ1}!#t4'6!#tn,4O!#td0O!#td-!#se%6J!t^/KQ26!sA%!t_&L!t_,6J!x3&!#uS&S6M!v2'!$/8%6NeS6OQ6N!t`$!#sn%6P!#tP+4Y!#tF0Y!#tF-!#sG%6Q!t`/R!t`$Y!#tF'6S!t`-Q!t`&Q!#tF&6T!#tF/PO2!sz&UeS6VQ6U!#@C;!#aN2!#b8$mO2!#]B&@!#a-%!#]/-!#^@+H!s^'y!#_[3!#d},!#``&5?O3!su&!sy,!#]y,!$2U'!#]h42O2f5!s2&3O2!#]P,!sL/5O2S6W!#]y-f5Q5J!#]]]!#PT<7O6!#PQ[5U!#GmI!#^`'3O1O2S6X!#HZ/O8S6Y!tQ~!tQ$S!#[y/O8S6Z!#P^y2b!#MD+S6!#NJ+!#Lf:!w^98O6!t8A6X!t82\!#_k^!#YD9U!#YDJ5_!xA$Y!s2$!#MF$TQ3SO3Q6X!#MK,S6]!#O+_!#NO%!#TR'6^!ugDT!sHC!wi/!|cQ`Q!#fBF!vVC2bQ!#XC+0Q1CO1O3S6!uZ,`!yYDT!vTD2bQ!#YB+7!#QlT!#Qd$!#Q\$!#QT$!#QL$!#Q0$!#Q$$!#Px$!#Pg<LQ5c!#O@$9Q18!#Om$3S6a!#Nl&f3!#PZ15!#=g$5d!s<'>!$\#%Q1Lf:Q1>f8f7O!#Ow27!s~&bQ!#Ou98f5O2f9!#Ou-Mf5!s~$2p!t3&:!#@R$3o!#P%$>f:Q1E!s:%5h!s6&PO!#Nnd!#NVB!#NJ/!#ND-SO2S6c!tS$S6d!#C;+6c!$0X+!$yM$S6eO2S6fO2S6gO2S6hQ1>Q6e!sC&iQ6gQ6fQ6e!sb$HQ6cQ!sS%jf8!#N7%?fJfKfLfNfOO!#Lk$7!#=^+5pO2S6kQ1>Q5p!v4&ei2_3H1!$co$_!s+$!#NMv!#NASi2`!$1:%!$2|$`O2Q5rg01LVS6lQ5qQ5vQ5wQ5xQ5yQ5zQ5{Q5|Q5}!$W^0!#JQ,5~Q62Q63Q64Q65Q67Q68Q6:Q6;Q6<Q6=Q6>Q6?Q6@Q!#EE$6CQ6DQ6EQ6FQ!#D,$6IQ6KQ6LQ6MQ!#B]$6PQ6RQ6SQ6TQ!#A-0!#ZN;!#{_8|Q57!#@N44t!$$3:4d!$$-$|!s[6!#B1$pO2!#A34S6m!tO&!s/+!#B:+?!s/'1!#Ba>!tW0!zV$n!#|$&=!#|$$!sM-6n!$#D-6nQ!#~x/!#yd2!#Bm75Jf2Q6W!#B_35Kf7!#BU,3Q!#y4~Q3Q!#ow+!#9BG!#Ce<5V!sdE!#BDD!#AK[!#@vD5\Q!#@1H!#>aD!#@S:N!s_+!#j~F!#>z~!#>zG!#iIE6!#nB`5PQ5QQ!$#w'!#?-h!#@$,oO7S6p!#?46!#?:cZ!s+$[!#?F5B!#i8K3Y!#i-$LQ1ef9O2Q6b!#>I%9f6!#>;'5eQ6a!#?H/9!#?H$>!#hA$:!#?H3:!#?~%!#?E09!#?E%;f6!#h<1!$jH$5k!#>:-Q1Mf7f:O2!sD$>!#h7%!#gT+=O2S6qf!%/}$f>!#?d%!t7$=f>!$]B$6qQ1>f=!sB$!#g`u!#gZd6dQ6hQ6!#jI$:Q5l!#T~%r!#f{$!#?_,fQQ6rQ6jf2!#?[,F!#?]+fPOH!yR$7!uo$!#?T'!up$!#fn$!#?M~!#?MQ!s+$`O2O6!#C4$!%9W%5rO2O2g01NHQ5rO1O!#AV$!$^M%i2a2H!%%V$aQ1]Q6lQ1\Q1aQ1cQ1dQ1i!#?j;1xQ1|Q20Q25Q2;Q2<Q!%1c$!$db42JQ2NQ2PQ2QQ2TQ2S!$k_8!$c7E3V!#4jCo!sH+!#3&$!~lF!$j/&3XQ1>f1!#HB+cQ1>f2!{P9!$j313J!$j%%JfBfCO!t9%!#F-,3!sz$>Q3E!yU0!$xS~!xw$XQ1]Q1T!xo$<W!s3%Q2}O3O6Q1Rf0O6i2b3Hs'!s[$bi2c1!{Y%c!#d<&!ya%GO!%B3$!%E/':f2!#`b%O2O3eg01P4Q1WQ16g01P_g01QGg01R3S6sf4O1Q6sf3!#AV$g01R[!%GZ$O6i2d2Hx!wN$di2e2H!%EA$e!s+$1i2f1y!s1$fi2g1!sN%go").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#%{Rp%1p%2p%3p%4p%5p%6p%7p'2g0000S10Q10g01B<g00_ng004DS11Q!s%1g004iS12O1O1S13O1S14O1!s4%5O1S16O1g01D>f0O1g00MaS17g007ZS18g00:<S19g00dRS1:Q16f0O2S1;O2g00F>S1<Q1;g003IS1=g003fS1>!tH$!t@&?Q1>Q!t8%@O2S1AO2!sb$2lS1BQ!sy%1O2Q1=Q1?g005NS1C!sZ$4O1S1Dg005kS1Ef3O1O2S1FO2S1G!si$0OS1Hg006KS1IQ1?Q1Fg009=S1JQ1HQ!t,+2!t,'Q1CQ1DQ1Ef4O1O2O2S1KO2S1L!su$DYS1MQ1Hf0Q1LO3S1NeS1OQ1Ng009WS1Pf5O1Q18Q19Q1Ef5!t^%QQ!tJ&!uT$RQ1<!sF$?O2S1S!sT'@O2!s?'AO2pB1000!s+%S1T!sK'!sY$Ug00PeS1Vg00QAS1W!t&%f1O3pB0000i202HapB0120S1XQ1UQ1V!si'!t'/!sF$Yg00OCS1Z!v%&6O2S1[!v+38!v+'\O2!sq'[!s1,!sS19!un%]O2S1^O2S1_!sN'!w6'8!w65:!s[%`O2S1aO2S1b!u}1!vc']O2Q!vU,`!vU,!su1;!su%cO2S1d!sp3!v/%W!sW0<!sW%e!vf,!v`%!v]1!t3%eO2S1fO2S1g!vk/g00QeS1h!u[&9O2S1iQ1d!yR$RFS1jQ!yU$Q1dQ19O3O1!s6'!sV$:O2S1kg00R_S1l!th$f!vQ$kQ1f!{z&N<S1m!s8,O3!tN%g002ES1n!s@'!v2'!tr$oQ17!u6'm!t:&;O2S1p!vS3=!uz%qO2S1rO2S1s!sq&sQ1rO2!ve'g00S<S1tQ1p!s>$!sI$rQ19O2!t9$<!s~3>!s~%uO2S1v!tS,<O2S1wQ1vO2S1x!yd&x!sn$!t9/cS1yQ!sN&!vO'v!v_$!s4'!ym'=O2S1z!tL3?!tL%{O2S1|O2S1}!sc$!t/+TIS1~Q1zQ1|!t/,|!sJ$S20!s7'!u''>O2S21!t23@!t2$22O2S23O2Q21!t//oS24g00UKS25Q21Q23O2S26eQ26g00:ZS27g00;:S28O1g00;fS29Q!s3&<FS2:Q1H!s3%dS2;!s3'=BS2<g00=fS2=!s;'>QS2>g00?0S2?Q2?g00?PS2@g00@0S2AQ1Hg00@[S2B!uN$9O2S2Cg00A>S2DQ!s<&?O2S2EO4g00AeS2FO7S2Gg00BEQ!t9&Q2@O2S2Hg00Bgf0f2Q1Jg00CYS2Ig00D9S2J!vm%!s6$E3f0f2O2Q2JO3dg00E_!tM%f1O3O4S2Ki214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1Sf0i247__arith!s<$4Q1SeS2Li252H4!s9$5i262H3!s2$6i272H2!s2$7i282H1!s2$8i292H0!s2$9i2:1H!s1$:i2;6__sat!sA%;i2<!s6%!s]%<i2=!s6%!sy%=i2>!s6%!t=%>i2?!s6%!tY%?i2@4cstr!s4$@i2A5heq_q!s5$AQ1OQ1NQ1Pf4!#9;-4O1O2Q1Pf6!s</6!z-%MQ1RQ1TQ1XQ1YQ!#7j'7O2S2NQ1^!#7H'2N!#7S+a!s1,BQ!#4O%S2O!#6m8`O2S2P!#6p,cO2Q1o!#:?/2Q!#6Q0q!#6B2S2R!#6E0r!#9|12SQ1h!#4k+!#5~'f!#5~1pQ!#5o%r!u2$!#4,$O2Q1s!#5b+Q1n!#4G/!t=%S2T!#5],x!sB&xQ1v!#3s+Q1t!#3n+<!#3k%!#5%'|!~b$!#3+$S2U!vc%2U!#4]/Q1y!#3O'!#3A+B!~R,V!#4%,Q1~!s?'!sP&23!#3|%W!#3|2!}F$X!#3|2A!xt%YO2S2ZO2S2[Q2X!t,+24Q25Q2XQ!sB%\eQ2\p-0!s~$!s%,g00FZS2]Q28g00G:S2^g00GfS2_!sD%1fS2!xt$ag00HOS2bg00I;S2c!u%$aQ!sO+GS2dQ!s%&`!#Dp%2eO2O3g00IdS2fO2O2S2gQ!t=$Q!s/07Q28O1O3O3O3Q!#5T+VnS2h!t7$!s+%!#5`$f2g00JPS2iQ1Hf4O2O4f1!sI'!s:$3O2f5!s2&5O2S2jO4O4Q!#6;+JnS2k!#4{+>Q2?!s%$@Q!s=;<!s=9A!tC$CQ2Dg00L9S2l!vw$1g00WLS2m!#Ff%O2S2nO4Q!#6J$og00L\S2pQ2?!t]$XXS2q!tFWg00KRS2rQ!tF%2mQ!tA0s!tA+t!spBsQ2DQ!tq+O7O8Q!tm&Q!vGrrQ2E!te+u!t4Bg00Zg!s?7O5S2v!sc,!tCF!wE,wO8!uU]G!s_D!tZDg00M>S2x!s7$!#<`$DO2S2y!x4,!#M7+2zO2S2{O3!u5&!tM,o!u=H!v8F{!v8+|!sug!{h%!~J$}!t$+~!t$Dq!t?b!vP&2S30!tD'31g00Y<S32!sk7f7O6!vn/!t8F!wy%yQ2}!wV+S33O8!s$,Q2HQ2KpB212!#>e$!#>[$3i2B4__x1pB012Bi2C4__x2!s4$Ci2D4__x3!s4$Di2E4__x4!s4$Ei2F4__x5!s4$Fi2G4__p!sl%G!#7u4!#;9$f3!#:V%8Q19f5O2S34Q1<f5f4!#:K-!#=%+f6O2S35!#>@0!#>2'CQ1Df5!#<X$!t,$7O2S36!sT034!sp&4O2S37Q17Q35f:!#?R+!sk$6!tM,!s+D12B!s+$C!s+$D!s+$E!s+$F!s+$Gf0!t]$:Q16fAO2S38Q1AO2Q1mQ38!#;r2C!y0%9O2S3:O2S3;Q3:!s?&!sU$EfBO1f5f7f8f<f=f@O<!x#$!uN&Q2YO2S3<e!s;$5!s+$6!s+$7!s+$8!s+$9!s+$:!#DM$!#DC$!#D9$!#D/&H!#D?$!sf%Hi2I5cstr!#E6$I!s+$@!s+$AO4!#@L&GO2Q1nf1Q1Kf0O3!#O4-!s;$O2S3=!wa%3=!s6$O2g01Go!v9&4O!#Ss3!#Dm$3>O2S3?Q!#W^&QQ1Pf7!#E=-7!sN%@g00P4S3AQ1BQ1[Q1\O2S3B!s|3!sT&CO2S3DO2S3E!sp&3B!xu,!#V?,mQ1bQ1^!y%,S3F!s/'G!#FX/2PQ2QQ2RQ2SQ1Z!#Ce&S3H!sq'p!s|,vO2S3I!s4'}!#YC13J!#FX&uO2S3K!{L-{!#D_'23!s\3L!#F`/2Y!#F`33M!#F`/2ZO2S3N!{2-0S3OQ1h!#D9'3PQ1jQ2W!#F['2X!#F[%2ZQ1B!#C>'3QO2Q2[!#F^+S3RQ1n!sF,S!u''!s4$T!#UC5@O2S3U!wt3B!wt%VO2S3WO2S3X!yZ&XQ3W!wZ/YQ1tQ3U!s<$S3Z!sJ$W!#GA-3:Q3;!wG%3;!#G6/S3[Q1yQ38Q!}&%\!ub&3:!#Tn7BO2S3]!tw3D!tw%^O2S3_O2!#Gh,S3`Q1~Q3]Q3_O2S3a!t,'_!#Gn$3b!#Gn2!zZ$c!t03EO!#]t$3dO2S3eQ3c!t0,f!#Gn%3cQ!sE%geS3hQ3gQ1h!u0,!{U$i!s~3F!s~'jO2S3k!sg&l!#LO+3!#[O$S3m!#LR+!sy'EO2S3n!sy3G!sy'oO2S3!#L~&3jQ1BQ3pQ3j!#7L$m!s3,!uA,qQ1n!s>'S3r!yN&3j!#8z,!vH$!tP'F!#3?4H!tM'sO2S3tQ!tU%u!yP&u!s6$!xk,v!yP$!sL'w!sJ$o!yP0s!t?0GO2S3x!tB3I!tB'yO2S3zQ!tJ%{!z/&{!z/2|!z/$!sL'}!w/'s!z/3!tB'HO2S3~!tB3J!tB&40O2S41Q3y!z7142Q1~Q!s?&S4!t#'3y!x>%44!z7-!t8'IO2S45!t83K!t8'6O2S47Q!t@%8Q47!t;,9!zB&!sE+:eS4;Q4:!#>>%!#MS%!#MM&!#Le%1O2S4<!#La&!#BTR~Q!#Aj93!#Aj0~!#A$<!#@x$!#@8$S4=!#@;&!#?}&!u@$>!#lI$!s7$!u#$?!#62,!#>>$GS4@!#>%-KO2S4AQ1AO2S4BQ4AfJO!#Yg$!#=A&!sN%JO2S4CO2ei2J3H1!#<R$Ji2K2H!#==$Ki2L2H!#=O$Li2M2H!#=a$Mi2N2H!#=s$Ni2O2H!#=E$O!s+$!#>9Y!s+$Hi2P!#>?$!sf%Pi2Q!s6%!sp%Qi2R!s6%!sz%R!s+$!#>V%!#:W%3>!#=G43@Q3EQ!#;{=3HQ3JQ3KQ3LQ3MQ3OQ3PQ3RQ3SQ3YQ3ZQ3[Q3\Q3`Q3aQ3fQ!#58$3lQ3qQ3rQ3vQ3wQ3|Q3}Q42Q43Q49Q!z@$Q2L!tl$J!s+$!xs%!s8%M!s+$N!s+$!vXf!s+$P!s+$Q!s+$!v:2!v1~!v1Rp-0!#Hf6!s%'!#XA%^Q2aQ2bQ!#Y=0Q!#Y8+eO1O1S4DO1S4EO2S4FO3Q!#Y9%4G!sm&!s/0!#Y9-S4H!~m,!#Y7-!#Xr,8O2S4If4!#YL&O4f2!sA&6O2S4J!#YL-jf3!sB&7O2S4K!#YE-!#UwrDQ!#W^+4L!#3r+!#P/b4O2S4M!t$+N!saA4M!tX0O7O8S4O!#V4Z!#X6BQ!#Ws-tO8O8S4P!#WI{33!sH+4L!t;%Q!t;Z31!s_Dt!sH,!#YpH!#V&D|!#VLY!#:s9:O6S4R!yaB!y[%3O2S4S!y1$!#ZJ'!#Vu$4T!yq+U!#;i-!{l\!sw-V!uf[1!ui;;O6S4W!tv-!#Wm0!#Ws@!#=q,C!#W[$!#WS$!#WK&S4__x6!s4$Si2T4__x7!s4$Ti2U4__x8!s4$U!#>[$i2V4__p!#X[$V!#6>A!#W$$6!#F3,!#4w$XQ1<f8!#4L$Y!#X279O2S4Z!#O?-!#X223!#6\$[!t3&:!#oz13!t?':O2S4\Q4\!sE34ZQ17f>Q1<f!te$!#Pa&!tJ%]Q17Q4ZfAO!#Xd0!#F?,!s+V!#XvBS!s+$T!s+$U!#B0$!s+$Vf0Q4B!#In/4A!#Eu2M!{@%^O2S4_O2S4`!sH3L!sH%aO2S4bO2S4c!#KG$4AQ4_O2Q4_Q4`!sO&Q4cQ4b!t5$!t%$f;f=f>f?fEfFfGfHfJOC!yw$!#CP&4aO2!#Yh$!#?G~!#?GEO4O!#]w&!#YU$T:Q1mf3Q3?O2S4df3!#EL%5O2S4eg01T\!sD$Q!$31'4eQ3DO2S4fO!#rO%f3Q4fO3S4geS4hQ4g!#@K,1Pf9!#Z%-!$/{$4i!#@^/3Af8Q1df5O3S4j!sS'd!yu,mf!$+4$!#M6'4k!#XN&eO2S4l!{h-q!zk'Q1v!#XN14m!#x00{!#XN34n!#x00|O2S4!#xu+!sI$pQ1Z!#v@'4q!sQ'z!t}+23O2S4r!s4&3Q!tT3s!u2&2!}\$tQ1SQ3<!#Q}&WO2S4u!sW1v!u,039!u,5w!u,03!~P/!sF$xQ1h!#XK'4y!#Ti,W!#z:%S4z!s9'8!#T=&:Q1B!#XD&O2Q3;!#T5,4{Q1n!#Xa'4|!u6'!s4$}!#T8/!#X#&4~!wa%4~!s6$!x;+50Q1t!sL+51Q1<!#XJ%2S5!#Sj'dQ3e!#S3%e!#S3053Q1y!#X$'54Q3m!uA'k!#RL-55Q1~Q3i!#V8$56!sK'j!#RL$57!#RL+3nQ3oO2Q3n!sd,8!#Y9&!sB%S59eS5:Q59Q1hfD!s:&;!vy-o!vy'5<!|7&E!vx'sQ1BfEQ3s!#X6%!s2+!t=,=Q1n!s=&S5>!v}'!s4$?!#dk/F!#Tl$5!$<&%5@!s6$!v<,AQ1t!sK+B!vj$y!v{&C!v{&40Q1mfG!#TE$5D!w,%5D!w,2EQ1y!sK+F!u\&40!v\&G!#W<'fHQ46!#Vg05HQ1~!s>&S5I!sb'6!sb&J!w@+fIQ4bO2fI!sa,K!w>%!s@&S5LeS5MQ5LQ!#V15!#V#E!#Bs,!#UKC!ts$>Q!#T|0f0fKfHO!sO%!#6L&J!#8/~!#8/M!s+$AQ!#7,9!#6v14jQ4kQ4lQ4mQ4nQ4pQ4qQ4sQ4tQ4vQ4wQ4xQ4yQ4{Q4|Q50Q51Q53Q54Q55Q56Q58Q!{f%5;Q5=Q5>Q5AQ5BQ5EQ5FQ5HQ5IQ5KQ!ws_!#MyE!#wA'5N!xH+5N!xHG!#@a$!{4$O!s3&1!#67/Bf0!#>e2N!#]~%5PfJ!xq,!}R$4_!xr~!xrUO4g01HP!#=F$Q4e!#Yn&C!$6D&2MQ1Pf8!#=4-8O1O2S5QQ!#p2$!$6;'\f2O3S5RQ3F!$6i0!#<r$cO2S5S!#<r,eO2Q2T!#:c/5T!#<j0u!#:c35U!sH&3I!#:[/5VQ1Z!$4@&S5W!t3'wO2Q4o!#<b&V!#<T15X!tl'{O2S5Y!tl,22O2Q3!tl2Z!#<Q0V!tl5[!#<Q0W!#<Q15\Q1h!#o5'5]!#8V+2Z!#8V%!#8f&U!#8T&WQ1B!#=+'5^O2Q3X!#8Q-_Q1n!sF,`Q4u!#8G+!#ni$<Q3;!#=5%!s['aQ1t!#=-'5b!sJ$:Q!#h|-_Q!#<x$8Q4~!#811cQ1y!#<x+dQ!#n9+B!#<O&!#7}/eQ1~!#<h+f!#<h+1m!#<W&Q3i!sV,g!#<2&!#<s&heS5iQ5hQ1h!#lB'5jQ1jQ57!vP,t!vP'o!tW$!#kQ$O2Q3u!vM/k!vM$!#kn%5l!#;y&oO!#m/,!#k7$<Q3{!#<_%!sc'm!vU$!#k7%5nQ!#lE%!vU-yQ1m!#jJ'5o!#;k%o!v`2pQ1y!sL,qQ!#jb+B!#io&!v`0rQ1~!#j0'5sQ!#<6+!#L9$C!#;<%t!#<B$5t!sa,u!vk&!sB&S5veS5wQ5v!#cT~!#cTQ!#3o05QQ!#3K45SQ5TQ5UQ5VQ5WQ5XQ5YQ5ZQ5[Q5\Q5]Q5_Q5`Q5aQ5bQ5cQ5dQ5eQ5fQ5gQ!yR%5jQ5kQ5lQ5mQ5nQ5pQ5qQ5rQ5sQ5uQ!v1$!#T<>!#bB?4K!#b82j!#b--!$<w%3Q4J!#b%F!#__D!#^lD!#]yE!#\gDw!#\gp9O6Q!#[tF!#[G^4R!#[+?!#[&X!#Zz$!#Zr$!#Zd$!#Z\E<!$3U%!#ZY+7O2Q1<f7!$28-!#8~%4X!#9`-Q1SQ4[Q4]!s;1!sk$3O2Q4XQ17f<Q4YO!#Yj&8!t7%4Xf?O!#Yg08!#YgY!#YaN!#Y[+!#th'LO2S5x!#th$5y!#KO'Q1BQ5xQ5PO2Q4_O2S5zO2Q1m!s;'S5{Q5P!#Y%%Q5zQ4_Q5x!#B3%!#Y9%EfFfHfIfKOA!x+$!#Y7'^!#Y7~!#Y7OS5|!#7H&!$eU$2O1Q4eO2Q4eO3g01U<!y>%p-0i2W1y!v_$Wi2X1x!s1$Xg01UkS5}!sM+!xt'M!{^%!s@$!z<$!s7%g01VRS5~O4S60O4Q18g01VkQ!sh11!$ME&!sh9W!{9&p-0g01X4S61O4S62O4S6!$=Y$g01XRS64!s{;!sr,YE!sJ$!s6%O2S65Q60Q63Q!sc$!tF-!s-+65Q5~Q62g01Z2p-0Q5~!|p&61f0!#HE$012W!s+$Xg01ZTO4!~4$1[!w-/1[O2S66g01[J!tR-g01\5!t8&6Q1[f0O6!s]$\!sX&7Q67g01\dQ1HQ67O2O=i2Y5lemm!$gI$Yg01:jQ4e!ss$]P!t@+!#Gb%!#:h~!#:hPQ4=Q4@f0Q5yQ5xfKO!#~s04A!|8~!|8OQ5!#[Z'DO2!#QB73A!$;A$f3O3Q!$j=+mQ2OQ1a!#6H-!#Qk-!#Qec1h!#DT&Q!#Z8&Q3z!#Z9-!#D7&O2Q3{!$YJ0!s@&Q!#Y{-!#D;$<Q5o!#Yq/Q1t!#D8&Q!#Ya-48!#HL%8Q!$Y+2!#DP&!#YD,!#Ce&!#Dd,Q1~!s<+!#Y2'4cQ4`!sH+!$08%`!#Dl$68eQ68Q!#T2W!#S],!#T=@!#SZ$>!#sM&69Q2r!#TM+!#T?F5O!vo$!si%!#T:DO!#T:%6:fG!#Z,/!}q&5PO2ei2Z3H1!t?%Z!s+$!{~e!#TF^:O5O2O5O5!xp$dQ4eO2g00bPS6;!v_$mQ1mf4!#k&$6<g00j=S6=O2S6>!sF$!#c+%f0Q1mf5!$E[$6?!$G7&f0g00i`S6@Q1\!wT/!#qc$f0Q6@Q6=!s@/BO2O2O2i2[1z!wR$[S6CQ!t\%6<Q!s2+1A!tN/Q6?Q!tE,!s4$!#rn%6?Q6@f0!t1,!s$%!t%%!#m^%!$G1$!u>$4Q3BO3S6DeS6EQ6D!#6`,1Pf:!#WE-!$us$6F!#mS29Q1ff6O3S6GQ1g!#3M'f:!$qf/S6H!#Ui&qO2S6I!#WW,!$=Q%!#la%!#Ae-S6J!$Fs02!#Uq36K!#Cq&r!zo-0S6LQ1Z!$Fh'6M!t;&21O2Q3N!#3B&^!t>3N!#m5&YO2S6O!tt,3VO2Q4}!sT1P!#W_0^!tl5Q!#W_0_!|e00S6RQ1hf?!#Vc$6SQ!#lv&f@!#lu-f@!#lt&1m!s2+!#QA'6TQ1n!s=&S6UQ!#lo0fA!#VN$6V!w+%6V!#ln06WQ1t!sK+XQ!#lb-1mfB!#V\$6Y!yu&Y!#Sx06ZQ1y!sK+[!#W%,BfC!$C]%!#Sv+6\Q1~!s>&S6]Q!#lc,!#l2%fD!sS,^!#hI%!#lL%6_eS6`Q6_Q1hQ3x!#U:$6aQ1jQ44!#WT+~!vW&40Q41!#G%$3~Q40!vQ1bQ1n!s>'S6c!z=&!#Uv$!#pK,45!#U3$6d!v[&d!s6$!uu,eQ1t!sL,fQ1<!#jv%!vd'4b!sn$!#VG%6g!ve&g!ve2hQ1y!sL,i!#9L&bQ!$D`,4`!vj0jQ1~!#{g&S6k!sK'_!sY/5{Q5x!sY,l!#WZ&!#J2%6meS6nQ6m!$8}H!$8w'_!t8$DO2!s70!$k9&2Q2a!$j`$fO2S6o!se2g00[hS6p!sY$!s7&]cS6q!s1$1IeS6r!tF$2g01JF!sG%^LS6s!s1&!$/R'6tQ12Q!s>$!vm%4S6uO3!$:d24EO1O1S6vO1S6wO2S6xO3!u0&!tD$Q6t!sZ&6vO2!sB+4F!u?&S6y!s;'g00\QS6z!ul1!s%-6w!t;%{!$n:$O2S6|!sm$!$<S+!sd$g00]:Q!#=J%1!s%~!s%u5!uQ&!s$~!s$82Q6|!$??%6}!x056|O3!x>4{O2!sW%~!zN'70!zN&!zW+!s85!s/~!s/~!s/7!$Bm-!s$MS7!sY+!#`'>J!#`'2!s=%If8!s=,!#`=-!#`a&5!s\-3!sQ/S72!$CUv4Mg00X1S73Q2C!#t_&74!#H$I!$lF&2z!~,$75Q73!$;\+!$qy[!tNL{Q!u-/O8S76!tAZ!$>+F!$Ep&!t1,!#aI8!$@7B75!su0!u/%7!u/Yg00Y`S78!vf:O6S79!vkI4TQ73g00ZDS7:!ul$x!y7%Q2{O3Q75O3S7;!xIc!tQ@30!x>0S7<!xvJ}!z6$S!s^+=!z9]<!{aO2mQ1!%El$7>!u12?!tQ]!x;:<O6!x8JSQ73Q!x3/30Q7>O3!$ul-!x0]!$M@N4NO8O8S7@!sZD!uGE!${L+7A!su`2}Q2r!#4U+!srD!~D:W!t4EDQ!${1'!$K7g!st+!u&Z!t1D!v50!#34A2Dg00_K!sa$EQ16O3S7B!ud6!tYW!~/$!#ZA'!sj[2rg017YS7C!{k&69!%'+,!y9E!s^%7B!s^/!#7V$!s$;!#rJi!$N6%!s+$!$N-CMQ1Hf5Q19O3S7D!s6&8f3!#_{+!s8$!$:1%7EQ7E!#Lc%7FQ36Q17f;Q1<f:!#qm-S7!#`w%f8!s^$g00[KS7H!sD'I!s|,lQ1C!$Md$f;O2S7J!tG+!t\+5f8O3S7K!s>'E!s>&<!tb&L!tx07!s<&MQ!t>'!s?&:!t;&8f=O2f7!#d--!$PU,>O2S7!$x%+!t}$O!sh&;f<O3S7PQ18f9f;O2Q17fC!ut%;O!$Ou+<!#Q[$7NQ1<f>Q!%WZ$!#]y+=f=!#]n'=Q6@f>!#\C-!s<'Q1A!#]e,7Q!#\]&1!#ugL!s+G!$Pn^!#XX'LQ6:O2S7RO!$Kb+!#vT%NO2S7S!#cj2P!#cj%7TO2S7UO2S7VQ7UQ1B!sr+WQ7TQ1BQ7SQ!sL%XfLQ7SQ6:Q7Rf2f3f5f6f8f9f<f=!$Pm$fKfMOG!|B$4!#``+1mfK!#TD$7YQ7Y!#`j'7YQ6@Q5P!wC2Q7YQ!w4'!$@J~!$@JR6=g01^>O6Q6>g01JgQ6<Q!#b99!#b&16GQ6HQ6IQ6JQ6KQ6LQ6MQ6NQ6OQ6PQ6QQ6RQ6SQ6TQ6UQ6WQ6XQ6ZQ6[Q6\Q6]Q6^Q!#[e$6aQ6bQ6cQ6eQ6fQ6hQ6iQ6jQ6kQ6lQ!#X>L!#M_'!#XG'!#W[,!#Px&!#WQ$!%7\$Q6uO3Q6xO3Q6yO3Q6}O3Q!#Q0,Z!t#37ZQ!#N$5!#Ls[!#JqJ!#L1$!#=L+!#A\C!#K8D!#IQZQ!#I0J!#G]$!#Hj~!#J=&!#F_-[!t4+!#H=^!sl-!#GXt[!#GX\4T!#GXU!#FeD!#F8g!#D4c~Q!$h#/!sd:!$5%^!znC2DQ!#DZN~!#H9F!sw-!#C#~!#C#S!#Br,!#@?+7FQ7GQ!#A}'5Q!#Am-EQ!#Aa+MQ!#AT'!sT+!#A>&9!#A>37OQ!#@k&:!#@?$4\fC!#@e'=!#l2,!s3%<f=!#@l%S7\Q7\!#?xg!#@+k<Q7RQ6:O2Q!#?C$!#?9$7XfLQ6:Q7S!#?-L8Q19Q7!$9r%7Y!uj&!$R4~!$R4R2O6!#BO$g00e<Q16Q6<O!$iB$NHQ6<O1O6i2\3Hl!u+%\i2]2H!%b;$]i2^2Hm!s2$^i2_2Hw!s2$_i2`1!sI%`i2a2Hv!s2$a!#B9,!t@%1_kg00b0f2f1f0O4O2S7]!%54&;!#D&2!#|''!s?31!#DC&^O2!#C++]Q6@Q7^!#C+3]Q!#}y&ei2b1v!|\$bi2c1n!s1$ci2d2lo!s2$do").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#I$qp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p%\p%]p%^p%_p%`p%ap%bp'2p'3p'4g00;fS10g01aQO1g01bPg01B<S11g00_nS12g004DS13Q!s%1g004iS14O1O1S15O1S16O1S17O1S18O1S19O1S1:!s|$d4S1;Q11Q12Q16O1O1O1pB1000Q!tK$dVO1g0000S1<g01f=Q!s-%^S1=g000OS1>Q1>g01hCS1?f8f7f6f5O4g00DYS1@Q1;g01ioS1AQ!sQ$O2S1BO1S1Cg01jOS1Df4f6f3O3g01l6S1EQ1Bg01lXS1F!sY%f2f1O4S1GO2S1HO3g00MaS1Ig007ZS1Jf3g00dRS1KQ1:g01m8S1Lf9f4O2O2S1MO2Q1JQ1Mf2O2O2!uU%!s+%i203rhipB1120i213rlo!s3$1i221e!s1$2S1Ni234fuelpB0123Q1=!tg%Q1?!uf%f4O4Q1@Q1CQ1Dg001fS1Of5f3O3Q!u$&ooS1P!sG%Q1Of6f4O3!s5$;Q1Bp-0f0g00[KS1Qg00PeS1Ri241on101124000210!s#$S1Si252e0!t[$5S1Tg00ToS1UQ!vZ$Q!vU+3f2O4O2S1Vf0O6Q1Qg01n]S1WQ1IQ1Jf4Q!vP$Q!vK$5!vK%X!vK&Xf3O2O2f0O2i262H0pB2126i271H!tG$7i283Hkn!s3$8!s+$!t`%1!s+$2Q1<Q1N!vI09!y5%!vI2GS1Yf5O1f7!vM-1o<S1Zf8f4O2Q1Cg009=S1[Q1Cf0O2S1\!si'Z!u1%f0O3!vi%!s?,;f7!s?'@!w0+Q1Cf1!vG%g020eS1]f0O1O2!sE+g00CYS1^!s1$22JS1_g0244S1`f8O1!{v$L\S1aQ!{-%b!s`-25YS1cQ1Df:f<O2g027AS1d!uv$0Q!{i&=O2O1S1eQ!sw&3g027^S1f!sD$!s=,O3!sX'>!un$Q!tb'8;S1gg028XS1hf1O1Q1h!u;'!xp0g00i`S1if1g005NS1jQ!sW%g00j=S1kO2S1lO2Q1if0Q1lO!yF$Q1bn0!z'&2!z0%mi291pi2:2loi2;2hin200112900012012:12;S1nQ1bi2<1x!zu%<!zu%!sM$!sy01S1o!tz%!x=%p!y>$Cf8!u742:=S1qf0O1Q!s,%!{8%rQ1bg02;bS1sQ1Cf!x,,Q1Df=f?f1O3S1t!v`3!sK-@fBf3O3S1u!w,90hcS1vg00R_S1wf3!tx%xQ1k!w-4Q1wf4f1O2S1yQ1x!tq%z!wv+<NS1{Q1kQ1y!sa6iQ1y!s{&iQ!t-&!wM8!s41i2=2p0i2>2bli2?2bh!wY&=!wY$112>12?S1|Q1b!wT/!sH%i2@2ali2A2ah!x90112@12A!s[590!v]/!vw=!vl8Q1{f0f!v5$}!uw5f4!vz%~Q1if3!vf$20!vc$21!sf'v!s?'!wB6Q1~!v_&wQ20!v_K!vM823!vM8!vAk>!y#&kS24f3O!uT,Q1j!}[$3IS25g003fS26Q13Q!#=^%27!vA$28O2S29!zB9jf2Q!sG%:Q29!v^%;!u{4!}X$B1s!}X2B!u[9S2<!xyrg02>SS2=!xA$Q25Q27Q26g00WLS2>Q!s%/!ur'?O1S2@O1S2AO1S2BO1S2CO2S2DO2S2EQ1vf0Q!s3%FO2!vr&!y?526!sx$!s-'!v?%G!wI'}!#6:4:<S2HQ2HO4S2IO2S2J!sy4H!st1K!z/?S2LQ!sH01!zC;MQ2K!zCJ!sO4!wc[2L!tZ9N!tZ~!tZ;!w+4g02?1S2Og02@ZS2P!#74$O1S2QO4O2i2C2z!vj1012C!u6$R!z~20!#5V%D1z!#:b2D!~450!~4KQ!~/'!y[32lS2S!}P+TQ2Sf1!s3$!yH%U!t?5!}A30!}A'V!tkd!#6J&1!|=&WQ!tO%!zf2X!~R5!~~<Y!~~n!xe2P!#<C$Q!xS%!xM3!z]%Z!xM8!v^7!tvC=!#>a4>f@f2!#Be8Q2=Q2=Q1gQ1wg00N<S2[f3Q1kO2S2\!~t+2S2]!#5;$g02A7S2^Q2]!s>%_O2Q1{!x~&_O2S2`Q2Sf0!s3&aO2O2Q1gQ2`Q!s3'!v>2[!s`&Q2[!s]&!#;=$!tn'1gQ1iQ1kQ2\O2S2b!#6l&^Q2bO1S2cO2S2dO2Q1vQ2c!u&$9O1S2e!t<71if1!tA&d!sF%if0!tH&!s7$!#<aD1!yX9f!w`:b!s%5i2E1bi2F1mi2G1ni2H3op0i2I2a0i2J2b0i2K2sxi2L1ki2M1in0112E00081112F1012G3012H12I12J!s1D4012K12:12G125!s4&L12M12GQ1p!#55kAUS2g!#5,%!{S6!#4z$h!sa5f!#A_%i!{kE!#55$!{E-=f?f0O3S2j!#8Z2i!sb6?S2k!#4/7!x&5i2N1r!sO2N01i2O2op!wX$O000:01!s$5Q!#IF4!#EBR2=!|f$HQ1wf4!s:$>Q1gf1!#Ax$lg02B2S2mf1O1f1!#5Q2nO2S2o!{z%1wf3!sf&2lQ2mf0O1f!#=k3pO2S2q!#@X'Q!#@3$rO2S2s!}m8oQ2q!|;9!#<o7tQ!#Eh~!vgC}!~{$0Q!uB&21!u+A!#7>'uQ!#Gn~!#:s6Q1jf1!wM'[f0Q26Q18O1S2vO2S2wO2S2xO2S2y!uC$!#Ge8!sG$zQ2y!wg8S2{!#;`M|!#5-B!uYR!#GZ$!uY+!uL$}O2g02CZS2~!wo$HQ!u_$30!sQ&sO2S31!zE8S!uf'32!#9{%x!#?{%33!up534!upM35!xBi31Q!tY86!tYN7!wK>!#483!s#%!s0&g02D7S38!#4=e!#4@&f!v|$9!s3&1O2S3:O2S3;!z}&!#Vb$3<!#Qy$!za7!#Vd$3=Q3<!wq%>!}FI3?Q!#A^C!}FA!zqF!u|?3;!z?5Q3=!#R$$2SQ!uk'!#5nC!uH+@!uHf!uE==Q1C!#8L%C!|h'[f!#V[$S3AO2S3B!|a83AO!|^&3A!uF:!#@i9P1d!#@<,012P!#@<o!|-9C!v;d!u~6HQ2gf1Q1iQ3A!#G1+!v+O!v#~!v#:D!v#8!#3%'8!u&&1!s&'!tv$^!v#&<!#3'2!#JZ$0O3S3E!~t;3:!#W`%S!#7y%1j!vK$6O1S3Fg005kS3Gf!vZ&S3HQ27O2S3I!~z6f1!#D7%3J!#3}/2=g02DcS3KQ1YQ1OO1f4O2Q3Kf4!s7$!s%8OO1O1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3R!tT%{Q3If!#9W%vf0Q3HO2S3SO!#`57iQ1k!sH&Tf1O2Q1wQ3T!#Fr&!y011!#J[G3U!z~;i2Q2n!x-%:!sw%1012Q!wr5!wg@!u@$3!#[>7g!{F$!#[G+2S3V!#N-&!s9,W!#IF%!#5#6!uA2X!t4<!y5+3FQ3Gf1!y$%!t5/YQ!t8'S3Z!v-7!t$I2!t$5[!t$-\!vm4!s7$K!ww&1!{w,!#LP5ECS3]!sn%^!t^K0!t^3Q!vo-!tG'000S3_i2R1a!s<$2!#3=&D!#3=$112O12R12E!s1:0!s1+41!#3=,R!s4&!#3=&!#9b0N01!s85!}L37f6!uh%`O3!#vs%8!#vs+?f9!~8%aO2Q1JQ3af7O!#z@$127i2S3Hfr!s3$Sf1!s~$!zf+!#u:&=f9O2Q1p!#u;+!tO%]!y;%!t^39f8!t^%b!t^+:!t^,Af;!t^%c!t^&c!to%!t^%!tW&0!tQ3@f<!|2$!tQ4Q1G!tR7<f;O4O2O3g02FifEfDfCfBf>f3f2f;f1O9!th&3!th,Df>!th%d!th&d!#}b$g02H^S3e!tE$>!s+$!~5%>f0!vL->f0f!#Rm6DS3fg013>S3g!sR&3gf4!s-%Q3Wg02I;S3hg013dS3ig02IaS3ji2T1yi2U2y'!z0$T0003001012U!s'$!sh+Q3jg02JG!#Q4%3kQ3j!sYDiQ!t9$JlQ3kO1S3l!sX9i2V2x!tO%<!sB,V!s'$f4f4Q3W!sC/00!#TY&!$#4%!v&$!$#'$!}F4Pf4Q2HO2Q2gf3!}'$S3m!#7K$!x<1>f=!yh%nf1O6!xp$>Q3mf=O3Q!w^H1!w^9oQ!wY/6!v<&2HQ3h!v?$!vd:S3p!sQ-jQ!w7>S3q!sQ-i!s%$!w0:S3r!w,:6Q2Hf6!w,^5!w,$S3sQ2g!wy$!#;R&!w,1?f>!w,%tf2!w,,sf?!}+&!sr$6!sr$f@O3Q1P!s:&7!x5%!}g&>Q2gf7!x>&ufA!~d+1!|z,JfD!|z%v!|z&vfBO!$/^,0121!ss,6!ss$!tB-3u!t;$IQ1JQ2Pf9!tN%3vO2S3w!sv&0!sv%0120g01D>S3xQ1LfIfCO2S3yO1!sf'H!te&3yO2S3zO2g00F>S3{Q3z!#Rf&eO2S3|!~l&KMS3}f8Q1iQ3|!#:e-~!sE%oS40Q1IQ3{f8Q3~O2!u@,!s6%S41f8O3O2!tQ&3~f8!sL+41Q3~O3!#:1$gf9!sh&>g02LIS42f;!ud%!t2+!s6%S4!wk-!s9'!|n$!t6,2Hf;O2S45!t9'4f;!t8'Pf<!x4'g006KS46!up+47Q3{Q2!#DJ%48!vU&!sB%9!sB&3|O2S4:!$4h-S4;!sQ'!s_$<Q1Rg00QAS4=!t'%f1O3pB0000i2W2Ha!wv$WS4>Q!sS$!sd&!t%%?!s{'@pB1!sL$Ap-0!s%+!{U&!s%'g00FZS4Bg00;:S4Cg00HOS4Dg00I;S4E!sI%GfS4!{e$3PO2S4GQ!s?$Q!s:&LO2S4H!s4&1OO2S4IO3S4JO3S4Kg00IdS4!sK$MQ4BQ4CQ4DQ!t%']cS4N!s1%^LS4O!s1&mS4P!yG'4Q!t8'!t&$RO3S4S!tQ1MO2S4TQ!tF%UO3Q!t>%V!t>2Q!s^2!#H0&2S4W!sc&X!sc+Y!sc'!u+3Q!uw3NO2S4Z!sg&[!sg+\!s^'!sp+!t^+\g00:ZS4]Q4C!$2~$!s$/Q10!s>$g00VnS4^!t9$^!v8%JPS4_Q1>f4O2S4`f2g00<FS4aQ1>O1O4S4bf1!sT%Q!sO%5O2S4cf3Q!sJ-dO4g00<dS4e!s:$g00JnS4fg00=fS4g!s;'>QS4hg00?0S4iQ4ig00?PS4jg02LkS4kQ!sQ&Q4hQ!sG$Q4jg00XXS4l!sB:Y<S4m!sB7f7O6S4ng00=BS4o!se:@0S4p!v%%L9S4q!x5$!v&$rg00X1S4sg00@[S4tQ1>!~?&u!ue$AeS4vO7S4wO7Q!tn9Q!ti:8O6S4xQ!td9Q!t_$Q4rQ4sQ!t`&!w;$yO4Q4vO7O7O7Q1aQ4iO1Q4f!sj9!vj8!tuR9O6S4z!tuB!to$!$'Y&2S4{!u,,2>!$-f,4|O2S4}!u:+!tZR:O6S4~!tZB{Q4sg017YS50!xC%_KS51!sB$!x-%7O2S52Q1:O3S53!s<'!#9C'54O3S55!w/O!u<:!tv@ug00KRS56!xN'3!tO+7!tJ&S58!skA57g00A>S59Q53!s[+:!u$zyQ56Q!tk-;!tkCQ56Q!x\+S5<O7S5=!ti,!tRWr!tR2>!tRH{!sV+?O7S5@O8!s$%g00BE!se,jO2S5Ag00Bgf0f2Q1[Q1^g00D9S5B!#>e%^g00E3f0f2O2Q5BO3dg00E_!yY$Hf1O3O4S5Ci2X4__ffpB212Xi2Y8__varmap!s8$Yi2Z5__wit!s5$Zi2[4__x!$GB$[i2\4__x!#Ay$\i2]4__x3!s4$]i2^4__x4!s4$^i2_4__x5!s4$_i2`4__p!sl%`i2a4__p!sl%ai2b4__p!sl%bi2c4__p!sl%c!#=b=!#@z$f!#@E%f0Q2HO3S5DO2Q1If!#F$%f0f3!#@[%!sU%8!s>&3f5!#A:%f9!s9'!#BA+!#AP'3O2S5EQ3{f3Q!#Cq$!#F5%6!$IV$Jf4!#S@$S5F!$Kb&f5O2S5GQ1Jf5f6O2S5HO2S5I!#A;-!s+212[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$cf0!#DS%?O2Q3{f?!#DA%!u,$@O2S5JQ3{f@!#Hh$?f@f5!#H8+QfK!u'%Kf3f4f6f7f<O=i2d7__arith!xj$di2e6__sat2!s6$ei2f!s6%3!s6$fi2g2z1!s2$gi2h2H!s2%!sd%C!$N6$Q1IQ!#HM&!#Fk%WO2O2O2e!sG$7fAf0O6!x]$!s210O!su%6!s0,i2i2Hb!s2$i!sL%!s+$Si2j3fh!s9%ji2k3flo!s3$k!#R]$!#OP'1!#^5$D12D!sF$9!$Hn$!#VP&:f6O2Q1b!$N83!#kU&_Q1`f7O1O1!#hw0cQ1Df9f;O2Q!$MK%e!sP'3Q!$M6-7!$M6&n!#m[4!$K23Q!$J}'7Q1r!t@$!$JR5<f>f1O3S5L!#p$;Df?fAf3O3S5MQ!$H#9!#{hU!t@=5MQ!$Egl5LQ!$CSC!tYA!$?}k!t5AN!t5~!t5-R!#t-D!$>RH5LQ!$=1C5LQ!$;pC!t}A!$;/~f=f?f2O3Q!$72Nn0!$6X~!$6X,!v6AhQ!$5RW<f>f0O3Q!$5&K!sJ2N01!uw$!$4wM!u>At!#3U~!#3U+u!#3Un!$/HK5LQ!$,'C5LQ!$'t]Q!$'o3!u~@!$&-r!t;A!$$yn5LQ!#~3F5LQ!#{Yp2jQ!#wS<!sz$!#wM@2jQ3XQ!#u37!#tFD3_!s7$!#rx~!#rx/!#f=26f5!#oZ$Q1oQ1CQ!$hN+!#@_,9!#@_9;f=!#@_19!#@_39!#@_N!$ic4!tT-;!tT:=f?!tT2;!tT4;!tTU!$jx3!#BJ&<!#BJ=AfC!#BJ$N!#BJ=DfF!#BJ$O!#BJn!t@<5O!#BJnN!#BJE!tY@!#BJl!t5@N!t5~!t5-!#BJlN!#BJEN!#BJE!t}@!#BJ~fBfD!#BJ~!#BJa!v6@!#BJYAfCf0O3S5P!#BM~!#BM3!uA@t!#3X~!#3X+u!#3Xn!#BMLN!#BMEN!#BMq!u~?!#BMs!t;@!#BMoN!#BMHNQ!$?$sBfD!|E%Q!#BX`5Q!#BX~!#BX~1>f;f:O4O2S5R!$$z'<!#_h+Cf=!#_h$S!#`C$5S!$4q$!$6@&l4Hlin!s4$l!$6A8!#Ap,=!#Ap9?fA!#Ap1=!#Ap3=!#]#QO!$6'/f1O2S5T!ur3=f<!#EL&!uo$>!uo,Ef?!uo%U!uo&U!v$%!$7Q,lf0!ua<@!ua:BfD!ua2@!ua4@!uaP!$8f-H!uW3@f?!xK%V!$34<3ff3!t4%!$0^6V!sy3Af@!sy%W!%4b$@Q1>f!$-^$!t/;of5!t/=!t+14f3!$1T6BfA!tC%X!$5[+f4fB!uq&>f5fCO3S5Y!$02$!$4}$!s@%6fDO!$1;5MfG!xN%Z!xN&ZfEO!$1;2!sv2!$?E%!sY-!$0v,!xg&F!xg%^!#o`$f0O2S5[!tY$^!sH&GO1O!#IR%^!s?0I!s?,!yf,f!y\7LfN!y\2J!y\4!s8$O3S5\!y_J!~_05K!uZ&K!$@A%5!#l\$li2m5Htriv!s5$mf1!u90HO1O1S5^Q5B!u=,b!x<3:f!%%s$5_O!$5'$!sK%TQ1UQ5R!%;Q%Q1WQ5]f0O!#lC$!#j`$!%=v$m!tB&5^g00b0S5`O!#j#4!vG$KfM!vG2I!vG4I!|}AQ!tt$5\!s{$!#QL'!t+$MfO!t+2K!t+4!s8$O3!#P`4!sh$OfQ!sh2M!sh4M!sh/!#Ot3!u':3t!x;+@!{[,UfO!x;%!$G6%5a!#5<&b!xL'n3Hl!$G9$n!#7v8!u-$QfS!u-2O!u-4O!vv'!#72,!#?9,1Q1m!#FW2:12;Q5W!u1+B!u1,WfQ!tx%!$Ga%5cfA!#76'l!u#&0!ty6TfV!ty2R!ty4R!ty&!#6J-!#7s$gQ1hf2!%=W$!$Ig6Q1if2Q!%=M$!sM$kO2S5dO2!$wu$5d!$Z2;!{y1DfC!{y%e!{y&>Q1h!$f$$!#9U1gf0!sA&!t[84Q1jf!$_+%5f!tV%3Q5f!tVJFfE!tV%gO!#{/$Df0Q2S!$|g&5hg02MOS5i!tO$6!vK35h!v#&!tj83Q1j!sI$!sq$j!tk%2Q5j!tkJEfD!tk%k!vCDQ2Sf5!t7&lf0!t]85!t]$l!sL&m!t]%4Q5m!t]JGfF!t]%n!vJ-5hQ!v;;2Sf4!t;&oQ5h!x,<Q5o!sM&p!x-+p!tb;5gO3!w@$lQ5oO2Q1^Q!#9f+!tB$6!ss&qQ5l!%H=&^!sH08!sH&rQ2Sf7!s3&s!%Hi0!#:&&!u$49Q1jQ2Sf!%;:&!sc$t!u/%8Q5tO2S5u!vF%v!vqDKfJ!sQ%w!~b+L!~b,af[!~b%xO!~b%x!#~^&y!#4m&o2Hc!s2$o!#:8+gQ5sQ5qO2S5z!#:7/!uB48!wD$r!u;&{!u;%7Q5{!$JR8JfI!t|%|!#B<>!sS&9g02O8S5}!vN&:!vN/~!{&&>Q!sF+;!sF-60O1S61f:Q26g02OUS62!$RO%63O1S64g02P6S65!s<'!$MH$!$Rb71>Q!sq$65f0f1O2S67Q4PQ!so%8!s^9n!#9W&!$N[/!#C[;5vQ5w!#DM+Q5ufJ!#DN>!vA&;Q6!u}4<!u}/9O1S6:f<Q64Q!uYC!sM$7Q!uHj!yB5:Q5~O2S6;!{k%5~!y:9LfK!y:$6<!$Tm,6;fL!zE&!sr$;Q60O2fM!#5,+if<Q69O!$Pf,!s9$!v2%!$r3$S6!s-%O2S6>fNO!#Fc5ef_!sF%?!|?%6?!#>?$!%YR&p3l!$,W%p!t[09!t[06!ui%IQ1JQ1if>!tT&>!tT&@!tT&Q!t4-0O2O2i2q3l!$-l%q!vW'I!}L&2l!}A,!%\-$3!$LQ%6A!s;&!#G2+^Q1g!sJ$2S6B!s^$S6C!%^D%6C!sU&3f2!sj'g02PW!{q%!$XM%!#3z$12!s-%!xD%F!s+$GS6D!yJ'ApB1!s>$1!s>$Ef0Q6@Q6=f6!wt+!s6$O3g02Q7ffQ1DfbfdO2!%Y=,!#3b$Dfefgf2!#?;%fef3f2f1faf0O!$8z$W!s+$;!s+$:!s+$R!#@4/`O1O3S6F!#@7/!s;&Gf?f>f=O8!xa&?Q1wQ6Fg02RkS6HffQ6!#LL$6I!wY&I!$`n$g02TTfgfa!s1$VEg02WmS6JfgQ1`faO1!s>$YVS6K!sL%!s6$[!uR/>Q6JfiQ1`fc!#=}$wQ6KfifcO2!#?a$3|O2S6LO2O3i2r1q!uR$r!yV,B!yV&B!~8/MO2!zu,!ss$O2S6N!u4&NQ1ifAQ6MO2O2O2!#Cn%!t['kQ1`fe!t[-kfeO2Q!tQ%Q1`ffO1g02[W!#EV&e!yk'_f0O1Q!#J]-cQ1DfkfmO!#Da+f!#D\-f!#FR%!~C1HfG!~C%O!}<+IQ1w!si,2O3Q6Hfp!sn,2!$<q$S6P!uZ&PfH!|T$!}>&!sc-3!sc%q!sc,!$>&&!ue%qf!vf$jf6!wB&Q!#Wy+Q1ifK!w7&K!w7/R!w7/rfl!t[%!#[+%6SQ1ifJQ6R!w7%i2s2Hq!{}$s!s+$!%eg$!#[>$m!wU&!vt,!v7'e!$v3%!w%6nfp!w%-!sW,!%go$6T!w9-Q6T!w:$!#>R0w!sc63f2O4S6U!vN%s!sh-U!w4'V!uW&V!#>x$!w45!st,4f3O4S6W!st%t!st-W!wE0tfn!wE%9!$Aq%O3Q!$_U$ufoO2S6X!$_U46XO2S6YO2Q3{Q6Y!$BR'!wW'vfp!t~%ZQ1>Q2SfP!sI$!$Mc$QeS6[fQQ3|Q1[!tb$!s]'xfr!s]%\!uQ'f1Q6\O3S6]eQ6]!sV&2SfR!yA&^!sO/^O3S6_eQ6_g00OCS6`!sN&!u2%fRO2Q4?!u?&2SfT!sk&a!%kz0Q47Q4;Q4>Q4AQ6`fV!sM&b!sm&VO2S6c!sp0X!sI&d!sp1S6eQ6[fW!sD$g00RFS6f!wz&3|!$G0$6gO1S6h!u<&X!x:$jQ3|Q6d!%HG$!t&'iO!#8n,02ES6j!sB$Q1[Q3gQ3iO2S6kQ4:eS6l!|N+2HQ6i!wn&i!wn+Ug00UKS6mf!x&%S6neQ6nQ6[!s7+oQ!tc+Z!tc,2SfZ!sG&p!tm%!s5'q!tm,S6rQ6j!s@$Q6lO3S6s!t\-q!t\&q!t\&S6tQ1UQ6mf[!sq&ueS6vQ6uQ!$\x%!$\h&!$[r&Q!$[f+Y`S6w!$OkT53Q4sQ4u!$TP&6S6xQ5AQ5!$G4$X!$My$!$Mp$Q6gQ1Q!uP'yf!%ng$dQ6heS6zi2t2H4!s9$ti2u2H!$HB$ui2v2H!#[A$v!$H<,6!#[S&21!$H#%fi2w!$H|$!sl%wi2x!s6%5!s6$xi2y6heq_p!$H'$yi2z5heq_!s}%z!#?j'Q!wl0Q!xZ'2[!s2+O3S6{Q!}2:yfs!wT%|!|a+2Q6|O3S6}eQ6}!}2,S!wm&~!sO/~O3S70eQ70Q6`!sI&!|>&SO2S71!|>0U!si%72!}0=g00P4S73!|L&S74!su&WO2S75!su-!zr'!}2276Q6`!|L'77!sd&XO2S78!sd,6p!s]39Q6oQ6rQ6sQ6tQ!zG%6[!z['7:!{~,\!w80\!sG&;!w;%!s5'<!{~-7=Q6j!s@$!{~%7!$on'HQ7<O2S7?Q3{Q7<!|%'7@!|%&]!st&AeS7BQ7AQ6z!z2%!z+%!y~G!yt%!yj'{!yz%!sN%{!yp%!yg+6{Q6j!x3$!y<3zft!tg%C!xk+3Q7CO3S7DeQ7D!sV&6a!sE-6aO3S7EeQ7EQ73!#6t%!wU&T!#79/[!#6j%!y+26`!yG&!s[&UO2S7F!yg0!y;'G!#7q=73!#53&7H!sp&YO2S7I!tP0!xV'J!y-3KQ6`!#5D&7L!sg&ZO2S7M!sg,7;!s]3NQ7:Q7=Q7>Q7@Q!x'&[!x?&!yb,^!yb0^!u}&Q2[!s2&S7O!y_,Q6j!s=$Q!#8707OO2S7P!yY$O!sh'!yV%_!sk&QeQ7Q!#6VB!$bUBQ!$ac/7R!#68;4:!#6+&S7SQ4:eS7T!s6$!zuG!zo0!ze%i2|!zu%!sH%|i2}!s6%8!s6$}!s+$!{,,!v7+2[!#4c&7U!#9t$7U!|q+V!{R;{fu!sH%W!{3+4Q7WO3S7XeQ7X!sV&72!sE/2O3S7YeQ7YQ73!zu'!zk0!#>N&!{K3bQ6e!zn3!z,%Q!yx%7?!{|3[!{|/[O2S7Z!{|0!#3<&[!t:3!#4M&!z>,]!z>,7[!z7%!sd'\!z71]!z76\!vt&\!z41!zy']eQ7]Q6!{2,^!tG,_!{_0!zf'!%bS%!s5'`!#6C-aQ6j!s@$!#6C%b!tW-`!tW&`!xM+c!tZ&!s8%S7deS7eQ7dQ!zIa!z?%!z587Vg00bPS7f!#5a$!yk$!ub$U!ub+f0!uW%!zE'!#eX'2f4fF!#xq'T!sW,4O2S7gQ2[!#6?%!#M:$!zp1}fw!uk%h!zQ+6Q7hO3S7ieQ7i!zp'G!sE/GO3S7jeQ7jQ74Q76Q77Q79!zH3\!z%/\O2S7k!zR$P!zR3]!sO/]O2S7l!#5u,_!zH27^Q7aQ7bQ7cQ!w]%6[!wq+m!y<,a!y<0a!sG&n!vc%!s5'o!y</pQ6j!s@$!y<&q!y<-o!y<&o!y<+r!y<&b!sq&seS7tQ7s!$iF5!s%5!$|w2!#N@$!%Fr03RO1S7uO1S7vO1S7wO1S7xO1O2!s\07x!s7,!$}f'N!s+$QQ4ZO3S7y!s='H!sF1O!s+$PQ!&<^3!s%~!s%f9!&=j$!s$OS7z!sKE!s$CS7{!wD%WO3g00\QS7|!%+'%:S7}Q!$ww$!sK%S7~!%%~$80O!%%H-4LO2S81!xo97wO2S82!x34!sC%vO2S8!sj$!sE$!tJ$Q7~!%'C&QO2S84!sE+4R!s/'Z!s/'TQ!t[85!t[&!s/,1!s/4!sJ8!%'{@Q!%'v,!%'N/8O2S86f4!%'N+f2!sG0:O2S87f6!sG,O4f1!sp69O2S88f5!sp-3!sG0;O2f7!%+^,89O4O4!#@C+!$|HnQ!$|C'2>Q4|!xs$8:!#A%&8!$zVA8:!#AY/!$|;E!s=96x!s_,!%%tE?O2S8<Q4sg00ZDS8=!{6%M>S8>Q!#RT%{O3Q8:O!ti+8!%$$xQ!%#{-!v^'?!v^+@!%&~:=O6S8A!vO~!vO&yQ4sQ!v?$Q!v:,!%,D'5!t~%BO3Q8?!vJOf!vJ\!%0d&S8C!t4D!suE!#Hl+8D!v0J!s^$8B!s^+EO8!ug~Q8<!t8+F!t4C!u:Q!%'1+8G!u:H!%++A4s!v5,!|;~!|;%6O2S8H!u7+I!#3nAH!#3nR!st@!{u$4}!}o,!&;%'O2S8JO3S8K!|F-H!|I&4rQ5!#8}$!vC~y!yK$K!t1'!u?AK!yx0!v5b!xq%!yl+!zIJrQ4s!%3++O8S8L!%2Q&!s$/!#SA:pB012[!s+$\!s+$]!s+$^!s+$_i2~4__x!%&`$~i304__x7pB0130i314__x8!s4$1i324__x9!s4$2i335__x10!s5$3i34!s5$1!s5$!%1A$`!#FpG!#Gq&!#=t$MQ3{f:!#Oa&6y!#I&%8Q1wQ7gf!#^@,Q1IQ45f=!sM/7!#LR+<O2f=!sT/!t2$7O2S8N!#Jc'f>O2S8O!#Je/4!#aF+!#?-$!#K]0!t7&f>!#Qk$8OQ3{f>!u#'!sD$Q1wf<!$jf$wf?Q1jf8!#J%$8!#t<,f<Q1wf=!tP%R!#LT$8R!$?&$!t3&;f<O3S8SQ8S!tQ/!s+\!%39B~pB113!sP$31!s+$2!s+$3!s+$4!sJ$`f0Q3{Q2[fe!uJ&!#_j%2[fd!s8&UQ8TQ2S!sH&fEfdQ6Hp+01MfKO2fLfeQ2S!sT&fDfQf2f3f5f6f7f;f=fFfGfHfVOG!z}$d!v'&PfCO3!#b]$!#Smq!t/&Bf5O3Q7fQ!$Lb/!x1%!u5%@!#~w$Q1wf8!#|A'!#yP&YQ8QO2!%ch$Jf9Q1ifX!s9$!#Z<%12s!#~<&!s~'>Q6Hf~!$Rj$Q1wf7Q!#zM&!#T9/!tI%yO2O2S8V!y4+8Q8VO3S8WeQ8W!#jp+!#bu%8X!sO/XO3S8YeQ8YQ7HQ7KQ7LQ7N!#TF2^!#Su-^O2S8!#[I-!#SR&!#e#4_!s^/_O2S8[!#TU,n!#TU2mQ7pQ7qQ7rQ7tQ7sQ6[!#S2%!#TR+c!#TR/c!|m'2[!s2&S8!#\81c!#\848\O2S8]Q3{Q8!#\;1!zh'^eQ8^!#4B5!#NC2TQ4JO3S8_!#M0%`!sH4!#NQ'TO3Q4!w6$a!sS&b!#M#+S8c!#Lv:`f2Q4c!#L>-!#Kc$f3!#Ky%6O2S8d!#KmG!#=0D8JQ8<O3S8e!#<s+4{!#F>&7Q53O3S8f!#<v~!%F|%8e!#<vHe!#FY/!t`/!tIV50!tO&8fO3!#Co/!u%B{Q56!sd'yQ!v?-O7!#<q\!#<i$Q!#;a5!#30&!%DO$8gQ1wf2!&8J$3!#`F'I!$:H%w!%Dj%8h!#9D%h!&m'$!#4R+!sa$!%El$S8iO2!%Eg'Q1if5Q8iO!&mK3!#9,Ff0!#5w%OfMO2fNfffGfFfgf?fJO!#jm$d!tS,fQ1jfE!tS&jO2fF!tS%FQ1ifeQ8jO!%Cq,!#89q!w0$sfCf0f9O!sd%7i352D2pB2135i362B!s2%6i372B1!s2$7!sD'82D!s8%8i392!#|4$39i3:1!tk$3:!u],O!$30%O!$30,8kO2Q6!$^1%6ZQ1ifNQ8k!ug&i3;2H!ua$3;!sn,N!sn&N!sn/lO2Q6Y!sn&YQ1ifMQ8l!vW+0!#9c&!$>o$!&nu$mi3<2t!s>$3<i3=1c!s1$=!$=r$i3>1l!$VB'1!$n4$D13>fNfDf6f1O4!th$>!t+-r!%GP,0!$p}$2!$D8%p!we,i!s+$o!s8%fN!%H|,N!%I05!s0-!s@$!$]<$o!{q$^Q5z!$5U/bQ5|O!$^54w!$^5-y!$^57o!$zC%1!$mP$!%R_$!tw-E!s+$l!s+'!s^+ni3?3hi!#Fd$?i3@3lo!s3%@!%JUNcQ1DfNfPO!$YD0L!$YD3L!$[?&!%J~,bQ3n!ul53t!ul/b!ul8n!$Hb&1!$pd&!up/n!s+$4!sV-m!vD47!sR&m!vD%fD!x1-D!%NG@!s@%!t+-!$@\$p!vVO!$m+,:O!$m+8<f>!vt2:!vt4:O!$ogO!wB-=Q1Cf;!%2L=@fBf1O3S8m!%2L=CfEf3O3S8n!%2Lm!t@=8n!%2Lm8m!%2LD!tYA!%2Lk!t5AN!t5~!t5-!%2Lk8m!%2LD8m!%2LD!t}A!%2L~fAfC!%2L~!%2L`!v6A!%2LY@fB!%Mp~!%Mp6!u>At!#3U~!#3U+u!#3Un!%2IK8m!%2ID8m!%2Ip!u~@!%2Ir!t;A!%2In8m!%2IG8m!%2Iq5P!%2>aP!%2>~!%2>_!$z|$1=f>!#A'$!$\u$!'7y,F!&>>$!'7y,fBfD!'7o'!#O0%!&>H,G!'=+%8o!#O8%of!#N_8!s+%1!s+$RQ1!&ib$!tQ7G!tS%!tQ+8n!tI:H!tI'p!tI&p!tIK@!tI:H!tK%!tI+5O!tI:I!tI'q!tI&q!tIJ!#C'/0!#C'=EfG!#C'$r!#C'=HfJ!#C'$s!#C'n!t@<8s!#C'nr!#C'E!tY@!#C'l!t5@N!t5~!t5-!#C'lr!#C'Er!#C'E!t}@!#C'~fFfH!#C'~!#C'a!v6@!#C'YEfG!#C'~!#C'7!u>@t!#3U~!#3U+u!#3Un!#C'Lr!#C'Er!#C'q!u~?!#C's!t;@!#C'or!#C'Hr!%NNtFfHf0O3S8t!#C6`8t!#C6~!#C6`!%=/8G!&f`$S8u!#?e%u!#}'$pB1127f?!xe$!#?O$rQ!%IC@!w$$>!s+$^Q3g!s5&3gf2!&U0AQ5B!s%$`n!vT'!&Ss%Q1vf2g02]9S8vO2!sH%!sA%20000f2g00gGS8w!sM$^^S8x!&eg3!wQ$!%&w3!%5Y4q!'S5$!s,$O4O2Q!%K--!s>&!%K3@!uw<3!uw_3Q!ur93Q8wf3Q!uh`2!uh%2!uh'!%LS,!s>&!%LX+Q1qf3O1fCO!%,B'qf4!%;I+!s6$5O1!%Ld4g00e<S8yQ1:f6!z+%z!z+&z!%Lj5!ss+4!t<35!t<&!#mD$qf6O1Q!sq-0O2S8{O!%M,&!$U\$2[f5!#q5%|!sc+f0!s^%!sT+D!sT/!#n4$}!t9,2[!${h&8~!%=i$!sh$~!u1%!se$!$#C17!#}x$!$0K,Q2[!$x6%S90O2S91!$#?0[!$/]%!#~T+9!#~T/!$xr&Q90!#~J09!#~J-91Q3{Q90!#~?0!$3$$S92eQ92Q1>!$be4_Q1>f1O2S93!#|^+!#{+[4r!$<6&94Q94O7!#xx@!w]-!x2$95Q95!#41%[!'?0$!$k^$S96!#j~%d!w`,;!sA&7Q97O2S98Q98!#vO&!#v=A!sk&8|Q8}!y\&}Q8!vX$e!#5y%!zt%5O2O2g01NHS99f5!%BB$!zN$g02`D!s8%!#m5N!uf&A!t40!#70$9:!tY%9:f@!tX&!sR01LfHg02alS9;!&s6&S9<!s[&<!s[&!tI%!z[%!#mj$<!#sN,V!#p`/CQ1S!#3%$S9=Q1U!#5P'QQ!'g7'!%M#%g02cQS9>fI!#Q\$S9!%6y%9?!%M+$!#q@'!uY39>fH!uX'@!sZ&@!uX@e2S9A!uX,B!s[&B!uX5G!uX%sQ1=!#Rw,!#Ri5GfIf1O3S9C!#Ri=JfLf3O3S9D!#Rim!t@=9D!#Rim9C!#RiD!tYA!#Rik!t5AN!t5~!t5-!#Rik9C!#RiD9C!#RiD!t}A!#Ri~fHfJ!#Ri~!#Ri`!v6A!#RiYGfI!#Ri~01Q5e!%6r'Lf2O2S9EO1S9!&Qa%Q!%6u'9EO2S9G!$it$9G!#=5%S9H!sc&M!sc%IO1S9J!sc4IO2S9K!sc&K!sc+LQ1s!#5C/!x^1KfMf5O3S9M!#5C=NfPf7O3S9!%vu3!$#d$vQ1x!#?~$!'nt&Q1{Q3|!'no=!sT%i!s_'O!'1vK!'LL09O!#5kk!uw<!ul;}Q!'mu'!'ml:!u\%wQ20!u\aP!u\~!s1%Q24f7O!'L|,2!#Dz$Q!'lq5S9Q!t55B!w<u!#9]m!t5@N!t5~!t5-!#9]l!x3C!'g<M!t9dX!xy~!xy-!#;;q4!s7-DfLfNf6O3S9R!~H8!'f%,Q2[!$Ct&9S!&m%,9T!'dK+9T!s9%UO!'ew+9UO2S9VQ2Sf0!s3&W!#N:$gQ9VQ!s3'!#3J02[!s`&Q2[!s]&!#3H$!td'!'ew$3|Q9SO2S9X!tR-XO1S9YO2S9ZO2Q1vQ9YQ!'eoB9Z!sF%!'eo'!s7%!#4dB1!'B:99[Q!#?%~!#?%Y!y|@!#?%YKfMf4!#?%~Q!%Ti0!#M{%fWS9\f1Q1LfPf6O2S9]!s2%5O2S9^O3O2S9_!#M$%_!%To$!#`A%5!#>Q&!u<-JfLf4O3S9`!#>I=MfO!|9%aQ!#<jc5n!$[d&Q2[Q1w!#O@+O!u9%bO2S9c!s=/4O2S9dO2S9eO2!#<M%!#Un&I!#Yl'!ua'012DS9f!xc$!%{e,9Rf0O3S9g!uP'!$#a&NfPf8!%zj$S9h!vA2f1!v5>RfTf;O3S9i!v5e6<!xZ+M!v73Tf:O2S9jO2S9k!s=/9O2S9lO2S9m!v7&S9n!xi&nfL!#D:$!+?B$7i3A3He!$bm$A!%|58DfPfRf:O3S9pQ1pO3S9q!sB'!u{-1!u{0SfUf<O3S9r!u{Q!%]D0NfMO!xU$s!u}+O!u}3Vf<O2S9tO2S9u!s=/;O2S9vO2S9w!u}+!%qE%9xfN!{h,!us&!%}%1!u:%=O3S9yQ3JO3S9z!|86TfV!sK%{!#G6;w!+3[%9|!zd&!#DM2f5!#_1$}Q9|!#7|,!#G^$9}!#7N6Q9}!#G^'!s~&!#E$Y!wc8!wO3QfPO4S9~O2S:0O3Q1DfUfWf>O3S:1!|_01DfVfXf?O3S:2!|L$:!&+}1DfXfZfA!|j&:4!|jD!vg-9!vg$:5!vg;:!vg$:6Q:5!vg4:6!vg8:6!vg+!s~&!vg~fVfU!{8$:7!{8+W!{83^fDO2S:8O2S:9!s=/CO2S::O2S:;!{8':!#`V%:<fV!~7$:=!~7'B3He!$mx$B!~7;Zf\fCO3S:>!~7%:?!~79!wH-:!wH%@!wH;;!wH%AQ:@!wH5A!wH9A!uB&B!s4$@!wKa!w61XfW!w6%C!w6+Y!w63`fFO2S:!w;$E!s=/EO2S:!sB$G!w6+H!w6&HfX!#3H1B!#3H4]f_fFO3S:I!#3H$:J!sB'!vp'!ur&!vg6<f!x=$KQ:A!vg5K!vg9!#UA$Q:B!v\F!vH3[fZ!vH%LO3fPfIf=f<fZf;O5S:M!vY&=!v<,cfIO2S:NO2S:O!v2&Of<!zB%P!sg$4f3f[f2O5S:Q!sg&!+OM,dfI!sS%!$wD%:R!+OM$S:S!z%&>!'b>$!v=$!&+Z-!sC$?f5!sC&!&+V1!sD$Af7O2S:T!sG-!w>,!&+K5wfCf9O2S:UQ1wfBf!}2$V!v-%W!wA1UO2S:X!wD7U!#3O+!%go%:Y!wOVbfa!tG%Z!zq+c!zq3jfPO2S:[O2S:\!s=/OO2S:]O2S:^!zq+!#C}%:_fb!zq,i3C2C!#>6$C!&,W+!v[$@f6!sb+`!&,]=:VQ:T!ty%a!u;3af`!s@%b!&,GECf9!s0&:fD!&%hD!sL%!&%gi2Q:WQ:Z!#}P,:Vfa!&+1EEf!#R]$>f<fF!u'F!sL$!u'l!{#5Df:O2S:cQ:U!z3%!wW1cfb!wW%d!#}I,:cfc!#}E+wfEf;O2S:efdO3S:f!#|7&wfFf<O2S:g!s5$!sa%gfeO3S:h!za&1!za3nfTO2S:iO2S:j!s=/SO2S:kO2S:l!y}+m!za&mffO2S:n!#}x1!tY+!tP&IQ1JQ1wf!%,8$:oQ!sg-!&Ko-!#Jo$!td/m!tM%pO2S:q!s=/RO2S:rO2S:sO2S:t!t6,:o!#}Y+1wfGf=O2S:uO!#}b8!wV&!s%-!$zj2Z!${4$:v!$z_$:w!${V6XO3S:x!sH&y!${%,:zO3S:{!${+<8dO4S:|f1Q4!s0$}!%G]v!'@y%yO4S:~!#}P$;0!%7~GJ!#~$&;1O7S;2!${A|!%>\+;3!$ynF!'Dk+;4O7S;5!${J_!$~3%rQ57O3S;6!us$!$~G&4yO3S;7!${[G;7!%;V/!${P$S;!${S_S;9Q!zg5!~#&f3O2S;:Q1Jf3f5O2S;;O2S;<Q;<!}0,2!sL%=Q8g!}0%!$|+$6f7O2S;>O!${-US;?f0f?!#W{&Q1LfpfUO2S;@O2S;!#~',pfVO2S;BO2S;Cf@fJf;f<!${Q&!$'<-Q2[Q:tQ3|O2g019fS;D!s6%!}i/!'Eh;!}M6!%Z,'XO3S;E!%T:&;F!sS4RQ!'Y@+;G!%S{-S;H!}t3bf!$/y&!vt$IO4S;J!}nZ58!%N0:6O6S;KO7S;L!%F\}rO4S;M!|W&NQ4nO7S;O!t?[xQ;0O7S;P!sg[zQ;3O7S;Q!sgBg02g?S;R!sB6!uk5g02gcS;S!}Y-!%Hk,g00ZgS;T!sq5;SO5S;UO6!#3a_!w/%;6!#4]'V!#3HA6!%JZ1!%Eka`!s+$!'fC$b!s+$!'O<=!#z8%f1O2S;Wf4O2S;XQ1IQ;Wf6O2S;Y!'O'$!#3k$ZQ1If:!s3&!#Ig,;!%CI$!#Ec%!#{4&8hO2S;\Q3{Q8h!#PD$!#3|2!s+5!#46<!'NR:fJQ;C!#>@$@Q;AO2S;]Q3{Q;C!tc%3{Q;!#Qy%;^f?fIQ;AQ;CfRfSf;f<f8O=!#4I4O3O6fe!$7[,e!$}vJ3!&D5$^Q:`!%'5/!#Kk-V!#P-4:YQ1iQ!#M%%!#K]7Q:bO3Q:X!#N+0!sw%c!#M~3!s>%g!&SBHQ:u!v?&_!s4$g!s4&!#JC$;a!tZ5!#F=1ffe!sQ%!+#T+g!#C|$:nO2S;c!#LD&D2C!#XC$D!#LD+!ty%eO2S;d!#L>=;`!tj$e!v@-!tS1efd!tS%e!#LCD!sY&Gf!$ez%f>fH!#JDE!sL$!#JDRS;fQ5}Q3|O1S;g!uD'gQ:o!&PME!sN&!#K`c!+|Z&;aQ;b!#Me,;`fe!#MeD!uu&I!$Og%>f@fJ!vMF!sL$!vMUhQ!vE/1wfJf@O2S;i!vNI;i!vNn!|:6!%t[$S;jQ;_!zF7gff!zF%k!#O2,;jfg!#O2+iQ1wfIf?O2S;l!su$fhO3S;m!&S}'Q;!&={$S;n!s7$!sk%nfi!|o+!#O93rfXO2S;oO2S;p!s=/WO2S;qO2S;r!#O9&;s!#DF$;sfjO!$N02!tU+!tJ&!#E+$!u&$LfBO2S;!#C;$S;uQ!so-!#OA5i!to0qfWO2O2S;v!s:/!#dG$;wO2S;!$3b&!tC';u!#OC,!tO$KfAO2S;!$3]$!#OKK!#NP,!#N0D!#LdD!#KCa!%G%$;6Q53!%Gg$!s7&!%JX%;z!#K@Hz!sa,8K!%a0$!%Gu}!#K$/iQ;=!wq&iQ8!#8}&{!xy&{!sG$>!wi-!#K1Pf0fCfM!y:,tfYO2S;!t2$}!s=/ZO2S;~O2S<0fDfNf?f@!#K-:!yq&g02hCQ;x!#K$M;G!s/'F!#U?,<!s'$2!#U?8!%Q3%2Q4`!%QJ,;I!%wD-S<3O4S<!%v5Z;KQ5:O7S<5!#HIZn!#TTD!&8l-<6O7S<!%R&w8JQ!'r$/<8Q4xO7S<9!#Lww}!$W:0<:Q4z!%TSD!#KBIQ!#K='53!#Up/Q!#Jwc!sw%!#Jw'!#JtF!#Wy$53!~|5!#K#~!#K#/f4Q3{!%Sy%S<;O2S<<!'s7$!s3%=!#:m%5f3O2S<!&$W$<?Q1IQ<>f:O2!#DU/;>!#K,03|Q8h!#I[$8hQ1wQ3|!#3}:!#K2fQ<0!''O$JQ;}fCO2S<@!#L\%<0O2S<A!s4&;}O2S<BfDfNQ;}Q<0fVfWf?f@!#K592O6fi!#K%,i!#K5KD!v>&;d!%OD1;eO3S<C!$Zw+!$Zk$!#D+$S<D!$Zn%;c!$ZB+!s}/n0!%OJ83D!sR$E!sR-C!sR44!sR&!yq%Ei3E4IHe!s:%Ei3F4IHe!%UV$F!sn-B!s2$?!s+$>!%LHNDfWfYf@O3S<EQ1bO3S<F!v#,!#B}1Uf!#o|$<GO3S<H!v>3:7!v>%I!v>&:=!v>8B!#D`&!%Ot63B!sV$4!sV-A!s2$!s+%!%RLO!$7/$7O!%Q}$S<!#zB'bQ5wO3S<K!u836<!u8%L!u8&9o!u88A!u8@A!u8%!#<\%9\g02j3S<MQ9bQ9dO3O2g02j_!s5&2!zk'!tk'!$<Y'!$9X;9aQ!$L[c!$9M1iQ9cQ!$8}+!$8]-!$8P'!$8;M9i!tpe!$803iQ9kQ!$7`+<!&mp%<N!$7`%<O!#S1$p!$7Y6!$7@B9r!u$P!$6v3iQ9uQ!$6N+<!&m%%<P!$6N=!$654!$6&:{f0f5O2S<Q!#Ml4f5f0O2S<RQ1i!+ny%<S!}]%T!sf'v!s?'U!#v^4Q<!&gG&wQ<!&P1$O!$2Fn:0O3Q!$5b'!$5J'!$55K{f0f:O2S<V!ur6!$1'$<WQ1if9!uY%X!ur%Y!ur,!s?&Z!ur7W!ur,X!urv!$4{2iQ:9Q!$4S+<[!y=&[!#O2%<\!y@-!$4L2!$43@{f0f;O2S<]!vF6;!vF%^!vR%!v,$_!vF%`!vF,!s?&a!vF7^!vF,_!vF`!$3v3iQ:EQ!$3N+<b!v1&b!$3N=!$352{f1f<O2S<c!ur6<!uM%d!u~%!w+$!#_Y$<f!ur,!s?&g!ur7d!ur,e!urKQ:LO3Q:MQ:PQ:QQ:SQ1{f4f?O2S<h!#bf1f5f@O2S<i!#bg2f7fBO2S<j!'7+GC!#D-$kQ1ifBf9O2S<l!u^%m!u^,!s?&n!u^7k!u^,l!u^M!$1C2iQ:\Q!$0s+<!%Jb%<o!$0s-p!$0m1{f6fAO2S<p!'7D@Bf7O2S<qQ1ifA!uf%r!tt$:bO3S<s!$0`DQ5}f:O!'3j+f;O1!$0jF!sQ-!$-jk<m!$0o%S<t!ui$>Q<lfaO3S<u!$0uD!u@8F!u@M!$1+~ifD!z#%v!zX%:!yc&!$0s$S<w!ue'vfcO3S<x!s6&1ifEf:O2fdO3S<y!'5a+F!#52$z!s5$!sQ'Ff=O2S<{feO3S<|!#`l/iQ:jQ!$0W+<!%#}%<}ffO2S<~!#`G1!tM-<O2S=0!tP$=1!tP&<{!sE$!#Za%fH!tG$=2Q!s}-!#`R7:qQ:sO2S=3!sf,=2!#`$-fGf>O2S=4O!$0EP!&+:5Z!#}T$=5!#}3$=6!#}3/=7!#`WM!#W2\!&%a'Q5;O7S=8!#aH~!#aH'!$,e&=9!#`h+!$,e&=:!#UMG=:!sa-}Q8JO3S=;!#aNkS=<!x:61IQ<>!$,g$!%&{$==!#ab-!$,d%=!zX$!&&k$=!%+U%=?Q1i!$,m%=@!#abVS=Af0f@!#w|'?!$,E@=!$fQ$Q;D!s1%!#a>G!#`u,!$'~D!$'DD!#_'\xQ5?!&He~!#^S+=B!#^Sx!$72%yO4S=C!#^V+S=D!$&Re=9!u5+E!|5B9!$&R~!$&R@;XQ<=!+R9%Jf3f4O2S=FO!+Q_+!|;$G!#^9/!|1%!$&>11i!&3z%=H!#^@$=!+k'$!#^8x;CfIO2Q;]!#]x&CO2Q;^fJf?!$&/~!$&/,<p!$&/5v!#Ax%=I!#D;6q!#D;+r!#D;<!$&8$<n!#FP0v!#>0$f0O3S=J!#FP,v!#<M$!$Q-F!#;a$<!$RF'wQ<{!#=a$=!'Md$=L!t\5!$%{/<}O2Q<~O2S=M!#EL,!$%u,vfDf;O2S=N!#EL>wQ<z!tS+=!%$3,!$%dNQ5}f>!#C3-?O1!$%nF!sQ-!#C3RQ3!%H5$>!s/$ifHf?O2S=O!tCF3|Q=O!#~Im=L!$%q0=K!$%qN!vZ8J!vZMJ!vZeJ!vZ%P!vZJP!$%}}wQ=!#FR%=Q!s4$4!zP-!$%n-=Q!$%n-!|_$I!#EB$!#[7$fhO!%O8'wQ=!'E5'!sX0JfAO2S=!'+i%=T!$%|3iQ;pQ;rO2S=!':0%=!'H/%=V!$%W5!t\1@!$]@&!tY,=T!sG$!#A7$!sM$LfA!#I<&=WQ!t+-!$R/8iQ;vQ;wO2S=X!uI,!#HH$W!$Qg-Q1ifKfB!t&&!#HMK!#GnO!#F}~!#HC$=Q!#='%!$%G%!s7&:!$%G$=Y!#FzHY!sa-;!$%G~!va%!#Fc-wQ=>!#6]+?!xW&!&EC%=Z!s<$@!wi-1!$%GRDfM!#sO%C!$$w@!yF&g02lKQ=X!#F_G!$Ky,!$#wD!$#XD!$J-D!#}p\z!$$DD!$UB-=[!#FCv}Q59!$X:,=\!#FC%]!{l_g02n<Q1>Q53O2!#FM/!#FJF!'L1+!#FJ~!#FJ2<<Q;YQ<?Q!$ID,!#F&4;gQ!#Ey,2H!#EyyfNQ<0O2Q<@Q3{Q<!#@r$Q<B!|J-!#|s~Q1^Q=N!#Ey$<CQ!#|O'=M!#|O~!#|O$!s2$!s+%!#|?`<FQ<HQ!#{C'<\!#{C~!#{C=<JQ<KQ!#za'<O!#zahn_S=^!#za/oK!#zaW>Q!%@g$6O1Q!%Fbc!#ze1jQ9c!,mt'Q9e!%<|%S=_!#zxe!u/';!u/g!#z|3jQ9k!u1-m!u1+`!#A3'!+1$%=a!#{7%=b!#LE,!#{7M!u?'<!u?R!#{;3jQ9u!u&-w!u&+c!u&+!,Or%=d!#{NJ!tk'=!%M>/!%jV$!#G23jf3Q28O2Q2:!#QU4000!uR8!#z0$24!#Jr$;!#8k$1[!s1'f0O2S=!'i@$!sC&24f?!+<E$S=f!tt'!sE0A!sE'g!uA2f!,uR07!-3%$=h!uF;8!uF%=h!uFO!#y\2jQ:9!w^,:;!w^+i!w^+j!w^&j!#yo%=k!wa%i3G2Hs!wg$Gf1!u_5BO!#TZ$>f0O2O3S=l!ug'!u\15Q27f1O2S=mO2S=n!uf==mO2Q=n!uf:!sW0fWf!%#a$=oO3fLfEf9f8fVf7O5S=p!uy&!%27,_fEO2S=qO2S=r!ug&rf8!ug%sg0317f`fE!'mK%=t!sh$@Q!#3S$:G!vU$!&@u$IQ!,/A&2eO2S=!'R4$=v!sX0!tF+afFO2S=wO2S=x!sl%4O3S=y!#\p'!#]Q$zQ3{f4!wd+{!u8&[!x3&!sv+bfHO2S=!x#$}!xG,!sF-GO2S=~O2S>0!su'>1!x['>2!ur%>2fZO!'v:%!u&4c!'t&%!t|$6O3S>!um$8NQ3{f7!s{+4!&y`%8!wX$!t}$_!t}3ffLO2S>5O2S>6!{6%!tV%7!tV&7f^O!#N,+!yJ%>!yJ&8O2S>!sY'!#\E1Q1jf?!sN&9O2S>9!#PN&!%-h3jfA!sO&;O2S>:O2S>;!sR-!#\k?jfC!sc&<O2S><O2Q1jfBQ>!s5$!,YB$>!,w{4!#{R4jQ:\!sp&=O2S>?!v%+!%q/%>@!#{\$S>A!#5q,!%,N0jf@!sj&!u<$!#Qg&S>C!#]L>!t~$:O2Q>;!#{g'!#{dE2H!sg&!t@%>O2S>DQ2HQ26g032kS>E!+2~%>FO1S>GQ4PQ!s1%H!#Xe?!sl%>HQ>G!#Xe_!#yh&>>!%,s0>=!%,sH!uX3?O2S>I!tj$GQ!u:CI!u:q!wz5DQ>!t_$J!zC%>?!#{~/!ua'J!%,s-jfEQ>D!#{y$!#Zm&jfFQ>IO!#Zl-jfF!uh&@O2S>KO2S>Lfe!#Zl1jQ:j!sM&AO2S>MO2S>N!z-&!%:+%>OffO!#Zv9!t[$I!t[0>L!s@$!#UC$jfHQ>MO2Q!ss-!#Ze-46!tp$!s-'O2S>PQ!,Y#&!ta%QQ!,YB%!tt$BO2S>RO2S>!'32/S>T!,XP%4=Q27!+ty$!,Xw$!t8$WS>U!,Xq/!st%CO2S>V!#My,!sP$W!&,&1Q;!#@x$S>X!sd&;wO2Q49!sr'!#6U,sfXO2S>YO2S>Z!s\&[O2S>\!t}1]Q6[Q;r!sH&^Q!'{&'2e!,\r$1S>_!xn'!'yC&2eQ2SQ!s~&O2Q>[!'Z\,>`Q6j!sC%Q6k!vS'eO2eS>aO3S>bQ1IQ>\Q3{Q>[!#8/'!'`z%Q;}!tZ&deS>eQ>d!'ihg2!#UO&>f!'ih<8!'xn'48eS>g!s3$!&+o5S>!s;%!&+r%S>!&wY$!&|4%Q>PQ>TQ>UQ!x/2>XQ>]Q>^Q>`Q>bQ>cQ!uV$!#TO%!u\3!&0U-!#YfO;N!%#U:3O6!#YQ,;N!#VlG`S>j!#VB&!#?'&0O2S>kf1O2Q;W!#UU3`S>lf0Q3{fI!#=l$IfAO!'|I$d!sg&HO2S>m!&0pGS>n!v|/O4!yh&!#3P$o!#NC%>N!~K0IQ>RO!$-m-!~^$!+2p%!#>=%!~I%!~9$p!~I,!~6$q!t2'V!#XD0S>r!~<0D!~<5s!~<6DO2S>t!~<3u!~<4!}<'v!~<'r!~<2!|&+wO2S>x!ti1yQ6[!}J'S>zQ!}m+;}!}m0!sk&O2Q>w!}m/{Q6j!sC%Q!}^%|!}^$x!}^$!#My'>}!}^&!#3p'u!#Cc$S>~!tI%?0eS?1Q?!$[b7!s%$!$2^1!'^~'!'`S%1I<S?!+36$1Ie!sZ$4g01JF!sb$OQ1!,Ye,Q14!s9'HO2O4S?3O3O2S?4Q4WO!'`2284Q4R!s:6IO3S?5!tW2Q4R!s@&6!'`6/!u5984Q4H!t%+!ss9HO3O3S?7!sq-!$5>+!%3H7!s1%cf3!%>C$?8O!$gcDf!#cMS!'Vw&!#5{'?!#fjC!%/r64jO5S?:!sa+8DO8O8S?;!#g_C!s=9>f!s_C!'V}-!#8SE!$h<'?<!th%=!t/C?<!#ikY8F!$iF$?>!#jTZ!wvE!#jQ+??Q4zO7S?@!t<Z!%B-<!$1i%S?A!'>Aa!'Vn+7O3S?BQ56!s:'{!s:&C!#j[G?C!sa-y!sa$!#jf,S?D!#jka!#sE%!#;C$!s+$a!#4x<<Q4@!#6?%?EQ48!#Qn$!#So&?F!#7I-!s?&3O2S?G!#<;+8O2S?!'RY$?IQ1IQ?!,x<$?!&1|%f5f7O2S?KQ1Jf!#Q^$?LO!'?L'j!$<:%?MQ1jf8!s2%!$\Q%?NQ1jf9!,^=$!#l/E!#=^0!'Qm?!#lA&!'QU$!#8['wf\O2O2S?!+-B$S?PQ3{fJ!#8h%QfJQ?OfP!sV/]!sV%R!#;r%JO2S?SfQf5f8f9fBfYfGO>!#>{&!ui'P!sT&IO2S?TO2!#U]/vf\O2S?UO2S?VQ?TO2S?W!v/&WQ1jfO!s;$O2!&IZI!#?e-Q>OQ;DQ>NQ3|Q>pQ>rQ>sQ!#=b1>vQ>yQ>zQ>{Q>|Q>}Q!#;V,!,dT6!#9G7!#:E4ZO3!s'$O3!sJ-IO3S?X!#::?!'uh'13!s%~!s%~!s%'!-wi1!s%~!s%hB!'zd@!s$yS?Y!sKE!s$~!s$%2S?Z!z<&?4!#A0'[!{H4T!'|42!zi'!u<$2!sP-W!si%\!#B@&X!s^0!t<+!'}9%uO2!|%$!'};4!|],T!sx%]!si38!#Dj&S?^O!'|>-!#C9B_Q1>f2O2S?_!#CC+`f3Q4cO4S?`!#CCD!#Ab[!#C8D!#Bw,58!#A5$a!sZD!#AW~!%PW$?b!sgZ??!#B@%c!#A&ZNQ<6O7S?d!sgC!%PyC!$,fT?C!$KT/Q!%PQi?B!#AyHB!$Lz1S?e!#Al+!#Ate!$,g0!#;>:?E!#S3%=z!#A^/!#A}-5O2S?f!sE0?FQ?IQ?!&LS+f6O2S?gQ3{!&e;%O2S?hQ1If>!#Aj$9O2S?iO2!#iS/:!s=%j!#l_$!$M~1jf9f:O2S?k!$/'$?!$h2$!#AzK!#B4T!$/I/!$/C$QQ?RO2Q?PQ!#Ap+?SQ?Rf5f7!#AU'ZfGf?OA!#AY/2HQ?W!u0&!+EH&!#@zSO3O6i3H2HppB213H!$O2a>C!%-+1:bO3S?l!%&l3!$h$$?m!$+w%>A!$+w7!$0/48!$0/0!#d=/efJ!y,%n!#Ea%of1O6i3I3Hsr!sv$Ii3J3Hsv!s3$J!'Y`6!#q$$!t'$Rp!$1-2G!s2$B!%'M'!#zX+@O1Q1!%=Y%3S?p!$0|/=k!uS8G!$/L1D!$/L/!'q_$!$0|o=b!$0|g33LS?q!$0|-348!%+__!&OMc!$0x,1!&v[$vg035dS?r!u+$bO2Q!s1&!/,Q$!#\J%Q2H!#vd1!%,3e!uDd!$15/!uF'!u6'j!uA,l!uA@S?!%NA%?s!$1I$pB!%,W^!uLO!$1B/!u73t!u7,v!u7Bt!u7&t!%,~f!-{C$4!/9n$?uQ!/C0,<UQ!/Be'<QQ2JQ!/A~A?vQ!/A~F!vP8!%,Jb!u>%9!u>&w!u>0Z!u>-V!u>Gx!u>_!$28-!xT2:8!xT+::!xTBy!xT&y!$2L$!xT-!%,:O!v6%:!v6$!v30a!v3-]!v3Gz!v3I!%+[/!uv3D!uv,F!uvB!%R}%?{!%,&L!ub%;!ub&W!ub,g!ub-c!ubG|!ub4!%+K4!t<%>!z0&}Q?uO!$/c0!sG%?!sG&~Q1vf5!s3$!$/c2!sO%A!sO%@0Q1vf7!s3&1!$/c8!uA%n!uM,1{f8fCO2!uSE!uP6!$/i-!wx3[!wx,]!wxA@!$4a%@2!&6Y0K2C0!w~$K!$01'!ug%@!uZ&3Q1vf6!v8&S@4!$01/!uT$=I!x/-j!uZF:bO3g036LS@5Q1vfB!t9&6Q1vf8!s3&7!,+Q$!,4I&@6!tG,^Q@7!s4$!#bK%!$jB'!yr%!sN-?w!#Gf,fd!v^31LfkfQO2S@!~Y,!s:$PO2S@9!vpB!'$[%@:!,0$$!$8S%!$k[$!tX41vf<!s;-!#>6$:j!t]$!tk$h!tk+f0!tY,ofTO2S@;!tYB!&H%%@<fgO!#y?+!t3&l!t37!#EX+ofUO2S@=O2S@>f0!t6@!${q%@?!t60!u=&!sw$@;O2S@!$-z$v!$bo%!$o11JfA!$9W4fLfC!|\8!|S/CfNO2S@A!yzF!$@v1mf!%6x$@!x|,n!w7,6f5O2S@C!up>D!up&Dfm!#5G1!$9R-!$d,$S@E!|4/2G!t\3lfk!t\%F!$99?!t\&!$5D:S@GQ2GQ@B!$7[,!sY&fl!$7`?!t#DH!u'6nfmO4O2!$65,!t;'n!ua&!s8,oO3S@I!$4^%!vs'1>!sL2pO3S@!#mc&1!wU,!#R_$@K!wU>LO2S@M!wX$LfqO2S@NO!$6>0!tM8!#Q:$!s7&@L!xB&L!$60-S@OQ1vf9f8O2S@P!z{0@Kf0O3S@Q!zx0<f;!zx'!t-0!uF$f1!u<>!&Jn%@R!sJ'O2S@SO2i3L1C!ys$LS@T!yv/;f:O2S@U!yv$S@V!+r}4`!#7N$!+r}+;Q@WO3S@XeS@YQ@X!sY3|fbO2S@ZO2S@[!s\+=Q@[O3S@\eS@]Q@\!$,l$Q2CO2S@^!$,m'!s7$!$5a&DO!$,k0@_!$,k-Q2!$9&4@`!$,l0!sh/!sF$a!#n~/!$6/C!%4]V4Q56Q54!#zQ&@bQ@b!'=,<!xR2!w~-cQ@cO2!$6h&!s+$!#Wh%S@!s5%!+y#&3M5heq_!s5$3Mi3N!s5$y!s5$NpB013L!z/'UQ5`O3S@eQ!x&%!wR%@^Q@_Q@`Q!v>1!$dC61!%lD?4Q4`O4S@f!%lG-2!%lG,@g!#gBD!#bB6=\g036!#bG7O5S@h!#b3-!$#em{Q!&C?-Q;K!%3h\nQ<:!$kvvrQ59Q4{O4S@i!#e9i!{%%!$k<'S@!$/|H!{Y,kO7S@lO!$kpf!#d~5!#4j&!%<%$@m!#_T%IQ1Jf2f4O2S@nf5O2Q1If7Q1Jf4!'Aw$!s`,3f4!#d81!#6Q'O2S@o!#3E&!}C,!,5W1!#cyK!#cs%S@q!#cp$\f!&6M%BfQO2fBfCfRf[f7fMfNf?O:!~K5!~H/!~?%!~6/!#aR%0!#aR&!#bu$3L!sV$Efp!#cC,p!#cOS@E!&6d6fBfM!#KA8Q@FO3Q@AQ!%R\1DfO!&6B4fF!ux$!#C#5!t#5S@r!#>|2qfp!#A%$!#Y]+r!#<p$!#=P%!#B,&!&5c-fE!#HX$t!#B,/!/?>2fpfo!t&%u!#B,@H!#A#<vQ2JQ@s!#B$-Hfp!#A{@!su6S@w!sx'x!tw6rfq!tw%y!#A|-HfrO3S@z!s6,sO3S@{!#@N&H!|T'!sB$!']A+!#Ah,>f=O2S@|!#?R=}O2S@~Q1JQ@}!,2b%A0!#Ah0!t@2!|x%HQ@!%Mi%@!%Mi/SA1Q1vf=f<O2SA!#I[0@|f0O3SA!#IX0@f?!%9y%A4!t+-RO2SA5!#A>&!&~,'3LSA6!#A1-?f>O2SA!#O`$SA8!+X'7d!uO%9!#@V'?QA9O3SA:eSA;QA:!s\6A!$T+$SA<!s\+AQA<O3SA=eSA>QA=!#<`d!#|h$`O4f4Q<3!#<CD!$}V-!#y4PKQ<8!%H#~!$=4+A?!#{q$A@!#;mm!&ZC%!#;\G@kQ@jO7SAA!#:Z~Q@m!#9r&f5!#:>$1O2SAB!#V}$=Ff7!#:K+{!#:K1@pQ@o!#:'aAC!#:'$Gf!&j>$fVfFO2fFfGf`fUf7fQfR!#:'V!u&&A7!#E;$ADQ!|1%!{Y@!#HSw!$C~%!#@P'AEQAE!#HSD!%'G$SAFQAF!#HI9AG!uzA!#=#At!#<s,t!%&aS@t!#=#-2KQ!#:@0@G!s:$!#9l$@J!s?-x!s?$!#8t$@zQ!#8Z8!#SL%tO3Q!#7p1!sG1sO3!#Ri1A1Q!#7X'!#7K$!#78$A5Q@S!#6}+Hf1QA8!y'~!}w$!#N'A@p!#Mn<AI!xK/SAJ!xN5Q!{<~4jQAEQ@k!u7AAFQ@p!u7;K!u71Lp!z_~!z_/!%1g_9O!%1g32!,EN$<!#h\&kO2SAMg037SSANQ:k!#<0=!#6j%!$Ch';E!$:/1SAO!#<B2!#Qv%1Q?_O!,6+[!$b'84O6SAPQ;3!%[yy9Q!/64$52Q12!$B&$3SAQ!$6/8!#63?rQ59Q!s`+SAR!#;HO!+|C-If2Q1J!-#a%ASO2SAT!#BX+2!#kY$A!#\d$Q3{!s8&!#:g?`SAV!#:U$CQ>ZO2fBQ>Zf>f5O!,a9$!#:F;O2O6!y]'iO2SAWQANQ:i!yXE!y=4!#BS$!#Ws'AX!y@ZAPQ5>O7SAY!y$t57!x30!xm1ARO8SAZ!xCOQ!w<'!&JR,sfYO2SA[O2SA\O2SA]fLQA\f?f6!wSGi3O2Cb!~j$Oi3P2Ca!s2$P!$3Q@3K!#3J,K!#;W&4!#;W1!$|30!#;W$!$y|/!#:c&!$z%/!#;f$!$wi/2H!$wi,2H!$v,,!#;z6eO3SA^!#M^3QAWQAM!#oh>A!',x%A_!$wY;!t2'd!#<e31!#Mk,!so-!-K6/!#x%'p!#x%+r!#X\$^!s%$!sg'!u&$!0'6%!ty9`!t0&`!#Xg+O2SAaf0QAJQA!#9P1!x^$E!$;QYK!%C[;!#;#$!%C[o!yS+<GO3SAb!yV4!&@D$Ac!wW2UO3SAd!y\3=of1O6SAe!yR,WO3SA!$x}'HfXO3SAg!ye>YO3SAh!ye5!x-%=|!x9+=~!#wo@Ai!wz&i!$n:$!yu>!tc$j!yx?!sr,!yx81LfafGO2SAk!tn,w!z%-!y@%IQAK!y@1SA!+o5$EfY!y7-Y!yCL!%H@~!%H@'!y;+5wO3SAm!y;3!&DG%An!vu2KO3SAo!y;3!#Zf1MfLO4O2SAp!yR%q!yB,MO3SAr!s6,NO3SAs!yR>OO3SAt!yR;1LfX!#XF$u!$$0-Xf=O2SA!$9BAAw!xp&wfP!ydB!tu$x!yd?!sr,!yd;W!tc%y!tw/W!#[e$z!ym'!yQ+O!yE-O!yQL!$C=S9;SA{!$C=/9g!$C=`!'jUb!$C=5!&Hy'!x8;!$C$g!u/c!$C$8!&I8&!zC=|!yO&|!$Bpg!u<N!$Bp8!&IL&!u#=!#cu%A}!$B``?v!$AU~!$AU%?x!$@Jb!&F=&!v-=!/NY%A~!$@:Z?z!$?2M!&Dj&!t^<B!%-{$QB0!$>zF?|!&C?5!$SC+KO2SB1O2SB!%=1$!s@'f!s@%3O2SB4!th%f@!#`v$!#i^,=I!#p4&=!$@:/!$3}1:fEO2SB5!$3}TdfcO4O2SB6!vI+eQ!$3R,d!uw2!$3R+<n!$3I1:d!#H82GQB6!#H85c!sN0HQ2GQ;ef1O6QA^!sQ2fO3SB7!$1]BgO3SB8Q1IQ!$1$'hO2SB9!#:01!sp4@OQ!$0O'!$0B$@Tf1Q!$-t';rO!$-c+;rO3SB:eSB;QB!#lU&A!-;z+=QA\O3SB<eSB=QB<Q!$&s$!#[t1@eQ!sf%!sJ%!#lYQ@g!$j=-!&oG-B>O4SB?!$&%V!#VO@yQ59!#kY+Q!$&8]5<!$%fa=B!$%f{57O4SB@!#S%5!$$EhQ!#~-&Q!-zT$Jf@fFO2f@fAfGfPf5fBfCf=!#k%:!#`@Og!#@|,gf!#}zR<n!#}z79fD!#}z9!~V$B5Q!#}z1;!uV$!#}z2=fHO2SBA!#}},!#}a4hfg!#4C$!$AB+i!#}a$!~1&!#}a7<fGO2SB!%S%$SBD!#4H&JQ;k!#3x/vQ2JQB!$?{/H!#3J$E!#He0!#|M3ifh!tg%F!#Uo0iO3SBG!s6,jO3SBH!#|M8k!uJ%!#{p'!-MZ$BI!#4X0!sc-!#jj56!#jV$!$;n1vf[O2SBJO2SBK!#4E'?QBKO3SBLeSBMQBL!s\&?R!sH+AQ?RO3SBNeSBOQBN!#yv[4!#yv&!$7P'!#^[,!#z0~K!#cN@!&K,%!'Qz&!#3KD!#yfD!&Ay,!#xjhQ!#w&&EfT!#3#$KfDO2fDfEfUfJf5fFfG!#3#JQADQ!x[%!x?%!#tR$!#3KOk!#3?,kf!#tFRBC!#_m1!}92GQ2K!}9'B8!#Rk2!|m&BGQ!|S9!#>5%kO3Q!|F2!sG1jO!#tFE!#t2%!vM0I!vqFK!vq~!vq0!#pX_6O!#pX;!s>$!#^piAbQAcQAdQAeQAfQ!#]b1!#]P6=}Q>!$Ty?B!&ov%BP!#]@5!#]-?!s`-!#VH1!#6%$AkO2SBQQ=x!#V11!#\\~!#\\aAmQAnQAoQAqQArQ!#[71!#Z}6!ub&uO!-[g&!#ZkBB!$OS%BR!#Zk5!#ZY?!s`-!w79yO2SB!#M,&AzO2SBTO!#ZM~!#ZM;;SSBU!#ZM/<?!#ZM`!+Dmb!#ZM+g03=lSBV!#ZL'!#Z3f!tmc!#Z3/BV!#Z,&SB!%C^%BW!&$%%BX!#Yoa!txN!#Yo/BV!#Yi&SB!,[o%BY!$u2a!%kl02HQ2O!1-6$0O2O1SBZO!0}c9!u:8!$tK]!tW:9!tW'[!tWR!#Z@-BV!#Z:&SB\!vW&\!%~[%B]!#Y|T!t{;:!t{'^!t{<!#ZH/BV!#ZB&SB!#ts%B_!$q}G!tO:!+/n$B`O1SBa!%pk$!#ZP2!$Hc<!#6O$!+x`,!0Qx/?!s-&5!0QwBBb!sP&6!0QvBBc!sP,!0Qu@B!0mo$<!%t+2f?f5f?!sB/0000Q3pQ3qQ!0RR:Q5`!+zf92HQ!0`Q&g03>JQ1wQ2P!++d$SBe!#8a&O!/7#$!s4+!#\u1!#7O%0!&Qc1SBf!w~<>f4!yO%g!w{$!#NK1^f!0bU$Bh!0SB,Bgf]O3SBi!#E&/!t/8BeO1SBj!t%7_f!zi$SBkf3!#ON-_O!#~?,`O3SBl!#Ev6!u3$!+-w$BmO1SBnfaO3SBo!#=<'BV!&{9&SB!,EM%Bp!$uN'!#FN3!sw$!+0V$BqO1!tI%r!tI&B!'UN,2HQ!sv-!#<{,g03>kQB!%gc,i!/Bt%Bs!s:/N!s:%tQ42!u8'u!0RV+B!0S;,Bm!0SW-f8fB!sA/B!-v9%BvQ2P!+2/%BwQ1>!&M97!w^&!s%%!&t[%b!&t[58a!'re&Bx!%J,=@gf1Q@f!$6vE!0GOP!$KAB9!-5T+!$^NA!-:~$!-<{'By!0G9<!#R;B!-6#%!0J>N!'sI^!$8?C!-B4-Bz!%cAD;N!$4i$B{!$M7eB!%Ft<!{'+2f3!zh'f1f3O3SB|!{,$f4!s<+2O3SB}O2O2Q!'pc&@n!{R%5EQ=FO2SB~!$MCX!s+$!%E=%HQ:jO2SC0Q3{Q:!%G6%1Jf=fGO2f=fGf3Q:jf4fQf:!#UP/!-mg&3Q2z3pB213Q!s8$uSC1QBuQBvQ!||PBxQ!-'65!%SS,!'X]$`O4O4SC2!|fq;KQ!{g?!#Zy@<!$UH/!|9H!$Uu'C3!|<~!|<K!~d,C4!t[-!{u~!{u,f4Q!{b&Q1Jf3f2O2SC5Q!{`21Jf2!,/l$Q!{[g>!'02%{Q:!'8B$Q3{!+7p$!{X'lf4fPf9!{X7!{R16O5fa!#P;,a!#PGB!&TgxB!/[w+!#Uo~!#Uo7!%Ji-BXf!%Jig@ZSC7!#S'/AF!&Tgc!+occ!&Tg-SQ9cQ=_!&TLl!tld!&TL0SQ9kQ=`O2SC8!#Bm$C8!#S-%C9!#L3,!&T1Y!t|O!&T10SQ9uQ=cO2SC!%8+%C:!&SnW!#Gx1S!&S]'!'ZN$C;!tp8!&SO7=eQ!&S&'!&Rl7!t:4!&RQ%2S!&R|%!tA%<!tA:!&RJ/SQ:9Q=iO2SC=!uw&=!#RR%C>!uz-!&R%%!&Qc+!tS6=m!tS'=mO2SC!/o\$C@Q=oO3Q=pQ=sQ=tQ!&OZ$=yQ!&Nm-SQ=}Q>1O2SC!#x_$QCA!&N&'>3Q!&MM9SQ!&M6%SC!,;Z%CB!&M1/!#R#=!yi+!s%%Bf?Q2I!s1%Q>!#M5/f@O4SCCg03C2SCDf1Q>:O2SC!15i-BQ!s?$!#6^$O2SC!se%Bf0!sp,5}f1!${K$4SCG!s>/Q1wf!#P:,SCHO1SCIQ1wQ>Df1O2O4SCJQCJn0112N!#Qc+9!s'$!{P3r12Ni3R2b'!#kJ'!sV+113R!u\,CC!u:1E!u++!to/CIQ1i!tX-KQCK!tXM!t01F!#Pf+1Q5}!vM$4!s]7SCL!u401!t2%3Ri3S2a!uP%R!sB+3S!s'$!1&G4r!#St=!{,6?Q>!|Z&>!s0$SCMO4O2QBhf6!#RZ'CMf]!&MA@!ys4A!ys-:!ys0BO4SCN!yU%><O2SCO!vP4!wZ:wQ>I!wZ'PQCP!wZM!y-A:QC!w|2O!tR<i!tR-QQCQ!y-N!xO;!xIz@Q>9O2SCR!xV&!s3$S!xL%kf7!xL,R!#X$-SfAQ>BO2f`!#v=+S!&Uq%SC!'&J$@!s<,!x/$UfaO3SCV!#X/'2SQ:\!&QP$C!#gP%CW!#X/<!tB$!t-$X!tE-C!&SL$!#X$$S!&RH&CYQCWO2SCZ!s|&!&Ot4<!&C#2!#@k$@!uw$!&L#$SC\!#Y#%C[!&C21:s!sH&]O2SC^!#Fj-SC_Q6!%iS,l!/r~%C`!sY&a!&CC+:s!&CC/!s|&O2QC]!&CC,CbQ6j!sC%!&CC$CcQ1IQC^Q3{QC]!&CC&Cd!&CC%:l!t8&eeSCfQCeQ!&L\<p!#G_,!v00C\QC_QCaQCbQCcQCdQ!sq&jQ!&Iw&C!&Iw$Cf;!&Iw'>q!%o/G!&I^+<O2g03CXSCgQ!wt'Q2S!&WL%SCh!sF$D3SCifD!yF%f!x1'=O2SCjQ48!-an$!sv$I!yS,!vZ%k!&IJ/@!%B\3Cl!%B\/>K!sg-!sF$m!y?3!v}+n!sZ&:l!&I@2A!sH&oO2SCp!t_1qQ6[Q@@!sH&r!&I@,A!&I@0A!x{+!//e-CsQ6j!sC%!x{&t!x{$p!x{$o!x{+u!&Sx&!&VT%CveSCwQCv!$nk,!$s51!$h%[5>QAP!#QO,5>!$flNSCx!$l4-QASf!%ZF$f1!#P|$y!#PS9`SCzf0Q1JQA\fLO2QA\fMfC!-Mr$2dQ1JfLQ;p!%v[V5QCiQ:\!zE$f0QCjQCkQClQ!x|2CnQCqQCrQCsQCtQCuQ!w%d!$ke,!veS{!$m\,TQ!vU?|f0Q!$j_&!vN/Q;pfK!vNX!-R/%H!#SrNQ!%x6$pB013I!s+$!%x$`!%wd1C>f!%wd~!%wdKC9!#SyhDXSC}!#Sy/ED!#Syd!,CKb5nO3!#Seh!tXc!$Zz0!vV+1QGSC~Q9jQ9lO3O2SD!$T&%D0!#Su%D1!#Sue!u4N!$Zr0!tw&QC~Q9tQ9v!tr%!%hx%D2!'$p\AUQC!2<s7!tu5!#SzX!t4$@1Q!#S\$!t4G!$Z[/!uo-:8Q::!uo%3!uo&3!#Sx%D4!#Sx>!tQ+@!tQ5!#ShD!tQ/=|Q=~!tQ%5!tQ&5!#Ss1?}Q!$KG-?~!$KA0@0!&xSD!#@h$<O2QC!,2w$D6Q!&x?@!vE0[Q:]!tr%!&{;%D7!&x8%D8!vE-!$Y8+@3!$Y8-!t[2CTQCXO!&wmF!#Nx3C!#Nx,D!#Nx/DO4SD9!#Nx%IO2SD:!#NxMR!#ML%D;QD;!#NxjDQD9!tR0D:!tR<i!tR-<QD<!#Nx~!#NxND6!%#9&CV!#SjOE!wp-I!wp0FO4SD=!wp&KO2SD>!wpNV!vD'?QD?!wpkIQD=!wp1>Q!wp>!tR+@QD@!#Sj~!#Sj]CYQC!'65$!%'q/CY!%'q-S!&|\42S!&|\3!s9%!wp$A!&|R/!#3&/iQ:k!#3&$!#a4%DB!%'m<S!&|H4D!wE%!#SX&!&|H$SDCQ!sv-!'X242SQ:!248&C!%|u$!sl+DCf!&qb'2SfG!sx&D!#bq,!#cN$@!sZ/!sy$j!#cO$DE!tI&EQ!s]0!&}o&!%5l-!&wV1!sA0!&ss2>oQCg!t=0!ti%!-vC$QDF!t=$QCifH!sC%f0!&[^/!%B#:73!&r+'DGQ<B!#P+/BK!s@&HO2SD!1?</SDJQ6[Q!&p{&DK!#P++BK!#P+/!sk&O2QDH!#P+,DLQ6j!sC%!#P+$DMQ1IQDIQ3{QDH!#P+&DN!#P+%?O!t8&OeSDPQDOQCxQ!#Ml&!#Wi'yf_O2SDQO2SDRfRO2QDRfSfI!#N$-R!sU,xf^O2SDSO2SDTO2SDU!#JoS!s+$}i3T!/g+$9pB213T!#NU%j!yY$!wQJDGQDJQDKQDLQDMQDNQ!u^&{QC|!#yd$SQDRO2fRQDR!uJ0QDTfQ!#L|U!u3%!u%'!#M0&QC]f9O6!}c1pQ:r!#IC%G0!s5%!u@<!'#H<!#}O/!%>?3!$l?$!$^b&!#U9Y8C!%DY:5!'#^/!$_<S5>O7SDV!$^%+Z!$$aU!%Wc:!#4s$Hf!{Z$W!$1K$If5QCyO2SDX!#A[%2E!%CZ'3!%CZ6!$$O<!&jE+1JfPQ?V!$$C$B!,Hg$SDYQBKfOQ?VfXfFf>!/'E'!&js-u!0Ir%DZ!tJ$!&O/W!&N{a@3!$_1$?lQ!&NW'D8f!&NWWp!#T|yD4!#T|~!#T|LD1!#T|\!sV%!#M`,!$URE!,odb!$UR/HcSD[!$URo!tmc!#Tc/D[!$UR'D!$P<%D\!#TS&]!#TSX!$UR'!txN!#TO/D[!$UR'D^!tc&^!$URpP!,aH$Q!$UJ8>!$UJ~!$UJ$P!+M<$Q!$UB8>!$UBHD[!$UB'D!$SZ%D_!#Tt&`!vJ-!$UBXB`Q!$U48!%0V4D[!$U4'D!']5%Da!$U4VP!,Z5$Q!$U%C!$Pp4BeQ!$Pb%!$PK%!$P>-!#Nv3!$UF-A!s-&7!-O<B!sM%8!$UCA!sM,!$U@?n!xK'!s<&!$U=%Af7fA!sB/0!-OhM2P!,V[$SDbQ!$Rd%!$RM/Db!#yK,Bq!#w},Bm!s+$!$R++D[!$R+'D!0jG%Dc!#x{5!$Qi8P!,S5$Q!sa-!#L1-!#Iz$BwQD[QBsQBtO2SD!'aZ%DdQBnO2g03I@fCf9QDdg01T:SDefCQBsQDd!#m%0!#Gf5lfR!{l%ffEO2QDffFf8!#E?&p!#=t,g03Ia!tQ%!#D%0!#vs'QDf!$@_$DffO!#vu&!si/SDg!sa;C!/PA$QC`fN!sa9hO4O5QDef9QBt!uP>C`f;!so%<f7!u?:KN!u?&DgQ!t#%O5g03M;QBm!s@&C1QC6O5O4!$B@~!$B@JD`f!$B@~!$B@KD]!#mEhNiSDi!#mE/OU!#mEB1!2Mu&!#:Y'MQ!-'R~!-'R\!#Aj?!-'RV9D!-'J^!$Dh-8w!#B@&SDjQ9fg03Q@!s9'g01VRSDk!#Ue%Dj!1o?%!s4$9!#4M%2H!sR$O2!w}$Q!-V&&9]O2SDl!s4'^O2SDmg03SSSD!$#r&D!$Lf%D!,8T%3O3Q!sC,m!sC&m!sC%2O3O4Q1JQ8wQDl!sE%Dl!tC$Sn!#4m+Q!1p0%Do!s:/!-_P$Dp!t,-!00L%D!,:o$f4!tJ0p!sC&p!tg+!tJ,o!sE%!s'$1!1jN&!zS+DfOfQf9O3!zJ~!zJS!,{I-!38N&!ya+p!tw~!twQ!#nP$!tg%!t{-:!v|0RfTf<O3SDq!u-~!u-W!#FC3!~`-Dq!~`;:1!~`Zi!~``!$lN1OfNO!1<0-PQ8wQBSQBTO2SD!'rV%Dr!0nu'127i3U3H18pB113U!#GJ%!w{-;!ty-y!#7=~!#7=R!wq+!1?-4PfO!#u=$s!#sg+B!xD-Bf0f0!1<T;!#E#%f2O2Q:0f!%AC&Bf2Q9~!tD&Bf3!t=,RfQO4!#7/%!tT-SfRO4SDt!vp3@!{m0XfZfB!#3k~!#3kSp!yT+UQ8!,Fv,\!2G=$!s7/A!#8}$SD!-vf%DufT!s7%v!yf%i3V3r1!/y3$V!u|0?!u|0WfYfAO3SDw!v#~!v#S!yk$DtO2SDxO3!/9S5!u7-Yf[fC!x5=SDy!u7~!u7:<G!x8'Q2H!w},]!+dM%Dz!#;b%!+T@$O2Q!#>_'8wQ!-230!xU&{!sM$!#>x':9!#>x'!sA%!s5%8wQ=r!sd,_!-&Q$O2Q!+#_&8wQ!-/&0!/>'$D|O2QD!$f5+ZQ8wQBQ!sO,a!$f'$O2SD!%a`%D}fYO2O2i3W3Hl2!z3$Wi3X3Hl!-#]$Xi3Y3Hnn!s3$Yi3Z2R!sL%Z!#5G%!#r\$!xF$Dy!#VY,!vQ0^Q!-nT,D~!vV&~!vV7!up0Q9;!2bA&SE0!v[1=rO2SE1!s4&!sD%!v=9Q9;!19V$!sG$:E!sL+!v:0Q9;!2jY'E2O2Q!s'$1Df^f`fHO!3Y2$!-;G,_fafI!1A@6DfafcfK!1@q;!#;F0^Q1!-Q#096!$XL,E!3F0'^QE!u:$SE4O!-Pu+E4O2SE5Q2Sf0!s3&6!u}%gQE5Q!s3'!#U71[!s`&!-O[$E4!+_7&!tZ'!-Pu+6O2SE7!tR-7O1SE8O2SE!zz$vQE8!#u%&!t42!-Pu+E!&sU$!-Pu+!s7%!tB%!$/m-!-PuG!#548Bk!#6t'`!#6t/gfMO2SE:O2SE;!s=-Q9;f:!y''SE!&sM%E<!1,y%E=!{F%!#c?7!xW+cfe!1,o$!1DB;!xM42[f!,S:$SE>!xW/?!w'-?!s9%@!xW/@O2SEA!xW&!s3$B!xW+AQ!s3'!xW7@!xW+@!xW<E>O2SEC!tR-CO1SEDO2SEE!xW&D!xWEE!xW3E!xW_:!+dp+b!}e$!%,g-Q9;f<!x-,!#~:%EF!1+T$!x'00!w}3ffhfPO!1GF5!wo2!+Ub$SEG!wo/H!vC-H!s9%I!wo+2QEIO2SEJ!w|&!s3$K!wo+JQ!s3'!wo4!s`%!vf&I!wo=GO2SEL!tR-LO1SE!{J$N!wo&M!wo=2!t9&N!wo'!x$'N!woJQB6O3fYfRf3f2fcf1O5!wi&3QDf!wK%Df!#;6$Q2[f!+X|$SE!'r-$^Q1w!&1o+O2!%Ie$!w<-!&s:+O!3L0$!vv&!$iQ%EPQ2Sf5!s3&Q!vv+PQ!s3'!'-e0!s}%CH!$kW$1{QC?!st%=mO2SE!2z1%gQC?Q!s3%!$=r0!tg/4!tg/5Q27f3O2SES!tq+9QESO2SETQ2Sf8!s3&U!tq+TQ!s3%!$>lE[f:!t1&4O2SEV!vh%9QEVO2SE!-Fi$EX!y35f5O2SEY!y2-YO1SEZO2SE[!y2&Z!y2=:!tH%E[!y2'9!tE&[!y2G001!&e'$!x|%mQ8wQ<0!}g,tQ9;fG!}g,!#s0%E\!%c-$!}g,!1Fi,!wF/3!wF4!sm$]!wF+8QE]O2SE^Q2Sf7!s3&_!wF+^Q!s3%SE!-@|>!ug%S!w8%!x3%!uo%!#M70kfj!wL%a!$AxQ:!$=-+!u;%6O2SEb!tO-Hf;O4SEc!$pS%!sK$7O2SEdO2SEe!$=BMB!$;n%EfQEfn0!$=BgEbQEc!tR0Ee!tR<i!tR-gQEg!tRM!$=BR!#Uz1!s+$N!#QU3!$=B&EXQ@F!#QN'>QEWfk!$o&Q<!x6,Ed!x+0=O4SEh!$B>%8O2SEi!wzN:!vN'jQEj!wzkdQEh!wz1iQ!wz>!tR+kQEk!wz~!wzP!}^5;!|'&5O2SElO2SEm!#4o%!3s]&@B!$BY,EmfmO!$BY'[f<QEbO2f!0+4&!s:$=QEdO!$BY-[f=!x3&nfo!#52'1Q8wQDT!#52+xQ9;fK!#52+!,DU%Eo!1;=$!$Ba6!tO$d!tO0E!#uR-[!$qM%Q!ss-!#uS-@5!#5q+9!#5q,>!#;z%CMQ2S!u4+!1<l$EqQ1gQCMQEpO2SErf5!uI&@Q1^QEq!'<c-Er!s4$O!'>e,!t>+:!t>/9!t>&SQ!$xw$9O2SE!3Nz$!su-1gQCSQEs!&zj1[f@Q>BO2!vo$!$?2,yQ9;fL!vo,!'P$%Et!v7&B!s?%f0!ti3<!#C0-u!+K;$1{QCXQ!$uL$:!s_%!ti3UQ!$so$<!sC,@5!sy&!#Ht,!$n\$Ev!sy$hQ!$u=$!1h@$Ew!'BS0Ev!vl0w!vl4!t'%?!t'/!'A-2{Q!$u2$D!$|t$C!s0$!v`4!$IA$!#Lb/~!&0+$!s7-Q9;fQ!vn,!-j@%ExQ2[fD!sg$!vn0!tk%!3B%,Q>K!tk4DDQ!$Kb$M!td,6DQ6Ef0Q1wfD!wQ/yQ>V!3c`$!}C%yQ>V!sU-2SfK!~,&EO2SEzO2SE!uu$JQ!s3%|f8!sd,{QE|O3g03U\SE}Q1wfG!#E&0J!$RH$2SE~!$JL%G!0N\&^Q1wf!'%g,O1SF0O!%I,&GQF0O3SF1eSF2QF!+_r$>!1@3$!sH%IQ6qO3SF3eSF4QF3Q6`!+#c%SF5!tH&OO2SF6!#W@%?!1KK%2HQ2SfQ!u]&KO2SF!36{&!$J$+F8!sv&SO2SF9Q!sl+F7O2SF:!so5LO2SF;!so5!${00!u{%MO2SF=!+@g+N!'9w+!sr$!u-$>!sp3?!$vJ/P!$vJ3F@!+@n5PO2SFAO!$vT0FBQ73!0}u&FC!tT&aO2SFDQ4?Q8]!tH1EQ6[fUQFAO2SFF!+KN+FA!+KN%!wZ&V!$M;&!tI$QO2SFGQ2SfVQFGO!#KO%!s2'O3SFH!t/'IQ6j!s@&SFJ!v&&FGO!2gq+Q2[fW!t#&RO2SF!x#$L!vW%FLQFK!wA,SFMg00S<SFNfW!s@$SFO!sN$K!3&m%I!t1$!ss$!xO$PQ2[fXQF!vL$Q!y>%FQ!+vZ/SFRg00ScSFS!sP+T!u~'P!1JR$FU!s7&2Sf!#Iu%f!zO$VO2SFW!sK$!st'Xg00TISFYfYQ!sF%Z!st'V!sO$!sq'[fZ!sq&UO2SF[O2SF\fZ!sp,]!/U^%ZQ!sC%^eSF_QF^!13U$!sa%!t/$`O2SFa!x,-`!u,&b!x0+]!x00WO2SFcQ2Sf]QFcO2SF!1Lj%!s5%!$RX,Fe!141$!sL%f!x0'!s4$g!x30^!t&&XO2SFhO2SF!1Lu%FiQFh!w6/jQFNf^!s;$SFk!sI$h!x-5YO2SFlQ2[f_QFlO2SF!-]4%Fm!x-2nQFS!sK+o!uz'l!uz&p!x%,`!t%&ZO2SFqO2SFr!x%0sQFYf`Q!sA%!,Y[&Fq!so&u!x#,a!so&!w]$vO2SFwfa!sn,x!x#&aQ!sC%yeSFzQFyQ6[f!+j;$SF{!/[x+o!wb&!/[x$!102&Q2[!s2&SF|!wX/}Q6j!s@$!10w$F~!wM,F|O2SG0!vq$!,}7&SG1!t]&!$#I$SG2eSG3QG!#Bf$!s%$!&tP3!&2<,!%VO'!3+i-G4f3Q93!1#Y-!%Vk&!sM05!s5/O4SG6!$S/Ag03VASG7!$S48E!%WF;!&~@D!,,^+G8Q8IO7O7SG!++0+>f!$R}N!vY,DkQDWQ40Q>kQ;!-;~$G:Q48!#7>,!$R?/SG;f0!#?3-p+01`p+01F!sc%<!s@1Q9;fr!#??$SG=O2SG>QG=QG<foO4SG?!$8s$Q48ei3[3H1!%\B$[i3\3H1!$4t$\i3]3H1!&-Q$]i3^3H1!&jf$^i3_2H!$[M$_i3`2H8!s2$`i3a2H!0Uh$ai3b2H!$8n$bi3c2H5!s2$c!tH$!0Wbi3Ti3d6heq_m'!s6$di3e5heq_j!s5$eQ!#>l$!#>P$F5QF8QF9Q!#<s1F=QF?QF@QFBQFCQFEQFFQFIQFJQFMQFOQFRQFTQFXQFZQF]Q!#6L$FaQFeQFfQFjQFkQFnQFoQFsQFtQFxQ!}o%F{QF}QF~QG1Q!|J$!%Z33!|P?!'L@'B>O4SG@!%`&'<3f4Q?_O4SGA!$\2D;N!$[VB!|F;@!|F;8FQ8EO!3/V\8E!&IO0;N!%^:^SGB!vv3>kQDkQ=zQ40QDWQ5E!{o%CQ1IQ=zf6O2SGDQ5E!#@f-!}1;!s+$!%]s%SGE!$CD$G!-AW%!|e+`fIfofp!$\C'8[e!zA$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$bp!|-v!s+$!&Pe$e!%=>'!#9|$!#Ba$!1a7&!#HU,Q6q!#HV/GF!#H4'HQGFO3SGGeQGG!|_~!|_L!|Y=!#9&CQ!#7m,7R!#7mXG:Q!3Gu,!#7Z3HQ!#6h+:!x~~!x~R!$t\'Q2HfIO2SGI!+g%$!#>9&J!,5F'f[!/uw$GKQ!#XS-P!#MU$!#:-1Jfo!sf%Lf0O2SG!-<:%GMQ2[!#MS%O!#Xy&D!#YT%!sf%!/oy$!$eQ$G!+gF$JQG!,=1%012DfVQGKQ99f[O1O6SGOQ!#~i$!tM/Ifn!sg%PQGKO2!s'$SGQ!t76\!{a$!t4%!sk2K!1oy%GRf0O2QGR!tP+XQ2[f\!v,&SQ99f\!tZ%T!sm&GLQGSO2QGLO2SGU!tF6!$w1'!$&8-!tL/Lfq!tL%!,Q0%!$&5+GVO2Q>k!v^,fZ!#HH$!t^%WQ99f]!t^%X!t,0GRQGW!sr2R!#RY'!sA%O2SGY!t~6^!vF+IQ>kQ3{f!/yb&SG!{~%DSG[f\!#I?$!tX%\Q99f^!tX%]!#E:+G!1Vz%G!0ye&SG^!uq0M!1s[%G_!t?$!'LB3N!1io%G`!#4<'0QG`O3SGaeQGa!#VG/P!#4o0b!sY+OQGbO3SGceQGc!sY'!0|R&SGd!sO+QQGdO3SGeeQGeQ6`fW!#Q7$7!#VK%!#PV$GfQ!#UP'YQF!&A=/10!0~A$!#Q%$!s_-PO2SGg!s4'W!sX2!#Uu4UO2SGhQ48Q6cQFg!sT/SGi!#U\/X!#U\3Gj!#U\/FhO2SGk!#4a,WSGlQ73f!-]#$!sM%fiO!1fn0!+B1$SGm!uU3[f]!sz$!#PT,h!#U[0!1d`&FlQ2Sf^!#N-$G!1Ui%!s5%!0$q0!s:%!#PA&!sT$o!#PA/_!#N%$G!$L2%Gp!s6$!th'QFN!sH&Q3{!#NE%!#P1&FvQ2[f`!#Mv$G!0MZ%Gq!#P#/QFS!sH&!uG'v!#T-/S!#O,'\O2SGrO2!#Os,QFYfaQG!&g+'QG!#P9$SGs!#Om+!4Av%f]O2SGtO2SGufb!sh+!1X/&!s@%veQGvQ6[fd!s[&^O2SGw!w7/Gw!t1&xO1SG!17U&e!#Th/_O2SGzQ2SfeQG!&{A$2[!s2+!wD/!s:%!wD&GzO2SG{!wD0f!sy&`O2SG!y'$}!wN&}QG|!wN1f!s8$!sC$|!w'$SG~!#T\/aO2SH0Q2[fgQH0O2SH1!w[%H1!w[4!sH%!uk&H!3E7%H2!w^,h!s{&bO2SH3!w^4hQH!&+6'QH3!sf&4!w^,!&:Q%fcO2SH5O2SH6fi!w^2iQ!s@%7eQH7Q6[fv!|E%!#TD'w!#TD/w!#TD,!s2%SH8!w71wQ!10l3H8O2SH9Q3{QH8!sh'!tN%!-]~$SH:eQH:!'U56!s%7!&5n2!10_'WO!+bt%H;!&5|$H<!sS&!s/~!s/J!'GQ'H=!+Zx-!s$5!#V}=89!1X@2c!1W|386f;!sJ-!#W?&88f6Q87O4!12tG!s=:w!#M6+!#Vh?{!2$u/SH>!1O9|9!/+S$H?!t9&@!&6mB8A!s{B!1KL$7O2!t''!&9M&!u:\!vUK!1U_$@O2SHA!&;f/!tI~!tI&y!2,o0!t>[!wEE!#]9EHA!&4{GHA!wgk!21A:wO6SHB!v`I8<!1Zy24rQ4yO3QHA!1ZiMH!&k?C8!+e~CG!,ieZ8I!%6E:>!%6EG!~rF!-:H'!sr_!-gN%7Q54O!25h$r!s}4!&;M?0!wf&!sf'!1S7,!s$9!#ZgW!+}d,30!s+$!12]$2!s+$3!s+$!1R\&B!+~&?!s%25!&m|$>f!#>3&!2NS&!+c>$1O2SHDQ1If=Q3{!%#K$!#?_'!s_%!#?2$SHE!s6&<f8!#=Z'H!2O@&7!sK&!,#0%SHGQ?FQ!1R#+!$TT$!s~05!sY&H!29q+H!,UD%f;!#?0$f6f9O2SHJf?!#>w,!u0%6O2SHK!#I&%?O2SHLQDkQHL!#OR'f<O2SHMQ8O!#?'$IQHLfE!#LT'<f=!#}U+uf;!s3+1i!$':-f=!tG'!s+h!#_G<!1S3M!s+$!,$b%2[f!$ZK$SHN!#L5,Q2[fn!#C[%hO2SHOO2SHPO2QHPQ2[fmQ!s8%QfhQ8wfJQHNO2QHNfmfJQ2S!sF+RQ2Sfn!s3$fiQHOf6f8f;f<f>f?fPfQfLfKfRfTO!'f;$d!vb+!tJ&gO2SH!0#L,fh!1Su%!#aT~!#aTR!s+$M!u1%g03VeSH!0%B%fNO2SHU!'IP$!#U|%HTQF>O1SHV!u`$!uf$8wf2f0O2SHWQ2[f2QFAO2O3SHXi3f2m'!}w$!/Uc%g00hEfO!$JG$HX!#VJ$g01<4f1fO!#UU5O!2:0%HY!z{+1QHYO3SHZeSH[QHZ!#UX/Q!#UX/H!'64+PQH\O3SH]eSH^QH!2K3&8!sH,RQ8!sH$_eSH`QH_!2?F$FKO2SHaQ78Q!#Tk'2SfZQFV!#UL2SHb!sZ&PO2Q7!+>W&FVO2SHc!sb0[!#V03!#UV4VO2Q48Q75!#Rr&h!sY3!#UX,Y!#UX2!#UU0lO2SHd!}@-WQ73fj!#UR-j!#UR1!-Y^%!#UO3!#TV%6fQFpO1SH!'Vm%!22H'FqQ2S!#T[&HfO2QGp!#Li0!#TU+2H!sM&!#~[,G!sB&GqQFv!#Pf0!#TN%!#U$%HO2SHh!#Pf%GrQ2[!#T2%SH!'V/%Hi!#P\3!#TT%!#TF+S!#Sz&Hj!#PG1!s>%!sN&Gt!#7Y%k!s_'[fcQGwO2SHlfc!#P=1!s@'meQHmQ6!#Sy&!#Tk,z!su&n!#Y#'f!v^&G|Q2S!#SI%O2QG}!v[1!#Sb+2H!s1$SH!#Xu,H1!sB%H1QH0!v[1!#SN%3{!#SK%!#Xk&H3Q2[!#S+%SH!&aK%Hp!vX4!#SN%!#S@+S!#Rt'q!vX2!s>%!sN&H!#;3&!'VJ'[f!#WF&dO2SHsO2SHtfj!vb2jQ!s@%ueQHuQ6!#SO&!#Sy+x!#Sy/x!#Sy,!#S4&v!vY1x!#Sy5!yf&Hv!#Sv0!/9@$SHweQHwQGBQ!#r_&2[f!-Cr%H!t4'yQ8wfKQHxO2QHxfKfifRfMfL!1TV+!|n$h!%O}%!#8K~!#8KXO3QHVg03WCfOO1O6fP!%7c$2!%3c&>Q8wf0fO!v|%0QHUO2!,{c,f1QF>O2SH!-^A$!#mC&V!$88$H{f!%ao+!$8N&O!#l~+6!sf%Q!#7r$!#7B$!#6~$HaQHbQ73f5!#6P$!vf%!z0$|Q!#6O+[f7!#6O66`!$5i&H}Q7!$-r'[O2SH~!#73+[QF`O2SI0!#7r1I1!#795W!#79%8QGo!t;0!#71-Z!#71@qO2SI!t:,!#71%k!#71-k!#711m!#719!#6G%6fQFuO1SI!#CL%f`!#71&vQ2!#c\&O2QGq!{v1!#6M+2H!#dJ$I!+:,,HiO2SI5!|+$iQGr!#3T0!#6F%!#6x%HO2SI6!#71&tQG!${G%Gu!#3M3!#6T%!#6F+S!#6+&I7!#3M1!s>%QGx!#3?+d!#bz$I8fd!#351!s@'9eQI9Q6[!#6#&!#6q+!2_x%I:!#6q'g!vF&H0Q2!#bG&O2QH1!vF1!#68+2H!#c5$I;!vF-!#h^%HpQH3!vC1!#61%!#6c%!#6q,5QH6!#6g%6!v@4!#6<%!#6-+S!#5b%!v=2!s;&!#6d%s!uT&<!vK,!-'{%feO2SI=O2SI>fk!vU2kQ!s@%?eQI?Q6!#6:&!#6d+y!#6d/y!#6d,!#5z%I@!vL1y!#6d4I@!u|%I@!#6d0!#I3%IAeQIAQ6[!$JT'!z9$B!x+/IB!uV&CO1SI!#O?&L!#id/jO2SIEQ2SfLQIE!tu'!s2'!tr/!s:%!x@&IEO2SIF!#id/M!sy&kO2SIGO2SI!-;1%IHQIG!xT1M!s8$!sC$G!{q&I!#id/lO2SIJQ2[fNQIJO2SI!3?e%IK!xk4!sH%!uk'J!uk&L!xy,O!s{&mO2SIM!y'4OQ!s;$!sf&M!sf&N!y',!,Mn&nO2SIOO2fP!y$2PQIOO2SIPeQIP!$4#HGA!#e3'B>!'V+/IQ!#dtD!#ZjD!#ZH^!$37/HB!$37_IR!v-3!#T>$!~q$SQGCQGDQHC!#U''!s+8!$3,>IT!#?L&p+01!/c1$SI!0,z%8wfRQIUO2QIUf!,SS&pO2SIVfXfTfS!#?W'!,r@+!sJ$oO2SI!$JU$SIXO1SIYei3g3H1!$<z$g!s+$Ui3h3H1!$<u$hi3i3H1!$<v$ii3j3H1!$<w$ji3k3H1!%ov$k!s+$!#@_~!#@_Ei3l7__sat!$?M%l!s+$!#@p2!#37$1!#;`&!|Z$!#@F$O2QHzO2O3Q6!#@C$!#Q=5P!+P7%IZ!|k'f2QIZO3SI[eSI\QI[!#Q=/R!#Q=/I]!s\+QQI]O3SI^eSI_QI^!#Q=&U!sH+SQ8UO3SI`eSIaQI`!#@W%PO2SIbQ7I!#A0,Sf[!#@_$Ic!#@L2dQ73f6QFVO2Q?gQ!#A$+[f8QF`!#Ad6!$O_%IeQ7M!#@;&`O2SI!$${,\!$NK$Ig!t>3hQ6`!t$&Q?!2eV%!sR&i!se,:!$NZ/!tI&!#BE4YO2SIjQ48Q7MQI4!t81!&O20\!$%03I!&O20GrO2SIm!}5-WSInQ73!#B4%SI!+^s%fm!#BT$G!}g0SIpQ6[f>!#@}$6fQGsO1SI!'{n%!3-Y$1jQGtQ2Sf?QGt!#9m&!s2%SIr!#9p0!s=%!#9p%!sH%s!#9p/@!#AC%!sA$uQ3{QIt!s9$!#9i-!sK%Q3{!#~D%2SIv!#B\&zQ2[fA!#AD%!'{2%Iw!#9_3!sH%QH!'~u'SfB!#P^$Ix!#9J1!s>%QI:!#9<+C!#A>%yfC!#951!s@'zeQIzQ6[fg!#A;$6fQH4O1SI{!vY&h!#B[&5Q2SfhQH5!vY'!s2'!vV/!s:%!#Bb&5O2SI|!vV0i!#P=$I!$#|%I}!s6$!vS/!sH%Q3{!#Ac%2SI!$#|&I=Q2[fj!#AB$J!&DI%J0!vS4!sH%!#<L&=!#6Q$J!&0W,!#BQ&fO2SJ2O2SJ3!vk2kQJ2!si+J!#h/%J!$#u,lQHSO2SJ5fl!vy2!s@'6eQJ6!$U4$HO!#A[-HO!su&7O1SJ!4GK&!$UG&IBQ2SfoQIB!w/'!s2'!w//!s:%!#AQ&BO2SJ9!w/0p!#Ag$J:!sL%J:!#B>%!w/,p!#B<'IE!w/%J;!w/'GQ2[fqQIGO2SJ!%6d%J<!w/4!sH%!w/'G!uM&=!w/,r!#B$$J>!v}2!s>%Q!#Ah+[fsQIMO2SJ?fs!vo2!s@'@eQJ@Q6[p+01A!#F~0p+01B!#G%-!s7%!#G+'!s5,SJA!vh0!s@'!#G21JA!vV&A!#G2/!#>-,JBeQJBQIRQ!#>M0!2'g%J!sM'DQ8wfTQJCO2QJCf!#f4&rO2SJEfZfVfU!#>P:qO2SJF!vY$O1!#;j$!#>C%!s+$h!s+$i!s+$!$Rp$!#>#~!#>#K!s+$li3m!#>,%!$Va$m!s+$!#>,8!$gp&FAQ!$gf$A!w8$H{!#>,,G!#>,5QfvO!}t$!2ji+3QJGO3SJHeSJIQJH!#>,/S!#>,/J!#I8'fRQJJO3SJKeSJLQJK!#>,&T!sH+TQ8TO3SJMeSJNQJM!2rv$FV!2rv$!#=N-\!#=N9!#>B%JOQ7ZQ!#=C'F!33s2JPQ73!#=9,!#=-+[!#=-86`!#>,%Q7kQG!$DI&Gn!sM5!se%Q8MQHd!#>'+<!$<N/!sT&!#>'4[!#YJ%kQIs!sQ1!#=},^!#YJ?GwO2SJ!#HC+!#YJ%!$cV$!#=t%o!#YJ1!33f&!uB1!#<n&Q!$;W'!&ef&!$;M$!#<F%JRO2QIw!#680!#<@%!$;>1!#<C%JS!~U&S!$;43!#<M%!$;%'H0QI!,G<%Iy!#5p3!#<N$Q!$:_-DQ!$:U5D!#f,2[fEQH5O2fE!#5\1!s=%SJTeQJTQ6!#<9&Q6fQI<O1SJ!$nM%fj!#9?&=Q2!#;R&O2QJ0!u~1!#;k%!#98%=O2SJV!v10!#;I$SJ!,]U%JW!s6$!v1/!#;k%3{!#;h%2SJX!v<'SQJ!&TJ%J5!v<4!#;i$!#;U&S!#9-%Y!s7'R!vC2!#x8$QJ7!vC,n!#;;%Zfn!vF2!s@'[eQJ[Q6!#;P&!#WJ,E!#6P%SJ!%P#$>fq!vQ'GQ2!#:t&O2QJ<!vQ1q!#VA'2!#V^$SJ]!vQ0!#;5&^!v4&^!s6$!vQ/!#;?%3{!#V4%2SJ_!#<c&MQJ!,?V%J?!vQ4!#;K$Q!#Uz+SftQIO!yg4!s;&!ua&!#?P&`!vX,uQIWO2fu!vU2!s=%SJaeQJa!#<S%C!#<S4D!#<S2D!#<S0!s5%SJb!#<S3D!#<S5b!vF&b!#<S3!#<4&ceQJc!#<S4!164$SJ!/Rw%8wfVQJdO2QJdfV!#<+%tO2SJef\fXfW!#<P:sO2SJf!vC&g!#<S~!#<Sw!s+$mi3n!#<Y%!$lI$n!s+$!#<Y2FHQ6jf4QFKf:!wK/2[!s;$O2SJ!/qC%Jh!$|O%Q6jfYQFP!$,P$!sW-!#RG%J!$ws%Ji!$R{%!sW&Vf<!sW5VO2SJj!sW&j!#}-%QCif!#m/$f=!#=w5UfzO2O2SJk!#<w'7QJkO3SJleSJmQJl!#=w/W!#=w0n!s\+VQJnO3SJoeQJo!$Uo+!00u%Jp!sO+XQJpO3SJqeQJq!2U1$!#;{$Z!#;{,[!$x^&Jr!#<T4!$yj%JsQ8[QI2!#<W+a!#{o/!s+%SJtQ73!#m8&8[!sT&FvO2SJuQI5!t+073f=!$Qr%JQ2!/Oi$JvQIm!s]&I!t]6!#|Z%JwQFD!sM&G!|$$x!s['7!ta3yQ6`!#R`&HLQJQ!}e'R!#>dC`!#>d$FD!#5{%H3!sY3!#>l,c!#>l?H5!sa-!#>i%t!#>i-t!#>i1v!#>i9!#<#$Q6fQHrO1SJ!2]M&F!#R8&sQ2SfF!#Q?%Q2[!s2+!#8J-F!#QM'2H!#Qz$J!#?$0G!#<3%!#~5%J|!#<g%!si&FN!sH&Q!#R#%HO2SJ}!#8J%J!tF$H!#<`%!+F?%J~!#8T3!sH%Q!#Q?+SfI!#<:$!#8T0!s;&!#<A'2[fJ!$58$J!#8F1!s=%SK0eQK!vM$!#<-$Q!#l''!#QN'E!#QN%!#ky'!s2%SK1!#QQ3EO2Q!#kq1p!#;w$K!#>o%K2!#kg3!sH%Q!#k\'!#kR$q!#<A$K!&n&%K3Q!#Q;5!#PZ0SfrQ!#k:5r!#<02[fsQIOO2!#Q#6!v2$4eQK4Q6!#;z&QI!vm&fv!v2'VQ2SfvQIV!v2'!s2%SK5!v21!s=%!#>x&VO!%4Y0wQJFO2SK6!v:&6!s6$!v:/!sH%!y@$F!uw$!yN'EQ2[fxQJ!wO$!&n#%K7!vB4!sH%!uo&J!#A7$!vM,yQJf!vM4!s;&Jg!vM,zQJeO2fz!vM2!s=%SK8eQK8!#>y%H!#>y4I!#>y2I!#>y0!s5%SK9!#>y3I!#>y4K9!vJ&9!#>y3J!sn&:eQK:!$}%N<3!,J%-f1QIQO4SK;!$spC!%,oR5!%,B&!#p>Y5>!#p>05>O8SK<!'[d[!vB2DkQ5EQ40Q;WQD!1@A%IQCy!,F2$J!,FV%K=!wj%!s++!#p@>K>f0Q1Jf[f~O2SK?Q8wf[!xf&L!wv&@O2QK@f!s:$@f]f{!2\V%dQ1Jf~fZO2ei3o3H2!#@t$oi3p3H2!#V\$pi3q3H2!#mp$q!s+$!#CK~!#CK2!#C9S!s+$ni3r!#C?%!%0o$r!s+$!#C?05Q1JQIcQ2S!$/f'QCif8f[QF`f!$pY6Vf{O2O2SKA!#@d'8QKAO3SKBeSKCQKB!#Ak/X!#Ak/KD!s\+WQKDO3SKEeSKFQKE!#An+!$?8$SK!#Yn+YQKGO3SKHeSKIQKH!#@d%l!#@d$!#A='FwO2SKJ!yP/Q6`!#B,&K!$L[&`O2SKLQJu!#5z&Sfb!$-Z/!s+%SKMQ73!$/G&KL!#A@+Gu!#>F173!#m3&8OQJxQIu!tR3!$>^%KN!tR&bO2SKO!#A4+2S!$-;%!tR3PQ6`!#W6&5J!tO'zO2SK!sb'Ix!#ApCa!#Ap$KOQI|!sQ1!#Ah,d!#Ah@s!#Ah4u!#Ah-u!#Ah$H9!ur1!#A#&Q!#VA'G!#VA/G!#VA'|!#:t0!#@_%!#V6-J!%~e%J~!#V+3!#@J&!#Uy,2[!#@8%SK!$zS%KR!#:Z3!#@Z3S!#@C%!#:O1J!#U|4KQIBO2fK!#:O1!s=%SKSeQKSQ6!#@X&Q!#Uf'p!#Uf/p!#Uf&K!#DB1!#@@%!#U[-K!$2h%K3!#UQ3!#@6%!#UF-!#V1$MO2SK!+Ht$QKT!uv4!#@F3S!#@/%!uv2!s;&!#UB-t!#UB$t!uv2!s=%SKUeQKUQ6!#@D&!#Xq,!%Js$!$6@'!$o]&JFQ2S!#?s%O2QK6!v-1!#@4+2H!s1%!v6,7!v6&7QJ!#nF1!#@&%!#@\%!#@j,fQ2[!#?m%SK!/S{%KV!v>4!#@73S!#?x%!v>2!s;&!#A:%!-uk$SKW!vL,!$2#&uO2SKXO2SKYf{!vY2{Q!s@%ZeQKZ!#@z%I!#@z4J!#@z2J!#@z0!#@2&[!#@z3J!#@z5[!vZ&[!#@z3!&n{%K\eQK\!#@zB!#@Xu;N!#@XI!&s<,!#@<$]!#@<s>k!#@<&DXQ!#@+P^f0Q1Jp+01Af\!#\>$\!wp&M!w$&_O2QK_!#@&$\f^f|!#@+'K?!#=B$o!s+$!-BA$!#?i~!#?io!s+$!#?^;2S!#nH&I0O2Q2Sf9!#n%$!|u%!#Xj%1>QGn!|R&!#md$Q1>QFwQ1>QHi!zQ1!$zJ1TQH;!-T>3!+#]6;IO4SK`!%FLC3!$ji_!1/b%!$j^3!3>5$!%>AV1J!&[@$SKa!#Ga$1O2SKb!#6V%3f4O3SKcQKc!zm2!zs8f0f4!37U%8fH!$Nz%!37M&5f!&Gt&>f5!tI$!s=$!#p#+f0!3$F$O3Q1Jf7f1!#ID&7!#7O&!-hO%Kd!sG%5O2O2i3s3HqhpB113si3t3Hqa!s3$ti3u2Dx!s2$ui3v2xqpB013v!tG&@!tG'wf5O2f3!tG'6!5C=$Jf7!s/$!u#%7!u#,!$H|'3!u#$5O2O3i3w2h!t,%wf?f8fK!%s$&!$YF'H0f8!uV,!se$!4?`&!s%7!zG27yQ8_!-eQ94R!+8w+!+8t=!17>$!#P]$c!33B'!vn$eO4O4SKf!%#OC!$rE?J!$vQ,<Q4{!33%L!${2D!s},r!s}j}!s}0!-r:,!#RRYA?!t?D!%Z-/Kg!#S#-@!$tilQ!yi9!}:%Q1wf6f2O!%pC'f4Q1w!|{%!s9+6Q1wf8!{x'IQKdQ?LO2Q!5Q+_!$pd%f0f1fifFfjf7f9f8f2fCf5ffO;!#33$i3x2PQpB213xi3y2D!#:6$y!uR$!3-a$t!s+$uf6f0f>f8f7O9i3z2E!+0;$zi3{2h!#94${i3|3a!%YS%|i3}2x!s?%!#9e$wi3~2a!#;Q$~!s+$!31b$s!s+$!#:a$!#oe33yi402DapB214!#T~$uQ8wf1fPO2f0O6i412H!tZ$4!&m|$!/l6&2[f!659%fMO2SKhO2SKiQ8wQG_Q7`O2SK!/Q&%KjQ2[fRQ!sI%kO!29-+Q!sW+2[f_!4K`&Kl!s^&lQ!sT&!tf$Z!s+$!yW$3!yc$3WQGN!%KM'!te,!%sp$!t#$P!%KZ0Q9;!sS$!%H4$K!%h[%KmQ2[fN!-u3+i423H!w-%4!#XL$Hi433Hj!v?$4!&r~$!vu$27i444Hpow!s@$4!s:'52_HpB0145!s+$4!'1eA!4Mf$!33s$o!sRCfo!&rd,o!&rp5!s0-!yr$U!s~%!{u$^QE!1/R5!&:~-4O2SK!$x7%Q2^QKnO1SKoO2SKpO2Q1vQKo!&:~<!&:m%Kp!sF%if8Q2[f8!s7&!&:~7QEaO3QE!4@D$!tW-6O!&@+&vf!/RC&Q!-GI2!sS'7O2!&?f%vf1!sS&!&?N3!sT+9O2!&9w$!6nm$!sT-!&>r>1if?Q2[f?QEV!uU'>Q2[f>!s7&SK!,v~$KrQ!'Vx3!,z7/!&'2+!%Pq%K!/Yx$Ui463HchpB1146!&=9-!u1+8O2Q!&=#$vf2!'EK&Kt!&<]=!tt-S!u,'=Q!&1@$S!w\+!,z{A!sq$f?Q5}!ux&lO2SKuO!0''+Q2[f@QEb!#]m$vf@!0%qE!sM%!0%pkKr!,|R0Kq!,|RA!uL%A!u4&A!u4$SKw!uL2BQEdO2SKxO1SKyfB!uOG!sM$!1/@|f@!w5&!,#f$Kz!z[%Ku!x<'!,~@-KzfrO!%,b,AQKw!#q=$!%Vd&ifBQKxO!/PM-ifB!ur%>!/^}$K{!,~Y/!&/p-}!4T%%K|!s:-Q9;fP!#6i+!&^I%K!,~Z%!#<V&!&7T,!tg$!wL%d!}F$!tn,K!0Mc0DQ!&0_$!&X@$!t%-!&7b1!|B+>!&7Z%SK~Q!-O%$eO2SL0!&7B0K~!&12-L0!&3T7!sv$?!&7:&!&1b-vf9!s~$!&3@-1ifEQ!&3E$!$J=$!&2s,!u?-!&6h%!&2z1!t9$AO2!&6_$!t91<!t9-!&2m'!sW$DO2SL1Q>D!&2h,!s6$O3!yT'!-QI,1f0!sm'3{!#ME$!wa%SL2Q3{!sF&!sU+!sG$!sU$SL!#Y>&L!'IT$f!xD+g03W!6eo%!4_/EL!,A5$>QL2pB!4_/,L5f0f@Q2!4Wq$!5kt$eO2QE}!u_&GO2O1Q>Q!#fO%!#k'-!sF$HO2O1SL6!u6&>fBQL6O3SL7eSL8QL7!#k\/I!#k\/L!-'g+HQL9O3SL:eSL;QL!,>8&7!$Ed+JQ7JO3SL<eSL=QL<Q6`!%ei%SL>!#\B$fPO2SL?Q!&3b-RQ!&3X5L@!sd%F7O2SLAQL!$&O&F;O2SLB!se/K!$E33SLC!#ia5IO2SLD!&4?+J!#aj'F!$,b2LE!#iv/L!$[M3LF!sG&LB!#GQ,WSLG!t;&!u_$H!t;,Q!t;,K!t;3I!t;0S!t;5J!sG&Gg!t;1KQ73!3]q&L!4DD&dO2SLM!$,y/!'7v$SLN!tH3OQ6!&2q'LPQ6fQFU!#eT'Y!#RA%FVQFWO2QJj!#al+SLQ!$63&O2SLR!uR'!s4$S!#az+F!%e7%F\!$|3/SLTQFN!$aJ&LU!sI$[!#e\-F`Q2[!$|,&L!#e\%L!#e\0SLWQF!$|R'LXQF!#X/%QIg!#e[,SLYQFY!$b;&L!&40'c!$#u/!%aj&f]!s^,[!#eT%!s@%SL\eSL]QL\Q6!&1?'L^Q!%3j'!${_'qQFrO2QJ!$`+,SL_Q!${[$qO2SL`Q!%3[$KJ!uc$w!$6b/SLa!${K$FvO2SLbQ!%3N1!#tB$SL!'2%%Lc!v42d!${P%!sK$e!%3T/c!$5u$!v;/f!${S%tO2SLg!$|%,[fdQGw!'f7$!sS'h!v0&!s@%SLieSLjQLiQ6!$Lb&SLk!$x,+r!#h^-fr!#h[+!s2&SLl!vA/mQ6j!s@$!&2+$Ln!y_,L!w3$oQ3{QL!%8J&SLp!$/`'!st%qeSLrQL!4p?'!&2+F93!&1N-f3QG4!&2%-!&$~%3QG5O4SLsO4SLt!#iGZ;!&$J;IQ8@O7O7SLu!#V='!&1=Q!&0[6cp+01!1{\$Lv!s@1Q9;fu!&0[%L!x;$xQLwQLvfrO4SL!3_#$dQ48!%2v}i47!$#p$65pB2147i48!s7&!sH$48i49!s7&7!s7$9i4:!s7&8!s7$:i4;!s7&9!s7$;i4<!s7%7!#Q]$<i4=!s7&1!s7$=i4>!s7&2!s7$>i4?!s7&3!s7$?!u9$!#hh%i4@6heq_j!u1$4@Q!#;|$!#;L$!#;0$L>QL@QLAQ!#9o1LDQLEQLFQLGQLHQLIQLJQLKQLLQLOQLPQLQQLRQLTQLUQLWQLXQLYQLZQL[Q!#3p$L^QL_QL`QLaQLbQLdQLeQLfQLgQLhQ!}2%LkQLmQLnQLpQ!{e$!&1GO!#ic&!%br-!-A2$f1QG@O4SLz!&1Dd!{=-!$|SQ@Q;KO7SL{!sg+!&0g`!%;s'L!%=I%!{^+^fLfrfs!$N3'7l!%;Y~!{V$!s+$!{/%!z|%:!s+$;!s+$<!s+$=!s+$>p!zV4!s8$@O4Q>SQ!&/W4iQ3|Q6q!#CM$|!#C''CQL|O3SL}eQL}!#D$-Q7J!#D%0!4e8+IQL~O3SM0eQM0!{R~!{RX!{L=!#7MD!zS-!&0:QGHQ!#5x+:!y=~!y=^!y7'3Q!&/a'!&/W-1ifPQ2[fPQE!%vz$!&/@,1ifOQ2[fO!sB&O!#P^&DQGOQGQQGTQGUQGXQGYQG]QG^Q!&%X-!#KB'O!ya$M1!ya-M1O3SM2eQM2!#Ja&o!sE+PQ7oO3SM3eQM3!&6|;73!#FP%!#Fp%fO2SM4!#Fp/!08u$SM5O2SM6!#Fs-!$y'$!$%p/!$x{'!#@5$!1lf&QM!$G41h!$%Z-M6Q3{QM5!$%R/!$TH&M7eQM!#sc$>QH=!+L,N!%cyD53Q57!%da]53Q4rO3SM8!%dd1!{fG!|}'@!s+$!xS$1O2SM9!#am'>QM9!52l+!#mY-f0fZQFV!$gI$!%]%03|QFPO2fY!41i&!#>e1A!'};$!#=g$Ai4B!s6%!#=f$!'Xp$!s^%!$#v,!#5~$4@!t40?TO2!%[x,!s;&SO2SM!+6p$!|&'VQ!%JC$7O2SM;O2SM<QH!+[J%HWQ1ifUQ!%JO$!'Qp$M!$S<%013f!,yn&!'%$'!t/%>O!+-0,M<!%K?+!sb,!%K8&?SQ!%\+2!w2$Q!|_%?!|@+KQM?O3SM@eSMAQM@Q!%1n$!%1R$IbQIdQH}Q!%JM7RO2SMBQ48Q71QL!0+t0MC!#QJ/U!#QJ3MD!sG&H!+|:+!s>$EQIjQIkQIlQInQIoQ!%-a$!$Zn%MFQ!%-\'b!#}@&tQHjO2QGu!#J&,MGQ6j!$@k&MHQ!%-F-H!&0X%Hl!%-9/SMIQFN!%H~&MJQ!%-4-I!+to%I8!#MC0MKQF!$AX&SML!%-0/e!$pI$!#MC,MMQFY!s>&SMN!%-3/fQH0O2ff!sS,O!~s&!s@%SMPeSMQQMPQ6!%Wx'MRQ!%-1'i!$#9&5QHqO2QH!$:E,SMSQ6j!%Wy&MTQ!%,v-H!%1j%Ht!%,l/SMUQFN!%WP&MVQ!%,g-I>!v-&>!v-2WQFS!%HF&MXQ!%,U-l!$A@$!v-/YQFY!s>&SMZ!$[#,[fmQHSO2fm!sS,!#SU&!s@%SM\eSM]QM\Q6!%jH'M!4kc,{!#7</{!#6g&Hx!v5/_Q6j!sB$!#PA$M`!v5-xO2SMaQHyO2SMb!tK&!&[Q$SMceSMdQMc!#GRB!#F{D!%DPD!#F{D!#F\,!%D4aMe!$n2,f!'F4$SM!#[H%MgQ8wfNQMfO2SMhQMffNQHSfTfPfO!$n'-J4!$mk&!#F{~!#F{c!s2$!%Av4?SQ2S!#6u%O2QM>O!%&o+7Q!%AF2iQ3|fR!#6W$!/ZB&>fLQMiO3SMjeQMjQ!%&=$!%%y$!%?s$!%%y3S!%%y8IeQIh!%%R%G!%%R$!&B>+[f:!&B>99!&B>$8P!%lF/;!%lF5!#8$/GhQGiQGjQGl!#84%\!%%7%l!#`1%!#5s$k!sh1!#89,_!$Nj9K!%%73p!#Bb-p!$Nb$L!%\g06[fA!$<H$!%[D'!%4]&!%[D$B!%[D&2[!s2&SMl!#BT0!s=%Q!%[C-2[fC!#9F%mO2SMnQ3{QMm!%[M3!sK%Q!%[B-2[fD!#9K%!'$z%Mo!$Hi3D!%[L4E!vW&p!$Hl1E!%[L4F!#9C%qfF!sP+!#4&$!s@'reQMrQ6!%=j&!}#$1!#eN'k!$K|&2QJ3O2QJW!v/1!%$M+2!$QR%!v7+J!%?l%J5QHS!v&1!%$J%!$Qw%!%[4,OQH!&rk%HQ!v$4!%$Q3S!%$7&Ms!v$2!$kG&!&#_%QK1fo!uv2!$k@%MteQMt!#ai$IG!uv&=!uv+!#ak&IJQJ>O2QJ^!uv1!%#r+2H!%W6%!uv+!6]?$QJ?QIM!uv1!%#o%!$Qw%!uv,IOQ!$Q$$OO2SM!%aP%M!%aP4t!$Q]2S!$j}&!u}1!$k:&X!u}'5fv!u}2!$k3%MveQMv!$NK%D!#KY0p+01EQ!$NK1E!#;I&JCO!$N>2E!$N>4!%<i$DO!$N6,F!#8U%weQMwQ!#8y/p!$it'SM!%_L%8wfWQMxO2QMxfWQIVf]fYfX!#8v'IY!%#^~!%#^I!#9=Ti4C!#`{%4!s7$Ci4D!s7&!#bd$DpB!#9_A!%=P'7Q!%=P$7!#9_$;!#9_,;Q!%<x2iQ3|fS!#9_$y!#9_'MQMyO3SMzeQMz!#w2/T!#Z//M{!sY+SQM{O3SM|eQM!#[:&LN!sE+UQLNO3SM}eQM}QJOQ!%<K$\!&UB%k!#9w/^!#9w9]!&U7%l!#9w/_!#9w6!sT%h!sT%!%#U'Hf!sM273!#:^%Q45!%>y/=!%>y9<QF[O2QHMQ!%U;->!&},%!sT0!#LL4X!#;>%IQH!&V[/!#;3/[!#;39J!$e=+!s;$!sx$_O2SM~Q48QKLQI;!s{/SN!s~1b!#MF3N1!$cz0!%#G-!sF$2Q73!#o-%!#<A%s!$~g1!$dB$!vE3!#:n&Q6fQHk!#6C'!#3C&GwQM!5L[%!#:I$!#6J0!#:]%Mk!#3=+M!&$p%Mq!$g]/QFN!#:^%Q!%Tv%!#6B+G|Q2[fG!#M,$N!${9%N!${94G!%TY2Sf!%nq$!#6B1H!%?+2[fI!vQ$fI!#6I1!s=%SN4eQN4Q6!&5T&Q!%Pm'n!#9C&BQMsO2QJZ!uw1!#:T%!%PT-K!&$4%K1!%PJ3!$eG&!%P?,K2!ue%K2!ue4!$e>&!%P#,!$d{%!ue1!$~H2KTfr!u^2!$eE%N5eQN5Q6[ft!%$}1u!u^'E!#:8%!%$}'u!%mx5u!%$z7v!%$z$N!$}f%N6!%$z3v!%$z7w!%$z$N!$}^%N!$}^4w!%$z4x!%$z6x!%$z4y!%$z$y!v/2!s=%SN8eQN8!#PO$Je!{l%KWO1SN!6vp&!#PT&KX!#PT$KX!v7$KY!v01!s?%!#?;%KXO2SN:!v;0|!$Hr%vO2SN;O2SN<!vE&<QN;!vE1|!s8$!sC$!7:o%N=!vP&!sk%wO2SN!uU$}QN>O2SN!%A8%N!%A84!sH%!v/&N!%VP$SN@!vh,~!s{&xO2SNA!vr4~QN!$vP'QN!':'$SNB!w$+p+01!0jF&yO2SNCO2!s:$!w81!sM%NCO2SNDeQND!#@G%M!#@G4N!#@G2N!#@G&!t<%!0dE%NE!#@T3N!#@T4N!$k'%N!#A4'!t]+!0C%%NFeQNF!#@\4!5V8$SNG!#@\'`QNGO2QNGf`QNCfffbfa!#RT-NBO1ei4E3H2!#>H$Ei4F3H2!#>f$Fi4G3H2!#xp$!-8Y$!$dj~!$djD!#SYi4C!s+$Di4H!#A=%!#|j$Hi4I!s7&!s~%!-7v$!#ANG;!#AN%!/cW%[!s2+O3Q6jf4QKh!%Bm5KhO2SN!%zj%NH!$7@%!$3/$HU!%Bm5HUO2SNI!sW&I!&1q$!%Bm&>!%Bm6!|{$!#J]%NJ!%pp&!%Bm&Af=Q!%B=2iQ3|fWO2O1SN!-D>+QQNKO3SNLeQNLQ!%#N$!%#$$JsQ!%@l$`!#@M$KL!#@M,[fb!#@M66`fa!$i#$FD!%XI,Sfc!%XI6JwQJyQ73fb!#BT$KO!%C'/d!%X$673f@!%$f$5J!%$f+Ml!tW5!se%QLM!%$V/f!%$V5Q6`!#TL&>q!%$S+2!#SG&!#C&C^!#C&$8[QH!&3w<a!$~{@0!#B#0!t$&e!t$%M!'+K&HS!t[3!t0-h!t0AO!t0273!&,3%!sG%fy!#C-$Ma!v:1[fJ!%B`$!%BX'!+p,&!%BX$K!%BX,K!%BX5!s:%Q!%BM1L!#ep$N!#R&%NM!%BM3!sH%Q!%BB1M!#ez$N!0S_%NN!#9^3M!%BB4N!%BB6N!%BB4O!%BB$O!#=:1!s=%SNOeQNOQ6[fs!#@C1t!#@C/t!#@C,t!#@C5t!#@C7u!#@C%P!v/&P!#@C3u!#@C7v!#@C%!#XJ%N!#XJ4v!#@C4w!#@C6w!#@C4x!#@C$x!v/2!s=%SNReQNRQ6[fy!#@C$!#@;'z!#@;/z!#@;&2[!s2+!v//!s:%Q!#@71{Q!#@,$!#[4%NS!#@,3!sH%Q!#?z'!#?p$|!#?p%!%'X%N!%'X4!sH%Q!#?b-}Q!#?X5!s;&!#?J,f~QNCO2f~!v/2!s=%SNUeQNU!%oI'!uL$!%'['KX!t,$O1SNV!#?J+!#a}&N;!%o\'N!#9c&!s5/!#?G1B!#Bx'2H!vF&W!v\/p+01C!v#&!#D>%NX!s6$!v_-!sK,!v\'HO2SNY!vm'A!%[['NAO2SN!1SY%NZ!vp3!sK,!vK-!#[1%NC!vv3!s>-!sQ%NC!#CS%[!w/+p+01!1$=&zO2SN\!#CS$F!#CS4FQN\O2SN]eQN]!wB&G!sa%!wM$O2SN^!wO/N^!wO&!wL,H!wL&!s\+BO2SN_!u;&HQN_!wY-!s5'!wY2!s=%!wY'_O2!wV3I!t,,!yC$`O2SNa!wC&aQN`!wc4I!s;$!sF$`Q2!'Rk1!w;$O2SNb!%-S'NbO2SN!$G5%Nc!wm7!sK%!v$'b!v$$!wx0K!t+,EO2SNd!x,7KQN!'0['QNd!x,&e!x,0L!so,FO2SNf!x0%L!x05LQNfO2SNgeQNg!x0&Y!#H]4Z!#H]2Z!#H]0!5m,%Nh!wa4Z!#H]5!%^k%Nh!#H]3!5n;%NieQNi!'IJV2!$>t/Nj!$GLs58!$GL%!#vk'!%J\\Q!%IR&lp+01PO2SNkQ8wfl!vt&!5hO%NlO2QNl!sL%Qfnp+01M!%IX,!sc$fkO2ei4J3H3!#K1$Ji4K3H3!#K1$Ki4L3H3!$EA$Li4M3H3!$-w$Mi4N3H3!$/<$Ni4O3H2!#Im$Oi4P3H2!#J$$Pi4Q3H!#JA%Qi4R3H!#JT$4R!s+$E!s+$F!s+$!#LF~!#LFI!#L4`!s+$H!s+$Ii4S!#L/%!ss%Si4T!s7&!s~%!&V,3!#L@'!%2f&[QF!83y%7!%}6&!%KM&Gf>Q!%Ju2iQ3|fX!#JK$m!#JK'RQNmO3SNneQNn!#fa/Y!#fa/N!$:h+XQNoO3SNpeQNp!sY&G!sx,ZQG!sx$qeQNqQKKQ!%J1$!#Jc6[!#Jc86`!#KQ%QKO!%|-+2Sfd!'9t%!sT0KNQKPQ73fc!#Jc$!#Fx$cO2SNr!%fl,[fe!%fl5Q73!#xU&>QQJuQMn!tY3e!%f^-eO2!#Jl/g!#Jl66`!#x,&!s[%CO2SNsQ!%f^'M!/ry1!#KE/M~QN0QN1QN2!#JO%f!#JO$!sr%g!#:-'!#Is/0!#JV1i!#JV?IB!sa-!#JV%z!#JV-z!#f^1|!#f^9K!%Kl1!&O}&!%Kl$L!%Kl&NM!#DL0L!%Kl4N!'pR%NN!%Kl3M!%Kl7!#Ib$SN!$ve%Nt!#DB3!#J+3S!#Im%!#DB1O!%Kl4P!%Kl$!&N`5BO2SNueQNu!#cq%!%Kl/!#cq'GQ!#cq$!%Kl$NP!#cj3!%Kl2N!$dt%NQ!%Kl3v!%Kl7!#IQ$SN!zZ&NvQ!#c`5!%Kl2x!%Kl6x!%Kl4y!%Kl$!#c`5WO2SNweQNw!#c`$!#I]$!#F|%!#cX'N;Q2S!#IC%O2QNS!#cX2!#I\$!#F^,NT!uv&T!#FQ2!#IR'!#FC/!#I@%SN!$p|%NxQ!#b|5!#F=1!#IK%Q!#bd3CO2Q!#F%1@Q!#Ew&!#bL8\O2SNyeQNy!#@m%!#I6%!#Ej+;!#Ej3C!v='!#Bx&!#Hy$O2QNX!#@p3!#I=+2H!#e>%!vK+Z!vK&Z!uY$!#E91!#I,%!vH&!#E9+NC!uQ&!#Hx$SN!4Mr%Nz!#E+6E!v43!s<$!#Hh$!#Dl4!s>&!up&\!#EZ/!#I5-f{O2SN{!vw%G!vw5GQN!sH$|eQN|!%i/'N_!vw0_!vw4!%i?&N`!%i?'!#HJ$QNa!vw4!#HQ+2H!s1%!vw,c!vW&cQNb!vw4!#H7%3{!#H4%!vw+d!u[&!#Gj$SN!$zM%N}!vw7!#H7%!#H%+!s<$!#GW$!vw5!s>&!up&f!vw5M!#Hb+GO2SN~!vz%M!vz5MQN~O2SO0eQO0!vz&Z!#Hb4[!#Hb2[!#Hb0!#Gr%O1!vw4[!#Hb4O!#t_%O1!#Hb3!6<w%O2eQO!'k-C!#H@u;N!$hf&O!%Ki+!%Rc\Q!%Qi,Rfm!#lD$m!vR&!60n%O4O2QO4p+01Qfmfop+01N!#H@'Nk!#Cn$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#GP~!#GP~!#GPI!s+$S!s+$!#G:D!$?p%!#GD$!+-2%S!$?X&!#8R$!$,+$!s3,V!s3%F!$ZO$3faf0!#E~$;W!#A7+c!'9Z-!{[&!sR$1!sR%D!sR03O2SO5!sU5?f2!&'G$5E!sU,Af4O2SO6!#B<4df!&Tn&C!$%s'!'U}%f4Q2Sfe!+h?$Q2[!s1%SO7!#<W0!s<$!':s%!t?+ff5O2SO8O2SO9!}S$8!';0/FN!sI%Q3{!8:D%!#5>$f6Q2[fgf6O2SO!-E2%O:!#<e3!sG$!t|&6Q2HO3SO;!#<q+hf7!#<p3!s:%HF!#5/'fif8O2!'T{4f!u'$<eQO<Q6[fFf9!#8g,!89i$3SO!$<^+!%jT%f:Q2SfGf:O2SO>!vO%!s4$!vL1!2I[$3{Q!5kG$!vS0!1>6$O!$<s%O?f!#c?1!sF$Q43!vI&<Q2[fIf<O2SO!1fU%O@!vI4!sG$!ty&<!u3&A!vI,Jf=!vI4!s:%!sY%!&XU%O!#cS,Kf>O2SOC!%k#4!s?%DeQODQ6[fof?!vY/?!sq&E!vY+!%k7%f@Q2Sfpf@O2SOF!vY%!s4$!vY1!s9$!vY&@!vY2qfAO2SO!&BF%OGf!#@A0!sF%Q3{f!#@<-!%9Q$rfBO2SOH!v`&H!v`4r!-hc+f!&tW%O!1q4'Sfsf!#Cu4!s:%!sY%!#c+%OJ!v`,tfD!%kf6fDO2SOKeQOK!-Ye8!#:V%!%WO1!'ZX'!t5$LQ4I!%W]3SOM!#\i8`!61h'8d!61^-SON!5dI8cO4O4SOO!'XLZ!'QpB!0Ik%OP!%T~$O!111,!-^^X8?!s{'!sx&R!'RC]!t]Fz!'RAC!t]1S!t]~jQ!84^B!/w>$!t]-T!t]H!x4@r!'Ts3!2cW%OU!%[XN!uS/!t>?=9Q4sQOU!'Q4/SOV!%[>f!-d20SOW!}N?!#4H$2O2SOX!0Nc$3{!2Zz$!#3T'?GQ1If9!s?%4!s?/FQ1If;Q3{!2d]$!s?+!#3J$3!#6#%!2[C$OY!%cw%H!/yg$>Q=HQ1j!1P'%O!+C='!s+/SO[!s;2!%\IG!-eQ0SO\f0!#6s+wfFO2SO]O!#^?,S!s:%^!s:/v!s:%_O2QO_QO^fHfFQO]fwf5f;fAfPfY!1OI+!uF$1ifv!s`%EO2SO`O2Q1jfEfGO2!'M<&!$2v~!$2v2A!s+$!$p6%!tq,aQ2[!#CQ$!tn%0!%a9%73fbf1!#b9$!#C;-d!#C;$a!#C;4bf2!sU%!#C;-d!#BM$b!sU5@f3!$-H$=z!sU,B!#BQ$c!#Cj4Af4!#<v-!8P'%!#<s&!#yA%f5Q2S!sk%O2QOc!#<j0!s>$Q?f!#<c/C!zL%dO2SOeQ3{QOd!,Db$!s^&FN!sI%!#C^%!#<f+7Q2[fDf7O2SO!+sN%Of!#<f3D!#C81SfEf8!#<Y3E!/#4+f8!#<Y%!&?c,Ff9O2SOh!$\;4!s?%ieQOiQ6[fjf:!vC/:!sq&j!$\F2f;Q2Sfkf!$7A'!s1&!vL/!s9$!~n&;!#@81l!#C7$!1?>%Ok!45x$!vP,!sF$!#Ce%!vP,=Q2[fmf=O2SO!#hO%Ol!vP4!sG$Q!#C2+Sfnf>!vP4!s:%!uK%!$AF%Om!vP,of?O2SOn!$\m4!s?%oeQOoQ6[fqf@!vP/@!sq&p!$\x2fAQ2Sfr!#Bq$Q2[!s1'!vP/r!#B~%Q!1|\$!vP0s!#C#$!$Mn%Oq!8[x-QFN!sF%!#CU%!vP,CQ2[ftfCO2SO!#jE%Or!vP4!sG$Q!#Bz+Sfu!/\Q$!vP0!s:%!uK%D!u]&!%C\&O`!$]74!#4d$teQOt!#9#>!#Bs,!#B/[!#AWG!#?K~!#A&$!#B41!#<lv!vh@!#<_+5!#<_:7!#<_/!#;Uf!#;R-TfGO2SOu!#;>-w!s:%v!s:/x!s:%wO2QOvQOwfJfGQOufT!#;R%RfZ!#;R4SQ!#<?$jfFfI!#;I~!#;I;!%+M0!th,>Q2[f>!,@s$Q1jf1!#@$%73!#Wu$QNr!#:r+O7!#:i4cf3!sL%!#:i-e!#A9-!sR,!#:f$>QQH|QOe!sD06!s[&Q6fQHH!#40'!%~e%f6Q2Sff!#:;$Q2[!s1%SOx!#430!s<$QHK!#4+/g!#:E$y!#4+%yf7!#4+0!sF$!#:s%!#4++8Q2[fh!#Bn$!#iy%O!#iy3!sG%Q!#:M+Sfif9!#4+3!s:%O!$XU'!#:J%!'Xb4!#Vz${eQO{Q6!#VM%!#7F+!#mA0!77K%jf<Q2!#U{%O2QO!'H}1!#V;$!#7=$<!#7=1J!#:+$|!v7&|f!$B#1!#VD$!#:Z$!v7,>QO!0mA$QOC!v-4Kf>O2Q!#:'+SfLf?!v-4!s:%OE!v-,Mf@!7C<$!v-0!s<$SO}eQO}Q6!#9m%!v-,!+g~1!-e>%fB!#U&$!%dV$O!'Rs1!#9a&Q!2+X$!v-,O!'RN%OrfC!u}1!#9X$!#:/$!u},DQ2[!#9M$SO!&`F%O!&`F4!#9n$O!%V?,vfE!v-4v!'qr,!&ZB$SP!2GP&O]fw!v52!#I+$P1eQP1QOWQ!#IJ0xfHO2SP2!#4b-U!s:%3!s:/y!s:%4O2QP4QP3fIfHQP2fx!#4v%Qf[!#4v4wQ!#5c$jfGfH!#4v~!#4v<!&;7/!th,bQ2[!#HT$!tn%!&4$&!%9@%j!4;?%P!&5y$IQ!3:c&AQO6O2SP!'T_%P6Q1ifdQObO2SP!#30%!-@M+!so%!sW$!-}#+Q1jf4!s;%9!%:2+!sc;4O2SP!%;q,P9!sf%7O2SP;!tT&;!%nA,D!,uR%P5QP!%7'%P8QP:O2g03XGSP<f5f6f3Q73!#Kg%P=QLMQ=zQO!&OX/SP>!sJ%!tQ$?QLMQH|!{e'!&Q`1SP@Q73!#KY%PAQ>qQ?!$om&O!$o?1SPBQ6!#Jk&PCQ6fQO;!}M+!&y0%f7Q2!#J0%O2!si$!{<'SPDQ6j!#Jl%PE!}S&!s3$!#ha0Ef8O2SP!#aY%PGf8!|{,SPHQFN!sI'!#7h&!}e,9QO!6=;%Oh!}\0SPJQFS!#Jk%PK!#7L+O!'9r-SPLQFY!#gC%PMQOj!sL'?f!sK-!-BQ%!#g-%POeSPPQPOQ6!#JT&PQ!v<$A!v<+m!v<&=Q2!#It%O2QO!%`c-PRQ6j!#JX%PS!v<&=O!#7q0nf>O2SP!$%U%PTf!$%T,SPUQFN!sI'V!#7j$!v9-?QO!4ma%On!v92WQFS!#JT%PX!#7W+OF!v90YQFY!#f{%PZQO!+p2&OGfq!sK,!%:Z&!#ff$P\eSP]QP\Q6!#J=&P^!v9$I!v9+!$R{%fCQ2!#I]%O2QO!%g9-P_Q6j!#JA%P`!v9&C!v9/O!&W=%O~!9$E$!s_'aQFN!#7d%Pb!#7u%!v0,EQ!#WW$JQO`!v02cQF!#7j%SPdQ!#7L'2S!#7<$!v60eQFY!#7S&!#:R&!vX%!v@'w!$S$+SPg!v@&!#E7$PheSPiQPhQ1!2DIV!%<B,!2CmDQ1>QIS!2CP1f0fIf\O!,{+$dQ!2C3%!#89~!#893!&LD/SPjQP=QP>QP?QP@QPAQPBQPCQPDQPEQPHQPIQPJQPKQPLQPMQPNQ!}4%PQQPRQPSQPUQPVQPWQPXQPYQPZQP[Q!zE%P^QP_QP`QPaQPbQPcQPdQPeQPfQPgQ!wO+1!-rMV5!28Q+!-rMJSPk!t=&AS!-rD7SPlf0fLfK!-+U+Q1JfJ!-r9'!wo~!woBO5QP<f6f4f3Q!wz~!wzIPkQ!vH$JfL!#E5$!vH'KfI!vH~!vHKO4Q1ifcQO!:8s$6Q!&0`'!#Rc$!&0K$ifdQOaO2f2O6i4U2E!$M-$Ui4V2E!$M,$Vi4W2E!$M+$Wi4X1!$+&$!&@,$!%T|$!&BiM!sb$!&Bc-QM!#?U$Y5f1fJ!%Sa%!%S6LMBQMCQMDQ!%R<7MFQMGQMHQMIQMJQMKQMLQMMQMNQMOQ!%OX$MRQMSQMTQMUQMVQMWQMXQMYQMZQM[Q!%Lt$M^QM_QM`QMbQ!%Kai!%k^f!%Ka,!#qDY59!9#K&eO!2Hq'Pm!#ZtB;NQPm!+Bl+!&_]h>k!'j#%=uQ={!#4G'!s+5!#Z,<`f0QMgQ!%MU%fgfUfPfOfVO9p!}U&I!$nw$ff!&?>%!%M`~!%M`o!|$~!|$p!{z=!$]-6!%}i%1QLs!'rNDO!&_qC!20~,?d!&_GZG:Q1IQ;WQ<!#kf%DWQ3{f!3AI&SPn!zNAf0!z?+Pp+01O!0s$&!#Dk'f!$si$f!%'g$!zC~!zCsO4!+1[0!s+$!3`%,SQ!&S9,HO2SP!+wG$PpQ!&S0,1ifRQ2[fRQ!sE'qO!&S7,PpQ!&R},!sB&!tN$!&R}H!%p0+>!'js$!&Rc,1ifNQ2[fN!sB&!t&+!&Rc&!s2$3i4Y4Hj6!$ah$Y!ub,!&R\&pB0!s>$!&RVD46!1,6C!&R&74!&FX$^QKt!2/A1@uO!%jA$!2/>,!&J1&QQ1WQKsf!-D1&!sw0!,YL%!-_b+3!sL%4!x;%Ei4Z2!&&#%Z!s^,!6_E55!t+&!6_E%i4[1j!s]$!{$%f!s+$F!si,!-FTU!ud&Df`fbfJO!6^s2Bh!uz5Bk!uz-E=!uz7!-G,9!0?%&!-_N,3W!s+$X!s+$!xW$3!v2/F!ts%!5ns,!-$?<!5m;+P!#a?%P!&6+'!-$?=A!-$?'P!%$Z$40Q!-$4'!s9%!{<%!-$44A!-$4GA!-$4'PtO2Q!s'$!vq2:Lf4O!5px0\!t>$O!sp,cQ9Af6!&Lt'P!#oL%P!-hg%!wM2!vuA!5p88!4;y3ZfYO4O2SPvO3SPw!w=6bg03ZgSPx!8#E$O3SP!6|b$P!%GK%P!-0:8!uN0Pxf4!8%t$!sa%!-0C2OO2SP!#]|&P!-0F0!sm+d!28k%P!4P8,dQPxf5f4f3O3SP~!s_&P}!wp,!,Yi,eQPx!:_P%!tV%Q0O2Q!s'$!{g54O6SQ1!ww0`Q8wQ!-$@0Px!:\~%!-2-%SQ!u/&Q2!-$D$!w{Ki4\4e2_2pB014\i4]4e2_1!s4$!#Cp$Of!86N$3!xC,!wv<\LSQ3!wv+Q!-3Q$Q!%^t%Q5!wvEQ3!wv0Q6!wv'!wk+!s9%!w,+!wZ1Q3!wZ+Q7!wZCQ3!wZ18O2Q!s'%!wDDQ3!wD3!-6|%Q9!wDQ!w<%!w4838!w4C^1SQ:!w4,!8QC$Q!#r0%Q<!w4F:!w41=!w45=!w4?:!w4,>!w4D:!w41?O2Q!s'%!w4E:!w43!$L=%Q@!w4~!w43_VSQA!w4,B!tX%!1qn%QC!w4FA!w41D!w45D!w4?A!w4,E!w4DA!w41FO2Q!s'%!w4EA!w43G!w4&G!w4l1^Q1<!s%$!#8p<\f[O4O2SQHO3SQI!w\6dg03a;SQJ!vv%f1O4SQ!8Ft$Q!,_|%QL!w^7!vJ2J!vw%!:n/$O2SQM!w`'!sX%B!s;$!'CH%Q!sD%!w>+>6!sr,fQQJ!w>%f3O4SQO!sP&>6!sU+!w22J!:q9+!tI%PO2Q!s'$!#=]2b!#8g$Q!x,0!-4y5QJ!:ni+!x/'!'A<%QR!-5#$!#8iL^2e!#8g$!#UE$!-}3$!8=$$K!8=L%0O4!x='>Q1<Q!wp<b`SQS!wp/!-Kd$Q!7q+%QU!wpFS!wp3V!wp'!we,V!we?S!we/W!weDS!we3XO2Q!s'%!wOES!wO5!0O`%QY!wOQ!wC-M!s+$L!wI3n0112201!-L&$D11!6HfG1!6Hf82!6Hf0f0f=f;f:f9!8B}$3Uf4f0f3O7i4_3E!-P`$4_!/,67!#I%$V!#J--=Q1Cf9!-No/QfSf;O3SQZ!-Q$~!-Q$Q!9Oh5QZ!-hB;{!5ln[QfSf:!5lnN!/$'$Dq!sf$!5he'y!-J[6UfWf?!-J[0!-UG1f2!w9~!w9ef2!-`r;>!w8Y<E!w0N!#:11Tf!4V?$Q[O3Q!-YM$2!/#0$!-IR>Dw!-IJ/!wG$A!uM0!-B{,!-Da-!3L~%Q!:_x-Q]!'%%+Q!:_s$Q^O!-IR+Q^O2SQ_Q2Sf0!s3&!$y{$1gQQ_Q!s3'!-IR5!sm$2[!s]&O!-Da8Q\O2SQa!tR-aO1SQbO2SQcO2Q1vQQb!-IRCQc!sF%!-IR'!s7%O!-IRY!zg~!zgE!x51!~6-[f]fDO3!zdP!//t/!-[?$:;O2SQ!/#q%Qd!1933!-K_;Zf\!tN$!-K_-!z:$D!z+9!8QT%Q!0Xy,SQf!xX-f!s9%g!z++3QQgO2SQhQ2Sf2!s3&i!z++hQ!s3'!z+4!s`%!{J%Qg!z+=eO2SQj!tR-jO1SQkO2SQl!z+&k!z+=3!t9&l!z+'!t@'l!z+J!#5Y~!#5YKQ1Df\f^fEO3SQ!7#v3!vy2HQ2g!4d#$O!0eI;!sY3!#B+$!z`5!#5T2Yf!4ay$QnO3Q:IQ1!-]Z0^f`fG!-]Z8`fb!-]u+!#8-0!0grEg!0er%!uGM7!uG:!#bQ$!|m$_!#DK%B!uH$!&9b%Qo!0:D&!/9`;!uJ+bfdfKO!-ZM>!u@7;!u@Nf`f!4bj$Q!-lt+aQ!#]/-h!0^H%Q!5]/,hf!#Kf%SQ!$W}%Qrf`!uL4!#353efgfN!#351!u87<!-CX$O2Q:dO3fXfQf>f=fbf<!-Tl'!'mO&@8O2SQ!2gq%Qs!$9u$!sX$4f!$Of$!sX'4QC!$5i%C`!$$i$!'7J=!/;0-@QBbQBcQ!0h3;@f@f5!sB/0!/9tN!uh$?f!wK$t!uk$;b!0fF,Qt!4=E0!0fC8gf@f5!vR&;!/:[$B!$Kc'HfhO3SQu!-Dg&!0ex-g!4cA%Qv!49T/8w!49Q'Q!+ZA%Qw!49I;2g!4aS$!49A,Qv!t3$!#Nd&!sk-!'3`-3}!tM%Q!0]&'C!0e/,QvfC!'3='J!2_>%!sA+8!#V;$Q2g!4^-$Q1!0['8!$zbT!vw$3RO2SQxO3SQ!84`&84Q4JO!30T&SQz!si&!s/+!sr+!sY+4GQ4X!sY-{!sY'{!'T>-!,UDBd!&z=/!'~$0!$|3'6!${_%!$`SC!0fiPxQC3!0]%=z!$x&C4sQ!7yH'!'eFFC4!sHCBz!sHC!%;'9;N!&|k;CQ8F!,~7^FQ4~O7SQ|!sgZ!,N-9;O6SQ}!$}eD6!w&/!tQq<O6SQ~QA!4Za-!0_z&O!'WBi2!47d5i4`4__p!'O\$`!~,F0Q1If6!0`V&f!%Q]%f1!:&a$O2Q1J!s3$2SR0Q@n!'kE+H|Q8!-h/%IQ?!,Jy$R1Q!312&!30T$R!sF%f@!#49$9O2SR!#4J%8NQ?LO2!$3P=!$3bN!$fi;!s+$cpB114`!%c>$I!/`Z$1Jf>QBKO2QDYQ1J!1J9$Q3{!4jI$f=QBKfHQ?Vf3Q8wQ?V!sR$f4fTfUfVfX!uW$!$yO$di4a!%_D$!+,g$4ai4b!s7&!$=0$bi4c3z!+w>$4cpB213g!49tP!/G>i!#?;'_fafHO3SR4!#FX/!#C736!#H[$!#A50]f\O4O2SR5O3fRfKf8f7f\f6!#>t'8QB!#`w%B2!$UP%!#>t;f9!#>3L!:\V$QB!4PC,f8f^!#>$B!9BX$QQp!/T[$l!#=y+aO3SR6!#=y4f<fb!#=o0QsQC[O2SR!&=C%R7!'K;%R8!#=r4f;fa!#=k&f!#eV$!#=j&!sf-!#=j,SR9!#<u4Q!#<f>RQ!:IV+R:!sE&R:!#;g-SR;!#;f'!1Z9D!#8nx??!#6Z]??!1ZPa5;!#6}1SR<!$AK_B!,\W9KaQDkQ;WQ40Q5EQ=!1rn%IQH!'\5$!0oo&5!%Gz%1IQ=zQ5GO2SR!'zX%SR>!$B-R!#5>$!#5+$@Q:!$|V%:!'='%R?Q:sQ:qf?Q8w!4w~'R@fL!5>d%!0p-%i4d!#4[$!#4N%!&xL$afb!#4B,b!#4NE!#4H/!$2%72!$2%%!/S`4!$48cTfV!82G$b!#YJ1>!#V%7!#V+00!#V+~!#V+':2!#cf:QDxO3Q<E!sU$\Q:4!#TU/:>!#TM8!ss;!/d]/!$4-$:!z#$!0gO%RA!/d]$SRB!yW$!#SU>Qm!#SM<!;<}8QPv!tM+[Q8w!1N$&SR!$sD%RC!1Mg'!#RS:R4!#RK?f!738$R5O3fQfJf3f2f\!/$2/?!$c_%?n!$m/%!#9t<4!#9tM3!#9t43!#9tE4!#9t1!#9g77fbO3Q!#9C76!#9C,7Q!#8xC!#8D~!#8DF??Q8C!#J4^C!'?_$R!1]z+!#7\~!#7\%=z!-IN%QGDQ!#71`;Q:sO2QR?!#6s$f:QR@fK!#6s0!#6h_!1Yj-!#D2]Yf[!7<Q$!$CD/=oO!$CD3:C!$CD,RBf!/d{f!$Cz>!9@d%!/|L2!s^%!sX8!$Ft%3U!sV'213Wp!$KQ+Y!#^8%9\g03dESRE!/dm/e1!/dm2n0112R01!6eP8f2!wW%3Zi4e2R!#I\$!73R&!$Cv&9\f3Q9EQ1LfLf1O2SRFO3O2SR!$1,%RG!$n[$!s^31LfLQ!$AI%R!%WD%RH!sR&!v$,4^i4f2e!$=h$f!s>$!$=h5!xF&!74?2!7%j@!7S=k!t5Au!t5n!7S=L9C!7S=D9C!7S=_5eO3Q9FQ9HQ9JQ!7&K?!6n8@!wOm!t5@u!t5~!s1%Q!6xg&!;KqL!x>L!tBC!;JCM!uUc!;I{M!yt]!6rT61P4SRIQ12!;Pk$RJ!s<&_SRKf1g01R3SRLQ9]O1SRMQRLQ9^O1SRNO3!#4B$O!#3n%O!6ro@!/qS@!zmc!0ag_!tT%i!tTe!0ac5RIQ!vq$QRKQ<!v]%jO1SRP!s1$lO1SRQ!vh'!$=&%RR!04L%RS!#Fi,!04LV!uFN!0au5!u16tO1SRT!s1$vO1SRU!u1'!'l]%RV!3YRj{Q2HQ1wf5Q2nO2SRWO!;]Y&4Q2pO2SRXQ!;\~8RWQR!0\o$!+-H2!#wG/!5_o~!u7/:!u7&Y!u7+9!u7&Z!u7;YQRZ!u7c!0dC4!x=5:!~O$[!s1$:O1SR\!x='!%`-%R]!06h%R^!#OW=!3Y>C!v%';!v%&_!v%+:!v%&`!v%;_QR`!v%M!2A-0!ul;DO1SRa!s1$FO1SRb!ul'!&QE%Rc!3Y1P!uU'<!s:$>Q6BQ2mf2O1f!1b%1O2SRd!ur+;!sU0!;f;5O2SRe!v7;dQRe!v78!2Bs5g!#\+$SRfQ!24Z/g!3Mu$!+8{01g!47x$!+8c2!ua0!s:%>f!1w]'{Q2!5Wl$RgQ1i!7[>%f9!ti1!s63O2SRh!v-+B!sz88O2SRiQ1i!7\X%f8!sz28!sz5j!vS;hQRjO!$2B6!0j<6!yP6[O1SRk!s1$]O1SRl!yP'!$nH%Rm!3Za/4g3CeqpB114g!+:p'1g!+QF$SR!2Dv%Ri!w\0Rg!wV2!u}$;O2SRof0O3SRp!w]<F!va,i!7\l%f<!v>5q!w:+E!w2&RoQ1i!7]'%f;!sX5r!vp;qQRr!vp9;!0b&+f!vp=pO1!s-$r!#}0%2SR!$,3%Rsfe!vj/h3C!<Eo$4h!vj,!v:$:O2SR!+>E%Rt!vk&Rp!va3=!{:%SRu!v^<IQ1if?!$x_&RvO2SRw!vI&H!vz/!/`H%Rxf>!vK5!;kV$SRz!vN6vQRy!vN9!2>2/!vN;;B!vN%;@!vN,!3fo%R{fh!u,%|!vQ'i4Chi!v_$4i!vR2<O2SR}!+4~$R~!v/<HQRxO2SS0O2SS1!v$&GQ1i!/h3%O2SS2!ue%S3!ue5S0QS!+Fx9;kO3Q2=Q!v~%S!;qG$SS!sR$!+Fg1!t['JQ1i!/a#%O2SS5O2SS6Q1vQRv!sd&7!+Fx6!se'LQ1if!,Y`&SS8O2SS9!uI&KQ1if!,Y7&SS:!sv&;!+GBGwfMQ1if!,Y=%S<O2SS=QS!;QP$S>!ur5!/]^/!xY<~O1SS?!s1$|O1SS@!x_&S!#ed%SA!2Ay%S!#ed-C!xW+!ur+S:O2SSC!w-$5!uP&DO2SSE!+Ga=S8QS!5#O$!/\sB>Q1>fMQS!5`B'if!,H&%SFfN!+D`E!sM%!+D`jSSGQS>!/Yx0S8fkO3SSH!+G7COQ1i!8c@&SI!uH,!'HU%SJf!5LFF!sM%!uHmK!z26NQSFO2SSLQS=!wn$!/W5/SLfmO3SS!-Go%Q1wfOQSI!/Ug$SSN!'jk&wfPQSJO2SS!1JV$!sc%O!/W4/!z`;DS!#4;$1Lfxf]O2SSP!#4D'S!&x3%SQ!-zf%SR!#hn-SSSQ!tS+!tI&IQ1JQ1wfRQ1if!5\R&SSTQ!sr-0O2SSU!#{B'SVQ@5!~@,QQ1if!7]='SWO2SSX!{]$O!{]&Y!+Fv0SX!#5X$SZ!s7'Y!s7&[O2!sM,!|U&T!+D/&S\!s?'vQSW!;|l$!s?%]!u=,SQ1i!/$Y'!vb=Q!vb+yf^O2SS^!vb,_O2SS`!uq$_!tM$SSa!+GP-!un'TQ1if!+xF&SSb!t]+c!tv-b!tv/d!%[f&wQ@[Q1i!#av+|faO2SSeO2SSf!sy+g!wh0WQ1i!%4S'!wZ%hQ!6zy&VQ1if!$k%&O2SSi!wu&D!380<6Q27Q2rO2SSj!&aJ'!s7$!%Si$!u1$!#jq-SS!,w\/Q2r!'I53S!,w]02!,-11SSm!|Z'!s%-!6T0~!6T0T!6xM+0Q1!8wZ'O3SSnQ!6xX-!8t['!sE'o!&5F&!t,@So!sl-}!6TR&J!5Rl$Sp!6TW~!6TW1wf2Q1i!;;S,w!8t^&!#6t$qO2SS!$L%%SrQ1wf6Q1i!8$>%!s$%!$7VRf0fRf!74d+p+01D!#Aw%Ss!s=2i!s=%tfSf]fNfOO8SS!%<H$d!s+$!+{XA!~[<@Z!~[%Se!~R,vg03f]SSwQ@ZQSeQSg!|E<SjQSkQSlQ!{18!$1m4:v!+s~:GQ:x!+s~>!{rF!2b\R!z5&yQSpO3!3<i3AO1O3SSx!{-'!3<i0!tQj!/M/%!|T2}Q!9?D0;UO6SSy!$2iZ!+sPD5!7'IH!+~p$!+s}+SzO7SS{!tfx{!,$'0B!t9$|!#4z_!w3%SnO4SS}!#4KFnQ59Q!xp+!%Pca!9&^@^!#I|%3Q!#3p$~!#;q+!#>@0~!#</&T0Q1IQ=GQ1Jf3!$?N%!6$-,!0:u%I!#9r%S!#:g%S!#SM&!#~b7!#4gNSf\f]QSsQStf7f8fNfO!3VcF!#4@&g03hNST1!uz->Q1wQ!+cM/!1CJ%T!s'$!&D<$!sH%iQT!%Lc&Q1jf0Q2}O2ST4!%jF$012LQ2}!#4d0!#=w$vO2ST5!#=w,!s7$6!#=z&}!#=z1T7!#=z0v!#=z3T8!#=z0}!#=z1T9!#6/A!%e1>!z\?;6!&K7+Sn!95j&!#4p&RJO3ST:QT:!#3O-!+6iSw!3Il%T!-q8$wf0Q1i!925'Q1jQ2}!uj$!%n_%!yQ+f0!#:_/F!$[O$ST!/YR0Ff!9,l%ST=!yQMpB!,7E+O4ST>O5!$%/$3O!s+$!3ERBC!+wjC!1,+@S!3pX0b!#QU$!%Lf2F!$,L,S!$,L3ST?!sz%!$<x%!2b@4!wn%!$/T,4i!tN&R}!3_y$T@!tQ'!#Y'&!#Xn$:u!#K1$TA!#X]7:u!#f38!#X]0:o!sk&B!#X]4!#XA$;l!sH&C!#XA5!#W}$;!#\v%TD!#WlFS=Q;tO4O2STE!tm5@FO3Q!#Vf<!#V[$;i!t?&FO2STG!#V[@;y!#V[Mf!sD%>fD!#VOF!sL%!6BNjSTHQTE!#VN0;tfkO3STI!u1,!#TR4SLQ1wfMfCO2STJ!#TQ-SM!#R[3!~P'Pf!v[$KfoO3Q!#S:1TL!sN,OfE!#Tz%TM!sp&TKQ!#Rn$!#RR$TK!wT&N!#RR&!#RD'T!6'J$STO!#:D$!#R--1wfQfGO2STP!#P?,TQ!sN$!#QB&1wfRfHO2STRO2STSO2f0Q!#P|-1wfTfJO2STT!sl/U!#Q,%!#P^'!#PF-!#{;%TV!#P>C!#7n,!$gTK!9o8,:xO!4pi4STW!#Fm~8K!#@]/!#FOr!#B1&!#GNw!$g;%JO4STX!#ES$TY!#G>$TZ!#EVZxQ;1!$C/D!#SG-z!$cFu!yT;!{/+8g!#D:91w!#lx$!6%H+!sJ0g!#DE$!s:&If9Q1Jf6f8O2ST!#\J&J!&7&%T\QT[O2f<!#DE=!#DKI!s+$!$DA,!#Se&]Q1i!:3Z%O2Q1wQStQ1iQSs!#[$&T!#~0%T]Q1wf\!1,1$!s9$fSQSsO2ST^fRf\!#EJ%Sf]f7f8fKfNfOO!#>}MQSvQ!#R:Q!wk<!}h~!#QW-8J!#QW$!}s1ST_!z{C!#PCD!5~RV!}A&!}>&`!t[&a!}>]SzO7ST!4{ZC!#Of-!}A~!}A=1w!&AH%Tc!#9J-dQT!,+i+!,O~%Te!}/14!}/%fO2Q5F!|v|2HQ!|U$3{QT]!#OP%STgQ!|H$!#Np2!|HU!#H9~!#H97TG!#H9$!#GTV!sR3!t5%4i!sP,4!$<I$^QR!%o0%!#}Q1!#}=:;lO2SThQ!#|M6;l!#|M70!#|M&!#{a&p!#{Y&!#{A::oO2STiQ!#zs6:o!#zs7!#I<-ThQ!#zh<;iO2STjQ!#zL=;tO2STkQ!#ywHTJ!#yc&Tl!#I1S!t?&yO2STmQSDO2STn!#I1=;t!#xf8SGQTl!#GL&!#vgFf!2EW$>fF!#vQF!sL%!#IJlo!#vP6f!ut$p!#vO7TpfmO3STqQ!#H?/!#tu9TR!#td$!#tZ,Tr!#tZ+TPO2STsQ!#t>2Ts!#5'%tQ!#t06TR!#5L'uQ!#sr/fIO2QS_O2STvQ!#s'5T!#tj'TwQ!#r\'!#r52fM!#r,%TxQ!#qmE!#=:3!#7g5!#HU2!:8^,OL!#HU5!%/}7!3AF$cO4f5Q4bO4!#>&sAQ!#e2/!#<B%!#=Ut!t6%!#fo+!3OzF!#H1\n!#H1G!#Ho=!2em-!#>2i!&j}I!zy+Df4!#HL4D!#^U$!9`w$ST{!#>=+2f6!#HC,8Q?K!|T$f:!s0$!#>8e!&kS3!#H0'fSO2Q!#Gm1Q1i!:lA%!#Gu+]QStO2ST|Q!#Gx1EfH!#Gv~!#Gv-!}S:!:Hp'W!%;d,IO3!}^K!'m++?_!:B7,9!-9d/!}uE!}/|!3Z'P!#Gz,AP!{_R!&?k-!#8$$!;4y%!zk13!zk&f5!zKF`f0QTgfR!yA'!&6'%!#Dk~!#Dk^n!#Dk\Q!#e34TiQ!#e$6:o!#e$%ST}!#Bm?!#dx6TjQ!#dm7TkQ!#dbHTJ!#db'~!#BWSTmQTFO2SU0!#BL@!#dW7THQT~!#BL&!#be-!#@g4TpQ!#b\0!#@Q1TL!s51rQ@5QTsQ!#an+TtQ!#a`&TuQ!#aA$TvQ!#a,%TwQ!#`f'!$2m$SfO2SU!3Fh&TxQ!#`a9!#qE-!#4Z-;9Q;?Q!$&@O!#5\-U1!t4G!%?D;!#ao4!7|Q'!#@\6U!,vnD!#@S'!7Xx+!'F2'U!3#9C!#VfD!6wrD!2}`DT!5R2Z4zQ!3-kG!7xmG!#~,,SU3!#?Wa!%E:5!xc<!#7:%vQ;=!#`~-IQDWf5O2SU4!s3&7O2SU5!#VW$T\O2SU6!'A<$!s3%7Q1IQ!7x['!#UY%U8!#?]]!%DA5f0QT|QT^Q3{QS!-[o%3{!#`[&!#?:,7feff!#VfT!#~U0!#~9$T3Q!#}w0H!|s0T5QT7QT8QT9!~5<!|m&!#|`e;!5pZ'u!#|RTSU9!uV1;!uV$;Q1j!$#&&!#|>2SU:Q!#{j\!#<g~!#<g5U0!#ZT~4h!sJ:h!sJ-!',3$^QRn!,v-8!#YY$VO2Q1vQ:!#s$$O2Q:a!$bk5b!#=Y$!sZ&U!sZ&V!sZ'!#YX7:!%s=%:U!sM&!#Y]9:g!sN&e!sN0!#>1>:uQ:!3pr$U!2Q<5!6{Z/!$]J;iO1SU<!s1$kO1SU!026$2SU!,0o%U>!4i,%U?!#>{:!u6&e!u6&c!#3q'@!#?3=:gQ:!$fr$!6|<A;f!#Y/:QU;!6yT&:h!#[&=;h!sh<T}!6v90:o!6v9,;lfhO3SUA!#?w%;i!}_,;i!%c9/!$XF;oO1SUB!s1$qO1SUC!v}'!4&{%UD!%c_5!t@3IQ1JQ;tQ!s[-!,p11TmQTF!#Z]1m!#Q`-TF!s4$!#Ze-Tk!sG0D!#9]'1JQTJ!uI<A[!$Cn$>Y!$Cn'U!&N>%UEQ;tO2!#[74p!#S=1vQTp!#:y,!#C6'!%Uu%SUF!un,TPf!'+C'TK!um+D!#8%A1!#A|?!#Ai+T!#P^'SU!7s|&!s/+:y!s/'w!%da;!#rLXTY!#O]0;!$>K{g!%\f$!#5S%IQ@n!#>]%HQUH!#V1+!4me$!:B%+Q1w!'X^$O!$=y:!$=sFJfTQ@W!$<v+{!&7~$SUIfKfUfCfFfG!&i-&p!#:k9!zH<?U!zH%B!;t]%O2QSwQ?UQBJQUF!y6T!xm5!yH+84!$Jr-!$K64v!#HF5!y;R!#H$E!$J1a4}O3!$'xbT`!#WTG!$I@D!#wg,!#H&c!{i=Td!#460c!#460Te!{|+1J!'LN$Q!#w>%Q!#GN_!{g/KfTfUQ@WQUIf5f6!{Z&;!{ZB!$FM4?RQ?OO2SUJQ1wQUJ!#G%3!#FuFU9QU:f0QT2QK|!$?-%!#DtG!#DhU!6xeX!#Dh'@!wb%!6xe-U?!%GY7!#E+Ng!#D`9!3'D$E!#@:&!$sB3?!s:$>QRfQ2mf5O1f5!$v&3UKO!$z%&>!sU04O1f4!sU5L!#Df'!#AQ0UKQUL!#y/9!&'g-!#5n:>5!#5n%3!#=8+!,^Z%UM!&+/-e!%HN'!22KuR^!%LNg!22KcRS!tV8!2Jl{!%D3b!%=Sh!tTc!%=SA=^QRPQ!%=C'U!+lE%U!7vQ&U!7vQa!u6O!%=CA=^QRTQ!%=3'U!0$z%UP!%=3i<QQ1vQ<S!~''<T!}m4!%7E/0!%<Y~=Q<V!t]$!%>N'<Y!t]_!%<#@=^QR[Q!%;o'U!$u1%UQ!%;o%UR!v|-!%;oR<]!u?$_!u?+`!u?I!%;=A=^QRaQ!%;,'U!1D_%US!%;,O<c!tk$!%:/'<f!#V+5!5lZ5<hQ1vQ1i!0K>$!#V69<i!sK&?f6!sK+!#V43<j!tQ$r!#V+<<m!tc6!%8%@=^QRkQ!%7q'U!+qC%UT!$^~%UU!v?-!#U[/<p!u'&!4We$!#UY&V!#BN$<sQ<tQ<uQ<wQ<xQ!7kg'!7k^$!7kH,!ta8U<Q!#W>+!,i:%UW!2q%5!7k=7=2Q!s[-!#S?1BC!vd${!u#$SUX!#SJ&!4JW%^QUX!#S?3BA!#R'1=4!#R',!tC&R!v|:LQ@=O1SUY!s1$;O1SUZ!uQ'!7}k%U[Q=OO!#SM0f?fJ!#SK3=S!#SK3=!3H;,1ifMfB!$/l$Q!'Yg&L!'O0$!#SL'!$b1:=<Q=Af0fGfPQ?OQ?RfFfQfBfC!7G'6pB!#Nm?=^QUBQ!#XJ&g03hhQ;oQ;qQ=U!#Tu_=5!#NS<!-h#,!$rcW!#mR9<8!7g7^=BQ!7GEw=;!$T@T!7f~D!7fQH!$o=~!$o=%!~{$!2`O$Cy!}A%ABQR!-KZ-Q=@!};/!|E'5!$0R-Q!$FV$=!+Cg%=?!#4U%!#OJaGfPfQfF!|5&BfC!tD$!$o$A!$l:y!+73$!7L5+!$knSi!$kn%U\QU\!$kP3!uY$!#PFB!#P8S!2pi`UV!2pi4UU!#P8I!7IK~!7IK,UR!#L{~!#L{LUO!#L{~!#L{'>Q1!3F=+!%hyb!3F=l!tXc!#M'A?q!#M'0!$<,%U]!#M'&!%[~-!3FCZ!u:N!#M/A?q!#M/0!2mg%U_!7H@`z!#7,$!$KX2jf3Q2xO2Q2z!#X%8!uM7!3Fs]1!7E#&xO2SU`!tc;8!tc%U`!tcO!#M+@?q!#M+0!2p,%Ua!#M+&!7N<-!3GU81!7G4-!&m%$2vO2SUcO2SUdO2SUe!uH=UdO2QU!%^O9!3HAJ!uH3LQ=|O1SUf!s1$~O1SUg!uX'!#mK%Uh!3H\11!7C#-Q2[f8!u=&!&im$!u7%!%_j-!7C/-Q2[f9!sV&j!sV+!%[U1!7C7-Q!1zF$!sW$kO2SUlO2SUm!s]-!#M4/!vX5!2<@'[f<!sn$O2SU!<6^%BQUnO2SU!5l0$Up!#MpS?q!#Mp0!1:F%Uq!#Mp&r!#Mp71!7CN-Q!23t$!uX$s!v1+SU!-rT?!u2$lO2QU!=x1$!7CVWQ2[f>!v2+uQ!7A+G!sN&!7A+c!-od&Up!5HB0Uo!7C@WQ2[f?!uB+v!uBJv!uBq!wl5D!tl,=!tl+wO2SUx!z[%Uw!&g~'!$$@,Ux!7CZ2Uu!7CZ4UvO!-r3-!7CZ'Q2[f@!yh&yO2SUzO2SU{!3F95!{22!#TA/!,,&%U|!7Cf@Uv!tg0U!-r+-jf!2C1'[fA!t`&}O2SU~O2Q!t0-!#Tn-!%6H$Uy!s/+O!,/k+QU}!%MG+!t#'B!t#%V0O2SV1!#Io0!%6]0[fC!sR&2!,04?!t%%V2O2SV!,oz1Q73!t?&Q>qQT!1yS&2[fD!t%&4!tP3!#J19!3AW:!0Z2$v!+{~-2!1FV$O1SV!=`D&!0Y}'vQ2SfL!yr&Q2[!s2&SV!/Ov1LQ2v!7D$,!sI$7eSV8!#M[-V!,k+%V6!sw'!+8C%!sW&9eQV9!3u+&!+2wS!s+$!$9};!|C&I!-k/,2[!/C'%V:O2SV;!ti$!30@$!sG+3!&E\%6j!&7F&!-tF;!x['!#sA$RSV<!tB,V!,v9+!sG$1!sG$=f0!zv$!zJ'}O2SV>!zM,V!0c'+V!/v\1SV!1~4/QV4!%=r3V!1~55QV!+Gv,!z1%SVAQ73!zy+BQNs!z70E!s?&C!tO3!#[N<73!3LZ'V!+Dv&>~O!3vL0!3Kj&VFO2SVG!t&1HQ6!3Mh+VI!3MF+?O!zX'eQ2S!sk'O2QVF!+,<,VJQ6j!sC%!3MF$VKQ1IQVG!xQ$F!/-y&VL!z?%!#4]%SPO2SV!2Ms$SVNeSVOQVNQ6!{[,PQ!|0+M!|00M!|0-!{4'Q!t_/RQ6j!s@$QV8O3SV!zE-VQO2SVT!ti$Q!sn&SVU!|&&N!st&VeSVWQVV!'ll4!$Ma$!#UAH!+kt%!'tH$!s~$X!#ULAQV7!7M8'!~0$!s>%!}Tr!'}}%7!1hh'UzO2SVZ!+<4'Q:jQU!>0&$!#8M+IQV1!#c1/jfH!s9$!#8>'DQV>QV?QV@QVAQVBQ!zt>VEQ!z6$fI!v9&[!x\,J!x\0J!x\-!s2%SV!;Xy,SV]Q6j!s@$!x\&!5]r,V\O2SV_!x\$\!x\+`!x\&!#7A$SVaeSVbQVa!4,I+S^O2SVc!z[&d!{x,!sE%1Lfz!2]p%Ve!|10V!7tG&Q2[!s3'SV!+<{-VgQ6j!sA%!|<&h!t~-f!#7Z%!'x#&SVi!|D&@W!ss&jeSVkQVj!%$Q<!/ND4|Q1>QQx!7Gg-!s:,IO3SVlQ!7G\/!sf1Vl!7+L24G!7+0%!$W6J!s+%Ke!1P$2!&yb,!7HJF!7+,[!;vFD!~%D6Q!}v+SV!+#C+8IO8SVnO8SVo!t2C!7,#E!7+]^z!&gh^4~!sd-!7Cj-!%0Dd!1E-$!%0JD>Q?EQ?gQT6Q!;nb1!#<J$H!/qx/SVp!1Cp&P!+gk&8P!+CA&T[Q!&v@&1JQOZQ1j!6SR%V!#O@%VqQ1jf:!$A9?!s+;!#hDCpB!1B&&2!1Aj/!%W2%SVrQ3{fP!~2&sQ!0sa$vO2SVtfPQT2fVQK!-+A%QVtO2SVufWf:f<f=f?fHf_fMO@!wM$!7C<,V!#Gp+O!#5E'!+P_$Q@[QV!t-$!'/S%VwQ1jfU!s;$O!7%4'!#D7rU|g03jY!3jq$fAf:!#8r5!#sg:!#8r$V[QV]QV^QV`Q!#7M$VdQVgQVhQViQ!#5a,!%H$G!7;h1!<:%+zO1O2SVx!7;W,H!#55$!s^%\!s^1~Q!7DA$!sC%^!s/']!sL0?ZQ?5O!7;g94ZQ4WO3SVyO3SVz!sK=IO3O3SV{!sB4H!$v,'!s$3!$v=FON!#6~2!7<,g!#5[D!s=:!7W3EI!#4N+!7V^$V|!#6Nd!7V?D!7UKD!7;$D!$iF:~!9eB$V}!sgC!#yhS!7;G$!#yh:!#;3>!7:[$!#y++8!s$3!%A|kB!+nuB?EQH|QT6Q?H!#8^08Q?HQ!7:U4!'01$:O2SV~QR1Q!7:C$?Q!7::0?j!#z$,!79r$2s!#8PQ!#8\S!%'S4JfWQK|O2SW0QVrQVsQ!#8J+VuQK|f8!1RL%Hf_f`fMfE!'/p&Q3{QVw!u+$!#7^w!#xp$!7:2eUt!#xJ5r!#xJI!3j5~!3j5,U!77A8!3j5~!3j57U^!#xJjbQ5nO3SW1!%h926Of0O6SW2!'l&/I!#ay5A{QRMQ!&^6'W!+iR%W3!&^6$!tx3QW1Q!s|FBU!s|14!s|&4!s|`C7!s|1!0cg%W5!s|:1!#{hQ!&dGc!#{hk!tXd!#{hAC}!#{h/W!'rv%W6!#{h%W7pB!#{hb!u:O!#{hAC}!#{h/W!+l,%W8!#{h\2=!/eG%}O2Q2~Q!?6J$!#r#%W!36:%!#m20!4pd$xO2Q32O4O2SW:!#|+~!tu-7!%zk$W;!tx,7!tx&<!tx:!#|>%!4qJ$!?8A&W=!#|HhC}!#|H/W!$si%W>!#|H%W!$si-!#|H82=Q!uE%!?1+$UcO2Q!uC>Ud!uC'U!=Rl%SW@!#|ChC}QUfQ!#|3'W!&KO%W!4r^22!77H&!yH&!u/&iO2!s>&!wV$!38a%!$y71vf?!s^3j!s^%!$:Y$SWCO!$yH7vfA!s_3k!s_%A!s_&!78P,!#|E>2SfCQUn!vd%!#|3%W!=TU$WF!#|38SW!7pk%!#|67C}!#|6/W!&}/%WH!#|6%WI!xr-!$y]0vf@!uK3s!uK%!$>9$SW!+?,$WK!#|>=!u=%l!uG%A!s0$!#|E'SWL!#|H>!$Ej1!4H1/UuQ!4Gy&UvO2SW!&u9-!3#oAV1!'ai$SWNQW!3#E$!2~C@1!3#oE!t_%!tR/WM!tR<i!tR-OQWO!tRM!4C/~2QWF!7W4&WP!#e9%WEfaO3SWQ!#~v>!wp4!4H1,UvQ!4Gy&UzO2SWR!wpN3!vD'SQWS!wpkv!4Gy2WRQ!wp>!tR+TQWT!wp~!wpP!|t5DQUwO2SWU!#3J%!$%40SW!-#5%QWUfcO3SW!0IH'S!$%:,SWX!$#T%2S!$%=%SWY!t3$@!s<,!x5$ZfeO3SW[!#4&%1!#7Y9!$%-,W!3:u%W\!4HL@!$%-&SW]!t[&WZ!tQ$!#k^$SfHQU~O2SW^Q!sy-!/t32vfF!#<}%_!#4o,y!#4o$FQ2!$Y#$W`!%'L0W_!$L?-W`!$W331vfG!#5l$!sN-!t-,}!t-%G!t-&!$Lx/S!#qk%SWa!vK:YQ!$WC'W!9R}%Wb!uh%!s_%!7D@3I!tZ=V4!tZ%J!tZ0!#|]$VCQ73!#z}%!tj$HfEO2!#{B/G!#d-$W!1681!$uM/!#{K=!#qe%!sv&Vc!#{H1!#pN&W!s'$!#V706!#qb'!#rH+@W!#r7/!se&O2QWe!$&k/!s@%Q>a!w=%WfQ3{QW!#re'!#qs$S!#r-$SWgeQWgQ6!#fk&!#uJ+Q!#uJ/Q!#uJ,!s2%SW!-F|0!s=$Q!$'x0W!-Fy%Wh!se'!#u>$R!sh&ieQWi!$'xzV<QV=f0fFQ2vQ73!s-$O2QE~!xR0!$-+%WjO2SWk!xUXe!xU0e!xU2!w0+lO2SWm!xU3!x5&!xU,Sf!xU0!se&O2QW!/7L0!s@%!xU,m!w/$l!xU1T!00v$SWneQWnQ6!x',o!xX,R!xX0R!xX-!wn'!1}F,SWqQ6j!s@$!#z|$Wr!x^-!1iq%Wp!#lZ&Ws!xa&S!sq&teSWuQWtQ!$#0~!$#0,!#nn%CO!3|e$lJQ!?SC'!y#%SW!s'$wQ1vf!${e$SWxf1O3Q4!#3k&Ww!#5h/x!#5h&!sG+!sy%Wd!$d]2fM!#`e02SQD!3&T%Q!z0%y!$B0%f!sq2j!s\&g03lfQ?!#pU,!$$,%WzO2SW{Q2s!#4~%!s7%|Q48Q!$#F$!$9|-!$#?%W}O2SW~!#4}0SX!$:#0V6!$2j3X1!$2j66O2SX!$2m2X3Q73!t>'X!=HS&K!#6X$VT!tG15!|r<73!zz'!tB&T2!|f2A!0-r$!#7A1WoQWqQWrQWsQ!y~%!50D,p+01!4^5%SX6!}-2!sK/C!7T3$SX7!}B0X!8h&&Q2[!s3'SX!2T60!s>%!}M+!t}%X8O2SX9Q3{QX8!#7/1!52R%X:eQX:Q1!,7aaH@!#j'BSX;Q!$9L$HD!x$-[SX<f0!yH,X!x0&=O2fB!#]D%d!ym3W!sK&>O2SX?!#wXz!-Od%7O!+$\&!tN&!+:q'X@Q27O3SXAQXAg01U!$<%%p-!uR%T!s+$<g01UkSXB!sC/00!,=#%O1Q!s@$p-!s7,DkO4SXCO4Q1Jg01VkQ!sc112T!sc<g01WV!#m_'g01X4SXDO4SXEO4SXFO4Q4vg01XRSXG!s{;!sr,YE!#EX'!ui%HQXCQXFQ!sc$!u'/!t_+HQDkQXEg01Z2p-0QDk!#o;%XD!$eG$!x~$T!s+$<g01ZTO4O8O8Q27QX@g01[J!tB-g01\5!t$&@Q27f0O6QW~QW~g01\dQ1>QW~O2O=i4j5lemmapB014jf0g00N\!ww-QV!7RQ&V\O2SXI!$@@+W}O2SX!3<W&X!~;2SXK!#4W0Q!#4W4L!#4W6!5;q$XM!#4W0NQ73!$=1&XO!#4W%L!#D11!$<-%XP!tY3Q!#4i>!$6S'~!'s1%XR!~D&S!~p'RO!8e\8p+01A!'0H$SXT!s\&UO2SXV!tO1WQ6!#5['!#4t+XT!#4`0T!#3t&XU!#4U1T!#4U-XVQ3{QXU!#4J0!#5z%SXXeQXXQ6[fU!#Az$!#>y'V!#>y/V!#>y,!s2%SX!/2S1V!#DS4X!=g>%XY!se'!#>p$!#3c&ZeQXZ!#DSzXIQXKQXLQXNQXOQ!xE>XSQ!w:$!#AK%!uz,S!uz0S!uz-!#A&%X!0qr0!s=$!uz3!0qo%X[!uz1T!sh&\eQX\Q6!#9l'!#D],!5Cs0Ss!#:A,!#9R']!#Dh1s!#:A5!&<$%X]!xr1!zV/E!&q@%X^!s~&_eQX_!#:RX!#~|M!2bB%!&,+$X`!#~qH!7Th%!9c1'Xa!#;_B!#5C&!#Bb%f!0E5&SX!=l8$!#4l$f!$Tr-!;s0'!zy%SXcf@!#;r'!sZ,QX=!#{\|!t=%!=c6$7QW{O2!{;B!$4K:73!#35&!y%'T!#4R$X!1+43T!{i2U!{i0U!{i-!s2%SXd!{i1U!{i6d!z?&d!{i1!#3O&eeQXe!{i$^!{i2T<!{i0T<!{i-!s3&SXf!{i1!s>$!{i3!$F&%Xf!{i=G!&f3$!s{&geQXg!$7RM!$5=$VxQ4GO3!&xB6!$E@=8d!2/o/Xh!2nE+;I!$5>D!|;A2!&5n0!$C7YIQ4x!sd\G8!$CuG!$3^u!$R4%y!%Vhb!t3A{Q59QT:!$4kT!,IE$!<~5'Sx!2iM,!$4p~!$4p:1JQ!9;6$Q1IQ?!,ub$!s0%9!s0$f;Q;;O2!#6J/7!#Rx0W;!#Rq&f6Q!$s}$!%/<B!s+/!$4L[bQG!/4c%!~2/I!7yo$SXi!%xZ&f!5ZI$f[QXiQ2[f!#=+$SXj!3':&QXjO2QGPfAfSfjfXfBfGO!3<Q&!t,2H!t,'kQ1!+^6'[fZ!sz&lO2SX!$s9$!,AF&!,D0F!#8sM!s+$!1'L,27!+rS%Of!'xd&^Q1vfN!#WS+g03mRQ2SQ?V!#9I$?VQ2sg01HP!s9%!s+$|QX0QX1QX3QX4Q!#T|=!#^p1!#F4%SX!4U]&A9!#G41!#EP'oO2SX!5X:0XqQ6!#B:+r!#9|+T!#9|/T!#9|,!#A}&s!#]^,XtQ6j!s@$!#]^$Xu!#8X,s!#8X%s!sk&SXv!#:,%!#:o&weSXxQXwQ6!#BF,y!#HW,^!#HW0^!#:3,!#Av'z!t^/{Q6j!sA%!$Y=$X!0#V,X!,:~%Xz!sm&SX!8|C&!#;$'~eSY0QX~QX;QX<f0QXmfD!#Th7XcO2SY1!#?zyp!z,-!y:ZXnQXqQXrQXtQXuQXvQ!w2%XyQX{QX|QX}Q!ub$!#4V;!#<g7!$K/'?4!$[N&y!$Ky$Y2O3!$LE:?4!8aM??2!s+$3O2!8k/&!$NM57!8bv'Qx!sM>6Q!=MY,QVl!$N$;G!sk1V{!sN:IQ!uP&!s?5!$N$8!#?vL4c!=_b/!+Xt6;If5!66z%!$NE~!$NE&!$\zD!$Mtg!&7PC!8b=^!#A90!#>UB6!#>U+!10],!$LKm!#>SH?EQ=zQT6Q8N!#JH/Vp!$LE%HK!s>0?fQ!$L;$1IQ8N!-E1$Jf8QVqO!$KyV!#>MB!#>G23{QXk!&7]'!#=A0!'Z0$Y!;w9%Y4Q3{f!956%Y5QXlfZQY3QXmQXkf:f>f?f@fDfRfifj!$]S+J!#JQ1!s{&6Q1jQY1QY6O2!#6z~!#6z%O5!#6|A!#Oo:!#6|$6[!#Ou'!#:s+6!#:s06!#:s&Xo!#\L16!#\L/p!w:$o!#Mm0!#j_&Y7eQY7Q6!#[z&!#=g+W!#=g/W!#=g&X>!#P[0W!#P[5!/$1%X>!#P[0!#iL%Y8eQY8!{6<!7^S4!s+%d!&Dp5!#N6C!s=9G!-Fw+Vn!=jt[G8Q4n!+Ae^4xO7SY!9ve]5>!%Uqu!-b@$!$ZM'SY:!#MES!sc-;!#5`tSY<!yS<5EQT6Q?!/{H0GDQ!3fp$8!#M9$:Q=F!#M9,f5!#xv/!s5&!#5OpSY=!#Ls$aQXkO2QY4Q!#5$+f`QXkf>fRfifWfA!&F-&Q3{QY6!t[$!#4]~!#4]%p!#KZ'!$XT,211000!s'$!sN$!5}&$SQA!4#%%QW!#I\%s!1IY&Q2SQ<!#tx&WdO2SY>O2SY!;8c$!$3N&OQWy!$~;-2SfN!s9$O!$~;+!-;L$!s@$Y>O2QY!/s9%Y?Q2SfM!s;$!/Et$NQ<0QY>f1!#|{&!tE$@Q48QW!%4D&W{!#mZ1YA!#o50!2Vy4YB!#o56\O!#|c2YCQ73!#~X&YDQGIQT6QX!1it/SYE!#8L/6`QDRQX2O2SYF!t/&DRO2QX!2ZK&2SQU!/U`%QXPO!$sZ3SYG!#9:<!#jL%!#;P/@!#o>$!wa'pO2SYHO2SYI!%8\+YH!-H2/QA!#`k'!tV%[O2SYJ!xp$<QYJ!sv%[!s3,!#Mf'YKQ6j!s>'SYL!wL&Y!09t/!#q/1B!#~6%Y!/4+%QXsO2SYNO2SYO!#9H$YOQYN!v$,SYPQFNQYM!s<$SYQ!sJ$N!-8&,!sp'!y$$R!t@3C!']J%YSQYRO2SY!%n}%Y!/aB0SYUQFSQ!sL+!$?p&YR!-8+-2SQSt!t>'YO2SY!0;30SYXQFYQStQYWO2SY!/Dp&YW!sl0!tp1E!'KD%YZQX?O2QY!41Y+Y!-<Q%Q!sB&SY\eSY]QY\Q6!$#$'Y^!#=g+Y!#=g/!#rN'X!-g`,SY_Q6j!sB$!#TF$Y!0P-,X!/:f%Xc!#TF&Ya!#=p%!#YE%YbeSYcQYbQ6!#Z[$eO2SYd!$'m8J!3ko%Y!%-q0Y!%-q-!s3&SY!%-q-YgQ6j!sA%!#TZ$Y!%-q,Y!#gm%Y!%-q'Yi!#gp5K!3nc$!t+&jeSYkQYj!5;V-G_feO2QG_fff\!5^T-eQGV!#[r&!-LSwpB!#\>N3r!5_%$<0fM!#5[$Y@QYAQYBQYCQYDQ!#4$1YFQ!#3@CYIQYKQYLQYPQYQQYUQYVQYXQYYQY[Q!yz%Y^QY_QY`QYaQ!xb%YdQYgQYhQYiQ!vm&!5_w+fQG_O2SYlfeQG_!vp0QGVfd!vp~!vpWO!5<f&!$F`1S?Q!+#1&g03n7Q;~Q;|fGf@!w=~!w=R!#AS'!%76A8`Q:z!#o\B7!#Vd0!%65&!s=-!$~'K!s=;!%@BD!>&C+Y!-5\C!/'VC?!sx0!-k-]!%7jD!%7=-!>-]G!uU/!sH9!,0B[??QQ}O7SYn!sgZQ~!#K6\!+h@5;S!#KM:!/2i&YoQY:!'NU}!#rp_!s`+!#[6m!%:;6B!&l-F!s%'?f!'+#$3{!+@t$!#@O&!%%'%!%:N0Q!-Ye$8N!%:K'N!%:K%f?Q5H!#M7'!$T>&f8!$jY%!$GL18!$Tp,!-Y}$}!#\7w!%:b5!#Mr$!s+$cf0QYl!#\A2M!1X5%Yp!#sc'_!#YL$!#EX'G_!#rt+_!#@U%qO2SYrO2SYsO2QYsQYrf_QYpQYq!#:]$;fEfIfWfnf\fJfKO!x^%dQ3{QGV!uw$!#:l~!#:lQ!#>O~!#>OQ1!$3sVY!#hl+Y;!$2fF3{f!+@`$Q3{f1!#T|0!$2S%SQG_QYrO2fH!#q[/S!x-$!x~'^!#Fg%!#R@%!#@0~!#@0R6O6i4k3Hs!s=$4!-Q~$H!#Ts$!s+$!&%|~Q1^QWK!%0X4WI!%0X~!%0XTW?!%0X~!%0XLW7f!&%|~!&%|6!+iHc!%,:l6!%,:~KQC~!%,:/Y!/qr%Yt!%,:%Yu!~U$!%,:`6!%,:l~!%,:/Y!$i7%Yv!%,:\W9Q!%+Q~!%+Q%W<Q!%'^k~!%'^/Y!%Oi%Yw!%'^%Yx!u}-!%'^8W<Q!%&wk~!%&w/Y!2wT%Yy!%&w1WBQ!%&N-WC!%%}0WD!s6$!%$[@~!%$[/Y!/,@%Yz!%$[%Y{!uo-!%$[+WJ!#B=$WLQWPQWQQWVQWWQ!$uB'!$u8$!$ty@~!$ty/Y!%uw%Y!%w%6!$te7W^Q!s[-!%vT8!$,#9!:5T0p!#;1,!$lU'!%op$!sf;!9pm8!$hS&!#<IMO!$h/+!%h-'!6={$U~O2SY!=B_,Wa!#hm+!$te$!ue$!#hf&W^QY!-7R%Y}Q2SfG!si$!6>X,U~f0!%hPSVIQVJQVKQVLQ!%n@$VPQVRQVSQVUQ!%ls$!#];,K|fVO2QK|fWfM!#];-VQ@[!$K|{!6<`'!uY}!#\#%W0fVQK|!uR0Q@[fU!$NP|4QY|g03oh!%[j^!uYFY<QY=!uY$!%N'3K|f<!%_9$fE!#rk-@[!#rk|!%MxkWJ!#DF4Y{!#DF~!#DFTYx!#DF~!#DFLYu!#DFc!%KXHDi!%KX/Y!/9x%Y~!%LV_RE!s|0Z!#6-$QZ0!s|9!%2V%!,<ICp!,<C6!tF-f3QRLQ9EO1SZ1QRLQRFO1SZ2!tU'!%P%%Z3!,<U=!-R$%Z!%OW%Z4!,<U5p!,<O6!-Ju'!#?s$!=dW3!,;@?!=dWr!t;A!=dWn9C!=dWG9C!=dWU!,;|338!v|0!,7/B!s@%!=<E82=Q!AWv$3!-SD'!AWKB!=;m&Z!,>k5!ws`!u2S!AWK:3|O!AWK&!uI$!&HE3!9];9SZ6!uHf!uE=!5}{&!&NX'H!-2N$Z7!%=D52!sB&8Q!-;+$e!u?:SZ9!,>:,!,Ze71!ATA~!ATA&!v/d!u|6!AW?+!-7J/Z:O!'{h8SZ;!v&~!v&b!~?>!,@G641YSZ<Q1:f1Q9]Q9!7ip$Z!7GC%Z=!,?u]!}od!:}B69!zl$!;7f%!6M<e!tsd!:}-89mO2SZ!;9R%Z!-_<%Z@!#XY%ZA!#XYX!u'%r!u'P!:|r89wO2SZ!3Xq%Z!,aQ%ZC!'%Qi!'5W&f5O2SZDQ3:O2SZEQ!&R3$!=0Q$ZF!+<w'!&M%3!=0S$ZGQZF!}78!#6T6!v08!'&6e!uB+:O2!u?&H!u?&9!u?%I!u?=!;u7$ZJQZI!u?c!:}I7:;O2SZ!2ml%ZL!x5&L!#Z]%Z!;Q<-!'&eR!un+;!un+N!un&!;{J$ZO!un=!7|a$ZPQZO!unM!;wO3j!,jZ'Z!1/:%Z!,IS%ZR!''<O!uB+<O2SZS!s3&!vA$TO2SZUQ1vQZP!uF=!=+0$ZVQZP!uF8!''z7!tD+?O2SZWQZDO2SZX!vc&!=&1+O!5j07!s`$@O2SZY!s3&6O2SZZO2SZ[!sj&!=&X+!%aB5!sk+BO2SZ\!s3&!2H[$Z]!sh&!7yL$Z^!sk0!v[,f!&^m7f9O2SZ_Q1j!7xs%Z!<\'$Z!'^96!:{$7:^O2SZ!4wN%Z!,D`%Z!6PC%SZd!#_d7!uJ/AO2SZe!s3&!u9$fO2SZg!uM&!=%n+O2SZh!#{p+!%aM3Z`QZ^O!&^^Uf:Q!&\/F!sM&!&\-RSZ!-R8%!'\j5Za!&^M0Z`!&^MQf<!u1I<!u1Zj!u1<!&^<5f:O2SZkQZ_O!&]z3Zk!&]z1f;O2SZlfdO3SZm!&^#,!~8%!<Y5,Zn!:zI8:lO2SZ!5G:%Z!4G>%Zp!#eT5!t-+Z!<Xh-j!=$x%ZqQ!sd-!%[:1!ze+GO2SZr!s3&=O2SZsO2SZtQ1vQZ!5I<%Zu!%[@0Z!&fT,^QZu!%LV&!sG+!t++HO2SZv!s3&!tc$w!$+D2Q1j!7pk$!#Ag$5!%[L+1j!<]'%Zx!v<&@>Q@@O2SZ!48Q%Z!#j4%ZzQZqO!%[6-!tP+JO2SZ{QZY!tF7J!;Yd'!sB%!+>7&fLO2SZ|QZ\f!5_t/Z|!uo0\!uo4!sd%M!t:2!s;$C!uS4N!0#5$!uP$<0Q;}!tZ&SZ!#gU%Z}Q1j!+bx$!uS0!sw%O!t47F!s;'!#bI,!$2+;!&>`26!$m}&!&=&:T!&>Y&!s?3H!&M''!$ms>!;uED!$m5D!'|sf!<xoD;!0>_I!:h:$!0>_'SZ~!$7Ea!$735S[0!x0<?EQU4QU5QU6QU7Q1JQOYQOZO2S[1!$5]]!$5K5S[!z>$Jf!5nn,z!9uA%[!#_-$fJ!%]l$3{Q[!;{_%3{QV!?8I%IfSQVeQ[3f1f\f]fEfF!'{u6!|&%!'[Y&Q1j!+k1$!$[;'1jQDTQVMO2S[!2YN$!|]'SfIO!&ZD0R!#P%$O!'>O5!$:}>!$yJ74G!0Lk%!&F':!|#9W!'kM%O3S[5!|$=!'=JD!&UVE!zg?OU!$sL+!<'P&[!<~S'[!$BJC!$gb[;0!&TL^;3!&TL0!$Brd!=,D%!%DS$[!$GM,!tO9Z~Q[7!%6@~!%6@>?EQ1JQP:QOY!#9[$H!2p'$1IQT\!0[%&T\!0Y|'^QZ!'uA/!:qn&9O2S[!/9\%[9Q1jf:!0??%2!$Ahn!%6H5QUI!8fl%Q@W!2_}&@!?|D%[:!'pS&!'pB%1f3f]fFfGf5!%5{&!~y02[Q[!;r8$Q;D!s1%!~25Q!~%ER!:oV%!s:2WO3Q!;&o$!&aB7!sO+!#;:+!'v`$?6O!&aB=<4!~9~Q!#9z'!~'+!#</~!#</'!$LrR[!=2t0!$Lr0!:aW-!#;{_!#;f7!#8k$1f2O2QP!|B&5E!-GZ%Q5!0IZ+!&M7$M!#E]32H!}6%3{QO!@206!#<JX!%$-$U!3Hx%!{q0!{m%^f9!'pY6O3O!#}N'!$B`Li4l2CcpB014l!sX$C!$C:~1^QZh!#}r4Zd!#}rI!'F8~!'F8,Z!;ji8!'F8~!'F87ZA!#}r\!#Bk%Z<!#jI$2C!-9\%4O2g042o!6wZ3!#}F<!sj'4[!#k,,[!02V%[;!#~>S!sv'5G!sv/!4BY%[<!&Kh]!#l,'6!#l,mSQ!#kzn6!#kzoSQ!#ko&[!#o]%[=!#ko%[!87z-!#koV6!#koZSQ!#kd&[!${v%[?!#kdfZE!#zk5Z!1mA%2SQ!#k]&!#zkJ!#k=wZH!ts7J!ts,I!tsh!8=p1!#jf&[!#qe%[@!#jf%[!#qe-!#jfOZN!u?7!#h7$S[B!s4$O!uBR!#jE0SQ!#j:&[!#q|%[C!#j:LZU!tn7!=ii$Q[!=n:8!#ib4Z!=E>0Z[!#hZ0Z]!&JMFQZ!@8F%[D!s4$!@2n%[!&JR$[F!tV6!#h%/SQ!#gv&[!-Hn%[G!#gv%[H!v&-!#gv+Zg!#g>=[E!sy$^!wc,!7jgRQZi!&Dk+3|!$#V/ZkO4S[I!&D|$!u'%J!sh-!&D|A!2\&$O4S[KQ[!8??F!&CP%S[!&CP0!&E#23|Q[I!tU0!%ys%!tU6M9O4S[MQ[M!tNO!&D{~22Q[F!#j80[E!#j8B!w{5j!w{=nO4S[OQ[JQ!vgFOQ[!&Ga~!&Ga6QZ!5ep%[PQ[D!#jm4[P!7hg/QZ!73O%dO3S[!5p$&2S!#hh'[!uF%!sb%R!#jn0SQ!#jc&[!'{P%[S!#jc5!s}+!sr&!#Ij$SQZ!3%'%[TQ!sf-!#je1ZrQZs!#j;1r!#gJ/!+~h%[UO!#gM,Z!6Hd/Z!:ci-!tI$!2C+%2SQ!#i`&[!-Ao%[VQ[TO!#g3-Z{!sr0!,5h%!%:1&Q1j!=Fd%[W!s{+1j!/2d'[!@W/%[!/V]%[Y!s[&!=Ep$[!1bo'CiQ[WQ!sU$!%rl0Sp!#Kd,S[[!#_LD!#hE4!#^Y>!#g[f!-`w,!#]TTn!#]T_!%oOE!#\t,!#gfq!#gZ:!%E:$5!zQ%;;!%ka&;;f!3=l&^Q39!y`%!#gol!#[X$DZf!+5i%>~fD!#S^$>!2]c%[\Q>~QDZfEfOf1fWf@fAf4O<!uo$!#Re05!zP$XQ!z`$Q!z51Q[0Q!#h}&OQD!1rC$fE!'IS$3{QD!1jv%[]Q[\fDfN!tD&1fWfXf@!%FV+!t@1O!/~Y$!$o[~!$o[+Zg!#SG4[H!#SG~!#SGT[A!#SG~!#SGL[>!#SGk63!#SG/6_!#SGU8M!#RO-!1-,%[^!#ROZ=Q1Cf6Q!$Et~!$Etc!$qy\!7?C%!uT~!uTe!$ru5!xZ'99S[_!8=5%!x]$!/KR%[`!#TN&ap!#TNT!v3$<!v3~!v3Q!$sn5!uv$Q[_!8>4%!uq$!&_,%[b!#U\G!uZ$=!#OL&!$Nw63QQeO2QZ8!#OK8!v9~!v98Q:0O3fFf?f3f2fPf1O5S[c!v6&!&Bj,Yf!6ea$[!/__%[!Bkz%S[e!-p=,=!#VL/!uu76!uu%2Sf5!$Qk=[f!v#~!v#:Q[!#F++!/wP,\f!08^$[!1q[%[!30[$O2S[!9R>&V!yU31Lf]fCO2S[i!s2%!sU$!6zt$[k!v_&kfU!yg'!7=F$!?<j0[f!7@q;!7=F-[!3#B%[!3JC'[m!$V;&\O2S[!<q$2Q2HQ9S!$>q$S[o!#V,+!sA%8!<;?%S[!-So/!#V86f<Q8~!x:%;!s0$S[!3i}$[r!#Wc9!vM%\!vM3:N!6:H%7O2S[s!sj%!%#m%[t!6?7%[u!#VK7!&\~'4!uv+!#KM$S[w!u7'!u/4;!u]$Q2Sf:!?2Z$4O2!/0O$!&yDN!6zE,2!?7q&S[xQ!6z?&90O2S[y!#V^L96!#V^&zQ[z!#U6L!#Rr?!t_%!#V[/y!tR<i!tR-{Q[{!tRM!#V_~2Q[rQ:L!#V_-qfZ!#V_Pf>!wt,9!8uB,2Hf?O4S[|!7+A%[!?<$&[}O2S[~!x+ME!11L$4S\0Q\0!x+j90Q[|!x+1~!tR<i!tR-1Q\1!x+~!x+P!}75=Q2[!-@O%S\2O2S\3!#3W$\2!}D&QH!#Y7,\3f\!#Y7,f>Q[x!3]P$!&yc+?!|~$!t1$!sM'?Q!x3$\4f^!#Y9,!#4'1E!6GM&;O2S\5O4O2S\!';-%\6!'fU$!#YQ/!tT-90!tT0\!$6y,2SfA!?@+$\7Q\6O2S\8!sy&!#Yd-!$G0%!ta$!tU%:O2S\9O2S\:QG[!15-$!ATm$S\;Q99f:!4%'-HQ\!1Fx%\;!#W{&!#rY'!012'\5O2S\<O2!tn0B!7J`$\=f!%lv-A!s<&>!tt+!?GO,!AU~$S\!%md,\=Q2SQQqf0O2S\!#l1%\@Q!sg0!#ZW$\7!td&!v6%!'6?%\AQ2Sf@!s;&B!%+0$A!sM%!#Z303!7Hk&\CQJv!2-J/!#sO%\DO2S\!6[W/S\FQ6!7D\'\G!36n+!5D\&!36n$!-d#&Q\D!%cr,\HQ6j!sB$!36n$\IQ1IQ\E!w8$!4|B&S\J!%e^%!7B/%\KeS\LQ\KQ!%H?W!&TT,!&h`E\MQ1>QXb!&h`2\N!&Sd$!#t}%\Of=!#Nc%!&:n'[!-a+%S\P!%%M&!%%;AS\Q!wZ0\CQ\FQ\GQ\HQ\IQ\JQ!un%!%02,:jfGO2Q:jfHfD!%02-GQ:q!tEJ!#Xg$E;!y=$Q!tRK!%/'%C0fGQ:j!tK0Q:qfF!tKLO!31B&!{$+\?O2S\!$]l%\RQ\BO2O2eQ\<Q99f;!}Y$\6g049eQE:Q\5!|R&!|H%I!?HJ$DS\SQ\!<Km&\?!sg2O3!~F%!#3?&!t3'pB213Zf^!#Yt,^!#Z$S[v!,\n$\TQPw!'O}2!#<Z$S\U!#W1&u!#ZAI3!#ZA0!#6r%W!#Cw38Q!7\f&2O1O2S\!<`<$\!+`E%\W!#xP$e!t5$Z!tA,!?LG+<H!#G@8!0\G+\!2Rn%\X!}]+Y!u_3!:Sk%\Z!#XI/X!t~3=qQ!0\n&!7[,$\!0Gp$\!'2\%\\!>/\$!vD1!u/0!0Zd:QnO3S\]!uC6a!/?r&\!53m%\!$`|&S\_!wx6!u?$`!u?0!#H86!0Zd$~O2S\!>ck$\!#R@%\b!0]31!u;4!0KB:!uK'!u=:!%+Z%\!%tm%\!@WS&S\dQ!u#KQ7O2S\!=_4$\!1]X%\f!u#Z!%,Z'!u#;!0UO$\!#OX%\!#OX'\h!u#M>O2S\i!u#%!0lT%\j!u#{!0SB$\!1]z%\!;v:&S\l!u#MEO2S\m!u#%!/Tv%\n!y%[!0QE6:LO3S\o!u86cQ!0Pt%\!'/%%\p!u8+q!{Q3R5!{Q%r!uN0^!uN3B1Q!0LQ$OO2S\!#Pc$\!#Pc%\t!6fC$!uN>!#n7$!0N^F!uH;!0NL$\u!uH&!3/4&S\vQ!u2LWO2S\w!u2%!2@b%\x!u2C!0LG~!0LGA1f<!#8P%!#kY-!#j%da!#j%\!sV%!#iWE;R!#iW,\!%Q;%\y!#iWb!%,I~!%,Ia!#iWe!uT~!uTd!#iW=<>S\z!#iW,\!/+u%\{!#iW%\|!#iW]!v3~!v3O!#iW;\z!#iW,\!$ju%\}!#iWgHQ2gf2Q!%6B;!v9~!v99!$@b$[cQ!#hwO!0C}$!u==S\~!u@~!u@:Q[O3Q!#hD9\zQ[iQ!#h2%]!%J$%]0!#h2@\~!#h2$[mQ!#gN'!#g9$!#f|C!0B[$Q1iQ8~!2aJ,2S]!D@K$]!%&K:!#?m6\zQ:NQ!#fx%]!%J^%]3!#fx%]4!#fx1!#fX;!0FZ$!tc$!COU,!#f^H!0A;-<!s-%Q1iQ\!9WU-]5!8UVGQ1iQ[x!s^/6!8UgGQ]6!8UhX<f<Q]!0BsD!#_v&]2!#d|0]1!#d|0!0BT:<Q]5!#`,62Hf\O3S]!2^j'Hf]O3S]8!#`+&!0Bb0?!v>$}!yL19!#`2;\z!#SH$!y3%!2E9%]:!#`$<gf>Q1iQ9!7ty-!#`5-]!,ja$!#C:&!sy-!#`$-!%?f'>6Q\!sI$!sZ$>k!#^h%gf@!t4$7!u>1;O!#^u2\;!t=02[QE!>/K$]!$UL%]<Q!s]06jQ>6Q[}!#^;2!%K5$QH!4F&,EGO2S]!4|2/Q6!8$R&!#^$+>!#^$/!A0Z'EG!&[Q0>!2TY-]=Q3{QE!/2o&!#]w%!#_N%]>eQ]>Q\MQ\Nf0Q\P!#C~&!#\J'EO!#\@J]?!#u<-!w7%[}O2S]!2Dl%]@!s6$O2g01T\!#aO5!#[G$73Q:\!v0&!>Hq&:\O2Q\!21Y+QDf!th$O!$c2/S]BQ6!#az']C!vW,@!vW0!6;6'E!Af],S]DQ6j!sB$!#aY$]E!uD,E!&Lf%E!%;z&S]F!vh&!#_`%]GeS]HQ]GQ6[Q:jQ\OO2S]!&O9,\O!&O90@!x;'2[!/Ak&]JQ2SQ@>Q]!&O8'!s3&S]K!tx/LQ6j!sA,M!wq&]!&O;2;CQ2[!/?m&]NO2S]!u>&]OQ]!&N~-]PQFNQ;C!s<$S]Q!sJ$!&N~0[!/>O&]R!t&$vQ]RO2S]!$Dl%]S!&Ni0]TQFS!sL,!7Y2&]!&Ni2;pQ2[!/??&]V!&Nh0]WQFYQ;pQ]VO2S]!3by&]!7Y:1QA\Q2[!/;:%S]YO2QA\!sk,Z!&K>%A\Q]YO2S][eS]\Q][!8`O'[]QDZfX!%o<%dQ<A!#`'$!&,mX!%gT5!{M6]AQ]BQ]CQ]DQ]EQ]FQ!yU%]IQ]LQ]MQ]PQ]QQ]TQ]UQ]WQ]XQ]ZQ!u-%!}f'2[!/<J%S]]!&{+4[!/>~'!uDr!8V[$2[!#lq&QE;O2Q3}fA!#yp$!#;x-^O!0S-,AQ]!B+j'Q2g!s6&S]_fA!%30'JQ]^!248$!xZ%_Q]^O!0S;'B!#ut$!#7R-Q1>!#6`2!?M%%5J!#6`+!}F%`!#6`/73Q:qQ\!6Q{'!07i$]`!#9G&!4WW1!waH6!w<'!#4'+!5SO/!/AC+]!'D~0f!5S<5]!'D}%]]!#7d0!5:,%]aeQ]a!%/e-!%'yG!-L,+!-AU&84O3S]b!&}x'LO2S]c!,j'3!A_=&]b!0VQ/]d!sP&!sY+!s85!sk+]bQ4K!s`+e!s`4e!,ji2!%65'!&M57!-C2'!7+z/Xh!7\a0!&M$YH!+Iy,!&E`A!:3_-!7#f\!t>J8BQ!7$~g!2U:^!;xk%S]fO!7$IsH>!&IzK}!2RQ58BO3!&~H0!tmD!0\LP!&R8;!-s_%!0\h=!2UlD4s!>9D+5!}N$g!%47&]h!07}F=[!$U#ZNQ]f!t-E!&Qo^!52D/!sd:!%&]6Yo!%&30!0Zi2O!%4&vB012!%#<$!0ZgE!7#s'1f4!#7|'!7#Z&!2A>$3!2<K-Q!7#@'7Q1wQHJ!2=V$!sC&!0[]$!2jw%f5!:N%'f!6\6%f5Q1if!#<W,O!0[s'5!%5[&!<en%!%V0$Q1IQ8M!2f<%fBQ1!><h$2O!'E80;!%+K,8MQ1J!%5b&!#;N-!s+V!%5xU!s+$!0\#+DUQ3{QD!B46+1iQ2[!/Si%S]i!#?Z-j!4n4%fQQ]j!#=s'2[QDTQ]iO2S]k!$aa$!s6&fQ!s0%f>Q]kf5f6f8f9f?f@fAf[fNfGO!:pH$d!#H+/?RQ2[f!@79']!1_|%]l!0r,$!&KkR!#BX-!&,@9!:A0&!s+$!#NG%!#N02\;O2S]!/q@%]mQ]9!t[$Q\:!$3:,!#TD0>5Q\9O!$Ui$<j!s5%!#RR+\SQ]?!#E%%\;!sq2O3O6!$$O[!$$A$!$$'']4!$$'m\zQ:8Q!$#u%]!#u]%]n!$#uF\YQ!$#-?\zQ=qQ!#~x%]!0{g%]o!#~xR\]Q\_!#w|@!#_5$!#}u%]!%WT%]p!#}ue!#}HB!tH&!#}>$]!+p#%]q!#{=e!#|iB!tH&!#|_$]!/X<%]r!tHgl!tHH!#|$$]s!tH&s!#|$e\oQ\q!#x{@\zQB1Q!#z}%]!#z}%]!#z}q!#zPB!tS&!#zF$]!1c2%]u!#zF~!#zF~!#zF\\|!#zFb!ul$F01080!&6^P!wP$!0K~$R!Bx8$]!&QP%]v!&6F>!$-i$]!&O$%]w!&6FY1bQ!B~L'!$'2,5!1mU-!tM%F!tM&!&8_'Z<QRJf4Q!/l6$Mf3O2!-,e$9IO1O4O3O2S]!$%3%]x!@f{$!w,,!uK2!s|23QZ1QZ2!sl'!#}k%]y!v0?!$/r$]!%d3%]z!v0K!$-r5^Q!@sE;If!<S:$]{!@sE`]{!@sE]5gO!@QA&Nf1O2S]|O!Ba53]|O2S]!,GC%]}!#VP'^!u\00!ti&5!u\0LfNf3O3S]~!$##2!%wI&!D]M6!DT\$7!#jq%^0!D0Q$^!#ZT$!D]%3Q!D\|,7O2Q3Kf7Q!D\?+^!+Q_$2!t5%^0O2S^!s5$!#oH01wQ!1@q$!sH%3!'e9$wQ^!D|3'!$]&3!#u4/!8o4LS^4!xI>!v^-!vS@^!v&'!#q_5Q1iQ^!#od,S^5Q3!BxA%!u'G!sy73V!si+S^6!uL41!tW<!xD25!xD'!+2a-^!DGT%^9!tq&!v9,1!D[]5!t80fIfH!td%!4&>'f!'Oi%g01_kS^;f1f6f5Q1LfQf!sP$!DoT$^!%C|%^=!@$V$!#{f%!&4['!wV$!@J90KfMf2O3S^>!{6U!1wu%S^?!{6&@!{6E6!{6%6!{6/@!{60?O2S^A!{6?!sH$B!{6+B!{6s!{38!&9%$<!vi00!vi0MfOf4O3S^C!viU8!vi'D!vi&E!viE8!vi%8!vi/E!vi0!1lm$!vf<DO2S^F!vf+F!vf~!vf,!AeU$!{;$K!#76%^;Q5Bf1f6Q1LfRf5O2S^!Bwx$^!+dJ%^HfJ!{76^4Q!|2$^C!wI$!1JH,NfPf5!1JH8PfRf7!9$|Q!x#=!8wz%S^I!x#&J!x#E<!x#%<!x#/J!x#0I!x#AIO2S^K!x#+K!x#t!$6#5!wk$Q1Of:Q1LfVf9O2S^!;v[$^!-GA%^M!1JK%^Np!$8z<!wO+RfTf9O!9#tF!wE==!wE'O!wE&P!wEE=!wE%=!wE/P!wE0O!wEAOO2S^Q!wE+Q!wE_D!w0,Q!w03<Q1LfXf;O2S^R!w0%!#yZ%^S!;E1'!w,,0!w#3UfWf<O!8~v8ZTQ!5`n$!vq4>!vq'T!vq&!8xc%H!vq>>!vq%>!vq/U!${U$!t5%^T!vqATO2S^Vf2!vq&!:/Z%!vqDQDxO3fF!Dj;%R!0|i/!#G$'[f>O2S^WO2S^!EeU%^X!tk&2=Q39Q!5cB$!v$4@!v$'Y!v$$!u8%!&:>0ZDQ!=6u$!sc4A!#>F$ZO2S^[!sf+f!%P^/2=QZfQ!=&T$!sg4C!tL'\!wN&]!sg,!$:#=f8!1WB$S^^!ww>D!ww%D!ww-!tP5D!u9%_O2S^`!tS$!#dq&vf7Q^!%}k$^a!xD=`O2S^b!#e]$wQ^bf7!xDIQn!{{+Z!{{3EQ1LfafD!#C@&!&;y%^c!9=p$pB!${Y52=QZZQ!'^V$!u\4B!u\%dO2S^e!wo+S^f!%SZ-3`!%WT$!$;t;f8!$9S3!$7'$5S^gQ^^QQn!$9V+f7fX!$wS>f:!ss=hQ3bQPv!1+$,9fZ!tv&>f:f[O3S^i!$8#$!@=d%!s@$;!$s7$!vs$1!vs3IQ1LfefHO2S^!$Ag$^!%&s%^kf]O2S^!4DU,0121Q!t12!s}$=Q!s\-!%Lp2SQ!=7z$!wF4H!{N'm!wC&S^n!%MA1S!%$N$^!5q/&^!/QH$O2Q1IQ[!$/x$^Q!5`[$!t-4I!t-'p!t-&!%M\,!1\6'!v$+JQ1Lfff!94@%S^!#a$%^q!1\I%!%Me'W!tb&r!tL,?!tL6!8rt%S^s!}|&t!tO'!&,~%!#4T&ifLO2S^uO!$tA+fBf!$t6&!3Uc&012DS^!&z70!&{4$!t@+!Ddj$^wO2S^x!+R&+!sF+P!sF%!3+|%2H!u$3Q!sF%zO2S^!'bA2^|!'bA/!sZ+R!sZ%}!'bP3^~!'bP5^}O2S_0O2S_!%JS+12WS_2Q6`Q^{!+$o$!sY%^{O2!sj$!sg%!w#4S!tI$_3O2S_4!w&%_!3b226[Q_!#Sz$!,s,,!7u,%_6O1S_!$C/&_4!$,y%27Q_5!$90$!s}+!+_@1!s>$Q6kQ48eS_9O!$-,,_8!v|%_8!z2'!$67$!u22T!y3&_:!t0&;eQ_;!#6E&!$v#4!68UD5!+_a+5@!#xVNS_!?5:-I!2k|$!|o%CyQK=O2S_=!#tt:S_>f0!@;&-rfUO2S_?O2S_@fJfF!$so+!{?$!sQ-q!9UY%_!${C%_A!$\N$!$AaG!s+$!''@&!~$2MQ^!/D9$_Bg04>W!s7$g009WS_CfMO!2LS&3GfMO1O2!|b6^!,|=/^!8>?+_0!yx2!{|/_3!,{v?_!,{:-12WQ6`!z\+_1!{Q0!y-+D!{76!zT%Q!zy,:!zy-!&Cx%!sg+!4_O0!s>%Q!zr2!4_M%_E!zr@U!zr'F!t%&GeQ_G!+5I:g00G:S_HQ4Z!$65,I!&0#%L!t5$AOO!/AY>!8:9/`!+2C-!$4=[!=n%OG!$&0$!$1NX!,YjD!'[sC!&<='tQ1>Q3FO2S_I!-z%/!$2?H!'\f$J!'U;,!u{D?!$-^Y4n!/D31!$-^L!&2=?!;P&$!+O~+!'X1F!<,b%O8S_J!$/Ee!B\O6!~<%!'}90S_K!#<j1!$-r$QP!>/w0H|Q;!00V&@!>VT%3!-S{%!sO/!s+8!'}GCf0!#Y^-1LfsfVO2S_LO2S_MO2!~;3W!~;'N!s4&fJQ2SQ_N!#3r%Mf5f6f9fGf:!&3;&Q3{Q_@!#=/5V!sr'!#TI$!#7xUi4m4cstrpB214m!&4@$!%_?;00!%_?2\!$&`,\!%+=S^f!/@;7!#M`3C!#M`$C!#RY-]!0I9&vf6Q^!8_<%!#M;:\O2S_P!%e2$wQ_Pf6!#M;9!#KH$^aQ!&dR4!ta1E!ta%E!#OC?E!we'Q!we$f!,N7%vf8Q_QO!#Qa6!t64G!t6%G!t6@!9Lr%S_R!t6%;!t6':Q_!9Q:,!#R0=!vJ-mO2S_S!&E_$wQ_Sf;O2S_!;A`$_U!vP5R!#Jf&Jf^!#Kc$^lO2S_V!#P5,Df1!uZ>F!uZ%F!uZ@F!uZ'W!uZ%:!uZ'9Q_!8zc$_X!#P\-!uV;_RO2S_Y!'cE$wQ_Yf!$k4&QHO!&eiC!s%=<!$MS$2!>b%$4@Kf0O1O1S_Zn0112G!#T#$1012G!sK%Q>EQ16f0O2S_[O1S_\Q4PQ!s1%]!$f/9!#oc%g04A4!+w7$2S_^!;{e$!sV0!%G[$Q2HQ4Pf0O!;A1&!$fH2<!s'$Q3|Q26Q62!ta$!D}x$!s1~!s1~!s1~!s1~!s1~!s1~!s1~!s1\1!2Si%!s$~!s$@S__O2S_`f0O2O1S_aQ65Q!s5%S_b!}[0112U!s'$!1rQ%>f=!#4P%!#5O1J!#5O&cO2S_d!0'>E=Q_d!0zik5Q_UQR5!$qo,_Tf\O!&r`C!#6$A!#L}$!#5r8_\Q!#5XBQ!#5Lh_aQ!w]<!t~&!$s?$!w]5!9TJ%S_eO2S_f!w]F?Q_f!w]n!#=W;pO2S_gf=O2S_hQ1wQ_!B|O$4!:PQ$!$v@+_h!$uU$@!sf&_df>O2f!D>q&!s:%ff?O!-TC-!t5+sO2f?O2S_if!/E4+1Q_!:r;%_B!9pE'!#TR&1!t9-f!t92_!/UZ,!t2+!w92M!#\u$jO2S_kO2fAO2!t=/!&um4!#?M0L!#?M$L!#Dt-t!48N$S_l!#b;$^sO2S_m!#dJ0_!C|w,^Q_m!#dG,!#@c-!t9-M!t9%M!#@`0_k!#@I$!3u8$!sy-1vf@Q_k!&s\1!u|:N!u|%nO2S_oO2S_p!3bB$!#Z80NQ1LfjfM!#e:%_!#e:%_q!wD$p!3vY%!&vc/!u91O!u9%O!#Bs6^wO2S_r!uD%C!uD6!-c&&^yO2S_s!&w:,!t31Q!t3%Q!t3&S_t!t6&!#b~%fEO2S_u!&w`0_!&zQ/_!&zQ7!t2-R!t2%R!u?'!tx/!w]%!#[_$!&vn+!wF2_!v_$vfG!w+5SQ1LfofR!w+'!$@_%_w!w+$v!&oT$!w+1!th-T!th%T!th=!#[F$fI!v_-!sf-VO2S_xQ3KfV!si$S_y!vH2x!vH0y!vH4!ss-W!tO13KfW!s{$!zQGX!#5b$O2S_z!|u$!vE2XQ1Lftf!E[^%S_!%:V%_{!vE$z!Cy_$!vE-!te-Y!te4Z!te/!$A1$!uE,!#Qg$!sC$g000mS_|f!6ON-_}Q_|!sK&!sZ+!6ON,_!5u~%Q_~Q_|f!6ON/4AU!s`%!6ONE`!$@$$<Q_}pB!6ON,`1f0!uR+\f2O3Q_|!s7,O2Q`0Q`1f0f^Q3Rf3!sF$!s2$O!6su'!'$/+!ud-QKb!uY&`2Q1J!uY01{!uY/`!#c&&`3QC5!uS+B8!uSK!tV&`2!uP/!$+h7`O1O2S`4O2S`5!#cQ$`6fT!5?:$JQ`6!{i$L4QL5f0fU!se3b!#<Q%`7fA!#ZQ$UQ`7!&y5+!zL:c!zL+`!Eng+!+QB$bO2S`!Eno$`:!#9gDd!sp,;fX!$Iw$Q!0d'%Q`;!$Y;$!#s9&g0073S`<Q_|fc!}F%`=Q1J!ta&!#b4$`>g0086S`?!#A>$Q_|Q3GQ1Jg008[S`@fc!sV'!,L1$!uF'S`AQ3RQ3F!s>'FO2O<S`Bf4O4S`CQ`>Q!tJ$!yc+!&%%%!#Ag&!uE'S`DQ!tL4Q`@!s^'!sW+!,MY%!$Ae'`Efd!sl&!tj,!v@%<f7O4S`FQ`DQ_Cfe!#lf-e!sc%G!#vM>h!xW'H!#vJ5i!sC%!#vG8j!s`'!;Ye2`J!#vD8k!t]%K!#vD3`!,I}6`KO2S`M!#mc0S`NQ6`Q`!$9D%`!,I~%Q`I!#vD@l!tz'P!s_&Q!u&3RQ6[Q`M!sE&S!#n6+`PQ!#n6'`Q!#n6$!sm+T!%0;,`UQ6j!sA%Q_9O3S`!4tG,`!3l$%`!$3<$O2S`W!#n?8m!w:&!t/%XeS`YQ`X!#4/&!s%$!#v62!A,N\?Q!>rTd=Q1>QM8!661$!/g5'M8Q4{O3S`Z!#iD&!sl@`Z!sa1y!1;U/!#iGR!vL0_=!#3q+M9!$6B&M9f3O2S`!/G8%`[!s;&!#Q|%!#hR@f0fb!#55/L!+X%%`\fc!x?3o!z:']f_!3Q:1!#5S:n!sY'^O2S`_fb!u&%`_!tC0K!,4X%``O2S`!/+s%`a!sP%!#Ix$!#hd;!+9_<!#h\$i4n3Cn0!s3$!s?$4n!u&,`8fWO2Q`!%A>%`:!s;&!3'~%e!#?j2cQ`!$mM&BX!s4$Q!#64%!#4e-!#4V1`HQ`JQ`LQ`NQ`OQ`RQ`SQ`UQ`VQ`WQ!{{$!$vb;!#wE&Q_HQ84!#w@/!CeM$!%Tb$`!<D&&!s/+=6!s/&8`!%,52!$$4+f!||Z!4V7H!?'&'!&S6E!s=9!D5IW2!%+X0!%&5J{!%&5252Q4rO3Q8<!%&5N!#zfe!C[UI!#zf~!#3u$IQ8J!#z[4OQ!tmH!wj@4!0Ym0!#z[X58!'7rG5=!v0a}Q!4\d-!srC!2@+-!u,:>Q!4]P$!%'Rr!-gBL!4[7'!#=Y%Q_6!8UA'!#>k$f!$5u+f2!$D=%!#Ii&!#{w4!#tA$!#{w1!#De+!,Hn%Q?g!4+<+!?'p$Q1Jf7!#q<%3{f!&\]%Jf8!+U/&R!s>$!%&pb!%&jG!-h26`!D#5-Q2[Q`]!#@]%cO2Q`c!#;\%fbfcQ`]Q`\Q2S!sJ'!CVx':flf_f<f>!-Vq'!#B'%SQ`^!sQ$Q`!5&_%``Q`^!#;3]!#;+-g00kaQ1I!#IE-cO2S`dQ`!40c,!#IP+!#JA%eQ`>O2g011oQ!sR$Q!s9$!#IfH`E!#KB+`AO<Q`BO6!#;jhQ1!&2oWa!~\arQ56Q_I!%9F&`f!~=CXaQ`fO!1XHE!}?$!|2,!#O|%!#OI$!wc1!#Cp$Jf2!#No$2!{D5f0!zH':!<$M,!xP4nO!/2C%!s2%!su&!z&fO4O4O6i4o2Cd!s8$o!sn,4!<t_$7i4p3Cn!3mK$p!s9'q3Cn1!s9$q!sX'0!sE$014q!$+g11!$+g1D!sL$!'9u$D!sRHo!sR11!sR:f`!$,[,`!$,gK!/i}&_X!$,g$QI!$yJ+!CGn$!#oh&QQ1WQ_Vf!$|`6!=$L`!%2G1i4r3IH!xO$4r!s_-!$~mT1!$\Z&OfQ!De=$!2NA/ApO3!ud39!3m[-^Nf!%zfb1<Q!@x\-!t3%!=[;$!$}=/M!#I+0Yf2O1f8Q1LfTf7O2S`!0I>$`!/NI%`h!%uO$!tn72:!#rY'G!w+%1!#]>$O1!tc'!$m<,!$q#,!$pt?^AO!$uW@!:At,S`i!$sg$`jO!$uZ]!$t|4!3lA%!t8/k!$u~+`l!$u~5^!#tI$!$u6-Q6OO3g04DKf5f4Q1LfP!#QD$m!#gi+!$T%-`!sM$`!%38$`nQ2[Q2!=$u&`mO2Q^7O2Q3HO2!#gV'`nQ3!&{3%`n!EwT'!t'96f5Q!$uy%`o!t'0^<O2Q^?!t0&!t',oQ^!-^%%`o!t'&!y]&!$ns-`f7f6Q!$nj%`!%9M%`p!$nj$!#h@%!tX18f7Q1LfSf6O2S`!FtU$!uc0qO2Q^DO2Q^0!t^-!si/9f8Q!zj'r!y-$!:EQ-`!%6m%`r!u,0!sh0:f9Q1LfUf!<OX&`t!xx69!xx5!%4w%`t!t&$!v/&!$m7-`f;f:Q!$m,%`!%0}%`!+[O%f0!tW3<f;Q1LfW!$5='!tT5;!tT3!sz%!sl/=f<Q!$j>$!te%3x!s?&>f=Q1LfY!#z@$S`w!%+94`wO2S`x!#BE%!95z'!$x6?WfY!2kh$!$s2@^!,1j$!~/?!+5z,!%$]c!vY5?!x/5y!t5,!%$~L^!5]9,S`z!~l-{!~W5!&fr$!wg11f@Q1Lf\f?O2S`!B7t$`z!x752fAQ1Lf]f@O2S`}!x@%~!{%+!w{+!sT%3fBQ1Lf^fAO2S`~!t`$a0!x8%a!Bqr+!zb$X!s`04fCQ1Lf_fBO2Sa!%}4$a!yo&a2!#k@$i4s2R0pB114si4t3Hb2!s3$ti4u3Hb1!s3$!&do%f!'A/'!y<-VfX!9PS$!y<B[!y<D[!wE-a3!y?g^T!z72Sa4!y':!;-I$!wn0Q1Of?Q^W!x6%y!x64Q1Of@Q!xV&!x-<Q1OfAQ!xT%Sa!3v~%a!6uc+!3P+$AO!;#o3[f]fB!$}q8]f_fD!$}qY^p!wODp!wO/6!vW&7!wRb_W!wR4!1<k$a9!wU6!&+_5!vl+GQ1LfcfF!}T&a!#cD%a!:+o%!zj%p!$}%?_fafFO!$}%N_c!vUC_c!uW4;!vRJ!$I5/!ud2IQ!$nh%a!%~s%a<!%H,$!u^0!${Z3bfdfI!${ZA_!,[]%H!uJ=!+F\-a=!uM&>!uM5QQpO3fSf!%I=$_!$z?8h!E:f%a!'R>%a?!$z<4_!G$@%!$yu8_oO!$yS>_!0:>:^!Fm@<^{!w}4!EUP$aA!uY2!0i\5!wl+RQ1LfnfQ!zR'!$5h%a!<'4+!wr'!$wT7_!:-z$a!@0=/3`!0i#1!$v_$!@c+-f7!3Ld0!$v4$!0h6-f9!0h5+f:fhO3SaD!$v46!0h24!uS+VQ_!<hx$a!0eT%a!,Kc&a!#^2'0121Q!t$2!st$=Q!s\-0O2SaGO!$v-5_FO2SaH!$8C&!$uY'aH!$0?,!$uY0_O!$0$/!$u:/!u-$WQ_!#C$$a!E2~%aI!$u4'!$t~1!#?80Y!#?8$!t,'!$tp1vfYO2SaJO2Q^vQ_CfZ!#}B-Z!|:%K!#}B>!3gS$aLO2SaM!#}E5^O!#}E=_!tk'!#XV-SaN!#}B/`!/aO4aO!#}3/`!8Y41SaPQ_<Q_>f0!%Nh'1Lf|!/V]%aQfG!<P++!s+$!$]f94m!wN3ZQaJO!#s=$F8!s4$!vT'!vE2aMQaNQaOQa!9?W3!,gB,!1+jDG!,fWZ;K!$fO0!$dy$!'DhY!u825EQ1If5Q;:O!,b`,4!1:k'!%l_$4!#ff9!'DB=!$d'$GQaQO2Q!$2P$fFQ`5QaQf5fCf6!0A~Bp!$bVX!0_\`a!?P20!#9w:s!#9w-R!#DC'!0wqB!&Br,!wK0!s%&<Q1>fRQ!$Lm|5!&@3+1SaS!tF&aSQ_4!2L6E!sN&!@rpS!uf%3~!=J:BaT!sQ-!=J;@aU!sQ-!=J<@aV!te;iQ_!%QK-aWQaWQ3~!sU/0!&EM<5QaA!@wB0a@!@wB3!>m}%5Sa!G-}9!t@$!yS'!#;g$BEQ!3`|9!u%$F!#>W3YfiO3Q!#;;1!sZ0:!sZ2!3`y,a!-z'$!#JA&aEO2Q!#;R,_CfU!#9>-U!sj%}!s}$O!v\/Z!#K3$!&5:&Q!s7'!tW+!s7&Sa[QaZ!&5=,3~Qa!9F6'Qa[Q!Ft3,!t5$N!u42Q1>!#:e>Z!#:E%!#:_4[!#:_>\!#:_6!#:\/aL!/|8E!#<,$\!#:d0!'XmD4SQ4J!+,i1Y!$+R-Sa]!#9a'!=?`u!&'TL}!&'T$a^!$+v+!$y~<!s}G!Fh8+Sa_!#}bD!,X4D!/VlE!#sdD!uV+!sr+!&'2+!+-=q!=?j&!#Fr$!1y~%!{Y+!&%h&!,jT&!F};,=zQPn!#L<%if5!sZ-2QR=!#=G7!#=MC!s+$aSa!#=V$Q3~Q1iQa!4,7-a!6I1%aa!}D%!#Dh$Qa\f5!#BA2]Q1Lfyf\!#57$f6f7fKfM!=@_:!%~a:4m!#=kZ!#q@Bp!#q9m\f^!CTX$b!#>}D!9~E,Sab!#8P'Sac!&ZtM!yZ01!#?$,G!#?$}!#>s-^m!#>sH^m!#>sUaTQaUQ!#=S?!?B+-adQad!#=SO9!&[z0a8!&[z0!#=G;d!#:d%!0E5$!&[~%]7Q!&[d7a;!&[M5!|,+KQ1LfgfJ!xl'!&~F%af!&[R;a7!&[>,a!&Z#0!se-!$cv-_CfJ!#=X-J!#=X&!#Y/%!#=H,=!#=H-a>Qa=!#==1=!sD/!#==1^s!#==A^xQ^|Q^~Q_2!#5[5!#:},!3P<D!#:}}y!#:}%g!#:}+!#:4F!%6kD!#:4hg!#:4xSahQ!#8A,a!9A2%!#Et%Q!%JB$Q_0f5QaBf6f7f@fB!#7nU!&5yX!$#v85!$#v44s!s+$t!s+$u!sh%!#sT+`{!'V@%!#jN1Yf1O1!#j+'Qa!&kv%!sJ22O1fBQ!#oP$!{F&!#jv7Y!CgH$Q!#o@&!98z%ai!#jz&!#8'`E!#8'~!#8',_W!#OxIW!#8'tabQab!#7sN!#dt;!>jq,Saj!#7`%k!#7`$n!<Cl,ak!%Zq0aXQacQPv!4o@$!#L0$H!%ZG+Q2Hf[!#7-'!#Nc4^m!#Nc3l!%Z_9!yH$9O1!#jp,!&@C%am!#jp'!#8U3e!tM-a!?a-+Q2HQ!se-!#8U1H!#8U-H!#8U'6!#8U26!#8U/7Qa6!#8U16!sD/!#8U'!#:,$!#NW4_j!#NK-_n!#N?'_r!#N'=^y!%NE@!8y&2!#4o1R!}+&R!#4o'PO1Q_s!#Ez2Yf@O1fPQ1LflfO!#E~,<f>!#56U!%@CQ!#4^6!s+$!$4P9:!&9C&!t=$!sc0!#^V>0!t='5!$;k'1!sL5!,K{$0!&7[&!#G]+1!u%%!&7I'G!va+!4^i$Q]|!zw%!&E5%an!$u4$!sV31LfN!':w&a!&D^%ao!sR&!us-!zq%!&=bF!#7~$3_!F0W%!&1x2!G_0:3[!}K&!?Kq$aq!ug$!G^m&!,8n9GlSarf1g04ISSas!CE^$!4`w$O2Sa!&@9%at!,8w/!+DV&3^!'3b$!#8J<26g04K4g04K]SauQ!s%$!sl$!/8~%Q!s;'Qauf1Q62f1Q13f3!/6<$O1SavO2Qavf0!#65+!#8&+!xu&!/6^%i4v3mulp?100014vQ14Q__O2O1!?gS5!&|T&3^!/uu%!~Z&3]fGO!&|T03^Q^:!&|70IO3Saw!s6,JO3Sax!#6853]!4Fl$!#5x/arQ5BQas!CD1%ay!%p-'a!$-@%az!$>#$!#5|53]!5+C$!t9$3!56z$!#5|'!se,!#5|-3x!tA,Sf8O2Sa!-$I$4Sa!&9A5a|O2Sa}O2Sa~Q3{Qa!&9D'!#5]-!$LQW!#D]-!&]=;!#D`E!GBg-!$L&EGZQ!5:5$!$K|$~!vy/!$KZ%!w`2!>s@$b0!FW2&!#Sj&!#lG57Q1IQa~!w>$}!t'&e!s:1]!s:$fK!#6:,K!#DVF!~X'!~M8YQ!#Sh&!}<C!#B`F3!#B`~!#B`,3H!#B`H3H!#B`t`kQ`k!#B`L2Qaq!~{1ap!~{4`l!~{'awQ!~a8`j!~a:`Q!~X-b!$RM%b1!~X<^9!~X-`!?|k+Q2HQ!se-!~X-g04LBQ!~K&!$C>0!tO&{!Gnm'b2Q`!:T1%b2!$C-0b1Q^!0&<%b1!$BE,!#39,!st%sfUf:O2!Gn1'b!#K;%b3Q2gQ`s!|+&!$BU0!sb+Vf;O2!FT8&Q!$C_&!sK/!}F,!$B4'!sd+Xf=O2!Gn#$Sb4!#5+4b!t_$!$7z%b!$7z'_Cf<!#Dp-<!#ly,^!#ly-b!#E$2b!#E$/2g!s7'Sb7Qb!#E31b!#E3+b!#E3-4Q!#E37^Z!%lR/d!#E3'^\!#E3>_!#E3?^`O!#l,B!#WU,!$z}E!#WUR]h!#VuI!EN-D!#Vug]!#Vuy!#I%/!9dR%!#Ne%Q!&-@$Q^`!#I%'!{#+afFO2!FP_&!9,,%:!#H|T!#:2$p!#Gk<1!#GE2!#:6T!#Gq10!||'!#G;'arf4QasfNf3O2f2!42r$Sb!$Qu%b8!#Gq>!%vy$b!+}J%b9!#Gq4!&]$~!&]$@3!#JS%!96b$!+E,32l!$[j>!E%~%!+D,,2S!sV@S!sV4!Hv25i4w2I!8yD$!#},$3!#Ma$0123i4x2!Hvl$4xi4y1!vQ$4yi4z1!2%<$zi4{4seg!#N3${o").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#,<7p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g00;fS10g01aQO1g01bPg01B<S11g00_nS12g004DS13Q!s%1g004iS14O1O1S15O1S16O1S17!s7%8O1S19!sy$d4Q11Q12Q16O1O1O1pB1000Q!tE$dV!sJ$f^S1:g000OS1;Q1:!s%$;Q1:g01hCf9f8f7f6O4g00DYS1<g00CYS1=g04N0f7f6f5f4f3f2f1O7g00D9S1>O3!sm$<Q1=!s/$=f0g01ioS1?!t-'=g04OZS1@f9O1!sN$=g00hcS1Ag00:<S1Bf0O2S1C!sC'2>SS1DQ!s%$g028;S1Eg00N<S1Ff:g003IS1Gg003fS1H!vJ$!vB&Ig02AUS1Jg04Q>S1Kf<f;O2Q!sL&!vv,WLS1L!s]+MO1S1N!s2%OO1S1PO2O2S1QO2Q1BO2g02<NS1RQ1Bf2O2O2Q1Rf2Q1QO2O2g04RcS1Sg00FZS1TQ!uq'O2S1Ug01lXS1V!s9%f8f7O4S1WQ1TQ1UQ!s>+6Q1B!wA$:ZS1XQ1UO1S1YO3O3S1Z!t7&!v='4THS1[f<!sj31g00i`S1\f:f0O2O4Q1YO3!sL'W!s4$O3!sl%Q!sg%Z!sj7R_S1]f:!vS$4O1O2S1^!ss&O3Q!tH:2O8S1_f0O1!sQ&S1`!s-$g00b0S1an010!s#$20!zX$!s7/1!s7Gi201xi212e'i221sn20011!st$121!s%$2S1bQ1a!s%5i232n1i242nni251ni262opi271ai281bi292sxi2:2loi2;1ei2<1ki2=1in011230008111241012530126127128!s1D4012912:12512;!s4&<12=125Q1>!v@$MaS1cg007ZS1dg04UnS1ef<g04WYS1ff6f5!zP%gQ1ef<Q1ff9f8!s9%hO2Q1dQ1]Q1hg04Y?S1if<f1!yI%]Q1gQ!s7$4O!zy$O2i2>1HpB112>f5!}Y$!}u%b!t\$Q1@f:O1Q1Ug009=S1jQ1Uf0O2!sM$UQ1@f;O1f0O3!{O+!s@,=!s@'!sx%!~b,f!~X&Q!~D'Q!~?'Q1EQ1Ff?Q1GQ1IQ1JQ1KfAf@O2Q!}='k!}=&Q!}8%7!}8'7Q1k!s2%S!zP3=f<O4S1l!s>3;!|v$!{2&S1m!sh+!{{'A!{B4Q1\f?!|_6l!|_4AQ1m!se6]f?!|Z,!|W0AQ!|3&Q!|-f!{v7!x@&c!y7$efBQ1f!#5h$O2S1n!s9+?f>!s9%oO2S1p!ye'oQ1ifBg02alS1qf6O!yj,n!sA$f:!s]%rO2O2!yh%i2?3Hde!s3$?f1!y73@O1!v:-f0O4!yD,!s%%AQ1Bf1!wY,!y=1@!y=0BfA!y=-s!y=18!y='8Q1s!y=:>f=O4S1t!s>3<!y=1u!sh+!xY'B!sX32Q1\f@f1!y=4t!y=4BQ1u!se6]f@!y=:!t;7_f1!#6i'!yYl!yE&A!#;-%!t~$jQ1=!#=6$v!wo'!sF$3O2!~I%=!s=05!s='!xB,!~Z,!x:1E!x:0GfF!x:-w!x:1=!x:'=Q1w!x::CfBO4S1x!s>3A!x:1y!sh+!wV'G!sX37Q1\fEf6!x:4x!x:4GQ1y!se6]fE!x::!t;7_!|i$!x:y!~Y'JQ1ffDfC!v}%z!s9+!w=$O2S1{O!#9='{Q1ifJQ1qf>!~Q-z!s<$fBO!#9=%S1|!~Q'@2Hs!s2$@f1!x|04O2S1}!tY&!~D/!xx1D!xx0FfE!xx-~!xx1<!xx'<Q1~!xx:BfAO4S20!s>3@!xx021!sh+!x<'F!sX36Q1\fDf5!xx320!xx4FQ21!se6]fD!xx:!t;7_f5!xxf!w4$;!s%$c!wU+f1!#=[$!#?W$F>S22f2f1O2S23!#JL$S24Q22!sN'!s]'!sJ$!s]$S25!#Ju%25Q22f3f2O2S26!s;%g03Wg!sc%f1n20!tb'!#:0$000i2A1mpB012A!s+$!#?a$;Q24!yQ$A!s+$5f0Q1Bf7f2O3Q22!#>,%!y/&IfH!y/&!sa$!yZ1H!yZ%f0O2S27!yK1@!yK'@Q27!yK:FfEO4!s;3D!yH/!sb+=Q!#5b+!tS1I!tS&!vu$8!tS1A!tS'AQ28!tS:GfF!tS5E!tS1!sb$!#6y1!tT1K!tT&3O2S29!tT1C!tT'CQ29!tT:IfHO4S2:!tl4!|N1;!sh&!#8><[fN!sj3>Q1\fLf=!#6Z3!sG'JfIO4S2<!|o4!sq'2!#KE3H!tf1=!tB6]fL!}=:!tp7_f=!}=k!#6~&QQ1ffKfJO!|B$>!s9+NfM!s9%?O!#6~&2?Q1ifQQ1qfE!#6~+2>!s<$fIO!#6~&2@!#6~&B2Hc!s2$B!#6~+!y%1J!y%&!s^$A!y%1B!y%'BQ2A!y%:HfG!zW5F!zW1!sb$S2B!#8=5[fM!sc3=Q1\fKf<!#6Y3:!xh4MQ2;!se6]fK!xB:!t;7_f<!xBU>O3g036LS2C!vm0L!vm&4O2S2D!vm1D!vm'DQ2!s2$S2EQ1SQ2=!s6$S2Ff1!y0&!vA$2E!vO/2F!s4$O2!#7b,!tG-M!tG&5O2S2G!tG1E!tG'EQ2G!s2%!wO-!xA4KfJ!xA5I!xA1GO!#Ja2RQ1ffLfK!uO%H!s9+OfN!s9%I!{-,IQ1ifRQ1qfF!{--H!s<$!{p%O2O2f0!u^6O!u^&7O2S2J!u^1!uR&RfGQ2J!u^ENfM!u^5L!u^0!t:%8!sr,!x]&!tY$Q!sE&9O2S2K!tY1!}C$S2LQ1RfIQ2KO2S2M!xM2L!xM0M!xM8!t7$R!t7&:O2S2N!t71!u^5RfJQ!sL%!wf0WQ1ffQf!#As$2O!s9+TfS!s9%P!wf,PQ1ifWQ1qfK!wf-O!s<$fO!wf8!tw$T!tw&<O2S2Q!tw1L!tw6!zs'=O2S2R!w&/!su$V!sE&>O2S2S!su&S2T!sx&NO2S2U!vs2T!vs0U!vs5!t$$W!t$&?O2S2V!tw+!tk/Q1BfO!vd4\Q1ffVfU!vQ%W!s9+YfX!s9%X!vd,XQ1if\Q1qfP!vd-W!s<$fT!vd5!th$Y!th&AO2S2Y!th<!vK+!#CU2E!#CU,!s:$;f2f1O3S2Z!#CS&[!s>&!#Z0/E!#CV/\!#CV&\!sR&3f2O!#D<%g02PW!#CV>!#CQ6[!#CQ2Ff\!u`&!#5a%]Q1Bf2!u''Q!s6$!uV6R!uV0d!u+%!uP'^Q1d!#E}0R!uM0_!uM'_Q1d!#E}&`!uM'4B8!uMKS2a!uP'^!uP/S2b!#E~$Vf3!tn$!s2$O2Q2aQ2bf0fX!uk&HO2S2cf:!u;%XQ2cO2Q1[fc!#4>2SQ1\fafR!#AM;_f!#eZ-!#EX-[fd!sS3TQ1\fb!~P$!st9`f_!st+!#Dy1[ff!sT3VQ1\fd!{t$!su9bfaO4S2d!sx0!su%!#D?2g!sb3cfb!#7E4a!#7E0!sC1WQ1]fe!#>95S2e!t18WQ1_fV!#><W!~q,jQ1ffdfc!{,%f!s9+gff!s9%g!~q,gQ1ifjQ1qf^!~q-f!s<$fb!~q'S2h!#CG&C2H1!s2$C!#CG+[fe!u?3UQ1\fcfT!wO<af`!v+-i!#3W/=!xM22!yM4`!w<?VQ1]fd!#BO9!yI7_fU!w9D>O3Q2e!{63h!st3dfc!y:5b!t|?XQ1]ff!t|6!{T4j!sa3ffe!t;5d!t;?ZQ1]fh!t;<!{o1[fk!sf3[Q1_fZ!vKH!zM+nQ1ffhfg!y_%j!s9+kfj!s9%k!zM,kQ1ifnQ1qfb!zM-j!s<$!z|%!sY%l!zM'D2H!#fM$D!zM/i!u-3efd!vH5c!vH?YQ1]fg!}q8m!zk0!w^6ZQ1_fY!vD3>O3g04ZiS2nfnfmfl!v}8\fifZ!t=+S2o!sJ3gff!sC+pfdf5O8Q1dg04\[S2qfmQ2pO2Q!s0%o!va$2nfo!t@%!sr3hfg!v55f!v5/S2r!sF3\Q1]fj!v84S2sfef2!t\$Q2qfnQ2s!tW%nQ2r!tW'p!tY%!sz3]Q1_f\!#w8+2tQ1Yff!su-oQ1Y!su%oQ2tO!#zl$^Ffq!sy'fgO6!z3$!z6%BQ1KfnfmO2S2u!yw%2u!u'$8O1S2v!sh&`7S2w!#;I$Q2uO2g00dRS2xQ19g01m8S2yfpfm!z8'!t/3ofnO2S2z!t/&zQ!t#%Q!sz,zO2Q!su$Q2yfqfn!sn-!|+$rQ1fflfk!{>%{!s9+!t$$O2S2|!|+,|Q1ifrQ1qff!|+-{!s<$!|[%O!#CF%!tq-qfpO2S2}!tq&}!tq41Kfrfq!s:%!tw't!s7%O2Q1jQ1;!#]l%sfrO!#]l$S2~!#@a%;fYQ2~O3S30eQ30g02KMS31Q1KftfsO2S3!sX%g02KoS3!~v$22Q!s<&!#B:%1J!s7'S34Q32!#GH'dQ1PQ32!sO+34Q1PO3!th%!tb$uftO2S35!sd&6Q1;g006KS37!uS&vfuO2S38O2!#`5$Q1IO2S39!vA,wfvO2S3:!sH,!v7'xfwO2S3;O2!#CZ&!$-,&d!sp,<g00PeS3=g00QAS3>!sc&yfxO2S3?f1O3pB0000i2E2HapB012EQ3<Q3=!so'!t?$3?O2S3@!t9-!sN$7Q1If^O2Q!u&'f_!tx1f`O2S3A!tq2!t-%!t\$fa!tR,!tL;faO2S3BO2S3C!tN/g00P4S3DfxQ3A!zJ&B!uP%EQ3C!si'Ffz!sn&bO2S3F!vP3g04`WS3G!vz,{fzO2S3HO2S3I!z9,}fz!{+$8O3g02[=S3J!#HB&!#HV$!sO'~f{!|0$3Kg005NS3L!t&,|!sB'Mf0O2O3i2F1z!up$FO2Q!sx:p+01@f|!s_%NQ!sv/}!s='O!sv%!sq%S3P!|y+f7O2S3QQ1df7!#m$%f0!t29Bf!#l;$!t/-!tI%~O2S3RO2!t2%S3Sg00QeS3Tf~!vz&fO2S3UO2g00RFS3V!{}'UQ1BO3O!#;I$;!st$Q1]!t0+fgO2S3Wg002lS3X!sF%3W!|U%F!s5/!#Mj+02ES3Y!sB,!z/&!s1$!#3f+!sc$A!t4&hO2S3ZO2S3[!sV%3[Q3Z!xx,g00S<S3\!sZ%3Z!sK&Z!#Pa%!~w$!sp%iO2S3]!t,&BQ3]O2S3^!z<%3^!sV$!s{/cS3_!sP,!v3'!#No&!s4%!ul$C!t-&jO2S3`O2!sH$!sn+TIS3a!sM%!sC%!s`%`!sL$S3b!#4\&!td$!#rh%fkO2S3cO2S3d!s=$!sv/oS3eg00UKS3f!sZ%!sP%geQ3gp-0!s%%!zK'!s%2Tg00;:S3hg00HOS3ig00I;S3j!#59$GfS3k!s1%1GS3lQ!s%-g001fS3mO1O1S3nO1S3oO1S3pO1S3qO2S3rQ!sn']cS3s!s1%^LS3t!s1&m!$5h&3uQ!t6$Q3pO2S3vO3S3wQ!sY$Q!sB,o!zp%xO3O3g00IdS3yO2S3zQ1TQ3hQ3i!t?%!sV'lQ3qO1S3{O2S3|!sB'w!s/'x!sN'nO2S3}O3O3O3Q!sy%~!sy4|!s]4mO2S40!s[,41!s[4!ux&Q3vQ!sP02!sP4!td+}!sP$S4!sS,4!sS640!sE+5!sE'!u}+!u3'!t_+!t>+!sr+!s\+!u',~!sn4!sw>!s\Y!tU=!s\TXQ3hO1!wz%!s$_Q10!sp$g00VnS46Q1;Q!s+4g00JPS47Q1;f7O2S48f7g00<FS49Q1;O1O4f7Q!s291!su1!sj$4O2S4:f3!sM-2!sG05O2f7!s2&6O2S4;O4O4O4g00<dS4<!s\$g00JnS4=g00=fS4>!s;'>QS4?g00?0S4@Q4@g00?PS4AQ4=Q!sL&Q4?Q!sB$Q4Ag00=BS4B!sB:@0S4C!uz%L9S4DQ1;Q1L!$DT,4EO2S4Fg00X1S4Gg00@[S4H!sN$BO2S4I!u-$AeS4JO7S4Kg00L\S4LQ4@O1Q!tG9Q!tB$Q!t=,!#3-$4MQ4G!s<-5O1S4NO2S4OO4Q4JO7O8S4PQ!t'+!uh8!s=<KQ!tdO!xx$Q!t_$I!tL+!tI[!t>@Ig00A>S4RQ4F!t8&S4S!t9'g00XXS4T!x/:Y<S4U!sB7f9O6S4V!tJBMQ!tE1W!u\]g00Y`S4X!wC:O6S4Y!wHJOQ!z$$ZDS4Z!z[%M>S4[!sB$FQ4QO3S4\Q4MO3!w`~!w`&KRS4]Q!{X&IO2S4^!vL+_!tDBg00Zg!s?7O5S4`!v'JIQ4]!wi,O8!ub{!xx$!uR,a!t4D!u+F!~%+L!~E+1S4bO1S4cO2S4d!t=+e!t=,S!uZFg02LkS4f!tQ9T!u#V!ty'4E!#4:$g!v-$!xe%PO2S4h!tz&!snH4O2S4iQ4GQ4g!x$'7!tg<!}w9:O6!t:B!t/%!tg'!t1%!w{_d!sv$i!u_+!srBT!y-\!v2'S4j!ut;;O6S4k!uHcM!#7g/S4l!su,!u4]!v?'S4m!wgE]!wg,S4n!}w%!s$3g00BE!sn,AO2S4og00Bgf0f!#Y7$=Q1>O2S4p!#ak$g00E3f0!$EO$>O3dg00E_!z9$Bf1O3O4S4qi2G4__ffpB212Gi2H8__varmap!s8$Hi2I5__wit!s5$Ii2J4__x1pB012Ji2K4__x2!s4$Ki2L4__x!#Ql$Li2M4__x4!s4$Mi2N4__x5!s4$Ni2O4__x6!s4$Oi2P4__x7!s4$Pi2Q4__p!t0%Qi2R4__p!t0%Ri2S4__p!t0%S!#LHB<Q!$IP$!#N\'f2f4!#MN&!s8&3!#N3$4r!s6&8!#Ni,!$;u%4O2Q1cf:Q22f4!$V5$!si05!sY$g00[KS4s!sA07!#R|$f6f:O2!sa$3!#Y+/!#U%$8!#YH2!#Yv&;!#Rm&f9!sI3!#]w%f:!#]v,!t5$!#]i$f>!s9'!#]_,!s7$<f7!#jT+Bf<O2S4tf!yd$u!sI&:!vQ&!sJ':O2Q1d!t9&!tW1!s+V12J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$Sf!#^M$Kp+01Hp+01GO2S4vQ2v!#[u%PQ4!s1'!#V1&F!#SD%mO2S4wO2S4xO2!#TS%FQ4wO2fmQ4v!s5'Q4xfAf2f3f5f6f=f>fBfCfEfXODi2T7__arith!{p$T!v>,@O2S4yQ1df@!vA&ei2U2H9!sO$Ui2V2H8!s2$Vi2W2H7!s2$Wi2X2H6!s2$Xi2Y2H5!s2$Yi2Z2H0!s2$Z!{O$>!s+$0!#}:$!#}8/!$WD%i2[3Hal!sY$[i2\6__sat!su%\i2]!s6%!t9%]i2^!s6%!tU%^i2_!s6%!tq%_i2`!s6%!u5%`i2a2z4!s2$ai2b2H!s2%bi2c5heq_j!s5$!#h~+fY!yE%Y!$K7&4zeQ4z!#b>%Z!#fh%34!zP+ZQ34O3S4{eS4|Q4{Q31Q!#e?&4}!{Q+!s:'!#X}&6Q35!#f?15!sD/!{^'S4~Q1JQ38!sx%50!sF$7Q1IQ3:O2S51!}#+Q3!}$+Q!#dN/000S52!#cq-Q1KfzfyO2S53!#c{2S54!#eL553O2S55!#eL0S56!v7&_O2S57!~Z,`!tX,B!tX38!#eK/b!tN59!tN03FO2S5:!tF1;Q3Dfy!t'$S5<!tC&yO2Q5:!|P+f{!|M&cO2S5=!~[3S5>Q3GQ3MQ3Kf9O3S5?!#cz%3!w0$@!#d0>Af}!wd$5A!#d0/~!s=%!#d,/5BQ39!#cl:Cp+01@!#co6A!s@+!#co%5CQ3Tp!#bH'S5DQ!#ca+W!#ca3A!#ca%3Z!#37%!#b&$O2Q3[!#7p+S5EQ!#cF$!sE%S5F!w~'Z!z[,BQ3^!#be%^Q3]!vh,S5GQ!#c0$!#b]%5H!sL$]!#c3-3`!#4}%!#ag$S5!$>Q%5I!#c%/S5JQ!#c#$!sN'KQ!#b+'!u9%!#aP$!#;&,S5LQ!#bk$!#ak%5M!sW'c!#;a$5N!s7&!tQ%!$\R%flO2S5OO2!s:$!st,PQ3eQ!#bd$EQ5OO2S5QeS5RQ5Q!#ZP&!#Yf&!#XI&Q!#Ws%Q4aQ4oQ4qpB212G!s+$H!s+$I!xn$!s1$TS5SQ39e!s3$U!s+$V!s+$W!s+$X!s+$Y!s+$!#6;I!sR$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$cQ!#4Y$4}Q4~Q!#3Z$51Q52Q54Q56Q57Q58Q59Q5;Q5<Q5>Q5?Q!{w+5B!|~&d!#l+&5CQ5DQ5EQ5FQ5GQ5HQ5JQ5KQ5LQ5MQ5PQ!v`$!#@y&!vf37Q1;f1O2S5T!vk,!#H^Pm!#H1:3O6S5U!#H1-mO8!wn;!w2$J!#C@$S5V!t~'!#8h&0O2S5W!$9N$!s7$!u&$X!#>Y3QS5Yf0Q1dfnQ1PO2fnfDO3!t1$T!s`&mO2!xr~!xrIO4!#ut/!~z$g04a<!s7&[O2S5Z!#4B%35!#{?-wft!#5T$[g03hN!#5|/!sV&8O2S5\Q3Lf0!sv&\O2!#5l+!#5A&\Q35!t8%]O2S5^g00ooS5_!sp,1]Q5]!sI%`O2!t6,5\f0!st'g010K!tT'GQ1IO1S5aQ5aQ35Q5`!#}5&;!wq%Q5aO!#}I&36!#=_'[Q36O3S5beS5cQ5bQ31!#<e+d!#=_,8!#=_-50Q38!#=_18!sD/!#=_'5eQ1JQ3!#E^$S5fQ!#=_+;O2S5g!#=_,?!#<,'!#<a/000S5h!#=_/3H!#<-4i!#<-0I!#=K2j!#=K%`!#{t-a!#=H+F!#{j=c!#{j?5=O2S5k!t=/Q3Dfz!sz$!t7&zO2Q5k!#=<+|!y6&d!y6$!tH2GQ3OQ3Nf:O3S5l!#4/'O2S5m!#=6+3S!#<Z&n!#8M&RQ1]!yu$RfeO2feO2O3!#<s:Dp+01!$WT$5o!#<v2B!sC+!#<v&p!#<v%!#wC%!#<s+Z!#<s3B!#<s&]!#:`%!#;m$O2Q3^!#Me-Y!sB,!wK']!#<m-5I!s?%5IQ3`!vD,!#<j%!#w/%!#<Y%!#<g,cQ3d!w>%3d!#<Z/!#<W%!#<>%!#;j'!tr%!#;@$!#PX-!#<Q$!s>'!{@%O!#QP,Q4xp+01F!sW,!#<4&!#Kl$S5qeQ5q!wt&!#8O3!#mN,!wJ$rf!#<L'O4!#8a+!#[nE!#dy$17YS5s!s='!#]D$!#l\%2S5tO3S5uQ5t!#e1'!#8^E!#3d'<Q1;f0!ys%f0f1O2f1!x8&!#P%'f0fo!yT&Jp+01IO2S5vO2!s|$T!#5~&!sF$Ip+01HO2S5w!zo&5wfnO2fnO2O3!#8r~!#8rH8Q3LQ5^Q5Z!#8k$bQ1IQ5]f[Q!#5z$5dQ5eQ!#4{$5gQ5hQ5iQ5jQ3DfxQ2AO2S5xQ3E!{,&!$hK$!~W'z!$^N%!#550y!#4K%3O2S5z!#4N+4O2S5{!|+&2G!s]3|!#4T/6!#5k4}!$1C56!tM0!sM$~Q5lQ!#3b'5n!sV'\Q3R!%,@$!#A%%!~d,2NO2S60!~g,2N!~g<!tF%;O2S61!~q+6!$9]%F!s5/!#Ek'62!~~+61O2S6!$oo%!s4$!$,;2CQ2QO2S64!~n%64!s6$!#H1'65!#39'!sN%6Q22Q2Q!#3<-2R!$'B'2RO2S67!w{%67!#H}068!#3L'!sN%9!uu'RQ!$,%3EQ!$Zh&!uM+:!#3]'2SO2S6!#7@'S!se/!#XW&2V!#H{$!#3j'S6<!#3m-2VO2S6=eS6>Q6=!#_B'!#_E3!#}$'!#|n&!#452!#4;,3O2S6?f2Q4:!#{N$!#4B4!#n\s!#4\$MO2S6@!#e&&6A!#fQC!#F|86O6S6B!#l<G5O2S6CQ4RQ!tF+!#szG!#n]P!tu97O6S6D!tuA5t!#l#/!#n$=!uc@h!#iT/!tAH!#n:N!wp/!#mhr5t!u++!ve98O6!#o8\mQ4V!sd/!t^Fu!v7'!#lS'!#<7F!s+$L!s+$M!s+$Q!s+$R!s+$Si2d4__p!#k=$d!}}<!#g}$!#gS%!%#c%4!#@m-3Q1cf6Q2!#Wk,P!#Nx$<!#ju%!#g~&!sq%!{e$EQ1cQ5{f9!s[%5{!%Ib$!#8O%f5!#8~1!s+;!#gI<!#g7/!s+$d!#g=$5!#g-'fA!#J>$6FQ22Q5v!#K2%!#81,HQ2YO2S6GO2Q2YQ6GfAQ5vf5fBfDfEfGO=!w;$T!#:X+5w!%%$$!#Vu~!#VuH!#FL%]O2e!#?#A5xQ5yQ5zQ5|Q5}Q!#=-43Q!#<w'60Q62Q63Q65Q66Q68Q69Q6:Q6;Q6<Q6>Q6=Q5VQ5Yf0Q6FfAfE!#T='4y!v3~!v3Of[O2eO5O6O4f2O5Q2wQ5ZQ5[O2!$t'$g04bES6HfvQ!$U+1rfq!$V]4pQ!$V]-6IO2S6JQ!se7fQ1]ft!$Vg46!$wy$6L!$]A$g04cmS6MfvQ1\g04eTS6NQ6IO1Q6NQ6KO1O2g04g;S6Og04h`S6P!sE&P!sE&S6Q!}x'R!#Y5%!#C%,:S6RO4Q1>Q1?!sJ$0!s/':O2O1S6S!tT%jES6TfvQ6QO!%6h&6Mfx!#Gd%6!%'E3tfs!v=5r!v=1U!u<%!$ZV2Q1]fv!v86V!uD%Wf1O2f0Q!u-+!$e''=g04knS6Xf0O1!u=&!u6$Q6Tfxf0O2Q6Mfz!u&$!u,:vfu!u,5t!u,1Y!u,8jQ1]fx!u,6Z!u,%[f3!#K{$!u1&i2e2c3i2f2t3!%Ij2e12f!$j#6g04mTS6\fxQ6WQ6O!xS$U!x[&!v=$O3!$c5/1!s41i2g2c2i2h2t2!tB3g12h!sT1S6]f<O!$x=,6!$|2/6]!s4$!#88%!$af$DQ6Hfw!v93sfr!vs5q!vs1^O2!sb8gQ1]fu!vu6_O!$$0&!tK'!zS'w!xI&6^!|4&_O1O2!vM'^!vM&!s;$S6`Q!{f1!yF+wQ6`!{Q/y!yJ<uft!uU5s!uU1a!yJ8iQ1]fw!uS6b!tk%c!{Q=Q!{L9y!{L'{!{L?wfv!u$5u!u$1d!u$8kQ1]fy!u$6eO1O2!{I2!{=KQ6\fyQ6c!wi'a!wi&b!{8E!{+E!zq0HfxQ6U!yN&!%&0-6HfyQ6a!zC%yQ6b!yt<zQ6[!tw'Y!tw&!~A&f!yb;zQ6f!yb/|!w`<xfw!w`5v!w`1g!w`8lQ1]fz!w`6h!tk%i!ybT|!yb'~!yb?zfy!u$5x!u$1j!u$8nQ1]f|!$nD4!y_a|Q6i!wf'g!wf&h!y_m2CQ6Hf{Q6dO2S6k!s3&eO2S6l!%/C06k!z90l!#6+36Hf|Q6g!y~1!s;%h!s;4}!v\3yfx!w>5w!w>/!{M36Hf~Q6j!t%3p!$_7$!so1oQ1]f}!wb5!sy&1i2i2_HpB012i!s+$D!#B~6!s/%pB212D!sR711!sR9!tj'JQ!$s_%oAfzfyfxfwQ6^!#Zl%]O2S6mfpf0f2fTO:Q2wQ6mQ2qfyQ6^!}v$!$#02qf{!~C%!#p-,_O!#p-/!#DF$ef{Q1f!$kF$O2S6n!s9+xfw!s9%o!#J>%]Q6oQ1if{Q1qfoO!$ny'6n!s<$fsO!$ny,!tX-}!yY$!tX%3BO2O3g0512f~f{flfkfjO5!#uZ+k!uC0cQ1cQ5WQ1df0flO2O2g02VES6pQ3NQ1\!$fs1mO!#jd&2O2i2j3rho!ue$j!tz%!t3'l!t3=!si$Q6pQ5A!t-3A!$r&$!t-'!t#'!vh+!sJ$Q1f!$-w$O2S6q!s</!$hK&6r!vn,rQ1i!sG&qft!vq-q!s?'fx!vt/!u4$n!u4=p!u4+o!u43D!$rj$!u44!sp:q!sp'!sj/Ep+0!#`1$!t+3Efr!t+5!v80EQ1f!$-=&S6s!s<-p!#ok/S6t!v>,t!u}&EQ1qfx!v>-s!s?'!vs%O!z4,!u<0s!u<7G!v,$!u<7G!{l%!u<'!ss'X!%7e$t!ss7H!tT$!ss7Hfu!ss$1O2!y;2I!uk&C!vm+S6u!sB2F!s~+S6v!v/,v!un&IQ1qf|!v/-u!s?'p!vg'O!$y;0!#Ws$df3fv!u>7!$>5$!u>7K!zA%!#XM$!$3y>Mp+01!%C~%]!sl3M!$rn%6!#4B/Q2vO2S6wO2S6xO2O3i2k1q!yT$k!vQ0M!v5&!x&$!%a7$6y!sB2!#oq&O2S6z!vQ,z!v8&MQ1q!v;%!vT,y!sB'p!w4'O!#4n2!u:-Op+01L!uW:O!zH%f8O2Q!uB%g01D>S6{!sG&P!t7$O2S6|O1!w]+!sj&6|O2S6}!#js%}Q6!%fq$!sc+Qf~O2S6~!s`6~O2S70!s`%70!s`'!$~/,!tK+OO!$}4%7!#]?+uQ71O3S72eQ72Q31!sV&Q!s[$O2S73!#[g$!$$+'!s7'!v=%1J!s7'S74Q73!$$7073!sO+7!$~12p+01R!t9$O!%^a+!$~+&p+01S!sH$!z3%!$}|+p+01T!sE$!s@$!$,7,!sC&U!sH$!x7%!#^v-!$?D1p+01V!sV$O2S75!$|GDQ75O!#r'1!t}&!{&$76!tt,2v!th+6w!#sN177!tW02v!#sO378!tK0!sh,S79!#sK%7:!#tr%|!$&?-}!v-1!yH$7;!u|=p+01@!uoE!sM$O2S7<O2S7=!uw1Dp+01WQ7!#cN'!s6$O2Q7!sj+Fp+01Y!sr,AO2S7>!we5GQ7<!|`0\!s_$!|c$SO3!#4$>]p+01!$>z%LQ7>f!$@m,!#4b@^p+01[!s`'!tr+BO2S7?!sm/!|=&?Q1BO3S7@!#3&:`!t^$O2O2S7A!sz0DO2S7B!sz%Q!%%x,p+01_!tZ$O2S7C!$4u,p+01a!s@&O2f[!u{Ab!so$!uA0!t+&`!s@&S7DO2!v:Mc!sb$!uA%E!sz3a!sC&S7FO2S7G!vJ6D!vJ$!vG;e!u&$!t}7c!s@&S7HO2S7I!t%%S7J!#{W%b!vr,JO2S7KO!$/J,7KQ!#{a2cQ!#{a,p+01KO2S7L!#y/%cQ7!#7y%F!s5/O!$/a0!s=%!|m&7LO2S7M!#70+!sa%d!t0,!sG$NO2S7O!#7?%OQ7NO!$/~2d!s;$!sF$NQ!%%t2p!#8}%7P!t-&eQ7PO2S7Q!|z%7!#|C$O!$0@0!sK%!v''PQ!#{o3f!t+,!to$RO!$0X5fQ!s>%!sl%!#|]/!tZ%g!sl,OO2S7SO2S7!wd$gO!$0r3gQ!sF%UeQ7U!#|$<!s%;!$zT$i!%$y'\QS7V!uG$!%#k'!s%5{O1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1O2S7]!$~,&!%%=07YO2S7^O3!%${/7WO2S7_Q3|!$zv%!sC%!tY%!sq,!sR%ZO2!s|-|O3S7`!s[8}O3!s4%g00]:S7!%Tn$HQ!&AR3!s%~!s%f8!&Bd$!s$~!s$4S7bO1S7cO1O2!vo,40O3S7d!%#c'3yO2S7e!y\2!sV'!w4+L!s%~!s%z4c!vBE!s$yS7f!|N%g!vf&!vr&^!{j1XO2S7hQ!{_%S7iQ7]!{i5!wH'7!#g/$7j!{t'1I<!s-&eQ1;Q4bg01JF!t,$t!w|'4!xj$14!s9'BO2O4O3O2S7k!tZ1[O2!}=&l!tR5!tB&Q7kQ7i!sE@!st&\O2S7m!uC=13!s%~!s%~!s%$7!yn~!ynA!s$+!~-+k!%7;'!w,/g!~M,!x=7!wL~!wL~!wL213Q!|t$!s$~!s$H2Q7d!#:A&!{q-mQ!{f%!s$1!#6l%n!#6l%!#6u'!s8K!%9%8!$;G8!$;S3:O2S7of5!%7Y,<!sG0<O2S7pf8!sG,!%7|-!sO-;O2S7qf<!sp1!s[-!tY2;f4!sQ-3!s='8f<!sw&9O2S7r!%8o$!$=1C!%5r~!%5r,!yy$4EO1S7s!#6y$t!%6#iS!$>KY>O6S7uQ!%4n^Q!%4MO!$NM$Q!%4C'7tO3!%4@h!%3[BQ!%3@Og00_KS7v!s7$^Q19O3S7w!$:{,!$<BZ!wN9?O6S7x!y[H6O2S7yQ4RQ!t^,!%-2~!tD%NO2S7z!$ES&7{!saA7z!tnS!stC!yO'!$Tq$7y!|a,4N!|Y%|O3!ym'iQ7wO3!$Ty,!v;{7|!$DcG7|!$C2/!v,i\!uTKS!uv[e!zl;@O6S7}!vw]!%4k;AO6S7~!%4kb!zv%!#3n$!s+$7yg02n<!yV$tO2O3Q4I!y4Ml!#3=Ii!%62080!%4a6!$G>aN!s+$O!s+$Pi2l4__x8!s4$li2m4__x9!s4$mi2n5__x1!#bA$ni2o!s5$!%3I$oi2p!s5$!#s;$p!s+$!$HA/!s+$d!#V6S!%3:'3f6O!%3\04!#Ww,f=!#XM-6EQ1cf?Q22!$Gt0!sR&6!s_%!%3M19!#\O$f7f?!#oH$!#XQ+<Q79!sR'cfBQ22f9!#ki'!#qP&=O2S81Q22f=!sB+!t#$>!#m~$f;fA!#pE$7!sF&O!%2],BO2S82Q1dfBf9!sc-@Q3Lf<fBO!&Jx+=!tD/CO2fI!s7%82fK!#f?&!tA$]fAQ1_!&Rl$!#\T%!s|+!ux$7@!#f;-!s+t!%43N!%xS$m!s+$n!s+$o!s+$p!s+$!$L@;!#bJ$kp+01jO2S83!$LO&p+01Q!$LD-!#c<-mp!#gV&S84O!$Lf0i!#^R+QO2S85O2S86O!%4~&iQ85O2fVf=!t0%!s}4!%{N$87Q83!sV&4Q85Q86p+01ZfN!%5O'DfKfLfMfRf<fefffhflf{OO!}i$!$f<%fM!wn$ei2q3H1!$,C$!~>%!$Jg=012Zi2r2x!}_%r!$JgD!%5THs3Hd!%45$s!s+$!$KB;i2t7__sat!u$&ti2u!s7&1!s7$u!s+$!$~h1rg00bPS88!~W$B!s+$<Q!#h=1T!w]&O!#wb6!sC$!{L$!|1$!#we$!#yv/U!#yZ%Op!#df$O2S89!sB2!#t|&O2S8!%=&$Q1]Q8:!#yZ%U!#yv%I!#yv+89!sB'p!#fk$!s$%S8;i2v2Hq!zn$v!w#$k!uJ6Sp!#wK$!uJ8!sC$!$ru$<!#k&%!#sS$S8<!#nA$!#lh<!t]$!#vy%!$2^+!$,`$!#lR&8;fK!sd9Wp!#w$&!sd/z!sd%!tB&!#kv&f0!#ku%S8=!w7$!st$1F!&:}&BO3Q2wf2f3!#u\'8>Q2wf1f!#4B'Q1F!&;:$!sU$S8?!sO%Q8?Q2w!$Yn$!s8%g052bf!&[7$3!&;S;!s+%12!#:i$7!u#&8=Q8>!#4N,8!s+$7f0!xI&G!#w5%S8@!#|j2!v-$VO!#|j%8A!#6J'|Q8AO3S8BeQ8B!#|j+X!s[$O2S8C!#|j1!s7'!um&J!s7'S8DQ8C!#|j08C!sO+8D!#|j5Y!t9$O!#|j8Zp!#vy&!#|j2[p!#vi'!#|j4\!sH$O2S8EO!#|mD]!sY$O2S8F!#|mE8!%yB012EQ76Q77Q78Q!#{V&p!#ve$!u&+p!$'\$!tx/p!$+n$S8G!#{_@G!#{_HGO2S8HO2S8I!ti0!#{_$^Q8GO!#{_,^O2Q8I!#9'/`!sr,HO!$$C5GQ7GQ7Ef]!}hAdp+01aO!#vL5b!s@&S8JO2S8K!#xN:7!#Cm$F!#vI+!tg+I!|i&O1!#ws:g!tR$!#4j$L!tP3e!sC&S8MO2S8N!#{I&Tp!#uY+!#wf+!$tI4e!#wf%7P!#<8%!#u:$O2Q7Q!#wO3!#uV%!#wO%!|&$O!#wO2!#u4$S8!sO&8P!s6$!#wB1!#uY%22!#uV%!#wB&7SQ7T!xC%7TQ!#w$5!#uD$!uE'!$s2/!u5%h!vx,!tn$!&P_%!#w$0hQ!s>%!}w%Q!sl/!#>O$i!#vf4!#?H$S8ReQ8R!wo$!%$W1!%9vE!#L;BR!%Y1,8!#O4,!%gY880O6!#J|B!yb$2Q!%9v%8!#@O&1!#H90!|l-J!#9J&p!$1}$S8UfgO2S8!#@c$T!{$6!#{'&O1!$d|$!#AAG!#@gB!sR$!$d|F!%Z:$!#@J5fgO4Q2wQ8@p!$3P$!~A2p+01W!#<3$7;O!$HJ4p+01[!#?d%!$4f+S8W!sB2!#9H&O2S8!&Tw+8X!#?d%[!#@$%O!#@$,W!sB'!w'&O!$:x2p+01Y!tj&>!~/$!#B_%!|q$Rg00j=O2S8Y!sX+!#;r$S!u<'g019!#An$Q6wg00N\!ws&BQ1P!#<2+8E!#;%%Z!{u'!sJ%8ZO3S8[eS8\Q8[Q31Q8F!sP&]!#;x,F!#;x2!sK'^Q8F!#;x1F!}#,^!#;x'S8_!#;{+^p!$1T$S8`!sm&aQ!#<%'7CO2S8b!#;x+7D!#48+!%+>28c!#;X/8J!$7n38d!#9i/8K!#;D0S8e!#;G8IO2S8f!#;J/JO2Q7M!tN1g!#;82L!tP5h!tP07N!tP3iQ3GQ8NQ8LfaO3S8j!#:A>hp+01e!vq%k!#8r2f!sC&S8lO2S8m!#:D0S8n!t$?!zg$!&QK$8!%:}3g!sC-p!s}/S8q!%Qn=k!u%$!s]%r!sz3i!sC-s!$3e%8tQ5!#WQ$>!#3?q!#L]0!{U%8]Q8_Q!z<%8bQ8cQ8dQ!y$28fQ8gQ8hQ8iQ8jQ!vb+8q!#RD%M!{&$!ux%8t!%L+9!%Kz[5UQ4n!#]i-n!%K_H!%K\'f1Q1df0Q!#LQ&df1!s2$!#8Y-!#U:$!#U$%!{R$Q!%0U$QffO!$vB%!w[~!w[&O5Q1dQ7!'=%'!~x$uO!$Gl&8^!#4i-CQ8^O3S8veS8wQ8vQ31Q!#3U'x!#4i,`!#4i-8aQ8`!#4^1`!sD/!#4^+yQ1JQ7!#J8&zQ!#IR+P!#IF/!#A^+8u!#H{>P!#G1?!sb0!$FS+!#ED${!#5c,H!#JQ7!zG$cO2S8|O2S8}!#5}2~!#5}0M!#4S39!%ks/Q8!#4S291!#5}8LO2S9!#JI0M!#7U+R!tV293!#6,2O!tX5!%b507S!tX35!$C=2hp+01!&Wx$96!#4,/j!s@-7fdO3S98!#5Y+8t!#4q%99O2S9:!#5s>lp+01i!sp%;!#4w2j!sC+!#4t%9<!t$'=!#G\'p!$C0$Q2!|g$`!#ba%!#67:np+0!'DR$S9>!t>3l!sC&S9?!tA,@!%:e;!&<U-!&;u'!%:xB!#|w$f4!s6&6?f4Q4:!#}N/5r!#}H-!#}&E!#G<?FQ4]Q!#wD+2Q1OO1!#rO~!#rO%!#s|+!$r]$!#Hd%9AQ6B!tF~!tF&7sO2S9B!u\'6D!#p8bi!&/J/!srDm!sH,!%8@<!t?C!#xf/O!%85h!{36df1Q!#8^$cQ5{f5!s0+!%EP$!#]:$Q5{!#kc+5!|~$f5!|{&!#4:-!s+8!%79C!#ik-!}Y$mO2S9C!$V{$9D!#>P%T!#9'$9E!s3%9C!#MY+TO2S9!$Kn$fAfifkfzf|O;!#<Q,!#MGsi2w!#f|%!%Ph$w!#<h4!s+$!&xa'Q8Yp+01RO3e!#4B$g00e<Q19p!#cV&g01NH!s4%1O6!#4m5^!#Lz%R!#Lz$!su+!#J_%i!sJ4!sH&S9GeQ9G!#Ls$p+01S!sV$!x>%]!t10`p!#_%&p!#_L$S9HQ1]Q7Ap!#^O%9!',&+9If0!#NQ$9H!tM&!sf$XO!#NQ%!#7V$g03CX!t:6_!t1&!t:%XO2S9J!sJ8\!sJ'[O2S9KO2S9L!tQ'!yK$SO2S9M!s6$J!se5W!t]'Q!#@b$8xQ8yQ!#?c-7!#`#-Q7F!#?c+K!#?c=7H!#?c?7!%a11!#>%8J!#aI1K!#=~+N!tJ=p+01M!tLAP!#A12GQ8mQ8kfb!#`<'8q!#U+3Q97Q3LQ96!#KT/9N!x,6jp!#_>&p!#A]$!wF$7p!#LA&!#<s$9<!#{`H!#<B1!$Pm'rO3S9O!s='v!$Fx/3lQ3mO1O2S9P!$M3$9QO!#<yJ:!$;e+!#=+%9!$:p%8O2S9R!$;S6!s+$7rf6!$;Y,5!$;e89!#=Z-!#=\bM!$1N24O!&@J,6!uy%S!$1N+IQ7wO3S9T!#>$ck!thA9S!&D'0!t6[9!$7W;<!%Mn^!$/f;=!s|H!wZ@!$/],4iQ5tO3S9UQ4IO3!$/|24O!w|&6CQ4F!z_$!$/}7!w/@U!s|-MQ6C!$=_,!$/Ol!s+$l!s+$!'OC$!$-j0!~#H<Q!'^@%!%Nt$8O2Q!#w{%1cf:Q1df9!&:g$!#?7+9O2S9Vf<!s:%9Vf>!#9Y'1]!&;>$S9W!#i_%!s:$9Q1\f7!'={&!$+2%dQ1]!$/@$Q1]!sD%S9X!#@/_!$'X@!&8q59?!$'1-R!#S+%!u\$WO2fW!s<%9?!#K]4!#;'+p+01jQ9>p+01g!sO5hO2O2fJfSfgfifoOA!xT$!#VH~!#VH%!xP&!#t_1EO2S9YO2S9ZQ1cQ23Q22Q3Lf3Q8H!#|T$2!s0$O2S9[!#:h%2!s>'G!sH%1!s0$O2Q!'V~&S9\Q9[!&A+$!#|L'g053FQ8G!#{l%4f0!#{lA!':n09ZQ9\!xb-!':w,]f9f3O2S9]fR!#Xf&aO!#Xf,DQ8aO3S9^eS9_Q9^Q31!#Wl'9`!$y7,!#{K/8zQ7!#{@17!#{@,z!#Xf+9aQ1JQ7D!sx&bQ!#@%+FO2S9c!#@++8J!#>`+I!#U`2d!#W80|!#U^4e!#W80}!#U^2f!#@58KO2S9g!#@8/LO2Q8O!tN1h!#@32N!tP5!%{g0!#Wt/!sF$jQ3GQ8pQ8ofcO3S9k!#@1%9NO2S9!%y}&99!u{'SO2S9m!#UI-87!#U2+83!#T{+n!sI$!#azS!#sQ,8S!#6eBS9o!tQ$T!#s>%1!uU0JS9pQ!#rj&!}h~!}h'!zk%9`Q9aQ!yl%9cQ9dQ9eQ!xX29gQ9hQ9iQ9jQ9kQ!w-23LQ1]fDf>O2!#y8$3Lf]!s0$!#Cn'n!$o`Q!#Cz37h!s/'_!#Cl&!&o\&!#D/+}!#DO29PO3!$_/%!$ZH/!#D,B!#CW-p!#CW/4Q7o!$Y3,9R!#Ci-S9q!#DE9!#Dj$=!&jY$!ss+=Q7q!#DG,7rf=!#DGn!#D2'M!#D2$r!#DW29BQ9SO3Q!#D9e!#YsD9S!t1'7x!#B=m7yQ4OO3!#B20g!#BI%IO3O3S9s!uo$[Q!#BD%MO3S9t!ugK!#BW?r!t$,4i!$Y8-!#][}Q!vf+!$Oc\7{Q!$OHd!w8-9B!s/&6@!&bU&!$nd&S9u!#FT'!xv$s!w@g6@!w@,5t!w@9!u3@!s`$9U!s`$Q4RQ!y#+!$P0t!s+$!#G_-n!s+$!%H/$pi2x5__x1!#SU$x!s+$!#H$U!s%/<Q!&X{$]!#G/$<!#H4-Q81!#Gh$!#[]$]Q9X!#G]%:!#Gj%!#GW$3Lf5f4O2!$P<,3Lf3!&[r$!#Hl+?O2fB!#H}->O2fD!#Hp-=Q1^!s}&!s8&;!#IC$!s2$>!tC/!te'f;Q3Lf8f9O!$O$%!#9X$!s7$f:!tk%;!+,h$!#I5C!s+5!$Mylx!s+$!&[R;mp+01lO2S9v!#In-S!#In&fX!#IQ%!s/%S!#ID/o!sc&O2S9wQ9v!sC5g!#G;$!s=3]!#JI&h!sB5i!sB'kfaQ8UfBfHfKfTf`fGfhfjfofAOH!#?f~!#?f-O!&ZN$>Q22!xL%2O2fQ!#=3$1?g0541S9x!}w%!s-&O2S9y!#B}$!s-%T!{P&!s-$!%X9$;Q9Y!si$;!$p_&Q10!s4$g054[g055JS9zf0f1g0569S9{Q1;g056cS9|!sf$|!s7%7MS9}!|4$4O2Q!s1&!&9d&O3S9~g058!$GN$!%XS'3!sO'!&~W':0O3S:1!s}%Q!t<$Q9~Q:0O3!s'$S:2Q3eQ!&j;+5!$%T$1B!s}'Q!%7,%\Q1_Q1Eg059RS:3f1O:!%qC&?!u%%:3O2g05:[!vM&!uk$;C!su$Eg05;iS:4!t'@Q:3Q9zf0Q:1O<Q!sSL2O<O4i2y3lm!&kf$y!&lH$O7i2z7fv_lis!xr%zi2{8hyp!s8,{!#4;%!~D$Q9]!%$p,7!#3<%3LQ9]!s4%7BO2S:5O3S:6eQ:6Q!&Jq$!sc%1]f:f4O2S:7!sl-9YO!&J}$df0Q3LfT!#P`%!{D$FQ!#67'8TQ1cQ2`Q1dQ3Lf4f!#5_%3f!$Ev,S:8!sF&3f1!#Qz%!%Qa&d!#QH$S:!$^9&:9!sR&5f3!sR%!sG$!#Qk,<V!+M?$f0O4!$NX>i2|1!$aY$|!s+$!#Qu0!u3%:8!#5;,!+1%$!#Q~-!#6z$5O2!v9,!v%$!#R3%9bO!#R3,FQ9bO3S::eS:;Q::Q31Q7!$99%:<!#R3,!$9^2!sK+=Q7!$9^17!$9^+:=!#R>+:>Q1JQ8J!s^&?Q!#R>+HO2S:@!#R>,|!#kD+!#ix1S:A!#R>0l!#Pl3:B!#R>0m!#Pl1:C!#R>8MO2S:D!#R>/NO2Q9m!tN1E!#R>2!$,V3S:F!tP1Q!tP3GQ3GQ8sQ8rfeO3S:H!#N$&=O2S:I!#kW+9!#?'$FS:J!v/'5!$$j09w!#RG+9v!#RG':KQ9oQ9p!$Dz-UO2fiO2!#8H~!#8H-Q!yh%:<Q:>Q!x^%:@Q:AQ:BQ!wJ2:DQ:EQ:FQ:GQ:HQ!ux+:J!#?H+F!+Iy$!{:+_!u~':!&IR'!&Ka:5rf1Q6?!#N$a9UQ4RQ4M!#EXP!#G_$UQ9u!#g<%!sf'!#EJN!uW,!#<4$!&K~$!#cx'Q1]!$[w&!v=+3!#Vs0!s+$!#AB%f0fcfDfJfA!#=3%!$99~!$99'!s-$>!#85%:7!#7U$9Y!zp$6!sC'dQ:5Q3LfRQ7!#fP%!#_p$z!#4c-EQ8zO3S:LeQ:LQ31!#^s&!#4],D!#4]-9bQ7D!#4R1D!sD/!$\+':=!t<${Q8~Q90Q!$6Z192Q93Q94Q95Q98Q!$4F'9=!wM+Q9!tp$h!#B^$`!#:u$!#v31lp!#uu&p!$DC$!sD5!&YA%!#YO'@!%J-[!#Y@+7`!$3s+!#Y@'!#v'$!#Y$Y!#X3-!%2@-!#vS26Q7o!#vI/9q!#X\-<Q7q!#XWf!#Q_$[!s2-dQ7yO3!#V8%O!}6&!sG%Q!s7$S:M!#Q]f!#S&-!#r?%S:N!s=1@!#WS-Q4GQ!tIji!#WB,d!uK$!#WB`9AQ7u!#vm^!#[>dM!wn$O!v=g!&Iy%!v=$!#\2%!#7eX!#V?$!#v}&:NQ6@!#v}5!#VH~!#VH&!s+$!$73=!s%;d!#IL&]f:f6O2f7!s&%!#Sm$!+FH%!#V,'W!#9M%6!#V,2<f8!#V,,!s9&9!#V,&4tf?O2Q4uQ1d!#W:%!sO%7!sO%=!sO%!$1-$X!&Hw$!#IF%;!$r$$!#UCQ!$|8sf0Q9DQ9Efbf!$8f$Q9CQ9FfC!#7L-20!#84%!#7j$i!sB5j!sB'dp+01l!sG5!%|z$?fafH!$9d%BOE!#<|C1!#<|hi2}3Hq!#D8$}i2~3Hq!$yw$~O4Q1cQ!$5r$!$5e'!$7>$!$5_&S:!+8Y%e!s?'!$8~%S!#Rg$Pf0!'sj%!$7U4g05=AS:Q!$`G%!$q[&S:!$:-%g05>fS:SQ!s7%S:T!si4Q!sd+!$qE':U!sd%Q:SQ!s2%S:V!#AS':VQ:P!z#%:TQ!u3-!$bD,_Q:RO2S:W!s6,UO2S:!$b++:X!sl,W!sl,i302UnpB2130i313HqkpB0131i322!s2&2!$~{=333Hk!wB$3!$T}$>i343Hqa!s`$4i352!s2&5!#Bw>012vf4f0f3O7!sm'62Ue!t#$6i372U!xi$3!'@4$!$|b%!sx+1!sx8>i384H!&+R%38!tN7!s/%!zo-j!ttB>i393Hs!s3$39!tO7!sy'2127i3:2Ht!sR$:i3;1!s1%;!#EyA>i3<3Hnw!ug$<!s9$si3=2Hp!s8$=i3>2Hj!s2$!u'%[i3?4Hal!td%?!u_?!t,%@1C!se$@i3A1B!s1$Ai3B1A!s1$B!v--!&40&2mQ1aO!&>B'aQ1>O3S:YQ5_!s7'=Q1=p-0f0Q4sQ3=n01128!++\&!ss$;Q3eQ1>f0O6S:ZQ4sg01n]S:[Q2lf0!#O@%!&RJ-D!sk&1020101!'Gs$!sL$D!s+$8!sR-C!tx'i!tx%:YQ!t2$Q:[Q2h!t,8C!t,4G!sL&!v=$28i3C4Hnn!s:$3!s:%Zi3D3Hn!|A%D!sy'!{e+!t,$3D!s+$3!wOB!w-$3C!tY$B!sRCi3E4Hdi!{`$3E!sZI!ua-B!v<'B!v<6@!v<8B!v<45!sL&B!v<'F1!zE%F!s7$@!si4@!yF'}!tD51|!tD8@!xa<!t,%!xa/?!s+$!#^_$1!v'-12|!#9`&;12F!sj-?!s+$|!sj-4f0O1g0000S:\!to1!#6^%f>Q1ff8!#?I$S:]!s9+!#lK%S:^!#6d+^Q1if>g02e2f2O!$qf':]!s>$!%?Y$O!$Zn%!ur/i3G2v3pB013G!t`%2;bS:_Q1:Q1:!tf4!+u%33Zg!,-K$!%+v&r!t49H2b!t4%Hi3I2a!s2%Ii3J3o!'O>$3J!%0P&Q!tLN\L!tLF!tF%!t@%!t91g02D7S:`!t>L^1!t>`Q!t9N_V!t9a1=Q:\Q:\!t<7!yu$DQ1ff>!+rq$S:a!s9+A!&dc$S:bO2S:!#?u&:bQ1ifDg03a;!,4/&O4!y~+a!sD$!#E_$S:d!tz<Ii3K3n!xz&Ki3L3lo!s3%Li3M3s!'VE$3M!#fu+!u?&1;Q!|65!tl6b`!tl2!t[>Ki3N3i!t[&Ni3O3k!s3&O!tT3!~|$;01!,-;$F1112531!,,}+!s1C41!,-;/1!,-;-f0O!%Kz$>i3P3Hkn!tK$Pi3Q2n2!s2$Qi3R2k!s2%Ri3S2b!s2%!$s_$3i3T2k!si$3Ti3U2b!s2%Ui3V2!st&Vi3W1M!s1$Wi3X1E!s1$Xi3Y4segs!s4$Yo").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#$6,p%1p%2p%3p'2g000OS10g00bPS11Q!s1$N<S12g00bng00_nS13g004DS14Q!s%-g004iS15O1!s$'S16O1f0O2S17g00j=S18O2S19!s}%DYS1:Q10f0g05@JS1;Q12f1g003fS1<Q!t,1!s%g6O1S1=!to,!s$KS1>O1S1?O1S1@O2S1AO1O3i201zpB0120g002ES1Bf0Q1@g00:ZS1Cg00;:S1DO1g00;fS1EQ!s3&<FS1FQ10!s3%dS1G!s3'=BS1Hg00=fS1I!s;'>QS1Jg00?0S1KQ1Kg00?PS1Lg00@0S1M!vm%@[S1N!s1%:<S1OO2S1Pg00A>S1QQ!sA$Q!u4%RO4g00AeS1SO7g00BEQ!t;&Q1LO2S1Tg00Bgf0f2g009=S1Ug00CYS1Vg00D9S1WO2Q1:Q!s6$E3f0f2O2Q1WO3dg00E_!t9$Of1O3O4S1Xi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3g00F>S1YQ1O!u#&Zf0i247__arith!sL$4O3g00MaS1[g007ZS1\!sV$2f!u\']O2Q1YQ1]!s6$O2Q1A!v<%ooS1^!tq$2g00R_S1_Q12f2!sN$Q1<Q!x\%`O!s8%S1a!sS$!zi%Q12Q!sV%3!sV&!sN'O3!xz%Q1U!sV$aO2!sS%f!sK%S1b!sv&cg05Am!s=$Q1@O3O6!t+%Q1c!sX&0!sX&d!sX&eO3Q!}D$!sF&1!tE,!tj+!uE%i`S1f!sf+gg003IQ!|[&!}Q$S1h!s6$=O1S1iO2S1jO2S1kQ1V!v=%hcS1l!u&+!tu$!u9$!}Gw!s%0g00WLS1nQ!s%~5O1!s$~!s$FS1oO2n010!s#$20001!yO'g018`!xI&g019BS1pQ1Y!x[+\Q1`f1O2Q1l!s:&O3Q1m!x#$!sO$3!sO/3!}Y&!yI%f!yO&5!xE&q!yo&r!sY&jO2!xo%f1f5!sO&!tw6f1Q1Yf4!s[&!zO%q!z@-kf6!{m,1Q10f5!z^/f0!t8$S1s!sN,g019fS1tf5Q1j!|J'2f7!to&u!u='f5Q1uO3S1veS1wQ1vg00P4S1xQ1_f8!uM&y!s\&zQ!~m&y!v-&!#3P&{!s4'!v+$:!s]&|!#3%%pB1000!s+%S1}Q!t'%7!sL&~!sj%20!sj'~O2Q!sx29!sR%21!sx722Q1xf:!sm&3!s_%f:!sl1f<!sF&4O2S25!sg16g006KQ1hQ!}q$27Q!#5}%h!u^,iO2!s<'j!tO38!sK'hO2S29g00PeS2:g00QA!s|%f!zM%000i252Ha!wk$5S2;Q29Q2:!sf'!t$/!sF$<g00QeS2=f=!u6$g00RFS2>!xj'@Q1OO3S2?O1S2@!xA&>Q1_g005NS2A!#<#$2lS2Bf>!v\&Q12!s2&S2C!#6`$1000Q1!sI%Q1Ug013>g013dO2Q1ZeS2DO3Q1[!tv&2CO2S2EQ1YQ2C!s{&g00ToS2Fg00UKS2Gf?!t0&HeQ2HQ2=Q1_f>!x6&I!#6b$!u$'Q1_f?!sA&JQ1_Q!u-$Q2BQ2J!u&,!s3'S2K!u'0!s>%Q!tq2K!wv%2K!sg'2FQ2GQ1_f@!t8&L!st&MeQ2M!to&C!sB&N!to5D!sA&O!to1O!to/!{v&2P!to2O!to6P!to&P!to4E!t8&Q!st&ReQ2R!tT$CQ1DO1Q!#A%+JPQ10f1O2S2SQ!#@~+JnS2T!#?d+JQ1K!s%$Lg00XXS2U!sB7Q1H!s=9M!tJ$Pg00KRS2Vg00L9!s9$5O2S2WO4Q1SO7S2X!shA2WQ1QQ1R!sV+YO7S2Zg00L\S2[Q1KO1Q!ti:!t&Hg00_K!tg$!#Bt$!}t$3!#=&$2\O3S2]!tJ&O7O8Q1TQ1X!#As$!#Ag$!#A^$i264__x1!}Y$6!so$!wz&f0!wy$!#AA%O2S2^!sB,!wJ$_!#9O%j!#4S/126f0fEfFO!t1%4!s\,DO2S2`Q1YfD!s\&ei272H8!sO$7i282H7!s2$8i292H6!s2$9i2:2H5!s2$:i2;2H4!s2$;i2<2H3!s2$<i2=2H!t?%=i2>2H!u\%>i2?2H0!s2$?i2@6__sat!s6%@i2A!s6%!sR%Ai2B!s6%!sn%Bi2C!s6%!t2%Ci2D!s6%!tN%Di2E5heq_r!s5$EO3Q1fQ1q!{6$g05BT!#;p%O6Q1rQ1t!sB$@Q1wQ1vQ1zQ1}Q20Q22Q23Q26Q2=f;!{j&a!}B+f<!}7/!#7~%O2Q24!}',S2bQ1!sB%!},$S2cQ1[Q25!}$$4!x-+d!}'%!#6[%S2eeS2fQ2e!~l&<!}?&g!sE&h!~o0=!sD&i!~o1i!~o/!s3%S2j!tj/k!~r$i!tk,l!~u-j!~u&j!ts+m!~x&!#64%S2neS2oQ2n!tt&A!tV&p!sE&q!tt0B!sD&r!tt1r!tt/!s3%S2s!tt/t!tt$r!tt,u!tt-s!tt&s!tt+v!tt'!#69$S2weS2xQ2wp-0!#4j5Q!#4^+Q!#4Y8!#3SG!~G%!uW$y!~:&Q!#3Q'!s}9!#3h;g00Y<!sB7f3O6S2z!t%/!#6?WQ2Vg00ZDS2{!u9&2yO3S2|!u0'!uhA|!#6=/O7O8!#4s<!#4k$i2F4__p!#4y$F!wO'Y!#L6%!{x$_!#Pr$!xG'1b!#@u%!#Mk$!#@w0!#4y$!s+$Ff!so$!#>;$fCf>fDO!~b%!#53+Q2r!y<&!z''e!sH$!#4~%!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$EO3O6i2G1H!uV$Gf!vV$\Q1`f4O2!#3[<aQ2bQ2cQ2dQ!~K&hQ2kQ2lQ2mQ!|g&qQ2tQ2uQ2vQ!{'$!{$B!x#A{Q10g017YS2}!xg0~g00M>S30!#:S,<!#Md$2Q1RO3O3g00X1S31Q!y<-!xa?!sj$!~Z&Q1g!~P$!sy%!}M%3!x]$d!~E$!#:6$CO!sm%4!s^-f!#3=%Q!sU$2rO3!x%r!t:05!t:-1qO3Q!#VF%!sC$6!~=%33!sF$S34!uX-!#N@$]!{4&jO2!#Jv%oO2S35!#MI0Q12Q3!#V[$S3!vE/kQ!sQ,S37!sT&33Q37!#MN+8!s_&8O!#MN&6Q38O3S39eS3:Q39Q1xQ!#Kf%S3;!{h'!x7$!#L:0;!t}&!#L743<!zm&1x!#;>&3=!#>g%;!so1!#:P&3>O2S3?!sm1@Q2=!#L^&3A!#<#+=!#<#/=!#8P&3>!#8E,3BQ1!sB%!#8D$3CQ1[Q3?Q1YQ3!#J_&S3D!#<#%!#Je%3EeS3FQ3EQ2=!#;;'3G!#:#+2I!#9u0I!tK'12!#:v'3H!tV/IQ1!sN&!tW&J!#3_+3H!#3_$3H!t_+K!#9u&!#JB%3LeS3MQ3L!t`$!#;#%3N!t`-N!t`1N!t`/!#:b%3O!t`/P!t`$N!t`,Q!t`-O!t`&!#J,&S3R!t`'!#J3%3SeS3TQ3SQ!#3Rb!s+'W!#3:&oO2O3S3UQ!#3P,g00^mS3V!#3U'!#3e'4!s%~14Q1?!#ZMD!s$CS3WO2O3O3Q31Q!#63%~Q2yO3!#5[U_f!vA%Q2AQ!v-&Q3WO2S3XO!#3H$g!#Ek$!#5j+D!#5j5_fC!sm%!s]+f!#P=&3Y!sg&!#5||_f6!tL13!#],$!#6+-35!sD&!ut+sQ!#Zd$oO2S3Z!#5g55!#65%!#e_+!sM/t!sG%!#5]+9!{1&[!#5]'7Q3[O3S3\eS3]Q3\Q1xQ!#[?%S3^!#4^&|!#5]1!#Gx%!#5V2_Q3;Q3<Q1x!#4m'`!#5V%<!sh%2E!sX1aQ27Q28Q2;Q2<Q2=!#Vt&3b!#5M+@!#5M/@!~F,!s2&S3c!~E/dQ1!sL%!~D&e!~D-c!~D&c!~D+f!#5_%A!sq&geS3hQ3gQ2=Q!#V`&3i!#3},p!#3}0p!#3}-!#I8%3!#JL-3!#JL$p!t_,!#JL,3!#JL%3!#JL'3!#JL'!#5J&neS3oQ3n!t`$!#VQ%3p!#JB/F!{,&q!tj03q!tj-!s3&S3r!tj/sQ1!sN&!tj&t!tj-!#D+%3!#D+&S3u!#X2+G!#;L+S3veS3wQ3vQ1!#JFV2Z!#HfdQ3U!#HSG3UQ1QQ!#VFG!#49+!#U},Q!#m|$!}F$x!v>&x!#V-8GfH!#V-3!ws&!se$y!se&y!#V7&!sR$!#4&jC!s+$D!s+$EO3!#@J$Q35!#6C-!tF%!s,$g01:IS3zQ35!sE-Q!~q%3^Q!~9+3`Q!}k23bQ3dQ3eQ3fQ!|I%3iQ3kQ3lQ3mQ!zy%3pQ3sQ3tQ3uQ!y@&!y=2!#xG%!#^B,Y`S3{!#PgU]Q31Q1P!xP'6!xN;!|M'j!#eY$3|g00[KS3}!x6%f!#YI$4Q2>Q3|O1!we~O4O6!#:/%!#js$!s'$f0O!#[t$?Q36Q1t!#F|$Q!#F'$!#6f%zQ1}Q3=Q3@Q3AQ3BQ3CQ3DQ!#CQ$3GQ3IQ3JQ3KQ!#B%$3NQ3PQ3QQ3RQ3TQ3S!#U2yyQ2VQ!#b7'!#U#ZzQ2Y!#TbfQ2~!#TOH~!#TOS!#TG0\Q1`!#bB$[f2!#b$%!#7#%!~^+f!#y9&3~!~^&!#pN$!#TX?2`fDf?fE!#TQ43Y!sl&Y!sl&!#TQuQ12Q3!#_Z$Q3z!zE$!#QH'!zMq!~tCQ!~oW1R!~oK2?Q!~\5@!vps!~K$_!#Rv%!~C,!#XR+i2H1bn211212H000010211000!s'$i2I2b!tl%I!s+$H!#QN%3!#=$+f0O6i2J1E!sG$Ji2K1!#fP$Ki2L2H!s2%L!#T40e!se&8O!#{9%Q1l!#TJ+]Q1_!s+$!#{D0101O3e!so'9Q1;Q1]O1O3eg00dRQ2\g00e<Q2\Q17O2O2g01NHQ17O1O6i2M1t!um$Mo").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#1lTp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3p'4g00;fS10g01aQO1g01bPS11g01B<S12g00_nS13g004DS14Q!s%1g004iS15O1O1S16O1S17O1!s4%8O1S19O1S1:g01d4S1;Q12Q13Q!sJ'pB1000Q!tK$dV!tK$f^S1<Q1<g01hCf5f4f3f2O4!s8$0DYS1=Q!su$m8S1>f6Q!sS$f0g00CYS1?!sN$2>SS1@g028;S1Ag00i`S1Bg00j=S1Cg00N<S1Df0Q1CO2S1EO2S1Fg003IS1Gg003fS1H!uV$!uN&Ig02A7S1JQ1FO1S1KO2S1LO2g00hcS1MQ1KQ1HQ!uh%NO2O2Q!tY'<NS1OQ1Kg04Q>S1Pf5f4O2S1QO2f4!sL%Q1@g05C9S1Rg022JS1Sg0244S1Tf4!tO%UO1S1Vg05CWS1Wf5Q1Lg027^S1Xg000OS1Y!vd%ioS1ZQ1YQ1<O2S1[O1S1\Q!so&3S1]O3O2g05EAS1^g01lXS1_!sV$\Q1Bg027AS1`!s7'!s]+aQ1DQ1aQ1L!uS%]O4O1Q1Z!sL$\!u:$?!s5+O2S1bQ1UQ1_!s7%g00:ZS1cQ!t^%d!sf$g05FeS1e!uC$Q1]O3n010!s#$20!y+%Q1[Q1<f1g05HNS1fg042CS1gg02alS1hQ1GQ1IQ1JQ1BQ1CQ1Df2!xB&iO2S1jO1S1kO2S1lO1g05J1S1mf7f6Q1kO3O3!t1,2Q1fQ1gQ!sz84!sz$O2O1S1nO2O1Q1mf9f8Q1nO3O3S1og05KUS1pf;f7!sa06!t]&q!sd%rQ!vz/:!vz%s!y%$6i203rtsi212p0i222l1n10112!v0&20121122i233dtsi241pi252l0!sM%3!sM&1124125i261xn200112600!sc%3120!w+-101!w:01!zN+Q!|E$R_S1tQ1E!{B$5O1O2S1u!v?-uO1S1vO2S1wO2Q1MQ1vQ!{e/Q1O!s9$QO2Q1hg00:<S1xO1Q1;!za%g05MBS1yf5f4Q1vO3Q1hf0O!tV+Ug05NhS1zg03dES1{f4f!vR$|!si/PLS1}!si5!z[/!y|$w!y|$!yn-Q1zQ1{f6f!x4$~!x}0!s@$8f5O3g05R9S20!xK+tQ1q!v1,O1Q1sf4O5!wt:71l!s@%7!s@,4125!wb00127120i281v!sT%6000210128!wk3!sFC!x3-@!w[$xQ1EO2!wS$t!u7$EO1!xA-21!w{+VO2!vw+Q!vr&21!vr$g00gGS22f0Q1Df1!{y+Q1|!t_40Q1|!~'1!z3<101Q1|Q1~!s%-!wA$7f4O3S23Q23i291bi2:1ki2;1ni2<2opi2=2a0i2>2b0i2?2sxi2@2loi2A1ei2B1in0112900081112:1012;3012<12=12>!s1D4012?12@12;12A!s4&:12B12;O2g02fWS24Q1{Q1>!yZ$2!s/%0O2O3O3f1Q1Yg04^Ff8f7f6f5f4f2O6g00MaS25Q25g007ZS26!wi$QO2Q26Q1Q!wT&g04`7S27!|~'QO2g00dRS28Q19Q1>!vA$2!s$%Q!sv$Q!sq&Pf6f5O2S29!sz%29!xP'!su+!sA%!sp'8f5!sn&1=Q1:Q1>f9!~j/Q1jQ1l!~B&k!~B5kQ1Pf7f6O2S2:O2f6!sc-RQ1SQ1Tf6O1O1S2;O1S2<Q1Wf7Q1lQ1X!#5f+6O1O3S2=O!vi$^Q!#:7,!#66/!sN&>Q1DQ2>!tg$O2Q2=!#:27bQ2;!#:#'Q1d!sN$Q1e!tM%2=!#9m=Q1o!#8p>r!#8Y&;f:Q1r!#9G$pf=Q1hf8O1!#8V/8!#8V$2?!sZ%!uC-<!uC%@!#8S$!#3J7!#8-7!#8%^!~f$i!~a/A!#7|+2AO1S2BO2S2C!x`%2B!x`42BQ2:O2!v+$!#7w-Q1yf7f6Q2B!#7r22;!#6l&Q1hf2!ul%D!#3t/!s_4!#7h07Q2C!ww$!#7h48Q1h!#@9$!#7j4:Q1h!yI%Q20!wd1tQ2?!#7o/2@!#7o;!#7jK!#7evi!#7e/i!#7e0E!~;+<!#7e1!vo$E!vo$Q!#7`&3!#7`+2D!#7`52D!#7`LO2Q!#5W'9f6!#5W$9!xN'!#5\$0!#4F/8f7O2S2F!#4F%F!#4F31Pf9f8!s:%!#4L&;!s7%O2Q1Df5!u6$!uZ$!|n&f0!|c%Yg002ES2Gf!ss+NO2S2Hg009=S2I!s[/Q1Df7!}K&JO2O1S2K!#5U%Yf0Q2KO3S2LeQ2Lg00P4S2M!}z&!uB%f8O2S2N!uO'!sm$O!s4'Df:!w'&!#LN$!s+%g006KS2P!tg,Qg00F>S2R!s\$IO2S2S!sj'NO2Q!s?%2HO2S2T!sk%S2U!s/'V!sQ'!s_$Wg00PeS2Xg00QAS2Y!t5%f1O3pB0000i2C2HapB012CS2ZQ2WQ2X!si&!t1%[!t|+!sI$\Q!tz&Pf@f?!wX%!tm+PfAf@!s:%!u4%!x''BfAO2S2]O2S2^!uw1!tA'!ti%PfCfBO2S2_!tr,!tl%!ti0!#:L%_O2S2`!sv-12Cg04`WS2aQ2^!yB,DfAO2O2f8O3g02[=S2b!xe$Y!xI%!sO,E!tL%cO2g005NS2dQ2`!#=R$i2D1z!tZ$DO2Q!sg;Ff!xd$eO2S2fQ2d!uz,D!s@%gO2S2h!sy%!st%Q2Tf0!sq6HfE!vj%!sk-F!s:%!se%S2ig00QeS2jfB!yr$g00RFS2k!sq&1CQ1xO3O1S2l!{'&CQ1t!sx$Cg002lS2mfC!zU&Q1D!s2&S2n!tm%!wg%G!s=$Q2Ig013>S2og013dO2S2p!xW'CO2eS2qO3!~6,2n!xv%2n!t-&g00ToS2rg00UKS2sfD!t;&teQ2tf0!xM$Wf:f0f1O2i2E1!zW%ES2u!xl$6!yj0LfKO2S2v!|`&12Ef;Q2IQ2og05Se!{k'O2S2wQ2SeS2xO1S2y!tm'v!ze5MfLO2S2z!}[,f3!td&?!td%!t_'{!t_$[!tF%S2|f@Q!t,%}Q2UQ1cg00;:S2~O1Q10Q2~O1g00<FS30Q1Y!s3%dS31!s3'=BS32g00=fS33!s;'>QS34g00?0S35Q35g00?PS36g00@0S37!#52$@[S38!x[$xO2S39g00A>S3:g00_KQ1YQ!sD&IO2S3;Q19O3S3<O4g00AeS3=O7S3>g00BEQ!tI&Q36O2S3?g00BgS3@f0f2Q2IQ1?g00D9S3AO2S3B!yg$?g00E3f0f2O2Q3AO3dg00E!#C$$xf1O3S3CO4S3Di2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wit!s5$H!{z$i2I7__arith!s<$Ii2J6__sat3!s6$Ji2K!s6%2!s6$Ki2L2z!sR%Li2M!sB%1!s6$Mi2N!s6%0!s6$N!sL%Q2Tei2O2H!sh%Oi2P2H!sX%Pi2Q2H!sT%Qi2R1H!xk$R!s+$6f1f0O2n20!#;A&12!#;z%i2S4Hdiv!s_$S!t;-M!ts%!u1'T!t]%4!s6$Ti2U5heq_j!s5$U!|W0J!|W&JQ2HO2O2e!sB+f1O2S3EQ2Rf1!sC&S3Fg00mmS3GQ12!#Ah$2f1O1Q25!wy$2f2O1!u5$3!#3x'f3!x/$!s/$1O2O3S3H!#_l&!sI'2f1!sI%!#4+%!ss&3O1!sA$!#34%S3IQ3H!sB&4O1!t$$!sB&g05TFf2!tJ%f0!v[0!s-%0i2V2b!|t%Vi2W2b1!s2$W!s+$;S3JQ!uM43I!}<$V!s+$W!s+$;S3Kf0Q19g00e<S3LQ19f9O2S3MQ!s3%3O2S3Ng00bPS3O!|X$5TjS3P!sP+Q!#78'f0!#7:%!sa%!#Mt$!#7b&!sc$Q!s^%!s{$R!#7p+!s<%:O2f0!sV21Df9!#<N$3S!t6/!sX%4!t-41Df3!sV$!t',1Df:!s9$!t',S3T!t^'SQ3T!}j$YQ3SO2Q1DQ3S!sU$g05UPS3U!tO$Q!#A549!#7;$3VO2O1S3W!#A5'2Q3WO3S3XeQ3XQ2M!#@]%!zG&:O2Q!#@z-<!#@z5Q2QQ2VQ2ZQ!#?,'2]!#?#-2_!#@n+h!#>e@EfDO2S3Y!#>eE3YO2S3Z!#>e0Q2aQ2hQ2ff:O3!#=d;GfD!#<q&3Z!#=J-!#>@-2i!#=^&!#<f&2HQ1xO3S3[O1S3\!#=t7JfGO2S3]!#=w1H!s=%^!#=z&Q2j!#;n%Q!#=Z'E!#=Z'Q2mfE!#=U,!s2%S3_!#=U0E!sQ$!#=4/3!w1&3_!se'2rQ2sfF!sh&`eQ3`!#=&%!#<l6NfMO2S3a!#<l+Q!#<I'3a!#<I4OfNO2S3b!#<I3{Q2|Q!#;}&Q!#;x-Q!#;s%Q!#;n+Y`S3c!#:F+4Q35!s%$6Q32!s=97!{i$<g00X1S3dQ39O4Q3=O7O6Q3?Q3DpB212F!s+$G!s+$HQ3[g00[KS3e!tx&!#8S$IS3!#:]$J!#7o,L!#8%,!#9J&3\e!s0$O!s+$P!s+$Q!#93H!sR$!#9';!s+$T!s+$UO3O6!#3n&S!~>$V!#8P$3eQ3Rg05V1S3gf3O1O6Q3QQ3gf9!s2$!#4z%N!~i$WWS3h!#4j%!sB,MO2Q!s=%9O2O6O!#:B$R!t=$:!#5]%8O2!s0&2O2S3iO3g01D>Q1>f@f=O2S3j!#9j$!~9&!t$%jO2S3k!z9&k!#:Q%!#V}&BQ1Cf4O2!yL%!#6M$!#\M$f3!#M3$3m!#Vm$2IQ1?f0O2S3n!td$?!sj05!sj+4O2S3o!sj%4!sj&p!#62$!s[$!sa47!sa+6O2S3qO2S3rQ1Mf6!sd&s!sd'!#^Q&E!#TI$f!#TQ'Of7Q2_O2fB!#^-5BO1O1S3tO1S3uQ1WfC!t=&7O2S3v!#^8/BO1O3S3w!#^8B!sN&x!xt$xQ3v!vs$3w!#^893t!#^8/3w!#^8$CQ3vQ3w!#^8?!#^&/!#;n$y!#^+$EfDf9!#pL@f;!#^Y&GfFf;!#^X&IQ1hfDO1f=!uK0H!uK%z!#^@K0!#^@G0!#^@Af8!#Y;,3{!#4o&JQ3{O1S3|O2S3}!yf$Q3|!#^?33|!#:b$!#^?6CfBQ3|!#^?23t!#]#%BQ1hf>!uk%~!#ZN/!s_4!#^?0CQ3}!w~$!#^?4DQ1hf@!#^?8FQ1h!yP&40Q20!wN+!#^B$f>!u~-41O1Q3z!#^D~!#^DZf8O!#^C+!#`Q$!u,,2!wg'3uO2!vr442!#^B+f9!zZ$3~!#^:53~!#^:U2c!~z&!xC%2O3O3i2X2HcpB112Xf1!#4'56!#4''5O2S4!~U$Mf5!u<&S44Q3AO3g036LS45Q3rQ3sf0!#=m$!st%3r!sI$!s4's!s4$O2!sG,!t:+8O2Q3v!#Nt%!sC'Mf7!#\S$3AO3S46!#5<+F!#54+8Q2gO2fC!#545CO1O1S47O1Q1WfD!uC&8O2S48!#51/C!z7%9!#51B!sN&:Q1DQ4:Q4!#a:$49!#51947!#51/49!#51$DQ48Q49!#51M:!#4Y&FfEf:!#5-A<O2S4;!sV%HfGf<!#51&JQ1hfEO1f>!uK0IO1O3!#5-~00!zH/e!x-&hf?!#eV,!x}2:O2Q3y!x}4:!x},Q!#Fl%!y`,!#@U$!sX,Y!#Oo/4<!s;&!#Py+!s[$!#PV$!yw%=!#Ez%4=!sR&3f2O3S4>!#P?&2PW!t4%f1!#P=8Y1mpB012Y!#P0%4?!tv&4<!|w$Y!#Ow%4@f0!ua&=O2S4AQ4;f!#Q|&YQ!s6$!uZ6M!uZ/2R!u3%!uW'BQ2R!sF&!sU+!uT/C!uT'CQ2R!#Si$!uN'3Wg!uN?!uI1D!uI'B!uI1Ef0f>Q1Nf3!tk%>!ws$g03U\S4F!ud&@!#lC$6Q1xf?O2Q3O!#CJ+AO2!~=$!~C'O!~C,AQ2zO2fL!~C6L!~C%G!~C%M!{k&AO2S4H!~C0L!}s%I!~CC!sN&J!~C$JQ4!#DC$4I!~C;G!~C1I!~C%MQ4HQ4I!~CNCO2S4K!}n%OfNfC!~FBEO2S4L!sV%QfPfEO3O3S4MQ1pfSQ1hfNO1fG!uQ0R!~I~!~I51>fOfL!#Ew$!#Q`%9!#U91fAO2O1S4N!zs&Yf@Q4NO3S4OeQ4O!sT'DfH!#Oo$4P!sO+BQ4PO3S4QeQ4QQ2MfI!#UW-IO2S4R!#UZ/K!#UZH1PfQfPO2S4SO!#md0RfQO2S4T!#P]4SfRO2S4UO2S4V!#V$@TfSO2S4W!#V$E4W!t}0!sK$PQ1IfG!tg-fH!t]1!up%X!tS=fJ!tIEfJO2S4Y!#WJ4!uh+UfTO2S4ZO2S4[!#VE+W!s=%\O2fK!#Wo=Xf!vI$]O2S4^!#Vo/V!s@%_O2S4`!#X1:!st2YfV!#?w$a!sq0W!s='b!#oE/!sc%1BQ2H!uc&KO2S4cO2fL!#:%$!t/4[fXO2S4dO2S4e!t20Y!s@%f!#oj'4gQ2jfU!#Xq1V!#Xq/V!#Xq,!s2%S4h!#Xq0V!#Xq44h!xW%4h!#Xq0W!sh&ieQ4i!#Xq9!z2%j!#Xj3fS!yS2!x+$kO2S4l!#9M&m!#Xh+!#Ym3bfaO2S4nO2S4o!t+,}!u%'n!|95cfbO2S4pO2S4q!#:[+rf6!#oA%D!#oA/4sQ2|fE!#o5$4tQ2Up-0!xu'Y!#n2$FZS4uQ2~g00HOS4vg00I;S4w!sD%]cS4x!s1%^L!s-&m!#Hb'yg00GfS4z!s@%1GS4{Q4{g001fS4|!#9R$}O2S4~O3Q!sM$Q4|O2S50O3g00IdS51O2!#[s&O3S52!#pr,VnS53!t%%JPS54Q1Yf2O2S55f1Q!s@$!#\E&f3Q!sE%4O2S56O4O4S57!#\[,JnS58!#\[U9g00KRS59g00L9S5:!t]%WLS5;Q5;!$Iu%O2!#\w%S5<g00L\S5=Q35O1Q!tCVg017YS5>!tN$<Q!tA$!$K0'2S5?O3S5@Q3d!sA'5O2S5A!tP&Q!tHAg00XXS5B!v%WQ59!tA&!uo'2S5C!tF&g00Y<S5D!sh7f6O6O7S5E!tk+!t8@!uq,AO3S5F!ua$?!w$+GO8O8O8!#a$:i2Z4__x!#n&$Zi2[4__x!{w%[i2\4__x!#4{$\i2]4__x4!s4$]i2^4__p!s^%^!|62!~O&3O2S5H!#5[-f2O2f1!#3p,!z@%!#\`$5J!sQ03O2f4!#4V&!s+212Z!s+$!#y|$\!s+$]!s+$^f0!t$$PfgffO2S5KQ1NO2f[Q5Kf\!#4$%[O2S5LfKfNf^O8!v#$Ii2_7__sat7!#bh$_i2`!s7%69!s7$`!s+$Li2a!s=&!s_%ai2b!s7&7!s7$b!sN'c!s=&6!s7$ci2d!s7&5!s7$d!sN%!#8r5QO2S5MO2fRO3!#d}f!t8%c!tl-a!uH-_i2e!up&!#xL$ei2f6heq_k'!s6$!#fx$U!tw6@O2S5NO2fAO3g00ooS5O!sJ,4HO2S5PQ!#;&%:Q1>fP!#H5+BQ3aO2S5QfM!#H85MO1O1S5RO1S5SQ1WfN!tB&BO2S5T!#H;/M!#5b$U!#H;B!sN&VQ1DQ5VQ5TO2O2Q5U!#H;95R!#H;/5U!#H;$NQ5TQ5U!#H;MD!#SX&PfOfDO3O3S5W!#H;=FO2S5X!sY%RfQfF!#S[&TQ1hfOO1fH!uN0S!#H8~!#H86PfM!#iy'0O2S5Y!#[&$g2k'!zV$gQ3JQ!#z#%!sN%!y&&5TO2S5ZO2S5[!s?%g02O8S5\Q5TO1S5]O2S5^!#yR-Q!sU%_!y^'!#z31Q5\Q4KO1S5`O!#z<9Q!s|%a!sh+!s=&!ze&KO2S5b!#zI7Q5Z!#yr0!#zG&Q!t<$!sU5]!#zy$5c!t:,1DQ5b!#zM25dQ!|9&DQ1t!s^$d!#`M&!si&eO2S5f!tM%5dg010KS5g!sZ$!ti&O1!s-$f!sY$!v|$!sE+Y!#Ce%1D!u<&5f!#LN&!sD,!sJ+O2!#MA2CO2O1S5h!#Lp,5hO3S5ieS5jQ5i!#MD+J!#DB$5k!sR+DQ5kO3S5leS5mQ5lQ2M!#M#%S5n!#8F%!w;$o!#MJ/M!sI&p!#Jn0S5q!#MP54UO2S5r!#MJ+4W!#D-'4[!sh3s!#M0/4!$;h3S5t!#K_/4!$;`1S5u!#L}%IO2S5v!#M$+J!tD,c!tD3w!#Ly/L!tC5x!#L|5LO2S5y!tM3zQ2aQ4bQ4afMO3S5{!#Kg;ZfWO2S5|O!#|K0X!s=%}!#J[&!zF%O2S5~!sq,4g!z]&60!#8<5MO2S61O2!zo$\Q61O1Q5eO2!#L79]fZO!$<r2[fZO2S62O2S63!#L4%64Q2j!#Jx&65!#L7+X!#L7/X!#L7,!s2%S66!#L7+S67Q2G!s@$Q2qO3S68!#L=+66O2S69Q2RQ6!$aw$O2S6:!#LC%Y!st&;eS6<Q6;!#LF:UO2S6=O2S6>!#KC$S6?!#LL+U!#LL1VO2S6@!#K;'6A!#LI=dfcO2S6BO2S6!tY$D!t/'!#LO,6B!#LO4efdO2S6FO2S6G!t:,H!#LO$4sQ2|Q4tQ2U!wf$!$#J1!#Iy$1O2S6I!#Ir&!#EAAFQ3dg00ZDS6JQ1Yg02n<!s?$AO2g00M>S6!$<#-!#nM'6LQ3<O3O3!#HE&!#Ed9!#E\$!yc,!#D8$0!z2'f0!z1+!#D3$f0!w4&]O2S6MO!#@O$I!#@f$!#@r,L!#A+,b!s8-!#AJ$!#Bh64j!{O+4jO1S6N!tG&!#BoP1!#BoV!s+$!t6%!#BZ%O8!#6n%2HO2O8Q5cg01:IQ5]!#9',Q!#7?$!#6q$5nQ!#6615rQ5sQ5tQ5uQ5vQ5wQ5xQ5zQ5{Q!~b+60Q!$1&&64Q65Q67Q68Q6:Q!|$1!{_%!{:-!zg%!z77!$+g%!wTU!$+yh!w1U4O6Q5aQ3gQ5]O1O6Q5_!s3$Z!$+q,5^!$+U&Q5]!$+m,5[!s>,Z!$+n:Q5P!#At&!yu$H!#nY$!#hm%5^!#hf/Q!#GW+CQ3bO2S6OfN!#GW5NO1O1S6P!#hi$OQ4K!#GJ/NO1O3S6Q!#GJB!sN&RQ1DQ6RQ4KO2O2Q6Q!#GJ96P!#GJ/6Q!#GJ$!tM$6Q!#GJ>4M!#G$=GO2S6S!#G$$SfRfG!#G$&UQ1hfPO1fI!u+0T!#G$~!#G$6QfN!#h:15!wp$!$0b'6O!$071OfEQ4S!$/h2T!x8%f1!xW,!xB-Q!xB%T!xB%RQ5X!xB0Q!wr%!#LfC!sN&V!xB$VQ5X!xB%!#Lf:6T!xB1!#Lf%!tM$6!#LfNHO2S6W!x4%TfSfH!#m{;4Y!sL%VfUfJ!xZ'XQ1hfSO1fL!uD0W!uD%X!x]~!x]4TfQO2S6Y!}l,5X!$$i+h3HlepB112h!$$j+OfDQ1PfPfOO2S6ZO2S6[!#yC8O!#vg/6!#vg/6\Q!#5?&!sU,!#vg,6]!#I;%6]Q26!#vg04B8!#vgK6^!te&6!#YC$!#vg&6_f0fFQ4T!#ZT$6!s2$O2g01E`S6`Q1:!vC,UfRO2S6a!vC,6S!#51%6ag05XFQ6afG!#K12HO2O1S6b!#J]'GQ6bO3S6ceS6dQ6c!#K1+O!#C0%e!sR+IQ6eO3S6feS6gQ6fQ2MfP!sL&h!#Bx%PO2S6i!#K1/R!#qU5S6j!#K-55}O2S6k!#K-,f!#Be4ZfYO2!sv5l!#K</62!#Iw36m!#Iw/63!#Im16n!#K<%NO2S6o!#K<+!yj$p!#EF/!u\$q!tQ3r!#KI/Q!tP5s!tP05M!tP3t!#q@/\f[!#IJ$!#I[&^f[O2S6u!#]C$S6v!#K^;_f\O2S6wO2S6x!#J3/]f\O2!#K^36y!sq<`f]!#I8$z!sn0^!#D4${!sq1S6|!vS&!z\$}!#Kr7bf_O2S6~O2S70!s{0`!s@$71O2S7!#q-&73Q2jf\!y}%74!#Kx+]!#Kx/]!#Kx,!s2%S75!#Kx,76Q2G!s@$!#Kx$77!#Kx+75!y|%75!#Ku&78!#Ku%^!sq&9eS7:Q79!#Ku:ZO2S7;O2S7!$+=$ES7=!#Ku+!sD$>!yX&5L!#3w'7?!#Kn=ifhO2S7@O2S7A!sY$!s}$B!#Kk+7@!|+5jfiO2S7!u'$D!t7,E!#KkG!#Ka,!#nPXQ59Q!#l]'S7F!#js'7FO8S7G!#KQ@S7HQ!#iF'0O2S7IQ3E!|1-ZS7Jf0fbfRO!$^F$!#KCZ!t1%XO2S7K!#Fw~!#Fw;Q!#6k$!#6E$6hQ!#5e16kQ6lQ6mQ6nQ6oQ6rQ6sQ6tQ6vQ!}a+6|Q2RfR!#k8$!|v$73Q74Q76Q77Q78Q!zo1!zN%!z0-!y`%!y0~!y0-5AQ3:!#Q_&NO2S7L!y;+M!y;,MO8S7N!y;CO!y;$Rf0!sq&P!$b5$!s3%Q!yE1R!yE$S!yEcRfX!t-$!yB~!yB=g05Z!#Lb&6aO2S7SQ6Sg04a<S7TQ6SQ4VQ7Sg05Z]S7UfGQ4!yvk5Q6}Q26fRQ6{!#9,$!y~s!#Xx53!yH$5f!$YO'O4S7V!z>c59!#wO,7W!#z&AQ!#4j,!#z097FQ7WO7!#x>>!zp%!s+$[S7!#Jk$YQ26!$%?$Q3E!#wA+2O2S7!sB$2f3!#@l2!{4%!s+$[S7Zf0Q1PfnfmO2S7[fbfKfR!#RZ%!{H\5Q7KQ26fXQ6BO2!{P~!{P?O3fIO5O3O5!uE&!$p2$!tB%h!#OS&[g00b0S7\O3Q1TfPO1g02[WS7]Q2IQ7]!#I6&7]!#NN%!#Ol$!#^$$\!s@,SO1!#P-0W!#O|1f1O1!#Ot$UQ4!#Ot+f1O3S7^!#Oo>!sI%_Q1DQ7_Q4!#Oj$7^!#Oj9!t8%!#On/7^!#On$!tG$7^!#OnG4c!#O>$WfVfK!#Od;6!t9$mfYfXfM!#Od&[Q1hfVO1fO!u9,7!#U;v!#ON'4\!#Z3,!#OE,i2Hl!{O$if1!ww3V!vC&!w$%f0O4S7`O3!#Tt,!sC'2f1O4S7aO1S7bO1S7cQ1WfXQ5yf1!w~%!#V<,!se53f2O4S7d!xm'YQ61f2O3!$_w6!s`15f4O4O1S7eO1S7fQ1Wf[!#DQ%OO2S7gf4O3S7h!#WA2^!#WA&!yh2f6Q1Df6Q6qO2O2f5!yX<!tQ,6!sL%S7i!yh/f5!yg%\Q6qf5!yf3S7j!#VY=RO2S7k!yM%^f]fR!#VY<!sL&`f_fT!ys'bQ1hf]O1fVf<!yh`0!yh@6u!#Rj,q!yh,j4Hcd!#6A$j!$Wt/!x$14f3O4S7l!xb'Z!us&NO2S7mf3O3O2S7n!#V7$45Q7fQ7h!$W{07f!$QL-7h!$W{4RQ7iO1!$Qr/W!wY+!s=,!y%$_!xy37Q1Df7Q5M!xy$6O4O!us-w!#X|,M!$SE4!ub18f7O4S7oO1S7p!t^4_Q4jf8!t^'!$NF,Q1BQ70Q1DQ70Q4k!#T4$!#do/c!u&3;Q1Df;Q6=!u&$:!u&%!#}1'9!#Sx%T!#WM2UO2O1S7q!#Vy'TQ7qO3S7reS7sQ7r!#WM+!#P$&t!sR+VQ7tO3S7ueS7vQ7uQ2M!#Oy'w!#<]%]O2S7x!#WM/!$sg$S7y!#U,17z!#WP56FO2S7{!$I|/ffeO2S7|!#NS15KO2S7}!s|3~!#WV/1PfhfgO2S80!#V5381!#zX4Q80O2S8!$I|1S83!vp&[O2S84!#Wj+\O2S85!tf&6!#Vw'S86!s/'7!#Wc/^!tT58!#|-5^O2S89!tS3:Q2aQ7A!#UH+kfhO2O2S8;f_O3S8<!#Vl;lfiO2S8=O2S8>Q2dQ7D!#WQ18?!sc<mfj!t5%@!#VT/kfjO2S8AO2S8B!#VT%8C!#WW%8DQ2S!#WM7ofl!st%E!st0mflO2S8FO2S8G!st'HQ2jfi!yW%8I!#WJ+j!#WJ/j!#WJ,!s2%S8J!#WJ,8KQ2G!s@$!#WJ$8L!#WJ+8!$%2%8J!#WJ&8M!#WJ%k!sq&NeS8OQ8N!#WJ:!yu$PO2S8Q!#VK%8R!#WJ+!sD$S!#]|/hO2S8T!yB,U!#WT=vfuO2S8VO2S8WO2S8X!t2'Y!#WW+8V!#WW4wfvO2S8ZO2S8!$+y'S8\!#JM5!$|e@!#WBC3:Q3;!#{ZA!x{$!s1$IS8]!#E~,!#GsOS!#VR~!#VR<!#5p$!#5J$7wQ!#4g17{Q7~Q81Q83Q84Q87Q88Q8:Q8<Q!|b+8D!x|&_O2S8^!{~%8HQ8IQ8KQ8LQ8MQ!yz1!yY%!y1-!x^%!x-77HQ7Jf0fof_!#Z]geO2S8_!w1~!w1=S8`O4Q4lg02TTS8afcf`O2g02VES8bg02WmS8cfcQ1Tf`O1!sA$YVS8d!sO%O2Q5O!#FS%aO1Q7]Q8bQ8cfef0O2Q8dfef!%,X%0127f0!#=Q+<f;O4S8ef:O6!s[&dQ8e!s\%dfa!t''1!$:L%f=g02RkS8ffef<O2S8!~G$!#Ca&!}a$iO2S8j!#5Y'f0Q1Df>!sH&XO2S8kO2S8l!#fd'8m!$<4+1tQ1Df=Q!sl%nQ1DQ8g!s4&oO2!s0$Q!sW,x!#6h+!sc%8l!uj%kO2Q!t1,!sU&8n!sU/f0!sM=8m!#>Q%8nO2!tS$n!tI%3U!tk$!#?H2XO2O1S8pO2S8q!un&WQ8pO3S8reS8sQ8!#?K&7yO2S8t!sK&!s6$3S8ueS8vQ8uQ2Mf`!#7$%!#?D&`O2S8!#?D0b!sI&!#?D28!#?D6!#=s${Q2SQ7!#d-%S8|!#>o/8A!#=84}!#=8/8B!#=-2~!#>[%^O2S90Q2SQ8^!#8?/`O2S91!tp292!#>X/a!tF493!#>X5aO2S94!tP295!#oG/lfkO2O2S96!#<d+n!s:'7fbO3S98!#>++8!#YF$DS99O2S9:!#>F;pfm!sj%;!#=P+7[O2S9<!#nk/9=!%:i+!u+%bO2S9>!%P[&9?!#>W7rfo!t,%!#?M0pfoO2S9AO2S9!#?M&9CQ2jfl!xj$!#>T+m!#>T/m!#>T,!s2%S9DO!$a'/m!$a'49D!#<9$9D!se'!#>K$!%Q;$S9EeQ9E!#>H:jO2S9FO!#mj%!#>B+!s>$G!y%0kO2S9H!#=-'9I!#>B=yfxO2S9JO2S9KO2S9L!t/'!#>?&9J!#>?4zfyO2S9MO2S9N!t7'!#nm~!#nm,3:!#nm,9O!$Zb+c!#iZX!%<f/S9P!#aQB!yn$R!#oU&9Q!y7&1!z@$Q!%=-&!|R-!$<3+rO2S9RfM!#<9b!{g'8T!%CR$9SO1S9T!#<E~!#<E<9!%>,%tQ8nQ1xO2g05\PQ8nO1O6Q8og05]1fffefdfcQ8if<f`f2f3O9O6Q8jg05^gf=!#9w$Q9!$8m$1D!}q,e!~@%VO2S9W!#:C$9Xg05_HQ8hQ9WfWQ8qQ8rQ8tQ8uQ8wQ!#7F18{Q8|Q8}Q8~Q90Q92Q93Q95Q98Q!#4?'9=!#fU+!t=$YQ26fb!#n_$9ZO2f0Q2j!#Ix%!~t,k!~t0k!~t-!#IW%9[!~t1k!sQ$p!~t0[!~t&[!~t1!#40$!%\i'8!$jh/9\!~&,!#Ie%12Ef9Q2wO1S9]!uA&hO2S9!#8~0!v^$_O2S9`!}m&!%\5&=!t01a!t0-[!t0+>!t0&b!sA'Z!~|5xfwO2S9cO2S9d!#45+e!$m+'B!t81fQ2|fC!t#&g!#3?[!#lm-!sH:M!#m7E!#nSE!#u`+9hO7S9iO8O8S9jQ3?Q!%]&%3BQ3CO4S9k!|5$!#3N97IQ7QQ25Q!#m]%!z-&l!#=e0!#uo%9mf0fpf`faO!%\R$!#3FY!s+$!#3+/!~rsf0O5!%Ix'9XQ8n!#]'%YQ8l!#=4&:Q1>fg!#\k2?Q1Df?!zj&YO2S9nO2S9oO2S9pf>!#_#%!$^0+!#3+&gfdO2S9qO2S9rf0O!$]@-5!#^M,!sW+f!tH3>Q8lO2f=O4S9sO1O2S9tO2S9u!#^n,f0!tI,9rQ!te%v!t9+9g05a9Q9u!ti0ff!{p$!{z$x!t3$S9yg05biQ9uQ8cffQ9sO2S9zQ!s>$dW!s8&!#Ac21tf?Q8ffgf>O2S9{O2Q1tQ9rQ2df0!$]k$9|O2O3i2k1q!t`$kQ8b!sK$pQ!sV$9vO2!#kk%!sy'AQ8ffi!%p&%1t!u-,iff!#Aj$}Q!s}%g03hN!t`2Q1BfCQ1DfCQ6MO2S9~O2Q8ffkfB!sw'1BQ8;Q!s?$!sn%!th%f1!#IV2]O2O1S:!$<y&Yf\Q:0O3S:1eQ:!sT+Dfd!#6Z$:2!sO+^Q:2O3S:3eQ:3Q2MQ8>Q8!&+y%1xQ8>!s1+!yo%_O2S:4O2S:!%x8'DQ97Q91O!%,&3Mff!t>&6!#6T%fO!%\>0!$}Z$S:7O2S:8!#HW/:9!#JI57[O!%,b0ofnO2S::!#6I'9!#I~'S:;!tW'!#bY0qfpO2S:<!%,QE:<O2S:=O2S:>!#3X,!%,W&d!t\%8_!#8v/fO2S:?O2S:@!tX'A!tX5fg!tN:8Q!t81MfLQ:?!wM'fLO2S:BQ8Q!vd,NQ8T!wD5!#KA,sfrO2S:!w1$!#>^,u!s=%EO2S:Ffi!%-#=vfsO2S:GO2S:H!#I~/t!s@%IO2S:Jf!%-#Hwft!|,$:K!sq0u!s='L!#K~/:M!|A0OQ1DfOQ9!zG$N!|A%wfN!|A-:KQ!s?$2df>!%W2%!$a>9yfv!t@%OQ2dQ8[!tF%Q2jfR!x:&lO2S:PO2!#Dh+:P!#Dh$:QO!#pm$YfS!#@Z&!sY$mO2S:RQ2mfSQ:R!#@d&!s2'!#@a-!s:%!yR&:RO2S:S!#@l+1DfT!sy&!{J$TO2S:!$`Y%:UQ:!xa-g00S<S:VfT!s=$!sH$TQ1xO!&8:$!uC'oO2S:WQ1DfUQ:WO2S:X!ym%:X!sS$!su/cS:Y!sM&!uo'W!uo&Z!ve'mfV!t$&!|_$[O2!sH$!sk+TIS:\fVQ!s@%!sk%[!#Ic$!x@&DfW!sh&qO2S:]O2fW!v@,!%1N%:]O2S:^eQ:^Q2jfy!#Dx1z!#Dx/z!#Dx,!s2%S:!%df1z!#Pn4:!%df%:!%df1{!sh&`eQ:`Q2j!yQ+p+01Dp+01A!yW%!|{&fuO2S:b!yF0b!#Sg%!z;2p+01Ep+01B!sh%c!y[0vO2S:dQ2mQ:cQ:d!uH&!s3,!uF-!s;'!y^'dO2S:e!y^/!tB0Fp+0!uZ%S:f!t<&wO2S:gO2S:!%5s%:hQ:g!y#,Q:VQ:f!s9$!sD$g!yr5xO2S:i!t;3G!vF$!t;%jQ:iO2S:k!z2&k!z20Q:YQ!sI&!vW'i!yA/2m!t#0H!v]$!t#%l!tQ&yO2S:m!zC0Q:\Q:lQ!s<%!s|%m!z?1!s|0I!v?$!s|%n!s|&zO2S:oO2Q:n!zX1Q:nQ:!|a$peQ:p!#K5'G!#Hq-!#W22}O2S:q!#J2&S:rfHQ2x!%IA'!sE$s!#9D/~O2S:t!#:s+u!#K<'L!t7>Q1Pp+01Mp+01LO2S:!yg$w!tG,xfM!tG-Q:!&%n4p+01N!sk$O2S:!v{$z!tU,{!#KY'Q!#KY/:|Q2|fR!%9_$:}!%9_$!s%+Q!#8^%!s%74uQ2~Q4vQ4w!s5$x!s+$y!%8{&{!s%'}O1S:~O1S;0!$Tq%50O3Q!%950!$;f2!s+-!%8w&4!$m|%8O2O4f2!s4&6O2S;1O4f1!s[85!sM&9!s[$3!sJ'!s:$7O2f9!$<t+O4O4!#N7B!#Zg]!%6}&5;!&\k,;2O1O2S;!$o3&S;4!#NvB!%7O9;O!#[GB!%8N'4!%;E+S;5!#K+$:Q!tR+O7O8!#PmB!s=:!u4\<!u4D?!trT!sv@6JQ!#RB%CO3Q3d!s7'!%=-$!yk$6Q!$t/$!s:%;2O2S;7Q3<O3S;8!$t,+!tTB!v1/!$Q'\!%?0&!wu%S;!#`U&S;:!wqD!%>p[;6!uZ+!w|9=O6!uwE!%@@b;5O2S;;!tYB>!tY0!xiG>!xo'?O3!xt3!sB$;6!sB%!x[-!%@N$!s$'!$G>F!s+$\!s+$]i2l4__x5!s4$li2m4__x6!s4$mi2n4__x7!s4$ni2o4__x8!s4$oi2p4__x9!s4$p!s+$^i2q4__p!#7l$qi2r4__p!#HP$ri2s4__p!%AT$s!#7uJ!#fg$6O2Q25f:Q2Rf9f7!#>-,!sF%7!sF%<!%_1$8!sF-!#Ij&f2!%y3$tf5Q2df6!#IH'!sh&!#Qb'f;O2S;<Q25Q2Nf@!#@-$;<fB!#>:'!#J_$7f8O2!s]$!s6%:f8O2Q2df;!t%+!tQ%!s+J!%C7<!$By$m!s+$n!s+$o!s+$p!s+$^!s+$q!s+$r!s+$s!%Cg&p+01Rp+01QO2S;=!%f+$2R!#@:/T!sF&O2S;!#LU$!#JV+k!#=[$!#@\%S;?O2S;@!sH-Q;>Q!s<%AO2Q;A!sP$Q;?Q;=fZQ;>Q8f!t2$fjO2Q;@fkf>fGfYf`fup+01Cp+01IO!zj%I!#]\,!#]h$L!#]z,a!s8-!#^@$!#^L$L!wZ0aQ1Df!#Gj&{O2S;BO2S;CO2!tX&J!$#/%!#OH$!u~/Jp+01G!u~%DQ!sY$2dfP!x:+ei2t3H1!$M8$ti2u3H1!#a;$ui2v3H1!#mh$vi2w3H1!%'+$wi2x3H1!#`X$xi2y2H!%GO$yi2z2H!%GD$zi2{2H!%G?${i2|2H!%G4$|i2}2H!%G/$}i2~2H!tJ%~i302H!tI$3!t$%!%'0~!%'0%i31!%G#%!u]$31i32!s7&!tX%!ut%!%#G'i332HqpB013!#\['!#ob:!#^_%!$uW'9sO3Q8fff!$xX+9sO3!w~$9yO2eQ8bQ9z!s2%O5O3Q9tg05fGQ19Q9tO2!#n}$9xQ8kO2f0O6i344Hmo!u`$34i352Hs!s2$!v|$35i362Hp!s2$6!$Ca&~!$M@,k!#DO$g05g9S;EQ6~fTQ8`!$2YiRf_!$b,,!$2VkOQ7Rf0fof`O!$_nce!$_n~!$_n@O4O6i373Hcd!ye$7i382_H!s2$8!{G7!tJ%!sc$j!tg$jQ1!$J9$nQ!$Wd$?Q1bQ7e!$Ng/4!$Ng$[Q!$P;$!$UO2bQ2IQ1bf0O2S;F!sw$bQ7j!$X2'!sm%!s<$!t,&p!t,07!t,%^Q7kf7!t,3!$QK0a!$Px-f1!$P076=!$OX$af`fU!$O~;8i!sL%cfbfWO3O3S;GQ1pfeQ1hf`O1fYf?!$P%fO!%#,,af^O2S;H!|L&6NO!$Ow$393HsppB1139f1!vO6!$M@-;!$Kz$!v`0:!v`%aQ6=f:!wg5!sP&!$WG%;I!$MZ4!#`<'dfaO2S;JO2S;KQ1DQ;KQ6@O!$Mn4eQ;G!$MN-g05hn!#|4$fbfafVf_!#j_2WO2O1S;LO!$M,+;LO3S;MeS;NQ;M!#jb+!$u;%;O!sR+XQ;OO3S;PeS;QQ;PQ2M!$M6&;RQ8^!#ii/a!#\P%!#?+-S;S!$}v6KO2S;T!#if+80!#TS'!$u:%!sh-U!#i]/7C!$4#3;V!#iW/!$uF+pB1!sF$W!#iL%]O2S;X!$L|+!y/$!#CW%Q:4!tG3Z!#iL/`!tF5[!tF091O2S;\!tI1]Q2aQ8BQ8@faO3S;^!#gb297Q2dQ96!#h00S;_!$#l&9!t{&!y9$`!#fl7qfnO2S;!sH$b!#hH+::O2S;c!$42%;dQ2j!$#j&;e!#bE+l!#bE/l!#bE,!s2%S;f!#Di+S;gQ2G!s@$!$Kc$;h!#_w+;fO2S;iQ2RQ;!#p/$O2S;j!#bQ%!$5'%;keS;lQ;k!$4D49_O2S;!#E,$ES;n!$4@+i!y6+!$4^%!tY$o!$434!$#C%!sf$p!$3w,c!sg,K!sg,q!$Et<qfa!#:Da8!$Iu~!$Iu<S;rQ!~7%!}i%;RQ!};2;TQ;UQ;VQ;WQ;XQ;ZQ;[Q;]Q;^Q!z50Rfa!#>E,;dQ;eQ;gQ;hQ;jQ!x11!wr%!wW-!wC%!w#8!#>E%qfb!#>Edg!#>E~!#>E@S;sO9!#9]%;J!$bR,@!#Bz$S;tQ;EQ;JfVQ;rQ;s!$44$!#7q&d!#<&,@!#;\$bfafVO3O3O2Q;t!#<1+!#:29>f=!#:23!&}l%dQ8kf=!#:2<0f3O4S;u!#=|-g!#=n79n!tj%efdfY!#=n06!sL,5!&,<%gfff[!$fn&iQ1hfdO1f]fCf5f8!#=kN!#=W'9q!vx,9n!$cW&!#=L%3!v:<=f<!v:4<!v:%!$8~$!v:<Q1df2O4S;vO3f1pB0139!ug$!#>[<Af@!t;4@!t;%gQ5Lf@!t;=4uQ1[!z^$3S;wf6O4S;x!xhDCfB!t?4B!t?%iQ6MfB!t?C!&9m$;y!#@%$z!xu/l!xu889!xO%jfif^!xO'lQ1hfgO1f`fF!t#&6f5O3S;{f3!x\:!xG+8=!xG,89!xG27!uq<BfA!uq4A!uq%!$R&&\O2S;|fA!u{C2f1O3S;}Q1dO4S;~O3f6!x^HFfE!tR4E!tR%lQ91fE!tH=;{Q;wO4S<0O3!sz0GfF!sz%!$t?-!sF-HfGO4!$zG&?!sG6JfI!sG,!$oB+!$yH$Wfq!v;&eO2S<1fJO3O2!#KC%!u\,f2!uJ0KO4S<2Q1efrQ:?fK!voC<f;O3S<3!s5&7f6O3S<4O4S<5!yy/uQ1pfsQ1hfnO1fgfM!sW&=f<O3S<6!s5&8f7O3S<7O6!yK+:E!yK-P!yK'S<8!yN%pB112ji3:3Htr!s9$:!$rH+!vJ-IfHO4O1S<9!$oY/@Q1RQ3A!vO%p!vO&dO2S<:fIO3S<;!vR2!vJ-JO4!v,3;f:O3S<<Q;{O4S<=O3Q5OQ1bQ<2!sd$!#Mj%p-0f!$}_%p-0f1Q2XQ3e!|K%!&Pq'!s#%!#LY%4!#LY&712!#d6$AQ2rQ<5f0O6Q3eg01n]Q<8f0!#<O%R!{=%!#Q2$!s2$!#Jr$?Q<9!uG,!ux'7\O1Q!ub4efqQ!yO%Q<=O3g05jcS<>!y1&Q<3Q<4!tN$!$u<+W!sC$Q<3!$u&'!#~i&8ff0fL!#^4$8ff0Q<6O2S<?!s3&7O2S<@O2O3i3;1E!x8$;O!$v?-WfsQ8PQ<6!t%9M!t%-!wS%>f=O3S<A!$/}$!s<'9f8O3S<BO2S<C!#Fc%13;!zi,vQ1pftQ1hfoO1fhfNQ<AQ<B!zQ/G!zQ-T!$vp4WfuQ9_!t>&?f>O3S<D!u+9P!u+4Af@O3S<E!u+'<3O2S<F!tx-!&F]-lO!$?<55\Q:!|8&!#PB$!$@I/!%df$9HO2S<G!#P{-!sx%mO2S<H!$wN,!%t[%!sF&O1S<IQ<IflQ<!%P1':!#H'$Q<IO2S<J!#QF2lO2O1S<!'3,+kQ<KO3S<LeQ<L!#QC+s!#JL$<M!sO+mQ<MO3S<NeQ<NQ2Mft!$/V%6Q1xftO2S<O!#QG/v!si&PO2S<Q!#OB-!&Bt8|f{O2S<RO!$<80}f|O2S<!&:h1Q1Pf~f}O2S<TO2S<U!#PL0!$<I1p+01@f~O2S<V!$<LE<VO2S<W!#Q~0!#Q{%r!tm-fsO2S<X!$&5/!v#$!&B8'S<Z!t_5fu!tR@:bO2S<!'4w/!$;{-p+01A!uG$O2S<\O2S<]!#i//C!sC&O2S<^fv!$<+4:!&A~/p+01Bp!$38'<_!#Qg%<`!#Rl$S<aO!$;y3:c!si3!tD$!~$$!u5$!#RU&<d!sl'e!y^&w!{\&:dO!$;E1:j!s{3Ep!$1]&!$;H'!tx$!yp&f!#SL'!tK$!#SO-!s7&!#SR&!s5,S<g!#SU,<hQ2G!sC'!#SX$<i!#SX+<!$3_%<g!#SU&<!#SU%!ui$!sw&keS<lQ<!#SX5!$0-%12ES<m!#SU+~!{21!x;+n!yM,!#Sb5!$/L%!ss$!#Sb,:yO!$006Op+01NO!%YY,S<!#Ou4!#vj2!&@k+Q!&@'+!#{x;<!#|BCG!sHD!&<`JAQ3dQ5@!#{#/!#zwR!s+$!&<#3!&;u11O2f2O3Q!&;a&f3!s?&4O!#wh:!&;aEp+01Sp+01RO2S<rQ1NO2p+01GQ<r!xt,GO2S<!yr$Hfvfyp+01J!&;s&!#Rg,!#TTN!u:%}Q!&#|-|O2S<tO2!&;1~!&;1'!s+$!#l008!#Pc,HO1O2S<ufYO6!#;=%rO2fi!#T[-yQ1hfrO1O2Q<uO3S<veQ<vg05lXf{fzfyfxQ1hfsO1flfR!#=S%BfAO3S<wQ<6fwfu!#;O2m!#;O$xO2S<y!vD&lQ<xO3S<z!#;N+!#;'$S<{O2S<|!sN&nQ<{O3S<}Q2Mfu!sH&~!~;&uO2S=0!#;P/w!#eq6=1!#;M5<SO2S=!#;G,<!&W4+!#://!sh$3!#;,/<\!#dQ3=4!#9P/<]!#:q0S=5!#:t%sO2S=6Q2SQ<O!#eg&b!t=3!%3b0v!t<5!%3b0:dO2S=9!t?1:Q2aQ<_Q:afwO3S=;!#9P%<eO2S=!%3X3:f!#8a2Dp!$DU$S==O2S=>!$NQ/=?!wK&wO2S=@f0!#9#%@!wj%=A!#9#/A!#9#2A!#9#0!#9]%=B!#9#,=C!#9#%A!$fu&S=D!#9#+=!&,G%=!#9r&S=E!#9#+!#9x%=F!#8x$9\Q:rQ9]Q!$Ar&9aQ:xQ9bQ!$@T&9fQ2|Q!$doF!%_{$!$by<S=GQ7Jf0p+01Ffu!#a1`!s+$!$bM~UQ<yQ<zQ<|Q<}Q<~Q!|;2=2Q=3Q=4Q=5Q=6Q=7Q=8Q=:Q=;Q!yZ+=?Q2Rfw!#dq&=AQ=CQ=DQ!wW%!wJxN!wJCHQ7R!wJ'v!wJ~!wJhf0f2g05nQS=IQ1tQ1tfRQ8ffzQ<w!|4$!s2%6!s2%dfz!}+%JQ8a!s2%!%/?%zQ1TfwO1O2Q=J!%0B-x!%0B-|f!%0B%|fyO2S=KO!%0E5SfRO4S=LfQ!%0E'{Q=L!s_%{fxO2S=M!%0H'8ff|fSO2!s2$bQ1tfU!t3'}fzO2S=N!t3&Df0!#Oa%|!#94%DfCO3!uZ%|Q<!$P8$=Of3f|!$uZ$!su$TQ=OO2Q=K!%1c+tfU!sp&}!sp&EfDO3S=PO2S=Q!s?/@f?O3S=RO2S=S!#3}$YQ8bf0Q8df~f{O2S=T!to1!t,$=QO2Q=SO2S=Ug060=S=V!s=$Q=SO3!tk%=UQ=!{^$p!$-T,!s+/O3O@i3<4Hbk!$17$<i3=4HsumpB013=i3>4Hdts!s4$>!$&5A=p!#X/3!'nv%1020101f0fD!'H#$213:!sZ$!sT$39i3?4rts'!s4$?i3@2r!#ft$@!tB&!#Z#%1!#cI&4!y%$O!#gA%i3A4d!se'Ai3B2d!s@%B!se?1O1i3C2R6!t^$C!u4-!#:i$3!uf-124!$5>&7!tI+2!sV$212!$?b$j!ud3!&;[%!'M4$9!#@W+ZQ1!%]1&!%Wr+!$4D+7aO3S=W!&,r?!sJ%XQ1DQ=XQ5y!yO$=W!%VP97!#^e/!sN$Q1e!tE%=W!%\~G7m!#hJ$ZfYfN!$,1;6q!sL%\f[fP!#hp&^Q1hfYO1fR!u6-o!%]#s!'//-5|!#E2+5y!#[V&e!wm$ii3D2!{9&Di3E1c!s1$E!x\9D!x\-2i!s+$!#`|$h!x\:!%cl$9Q5[!$8q$F4Hneg!yC$FfBf0O!$<u$R!#Fd%GO2f>!#Fd-!&9X'Of@Q2vO2fK!yE,!&4N'KO1O1S=Y!#dU$LQ5N!&4N/KO1O3S=Z!&4NB!sN&[!y^$[Q5!$hv$=Z!y^:=Y!y^1Z!y^%!tM$=Z!y^H5T!y8%NfMfB!y^35WQ1pfRQ1hfMO1fFQ6V!&3r~!&3r2NfKO2!wJ&hfG!#y8%=\O3ei3G3Hj!#6F$Gi3H4Hj64!s4$H!x=%i3I4Hpow!s:$!#=c$!#fo$!$9I$I!#6:AX!yj$X!xu$?Q44!#ft%JQ1tf7!+'#0Y!'6|%!'=~&f0O2S=]O2Q1Mf!%vE$O!%dB4AQ1tf9!sp,!sb&1!sS%M!%vq%!%dB6!s`$;!s`-3lO2S=^Q3m!%d#2I!zh%f!'E+,4Q1PfGfF!t6%!'?H5GfFf4O!+/T2!{K$F!{K%_Q40!';N/!sY3!'?A0GQ3o!{s0FO1!z#1!'?P&HQ!'>{$O!'?P5JQ1h!s`%S=`Q20fMQ1hfHO1f:Q4J!'?;~!'?;[<O2S=a!'?>+<O!'?>-=b!y1+RQ=_O1S=cO2!vv3Q=bO!'?F+=!z0$4!t{50Q4!|d1!#7/:1>fIfF!|d%IQ!'CC%!$=Q%J3Hc2pB113Jf!'??1tf:!zi4!$<7%M!%/s%O2S=d!%f?'!zM$!%f?0=^!#s^-3m!%f?4!t7$<!{@/oO!'9B/3p!%fE1J!{?,5Q3^!{9:HfGf5!{99G!{9%e!y|&GQ1h!'>m$!wO0!sg3!{G1HQ43!{G0G!{G;!w8$E!{G9K!#5:&3S=fQ20!#5K$IO1f;Q5V!{G~!{GJ!yY+3]!w@&!vH%!'>I341Q3q!w~'46Q4?Q!';~$tfA!{f/gQ3y!'<',!s6$O3Q4DQ4Ef0f;!':2,;!$Wy$4FQ1tfD!+&506!|y&!#rS/EO!$Ci0S!y>,>Q4SO2S=h!yA8QfPf>!yA9P!%n{$!ws$PQ1h!'9h%=i!yA0!sg3!yA1Q!|J&>O2S=j!yK0P!yK;RQ!'8c$!yK7TQ!&Ok$O3S=kQ20fWQ1hfRO1fD!#?>/VO1O3!yZ~!yZS1>fSfPO2S=lf!'9]8tf!+Ca,O1S=!$w:'f=Q=mO3S=neQ=n!#aw2F!sT%o!sT+EQ=oO3S=peQ=p!sT&5p!sE+GQ5pO3S=qeQ=q!#_]%@!#sS-A!#`x'5T!#t|<fC!#sC?4K!#td1!&2T[1!#j2&4c!v>,fS!#qi&!&2\if9!sH$WfJ!$wT/=r!#o^+;|O2S=s!#oa$fK!$wh$=tQ86!#n|>3!s7$!s+$!$uz&2!s<'6f4!$ue-f!&en&3O2S=uO4S=v!&A8f!$o3'!+2g$!$o0%=w!$r/f?Q6LO3S=xQ3dQ!'0%JQ!'-^P5A!t3$!'-[/!#q/xtf2!#7W-yf1!#q7,Q1Bf3!zA-!',w[:<!#aC$^Q:<ffQ89fQfTfh!#po-!$bU$3!#O7$!#_J$!#q%YQ1BQ5M!u,-Y!#p|~!#p|5!u;%!$dv0i3K6heq_j!u]%K!ty,!#8|$=O2S=z!u'-E!$5L%!sJ$=j!#By-!%I%,T!#;;+?Q4TO2S={!#;;7RfQf?!#;;26T!#9Z%QQ!#Oe$O3S=|!#;2/!s^3!#;20!%1a&?!&_H$!#:x5SQ!''K$O3S=}!#:{4UQ1h!&`@$Q20!&^B+EQ6X!#:i~!#:iQ6YQ!''{$!yD$gQ=hQ!#OR-={!#O$1OfAQ4W!#Nh2!&:|%f1!wg8UfTfBO3S=~!#@#6TO1O1Q=k!wb0!sY&!wb:UQ!'2W1T!#?d:V!#?7%!#?d6!wY$!s`$S>0Q20!&:H+!'0d0Z!#?d~!#?dU!&:}'1B!u~$!#?M'!$GT'!&cE0@!'&B$>!&1B%6^Q6_f0fBQ4Zf!&aC%BQ4ZO2Q!&a>-4]!t4,4K!t41Q1>!v\$!xY$O2g060`Q4]fC!#A8/!s[/1S>2!#@C'CQ>2O3S>3eS>4Q>3!#A;2L!sW%5!sW+KQ>5O3S>6eS>7Q>6!#|8+S!#uS$>8!sR+MQ>8O3S>9eS>:Q>!&2e&FO2S>;!#AN+G!#AN'6!#{H2><!#AQ/I!#z13>=!#AT0X!#{G1>>Q2M!'M{&>!#y4&VO2S>@Q2OQ69!t>1A!&2c6{O2S>B!$9k/_f^O2!u-+7!#~:2>C!$9W1faf`O2S>D!u85E!$9W5>DO!&2R2>F!&6D&O2S>GQ2SQ6!%N\%S>H!vE0!'VZ3S>I!t308i!t'3JQ2aQ4oQ;KfXO3S>K!$d63WQ2dQ4qf!$d60>L!sO4xQ2dQ6C!#}N/>M!w@&QO2S>N!$dT7hfeO2O2S>O!#~Q+7|!$8$&S>PQ2j!%wF&>Q!$dN+c!$dN/c!#}y+!s2&S>R!#}v,>SQ2G!s@$!$7t$>T!#}s+>!%LC%>!&iA&S>U!$dK%!%V~%>VeS>WQ>V!$7q-;!#?q$ES>XQ2yQ8x!$cP&!$i$'S>Y!$7U4;!'4J$!s_$ZQ2}Q:;!#Gd9!#GS-9>O2S>!+C0&>\Q=tQ9Y!$?H/cO2S>]O2S>^!tM'_!$df'dfW!#z6-!#AFg!xI%WO2S>`!#A9~!#A9G!s8$KQ!#4|$!#4Q$!#4'$>;Q><Q>=Q>>Q>?Q!~I2>BQ>CQ>EQ>FQ>GQ>HQ>IQ>JQ>KQ!{J+!{+$fQ!$eK,>PQ>QQ>SQ>TQ>UQ!y11!x}%!xi-!xUE!x>%>!#lB$!%j+T!%ib+9h!#I;BS>aQ1YQ7PQ26!#gJ%!#H8-S>b!yD$X!yDvfW!$g=~!$g=8!yA>7TQ4KQ4`Q4^Q7UfCQ4_!yU|5Q>N!y[%!&Yv$!y]~Q>_Q7XQ7Zf0Q8ZfdfQfW!&\,-!x;i5Q>`!xA%7CO2!xC~!xCQO3fLO5!&\O?>1!#qA%yfTfSfAO!#f$%O!%hE$!s1%f0O2S>c!sY$!sC&=~!#H?$;!#:b&!s>&1yfWfVfDO3!#H_0Z!#Gt'f1!#HC6W!#aD,W!#Ka%O!#g\0XfWfEO3S>d!#HT9XQ4L!#HT/W!#HT:YQ1hfU!#H8$e!#HW4[Q1h!sc%Q20!#}v+K!#HT/]!#HT~!#HT>!#~D41B!up$!#VY'>f!#nB&L4HlowpB113Lf1!wr5!vr&g01l6Q1Y!xW%gO3g062Uf\f[fZfYfXfFf1fV!#Gs/N!#Gs0!'NN+FQ>hO3S>ieQ>!&:$3O!sT%j!sT+NQ>jO3S>keQ>k!sT&4!ss,PQ4!ss$leQ>l!'>[/2M!'GE%!#<g%YO2S>m!$E#/[!$E#5!#FX5>D!#b~$4r!sI'!#F3,6B!#bg96D!#Dj-!#El%W!sp%7K!#A3&n!#ci=Z!t$:7<!t$1aQ6GQ9rf[!$WJ->P!#E'&nO!$Vv39}Q2dQ7}!#ET-!#Cg'!#Ga$oQ26fT!#{['!sb,8;!sb$A!#EG&pQ2jfe!w0&!#ED&f!#ED/f!#ED,!%s9%>qO!%ck-!s=$!%f31>q!#E>%q!se'!#E;$!$VC$S>reQ>r!$V'4!#CZ$!#dV%!$V'+!%%q+<:!#EG+t!&7g=rfqO2S>uO2S>v!#E[&!$V/+>u!sx+:!%0z'!#EqE<!}7$w!su&=tQ:AQ!#@V@!&%u%!#@2=xQ9mf0fgfZf[O!&%9,!#:[j7>Q26fZ!x|&!#:[~!#:[Mf0O!#sx$YQ1DQ4eQ5X!'ki%!%9X/!%ug,\!~c%yO2Q6SO2S>zO2S>{!#th/]Q1hf3O!&`#03OQ1Yf!#`|,3NQ5Y!|H,I!s:$iO2Q>zf0!$4<-\Q!+uX&Q>{O3e!#7@%>y!#7@+6S!#WR0g064GS>|Q>y!'9i/tfO!#6Q0}!#pc,>}O3S>~eS?0Q>~!#6T2P!sW$?1!sW+OQ?1O3S?2eS?3Q?!'_''D!'Wt&?4!sR+QQ?4O3S?5eS?6Q?!$RJ&JO2S?7Q2SQ5o!#qg&!&IF2?8!#5#/M!#Sx3?9!#Sx/61!#Sx1?:Q2MfZ!tb&;!zG$!#7g&7t!t<3<!#7c54nO2S?=!#W=+4p!#Y?+C!sh3>!#8&0F!u#5?!u#1G!u#3@Q2MQ9!':-$S?A!#QF&x!#9~&Q7kO2S?B!#9|'Q>OQ4j!#9}2S?!#9%&YO2S?DQ2SQ7?!sB'E!vu0!$WW4?F!sG&=s!tl1GQ2aQ7}Q9}f]O3S?H!#8h2!|:+jfgO2O2S?IQ2dQ8!#V^&?J!{Z%O2S?!#XL,>!%\V$DS?LQ>@!#8}$8CQ2jQ97Q9!wI$M!%v2+9n!%v208!+]r&7;Q2mQ8EQ7;!#8~%!s3,!#WB'?NQ2G!s>'S?!$Y_&!s4%PQ!%uo-9;Q5LO2S?QO2S?RQ2RQ?Q!s9$!#8Q'?SQ:V!sO,TQ2RQ5L!%uW-;|Q1DQ;b!#w$$?U!x8%?U!%u6/S?VQ:Y!sL,W!uQ&;|!%u<19@Q6MO!%ts-S?XQ:\!s?'S?!wQ'6M!%ty9fsfp!wb%Z!&1B$?Z!sr,[!%tl%!sB&S?\eS?]Q?\Q2j!%?c&?^!#=@+n!#=@/n!#=@,!&MS%?!%|M,S?`Q2G!s@$!#[^$?a!w6,?!%|S%?!%|S&S?b!#=I%o!sq&ceS?dQ?c!%vK'@!#{5/?e!#Z`,H!#<a&S?ffA!#{5$?g!#=d%!|R$h!#<m&PO2S?i!tq'j!%v@'F!t+1k!t+-N!t+,lfG!t+&m!sD'MO!$u|3{fzO2S?!{1$o!xd,p!%u~'K!t;1qQ2|fL!t#&r!#>H':|!tS,:R!tS,sQ:!#??%fmO2S?t!uR'!&h@+?u!&ak,!%>t'i3M!%[7%!$B,$M!#;u,L!#<5+!#<A%L!#<S,a!s8-!#>009Y!sZ%z!s+${!s+$|!s+$}!s+$~!t2$!#=e$!#>E~!#>E9!uZ%!#WE1!#;>$!#:k$!#:E$?7Q?8Q?9Q?:Q?;Q!#8l1?=Q?>Q??Q?@Q?AQ?CQ?DQ?EQ?FQ?GQ?HQ!#55'?LQ26fVQ1NO2S?v!#53'?MQ?NQ?OQ?SQ?TQ?VQ?WQ?XQ?YQ?[Q!}&%?^Q?`Q?aQ?bQ!{`-?eQ?fQ?gQ!zk'?kQ?lQ?mQ!yg'!yV$Q!yO1!y;%?uQ>aQ>b!xu$cO!#\f-!xjhZ!xj~!xjy!%\y$N3Hv!$J~$NpB013Li3O2v0!s2$O!#Ud$!#R8/VfUfCO3Q5=!s9$O!%:$$!$6y$!#Vy$?!#CM+[!#x}%0Q>!$Gq0YfXfFO3S?w!#Vr9Y!'^92X!#Vr:Z!#ws%!#xH6\Q1h!s`%S?xQ20f_Q1hfZ!'\P3^!#Vr~!#Vr+!#V`'4d!#x$,X!#V`,?y!$?O'!#F@-M!#F@/?z!#E;'EQ?zO3S?{eQ?{!#F=2N!sT%|!#v1,?|O3S?}eQ?}!#F:+!+D>$S?~!#Ff-~O3S@0eQ@0!#B/%H!#T|%R!#6a%!+HO/!#T22K!$8u@c!#D,0Q2M!'x0%Q7K!#Vi/!#FA%@!&gv1!&FB6!v|$!#F+&!#Vz$!tv%o!tv=Q4p!twAq!tw3!v%$VO2S@!t<$>`!t4&8k!t41S@!$uu/f!+|j3S@!$ut09nO2S@5!t</S@6Q2aQ6CQ9xfZ!%/p49rQ2dQ6Gf!&DN6>!$'`$Yf[Q1BQ4!$0K,!$<2&?JQ2j!#t&%!#@g+e!#@g/e!#@g,!s2%S@7!#W%0e!#W%4@7!wD%@7!#W%0!#Wk%@8eQ@8!#hQ+\Q2yQ>_!#VR-:>!#V62:<!x@+!#VU%!w+$9!#V9F:O2S@:!#V9+!#>o$!&=s+<!'eU+@;!$=m=!$=/D!$<Mh!$;@$S@<!$;C/!%-Kq!$<S$!$=`$!$<MeS@=!$<P>!$Ui,!%-^4f4!z\/!|U/!{u-!$<M;S@>!$<P$9J!#v;$fQ9JQ:?fnfYf\fp!$<PxfaQ1BQ9n!u0/!#sz~!#szN!#8<&>f!$</&f!&Xu$!#YU+>eO2S@?!#YN+!$8',!&]7/fTO!$Pr,!sX-!$L?-g066;S@@f[!$6-/4!si&NO2fKO6Q?y!$hV,>d!#?='!#oi0?w!#oi9}f[fZfH!#oi2^!#oi6!#?40\!'MQ-Q1Tf[!#?4$S@A!#?74]!#nV%!#?76_Q1h!sc%Q20!'E'+O!#?4/a!#?4zO!'E=31B!uP$!$8$0i3P3HlbpB113P!#n\4}f\f[fIO3Q!#nP%7kS@Bf`f_f^f]f\fJf1fZ!#?f/R!#?f/@C!#>g'JQ@CO3S@DeQ@D!#?f2S!sT%E!sT+RQ@EO3S@FeQ@F!sT&@!#_D+TQ@1O3S@GeQ@G!#<Y%M!#=l,f!,T@+7g!#?c=P!#=j?6!#=j2!&$y\!'WV+!#l^-!&%%i!#:f';nQ=tQ;oQ!#h~&kf^f_O!#h~u;YQ26f^!#Nq$@H!#i%~!#i%T!$dn%YQ1DQ6!#EU$!$?|$5Q!,Hc&4!'w;%!sR1zQ4c!#9l%!&o?%Rf2!s:$!z8&:Q!&$6$!#i7%!|r&!%~3'1BQ5y!|r1S@I!$aC'!t3$70Q6!$P+%!#ro+5O2S@JQ2Rf5Q7m!t=$!#k%1;K!{0$S@KO2S@L!#jp/eQ1hf7!#jp76!#7s+!#6_$7O2!#jw5!sA$!%/G$@Kf1!%mW1!,eh$2Q@L!#j~+!%nI'1BQ7g!#K^,@M!um%NQ>|Q;JfO!~}0W!~}1!%~A+OQ@OO3S@PeS@QQ@PQ!'5%$!'4b%!~?$RO2S@RQ2SQ4m!#Bb&S!~,0U!#Ga4T!sG&6!&ge/S@UQ2M!$<t&@VQ9Y!#Jk+:!#gP2@W!#Jd6!s`$!%}|+Q8!$^V+96!sh3Y!#Jj/8!#im4@!,`s08!#im2@[Q2M!#fj'@\!#J&&7O2Q7<Q?R!t>1]!vR&aO2S@^Q2SQ>_!sB'_!vR0d!tY5`!sG&@:!tQ1aQ2aQ;cQ;bfeO3S@b!#K,+9!'Kg&@cO2S@d!#KG2?ZQ2dQ:=!$B+/@eQ;Y!#{@-:F!sL$!'MZ%S@fQ2jQ:HQ94O2S@g!#iV,4!#iV0:K!#KR%9>Q2mQ:KQ9>!#KS%!s3,!#D^&S@hQ2G!s>'S@i!w|'!s4$jQ!&`G6fxfuO2O2S@k!#{F$@l!#L#%l!s6$!#J4+mQ:VQ!sL+nQ2RQ>]!#id-<:!td$O!#K3%oO2Q26Q@o!#id0@pQ:Y!sL,!'>2%!sc$!&_z7!%:$$O2S@rQ<1!#iu0@sQ:\Q!s?&S@!'>Y%Q<!'1n$S@u!#4L+!su+{f!t\$S@v!&ob$@v!su,w!#ix%!sB&S@xeS@yQ@xQ2j!%JE&@z!#P7+v!#P7/v!#OP&<P!wZ/{Q2G!sB$!#in$@|Q25Q<Q!vP$P!#if&@}!#P-%!%K0$S@~eSA0Q@~!#a+'2!&`}0sO2SA1O2SA2!#g/%A3Q?gQ<Z!#aM'!#Oc+!$FG+A4Q!#hz'<b!~6+=>!wf+A5!#a}<2WQ<!$FX&A6Q:}Q=0Q:!'5t%SA7!#h4'wfjO!#b=sG!#h%~!#h%x!#8@4@RQ@SQ@TQ@UQ@VQ!#7$1@XQ@YQ@ZQ@[Q@\Q@]Q@^Q@_Q@`Q@aQ@bQ!#4/'@eQ@H!#3i$@fQ@gQ@hQ@iQ@mQ@nQ@pQ@qQ@sQ@tQ@wQ!{%%@zQ@{Q@|Q@}Q!yq1!yP4!y<%!xx?!xl%A7!#gw'wfk!x`t26fj!$E_,!#g~~!#g~wQ3HvrpB013Qi3R2Hv!s2$R!tY7!s/%!si$!%Bj$!$6B$8!#hL3}fZfYfG!#hL0ef[Q6W!#OD/Z!#gR&bQ!&Et'@Af!&Et6ef^Q4c!sd0]!sd%f!&E]KzQ1{f`Q1hf\!#PD8bQ1h!#h2$Q20!&EF+R!#PD/d!#PDhO2Q@IO3p!&E17efaQ7m!ud0`!vJ&;IO3!}i`!#@%$`!#Nn$;`Q@j!#@K-!#@+/c!#N_9>!$&U/Q2aQ9<Q9;fd!#d&-;!%kZ%O!#cp&@!#V<$YfeQ1BQ6M!#cp4!#<F%!#;L&tfqO2O2SA8Q2dQ>vf!'$-'n!#d;1o!#;&/o!#d;,!#}1%A9!#d;0o!#d;4A9O2SA:Q2RQA9!#d>0p!sk&;eQA!+a{5:PO2SA!+<z%!$<A+lO2Q:S!tB%!$<64?!,-h5?!,-h2<RO2SA=!#;>+>!#duE:!'Bu'!#dr+nO2SA?!t&&:!$dO'Q@=Q!#_|&=!&_O$fpQ==Q:[fxfcfffz!#_|ykQ1BQ>]!#_|~!#_|`WQ@M!#_|'X!z\':Q!'=X$zQ1{fcQ1hf_!}N$2SA@!#NZ%9w!#`2<^O2SAA!#PM+!s[-f0O3SAB!#PP'@@fe!#4B/!#`3&XO2SACfUO6!|U$!-GE,!#`C,1!#PO,!tz$a!#^A%O3O2Q@N!#5T+!#3w&dQ5M!#3w/c!#3w&!&>?=!t%$d!#5~%!#6P-6!sB&fQ1hfb!#6P&!&>''V!#6P/hO1O3f8!#6PNO!&>931BQ7k!#_H2p!&>A1efc!vP$!u]-b!u]'!&=a;efgQ4k!s[0f!s['!&<u3efiQ6@!sS0h!sS'!&<1=!vK$!v=$e!vK'!&<#'Y!vK0k!vK$3!vK:O!&<$31BQ8i!v6:!&<0'efhQ6=!u+0g!u+'!&;9;eflQ9n!s[0k!s[&<0O3Q<>fmQ7;!sG0l!uT$<4Q;}!&2f3!sS$<4!&/]7!sk0m!{,&1tQ<@!sE%;y!#Pr'!&2d4nQ5LQ<7!t#En!t#-C!&0q-4f3O3SAD!t3/!x9,qQ20foQ1hfjO1f\!wu0!sy$QADO!zq,;a!wa,;|!wa3f!&2s,pQ6!&;=&:!,go%!u8Bq!u8-F!&2m%4!u+0!%?=-gO!'K$91!td1!#4A%!&26'!&2-$gQ1BQ:!#rq,SAEQ!&2&/tfg!#\`/AF!#\`'_QAFO3SAGeQA!+\#3h!sT%H!sT+gQAHO3SAIeQAI!sT&A9!sE+iQA9O3SAJeQAJ!#@o%b!#@o$>t!#@f5e!#@f:w!#@f0Mfr!#?O%6Q1xfrO2SA!$%-,<{!#iS2!#]>3!$;q$SQA>!tU5Q<S!#iw?!#>A%SO2SAL!#j&1!uZ%pO!#k;,qO2SAM!#YD&RO!#k><s!tE:A!t22aQ<U!&1j/Af}!#Bo$NftO!'Fm;p+01Bf~!sP%OQ2dQ<W!#\h/APO!$Yi3<^!sO$]!sO1!'cj&u!z%$R!#D`4<dQ2jf~!#D=0!%w2%!%vt0@!#DC+!%wR,AR!#DF/!s@'!#DI2!$wy%AR!#DF/!%wd,ASeQAS!#DI4<!&0i+AT!#DI+!+1m+:!,KD+A!+%i=p+01Lp+01KO2SAVO2SAW!#Dn4A!+%i+!':K%!$Yj?<mQ=tQ<o!#D4-!t9%Tp+01!z7$!#pA$!u`%AX!t^%!s4$O2SA!w0$Ifsfv!ti%!#DYx{Q1BQA1!#DY~!#DYYO8Q<Hfd!#kw-tQ1hfmO1!'[r'AEO2O3SAZeQAZg069dfvfuft!&LJ+`!#9#/rO1O3SA[Q<6Q<7frfp!#6O/h!#6O0\O2SA]!vG&`QA\O3SA^!#6N2i!sS%_O2SA`!sS&hQA_O3SAa!$8n+!#LU&bO2SA!#Nk&jQAbO3SAd!#3z%cO2SAeQ2SQ@!'Uw%SAf!#3e/f!#iJ3Ag!#5//:?!#4|0SAhQ2M!&CS&AiQ<X!$8k/!#c[$!#5#0SA!+lB6?nO2SA!+lB,<!'P0+!#6B/!sh$!+l40<T!u-5!+l40!&CE/!sF$!+l4&qO2SAoQ2SQA!$i1&A!'{a2Ap!vD0t!t<5q!t<1!,^71SArQ2aQ<WQAOfuO3SAs!#6C%AQO2SAt!s4&<aQA?f0Q2jf}!vp&u!#S0+~!#S0/~!#S0,!s2%SAv!#5h+SAwQ2G!s@$!&,[$Ax!#5k,!'Fr%A!#gy&SAy!#5n+!#6^&zf!&%7&!#5&';B!#5j+{Q!'mI'{!wp+<!'H~+A|!&%f'!#5j7Kp+01JO2SA}!y8&!s}$~Q!'m>'A}!xp,!#RV'SB0!&&U3!%P2'H!$Q`/B1Q:rfI!'m;$B2Q:uQ!&-c,@frO!#b0-!#5Le!s+$!&&Qw!#RR=A]QA^QA`QAaQAcQAdQAeQAfQAgQAhQAiQ!|}2AkQAlQAmQAnQAoQApQAqQArQAsQ!zG/2Rfn!%-g&AuQAwQAxQ!y=%!y0-!xt%!xY-!x-%!wj<!wY$Q!wR&!&-k+@fs!wR~!wR~!wR1f0f2Q!&/2&QA[Q8ffu!&/#'!s2$7!s2%d!'ba%B3Q8a!s2%!&-,%u!#9@&2QB3O2Q1Tfs!&/,$1!+]0,!#O'$vQ>]!#Jb'!$8;$!%w++=RQ<<O4!#K:;!+WO$Q!&Z@'wO2Q<?!#K5,!&0k%f2!&0f&!'5L%!'5O+f3!'5N${!#LX%CfBO3SB4!uf'{Q<A!s2$=!+Jh$135!s+$=!s+$9!#ap%!uG-yQ:?!#M'+7`!uH1B4Q<A!uH>Q7d!uI0=P!&YN&=R!#M_/!uP%}Q7dO2Q=N!&2--~!-tP$!&2-&5f!&2-$!zc%|O2SB5O!&212~!uu&FfEO3O2SB6!s<%<EO2SB7O2SB8f1f~!&27,4QB8O2Q=T!&27-5!sv%!#7&$!sy%GfF!sy%9!s?+<wO2SB:!#8J$!&2-'p!#IZ+!tl/!s|$B9O2QB:O2SB;Q=V!s8$QB:!&2%&B;QB5!&2%2!x[5Q7lO3QB6O2QB7!u2&epB0!sY$0!xC$!&/L&3Dp!&%nB!-S`$!$5w$7!tA%O3O@!s0$<!sv-!&2xM3?!s+$!&26H!s+$A!s+$!&2$5!-sF&!&2$%S2DF!th$S!sc,!&2$X3Pi3T1o!t:$3T01021112D!&+S+3P!s+$T!&+q0!sg$!u&%L!sb>L!sb%!tg$!&,[AfF!&,F3KO2fB!#G7-R!%3m&Of=Q6ZO!%u%8PfOf=O!%nf7O!%4H,OQ1h!&,'$!$\T/!sd3!$DC0PQ=z!#Xs/OO!$\Q3=|!#rl-=}Q20!%V%$QO1fC!#Ho/UO!%n:~!%n:WRfOO2!w3&!v>%!&3V&213G!s+$!&+u%!s2$!&+mS3J!sL$!$O1$?Q=d!%:R%tQ1Jf;O!#NY,!vE$@Q1@Q=aQ1Of!&+^'!%~K$!&+c1!&#@&=O2Q1Of!//C+RQ=e!#iH%!&+\1!sY'?!sY%!-L1$O2SB<!&4'+IO!/@d$B=!%],2!,gv%f!z;/}fKfJ!&'v%!&#}$AO2O1Q=`!wI40Q=`!&#}0!wL/MfJ!wL%MQ!&'b%!$Ht%U3Hc!#9+$Uf1!uB6>!uB%2!uu-!u?%H!u?%O2SB>!&#q'B<QB=f!&#q/B<!&#<-B=!&#q4!t9'@!t9%4!t9'!s]-!tD+J!tD%!&$%1N!vQ0LfK!&#$%!vQ%B!vQ%f!vQ5O2Q=\!#c]-!tY'B!tY%6!tY65S!ud+!sR%DO2SB?Q1Of8!$F3$B@!$DB&!uj&?!ux0@!ux5!sn$E!ui2Of!/0}$!ub2S!ub0QfPf:!ub-G!ub%i!ub8!x|%=l!sm&!%|D$!#fW1!tY$G!tY4<!tY-!%~t%Q1xfJf!'ZL+JO2!%`='@!&#7'6!s2$O2Q4FfM!'nR'1JfM!}I%!$kM$BO3!$T79!$'6%C!$&&&!$T?5\f[fE!$&J2_!$T?0!v<%S!v<$?x!v<>6w!sd&!$kz$!#nP+!$Q{7]f\fF!$Q{%Q@Bfa!$Qx'Gf1f[!#We&tQ1JfS!#4:-SBAO!%1x+BAO3SBBeQBB!#YG/!%d^-1SB!$RQ+LQBCO3SBDeQBD!'RR/!#UJ$OO2Q2SQ6!$?g&!,AX/!#eI2R!#eI9?B!#U9-!'<5]5Q>@Q?vO!'<6p!#aa'?fQ=tQ?j!$a1/!'sy@;0O2SBEO3!sE'!s<$:~O2SBFQ5!#K/$!'s}S3Q=uO4f2!%|H+!,11-!,8Fc!'hB&;9!$d^-!$ehB!'leD9h!'k_}!,30'BG!'kW:5!'kW/!+C~$!$g&U!%|K1!|6$0Q=yO3Q5HQ9lQ5JQ25Q5IQ26!#9['!{{/!s+2!$fl6!%|5%<\!#5&$1JfuO1Q<\fifQfWfXfw!-&w'3V!%'b$!#GC$3Vi3W!s7&!sH$3W!sN$Li3X!s=&!&SQ$Xi3Y!s7&!#Ko$Y!sN'Z!s=&!%+Z$Zi3[!s7&!&Uj$[!sN'\!s=&!#Va$\i3]!s7&!#Gi$!+l:$LQ25Q85Q26f!uB%!$Y^g!t'%3\!t_,3Z!u;,3Xi3^!tZ&!#M$$^p!v$+3V!sm$!#Vl/i3_!%}B$!uX%_!$Yy4zQ6S!$Yy46SO!$Yy4!#r`$;HO2Q6W!$Z%46W!#@m$!#96&b!#9'%3!+|q$!#8n+~!sD'f[!#<+1!$LU0!+iV&4Y!$Z1+!$Z#&!$[>%!#{5$AC!#{-'!#k]%22f7fYO2SBHO2SBIQ!$0I,!-$0,BI!$1L+!#LO$!sZ$JO3SBK!+J8%22Q9!-kR&BJO2SBLO!-yJ,!s?%!tD+8fZO2SB!,&6$!-#>5B!-JB%BN!|q/22Q9r!sq/!,vA$!#v&+!sg+!,tc&BO!tQ,1DQB!,|2$!so%f0O2SBP!sb1fY!sW32HO2Q!sM,g06;\SBQfYf>!xg%26!#ec&JfYO!&,U$2Q2Rf!+ci%g017;SBR!sF'1!yJ,!sa/Z!sa$!+T>$!,/1&Q!s\%Z!s\'Q2R!,4K&!#>&%[O!$$402!#to%!s|'\!s|$\!sa%]!s|0]!s|+!vT%!s<%^!#Pw$!zk$_Q=]!#XS1!sG$!t@,g06<?!s]+O6i3`1BpB013`!s+$8!$G$B!vF%61!+pQ-9rQ7mO2SB!/$O+Q22Q>Of[O2SBT!#BA$[!xe+8g06<`!xC&!yn$UQ22QBS!vl$!+TV$3!-W#$@g06=CSBVQ9}f1O2QBVf\f1O2SBWO!-k4$=Q1?f0QBVQ22Q1DQ?IQ5MO2f]!~%$!$+6+!sx'QBV!u'$}Q6qO2SBX!s~%!su/!sL&?If2!tA%]!&M>$!$cq+g06=df1fPO2g02KoSB!wG$!s7$Q26fP!&UZ%!s=%2f!/T&$fQf!#3Q&!t2'8;f3!t2%^f3O2SB!uy$!ts'8;Q7kO2!sI%Z!$##%2Rf3fR!xu&?!sk$>f4O2SB[!u838@f5O2SB\QBVf`!s2%]!t/$f0QB]!v<-2I!s\'[QBVf_!sw%!%}?$!tZ&>Q4jO2f4!y\$>IQ8>fSf4!#FH/_!#FH0_!#Em'SQB_O3SB`eSBaQB`!#FK/`!#FK0!,dh+XQBbO3SBceSBdQBc!#xp2a!sW%!,dm+`QBeO3SBfeSBgQB!-2B&:7!sH+bQ:7O3SBheSBiQBh!$pP/!%>'-2M!%G?&BjQ?tQ2OQA:!#uq/Bk!#wr0MQ:K!%H,$Bl!#y&&KO2Q!+RS-:O!+RS5SBm!#xX%8VO2SBnQ2SQ9!$ZZ&Bo!#x?/9!-VA3SB!#wJ&9L!#vy/B!&G1&lO2SBrQ2SQ?u!s|'!-2a/fo!s{5!-2`0:!'<`1SBuQ2aQ9N!#:v+|fyO2O2SBvfpO3SBw!$09:!&s$$O2SBxQ2dQ?o!$/e$SBy!#4i$O2SBz!sc<~f{!sc%{Q2dQA!$f]0B|Q2RfFfe!%b}0ANQ2dQ<U!t7'}Q2jQAOQ8TO2SB~Q9T!sO&<^Q!$fS%_Q2mQ<^!'eO$C0O2Q1D!s6'!#yb,C1Q2G!sN,2Q9`Q!$fK-:aQ9FO2SC3O2Q2RQC3!s6$!#wy'C4Q:V!sL,5Q2RQ9F!$f:-9H!sn$c!'Ea$C6O2Q26QC6!$f:0C7Q:Y!sL,8!uF&9!/3E%C9!ve'mQ:f!$Nz$C:!$f/-C;Q:\!sB,<Q:Q!#<E+:j!+Py$C=Q:j!sY,>!$ek%!sE+?eSC@QC?Q<fQ<hQ<iQ<jQ!'<n,?eQ<mQ?gQ!'<2'WfE!#zW/CAQ<pfF!%M9$CBQ!';^&!$^$7TQ:}QAUf<!sq&V!sq1C!#|l1p!'@?&!#|_%CDfW!t7&E!sN%!sH&!$QD-p!+JR&!uk'F!zU'!%er1!,Y6d3:!#M+,C!'=5+CG!#LaH!tg&2R!,XK%2Rf1f2O2SCH!#L&4!#yt$Bfbf^O!$}C%i3!-O1%4!#J@$ai3!-O1%4!#J@$!#yh%i3!-O1%4!#e>$c!#Hu,!#kN$!#I5$X!s8-!#Id$[!s8-!#J&$!#K;'RfRfq!$b-~!$b-/!#KVBpB!#KK6!u`&!u}$3!#{i$!#K]/!s+$_!$b@$d3HltpB013df0O1Q26fRf3!&?D%?QB^Q7\g06?4f_f4!yf7!&-2D!+||,7F!+|6F9Q!,l[1f0f`fE!$#f&!%-r&!#;t+_Q@7O3SCIeSCJQCIQ:6Q:9Q2j!%p~%!$0p+hQ!$0p-!-dU':!%B,1h!$?M-:8Q2RQ:!%A}1!,Cj%CKeQCK!|zy@<!#W$/!|w\6Q1tf0!#@L+!}+$!|{9f:Q1JfeO1f6!|}'Q2RQ1JfdO1f9!{_'!{5+!#o]&!/=R%fO4O4!#Ca%7\QB^!$ZC%!s4$!#C{197f6O2f0!#Dw-97Q6=O2f6O2SC!+dY-!#G>&!sm-f0Q1@QCLQ7\!sM?Q7\!%+%,!#Dn$7\!#F</@Q4kO2f5O2SCM!sC$g06?]SCNQCMO1O6!sR$\!s]%CNQB\!s;$B]!#wG+i3e3Hg!#|[$ef0O!-+%+10211000!s'$!}0$T!#I{%BXf\!wS%g06@=SCO!s9$f1O3O6!sJ&9}!sJ'QCO!s4$!sE%i3f2Hi!t=$f!uQ$BO3f8f!/AX+BUQBM!+v^'22f9f[O2SC!-Zv'!#UC$2f:f\O2SCQ!-RI1g019fSCRQCPQ2H!y`'!#>p&2!/R1$!#JY%7YQ3EO2SC!$d~%QBYQ3EQ7IO2!sV,!u;$!#:=+TQCS!sC,3!#L#$!sC%g03Q!#~a%!/S98!x:%!s+$E!th&CT!{$$!'gf$Ef0f:f\!#Ii/\!#Ii/CU!#3B'PQCUO3SCVeQC!&+30!$d--1SC!/O~+UQCWO3SCXeQCX!#Ic2^!sT%Y!sT+]QCYO3SCZeQCZQ!#4N$!#Fn$XO!$Rd$mQ?P!}C+!#iS2[!$Q=?5!$Q22@2Q@3Q@4Q@6Q2M!,,q&9GQ2OQ;i!t41!#J40A8!st$!t#&A8O2Q=s!#DP,HQ6M!#J12!#J-%:CO!%UM,:I!#@%':L!#k}<Q8!'_-:8X!uI0!vK%i!t1%9I!vB6l!$S::!&,C38[Q:Ofm!$R~4@rQ2dQ9d!#HI%C!#eo$!+rH5@v!sO$K!#IF-QBYQ:BQA?!#IE&ByQ2jQB{!%,F$2kQ@uO!$5#&!$T8-@f|O2O2SC\!#:6%:?Q2mQC\!%+l$C]!#IF$!s6&!#:B/!s;'Q:@!#I@/ANQ8PO2SC^!#I@%^!s6$!wN'Q:V!sI'Q2RQ8P!#I:-8T!sh$!#K7%C_!#I:%_Q!+iD2!sI&Q9S!uK&C0Q!+hh0!#K1%!sE&9_!%0j-C3Q:a!uA,!#Hj$!#Jy&`eQC`!$?v%!$F]'qO3!$@$'e!$@+'?eQA{Q?g!$@+'CAQA~QCB!$@+'!%,Y9!zf&m!#H1&!%n~+!'^G+:!%]H'!#I-$!#Hu-AY!s`+!#Ha-!%:D+!#Ha'BO2SCa!{k+!+VX+!,{176I!#p~N!#o;9!#nf<3O6SCb!#?/+g02LkSC!,@p8!sj:4O6QBGO7!#?hG^!s+$q!um,25Q7If1O2SCdQBYf3Q3E!#4o/!#?o$!+V=%f0Q9^Q2Rp+01KQ2H!$X9$Kp+01I!&E}/ap!#Fn'!#I+%!#IbfBY!%Jx$Q1x!#U_$!#Ik~!#Ik~!#Ik-!#C[$R!{/&CP!#?c$`QCQ!~C$g06A@SC!'k/%!s<&3SCfQ2kQCfO1O2Q!sD+22f;f]O!%;W$SCg!sJ$g!/XR/2f<f^O2SC!+v{%Ch!+Wc%!#n1'Ch!se&i!#k+&x!y@+Q2Rf!,41$O2SCj!#6k&aQB`Q!#_P$!#^}$!#^a@BjQ!#^B1BlQBmQBnQBoQBpQBqQBrQBsQBtQBuQBwQ!#Zv'B|!#6[,xO2Q2TO2SCk!#85%}QB~QC1QC2QC4QC5QC7QC8QC;QC<QC>Q!#VdPCAQ<pQ!#VLOCCQCDQCEQCF!,dDC!#{K\!,L9'Q3>!,d`=Ck!,d`&!zC,!}LtCk!}=~!}=~!}=0Q22f=f_O2SCl!'I`$g2HzpB013g!#T5$kQCiO1g06A`f=f_!{[~!{[86p!{H~!{H[!#<&9!#W$D!,He<!#;U-!#WDE!#:t$SCm!tY&Cd!#WP1!#:]$SCn!#og$kQCaO2fkfeO!%[p-!|$y!#:H$[!#:F~!#:F~!#:F/!{V~!{V8AM!#7x~!#7xZCmQ!y`&p+01N!#A9'Np+01L!yi~!yi':s!#co~!#co~!#co/!|%$JQClO1g02AUSCoQ1Jf=O1!#x\%!#Wp$QQ22f>f`O2SCp!#V</`!#V<0!-,d-CqO3SCreQCr!#V</a!#V<0s!sY+YQCsO3SCteQCt!#V<2b!sT%u!sT+aQCuO3SCveQCv!$rl+!#b\&w!sO+cQCwO3SCxeQCxg02KMSCyQ1JfB!u\%dO1!#~#%!,:8$!s?2!#Bk%o!s?3SCz!s9&!$I%&!vj$fd!sJ%B!sc/z!s\'!+o~$!ss%C!sO%e!sO%Y!,^j/!#U0$\!#U0$7!&uk&!-+u/!#UA2!0@t::!&';/Q2M!$v/%!#5l%pO2SC{!$tg/!%+l$!t93!#Xb0@rQ94!sk'Q@rO2Q>[!#Sr+Bv!%\z$C|!#Xe7!,iZ$SQ?p!u?5Q<R!#Zw?!%DF+!#XT/o!sx%C{!#Q\&]!vJ>r!t0@!%,\/!#Xm%ALQC\fs!#Xm-B}!#HE$!#XX'AP!tJ&22fR!,K]$!#6:$<`Q2j!#x&&Q2kQC9!#XC':!&^S&:PQC:!#W|$!#wk%!#W|0!s;&Q?!+5Y,C=!#J[%=!,JG%!sU&:V!#wy&Q2RQ:R!#Wq-:T!t1$lQ:TO2SC}!#Wq%}!#Wq3!sI&!tv'TQ!%a;0:n!,I^%!,An0!s<&!,If'1DQ;D!,IC$;D!#X%1!s?&SC~eQC~!+#5%!0-`1p+01!0-c/!s7&!%/<-!0-i%D0O!%/<2!0-l5D!+jn%D0!#nu/p+01!0-o%D1eQD1f!%`l3!#WU%12EQ!&K9&!#Wp%!#X'2!|M-!#;5'2!$xW6Qp+01PO2SD!#fe&12EQC!&U^&D2!t&1Q;=!t$-!#ZgD!+:S%!#Zg-p!+:n$!s|&A!$}D'!#Zj4<s!t_,!#Zj,G!ue5H!yO-!#E]W9P!$K-B!,h;,9O!$IyDQ1!$?k+1!,s--!$D8$Q!-Ud$!~~/!#E|$f0Q22fn!wa$O2fafd!#?2&i3h!#{z%!$EI$h!#<I,L!#<[,c!s8-!#=#$^!s8-!#=K$Z!s8-!#=i$\!s8%!#3F+^p!+C{&!#?N~!#?N-!#?Hc3hi3i3z!$Jk%ii3j3H!s3&!'wR$!#?h6!$B42QCpO1SD3O2QC!&_y%Cp!$A<+D3O!$Bl8Q22f?faO2SD4O1SD5O2QD4!~H&4!sg-!$BV%!#Z$/@fbO2SD6!sU&6!#Z$+!t02AfcO2SD7O1O2QD!&>E%22fBfdO2SD8!$C5-QD8!$C6&g00N\!s?,22fCfeO2O1O1SD9Q1NQ8]!#@P%9!,XD'feQ9[O3SD:eQD:Q!#@A$!0&r$ff!#@A3!s?0!#@A-!s?/SD;!s9&!#@A0f!sJ%D!sc-!sP%f!#@A1E!sO%g!#@A&2M!%]&&A?!#?%+A!vl$<!#<l0j!%]&%!$#X+p!$#X/p!#74&Ab!$#X0p!#7i-D<Q2RQAb!$#X0!&ri$SD=eQD=!,?H8!$[;1BE!s/'F!$[-&~!$[7/4{Q4|!u]$!$[9$O3SD>!$[@&!ss+D>!$[Q1!$[S?;1f6!$[G,!,PK&5O2!,PH-6f3!'Y6-!#TpY!,H$F7!#]R'!sS?;7!,PH+17!'Ya'!$\MD!#j]:!u#V;;!$5r/!$6GACQ3dQ!,H{'O7!,OmQ8!,OmCC!'ZT0!v&F!$8HB59Q!/d9'!sr`=x!,{w/!&GYH!$/u$!s[+!,JyZ!s+$l!s+$!0&g$^!}B925Q5H!$L4$5O2!#4w,f5!$M5'Y!sC$!#4T$f7Q4!&&8$26!,IO%26!%+x$!$wh,NO2SD?QD?!#=l1!#=x1!s+$!,HD@!+O~&Jfm!#5F$K!t0%C!s2&Q<Mf5!sE,Q22fKfmO2SD@O1SDAf2f6f=fPO;!vN$I!t|%!sP&J!+`t$!#S;,D!0uS$!$2^5i3k!0Zw$!$`~$ki3l2z!$`s$lp!#><'2fO!#;Q,D9O2!,IO%PQ!$Vt&Q22fDff!tG1O!$$$,!sL+Efg!sL5!#EW,!sO+F!%WU$!$Wr0!#8A0!#O:,!s]+G!%Hd$!uu/!'k:@!uL&!#QG0!sK$!#QG+f1!,bt%Uf4!,b~-!tD+Ifk!uL@DBO!#F@0!#9#4!#8v,!$ls@!$D5b?Q59Q3<!~kJCG!#G`M!-0S\3:!ta,O7SDD!#3$L!~S'6!0b5%QCHQ7!~c/!#BL%!}gAf0!z?,DA!x70D@f7f8fAO!,MT$!%+U$!0R>$!0SR-!0da03m3Hp!+2u$!+B3$!$^=Ii3n3Hl!}4$3ni3o3Hn!#n\$of0O1i3p1s!%/]$3p00!%3l$A1112!~i$3pi3q3Hln!s3$qO3QBT!#oK$r3LO!#H'$ri3s3Hkj!s3$s!$dH$!vU%R!s0$!#_d/Y!|X1!&KQ+MQDEO3SDFeQDF!#_d/Z!#_d/DG!sY+RQDGO3SDHeQD!0`[2f[!sT%I!sT+ZQDIO3SDJeQD!%d&&8y!sE+\Q8yO3SDKeQDK!#Z@%U!#3w$>@!}1&!'XW/!#Z@2X!~s@!&bm/!#[J+!02R%>!',P&6=!t0>!+n&@!/]@+!t0'M!$Fq&8S!#Fi+Cw!t03!#^e0;b!-SU$!sT%;bO2Q@!$3Y,?Z!'$U%!sj1!#^b$A!uD%@9!#6N5:!#63@:D!v>8f!sx%8U!v,6i!sw:;m!so1aQ:JQ:Hfj!#^I':MO!$7r4kQ2dQ8!%d//Q25Q?h!#r[$!$$y+YQC[Q2jQ@vQ9>O2Q9!$E4$YQB!&<p&>]Q2m!#b0&O2QC|!#^W0!s@&Q>^!$#x,DQB!&dH%DL!#8;$DL!s6$!#85':V!sI'Q!&@o%!&@},1!sh$!$9\$SD!uW$6QDM!#^b3!$:#&!&?u'C]!#^O1!$9C&!sE%:?!$7U/^QAN!#^R1!$9\&DNeQDNQ2j!-#w%!#MN+{!#MN/{!#^I+!-#_&DO!#MX0{!#^C5O!v3&O!#M`0|!sh&PeQDP!#^@4:i!#[Y'!'&S'x!#<:'!$8E%!#^3CH!#\5%SDQO!#^36Q!#?Z2!s\$!#\X+!t4+!#^?>=!$F0%!$9x+!,zK+:!&YU'!#^4':rQCEQ:u!{%$!#]VSDD!#<R'DD!#]2FCjQ3F!|g-Z!$Z+$!v8$FO!%T}-!#{Xy5Q=@Q2Rfw!}A&!$7$~!$7$~!$7$/!$Nb+N!$z}%B!{q$SDReQDReQBLg01NHSDSfY!/cD,BIO2QDSQBH!s;/KO2g03e1Q9wQBJ!/cC/AA!&,_$!$~Q&e!$~Q%6!-cz$O!&','V!sD'f^O1O!+RM+3!vX$!&>nc[fZfD!&>n/@@f^!'VJ/!%MQ%!%Lh30!%ML2i3t4Hj!xS%3ti3u3H!%&<%u!ul%i3v3Hk!sF%!1#x$!%Gr$u!s+$v!uAA3U!sL$8!s+$U!sRH!00/$?QB>!%HF$@@fLQ!+Au-!uQ%U!%Nk/!uM,!y2$29i3w2!u>&w!sV$J!%OC83J!sV'x2!+'H%x!w>$X!%Os9X!sV'y3Hu!}\%yi3z3Hbk!s3$zi3{3H!02Q$3{i3|1!#CZ$!|f%!/yO$Si3}3Hal!tg$}!%KT@!x{%2:f0O1g0000SDTQ@@f7Q1{f4g02e2f0!v4'2;!sM%2;bSDUQ1<Q1<Q@@f;Q1{f8g03Zg!1%s&!sW&V!s+$!1%S$<!sB'Q!sb8\L!sbGg02D7SDV!sg6^1!tKI!sb7_V!sbH1?QDTQDT!se&=Q1{f:g03a;f3!sK&4!sg&!$X>$;!s+$@!s+$?!sJ,!so&1YQ!w4%!so+b`!so4!si%B!s+$:!so3!y\$A01!1UB$D1!1UB,E129!s1D!1UB>!#47+5g06BC!tD%!#Y4$!%Ne&!#YQ%>f5f!#47&i3~3HknpB013~!v%-Ei402!s>%40i414base!s4$!%[G$;i424segs!s:$2o").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#-{hp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g00;fS10g01aQO1g01bPg01B<S11g00_nS12g004DS13Q!s%1g004iS14O1O1S15O1S16O1!s4%7O1S18O1S19g01d4Q11Q12Q!sG'pB1000Q!tE$dV!tE$f^S1:Q1:g01hCf5f4f3f2O4!s8$00OS1;Q1;g00MaS1<g007ZS1=g00:<S1>f1O2S1?g00F>S1@f1g00j=S1AO2O2S1Bg00DYS1C!si%dRS1DQ18g01m8S1Ef9f6O2O2g00gGS1FQ!sD$Q!s?$3O2O2f2O2O3S1Gg00bPS1HQ19g02fWS1Ig03dES1JQ1Ef:f4O2!s/$g02alS1KQ1Ff3g00N<S1Lf2Q!t`%O1S1M!sy%NQ19Q1CQ19f0Q1IQ!so%;f8O2S1O!s2$Q1Kf3O1O2O3O3i201bpB0120g00mmS1PQ11f0O1Q11f1O1Q1<!sv$1f2O1f1f0O3!s6$;Q1D!vq$2!s/%!sv$S1Q!wQ'!sI'2f1!sI%2f0O2!sc&1f3O1!sA$3!sV%S1RQ1Q!sB&4O1!t$$!sB&g05TFf2!tJ%f0n20010!s#$12!s-%0i212b2!u=$1i222b1!s2$2i231n!s1$3Q!uO5RpB1121!s+$2!s+$3f0!wp$!vV,5O2S1Sg00e<S1T!sC$Ff4Q1Lf3!wC$S1UO2S1VO2S1WO3S1X!sd'OQ!sV$f3O2S1YO3S1ZQ1H!v4$!y$+SO2S1[!s4'WO2S1\O2!sJ$CQ1;f0!sA'!t_'<f9O2S1]!t&&4O2S1^O3O2O3i241z!ub$4!t64OO2S1_!s4'YO2S1`!t6-!sP-Ef<!z{%S1a!s:'!um'5Q1Lf4!um&bO2S1c!z<$2f0O3!tH1LQ1V!sO$!t21af0O2!t<-]O2S1d!s4'^!st$!sp2U!sh2!t&$c!{_&S1e!s<$d!yr%!ut4[!|O%!sg+eQ1Ff0Q1b!sT,g01D>S1fQ1S!{S&=Q1>Q1[O2Q1@Q1[g003IS1gg003fS1hQ13Q!#4S&iQ1hQ!#4K$jO2S1k!~U&2ES1l!vI$g006KS1mQ1iQ!sJ%n!s}$>Q1iO2S1o!t>'!sB$p!sB'kO2S1q!|&'r!s/'s!sT'!sb$tg00PeS1ug00QAS1v!t3%!|d%!{}%52Ha!u^$5S1wQ1tQ1u!si'!t1$x!t$'y!{f$5S1zf1g009=S1{g013>S1|g05Se!tE'O2Q1oeS1}O1S1~Q1rg00:ZS20g00;:S2!|h$0Q21O1g00<FS22Q1;!s3%dS23!s3'=BS24g00=fS25!s;'>QS26g00?0S27Q27g00?PS28g00@0S29!#6n$@[S2:!x>$>O2S2;g00A>S2<g00_KQ1;Q!sD&iO2S2=Q18O3S2>O4g00AeS2?O7g00BEQ!tF&Q28O2S2@g00Bgf0f2Q1{g00CYS2Ag00D9S2BO2Q1CQ!s6$E3f0f2O2Q2BO3dg00E_!tZ%f1O3O4S2Ci264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q1qf0i297__arith!s<$9i2:6__sat3!s6$:i2;!s6%2!s6$;!s<%!yF'AO2S2DeS2EO3!{'-b!{'&b!|>&!|%+f6Q1Lf5!s_&FO2S2G!~m9>f8!|x$2H!}r+FQ2Hf7O2Q1Lf6!si&IO2S2J!}96!sq-=f7!sq%Kf6O2Q!tE%L!tE+f0Q!sh/{!x8$L!tB%2KQ2GO2g06ChQ2Kf6Q2FO3O6Q1LQ2G!tR$g019fS2M!s6%g03CXS2N!v$&2G!v$%!sR&!tB$;!vG-Ff1f0!}s%2KoS2O!s?%!#:}$?O2S2P!#:w%2OQ1?!sD&0O2S2QO2!sl,2f1O2O2!|d&2RQ2P!sC,3f2!sC,g03Q@!tD%!#:r8!#='$i2<1!}x%<!u'&2!#:U$0!s+$<f0f7Q2Ig00P4S2S!wV&!tn&6!ti,!wk$T!s4'Lf8!s9&U!t^'!#=N&nQ1sQ1wQ1zg00QeS2Vf9!v~&0RFS2W!y:'AQ1>O3O1S2X!x-&:g00R_S2Yg005NS2Z!#5V$2lS2[f:!zA+L!s2&S2\O!#={'Q1l!s=$!xf$|g013dO2S2]Q!{<$^!{</2\!x:&\!sy&g00ToS2_g00UKS2`f;!t-&aeQ2af0Q1uQ1tf5f0f1O!#>d$<S2bQ1tQ1x!ve%S2cf6Q1}O1S2dQ1rp-0p-0!w5$!#4z$!#5&,JPS2eQ1;f1O2S2fQ!#5&+JnS2g!#3]+6Q27!s%$8g00XXS2h!sB7Q24!s=99!tM$;g00KRS2ig00L9S2j!wC$4O2S2kO4Q2?O7S2lg00Y<S2m!sp7f3O6S2nO7S2og00L\S2pQ27O1g02Lk!tJ9lQ!sr:4O6S2qO7O8Q2@Q2C!#5:$!#5-$!#4}$i2=4__x!#B`$=i2>4__p!s4%>i2?4__p!wJ%?!w',1<Q2Q!vn%r!|p%f3!zW-12=!s+$>!s+$?f0!{-,@!xY&sO2S2tQ1@fA!s8$fAf?O4!#6I&@!#69$!s6%@!#6O&A2z!#6k$AQ!~O+=O2S2!#;j'Lf<!t-&vO2S2wO2ei2B2H1!s]$Bi2C2H0!s2$Ci2D1H!s1$D!t-%!t:%i2E!tJ%5!s6$EO!#7u$Dg03mRQ2G!}g$g03Qef6Q2FQ2S!#7<'x!ta&5O2S2yQ!}t/7!{`&!}q/S2z!}t/Q2V!~C+{Q!}Z+9Q2YQ!}P$Q2[!~8&!}K%!s2%S2|!}K,S2}Q1l!s@$Q2^O3S2~!}=-|!}=&|!sk&S30Q2_Q2`!~>'31eS32Q31!}9%2bQ2cQ!|m'!|j6Q!|[,Q!|V9Q2oQ!z{&Q2l!zB=!z:%!z2%S33!t='rQ1?!yk5S34f0Q1@!yb&f@f>!wl&9!yF/!y@&!wZ%<O2S35e!xu%!xo%!xj5!x`%Q2xQ!wa3{Q2}Q2~Q30Q!v?9Q33Q!te&Q1Lf?!vo&!#<\%37Q36f:!ttCQ1L!#5a&38O2!t|HO4!t~X!}~'!#6-6VnS3!#4z$eQ1;f!y@$:f1Q!#DG%O4S3;!xfD!#699q!#6<AkQ2<Q!#62%!#I,%2S3<!#67&3=O7!yg+3=!ygCi2F4__x!#4m$F!yu%!up,1<f2Q1@!#9\$!|&$f1f2!#4u5F!z6%!#4u&f@O2S3>Q1A!z9$4!xC=@!#4=%!x8I5O4O3O6i2G2H!#Dc$Gi2H2Hx!s2$HQ1_f1O6Q1`g01NHS3?f3O!s7$\Q3?Q1V!s3%!#CC$ZO2g03e1S3@Q1OQ1YO2!sC,XO2Q3@Q1SQ1WO2O6!u9&DQ1CQ19Q1N!#Qv+:!#Df$Ef:Q1Kf2!#W+$S3AO3e!#X6%6DLS3Bf8f4Q1MO3O2S3Cg06F0S3Df;f:f9!sB&f5O7O6!#LK$i2I3HM!#9[$Ii2J1k!s1$Ji2K2!s=&Ki2L1x!s1$LQ1:!wz'BQ1G!tv&3CQ3A!#5Q&!w{-J!s+$K!s+$!sa%!sd/!#X6%!#Fa%;f4!xj%!#Fu,;!#[;-!v2'Ef<Q3Bf:!u]+!#U:-5!vB%<!vB-!tfE!s~'8!tq%f1Q3Bf7f2f5O3S3EQ3Eg02;bS3FQ1:f2Q3Bf9f4f7O3S3GQ!s%;!sr%0!s-&8Q3Bf;f3Q1K!uY$Lf1!#3f%HQ1Lf0!s3&IO2O1S3JO3!sV%6f9O3S3KQ3Bf=f8f;O3S3LQ!s%,Bf>f9f<O3S3MQ3Mi2M3op0i2N2a0i2O2sxi2P2loi2Q1ei2R1in01!#GP$81012J101233012M12N122!s1D4012O12P12312Q!s4&J12R12!u'$:f5f8O3S3NQ3Bf<f7f:O3S3OQ!s%,LQ3Li2S2b0i2T2m1!ta$S!ta'T!tapi2U2op!t0$U000:0!s#51Q3Gg02D7S3P!xP%!xv'!x~+K!s%$!xn'L!s%3!xZ1<Q2AQ1:g028;S3QQ2FQ1gQ1iQ1LQ3HQ1j!#>2$RO2S3SQ3Bf?!y-'g00i`S3TQ1AQ3RO2Q!y#'U!y#%?f:f=O3S3Vn!#Ld&!x9$Q3VQ3BfAf<f?O3S3WQ!s%,BfBf=f@O3S3XQ3Xi2V3op1i2W2a1i2X2i0!y$-1!y$/V12W121!s1D!wE;X!y$$MQ3Bf@f;f>O3S3YQ!s%,WQ3W!tJ$2!tJ'R!tJl!zL%!wf&!t3$M!xl4!v`&!x8-MQ3M!zK14!t`%1!z&$L!z5,W!s1<!t`ANQ!{p6Y1m!tD$N!u~'Y!{i/W!tDe!#4N5!{x+8!u~'!s#'!sF$NQ3N!sI$<!v$5U!v$$S30!s1$N12S!s<&N!s<1!tb?!#7]-8!#i_$Ef8f4!#jz&Z5MERGEpB112Zf3Q1;!#93><Q1Kf4O1!#983<!#98+S3Z!#9;-=!#6_$!#;r+[!t_,=Q1Kf5O!td&=!#9C'S3\!#9FE3D!#<Z%7Q1Kf1O1f5f4O7pB012Z!s+$4f0O1g0000S3]!uN@g02e2S3^!uS+!u;-!u$13^!u$&!trS3^!tr8Rf0O1!#5I$!#=PA@g03ZgS3_f6!sl$3S3`!wO4@!wO/a!wO/A!#5/$!wO,b!uM,AQ3_f7f6!#<x$c!wV%A!wV-d!ubGF!u4?BQ3_f4f7f6O3S3e!u/4B!u//f!u//C!#6q$!u/,g!u/,CQ3_f5f8!#>c$h!u/%C!u/-i!#@#N?!#9q%1Q3Bf=Q3_f1f4f3O3S3j!#>Q$kQ!s%;!#:1$3!#:9'!w3$6Q!#?I&?Q3_f3!w$'lf=!s=%AQ3h!#9A$mQ!s%,B!vL%6f9!#=x$n!#9M$oQ3o!#?<~Q3Bf>Q3_f2!yv'pf<!tv%@Q3e!#9O$qQ!s%,mQ3m!#7m,1!#?:r!#?4@!#51-?Q3j!xk%?f;O2S3r!xf&!#5+%!zV=AQ3_g02j3S3s!we't!z\4A!z\/u!z\/B!#<e$!z\,v!td,BQ3_Q3s!{['w!tp%B!z]-x!#3JH?f>f=f<!su&3f2O3S3yf:f9!#3R&!uYFn_S3z!uY'{!#5<$!uA,!u-5z!u-'|O2Q!txWz!tx'}!txQ33LS3~!tx&40!txE~!tx&41!txZ~!tx&42!txR9;S4!~4'44!txD43!tx'5!txY43!tx'6!txR;SS4!#80&48!txE7!tx'9!txZ7!tx':!txR@ZS4;!tx'<!txE;!tx'=!txZ;!tx'>!txRDXS4?!tx'@!txE?!tx'A!txZ?!tx%!tuQ1QGS4B!tu'C!tuEB!tu'D!tuZB!vo'E!voRNiS4F!tx'G!txEF!tx'H!txZF!tx'I!txOQ1J!ts'J!tsD1J!ts'K!tsK!#D6@C!s|&8f4O3S4L!#:K3C!#:K,4M!#:K-D!#Q]$!#:K'4!#^7,D!s}&9!uO%O!#:K$D!#:K+4P!#B&N@!#A@%!#U3&=!#;n$7!#AH'@!v;+3O3f>!s;%BQ4Of@O3S4QQ!s%+3B!uj+:f6O3fAO3S4RQ4R!#AD~!#C<&!x[%2O3!#C:+4Lf?O3S4SQ!s%,QQ4Q!#AB~!#@|-!vY'5f1!#`#$Ef@f<O2S4T!#A,,!$#&$!y^=!x_+!#O;&3!y`4D!y`/U!y`/E!w\$!y`-V!tm,E!ws'!#OE&3S4W!tu%E!ye-X!{pJ!#BH+!y`%0!wK$f8!#`q&U!#Z\%!#Gx'!|+%!$>C&3S4Yf!sC&CQ4Wf3O3S4ZQ!s%+3B!v%+;Q1Kf6O1O3!|j%[Q4[!yz~!xC0!#33'!vA'!xH&B!$8H$O3f=Q1;f2f8Q1Uf0Q1lf3Q1AQ!$/w$!$;U1EfCf8O2S4\O2S4]Q!$;S/f0!xS29O!xO$^Q1bO2S4_O!$:@?4^f0O2Q!sM/{!sA']Q1UO2S4!t=$`Q!#kx+!t;%!ub$4\Q1Y!uT$3@!s3&2O6!#5<44Y!zN$4`O3eO5!t9$J!#S3$]Q3DfDfCf!}C$YQ3^f0O1f>!#7f%3!#SY03DfHfGfF!zV+<Q1Kf7!y1%a!#L^$1f0O3S4bfB!sj&!$B=%!s+$U!sG'!sz84ag03\LS4c!sn,d!snCP!sn:^1S4e!sn,f!sn[_VS4g!sn,h!snB2A!vs$]!sq&JfIfHfG!vM&>Q1Kf9!vM%ig03a;S4jf3!sc&4S4kfD!t+&!$21$!y,%P!s+$O!sO,!t4&1;!x/&!t4'!s{$b`S4l!s{/m!s{+!su%R!s+$J!s{3!}T$Q01!#6q$4!}T+U12<120!s1D!}T?!t:$!#ZD$T!z7'!#6NG!#\6%!#6N$!#66,!#5{8!#\@%3O2Q!#5jG3DfBfAf@!#:<+!#\J%O3f=f<!#@S&!vZ%!#\LKH!ss&=Q3`!#8X5H!#8X-n!#8X-IQ3BfG!#8X,o!u[,I!yY+3c!#4~&I!#8Q,p!ueIFfEfD!#>B+!#YA$2f!zP$qO3fAf@!ul'i2[2m!{E%[!x$%!{Q2!v&Q4c!#_S'4r!x?'!uu,!ub94c!#_2'4s!xF%!u_Z4c!u_,t!u_1!uY?P!uYPe!uY,u!uYLe!uY,v!uYae!uY,w!uY{g!uY,x!uYLg!uY,y!uYag!uY,z!uYL!#7:-!u\>J!t5&?Q4j!u#%f4O4S4{!}{6J!}{/|!}{/KQ3BfI!}{-}!v1,K!t0&@Q4jf8!v3&4S4~!~0'K!~0,50!vAI!#=#24j!$]U$f1O4S51O3fC!#:Q'!vC%Y!s+$!#9QF!vKIl!vK-52!y''!v3,!ux:l!ux-53!ux$!uj\l!uj/4!uj6!#;@O1!#s<+<120!s1D41!#;@/1!#;@-f0O!#>g$Z!#tJ%10:01!s$5!sN,!wj-L!{/2!#oBGQ4r!#SP$!#nr+!#n_04sO2Q!#nFHD!#U7$f;Q4tf9f8!#8j+\2a!#8j$\!s+$W!tx3P!txHu!txBv!txLP!t8?BQ4e!#p@'55!tC%!#p$+!#om04e!#om'56O2Q!#o_SP!#T[-4!s-+3Bf?!#7J$6f5!#Rb$S57Q57!$'++BfAQ56f?O3S58Q!s%2!sn%!$'8&@!$'8$Q!$&m$Cf3Q!$&P&!u8$7f:f9!#U6%59!$&Y159Q3BfEQ4ef9f<f;O3fCO3S5:Q!s%+3BfFQ4ef:f=f<O3fDO3S5;Q5;!$&X~Q!#W]$e!#qe&f@O3S5<!#Pe$4ef8f;f:O3fBO3S5=Q!s%,:Q5:!$&u~!wK+!$&uA!wu,<Q5<!$&u~Q3B!#>z$!#sg%!#sd+55f>O3S5>Q!s%,!u1+!$'5{B!#A5$!#x3&5?f;O3S5@Q!s%4!$'L<!#Tq-?Q5?O2Q!#t'N4eg042CS5A!|o%O!#b,?4eQ5A!~p%!#b&j!sy%!$;l$5B!#;L$!#aj+!#aW0!sR%!$9,$5CO2Q!#aI`5!xj%!s|%3f6!#a=$S5DQ5D!#3e-BQ5C!|d%EQ!s%2!#3e0A!#3e/D!#3e,!u2'7!}A,F!#3f2F!#3F&Q5A!$=B$!#3G$GQ!s%+3BfG!sG&:f=O3fEO3S5HQ5H!#3h~!#5v&Q!y;$!#5w'I!#5f&Q5A!$?Y$!#5g$JQ!s%,GQ5G!#3j~!wP+!#3jB!wz+IQ5I!#3j~Q!#:P%Q5A!$DH$!#f5+5B!#:C$KQ!s%,!u2+!#3ky!#f50!te%1f4!#Jn$T!#3-0!#f+A!sc$!#f&%f8O!#V\A!sT+5O1f9O!#V\K!#36@F!s~,6O!u>$S5!#n?4F!$J-8!|N$E!$J-5G!s|,7O1f5O3S5M!#Jz$GQ!$J@VC!#3p'!#=3%!vX-2!#=9&NQ5N!#3m-DQ5L!~y%OQ!s%2!#3m0C!#3m&QQ2U!$D-%BfF!#3u,!vE-8O1f6!#3Q&P!#3z2PQ3BfH!sT,:!xI%fFO3S5QQ!s%+3BfI!sL,;!xA%fGO3S5RQ5R!#4+~!#3l$5M!#3c$S!#5Z,!#aN%f7!#5_&TQ!s%,QQ5Q!#4$~!wc+!#4$B!x5+SQ5S!#4$~!{8/C!v@,3O1!#q]+Cf?!{0+12Zf5!~TB!|$1Q!#q_;G!#U0,5!#q_/H!zZ%!#U0'5!#3+,H!ze0!#33%!ty'H!#U+,W!#N5HE!#k[$!|~0Q!$B:$O3f@f?!#R</4!#e&E!uv2!#e//!u^-!uK>!#e4,!u=`!#e9'!u=3!#e9LK!}x0!#e>8K!x7/X!x7/LQ3BfJ!x7-Y!uj,L!t$,<O1!#eC,L!x3-Z!utG!$Bb?M!t5,=O1Q3eO3S5[!u:4M!u:/\!u:/NQ3BfL!u:-]!u:,N!t',>O1Q3hO3S5^!u=%N!u=-_!#8WNJ!$Bp-!#6f0Q3jO3S5`!#6j$aQ!s%2!#89$!$Bn&G!#8A,v!#8A'Jf6!#8A'J!wI2lO3fHO3S5b!#8B2b!u{$Q5^fJO3S5cQ!s%+3B!w%/?O1Q3nO3fKO3S5dQ5d!#85~!#9Y4Q3p!#9Z$Q3BfKQ5[fIO3S5eQ!s%,cQ5c!#83~!wU+!#83@!#6x-JQ5`!yK%JfF!#6j/!#NH?!|P3t!}R6L!{>/!$K%/M!vA$!{>-!#Z:,!|C3w!}R'M!{;-h!#4HH!#v1'!sx'9O1Q3yO3fE!#v,'Z!u]O!#gL&!uE-!u2?|!#6F$!t|`}!t|\40!t|P41!t|e42!t|]4!t|Q5!t|f6!t|]8!t|Q9!t|f:!t|]<!t|Q=!t|f>!t|]@!t|QA!t|M!#?W@!#<A2_Q4?!$>5$O3S5i!#573N!#Nv8OQ3BfM!#Nv5O!t-,?!t-+9f5!t-%!$SW%OQ!#O$VK!#<g%!#[r&H!#<o+1Lf=!$q=$5k!#<y'Kf7!#<y'K!vn1!$G`&3O3O3!#:b$l!#=&2l!#<j$5j!#<[$mQ!s%+3B!ve/@!sv+:f6!sv$LO3S5nQ5n!#=3~!#?G6!tT$6f!$8%$H!up%LQ5i!#?<$oQ!s%,mQ5m!#=<~!y%/!#Fb2!tt$!$?N$!#;=%KfG!#=,/!$?MB!y{9Q!#Ly'!#=>4O!#=>-p!{0/P!x=$!#=>,q!u0,P!xT8Q!#M''3S5r!u8%P!{8+S5s!}[J!#>h+!{6%0!{60!%?e%5t!$t/+1U!%L`$5uO2S5vO2S5w!xQ$!$@G'!$t,$5vO!$t,&O3S5x!xu%!~V7Q!$@_&O3S5yf!sU$z!{o3z!{W%5r!#j0${Q!s%+3B!wQ/A!s~+!$A&+!$A+%5|Q5|!{t~!z-0M!~J8!wg'!z3+M!$A;'HQ1;Q5uQ1;Q3QQ36!w8%!%FY$!wZ${Q2A!%I?$CQ2AQ3QQ2s!sK&1!ym$!$&{%!sE+1LfB!x-&}!sO&3!sO+!xg+S!x_%!#KP$Qf=!x30!s\%4O2S5~!%In%O!$EI%Q!uW,C!uW+=Q!#R<$!x:$60!zc+!x<1!vF/SQ6!s6$EfS!sT'!$qx%]2Hm!zg$]f1!uK0!%>e$S61!tm&2O2O2S6!%O=$!}e'<!sY+f1!vT$!sC%C!$EA$!%]T+6!s;'1!v5'!s[%!%^;$2BO3S64!sR%Q64!sR&!%]y/2PW!t1%f1!%J';!$+S%!tk&6!#3i$Y!s+$3f0Q1LfC!uK&5Q5~f1!ty'Q!s6$O3Q1lQ2|Q1jQ2SfD!sQ&6!%43%DO2S67!%?L/F!sI&8!%?O169Q2S!%={%!sd&:O2S6:Q2TQ2w!sR/Q!%XH%LQ38!~P%6;O2Q!%XE+LQ2v!s?&<O2!%R,&!#3,&5k!sB&=O!%@|1!%Wr&v!sP't!sP&>!%XM+!vM$5!%XD0!t$$6>!su0125Q2S!t;'!sP&5kO2Q1p!tv,36!t0&?!tX22V!#58%!%BD+?!%BD/!%=T$O2Q36!%L_0?!%B7&!%B4+36O2S6@Q37O2!%B+%!%Fa%6AeQ6AQ2VQ61!tw%!%NJ+jQ1>O3S6BO1S6C!s<&5}!tT'jQ2[Q5}!%'z%!vM$!s3%S6D!t`0!s>%Q2]!wO'!sJ$EeS6F!ts/6!yC$GQ1@Q6D!s|'!t{$Q65!s[&HeQ6HQ2VfO!v:2P!v:0P!v:'1L!s2&S6I!vD1P!vD56IO2S6J!tO$I!sh'!vL%Q!sk&KeQ6Kf!%Ob&<!%Ob/6L!y'$=!z&01Lf!sq%S6M!u:&N!y=&12<f=!%P+$6!%JG%Q6NO2S6P!zp31LfJ!sl&Q!v8&!yE'!%Fm4!%A7$!%A2+!%Oo@Q2<!%]p&!tl$R!%@T%!%@B:Q6Ef0!%?3,;i2^!%KR$!%L,$^!%?=%6Eei2_2H!s]%_i2`2H!so%`i2a2H!%L$$ai2b2H!%=p$bi2c2H!%ET$c!%?@$!s+$!%?x/i2d!t<%!tR%d!tB-!%]S%!s+$@!xF%2yQ1@f5!za+mQ1if6!$SB&LQ2\!ul&S!#:Z$1;f6Q6SO3S6TeS6UQ6T!s[&7O2S6V!#3i'f8O2S6W!wn/f9O2S6X!#5+2Y!#3Z-f:!#3N2S6Z!#3Q4!#5O$[!#3S0S6\Q2SfH!xv&]!tW&HO2S6^!#6`+6QO2S6_!tS1`Q2S!#Ag&6a!s`&>O2S6bQ2TQ2t!sU1cQ2S!#4H+dQ6@!#4b/!#30%!u`3eQ2V!#3]'f!}Q,A!}Q0A!|g'61!}G,S6gQ1l!sB$!%Oy$6h!}M-1O2S6i!}M$!%>W$O2S6j!}P&!#?,%6keS6lQ6kQ2V!#35+mQ!#4f'1L!#:;'n!#4p/6n!#4p,!s3&S6o!tk/pQ1l!sA%Q6FO3S6q!tl-o!#9W$6o!sm&S6r!#4d%1LfE!tA&s!s}&teS6uQ6tQ2V!#3Z'v!vI,R!vI0R!#4t,!s2%S6w!tf/xQ1l!s@$!vS&y!te-w!te&w!vP+z!vP&S!sq&{eS6|Q6{!#4}'>!#4}0}!#4}1fGO2S6~O2S7!zQ%<S71f?!#4p$7!#=J&GO2S73!|#0HO2S74O2S75!u0&76!#4eg=!#4ZB1o!#4Z/!%Lg1o!%L`$_!s+$`!s+$a!s+$b!s+$!#42;!s+$!#4$;i2e6heq_i'!s6$eQ!#3M$6VQ6YQ6ZQ6\Q6]Q6`Q6aQ6cQ6dQ6eQ6fQ6gQ6hQ6jQ!{,%6mQ6pQ6qQ6rQ!yI%6vQ6xQ6yQ6zQ!x#-6}Q71Q72Q76!%U6,fI!z0$fIfCO!%VuBEO2S77!v'x!s+$eO4!x~0!&$U%6G`Q1if7Q1j!#78%!#CL$!{p$7Q6;O3S78eS79Q78!#7,%8O2S7:!#7,+9O2S7;!t+&!#60/!y}$<!#6{/;!#6{37=!#6{5;O2S7>!#6{17?Q2S!#=a&7@!tM&IO2!#FZ/K!sF&!s'$B!tZ1CQ2S!%Yi&7D!sg&?O2S7EQ2TQ6i!sU1FQ2SQ2!#3>%7GQ2tQ1pQ6G!sL1HQ2V!#K;&7I!#3O+B!#3O/B!#3O&5}!#3E,7JQ1l!sB$!#3E$7K!#3E+5}!#3E$5}!#3E&7L!#3E%!#J+%7MeS7NQ7MQ2V!#65'7O!#6o+6s!#6e0s!#6e-!uN'P!t^/QQ1l!sA%!#6e$7R!t_,7P!t_%7P!#6e&7S!#DK&!#Iz%7TeS7UQ7TQ2V!#6-&7V!v2,S!v20S!#6[,!#5h%7W!t\/XQ1l!s@$!v<&Y!t[-WO2S7Z!t^$W!v?+[!v?&T!st&\eS7]Q7\!}]+!#6M'!#5c$^!#6C&_Q72Q6^!|20IO2S7`O2S7a!t_'b!#62a!#Ck$h!%]F&7c!#6BI@!s['!%{B$7d!#6R=7d!#3M}Q!~h%7:Q7<Q7=Q7?Q7@Q7CQ7DQ7FQ7GQ7HQ7IQ7JQ7KQ7LQ!z^%7OQ7QQ7RQ7SQ!y6%7VQ7XQ7YQ7[Q!wi1!wR%!w1d;Q2iQ!#Gq'S7e!v|=p!#:@>p!vl~!vl~!vl3!%k_\!%ew9n!%ewF!wF-f!%eg,7f!%lPI7g!%sN'f1Q1@f0!#4p'@f!#G%$!#8q,!%le&7hf!%eX&JO2fJfD!#<n>@fF!so$!#<k~6!}y$g!#L4%Q1kO2f;fA!#_,/8O2S7!~<$jf9!#M6+!%tY$kO2!#6`%k!#=6'8Q7kO3S7leQ7lQ2Sf=!sN%2uQ1x!#;W+?!s<$!#Y[2m!#LR%!#=^+;O2S7m!#5X/<O2S7n!#Z><f=!#Z2Df=O2S7o!#Z44!%x2$kO2S7p!uR$!#7@&pO!#Z>0!#c/$!ux'!t\3!%o4-SfN!sO&!uH$NO2S7q!v'0P!t@&rO2S7s!sp0!#Wx$k!#Yu/k!#Yu$7tO1S7u!#X62k!#X6%!v}$Q7r!#X+3kQ2]Q1qeS7v!#Rk$7sQ1@Q7r!sZ'!#X$'!tc$weQ7wQ2VfG!tV%!t@+H!t@0H!sd'1L!s2&S7x!tJ1HQ1kQ!tC'!vu&x!#=T%x!tK1I!sh&yeQ7yQ2V!#X7%!w5'!#N|/K!sR&z!#?=/7z!#?=,!s3&S7{!#\n0!s>$Q!#\\07{!ta&{!sg'!#Ns'L!tP,S7|eQ7|!#5$%LQ2cQ6OQ1rf3!#MJ%B!#MJ-!#MG2!xr$}!#[3'CQ1}O1Q7q!{N0OO2S7~O2S8!ym+!#6%W!%t`E>!#5g&81!%{7+!suW!#N=$!&+X'82!su,!&,dWQ2ig017YS83!s7$>Q2kO3S84!#@''!sf?84!uT0O7O8!#81B!yj$@f0!yj%85!wX%f1O2S86!#df,TQ1kf2O2S87!yE%87!{$&!}u/!#8O$f0!x@&PO2S88fHfI!#8I&i2f7__sat7!#>'$fi2g!s7%6!#8e$g!s+$Ai2h!s=&!t|%hi2i!s7&!u;%i!sN%!tp2Q7`O2S89!tq&9!tq&!#9KYi2j!tB&!#`2$j!tH-hi2k!sC&8!s7$k!s+$!u5%fi2l!u]&!#aB$l!s+$e!}'-j!}'&j!#G\%eQ!&Pu%6HGS8:!&J_%GO2S8;Q1IQ4?Q1EfWfAO2S8<!sE&<O2S8=O3S8>O2Q19!#3&&DQ18!&IA1EfXfBO2S8?O2S8@!#;:%6XO!xB$AO!$rL$0!tT+IeQ8<Q8=O2S8B!t%2Q!tn+HO!&PE$2Q!si2!#b3$Z!sV';O2S8C!tZ'TQ18g00geS8D!sH'!uA$EQ1L!s7'!tH$!#>R$S8!u~$H!tz%IO2S8!#g'$!t6$C!%8c$!tO+!&LS+f!&?4$S8K!sO+!te%f0!tY/Q8DQ8@!tI,!uQ%=!#6J$!#h1%!s3%A!u_/!&Mc,8H!t]1!us'L!#c'&8L!wU%!sg82v!s_38L!s|$!te&!#BM%S8M!si&!sp<7i!u_6!so'6=!seC!tW/6=Q8M!sF,!#W<$<O2Q8FQ3?f<!%;_$!#A8%8GO3Q1fQ8?!&Nb-8@!}=&@!#;q'!zJ'Yf!%O0$1;!tI'[!#3;&Q6?!sA+!v1-7nQ3I!u0'1Ff1!{$&7nO!&QL-2Vf0Q7>!#C?&!t>'ZfD!yS%NO2!yH,NO3S8OeS8PQ8O!#j&,!#TB%8Q!sS+<Q8QO3S8ReS8SQ8R!#C@%!zb$TQ1oQ6b!#:i/!|s$!&CB1S8V!#C</@!#Y{38W!#C?5@O2S8X!#Y{18Y!#BE%!ys$ZQ7qQ2TQ6J!t>1[Q66Q69!#B|1Q8K!uV&\!wo'KO2Q1pQ6P!sf1]Q2V!{$&!#V;+I!#V;/!#r|'6M!#A20I!#s\5MO2S8^Q1@Q6M!s^'!#A5$!#r2%8_eQ8_Q2VQ7A!#A-4L!sK&`!#A-/8`!#A-,!s3&S8a!#A-0!s>$!#A-18aO2S8!w~$8a!#A13!to%S8c!sw&deQ8dQ2VfY!s?&e!v1,Z!v10Z!|s+L!s2&S8f!#YF,8gQ1l!s@$!#YF$8!#lP,8f!|A&f!sk&S8i!vA&[!sq&jeS8kQ8j!#Bh<C!#i4/8l!#Bk2RO2S8m!#Bk&S8nfD!#i1$8!#KK&RO!#~i/fSO2S8p!zB'S8qQ!#BxW!#AT+g00Y`S8r!#CGVg00X1S8sQ2;!#BU'tO6S8u!#@zHQ!&P$%8v!x,&1Q1>O3g00[KS8w!#@]=TO2S8xfMO!&7U$9!#=q,!&VK$A!#>Y$!#>e,A!#L5,!sj$!{j$y!#L?$8zO1S8{!#RQ^!#?y/!s+$!#?n/!s+$!#?c%i2m6heq_u!&9W$m!$08'0!z}&7>!#7,$7>!z}'!s2'O3Q1lf1Q7nf5!|Q/1L!s;$O2S8!&ED%8|!#78%Q!&U2+[f2Q7oO2S8}O2S8~Q1=Q8}f2O2S90g01Go!sG$Q8TQ8VQ8WQ8Y!#4a/1~Q1rf4!zb%91!zb&B!zb2CO2S9!&U2+93!#lr-!#D7$S94f9!&Bv1!#Ux$!#V2$!#V>5!tcAQ91Q93!{scQ82!zxG8vQ86!zV8DO2S95f=!zV0!uOBS96O4g01HP!wC$f2Q96!ucG!&B-'g00FZS97Q21g00HOS98g00I;S9!&a=%\QS9:!s1%]:S9!$7X$hQ!&s^3!s%~!s%f7!&tp$!s$~!s$92S9<Q!v^&1I<S9=!s1&e!vf$4g01JFS9>!w#%^LS9?!w#'4O1O2Q14Q!s9&>O2S9@O4S9AO3O2g00GfS9B!s`%1GS9CQ9Cg001fS9DO1O1S9EO2S9FO3O3Q!x=$!tX%Q!ta'Q!t\$Q9AO2Q!so$Q9CQ!sb$2S9G!s]5!sI+EO1S9HO2S9IQ9G!sM3!y9%iO2!s7'I!sa'!{H$J!t^>FQ!sE'!s?2G!s?&!s$,g00IdS9KO2!}l'O3!}n+!&LYE!#U}Yi!#mx+S9L!#VtAg00Z!s?8O5!s`,!t@F!#U`'8O8!#X7C!#WW9lQ2q!#g\,!#Xu\!&O>'!u9JkQ2ig00M>S9MQ1;Q3<Q2kO3!uI-!#i6G!&Oo4tQ1y!#DJ&<!&]c%!#>W%!s0$=f3Q2Zf4!$Gp$!#>O1!#6}'!s+$!&P:+94Q95f9f3f:f=O6!#70LO5O4Q1<Q8~Q90O2!#M#+3!#8,%!}v$NO2S9OQ!#M+18U!#Pf$k!#M'$4!#XT%8UO2O2S9P!#OG2ZQ9NQ9OO2S9Q!sr+f0Q!sP,g05g9Q1Ef]fGO2S9Rf!#Mc09RO2S9!$84+3Q9SO3S9TeS9UQ9T!#M]+!$3B&9V!sS+?Q9VO3S9WeS9XQ9W!#M]%@O2S9Y!#iz+AO2S9Z!#=t/BO2S9!$$d29\!#Mg/C!#Mg39]!#Mg/9!$E+1S9^Q2S!$3E&9_!tM&Q!$$Z$7Z!t;1`Q2S!#VP&9aQ73Q2TQ8^!sK1bQ2Sf9Q95O2S9cQ7;!#HH/EO2S9dO!&ld'Lf!#DE&FO2S9e!z,3S9f!&l`1OCS9gf<Q6~O2S9hQ35Q7^!#BG+>!#^?$9i!sn3jQ2S!#M4'9k!#K5&!sS$l!#lV2!#Pf%9m!#M+%!sq1n!$Gx$!t7%o!#F^+7`!&n0%!x[+!#M+%!uW$JO2S9p!$H=$9p!#E7&!s2%S9q!#M6,9r!$HJ$!s@%s!xu&9pO2!#EO/!#r$&KO2S9tO2S9uO2S9vQ1@Q9uQ9t!u0,S9wg00S<S9xf@!s@$S9y!sN$tQ1>!s~&!sv'LO2S9zQ1LfAQ9zO2S9{!ww%9{!sS$!s{,|g00ScS9}!sP+~!v%&9z!#IW$:!'07&2[fBQ8yO2S:!#K4$!sj&:2g00TIS:3!sF+4Q8z!#RR+CQ7}O2S:5!$4+$!s[%6!$,W'!sC%7eS:8Q:7Q2V!$'H&:9!#QU+T!#QU/T!#QU,!$'#%::!wE-:;Q1l!s@$!#QU$:<!w=,::!#6#$:!&s4&S:=!tZ&U!sq&>eS:?Q:>!#o&%!',<$S:@!z8%:A!#U$/!$+a$S:B!#U$/:B!#U$,!s3&S:C!tr/DQ1l!sA%!$/G$:E!ts-C!ts&C!sm&S:F!#U-+X!tA&G!s}&HeS:IQ:HQ2Vfd!sB&J!vZ,e!vZ0e!vZ-!s2%S:K!tf/LQ1l!s@$!vZ&M!te-K!te&K!vZ+N!vZ&!#UC$S:OeS:PQ:O!#U1$8lQ2cQ8o!#U1-K!#U1/:Q!#U12]O2S:R!#U1':SfL!#MM$:!$6Z%f]O!#MM0^O2S:!#]@'S:V!#MM-_!vC$f_fY!#MJ&i2n!#iO%!s7%ni2o!s7&!#KC$o!s+$!#Rg$!#QA$!&qz&!tN%XO2S:Wei2p3H1!sj%pi2q3H1!sf%qi2r3H1!#jU$ri2s3H1!#mA$si2t2H!#<A$ti2u2H!#k?$u!s+$!#SE~B!uN+n!s+$!#T_$mQ!#;7$!#:h$9YQ9\Q9]Q9^Q9_Q9`Q9aQ9bQ9cQ!#7k0Q9hQ9jQ9kQ9nQ9oQ9rQ9sQ9wQ9yQ9|Q9~Q:2Q:4Q:6Q!~3%:9Q:;Q:<Q:=Q!|i%:AQ:DQ:EQ:FQ!z{%:JQ:LQ:MQ:NQ!yY?:QQ:SQ:TQ:VQ7gQ!$'%,_!xV1!ud-!x@>@fX!y8$!v/%!'/e$q!s+$r!s+$s!s+$!'/n$!wm~!wmAO!$`_$9!$bm%9R!#n?&2O8S:XQ9N!$bm$!#l{%3TQ9SQ1LQ9SQ9NO!#lj$3g02H^!sk$!#A?%O1!$ce+^fHO2S:Y!sh&:XQ8U!sz%S:Z!s},!#Aw$:YO2S:[Q1LQ:[!#C0%O2S:\f0!&#-1:ZO!#jQ&:\!tS%0ooS:]!sI,!tQ+_fIO2S:^!tQ-XO1O2S:_!$hT$!&%t,!#o`,!td+1Ef`fJ!tX%`!tj$`!#3#%AO2S:a!u~&!#k/'f!&&d,:^O2S:b!s4'_!sl%cQ3@Q:^!s6%!uO':c!tM3:b!t<$bQ8X!t2,Q!uZ0!sQ&!'5&$6Q!t[%S:dO!#m=0Ff7!sX0:XQ9[O1S:e!sV%f!'@W-f0Q:dg06KCQ:d!#F2%:`!#F#'6Q:`O3S:geQ:g!#FQ,!$AW%:h!sP+BQ:hO3S:ieQ:i!#FN%CO2Q1oQ67!#@J&d!#Az0!#F4/F!$13?9eO2S:j!sd+125!$9S%2Sf;!sE$Q7mQ7!'&Q,=!$AL$:k!tC3!#42-g!#CH%Q6b!t8'pO2S:l!#Dz+!#A`%:m!sn22SQ!#DH%!s`'mO2S:n!$X$0I!#Dj5!$W}$9t!$1S-!#Ba$3S:o!#Dg'!$X5&9zQ2[!#B:&:pO2Q9!$-M0!sB&!w+'!s1$!#DP,!#B0&q!#<g%q!s6$!ta'Q9x!sH&Q1@Q!#ei$!#D8&7}Q:5!uV%:5!#C|/Q9}!#BU%!u6&7}!u6&r!#Cq+DQ7~O2S:s!#Cq,Q:3!s>&!s_'~!sD$!#AC+EQ88O2S:tfE!s[+!#>^$!s@'ueQ:uQ2V!#BK%!#@4+V!#@4/V!#@4&:@!vM1V!#qJ4:!#wJ%:@!s['!tA%!#Bx&veQ:vQ2VQ!#Ag%!#CE/!#oq%:w!#CE0w!#CE-!s3%S:!$510!s>%!#qG1:!$52%:x!sg'!#C<$8f!sj&yeQ:yf!$Y[&@!#AB0zQ2cfA!#@|%{!#Ak-G!sO1|!#Ak2\O2S:!$3c+H!sj&~!#;`%\!yx+!#B8%000!'51$!#VQ,!s%797Q21Q98!#]I0G!#^M,!s%%HO1S;0O1S;1O1S;2O2S;!#^$'g00]cS;4!sY$?!#`|%m!$KA&;5!st,;2O1S;6O2S;7!#^f';3!#^>'Q9KO2S;8!tf4!sg+6O1S;9O2S;:!sB'!#_>$S;;!sf+<!sf&!so+!s8+!sx+!t|%!tj/9CQ;9O1S;=O1S;>O2S;?O!ti%!s}&@!st'@!#_|+!s$,!#`-+!t/$!s+/!$Jn%f4!'->%!u6$AO4f2Q!'-U-8O2S;Bf5!'-U,;CO4f!sy1!sR%7O2S;Df9!sR,f3!sA&!v}$EO4O4S;F!$HCZ!#`GEj!xX%WLS;GQ;G!'QH%O2S;H!#_''!'=X8;O6S;IO7S;J!#`BC!#nX9!#w=U6RQ!#w8-O6S;K!#`uI!'1t&;GQ1!'T%';L!ud%MQ8sg00ZDS;N!yb$M!t<&!'2S+3!v>,S;O!#BV%;PQ;H!#ab,S;Q!#d-Z!wtE;M!#fW&;R!sVA;M!'4_+;GQ15!u\%S!$<_'S;T!w|Z!w'F!vF'2S;U!wu0S;V!wsI3<!s^$!$@>&!#g{E!s=9!t>K!xT&5O2S;W!yx18!vFx;Q2<Q;U!v6+X!$Bnd!#in+S;Y!}l;<O6S;Z!uM^!}k:;VO6!#k5K8sQ!|t/;UQ;WO3Q3<!|W-!w<[l!#mWci!w^/[!uKJ!s^%W!s^+\!#opG!|YFOO2S;]!vQ$!#78&S;^!#3jZ!y'9=O6S;_!}HD!zp/!#q_E!#rE;81O7S;`!sgC!{zh!$Ke%k!ys$S;a!#:s'!#6<?a!$Ke5!s$7!#rtFi2v4__x!#Ov$vi2w4__x4!s4$wi2x4__x!&S}$xi2y4__x!'?r$yi2z4__x!%M_$zi2{4__x!t$%{i2|4__x9!s4$|!s+$>!s+$?i2}4__p!t<%}!#DmG1<Q2y!#@]$bQ6BQ!$3a&S;c!#Im%!'OS'jf:O2S;df7!#bk,;eQ1<Q7;Q1@f9!'`t%;f!sa&5!#K|$;g!s6'f4!#Hm+!#Ra%!sH%h!s6&8!s6&!$pl%!#G9$!$^F$!#I7%!#An$jf@!#MC';i!u++!sl&7!u%%f9f:O2!tc$!tD';jQ6:Q3!$zw%!s[0<f=O3S;kQ1<fDQ1@f:f;!#K#$<Q6:!s7$!$DP'!td$=O2S;l!#Jx+3T!sj$2S;m!sJ%;m!$Q38!s+_!#xa0v!s+$w!s+$!'\s$!'kI$z!s+${!s+$|!#y3$!s+$?!s+$}f!#Tw,SQ:UO2S;n!u&&n!s6$!uY$LQ1Lf!'ft$S;!%%f$S;!$_f%2[Q!s9&!s-$AQ;pf^Q2[!sv&Q:UQ;nfSf8f9f;f>f?fAfBfDfKfQfTfWO!'X4$9i2~!%2>$!|J%~i30!s6%!|`$3!#ej$!#aL$!#{#$!#zm$!$SX/f!tv$L!#M~%W!#Z}$S;!#T?%;q!$Se/!#acj!$fD@Ep!u4,~!s+$!#a]&!&_m,Ff6!#\92:aO1!u6%Q:dO!&bR%g05Tj!sG$eO2S;r!sc$!zq$0!#|x%9!ug$s!#\e&S;t!$O\+:e!$9L$;uQ;t!#^1&LQ2YQ:e!~5$!$s3&!sK$vO2S;w!s3&xQ!so+;w!s2$!$Kv0afK!w1%yO!$~F+;yO3S;zeS;{Q;z!#]l+!$IF&;|!sS+CQ;|O3S;}eS;~Q;}!#]o%DO2S<0Q1oQ7!#]r'e!|S1S<1!#]u/G!#}'3<2!sG&7!|J/5S<3Q2S!#sN&<4!#3Z%UO!$~W,:B!t;35Q2S!$~k&<!%Fj&K!sZ/8c!sZ37!$h=2!#yb%<8Q7E!#]j&tO!#]u'{!sg39Q9g!#^]&<:Q3>!sP'z!s[+:1!s[3;Q2S!#^U&S<<Q6J!#^o0w!#^o5S<=Q2V!#]_&<>Q8{!wg+!$BR%}Q2[!#xW&<?O2Q:5!#8R,<@Q1l!sE+A!wz&!#]U$!#^h,!#]G%<!$AJ%<B!s6$!tZ'S<CQ9x!sK+DQ1@!#]T%!#^n&88Q:!vO&:t!#{l0<EQ9}!#]X&<F!|p&88!#^;-2[f!'KC%fQO2S<GO2!#{k-<HQ:3fFQ<GO2S<I!s[&<G!#:/$<J!#]#+GQ8mO2fG!sa,K!#]f%!s@%S<LeS<MQ<LQ2V!#]z&<N!#_/+X!#_//X!#_/'G!vr/OQ1l!sB$!#x3$<P!#]Y,!tq$QQ1@Q:G!#x6&<R!tS&!#^n%<SeS<TQ<SQ2V!#]s'<U!#_A/!$Nl%<V!#_A/<V!#_A,!s3&S<!%&K-<XQ1l!sA%!#{`$<!%&L,<W!xN&W!sm&S<Z!#{`+!'p}$S<[!s}&\eS<]Q<\Q2Vfh!sB&^!vI,i!vI0i!vI'1L!s2&S<_!tf/`Q1l!s@$!vS&a!te-_!te&_!vP+b!vP&!$cd$S<ceS<dQ<c!#a3'D!#`b/<eQ2cfE!#`G$<f!#uE-!#`z1a!zY&!s\$gQ!#{]'aO!#{]0bO2S<h!{+,i!zf$!$Hs=!#F6?NQ1;g02n<!sl$kO2!#Mx%7cQ2>O3O3S<jQ8sQ!$km,!$Q>C!|H%YQ:Xf0O1Q;vO2!$k+%!+/R%!$IY/cO2S<kO!#|E$!#x+:!#vM$!#vY$A!t0/Q:}!t1&S<l!#:x%:}O2O3!#xH~!#xHcQ;xQ2MQ;wQ1kQ!#;;$!#:l$<0Q<1Q<2Q<3Q<4Q<5Q<6Q!#8f1<8Q<9Q<:Q<;Q<<Q<=Q<>Q<@Q<AQ<CQ<DQ<EQ<FQ<HQ<IQ<KQ!#3]$<NQ<OQ<PQ<RQ!~B%<UQ<XQ<YQ<ZQ!|^%<^Q<`Q<aQ<bQ!{<-!{'$Q!z|1!za%!z<E!#Uj9!$tKC!$svfQ<j!#N|G<j!$scW85Q!$sO-!{X%2!zM+!#IG%<m!$sT><kf[f\O!$$j@!{d2!#4L'l!t0&l!#F+/!$${~!$${^3O6Q;ug01:IQ:e!#Dr,!{g~!{g~!{g+!%8UB!$aBW>!#i'1!%8k;7t!#R#'!%8t/!y\C7u!$/A~!$/AeO6Q;rg05V1Q:eO1O6Q:fg05WW!#LD&!$'A+f!#LA&[!$'%9:XQ9!%{q$2S<n!#:C,ZQ95Q2[!$FV%O2S<oQ1Ff9f!+Bt43Tf8Q1Lf8Q9!$v2%!sl'<o!$'D+!#L]2bfL!s~%p!#L0'8Q<pO3S<qeQ<q!#LZ,L!#@l%r!sP+DQ<rO3S<seQ<s!#LW%EO!%5i,FO2S<t!#>]%6~!#3j0!#L[/H!$'R97!$I\+!%5M$!#}:%!t/&V!#Kv$<Q!t#02S!$np%!sL&L!sL%:n!sL3!$'P+:lQ9v!tl1!$'{0!$%g%9Z!#53%!$%5$!#5>$!%in3SQ1L!$LK&<u!#VP$!sR&uO!%7C07W!#L+5Q2V!$%b&2WQ:r!$'g'D!#L'&~Q:sO2Q<B!$$60!$%^%80!#H#,t!#7+$:tQ88O!$'K/!#Jz$!#KM%!#K[,<GQ1L!#JU'v!u3%<v!$'U3!sH%Q!#Jf'2[!#JL%!$'D1!s;'!#L/$m!$'D1HQ8pO2fHO!$'A0!s=%S<weQ<wQ2V!#Jr%!#Gm+Y!#Gm/Y!#K8'w!v11Y!$'A5!%\G%:!%\G&!tA&!$s:%<xeQ<xQ2V!#JG&!#J~+<[!#Jt0[!#Jt-!#Iu&y!$'70!s>$!$'71<!$/c%<y!sg'!#Jk']!zx&!sq$zeQ<zQ2V!#J8%!us,j!us0j!#Jb,!#Io&!$1g1j!u}5<!%95%<{!u}1k!sh&|eQ<|!$@]<!#J>'!#Id%12<!#J4+!+GF&>Q<!$5d+-!s%0!xm$!$++E!$%J1;!$>q$!$%7+<}!sX&!s/8!$%I1!$%E7!$$/$4O2f2Q;E!$$i4!$%^%5Q;BO4f3!s=&;Df8!$$v+O4O4!$$dZ!#o&8:O6!#p^GLO2S<~!#{d/!#~B$!#o?c!#F?D!t@,O!t@-Q;I!tCF!#G~9t!#tNH!#zs$!#qt+8S=0!tA~Q!#}Y+!#|6+S=1!tA[u!u\JU!#yQ2!#rW&=2Q;W!#yT'S=3O8S=4!t]Z!#xXF]!t9+!$j#+!$v=$!ysX;Z!xND!%B~/=6!yiE=3!t[[[Q;_!t-E!#OZ-!t-P=5!~C;>O6!$lPa<~!$,//!ynI=2Q8s!#yA%!$$;%!{<+!#xg\!s+$v!s+$w!s+$!+8d$y!s+$!+dp${!s+$!#x%%!s+$}i314__p4pB0131i324__p5!s4$2!#9%J1<f8Q1@f4!%k_$Q1<Q6W!%TM$CQ1;f2!#?Z,!&{w$!#;`&!s8$3!#d?$=7Q;g!s?04!s?&8!#w4:5f6!#w416!+\%%f6!#Aa'1<f@!#yB$!tl&!si$!#yz%f7f8O2f:O2O3S=9!#w@$!$L7$!sm$9O2S=:Q1<Q7EfF!sd+?f;!#g++Z!#wK$Q3Tf>!&gP$!#D|-!s+b!#wDT!#w>/pB1131!s+$2!$]r$d!#G7%@fY!$pN%!#G3%fY!#_Z%dO2S=;O2S=!&4i&L!#dw&==!#IP,Q1Lfs!s>&>O2Q!sC$fdQ=>Q=<fY!#DF$=;O2Q=;f8f>fAfBfEf1fWfXfZf]f^f_OI!{/$!$YnI!w6&Q:RQ2[fRQ:R!x@$3TfRQ1L!s7+!#`m~!#`mf1Ff8Q<nO2f1O6Q;sf0!$v6%Di332H!sw$33!s+5Q1LQ9!%Ye$Q2M!s1%!$_s;2S!&;/&=?Q<t!#s_,L!#qc1=@!#s_2:Q9dO2Q6:Q:j!xZ,!$q4$!#MB19g!$T=62[!$T=&=A!#N]4!%@3&7B!#NK/!%>r%!#NK4!sq%!$q$,!~w%!#NV'>!#NV&`Q9i!#HV$!$q^%=!#N`1!#Q%%7!#l4,9!#}l%9q!$qV%!uO'x!#v^%!sC$p!#N`-9tQ9u!{l%9u!#NV3!$U@%:o!t|&:p!#NO1!#R'%!$p3':qfB!#N=1!#v8%=CeQ=C!%j>4!$m{%!#yj%=D!#M>1:@!#M>/!$nC%!v7$!s3'S=E!#M>0!s>$!#M>1=E!ut%=E!#M>0!$nZ&=FeQ=F!#oB'A!%]`/2cfB!%]E$!#K|'!$Q83YO2S=G!#L-+!$Q1&YO!#o<0ZO2S=H!#L83!#:/<!#L599AQ!$N>0!sM:>!s2$5Q14Q9@O4!s[B!#M0%=O2!#MJ90O2S=IO3S=JQ;;!$QJ'!$S/;!$Q~-7!%1W'!t}<!$Rk/>O1O2S=KO3S=L!sM&=J!sk/S=M!sn3=K!s/'I!sP1N!sP&!sY+=N!$Q]6!#OB/!$P-D!$N`D!$K|D!$JND!#KXD!#J_\!#n=C;\Q!$FUH!#JT[!$D9-!s_:!$ER+;YO!$D-E!$CN[;_Q!#J@~!ub$!#NgA!#qY0!t6C!#sFg=2!#sFG=2!$CDI!#I]q|!#Ic4!#68G;bQ;eQ;fQ=7!#H=&f6!#8y'=8Q;h!#9,&@Q!+l6$Q1<Q7;!$A7-h!#I%+=9!s/&7;Q6WQ6:!#=u/!$@l,<!'tA$!tC&<!#Ho%:f;O2f=O2!#:8$2uQ1@!%xz%!#Ht'<O!$26,2Zf=f>O2S=O!#:]%O!$A't!s+%!$A1sP!#;7%[O2S=PO2S=Q!u:&QQ=!&4/%!$A;$!$,J$S=R!#<y%S!#>B$2[Q!s9&!s-$AQ=Sf[Q=QfPQ2[fP!sk%=P!$A;5NfOfQfT!#H_/~p!$A%2!&#d1!w:,Q8xQ2[fIQ8xO2O2S=T!u/&T!$@{~!$@{S!,&:%9O!#Gl+O!#Gl>=?Q!#GE19g!#GE62[!#GE82SQ!&S7%Q6_Q1pQ8b!sF1V!s^&!#F\+6~!#F\0=!#F\&4Q=AO2Q:k!#FR0!#GD%75!#C?,!$:o%=BQ7`!#FR0!#G$%1@!%9n%!#FR'p!#G0%=Q9q!#FR3!#G0&!to$!#G3$!#R]&:m!#F]1!#F~29{fA!#F]1!$u2%=UeQ=U!&E,4Q2VQ::!#FS1=D!#FS/=D!#FS,!s3&S=V!#FS0!s>$!#FS2V!v:&V!#FS1!#G?&WeQ=W!#FS$:zQ2cQ!$pd0F!%}F>XO!$6e'fG!#F|$:!&TR&!#Fg%00!#F<T9I!s/'G!#B~0X!#Bu&X!#D{8!$om%!#Cd&L!#E@0<Q!$p~+!#Dz+;:!#Fk%S=YO3!#F+A;?!t/B?O3Q!sn1!#m&F!#lR%Ef3Q!$o:%!$ns5;Df4!$ni,!$nu,!#l{\!$2TE~!#k-e!$m;J;S!#hP+;PQ<~!$bpN!$lF\S!#@gG;S!#o]+16!#oXNg!thU!$bR$!$l$+=Z!v`JMQ8s!$hY+!$fG[!t>-8t!$kK~!#lY,[!#E{B!#l5CM!sx0!$k,t=Z!$k,J!#qu$!$k,/]Q2kO3Q;M!$k,d!%[_,=5!sl\;\!sl,[!$jMa!#ux$!#33+!}cZl!yIBk!$pw/!t6\;Y!x+D!#Mw9;`!#L;~!#L;9!$gjF!#\8$3O2S=\f9O2Q!$ge'8Q2YQ;df!$V/,!#nq$Q1@f8!,H[$!#Lh&!#nx-;!#nx,;i!#nk+=:!#mz'=f:!#Ao,!s]%:!sj%!#o%18!#LM%;f7O2f>!tY/t!$g4'Q6:Q;l!s^0;f<!#@\$6:Q1=!$g8-35Q!,/p$k!#HO$]Q=]!#?V%!s+g!#LZa!#LT-OQ=HO2S=^!#L?-^!#L?%!%MR$S=`!#L?+!s9%Q=^!s1$AQ=HQ=`fZfOQ2[!ss&!#L?12f1fJfLfPO!#J_$9!#J/,E!s+$!$f@?2[!$4o&=!$S#%=a!#L5~!#L5E!#L//C!{J$LQ!%bv$1LQ!%c|+Q6D!y#%A!s,+Q1Ff3!&1m%!%Hh%3ei342Hq!t/$4i353Hm!t~$35i363Hdm!s3$6Q8Df0Q6?O2g01<W!s2$Q!&1m$!&1F$!%uP-8ZQ!&/a78\Q8]Q2V!$?k&!&`0,M!#IJ/!&z?%O2Q6N!#I?0!s@$!#I?'!&z=$6N!#I70!#M~%S=beQ=bQ2V!$dN%!$6u+L!$6u/L!vB'8`!#Mg0L!$6k-9lQ1@Q8`!$6c0!&-d%=ceQ=cQ8eQ8gQ8hQ8iQ!&,:>8lQ8nQ8oQ8q!#4q2!$I]2!#G3/:!$4d'!$5B$3O2f3!#Fl-!,>t-!#FxZ!,LI;5!$%[G!#<@9R!s_C7e!sH,lO!%p}\;\!u6;6!u61l!#:<W!#9p:<Q2Qf3O2Q=\Q1pQ=\!#64-Q1<Q=\f6!sE$!#6SK!#6/,@fT!|@%!#5|$!%_c&=!#}Z%:GfTQ=df>f@fNO!%Zt$!&0'H!#vr'!$F^%!&[F`!&/sM!s+$mO3O6i372!&/y$3!wA%!,P4%Q8Kf3O6!&@~/8IQ3?Q8H!s3%CQ3?fG!+Ux-!&D|$!+e+%?Q8J!&A\+!sI&8:Q8;Q8!+$y$1FQ8EQ7!vi$eO3eQ8>g06Lo!&HH&O6g041YQ18Q5A!s^$>O4g06NO!s3&!+Vx5W!'=H+G!'=H'!'I-&O3!'F/%!t=$O5i384Hp64!ut$8i392Hp!s2$9i3:3H!&w_$3!#8Y$]!v5%!z>$]Q!'<1$62g00b0O3Q3DfSfRfQ!'FG-B!tN+!+WZ+O3S=fQ!'uc%M!'R,%]!'C6%1020100!+=-$!tA+0i3;2!tY&!$QC$!'fL%2AQ1:Q5wQ!'EN&5yQ1Kf0!'?r@NQ5yO!'fV+0!%?W$O3e!tY$!+ZB-OfNfM!s}%!+ZB%I!u#&!+ZB4!us'=fQ4b!uO+!+Y~D!s^/d!s^CP!s^9f!s^Zh!s^B!+YN1UfTfSfR!xN,D!xN+!+Y[+O3S=gQ4kfO!t%&!+YKO!t1'=gQ4m!si+!sc%X!s+$!+Y9~!+Y9>R!'s5E!'P:9!'s='!'Y}%!'Oz+!'OgE!'sG'3O2Q!'OVG3DfMfLfK!'Ta9!'sQ'O3fHfG!'sSYS!'J683`!u]+!&Vx-S!'Rq,=hO!'K^,TQ3BfR!'Rq+=i!v0,T!z$93c!v+&!sI$!'Rj'=j!v:IQfPfO!'YK9Q4q!v6$LfK!v6'i3<3si!|$$3<i3=3si!|;$3=!|;2!vT^4r!#7>+!v<,!v%F4s!v%&!usit!us3!ul%!ue9P!ue]u!ue[v!uepw!ue~!ue/x!ue[y!uepz!ueN!+Z\IU!t9,E!t9+?Q4{!~d8U!~d/k!~d/VQ3BfT!~d-l!v;,V!t2,F!t2+@Q4~!~d,V!~d-m!vII!#@:?5!#5t$N!#;e'Zi3>2si!vI$!#HO$!#:nF!vWU52!yA,!v?,!v+F53!yA'!uvh4!uv3!uj-!+Zn~!+ZnC!vr?!'o]2CO!'o]OD!#<P$!'q[_E!'q[\G!t|QH!t|fI!t|]J!t|QK!t|e!+bU$3!'n/%!u,-!z7$!+`qI!}s&Li3?3o!,{+$3?!#=XO!'mw1!+pd'!+5C,!+50=!+p^%!+4zHD!u}%!+Bl1Q4tO3fDfC!#4I+@3m!-AR$3@i3A3m!-AS$3A!sF$!#:aP!uU3u!uUQv!uUfw!uU1!uN%!uGlx!uGQy!uGfz!uGL!#<dI!|l3!+/l'!+:K+!+:8=!+o_%!+:#G3DfK!}E%!sj,:O1Q51O3fFfE!zB,B2mb!uJ$B!s8$!#;ea!uX2!+oG'!uXI!+o?&!uX`4!uX1!uL-!#;G~!#;GC!s+$Y!#QBE!+Sw&!#Q3$!+SwJ!#P|$!+SwN!,'U,!si+1!+Rd$!,'U_!ss&`f!+0:&!+{8;!sP&cf!+05$!+{,R!se%4q!+]0$!,&i,3C3m!+p~$3Ci3D3ma!#6V$!#^@$!#O_P!uF'4r!uFK4s!uFat!uF3!u?%!u89P!u8Nu!u8Lv!u8aw!u8{x!u8Ly!u8az!u8N!,%fK!t&&{f>!u;'!+~4:!sP&~f?!#5f$!+~#Q!se%51!+eq$!+}r+i3E2ma!u;$E!s8$!#8;a!uI'52!uIK53!uIa4!uI3!u=-!#LM~!#LM_!+p{%4[S=n!+p{I=n!+p{P!,Ut,!sd%!,YeQ!to$5GS=o!toKo!to`o!toX63S=p!toKp!to`p!toX8MS=q!toKq!to`q!toX99S=r!toKr!to`r!toX;RS=s!toKs!to`s!toX<>S=t!toKt!to`t!to5n0112Y0108!#S5AB!s+$Ei3F2mo!s2$F!#<aO@Q4x!uV%!,34;yO!,5-Uz!,5--!s+$!,5$8!#<CIBQ4!,ro%!,3f;~O!,3[I3Df@!wF%Q51f;f:!tu0<!s+$!#;waBQ52!t}A53!t}W4!t}4!#;Y~!#;YE2!|[$!uV$1Ef5g06Om!tN%!{t$!ug+5f2!#g/$5f!#}b&i3G3Hkn!zr$G!u0$!#y~$<i3H2!s>&Hi3I4base!s4$Ii3J1E!s1$Ji3K4segs!s4$Ko").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#&M^p%1p%2p%3p%4p%5p%6p%7p%8p'2g00;fS10g01aQO1g01bPg01B<S11g00_nS12g004DS13Q!s%1g004iS14O1O1S15O1S16O1!s4%7O1S18O1S19g01d4S1:Q11Q12Q!sJ'pB1000Q!tH$dVO1g02D7S1;g01f^S1<Q1<g01hCf6f5f4f3O4g06QRS1=f2O1Q1:g000OS1>O1g009=S1?Q1:Q1>O1f0O2S1@g00DYS1A!s='Q1=f3!sD$3!s9%Q!sB15!sB'AQ!u+$m8S1Bf:!sR'<f1g05HNS1Cf8f7f6O3S1DQ1;Q1<f7Q1Cf7f6f5O3S1EQ!s%0<Q1<f5!sn+g06S7S1Ff0O1g06T^S1Gf:g03DXS1Hf8g02alS1If0O1O4S1JQ1Di201xi211kn10112000021012100Q1DQ1Cf:f9f8O3S1KQ!s%,Cf;f:f9O3S1LQ1Li221bi231mi241ni253op0i262a0i272b0i282sxi292loi2:1ei2;1in011220008101231012430125126127!s1D4012812912412:!s4&112;124!vA7Q!v<%Q!v7&dES1Mf8Q1Ig00i`S1Ng003IS1Og003fS1P!zP$!zH&Qf0O2Q1P!s7%2O1S1RO4S1SQ1D!v\:!vQ/LQ1L!uf~4i2<2op!t0$<00080!s#11i2=1z!tv2=01O2g041YS1TQ18f7Q1Bf:f6O2S1U!s2%5O2S1VO4O3i2>2HapB112>f1!{O56!~F$l6Q1>!|9%WO3g06VCS1Xf;!{C&4pB012>!s+$0!wS%!sk04!}-$L\S1Y!s:$O3!{q$AQ19!t^$!|#&0Q1Cf0!|#'ZQ!s%0!xd;JQ1Cf1!|r'[!w{7[Q1Cf3!{Y'\Q!s%,Cf4!{Y']Q1]!zy~4!u;@SQ!u0<!t}/!tr~!tr$!z#=O2Q!yc%0Q1UQ!yQ%f6Q1Xf9g042Cf5f4O4!s6'4[!s615G!s6163!s618M!s6'<!y+0<!y+&!xb7g0499S1^f7f1O3S1_!v^7_Q1CQ1^f9f3O3S1`Q!s%,!s>$:f4O3S1aQ1a!vv~4!v\'Q1^Q!}9'!|[$b!vf$4!uU$!uR&!|D'@!|R0Ff1!#9h$S1c!#:/5F!#:K&S1d!v`,?!#:,,Q1Gf>Q1Hf<Q!#8|&!uz&;Q1If4O1O3!v`5!u/0Bf?f;O2S1e!t'&!s]%2S1f!#3P$?2HppB112?!#3P4Ff4O1Q1WO3S1gg06X2f5f!u%&hg00MaS1iQ1ig007ZS1jg00:<S1kf!t/$lg00F>S1mf1Q1PQ!#>q$nO2O2S1o!t6$>g00N<S1pf5g00j=S1qO2Q1OQ1Qf1O2O3O2S1rQ!t2$Q1jQ1kf!sd$sQ1mf2Q!ss't!ss%Q1pf6Q!si-2O2O3S1u!v{,BQ1Gf@Q1Hf>Q1If3O1O!xV1BfBf>O2S1v!sU&If7!vM%w!xd$0!tX,!s_$mf4!tU+x!tU,9!tU/5!tU%yg00bPS1zQ19g02fWS1{Q1HQ1BfEfAO2S1|!s2$Q1If6O!uu$S1}!u/$AQ19f0!tu0FfBO2S1~!s2$Q1If;!tu$20O4O3pB0122Q1z!w%$5TjS21Q18f:O2S22!xT'>f0!tp&7O2S23!s^&=S24!sa%Q1pf:!sI%!u[$S25O2Q24f0Q22g05V1S26f:O1O6g00dRS27Q18g00e<S28!t?&O2S29g05WWS2:!s:'6S2!#9A$>Q29!tS&6O2S2<O3S2=!tM&23!ty'9Q!vJ+GfCO2S2>Q!t0%8O2O3g00CYS2?!vx%8;S2@f0Q1kO2S2A!sO%g00^mS2B!#>r%S2Cg06YeS2DQ18Q!su+<O2S2EO3i2@4div0n0112@000!|p$!v@'g01E`Q2?Q2@!ts$!t7$Fg00b0S2G!u'$>!y?$A!sK%!|B$2Q2G!ty$RFS2H!wH&2f1O3O1S2I!#GU%!s@+!|u$!#='$!sj%2f1!sj&!sQ%S2JQ2I!sF,3f2!sF0g06ZK!tH%f0n2001!#8e%2!#8n%i2A1y!uG$A!#>C$!u/&2J!~n$A!s+$0!y;+8O2S2KQ1kg006KS2L!s;&Q1mQ1kQ1QO2S2M!|'&9O2S2N!sA'!sf$!z;$OO2!tl%!tr'0P4S2Pf=!|?$S2Q!sf&=O2S2R!s3%!sA&S!s4'pf?!s9$!sq1S2TQ!tb%!t7$UQ!tZ+;O2S2V!tZ0!xU$WO2S2X!sj1Y!t3'!uD$Zg00PeS2[g00QAS2\Q1Qf=f1!xv$!s\$012>S2]Q2ZQ2[!sb'!t1$!u8$^!tr-!sP$_g00QeS2`f@!uM&a!xa+Q1qQ1k!x}%b!xt&Ag00R_S2cg005NS2dQ1qg002lS2efA!u}&Q1p!s2&S2fO2!y7,gg002ES2h!sE$Q1?g013>S2ig013dO2S2j!v5'qO2eS2kO3S2l!#5:'Q2fO2S2mQ1mQ2f!t<&S2ng00ToS2og00UKS2pfB!tL&qeS2rQ2qf0Q2[Q2Zf5f0f1O2i2B1a!vL$BS2sQ2Z!vI0AO2S2t!vI$!sG$uf6Q1?Q2ig05Se!wU'O2Q2MeS2vO1S2w!xJ&!sa$x!xJ0BO2S2y!w?'S2zf9Q!s[%{!s[&!sH$|!s[0CO2S2}O2S2~!s^&30p-!{x&g00:ZS31g00;:S32O1Q10Q32O1g00VnS33!sK%JPS34!~4$O2f1g00<FS35!#Gc$4S36g00<dS37Q!#R2%JnS38g00=fS39!s;'>QS3:g00?0S3;Q3;g00?PS3<Q38Q!sL&Q3:Q!sB$Q3<g00=BS3=!sB:@0S3!u9&@[S3?!uG$kO2S3@g00KRS3Ag00L9S3B!sA$!#M{%2S3CO4g00AeS3DO7S3EQ1YQ3;O1Q!t:9Q!t5$Q!s}$A>S3FQ!sx&4O2S3GO4Q!sn%HO8S3I!ss,!uK;XXS3J!t79Eg00Y<S3K!sE7f4O6S3LO7S3M!t4'g00Y`S3N!su9!uE@Gg00X1S3OQ3@!u:&O6O8O8g00BE!s`,<O2S3Pg00Bgf0f2!z}$?g00D9S3QO2!#7L$g00E3f0f2O2Q3QO3dg00E_!wY%f1O3O4S3Ri2C4__ffpB212Ci2D8__varmap!s8$Di2E5__wit!s5$Ei2F4__x1!|k$Fi2G4__x2!s4$Gi2H4__p!sB%H!{5+Q1l!{b%f1!|4+3S!~S$sf3O2S3T!#:<&Q1kO3S3Ug00[KS3V!#6'-!#5/,F!s+$G!s+$Hf0Q1mfD!#>p$3WfD!|q&DO2S3Xf1f?O5S3Yi2I7__arith!u@$Ii2J1H!s1$Ji2K6__sat1!s6$Ki2L!s6%0!s6$Li2M2z!s]%M!#6=,!t5$?O2S3Z!#6G&3[ei2N2H2!sS$Ni2O2H!s{%Oi2P2H!sw%P!s}%!t;'Q!t;%!sZ%Q!ta%O3!s-&4S3\!#<c&GQ2FO3S3]g00ooS3^!s<'?!#@D2H!uu%_!#?M%9O2S3`O3S3a!sS$9f0Q2CQ!#?s$!sL+=O2S3bO3S3c!#?n72g00mmS3dQ11!#KN$1f1O1!#?`%11f2O1f!#^1+>Q27!#>d&7f3!#H0$S3e!x7%!sI,!#?O%7f2f0O2!sc&1f3O1!#@=$!yI'fQ3e!sB&4O1!t$$!#?a'5TFf2!tJ%!#?c:R2b!zf%Ri2S2b!zd%S!s+$4S3gQ!uM43f!yw$R!s+$S!s+$4S3hf0!vS$aQ3cQ!#H'%6IeQ3_Q3`O2S3i!#Gi&>Q27Q18f0O2S3j!s3%!w9&1BfIfEO2S3k!wB&>O2S3lO3!#<=$!#Gu+Q2e!s`&3_O2S3m!s4'bO2S3nO!#H++!t/'!#ET%geS3o!sS'kO2S3pQ1pQ29!|7&qO2O2O2S3rf!#E>'!#HU&!{?$!yJ$s!t,,3rQ2eQ3p!wk%!sW021!t4$oQ3m!t2$!tC%!v+$t!t=&uO2S3vO2S3w!sy+f0!sx%Q2OO2S3x!#J/'3y!#J/'Q3vQ25O2Q!s:+!#Jy$!tl$z!tl,1pf0!t9$f:!sm,{!#Jv+9!sl$S3|Q!s<'f9Q3{g019fS3}f9Q1nQ2QQ2TQ2UQ2YQ2]Q2_Q2aQ2gQ2lQ2nQ!#?P-sQ2uQ2wQ2!t-$31Q!#=<-Q!#=+$1O2S3~Q!#<n%!#9q9Q!#9l:!#;<@Q3AQ!#;++40!#9MBQ3FQ!#<|%nO2S41!sa+2O7S43!#;g'43O8Q3PQ3R!#8_$!#8S$!#8J$!#8B$!sk$!#QK&0O2S44Q1m!wD&S45O2S46Q1o!#7V-f0fCf>O!#58$I!#5N$!#5Z,M!sw,?O2S47Q1mf?!#RG%e!#6=$!#67,J!#6=-!#63$O3Q3|Q!x6$25!x6'L!#PW'48!#Hm'!s7&9!#Bm%25!#:2'4:!s/';!#H-%2\!sh%!#HP34<!#HP/!yq$4=!#HI/4>!#J=%<O2S4?Q2MQ2R!#D2/>O2S4@!#Jt14A!tJ/f?!tI5B!tI03ZO2S4C!tI1DQ2`!#GJ%Q!#IQ'CQ2cQ2dQ1qQ2efC!#IB,!s2%S4E!#IB+Q2h!s=$Q2kO3!#Hn+4E!#N>$4E!se'2oQ2pfD!sh&FeQ4F!|1,!#HE&2}!#H;&Q!#Gp'CO2S4G!v/&3X!wL,Hf3!#IC%:!#IC$!#I>$Q2ZQ!w%$12BS4If;Q2vO1Q4:!}78!},D!{Y-!}8:!|cHg00_K!s4$!|k%QO2S4JQ18O3S4K!#CH&7S4L!|eG46!w1$lQ1mf1!yl$!#O6/Ff0fHfC!|U'i2T!#>w$!#>i$T!{p%!|_%!|q92xQ1mfA!t$&!|gH!t%%i2U!t9%4!s6$UO3O6!#6w'Q3|!#6x$9O3eQ3zQ26f9O1O6Q3tQ!#Yz$9O2!sW+3uf9O3!#7&%:!#7h-Q!#:O'1BfJfFO2O2S4M!#Wr$5O2Q2eQ4M!|L&;O2S4NO2S4O!#:+13xQ!#8e0!}U%PQ!sP,g01D>Q3k!#@K%!|X%p!{B%3p!v>&g01GoQ4MQ4NQ2P!#U[%S4QQ47Q2SQ2m!}o1RQ2P!#<r&EO2S4S!#3q%T!|K'SO2Q49!#45&!#;n'lO2S4U!#5D%!sz1VQ48Q4;Q4<Q!#3V'?O2S4W!#Vm+@O2S4X!#4}&t!si3Y!#3V/B!#3V4Z!#4y0yO2S4[!#3V0\Q2`!#?E-fA!wa%]!uX&^!#G;,n!#G1&4_!#?~4fB!s_%`!#4:&n!xB$`!us&Q1p!s3'S4a!#VX,4bQ2h!sA%Q!#VB+nO2eS4cO3S4d!#4R,aO2S4eQ1mQ4a!t#&S4f!#4X$!t[0C!tB%!t<$geS4hQ4gQ2`fH!xX&i!#6;+I!#6;/I!#6;,!s2%S4j!t}/kQ2h!s@$Q2kO3S4!#X1,4j!#6A%j!#X-&4m!#6D%J!sq&neS4oQ4n!#W|'8!#5_-S4p!#Ww2IO2S4q!#Ww'4rQ!#Vz'I!#^o+!sQ$JO2S4s!#6l+t!#6l'=!t31uQ4If>!#Wp$4vQ4:!#O6%!#6iT!#6^=!#SY83O6S4wO7!#?{+0!#6<B!s+$HS4x!#Q+&iQ44f1O2Q1l!#6@-!#PA$S4yf0Q1m!#3t+]fY!wR%z!#3p$4zfCO!#6V$!#@=$!#6\C!|L%!sv'VfR!sv%{O2ei2V2H!#68$Vi2W2H!t#%W!s+$N!s+$!#7+G!s+$Ui2X!#72$5!s6$XQ4QQ4RQ4TQ!#3514WQ4YQ4ZQ4\Q4^Q4bQ4dQ4fQ!{N%4iQ4kQ4lQ4mQ!z+-4pQ!yU%!y0'!xw$Q!xp/!xs76!xsD!#YzBQ!#Y6+Q3HO8!x`HG!xf'|!tj-SQ3T!#Vo%!#6O1!#V;4S4}!#V>$N!#:a$N!|5&NO2f4fIO!w&%!xqJ!|u-GO2S4~O2S50!#<U$V!s+$!xaZ!s+$XO4!#3I&OO2g03lf!z-,KfG!z-$51Q2WQ25O3Q2X!{H0LfH!sH%2Q2dQ2^!#;'%!sJ$e!sM,MfI!sM%3Q4@O2S54!#GI,!s+%!#QO+52Q2^O2S55!#<`'f0Q54!#=#+?Q1>Q55!#8%$55!#O1%}!s1%g03CXS56!uM&!sM%m!sM'g00OCS57!t4,8!sO'!u-$!v%%!tr$!#<B&!u?/NfJ!u?%:Q3Z!#<H35;Q2P!#gm&5<Q2|Q!#l_-!#FN%5=O2S5>!s`1?!#=~,8Q18f?!t6%@!#9@$5A!tt'@!#>,1!#;u%!tX3B!#=z5BO2S5CQ2MQ4H!sN'D!#=_/E!#=_35E!#m+5EO2S5F!#Dt/>S5G!#=f+1BfSfO!u8%HQ3XO2S5I!#=e+3X!#=e%!#=b/1BfTfP!s[%J!#;`%5F!y$$JQ5F!#;a%!s3'S5K!#;b,5LQ2h!sA,!|E'!s4%N!#;n+!#AV'1BfUfQ!t;%O!uM&!sS$PO2S5Q!yJ&QQ5P!vz,S5Rg00S<S5SQ5O!sA$S5!~s$5PQ1kO2!t6$mQ4~!w_${Q!}b%U!yn%5U!sJ$!ss,Vg00ScS5W!sQ,X!v/&4~!v?$!v='!z?-WfS!u'%Y!u'&HO2S5ZO!#ck$!t%'[g00TIS5\Q5YQ5ZO2S5]!ss&5!#b4$S5^!#GH+!t++XfT!t+%_Q4qO2Q5_!sz,`!#@z%!sB&S5aeS5bQ5a!#CM2!|0$!zu&cQ!#C77K!t4%d!#C7/5d!#C7,!s3&S5e!xT/f!xT$!sW$4cO3S5g!xI,5e!w{&e!#B}&5h!#B}5L!sA%i!t,&jeS5kQ5jQ2`fQ!}V&l!#C$+R!#C$/R!#C$,!s2%S5m!tn/nQ2h!s@$!#C$$5o!tm-m!tm&m!#C$&5p!#C$%S!sq&qeS5rQ5!#s~+>!#As/5!#sy3R!ye&!sD$tf?!#B6$5u!#C+%R!#C+1SO2S5v!z?,w!#C+'C!t71xQ4IfD!st&y!#Rl\0!#BJM!{]$4!#B71!#`Z$!z]+ffb!vX%z!uH&WO2S5{O2fKO!#[L-!#B5I!t$-_f[!xG%!s}$!~7$|O2O2ei2Y3H1!#k3$Yi2Z3H1!#k4$Zi2[2H9!s2$[i2\2H8!s2$\i2]2H7!s2$]i2^2H6!s2$^i2_2H!#>8$_!s+$!#=S@!#=MAi2`!#C6$!t+%`f0Q58Q5;Q5<Q5?Q5AQ!#8Q15CQ5DQ5EQ5GQ5IQ5LQ5MQ5RQ5TQ5VQ5XQ5[Q5]Q5`Q!~3%5cQ5fQ5gQ5hQ!|0%5lQ5nQ5oQ5pQ!zf-5sQ5tQ5uQ!yf'!yU$Q!yN$p-!#yv+!yZ83!s<$!s+%!#yZ$f2!#co%3O2O4f1!s>'O4!#D;e!#dD\!#yO%g00WLS5}!$HT%O2!#Z'%!#K;:5O6!#K8,!teRE!s|;6!s|1HO8!#FXJi2a4__x!#B$$!$$Z$Hi2b4__p!~\%b!wy4S!#du+3O2S5~!$8B$iQ5~f6!#3h&f3!#G:3!#G@6!$H|$H!s+$b!#GI$WQ1n!#5p%!#M<%5zfWQ5{f4fLfRO!|d%!#GRN5|!#\t&Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$!}Bf!s+$`!#BC%=O2S60!#Y?+>O2S61!ti&3Z!#C-162Q57Q!#G=%!#8x&3O2Q4C!#4T5O!#<#%63!#4W%@O2S64O2S6!#Gt22P!#eW%Q4G!#E[/!#e:&!sT2!#;j/@!t4%6!wa&!sa$66!#EO$4e!s`0!#E<4CO2!ut,DO2S67Q5N!t=1!#EI,F!#EI2!#EF/5PO2S68!ye->Q2`!#Co&!#E$+5F!#@d$69!#E''5O!#Dr&PQ2e!#C7'6:O2Q5Q!#hc/!sC'!yW'P!#CQ%!tQ%U!z]&UQ4~!vX,Q5S!#C>&!#Cz&!#D0+5ZQ1p!#BZ'6;!vd%6;!#D0/Q5W!sI'Q!#Bl'2e!#B?&!#CW,Q5\!s<,!#DO$q!#DO-!#CI-YfU!x+%<Q4sO2Q6<!u_,oQ2pQ!s?&S6=eQ6=!vl$!#BJ$!#C1+5i!#Bw0i!#Bw-!#Ap%6>!va2i!#Bt&!vY,6>!v;%6>!sg'!#Bn4MO!#D\'6?eQ6?Q2`!#B;%!#Be+S!#Be/S!#Be,!#Ar%6@!#m|0S!#m|46@!t[&@!se'!#B\$T!sh&AeQ6A!#:q'!#BH'!#Ag%12BQ!#B7'SO!#B70T!xC,!#;I3fI!#mi$!s`%W!s`2X!}A-!#6w1!s%-g00FZS6BQ32g00HOS6Cg00I;S6D!sD%]cS6E!s1$1Ie!sZ$4g01JF!sD%^LS6!#v_$!$[s&Q14Q!s9&kO2O4S6!$Bs$GfS6H!s[%1GS6IQ!s%Ig001fS6J!$dE%6K!s/%O1S6L!s,%M!s,%NO1S6OO1S6PO1S6!}<$Q!u;'\QS6R!uF&:S6S!u$&5}!s%~!s%~!s%$!$`;%6T!v0'!s$~!s$:S6UO1O2S6VQ!xJ$Q6PO2O3S6W!w@%Q!w;$Q!w6+!$iw3!s%~!s%f7!uxE!s$sS6XO1S6Y!|X$!vr&OO2S6ZO3S6[!vu'!s?%N!sJ,JO2S6\O3!s$%g00IdS6]O2S6^Q!~;$Q!s/,C!wc~!wc~!wc2!s%1!vP$!s$~!s$F2!vo%g01I<!vw$GO2S6_!wh'LO2S6`O3!#4D&!wE36X!|Y%a!s?'!s`+KO2S6b!s`5!sP/\!t#=!vlV!s%~!s%U6U!wCF!s$~!s$$!xK&!wY'MO2S6cQ6`O3S6d!w@3V!s/'c!w_$S6eO3!w{4bQ!xB%!s$,Q!}g%f!}^'f!}g4E!s+$FQ1>Q!$Y_'!ta'IQ6Q!$]k%6g!sW'!#7-'[!y9&!t4+h!t''h!~u:c!s5'gQ6Z!yt5VQ!un%e!sz-i!sq'i!#T<&!uW1O3!#TL84Q1>f4O2f2!#T@+f!sJ76O2f7!sJ-3!sD07O2f5!sD,O4!#U-E!#R}9!#Rz89O6!#U#A!#Ty$5O2S6jQ!$Na'5}Q15!#U$,!#TeE8!#VLUCQ!$M\-S6k!$P`I!tr'5}!}$$4!{Y'S6l!sx$!$<d&O8!u,Z!tXQ6TO2S6m!uC0!tI\!#YvCFQ3C!vP+n!$5yB!#ZmE6l!#ZV'!sS?6l!tJ0!uY_!$S}86kO6!w=JGQ3Og00Z!#GS%M>S6o!yh&6mO3Q6lO3!wO~!wO%A!|;-4!|;-S6p!tA+6nO8S6q!tQ}4J!x''!vXI!s[%K!v;c!#iD,!s_;E!t`O6m!v[+rO8!teE!vq\!|@/!w;WGQ3FQ!z'+4K!y~+S6s!ugI6mQ3F!wI/!udFr!sHC4L!uM`6jQ3O!~:,!srD!#3r86p!#9~::!#ez/6s!#ez$!s$9!$,jKai2c4__x!%-4$ci2d4__x5!s4$di2e4__x6!s4$ei2f4__x7!s4$f!#fh$!#f`8!s%0if7Q1mf3f!$'N$3U!#Yx%8!$W~+!s8&3!#\p,f7!#]D-!#g8$4!#_',f:O2S6tQ1m!%18$!#^A'!sd%5!sq%!$_@&!s<+2cQ2df6f9O2f;!#[#,!sz%7O2S6u!t<&7!sy+!$H`&000Q6uQ2NQ2R!#YX%!s;&t!sZ&!tc$v!s<'v!tl$Q2df;!$-D+f?!$-#461Q1iQ2VQ1m!sQ-!u%$?f=!#\a$47f!$K[$f>Q2d!sl&!#jA9!s+e!#k'6c!s+$d!s+$e!s+$f!#kC4Y!#f`-1pf]!#^J%w!#`z$!#b3'hfd!#b3$x!#]N%YO2S6yO2!#_x$Q6xQ!s4$6wfYQ6yQ6xf9f?f@fBfCf5f3fJf1fLfMfNfSfTOG!{E$I!#k$,U!#jt,M!#k-,!#k:$MQ!$3:-`f\!#`M$d!t[&Q!$HX%O2ei2g3H1!#xZ$g!s+$!#lrd!#lfAi2h!#w0$!#xB$!$eg$PO2O4O3O6i2i2Hu!s:$i!s+$Ji2j2Hr!s2$jQ3oQ3pf:O2g01<W!s2$Q2Pf>!wN&zQ61!#l+/@!#l+5S6{!#l/2;!wt%|!#l//|!$2X13n!$2X5Q4?Q4AQ4BQ4DQ2`Q!$Iy%!#gB,@!#gB0@!#gB-!$3t%6}!#gB1@!#gB5}!#ee%}!#gB0!#n4%S6~eQ6~Q2`!#np%!#g3+F!#g3/F!#g3,!s2%S70!#g30F!#g3470!tL%70!#g30G!sh&1eQ71!$?b'2ZQ68!#g'%!$FB'FO2Q5!vT+xQ!$CD%fH!u6$fH!$C11!#tX067!$<o_O3O6Q3qf0O6i2k3Hk'!s>$kQ3wQ26Q3vO1O6!y$/Q3v!u\%:!s3+6Q3nf2!sM+3cO2S72g06Zl!s6$_Q3b!$SX,!sL&iO2Q72O3eQ3ag06Lo!$h1&O6O!$D{$JQ2@Q2KQ1kO2S73f0O!$$1$JQ6|!u#%l2Hb!s9$l!t&$9Q1}!%1L,!%1v+:O1O2S74O4O3e!s<&GfCQ1HfA!%2>&4O2g06[[S75fFfEfD!sF1f?O8O6i2m2HmpB012mi2n2Hk!s2$n!%+F$!$k_/!s/&!tm$!#<8$?!s+$1!%Cb3F!%Mw$!%C]&S76Q1Xf>Q1^f:!%5m'!sh%i2o1o!%9Y$o01021112=00f0O!$,/$?!s+$o!sS$3!%L^$000S77Q1Xf;Q1^f7g02e2S78!%:^$!sP$4!sP%2;bS79!%>p$Q1Xf?Q1^f;g03Zg!$n;&S7:!sZ&R!s+$!$mv$<!sE'Q!se8\L!se,;!se@1;!se6^1!se,<!seU_V!se,=!se@2?Q77Q77!sh&AQ1^f=g03a;f3!sK&4S7>!sj&!$$t$!s2%9!s+$8!sM,!sr&1>!s+$!sr-b`!sr/?!wG'!s+$;!s+$1!sr3n0112:0108!x\$!%B3'<12B122!s1D!%Gw@!%Dk$;R!%DkPS!%Dk$<>S7@!%Dk%7A!%Dk57AQ1CQ7@!%Dk%7BQ!s%+!s>%!%Dk$7CQ7C!%Dk~!%Dk'7@Q1UQ!%DbA!%DL'!%D6@Mf<Q1R!%D2$7@!%D2H7@Q1eQ!%Cs$pB!%Cm,gQ1hQ!%B;%tQ!%A[6Mf>Q1IQ1!$O&&3O!%S{/O!u[1vQ!%AY+xQ1!$sd$!$|0$M!#5q,Q1NQ2<!%Tk/7DO2O3S7E!%@z47@Q1~Q!%@c/2;Q!%>_;M!%=_'!t5$K!t5-2!|~%19Q2AQ2>g06]LS7FQ!%>;%EO3!%>%8Q3\Q3]Q!$~Y8M!$~&'Q1NQ3s!t>,S7GO2S7HO3S7I!$~a'3_Q!tA%!#:A%S7J!$~W8Q3gQ!${`&7IQ7J!${`'^2!sl$HO2S7K!${`+!${V'!t-&kQ!${C71pQ3mQ!${,?GS7LQ3!$$x/!vk$O!uS/MO2O2S7N!vw$2S7O!${:3!${0-7O!tG$!${0<7LQ!$|w'!uQ%PO2S7QO2S7R!sn+f0!sm%!$z}$7S!sq'S7T!uU,7Q!$6I$!s:+!t0&!wU$U!sr/7M!sg,V!sg-G!sg&VQ3}!s4%Q!$SY'!sm%WQ1m!sN'S7X!$2\%9!$2\$!#Nb&Q4N!#N<2zQ6{!sS&;O2S7Y!$34+<O!$&<&!%>r/000S7Z!$3</>!$Q_37[!sG&59!#Mn,>S7\Q2`!%>W&7]!#E]+B!#E]/B!#E],!$To%7^!$IQ,7_Q2h!s@$!$IQ$7`!#Ec,^O2S7a!v-$^!sn&S7b!#Ei%!$u^%7ceS7dQ7c!$tw-4[!#El$S7eQ2wQ30Q2{Q4H!$^Q~!$^Q0!#]}Cg017YQ!#\5%!$t<$!#3T'3S7f!#[Y-!$_@K!$_=3!#LA$Nf!#6Y-2!#S'?!%6_%E!#H{$EQ5Ff1f@!$_@/J!#HF,!$Ip01NQ64!t9/!#IC$!$>7FJg06_PS7gQ7GQ3s!$~V,!%'fd!$Mg,!w^?7fQ3F!#mH+!%&6EmQ1Nf0!ug,f0!$5&%Ff0Q2}!#FD%!%%x7mQ1NQ3Z!$3A,3Z!$x3Ig00N\S7h!~u$!%//[!vD4!#t%$!vII!#n;$!#h?+!vI:Q2Mf!#JQ$IS7i!u}62M!uhH!uXX!$ohswQ42!#j{KGQ3AQ!%1/'!$owI7j!$ow'f1Q45O2Q1jf1!}B$!}f4HS7kf0Q4GfCf>!#SY=1j!%0k%!%0iH5O5O4Q1iQ7WQ7XO2eO3Q7UQ26Q7GO1O6Q7P!#S4%7G!$~f,7PQ7G!$~g&Q7MQ1!$~h,7LQ!$~W-1p!$}>$O2S7l!#;m+mQ3^!#q{$hES7nf:O1Q7m!sx'S!sx,4PQ!s^,Q2h!#=L$!#;H%7YQ7ZQ7[Q7\Q7]Q7_Q7`Q7bQ!#8r0!#8f'4|Q4}Q3Y!v]-!$L|/!#;~%64O2S7o!va;!#^C/!#YF/!$@a%7SQ2O!#;N$!uE%lQ!#?_051Q2W!#@O-?!sM%!vM%7l!$kR'!s1$!#>r,lO2S7p!t2$!sK%S7qQ2P!w$,r!sP&4MO!#^1&2W!s1+1p!$kx&!#>W2sQ2P!%VF&7tQ4XQ2SQ7a!sK1uQ60Q62!#?&/@!#?&4v!$KC/64!{50>S7wQ2`Q!$lj%S7xQ3[!xY&63!#?4%64Q6!yR&63!sh$!#?'-yQ2h!s>'S7zQ7!$aW,!#f--P!$c,%7{Q2tO2S7|!we&|!s6$!te'S7}Q5SQ!sL+~Q1mQ2t!$KP-2y!t#0Q!$H>$S80!%&r$81!w$%81!$hk082Q5WQ!sL+!$hX'y!$M}$84!s7'!$QT,RfN!t&%5Q2}O2S86!$hb-87Q5\Q!sB+8!sg'}!$L71!$mF&89Q5H!sd,:!$hL&!sE';eS8<Q8;Q2`!%%d&8=!#Cd+J!#Cd/J!#Cd,!%%F%8!$L-,S8?Q2h!s@$!#Cd$8@!w^,8!$L3%8>!#Ca&8A!#Ca%K!sq&BeS8CQ8B!$f7';!$d~/8D!$Jm+!%%\%!s=$Ef<!$e:$8F!#G#%JO!$J=0K!wY/G!#c+,!xC0[fW!uS%!sZ$LO2S8HO2S8IQ8HO2Q8IfAO!%#\;!{R';!#6w&!$XkR!#3`5!s+$XQ7gQ7lQ4NQ25Q7rQ7sQ7tQ!}A+7vQ7wQ7xQ7yQ7zQ7}Q7~Q82Q83Q87Q88Q8:Q!xP%8=Q8?Q8@Q8AQ!w--8DQ8EQ8FQ8G!#GW_!$,\9L!#|EF!$-V+8J!#<b,8J!#G5X1if2Q1m!yT%!xz$f1!%#U/!#G'5!zc%IO2Q8H!xZ%!#fF$!#8s96;Q5Z!xZvhQ1Qf;Q1n!xY<2`!#Lz&8K!}_,D!}_0D!}_'5=!}U/LQ2h!sB$!}U&MQ1iQ5>Q1mQ5=!}M+N!}M&!#n/$S8OeS8PQ8OQ2`!#4y+QQ2HQ84!$[m'8!#zE%Q2}Q86!#7`$!#4T%!tP/RQ2h!#4l+SQ2~!#3$,9!#3$%9Q3!$U#,S8TQ5S!#4`+UQ1m!${A%!$[n'FQ5K!#7$$5K!#7$1VQ5W!$zp'8WQ6!#X4&6:!#6V/XQ5\!$]t'8Y!sK&!$z0$!#6V&5UQ4{!sY,Z!#6K%!$yn&8[eS8\Q8[!|g4Q!#G5%!y]1!#G5&!yUn!yJ:8KQ8LQ8MQ8NQ!x:%8QQ8RQ8SQ8TQ8UQ8VQ8WQ8XQ8YQ8ZQ!u<;jQ7k!|;'fLO2fLfG!#5j?!#re%!u^r!#F4,pQ7qO2eO3!#pm%jQ!#\`$!#E#$!#yG$4!#yG$!#D_X!#8z%3WfDf?!ub>4X!#D\IO6g03VeQ2OO1g03WC!%{;$Q7N!#ru$p3Hm!#PX$pQ7RQ26Q7Q!#tv37!%o&%:!s3+!#tv17JO2S8]g06`5Q!#tv;7KO2Q8]O3eQ7Ig06`d!#aG&!#tv,!#tk5!s3$!#te&7E!#e7,|Q!#tW5MfAQ7DO4O2Q!#tN-!s=%!#tJ$pB012!#tJ$!#t>21!#t>C!#sz&7@!#sz3!#suN!#oU%;Q7@f7Q!#sk4!#s#17@f;Q!#sYO!sX%!#sLN!sX%<!sXT!#s2Q7@f=Q!#r{Z!sc%!#rl~!#rlG!t&$301!&9q/1000!tT%>!xx/012=01!xx+>!xx%!{6&1Bf6g06bDf4!u0%!#n[+f3!sD$f2O2!s/%1!$-_$ei2q3Hkn!t8$q!vc-B!w@%i2r2!sD&ri2s4base!s4$si2t1!#@Z$ti2u4segs!s4$uo").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#-Hvp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g01bPS10g01B<S11g00_nS12g004DS13Q!s%1g004iS14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g01d4S1;Q11Q12Q!sM%O1pB1000S1<Q1<g06chS1=g06eRS1>g06fYS1?Q1=g00;fS1@g06gES1AO1g06hnS1BQ1B!sy'!tA$CO1S1Dg00DYS1EQ1;Q1D!sT$jVp,4segsg00e<S1FQ19g06kXS1Gf7O1O2O2g01l6S1HQ1Df0O2O3Q1Eg00CYS1Ig06m;f1O1g00b0S1J!sD$Q1;g01ioQ1?g000OS1KO2S1LO1S1Mg06n;S1Nf2O1Q1HQ1Lg01lXS1OQ1?Q1Kf7g003fS1PQ!vZ%QO4!tD+6nlS1Rg070TS1S!u2&f8f:f5O4g072;S1Tf7f6f4O3O3g073cS1U!sO'=f>f7!sO$5QS1Vf?f>f=f<f;O5g02[=S1Wg077FQ!xJ$WLS1X!xA$!x9&YO1S1ZQ1:O2S1[Q1[g00MaS1\!uj$>f=g0782S1]f0Q!vi$Q1Gf>O1O2g079PS1^fAf@g07;>S1_!s@$3f?g07<bS1`fAg07>[S1a!sZ%O5O3Q1\g07@@S1b!sE$AlS1cf>O1f0!sC'CQS1dfAQ!sw&2g01hCS1e!uj'!t@%E>S1f!sG$4O2O2O2i204regspB0120Q1WQ1>!s%$\!w/$7FcS1gQ1>O1g07GkS1h!sw'>!uE$HgS1iQ1>f0O2S1jO3Q1VfBfAf@f<f0O5O2i213ms'!t/$1O2f0Q1[Q!vJ+?Q!vE1@O1O2Q1^fCfBQ1_!s6$3fAQ1`fCQ1a!sF%!v1&Q1bfCQ1cf@!v#+Q1dfC!s^'2Q!uu,!su$f!s=$!up&!tR,@Q1]f1!tR,A!tR'D!sr%A!tR$BQ1`fDQ1a!sF%!tR-DQ1cfAO1f1!tR+D!s^'!tR/!su$f!s=$!tR$!w42Q!w/&Q!w&,BO2Q!vs'FfEfDf@!vs%!vl/!u:$BQ1]f3!u:,C!u:'FfEQ1_!s6$3fDQ1`fFQ1a!sF%O5O3g00bPS1k!tU$]f4!si,D!si'GfFQ1_!s6$3fEQ1`fGQ1a!sF%O5!u6'bfHQ1cfEO1f5O3S1l!v%&HQ1_fE!v%2HfGQ1f!s=$4O2S1m!v+G2!v+-JfIfHfDf0O5S1n!v/,!#62$i222m!{:%!xV%bfGQ1cfDO1f4!wk+G!uL'!th/!uc$f!s=$4!y=+lQ1m!tnDQ1]f7!v],G!v]'JfIQ1_!s6$3fHQ1`fJQ1a!sF%O5!uJ+n!xD1bfJQ1cfGO1f7!u$+KQ1_fH!u$2KfJQ1f!s=$4!t~&dfLQ1_fI!sP2LfKQ1f!s=$4!uEH;!uE,K!uE'NfMQ1_!s6$3fLQ1`fNQ1a!sF%!uE-VfNfMfLfH!zo5dfN!sh'!tl/OfNQ1ffL!tl%?!tc$MQ1NfG!#8p&Q!#8k'0Q!#8^,Q1RQ!#8T+1fOfJO4Q1TfLfKfIO3O3!ucHA!uc,Q!uc'TfSQ1_!s6$3fRQ1`fTQ1a!sF%!uc0TfSfRfN!uc1i232HspB1123i242Hd!s2$4fKQ11Q1ZO1S1o!#=8&!#>t$YO1S1p!#9^$qO1S1r!u~,J!u~4g07IoS1sf1f0O2!v2<Q1sf2f1O2fRfM!v9%OfNfLO3S1tO3Q1^fVfUQ1_fSO1O3S1uQ1<Q1`fWQ1afTO1O2S1vQ1;Q1:O1S1wg07J[S1x!w:'XfWQ1ffUO1f8O5S1y!xE-XfWg07LKS1z!sJ&O1O4S1{Q!s7%V!uc%|Q1@g01dVS1}O1g02H^S1~!u=$B!s+$RQ1Bf0f0fSi251si262ssi273scsi283scrn0112500023012612712800i291e!wZ$9S20Q1Tg07N2S21fWf7g02alS22g00dRS23!xp$!#A6$0i@S24g035dS25Q1qf6O2Q1P!wr'X!#>P&26O1S27O1S28O2S29O2O2O1g00R_S2:Q1GfWO1Q1QO2S2;O4g00:ZS2<Q1AO1fRO3Q1T!yX$QO3S2=f4O6!x1$BfR!s9%>Q!v%&@!sY$!v-'!s4%f0f1Q!ss&!ux:!us'?Q1TQ21fXf8Q22Q!ud-Q24Q!uZ%7O2Q!u=%@!u=%Q!u8%X!u8+AO4!t>'fS!u3%UfTfRO3S2Bf5!u3&!ty&!sO'TO3S2C!u>'=!u9'=f0f2g07OUS2D!t8&Z!t8+EQ1I!y-%f^S2FO1g07Q?S2GQ1Zf:g07QlS2HQ1Zg00:<S2Ig00ToS2Jg07ROQ1ZQ2IO2dO3S2KO3S2LQ1cfZ!sm$S2S2M!s5,TWS2Nf:O1!v6<9!v6+O!v6%S2PO3n010!s#$20001Q1_!u4%f!s}&V:S2Q!s9%afZO1O6!wh91!wh%!we&Yf9!tU<8!tU+R!we0Y!vS+SO4S2T!w?/Q1TfVfUfSO3S2Uf6!wh&=Q2TfV!#35%=Q21fZf:Q2PQ2EO4fWO3g00ooS2V!sD&[f;!te<:!te+W!te0[!te+XO4!xf$!y15XO3S2Y!{X&XfWO3S2Z!#7YGO!#7Y+_O1O2S2[f;f`f:!#7B'S2\Q1Vfbfaf`f3!#7E0!#>j$!#>p&:3s!#E|%:S2]!tv7!tg$^Q2V!s@3!}N,!#K%'_f`f0O4S2_!uN&Y!u]%`!uNHP!uN,`!uN%af<faf;!uN-bQ1VfcfbfaQ21f`f@!wb<?!wb+c!wb0`!wb+dO4!v97i2;3HscpB112;!sA$7!uY-^f_!uw'O4S2eQ2Zg03hNS2f!uX,!wE-Q21f_f?!tu<>!tu+g!tu0_!tu+hO4S2i!tx/Q1]Q1IQ1[Q!~r%>Q!~G%jfNg07W_S2kfNf>g07Y>S2l!t;,=!t;+mO1S2nO3S2o!~'00g07Z\S2p!wR,^!wR%q!t]&rf:f_f9O5S2sg03CXS2t!xA<NQ2q!sV'O2S2uQ1iQ1>Q2s!#=H$V!z`$_Q21f^f>!vC4mO2O2S2vO1S2w!v7&^!v7+xO4S2yQ2sO5g07\;!wi'!tC,fWf>f=!~d$<O<Q2fQ1[!#NG-!vg3?Q2H!#6>$Q2JO3S2zO3S2{fOQ2kfOf?Q2lQ2gO1!#5X10Q2pQ2[!te&|!}C'!#OK0Q2i!#B>&bfaQ1_!s7$S2}O3f`Q1`fbQ1a!sK&!#M},bQ1c!s<$!#OR,bQ2}!#Ds/!sw$f!sc%!#OO%!#R9&!y=1!uF$~fNQ!xe3S30Q!x6&!v4$30Q!xX,!s7&!u@,y!y%$31Q1^!{J$1_!s:$S32O3S33f_Q1`fa!uF$!sQ&4!uI-a!uI$yO1Q3!uJ,aQ32!uJ0!s~$f!sg%!uJ$S35g010KS36Q1w!tv3O4!s5&31Q33f_O4f9Q34Q36Q1<!sV%!#\H%37!s_-O3!s]/O3f_f_!sZ'<Q37!sZ'8!sZ+O2!sX+O2f:Q33!sV$:!sV$8!sV'9!sK%O1S3:Q3:Q2rQ31g009=S3;Q1:Q39!sQ'<Q3:O2g07]]S3=!{I03>!wX$!se&O3eO8Q3;!t8$3O2!s3'f_O2S3?!s5&wQ34!sB$2t!w3&IQ1@Q2FO1Q2~Q1c!t,$!#>D$!s0$Nf>O1Q2w!#=m3!wd01_!~g&3@!wk4!s@$4S3AO2S3Bg07_?S3C!xV$f^O1fNf>Q2nQ2wfFg07`oS3DQ2mO1!uS&!~K&vO2Q2nO3e!s=%g01m8S3EfaQ2w!sA'!uM%3@Q3AfBfAO4S3FO4Q35eO4!s$%i2<1H!{c$<!s+$;fXf0fPO7!s:%fXf0O6!s2&0O1pB2!s0:i2=2fk!s2$=i2>3H!s3&>i2?2rv!s2$?i2@3mem!s3$@!s|$3!s+$4i2A3imm!s3$Ai2B2rd!s2$B!#K{&oQ!#LSCb_S3G!#LSB3G!#LS0tO3Q!#L8%v!{]$yQ1{Q1|Q1@Q1}O1!#Eb&BQ20!#BW%Wf7!#6x3:Q29!#I8%!#3V$O1Q2;!#G%,RO3Q!#I'%!#Hw3!#H@?:Q2@!#H$%!t$,!#H'2!#Gx%!#Ga:Q2DQ!#GM&!{@&!#Fc&Q!#F^'Q!#FY9:Q2O!#H?%!tO'S3H!#FS@Q!#FNi:Q2R!#F6%!us,SO4S3I!#F9/!#F-/3I!#F-43H!#F-'Q!#F%?:Q2W!#Ei%!t@,XO4Q2]Q!#C]@2_Q!#C?1!#B\E:Q2c!#CG'!t='!#BG9!#B@/2eQ2ZQ!#A{Q:Q2g!#G,'!t<'hO4S3J!#Af9jfNQ!#AT'cKS3KQ2qQ2mO2S3LO3S3M!#=p2!#@~+3NQ!#@y0!#@]'3N!#@]G:Q2m!#B0+3OO2S3PO2S3QO1S3RQ2xO4S3SQ3NO5g07dk!#@`_!#@E,3KQ2[Q2gO2S3T!#@K4!#@@:3J!#@@13JO1S3U!#@@/!sK%!#@@23J!#@@13U!#@@6!sc$!#@@7~fNQ!wS3S3V!#@30V!#@32V!u3-S!w+%W!#@3,3SO1S3XO3S3Y!#@3,!sQ'Z!#@323SO1Q3V!#@3-X!#@36!sg$!#@3%[Q!#@-/V!#@-0VQ3WQ3Y!#@-&Z!#?R%!#?z%V!#?z-!sQ&!#?z/!#?n%V!#?n+VQ3W!#?n$Y!#?n%!#?b%VO1S3\Q3\Q2r!sp$;Q3<Q3\O2Q!#?=/W!#?=/Y!#?=$!#?3,Z!#?3U3R!#?34VO3Q3BQ!#>V23LQ3RfFQ1k!u2$PQ1:!tk%f0Q3TO3i2C1b!y1$Cg01E`S3]!sO$LQ3Pg07fO!#Ag&2mO2O!#l7&3QO2Q3DQ3OO1!#6F%:Q3EfaQ3RO2Q3L!uk&FO4Q3[!#>{'!#>vf!#>p$!#>i$!#>c$!#>\4!#>U$!#>O3!#dA$XQ!#d9%3^!#AY%!#>a<h2S3_!#>aC_!#>ak;O1!#5%2!#`u%25Q3^f6!#7,%2!#>hZA!t/8X!t/+7!t/6!#>oJ!s}4Z!s}+9!s}'S3`!#?=MEO1S3a!#6O3!#>ykS!v+8Y!u,+8!v+,S3b!#?$=b!#?$5aQ3`!#?$:X!tG8[!tG+:!wM/!#?/kd!tD8`!tD+?!tD,!#?6lhO1S3c!tF6_!tF+>O2S3d!y7'eO4S3f!#?FCQ2rO3S3g!#YU3h^S3hQ2q!t'&=O2S3iO2S3j!#?P+k!#?P;k!#?P;xO1S3l!u?6^O1Q!t0%mO2S3nO2S3oO4S3pQ3kO5g07j;!#?Pj2|!{t43hQ2[Q3dO2!#?M:f!#?M2fO1S3q!#?M0f!#?M7f!#?M2q!#?M7f!#?M?!wj2S3r!#?M0rQ!wb,!s7&!u3,p!#>z$s!#?M-pO1S3tO3S3u!#?M-!sQ&v!#?M3pO1Q3r!#?M-t!#?M7p!#?M+w!#?M0!tq'!#?M%rQ3sQ3u!#?M&v!#?M0!sS%!#?M%!sQ&!#?M6rQ3j!#?M%rQ3s!#?M$u!#?M0rO1S3xQ3xQ3j!sp$!#?M$xO2!#=i&n!#=i-!#=5%eO2O!#;R$CQ!#=g$!s?&oO2Q3nQ3DQ3mO1O4Q3jg07kbS3y!{1/!#=j+jQ3s!#@P/u!#@P3v!#@PVl!{-5r!#@P82rQ3lfF!u>&2!y2'2xO2Q3>O4!#?d/lO2!~w$!#?d+w!#?d~!#?dN!#?g&27O1S3zO1S3{!#?e+L!#?e6mBS3|f2f!}:&!#?g;|f3f2f1O3fTfO!#|y$QfPfNO3S3}O3Q1^!#|;$_fUO1O3S3~!#|y%YQ1afV!|E$40!{U$!#|l'ZfYQ1ffWO1f:O5S41!|>-!sB$z!sE&O1O4S42!s7&XO1O1S43!#@{&g07mnS44!sa'\f[f0g07obS45Q1cfYO1f7O2S46f!#Dy/\g081GS47f0Q46O2O2!s<$!s2%3Q47f1Q!sh%ZO1f8O2S48O2Q2FQ3;Q2F!w=%EQ2FQ47f2!sQ&[O1f9O2S49O2!vr$2F!sK,4!sK&]O1f;O2S4:!sK&!w6%2FQ1Rf1!#?%%_f>Q3cg00N<S4;g00gGS4<Q2:g05TjS4=Q19!tR$25Q3zf<O2S4>O2g00^m!$=M,4?!s:$3I!#~@&!s=$!s3$8!w]%@!#Bj/ZO3g082oS4AQ!s%4i2D1xi2E1zi2F1ni2G2opi2H1ai2I2sxi2J2loi2K1ki2L2i0n0112D00081112E1012F3012G12H12C!s1D4012I12J12F129!s4&K12L12FQ1Tf[fZfXO3S4B!vd&!xH$bf!x;&b!w7&_O1f=O2!{B%!#twEQ!#8m'fa!vC%Cf;fb!#wG-4DQ1Vfdfcfbf^f0O5S4E!$/i-M3HcepB112M!$/p&N2Hg!s2$Nf1Q1K!y-,5!tu&^O1f<O2O2S4FQ22f0O1!}C,!y'-Q4;Q!xy$Q!xt%1O2Q4>O2Q4?O2Q!x?5Q1T!{}$YO3S4G!vH/cQ22f2O1!vM%c!tV&`O1f>O2S4HO2S4IO3Q!$-Q8]!$'>?!u%&a!#DJ%:!vl&!#j7$4JO1!u=33!{3+!tK$K!uG:\!uG%^f]f[O3S4L!~5+Bf\!s9%M!#Kl:bfA!t[,b!t[+N!t[54!t[+?O2S4O!t[:]!t[%_f^f\O3S4Pf2!$+w8^O3S4Q!#LK<!tM26!tM+AO2!tJ/S4R!#;H/GQ1ZfCQ2KO3Q1cfd!#;R'!s0$NfCO1!uh,d!uh+SO1S4T!#Lg6!sJ$f!se%Q!s4%afd!#LgJcfB!t=,c!t=+U!w#55!uX+@!uX1O4S4V!vV/Q1Tf`f_f]O3S4Wf3!#M+'4Vf`O!#M+,dfCQ4TQ4RO4fa!#M+-efD!td,e!td+X!td57!td+B!td3!$+59b!tP&BfbfaO3S4Y!#3iGY!#3i+i!#3i$ZfCfjfB!#3i,[Q1Vflfkfj!$+2>!s:$:!ti7!uz'!$'}Cifjf0!#@w%Bfc!uJ%!u;FZ!u;,jO1O2fDfkfC!$>`/mflfkQ21fjfI!wJ,j!wJ+\!wJ5<!wJ+GO2S4]!wM&S4^!{h&_!#PME!uS,hfi!uq'O4Q4Y!#Pb/!w&-Q21fifH!ts,i!ts+`!ts5;!ts+FO2S4a!{$3b!$'v>G!}f$fXQ2kfXfGQ!$'4-h!x|%c!tI&dO3S4e!#Q:284WS4fg0865S4gfX!tS%h!t`&EO2S4iO2S4jfBfifAO5S4!#QH2!x70XQ4c!sQ'O2!#Qa%4!#Qa'kfjfiQ21fhfG!v>,h!v>+lO1S4m!vA3:O2Q4i!#4k0nO4S4oQ4kO5g087R!wk'!tO,fafGfFfE!~Q$DO=!$'{DHQ2zO3fYQ2kfYfHQ2pQ4Z!th$!#5634fQ4gfY!yo%pQ4aO2!}+'!#R214b!#R2&lfkQ1_!s7$S4qO3fjQ1`flQ1a!sK&!#Ot,lQ1c!s<$!#R2,lQ4!#R20!sw$f!sc%!$'s<G!$'s$4rfXQ!xo3S4s!#R?/4sQ!xY,!s7&!u@,o!yh%tQ1^!{N$1_!s:$S4uO3S4vfiQ1`fk!uF$!sQ&w!uI-k!uI$oO1Q4s!uJ+kQ4u!uJ0!s~$f!sg%!#R?$4x!#R?/!tq+!#R?$4sQ4tQ4vfiO4fAQ4w!#R?/!sS&O3!sQ/O3fifi!#R?/!sN$!#R?$!sL$O2fBQ4v!#R?/4sO1S4yQ4yQ4jQ4t!#R?%4yO2fPfFO!$$S&4hQ3Efk!#A9%hO1fF!#D`&!#Re$Efl!sC&iO1fGO2O2!#Rw'Q4gfZfHO2S4zf0!#Rx&f0!s\%22f;!vw%{f8!#KI'4pQ4{!t,+!wu$f<!sz/!s9$g0895S4|f0!~;&!t3$}!tL%!xQ$!}+2=O2Q4}!#4=/!#TY+!t:-Q4^!t;4Q4|!tW&!sl'!#Kg$!sd%g08:Wf<Q4]!tJ,_O2g08<;Q4^O1O6Q!uu$6i2O3Hg!#R0$O!s+%!uk'j!s`'nO2!$+Y'!w`%!#U\-4v!$/E,i!s2+wQ4w!#Uc,k!#AA-4r!x#&!#A7%!s0$!$SM$4m!~h5!{3/1_!#6u&~!{:4!s@$4S50O2Q3C!{u$!y4$XfGQ4dQ4mfP!#V8%4d!uR'lO2Q!$2$$!#5z&!#VD-kQ4mO2Q4d!$/6'4~Q50fLfKO4O4Q4x!#VP8bf0fZ!#VP'b!#VPL012M!s+$!x7%N!s+$Ef0O1g0000S5!{j$2FQ4Fg02e2S5!#KB04AQ!#JU25!#JU&4I!#?K%!sM$1RQ1Rp-0f0g00[KS53g00Pe!#JF9S5!uW%9S55Q2JQ!#IA%53g01n]S56!#?kGS!#<&+c!x3$57f=fdf<!#?n/ffefdf`f0O5S58!#>y+f0O2!vF@F!vF%2;bS59Q2F!#U$/9!~p&bO1f@O2S5:O2S5;g03ZgS5<!#YP&!vh0WO3S5=!vk,gQ5<f4f3f2O3!#NF$g!s|&dO1fBO2S5>O2S5?!w//!vO%1Tfbfaf_O3S5@!vZ&Q!vUJW!vU,g!vU%AfAfhf@!vU0jfifhfd!vU%B!vU7S5C!vX5i2P2e!sS%Pi2Q2e!#JD$Q!s+$G!#\_'!vo2!vW$\LS5D!vW-!vI2D!vI-!v1$!tM7!tG%!tA7g02D7S5E!tF5^1S5F!tF=F!tFaQ!tA7_VS5G!tA=G!tAb1IQ51Q51!zp0;Q!yd%Hg03a;S5I!#`h$f0O4!zd/5@O3S5J!t^,iQ5If5!t`&4!zf%i!zf&fO1fDO2O2S5K!~l254i2R2e!#Kk$R!zr&dfcfaO3S5L!zr:!#Lh-f!$dx2O2S5M!}i@9!s+$F!s+$J!s+$!u\-!v5&1KQ!#5M'!v'$b`S5N!v'0!uu2N!uu0!u`1!}E%!uF-!toAFi2S1i!s1$S!s+$K!tt3n0112901!#^w&112F31!#^a+!s1C41!#^w/1!#^w&S12Ff0f7f2O3!tq$N!s+$9!s+$M!#hKLi2T3rs!~4%T!s+$B!|q,8=m!#h_/1XQ2!$~B$5OO!$%H,NO!#ha48>_S5P!wu/!#hc:5P!wU%f1O4fVfQ!#he$SfRfPO3S5QO3Q1^!#gp$_fWO1O3S5R!#he%[Q1a!$?g$S5S!#he0\f[Q1ffYO1f<O5S5T!#>P,!sB$z!sE&!#>U$U!s7&Z!uV%V!$&b'!#|l;5O!$&D+Q1KQ1I!uQ$Ig08?KS5Wf;Q4gfM!#MU$gfMf9O2O3f0O3S5X!sT+Q5Wf=Q4gfOf<!sO%Of;!sO'!#ckI4Cf9fbf8!#8@/dfcfbg08@:S5Y!#p}%Kf2f5Q4Ji2U1t!zY$U!#B#&!}H$!$lk/V2HtpB112Vf1!tz,<Q4gfNf;!tz%Nf:O2O3S5Zg00D9O3!#TC/!u$;PQ2af8faf7!#Xs+5[!$#p+5Yf`f4O2S5\!#T+1fO!#zd%!wF%:O2S5]O2S5^f7f`f6O5S5_!#S#>OQ2[!sQ'O2S5`!#S&%5_!#S&&!$#~$5Yf_f3O2S5aQ5_O5g08A^!yU'!sk,fX!%&X$f:fWfVf9f0O?!#RG7fP!u/$a!u/&;O2O2!uy'!#Qh15\!#Qh&cfbQ1_!s7$S5bO3faQ1`fcQ1a!sK&!#OE,cQ1c!s<$!#Qh,cQ5b!#OD/!sw$f!sc%!#Qh/fO!#Q>+5_Q!$bz/Q5!#jZ$5c!#~X,5aO1S5dO3S5e!#~[,!sQ'f!#~^25aO1fOO3S5g!tk&bQ5dO2S5h!#~d4!sl$4S5iO2S5jO2!#Q7-fOQ!x[%O4!s4&cQ5ef`O4f6Q5f!#Q5-!sQ&O3!sO-O3f`f`!#Q3-!sL$O2!sJ'O2f7Q5e!#Q1-fOO1!s,'5^Q5c!#Q1%!s9%O2S5k!#NO/!$-4+!zZ%lO2S5mQ!#|k2f4!#|j9!#3x$5mO2O2Q5mQ3DQ5lO1O4Q5^Q!#|m$!t''!#Q;'!tf$!#N7-5e!#N7,`O2S5n!#N:'5f!#N:&5gQ5jfG!s1$hQ5ifCfB!#Kz&!#K~'V!~\'ZQ1J!~A2!}m3Q2!xC$o!}n52|!}Y,p!}Y2!}=,p!}=5Q2hO2S5qQ5p!}>$CJ!}>a2pQ2a!#^/$5r!}:;!#Y7$5s!}=/oO1S5tO3S5u!}@/!sQ&v!}C4!sV$w!}F1t!}F8!#Yd%S5x!}I:p!}I3q!tC%y!}I/qO1S5zO3S5{!}I/!sQ&|!}I4q!}I'}!}I,zO2S5~!}I6q!}I$60O2S61!}I4!xK%!}I+yQ5{!}I'|!}I22|!}I-yQ5{!}I82|!}I+y!}I%{!}I;2|!sn$k!#TX%!$k6&!|#&!sD$!|#0{!{c$!{u/|!{u+}Q61!{u&~Q60!{u9n0112C01020101!#TO$012V!s+$U!|8$X!#=P:5`!#=7'!{H-!#=2&3Q2h!#=,@!#j@,Ug08E6S62f2f;!$#x,:O2!s4-9O2S63O4Q1;Q1IO1!uj$!s1%f!x;$!#Ww$!sC&62f3f<!#ze,;!ss+^!t%%S65O4!{:%;!#@S&!sc,5f>!#yr,=O2S66!s7-<O2S67!sf'!#D6$!sl%!s/+!ti&!#E#$I!tq%8!sC1Q62f6f?Q47f!t''a!#{0%69O2!s>3!tT$:O2O4S6;Q68g08FbS6<!sj$69Q6:O4n1!$$o&210!wE$!s85Q1TQ5Yfb!wt&0f6Q4N!wt3!#yG0@!uR%g08HLS6=f\O1Q4A!so&c!so&1f7Q4U!so3g00FZS6>Q1Ag08J2S6?f1fA!uN&c!#WN%6@!s7-?O2S6!$_g,O3g08K[S6Bf0g08MCS6Cf^O1g08NjS6Df^O1O3O3i2W5dirs'!uj-002012U12W!v#64L!#EqISQ57f;fd!$&O-6EQ!#ZV-!$&3&X3Hdb!s3$Xf1!yo5!wr-Q68!yT,!wY01!wY8S6F!w\04PO!$%?:_!$%?C!w~-2!w~8!#{7/4Wf0!$$b'^f]O3S6G!$$b75Yfd!s~&3f8Q4S!s~<_O3Q1Tfaf`f^O3S6H!$%m'!#y+1`!u],!$$54!t9%5f:!#@<%f!#rb&6I!tH1S6J!#Uq%Q1_!s,%f!s,$2Q!s4%aff!$#;<!vX1e!tE&4f9Q4X!wn5K!u205@!$&b'=Q6K!#}7'=Q5YffQ6JO2fc!#~\'5Yfg!t,&6f;!uL&g!uL+L!vn4!#~D8dO3S6M!wx&dfcO3S6N!{RH[!#_n+kO1O2fCfl!#~D-6OQ1Vfnfmfl!#~DXc!#~DJkfl!#~D,efd!}dJ\!u8,l!u8$Dfm!#~D1ofnfmQ5Yfl!w2&;f@!w2&l!w2+P!#:aK!#}{4jfk!#}{,6Nf=f9!#qo+m!#5D%j!#qo$S6QO!#oa'IQ5WfIf0Q4gf[fGO2O3f:!#p?1!si2FO2S6R!si3Q3Efn!sL&kO1fHO2S6S!#pO$!sx,g08PQS6T!u/'mflf?fHQ6QQ6Rf9f@f8O!#sU%FO2fRfF!#pf$gfZfG!s7$GO1O6!v5&!#m1&df0f\!#m1'd!#m1O!tg%X!s+$Uf0O1!#6A14f=!uL&_!#<y$!s4-;O2S6UO4g00L\S6V!s[$!#=:A!#>-'7f5Q66!#<g$5Q67O2O4Q68Q6<!sF$66Q67!#<Q6!~t&!#WA&0f5Q4J!#5N;\!#<?,Q6=f[!#<:'6FQ6>Q1AQ6?f1f!#;X&b!#;X&W!s7->O2S6X!#;i-Q6Bf0Q6Cf]O1Q6Df]!#;Z$!#;QJ1Tf]f\fZO3O3Q6!#B9'Q!#B537f@Q47f7Q6W!vH%7Q6X!$XO%!#B&89fB!#nY-dO1fAO2S6Y!sf%!s>/@O2S6Z!st,!#B8@!wa%:fC!sh&e!#n]%6[!s7-!t9$\O4S6]!x$<f!x$+:Q!#9-2!x$-a!x$2`!#A<-!#7[&1f;Q!#7L5!xG-E!tl&g!#ht$S6^!s7-CO2S6_!xG8b!xG%b!xGQ5@!#64IWQ5Af?fhf>!#6$+!#pp-!#@o&Y4Hdb!s4%Y!#@p6!wV$7f:Q6[!xO%:Q6\!|Y&!#@~1!w>'1!w>8S6`!wA1Tfcfbf`!#tm$!#A-7c!#=TF!wp'2!wp9!tA'bO3Q5Lf0O6Q4Y!#@z:h!sr&3f<Q4l!sr<c!u5%efdfbO3S6af1O6Q6M!#@fD>Q4\!#@W2b!#8F%Q1_!s,%f!s,$2Q!s4%afj!#@WJi!t6&4f=Q4`!wG5c!#?6-Q1Tfffe!#?2$d!#@b-cff!#@b-jQ6bO2fg!#@b-!$%P$Kf6f?!#<V%k!#<V'e!#@bIhO3S6f!#>M%hfgO3S6g!{BH_!#>P+oO1O2fGfpfF!#@b,hQ1Vfrfqfp!#@bXg!#@bJofp!#@b,ifh!}TJ`!u8,p!u8$HfqfG!#@b/sfrfqQ5Yfp!w2&;f!%NI&p!w2+i!#@b]nfo!#@b-gfA!#@b-q!#4t%nO1fKO2S6jO2S6k!#?z/M!#@e$_fK!#@e:!sl/JO2S6lO2S6m!sl1Q3Efr!sO&oO1fLO2S6n!#@h2!wW$!s{'7fCQ!t`%o!#A^1M!$5+$!sv/!u5$p!tq2!st4!th$q!st3!sr&7fDQ6n!$3v&!sm-!#BH+qfpfCfLQ6oQ6qf9fDf8O:Q6mQ!$[B+!sI$Q6lfDO6O6Q6k!sB5j!sB&4gf^fJO2fVfJ!#C$&^fK!s7$K!#C$5hf0f`!#C$'h!#C$UY!s+$!#C$68fAQ47f8Q6@!#8Q$8Q6A!#8Q$!#Bp:6<f9fBQ6YQ6ZO4!#M~10!#M~7!}3+`!#=-1_!#B0+`!#<g-D!xQ&f!#<V&r!s7-BO2S6s!#<g7a!#<g$a!#<gP6HO3Q6]!#B$:<!}U$6rQ6s!#Ar;<f=fF!tr&hO1fE!#Fj'h!$$p%!#A^6!$_X$5Yfj!v]+!#9<4!v]-e!v]2d!#@e-!#7^&1f?Q!#7O5!v|-IQ6S!tl&k!$?6%!vk7f!vk%f!vkR!#Ob2!#Q<-h!#4r3123i2Z4Hdb3!s4$Z!#@74<f>fG!t~&i!#MZ$!s4-E!#@?8!vp'1!vp8S6t!vs1Tfgfffd!#@?=g!#=<F!wJ'2!wJ9!tA'f!tA%hfgfeO3!#ZO,f!t\%!#@P8!#R_&3f@Q!#RP4!#;#/1TfifhffO3S6u!#@P$f!#@PDB!#9z%n!#9z%!#@\2v!#8=%Q1_!s,%f!s,$2Q!s4%afn!#@\Jm!tB&4fA!tB&m!tB8O2S6w!#?<-Q1Tfjfi!#?8$x!#@h-wfj!#@h-nQ6vO2fk!#@h-o!tD&6fC!tD&o!#<\'y!#@hIl!t3&BflfkO3S6z!#>SGc!#>S+sO1O2fKftfJ!#>S/vfuft!#@bXk!#@bJsft!#@b,m!uD%!u5Fd!u5,t!u5$LfufK!u50wfvfuQ5Yft!w+&;fH!w+&t!w++{!#@b]rfs!#@b-zfE!#@b-u!~q&rO1fOO2S6|!#>,1Q!#@_$cfO!#@_:!si/NO2S6}!si3Q3Efv!sL&sO1fPO2S6~!#ZF5RI!u+'uftfGfPQ6|Q6}f9fH!#ZC&bfNO2fZfN!#>A&bfO!s7$O!#>A5lf0fd!#>A'l!#>AUZ!#>A9<f<fEQ6^Q6_!#>36!#9c,c!#=B+t!#9D-!#\o%!#997e!#99$e!#99=Q6aO3!#:k&!t>$!#s8%!s1%!$uB&!s@'6=fe!$,H&@!#8x&!sB,g!sB'!u50f!#;m,!~c'1fCQ!~T6!uO-MQ6nQ6p!uO8j!uO%j!uO@x!#;P2!#L&,l!{`1S70!#;S&[5Hdir!%zc$[!$4v%!uW,f!~>&!wl/4AQ6u!$>R46xf0!$@r'70!$K51!y,%[!v+$!t,&!t81!uY$>Q1I!$Jg1!ve%!#L$&2fDQ!#Kq4!ve,2fN!|?&pO1fM!#=Q'p!#J'$!v{31Q6Cfk!v{%k!v{%Q1Tfmflfj!#=3<Q6Bf3Q6Cfm!s`%mO1O3S71!#:%Fq!#<D'E!#4]%q!#:%9!uK,3fO!u=&q!#32$!s4-M!uK52Q6Cfl!ti%l!ti%2!uN%nfmfk!#>@-Q7!#:R$!#>A01!%yt3!tY+5fQQ6~!#4B,O!tN1S73!u|Gr!#=#'F!u|&r!u|D4!#5,&!t>14Q7!zY$TfofnflO3!#s4274fnO!#s/C6fHQ!#8~2S7!u]$t!#?i$!s,$f!s,$2Q!s4%aft!#?iJs!#A,'G!uh&s!#?i:76Q7!x7$4Q6Cfn!x7%n!z\,pfofmO3!#?t,76fpO!#?t,tQ75O2fq!#?t-u!tO&7fI!tO&u!w9;!#?q0!wG+8fT!xg&vO1fS!zE+vO1fR!xu37fr!t`&BQ6Bf8Q6C!xR$6DfrO1O3fqO3S78!#>MGi!#>M+yO1O2fQfzfP!#>M/|f{fz!#@\P!uN+7f!#Ke&u!u@%!s4-Q!uN1!vq+!yr'7!|C,!#>x'yfz!#A++Q6Bf9Q6C!x]$6Dfs!sm$rO!#A?Hj!up,z!up$Rf{fQ!up0}f|f{Q5Yfz!xO&<fN!xO&z!xO:!#A<MxfyQ77O4Q78fKf:!&'2$aQS79O1Q1<Q10Q1A!uz,\Q1U!$Kr$!v}%!#7r%4Q1\g08T?S7:!$Pj+Q1U!s3&1O4!tV'S7;Q1\Q7:!$La+!sz+f0O4O2!s]+!t1&2f1O3O4S7<!sh%Q7<!sh&6!sN%!sh%!s3%2!t8,g08Ul!t4'f0O5f1n20!$dj&1!vJ$000i2\1l!v6$\!s+$5i2]1E!s1$]i2^4bas!&3B$^i2_!vS$!s4$_Q1@Q!vD97;!w3$\!s+$5!s+$]!s+$^!s+$_f0!wD'{f|Q6?f;f!#r@&yO1fV!z_+yO1fUO2O4S7=!#Hk'!~t$\Q7:!sk/7=!u{$!s9/!#FZ'O2!sV1|f}Q6?f<fX!t5&zO1fW!tC+z!tQ%O4!sx0|f}!#GT,1!#FA&YQ4gfkfXO2!s/%WO2O3f=O3f0!t@-~p+01@Q6?f>fZ!t5&|O1fY!tC+|O1fX!tC3!s\$p+01A!tI/!#H,%p+01B!sd&~O1f[!$o+-!tj$]!#Hp$o!sA$3fA!#Hp3!si3Z!si5!sL&!#sn%!t_$O1f\!#`l'!s{+f1Q4gfnfZO2f!$SI$6!s7%[!s7$[O1O6i2`2_!%r/$`i2a3Hbr!s3$a!z]$2!z[0!s/&pB2!}l$212<!#I:1rf0fj!#I:'r!#I:U[!s+$W!s+$U!tR&10112\!$=p$2112C12\f0f2!#Cr%[!s+$\!sk-Zi2b1o!s^%b01021!$>Y$!s[-Z!s+$b!s[-Y!sV@Y!sV4X!sV88!sV&X!sV%i2c5Hcond!s5$ci2d2t!%u>$!s8%!$[TIe3rs!w0%!~U%Ti2f1c!s1$f!$Zk+g08W_S7>Q1I!$[g%!%E8-PO!$[U5XKS7?!#4>-Q!$[W;7?!#6D&f1O5fXfSO4Q2BO3g08Y7f\f[fZfYfI!#5X&f2fVfU!&EZ%QfPf1f0fMfAf=f<OG!u\5!uO%!s+$Bi2g6signe!%w|$gi2h2sz!s2$h!t|07>!u`6!$^77[9S7@!$^7F7@!$^735Q!u\$[e!uX$XfWfG!uZ+!uV,OfN!uZ$Kf?f;f:OF!uZ:e!u`-h!t`-59!uBK]hS7A!uBHA!uB8Q!$`8$!$`&$5TQ5UQ!$_A,!#aR8W!#EG?S7BQ!%9Y$[f8g06T^S7C!#jH$5Q!%HG%7O2S7!%88$5Q3zf6O2O1S7EO4!%v0%!#9C%V!#EH$XfWfUO3S7F!&EQ,V!s9%G!%?$:\f9Q7Cf1f:!tG&\!%J;%7H!tG,7!tG%IO4!#@B%\!#@B%S7J!tV-W!tV%YfXfVO3S7K!%d1$Y!#IL<2x!#Py%!%>;,;!&8K$7LQ!%Rj6;O1Q7Cf3f<Q65!tp,9!tp%MO4S7N!%>E6^!#J6$!sl$Q!s4%af^!%>EJ]f:Q7C!$#Y$3!tD,8!tD%O!v6+]!v6+PO4S7Q!v9+X!v9%ZfYfWO3S7R!%d;,7Q!%FS$!%>5&^f;Q7NQ2xO4f[O!%>5,_f<Q7Cf4f=Q6U!tT,:!tT%SO4Q2hO!%=n:\O3Q4M!#Vy0EQ!$z$'!#HcCS7T!s}7[O3S7U!#bGHcfdf0O4S7!$Z$$Bf]f\O3S7W!#H4GT!#H4+dO1O2S7Xf<fe!&B+-7YQ1Vfgfffe!%Av$AQ7C!#tG$ZQ22Q4OO1S7ZO4Q4S!%<bObf!$&%'O4S7[Q4M!$\,/!vh-!%Dd$@Q7Cf8fAQ6A!tG$KO1S7\O4Q4UO4S7]f!$\F0!{l$!&=K,!{g$^fRQ2kfRf?g02fWS7_f@Q4gfRf>O2S7`g01P4S7aQ3z!%/I$3S7bO3S7cO3S7d!%|C2!%=&,b!v^%e!zj&ff:fcf9O5S7g!$hC>RQ7e!sQ'O2S7h!$^+%7g!$^+&efdfc!%K_$?Q7Cf7f@Q6X!zi,=O2S7iO1S7jO4S7kQ4NO4S7lQ7gO5g08^!#|L'!t:,f[f@!&lJ%ZfYf<O>!%<1D@!%9c$7mfSQ2kfSf@Q7_fAQ4gfSf?O2S7nQ!vW+>O3O3S7o!&A;657!vB&p!$Of&Q!$_H07]O!$i\%ffeQ1_!s7$S7qO3fdQ1`ffQ1a!sK&!$]O,fQ1c!s<$!$_<,fQ7!%<F0!sw$f!sc%!%<F7{fRQ!xV3S7!%gR07rQ!xN,!s7&!u3,l!xw%sQ1^!zz$1_!s:$S7tO3S7ufcQ1`fe!u9$!sQ&!$aU-e!u<$lO1Q7!%gR+eQ7!$aS0!s~$f!sg%!%<9$7!%gR0!tq+O4!s5'sQ7ufcO4f9Q7!%gR0!sS&O3!sQ/O3fcfc!%<9/!sN$O2!sL+O2f:Q7!%gR07rO1S7xQ7xQ7fQ7!%gR&7x!%5E'!%SY'7y!vq$:!sO%!$_n-7u!$ho,cO2S7z!$_x'7!%fh-e!#;1/{Q!$CQ$!#:|%!s0$Nf?O1Q7k!zG4!v}01_!}v'{!w+4!s@$4S7|O2S7}Q3C!wj$fbO1fRf?Q7cQ7kfJ!#MR%7_f@Q3EfeQ6XO2S7~!s3%7jO2O3S80Q!$lX,7o!#N7+!u~%`Q7~O3S81g08`<S8!%<j+O1S83g08a6!s3&4!}3%3EffQ6AO2S85!zB&4KO2S86O3!sH%7nQ86O3S87g08afS88Q59!s~$:Q1:!#Vy%8!&E?&8!t>$59O1g01UkS8;Q1:Q89Q83Q!s2%1:!s2$3O4S8<O4S8=Q7_g08baS8>Q59Q8!s{+?Q8;!s8%!s{'Q8=O4S8@g08cNS8AQ8?Q!s4$dDS8B!sR&8=Q8B!tE'<!s2&!tE$g08e;S8C!uz&DO4S8EO4O4!uc$O4S8FfAg01\dS8GQ59f!v7$HQ85Q7ng01[JS8I!sq'1\5!sn&J!vC$5f0O6S8KQ86!s%$G!sO$6O2O>Q7oQ7o!s9&7oO2O9i2i5lemma!x0$ifJf>O1!$rI/7iO2S8L!x1+Q87!wX'f0O3S8M!$r@+!vx$!yR$7`Q8LO3O2Q7bg08ej!#81%O6!#qU%:Q80Q7cO3e!yq&kO2g06[[S8N!zw-!#8u&7jf8O8O6!|A%7{Q7|fFfEO4S8OO4Q7!%nX9\f0fT!#SJ'\!%nXy!#N#%!s+$G!#KK6!%nk%6O1S8PO!%,,BgLS8Q!#KXF8Q!#KX^!#K+-Q!#K#%!#Jq%3Q8P!#Jq$!#Jn6!#Jc%!#JWG!#JI%!sw$7!sw&!#J73!#J+S!#IwK!tF$9!tF%S8R!#It~!#It&!tA$8!ua'PO4S8S!#Ib/!#IW/8S!#IW48R!#IWG!t7$:!wk'hO4Q7TQ!#H>@7VQ!#Gx1!#G=B!t4%?!t4&!#GAG!#G%T!t3%>O2S8T!t6%UO4S8U!#G08!#F{,!#3r&g08h8S8VQ8P!#Fm&8WO3S8XO3S8Y!#;y2!#FS+8Z!#FS1!#F7'8Z!#F7E!u-$=O2S8[O1S8\O4S8]!#F7$8^Q8ZO5g08hc!#F7b!#F&37nQ!uc+!#Ey$8_!#>X4!#En:8U!#En18UO1S8`!#En/!sK%!#En28U!#En18`!#En6!sc$!#En;!wW3S8a!#En/8a!#En18a!u3-!&Jo$8b!#En,8^O1S8cO3S8d!#En,!sQ'e!#En28^O1Q8a!#Ao,8c!#En6!sg$!#En$8f!#En/!tq+!#En$8aQ8bQ8d!#En%8e!#En/!sS&!#En$!sQ'!#En5!sN$!#En$!sL$O2f:Q8d!#En/8aO1S8gQ8gQ7fQ8b!#En%8gO2Q!#E_-8b!#E_-8dO2O8Q!#EU,8e!#EUU8]!y{4!vd$!#D}58XQ8]!#D}0!#Ds&8\!#Ds$hQ!#Ds,8_!#?+'81Q!#D`$83Q!#DN&!#DD'8TO2S8i!#DD-iO3S8jQ!#D?$!#C&/Q7_Q8FfAQ!#Ar&Q8KQ8i!s%$!#AM$iO2O>Q8_!s%$!s9%_O2O!%G|$!#AD68[O2S8k!#AD,jQ!#A8<kO3O2Q8Wg08jN!#32%!#A8-hQ8X!#A8'8]O2Q!#A378\!#A3'8OO4Q8f!#@|~!#@|7i2j5shamt!s5$j!s+$!#A,Do!#@xAl0S8l!#@xGl!#@xu!#d|+6O2S8m!#@ze!#dV+7O2S8n!#@|~!#@|0!tH%^!%/5%8oO4S8p!#@~~Q63!tC&]!#g=%8q!#A$'r!#A$=r!#A$5p!#A$C!t9%_!%0p%8s!#A&z!t6%d!$ph%8t!#A+y!t5%c!$qf%8u!#A''v!#A'K!#`~$=O2S8wO3S8xO3S8y!#@z=z!#@z;z!#@zA!t|%b!%30%8{O4S8|!#@v%}Q8zO5g08l\!#@vv4gfS!vB%~O3S90!#@uMv!#@u2vO1S91!#@u0v!#@u7v!#@u191!#@u7v!#@u?!wR2S92!#@u/92!#@u192!u3-}O1O2S93!#@u-}O1S94O3S95!#@u-!sQ&6!#@u3}O1Q92!#@u,94!#@u7}!#@u'97!#@u/!tq+!#@u$92Q93Q95!#@u%96!#@u/!sS&!#@u$!sQ'!#@u5!sN$!#@u$!sL$O2f:Q95!#@u/92O1S98Q98Q7fQ93!#@u%98!#@u193!#@u-95!#@u296!#@uV!&O>4!vd$!#@u6xQ8|!#@u9{O2S99O3!#@u-90!#@uB3EffQ8uO2S9:!#@t,9:O3S9;!#@tK9:Q9:!#@a%9:O2S9<O>Q90Q90!s<'0O2S9=!#@z2!#@#$wQ99O3S9>!tr09;!se$8Q!#_2+<!tp$O1!tgBO8!tf$!#\g$nO2S9?!tn$~Q!#]_&Q8JQ8~Q9:f0O6S9@O;!t|&!tq0=!$Nj%:Q8x!}-%!w3&|!#Ar;{!#Ar097!#[p~!#[p<!$$7-!#Ai4!$$:4!&KJ68nAS9A!s[&!&KJ=9!$$^%!&KJ'3}O3Q!&K/$!&Jy$41Q42Q!&J8+!$$69U!$$6@9!#B6&Yf8g08nmS9Cf0g02j3S9DQ46Q!$#w$S!#A8,!&`>%!$#l+TfSO3S9E!#B?:Zf9Q9Cf1Q9DQ48Q!$#P$E!sx-UO3Q1TfWfVfTO3S9F!'E7:VO3S9G!#BT<7J!#BT4\!#3#'\!#BT+9Cf3!t]$!#Ct':O2Q7MO4S9H!#BR6\!#BR$!si$Q!s4%af\!#BRJ[f:Q9Cf2!tA$9Q!$#:$XO4S9I!#F&2!#BE+9I!$#?$!#BE&\f;Q9HQ7JO4fY!#BE-]f<Q9Cf4!t+$:Q7S!#CK%!#~j9ZO3S9!%mD$BfZfYO3S9K!#B=/!&Ie-!#~yD9L!t47!s}$M!#~yHafbf0O4S9N!td&[!ts%O!#~yGRQ7ef<fc!#~j-9P!#AB1AQ9Cf9Q9DQ5:Q!#~c$N!#~cO`fa!#~c,9QQ9K!&<J0!vR,Q!&J#%9Cf8!y{,a!#Eg%9RQ!#~j$JO4S9S!#D[;PQ2kfPf?Q7aQ1CQ19g01P_S9TQ9Dg01R3S9UQ4gf!#_]$9VO1S9W!#{>&Cf=O3S9XO3O3S9!wR$Z!{;01Q5rf:faf9O5S9[!#~W>PQ2a!sQ'O2S9\!#EJ%9[!#EJ&!&j9,?Q9Cf7!ul$HQ7jO4S9]Q2dO4S9^Q9[O5g090!'Zf'!t%,fY!#E;%XfWf<!&;O@7mfQQ2kfQf@!v;+Q!v6$Q!v1%Q!w/%_O1S9`!v1,>O3!v-%!&oj21Q2pQ4C!#x[$9b!&R\&!#Ed19S!#Ed&dfcQ1_!s7$S9cO3fbQ1`fdQ1a!sK&!#CN,dQ1c!s<$!#Ed,dQ9!#]D0!sw$f!sc%!#Ed9PQ!x03S9d!#Ed0d!xB-!s7&!u3,!#_0$9e!%`z,9^O1S9fO3S9g!%`z,!sQ'h!%`z29^O1Q9d!u=+cQ9fO!%`x59!#_[+9i!#Ed0!tq'!#Ed%dQ9eQ9gfa!#Ed$h!#Ed0!sS%!#Ed%!sQ&O3fafa!#Ed0dQ5!'#F%!sL$!#Ed$g!#Ed0dO1S9jQ9jQ5rQ9e!#Ed&j!#~K'!'M?'9k!#Ay%!sO$!#Es/g!#~K,aO2S9l!#E}+h!#E},c!#E}4`!#9|'`!#E}+9!#_t4!v}01_!'P%%9m!w+4!s@$4S9nO2S9oQ3C!wj$f`O1fPf?Q9YQ9]fH!#FU&!|45IO1Q9UQ3Efc!#~S$1!|&%p!#Fk/a!#~W19V!&5Z$!#Fv/!t'43EfdQ9RO2S9qO1S9rQ9UQ86O1S9sO3S9tO3!s\4`Q!sB%uO3S9vQ8>Q1D!#~U$12CS9wQ8;!s8%!tX$DO1S9x!#~;$9yQ8AQ9wQ9yQ8B!sK&83Q8DO4O3S9z!t:+O2S9{Q9tQ9u!#Fl%1D!s%%!#~g%9|!s/'}Q!#G+'!tF$9|Q9x!tR'DQ9xQ9xO4S9~O4S:0Q9TQ!$#Z$9}!sh&:1!$#Z%!sq-:0O4S:2Q8AQ:1Q:2Q!$#P$9}Q:0!u1&9|Q9~!u='!t6$8C!ue%:3O4S:!#Fw$3Q9TO4S:5Q9DQ8G!sk$DO2Q9rQ9`!vZ$:Q1Di2k1v!v_$kS:6!$%l&DQ83!u3%:7!tX$6Q:7!$$j&!t@$:3!vW$:8Q9UQ9qQ9_!#IZ/9_Q9qf0O6O7Q9sQ9sQ8G!s`$sO2O>O7Q9aQ9a!#Kj&a!#ec,H!#ec'!y=$8LO1S:!wK%!yt%v!y,5!$m_$!#eu2!sL2WQ:9!sM$2Q9Xg092=!$$;49pQ9Y!#f%%cQ9]O2g093aS::!|g-!#:Y,!$$<-9mQ9nfDfCO4S:;O4Q9i!#KJ8Zf0fR!#KJ'Z!$$<~!&-B+!#f,L95SS:<!#f,F:<!#f,jg096?S:=!$$&-1Z!$$&%3!#f-Y:=!$$$-1Z!$$$%3!#f&~1Q:=!$#~-1Z!$#~%3S:>!#e~x:=!$#|-1Z!$#|%3!#ez$:?!#ez<:?!#ez4:>!#ez9:=!$#z-1Z!$#z%3!#evn:=!$#x-1Z!$#x%3!#erm:=!$#v-1Zf>O2S:@!t4%UO4S:A!#eqE!#3a+f@Q9UQ7`O1S:BQ8VQ1Z!#H$&:CO3O3S:DO3S:E!#D{1!#f0,:F!#f0::F!#f07:=!$$&-1Zf=O2S:GO1S:HO3S:I!#f2$:JQ:FO5g097d!#f2o!ut-A!ut$nO1S:K!ut,!#Gk&:L!#Gk3!#fF;:A!#fF1:AO1S:M!#fF/!sK%!#fF2:A!#fF1:M!#fF6:A!#fF>!wh3S:N!#G`/:N!#fF1:N!u3-JO1O2S:O!#fF,:JO1S:PO3S:Q!#fF,!sQ'R!#fF2:JO1Q:N!u=+eQ:P!#fF6:!'J?'S:S!#G`/!tq+!#G`$:NQ:OQ:Q!#fF%:R!#G`/!sS&!#G`$!sQ'!#fF5!sN$!#G`$!sL$O2f:Q:Q!#G`/:NO1S:TQ:TQ7fQ:O!#G`%:T!#fF1:O!#GQ-:Q!#fF2:R!#fFU:I!#6V3!vd$!#fF5:DQ:I!#fF+!}|4~O1S:U!#Et%eQ:H!#Fq':V!#Fq-:L!#f^;!|&385O1S:WQ9U!yD&:@O2O1S:XO3S:Y!#Fc0fAQ:KQ!sA%ZO3S:[Q8>!#F4%9zQ9{Q:YQ:Z!#En%!#Dc/Q9TQ:5!#gE$:WQ:KQ8>!#C=%!#C&$!#gZ&O7S:\Q:XQ:X!#Br%:X!#Br%:LQ:L!#Br%:L!$%W7D!u?-G!u?%]!#Bz+:[!uD4!#ByBf@Q:BQ:]!#Bx%:Cg099Q!#5'%!#Bx,:VQ:D!$%{':IO2g09;5fe!#5a$:HO4!#f|+:S!#f|~!#f|<!$%gi9<fS:^!#B`G^!$%gk9!$%g'!$%Y]9!$%Y'!$%K~!$%K$9!$%K'8oO4S:_!#B=x9!$%='!$%/+:`!#B3=`!#B35_!#B399!$%/'!$$yr9!$$y'!$$kq9!$$k'!$$]+:a!#AjR:BQ9UQ8wO1S:b!#6`$cO3S:d!$$g<:e!#A];e!#A]79!$$g'8{O4S:f!#AM%gQ:eO5g09=R!#AM|:K!uW$~O1S:hO3S:iO3S:j!$$fL:a!#AF2aO1S:k!#AF0a!#AF7a!#AF2k!#AF7a!#AF?!$aM2:l!#AF0l!#AF2l!u3-!&do$:m!#AF-gO1S:nO3S:o!#AF-!sQ&p!#AF3gO1Q:l!#AF-n!#AF7g!#AF+q!#AF0l!#AF0lQ:mQ:o!#AF&p!#AF0l!#AF-!sQ&!#AF6l!#AF+lQ:m!#AF$o!#AF0lO1S:rQ:rQ7fQ:m!#AF&r!#AF2m!#AF/o!#AF3p!#AFVf!#AF4l!#AF9cQ:f!#AF9!#A>$99O1S:sO3O!$$o/:j!#A7H!#A/$9:O1S:tO3S:u!#A#7!sA$vO3S:w!#A#3uQ:v!#A#H:\Q:tQ:t!#@e&tO2S:x!#@h$jQ:j!#@h&jO2S:y!#@k1!$%:1:w!sW$!tZ2vQ:iQ88!#`z+9~!u;$!$%O'!tp;O8Q:K!tf'KO2S:z!tz$h!#C+2!$%d$9@O7S:{O;!u1+!t~0!$%U+:c!$%U-:fO2Q!#]A+!$%U=:q!$%U~!$%U[!&dJ$5O1O1S:|Q!s%%!#Ag1!%/z69?9S:}!%/zH:}!%/z9Q1^!&cU$_fY!#ZO$!'N1&]!'c0&2S;!'N11^f]Q1ff[O1f>O5!#4K,!s?$z!sB&O1O4!s4&\!'JK$!$&n?Y!%JGF]Q7PO2S;1!#?q24O6Q2Z!#C+75Yf^!'T4$!#|p,Q4!'gO$9J!#Bs=d!#nT&!#n,$!#mr%Q2Q!s4%af`!%LOHq!$#H-Q4G!#Ao,5q!&4H$!s3%of]!%K\-aQ4JO2S;2Q1=Q4QQ6G!#~5G!#Kr&!'@3$O2S;3f;ff!&Gl-;4Q1Vfhfgff!%clX]!%clJefff!%cl+_!'Bg$!u;F!'wh+ffO1O2f<fg!$$V,Q1VfifhfgQ!&CT$I!%I/Odfe!$$A+Q6G!#D,/!v:-Q5YfeQ4XO2S;5!#Ct1fTQ2pQ7X!#ur$;6f:fef9O5S;7!#~r>TQ7X!sQ'O!';i&;7!#CR&!#FM$5YfdQ4SO2S;8Q;7O5g09?!|t+!si,f]fA!#C@'\f[f<!&]N:UQ2pQ;3!t{$!x{'!#BZ1;5!#BZ&hfgQ1_!s7$S;9O3ffQ1`fhQ1a!sK&!#@D,hQ1c!s<$!#BZ,hQ;9!#@C/!sw$f!sc%!#BZ/fT!#B=+;7!%-,0Q;!'VX$;:Q1^!wT$1_!s:$S;;O3S;<feQ1`fg!te$!sQ&=!th-g!th$8!+O'&!th$gQ;;!th0!s}$f!sf%!#B,$;>!#B,-fTQ!xI%O4!s4&:Q;<feO4f9Q;=!#B'-!sQ&O3!sO-O3fefe!#B%-!sL$O2!sJ'O2f:Q;<!#B#-fTO1!s,';6Q;:Q!&gV'T!wh$!#},$!'NC&!#B7%!sP$!#B7-;<!#}&,!&fL+wQ;=!#B>,gQ!$O8%!vB/!'N}$O2S;?!vI4!s@$4S;@O2fLQ2tQ;?Q;@fHfGO4O4Q;>!#<R8^f0fV!#<R'^!#<Rs!%Bn'l4suc!%EH$li2m4pr!%Bz%mi2n2f!+<8$n!#;|0!$?GG9AIS;!$?GE;!$?G]!$>s$5YfYQ2S!#:O,!$>W,!$>K95YfZQ2E!sZ-UO3Q!$>-%!$=oB!$=W$!$<zU!#=30[Q2XO2S;B!#Y92!#;5+;B!$<h,5Yf\Q7JO2!$<c,;1Q9LQ!$:}@9NQ!$:_1!$:3-5YfbQ4N!#8^E!$9a@;2!#8?2P!$8$-;C!#841!$7d';C!$7d05oQ;CO5g09B5!|Z'!$7EQfQQ!$6;;;2O!$6;0;2O1S;D!$6;/!sK%!$6;2;2!$6;1;DO!$6;5!sc$!#7]0P!#7],C!v:&sQ5ufaQ!&o015wfPO3Q5xO2S;E!#6Y/P!$4a-!sh,O4f9Q5!%4,/!sQ&!#6Y$!sO&!$4^4!sL$!#6Y$PQ5!%4%$5!%4%/!#Gn$!s,%5rQ5s!#6Y+P!vd$!$4Q-5!%3v/5!%3v$!$4G,5v!$4G0!$3%%O3Q9ofHQ:;O4Q;E!$%D~!$%DR!#56'F!#566CZS;F!#5-=FfNfIO4Q1TfKfJfHO3S;GO3Q1^fRfQQ1_fOO1O3!#J]%SQ1a!vs&1w!~+$!'?W0NfMfK!%kn%!'?TLC!#DD+SO1O2f3fTf!+sR0!%Tz$P!~\1!%vn-!vU,S;H!vX/!v>BDFS;I!v>>I!v>&!v3$!t$25E!#i|JE2S;J!#i|F;J!$,^l6bDS;K!#j%e;K!#j%~!#j%0;K!#j%/;L!#j%x;K!#j%4;M!#j%<;M!#j%4;L!#j%9;K!#j%z;K!#j%y;K!#j%4;N!#j%Cg041YS;OQ19!$xO%wO4S;PO3S;Q!#iv<;R!#iv:;R!#iv7;K!#iv/;S!#iv$;TQ;RO5g09E!'6F'!#ivf!uG%!$|[$~O4S;U!#icL;NO!#ic0;NO1S;V!#ic/!sK%!#ic2;N!#ic1;VO!#ic5!sc$!#ic;!w>3S;W!#ic/;W!#ic1;!'OS+Q;!,$g$;X!#ic,;TO1S;YO3S;Z!#ic,!sQ'[!#ic2;TO1Q;W!u=+eQ;YO!#ic5!sg$!#N\%\!#ic/!tq+!#ic$;WQ;XQ;Z!#ic%;[!#ic/!sS&O3!sQ/!#ic5!sN$O2!sL+!#Nb$Z!#ic/;WO1S;]Q;]Q7fQ;X!#?/%;]!#ic1;X!#NR/Z!#ic2;[!#icU;S!y{4!vd$!#ic5;PQ;S!#ic'!}5+~Q99O4!#iS-;U!#iS:!{I'85Q9:O4!{Y/9:O4S;^Q88Q5!uh$1:!$Jx+;_!s/$HS;`Q1EQ5E!$Ii%:Q;_!$j>$O4S;a!sv%O1S;bQ8>Q5EQ;`!$I`%;cQ8;!s8%!sh+;aO4S;dQ8AQ;cQ;dQ8B!sH&;a!$H:%;_Q8<Q8EO4S;eO4O3Q;bO4fAQ8GQ5EfAO2S;f!$l}29<O>Q;UQ;U!#jP%;UO2S;g!#jP@;^!sW$8!uL/!v?'O2!v6,!v&$!uI$h!u@-Q!ui,h!sF'i!ui'h!ui2j!ui$iQ;j!ui'h!si$!uX0;f!$md$!$mY'9@O;!uM&!uB0!#jl+;P!#jl-;SO2g09GD!}9-!#jn:;\!#jn~!#jnZ!#BILI4S;k!#BIGk!$I%mI`S;l!#BG'!$HuZ;l!#BE'!$Hi~O1Q;l!#BC'3S;m!#BCyl!#BA'!$HQ%;n!#BA=n!#BA5m!#BA:l!#B?'!$HEo;l!#B='!$H9n;l!#B;'!$H&%;o!$,>M;OQ1C!$8m%bO4O3S;pO3S;q!#BA=r!#BA;r!#BA8l!#B?'3S;s!#B?%tQ;rO5g09KD!#B?n!uP2!#|%$hO4S;uO3S;v!#BMMo!#BM2oO1S;w!#BM0o!#BM7o!#BM2w!#BM7o!#BM?!wJ2S;x!#BM0x!#BM2x!u3-t!#Az$y!#BM-tO1S;zO3S;{!#BM-!sQ&|!#BM3tO1Q;x!#BM-z!#BM7t!#BM+}!#BM0x!#BM0xQ;yQ;{!#BM&!'H:/!sS'!#BM%!sQ&!#BM6x!#BM+xQ;y!#BM$!'H>/Q;xO1S;~Q;~Q7fQ;y!#BM&~!#BM2!'H:/;{!#BM3|!#BMVs!#BM4x!#BM9pQ;s!$,24!}L+UQ:s!'j@$!#BX,v!$,,C!{b+WQ:tO4S<0!$,$-!|$/!sD$1O3S<2!$'O2<0Q<1!#?y&!$et+12CS<!&f-$HS<4!#C1/DQ<3!$'x$O4S<5!t8%O1S<6!#@F%<4!#@F%<7!#@F%!sh-<5O4S<8Q8AQ<7Q<8!#@F%<4Q<5!$e_%<3Q9~Q:4O4S<9!v7$<6!#@W%!$-^2!$-S%;vQ;v!#C%&vO2S<:!#C%@<2!sW$!v&21Q;u!$-S%!uY'!vf'!#C>+DQ!v7$!uV$;!uM-Q!uv,;!sF'<!uv';!uv2=!uv$<Q<=!uv';!si$!ue2!$/S$!$/H'!$/-%!ud%!uY0!#C@,p!#C@/sO2g09Ll!$IT&8{!$IT-;}!#C3~!#C3Yg09N\S<!&7o$I!$-sGOIS<!&7oI<!&7o<9P5!&7oc!#sy'o2r!&FB$oi2p2aq!s2$pi2q2w!#p/$q!t~0!ue3!uh-R!uh7R5S<@!u@,!&V^$!uj<@!uD-1O6fZfUO4Q9F!ul$Raf^f]!up$Kf7!sP-XfW!ur-1f0fOfCf?f>OH!x@Fo!uh%!ub&!tx0g09Ta!ui?T!ui7UMS<A!u?/f0O7!uk>A!uC01O7f\fWO4Q7K!um$V9f`f_!uq$Mf8!sR0!&;-&!us%1f0fQfEfAf@OI!uoS!s+$G!u+3g09X:S<B!#y\5!#K[7XfS<C!#K[F<C!#K[D!#k=12U!#k5QK!#k5+[!#k5%\!#k51!yf%X!#k5G<D!vr/i2r3cs!&HT$r!vy4!#O9-!v\MYRS<E!v\HE!v\9!tq1!tj%i2s4u!,<3&s!tr9g09Z>S<F!twKZiS<G!twHG!twL!&E01t3f!%\A%t!vj/!tqL[US<H!tqHH!tqR!|W/t!vb0\A!to,!s%&!,$['4O1O1O1S<I!#3DA\mS<J!#3DMJ!#3D=Q1^f`f_Q1_!'Hi$!#u4%a!#R@&!#u464G!|uRQQ4Cf3fb!|i/!+`U-!|]9!v{/i2u2r!z_%ui2v3rs!s?%v!w64!zx%!y-%!#4[6]Y!wH0!w3/!#:<7^FS<K!#:<KK!#:<;Q1^!$D,$_f[!w/-_!$,X&!w/77R!w/ROQ2[f3f`!#4r1!,]6$\!#4rF!w;/!w5%!w$B!v81!vy+!vv/!}48_2S<L!}4HL!}4Lu!tt5!}40_^!}41!#Bg?`KS<M!uS-!#Bg>M!#Bg9Q!$JL$!$J>$!xK3F!xKRM!#:K+]!#:K%^!xW2!#>D$Z!#:KHN!v^4!xT=!u}-g09a7!vfNagS<O!vfJO!vf;!t{^bS!t{Nc@S<P!t{JP!t{vclS<QQ<Q!|T6!t~8dZS<R!t~JR!t~N!|X0i2w3sr!$>r$wi2x3ds!u4%x!u42eF!w1-!~\@f3S<S!~\HS!~\L!v|0i2y3di!#BU$y!t7-!tn5!$@Z7f_S<T!s[&!$@Z=<T!tj&!$@Z;!#Ex2=!~SRI!~S,Y!~S&Z!~S2!#ON$V!#8+W!#6&0!uf&i2z1wn0112S010S2112B12A!s-33!s-%T12A4112f!s1$e12A5112h12g!sE0h!sE+4!+Au$!sB-!s4+j!s40e!t02!sM;5112n12m12l!s:%!s^-0101!sT1!sb5z12p12o!s:%6!s7312e7!sY%!s=3!sp0r!s4,s!s4&t!u40t!uw+!su&!sE+e12v12u6!s=5u!sm0u5!sH3!s7Ix12w!sj+4112y!sH+3!t-,fCfBO2i2{3Hkn!y#${i2|3Hlf!s3$|!y2$!&m^9012<i2}5H!-=C'}!sUCfC!#Z%,!sRB!s+$0!sL+1!sL,!'47$!sL-;!{I/i2~2H!#6y$~i302H!uA$3!sV%zi314scr'!s:$!#qi$8!s+$!#[s$:!s+$!+JV$!|e%6i323rom!sW$!s9%^!s+$]o").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#$lVp%1p%2p%3p%4p'2g09gKS10g01f^S11g01dVS12pB1000!s+%S13g01d4g01B<S14g00_nS15g004DS16Q!s%$g004iS17O1O1S18O1S19O1!s4%:p-!sr&g01bPS1;Q14Q15Q!sc'Q!sR,<O1S1=O1S1>Q1:!tP'?Q11g000OS1@g0000Q1>Q1@Q1@g09i1f9f8O2g09jhS1Af8g04WYS1Bf6f5O2g005kS1Cf4O1O3g09lQS1Dp,4segsf9f8f;Q1Bf7f3O2g02alS1Ef2O1O2O4f0Q!sQ,:f9f<Q1Bf8f4O2Q1Ef3!sL%g03SS!sO-;f:f=Q1Bf9f5O2S1FQ1E!tL$!sR$0MaS1GQ1A!ss%:f6O2S1Hg04Y?S1If<Q1Ef5O1O2S1JO3S1K!ua$Gg007ZS1Lg00:<S1Mf0O2S1Ng00F>S1Of0Q1If=Q1Ef6!t9$2O2f?f=g00e<S1PQ1=g00R_S1Qg04UnS1Rf>Q1Bf<f8O2S1SO2f!s]%1O1!w?%i201ipB1120S1TO!y,&Q!u3%;Q1FQ1If;!uS,3!tw%Q1NQ!t^%J!tS$>f<Q!tN$Q1QQ1R!v9%;f7O2S1U!tD5!t?%O2S1V!vr-<f;f>Q1H!v;+O4!sU%f3f;f:Q!w',4f0O4Q1V!tX$KQ1Tg09n?S1WQ12!sw-=g09n`S1Xf<g0:0>S1Y!th':O2O2g0:1cS1Z!ys%O3O3g0:2kS1[Q12g00CYS1\g00;fS1]Q12O1g00hcS1^f7g02AUS1_f:Q1Qf7g00N<S1`f6g003Ig003fS1a!{`$!|@&bQ1aQ!{d%cO2S1dO2O2S1eO2S1f!{&$FZS1gQ12f?Q1UQ1Eg00i`S1hQ1ff7!v^$2g00:ZS1i!t\$O3Q!s0&n010!s#$2!|I%\Q!u#&Q1^g02@ZS1jf7Q1Qf:Q1Cf9!yT%S1kQ1eO2Q!tD+Bf;Q1k!{`$Q1hQ1e!s4$O1O2Q!tBBO3O3f0Q1Af>Q1SQ1If>Q1Ef7!yL9If@Q1E!tV%S1l!yZ$Bf@!yZ0AQ1Bf?f;O2S1mO2S1n!y]9g00oo!t/$l!s+$AfAQ1mf0O3i211zpB0121f1Q1`f9Q1dO2S1og0:3Hf@f9O2O6Q1Af@Q1Bf>f:O2Q1oO3!t{$LQ1MQ1nO2!s4$OQ1n!se$!sB-`f:!sx&pO2!s;$Q!sL$!s4$!xN$O2Q!zT3BQ1XfAQ1YfBQ1Bf@f?!sM%Zf>f=!zE%Q!z@$!x51f<Q1_f?Q1Qf<Q1`f;!t0&S1qO2S1r!x5+D!s|%<!x4,rf<!x3I!t@1Q1jf<Q1Qf?Q1Cf>!yJ'sQ1q!t;2Q1s!t<,q!s4$!yJO!vk%RfCQ1BfA!u{$2!w<,R!t3%Bf>!tN%t!wL5=!wL&u!wL,tQ!s4%d!ss3EQ1BfC!w;%S1v!ss5>!ss&w!ss,vQ!s4%d!x?8FQ1XfEQ1YfFQ1BfDfC!x?'BfA!x?>@Q1_fCQ1Qf@Q1`f?!x?+xO2S1y!w&+H!s|%@!w%,yf@!x?[@Q1QfCQ1CfB!x?'zQ1x!t;2Q1z!t<,x!s4$!x?O!w/$GQ1BfE!ux$2!w+5A!w+&{!w+,R!tK%FfB!sY%{!w9-!s`-B!s`&|!s`/IQ1BfG!w@'|!t@+!wq2JQ1XfIQ1YfJQ1BfHfG!wq'FfE!wq>DQ1_fGQ1QfDQ1`fC!wq+}O2S1~!v\+L!s|%D!v[,~fD!wq[DQ1QfGQ1CfF!wq&20Q1}!t;2Q20!t<,}!s4$!}2U`fD!w1+!vq'!t,$JfF!s<%`fE!sH+dO2g0:56!vz1MQ1XfLQ1YfMQ1BfKfJ!vz'IfH!vz'!vt0GQ1_fJ!u\&`fF!vt'21O2S2!s0$3!ub&O!sy%G!ua+22!x&$!vwX!x7$JQ1CfI!vw'4Q!tC%5!t>0Q24!t?,1!s4$!t@H23Q1\g009=S26Q1\f0O2S27g00DYS28!t`$^fHQ1_fKQ1QfHQ1`fG!uu+9O2O2f0!vN%!sU+JQ1_fM!u1&`fI!sU+:!sU,!{U2QQ1XfPQ1YfQQ1BfOfN!wY'MfL!wY%S2;!v?-f1!uv&S!sV%K!yq,_fNQ1QfKQ1`fJ!tJ+<O2S2=fK!z3Ki223HltpB1122f1!uT,IQ1_fLQ1QfIQ1`fH!t0+!#8D$2?g00D9S2@O!#?3$@Q1G!sd,1f0O2Q!sC%Of2f1!#FH&S2AQ1O!sF%S2B!sX,!sJ$!sX$S2C!#Ft%2CQ1Of3f2!sd'g03Wg!sc%f1n20!uC'1!uD$000i231mpB0123i241n!s1$4S2D!tr&2A!u`$3!s+$4S2Ef0fKQ2=f!vA$O!s2$!|[$76S2F!x'1RQ1XfQQ1YfRQ1BfPfO!x''NfM!x''GfT!sC%L!wp/OQ1QfLQ1`fK!vf+HO2S2I!xe$1O2g02KMS2JfOQ2H!s5%oS2K!#;m$!s;&!vK$@Q2IfOO3O!#7'&2HfO!sB-Q2HO3!tg%_fPQ1QfMQ1`fL!tF+LO2S2MQ1@g006KQ1bQ1cO2S2NQ1OQ1MQ1bO2S2O!#48&cO2!s?'dO2S2P!x6'Q!s/'R!sQ'!s_$Sg00PeS2Tg00QA!t,%f1O3pB!wf%52Ha!w\$5S2UQ2SQ2T!sf'!t-$V!#Dy,5S2Wg00P4S2XfO!#98%LQ1M!uh%V!#6++Q!sd&YO2S2Z!#SR-g00QeS2[fP!#5~%0RF!vK&1dQ1MO3O1S2!~5%@fQQ1Qg005NS2]Q1dg002lS2^!t-&O2Q2YO2O3!t%+2ES2_!sD$Q26g013>S2`g013dO2Q2PeS2aO3!|$$ZQ1OQ2Y!sn&g00ToS2bg00UKS2cfR!u7&deQ2df0Q2TQ2Sf6f0f1O2i261!vS%6S2e!vS$V!v?$6S2ff7Q26Q2`g05Se!wN'O2Q2OeO1S2gQ2Q!uc$ig00;:S2hO1Q1]Q2hO1g00JPS2iQ1@f!#L:$<dS2jQ1@!sB$=BS2kg00=fS2l!s;'>QS2mg00?0S2nQ2ng00?PS2og00@0S2p!yo%ZDS2q!s1%L9S2r!tP$7O2S2sg00@[!s6$MO2S2tO3S2ug00X1S2vQ2sO4g00AeS2wO7g00BEQ!tK&Q2oO2S2xg00Bgf0f2Q26Q1\Q2@!{e&\g00E3f0f2!#3P%dg00E_!t:%f1O3O4S2yi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!wE$:!|r$!yS%Qf0!u9$f0!x~$12:f0fXO1i2;7__arith!sh$;i2<6__sat8!s6$<i2=!s6%7!s6$=i2>2z!sR%>!t',T!t'%TO3ei2?2H1!sG$?i2@2H0!s2$@i2A1H!s1$Ai2B!sz%6!s6$B!t$%!t>'C2z5!s2$Ci2D2H!s2%D!t:,L!t:%LO3!s:,M!s:%MO3g08afS2zQ1?Q12p-0i2E1K!ui$E!sV$?O1S2{g01UkS2|!sJ%!s?$2O1g01WVp-0!s%%g01X4S2}O4S2~O4S3!#[2-TO2S31Q2zQ1;!t:+!t5%!#3q%3!xV%;O1Q2|!sI2Q2{Q30O4S33!sz,O!su%]g01aQS34O1Q1;Q3!#:&&35!sv$]Q34O1O1S36!s~$;Q!t7-33O4S37Q1Dg08baS3!sW+Q35!sn'9!s^$!s=+Q36Q37O4S3:g08cNS3;Q39Q!s4$dDS3<!sR07Q3<!tC&33!s2$!uO130!s;$!vt%~g0:90!s1$}g0:9aO3O4!s$&3Q1DO4!uq&g01\dS3=!t9'!v0'2O8fTQ3=Q1;fTO2O8S3>Q1XfSQ1Y!#:Z$RfQ!#:w&!#;&$3S3?!sX$?Q3?O2S3@fV!sO%NO2S3A!#;-+QQ1QfNQ1`fM!#9f&3BO2S3CfNO2O1S3DO2!sc&!sQ&MO2S3EO2S3FQ3DO2Q38Q13!vn$0Q11Q!#dH&!wW$0!xh&1Q1!wh%1O1!z$'O4S3GO4S3HQ3;Q13Q3H!vV$!sl13G!s;$!sg+!za$8e;S3I!sl&O4O3S3JfVQ3AQ3F!yW$1!{{$0i2F5a_off!w`$F!tP,|!sF%!|L%!ta&0!ta%KQ1B!uJ$!sj&!sa%!yO'L!uE'!sA,!s|+3KO4S3MQ3;Q3LQ3M!u/'!sQ-3K!s;$!tJ+0O1Q3I!tJ&!y$%BO4S3NfR!x/$1fRO2S3OfNQ3Eg01[JS3P!#5&'!}d$\5S3Q!u<%3EfNf0O6O;Q3D!s%$=Q11!wl$O:O;i2G5lemm!#:8$Gf0g0::RS3RfUfTfSfRfQfPfOfNfMf!#=>$hQ2MfMO2fKfJfIQ2JfPQ2LO2S3SQ!#@z'!s9%!#47%2MfP!#@z-LfP!sB-Q2L!#@z$S3TQ3C!s;$NQ2RQ2UQ2WQ2X!#>3%S3U!#>v%P!#>v1!#<e%3VO2S3W!#>v-S3XQ2[!#??&3YQ!#>b'RQ1QQ2]Q1dQ2^!sh&O2Q3V!#>X+S3ZQ2_!sB$Q2aO3S3[Q1GQ3WQ1OQ3V!|&+\Q2bQ2cfS!t4&]eS3^Q3]!#>?%eQ2fQ!#=X%iQ!#=P1<FS3_!z,&!#=I$Q2k!#;r+mQ2n!s%$oQ2p!v8$tg00KRS3`Q2tO4Q2wO7Q2xQ2y!#;P$!#;D$!#;;$!v?'!}S$af!#9f$;!#9E$!#9Q,>Q3ae!#:6$!#:0$!#:'$!#9y4!#9s$!#9m%3SQ!wu83UQ3XQ3YQ3ZQ3[Q3\Q!v&;!#K5$!v04VnS3b!s|$iQ1@f!w$$cf1Q!vE&O4S3dQ!#@m+JnS3e!vO9!vf@!#@[$!#gn%2S3fg00A>S3gQ2s!vv&g00L\S3hQ2n!w]EQ3gg017YS3i!s7$sQ3fO3S3j!ss&O8!wm;!#?z$i2H4__x2!s4$H!v<&2B!#I+&hf1!v%%kO!#sk+12:!s+$Hf0fYf:f=O3!xR<!sn+6fUO2S3lO2!xc~!xc:p-0!xf'!s%%gQ2hg00HOS3mg00I;S3n!#EG$GfS3o!s1%1GS3pQ3pg001fS3qO1!wy%rQ!sS$Q!sN$Q3pQ!sA$2S3s!s9'qO2S3t!#nA$0IdS3u!#ST$2hO1O3S3v!z6'Q!z1%!z#%!z<-4O2S3wf3!z<,O4!}_+!z69g02LkS3x!sB90XXS3y!znZg00WLS3z!#of+O2S3{Q3gQ2q!u6$f!{?&3z!{?+|O3S3}!#31'!t3@sQ2vQ3{!zq'7Q!ty9g00Y<S3~!sB7f6O6S40!t7H!td'!t9%!|vH!u]$2tQ3jO3Q3`Q3|!|nJ!|f%i2I4__x3!s4$Ii2J4__x4!s4$Ji2K4__p!#JB$K!zi3!#:x'3Q1Q!}C&41!#:e&f0f3!#;$%f4!s9'Q41!#Ts&!#a4$MQ3kO2f3!}y7!s+$I!s+$J!s+$K!#a~%QfYQ1`fX!#9S$42O2f\O2f\Q42!~S$;O6!~S=!tF+lO2Q1`fT!#:S%!~YTg009WS43fOO1!#9N&CfO!yy$44Q2JfQQ3BO2!vF,!s6'8!zN$CfQ!#>@,3BfQ!sB-Q3B!#X<+RQ1QfOQ1`fN!t{&O2Q!#>R4!#=i%45!#>R%Q!#>R1!#<{%46O2S47!#>R/48Q2[!#>s&49!#>R+S!#>R/S!#>R&46!#>R,4:Q2_!sB$!#>R$4;Q1GQ47Q1OQ46!#>R&4<!#>R%!w7%S4=eS4>Q4=!#5i6!z%3!#4E4!s+%!#41$f2Q3wO4S4?f1!#4T%3O2S4@!#4HCQ!#4C8!~C:Q!}{C3f!}{$|!#34B!~0Hs!#=$+!#4j&!yq$AO3S4B!~H0!tdG4B!#3a6!uv:!tnGuQ!#=n$3fQ2sO3S4C!#4-1Q!#5e97O6S4D!#4NJ!#4F$!#4>$!#46$i2L4__p!#>V$L!yD6!}#$!#3{'1f2!|v-1Qf0!y4%E!#YE$!sJ%Q4E!|~&2K!#3&&Qf1Q1MO2Q1h!#fD$S4F!#4Z$f6!#4^H!s+$L!#4d']Q1Cf\!x4%GQ1QfZ!t-$O2Q1Of]!s7&`f!#_2$S4HO2S4IO2Q4Hf]f:fZf;O7!#5/;!u-/V!#F`$4J!#@l$VO2S4KO2fY!#6w&fYQ1CfX!tY%LQ4J!#5XWi2M4cstr!s4$MOCO2!s\%O4!s-$!s4&!wm$!#]_%Q2?g00b0S4MO3g0:<J!#hY0PQ1XfOQ1YfPQ1B!#hN%2Q1ZfLfK!#hY$O2S4N!sz%i2N1bn0112N01020100f0O1!tK-NQ25!tE$7!tN&!#qN$HQ!#mw$CfJ!#qN$Q29!#oo4Q1j!#s;$MQ1CfL!sP':!#oj/!#o<>Q1j!#q,$NQ1CfM!#ra%4OO!#rI'<Q4O!#o8J!yc$!#o1-Q1jfIQ!#]}$CfK!tn'>O2S4P!#nb$2DQ2Ef0Q4OQ2<!#lz%!s3%O2Q!#lv$!#lH'Q1j!#o~$OQ1CfN!t|'Q!t|,HQ4Q!t|&43fN!#;=-!sU$g02LIS4R!#sC$P!#;U,S!#;M-MQ!s6%!#_x$j!s6&S4TQ4S!}`-4SfM!sM+4TfM!#;W&j!#s#$QQ1CfP!t-%UO2S4VQ1!#N7nQ!#Mk+!#7VI4CO3S4WQ2vQ3f!#Q@A!#59-!#4e&!#c%&0!#LK$0O2O2!#my$!#LF/:fY!|x&!~f8!sl'UQ3lO2f6O3!~7T!s+$M!sq,LQ1hQ4QfL!#>;$Q!#d~1h!we%2S4XO2Q4TO3Q!#e+,!u-$!#cM%Q31Q3>Q3?Q!#_R'Q4VO2S4Y!y{&3B!s7$O1S4Z!#_92hQ4V!#yP$S4[O2S4\Q4Z!#_@'3HQ3JfVQ4YQ4\!#]t-!tO$!#\m-Q1BQ!#\%$OQ4VQ4[Q!#[s/Q!#[n&4[Q4V!#[o%4ZQ4Z!#[o%4Z!#[o$!x+$Gf0Q!#[a94X!|E$LQ4T!#[b'!#D^%44Q4RfNQ!zx%]!|',!s9%!{\'VQ4U!{y/UfN!sC-fN!#[l%4!~j$OQ1QfRQ1CfQ!}s'_!{y345Q48Q49Q4:Q4;Q4<Q!#Bb;Q1!#QM2Q3mQ!#QC&]c!s-%^L!s-&m!#Mu%Q3sO3Q3tO3S4`Q3uO2S4a!sf2Q3rQ4`O3!sE&b!#Q7+O3!#Co14?!#Q6'4@f4!#Q+M!#CbQ!#AyB!#P`'4AQ3{O3S4c!#PPM!sS+!#DB<!#P0If!#P0TtQ3`Q!#YmK!#BU:!#Oe;1Q1Q!$$[$S4d!#Oe+Q4d!#Of3f!#Oe-!#Ob$!#O^L4GfZO2!#A|'fZ!#OQEMQ4K!#@hU!#5W%!}c-]Q4^Q!|^]!vX-!#9\2!#Y]+4@O4S4e!{>C!zhA|!zh,!#_X&4!#:''!#`HL!#IS%4fQ3|O3!yQV!uh-Of2Q1Q!#~1$O!$&T'hQ41f!x|$!xq;f0f:Q4HfZf>!#E%%!#`U>Q!#Fw$`fU!#Gf%g!#Hw$S4h!xp~!xpf!x`-!#?NE3j!#N6&}Q2sO3!#N32!wgW!#JV$h!wh%!w`&!#?d$!wd%!w^4!w\%:!#e3>!sz$4KQ4hO2Q4g!wI~!wIL!#P95!#:6$4b!s/'a!#:%=!#9|'2!#9|+!#:;'3w!#:;~!#VwH!~T&!#V4$8O2!#:F%i!#W5`4iQ3`!#lq+!tWHs!#VjM4D!tNG4W!sy,!#:_ZB!#V-HQ1Qf2!#Uz$j!#B[-j!$=R$!#VS%0!#V-'f6!#S[%3!$_r$Qf1Q4FO2!#51>!#:|-!s+$!#U|'Q!#U]$hf:fZ!#6,$hQ4I!$[N$f]!#V&$ZQ4GO2!#;N&!#UrR4KO2S4k!}P$!#Ui&4LQ4kO2!}\\!#USG4PQ4MO3Q!#Tn&!#Ti/1!#Ti2O6i2O3Hk!#hZ$Oi2P3Hk!#hu$P!#M4$!$@w'1012!#S3%!sF$Ai2Q3Hk!#[h$Q!sS+1!sS;R3Hk!#i[$R!sS=i2S3Hfk!tk$Si2T2_!yz%T!s+$S!ta=i2U3HK'!s_$U!s+%!$G#3:Q1Xf9Q1Yf:Q1Bf8f7!xj%Z!$g^$!$a%%<kf<f8f4f3f7f6O6O3ei2V2H!{A%Vi2W3Hfw!s3$Wi2X5Hkind!s5$Xi2Y2l!ug%Yi2Z2kk!s2$Zi2[1V!s1$[i2\1!sc%\i2]2w!sH%]i2^2wb!s2$^i2_1M!s1$_i2`1E!s1$`i2a6byteof!s6$ai2b2m!sd%bo").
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
  ltac2:(KReplay.run1z (kr_t_AxSymExec3Sound ()) [] "#%Ekp%1p%2p%3p%4p%5p'2g0000S10Q!s%$g01B<S11g00_nS12g004DS13Q!s%1g004iS14O1O1S15O1S16O1!s4%7O1S18O1g000mS19g0:>OS1:f2f1O2f3O2Q19f4g001GS1;Q!s%7g001fS1<!sx%=O1S1>O1S1?O1S1@!s<%AO1S1BO2g00bPS1Cg00;fS1DQ11Q12Q!t_%S1EO1S1Fg0:>fS1Gg0:?cf5f4O2S1Hg002lS1Ig00dRS1JQ18f2O2S1Kg003IS1Lg003fS1M!um$!ue&Ng005NS1OQ1M!t5$S1Pg005kS1Qf4O1O2S1RO2S1SO2S1TO2S1UQ1Fg00DYS1V!s1$:1cS1Wf4g01_kS1Xg00b0S1Yf5f4f3O!tm$Zg0:@:S1[Q1Ef4f0O3O3i201lpB0120Q1CQ1FQ1Gf3Q!t4%\!s6$V!s+$Zf0O3!sO%g002ES1]Q1TQ1LQ1NQ1OQ1PQ1Qf3!t|%^O2S1_g006KS1`!sH$^g0073S1aQ19f5Q!w/&7ZS1bQ1Qf5O1Q1PO2S1cg0086S1d!yT$00OS1eQ19Q1QQ1bg008[S1ff5!s[&g009=S1gQ1e!s8&O2S1hQ1B!t`$!s>%!s~$iO<f0O4S1jQ1cQ!tV$Q1:!x%'kf6O2!t/%R_S1l!tb+!wH+mQ1Qf6!s2%nQ!tm$Q!th-Q1fQ1kQ1mg00nKS1oQ!{i'!sL$eQ1eg0:@YS1p!sW$!s%%lg0:A9S1q!uG+Q1hf4!tE&!u6'!tR+rOBf6!tV&!sC,!tc&sO<f2O4S1tQ1ng009WS1uf7O1!uM%:<S1vQ1Qf7!sU%wQ1u!sn%bQ!s?%!sn&xQ1uf8!s?/8!s?%yg00:ZS1zg00;:S1{O1Q1DQ1{!wM$<FS1|Q1e!s3%dS1}!s3'=BS1~g00=fS20!s;'>QS21g00?0S22Q22g00?PS23g00@0S24!vN$0@[S25!u]$vO2S26g00A>S27Q!s<&NO2S28O4g00AeS29O7g00BEQ!t6&Q23O2S2:g00Bgf0f2Q1gg00CYS2;g00D9S2<O2Q1VQ!s6$E3f0f2O2Q2<O3dg00E_!tJ%f1O3O4S2=i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3g00F>S2>!vf$!tz$?f0i247__arith!sL$4S2@i255cstr1!s8$5i26!s5$0!s5$6i274cstr!s4$7i284Hdn!sB%8i293Hw!s3%9Q!{C&tQ1nQ!xk'!xW,!xH,y!v}%FZS2AQ1{g00G:S2Bg00GfS2C!ul$<O2S2Dg00HOS2Eg00I;S2FQ1eQ2DQ!sJ&=O2S2GO3g00IdS2HO2O2Q1z!y&$O3!y4-JPS2IQ1ef1O2Q!y1,JnS2J!wt,1Q!xz$Q23Q1~!s=8!y/$Q!xw$KRS2Kg00L9S2L!t\$4O2S2MO4Q29O7S2Ng00L\S2OQ22O1!sxCQ!ss$M>S2P!s7$5!#3A'2QQ2MO3S2R!t%+SO8Q2:Q2=!xw%!xk%!xb%i2:4__x1pB012:!sk$bQ1vf0O2!|`'OQ1Pf1O2O2pB1000pB112:f0Q1Qf9O1f!s?$2124!x|%!xs%!xk%!xc%!x\%O4!w?$MaS2T!t%%g00N<S2UQ1TQ1_O2S2VO2Q2>Q2V!s6$O2g00N\Q1NQ1RQ1MQ17O1S2W!#5e$f6Q1B!tt&!#3i%!uu$X!#5D7!#47,s!#6m&iO<f1O4S2YQ2X!#6b+6f5O2S2Zf7!t+&l!sa+!#7Y&2[!#4I+2\!#6]82ZQ2[Q!#6X6Q!#6S0Q1q!tl/!#6Z-OBf7!t8&!#6?+!tE&]O<f!~E$^Q2\!|9/!|W/9!#5o-9!s_%_g00OCS2`Q!#>1$8O2S2a!#;b2:O!xa$O2S2b!si&2a!y',!sS1;!t$%cO2S2d!sK,I!t0&:O2!sX3<!sX%eO2S2f!yr0000S2gQ!#<w$!sy%hQ2?!tR'e!y9%!tR5=!sx%iO2S2j!sv3k!ta'NO2S2lg00PeS2mg00QAS2n!so0>!so%of1O3pB0000i2;2Ha!|1$;S2pQ2lQ2m!v$02oO2S2q!|10;S2rg00P4S2s!v&,;O2Q2jO2S2tQ2fO2S2u!uQ'tO2S2v!s4'j!vf+2U!se,=!vi5?!t~%wO2S2xO2Q2q!vn5y!vn'!v=$z!vn-o!vn+2x!s\3{!u`&!v?2@!t?%|!v?,!v9'}!v97|O2S2~O2S30!v<031g00QeS32!uR&>O2S33Q!sR%4g00RFS35Q1VQ1eQ2~Q1vO3O1!s6&!sY%?O2S36!|S$O!v63A!tu$37O2S38Q1IQ36Q38O2O2Q2U!s3,O3!ue&39Q1]!s>'S3:!v5&38O2Q!#4a&!wR$!tH$@O2S3;!tB3B!|D%S3<O2S3=!vz%3=Q3<!wZ,S3>g00S<S3?Q3;!sA$S3@!sO$<Q1v!t<%2>!t%3C!uE%AO2S3B!tV,!s6$CQ3BO2S3D!yJ%3D!sn$!t?,Eg00ScS3FQ!sQ+G!vf&3B!vv$S3H!vw'!z%'!sM$I!tU3D!uX'JO2S3K!sc$!t5'Lg00TIS3MQ3IQ!sG%N!t5'J!sP$!x;'!u4'CO2S3!x$4E!t2'PO2S3QQ3O!t2,Rg00ToS3Sg00UKS3TQ3OQ!sO%UeS3VQ3UQ32!u<,DO2S3W!t03F!t0'XO2!sd&YQ!z&+3P!z&2!ss'EO2S3Z!ss3G!ss'[O2S3\!zL&3X!z2$\Q3X!z2+!s3'!uE,]!z2$!s>%S3^!z2'X!z23!tP'FO2S3_!tP3H!tP'`O2S3aQ!tX%b!z=&b!s6$!x|,cQ3?Q!sL+d!sJ$[!z8/3`!tB0G!#3z4I!t?'eO2S3fQ!tG%g!z=&g!z=2hQ3FQ!sL+i!w+'`!z8&j!w,-!tB'H!tB5J!tB'kO2S3lQ!tJ%m!z@0nQ3MQ!sB+o!t8'e!z;3!t5'I!t55K!|v%pO2S3qO2S3rQ!t@%sQ3r!t8,tQ3SQ3TQ!sE+ueS3vQ3uf0Q2mQ2lf>f0f1O2i2<1!#92$<S3wQ2l!#<18M!tE%xO2S3y!vY$!sW$zf?Q1gg013>g05Se!#:c&O2Q2?eS3{O1S3|!sy&3x!#;c:N!vZ'}!w\,~f3!tx&D!tx%!ts&40!ts<Q!ts$4!s'$2!ts+43fEQ!tX$44!s^&41!tX;R!tX&45!tX+46Q2@i2=7__sat13pB212=i2>!s7&!#E5$>i2?2z!#KK$?i2@!sC&!#Jj$@i2A6!s7$9!s6$A!sM%Q2?ei2B3H!sM&Bi2C2H!sI%Ci2D2H!#Es$Di2E2H!#F,$Ei2F2H!#F?$Fi2G2H!#FQ$Gi2H2H!#Fc$Hi2I2H!tw%Ii2J2H!tr%Ji2K2H!#H/$Ki2L2H!tF%Li2M1H!s1$M!tn-@i2N!u=&!sZ%N!s+$>!s+$=i2O!sC&!tC%O!s+$!#H-;Q!#FE$!#D=C2_Q2bQ2gQ2hQ2kQ2pQ2rQ2uQ2yQ2zQ2{Q2}Q31Q34Q39Q3:Q3>Q3@Q3EQ3GQ3LQ3NQ3RQ!#6f%YQ3]Q3^Q3cQ3dQ3hQ3iQ3nQ3oQ3tQ!{t-3wQ3zQ3|Q!z3'40Q43Q44Q46p-0p-!#GC-!s%72AQ1{Q2BQ2DQ2EQ!#O?+!s/%!#OE$@O2!s71?O2S47!s4'>O2S48O3O3O3Q!#Oc$S49!t%&!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/T!#X]'!s$~!s$v!#Z[,VnS4:Q1eQ!s+/!#Zm$8O2f4Q!#a/%O4f2!sD0:O2f6!sD,O4f1!sj69O2f5!sj-3!s>&7O2S4;O4O4!#[x&Q!#[s9!#\2WL!#^B$WLS4<!#kR$2S4=g00X1S4>Q26!#[4&4?Q!#\2H!#\t$3!ss+@Q4>!s<'6O2S4A!sy&O8!sx+!uHQ!tYT4<!#n$,4B!tf%CQ!uV1D!t^\!#_:C7Q4=!t6+E!t4'g00XXS4F!szYKQ4@!sz+Gg00Y<S4H!s[7f<O6!w4]g00Y`S4I!wP:O6!wRI4AQ4>g00ZDS4J!u:$P!s=$=Q4CO3Q4@O3!y,c!xzF4<Q!{M'!xr$K!xr2L!yoO4<Q1!#`F$4M!{J-3!t11N!uM+S4O!{W[L!w'N!uF,O8S4P!{:~K!vV+Q!t4+!{5^!#i&&!uZBM!tJ0!u\%R!vw[!{=:L!{=LNQ4>Q!{80KQ4AO3Q4M!{8-S4S!tpZ2!s_,4E!#4P|KQ28!x<+T!{lJ!w}%!xt,UO8S4V!tq~!#nR$Q!}6'BO2S4W!w,+!vG,Q!vG~Q!~0+!t1C4U!vfP!#;]+O8S4X!t+C!syGW!txJ!{IA!{C$4WQ2MO3!wM$!#5>$5O2S4Y!t0hY!s}$Q!vvK!#3i8!#;C9=O6!tLB@!#=7/!tN-!w%AR!u'$5!s2$WO2!x+-!s$?!#v/:!#v#$i2P4__x!#Y%$Pi2Q4__x!sB%Qi2R4__x4!s4$Ri2S4__x5!s4$Si2T4__x6!s4$Ti2U4__x7!s4$Ui2V4__x8!s4$Vi2W4__x9!s4$Wi2X5__x1!#k0$Xi2Y4__p!#w\$Yi2Z4__p!t[%Z!#SVG1VQ1ef2!#_g$4Z!s6'f8!#]w&!s8&3!#^w,f;!sU&[!sI&2>Q1vf4!#c1,f4O2f=!#Zw&!s]&5!s]$g00[KS4\!sA0;!#dZ$f6f=O2f5!#dG+!sF&:!t@&]!s6&=f:!sH+4[!s;'!sK&^!te0<!te/?O2Q2>f?f=!#bu+Q4^Q!t]2=!t]&>f?O2f@!t]/!#^L$OQ1Pf!#mY%!t4$;!st+!#^q&f@O2S4_!s^6>!s^-A!tT,_!s^&!#zj&vfD!#q>0!sI'lfA!vE$@!sO$fAQ1P!uZ$fJQ2>f@fA!t-$1b!t=&@O2!{V$!sq/!s+z12:!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Zf0!#ie5QO2S4`!#az2S!#az&aO2S4bQ45O2S4c!v|%4c!s6$Q1IQ!sA&Q2UQ4`Q4aO2!s9$aQ4`!sm&Q1QfTO1Q45Q4c!#b}%f8f9f;f<f>f?fAfBf4f2f1fHfIfLfMfNOL!~h$!#_{$=!#`@,?!s+$@!s+$!#b_&1bQ3p!wN$e!s8$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#a_$I!s+$J!s+$K!s+$!tF%!#aw/!s+$!#al/!s+$!#aaAO5!w1$S!vv&2WO2S4dO2Q1CQ1!#j?04!#j?46O!#~X&4e!sB35!sB,f!#3n&FQ1Gf6!$,$$Gf6!t&,5!t&57!sf'O2O3i2[1zpB012[g0:A\f5Q4eO!#x|%g00e<Q18Q4fO2O2g06KCQ4f!$+J%7!$+J-7O!$+J%4g!$+J8!$&B'2]!$+J-2O4Q4g!$+G+7f6O2S4hf8O!$+G,!t+$!$9E&4iQ!$98'4j!$+G84hQ4i!$+GJ!ti-!$+S-OBf8!t8&!$+G+!tE$O<f4O4Q4j!#fn,!#g4/:O!$+A,:O1O2Q!$+9'9O2S4kQ!$'J,4k!s1+2fO2Q2v!~Z/!$#<&eO2!$#9,i!#lj'!$%H/!#5|%!$#6'2w!$##2!#~|/!$#u/12;!t:'W!t:0W!t:+4d!#mg+l!t=7W!t=@4dO2S4m!t@0!$'>$!$#y&4n!tb$!sV'nO2Q3!#4b0!#}d%!$#?%!vG7|!u3/37!u3+3<!vG>3A!u0@3B!vG232!#}}&Q35Q3HO!#zf&3I!#z:&JQ3K!#5o$!#}@%!#;2-]!s;'!tk'!s1$!#z+&3Q!s?%3QQ3P!#<=,3?!#|x&!sD$P!#yG/X!t9$W!#{,$4o!vd%4o!#xv/Q3F!sI'!t~'X!#w^-3\!#x9,Q3MQ3ZQ3[!sS,[!#x313_Q3`O2Q3_!s[,!#wY$!s?%S4peQ4p!vM$!#z:$!vM$j!vM,l!vM'eQ3m!vM&!#yR$!vM2!s;%!vM'e!vM0s!v/&sQ3k!vM2!#y1$!sD$k!vM0q!#7&/J!#5~4L!#;H&qO2S4rQ3!s-$s!vv&s!vv4!sI&!uO'q!vI/!#|e-KO2Q3yO2S4tQ4!sW$!w80!s<+!s_$4q!#|E:LO2Q3}O2S4u!su$Q4u!wJ2!s?&S4veQ4v!#s+'!#yo:P!#6P$wO!#yl'Q!#{<'4w!~b,!uk+!#sm'2lQ!~4$12<Q44Q4lf6!#{<%I!#{<-!tH<W!tH%x!tH,fJQ3{!#6C'4!#|b;X!wj'y!}V+!#Hf:!#kD$!#u/+!#t_$;Q1!$;,$4z!s?&48Q2DO!#tn&S4{!#k~&{!si=!s%5BO1S4|O1S4}O1S4~O1O1S50O1S5!#^J$5!#vF04}O2!tF053!t=&!s/>!tX251O!s{2|O2S54!s~15!sl'!s/=!uj5!tJ5!sJG!s/6!tLj!t^H!t:F!t$Y!w>'g00[hS56!w8$!w>$5!x3%S57!sH+\QS58!wZ-~O2S59!sM$!#|R+!sH$g00]!$IU$MQ!$]f3!s%~!s%f7!$_A$!s$~!s$92Q59O3O3S5:!{I%!w;&]cS5;!s1%^!#r4%^m!#q<&5<!s\$Q!sH$Q5<!~#'AO2O3S5=!|;->!x{'>!yGN!z7G!}q30!}q+4z!yY&?!tT+@!s[3!z1%!y{'!yT%!y]$!uM$!v%-Q54!s/'=Q47!#wn%!s|%A!uIO!sS+@!u[N!t$H!w%4!|~5!s/~!s/~!s/Q!#~R~!#~R}!s$7!#~f&Q!#~a:5O2f7!#~a54;f3!#~ZC6!sc27!s>&4O2S5B!#~Zz!#}P%!#ut'5C!#dHIMQ4>Q!#}}d!t>-!#}3~7!#|7+!t>,!#h1O9!#h1B2M!t50S5D!$%4^!#tb85C!#|yO!#tb0@!#|t$2M!#|tM!#zlD!#ysD!#w_D!#v7[!#tt,4G!uDF!#tfC!#qIa4@!$dJ$_K!w>$8Q18O3S5E!#o[`2NQ5D!zwE2N!z_G!t[+!#o,>!#o#@!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!#mt$!#mc<VQ1ef1!#kD$5F!s6'f5!#ki+!#mo&8!sK&G!#X+&>Q1vf3O2Q2Tf:Q2>f3f4!#Qh,!s\%4!#Pm$!#kk18!#kk%5f:O2!s\$!#mJ07!#QK,f:f7!sE+5GQ4]!tO09!#TW,f<O2S5HQ2>f<f:!tZ-4]!tP3:!tP&;f<!#oU$!t1+!#ls':!se+!s9+=O2S5I!tZ'H!s<&>O2Q!#mD&!t3'bf<Q4d!tj%!t`'=O2!s7&IQ2>f=!sG$!#[z0!s+h!#l9NY!#ky7WO2S5J!#Rk2Y!#Rk%5KO2S5LQ4yO2S5MO2Q1IQ!s6&Q2UQ5JQ5KO2Q5LQ5KQ5JQ4yQ5M!#kU/DfEf8f2fMfSfTO!#j]$4i2\!$L[%!#il$\!#i~,?!#j8,!#kp<!$X}7M!#Yq4O!#hq&!#X0$5N!#UV$5N!wY&!#lV~!#lV8\i2]!us&!#l[$]!s+$!#lm<2O6i2^3Hl!tz%^i2_2Hb!s2$_!{J$FQ1Wf3Q1XQ1Yf4f3f2O4O2S5OQ1\O3eQ!%&3$3Q1UO3g0:CEQ1Hf3Q1Tg00kaS5PQ19f3Q1H!#kJ'3O1g02@ZS5Q!$qp$i`S5RQ!%#^1O2S5SO2!#kl83!sn&!#ig+3O1O2Q1HQ5SQ!%#i9E>!#jp,!s=$!tO$Q5Rf1f0O2O2i2`1mpB012`i2a1n!s1$ag0:E^!%$59rOBO<!$ysLg02LI!tB%!#k9%Q!$p['5TO2g02KoS5U!$f5&vQ5T!#_J'!t|&TO2S5VQ5TO3!#4b'5T!#aj$!sO&VQ1vO3!zW$!uY'Q!$pi$Q!$qE+Q1e!#7v2!#I\$!#N}'48!#NS&!#Q8'GO3Q5?O3S5W!#N_%!s[,5W!s7%!#JA,!#H175Bf2!#G?,1!#G?%3O2S5X!#G=Cg02Lk!#<]N!#D/96!$,:E4>g017Y!s4$=Q4YO3S5Y!$,J+!$;>V5!$/^$!#Ho&Q5C!$-=/!#@4W!$1c$Y!$1c'!$/>'!#E2H2M!$E005Z!#>r[!#>`3!{1$f4!#>_'5Rf2!xX%[!z}/!$gY%5FO!$$F&lf4!%:C+b!s['\!#:AKYf!#=p%!{b&=!{b%<!{b'!s1$!s?&f1!|+&f2f6O!#5v$4i2b2z!$`m$!#5e$C!#6HA4O4O6g0:FES5]Q1Ef4Q1Gf5Q1KO2O3g0:Fcf5f4Q1KQ!#5k$4!#{<$b!#3S'!#{z%!#5I8!#3z,!$}m/<!%-yOQ!~G82GQ!#Ze'!%-C4!#R5/2O2f1Q!}^F!$:KG=!$:Kl2MQ4=!{f&!#P&3!{9S!{&-bQ1vf!zT,1f3O2!s6$!zKC!%-T'!#6y0f2f4O!y\%4!yhG!#<s%5O!#<X'!yt+Wf5f2O2!#Wt$ei2c3Hw!$8A$ci2d3Hd!#:_$di2e1V!s1$e!#:p$i2f1d!s1$fi2g2w'!s2$go").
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
