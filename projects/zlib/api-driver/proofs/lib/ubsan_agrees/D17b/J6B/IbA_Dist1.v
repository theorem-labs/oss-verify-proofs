(* E24b, IbA_Dist1 (          ): a length symbol's extra bits (infback.c [:511-519];          0xca4 the symbol's end,
   0xcb8 extra = op & 15 to state + 100, the NEEDBITS(extra) loop at 0xccc with in() at 0xcd8, 0xd20 length +=
   BITS(extra), 0xd44 the distance code's setup). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6 InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_LenSym2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IbA_Dist1 () := KReplay.lz_vm "#$:VI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!w>D1!w>>Z!vq/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z2lt!u4@1!s`<3add!sC=po!tB=6modulo!w{83and00!sa<4lan!tD=2le!voA;bv_unsignedC!tM8notK!{DC2!tO<9land_ones!sk<4list01I4!si&9micromega:ZM!s1';!s~%!x\$!{D4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!#5#:1!va=bool!#8R-!sF81!tZA=!tZ0C!yQ<4fi!}>>=mod_pos_b!uB%!w,G5!wwE7!#8S=N00!~YA5bv_eq!~S86eq_!z[5!w:'x00I!#9;U6CatSim6msteps00C:!sjU4D17b3D6U6Segs6u8s6u_segs!#:t`mkst!t]g7s6u_rom!t\W7CatExec6wbytes!#>n:?!s<26BvBase=Z_to_le_!sc$!{Y<3nat!#<n3!sE21!#<NY9!#<N$Tac6reg_in!#8@A2!}OB!sF-5Lists7ListDef6Forall02I!twY6!tw%8sidecond00C!sobc_denot!vWd3mkEC!wc<app!waeNoVals!snd2F0!udeF0'K!x1j1K!#H-?5Instr;branch_!sX&!#Duc4expr02!sok!u:U!tIl6!sok;!u:T6!#C3?2!#BmE8!sJF!#<;E!t9G3!sJF7!#=uH1!#<L75False!#4@[!#LR-e!#?N6!#Gy:2!u'D5Psatz!wu8!sO82!tLN1!xr@3!tAK4!xS>3Pol!#QNA3!#9gB1!#8v`9scs!#8wi=!t`%_of_rev!#GB73and!y{:!#Sq$!#7gd7pins_ok!#HP<prod00I!#3ci!#IA=!t7$!#LQE3!|gfvv!vXd8vb_goalsI!#Bi?!wie8f!t7&!x[erg!sp$!#BS`6region00K!smh!}Hb7flat_ok!#BR<snd!t1a6sok!t0@fst!#IbJ>Riscv!sE+8store_ok!xJd>symex_!sv+!|U5;ZifyClasses;rew_iff_rev!#3f2Peano2le!#XG7!sk/5mkrel!#^P<of_nat!sF34Znat5Nat2Z6inj_le!t5B7!tz&!sMB9and_morph!#Rn78!ud%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v`Eapp!v`=to!v`7!#bo+sub!#3ed!~s&!#3ed;!zA&oundC;!ssU!#T9$J6B9IbA_Dist13FXG5dxA_C!#3s`9sym_state01!#5Tasentry!#5Tc!sm&!t\b!uN-!#R`a3run!xpe!uK$!t_%!#6,;6length!#8Earegs!#66\!wL+_reg!#<Gechanged!soesr_pins!uMa5sr_i!#;;binv!v~d4s_pc!sia9mem!#H@_!v2+_log!#8i8!#dY$_r!#ho9x01!s^<tra!wtc6sr_ge!#cC]J6B;IbA_LenSym24ls_E!#6~m4dx_A!#gn8or!#3}\MemRel4cel!#?%<3mu!sC==pow_le_mono_r!sM<>pow_pos_nonneg!t}W3J6S7InflMem>zalu_sll_sma!u1>:pow!tA'!#>C49SatDivModCZ_mod!sP&!s,&!#S3J5!sOK7!#XBE1!sJF6!#N\D5!x~Z!#P8-zalu!#\sF5aluop03!#b`j5!#^8S5!#_[j!u:l3!}Fa<cell_read_!#EO=9mod!{f&!#GtAeq_iff!yME4!#r\_3rdn!$$pC1!#qFRbytes_le_to_Z!v&<7add_0_r!#FppL_C!#?3c4RVal!z_k@!sok<!#3#d6szwrapC3!#{b$7tactics<f_equal_help!#=&]Aux>!t0%32!{L&!#<<pL".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(* the code points: the extra loop's head, in()'s return there, length += BITS(extra), the distance code's setup *)
Definition dx_L : Z := (addr! (AddrU.f_inflateBack + 0xc94)).
Definition dx_R : Z := (addr! (AddrU.f_inflateBack + 0xca4)).
Definition dx_A : Z := (addr! (AddrU.f_inflateBack + 0xce8)).
Definition dd_S : Z := (addr! (AddrU.f_inflateBack + 0xd0c)).
Definition dxL_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0xc94))] [].
Definition dxA_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0xce8))] [].
Definition ddS_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0xd0c))] [].
Definition dxI_C : cfg := CFG [] [] [ELit AddrU.f_ib_in] [AddrU.f_ib_in] [].
Definition dxF_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x115c))] [].

(** a length symbol, extra = 0: to the distance code's setup *)
Lemma de_x0 : forall (M : word -> option byte) (R : bvmap 5 word) (S op : Z),
  getr R 19 = zw S -> getr R 13 = zw op ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < op < 256 -> Z.land op 32 = 0 -> Z.land op 64 = 0 ->
  Z.land op 15 = 0 ->
  (forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw ls_E) M s6u_rom)
                (mkst R' (zw dd_S) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 0)) s6u_rom)
    /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S op H26 H13 HS HS2 HSa Hop H32 H64 H15 WS.
  assert (E15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  unfold ls_E, dd_S. symex_pc_lit.
  symex s6u_segs ddS_C 12%nat [false; false; false; true] (@nil (option expr))
    [(19, EVar 32%nat); (13, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 256)]
    NoRegions [S; op] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xc6c))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15 in *. all: rewrite ?H15 in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DX0" G end.
  exists R'. split; [exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** extra > 0 and bits >= extra: to length += BITS(extra) (a3 = extra) *)
Lemma de_xb : forall (M : word -> option byte) (R : bvmap 5 word) (S op bits : Z),
  getr R 19 = zw S -> getr R 13 = zw op -> getr R 25 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < op < 256 -> Z.land op 32 = 0 -> Z.land op 64 = 0 ->
  0 < Z.land op 15 <= bits -> 0 <= bits < 64 ->
  (forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw ls_E) M s6u_rom)
                (mkst R' (zw dx_A) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 (Z.land op 15))) s6u_rom)
    /\ getr R' 13 = zw (Z.land op 15)
    /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Dist1 ()) [] "#%JCp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1S1=pB1000g002]Q!t=$3IS1>!t4$!t+&?O1S1@Q1:O2S1Ag003nS1BQ!s%$g004LS1CQ!t4$4fS1Df3g005hS1EQ1@g006KS1FQ1>!s%$4!sy%GO1S1Hg006iS1Ig007ES1JQ1@Q1HO2dO3O2g007hS1Kf2O1O3Q!t1$Q1Df4Q!t#$Q!sz&2!s+$!tx&L!s,%MQ1IQ!su&M!su$S1NO2Q!ss55!ss4!si$O1S1O!sk-O!tb&!sh+g008mS1Pg009IS1Qf5O2Q!s5%gS1Rf6!sx$!wu+>Q!x/4!v/'!u0&SO1S1T!tJ%!s$1S1U!v'$:DS1V!s}'!s\&WQ!vx,>Q!sk%X!sA%YO1O2S1ZO2!ud$Bg00:aS1[f7!sZ$6O1O2Q1Q!uA$;AS1\Q1PQ1Qf7!u?$!sL&!tw%8!sx%]O1S1^O2!sx-;\S1_f8!sR$!z3$`!s{&!sH%Q1_f9!sC$!zK$a!sC+!t;&Q1_f:!sF$XO1S1bO2S1c!uc$<:S1dQ1cf9!t>%\Q1dQ1Qf:!tl%:Q1a!s?%:!sB'Rf>!u%->Q!vk,S1e!sz%VS1fQ19f0O2S1g!sp$Q1g!sa32!t\$!sa'hO2O2!se$=@S1i!uN$=fAf1O1g00=YS1jQ1<O1O3O1!|X%i201xpB1120g00>;f=!t'$!}Y$kg00>^S1lg00?>S1m!sl$?jS1nQ!s3&@JS1oQ1B!s3%hS1p!s3'AFS1qg00AjS1r!s;'BUS1sg00C4S1tQ1tg00CTS1ug00D4S1v!wn%D_S1w!wW$QO2S1xg00EBS1yQ!s<&kO2S1zO4g00EiS1{O7g00FIQ!t6&Q1uO2S1|g00Fkf0f2g00G]S1}g00H7S1~g00HWS20O2S21!vB$~g00I7f0f2O2Q20O3dg00Ic!tR%f1O3O4S22i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!xs%!t}$f0i247__arith!sD$4!z4/=Q1bO2Q1[f=Q1VQ1W!uZ%23O2!{X$JBf>Q23Q1l!w>$Q!wF&Q!wA&Q!w<&Q1q!uz,sQ!w$$Q1uQ!vv$Q!vf$JiS24g00KPS25!s<$!vq%WO2S26Q11!#5J$3O4Q1{O7Q1|Q22!uf%!uZ%!uQ'!{w$23O2f0!uF,!{^&Q1[!t~$O2S2!}W%Q27!s6$!zY$L3S28Q10f0O1Q10f1O1!sa$CQ10f2O1f1f0!v<,ff3!w\$!s/$1O2O3S29!zz%!sI,2f!~~$ff2f0O2!sc&0f3O1!sA$3!sV%S2:Q29!sB&4O1!t$$3!#9H'LQf2!tJ%f0n20010!s#$12!s-%0i252b2pB0125i262b1!s2$6i271n!s1$7S2;Q!uR42:!|n$5!s+$6!s+$7S2<f0Q19Q1E!s+$F!#6z0>!s/1>!#7:,GO1S2=O1!s$;S2>Q1IO3S2?Q1KQ2>O1S2@Q1}Q1BQ2>!#5e&Q1fQ19Q2?!vV$!s1$@O2O3dO4i281H!xC$8S2A!#9t&!tv$!t&$Q1J!s2%O2dO3Q2@O3S2Bg00M5S2!sS$2?!#<O$MQS2DQ1A!s%$\g00MkS2Eg00NoS2Fg00P<S2Gp,2fxfDf1fEg00Q>S2HO5Q!s>'0Q1K!#5F02!v/1!s;-!v6AIO1S2Jg00RJS2KfE!t#$RfCQ1eO2O1g00SMS2Lg00TJS2MQ!s%'g00TiS2N!sl%OO1S2PO1S2QQ1_fB!}q$S2R!z5$2HO5!{o&!#=J&0!#=J&M!w]&SO2S2T!wb$R!#=u$0Q1@O1S2U!#4:'UHS2Vf0g00VPS2WQ2U!#>80?!tZ%X!sy$Q!sG%2SQ1lQ2UO1S2YO3!#?{%W0S2ZO3S2[!ta,!|<$S2\Q1DfF!s2%]!{n'i291q!zb$9O2O2i2:2R'!{C$:O2i2;1b!s3$;Q2;Q!{&12I!uW&^Q2J!z-'I!z-3^!z-,J!z-&!z%'_!z%1I!z%-I!z%&JO3S2`Q!y|&^!s+$!yw,Q2EQ2F!yP+EQ2?fFQ!yd1f1Q2KfF!xj&D!xj&Q2LQ!x>%C!x>&a!x>8!w~&a!w~$2UQ!vt+!vk%G!#4O$!vh%!vc,!v]'!vX%g00WPS2bg00X1S2cg00Y:S2dQ2FfDg00ZAS2efCg00[FS2f!ve$WQ1Bf!s-'A!s-&@Q1lQ1BO1!x[$3g00[cS2g!s0$\kS2hg00]oS2iO4S2jO3S2kg00_4S2lQ2Zg00`=S2mg00`oS2nQ!{X-!s%pQO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=g00b8S3>Q1QO1O4S3?!|V$cQ!v<'cAS3@g00d3S3AQ3=Q3>Q1`O1O2S3BQ!s_-C!s_/Q3@Q!sU,a!sU%D!sU/E!sU0!wG$e<Q1kQ3=O2S3F!sR/G!sR-0g00fEQ!wp%!u;%HO1S3IQ3FO4S3J!~]$cO1O3S3KO3S3LO3S3MO3S3Np-0!};$!#?#0g00g7S3OQ1B!~e$3PQ!#CG+gUS3Q!#?66g00h9S3R!#?R8!#?i@Q24g00h]S3S!s7$3O2S3T!#?T%S3Ug00i@S3V!sk7f3O6S3WO7S3XQ1jQ1t!tv$id!tWU3Tg00jHS3YQ1x!tL&O6S3ZO8!#A%:i2<4__x!#>2$<i2=4__p!s4%=!v|'!#K\&0O2S3[!vq%!#3A$Bf1!#L,&joS3]!#3%'!#3/&<!s+$=f0Q1PfBQ1^O2fBf:O3!#B<$Q!#IC%Bg00kLS3^Q2j!yG$Q!s1&!yJ&2S3_O3O1eQ!#3W%!sC$?O4eQ2b!y`$kQ3CQ3Mf8!#7>%!sf&BO2Q3_O3!s_1C!s_1EQ3Lf7!s_1D!s_8E!s_1GQ3K!vC'!#4u$mg00lQS3`g00m=S3a!uR%mfS3b!sJ$OO2S3cQ!s?$Q!s:&MQ2NO1O2!s6'NO2O3S3d!vv$nOS3eO2!{J'O3!{L-o;S3f!tL$!#GX$f1Q!s612Q!{l%2O2S3gO4O4!#G{'!{k9!yvB!{D%SO2S3hQ3YQ!{J+!zw'!s};!|e\Q3h!t1'!|M:4O6!tN/ZO8!{T=!{L'>4__x!#:W$>!{R1B!{>'!#H{$!{a'2O2f3!#>3&f!#SH%!{V4!{\1>!{b,dQ2RfAO2Q2RQ1[fB!#Jd$3if4f7O5!{r2!zA'FO2S3jQ!{`7G!zF1!#5z'!u<-!zN&Q3`Q!zD'oY!s-$10!#[z$10c!#Wj$2Q3cO3Q3dO3Q!z&9!ym&!s+0!yo$3O2f3!z,'O4f2!s2-!#O/'!z4i5O2S3k!z4g!y_:5O6!tWBkQ1y!t]'!#[F%2S3l!#6h&!t^,!#7LA!sm$!s]+!znD!zf%i2?4__x!s:%?!zt4!zw'2!zw&f4Q1d!#Ps$O2Q1df!{#$!zi@?!#7S,Q1QQ2R!zp$fAQ!zh&6!zh'dQ3j!ze'IO2O2!z]1JO4eg011A!z_%O2O6!s$'g011bS3m!sS+!#>H$3?Q3NO3O4S3neQ3ng012j!sd$!s}$EQ2efDQ!#De-C!#Dm3!#De/Q2gO3Q2hQ2iO4S3o!#Jn%cQ3J!s/'!#?l&!#@I'!#A%'3?!#?[+!s$'S3pf0O4Q!u1%EQ3oQ3pO4S3qeQ3qg0149S3r!#KT+E!#LI&HQ1IO!~M$sQ1KfD!|f%!#Ma,EQ2SO2S3tQ1KfC!#@w$u!sH2!sr&O!sr+vQ1Kf!ud$S3wg014TS3xO2S3yO2fAQ3rQ3uQ3yf@!s1$wQ3xf?Q1IO4!#8S$!t''!tb$!x8$efE!v~0D!w-4!v~?zQ2nQ!#E^${O2!uY1!uO$Q3^Q3zQ3=!sD4v!sD-I!sD&3x!#a$$S3|eQ3|eg0150Q3zfEQ2Wg0169S3}!#4s$6YS3~O2S40g017bS41!|r$~Q1HQ3{O4Q2WQ40Q!s=,MQ3=!s=6OQ3IO4Q1lQ40!u['S42O3S43eQ43Q3r!#d0+EO2S44Q1PfEQ1ZO2S45!#dO%!sH'DO2S46Q1PfDQ1^O2S47O2S48!sK0CO2S49Q1PfCQ1aO2S4:O2S4;!uv$S4<O2Q3rQ44Q4!#]k$!#^f1!#FV+!#5W;U!#4AH1xQ1y!#6V+S4=!#4BB!vU$[!u>&1O2S4>!#3\-f0fFf@O2!#37&!u3W!u$?g018BS4?!#6N&!#`}$U!#R<$4Q!#a;$!#a0%Y!|4$4@!uS+A!#7NK24Q!s^+!v0G1PQ1Rf0!tX$!y/&BQ1Pf1!s3$!v?4?!v?'O4!xW$8Q4<!s/$6Q47!#LJ8!xcG!#Je'Q!x6E!#9>/3\Q!x51!#I4-E!#I4$Ef=!#I4&!tp]!#=-9W!wWG!xZ&^O2!x?+C!#<i,4C!uiP1\f1Q1Pf0Q!#pd&!wt$^!wt1!#;_0fE!u~1!x+&;Q3x!s/$9Q4:!v:s4=Q3W!u]/!xHQ!#3y'0O2S4Df1O2!xY>DQ1aO2fDf9!xY~!xYMa!xY-E!uz/E!xY[a!xY-a!xY:46!uw/O4!#<+0!vn&g018eS4FQ2efF!#<-/E!#<63!#<-=4GQ3;O2S4H!#mn$4HQ1Z!#vs'!#n>&4FQ4GQ3<O2S4I!sO&I!zv+!sO5HO2S4J!sO&J!ul'!#<J'4KeQ4Keg019jQ4GQ2WQ3}g01;4S4LQ1BO2S4MQ41Q!s4$Q3;Q1Z!#<#%!s=/<Q1^O4S4N!s@4HQ1aO4S4OQ1lQ4MO1S4P!#<G&QO2S4ReQ4RQ1IQ3xeQ3xeg01;SQ2efG!vi0F!vq4!vi=Q4PO2S4SeQ4SQ3rg01<]S4TQ2FfIQ2efH!t$0G!t04!wk?UQ41g01=fS4VQ1~g01>mQ3{Q1eQ1hO3S4WQ2ZO4S4XO4S4YQ1\Q!tH'!sb$Q!s]$Q4WQ20O4S4!sR$[!wW$Q3r!#sk&RfGQ1eO2S4\O2S4]!#|G%GQ1hO2!#vF&aO2S4^O2S4_Q!#>X~!#>X%!#<W2!tm$`O3S4a!}P+b!#>qNQ1Rf1!sn&c!#;`3HfB!#;`&S4d!uWY!#=|J!uQ3hO2S4eO3S4fQ1y!#?0,9O3S4g!ue+h!ueG4B!x+&1!t#&iQ4^!ue6AO2S4j!#3p+!#yh'RQ3^Q4UQ3{O2S4k!vP&lO2!s~%Q4k!y,%4!~c$S4meg01@4S4n!z1$WO2eQ1~p-0g01A:S4o!zB'XO3g01AWS4p!z`'g01B\S4q!sI-S4rO4Q!ss&rO2n!#y4&20101eQ4YeQ3rQ!{'$!#GG%4]Q4_O!$+\'e!uo&sQ1!#rc$1C9S4t!tB%1KQ4\O1Q2QO4Q20O3S4uO2!x^d!{YE!#<S:bQ4h!#T@F!xJ'P!#F|%!wx/f2!#q4$!wi&f2!wh/!#T-4!xn%fB!#dA'3rQ4sQ4u!uz4!$%MO4`!}n$eO!$%$A4s!$$x&g01D9!xz&\Q2QQ!}0~!}0-4aQ1zO3S4v!u#$g!#H<M!|l'Q4cQ1k!w&&!vz/Q!|b'g01EIg01F4S4w!#eG&Q2Q!wk&FQ13O1!$,t$4xg01FNS4y!#:e%4wg01G3S4zQ1dg01GS!sg+!s_+}!vH$F!#_5&2QQ1k!s<'!s{${O<!x>a!#4L%!t1+1yQ1z!xKDx!$-E'4!$6d/H!#3O%|Q!$6A/Q4|Q4z!#u2$4}!#>e$f;f1g01H5!sd,I!sd&~!#{9$f1O2S50O2S51Q1PQ50!sq$~Q4}O2S52O2S53!|2%!sG21k!#?q%54g01H!sF$53!sL4Bf0!xc$0Q1kO1S55O2S56O2g01IES57Q51O1Q4y!v@$!}L%!sY-P!s=&57Q1Pf1f0O2O1i2@1y!sH$@!sN&5!s%$!wz%50O2Q52Q56g01!$5F%!s%2R!t20!s19R!sS'!#WQ%JI!s7%g01JlQ1R!t[&4O2i2A1m!s]$A!s+$7!v]$~!t]&4~O2Q4}Q55g01KP!zV&!s%%4zQ4z!tO:4L!sg'zf0O1!#}@%0!z]&4{O<OBO<O6f0O4Q54!s{'!~O3!#fm$g!#fNN!#l]V4a!#dE/S58!#JAAlQ24Q4vO!#eT3!tL:!swJf!sw+!#enH!vU'!|+'0!|+%5!{~$!#K&%RQ59!{T+!sQ&4c!$7g$Pf2Q4i!#8k/!#em'f0!|q&3O2fK!$7Y$2124i2B3Hx!~:%BO2i2C2Hx!t]$C!xR%O8!#Kp&4m!s+$!#<n%Q!#<i-lO1g01L5g01LUQ1h!$+d%!#<z%O2O2eQ!#>]+Q4WO4!#?4%Q!#?/+ZO3!sK0q!s?-S5:!#>}'5:!#>}5[e!#Ml%g01M2!sk+2WQ3}!sn%O2S5;Q4XQ2WQ5;Q4ZQ1lQ5;!#Hp$S5<O4S5=eQ5=g01N<p,2fxQ2Fg01OIS5>Q2vQ2WQ1~Q2Z!s/F0!{c$~!#fu/5?!s;$;Q3~O1O1S5@Q42Q4QQ5<fI!#JU%H!#Jm3!#Je/S5AQ2g!#Jf$Q2>Q2@fJQ2Hg01PZQ3>Q2IO1S5B!um$~Q2n!#:<%!s4+!#xn%!s9/O!s40P!s40Q!s40o!s40p!s40q!s40r!s40s!s40t!s4+3D!s=-v!s=,F!s=-x!sb0y!s40z!s40{!s40|!su,{!s=-~!sK/30!s40!v5032!s403!su,I!s=-5!sK06!s407!s408!s409!s40:O1Q1l!y+%3!s$aS5C!#iM$QdS5Dg01Rk!#Pe%2QQ3FO4!{Z$DO1O3S5EQ2MQ3H!tZ%!#TN2F!$><3!s%~!s%^]!$?w<!s$wS5F!#5,$!vP%!#WP'O!vb32N!vb&!sW$1S5G!#X?4!#D'&!sB8O!s=9P!s=9Q!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!xQ932!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=%!#_i&!s$c!t-$VQ4W!s/,1lQ4V!#4T$HO3Q1l!#=\%4VO2O1Q5H!s9&!s%&~Q1BO2Q4LO2Q3~O2O1O9S5IQ3pQ1}!#bi$T2S5JQ1n!#|z$2S5KQ41Q!s9,Q!sU$O4S5LO2Q1CQ5Kg01U<Q2FQ!#><%0Q5?Q5@g01V>Q2>!#=S$g01WKQ1BQ5AO2Q5<O5Q!#~/&8Q5LO3dQ2!#O=$:Q2@O2f4f3!$Rd%L!$H%-g01WkS5MQ2efJ!#b8/!#>Y4!#b8=5Ng01Y1Q5IO1S5O!$3A&!$Lh&Q!$Lc$1Z6g01[?Q42g01\HO2Q5OO2O2Q2ZO3S5P!#|@%!$HC$L!$HC-i2D1rpB112D!u+%]LS5QQ2FfKQ5NQ5IO4!$JD1JQ2@fKQ!$Q&43^Q!t}$^Q!t}&R!$P4$1_TS5SQ5NfKg01`\!sD&TO!$JM&!#F{$i2E1RpB012EO2!$Kl/!vd%K!vd0J!vl4!vd?UQ!vZ0!v/2M!$KL3D!tE$!u}$LQ5U!u}7KQ2@fL!u}:UQ!us%Q5SQ5UfLQ!ud4!u_%!$NK=LQ2?fM!t-32^Q2KfM!$NL%K!$NL3J!$NL$5V!$NL=5!}@$!$NL5N!$NL@f0!wV0M!wV0L!s-&K!wf+!wV?W!wV@O!wV?NQ5W!wV7MQ2@fN!wV:W!wV/WfN!wV5!uN,N!uN0M!uV4!uN?XQ5Of1!uN51D!$_r$Q1DfP!uT?OQ5X!uT7NQ2@fO!uT11!uT'X!uT/XfO!uT3!y|>PQ2?fQ!y|9Q!y|&O!y|4N!y|&Y!y|?Y!y|:R!y|D!wN%P!wN0O!s-&N!w^+!#rH=5Of3!wK86!wK'S!wK?RQ2efQ!tM0P!tU4!xu?Z!x17QQ2@fR!w114!x1'Z!x1/ZfR!x14!uB57!uB'T!uB?SQ2efR!uB0Q!uJ4!uB?[!uB7RQ2@fS!uB15!uB'[!uB/[fS!uB1!zK>TQ2?fU!zK9U!zK&S!zK4R!zK&\!zK?\!zK:V!#c%$]!zN@!w?2!#Z]$!sZ2!w9-VQ2efU!w90T!s-&S!s-&R!w9@^!w97UQ2@fV!v;18!w9'^!w9/^fV!w92!ti+WQ2efV!ti0U!tq4!ti?_!ti7VQ2@fW!ti19!ti'_!ti/_fW!ti/!xz>XQ2?fY!xz9Y!xz&W!xz4V!xz&`!xz?`!xz:Z!#4GD!vc$YQ2efX!vc0W!s-&V!vs+!#4L>!v`5YQ2@fZ!ud1<Q!$Av'Y!t;0X!tC4!wx?a!wF/afZ!wF1!tT0ZQ2@f[!sB$S5b!s=+=Q2JQ2Kf[!w=&Y!w=2[fX!$tZ%!t#+S5c!#h:'!t2%!sv0!uO+Z!uO0Y!uW4!uO?dQ5B!uO+df[Q5E!uO;[Q2@f\!v}1>!uL&\!uL&Z!uL4Y!uL3!y0%ef0O1Q5cQ2AQ2Bg01a`S5e!#J-$!s+$!tI0]f0f^!tH1@!tH&^!tH&\!tH4[!tH5012;f1Q2?f0O6!t22\Q2?f]!t31?!t3&]!t3&[!t34Z!t33Q2_Q2`Q!uB&J!uB5_Q2?f`!y6&f!s=+Bf0Q2Kf`!t8&^!t8&S5g!t;,]!$W>$5h!uK8^!uK6^Q2?f_!uK1A!~_&_!t9&]!uK4\!uK45eQ1BQ5h!y}$!t00`Q2?fa!t01C!t0&a!t0&_!t00!${r%!t$%i2F1z!u:$Ff0Q1_f]!#4'%ifO!uD+!vE/!t%&`Q!v7+5i!tx51[f^!u;$!s3$\Q4D!$9P$!uN%!t>&OQ1_f^!t>&jfPO6Q!$#N'5j!#w^$5j!%#$'1b>!#6f:bQ2?fc!u{1!#6f&c!u{&a!#6f3`!tI&k!#6f>kO1S5lO!#6i6d!#6i>fDQ3r!tu2aQ2?fb!tu1D!tu&b!tu&`!tu4_!tu&mO!$yb9DQ2SO2!t|$mO1O3S5n!t|1]Q1Dfc!t|5S5oO2f1Q3rQ5nQ5og01bX!s{+1NQ2UeS5pO2S5q!#5E+a!#5E/`!s-&_!s-&^!#5E=g01c6Q5CQ5p!{E$1!uj$[f_!xR%1S5rf@Q5p!$#Y%:Q5rO2O6!u=&5qQ5r!yx&:!s`&`!}H&sO1!s;$CQ1:!#MG$1_fa!vW$O1S5t!}^'Q2C!|W$k!zV$!v_%K!#5a$!sJ'F!tJ'lO2Q5sfRO6Q3tf0O6i2G1QpB212Gf<!$@z$i2H3L1!$c$$Hi2I3Hms!s3$I!s+-8!s2/i2J4__rc!s4$J!t@$Ii2K4Hinv!s4$K!#{}$n211100001012!#s]%!sF$8i2L3Hfr!s3$L!sSEM2H!#W7$M!sRC!zw&!sL&0!sL-!%/3$i2N1e!u-$Ni2O4Hsok!s4$Oi2P3Hfb!s3$Pi2Q3Hv!s3%Qi2R5Hpin!v3%Ri2S4Hsc!#x#$Si2T3Hs!v$%TQ2Jf0!$_$%8Q2@!s3/!#B>;BQ1Kg01d;O1fC!~]3!sA$eIO1Q2KfC!|m&A!|m4@!|m&u!|m;0Q!%B6%Q5u!#BS&1!#]N'Q!%'--2X!%B-+2X!%$L%!sF%NQ!%&}&Q2ZO3!#3O/D!#C:@e!yu'U3E!z&&Ui2V2WS!sH$Vi2W2H!%'#$Wi2X3H15!s3$Xi2Y3H64!s3$Yi2Z3H3!s{%Zi2[3Hop!s3$[i2\3HSa!s3$\i2]3HS!sM%]i2^2H!t4%^i2_3H2!ss%_i2`3H1!|?%`i2a3H26!s3$ai2b4bits!s4$bi2c2!t5&ci2d1!sr%d!s+$Ei2e1M!s1$eo").
Qed.

(** bits < extra: to the extra loop's head (s2 = bits) *)
Lemma de_xl : forall (M : word -> option byte) (R : bvmap 5 word) (S op bits : Z),
  getr R 19 = zw S -> getr R 13 = zw op -> getr R 25 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < op < 256 -> Z.land op 32 = 0 -> Z.land op 64 = 0 ->
  0 <= bits < Z.land op 15 ->
  (forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw ls_E) M s6u_rom)
                (mkst R' (zw dx_L) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 (Z.land op 15))) s6u_rom)
    /\ getr R' 18 = zw bits
    /\ (forall q, reg_in q [11; 13; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S op bits H26 H13 H24 HS HS2 HSa Hop H32 H64 Hb WS.
  assert (E15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound op (2 ^ 4) ltac:(lia)) as L15.
  unfold ls_E, dx_L. symex_pc_lit.
  symex s6u_segs dxL_C 12%nat [false; false; false; false; false] (@nil (option expr))
    [(19, EVar 32%nat); (13, EVar 33%nat); (25, EVar 34%nat)] [(32%nat, 2^63); (33%nat, 256); (34%nat, 16)]
    NoRegions [S; op; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xc6c))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15 in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the extra loop: one byte from next, then the head again (s2 + 8 < extra) *)
Lemma dx_pull_loop : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte ex : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 18 = zw bits -> getr R 25 = zw bits ->
  getr R 10 = zw have -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= ex <= 15 -> bits + 8 < ex ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (nx + 1 <= FR \/ FR + 256 <= nx) -> (nx + 1 <= S \/ S + 7176 <= nx) ->
  cell s6u_segs M (S + 116) 4 ex -> cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dx_L) M s6u_rom)
                (mkst R' (zw dx_L) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 25 = zw (bits + 8)
    /\ getr R' 10 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Dist1 ()) [] "#'`fp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1S1>pB1000g002]Q!t@$3IS1?!t7$!t/&@O1S1AQ1:O2S1Bg003nS1CQ!s%7g004LS1DQ!tF$4fS1Ef8g005hS1FQ1Ag006KS1G!t,/Hg006iS1Ig007ES1JQ1AQ1HO2dO3O2g007hS1Kf7O1O3Q!t%$Q1Ef9Q!sw$Q1GQ1?!s%$!u~$LO1S1MO1S1NQ1IQ!ss&N!ss&Q!sn5:!sn-!v9$O!s^-O!s^$S1P!sa8;!sa-2Q!tI%QO1S1R!si-R!si&S!si8<!u<1!xN%?!v9+TO1S1U!s2%V!s{-V!s{&W!s{%8!s{1=!tf1!x,$XO1S1Y!si-Y!si&Z!si8>!si-!uN$[!sa-[!vl,Q1HO1S1\O3g00;AS1]g008mS1^g009IS1_f>O2Q1^f>g00:DS1`Q1H!w{-!s%+!uh&aO1S1bO1S1cO1S1dO1S1eO2S1fO2O2!to$Cg00:aS1gf?!so$!{\$hO2Q1_O3Q1^Q1_f?!tC$g009gS1if@!v&'!w#+!|a3Q!tH%jO1!s$5S1kO2Q1f!tN'Q1gfAQ!tA-]g00<:S1lQ1_fAO2S1mQ1^fAQ!ud$f@O2!u3%]Q1mQ1lfA!t]-!w_$nO1S1oO1S1p!sP+^!ss&!sp-!s]$!v6$qO2S1r!sR+l!s@$3O1!sW+g01LUS1sQ1f!sB'O2S1t!tW/^!tW08!ua%uO1S1v!t~7!w\$w!s@%^Q1ifF!|/$fBO2g01fYS1x!tX$ifIQ1kO2fJO2!s7&JQ1vO2fI!sc%!sM'F!th,fK!sR+K!sR%F!sR1G!sR;kO2fGO2!tR$g3S1yg00NoS1zfOQ1ifL!uX-?Q!xN,S1{O2g00TJS1|Q!s%'g00TiS1}!sH%~O1S20O1S21fFO5Q1yQ1zfPQ1ifN!yg1Q!s}+2!u+$!sx,Q2!s<$3O1S24O1S25O1S26fI!sv+QfJ!sQ$}O1!s<%:!xA'ifQQ2!uP$0<VS27Q19f0O2S28!wI%28!sJ%!tY0M!tU%9!s,%:!z9%g00=@S2;!z~$>fTf1O1g00=YS2<Q1=O1O3O1!#8W$i201xpB1120g00L3S2=Q10f0O1Q10f1O1!tl$DQ10f2O1f1f0!#3>%CQ27f3f2O2!s/%1O2O3S2!#9V%!sI,2f1!sI%2f0O2!sc&0f3O1!sA$3!sV%S2?Q2>!sB&4O1!t$$3!#:J'LQf2!tJ%f0n20010!s#$12!s-%0i212b2pB0121i222b1!s2$2i231n!s1$3Q!uO42?!un$1!s+$2!s+$3f0Q1!#9a$9!y`1?!#3M&!#4v0!w?%!s$7S2@Q1IO3S2AQ1KQ2@O1S2Bg00G]S2C!v;$@O!#3h&!x[$Q2A!vH$!s1$BO2O3dO4i241HpB2124S2D!#7X&!tn$!t/$Q1J!s2%O2dO3Q2BO3S2Eg00M!yq$2A!#=1$MQS2FQ1B!s%$]g00MkS2GQ1zg00P<S2Hp,2fxfUf1fVg00Q>S2IO5Q!s>'0f1g00RJS2JfVQ1KQ1ifT!zk$!yo$SMS2KQ26Q1ifO!}p,!x]$2IO5O3!y\':Q1Ef0!#9d&O!v@&LO2S2M!s~&Rg01h6S2NfN!#6O%QO2O2S2OO2!#:T$!sq7R!sq&PO2S2Q!sq&QQ1!s[$S2R!s^;V!s^&SO2S2TQ!sO=Y!sO&UO2S2!uz%sfP!uc-!ti$0Q1AO1S2WQ1Dg00H7S2Xg00UHS2Yf0g00VPS2ZQ2WQ2LQ!s/&U!s/&!#>Y/@!yZ%[!tD$!sG4UO1S2\!sB9?Q1T!sc%]!sG/2P!s/'Sg00>^S2^Q2WO1S2_O3!s$02g00W0S2`O3S2a!v%,!~$$S2bQ1EfW!~N%!#3J&51q!|N$5!#4-$O2O2i262R'!}2$6O2i271b!s3$7g01hSQ1HfOQ1pQ2^g00?>S2c!y`$?jS2dQ!s3&@JS2eQ1C!s3%hS2f!s3'AFS2gg00AjS2h!s;'BUS2ig00C4S2jQ2jg00CTS2kg00D4S2l!#?1$D_S2mQ1CQ1_O2S2ng00JiS2oQ!s<&HO2S2pO4g00EiS2qO7S2rg00FIQ!t9&Q2kO2S2sg00Fkf0f2Q2CQ!xU$HWS2tO2S2uQ1D!s9%I7f0!#5{$tO3dg00Ic!tK%f1O3O4S2vi284__ff!~C$8i298__varmap!s8$9i2:5__wit!s5$:!#>h$!tv&wf0i2;7__arith!sG$;S2xp-0Q1CQ2^!vh$Q!vp,g7S2yQ1C!x8%zQ!vp,gUS2{!uX,iQ!va$Q!v\$h9S2|!sB:i@S2}!sB7f3O6S2~Q2g!sD7Q!wU'h]S3!t{$13O2S31g00EBS32!wU'pO2O4Q!wM$33O7S34Q2<Q2jO1Q33O8Q2sQ2v!vY%!vM%!vD%i2<4__x!#8U$<i2=4__p!s4%=!v<&1]f1Q1lf0!t3$S35O2S36Q1lf1!s8$!{B%!{=$<!s+$=f0Q!#Cz$PO2S37fPf>O3!w;%O5!sA$`!{>$O2S38!#CI&!t&$9O2g01i:S3:Q1HfPQ!wj;Q!w[,Q!wV9Q!wQ9!w-@Q2nQ32Q31!vi+;Q2~O7!vi,;!vi=!va%!vY%S3<!v\+!v&&0O2S3=f1!#C'%_!yq$3>!v\5S3?!v_$fQ!v3$fQf?!v\+4!{<'!v_$P!#Cf%ibfNfQQ!vR$Q1eO2S3@Q2w!t6%!s7$!s]'f!wu-000S3A!sK'HO2S3Bg014TS3Cg01k1S3D!sw%!#?e$!#>~$>2Ha!uZ$>S3EQ3BQ3C!si'!t'/!sF$F!ta'!xJ$G!ta-p!ta+39!ta3H!s|&!tL&p!tL,!tF'I!tF0!sh0!sF$J!tF%fUO2S3K!tE+fVO2S3L!va0WO2S3M!tQ3N!tQ/fX!tP5O!up1!sq$XO2!tW3Pg01kUS3QfYQ1hO2S3R!tY&YO2S3S!sf'!sA$T!s4'gf[!s9$!td3U!vm'qO2S3V!vm-q!xP,r!s\3W!vm1q!uC5X!uC1r!u<3YQ3Qf]!tt&Z!u7&]O2Q!u%/_!u%8[Q3<Q!{6%^fY!#L0$YfG!{6'i2?7__sat41!s7$?i2@!s7&2!s7$@i2A!s7&!sY%Ai2B!s7&4!s7$Bi2C!s7&5!s7$Ci2D!s7&6!s7$Di2E!s7&7!s7$Ei2F!s7&!}w%Fi2G!s7&!~&%Gi2H!s7%50!s7$HQ3@Q3AQ3EQ3FQ3GQ3HQ3IQ3JQ3KQ3NQ3OQ3PQ3RQ3UQ3VQ3WQ3XQ3YQ3ZQ3[!#4mo3;Q33!#4@,!sM=!#5??31Q!#=a+GQ18O1S3\!#9:'O7!#5>B!#52%3=Q35!#Rr$3>Q1^f1Q!sm$!#8d/f0f\fJO!xA%;!xX%!xM%!xB%!x7%!x+%!wy%!wn%!wc%!wX%!wMU!|:$3\O2!|7,!s4$!~]-!s7$S3]!zu1!|?03\!|?3!#4'0!sb+S3^!|?%!xo1Q!|$&S3_!|H&_!|H2a!|H8`p-0!s%%Q!#b/42ZQ2cg00lQS3ag00m=S3bQ1Cg01lFS3c!s1&oS3d!xO'!#NG$d!#N4%2Q!sK&0mfS3e!sK$!#TK-6O1S3fO1S3gO1S3hO1S3iO2S3jQ!sT%26O2O3O3Q!tF$!st%Q!sD,1O2S3k!sE;1}O2S3lO3!s?'!tt+2!s%~!s%ou!#R+:!s$9S3m!s;7nO1!s$OS3o!s,%p!x-'!vn&3fO2Q3k!#Ka+g00nOS3qO2S3r!yD%Q!s/]!#4i$!#Lk13!#GT,o;S3s!tW$!s+-!#Gf$5O2f6Q!#Kd%O4f2!sD06!sD1O4f1!sF04O2f3!sF/!#63C{!#CzZ2p!#Cz't!#6[+!#I`91mX!s?7O5S3u!sc,!tCDg00KPS3v!s7$pQ19O3S3w!#7%&8O8!tWB!s=;!u8DQ!tuPQ!#K?%!#nY%2S3x!tre2r!s_D!tgL5!#Lj,y!uOL2oQ!u?+S3z!uBG3z!u'`3x!u'$!x^+1Q1oO1O3S3{!tV&!z8En<S3!#LGTg018BS3}!tT$!vS%XO2S3~!#>A,!xJ%40O3S41!v|-@O2S4!w#'!uWB!t/$4!#QK'kO2S43O3S44!sw$~!#?E'!w0D!#N{U!u+0?!uG+5!u1O5!u1'vO2S46O3S47!u1~!u1+!v>$!tyJ!t`%!wY+!t`E!#Rh:!#W688O6!#DjF46!|J'48!tQ\3y!tT;9O6!s|F!~AE!zx-!vCY!t1F!w},!uB9:!uB1!}^An`!w&&3xO3S49Q2oQ!#8c/!s$7!#Hz@i2I4__x!#lf$Ii2J4__x3!s4$Ji2K4__x4!s4$Ki2L4__x5!s4$Li2M4__x6!s4$M!#X$$i2N4__p!sr%Ni2O4__p!sr%O!#F1>3BQ3^!#H-/!#G4$4!#HJ1!#T['7!#Hy&f5!sI2!s<%4O2Q1lf5Q39!#ug-:!#ug,8!#ug'8!#ug$:!#v;0;!sR;vO2f;!sR1:!sh%9!sM+9!sM%!sy&]f>Q1^!sb&O!#yt'_f=O2f@!uA+=O2S4:Q1]Q4:fC!s=%2Nf<f=O2Q!#KN2!s+b!#\?&I!s+$J!s+$K!s+$L!s+$M!#\]$!s+$N!s+$O!#TV$a!#}j%lf^!#ZH%!u@$[O2S4;f\f^f`fa!#XC%^O2f[f4f7f8f=f>fDfEfFfIfLfPfROE!#OXdi2P!#T8%!#Uy$Pi2Q!s7&!#P^$QO5!$%5&1oCS4<g020JS4=fNfQO3Q2OO3!zE,!#T62!#ED-2O2S4>f1!s5&3!#?<$!#EG&!#93E9Q45O3g00jHS4?!#9I+49O3!#3%'!#asCI!}O%!|L-!$&;$iQ2Nf0f1O2S4@f!y{$if2Q4@!#mw%!x^2f0fT!wk&SO2fP!#Yj&!su0O!sH&RO!us$AfS!s}%SQ4AO2!uB$WPS4Bg00X1S4Cg00Y:S4DQ1zfXg00ZAS4EfWg00[FS4F!vj$ZQ1CfV!s-&U!s-&T!s-&S!s-&R!s-&Q!s-&P!s-&OQ2^!w+$!#K52g00[cS4G!s0$\kS4Hg00]oS4IO4S4JO3S4Kg00_4S4LQ2tg00cAg00`oS4M!#R:/!s%_3iO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fg00b8S4gQ1_O1O4S4hQ2ZQ4Cg0216S4iQ4MQ!se%jQ22Q26Q!ur%!se%kO1S4lO4S4m!s]%Q4LQ2`g022?S4ng0231S4oQ4lQ4g!#5p'!z,$p!s8$HO1S4qO4S4r!sg/Q4n!sE$!t3$s!tR$!u&$tO4S4u!tp+4:S4vg01>mS4wQ4!#XL$!t3&3S4xQ4wQ!u-&:O3S4yO2S4z!t7'i!sX'!$+@$!uO'!uJ${O1S4|O4S4}!sU'v!st$MQ!vf%~Q1{!#V]0b!#SZ'50O3S51Q!t>$52!t>-!s\$2!t9+{O1S53O1S54O4S55!uy-t!uy$oQ4t!v#$O!vS$56Q!sP%7Q2^Q4!{9$S58O3S59O3S5:O3S5;O3S5<O3S5=O3S5>O3S5?!#oX~!#oX62o!#oX,5@Q2~O7S5A!#@?&g00id!t#U31Q4?Q2n!#@H&6!#pHH!#pE,^!#pE&5Bf!vp$!#5a%f1Q1_!#6f$o!#;:9=!#:h$SQ1rO2fSfA!#5T'!#5W&g00kLS5DQ4JQ4fO2Q!s1&!|k&2O3O1eQ!#5@%!s@$hO4eQ4B!xc$KQ4mQ5>g025CS5E!sK%1ifVQ22O2Q26fQfQf7g01a`S5F!#5@$!#7q&fRf0O3i2R1z!uj$R!x\C!w,E!x-+!w%AS5G!tT,0f0!#9-&S5Hf0fRO1!#8q&gfQ!#dP%2NQ1Og01G3S5I!#aO$5JO2S5KO2S5LO2g026NS5MfQQ5Lg01EIS5N!#A6+QO2S5OQ1^!sF$O2S5P!#AU$!s;'!t5-Q1OO2S5!sY$RO2S5SO2g01H\S5TQ5OQ5P!s+$Sg0271S5U!s4$OQ2Cp-0Q5O!#:O$1FNS5V!#<%&^!u`$!ut$!#Dg$C!#>h$IES5WQ1^f1f0O2O1i2S1y!sM$S!sS%S5XfQfQQ2C!x'$O2Q5LQ5Rg01IcS5YQ1!#F`31`!t:0!s19`!sS&2!tV&JIS5Z!td+JlS5[Q1`!td&4O2i2T1m!sc$T!s+$3S5\Q1H!vQ$!tD%HO2S5]Q5KQ5QQ!tg82N!tgE!sJ$!tg+Q!tb'Q5[Q2N!t],!tX1^!wz%!tX'!x'$_Q5J!yH%KPS5`g01;4S5a!t\,5IQ5I!tT:5a!tN'If0O1!t>&0S5bQ26Q1OQ5_O<S5cOBOBO<O6Q!#5}~!#5}/40!#~W05d!#S&Eg027WS5!#ez$!#[<-d!#8[$fQ40!#DH'S5g!#r5j!#P=+!#q}J1!$Fh+0O2S5hQ1^f0Q1tO2S5iO!#r>0]!#r>5Rf@!#r>&O4O3!#8<$FQ2dQ1=O1S5jQ5j!$8>&;Q5jO1S5kg028:S5lQ1zfY!$9A$Q5DQ4EfXQ!#D{-WQ!#E'[!#D{8Q4GO3Q4HQ4IO4S5mQ4jO2!$<U%Q26O4g029;Q5j!v+%n!$Bi&g029]S5of0O1Q5DQ5mQ4lO2S5pO3O2i2U2bs!vv$UO2!#930m!#930rQ5=!#=}r5d!#=P%q!#d1Ip!{9$!#aJ$1!zI$S5r!#Vg'!#=CP5h!#=9$s!ya$HQ1if1!#b4,5t!yH1!#=;-R!y}$!yX$!#Ki'l!#<}&q!#=0+pO2!vt3r!vt1uQ5<!vt\!$5G,!|qC!$64+e!#{x+!vOO!$5U'e!v5;lQ1_fTO2S5ufTfBO3S5v!v;4t!v;,s!v;5u!v;1zQ5;Q!#?q-!#X$&R!wn,Q1ifW!{n%!#X5&WQ2:O!$Jq$!#74$R!#|r<:!$/x&5w!#Zf+XO2S5x!$0C/Y!#{535y!$0@/Z!$,{35z!$0@5Z!$0@35{Q3Q!$/e%S5|Q4;!#|Y/]!#|Y65}!#}H0_Q3!#=<'!#V+7!#Uz$!#tC&S5~!yqD!#9gU5r!}T$x!#g8G!}{&xQ46O3!#:G060!#9L,!tW^!t0'!{_%22O2S61O3S62!tpQ!sf&:O2S63O3S64!t~0!|WJI!wg&!{'+0!#`Y,!$;i&if1!#`2$0O2S65!#`\'5t!#Y0$!u;%6!sT+2!te&7f1!#;$2!#YO$f0faf\fE!#4V&!s+$!$-HZ!$MM$_O2S68g02:ZS69fQO1O6!uL+!~;'lO2S6:!}]0!sA'jO2S6;!uA&<!uA'Q6;!uB&=!s4$:!t7$!#3%4z!#3%0}Q5:!#3%-2FQ!#=O-5kQ!#=B$ZQ1K!$WY$!#T<$O4Q!#;j+Q!#;e$fRO3!#38%U!#3@'!#M@%fQ!s`'fPfPf6!tB&P!x@$D!tM$!#Kb$!s[%GQ5Hf0fQ!#Ke-P!#JV/5I!tY+1S6>O2S6?O2S6@O2Q5MfPQ6@Q!#K[$37Q1^!s7$O2S6A!#@h%!s;&!#KQ/!#:Z'6BO2S6CO2S6DO2Q5TQ37Q6A!s+$DQ5UQ37Q37!#KL%37O2O3Q!#KG<5XfPfP!#Ju%PO2Q6@Q6CQ!#Jp^!#J0'5]Q6?Q6B!#I}_!#IL'5_Q6>!u~'Q5`Q!#I<Kb!#ZE'!sd'!#J@%!vr,EO<!#I;w3;Q!#t=0!#Gn_!#I&'<!#Hu'!$:xN!#Gj$vO2S6F!#Gj0!z$%1O!}K%!#Gr1Qf?!#Gr368Q!~}+!}M;!#Gi'p!~M%!}V@!#F=&|O2!}_/!~~1}!~~052Q59!#><;5wQ5yQ5zQ5{Q5|Q!#<DM!#</x!#FW+3O3S6G!#<=0!#;]c!t,+!#:o$50O2O3S6HQ32Q!#;ZI!#;A%!so11{!so%I!#;WdkO2S6Jf1O2Q!#;D,1if1!t}$S6KQ!#;D&67!#;u%{O2S6L!#;E=`fF!#;Eh!#;&1~O2S6M!tg$Q!#:g&!#:\%M!v3%!#:\252!z\15Q58Q!#_r,U!s]$Q21fOfOf8!#9[%O!vD$DQ1CfP!#9[5P!#9[-O!#9[221O1S6NO2S6OO2S6P!#9V$OQ6PQ!#^3-!sC$QQ1^!sA$O2S6R!~^%!s;'!#9`24O1S6SO2S6TO2S6UO2S6V!#9c$6QQ6R!s+$VQ5U!s/$Q!#9c%6Q!#9cDOf!#Z>%fOO2Q6PQ6U!#9clOQ6T!#9clNQ6S!#9^Q21Q6S!#9T%6SO2!#9L|!#OzLw!$9D+6W!#:%t1Q17O1!#:-Xlf0!tn$S6X!#:-7G!t&$S6Y!#:67Pf>!#[&6!#:&@!#9\$~O2!}{%1Q2!#:,>54!#:,=55!~O1!#pg'f<!{S$D!sK$6!#Rs'!ss$!si27O4eg011A!sk%O2O6!s$3g011bS6Z!s[+!#rG%hQ5?O3O4S6[eQ6[g012j!s?$!t,$YQ5m!$lr$4C!ti$!s/%!#s,&!#s`+!#tR'!#u2'!#uz%Q!#vU+!#wG'h!#sB+!s$3S6\f0O4Q!tw%YQ5mQ6\O4S6]eQ6]g0149S6^Q!$ml'Y!$ny&HQ1IO3O2S6_Q1KfX!$rJ3!sP+N!sP+`Q1KfWO1O3S6a!sS22LO2S6bQ1KfV!sH%c!sH3PO2S6dQ1KfU!sH%e!sH3SO2S6f!sH-g!sH3UO2S6hQ1KfT!sH%i!u'9[!u'+jQ1\O3S6kQ3CO2S6lO2S6mO2S6nO2S6oO2S6pO2fPQ6^Q6aQ6pfO!s1$cQ6ofN!s1$eQ6nfM!s1$gQ6mfL!s1$iQ6lfK!s1$kQ3CfJQ1IO4!s$/!tj,!w+$!#c]%Y!#c]/XQ!#ce[!#c]F6qQ4j!$wq2!x8$Q5DQ6q!}L$!sD2b!sD-MQ4cO1S6r!sL4d!sL-tO2O1S6s!sG0fQ!s72h!sX-f!sv4j!sD-q!sD&3CO2!s$/S6teQ6teg0150Q6qfYQ2Zg0169S6u!#pL$6YS6vO2S6wg017bS6xQ1CQ6vQ1HQ4jO4Q2ZQ6wQ!s=,NQ4~!s=6OQ6r!s=6RQ4t!s=6V!s=9YQ4f!s=6[Q4qO4Q2^Q6w!x/3S6yO3S6zeQ6zQ6^Q1]Q3SQ!$d#$fO2S6{!#7[$1]Q5xQ1^fX!s>&|O2S6}!sA&!#?h$WO2S6~Q1^fWQ39O2S70O2S7!%,<$]Q3LQ1^fVQ1!$Zx$nO1O1S72O2S73O2S74!ss0UO2S75Q1^fUQ1rO2S76O2S77!t['uQ1^fT!t[%78O2S79!sf0SO2S7:Q!#}#$vO2S7;O2S7<!sK0RO2S7=!#g7%hO2S7>O2S7?!}s%7@O2S7AO2S7BO2S7!s:$DO2S7EO2Q6^Q3SQ6{!#f{[!$$|+!$qYL7F!t=&5CQ!$q>77G!#iW$Z!v8$fZfK!#G`'!$'hr~!#?&F5f!#?~&7HO7S7I!uj+7H!#l^Qf1!#R;%!xa$JO2S7K!#?0%!s8$L!#l[9Q1_fZ!v&1O4Q6^Q6}Q7EQ6^Q5xQ6|!x3Z@!x3N!x#$B!x#2f0fYfI!#@s&!wiZ!#OY?G!wO2M!wJN!wA$^Q6J!w'&NQ!w-1!u4$H!#C%+Q6^Q71Q7D!w#$~Q70!$p\-XQ3MO2fX!#O6,!$HG'!$`J%a!$eU&!$eL$~O2!s71!#V\%2Q3lO3O3Q3qO2!vP'!$`o+!$`d0!#jU$f2Q4>O4!#jf-!vv`!$Tc%TO2S7OQ32Q!$X`J!$R:Q4!$R:H7O!#Hl'!#s[K2o!u',!$NQD!s+$I!}L1C!#s[$!$L>$]f3!}G$f!#r'%^f2!${r3!#U3-!}[+5xQ3MfXf7fFO5!ya04Q7CQ6^Q3LQ73!ya,lfW!%#O$W!#j8,!#w+~!#w+%!$t-'72!#w+\^f1!sf$!#4^76~!uJ/!u|&7Q7B!s/$5Q76Q7FQ!#85&V!$8{$VfD!#85~!#85D!#P9/c!#P9,S7P!zN-7P!#8BZrO2S7Q!yk%1!$~-2!#8<2V!v11!vc&9Q7AQ6^Q5uQ78!#=L\q!#=LUR!#=L&s!#=L9S!x=%U!$#}$UfC!x=~5gO7S7T!#<w_5iO2S7UQ!#<c:!$1Q+U!uF1!wR&<Q7@!s/$:Q7;!#8p-T!#v<$TfB!ux~!#kt/48!uuU!#jy$^!#x:%!uy5Q!$%o&!ue&?Q3C!s/$=Q7>!#4t-SQ1w!$Cs0!uev!#[X0!#58J1h!#58X!v?%X!v?+h!}a:7:!um/O4!#R,3O!#J//g018eS7VQ4EfZ!#R1/Y!#R9\!#R1F7WQ4aO2S7!uI%Q7!#Lp$!#M,'!$'o$7VQ7WQ4bO2S7Y!sO&Y!sO>cO2S7Z!sO&ZQ39!sO;dO2S7[!sO&[!#9n$!sO8eO2S7!%+Z%7\Q!%[X,!sO2kO2S7]!sO&]!tr>{O2S7^!sO&^!$a\-!sO153O2S7_!sO&!%5k&!#ST3O2S7`eQ7`eg019jQ7!wo$6u!#eR$O2S7aQ6x!#e`%4aQ1!#R&%!s=0b!s=9cQ39!s=6dQ72O4S7b!s@4eQ1r!sW6k!t,9{Q1vO4S7c!s@353Q1hO4S7dQ2^Q7aO1S7e!yf3S7fO2S7geQ7gQ1IQ3CeQ3Ceg01;SQ4Ef[!{50ZQ!{=\!{5FQ7!y>$heQ7hQ6^g01<]S7iQ1zf]Q4Ef\!tZ0[!tb]!|iHjQ6xg01=fS7kQ2XQ4yQ2`O4S7lO4S7mQ1]Q!tj'!sR$Q!sM&x!sM&nO4S7o!sM;51!sM&pO4S7q!st<yQ2tO4S7rO4S7s!#UR%tO2S7u!#U>$!{S%1if[!$-s$7vO2S7!$8{$!s;$:!$j$%S7!%I1\!#Ue,!#7J?!%#+%!#wh&61O3S7y!#BM'z!#7SO5!$:;'if1!uS&!~U$|!#B=9f\!#VW$\fM!#7a&S7}!uk\!#Uf,!#{@H6!|^$~!uy$!$JP&S80!ukP7K!x$&1!$3w$8!$J>$S8!#E&>\!uk'S8!#:Q,!#5_&!#n4$7j!$53$84!vi%85O!$53&84!y<,O2S86eg01@4S87!s\$yO2eQ2Xp-0g01A:S88!z[&7lO3g01AWS89!zy'g01B\S8:!sI-S8;O4Q!ss%8;O2n!%d4&20101eQ7meQ6^Q7oQ7u!#z3%!#wg$!#qZ%!$Al$!$7S+!$MF&012R!#N=%!sK%V!sK2Q7RQ!#F<&W!#F<$!#NQf!#Eu,!y-@!$>#%w!#@7V7UQ!$<G$!$tr/!#FE9W!uO1O4!v'&_O2Q69fV!$;J$!x}5lO2S8<!$:i%!xz'<!w04e!x&&4x!xw+Q!xr,nO3Q!xm,Q!xh,nO3S8=!xh,=!xh6o!xh%qQ7t!#4z/Z!$$p%!xG&Z!$%=$!xB$1!#^Ha!#4nE!$,B+!#^rH!u,%6L!#xo3[fK!#^z`!#^M,!#_,@H!z%P!yx$NQ1lQ6K!yx4!u-$J!#^t,!yP6~O2S8>!wk0Q8>!wl,!yK,51!yK7p!yK;pO3S8?!yK,?!yK6q!yK%s!#K~%1]Q7wQ7x!#D,%l!$oX%2S8@Q!%cS%1C9S8A!t=%1KQ7vO!$W<$Q2tO3S8B!ym[!$V7:@Q7H!$$wD7zQ80!$$=K5BQ7J!uZ%7|Q8!%O86M!z'+6^Q8@Q8B!uJ5!#b<$!uO,!yl@1!{t$!$|YBQ8@f!%TD$;g01D!xE'vQ26Q!#<m~!#<m/7y!#P%&OO2S8CO3S8D!#6~]!#<u%Q7{!sx$!#7-9Q!#<^&Q5Ng01F4S8E!$C2'2!$Lx&!$C:%!th%FQ5V!#Ho%8EQ5IQ1lg01GS!$Ci36E!$ez,!x7a!$eC$8C!x7DF!x7'O4Q!%}v-\!#>r%GQ!%}j/Q8GQ5J!#MV$f<f1g01H5!s\,]!s\&H!%xj$f1O2S8IO2S8JQ1^Q8I!si$H!si$S8KO2S8L!{H%!sG2!$C^&S8MQ5TQ8JQ8L!sJ4!$5%,OO1S8NO2S8OO2Q5WQ8JO1!$7}?Q8IQ8I!$5O%8IO2Q8KQ8O!$8$9iQ!$8$Di!sS&!$ln41i!$ln8Q8HQ8!$nE&8HO2Q5JQ8NQ5c!$7$$f0O4Q8M!s~'!y#2!$C{D!$kmV7y!$Cm/S8P!}CBxQ2oQ8DO!#l]4!tL9!swI7!%Ct+!#lwH!wp'!zI'0!zI&Q!$Ws$^f1!yM$Q!yq+!sQ&7{f!#m4'8!$W\;!{6&3O2f_!$_@$212;i2V3Hx!|O%VO2i2W2Hx!t]$W!y'%O8!#\#&86!s+$!#:?%Q!#::,85O1g01L5Q1sQ2:!$jb%!#:I%!#<G%!#<#+4yO4!#<L4r!#<L:rO3S8R!#<L+R!#<L5se!#^',g01M2!so+!#X`$!sr$O2S8SQ7lQ2ZQ8SQ7n!s/'p!s/'rQ2^Q8S!#Sm+S8TO4S8UeQ8Ug01N<p,2fxQ1zg02;;S8VQ4_Q2ZQ2XQ2t!s/'`!s/4t!{`$X!s~/!#U@$;Q6vO1g02<LS8XQ4lO1!s>-Q8XQ4|!s9454O1Q2^!s9'!s|'S8YQ6yQ7fQ8Tf]!#V7%\Q!#Vw[!#Vo8S8ZQ4G!#Vp$Q2@Q2Bf^Q2Ig01PZQ4g!&0I$8!t=$6vQ4M!#9M%!s4+!$Z@&!s9'j!sB,20!sP/21!s403!s404!s405!s4,og02=RQ4=Q4|Q4tO3S8\Q6rO2!sG'q!s/%g02>[Q6YQ4oQ4fQ4gg010cS8]!#Je$!|T$!sY&8\!sb's!s/&54!tK,4O!tY/4P!s40Q!s40R!s4+56!s='~!sF-U!sT0V!s40W!s40X!s40Y!s~6MQ4[!sK0\!s40]!s40^!s40_!s40`O!z&$!z#$3!s$aS8^!$7U$QdS8_g01RkQ!%9[+pO4!}4$_O1O3S8`Q1|Q5!xd&!#cO2GQ3oO1S8a!#b95bQ!s=8c!s\$n!#4E$!sB$!#cK8GQ3mO1S8b!sj6k!t%/!#cB'7d!sO31}Q3p!sf5!#Ac&!sB8~!s=820!s=9!sk923!s=94!s=95!s=96!s=83f!s=9g!s=9h!s=9i!s=84N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=%!#kN4!s$c!t8$kQ4y!s/'x!s/&51!sA-^Q7k!~r%c!s],!#=j$7kO2S8dQ!#hI$!s_%4y!u9%!s=/4x!s=&^Q8d!#4w$Q8c!sn&!s%&vQ1CO2S8eQ5aO2S8fQ6vO2S8gQ6xQ!s4$!s/$eQ5!v:$!sV$!%Cf$O4!$R-%4!tH&!sYAlQ1_O4!$em,4|!s^HjQ22O4!#UZ$4l!uD&g!#7='9S8hQ6\Q2CQ6ug01T2S8iQ2d!$PH$2S8j!s{$!s9+Q!sU$O4S8kO2Q1DQ8jg01U<Q1zQ!#@f%tQ8WQ8Yg01V>Q2@!#?D$g01WKQ1CQ8ZO2Q8TO5Q!$QU&8Q8kO3dQ2uQ2CQ1:Q2BO2f4f3!&J-%LQ!&FU/1WkS8lQ4Ef^!#p3/!#@J]!#p3F8mg01Y1Q8hO1S8n!&M:$]Q2W!#FW%!&D&$1Z6g01[?Q6yg01\HO2Q8n!#>T$`O3S8o!$K~%!&B@$`!&B@0X1rpB112X!u^%]LS8pQ1zf_Q8mQ8hO4Q2GQ1z!&I$'^Q2Bf_Q!&I<0!$L~%!t}$^Q!t}&q!&I;$1_TS8rQ8mf_g01`\!sD&s!&I9'!#J?$i2Y1RpB012YO2!wC/Q!w>%_!w>0^!wF]!w>HtQ!w40!va2a!va/!v\+Q!vW%`Q8t!vW7_Q2Bf`!vW:tQ!vM%Q8rQ8tf`Q!v>4!v9%!v70!t-1`Q2Afa!t-32AQ2Jfa!&K~%_!%8B'!&Ml&Z!#h]+!&Ml7!&MT']Q2NfY!%-G%\!tb%O!$Ru/!&M4'\!&M4&8u!sF0TQ!s72!&L\&[!tS-1O3Q2WQ!&J>'!w8%b!w84!&J0,!v9$6O2f0!yH0a!yH0`!s-&_!yXU!yHHv!yH@c!yH?bQ8v!yH7aQ2Bfb!yH:v!yH/vfb!yH5!v$,b!v$0a!v0]!v$HwQ8nf1!v$51E!&Zl$Q1Efd!v-?cQ8w!v-7bQ2Bfc!v-11!v-'w!v-/wfc!v-3!|H>dQ2Afe!|H9e!{:&c!|H4^!|HKaQ2Nf]!|H&`!|H@`!|H+x!|H3x!|H8_!|HDf!|HJ!y@%d!y@0c!s-&b!yPU!$,eF8nf3!y=86!y='g!y=?fQ4Efe!u#0d!u/]!{AHy!zU7eQ2Bff!yU14!zU'y!zU/yff!zU4!ut57!ut'h!ut?gQ4Eff!ut0e!u|]!utHz!ut7fQ2Bfg!ut15!ut'z!ut/zfg!ut1!}I>hQ2Afi!}I9i!|;&g!}I4b!}IKeQ2N!%r1'd!}I@d!}I+{!}I3{!}I8c!}IDj!#kp$|!}LF!y129!y1$!s`2!y'-jQ4Efi!y'0h!s-&g!s-&f!yCM!y'H}!y'7iQ2Bfj!x,18!y''}!y'/}fj!y'2!uC+kQ4Efj!uC0i!uK]!uCH~!uC7jQ2Bfk!uC19!uC'~!uC/~fk!uC/!{F>lQ2Afm!{F9m!z8&k!{F4f!{FKiQ2Nfe!{F&h!{F@h!{F'90!{F2!s72!{F'g!{FDn!#9iJ!xU$mQ4Efl!xU0k!s-&j!xeU!#9nG!xR5mQ2Bfn!wV1<Q!$u^'m!tm0l!tu]!zDG91!yj-91fn!yj1!u-0nQ2Bfo!sB$S92!s=+=Q2BQ2Jfo!xS&m!ya4h!ya8S93!%-l+!t7$!s{0!v-+n!v-0m!v6]!v-H4Q8[!v-+4foQ8`!v-;oQ2Bfp!x61>!v'&p!v'&n!v'4i!v'8!z~%ef0O1Q93Q2DQ2EQ5F!{N$B!s+$!tI0qf0fr!tH1@f0Q2Jfr!tG&p!tG4k!tG1S95!tJ+0127f1Q2Af0O6!t92pQ2Afq!t:1?!#3D%q!t;&o!t;4j!u\8g01b>!#4U:rQ2Afs!#4U8s!t7&q!t74l!#4UJoQ2Nfk!#4U%nO2O2S96O2S97O1S98!#4^7n!#4^'9!#4^29!#4^7m!t\,S9:!#4a9t!#4aDf@Q6^!xb3Q2A!xc4Q2AQ!x7+!t_,1Ef@Q2LO2!zE,Nfj!us&m!#7J+S9;!s[3P!s[+m!ut+<O3S9=!sP3SO2Q!sA%>!sA3U!sk&s!wf0!t?$?!v001EfB!#EY&s!v65S9@O2S9AO2S9BO2S9CO2f0Q6^Q9;Q9Cg01bXS9!tG,1PQ2WeS9EO2S9F!#3J+q!#3J/p!s-&o!s-&n!#3bL!#3JGGg01c6S9HQ8^Q9E!w3%!vs%Q4<Q4=fjfmO3!zD$1S9If<Q9EO!%O/$:Q9IO2O6!v>&9FQ9IO3!~i&!si/kfnO3S9Jfo!t+%:!sX%!#Tc$!~_%Nf!&r+&o!xa'S9K!~O'!$H,$Q96Q1C!wT'!s`$0fp!sy$!sQ+R!sQ'7!sQ/!#4Z$!sJ,!u4&8O2Q1iQ96foO2fKO6Q9JfLO6Q1EfA!zR$f0O6i2Z1QpB212Z!x<$=Q9BQ!x7/S!x7%LO2S9M!x7&9GQ!vr&L!vr&9<f<Q9L!vZ,<O2S9N!v],M!z`$!v]&99!vE5o!{K&!v4'S9O!sr'9O2S9P!u-&P!u-%!u%->Q9A!u%0W!u%%QO2S9R!u%4Q!u%0QO1Q!tv/R!tv29OQ!tI+S!tI4?Q9@!tI0Z!tI%SO2S9T!tI4S!z@+g02?dS9UQ6Y!#6;$!#}o&!y3&Vf<Q9S!vm,V!zI/TQ9V!zI/!sm+m!sm,S9WO2S9X!zP5sfn!#5s-Y!w9,g02@!$=E$!z@%KQ9XQ9:!%W~&:!~o%Q1KO2!zG'W!zG'Cf0Q9Y!zB+1!$?C@!$ThG!$>y$!v7,3S9ZQ4?Q!%ya%1!%yN-!$C4E!&=g%f0!sy,Q1sf!%e&,O!&+W%f0fn!%M8'9Xg02AJ!ua&!$EeoP!$70D!$M/@!v?'3mO1S9[O2Q32Q9Z!v2+!sc?9Z!$l$+8b!&o:T5BQ!$v]$]Q1lQ9!$<0$!z>/!$h$%9\!t,%!$G@2nf\!$L='2O6O8!|s&U!|s/f8!$lL-i2[3Hms!sA$[!s+$4i2\4__rc!s4$\!to$[i2]4Hinv!s4$]!$=m$n211100001012!s/$0!#Fq$4i2^3Hfr!s3$^!sSE_2H!#no$_!sRC!#?#%!sL&0!sL-!'>g$i2`1e!u-$`i2a4Hsok!s4$ai2b3Hfb!s3$bi2c3Hv!s3%ci2d5Hpin!uy%di2e4Hsc!$:{$ei2f3Hs!v$%fi2g2E!'19$gi2h3Sll!s3$hi2i2P!sX%ii2j3P4!s3%jQ2B!w>+4!#Q{=S!#4l$BWS9]O1fT!#DV21KQ9]O1Q2JfT!#8%%R!#D[3M!#D[A!';1$!#A8+PQ2NfLQ38!#Af&!sQ3S!sQ+O!#Ac'^!sM5WO2Q!s>7Z!#A]'N!#RG4!#vt+Q!':|%!':[&1Z!s/'FQ1AQ2!'Q^,2!'Q^$!sF1\!sF-\!sF6]!sF-]!sF0S!s/'WQ!';h4Q2`O!'SE&!#FX$U!#T;Fei2k2WN!s5$ki2l3Cb!&8'$li2m3Cn!$A]$mi2n3Ce!s3%ni2o3Dn!&8L$oi2p3DnF!s3$pi2q3Df!s@%qi2r3Hlt!s3$ri2s3H!sg&si2t3H!t6&ti2u3H!t6&ui2v3Hh!}l%vi2w2H!'=9$wi2x2Hh!s2$xi2y3HS!'0&$yi2z3HS!uF%zi2{2H!tM%{i2|4HFR!sM%|i2}3HF!}l%}i2~2H9!s2$~i303H1!}e$30i313H!}l%31i323H18!s3$2i332H!s2%3i343H26!s3$4i352H!tM$35i362!uZ%36i374byte!s4$7i382!uZ%38i394hav!s@%9i3:4bits!s4$:i3;4hold!s4$;i3<1!uD$3<i3=2!u5%3=!u/$Yi3>1M!s7$>o").
Qed.

(** the extra loop's last byte (extra <= s2 + 8): to length += BITS(extra) (a3 = extra) *)
Lemma dx_pull_exit : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte ex : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 18 = zw bits -> getr R 25 = zw bits ->
  getr R 10 = zw have -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= ex <= 15 -> ex <= bits + 8 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (nx + 1 <= FR \/ FR + 256 <= nx) -> (nx + 1 <= S \/ S + 7176 <= nx) ->
  cell s6u_segs M (S + 116) 4 ex -> cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dx_L) M s6u_rom)
                (mkst R' (zw dx_A) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 10 = zw (have - 1)
    /\ getr R' 13 = zw ex
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits have nx byte ex H2 H26 H8 H18 H24 H10 H9 HFR HFRa HS HS2 HSa Hh Hb Hhv Hnx Hby Hex Hle
    DfS DnF DnS Cex Cnx Cby WN.
  unfold dx_L, dx_A. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex s6u_segs dxA_C 30%nat [true; false; false; false; false] [RVal (EVar 37%nat); RVal (EVar 38%nat);
                                                                   RVal (EVar 39%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (18, EVar 35%nat); (25, EVar 35%nat); (10, EVar 36%nat);
     (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^40); (35%nat, 41); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256);
     (39%nat, 16)]
    NoRegions [FR; S; hold; bits; have; nx; byte; ex] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xc94))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the extra loop with have = 0: up to in()'s entry (ra = 0xcdc) *)
Lemma dx_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  getr R 2 = zw FR -> getr R 10 = zw 0 -> getr R 22 = zw AddrU.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 -> cell s6u_segs M (FR + 136) 8 CP ->
  exists R', msteps s6u_segs (mkst R (zw dx_L) M s6u_rom) (mkst R' (zw AddrU.f_ib_in) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 144) /\ getr R' 1 = zw dx_R
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H10 H21 HFR HFRa HCP C136.
  unfold dx_L, dx_R. symex_pc_lit.
  symex s6u_segs dxI_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (10, ELit 0); (22, ELit AddrU.f_ib_in)] [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0xc94))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma dx_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw dx_R) M s6u_rom) (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold dx_R. symex_pc_lit.
  symex s6u_segs dxF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0xca4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma dx_R_ret : ret_ok (zw dx_R).
Proof. unfold dx_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.

(** length += BITS(extra), DROPBITS(extra): to the distance code's setup *)
Lemma dx_add : forall (M : word -> option byte) (R : bvmap 5 word) (S hold bits ex len : Z),
  getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 13 = zw ex ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= ex <= 15 -> ex <= bits < 64 -> 0 <= len < 2 ^ 16 ->
  cell s6u_segs M (S + 108) 4 len ->
  (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dx_A) M s6u_rom)
                (mkst R' (zw dd_S) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len + BITSv hold ex))) s6u_rom)
    /\ getr R' 8 = zw (hold / 2 ^ ex) /\ getr R' 25 = zw (bits - ex)
    /\ (forall q, reg_in q [8; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S hold bits ex len H26 H8 H24 H13 HS HS2 HSa Hh Hex Hb Hlen Clen WS.
  pose proof (BITSv_bound hold ex ltac:(lia)) as Bi.
  assert (P15 : 2 ^ ex <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (Eb : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) ex) (-1)) = BITSv hold ex)
    by (rewrite Z.land_comm; apply idx0_probe; lia).
  unfold dx_A, dd_S. symex_pc_lit.
  symex s6u_segs ddS_C 14%nat (@nil bool) [RVal (EVar 37%nat)]
    [(19, EVar 32%nat); (8, EVar 33%nat); (25, EVar 34%nat); (13, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 16); (37%nat, 2^16)]
    NoRegions [S; hold; bits; ex; 0; len] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xce8))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite ?Eb in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXA" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as Q; rewrite Q; f_equal; apply zalu_srl_small; lia|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
