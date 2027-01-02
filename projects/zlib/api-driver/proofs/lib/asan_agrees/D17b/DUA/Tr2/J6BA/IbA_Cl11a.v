(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 CODELENS's repeat fill over the
   relation (cl_fill_rel), on IbA_Cl6d's fill walks: the fill loop at cl_FH (a3 = the slot, a2 = the count left, a1 =
   len) writes lens[have .. have + copy) = len one trip at a time (fillL), and its last trip stores have + copy to
   state + 140 and goes to the loop's check cl_J. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_Tab1a IbA_Tab3a IbA_Tab6a IbA_Tab8a IbA_Tab9a IbA_Tab11a IbA_Tab13a IbA_Tab16a IbA_Cl1a IbA_Cl1b IbA_Cl2a IbA_Cl6a IbA_Cl6d IbA_ClMa IbA_Cl9a IbA_Cl10a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_IbA_Cl11a () := KReplay.lz_vm "##y_I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState2iw00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!sf>4list00C>!wWT4D17b3DUA3Tr24J6BA9IbA_Cl11a3FXG6ClFill3clk!tL25Logic3and00C<!tGf7IbCtx6a5IBFIX!syh!uB$Tab8a7IBVARS3!s}h:!s}&11a5tkeep!s|q3a4tfr2!w682eq00C8!}/UPropExec4getrK!zjD!|#>1Z!{x/!tj-4True01C9!tlT2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=div!zIp4bc_S!t==pow!{`qbc_ZP!v^Y6MemRel4cell!tcc3D6A6Segs6a8s6a_segsK!#4&:3nat!y#4!sE21C!#8yq:is_lenbits!t%s3w_s!xa=mul!t?s7is_next!tC<2le!sB<6of_natC!#9P;length!#3R8or!#3RW7CatExec6wbytes!{irx_sp!syp7IB_SAVE!}atsp!wy>!x==6modulo!#6_?1!#4uqx_S!wmtamC;!sya7LayoutA8amem_rng!}-=sub!u7p6bc_CSP!z#tCSTK!w0qfa_of!zztNF!vmqIB_NFR!tutCP!#=fsW!tstWN!zYtINP!szv!tvuNIN!zYu!syq9IB_LEN!#Jqj!s}':IB_DIST!s~s8IB_ORDER!#6[cShadowA7A_SHGOT!svpVA!~Jq<fa_of_bound!#B\<>pow_pos_nonnegI!#KK<0!sj<:pow!sf&K!#SU@1I4!sj&9micromega:ZM!s1';!t#%!up$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#VC<uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7K!#\AB2!x}<8B!v7&!sH6!{N-CZ!sT$Checker_soundK!#WA:1!yt=bool00K!sFA1!tZA=!tZ0!sR6!|d&4findC!ts75proj1!sA83not!sZ=2!#DYpbx_d_s!#VZ34Znat5Nat2Z9i!#5>&!u^69SatDivModCZ_mod!sP&!sWJdiv!sW1!#4l?!}<G7!{XI5!{8E4!#7|75False!#bGi6IbIn6a6ptw_iv!zp<:comparison!#9F=7!sL%e!va@1!#9aA!#3Z6!#9a:2!w1D5Psatz!#7+7!sO8!tLO!#Zhs7ir_left!#Zeur!yDh!#gj&9a3tfr!tus6ir_put!vtw!#^[v7ir_hold!s~xave!s~f6ZIface7arr_ge!vxt8ic_in!wyv3w_c!vuwnext!#=F73and!#ktZ!#h<%@cell_write_othe!}$s5tfr_w".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma fillL_snoc : forall (j : nat) (L : arr) (h v : Z),
  fillL L h (S j) v = arr_set (fillL L h j v) (h + Z.of_nat j) (wrap16 v).
Proof.
  induction j as [|j IH]; intros L h v.
  - cbn [fillL]. f_equal. lia.
  - change (fillL L h (S (S j)) v) with (fillL (arr_set L h (wrap16 v)) (h + 1) (S j) v).
    rewrite IH. cbn [fillL]. f_equal. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section ClFill.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> ib_mframe v M M' -> HP M'.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation NF := (bc_NF v).

  (** what the repeat path keeps for cle besides the state's cells (registers, frame, the relation's other cells) *)
  Definition clk (w3 : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s3 := w_s w3 in
    IBFIX v R /\ IBVARS3 w3 R /\ tkeep v w3 R M /\ tfr2 v M
    /\ getr R 20 = zw ((S + 148) / 2 ^ 3 + 2147450880) /\ getr R 26 = zw (bc_ZP v)
    (* zlib 1.4 (                       ): s8 = &codes from the trip's end on (`ld s8,80(s1)` before the check);
       cl_E stores it to next and lencode *)
    /\ getr R 24 = zw (S + 1384)
    /\ cell s6a_segs M (S + 120) 8 (S + 1384) /\ cell s6a_segs M (S + 136) 4 (is_lenbits s3)
    /\ cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * is_next s3).

  (** the fill loop's head after j trips, c to go *)
  Definition flr (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (w3 : iw) (len : Z)
             (j c : nat) : Prop :=
    let s3 := w_s w3 in let h := is_have s3 in
    IBMEM v (bset_w bx (wset_s w3 (iset_lens s3 (fillL (is_lens s3) h j len)))) I0 M /\ HP M /\ clk w3 R M
    /\ tcells v s3 M
    /\ getr R 13 = zw (h + Z.of_nat j) /\ getr R 12 = zw (Z.of_nat c) /\ getr R 11 = zw len
    /\ 0 <= len < 65536 /\ 0 <= h /\ h + Z.of_nat j + Z.of_nat c <= is_nlen s3 + is_ndist s3
    /\ is_nlen s3 + is_ndist s3 <= 316 /\ (1 <= c <= 138)%nat.

  (* clk across a store into the state block's lens[] (S + 168 + 2 i, 2 bytes) or have (S + 156, 4 bytes) *)
  Lemma clk_w : forall (w3 : iw) (R : bvmap 5 word) (M : word -> option byte) (a : Z) (bs : list byte),
    clk w3 R M -> S + 156 <= a -> a + Z.of_nat (length bs) <= S + 808 ->
    (a + Z.of_nat (length bs) <= S + 160 \/ S + 168 <= a) -> clk w3 R (wbytes M (zw a) bs).
  Proof.
    ltac2:(KReplay.run1z (kr_t_IbA_Cl11a ()) [] "#+o`p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000g001Eg0021S10g002OS11g0034S12g003YS13O1O1S14O1S15g004>S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2Q1=g004aQ!sp&8!s^%>O1pB1!tf%5CS1?g005aS1@Q1>O1g006AS1Af4f3f2O3g007_S1Bg008:S1Cp,1vf4O2Q!s9$9MS1Df5!s7,:dS1E!sJ$5f4f3O4!s=%<:S1F!s=$3!sP'=OS1G!tq%=iS1Hf4g00>jS1IQ!ux$?MS1J!ui'!v6$KO1S1L!tq$?kS1MO3S1NO2g00@GS1Og00AKS1Pg00AhS1QQ!s1$BES1Rp,1vO1Q!sv,1!s+'!vc$SO1S1TO1!v>%UO1O2S1Vg00CWS1W!s]'!w=&X!s6$1!s6+YO2S1ZO2S1[!t/-!s%J1!s%O!t?&\O1S1]O1S1^O1S1_!u-%!s$QS1`O2O1S1aO3Q1BQ!wP$Q1Hf4Q!wF$!u@'!vF+!tJ&b!se%Q!wC%cO2Q!w>$D4S1d!w'%O1S1e!s{A2Q1bO1S1fO1S1g!st+h!st$Q1PQ!ww6!tZ/1Q!xy%i!t<%j!uO-2S1kO1S1l!tP$g00EGS1mg00FIS1nf3!t+=]!v7'oO1S1pO2S1qg00G]S1rQ!s%7g00H<S1s!s\%tO1S1uO1S1vO1S1w!st'xQ1kO5!v+$mQ!tPA1!}X&!sa'yO2S1zQ1vg00H[S1{g00J6S1|f5!sI$5!syELO1S1}!sw'~O2S20Q1x!sW$kg00KJS2!sY%7O1S22g00KgS23Q!t3+2O2O5!s+$!s$-g00M?S24!tG:!wi%SO1S25!uE+26O2S27!~^$!s`$!~N$M[S28g00N;S29Q1>f3O2O1O2!xtFf!vJ,!t/%:O2S2;!tl$N[S2<!t5&5Q28Q!t'%4!t'&20!tS'!t3:i!sz'=O1S2>O2S2?f!u}$Q1Af9f8g00O5S2@f7Q1Of6O1f5O3O3!#6V$!s+/f0Q!#62%6O2!xu$Df8f7!s2&!#6$$8f7f6O4!s8$F!sR0!|O'7Q1NO2Q!}d47Q!}:%e!s>5!|\$!{m%!y>&6Q1qQ!zO46Q!yz$Q1{Q1|f8!yp06Q!yE-Q21Q22Q!y3%8!y3=!u[&9f8!u[09!um$!u[/7!u[28!u[:8!u[:8!u[77!u[87!u[09!u[07!u[<9!u[;Q24Q27!u7$!yz%8!yz,7!yz';O2Q!zC+9!sG,8!zC22?f9!yp'=f<Q2@f;Q1Of:O1f9!yk=Df;f:!w$0<!s8$!w$/:!w$2;!w$:;!w$:;!w$7:!w$8:!w$0<!w$0:!w$<<!w$<!uM,=f<f;!uM0;!uM2<!uM:<!uM:<!uM7;!uM8;!uM0=!uM0;!uM<=!uM9!yM&;!yM+<!y+,;!yM8=!sG,<!yM5=!yM'Af@Q2@f?Q1Of>O1f=!yM=!vr%?f>f=!vr0>!vr2?!vr:?!vr:?!vr7>!vr8>!vr0@!vr0>!vr<@!vr:!u9,?!u92@!u9:@!u9:@!u97?!u98?!u90A!u90?!u9<A!u97!y'&?!y'+@!xb,?!y'8A!sG,@!y'5A!y''EfDQ2@fCQ1OfBO1fA!y'=!v^%A!v^2C!v^:C!v^:C!v^7B!v^8B!v^0D!v^0B!v^<D!v^8!tQ/D!u%:D!u%:D!u%7C!u%8C!u%0E!u%0C!u%<E!u%5!x_&C!x_+D!x>,C!x_8E!sG,D!x_5E!x_'IfHQ2@fGQ1OfFO1fE!x_=!uv'F!vN:G!vN:G!vN7F!vN8F!vN0H!vN0F!vN<H!vN6!tO/H!tg:H!tg7G!tg8G!tg0I!tg0G!tg<I!tg3!x5&G!x5+H!wl,G!x58I!sG,H!x55I!x5'MfLQ2@fKQ1OfJO1fI!x5EJ!v4:K!v47J!v48J!v40L!v40J!v4<L!v44!tM/L!tM7K!tM8K!tM0M!tM0K!tM<M!tM1!wY&K!wY+L!w8,K!wY8M!sG,L!wY5M!wY'QfPQ2@fOQ1OfNO1fM!wYEN!ur7N!ur8N!ur0P!ur0N!ur<P!ur2!su+O!t38O!t30Q!t30O!t3<Q!t3/!v}&O!v}+P!v\,O!v}8Q!sG,P!v}5Q!v}'UfTQ2@fSQ1OfRO1fQ!v}=!t~$Q!uX8R!uX0T!uX0R!uX<T!uX0!ss+S!ss0U!ss0S!ss<U!ss,!vK&S!vK+T!v&,S!vK8U!sG,T!vK5U!vK'YfXQ2@fWQ1OfVO1fU!vKBU!u@0W!u@0V!u@<X!u@4V!u@+W!tw,V!u@8X!sG,W!u@5XO!#V@$P7p,1vp,1C!w?%!sb$!s%$!#_'L!#[Y-1Q1gO1S2!#BD$!s$BS2Bg00QJS2!tL$JQ1:O1S2D!th$R_S2E!#Um$O2S2F!#\8$T2S2GQ!s?'Q1WQ!#aA%_O1S2HO2S2IO2S2J!#5Z&?g00TNS2K!s[-JQ19O1S2LO2S2Mg00TnS2NO3S2O!v=$!t+5!uS+4O1S2!~T$S2QO1S2RO2S2SO2S2TO2S2UO2S2V!vj&FQ2VQ1Af^f]Q2@f\Q1Of[O1fZO3O3f0!sG'BQ2JQ2UQ1AfbfaQ2@f`Q1Of_O1f^!sP'!sG%BQ2OQ2TQ1AfffeQ2@fdQ1OfcO1fb!sP'OQ2Tg00UL!xG2GQ2N!#Y_'O2S2W!s=&1!#['@!s%2\O1S2X!x-'Y!x?3ZO2S2[Q!wK%\!wH%Q2K!t0,!w;%]Q!w6%^O2S2_!tp&WQ2_Q1AfkfjQ2@fiQ1OfhO1fg!uQ'!sG%BQ2\Q2^Q1AfofnQ2@fmQ1OflO1fk!sP'\Q2^g00V^!u{0g00X1S2`g00YBS2ag00Y_S2b!ti%g00[3S2cO2S2dQ!s-%e!t=$`g00\H!y-+O1S2fQ2a!y?,2fO2S2gO2S2h!sX+][S2i!t%+^nS2jO2S2k!sG%Q!#f%&Q1JQ!vf$2S2l!sB'!vL+!vn$m!sz+`B!wo1!|z$n!~;$!sI'aUS2o!tE+bg!x_'!sG+d:!sD+eN!sD4f!v+,h6!sD4iI!~w7;O1S2pO1S2q!xv'r!s]0j`!u\$p!s;0l8!sr&!#b~%!s@,mN!s@$8O1S2sO2!s;%n^Q2s!#@n$!s$/S2tO2S2uO2S2vO2S2wO2S2x!st&eQ2xQ1AftfsQ2@frQ1OfqO1fp!y?'!sG%BQ2hQ2wQ1AfxfwQ2@fvQ1OfuO1ft!sP'!sG%BQ2kQ2vQ1Af|f{Q2@fzQ1OfyO1fx!sP'!sG%BQ2lQ2uQ1Ap+0!s'%@Q2@f~Q1Of}O1f|!sV'!sM%BQ2mQ2t!sV&Ep+01DQ2@p+01CQ1Op+01BO1!sr$!s_'mQ2tg00on!zY-Q1B!sr$4!z_$!zb/CO2S2y!vx$^O1S2zO2!zw$!sR$fQ2y!vm%{!}k,2fQ2DO2S2|!}e&}!vu&{Q2}!tw&Jp+01I!tw&H!tw&G!tw%F!tw'{Q2}g011HS2~Q1XQ2RO2S30!#4C&XO2S31!tV$N!sB$!s?&2SO2!#<7$S3!s/+3!sN&!s\%4g0120S35g012LS36!t,%f1O3pB0000i202HapB!sM%7Q34Q35!t9'!t-+pB1!sF$8p-0p-0Q1?g0130S39g013PS3:O1Q1@Q3:O1g014<S3;Q1?f1O2S3<g014ZS3=Q1?!sE$58S3>g015\S3?!s;'6GS3@g016fS3AQ3Ag017FS3Bg017fS3CQ!sQ&Q3@Q!sG$Q!sB$8JS3D!sB;nS3E!sB7f3O6g019RS3F!sb::6S3!#;e$1:aS3H!s1%;DS3IQ1?Q13O2S3Jg01;gS3K!y#$ZO2S3LO3S3Mg01<JS3NQ!sA%1`O2O4g01=1S3OO7O7Q!u'9Q!t~:4O6S3PQ!t|9Q!tw$Q3MQ3Ng01=QS3Q!s7$!tJ%!xv$RQ10Q2QO1O3S3SO4Q3OO7S3TO7O7g01>4S3UQ3AO1Q3TO8g01>V!t9,BO2S3Vg01?8f0f2g01?jS3Wg01@DS3Xg01@dS3YO2Q1GQ!s6$ADf0f2O2Q3YO3dg01B0!vA$Nf1O3O4S3Zi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!zg$4i254__p!s4%5i264__p2!s4$6!z`+Q2<Q1Bf1!#Cv%0!wg&[!wT%2Q1Bf!~:$3[!{O$O2!#Dj'!#9N$!{e34!s+$5!s+$6f0!sR$!#|8~!#?F'2rO1!s$e!#@j,!#3$&!#@{+3\!s4+f9O4i277__arith!wE$7i286__sat0!s6$8i29!s6%1!s6$9!sx$!vf%!z2$!#GO$!sx'0O2Q2Gf0Q2[O2O2S3]g01BOg01BjS3^!#76&f!#35$_Q2Gf1!#7Y+2O2O1S3`Q!sP,!#>u%f!uB$Gf1Q1P!s;+Q2j!#;B%1S3ag01CC!s`-d!sZ,!#@f&!sR%Q1BQ3`Q3aO2g01C!#AO'f1f0O4O3O3Q3`g01E3S3b!#JV$p+01MO2S3cO!#7C'8Q3c!w%%!#7o$HO2S3dQ!#7d+H!#7d+I!#7d+e!s/'f!#7#%!#7O%H!#7O+!#7I&g!#7I0I!#7I2h!tI&1YO2S3i!tI,1Y!tI+1Z!tI,j!s/'k!tI01Y!tI5l!tI01!|]$m!tL1nQ30Q33Q37Q38g01EXS3o!#F\13pQ3\!u6'!s7$q!s4']!uD-!tc$rQ3o!#=:,!sT$s!sT'!y8+Q!sh,M!sh3tg01FIS3uQ1V!u&&v!u8'VO2Q3m!s4'[!sa3w!tK$!#={%3x!t1'!#>R&N!s?$!s1'|!sd3y!{p$!s%$39Q!#;h1G:S3z!sA$;Q1?f!{|${f1!s5&3O2S3|O4S3}Q!#;}%Q3>!#:H9GXS3~!#8f8!#9Z9!#9<?JQ3NQ!#;'%!$2n%2S40!#9%&41!sfA40g01H<S42!sk'1!sk+3!sk&O7O6Q!#9f'!u2P!tMEQ42Q3H!uA%g01HcS44!s@$3Q3JO3O!tS/O8Q3VQ3Z!#9{$!#9o$!#9f$!#9^&:4__x!#9P$:i2;4__x!sB%;!xL,1BQ24f0!#3`'f2O2O2g01IFS45!x}%!sK&!sB$Q2Gf2!#9^%af3f1!#Hz&Q!sT'!|b-!#9l$:!s+$;f0!{[+f>Q2ff<O4!#7G&<8!#77$45!s8$<i2=!s8'6!s8$=i2>!s8'7!s8$>i2?!s8'8!s8$?i2@!s8'9!s8$@i2A!s8&5!#8K$Ai2B!s8'!vR%Bi2C!s8'!v^%Ci2D!s8'3!s8$Di2E!s8'!u&%Ei2F4cstr!s4$Fi2G1H!s1$Gi2H2Hx!w,$Hi2I1!s1%!yd$3]!#7s%!#8u&1P!}X$gO2S46!#7q$!v\-Ig01Ic!#P>-!sT%Q!#7j-KO2S47O1S48!#7m+47!zr%9Q3dQ3fQ3gQ3hQ3iQ3kQ3lQ!#5?0Q3pQ3rQ3sQ3tQ3vQ3wQ3xQ3yf5Q3Wg01K6g01K\Q!#He%O2Q31eS4:O1S4;Q32f8Q!s3%<Q3jf;!s3&=Q3e!#3A5L=S4>!{f&!~z'!~0@!#Et$NO2S4?!|+$L!{i&!{c;!#:?&ZO2f0!yv'J7!x+$5!yQ%Ji2K!s7&!z-%Ki2L!s7&!x_%Li2M!s7%!yr&Mi2N!s7&!yq%Ni2O!sY&!t4%Oi2P!s7&!t^%Pi2Q!s7&!ti%Q!t%'R!s=&!ya%R!tQ'S!s=&!{X%S!ty%!s+$FQ48Q!x<aQ!wr$Q!wk$Q!wd$!#E?%!#804Q!#8'%{f1Q!ws&O4S4@!#7tA!#7X;P!#5LC3NQ!#5>$3J!#Io&!#Es4T!#D?-S4AO2S4B!#5h,!#7;+!t<@!y\$!t<+40!sh,!#6NA!#6F$!#I+$!vZ,!#HW%!#5e$0Q4A!#H[&!zD%a!#6P&!#5l95!#HZ$!#T}1!uS%CQ!#Tu'S4D!~Z$!#6>&B!#69&!y;-K!yu%!s+$M!s+$N!s+$O!s+$P!s+$Q!sJ-R!s\-!z'0f0O7!#h9%2[!tM&EQ24Q46!#HE,O2!#46/LO2S4F!#Dz-4F!#@l$!zr]!w+-?g01L[S4GQ3:g01M;S4Hg01MgS4I!sD%NPS4J!sR$wO2S4KQ!s?$Q!s:&vO2S4L!s4'sO2S4MO3S4NO3g01O9S4OO2!{o'O3!{q7!s1&|f3!{|,O4!{{DC!#@UUM!{x$!#@E+!#SCBHQ!#>|%!{=%!#@I$4O2S4Q!{H%3Q3NQ3J!|:6!~%Q!#U785O6!~AM4QQ!}m:>!vHU!#8b%!uO'S4R!su`!#BY%!s+%!#9p$BO2!t~$!s6'DO2S4SO3S4T!uJ$Q!#:,'!tF'!x_9!x2L!#5V51Q11Q!#k^&!#5V&UO2S4V!xH4O8!s$%!#4zK;!#5$3?!~[&3[!#DD$!#VU&af2!#Cu$f0O!#W&%4Q24f2Q2af3!#4c%W!#5T+f!#W;'Q1PQ2B!sH$!v`&Xf5O2S4Y!#u%+4!#X1$4Zf5!tC+5Q4UO2f4!#6?/!s+5!#E?1!#6W'4D!#l4-!#U%+<f@f^fkO!#=q$!#6B$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!#60$!s+$Gi2T1!#6e$TQ2<Q!#62$!#Ci$4UO2!#6:0!$'L,p+01N!$T-+25O!$Sv%4[O!$Sv'QQ27!#Oh$4\!#[K$1S4]!$%1,p+01M!t=&!yT/!#wT+S4^O2S4_Q1xg01OeS4`g01Q=S4ap+01O!sJ%bO5Q1Bg01RQS4cp,1v!#V%%!#hK,NQ4b!xT%4bQ2IO!$%T-!tV6U!t$%dO2S4e!#{T%!#o,+1SdS4fQ!tS-O2!$#\%!t<&g01U;S4g!sJ/S4h!tP&h!t5$;O1S4i!tX+!s`,VSS4j!s`1k!s`&k!#xS%4h!#=K%!#L~&Q2Nf0O2S4lQ2Gf0g01WkS4m!sl&!$+F'!t5/YCS4n!#:$$ZUS4og01[nS4pp+01QO1O1Q1Pg01]BS4q!sn&!s=$!|`$3S4r!tb&r!xq$qO1S4s!{],i2U1j!{>$UO!#p-,!#km%P!uR$!#km%N!#km%M!#km$LO3O3f~!z'0PQ!yp$!yU4PQ!y3$Q4`!tp&R!vN%t!wU%!x|,P!x|3t!u4&t!x|7PQ!xd4Q!x_+R!x_7Q!xZ+!tP&u!t-&uQ!xR5Q!xM+!sS&v!sS&v!xM'u!xM0!xC&Q!x>+S!x>4Q!x9$Q4oQ!x/%T!x/&Q!x&+T!x&/w!t?&wQ!wz/!wu7!v4-Q!w33!tU$S4x!w33Q!ue3x!t=&x!w37Q!w3?S!w3A!tP&y!t-&y!w3@!sS&z!sS&z!w3'y!w3AT!w3DU!w34U!w3/{!t?&{!w3@!|$&T!tx$!|$&R!|$&Q!|$%P!#to%!vY+S!wX3!$3['!wU/T!v/3!sT'V!v/%|!tn&|!wd7T!wd?V!wdA!t-&}!t-&}!wd@!sS&~!sS&~!wd'}!wdAW!wdDX!wd4X!wd-5!#jL$Q50!wdB!vp/U!vp;!t\$S5!#]1$Q51!vp7U!vp?W!vpA!t-&2!t-&2!vp@!sS&3!sS&3!vp&52!vpAX!vpDY!vp4Y!vp/4!t?&4!vp>!{T&X!tv$!{T&V!{T&U!{T%T!{T&!w=,W!w=;Z!u`%5!tG&5!w=7X!w=?Z!w=A!t-&6!t-&6!w=@!sS&7!sS&7!w='6!w=A[!w=D\!w=4\!w=/8!t?&8!w=@!v]7!tI$S59!sg&9!v]7Y!v]?[!v]A!t-&:!t-&:!v]@!sS&;!sS&;!v]':!v]A\!v]D]!v]4]!v]/<!t?&<!v]<!zr&\!tt$!zr&Z!zr&Y!zr%X!#7H&!w&4!t:$S5=!t4&=!w&7\!w&?^!w&A!sE$S5>!t-&>!w&@!sS&?!sS&?!w&'>!w&A_!w&D`!w&4`!w&/@!t?&@!w&>!v--]!v-?_!v-A!sE$S5A!t@&A!v-@!sS&B!sS&B!v-'A!v-A`!v-Da!v-4a!v-/C!t?&C!v-:!z0&`!tr$!z0&^!z0&]!z0%\!#>R2_!vS?a!vSAb!u~%D!te&D!vS@!sS&E!sS&E!vS'D!vSAc!vSDd!vS4d!vS/F!t?&F!vS<!uQ7!tE$S5G!sc&G!uQ@!sS&!#~{%5H!uQ'G!uQAd!uQDe!uQ4e!uQ/I!t?&I!uQ8!x|&d!tp$!x|&b!x|&a!x|%`!#4-3g!t6/S5J!t0&J!uv@f!sS%K!sS&K!#Bj&g!sF/!v&Ag!v&Dh!v&4h!v&/L!tK&L!v&:!u-7!tC$S5M!sa&M!u-3g!u-Eh!u-Di!u-4i!u-/N!tK&N!u-6!x0&h!tZ$!x0&f!x0&e!x0%d!x04j!t4/S5O!t-&O!uS3i!uSEk!uSDl!uS4l!uS/P!tK&P!uS8!#7a,iQ!#xx%NO2S5Q!$Ug&QQ20!#[Z$5RQ1`O2S5SO5!s`8!#[X+!%0Z%S5TO2S5U!sr,1q!sr&V!sr&W!$W+&!so52=!sj%XO2S5Y!sj-z!sj&Z!sj&[!$ZS$!wo$l!vS$!wo&j!wo&i!wo%hO3O3p+01W!tA,kQ!ua%!uK4lQ!u-%!tp1lQ!tX%!tB'!sW-m!sW8m!sW-!tq%20p+01o!tq&n!tq&m!tq%l!#8j2o!s|720!s|-g01^ZS5\!%,7%p+02!#3+&Dp+023!s8&S5]!s;$E!sL'!s?%!tV%21!tV%20!tV%oO3S5^O4S5_!s[$Fp,1vQ5^O2S5`!s8$!#[1+22!$mU+S5a!sD6!$hd&S5b!sD6!$dO&S5c!vo+Q5^!$`l,S5d!s@1!$]a+!u?$!y>%eO5S5f!sL,!$]k9!sX+O!v3$gO5S5hO2S5iO2S5jO2S5kO2S5lO2S5mO2S5nO2S5oO2!yF&\Q5]Q5op!~p$5\Q5_Q5nQ5\!uN2!#^=4Q5^!#UT1!u1'pO5S5qQ!#Qh'!w0&rQ!#62-5p!~%&p!#E`%S5s!t&1!#?+;!ug'S5tO5S5u!s~0!#4=&!t['!#]q%5v!#9g%S5w!sV1j!sV1!#[q%5x!#<b&v!#5%$S5y!#5+924!#5+B!$T@$!#5+-!s8%!#5+&!#[X%5z!#5+5S5{O2S5|O2S5}O2S5~O2S60O2S61O2fQ!wz$qQ61g01_5S62!|c&1!wc&5!tO$!}\%fM!#yw/oO2S63O1S64!u,&28Q!s7%5O2S66!#z$S!$?1$!wI+!%/0%S67!$?=+!sC+!#5f$6!#PD%2N!#9E12>!sF%9O!#o01S6:!$?`/!sW+?!sW%;!$?o36<!$?o0!t6$6;O2S6=!w300S6>!#|<&u!#mT'6?!v<'7!$>>-4\!tf3@!$1|%4!$1G$6A!ui3!%%b%!uf9B!y\'!su'Bf9!so&CQ32f<!s3&DQ3jf?!s3&E!$,l$!#t9/1?Q4GQ3:Q4H!#}h&L!#}q0tO2Q4MO3S6FO3Q!#}^0S6G!#}a2!s+$!#}W%f4Q3|O4f!sC1!$?m$4O2S6Hf4!#~'+f2!#~7-S6I!$/7Z!#zp?4!s+,!#}_%SO2S6JQ4BO3S6K!#z#&zO2S6LO3S6M!#xQ/S6N!#}>:6O6S6!sI$P!#|df!tl%bO2S6!#{L&S6!#|o`!#|C$6!uB,S!$$8Z!u6B3NQ!$Bp'S6T!vP;7O6S6UO7S6V!$2}K3N!$Ba'!wr&4^O2O3S6W!$30'!#}:Ri2V4__x!s:%V!#}H%B!$UH0!s%,!#7^$aQ4W!y=&Xf0!#|5$S6Y!}f%f3O2S6ZQ4Y!#85'f4O2f8O2S6[!#3b&Pf4!u3%!~z0!s+2!#|l6V!s+$!$V,,G!~y,F!#50$\Q4iO2S6]!t;$fQ4CO2S6^!$po,!$@F&6\Q2ffjp+01Ip+01VfPO:S6_!vK$7i2W!$;>$6!$<6$Wi2X!$;O%!#}v$X!s+$!$4P$!$4n$!$54^Xi2Y!t,&!$=_$Y!tD%!s+$F!#5z&_O2eQ64Q!#9lU67Q6:Q6<Q6>!#9x&!vF$`!#9l,i!#6u2!sH$a!#6l+b!s/'c!#9T0i!#9E4d!#9E/!sk,!#9:&e!#9:%6?Q!#8b&Q6AQ6bf7!#7]%f!#8h2D!#8h>E!xm%g!#8k-hQ6DQ32Q6EQ3jfB!s~&i!#8]H!$7P1uO2S6j!#8`%k!#8`5l!#8`'!#7h[6O!$1CAJQ3NQ6K!$0d'S6m!#4wB!#68a6!$Qq$!$cd'6n!t?D!#6ZC!#5KJ!#5E$6W!#:9&sO2S6oO3S6p!tc$!$eg$RQ1<O3S6q!#5\1!$3rS!#5VD!$3^$0Q!$3T$S6rQ6ZQ24f5Q2SO2S6sQ24Q4Xf6O2S6t!#5X+5O2S6uf9O2S6vQ!$4%&f5Q4^O2!uN$!|/1!#5ijI!{z%w!~#&x!$4$/!#5^+wQ2ffmp+01Lp!$'}&YfSO;S6y!vP$7i2Z!#5c%!va%Z!#4K,X!#5-,!#5^e!s+$!#5S%i2[!tE&!x-%[!s+$!tK%F!vf&4_Q28Q1xO1S6zO2S6{!vj$!#5}f!#4O8BQ6CQ32Q6DQ3jQ!#E3:1?Q!#DR9!s+%6Hf5!#D1,5!#D_0!#Dv&2!#Di/!y]$|!s^/!$CpG!#D\h8O2S6}!$?Z$6L!$=v%!sA$2PO2!$?T&6U!$ApD!#CRh}!#4@'~!$B:e6Q!#3k&6O2S70!$@N1!#D\Y!#D/<8O6S71!$P'M!$B+/!#58[i2\4__x!#5:$\!#5FB!#Cy&6Xf4O2f5O2Q!#Ca$!$A<&26O2!%qM%Q6uf:O2Q6u!#4t]\!#4z16]Q6^!$Po-!#CC-p+02C!#CE-p+01\fPO!$Ai$!$Au$!#4Q-!#C1k!s+$!#B~5p+020O2eS72!#4+e6`Q6cQ6dQ!#Aa<Q6fQ!#@s0Q!#@l&!x83!#@l4!#R55!#4^>!$Pn/!#Qi-!#4c35Q6H!#4GG!$LaE!#4&$\O2S73Q3!#3}&S!}MK!#P|D73!srJ!#3mg!$Zx%S74!#O5+7!$O&':O2S75O3!#3{`!#3PF!vu%7!#7^:!sh?!u1%!#BLj!#42&!zo5!#3j$3!$~t+!#Po%4O2Q6t!sE'!%~}$Pf6!v\$!#b;,f6O2f9O!$Np'f6O2S76!#BFb!#4P%f0Q6x!#B%98!#ar'2EO2O1p+02Ffk!#B='Yp+01^fSO;!v>$!#4V$!#B/~!#B/,!s+$!#A|5p+020Q65O2S77!#Av$S78!#4s&u!#qz'7!%#{$NQ1qO2S7:!#`w+5V!#`w17;!#dGY68O2S7<!#QM+69!#OZ'!#bi/!t4$=!#cm8@O1O1S7>!#QN37?!#cm57>!#gw10S7@!#6s0u!#t2'7!#c8&1zO2S7B!uz-Z!tl3CQ3u!#vK'7D!sN&20O2S7E!s_-R!s_3F!$bH'!#=+6!#7u4!#QZ$rQ1xO1O2S7G!s?&6j!sB-s!sB%HO3!#8H&!sm2!s]+4KQ!sM-S7I!sP7N!slF4M!sl-J!#9`+!s$%S7K!#9i@6!#9iA!#GD-6O2!#e+/!$d=/S7L!$d@w!#Dk$}Q3LO3S7!#d`0!#8_J!$^k%!#FP'O7S7N!#EHZNQ71O7S7O!#;be!#H2+7P!#ULd!v~]40Q4!yD$Q!#;|+6}!$bp&~O2S7RO3S7S!w?N!sf+2>O2S7TO3S7UQ!$iU-O7S7V!vd`!t~275O3S7!#f'&S7X!#K~f}Q70O3S7Y!u20S7Z!#>||!$h&,!#LK89O6O7S7[!tQ,!xiV!#[&$!uH+!w0G!#j#+!#?},!#@'^i2]4__x6!s4$]!#MEE!$hq&4Zf!&2G'f0!$gT,S7\!#jf+2af6!$hK%zO2S7]f1O2f7O2S7^!#@|%6O2S7_!sy$Xf8O2S7`!t1&76Q1Pf8!{f&a!t<+8!{8&b!&3<$S7c!s?&6!&/]$Pf9!#E@%dO2S7e!sD&:!#RX%f!tN%g!#B#+:O2f!sx$h!$j3'!t6%4^O2S7iQ2s!#BI/9f!t+$jQ7i!#lPA!#B]Z]!#P512GQ6g!#]z$7kQ!#lZ8g!#Bw/AO2O1S7lp+02BQ2ffffip+0!$be$U!#C+'Zp+01[fOO@S7m!yG$7i2^!%0@$3!%22%^i2_!s8'!%%X$_i2`!s8'!#Cd$`i2a!s8'!#mS$ai2b!s8'!#l^$bi2c!s8&!%'@%ci2d!s8'!zs%di2e!s8'!{#%ei2f!s8'!%+Q$fi2g!s8'!$|{$gi2h!s8'!u&%hi2i!s8'!u&%ii2j!s8'!u&%ji2k!s8'!u&%ki2l!s8'!u&%li2m!s8&!#p4%!vD%F!y@&6{!#Rq%!zo$7Q4_O2O2eO=Q5\Q5rQ60g01`!$42$,1Cp+021p!$&g+IQ72Q!#E]'79Q!#E&U7<Q7=Q7?Q!#CW17AQ7CQ7DQ!#BIR7GQ!#lm'S7n!sE&!s/6J!s/<!#A`5L!#BN0o!sY'!s/5I!s/6!#B51!s$3!#BB'!#A;x!#A,$!#{='!#=hG3!#A,6!#:Qv6!tk2!#_[0!t69!#@|~!#@|>!#Sa$!#@UI!#@<$!%%rN!tIF!#</&!sraYQ!#djN!#>f-D!vjr!z+,SO!z^R!%$~+}O1S7pO2!%-+5!t~|!%&L4!%qw$!#R5$qO2!uE]2Q2n!sm%r!uJ8!u3ro!t:%s!u%a!s%&^!uz,t!u36!#D$l!#CxV2!#A9'2!#Cx,!#B#%7]f3!#Cc$Q7_Q!#CL'1Pf4f5O2Q!#CH&7b!s]&!#Ci$7d!s1&ff6O2Q7!%q`$!sa'8f9O2S7u!#CG%DO!tQ,:Q7p!$0F$!tQ&!#Dc$!sQ&!yX$!sQ-r!sQ+!sN2s!sN1t!sN'!#C`~!#C`,!#CU>fQ!#CF%!#CCC!x_$!#@d$^!s+$!$1Y$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!%d9$g!s+$!%_]$i!s+$j!s+$k!s+$l!s+$!#A0&!w2,7!$R|&!w^-!u,$pO2!#AN%!wb0!sV'!wc/!s6$r!sV/!sS3s!sS2t!sS-O2O2eO9Q5\Q5sQ5~fE!s1$uQ5}Q!$FB-eQ1xQ5t!#BY,A!#|,~!#|,E!#|&,!$/tD!$>uD!#yiD!$-4l!$<Y8dO2O3S7v!#4Z&!#4L^!#4@<6Y!#wH%!$;r1dO!$;raQ!$:u&!s+$!#vT~!#vT3Q4e!$'Uh!#vO`!w14!$7VN!$6ef!$68~!$6887vQ6oO3S7wQ!#rQm!z|>rQ6ZQ6sQ6tQ!$5>1dO!$5>oQ!$4G&!s+$!#q3~!#q3EQ4eQ6zO2S7x!$4%%!#RU~!#RUJ!#ka,!#PED!#h~D!#h_D!#N4f!#f/D!#eLD!#diD!#c`a!|]%!#c`O!#9-+!#F^~!#F^87\Q7^!#F3%7cQ7eQ7gQ!#aC4dO2S7y!#aC/7jQ7y!#DX~!#DX&Q!#`+&!s+$!#Cj~!#Cj$!#Bb%x!#]t1eO!#]t,wQ5|f!s1%yQ5{f9f8!$<^$!s$'Q5_e!sE$`Q5mQ5\!$ek+!$mu5!s=$!$lD'S7z!s=-!$lE'S7{O2!#C_-!so'!#C_,5!#C_~!#C_~!#C_~!#C_W4?O3S7|!#CW~!#CW;2N!#CW~!#CW~Q2NQ5Q!#CW~!#CW~!#CW~!#CW~!#CW&|!#CW%}!#CW~!#CWF2N!#CW~!#CW~!#CWF5Q!#CW%~!#CW~!#CW~!#CW~!#CW~!#CW~!#CW<}!#CWT|!#CW~!#CWf2NO2S80!#CW280!#CW~!#CW~!#CWE~!#CW05Q!#CW,7zQ7{!#B;/!#Bm%!#B;,1!#^t~!#^t~!#^t~!#^t]5TO2O3S81!#BC~!#BC;!tL$!#BC~!#BC~Q5U!#BC~!#BC~!#BC~!#BC~!#BC%81!#BC$82!#BC~!#BCF5T!#BC~!#BC~!#BCGU!#BC$83!#BC~!#BC~!#BC~!#BC~!#BC~!#BC;!|]%!#BCO!#9-+!#BC~!#BC^5TO2S84!#BC34!#BC~!#BC~!#BCD83!#BC1U!#BC&!#B:-!#]j%!#B:,0!#B:~!#B:~!#B:~!#B:^X!#B:$5!#B:~!#B:<X!#B:~!#B:~Q2NQ5Y!#B:~!#B:~!#B:~!#B:~!#B:&5!#B:%6!#B:~!#B:GX!#B:~!#B:~!#B:GY!#B:%7!#B:~!#B:~!#B:~!#B:~!#B:~!#B:<6!#B:T5!#B:~!#B:gXO2S88!#B:38!#B:~!#B:~!#B:E7!#B:1Y!#B:%!#yf$`!#yf$aQ5lp+01[!s4$bQ5kp+01W!s4$cQ5jp+01S!s4$dQ5i!#Bu-!%dM&!#Bu+p+01O!#Bx~!#Bx2Q1!&_~5<!~lC!&R^-!#A`S1p!#A`$9!#9d'!{HAQ1?!$eT%0O2S8:!#A-+1!sr$S8;!z?-124f0!$Ep'p+01IO2S8!%3K~!%3K:7:!#@c~!#@cE!xKY!#>v@MQ42!%Hy,0Q1_O1!$PY'S8=!#?fO9!#?f%>!#?f1!y$H3!'Cj%8!%,t%Q8;!%Js$8@!%QW2!y&3HO2S8!&St$!#>`~!#>`L1q!#>`%B!#>`5!#Nb~!#Nb-!#8^%!yI3!&kYE!xYE3JQ!%Be&!$um+8C!#<V`>!#<V1PO!&j}Y!wK$f0!%A8$1O2S8D!#8R&@f2!%AL$!#:X9!&jy%!%1'$C!$o=/B!'RR$S8EQ1q!$On$C!zE0\!&j~/!#N3~!#N3/!uO%B!#:{01q!$6,-fQ5h!#:I/zQ1vQ5e!#:I0K!#:I~!#:I~!#:IJy!#:I$F!#4GM!#:?1yO2S8G!yT1Q!#:,~!#:,<B!#:,~!#:,{!#9HQF!%+v&2!x%%H!#9PS!#9E+G!sl$S8I!#9E3Q!#93~!#93TzQ28Q1!'?M$8J!#98~!#98z!#8XbH!#8Xj!#8G+I!#8GH8EQ1z!#8'~!#8'WJ!#8'1z!#g<5!&0+$5g!#7z0J!#7z~!#7z~!#7zC7RO3S8K!#7r\~O2S8L!#7r~!#7rKE!#7r~!#7r~!#7rNK!#J<%M!#7j]L!#J1%N!#7j~!#7je20!#Iw%O!#aY~!#aY8Q!#[Q'!xA4!'GBB!$=7X!#^1$!}@'S8P!#J`JT!#J`1O7!#9,`!'/$0Q8!#9,P!'Ev,!#^j&!'ET%1Pf0Q1~O!$wT+0Q2>!#Jz$O!$s;&8!'$I,f!%eO$8L!#_4/!#^b1f0!$vb&!#9_/Y!#9_/!#^[~!#^[/O!#9Y0!$u9$!#^[%!$YQ1!&Ft$!&ED%5^O3ei2n4B33!%Bi$ni2o4B34!vz%of1f0O2n21110!s#$12!s/&!sF$Gi2p2B8!s2$p!sR=i2q3Hin!sM$qi2r2Hh!s2$r!sY'0!t,<s2Hb!s2$s!sREt3CPt!s3$t!sSEu3Hlf!s3$u!sSEv2TF!s2$v!sREw2CL!s2$w!sREx3T2!'N+$x!v\?y2D!#4t$yi2z3S!%A1%z!&M{%Mp+01L!&L0%K!&L0%J!#_W&3!xP${3Fa!t7%{i2|3Fa!'b&$|!tq+0!tq5!'-_$}2_H!sR$}i2~4Am_S!s4$~!uSD304Am_ZpB0130!sTE14Am_N!sT$1!sTE24Am_!wY$32!sTE34Am_C!sT$3!sT?!uh$343CS3!sS$4i353CS!vW$35!vJ?!t6%63CS!vw$36!t5E74Csp!|u$37i384Csp!tD%8!t7E94Cs!'g#$39!sTE:4Cs!'gc$3:!y}=!tf';2H!tV%;i3<2H!t4%<i3=2H!sj%=i3>4C1!#3%$3>i3?4C12!t<$3?!un21!t\5@4C10!sb%@!t\2!sT6A3G!#86$3A!sSEB3G!#pp$3B!tVEC3G19!sS$C!t$ED2T!v#%D!t#EE2TK!sR$E!sREF2HV!sR$F!sREG2H!{X%G!sREH2bs!sR$Hi3I1a!s1$Ii3J1M!s1$Ji3K1R!s1$Ki3L2w!x`%Lo").
Qed.

  (* clk across a register change that keeps IBFIX's, IBVARS's, tkeep's and the relation's registers *)
  Lemma clk_keep : forall (w3 : iw) (R R' : bvmap 5 word) (M : word -> option byte),
    clk w3 R M -> (forall q, reg_in q [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R' q = getr R q) ->
    clk w3 R' M.
  Proof.
    intros w3 R R' M (HF & HV & TK & T2 & G19 & G25 & G24 & C104 & C120 & C144) K.
    unfold clk. split; [unfold IBFIX; clA_keepr; exact HF|]. split; [unfold IBVARS3; clA_keepr; exact HV|].
    split; [unfold tkeep; cbv zeta; clA_keepr; exact TK|]. split; [exact T2|].
    split; [clA_keepr; exact G19|]. split; [clA_keepr; exact G25|]. split; [clA_keepr; exact G24|]. auto.
  Qed.

  Lemma cl_fill_rel : forall (c : nat) (j : nat) (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte)
                             (w3 : iw) (len : Z),
    flr bx I0 R M w3 len j c ->
    let s3 := w_s w3 in let h := is_have s3 in
    let s4 := iset_have (iset_lens s3 (fillL (is_lens s3) h (j + c) len)) (h + Z.of_nat (j + c)) in
    exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw cl_FH) M s6a_rom) (mkst R1 (zw cl_J) M1 s6a_rom)
      /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx (wset_s w3 s4)) I0 M1 /\ HP M1 /\ clk w3 R1 M1 /\ tcells v s4 M1.
  Proof.
    fp_ctx v C RNG FP.
    induction c as [|c IH]; intros j bx I0 R M w3 len HL; cbv zeta.
    { destruct HL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hc). lia. }
    pose proof HL as (HM & HPM & HK & TC & G13 & G12 & G11 & Hl & Hh0 & Hhc & Hnn & Hc).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DS : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (bm_fr _ _ _ _ HM) as Hfr. pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    assert (C440 : cell s6a_segs M (FA + 440) 8 (S + 168)) by tb_fs.
    assert (WS : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (WL : forall x : word, S + 168 <= bv_unsigned x < S + 808 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    pose proof HK as (HF & HV & TK & T2 & G19 & G25 & C104 & C120 & C144).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20).
    pose proof TK as (T22 & CL & TF & Hlf & CPt & Hb & Hh & Hin).
    assert (C384 : cell s6a_segs M (FA + 384) 8 (S + 156)) by tb_fs.
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HFN : 472 <= bc_sp v - FA) by lia.
    set (s3 := w_s w3) in *. set (h := is_have s3) in *. set (L := is_lens s3) in *.
    set (i := h + Z.of_nat j) in *.
    assert (Hi : 0 <= i < 316) by lia.
    set (bxj := bset_w bx (wset_s w3 (iset_lens s3 (fillL L h j len)))) in *.
    (* lens[i] = len *)
    pose proof (ibmem_sf v _ _ _ HM) as SF0. cbn [b_w bset_w w_s wset_s] in SF0.
    pose proof (sf_lens v C (iset_lens s3 (fillL L h j len)) M i len SF0 ltac:(lia) ltac:(lia)) as SF1.
    assert (E1 : iset_lens (iset_lens s3 (fillL L h j len)) (arr_set (is_lens (iset_lens s3 (fillL L h j len))) i len)
                 = iset_lens s3 (fillL L h (Datatypes.S j) len)).
    { cbn [is_lens iset_lens]. rewrite fillL_snoc. rewrite wrap16_id by lia. reflexivity. }
    rewrite E1 in SF1.
    pose proof (ibmem_sw1 v C bxj (wset_s w3 (iset_lens s3 (fillL L h (Datatypes.S j) len))) I0 M
                  (S + 168 + 2 * i) (Z_to_le_bytes 2 len) HM ltac:(lia) ltac:(tb_len) SF1
                  eq_refl eq_refl eq_refl eq_refl) as HM1.
    subst bxj. rewrite bset_w_twice in HM1.
    set (M1 := wbytes M (zw (S + 168 + 2 * i)) (Z_to_le_bytes 2 len)) in *.
    assert (MF1 : ib_mframe v M M1) by (subst M1; clA_mfr 3).
    assert (HK1 : clk w3 R M1) by (subst M1; apply clk_w; [exact HK | lia | tb_len | right; lia]).
    assert (TC1 : tcells v s3 M1).
    { destruct TC as (A128 & A132 & A136 & A140). unfold tcells. subst M1.
      split; [apply cell_write_other; [exact A128 | ..]; tb_len|].
      split; [apply cell_write_other; [exact A132 | ..]; tb_len|].
      split; [apply cell_write_other; [exact A136 | ..]; tb_len | apply cell_write_other; [exact A140 | ..]; tb_len]. }
    destruct c as [|c'].
    - (* the last trip: lens[i] = len, then have = i + 1 *)
      pose proof (cl_fill_last M R FA S) as W. clA_feed W. specialize (W i len). clA_feed W.
      destruct W as (R1 & MS & FR1).
      replace (S + 168 + i * 2 ^ 1) with (S + 168 + 2 * i) in MS by lia. fold M1 in MS.
      assert (MF2 : ib_mframe v M (wbytes M1 (zw (S + 156)) (Z_to_le_bytes 4 (i + 1))))
        by (eapply (ib_mframe_trans v); [exact MF1 | clA_mfr 3]).
      exists R1, (wbytes M1 (zw (S + 156)) (Z_to_le_bytes 4 (i + 1))).
      split; [exact MS|].
      split; [exact MF2|].
      pose proof (ibmem_sfree_a v C _ I0 M1 (S + 156) (Z_to_le_bytes 4 (i + 1)) HM1 ltac:(lia) ltac:(tb_len)) as HM2.
      assert (Es4 : iset_have (iset_lens s3 (fillL L h (j + 1) len)) (h + Z.of_nat (j + 1))
                    = iset_have (iset_lens s3 (fillL L h (Datatypes.S j) len)) (i + 1)).
      { replace (j + 1)%nat with (Datatypes.S j) by lia. f_equal. unfold i. lia. }
      rewrite Es4.
      split.
      { pose proof (ibmem_sw1 v C (bset_w bx (wset_s w3 (iset_lens s3 (fillL L h (Datatypes.S j) len))))
                      (wset_s w3 (iset_have (iset_lens s3 (fillL L h (Datatypes.S j) len)) (i + 1))) I0 M1
                      (S + 156) (Z_to_le_bytes 4 (i + 1)) HM1 ltac:(lia) ltac:(tb_len)) as P.
        rewrite bset_w_twice in P. apply P; try reflexivity.
        pose proof (ibmem_sf v _ _ _ HM2) as SF2. cbn [b_w bset_w w_s wset_s] in SF2. exact SF2. }
      split; [exact (HP_mf M _ HPM MF2)|].
      split; [apply clk_w; [apply (clk_keep w3 R R1 M1 HK1); intros q Hq; apply FR1; eapply reg_in_sub; [| exact Hq];
                            reflexivity | lia | tb_len | left; tb_len]|].
      destruct TC1 as (A128 & A132 & A136 & A140). unfold tcells. cbn [is_ncode is_nlen is_ndist is_have iset_have iset_lens].
      fold s3.
      split; [apply cell_write_other; [exact A128 | ..]; tb_len|].
      split; [apply cell_write_other; [exact A132 | ..]; tb_len|].
      split; [apply cell_write_other; [exact A136 | ..]; tb_len | apply cell_write_same; tb_zl].
    - (* more to come *)
      pose proof (cl_fill_more M R FA S) as W. clA_feed W. specialize (W i (Z.of_nat (Datatypes.S (Datatypes.S c'))) len).
      clA_feed W.
      destruct W as (R1 & MS & R1_13 & R1_12 & FR1).
      replace (S + 168 + i * 2 ^ 1) with (S + 168 + 2 * i) in MS by lia. fold M1 in MS.
      assert (HL1 : flr bx I0 R1 M1 w3 len (Datatypes.S j) (Datatypes.S c')).
      { unfold flr. fold s3 h L.
        split; [exact HM1|]. split; [exact (HP_mf M M1 HPM MF1)|].
        split; [apply (clk_keep w3 R R1 M1 HK1); intros q Hq; apply FR1; eapply reg_in_sub; [| exact Hq]; reflexivity|].
        split; [exact TC1|].
        split; [rewrite R1_13; f_equal; unfold i; lia|]. split; [rewrite R1_12; f_equal; lia|].
        split; [clA_keepr; exact G11|].
        split; [exact Hl|]. split; [exact Hh0|]. split; [lia|]. split; [exact Hnn|]. lia. }
      destruct (IH (Datatypes.S j) bx I0 R1 M1 w3 len HL1) as (R2 & M2 & MS2 & MF2 & HM2 & HP2 & HK2 & TC2).
      exists R2, M2.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
      split; [eapply (ib_mframe_trans v); [exact MF1 | exact MF2]|].
      replace (Datatypes.S j + Datatypes.S c')%nat with (j + Datatypes.S (Datatypes.S c'))%nat in HM2, TC2 by lia.
      split; [exact HM2|]. split; [exact HP2|]. split; [exact HK2 | exact TC2].
  Qed.
End ClFill.
End FXG.
