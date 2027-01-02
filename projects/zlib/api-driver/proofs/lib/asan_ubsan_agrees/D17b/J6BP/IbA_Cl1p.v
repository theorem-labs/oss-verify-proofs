(* ZIB_P, IbA_Cl1p (mmap-port): the P twin of             (       ), re-cut on the plain image's code: inflateBack's
   CODELENS decode (            the loop's head +0x618 reads lenbits / lencode from the state, here.bits = lbu 1(entry)
   at +0x638; the PULL at +0x654 (s0 = the bits it counts, a0 = lenbits, a1 = lencode kept), in() at +0x6a4, its return
   +0x6a8 -> +0x648 reloading both; decoded at +0x6b0 with a2 = &lencode[BITS(lenbits)], s8 = here.bits). The
   code-length code's table has entries of at most 7 bits, so the decode pulls at most one byte. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_Cl0p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_IbA_Cl1p () := KReplay.lz_vm "#$E;I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!wCD1!wC>Z!vv/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!vI83and00C56Stdlib6ZArith6BinInt1Z2lt!uT@1!s`<3pow!sC<6modulo!sc=add!tb>e!s_=sub!y%9or00!vj_6MemRel4cellC:!snZ4D17b2DP5DPImg5psegsK!|a;3nat!yU4!sE21!uIf5cells!zIA;bv_unsignedC!y^8notK!~{C2!vW\8ZlibSpec6zmodel<InflateState9code_bits!t-l;!t-&Arms5BITSv!z1=mul!#4R=N00!vyA5bv_eqK!#4v:1!w586eq_ind!#5T9x00I!#5TZ6CatSim6msteps!#6Egmkst!|Aa3D6P6Segs6p7s6p_rom!tf\7CatExec6wbytes!#:N:?!s<26BvBase=Z_to_le_!sc$!#;U;4bool!#3w`9!#7c$Tac6reg_in!|m<4lis!#30>!sF%1K!t{A2!{H<=pow_le_mono_rI4!sM&9micromega:ZM!s1';!sb%!ub$!#=43!ta30K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eK!|x5!u@-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!y|B1!sxA=!sx0C!xo<4find!yT@2!y6F8!sJF5!sJF3!wyE2!wyI3!};<>pow_pos_nonneg!#3`[3J6S7InflMem>zalu_sll_small!#9D7!#F$$!#DP<:pow!tb'!uY59SatDivModCZ_mod!sP&!s,&K!xz@!#3Q/!v^E5Psatz06!sOK5!sOK7!sOK!xu?3Pol!sGE1!t9K2!vYN1!|6@3!{FF!#4AE7!sIE5!#L9i4zaluK!#Pu?5Instr5aluop!}TG3!}TI1!x-C!#F_l?!#EW%GarbBase;BITSv_bound!~Zh?!#G['_range!#7^+5Lists7ListDef6Forall02I!#K0^!x+%8sidecond!#NIa!st'c_denot!#BDh3mkEC!#:[:3app!#CSiNoVals!ssi2F!#E9i3F0'K!xOo5K!~Kje!#<+$!sto3!stp1!stp9!stp6!stp8!stpA!#\G?3!zLp1!#8}F;branch_!sX$6!sXT2!u$p!uvg6region!z`r@!#\ae<cell_read_at!#X/78!#X/$_r!#az<of_nat!sF<9mod!#FV$!#En5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!uv9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#Ri;3nat!#[wf3rdn!#imjed!#btC1!#[IRbytes_le_to_Z!#NGhctab!{v%bits!{:<4lan!#j7<4lxor!vWj5zaluw!ss\4J6BP8IbA_Cl0p=ib_idx0_probe!#K7E7!#QA75False!#Yb7!#IF14!vB<7add_0_r!tSF6!#G9B1!#FCe9scs!#FDn=!tj%_of_rev!#g|73and!u2a!t=,7pins_ok!#^]<prod00I!#9xn0K!t<A1!#3Cjvv!vDi8vb_go!#Ilk8f!sup7rg!su$I!#?Xl!#OEf7flat_ok!#NR<s!#Ri]!u&-sok!t5@fst!#8pJ>Riscv!sE+8store_ok!woi>symex_!s{'!#5z2Peano2l!#`;54Znat5Nat2Z6inj_le!#>#A7!#AI%!#B[<to_na!#4bi8!z?&!{6j;!vE&oundC;!#:_ZD17b!#:d-1p3FXG5clC_C!tvi4RVal!#I]e9sym_state!#I`q<!~pgsentry00K!srm1I!vSp!#4[f3run!z|j!uZ$!ti%!#4B;6length!#6dfregs!#4Pa!we+_reg!#:3jchanged!stjsr_pins!u\f5sr_i!#9nginv!w?i4s_pc!snf9mem!#Ebd!vF+_log!$-U9x!$-U98eq_tra!woh6sr_ge!uA`!#5h,6szwrapC3!$1A$7tactics<f_equal_help!u'cAux>!t5%32!#W`%!#:]q4cl_H!s{wC".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(* the decode's side goals: the index is BITS(lenbits); here.bits off the entry *)
Local Ltac cl_side TAB :=
  rewrite ?ib_idx0_probe, ?ib_idx0_probe' by (first [lia | nia]);
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits DPImg.psegs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val DPImg.psegs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
  | |- _ => rewrite ?Z.mod_small by lia; lia
  end.

(* the code points: the loop's head (the decode), in()'s return, decoded *)
Definition cl_H : Z := (addr! (AddrP.f_inflateBack + 0x584)).
Definition cl_R : Z := (addr! (AddrP.f_inflateBack + 0x614)).
Definition cl_C : Z := (addr! (AddrP.f_inflateBack + 0x620)).
Definition clC_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x620))] [].
Definition clI_C : cfg := CFG [] [] [ELit AddrP.f_ib_in] [AddrP.f_ib_in] [].
Definition clF_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xe94))] [].

(** the loop's head to decoded, no byte needed *)
Lemma cl_dec_hit : forall (M : word -> option byte) (R : bvmap 5 word) (S hold bits lb : Z) (codes : Z -> Z),
  getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 1 <= lb <= 7 ->
  cell DPImg.psegs M (S + 136) 4 lb -> cell DPImg.psegs M (S + 120) 8 (S + 1384) ->
  cells DPImg.psegs M (S + 1384) 4 4 1444 codes ->
  code_bits (codes (BITSv hold lb)) <= bits ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_H) M s6p_rom) (mkst R' (zw cl_C) M s6p_rom)
    /\ getr R' 12 = zw (S + 1384 + 4 * BITSv hold lb) /\ getr R' 25 = zw (code_bits (codes (BITSv hold lb)))
    /\ getr R' 10 = zw lb /\ getr R' 11 = zw (S + 1384)
    /\ (forall q, reg_in q [10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S hold bits lb codes H26 H18 H21 HS HS2 HSa Hh Hb Hlb C120 C104 TAB Hcb.
  unfold cl_H, cl_C. symex_pc_lit.
  pose proof (BITSv_bound hold lb ltac:(lia)) as Bi.
  assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
  pose proof (code_bits_range (codes (BITSv hold lb))) as Rb.
  symex DPImg.psegs clC_C 30%nat [true]
    [RVal (EVar 35%nat); RVal (EAdd (EVar 32%nat) (ELit 1384)); RVal (EVar 36%nat)]
    [(19, EVar 32%nat); (18, EVar 33%nat); (22, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 8); (36%nat, 256)]
    NoRegions [S; hold; bits; lb; code_bits (codes (BITSv hold lb))] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x584))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (cl_side TAB).
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-CDH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite ?ib_idx0_probe by lia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop's head to decoded with one byte from next (bits < here.bits <= 7, have = s4 > 0) *)
Lemma cl_dec_pull : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte lb : Z)
                           (codes : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 6 -> 1 <= lb <= 7 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (S + 7176 <= FR \/ FR + 240 <= S) -> (nx + 1 <= FR + 72 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (S + 136) 4 lb -> cell DPImg.psegs M (S + 120) 8 (S + 1384) ->
  cells DPImg.psegs M (S + 1384) 4 4 1444 codes ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x584 .. + 0x620): the
     PULL's bit counter is s0, which the loop keeps at state + 160 (inflate_table's &next argument, `mv a3,s0`):
     after a pulled byte the code reloads it (`+0x61c: ld s0,72(sp)`), so cl_dec_pull / cl_dec_ret take the
     frame cell 72(sp) and give `x8 = S + 160`; in()'s descriptor is loaded from 120(sp) at the call (1.3.1:
     kept in s9), so cl_dec_call takes the frame cell *)
  cell DPImg.psegs M (FR + 72) 8 (S + 160) ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  bits < code_bits (codes (BITSv hold lb)) -> code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb)) <= bits + 8 ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_H) M s6p_rom)
                (mkst R' (zw cl_C) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
    /\ getr R' 12 = zw (S + 1384 + 4 * BITSv (hold + byte * 2 ^ bits) lb)
    /\ getr R' 25 = zw (code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb)))
    /\ getr R' 10 = zw lb /\ getr R' 11 = zw (S + 1384) /\ getr R' 8 = zw (S + 160)
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 18; 21; 22; 25]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Cl1p ()) [] "#,z,p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1S1>pB1000g002]Q!t@$3IS1?!t7$!t/&@O1S1AQ1:O2S1Bg003nS1CQ!s%=!sy+4LS1DQ!tR$4fS1Ef9g005mS1FQ1Ag006PS1G!t9/Hg006nS1Ig007JS1JQ1AQ1HO2dO3O2g007mS1Kf8O1O3Q!t%$Q1Ef:Q!sw$Q1GQ1?!s%$!v2$L!sz%MQ1IQ!sp&M!sp&Q!sk5;!sk-2Q1LO1S1NO1S1O!sf-O!sf$S1P!si8<!si1?Q!vY%QO1S1RO1S1S!sq-S!sq&T!sq8=!uI12!sq&UO1S1VO1S1W!sq-W!sq&X!sq-g0097S1Yg009RS1Zg009nS1[f=O2Q1Zf=g00:LS1\Q1H!vW-!s%+!wW&]O1S1^O1S1_O1S1`O1S1aO2S1bO2O2!t~$Cg00:iS1cf>!so$!zD$dO2Q1[O3Q1ZQ1[f>!tC$g00;IS1ef?!vA'2!vG'!{I3Q1]O1!s$7S1fO2Q1b!tK'Q1cf@Q!t>-Yg00;fS1gQ1[f@O2S1hQ1Zf@Q!ua$f?O2!u0%YQ1hQ1gf@!wu-!uk&iO1S1j!sM+g!sH$3O1!vZ%gf=!s7$!v9$k!sL+!u^$A!v{%AQ!vv,!vV$lO2S1m!sx6!sW'g00<BS1nQ1b!sB'O2S1o!sY/!t,/!v]+!~H$pO1S1qO1S1rO2!|6$<_S1s!s\$efGQ1fO2fH!u3$Q1efH!wE12Q1^!v{'t!s,%uO2fG!tJ%!sl'D!tf,Q1efI!sj-N!sd'v!sY%g!sG3!v|%5O1S1w!x7,xO2S1yfD!u%&=9S1zg00>AS1{fLQ1yg00?NS1|Q!s%'g00?mS1}!sf%~O1S20O1S21fCO5Q1zQ1{fMQ1efJ!tK$tO1S2!t`$!si,Q21O1S23O1S24O1S25O1S26!s[,!zT2?Q1V!u%+27O1S28!s2%9O2O5g00@LQ1{fNQ1efKQ29O2!sm$!t&$:Q21!s{-?!s/-RO!{=12;fDO7!u:&OQ1efM!s`$pO1S2<O2Q26fH!u[+PfI!uE$}O1!s<-QQ1efOQ1v!sU$Q1efN!xX4U!tB/=O2O5Q1:!yx'efQQ2<!wT$AUS2>Q19f0O2S2?!z7$Q2?!sJ%1x!|T%g00B?S2@!}A$>fTf1O1g00BXS2AQ1=O1O3O1!#8\$i201xpB1120Q1ZfNg00C:S2BfIg00DZS2CfOfJO2!ti$!yZ$2BfJQ2CQ1efPg00F5S2DfL!}}&O!tO%fK!sX%!uo&G!y{%2E!tk&FRS2FQ10f0O1Q10f!sP$Y!t|$0f2O1f1f0!#6t%CQ2>f3f2O2!s/%1O2O3S2G!u4%!sI,2f1!sI%2f0O2!sc&0f3O1!sA$3!sV%S2HQ2G!sB&4O1!t$$3!#;^'G0f2!tJ%f0n20010!s#$12!s-%0i212b2pB0121i222b1!s2$2i231n!s1$3S2IQ!uR42H!w$$1!s+$2!s+$3S2Jf0Q19Q1F!s+$!zL/!s%/2!s/-!s2%!~5$S2K!zh1!yV/LQ1IO3S2MQ1KQ2LO1S2Ng00GTS2O!vN$LO!#7M&!yc$Q2M!v[$!s1$NO2O3dO4i241HpB2124S2P!#;I&!t{$!t/$Q1J!s2%O2dO3Q2NO3S2Qg00GnS2RQ1:Q2M!#?J$HJS2SQ1B!s%$Yg00HdS2TQ1{g00ImS2Up,2fxfWf1fXg00K4S2VO5Q!s>'0Q1K!~a4!#::4?Q!v1?WO1S2Xg00LES2YfX!sz$efV!|f$!|+$MMS2Z!}V&Q!#6S+!yc$2VO5O3!zb':Q1Ef0!#>H&O!w3&[O2S2\!s~&TQ2DfP!{{&SO2S2]O2O2S2^!#?6$!so7S!so&_O2S2`!so&SQ!|D$!s[<W!s[&aO2S2b!s[$nfR!u5-!s`<!vo%iO1S2cO1S2d!sp&eO2S2f!tM%Q1efUQ29O2S2gQ2DQ2:Q2CQ2^fOO2S2h!v=$!t0??Q2c!wG%i!t,&jO2S2k!zW$BfNQ2h!wj&!sj=UO1S2l!se&mO2S2nQ1KfO!s[@QO1S2o!s[&pO2S2q!tB$g!s\<2E!sT&rO2S2s!wF&UQ2=!uZ'0Q1AO1S2tQ1Dg00NJS2ug00NjS2vf0g00P7S2wQ2tQ2rQ!s/&m!s/'p!s/'e!s/&!#Dw/i!vC%x!tQ$!sP'[!s/'a!s/'_!s/'jg00PWS2yQ2tO1S2zO3!s$42g00Q7S2{O3S2|!ug,2f1O2S2}Q1EfY!#6O$!#8Z&51qpB1125!#7m$!s$/i262R'pB0126O2i271b!s3$7Q2IQ!#4z02!zS'~Q2XQ!#3y%W!#3y2~!#3y+X!#3y%!#3t%30!#3t0W!#3t,!#Gz$Q2XO3S31Q!#3o%~!s+$!#3j+Q2TQ1{!#3H'XQ2MfYQ!#3\0f1Q2YfY!xV&W!~g&Q!~b+R!~bB!~J+UQ2DfQ!~J&TO2S32O2S33O2S34!z,1!~5+T!~56!}u+S!}u;!}M/V!}M%35!}M,34fPO2S36!}M5!}$+OQ36!}$5!|`%P!s;2!|@$35!s<2s!#69+!|$'2tQ!yw+!yn%Z!yn/!yi;!yc'!y^%g00QWS37Q1HfRQ1jQ2yg00R>S38O1g00RjS39Q!s3&SJS3:Q1C!s3%hS3;!s3'TFS3<g00TjS3=!s;'UUS3>g00V4S3?Q3?g00VTS3@g00W4S3A!#MD$W_S3BQ1CQ1[O2S3Cg00XBS3DQ!s<&HO2S3EO4g00XiS3FO7S3Gg00YIQ!t9&Q3@O2S3Hg00Ykf0f2Q2OQ2ug00Z]S3IO2S3JQ1D!s9%[=f0f2O2Q3IO3dg00[i!tK%f1O3O4S3Ki284__ff!{~$8i298__varmap!s8$9i2:5__wit!s5$:!#L[$!tv&Lf0i2;7__arith!sG$;S3Mp-0!}:$y!vh$Q!vp,\HS3NQ1C!~{$3OQ!vp,\fS3P!uX,>Q!va$Q!v\$]JS3Q!sB;nS3R!sB7f3O6S3SQ3<!sD7Q!wU'^RS3T!v0$!|Y$Ug00_5S3V!wU'jO2O4Q!wM%WO7S3XQ2AQ3?O1Q3WO8Q3HQ3K!vY%!vM%!vD%i2<4__x!#CA$<i2=4__p!s4%=!v<&1Yf1Q1gf0!t3$S3YO2S3ZQ1gf1!s8$!{=-<!s+$=f0!#Oq%SO2fSfBO3!w8%O5!s>$!~y$RO2!#Q6&!s|$[O2g00_\S3!#>d$Q!wd;Q!wU,Q!wP9Q!wK9!w$@Q3CQ3VQ3U!vc+]Q3SO7!vc,]!vc=!v[%!vS%S3^!vV+!u|&0O2S3_f!#JP%!{8$2S3`!vV5S3a!vY$fT!v3$fTfC!vY+4!{6&2]!vG$`DfQfTQ!vK$Q1aO2S3bQ3L!t/%!s7$!{f'b!wh-000S3c!sK'!|$$dg00aXS3eg00b4S3f!sw%!#JD$!#I]$>2Ha!uS$>S3gQ3dQ3e!si'!t'/!sF$h!ta%fVO2S3i!t`+fW!t_,!sF$XO2S3j!ti3k!t+&!tT$fY!tS,!tM'l!tM1!sq$!zN$m!tW3ng00bXS3ofZQ1dO2S3p!tY&ZO2S3q!si'!sA$r!s4'cf\!s9$!tg3s!w0'lO2S3t!w0-l!uO,m!s\3u!uE/Q1l!uF5v!uF1!u<4w!tF'!|2$x!tF-j!tF+3[!tF3y!tF1j!tF5z!tF0!sh0!sF${Q3of`!v<&|!vW&`O2S3}Q!vL/b!vL8~Q3^Q!{2%Zf\Q1rO2S40f\fJ!{5'i2?8__sat121!s8$?i2@!s8'2!s8$@i2A!s8'!s\%Ai2B!s8'!#AT$Bi2C!s8'5!s8$Ci2D!s8'6!s8$Di2E!s8'7!s8$Ei2F!s8'!}~%Fi2G!s8'!~2%Gi2H!s8&30!s8$HQ3bQ3cQ3gQ3hQ3iQ3kQ3lQ3nQ3pQ3sQ3tQ3uQ3vQ3wQ3xQ3yQ3zQ3{Q3|Q3~!#4vp]Q3W!#4I-!sM=!#5H?UQ!#=d+G!#`3$41!#9='O7!#5GB!#5;%3_Q3YO2!s1$`Q1Zf1Q!sm$!#8g/f0f_fNO!xI%;!xa%!xU%!xI%!x=%!x1%!w}%!wq%!we%!wY%!wMI!|>$41O2S42!|>,41!#4/0!sH&3!zy244!|I041!|I445!|I0!sh,S46!|L&47!x{=o!|A&!|a&bO2S48!|a0d!|a6p-0!#9K&!s%-2wQ38g00cIS49g00d5S4:!#>l$d^S4;!s1%eGS4<!xR'2!s%~!s%oq!#W`8!s$;S4=!sKE!s$AS4>O1S4?O1S4@O2S4AQ!v`'f0S4B!s1&Y!s-%g:S4C!vs'!#h=%3Q!s9&[O2O4S4DO2g00g[S4E!wt$4O2S4FO3O3Q!wm$!t-%Q!wc,?!v':?!s%~!s%K`!v`E!s$cS4G!s,%HO1S4I!vs$!vA&!v_%6O2S4J!s4&1}O2S4K!vm>2!s%~!s%~!s%'!ux$!s$~!s$H!wH23O2S4LQ!{+@!u?5?!sy/S4M!s~/L!t%'1O2S4N!s~%!sA%A!sJ-K!#Zj-g00hDS4OO2!#<B&O3!#Nz,i0S4P!s_$!s+-!#O4$5O2S4Qf5Q!#S5%O4f2!s2-1!sS0!}f$Rf3!sG,O4!#=HCP!#K@[E!#K@&4S!#=p+!#Px:iN!s?7O5S4T!sc,!tCDg00j2S4U!s7$EQ19O3S4V!#>>&8O8S4W!tZB!s=<G!s_D!v2F!#RO$5!#R9+4X!uUMD!sf'!$'@%2S4Y!uR-!tn`4YQ3VQ!vX,1!#c;$3S4Z!t1&!t,D!#C;erO2S4[!v:+\O7S4]!tGZ4XQ!#WF97O6!uEF!wTL@!x<+!vA[!t9L?!xg+^!vC+_!u];8O6S4`!td/!#Z/@jUS4a!wY&4YO3S4bQ3DQ!|N0!s$,!#Gp@i2I4__x!#a2$Ii2J4__x3!s4$Ji2K4__x4!s4$Ki2L4__x5!s4$L!#Vq$i2M4__p!sd%M!#DZ83dQ46!#F#&c!#TF+6O2S4d!$+G%4!#EL0Q1gf3Q3[O!$'c,3O2Q1Zf3!z;$!s?/8O2S4ef9!#H5&!s7%fQ1YQ4ff<!s=%2Df7f8O2Q!#HG2!s+D!#Xr&I!s+$J!s+$K!s+$L!#Y2$!s+$M!#Q%$d!$0I%gfa!#Y?$afcfd!#V,%aO2S4gf^f6f:f>fLfPfTfVO>!#K`di2N!#PA&!#R3$Ni2O!s8'!#Lh$OO5!#lf$g00k8S4hg00lDS4ifQfTO3Q33O3!w{,!#P@2!#:<-2O2S4jf1!s5&3O2S4kO4S4l!#:B+!{#Am0S4mQ1CQ4bQ4^O3g00mSS4nQ!s<&^Q4bO3!}b'!#^9DI!zn%!z5-!$4i$eQ2Df0f!}>$of!yK$ef2Q4o!#j2%!xI2f0fW!wq&VO2S4pfS!#V4&!sx0R!sK&UO2S4qO2S4rfV!t'%VQ4rO2O3!#P90!#\f&!{c,YO2S4s!#]-/Z!#N92!#]$/[!#Ou2!#\}5[O2S4t!#YG0Q3o!#\G%!tH&\O2S4u!#O^/^!#O^5Q42Q44Q45Q!#Pb@!#PB$S4v!t,&dO2!t&0f!#ZE64w!#318!#Ph&Q49!#Ci>4M!#CU$x!#6`$y!sL'!#M@%n!s`$!#<j%Q4DO3O2Q!#LmS4H!#Eg0S4z!t=%{!#Eo/!$5Q/6O1S4|O1S4}O1S4~O1S50O2S51!tN8!sp'51!#Ea&!sS$2!#NgW!#L1$!s$42!t2-KO3S5!#K|S!w,$!s};!u-%4~O2S54Q4J!u15!wd'54Q!uP@2!s%~!s%~!s%'!y4$!s$~!s$H!w\2|O2S55!z9+!wV25!#LJ1!s$%Q!#LK$!}<751!s515!zt'5O2S56O3Q56!xO-5!tA+NQ51!t+0!#MQ&!#MS+Q!#MN:6O2S57f4!#MN/4Q!#MI$k!#M,D!#Je[!#LzCQ!#L_OQ!#D7'!#IxG!#LIZ!#Kl,4_!t8G4_!#KT`^!uR$Z!#G~~!v]%!#MW&S58!#M7DDQ!#Kc'!tc\4XQ!#Hc0!#Mdu!y',!#LUmiO2S59!#LX~!#LX-4!#Mk+!#LM99O6S5:!#mLE!xtFm!vZ&!#Ln$4YQ4^O3O3S5;!tS+!sl?5;!#M?07S5<!#MD0!#MJF!#EJ-!#M2$!#M&$i2P4__x6!s4$P!#M8$!#M0>1CQ4c!#CN-f5!#D02LQ4e!#LD%6!#M92Z!sX&S5=Q1gf6!#MF'4dQ1Zf6!#M?3;O2!#L}$!s7'7O2S5>Q1Zf7f9!sR%!s{$<O2S5?Q1YQ5?f@!sX-Q1ef:Q2Df;f<O2O2S5!sD$ZQ5@Q43!#mR3!s+U!#N'BP!#N14f!#N1'c!#N1$cfeff!#G9%cO2S5Af`fdf6f9f:f?f@fNfRfSfVfXO!#Ms$!#N9_!s+$N!s+$O!vF0WQ2DfSQ4p!vG%B!vG&B!vG&g00n[S5CfXfS!$,E~!$,E4!#vu'!#WH$5D!$,U05E!$,UY5F!$,U0!$Yy%0O2S5Gf1O2Q!$,P75H!$,P'kO2fTfF!$,P'3!vo,2!vG$O2S5I!vg&IQ!$HZ$Q5CQ1efYQ2DfUQ3j!w5%JfTQ5FQ!t''U!t'%UfG!t'9Q5JfTO2S5K!t+&KQ32!t+$!$:g$UQ1k!$26vS!#8tD!$5~'kO2S5L!wm+MO7S5N!wm+5M!wmI!$5q4!s~$OO2S5P!$5q%k!#|00!wo%!$5q%!xD&VO2fVfH!$5v04q!$5o&!sz$QO2g010@S5RfUQ2Cf[fVO2O1S5S!$V#%!wD%BQ5SO1S5T!wB&T!#4h&5RfV!$WI%\Q2DfXQ4tO2O2fW!sm%U!sm3UO1S5V!sm&V!sm&g011US5Wg0126S5Xg013DS5YQ1{fag014PS5Zf`g015ZS5[!xO$wQ1Cf_!s-&^!s-&]!s-&\!s-&X!s-%Q2BfWQ2Cf]fXO2S5\O1O1!sI&[!s-&Z!s-&Y!sY1Q1ef]Q2DfY!#4^%\!z|%]O2S5^!su%_!su%y!y:$!#I#4O3g0167S5`!s0$7DS5ag018MS5bO4S5cO3S5dg019WS5eg01:eS5f!#Qn/!s%V50O1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|Q1xQ21Q!u//!s@%}O1S5~O1S60O1S61O4S62Q2wQ5XQ5eQ5|Q22Q26g01<3S63Q5|g01=AS64Q29O1S65O2S66O4S67!s],!sO'>OS68g01?]S69g01@kg01B9Q4iQ64g01CGS6:!#6G$1S6;Q61O3S6<Q6;O2S6=Q5fQ!tp$6>O2Q1H!xK$6!$kd$?Q!$co%6@!uG$}O!uU'!u@%AO1S6BO4S6!zM$!zu$CeS6DQ2{g01E3S6E!t-$!us$FQ!sR%G!u:&6DQ3Ig01Ee!s{'!sv$HO1S6IQ64Q1[O!vJ$J!vJ-fQ!w9$6KQ2<Q26!s`'!s[$LO1S6MO4S6N!t]+FWS6Og01GeS6PQ6MQ1[!#9N'3S6QQ6PQ6KQ1vQ1xO3S6RO2S6S!w+-!sX%!us1!t7$TO1S6UO4S6V!uG'O!st$3Q5|Q68Q69Q6=Q63g01I1!wU$UQ6FO3Q6>O2S6W!w5-XQ6!$nB,27!#S2$S6YO3S6ZQ!td%[!td-!sW%!td1!t_$\O1S6]O4S6^!w,/Q6EQ63Q6FQ64Q2EO1O2S6_Q!sP%`!t#-!v%$26!u<'4Q2=!sS%aO4S6bQ2yQ5X!vZ%cO3S6dO3S6eO3S6fO3S6gO3S6hO3S6iO3S6jO3S6kO3S6lO3S6mg01J?S6nQ1{faQ1ef^Q1xO2Q21fXfXfDg01KOS6o!#4h$1!#dS%fYf0O3i2Q1zpB012Q!#:~B!#:MA4n!#?1+!#:,@S6p!tT,0f0!#eh&S6qf0fYO!#i?$;Q1cfX!#9M%2DQ2Eg01KmS6r!$n$$6sO2S6tO2S6uO2g01LMS6vfXQ6ug01M0S6w!#Fn+XO2S6xQ1Z!sF$O2S6y!#F[$!s;'!t5-Q2:O2S6zO2S6{O2S6|!t,$M[S6}Q6xQ6y!s+$|g01NDS6~!s4$xQ2Op-0Q6xO2O3g01NjS7!#In'Z!u`$!ut$!#I5$CQ1Cg01OOS71Q1Zf1f0O2O1i2R1y!sM$R!sS%S72fXf!$Yy%fXO2Q6uQ6{g01OmS7!#k},!s%,\!t:0!s19\!sS&!s}$g01PSS74!td+Q6S75Q1\!td&4O2i2S1m!sc$S!s+$3S76Q1H!vQ$O!s^$HO2S77Q6tQ6zQ!tg82D!tgE!sJ$!tg+Q!tb'Q75Q2D!t],!tX18!wz$E!$]=&EO2S79Q6sQ2:g01QZS7:g01R?S7;!t\,6rQ6r!tT:7;!sr&6rf0O1!t>&0S7<Q21Q2:!t8':O2O<OBOBO<O6Q!#DLn5EQ5MO7S7=!#SAC!#VlH!#~s-7O1!#pq'!$AgK5GQ5OO2S7>Q!$Aj,!#Cz%G!s{$S7!$~A%!#Dp-f0fYfKO2S7!#Mv$;O4O3O6O8Q2SQ39Q1=O1S7AQ7AQ!$]7%;Q7AO1S7Bg01R^S7CQ1{f!$_?$eg01SdS7DQ5ZfaQ!#C8-`Q!#C@@!#B],XQ2Cf^fYO2S7E!#C8,!#Cc&!#C@1!sY'!#6W$2DfZ!#C8%]O2S7FO2O2!sr%G!#C5BQ5`O3Q5aQ5bO4S7HQ5|O2S7I!$xD$1Q21O4g01TnQ7Af0O2S7JO!$vB%g01UPS7Kf0O1Q7DQ7HQ61O2O3O2i2T2bs!ws$TO2eQ!#F]%Q5cQ62O4eQ5WQ5XQ5dQ67Q6lQ!#8v/22!$zp'^!$bm$7LQ7LfCQ6o!}/$L!xn$!#uY%f_!sJ$!#7X$!#9%b!#Zp'!#LS$!tK%MO3S7NQ4nQ7N!#9BG!tm00!sl&OQ7O!#9K&f0f_!#9H,!uH$!#8:,6r!#qs$7PO2S7QO2S7RO2Q6vQ7LQ7RQ!#9;,Q7LO2S7SQ1Z!sC%O2S7T!#9=$!s<+!#9>/EO2S7UO2S7VO2S7WO2Q6}Q7SQ7T!s+$WQ6~!s/$S!#94%7SO2O3Q!#9/<72!tI$L!#5w&LO2Q7RQ7VQ!#8[^!#7s'77Q7QQ7U!#7h_!#77'79Q7P!s/$:Q!#6zK<Q26!sc%O<S7XOBOBS7Y!#6`]!zBN1fO2O3S7Z!#623`O1O3S7!$4f'7\!#f4f!#Yp'7]!#dQe!|@-!sS?7N!#d81!#c}DQ!zI&ef0Q!%84'S7^!#ak%1O2S7_!#^A/2!}@&`!#T@$7`!#a[8!$Sk&OfPO3S7a!#8q4!#8i-7BQ!#8\/Q7IQ22!#69$6O4Q!#6,+Q!#6$06!#6$$!#5z87!#5z0CQ6k!#5S%5\!z1$!tS:c!$r$+`Q2D!#;T+HO2S7!v?$cO2Q6@!to$!#Jt%!tt&S7d!tw12BfYQ2Cf_fZO2O1O1S7e!u%/!#6m$g01VMS7f!u3%7LQ2;fW!tu$e!#:<&Q5\Q7!%>A$6@O2f!{>%!$&<352!#wx&!$$Z'}O!x6$g!#~l$7h!#wZ3S7i!$242!#w@$f!s632!s65jO4S7j!$EeG!{P@!#n9$^O2S7k!$@]3]!tu%l!|e+m!#qz~Q7k!#qz5!$AYd2;!$]f,S7n!#nUJ!xX&1gf1Q5QO!$]s-f2O2S7oO2S7p!#M'+!s;$qQ1Zf2!tC%2!#kZ:S7rf0Q3mQ7Ef3f5!$}~%!#7y&!$8A8!$87$!#}R&S7s!#>UN!#rM5!xW/!%K^&!#B6$S7t!vY&!|{$3S7uQ!$8a+!s+$7N!sp&!w%&:O2Q4Y!sc%vQ5D!$9&OS7w!w2'!$8&&1ef0Q7cO2S7x!tT$!s;%Q7O!$}s$f1O!w4$y!#kE+!$9>0S7zf0Q7Ef_O!$bN%O:g01WaS7{g01X?S7|g01X]S7}Q4iQ!#\k%fXO3!s2'O2S7~f]O2g01YjS80f]!#UE%CQ!}q47!wd181!}M`59!#~K/S82!}/~DQ!#{&'S83!}2k!#xi-84!}&KS85Q!},-3[O2S86Q!|t%!|j'!#;A:!xh&87f0Q7Ff^f:fM!|i/!#@{T!#P>j!|4%7?!$jwMS88!sZ$!#P-/!#Ox$!uj/S89Q!#Oq&S8:O4O6!#=}D!#=\$?!#<<:!#>27B!#>2>C!#>20GQ6jf=Q1ZQ7D!sF$FO2!s1'BO2!sd3G!sd1JQ6i!#r}r7!$}`$S8;!x?'g01[?!}PU!#`#%C!x6'6!#s2Q!#Ci%0O2S8<f1O2S8=!#`H%1Q1[O3g01[c!{B:=!$vL'mO2!$vI-Q!%K`%C!w+'I!w7,!#hp%2O3O1!w>1J!w>1NQ6h!#R+-_Q!%NM&ZfZfA!#CK$f!#_S$!u#$[!#Qo,6pQ6qf0f[!#bL-ZQ!#Oc%!s0$!#Ob%3!}|$!sA%S8>!#<F%!s;'VO2S8!zX$}Q3qQ8>!s+$?Q6~Q3qQ3q!#O?%3q!#O?CfZfZ!#`v%Z!#O<+Y!#\Jv!~`Eg01\@S8@!wi$[!#;g-S8A!#6q,84!#\-L1Zf0Q1oO2S8B!#@+/!#5w2!#J4$[fI!#;Q'!#J/K!~Z%KO2S8C!%=f'!#J:?MO2S8D!#31<N!z31SQ6g!yp0!%Y|&!#og+2!#J1$1vO2S8EO!%Ym&`Q1xO2S8Ff0O!%;A&QfEQ1efZ!%9f$8Gg01\cS8HfZO1O6!t'+!|%'!tz$I!t70!sA'!ui$J!tC&K!tC'Q8J!tD&L!s4$I!$rG$!#5$3S!u[1VQ6f!u[/!#Lq>!%Ti$!#76<f[!#L64!}l'fZ!s`'fYfYf@!tB&Y!}i,Z!}i6Z!}i/Y!#Zl2!tY'1S8!vM$NO2S8O!~4%YQ8O!~4&4sQ1Z!s7$O2S8P!zN%!s;'!sy/!$/U+8QO2S8!~d$S!~O%4sQ8P!s+$SQ6~Q4sQ4s!~O&4s!~OEYfY!~O&YO2Q8OQ8R!#Zek8NQ8Q!#Zek8M!u~'!#ZjQ!#vK&!sd'!#mD%!vr,T!#j`b4]!#jAr<!#j<T3_!#54%rO2S8U!#540!yd&E!#j;7ZfH!#5<38GQ!~a+!#5HB8D!~1%!#AJGU!#AJ>V!~b1[Q6e!#XV&]!u]$!#4;&!#<Y$DQ7{Q7|Q!#KU0Y!#KU/8VQ1ef0f^O2O2!#W=%S8WQ6!{V$!#5q%8F!u>$W!#Cb$!#5p'!tJ'^!tJ;8Vf0!s|-X!s|8X!s|:_!s|7f0!st$S8YO2S8Z!sw8Z!sw3!$`=3Q1H!$`>$3!$hq%!s{$!#AX-!%:H0H!$`-?7!%?T1!$aI%`!$aI-aO2S8[Q!$aI-!u=$\!tE=fc!tD@5A!tD24vQ4!%=-'k!tK-!s4%!tI%5Q!u^?k!t@AQ!t@3!$a|F!ub$g!v&/hO!%BR0iO2S8]!v#>j!$dMEjO2S8^!wO3ofp!$dM-p!$cF1r!%5&;!$cFS2:O2S8_Q4J!$^C+F!$Y{%!$Ym=8_Q55!$^u18_Q56!sl/7g!#tK%!$YWM4Rf6!%#uA!s+/57!%$L/!sa/!%$7P!#aPEwO2S8`Q3VQ!#a='!#W1Y!$V+H8`!#a:5!t68g01]DS8a!uQU7Z!$[M/!#^~G^!#o9&u!$mk$!$Hv,!$U1x!$J'%!wL%L!$U1+!$XX]4XQ!$UT0!#XC9!$~}[!$|F;:!$~}/!wzW!#bU%!#bw'YO2O3S8b!$W2+!wi,vO2S8c!#ba,!xNOxO2S8d!xQ%7u!#@G,!$W<d!s+$!$W4/i2U4__p!#H`$U!#4|>1gf5!#hT'!#^G%f6O!&$G/2Q1fO2S8ef4!#M<'4!zp$f!$MX$1!$Ou/7O2!$}A$YQ5>f;O2Q5=Q!$}A$>!s}-Q1ef7Q2Df8!#>Z'f!#=a$1ef9Q!&%A/9!$;/$1eQ8f!#=o,!#7W,!s+C!$VuO!s+$U!#Xc$r!$V{'o!%R7%gfk!#<<%\Q1HfkO2S8gfkfofr!$,U%pQ2Dfl!sF&o!t|%!sN%hfqfEfFfYf]f^fbfdO!#_J%!s+$!$WGei2V!$~T&!#Zb$Vi2W!s8'!#c:$Wi2X!s8'!%QO$Xi2Y!s8'!%QO$Yi2Z!s8'!%QO$Zi2[!s8'!zZ%[Q7{Q7~Q5^O2S8iQ80Q5^!#i@'!#n-6l!#90B5<!~'+5<!{uOS8j!{:-!#{#,0!$9G$!wI$S8!#A:%8k!#Wq%!sQ01Q2Df2f!s?$S8!%Y2%8l!#XD5!y`/S8m!#g=$Zf^f6!#g='8:O4S8nO6Q1eQ5]f]O2S8of6O6Q4hQ4ifYf\O3S8pf7!#V?5XO2S8q!#FW%!#U|%!#Uq%q!{f+!#J50[!#J50^Q6d!#J5/!#{eI!#JL7Z!#JL0r!vL$f_O!#JL+!#foF!#|&%!#I<'!#C<&!yU$s!|2$!#|C&8tO3S8uO!#W63!#K2,!uGN8rf1!tyC!t<=_!t<37d!sT7!#~,3_Q!#~,-_!#~,7!#rN3!s+6j!#C?/!s2;!#s+,!#B~f6O2S8v!#B~/S8w!#s4~Q8v!#A/4!#|DM!#{A'Gf3f4!}?+7wQ!#wY$G!#wY-Q8iQ!}T$!}J&!}>&!#c>IX!#oHO]!#T|>^!}m1`Q6cf<Q1g!~h']!#k7+_!~S5`!sd1!$Po'!#k50!&:,,^Q2=O2S8xQ8xf?!{H&8x!xa$!$<L&_!sJ$!$>;x=!#B=$yQ4nQ8y!#B#'!$>8N!u6$zQ8z!$>8:8x!#m5&!s1%!$=r/8xO2S8{Q1Z!sN'S8|!#8W$!s<,VO2S8}!#ar$8{Q8|!s+$}Q6~!s/${!#ar%8{!$=\D!w0$!#_5%8x!#mFg!$:2D!$9]g!we-!sS?8y!$9]W7^Q!$9A4!xI$~!#<g%~!#|~;Q!$97S8!#I4$!#m{Ca!}a?bO4eg01]h!|}%O2O6!s$9g01^IS90!sa+!$\9%2Q6mO3O4S91eQ91g01_V!sr$!t3$bQ7H!&2p$5X!~%$!s/%!$\M&!$]$+!$]`&!$^x+!$_X&!$`H&Q!$a''!$ae+!$bB%Q!$d3'62!#34&!$L26O3O3S92f0O4Q!u@%bQ7HQ92O4S93eQ93g01`jS94!vg$:Q1Efb!&5@&HQ1IO3O2S95Q1KfaO!&702!sP+M!sP+6Q1Kf!$B]$97!sS22[O2S98Q1Kf_!sH%9!sH3_O2S9:Q1Kf^!sH%;!sH3aO2S9<Q1Kf!$95$9=Q3eO2S9>O2S9?O2S9@O2fXQ94Q97Q9@fW!s1$9Q9?fV!s1$;Q9>fU!s1$=Q3efTQ1IO4!s$'!t?,!um$Q!$Qu$b!$Qu/aQ!$Q}@!$QB&7eQ!$R60!$Qk1Q8t!$Q8L9AQ6!&Hu$!wL-!w7$Q7DQ9AQ5|!sD48!sD,6>!sD4:!sD-F!sD4<!sD-I!sD&3eO!&2l'S9BeQ9Beg01aEQ9AfbQ2wg01bSS9C!$Rc$c3S9DO2S9Eg01dAS9FQ1CQ9DQ1HQ6KO4Q2wQ9EQ!s=,MQ5|!s=6OQ6>!s=6SQ6F!s=6WQ6IO4Q2yQ9E!vw/S9GO3S9HeQ9HQ9!xW$48Q1Zfb!$GH$9I!#Ji%YQ8[Q1Zfa!s>&JO2S9K!sA&3}Q1Zf`!$3C$9LO2S9M!sA&!#bx$!{&$NQ1Zf_!$v^$9OO2S9P!sK0!sc$QQ1Zf[!$Q/$9RO2S9S!sK/Q2BfZQ2Cf`f[!#Gx%9TO2S9UQ1ZQ9!$v|$S9VO2S9W!t+0^O2S9XQ1Zf^Q1mO2S9YO2S9Z!sK0]O2S9!u^$]!u^&\O2S9]!sK&4uQ40O2S9^!tb7!#Hf&f\!#Iu%_!y'%!tx,!u}$`!tx$_!tx&!}r$b!}f&cO2S9dO2S9!s5$fO2S9gO2S9hO2S9iO2S9jO2Q94Q48Q9I!$1i[!$1J+!%%XL9k!t=&8=!%%B89l!#VU$c!vX$fcfU!$0:&!%#`~!%#`:DQ!$RI+9mO7S9n!uj+9m!%#UUZf0!y%&oO2S9p!#vX%!s8$q!v,5f!%4S&c!v&1O4Q94Q9KQ9jQ94Q8[Q9J!v;Y!#AA-]!#@#F8<!x#2f0fbfS!#JY&Q!#C9b!vuEQ!#AU$!vN1!tT$R!#L/'!v>%MQ9iQ94Q3}Q9L!&-V-a!|j&`O2S9rO2fafP!y~2!#o05!$P1$~O2S9sQ!$P#5!ug+!$DtD!$DG\!#fg84O6Q!$D20!#~hE!$E}&!#e0O!{6+CQ86Q1Yf3Q7oO2Q1Zf2!&4=3!#[U3=f0!zl$rfaf=fPO5!wv0PQ9h!s/$NQ9O!wv,gf`!%:6$`fO!~leX!vBO!%34'!~JP3Z!~6&!%2e:3}!uB/!ut&SQ9g!s/$QQ9R!%6y-\!%6y$\fN!utd!%5E,!utF!#QK%EO2S9t!v#W5P!v#%2E!v#:!#j5,\!uY1!v3&WQ9f!s/$UQ9V!}y-Q2Bf[Q2Cfaf\!#;_&uQ1rO2Q9uf5!#9'}4\!|u-4\!#;?Jv!#8V-!$0%$!y9$r!v87S9w!v;&[Q9u!uJ2!v8&ZQ9e!s/$XQ9YQ9kQ!#<%&_!$E=$_fM!#<%~!#<%D!$WP/_O!$vk+S9x!va-9x!#<6ZmO2S9y!vh+m!yz;Z!#Dk%!v1/!vc&]Q9d!s/$[Q9\!}&,Zf^Q1oO2f^fL!vc~8AO7S9z!#?9_8BO2S9{Q!#>}:!|o,^!uF1!ux&^Q9cQ94!#El$!#;j-]!zZ$f]fK!sX'Q9vQ!zW$9[!s=/!so&bQ3!zN%`Q9a!}`6Q1efaQ2Df]Q9rO2O2!}o,|!}o&|f4!t:4!{k&|!sF2O4!#Pj/!#Pt1!#Gz%g01daS9}Q5Zfc!#Pv/b!#P~A!#PU&9TQ!#Q70!#P~1Q9_!#PvM~Q5zO2S:0!#Za$:!#D:$!#M2'!ua&}Q9~Q5{O2S:!&@G%:1!sO>}O2S:2!sO&!#<q$!sO9~O2S:!%xR$Q:3Q!&~X,!sO160O2S:4!sO&4!$=H%!sO7AO2S:5!sO&5!%S4-!sO2HO2S:6!sO&6Q!'#O,!sO2LO2S:7!sO&7!ul=6TO2S:8!sO&8!tI>\O2S:!%zx%:9!sO'!#Su-!s$,S::eQ::eg01ekQ9~Q2wQ9C!$Cn$O2S:;Q9F!$C|%5zQ1b!#S%$!s=0{!s=9}Q3[!s=6~Q1kO4S:<!s@360Q2EO4S:=!s@4AQ1rO4S:>!s@4HQ1m!t356L!ta86T!sn&?!s@4\!s@&@Q2yQ:;O1S:A!{D7S:BO2S:CeQ:CQ1IQ3eeQ3eeg01g:Q5Zfd!}%0cQ!}1A!|`+uQ!}B1!}12Q9|!}%LQ:!za$DeQ:DQ94g01hIS:EQ1{ffQ5Zfe!tp0d!txB!tO'2Bf\Q2Cfbf]O2S:F!%/b,!#]N9!sY'Q1efbQ2Df^Q4gO2S:GO2S:!%/i$:I!%/^P:JQ9Fg01iWS:KQ2uQ6P!%H{%1!&|0-!'-M+:LO3S:MQ2{O4S:NO4S:OQ1YQ!v-'!sw$Q!sr+6?Q6@Q6YO3S:P!s[&QO4S:R!s[<R!sM&SO4S:T!sM<Q!sM&UO4S:V!sM<Z!sM&WO4S:X!tx?KQ2<!%GH$:YQ3IO4S:ZO4S:[!#X`$:!~b$!w&$^O2S:_!#XL$!#3,$1efc!$|+$!$/s&cQ:L!&-e%Q!#SZc!#m^D!#ra22O2!$N7+!#T?H!u@+1!u@&!#Rx1dfU!#TNk!#t}N:L!$<c&!&5p,!#U3G!wP%1!wP,!uH4T!#UB,!#8B'!#yy$:J!%8`$:`!xG0Q:`!sv,O2eg01jcS:aQ:JQ:MO2eQ2up-0g01knS:b!yv&:NO3g01lKS:c!z<'g01mUS:d!sI-S:eO4Q!ss&eO2n!'/Y&20101eQ:OeQ94Q:RQ:_!#yM%:FQ!$0[0Q1efdQ8YO2S:!$7,&!u1'!$7a%!#rQ&012QS:gQ1!$G\?8_Q4NO3!#WR-!sM;L!$GF52!s:+9s!%{1'!$GF3S:h!$'&2j!%%@33!s65k!#C6%!z9C!%$JZ!$F6H!%$J7!{kE!~WE!#yN[!$@K'!#yNAb!|f1!&I&$:i!$@uP!yW,1gf2!$@73!$7k%ZQ8e!$==%ZQ!&>G&!zv14Q2Df5!$?P&:j!z}2j!z}1!#[h/!#[t<JS:kf0Q8sQ2Cfcf^O2S:lfdf8f:fTfUO!$<$$;!$6R7]!$6R/:mfbO2Q80fbf]Q85Q87f0Q8\fcf?fR!$9L+8Q89f0f^fP!#3e&S:nO4O6!#3j56?O2S:o!u`2o!u`/e!~p'P!#3e'Q!#3`+QO3Q!#3[+Q!#3V+QO3S:p!#3V+p!#3V5R!#3V$TQ:^!#:k/d!$C`0d!$C`$43O2S:qp!#lZf!#:qM!$ID,!#R8O8=!#:r-!uG%!#U29f!zX%fefWO3S:r!w|%!u_\!#lO,!#;0H8dO3S:s!}C0S:t!ueP9p!#;7'1xO2S:u!ww&v!#Ww=e!uk,w!#;P=6KO2S:x!y+0Q:x!y,/y!zg,6R!zg7S!zg;SO3S:z!zg,z!zg6T!zg%VQ:]!$o>%!$bS$!$gT$!um$`!$r%,!#;$-Q!#g2$!sK%_!sK2!#ZL-`!#ZL$`!#dPe!#Z,,!xoI5D!#@qQ!xi1{!xi,!uU0!#ZlB`!uf1O4!vB&[O2Q8Hf_!$v7$!x}5MO2S:{!$uV%!x}'{!wG4!y#+Q!y#7U!y#;UO3S:|!y#,|!y#6V!y#%XQ:\!#A@&GQ!#A@6!$GT9^!#8$0}Q1ef0fc!uF$!#9v&~!#7<1~!#Au4!tJ'H!tJ>:}!$jz-;0!s|1;0!s|=IQ!#B|-!#AY4!s+5k!$a;-!s20!$E]Y!$D}[!$a$I!$D}5!#?eS!#=v+!#N8$2Df_Q8\O2O2f^O2S;1fdf8f9!#>,2:mQ:HO2Q80Q:Hf]Q8jQ8m!#=h$_fcf;!#=h'!#=T&eQ:GfbO2f;!$P0'^faO3f<!|59XO2S;2!x^22!#=r66Z!|07W!|0;WO3S;3!|0+;3!|06X!|0%[!#e$%!tm-fdQ2<O2S;4O2Q:q!#Bf'!#R^$2S;5Q!';[%1n2S;6!tO%1KQ;4!$=3&3IO3S;7!#R;Z!yJ:7]Q9m!%?&E!#RnT!ue$8O3S;!%@<';:Q:t!$z3K8<Q9oO!$W23!s~$;O2S;<Q:v!#Pp3efW!#S:'94Q;5Q;7!vM5!}B%!vR,!uU?;8Q3VQ8d!#IU'!u29Q;5f!',L$;g01o2!x1%;4Q26!#CEf;:!#BhR;<!#:&4Q!#BG~!#BG5;9Q9tO3S;=!#<Y]!#BD%Q;;Q2E!#<U;Q!#B,&Q6wg020GS;>!%'F'26!~l&!%'N&EO2S;?Q70!#dk%;>Q6rQ1gg020a!%'}38T!%_|,!yda!$m~$!#},'!yd=?!yd'O4Q1!'d7,e!{i&@Q!'d'/Q;@Q7PO!$9&$Ef1g02!#;f+eff!s\&A!'Q$$f1O2S;BO2S;CQ1ZQ;B!si$A!si$S;DO2S;E!}2%!sG2!%+6&S;FQ6}Q;CQ;E!sJ3!%0W-EO1S;GO2S;HO2Q71Q;CO1!$P&@;BQ;B!$P&%;BO2Q;DQ;H!%2y9eQ!%2yDe!sS&!%vT41e!%vT8Q;A!uc$!tR%AO2Q7PQ;GQ7X!%1b$f0O4Q;F!s~'!y#2!%UB-!#yRP!#46?!%Ps$!&O5';I!#>,F;=!#Xw5!tL9!swI:s!#Wa,!#>qF!wp'!zI'0!zI&J!'GD$Zf1!yM$J!yq+!sQ&;;!&hG$Zf2Q:uO!$h:7f0!{6&3O2fh!%%A$212;i2\3Hx!|O%\O2i2]2Hx!t]$]!y'%O8!#yk2Q!#Mv$!tj%KO2Q:!&%Y%!#=2&Q!#=,-KO!|p$jQ1nQ1!s\%!#Cb$IO!#?L&!#?+,YO4!#?Q4Z!#?Q:ZO3S;L!#?Q+L!#?Q5[e!#|61g022J!ss+!#uW$!sv$O2S;MQ:NQ2wQ;MQ:Q!s/'S!s/'U!s/'W!s/'ZQ2yQ;M!#o50S;NO4S;OeQ;Og023Yp,2fxQ1{g024kS;PQ1|!s%Z6\O1S;QO1!s$ES;RQ2wQ2uQ2{!s/&3I!s/-yQ2u!u-'S;!uZ$1;Q9D!wv$6AS;TQ6!#rV&!s>%Q;TQ66!s95B!s95M!s95U!s95]!s95a!#s$%!s9%!#s,2S;UQ9GQ:BQ;Nff!sb$Cf!$RH&!#u4:!#tQ,]Q:lO!#t{+!$%S9!sP%;!vd$!#t]>S;VQ5`!#t^$Q2LQ2NfgQ2Vg027LQ64Q2WO1S;!yB$9DQ5f!#<P%!s4+!%EW&!s9&6K!sB,20!sP/21!s403!s404!s405!su,a!s=,4|!s=,!s/+6!s/'3Q6XQ65!#j\$9DQ6<!s`,5h!t,/5i!s40j!s40k!t2,!uj+|!sF-n!sF'g028[Q7?!tH$IQ6;O2!tJ,_!sX-q!t-0r!t-,]!s=-t!sK0u!s40v!s40w!s40x!s40yO!xY$!z3$3!s$aS;XQ2wg029iS;Yg02;5Q!&A#'63Q6MQ64!#W6'!'Jr$2yQ;YO1O3S;ZQ;QQ!$%~2zQ1GQ4>O1S;!$&E6{Q!s=8}Q41!s=+!$&b'!$&Q'!$&@8GQ4=O1S;\!$&H7!t6-!$&7':@!sO31}Q4@!sf5!{X&!sB9~!s=820!s=9!sk923!s=94!s=95!s=96!s=84|!s=9!ua94!uE95!uE95g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=%!$2C8!s$c!t<$KQ:M!s/'P!s/&6R!s/'Q!s/'Z!sJ'YQ2yQ:K!#38$]!ss1!#@^$:KO2S;^Q!$+v$!sc%6R!uS%!s=0Q!s=&yQ;^!#5S$Q;!#6^$C!s%'DQ1CO2S;_Q7;O2S;`Q9DO2S;aQ9FQ!s4$!s/$_Q7!vT$!sV$!&KR$O4!#Z2$6a!tH&!sYAXQ6@O4!#;`'4Q6]!s^HMQ1[!s^1U!s^HKQ2<!tq+M!sYH?!tq4B!s^G5|Q22!t9+6!sYJ1xO4Q2!t4$1!wj&a!#:?39S;bQ92Q2OQ9Cg02<AS;cQ39!$qQ$2S;d!t'$!s9+Q!sU$O4S;eO2Q1DQ;dg02=PQ1{Q;PQ;RQ3IQ;SQ;Ug02>WQ2L!#BR$g02?iQ1CQ;VO2Q;NO5Q!$r^&8Q;eO3dQ3JQ2OQ1:Q2NO2f4f3!+5;%L!'|`-g02@IS;fQ5Zfg!$9V/!#CXB!#B~,^Q2Cfdf_!$GH$Q!#Cx0!#C^1!sV'!#io&f`Q5AO2O2!se,!$9JJ;gg02ATQ;bO1S;h!+92$YQ2t!#Lh%!+'d$2B^g02ClQ9Gg02E:O2Q;h!#@s${O3S;i!$oO%!'{G$i!+&70^1rpB112^!vI%FCS;jQ1{fhQ;gQ;bO4!+$@1gQ2NfhQ!+4v47DQ!t}$GM!t}&kO2O1g02HUS;lQ;gfhg02Ib!sD&m!+$G'!#Pk$i2_1!&P'$_O2!+%h/!x%%h!x%0g!x1B!wQ-_Q2Cfef`!x%0!$?99!sV'!#Zn%D!$bw'd!#Z_%`!x0TnQ!w~0!wS2j!+#t3^!ui$!wI$iQ;n!wI7hQ2Nfi!wI:nQ!w?%Q;lQ;nfiQ!w04!w'%!+,k=iQ2Mfj!t-32~Q2Yfj!%$0$fh!+,l3c!#uJ+O!+,l?fQ2Dfb!vw&!$In%S;oO!+,f8e!+,f>d!tB-!+,f;g!&=J$;pQ!+,f';ofaO2S;q!tL$!+,f8`Q;!'d$&!sE/n!$~`5!+,f$;pO!+,f8g!+,f>k!+,fNf0!{z0j!{z0i!s-&h!|2:b!{J,aQ2Cfgfb!{z0!#5]9!sV'!u@&Dfc!x%&f!{z&b!{zTr!{z@l!{z?kQ;r!{z7jQ2Nfk!{z:r!{z/rfk!{z5!vr,k!vr0j!vzB!vB-bQ2Cfhfc!vr0!#4N9!sV'!|X&D!'M#'g!vr&c!vrTsQ;hf1!vr51E!+Jz$Q1Efm!vx?lQ;s!vx7kQ2Nfl!vx11!vx's!vx/sfl!vx3!#3l=mQ2Mfn!#3l8n!|H&l!#3l3g!#3lJjQ2DffQ8!+Et$;t!#3e9i!#3e>h!#3eFk!#3e%u!#3e,tfeO2S;vO!#3e<dQ;v!#^v$w!#3h6e!#3h7u!#3h9k!#3h>o!#3hQ!{n%m!{n0l!s-&k!{~:e!{>,dQ2Cfjfe!{n0!#4B9Q;w!{ILQ;hf3!{F86!{F'p!{F?oQ5Zfn!uL0m!uTBf!uL,eQ2Cfkff!uL0!~t:!sV'!w`&DfgQ8^!~5$f!~5Tx!}I7nQ2Nfo!|I14!}I'x!}I/xfo!}I4!v_57!v_'q!v_?pQ5Zfo!v_0n!vgB!v/-fQ2Cflfg!v_0!#6]9!sV'!~a&DfhQ8g!v_$g!v_Ty!v_7oQ2Nfp!v_1!%:b&;y!v_/yfp!v_1!#5$=qQ2Mfr!#5$8r!}`&p!#5$3k!#5$JnQ2Dfj!#8w%m!}m%S;z!#5/9m!#5/>l!#5/Fo!#5/%{!#5/,zfiO2S;|!#5/=hQ;|!#An:i!#5+7{!#5+9o!#5+>s!#{q$}!#5/M!{\29!{\$!sh2!{V-sQ5Zfr!{V0q!s-&p!s-&o!{n2j!z~,iQ2Cfofj!{V0!|6:!sV'!uk&Dfk!xT&n!u:%!sl,!{]L~!{]7rQ2Nfs!z_1!%A/&;~!{]/~fs!{]2!v5+tQ5Zfs!v50r!v=B!u]-jQ2Cfpfk!v50!#3M9!sV%8h!uqQ<0!uq7sQ2Nft!uq19!uq&<0!uq-<0ft!uq/!~N>uQ2Mfv!~N9v!{&&t!~N4o!~NKrQ2Dfn!xx&!#Kp$2S<1!~N:q!~N?p!~NGs!~N%<2!~N,<1fmO2S<3!~N>lQ<3O1O1S<4!~Q7m!~Q7<2!~Q:s!~Q?w!#@WR!zn$vQ5Zfu!zn0t!s-&s!z~:m!z>,lQ2Cfrfm!zn0!~]:Q<4!#@\M!zb5vQ2Nfw!yf1!%Jz&5Zfv!u:0u!uBBn!u:,mQ2Cfsfn!u:0!}b:!sV'!wS&Dfo!z?&r!#49%n!#49R<5!|l/5fw!|l1!ux0wQ2Nfx!sB$S<6!s=+=Q2XQ2Yfx!y<&v!|c4q!|c8S<7!$4_+!t7$!s{0!vx+w!vx0v!w$B!vH-nQ2Cftfo!vx0!#5d9!sV'!~t&Dfp!vx&s!vx&o!vxT8Q;W!vx+8fxQ;Z!vx;xQ2Nfy!yr1>!vu&y!vu&w!vu4r!vu8!}7%ef0O1Q<7Q2PQ!$M~%:Q2N!s+$!tI0zf0f{!tH1@!tH&{!tH&y!tH4t!tH:0127f1Q2Mf0O6!t72yQ2Mfz!t81?!t8&z!t8&x!t84s!#76830Q31!uL'X!uL5|Q2Mf}!zi&9!s=+Bf0Q2Yf}!t=&{!t=4v!t=1S<:!uR4~!uR6{Q2Mf|!uR1A!#9b%|!t;&z!t;4u!uR8g02Jk!#:s:}Q2Mf~!t71!#:s&~!t7&|!t74w!#:sJzQ2Dfv!{`&yO2O2S<;O2S<<O1S<=!#:y7y!#:y%S<>!#:|7x!tK,S<?!#;#<{!#;#%@!#;#,<fuO2S<A!tX%B!#;&9tQ<A!#FR$S<C!#;&4u!#;&7@O1S<D!#;,7{!#;,%S<E!#;06p+01@!#;3LfBQ9!#9B&!zI/Q2~Q!yu+!tT,1EfBQ2[O2!v},Dfu!wY&!,&F%S<FO1O3S<G!s^3_!s^+x!w]+HO3S<I!sP3a!sP&n!y40!s|$J!sR3e!s|'!y:&!wn$K!wn-FftO2S<L!tm$!sj$M!sj3j!sj%2BfsQ<!,<9$<NO1S<OO3S<P!sU3m!sU$ft!st%Q!sE3p!st%<KO1S<RO3S<S!sI3r!v%+z!x>+TO3S<U!xA01EfD!#Sg&~!xD5S<VO2S<WO2S<XO2S<YO2S<ZO2S<[O2S<\O2S<]O2f0Q94Q<GQ<]g02KES<^!tY+1PQ2teS<_O2S<!|E$!#:w$|!#:w/{!s-&z!s-&y!s-&x!#;/0!v`%2Cfyft!#:w/w!s-&!#;g1Q<N!#:RMag02KcS<bQ;XQ<!%^K$1!xj&!$[N$ufxO3fyO2S<cO1S<df>Q<_O!&Sk$:Q<dO2O6!vz&<`Q<dO3!#7N%!sl/vfyO3S<efzO2S<fO1!sG$DQ1:!#g>$!}<%Dfw!{_&!sM$g!{b%hO1S<i!#79&!$ay%<;Q1C!xA'!sf$0f{O2S<jO1Q!sT+!$bO&<<!sT/!#;q$!sJ,!u@&=O2Q1eQ<;!tL%kfSO6Q<efTO6Q1EfC!}\$f0O6i2`1!&57$`!xs$IQ<\Q!xn/T!xn%lO2S<m!xn&<aQ!w+&l!w+&<Hf>Q<l!vi,H!vi/mQ<H!vi+<>!vN5z!#K%'!v7&!sl&>!{B%C!~{$f0O6!tx-JQ<[!tx0X!tx%nO2S<o!tx4n!x~+g02LmS<pQ7?!#9W$!$h1'!|w%qf>Q<n!uA,q!uA/oQ<q!y+/!sm+x!$hx,<rO2S<s!y05nf!&zm,S<t!uh,g02N;S<u!xJ$!xu%KQ<sQ<?!&[H&:!~9%Q1KO2S<v!x|'r!x|'Cf0Q<tO!&#Qt!v=,3S<wQ4nQ!&i\$!$ox%!$W=A!t]$!&#a2!sy+Q1nf0!#7j,!&#o+y!&#o'<sg02NX!ua&!$cNox!$cNb!v?'4=O1S<xO2Q3VQ<wO!%'^F<w!%Y0+;\!+e$T8<Q!%R2$YQ1gQ<xQ1ef1!zD/!%RO$Q<y!t,%!$c~2yfg!$c~&O2O6O8!|y&a!|y4MQ<Z!|y0!,1s$d!,N6+2d!,N6$<z!};%{O2S<|!};4{!#7;/!#C;%!$rY7t!$rY-Q<c!&9'+29!}]%}f>Q<{!}],}!}]/|Q<}!#7c1!#7=%!t<8u!$so/<~Q<f!t?3!#4c3Q!#F,$9O2S=0!#?6,hfvO2S=!#3U&=2!#8<B!so&!th9v!th0=3Q<j!th4!t1+!#8q8!t12=3!$u@,!si=A!si88Y!sZ8!#4f1!w4-<A!t8/Q<BQ<v!sR$!$^B@!#4MD7tQ7MO3Q4nQ7v!#42G!s+$!$\J'!#4;%Q7x!th%7y!#4'&!s+$If0Q=1f|!|0+8Q7{Q<~Q<<!$t;$<<fu!$t;'<gfwf{fS!%2}3vfh!sh+4O6Q!#<x6e!|~4PQ<Y!|~6i!|~-i!|~%=4!|~$=5O2S=6!|~3=5!#=5&Of>Q=5!|;,O!|;-=6Q<O!#=5+C!{P22BfuQ=!$YD&!#=71C!#=7'j!u<4QQ<X!u<6l!u<-l!u<&7!u<%8O2S=9!u<48!#3<'ftO1f>Q=8!u@+!#H6%!uD-9!#HJ'!~]+fu!}v3fv!uB4!#N+%!uF'm!uF4SQ<W!uF6o!uF-o!uF&:!uF%;O2S=<!uF4;!w\'Rf>Q=;!w\,R!u>/<Q<R!w\,D!w\2=0!wS5D!u3+p!u34UQ<V!u36E!u3-E!u3&=!u3%>O2S=?!u34>!u3'Tf>Q=>!u3,T!u3/?Q<T!u3,E!u32!#4<$=!#Cx6E!u:+r!u:/f:!%`N4O4i2a3Hms!sI$!&:#$4!s2/i2b4__rc!s4$!,Ap$ai2c4Hinv!s4$c!$l9$n211100001012!s/$0!#`j$4i2d3Hfr!s3$d!sSEe2H!$>g$e!sRC!s+$6!sL'0!sL-!,RW$i2f1e!u-$fi2g4Hsok!s4$gi2h3Hfb!s3$hi2i3Hv!s3%ii2j5Hpin!v,%ji2k4Hsc!$iG$ki2l3Hs!v$%li2m3Rb'!s3$mi2n2R!si%ni2o3Bi!%&[$oi2p3Bi!sL%pi2q2Bi!s2$qi2r3Hh!s?%ri2s2E!,;1$si2t3Sll!s3$ti2u2P!tL%ui2v2P!x8%vQ2X!xE+4Q2N!s3/!#ov;U!#I,$OjO1fV!#\02!sA$Q?O1Q2YfV!yv&T!#\73O!#\7A!,K]$P!#T$'RQ2DfN!#O&%Q!s[$2S=@!#Z/0!s[%T!s[+Q!#p:5!sJ%!,h_$Q1nfP!#pA:!sO$<zO!#WW,S!#?G%A!#?G+=@fMO2S=B!}?%!sg4=4O!#WT&LQ=BO!#{w3!sL%7!sL$fM!sB7:!sh%=A!sC7=!uc+S!#pa/!$In+Q!,MG$==!s/'7!s/':!s/&<zQ!,NO-2x!#45,x!,K4%!sF%P!s/'X!s/'T!ss'4Q!,NA8Q2{O!,mU&!#r=$W!#r=Nei2w4Hc!,\b%wi2x4Hc!,\d%xi2y2WN!s2$yi2z3C7!sM%zi2{3Cb!'sP${i2|3Cn!$sD$|i2}3TAB!s3$}i2~4C10!~^%~i304C12!~r$30i313DnF!s3$1i323DfS!s3$2i333H!t'%33i343H!t'%34i353Hhv!s3$5i363Hlb!s3$6i372H!s2%7i382Hh!s2$8i393HSa!s3$9i3:3HS!u9$3:i3;2H!t@%;i3<4HFR!sM%<i3=3HFR!s3$=i3>3H!u&&>i3?3H2!v;$3?i3@3H18!s3$@i3A3H26!s3$Ai3B2H!t5%Bi3C5codes!s5$Ci3D2!u&&Di3E4byte!s4$Ei3F2!u^&Fi3G4hav!s@%Gi3H4bit!sh%Hi3I4hold!s4$Ii3J1!u;%Ji3K2!u+&!&kf$_i3L1M!s7$Lo").
Qed.

(** the decode needs a byte and have = 0: up to in()'s entry (a0 = in_desc off 120(sp), a1 = &next, ra = cl_R,
    s0 = bits) *)
Lemma cl_dec_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP hold bits lb : Z) (codes : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 21 = zw 0 ->
  getr R 23 = zw AddrP.f_ib_in -> cell DPImg.psegs M (FR + 120) 8 CP ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < CP < 2 ^ 63 ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 1 <= lb <= 7 ->
  cell DPImg.psegs M (S + 136) 4 lb -> cell DPImg.psegs M (S + 120) 8 (S + 1384) ->
  cells DPImg.psegs M (S + 1384) 4 4 1444 codes ->
  bits < code_bits (codes (BITSv hold lb)) ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_H) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw cl_R /\ getr R' 8 = zw bits
    /\ (forall q, reg_in q [1; 8; 10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP hold bits lb codes H2 H26 H18 H21 H20 H22 H25 HFR HFRa HS HS2 HSa HCP Hh Hb Hlb C120 C104 TAB Hcb.
  unfold cl_H, cl_R. symex_pc_lit.
  pose proof (BITSv_bound hold lb ltac:(lia)) as Bi.
  assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
  pose proof (code_bits_range (codes (BITSv hold lb))) as Rb.
  symex DPImg.psegs clI_C 40%nat [false; false]
    [RVal (EVar 36%nat); RVal (EAdd (EVar 33%nat) (ELit 1384)); RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (21, ELit 0);
     (23, ELit AddrP.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 8); (37%nat, 256); (38%nat, 2^63)]
    NoRegions [FR; S; hold; bits; lb; code_bits (codes (BITSv hold lb)); CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x584))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (cl_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0 in the decode: to in_fail (+0xf08), no register written *)
Lemma cl_dec_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_R) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold cl_R. symex_pc_lit.
  symex DPImg.psegs clF_C 5%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x614))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** in() served n > 0 bytes: have = n, lencode / lenbits reloaded (+0x648), the byte, then decoded (bits < here.bits
    <= 7, s0 = bits) *)
Lemma cl_dec_ret : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits n nx byte lb : Z)
                          (codes : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 8 = zw bits ->
  getr R 10 = zw n ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 6 -> 1 <= lb <= 7 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (S + 7176 <= FR \/ FR + 240 <= S) -> (nx + 1 <= FR + 72 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (S + 136) 4 lb -> cell DPImg.psegs M (S + 120) 8 (S + 1384) ->
  cells DPImg.psegs M (S + 1384) 4 4 1444 codes ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  cell DPImg.psegs M (FR + 72) 8 (S + 160) ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb)) <= bits + 8 ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_R) M s6p_rom)
                (mkst R' (zw cl_C) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (n - 1)
    /\ getr R' 12 = zw (S + 1384 + 4 * BITSv (hold + byte * 2 ^ bits) lb)
    /\ getr R' 25 = zw (code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb)))
    /\ getr R' 10 = zw lb /\ getr R' 11 = zw (S + 1384) /\ getr R' 8 = zw (S + 160)
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 18; 21; 22; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits n nx byte lb codes H2 H26 H18 H21 H8 H10 HFR HFRa HS HS2 HSa Hh Hb Hlb Hn Hnx Hby
    DfS DnF C120 C104 TAB Cnx Cby C72 WN Hcb2.
  unfold cl_R, cl_C. symex_pc_lit.
  assert (P6 : 2 ^ bits <= 2 ^ 6) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  assert (Hh' : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia.
  pose proof (BITSv_bound (hold + byte * 2 ^ bits) lb ltac:(lia)) as Bi'.
  assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
  pose proof (code_bits_range (codes (BITSv (hold + byte * 2 ^ bits) lb))) as Rb'.
  symex DPImg.psegs clC_C 60%nat [true; true]
    [RVal (EAdd (EVar 33%nat) (ELit 1384)); RVal (EVar 39%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 40%nat); RVal (EAdd (EVar 33%nat) (ELit 160))]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (8, EVar 35%nat); (10, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^6); (35%nat, 7); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256);
     (39%nat, 8); (40%nat, 256)]
    NoRegions [FR; S; hold; bits; n; nx; byte; lb; code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb))]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x614))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: rewrite ?Sll, ?Eh.
  all: try (cl_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDR" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite ?Sll, ?Eh; rewrite ?ib_idx0_probe by lia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
