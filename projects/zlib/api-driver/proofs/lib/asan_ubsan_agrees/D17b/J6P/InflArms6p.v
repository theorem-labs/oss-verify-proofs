(*         TRIAL            (ZI_INFLATE_P converter route): J6S/InflArms6 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* P2-A (pc-inflate): the Arms section rebuilt on J6U/InflArms6's (E9p / E12 / E13): arm_stmt0, the gzip header arms
   FLAGS .. HCRC and HEAD under every wrap (       's P2-C,        's            ), CRC / CRCN, CBC, LL1C / LL2C,
   and DISPATCH to inf_loop_sim. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import CalleeAny6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflLoop6p Callee6ip InflA_LITp InflA_Termp InflA_Type2p InflA_Copyp InflA_Storedp InflA_Head3p InflA_Check3p InflA_Dict2p InflA_Lengthp InflA_Match5p InflA_Distext3p InflA_Dist7p InflA_Lenext3p InflA_Len7p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InffastSafe IfSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IfSpec6p InflA_LenFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Cl2p InflA_Cl3p InflA_Llp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflInvC.   (* P2-A (J6U's E9p): dispatch_okc_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6cp.   (* P2-A (J6U's E12): crc32_run6pj / crc32_null_run6pj *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflGzHcrc3p InflGzCom3p InflGzName3p InflGzExt4p InflGzExl5p InflGzOs3p InflGzTm3p InflGzFl3p InflGzHd3p.   (* P2-A (J6U's E12): HEAD under every wrap, and the gzip header arms FLAGS .. HCRC *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflArms6p () := KReplay.lz_vm "##bcC;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3J6P:InflArms6p3FXG8zrange32C:!t$c9InflCtx6p9arm_stmt0!s|\8ZlibSpec6zmodel<InflateState4HEADI47Corelib4Init9Datatypes3nat00C!sE15Peano2ltK!s]@2!sEA1C56Stdlib6ZArith6BinInt1Z3add!sC<6of_nat!w%e!x'$GzHd3p<arm_HEAD_sim!t$lFl3p=arm_FLAGS!t%pTm!u'&TIME!t$pOs3p:arm_O!u$j;!s~%Exl5!v+%EXLEN!t&rt4!t&'TRA!t&i!|3$GzName!w2&NA!w2k!u-&Com3p?arm_COMMENT!u0pHcrc!{A'CRC!t&i!#4F+<!#4F'_of!u'jA_Dict2p>arm_DICTID!v1n!t+'<!t+'!t&pType!t&&TYPE!t&v>!t&'DO!t+i=!t+%Stored!t,%STORED!{LnA_Copy!}T%COPY_!t&u<!t&+sim!#=kd!{I$A_Llp!wD'able2!u8$TABLE!t5s>!s0&enlens4?l!s/%_core_ok!t9~?arm_LENLENS!uLi!#AH$_Cl3p@!wi'delens10@!wn%DE!t=+!xukLen7!xu%LEN_!t%u;!t%'!t$h!wK,ext3!}-%LENEX!#4?pDist!v4&DIS!t&j?!t&,!u3$?!t,'!u4l!#4C%Match!#>p%MATCH!t+i!z^&LIT!xC&I!u,qCheck!#C}%CHECK!t+pLength!yH+GTH!{RpTerm!yG&ONE!t%u!w8$BAD!t$zMEM!v,zdead!t%$4!#K[%9micromega;ZifyClasses7rew_iff!#L&;!#MI/7Numbers7BinNums1Z!#MH-!sD38positive01!sKG3!sKG2!uFB5mkrelI!u$?0!ub34Znat5Nat2Z6inj_!#P335Logic2eq!u?/!#P-14list01I!tm5:ZM!tx,!t?$!xP$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE!t?E3Op2!x\?!uN$1!v5<8B!u#&C!x~@CZ!sT$Checker_sou!vj?bool00K!sFA1I!zz;0!tZA=!tZ0C!yt<4find!~q@1!#4}[!#[<@SYNC!~]Eapp!~?>8inj_succ!sJ>9is_nonneg!#5l=e!}T@2!}6F8!zCI!{5F!#]L<6option!t^8!t:65!u,F3".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Lemma zrange32 : forall (P : Z -> Prop) (lo : Z),
  (forall i : nat, (i < 32)%nat -> P (lo + Z.of_nat i)) -> forall m, lo <= m <= lo + 31 -> P m.
Proof.
  intros P lo H m Hm. replace m with (lo + Z.of_nat (Z.to_nat (m - lo))) by lia. apply H. lia.
Qed.

Section Arms.
  Hypothesis MEMCPY : memcpy_run6p.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis ADLER : adler32_any_run6p ROM.
  Hypothesis CRC : crc32_run6pj ROM.   (* P2-A (J6U's E12): the gzip check *)
  Hypothesis CRCN : crc32_null_run6pj ROM.   (* P2-A (J6U's E12): crc32(0, NULL, 0), HCRC's (and HEAD's gzip) check reset *)
  Hypothesis ITABLE : itable_run6p.
  (* [comment removed for export] *)
  Hypothesis IFAST : inflate_fast_spec6p.
  Hypothesis FFOK : ffok_stmt.
  Hypothesis FASTOK : fastok_stmt.
  Hypothesis GFOB : gfast_ob_stmt.
  Hypothesis FFRAME : fframe_stmt.
  Hypothesis CLPINV : InflA_Cl1p.InflA_Codelens5.cl_pinv_stmt.
  Hypothesis CBC : InflA_Cl3p.InflA_Codelens10.cb_c_stmt.
  (* P2-A (J6U's E9p): the model facts over pinvc taken as named hypotheses *)
  Hypothesis LL1C : InflA_ClSp.InflA_LenlensS.ll1_stepc_stmt.
  Hypothesis LL2C : InflA_ClSp.InflA_LenlensS.ll2c_stmt.
  Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.

  Theorem arms6p : forall m, HEAD <= m <= SYNC -> arm_stmt0 m.   (* P2-A (J6U's E13): no gz_header *)
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflArms6p ()) [] "#$Bxp%1p%2p%3p'2g0000g001JS10p,2fxO1g002`S11g004;S12g004ZS13f0g0052S14Q!s%~4g005QS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO2S1UQ12Q1UQ!vW&g0060S1VQ!vX$6MS1Wf1O1O2O2i202HipB1120f1Q13Q15Q1TO2g006m!sd$p,3ROMp,5ROMokp,3CRCp,4CRCNO5pB0120!t=$3Q14f0O1!se$S1X!s;$X!tR'Q!tM$Q1WQ14!tK$!tM$!tG04Q15!se&g008G!tLT!tO&O1S1Y!tT&Z!sC$Z!tT7!tW+S1[!t\66!tW'9b!tWVYO1S1\!tS&]!s?$]!tS9[O1S1^!tO67!tO';<!tOV\O1S1_!tO&`!s?$`!tO9^O1S1a!tO68!tO'<T!tOV_O1S1b!tO&c!s?$c!tO9aO1S1d!tO69!tO'>0!tOVbO1S1e!tO&f!s?$f!tO9dO1S1g!tO6:!tO'?L!tOVeO1S1h!tO&i!s?$i!tO9gO1S1j!tO6;!tO'@h!tOVhO1S1k!tO&l!s?$l!tO9jO1S1m!tO6<!tO'BF!tO8!tI%4!tI4kO1S1n!tI&o!s?$o!tI9mO1S1p!tI6=!tI'CbS1q!s`3=O1!sC$E;!s@$O1O3!tS4nO1S1r!tS&s!s?$s!tS9pO1S1t!tS6>!sd$Q!tN5>!tN&FY!tN=rO1S1u!tN&v!s?$v!tN9tO1S1w!tN6?!tN;?!tN&H5!tN=uO1S1x!tN&y!s?$y!tN9wO1S1z!tN6@!tN;@!tN&IQ!tN=xO1S1{!tN&|!s?$|!tN9zO1S1}!tN6A!tN;A!tN&Jo!zV&6MEMCPYO2!tW6{O1S1~!tW%!s?%20!tW9}O1S2!#:;6B!tW;B!tW&LN!tWF~O1S22!tW&3!tW$3!tW821O1S24!tW6C!tW;C!tW&Mj!tWE22O1S2!#>$$S26!tW$6!tW94O1S27!tW6D!tW;D!tW&OE!s@$g00Pl!ta'ITABLEp,5IFASTp,4FFOKp,6FASTOKp,4GFOBp,6FFRAMEp,6CLPINVp,3CBCp,4LL1!s,%2CO;!uP85O1S2!#:Y$S29!uP$9!uP97O1S2:!uP6E!uP;E!uP&RW!uFy!uD58O1S2!#8T$S2<!uD$<!uD9:O1S2=!uD6F!uD;F!uD&TB!uDhO9!u66;O1S2!#6C$S2?!u6$?!u69=O1S2@!u66G!u6;G!u6&V1!u6&!u,IO6!tv6>O1S2!#3s$S2B!tv$B!tv9@O1S2C!tv6H!tv;H!tv&WL!tveAO1S2!}0%S2E!tv$E!tv9CO1S2F!tv6I!tv;I!tv&Xf!s@$!#7y62DO1S2!wX%S2H!tN$H!tN9FO1S2I!tN6J!tN;J!tN&ZF!tN=GO1S2!sh%S2K!tN$K!tN9IO1S2L!tN6K!tN;K!tN&[b!tN=JO1S2M!tN&N!tN$N!tN9LO1S2O!tN6L!tN;L!tN&]D!tN=MO1S2P!tN&Q!tN$Q!tN9OO1S2R!tN6M!tN;M!tN&^!uv>PO1S2S!tN&T!tN$T!tN9RO1S2U!tN6N!tN;N!tN&`!#CY$!#EA25ADLER!#Fr$O5!tj6SO1S2V!tj&W!tj$W!tj9UO1S2X!tj6O!tj;O!tj&a!#Cu<2VO1S2!#Q/%2Z!tN$!#Q/82XO1S2!#Q'6P!tN;P!tN&c8!tN=YO1S2!#Q&%2]!tN$!#Q&82[O1S2!#Q&6Q!tN;Q!tN&dS!tN=\O1S2!#Q%%2`!tN$!#Q%82^O1S2!#Q%6R!tN;R!tN&em!tN=_O1S2!#Q$%2c!tN$!#Q$82aO1S2!#Q$6!{@'e!tQ6!yu$fO2S2gg00g!#WE$Q!s3$hbS2hQ2eg00iIS2ig00ieS2jg00jCS2kQ!s%'g00jhS2lO!#XP$1S2mO1S2nQ!sR$kMS2oQ!s%0!sP+!sT%pO2S2qg00l2S2rQ12g00lWS2s!u4$WQ!tI$m5S2tQ1SQ2ng00mWS2uQ2sQ2nO2Q1TQ2pQ!s7&!st$vO<f0O4Q!s}$n1S2wg00nQS2!#_V$o=S2yQ!s3']Q2sO1g010;S2z!s3+YS2{g011=S2|!s;'1hS2}g012GS2~Q2~g012gS30g013GS31Q2sg0142S32!s1&US33!tf$j!ut'k!s+'k!s8-m!v%$34!v8/!s9%5O2Q!si&nO2O3g0158Q!s{,!so2!s+$!sn76O2O4g015_S37O7g016?Q!uP&Q30O2S38g016af0f2Q2ug017SS39g0183S3:O2g018SS3;Q!s;%mf0f2O2Q3:O3dg019Y!ui%:8S3<f1O3O4S3=i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q3;Q2sQ1VQ35!xK%36O3f0i247__arith!sO$4i253Hi0!s3$5!s\1f!s\&e!s=&2gg01:VO3eO3!|p6b!#`,%Q2h!s9'dO1S3!#S+%2i!|=$!s%~Q!#c@$!x<$lO1O2!s0~!s0~!s0~!s0JpO2S3?Q2rQ12Q!#3E,Q2tQ3>!y8%f0!sX,i261x!x~$6S3@Q!s%~@!xR&O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1g01<1S3!#e-$!v_$2sQ14Q1WQ1WQ3@g01<VS3aQ2dQ3_Q!sO=Q3aQ2aQ3^!sJC^Q3]!sJC[Q3\!sJCXQ3[!sJCUQ3Z!sJCRQ3Y!sJCOQ3X!sJCLQ3W!sJCIQ3V!sJCFQ3U!sJCCQ3T!sJC@Q3S!sJC=Q3R!sJC:Q3Q!sJC7Q3P!sJC4Q3O!sJC1Q3N!sJB1}Q3M!sJCzQ3L!sJCwQ3K!sJCtQ3J!sJCpQ3I!sJCmQ3H!sJCjQ3G!sJCgQ3F!sJCdQ3E!sJCaQ3D!sJC^Q3C!sJC[Q3B!sJC4f1O1Q3A!sNAf1!#;X'u!sD$!#x#&<!s$a!#DV&!#DK&3?g01=:f2O1g01=_S3bQ3<Q1Wf2O1O2p-0!tm$wQ2xO1Q!#D_'1>;Q2sf1O2Q!#D\+>YS3c!#B,'2}Q2~Q2~Q30Q2{!s=831Q2s!#CM%3<O2g01?=g01?d!tC$lO2S3dO4Q!#C2%@GS3eQ2~O1Q!t6X2!s+~!s+~!s++d!#Fp,lO1O2S3fO3Q!s'~!s'bg01@i!u''pO2!x9&Q!x4&g01AP!ww7f3O6O8O8Q38Q3=!#G\$!#GP$!#GG$i274__x1pB0127i284__p!s4%8!zp&!{,$f0O!#F:~!#F:&f!#F5~!#F5~!#F5~!#F5Tf3pB1000!s++127!s+$8f!#r29!s%~f!#PL3!s$V2O2Q1Wf4O1f1f2O4!#Nt&94cstr!s4$9!#N{$!#NO$i2:1i!s1$:f0O1i2;1nn0112;0102011112;f0O!{Q%0!sP,!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sKVO3o").
Qed.

  Theorem loop6p : loop_stmt.
  Proof. exact (inf_loop_sim arms6p DISPATCH). Qed.
End Arms.
End FXG.
