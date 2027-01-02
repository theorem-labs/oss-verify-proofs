(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHdA13.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): the header crc kit for HEAD's gzip path and FLAGS / TIME / OS /
   EXLEN (CRC2 / CRC4): hbuf is the 4-byte hole [NF + 32, NF + 36) of the hbuf frame; a store into it keeps LMEMA
   (lmemA_hole, by InflMem6a.lmemA_agree) and MFRAMEA (mfA_hole); its shadow byte is 4 (hbuf_shz). The crc tables'
   shadow (                 1: the T-form arms take Ck6aStmt.ck_tabs_shz0 at entry) is kept by every store into the
   client objects or the callees' stack (ck_tabs_agreeA). The calls: crc32(0, Z_NULL, 0) by        's
   AUB21/Ck6aNullF.crc32_null_run6aF_ok (gz_crcnull_callA) and crc32(check, hbuf, n) by        's
                                    (gz_crc_callA), each with LMEMA across by InflA_StkA.lmemA_stk. U's twin is       's
   J6U/InflGzCrcB.gz_crc_call.
   zlib 1.4 (mmap-port           ): the calls' return address is in ra (x1), as the callee contracts
   (AUB21/Ck6aNullF.crc32_null_run6aF, Ck6aStmtF.crc32_run6aF) take it; the text had x22. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Arr Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aProofF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aNullF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA12.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflGzHdA13 () := KReplay.lz_vm "##gCI47Corelib7Numbers7BinNums1Z00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr23J6A9InflMem6a5ia_rd!t@,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB>t!sB<3addC9!u:T2E16MemRel:in_frangesC>!v&e;InflGzHdA133FXG1K5HOLEA!w-lCtx!w-%spK!xH?2!sD=8positive!sKI1!sKG3!uWq7IA_SAVE!vUrca_sp!yb=pow!zz82eq!zy>6modulo!wT@1!s~85False!};n!y3+NF!vXu!szs6IA_NFR!s{g!}+$A_LvR0a<ia_sep_facts!x=9or!w:tca_ZP!v>rfa_of!#3@q4ca_S!{h=subC;!t>a7LayoutA8amem_rng!{Duam!w0rca_CSP!#4qtCSTK!z#uI!z{vNI!szvO!szuP!urvWN!szvB!szq9IA_LENFIX!s~q:IA_DIST!t#t8IA_ORDER!#3VcShadowA7A_SHGOT!svpVA!#9vg:I!#G$$S6a7ia_nfr8!#>m<of_nat!u=k4nshz!x%lMem6a6ia_f!#I=92ex00C4!uR&5Lists4List2In!sW29Datatypes4prod00K!sFA1!u<q;ia_shz_rngs!w3k9s!s-$_of!xM34Znat5Nat2Z9is_nonneg!xr<>pow_po!sN'!w084True!#EM=:pow!t6'!wV'9micromega9SatDivModCZ_mod!sP&!s,&!wP=list02I!sw5:ZM!s1';!tX%!vf$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!z'=!ur%!yX=6option!xV8!t327!#Pu=N!|oF!uC$3!w+F5!sJF3!t~E4!smF6!smE3!z5<8B!sm&!sH6!~&-CZ!sT$Checker_soundK!#;#8q!~&?bool!#:h>!sF$1!tZA=!tZ0!sR6!}t&4find!#K[qia_d_sIC!uq73not!wuF7!taxP!s|xW!u_88eq_ind_r!#D&q9!#?Y%!#QVh!t#-=no_!#?a%inS!#cv_<disj!#cx&".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** two / four single-byte cells make one read (J6U/InflGzLib's, on the ASan image) *)
Lemma rdn2_cellsA : forall mem a x0 x1, 0 <= a -> a + 2 <= 2 ^ 64 ->
  cell s6a_segs mem a 1 x0 -> cell s6a_segs mem (a + 1) 1 x1 ->
  rdn s6a_segs mem (zw a) 2 = Some (Z_to_le_bytes 1 x0 ++ Z_to_le_bytes 1 x1).
Proof.
  intros mem a x0 x1 Ha Hn H0 H1. unfold cell in *.
  change 2%nat with (1 + 1)%nat. apply rdn_app; [exact H0|].
  rewrite <- zw_add_nat. exact H1.
Qed.

Lemma rdn4_cellsA : forall mem a x0 x1 x2 x3, 0 <= a -> a + 4 <= 2 ^ 64 ->
  cell s6a_segs mem a 1 x0 -> cell s6a_segs mem (a + 1) 1 x1 -> cell s6a_segs mem (a + 2) 1 x2 ->
  cell s6a_segs mem (a + 3) 1 x3 ->
  rdn s6a_segs mem (zw a) 4 = Some (Z_to_le_bytes 1 x0 ++ Z_to_le_bytes 1 x1 ++ Z_to_le_bytes 1 x2 ++ Z_to_le_bytes 1 x3).
Proof.
  intros mem a x0 x1 x2 x3 Ha Hn H0 H1 H2 H3. unfold cell in *.
  change 4%nat with (1 + (1 + (1 + 1)))%nat. apply rdn_app; [exact H0|].
  rewrite <- zw_add_nat. apply rdn_app; [exact H1|].
  rewrite <- zw_add_nat, <- Z.add_assoc. apply rdn_app; [exact H2|].
  rewrite <- zw_add_nat, <- Z.add_assoc. exact H3.
Qed.

Section K.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** hbuf's hole *)
  Definition HOLEA : franges := [(NF + 32, 4)].

  (** no range LMEMA reads meets the hole *)
  Lemma ia_rd_hole : forall a n, ia_rd v a n -> disj_franges HOLEA a n.
  Proof using C.
    ltac2:(KReplay.run1z (kr_t_InflGzHdA13 ()) [] "#+2Lp%1p%2p%3p%4p%5p%6p'2p'3g0000S10Q10g000Np,1vf1f0O3!s8%1bS11g002=S12f3f0O2g002YS13f0g0035S14f3f2O!s$$g003Rg004ZS15f1O2S16g0066p,1vp,1CO2Q11Q12Q14Q14g007JS17g007hS18Q!s%Fg008MS19!s4$9!s%'!sF+9g0092S1:O1O1S1;O1S1<O1!s$IS1=g009WO2Q17!tI4!sy&>O1S1?O1S1@O1S1AO1S1B!uq$:mS1Cp,1vO!up$D!ua$3Q!s:'g00<AS1E!t&'!sv&F!s6$9!s%1!sB&GO1S1HO1S1IO1S1JO1S1KO2S1LO2S1MQ!wb$<^S1N!wu%=8S1O!t?+!t#$!ts$PO2S1Qg00=XS1RO3S1S!wK$!sO+EQ!tV6!tr,TO1S1U!vC'VO2S1WO2S1XO2S1YO2S1Z!xH&DQ1Zg00>6S1[f0!s6%!s?$MQ1YQ!s:%!s1%1Q1SQ1X!s:&SQ1Xg00>S!y@5=g00?gS1\!vy,]!y\-\!v|+A;S1^O2S1_Q!tm%`Q!v7$Q1O!sM+Q1BO2S1aQ!u}%bO2S1c!t:&]Q1c!t]&!s1%1Q1`Q1b!s:&`Q1bg00BP!tq0g00CmS1d!t]%g00DGS1e!wG-!yY/G!z$,fO1S1gO2S1hg00E[!wS+O1S1iO2!wf1!sw&O2O2S1j!th$!t@,G0S1k!t@7!|#+f!{N3lO2S1mQ!t75k!t7/n!t7-h!sB-!s7$m!td2o!td/!w6-!t_%!|5$pO1S1qO2S1r!tI6\!st/s!st-r!t8-!tZ'!sS0t!sS1!tv4!sS0u!sS$1Q12g00HCS1v!|?19!{k48Q!{g%wO1S1x!vi02!u>$S1y!t9$iQ!ss3!#3I1!sc0S1z!#64$S1{!t_$!zj+i!zd&|!zd&}!{U'!}]+xO1S1~O2S20!tP%2!uJ%X!s+$3Q1R!vR-S2!|Z+h!|$%23!t?1!zn/?O1S24O2S25!tM%26!s{-!vz+S27!s{'m!s{&8!s{1!zQ+PO2S29!ss&:g00H`S2;!vM4i!v&$2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2K!~7&jQ2K!}{&!s1%1Q1nQ2J!s:&!s1%1Q1oQ2I!s:&!s1%1Q1sQ2H!s:&!s1%1Q1tQ2G!s:&!s1%1Q1uQ2F!s:&!s1%1Q1{Q2E!s:&!s1%1Q1}Q2D!s:&!s1%1Q21Q2C!s:%!s1&!x8$2B!sN&!s1%1Q22Q2A!sN&!s1%1Q23Q2@!s:&!s1%1Q26Q2?!s:&!s1%1Q27Q2>!s:&!s1%1Q28Q2=!s:&!s1%1Q2:Q2<!s:&:Q2<g00J1p!#7:/2;Q1vg00KES2L!x'%g00LZS2MO2S2NQ!s-%O!sR$<!sX'!~n+^O2S2P!s='!z8+gO2S2Q!s='!yR+lO2S2R!s=%g00N0S2S!tB+ODS2T!zO,UQ!zf'g00PXS2V!~g+!sc$QlS2W!t#&!sB,pB1000S2X!sd/S@S2Y!sd1TTS2Z!sd'Y!sd3[!tq+Uh!~X7pO1S2\!#3@-S2]!sZ+W@Q17Q!sF$2S2^!s>+XY!sr'!#4;$>O1S2_!sh,`!sP+Z0Q24!ty'[@!s3$O2S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2!w;$hO2S2iO2S2jO2S2k!xT&OQ2k!xw&!s1%!x<$2j!s:&!s1%1Q2PQ2i!s:&!s1%1Q2QQ2h!s:&!s1%1Q2RQ2g!s:&!s1%1Q2UQ2f!s:&!s1%1Q2XQ2e!s:&!s1%1Q2[Q2d!s:&!s1%1Q2]Q2!#=D%!s1&1Q2^Q2!#=D%!s1&1Q2`Q2a!s:&`Q2ag00\!#=X/!#Aq%]gS2lg00^GS2m!zm1O1Q24O3Q1!tG$!#:~2BO2S2np+028O2Q13!s0$Q14Q2n!x'$!wz$oO2S2pO2O2Q1[Q1[p+0!#6U%2Q!sc%9!sc+9Q!sP'!t>+Rp+02=!#:o%4!s3$p+0!#6%$qQ1=!sU&g00_TS2r!uU$!sK,!u0/!|~&!sv-2qQ1h!t>2k!sL8m!sL1!}?'!sL24!s?+Q!}S/s!sc2W!sc;!}X5S2t!sc2Z!sc;!}W5S2u!v<,`iS2vQ10Q10Q!s/+11g00aCS2wg00aZ!s<%O2S2xg00b:S2y!s9%f1f0O4g00bZS2z!t-&3S2!#=S$3Q1Rf!s]$|!s6$NQ10p+02?g00d4S2}f1O1O3!s?,>Q2lQ2m!s|$2O1S2~O3!#>N$i203lenpB0120O2i211P!s3$1O2!t&0=Q2}!#@l+1S30!t//<!zt$!sy%!s$,!z;&;!yq0>!yq/>!vu&S31!yq&g00eFS32Q!|$0qO2S33O1S34!sp%Q2lQ!s7%5O2S36g00ekS37Q1FQ1KO2S38!#?,&FO2S39!s]&1KO2!s?'L!#6Q&!#6W%3:!sK'!sY$;g00fSS3<g00foS3=!t&%f1O3pB0000i222Ha!vL$2S3>Q3;Q3<!si'!t'/!sF$?Q!tl&VO2S3@Q!ta,V!ta,W!ta3A!s|&!tL&V!tL,!tF'B!tF1W!tF3Cg00gSS3D!#Cr'3E!sS'!#G>&R!s?&F!s4'|!tV3GQ3D!#4713H!sT'!#Fr'Q!sh,a!sh3I!uv'~O2S3J!uv-~!uv+20!s\3K!uv1~!uv5L!uv0!sh0!sF$M!u0$!#>:&24O2S3N!tI'!#Ib0R!#:v$!s1&5!tZ3O!sp$!#EA/3P!sp'!#J#0R!sE&Q!ss'9!ss3R!ss$C!ss0S!sb'!#U0'Q!sh+1Q!sh3Tp-0!s%/!#3i&!s%3g00hDS3Ug00hdS3Vg00iPS3Wg00j<S3X!sI%jeS3Y!s1%kNS3ZQ!s%$g00kmS3[!~Q%\O1S3]O2S3^Q!s^$Q!sY$Q3\O2S3_!s:1ZQ!s]$2S3`!s9'[O2S3aO3S3bO3O3g00lLS3cO2S3dQ3UQ3VQ!s/~!s/~!s/~!s/~!s/~!s/~!s/1g00m8S3eQ3VO1O3!s$~!s$Fg00mXS3f!t[$g00n8S3g!{`$g!|h%nVS3hQ10f4O2S3if2!s@%Q!s;%7O2S3jf5g00o4S3kQ10O1O4O4f1Q!sn-!sT&6O2S3lf8Q!sO+f3!sG08O2S3m!sG/S3nO4O4g00oRS3o!s<$g0100S3pg010TS3q!s;'1?S3rg011^S3sQ3sg012>S3tg012^S3uQ!sQ&Q3rQ!sG$Q!sB$3BS3v!uc$13mS3wQ10Q1RO2S3xg014PS3yg0157S3z!sA$UO2S3{O4g015ZS3|O7S3}g016:S3~Q3sO1Q3p!t:7Q!tQ9Q!tL$Q3xQ3yQ!t2%2_O2S40O4Q3|O7Q!s}^g016\!t,$!uN%FO2g017?!#Yc$3S41g017]S42!tI&1wO2S43!tI&S44!tLBg018DS45!sB;hS46!sB7f:O6S47!v2A43Q42g019LS48!u<$!tr%;O2S49!uJ'zO2S4:O!u&'!vODg019oS4;!vkW:SS4<!tX->O2S4=!tX'qO2S4>O3S4?Q42Q3{!x0+!u\@!sw%{!sl'lO2S4@O3S4AQ42Q4=!uOKQ!uJVQ!ty%!z'-!tyE4!ye+gO2S4BO3S4C!ty~!ty23!tyI9!t`~!t`+C!xVOA!w00!t`zA!vB0S4D!vEG!u8+!vE~!x#R!vEM!#6U@!zg%=O2S4E!y$0!u_D5!u_V!|-%!~o+BO2S4FO3Q!#6^+!#tm%2S4G!tW'!#5x9;O6S4H!tw\!s|:<O6S4I!u=BGQ3yQ!#5?/:O2S4J!s4'8!u;+KO3S4L!yTM!tzP=O6!twBL!xA$E!tN5!sx:>O6O8!s$=g01;!s_-tO2S4Mg01;XS4Nf0f2g01<Jg01<dS4Og01=DS4PO2S4QQ1NQ!s9%df0f2O2Q4PO3dg01>P!vR$Rf1O3S4RO4S4Si234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;i2<4__x7!s4$<i2=4__x8!s4$=i2>4__p!t>%>i2?4__p!t>%?i2@4__p!t>%@i2A4__p!t>%Ai2B4__p!t>%B!#OTI!#[d%7O2S4T!s3&6!#]N%!#DB$4UQ11f;Q12f9Q1vf7Q!#r{&!#vQ'f7Q1qO2f;!#ZJ&f;!#<8%Vf7!sP18!#=?%Wf:!sS+:Q1gO2f8!sP19!sP&Xf<!sP$f:f9!sH1<!#;J%Yf!#[k'f>!tG&Zf<!sS1?!s?&[f>O2S4\Q12f<f?O2S4]!sN/>!s{&^f?!tE%=!sW%_!t1&=f=O!$+X+f>Q1BO2f=O2fD!s>$fFQ13f>!tn$f=!vG'1f!#XL$4!su'`!#]V%fJ!#TT-!s+n126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0Q1[!#VV$p+02L!v$$!s0$p+02IO!#gD&IQ2pO2Q1y!#XD,i!#pV,!#|=2!sZ$p+02K!ss$fxp+01Ep+01Mp+01Up+01Yp+01]p+01ap+01ep+01ip+01mp+026f?p+02Hf=OKi2C7__arith!}n$Ci2D6__sat9!s6$Di2E7!s6$10!s7$Ei2F!s7&1!s7$Fi2G!s7&2!s7$Gi2H!s7&3!s7$Hi2I!s7&4!s7$Ii2J!s7&5!s7$Ji2K!s7&6!s7$Ki2L!s7&7!s7$Li2M!s7&8!s7$Mi2N!s7&!tx%Ni2O4cstr!s4$Oi2P1H!~3$Pf0O1Q1dQ!#jf+!#d@%!#jf9!{~&31!#jf?!sL-!#jf=!sL,!#jO>!sL-!#j8=!sL-!#iy&Q!#it6Q!#i8$!#i-1@Q!#i%4?Q!#hs+!vJ$0!s-&!#hg2>Q!#hY0=!#hY9!w'/!y{$>!w';!#3-$!#hp%!sQ&2S4a!w:@!s[&4a!w:@!sL,!w:?!sL-!w:>!sL-!w:VA!w:6@!w:K?!w:2>!w:6!#u^%!w:+@!u&%3Q34Q36Q38Q3:Q3>Q3?Q3@Q3AQ3BQ3CQ3EQ3GQ3HQ3IQ3JQ3KQ3LQ3MQ3NQ3OQ3PQ3RQ3SQ!#d+&!#;M;!#[g%W!#bs3!s%8]O1S4bO1S4cO1O1S4dO1S4eO1S4fO1S4gO1S4hO2S4i!sw04fO2S4j!s:1eO2S4k!s:1cO2!s7'_Q3aO3S4lO3S4mO3S4nO3O3S4oQ3cO2S4p!u3?4hO1S4q!#D^$rQ4oO3!s]&s!s]&!s/c!tM:4gO2S4tQ!u%%u!tC&v!sS34rQ4u!tb+w!s{'!s/bv!s/4!t$~!t$r!v9,!yR2dO2S4x!vo&y!vR+z!s^4r!s^1qO2S4{Q4nO3S4|!s^+}!tG'!s/a3WQ4|!sy&~!tY<4t!tb1bO2S50!s:'^Q3`!{:$51O3S52!tr'53!sw,52!s:&4!s:&!s/>!tN6!}&'4kQ4x!#eU$!sv&5!sd'!s/=!w&+!s/+!tTG!s/H!uX'!|U+!}Nt!w\+!x<G!v+G!s/,!u3'!v+t!tUQ!w-P!v+O!s/H!sw+!#3r~!#3ry!t$}!x0P!u&}!tUQ!x0~!x0~!x0{!~<}!t$P!~iP!#4@~!#4@z!#8H{!v+t!#;N5!v+s!u&~!~<~!~<~!~<z!z4x!$&5~!$&5L!s$~!s$~!s$~!s$~!s$~!s$\Q!$/x%!$/'0!$/d,jf6Q!$/U7hQ10f5O2S56f3Q!$-|$Q!$-w%!#uW;}Q!$,Pd!#y%+5!#vp`41Q42Q4J!#ve`!$+ICJ!t4$8!s2$=Q!$+-N!#zaX!#x$$9Q4>O3S58!#{|/S59!#}+G9!tq~0Q!tc%!#|TJ!uF%3Q4BO3S5:!tn~!tn2J!tnI=!t`~!t`+:!x52;Q4D!$&v~!us+S5<!uvG!$&v~!uv+!tc-=!w[H!|xM!stAE!xQ0S5>!$&q}9Q4FO3S5?!$&i,TO2S5@!zMH5@!$%H+5?!$'e%2oO2S5A!#4$,S5B!u:xKQ42Q!tyV4KQ4GO3S5C!y^c!wA^J!vM'4O2!$/1$4K!u@I!$2U$!sl'!#4X$D!yE+EO7!t|<!u;|!$hK/HO1S5F!$sv%5G!uUa!t-69Q!t+'!t0%HO2!#;,-!uEs8Q1I!t=/I!uGtJ!t',J!uB0!x9>!u[u9!%'>$5K!uc/L!x+w!t00M!x+f!#@~&!t=81;O1S5N!t@,O!uJY!$A&+!wa&!$5k'H!$5S>Q4MQ4S!$4@$!$44$!$4'$pB012!$3;$!$33$!$3'$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!#v1A4TQ4TQ!$2G$!$-c%;Q12f3Q1vf6!$2D24Xf;O2S5P!s3$V!$1B2:!$1d$5Q!$2c0gO2S5Rf:!sS1;!sS&S!$3q%f9f;!sH1=!sa&T!$29&4Zf=!t\/[f8!sa%;f?!sa1?!sa&Uf9O2Q!$2;$2Q1=f?O2S5V!#}b&4f@!$>a$5W!$2H$3f?Q14Q5WQ2o!up'1!$2_$@!sF%@Q4`O!#~P04f=Q24O2!$40-!t7%XQ5TO2S5Y!sV&!sY05G!sY,5X!s:&H!tD/!s:&I!sN6J!#|a+!s{1L!sS6M!s{1vf@Q5O!sN/f@!su'O2fG!$4;~!$4;V!$4%%!$3X-e!$3L5K!$3c'p+02Mp+02NQ1ifzp+01Gp+01Op+01Wp+01[p+01_p+01cp+01gp+01kp+01op+028fAp+02Jf=OH!$3M$!$3C$!$38$!$3,$!$2z$!$2o$!$2d$!$2Y$!$2N$!$2C$!$28$!$2,$!$1}$!$1x0!$,]4@O!$,],!$%t%2S5Z!$,]?!s[&5Z!$,]?!sL,!$,]>!sL-!$,]=!sL-!$,]UB!$,]5A!$,]J@!$,]1?!$,]7!vz7A!vz/A!u=&S5[!vz@!s[&5[!vz@!sL,!vz?!sL-!vz>!sL-!vzVC!vz6B!vzKA!vz2@!vz4!$1W$!vz5B!vz/B!u=&S5\!vz'!$1v~!$1v;4iQ4m!#~a']!sE&!s/~!s/O!$$m5{!$&F+4k!#^E&cO2!sa'5!sa4iQ51!uW+^!sN'^!sW=!t1+j!$,Y$5_!se+`!s\'!s/=!$+A74y!tw+S5a!sY'a!tR3!td,!sA>!u04!sS,!sA>a!sn=!t$>!sAG!yJ~!yJR!#k\~!#k\L!#elE8!#el7!#eb$!sJ%m!#f80O4S5b!#ew~!#ew+!#ZE+c!#TsC4!#eMz!#Jm$!$jk-GO2S5dQ4:O3S5e!#Vfb!#O>E5@!#e[%fQ!#`L0g!sdBA!#Y</!#_9y!tc$!wr-h!sVBD!tc~!tc2!#lP+i!sVBd!tc0S5j!tfzD!x00Q5<!#]6\D!uIG!#d~~!uF+!#kHI!t`%!y@-kO!#d~f!w|-l!#d~|5@!#d~%m!#V0/!saB=!#ds,mQ!#dh1n!#dh|!tnP!#dZ,S5o!tcxJ!#Z2/S5pQ5E!#Y]~!#Y]e!$e,$1O2S5qQ!$d~28!$|3$5r!#J6'2Q4W!#Y=&4V!$dF/4Xf5!#H>&f5!$df$!#Z$-5Qf<O2S5s!#Xi$:O2S5t!sD+!$f$$g!#UU+4Z!$ev+!$dA$!#Xu%u!sZ/9!sZ%!$d>%>!t?'2Q1!$cS$5v!#J5&4f?!#YK%w!t1%!$d8$Q5w!#YK'S5xQ11Q5u!#Yh$!#YH$S5yQ11Q4_Q5Y!#W,~!#W,mi!$cV8Mp+02Op+02P!#M<'f|p+01Ip+01Qp!$cZC!sm$:fCp+02L!#W,~!#W,,k!#O535\!#RT?!sL,!#RT>!sL-!#RT=!sL-!#RTUD!#RT5C!#RTJB!#RT1A!#RT5!vC7CO!#RR,C!u;&S5z!vR@!s[&5z!vR@!sL-!vR>!sL-!vRVE!vR6D!vRKC!vR2B!vR2!#U~/!vR-D!vR/D!u;&S5{!vR'!#U~~!#U~>!#Rf,|!#N4&!s/=!#Rf8nO!#Rf+!$SQ'}!sY4{!#W;-!$PF&!s/H5!thE!s/,!s\5~!sAO!s/>}!s/<!$[9=4j!#V#%!uq'60!tT<!vJ/!#X-+61!sW3!si,!taPi!wz-!$[L/6!#Y`&!t9+!s/>!tT,!sAF!wxH!sw=!tg>!uq6!t:A!#VG~!#VGU!#UQD!#TZD!$;ug!%8Q,!#UNw3{Q42Q!#U5d!#RmB!$'s+@O3S63!#R{h!#RNC:!t6jgQ!#S1]!$6<B!v+%4!$@6~!t3'!#TA,k!uF];!#R_G!uFM!#R/D!#PSD!#O8[5p!uDBCQ42Q6!uD6!#O5~!#O5W2|!$%l+9O!$%l+:Q!#O$2!%`j&4f4Q1l!%4O-!$%{$5R!#Ny2=O2Q!#Nm,5Tf7!sj+7!sj%!$%;-!%5e$l!#NY+=!#P:/5U!$$G$2!$#y$O2Q5vQ5xQ!#N&'1!#~f+1lO2S64O!#~C~!#~Ce!%2lBOp+02Qp+02!%dQ+f~p+01Kp+01S!#~>D3p+02<fEp+02N!#N<~!#N<+!#JB-!#GK%5{!#JB?!sL-!#JB=!sL-!#JBUF!#JB5E!#JBJD!#JB1C!#JB3!us7EO!#J@,E!u9&S65!v&@!s[&65!v&@!sL-!v&VG!v&6F!v&KE!v&2D!v&0!#MD-!v&/F!v&/F!u9&S66!v&&g01>op!%~%%!w8&!#MVk!#5R;!s%%!#E#$!#H+'3^Q3b!#Gn'7!sE350Q4l!sE+8!#FC&!s/+7!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ+!$nQ~!$nQ~!$nQp!$'C8!$'>&4!$ip%9O2O4f2Q3l!%rb4!$';$f5!sQ&:!sQ$!$'^,:!$'^0!$'[C!#S6?!%p\,5NO2S69!#TOI!$+Za!#Ue%!$&y$<O2S6:!#Upa!%`:A6!$a:$!$+@-?O2S6;!$jr~!$jr$!$g7$!vx-!#VXD69!#VX%<!u+$!$gEc!$l#C!tD$3{!$\k$6!$hc~!$hc'!v4%:!v4H6;!t`~!t`'!um%!wnJ!w`%!$'/~!t3+!vBP6!vB~!vB,!t`O!vBN!$j9y!{5%!$[bH4K!$g},=Q5!}<$>!vrM!$&F\!$+'H6>!sS$!#b^'GO3S6?!tn5!#[eY!uu%!sw-!#[X~!#[X$i2Q4__x!sF%Qi2R5__x1!&=\$R!s+$>S6@!#MCD!$+%$!&L0$Q1R!$\d%Q20!%i6$1f=Q12f;Q1vf9!$^q5!&I9%64!#[q+5s!sB$Y!$^S/5S!$'Y%f<!$^I/4^f!$Un'f@!#[s$>O!#\1/A!s<%!#[q'A!sE1@!$+'$!$Pi$f?!$[5$Q!$^F&f>!%j|$3f<Q5X!s`%1Q4]!sc&!sU$Q14f<!tD%!sE&_!%iY'=!#]0$O2!#\\~!#\\IQ!s+$R!#\h$S6Af0!%hYPSp+02T!&O@'p+02Q!#U&-1Ap!%hi/!$+0@5p!%et&P!#\utO4Q11g01@ES6B!#V|&Np!#[{&3!#WN%!&]Y%!wh$1Q11Q!sS+!t|$!sS0!&D3+!sS$!sP,\!#]$1!sV'_!sP%!y''!tV2E!sQ+E!tVE!sS/!tVG!sV0!tV+!#Z%$!tV2G!sQ+G!tV2S6C!tY6H!sV+H!tYH!sV0!tY+S6D!t&6!%p8-!t&1S6E!t,9!sY0!t,&S6F!ua2!t,%K!sR+K!t,4G!t,9L!sY+L!t,-H!#\zt!#O-%!#L68!#Kb%2!#Kb%2O2S6I!#L8$!%7>,1O2f2!#Kl-!#KjAg01@^!#<=l9Q!%#+R58!#;6+6!#@3C!%%2+!&%t94!&%t$!#;gK>S6J!#:~,1Q12!&Z/$Q13f0Q14f!&X7%6K!}z%[!#6z$!y='4f2!$=b$6Lf!|l$3f1Q14Q6L!$=b'f4!#7[?>S6M!#lj%!z2-Zf=fPO5!#5gpi2S2N!&%h$Si2T3_H!#>%$T!ui%n20010!s#$12!s/&i2U2!sL&Ui2V2_!%vb$V!sX?W2a!%y2$W!sR$!#lw2!#iM,!#f~%66!#iM?!sL-!#iMUH!#iM5G!#iMJF!#iM1E!#iM1!uK7GO!#iK,G!u7&S6N!uZ@!s[&6N!uZXI!uZ6H!uZKG!uZ2F!uZ-!#l#/W!#7w1!uZ'H!u7&S6O!uZ&g01ABp!#l#,F!#6'jQ6@Q!#@CTUp+02V!&gx'p+02S!uF/!ts$!$uT,!#v7@7p!$t&&R!#@Cy!#=62!{h$3!wc&!#>fB!sS/!#=3F!sV0!#@>2!#><6!#>l-!t/G!sV0!#?o@!&/M/!#?o1P!tY6J!sV+J!tYH!sV0!tY-1Q!#>;:!#>n/!sX&!#??7M!sO+M!#??3Q!t&9N!sY+N!t&,!|7lJQ!#9O6\f=fR!#9Or!#9I$!#9BB!#9<$!#96B!sx$!#908!#6-,!#4/%6O!#6-WJ!#6-5I!#6-JH!#6-1G!#6-/!t{7!{<$!#6+&I!u5'!u/WK!u/6J!u/KI!u/2H!u/+!#85/Z!|=2!u/'J!uA'!u/%g01BXp!#82,H!#82~!#82DWp+02X!&xG'p+02U!uC/!&;:$!$VY+!#QJ@9p!$}>&T!#82~!#82,!#M:-!#8216!&A'$Q!#5Y%EQ6FO!#6>8!#4\-!#8wC!#LF/!#6;1H!t@&!#4h9!#5C/!#5l>O!sO+O!#7GGP!sV+P!#5i~!#5i/^f=fT!#5i~!#5iv!#3:LL!#3:5K!#3:JJ!#3:1I!#3:,!tSOM!tS6L!tSKK!tS2J!tS&!&:l%!tSLN!tS6M!tS?!t%MO!t%6N!t%<!#6n%!s~FQ!s~6P!s~6!sp1wQ2xQ!'-5'2f0O4Q!'-0+!t56RQ2}f2!t51Q!',v%2!',v$!t@1!u8+!t=54!t=ETQ2}f4!t=1S!t=&4!t=1!t/65f1!t/45q!t/0UQ2}f5!t/1T!t/&5f1!t/,!yY&!t/17f3!t/4!#iO$4!zX2XQ2}f8!t61W!t6&8f4!t6/!si'5!si2YQ2}f9!si1X!si&9f5!si'!tw%4T!sb0\Q2}f<!sb1[!sb&<f8!sb,!sZ-]Q2}f=!sZ1\!sZ&=f9!sZ%!xM&!sF'_Q2}f?O1O3g01CnS6R!z{$}f@O1!xs&12f!sQ$^!#7g'^Q14!s:%`!x9'!sv'a!t>&Bf>!#GG$S!tA$!#Xp$i2X2HxpB112Xi2Y1!'1C$!'UG$2!tC&!u?$!t8+]Q14!s?-_!t=3`!t=&Af=!uU&!u7%6S!u3+Q2}fC!se%`!s~+`!s~&CO!'6b$!yF%!th'Z1!'6`$Z!sh,B!tO+!sh&_!sh&BO1Q6S!si%g01DLp!#Ao%fCf?f;f7O6Q2;fCf?!sF$EeS6T!#:B'Q1qfDf@!vW$f{f0f8!#;X&2Q2mfEfAO2S6UO!#<;$RQ2lQ6UO1O2!#;ye!#3Z$!#bw86If1!&zf,6V!$/6B!%Xw_4FO3S6W!#yFY6W!$~K0!#wSh!tk,>!%[p-8S6X!#b`FQ!#7X'12!|;$!#b%%Y!#b%0Y!%S221!%VH$3f2Q!#bu$!#b94S6Z!}2%o!y]+feO!tX%!#@rei2[5cstr!#@%$[!s+$Of1O:i2\3AmP!s7$\!u\$X!zv%0f1O!#eI$P!s=,`!tr%\!s@'!#A_APi2]2HL!s2$]!sRE^4Hin!t<%^!sTC!#:t$!sL%i2_1x!sQ112_!sQ11!sw7!sL/!#C-$!#Be/!#@S0K!#@S'!#A]/!sK1L!sK$!#741O!sK%!#4r$30!#7#1!#VS/!#7#%P!#5h2Q!s~'!yP-X!u/$!#6f&3!t^%O!#I^,4!s;&O!st3P!st%!#8d%4!{:,3!tL'!#IJ+4Q30f0O2S6[!#6N/!tK$Z!s^0!#JZ/4Q3!%kf%2O2Q!#5t0!s2/!t5$fjfj!#4c4!#4X$!#4S+!~>?!%@_%!$,T&!~+$Nf0f2Q4QQ4RO4S6\!{K$!~;0!'Cx&qO2f!|%%C!#L'k!#708!#6s,!#3z$!te7!vz$!#3z&!~w']!~w,S!~wm!s+$O!xy<Q!xA+QQ!xo%i2`1z!ti$`f0Q35fHO6O:!#3%+Q!#3@8P!u;%L!#3@Jf0O1!sD-211000!s'$!sF$U!sF&1!sF~!sF~!sF?Q1[ei2a3Hi!#@=$a!#4H$[!s%%f0n!v2'!sp1!vH20000i2b2N!&jl$b!sR$Vi2c5Am_or!s5$c!#RFBi2d5Am_df!s5$d!sUEe5Am_l!sU%e!sU+1!sU;f4Am_!#S-$f!sTEg4Am_!yi%g!sTEh4Am_I!s4$h!sTEi4Am_!#UT$i!sTEj4Am_Z!s4$j!sTEk4Am_N!s4$k!sTEl4Am_F!s4$l!sTEm4Am_C!s4$m!sT?2!sT$n4AmF!xj%ni2o3CS!&{y$o!xHEp3CS!#PY$p!sSEq3CS!#zU$q!u9Er3CZ!tU%r!sSEs3CZ!tU%s!sSEt3CZ!tU%t!sSEu3Csp!s3$u!sSEv3Fa!u&%v!sSEw3Fa!u&%w!sSEx3Fa!u&%x!sS'1!sS<y3DN!zs%y!sSEz3DN!zr%z!tUE{3DN!zC%{!sSE|3DZ!tU%|!tUE}3DS!t$%}!t$E~3DZ!sS%~!{DD303CN!w[$30i313CN!w;$31!znD323C!$&E$32!sS?!t5%34Cs!',3$33i344Cs!',O$34!t7E54Cs!'-3$35!sTE64Cs!'-o$36!vw?2!#bq&aQ6BQ16O1e!s5$!#C&$_g01GBQ15f2f1O3!sA%!#6E$!x}%Yo").
Qed.

  (** a store into the hole keeps LMEMA *)
  Lemma lmemA_hole : forall (w : iw) (M : word -> option byte) (a : Z) (bs : list byte),
    LMEMA v w M -> NF + 32 <= a -> a + Z.of_nat (length bs) <= NF + 36 -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v w (wbytes M (zw a) bs).
  Proof using C.
    intros w M a bs HM H1 H2 Hput.
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _).
    unfold IA_NFR in *.
    assert (AG : agree_out HOLEA M (wbytes M (zw a) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia |]. intros x Hx. unfold HOLEA. cbn [in_franges]. lia. }
    pose proof (la_map_N _ _ _ HM) as MN. unfold mapped, IA_NFR in MN.
    apply (lmemA_agree v w M _ HOLEA C HM AG ltac:(intros x Hx; apply wbytes_grows, Hx)).
    - apply (mem_inv_wbytes M a bs (la_inv _ _ _ HM)); [lia | lia |]. intros x Hx. apply MN. lia.
    - exact ia_rd_hole.
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact AG | | exact Stk].
      intros y Hy Hin. unfold HOLEA in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS NF 64 CS IA_CSTK y Am_N Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy).
    - exact Hput.
  Qed.

  (** a change inside the hole is one of MFRAMEA's *)
  Lemma mfA_hole : forall p (M M' : word -> option byte), agree_out HOLEA M M' ->
    (forall x : word, M x <> None -> M' x <> None) -> MFRAMEA v p p M M'.
  Proof.
    intros p M M' AG GR. split; [lia|]. split; [exact GR|].
    intros x X1 X2 X3 X4 X5 X6 X7 X8. apply AG. unfold HOLEA. cbn [in_franges]. lia.
  Qed.

  (** hbuf's shadow: one byte, 4, for its 4 addressable bytes *)
  Lemma hbuf_shz : forall w M n, LMEMA v w M -> 1 <= n <= 4 -> shz s6a_segs M (NF + 32) n.
  Proof using C.
    intros w M n HM Hn.
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & Hb & _).
    assert (E1 : Z.shiftr (NF + 32) 3 = Z.shiftr NF 3 + 4)
      by (rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (E2 : Z.shiftr (NF + 32 + n - 1) 3 = Z.shiftr NF 3 + 4)
      by (rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (EN : nshz (NF + 32) n = 1%nat).
    { unfold nshz. rewrite E1, E2. replace (Z.shiftr NF 3 + 4 - (Z.shiftr NF 3 + 4) + 1) with 1 by lia. reflexivity. }
    exists 4. split.
    - right. split; [lia|]. Z.div_mod_to_equations. lia.
    - unfold shz_bytes. rewrite EN. cbn [Nat.pred repeat app].
      unfold Arr.u8ro, Mem.bytes_at in *. destruct Hb as (B0 & B1 & B2).
      unfold shadow_of in *. rewrite E1.
      assert (L8 : length ia_hbuf_sh = 8%nat) by reflexivity. rewrite L8 in B1.
      split; [lia|]. split; [cbn [length Z.of_nat Pos.of_succ_nat] in *; lia|].
      intros i Hi. cbn [length] in Hi. assert (Ei : i = 0%nat) by lia. subst i.
      specialize (B2 4%nat ltac:(cbn; lia)).
      replace (Z.shiftr NF 3 + 4 + SHB + Z.of_nat 0) with (Z.shiftr NF 3 + SHB + Z.of_nat 4) by (cbn [Z.of_nat]; lia).
      rewrite B2. reflexivity.
  Qed.

  (** the crc tables' shadow is kept by a change to the client objects and the callees' stack *)
  Lemma ck_tabs_agreeA : forall (M M' : word -> option byte) (F : franges),
    (forall x, in_franges F x -> (FA <= x < sp) \/ (NF <= x < NF + 64) \/ (ZP <= x < ZP + 112) \/ (S <= x < S + 7176)
                                \/ in_franges (StackA.stk_out CSP IA_CSTK) x) ->
    agree_out F M M' -> ck_tabs_shz0 M -> ck_tabs_shz0 M'.
  Proof using C.
    intros M M' F HF HA (T1 & T2 & T3).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    assert (D : forall P len, 0 <= P -> 0 < len -> P + len <= AddrA.img_hi ->
                disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len H0 H1 H2 y Hy Hin. apply HF in Hin.
      pose proof (sh_img_below P len H0 H1 H2) as (B1 & B2).
      assert (AmP : amem_rng P len) by (unfold amem_rng, SHB; lia).
      assert (Mono : shadow_of HIGHMEM_LO <= shadow_of CS).
      { unfold shadow_of, HIGHMEM_LO, IA_CSTK in *. rewrite !Z.shiftr_div_pow2 by lia. apply Z.add_le_mono_r.
        apply Z.div_le_mono; lia. }
      destruct Hin as [Hin|[Hin|[Hin|[Hin|Hin]]]].
      - exact (no_shadow_inS FA (sp - FA) P len y AmFr AmP H1 ltac:(lia) Hy).
      - exact (no_shadow_inS NF 64 P len y Am_N AmP H1 Hin Hy).
      - exact (no_shadow_inS ZP 112 P len y Am_Z AmP H1 Hin Hy).
      - exact (no_shadow_inS S 7176 P len y Am_S AmP H1 Hin Hy).
      - unfold StackA.stk_out in Hin. cbn [in_franges] in Hin. unfold IA_CSTK, HIGHMEM_LO in *.
        destruct Hin as [Hin|[Hin|[]]]; lia. }
    split; [|split].
    - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrA.d_crc_table 1024 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
    - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrA.d_crc_braid_table 4096 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
    - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrA.d_x2n_table 128 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
  Qed.

  (** one store into a client object keeps the crc tables' shadow *)
  Lemma ck_tabs_w : forall (M : word -> option byte) (a : Z) (bs : list byte), ck_tabs_shz0 M ->
    0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (forall x, a <= x < a + Z.of_nat (length bs) ->
       (FA <= x < sp) \/ (NF <= x < NF + 64) \/ (ZP <= x < ZP + 112) \/ (S <= x < S + 7176)) ->
    ck_tabs_shz0 (wbytes M (zw a) bs).
  Proof using C.
    intros M a bs T H0 H1 Hin.
    apply (ck_tabs_agreeA M _ [(a, Z.of_nat (length bs))]); [| | exact T].
    - intros x Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[]].
      destruct (Hin x Hx) as [E|[E|[E|E]]]; [left | right; left | right; right; left | right; right; right; left];
        exact E.
    - apply agree_out_wbytes; [apply agree_out_refl | lia | lia |]. intros x Hx. cbn [in_franges]. lia.
  Qed.

  (** crc32(0, Z_NULL, 0) = 0 from a state at f_crc32 with ra and sp = CSP *)
  Lemma gz_crcnull_callA : forall (w : iw) (R1 : bvmap 5 word) (M : word -> option byte) (ret : Z),
    LMEMA v w M -> 0 <= ir_put (w_r w) <= NO -> ret_ok (zw ret) ->
    getr R1 1 = zw ret -> getr R1 2 = zw CSP -> getr R1 11 = zw 0 ->
    exists R2 M3,
      mstepsF s6a_segs RNG (mkst R1 (zw AddrA.f_crc32) M s6a_rom) (mkst R2 (zw ret) M3 s6a_rom)
      /\ getr R2 10 = zw 0 /\ getr R2 2 = zw CSP
      /\ (forall q : reg, reg_in q ck_clob6a = false -> getr R2 q = getr R1 q)
      /\ LMEMA v w M3 /\ (forall p, MFRAMEA v p p M M3)
      /\ (ck_tabs_shz0 M -> ck_tabs_shz0 M3).
  Proof using C FP.
    intros w R1 M ret HM Hput Hret G1 G2 G11.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    destruct (Ck6aNullF.crc32_null_run6aF_ok RNG M R1 CSP (zw ret)
                ltac:(unfold CRC_FR6A, IA_CSTK, HIGHMEM_LO in *; lia) ltac:(lia)
                ltac:(intros x Hx; apply (la_map_cs _ _ _ HM); unfold CRC_FR6A, IA_CSTK in *; lia)
                (la_inv _ _ _ HM)
                ltac:(unfold CRC_FR6A; exact (proj2 (stkk_split M CSP 18 Hm8 H16 ltac:(lia) Stk)))
                Hret G1 G2 G11
                ltac:(eapply rng_sub; [exact Rcs | unfold CRC_FR6A, IA_CSTK in *; lia
                                      | unfold CRC_FR6A, IA_CSTK in *; lia]))
      as (R2 & M3 & MS & A10 & A2 & FR & AG & GR & INV & STK).
    exists R2, M3. split; [exact MS|]. split; [exact A10|]. split; [exact A2|]. split; [exact FR|].
    split; [exact (lmemA_stk v w M M3 18 C HM ltac:(lia) AG GR INV STK Hput)|].
    split; [intros p; exact (mfA_stk v C p M M3 18 ltac:(lia) AG GR)|].
    intros T. apply (ck_tabs_agreeA M M3 (StackA.stk_out CSP CRC_FR6A)); [| exact AG | exact T].
    intros x Hx. right; right; right; right.
    exact (stkk_out_sub CSP 18 x Hm8 H16 ltac:(lia) Hx).
  Qed.

  (** crc32(ck, hbuf, n) over the bytes d at the hole, from a state at f_crc32 with ra, sp = CSP, a0 = ck,
      a1 = NF + 32, a2 = n *)
  Lemma gz_crc_callA : forall (w : iw) (R1 : bvmap 5 word) (M : word -> option byte) (d : list byte) (ret ck : Z),
    ck_tabs_shz0 M -> LMEMA v w M -> 0 <= ir_put (w_r w) <= NO -> ret_ok (zw ret) ->
    0 <= ck < 2 ^ 64 -> (1 <= length d <= 4)%nat ->
    rdn s6a_segs M (zw (NF + 32)) (length d) = Some d ->
    getr R1 1 = zw ret -> getr R1 2 = zw CSP -> getr R1 10 = zw ck -> getr R1 11 = zw (NF + 32) ->
    getr R1 12 = zw (Z.of_nat (length d)) ->
    exists R2 M3,
      mstepsF s6a_segs RNG (mkst R1 (zw AddrA.f_crc32) M s6a_rom) (mkst R2 (zw ret) M3 s6a_rom)
      /\ getr R2 10 = zw (icrc32_upd ck (map (fun b : byte => bv_unsigned b) d)) /\ getr R2 2 = zw CSP
      /\ (forall q : reg, reg_in q ck_clob6a = false -> getr R2 q = getr R1 q)
      /\ LMEMA v w M3 /\ (forall p, MFRAMEA v p p M M3) /\ ck_tabs_shz0 M3.
  Proof using C FP.
    intros w R1 M d ret ck T HM Hput Hret Hck Hlen Hrdn G1 G2 G10 G11 G12.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_d_NC v C) as DNC.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    unfold IA_NFR in *.
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    assert (RIs : rng RNG IMGSH6A_RLO IMGSH6A_RLEN).
    { pose proof (fa_shimg v RNG FP) as K. unfold nshz in K. rewrite Z2Nat.id in K by (compute; discriminate).
      unfold shadow_of, SHB in K. unfold IMGSH6A_RLO, IMGSH6A_RLEN. exact K. }
    assert (Hn : 1 <= Z.of_nat (length d) <= 4) by lia.
    assert (Esh : shadow_of (NF + 32) = NF / 2 ^ 3 + 2147450880 + 4).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. }
    assert (Ens : Z.of_nat (nshz (NF + 32) (Z.of_nat (length d))) = 1).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      Z.div_mod_to_equations. lia. }
    destruct (Ck6aProofF.crc32_run6aF_ok RNG M R1 ck (NF + 32) d CSP (zw ret) Hrdn Hck ltac:(lia) ltac:(lia)
                ltac:(unfold CRC_FR6A, IA_CSTK, HIGHMEM_LO in *; lia) ltac:(lia)
                ltac:(intros x Hx; apply (la_map_cs _ _ _ HM); unfold CRC_FR6A, IA_CSTK in *; lia)
                ltac:(unfold amem_rng in Am_N |- *; lia)
                ltac:(unfold CRC_FR6A, IA_CSTK in *; lia)
                (la_inv _ _ _ HM) (proj1 (la_rt _ _ _ HM)) T
                ltac:(unfold CRC_FR6A; exact (proj2 (stkk_split M CSP 18 Hm8 H16 ltac:(lia) Stk)))
                ltac:(intros _; exact (hbuf_shz w M _ HM Hn))
                Hret G1 G2 G10 G11 G12 Rimg RIs
                ltac:(eapply rng_sub; [exact Rcs | unfold CRC_FR6A, IA_CSTK in *; lia
                                      | unfold CRC_FR6A, IA_CSTK in *; lia])
                ltac:(eapply rng_sub; [exact Rnf | lia | lia])
                ltac:(intros _; rewrite Esh, Ens; eapply rng_sub; [exact Rns | lia | lia]))
      as (R2 & M3 & MS & A10 & A2 & FR & AG & GR & INV & STK).
    exists R2, M3. split; [exact MS|]. split; [exact A10|]. split; [exact A2|]. split; [exact FR|].
    split; [exact (lmemA_stk v w M M3 18 C HM ltac:(lia) AG GR INV STK Hput)|].
    split; [intros p; exact (mfA_stk v C p M M3 18 ltac:(lia) AG GR)|].
    apply (ck_tabs_agreeA M M3 (StackA.stk_out CSP CRC_FR6A)); [| exact AG | exact T].
    intros x Hx. right; right; right; right.
    exact (stkk_out_sub CSP 18 x Hm8 H16 ltac:(lia) Hx).
  Qed.
End K.
End FXG.
