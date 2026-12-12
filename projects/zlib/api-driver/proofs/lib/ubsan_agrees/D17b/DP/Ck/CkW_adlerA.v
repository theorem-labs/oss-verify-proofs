(*        (                ),           , on             's order: NOT THE ROW OWNER's EDITION; UNREAD. Edition
   s4-r0 over Orig/DP/Ck/CkW_adlerA.v                                  (round o15's bytes). ONE CHANGE, IN THREE
   PLACES; NO STATEMENT MOVES:
   l.36 / l.37 (lines of the base): `AMREF` and `AMREF2` are stated by their NAMES in the address table
   (AddrP.p_adler32_z__10c, AddrP.p_adler32_z__a8: the results of the two `auipc` of adler32_z) instead of the
   decimals       /      ; l.8: the Require of that table (on the same line, so no line of the base moves).
   At this image the two names ARE those numerals (Orig/DP/AddrP.v l.695-696:        ,        ; the notations are
   `only parsing`), so every term of the text is what it was. WHY: a decimal that is an auipc result is not seen
   by the address move (round p1 at the delivered image: `tmod_run`'s `ld_amag` red at l.732, 214 texts behind
   it); a name is carried by the address table of each image. *)
(* mmap-port CkW_adlerA (CK_P): checksum_fuzzer's S0Fuzz_adlerA moved to the dsl's plain image by                  , then to set 17 by                    ; do not edit by hand. *)
(* reloc_lits: moved to the unpatched link (          ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require SymR2P.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzAdlerLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Ck Require Import CkWBase CkWCode. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_CkW_adlerA () := KReplay.lz_vm "#$sKC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!t~=Z00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees5Hoare6ret_ok!t,,4Init5Logic2eq!t%Y8PropExec4getrK!uTD!vi>1Z!vb/!tk-4True01C!t'@4BvWf!sIA7Z_to_bv!ux83and00C56Stdlib6ZArith6BinInt1Z2le!u0@1!s`>tC=!vwU4D17b2DP2Ck:CkW_adlerA3FXG3ADL3rd1I!vJ=0!vf29Datatypes4list01I4!t|&9micromega:ZM!s1';!u9%!tx$!zN/!sr80K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp22K!urA1!sF<6option!xV8!ut35!t~I5!t~E3!x9<8B!t<&!sH6!{f-CZ!sT$Checker_soundK!#65:1!y0=bool!}B?!sF$1!tZA=!tZ0C!{x<4find!#43;3add!#8G9x!~@>!x-'!#8i`3rdnC:!#:UUWorldLSrc_zlib_checksum_fuzzer_dsl1M?loaded_segments!w4<3nat!{1>!sE$!{0E1!#6XA2!#9y@;bv_unsigned!vrW7FuzzMem7byte_atI!sjV6CatSim6msteps!#>5bmkstC9!shU3cks7CkModel?adler32_z_model!t`W<RefMemcpyLib8keeps_cs!#<ht8BA_range!uk[6CkWalk7lo16_le!vZc4lo16!tZchi!tZihi16!#6#9x01!z#`6regup!#58=mul!sC=pow!sC=ltb!sC=sub!v5dcsu!t0>lor!vR83and01K!~@e2!#MDH6bv_eqb!wl`7v_srliw!xYav_addi!sj`:step!tZ&;!~b`7CkWCode7W_1d230!sukF!su&!wb:?!s<2>!wr$!sE+8is_ecall!t]kD!t]%!#Q3=N00!#:{@5!yW$C!{276eq_ind!sB88!sB%_r!|1<6shift!sF>modulo!z3csll!z3a9!z3%lli!z2q4!z2q4!yJq4!y+A9bv_!#A#\!vz2!~v$!vzp8!vzq8!vzq8!{:dr!{:ir!{:sc!w>qc!w>qc!#HkWWalkTac>!vQ$bne_ft_pc!vVp4!#9vp4!#QTB2!vvp4!#K3ac_eq!#B#<eq!#BD<6eqb_eq!#VbH!#F$W5FuzzZ<mod_small_64!sm]9zc_eq_mod!zG_@getr_!#G_$s_hit!#WQ<prod!#WQ>!sF$1!t[_A!t[0miss!xz`8!|s$lbu!|mq!#<Yp4!#<Yp4!yh^7z!#G|e5v_lui!#C-Al!xFgu!#9ep4!#=}p4!#=}p!sum!uc%!#<Jp4!#<Jp4c!#pW?3!yT`7!{K%!#Q6`:!#EA'!#PJp5!#=Rp!sumD!su&!#3c[4sx32!vJq!#7/p5!#7/p54!#6Ebadd!#5}eadd!w<q!#5}p5!#5}p5!#L|dltu!sj`!#U8&t!#?]p5!#7Xp5!#7Xp5c!{Tcsub!{Tfsub!w<p6!#76p6!#76p60!#3jcn!#3jgn!#3jp6!#8$p6!#8$p64!#F\;4l!v%t!#6mp6!#6mp6!#Elp6!#5:p6!#5:p6!#ZEp7!#3ap7!#3ap7!#3aW<FuzzAdlerLib;csub_nonnegK!$-??!$8[/2!#YwC5Psatz06!sOK2!tLN!$6CF3!xvq!#5Cp7!#5Cp!sum!uc%!#4}p7!#4}p7!#4}p7!#4}p7!#4}p7!#4}p8!#4}p8!#4}p!sum!uc%!}jq8!}jq8!}jq8!}jq8!}jq8!#OX`4v_or!#\>`step_or!w:q!#3Ap8!#3Ap8!#uRXSeq!#Sk%jalr!si_<!w:$jalr_x!~8q9!#4up9!#4up90!$7Re!#ti]5z!|=[!#DH/>csub16_machine!t^]6z!#^e[!t_0<land_negflag!t]b!#SXX!#q8+!$3%Z!tQ,!#YAY!|k'9getr_zero!u?c!#_0X!w`1csub!y?ilu!vv^8z!#mM]!#~6%!si'!wg[!zq2o!|Pg;z!$1w$!$#-Z!tb1hi!tbg8!tb&w!$K:aA!yR$sltu_shift!$L3c9!sw+!sob!$QD$_len1_path!$@C75proj2!~$XFuzzLib6lkeep!$%{W!$RJ/<callee_sav!$VR]Lib?!$S;&_!th]!sr':!si%_up!ta`;!sm&ref!$Ukd?not_in_regs_dec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler_fold csub lo16 hi16 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FuzzMem.byte_at.
Section FXG. Context {fx : FPState}.

Definition KA : list reg := [1; 3; 4; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

Definition LD : list reg := [1; 2; 3; 4; 7; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Definition LS : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 12; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Definition LT : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 12; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Definition LM : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Definition LR : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Definition LE : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28]%bv.

Definition LB : list reg := [1; 2; 3; 4; 5; 6; 7; 10; 11; 12; 15; 16; 17; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29]%bv.

Definition AMREF : Z := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.AddrP.p_adler32_z__10c.   (*                       Orig test:         =         + 248, the auipc a0,-12 at adler32_z+0xbc (patched       at want_def+0x25c); ld imm -248 *)
Definition AMREF2 : Z := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.AddrP.p_adler32_z__a8.  (*                       Orig test:         =         + 148, the auipc a2,-12 at adler32_z+0x58 (patched      ); ld imm -148 *)

Section ADL.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FuzzMem.byte_at RSEGS m).
  #[local] Abbreviation BS := (bytes_at RSEGS m).

  Lemma rd1 : forall a, adr0 <= a < adr0 + len0 ->
    exists b : byte, rdn RSEGS m (Z_to_bv 64 a) 1 = Some [b] /\ Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (BA a).
  Proof.
    intros a Ha. destruct (Hrd (a - adr0) ltac:(lia)) as [b Hb].
    replace (adr0 + (a - adr0)) with a in Hb by lia.
    exists b. split; [exact Hb | apply (rdn_byte_at_v RSEGS), Hb].
  Qed.

  Lemma BA_range : forall a, 0 <= BA a < 256.
  Proof. intros. apply byte_at_range. Qed.

  Lemma rd_amagic : rdn RSEGS m (Z_to_bv 64 AMAG) 8 = Some amag_bs.
  Proof. apply rd_amag. exact Himg. Qed.

  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].

  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].

  Ltac lbu_pl F D Hb Eb :=
    chain_step;
    [ reflexivity
    | eapply step_lbu; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hb with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hb ]
    | step_simpl; gres; rewrite Eb ].

  Ltac ld_amag F D :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := Z_to_bv 64 4223091239536077);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with AMAG by (unfold AMAG, AMREF, AMREF2; lia) end;
        exact rd_amagic
      | exact amag_bs_v ]
    | step_simpl; gres ].

  Lemma a1_run : forall regs (retw : word) (a : Z),
    ret_ok retw -> getr regs 1 = retw ->
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 1 ->
    0 <= a < two64 -> 1 <= len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x0)%Z)) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a [BA adr0])
      /\ keeps_cs regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_CkW_adlerA ()) [] "#,n~p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LS1>g003jf1O1g004kS1?!sB%5ES1@f3g006GS1AQ!tI$6jS1B!t4$g007HS1Cg007dS1DQ15Q!sA&O2dO3S1EO2f2O3Q!sw$Q1@f4Q!sm$!sM$2Q!uF%FO1S1GQ1CQ!si&G!sd&HO2g008GS1IQ1;f2O!sq05!sq-1!sq$O1S1J!sn-J!sn&KO2Q!si$p,4adr0O2S1L!sq/6!td12!sw$!ve&MO1S1NO1S1O!t%-O!t%&P!t%'!uo,S1QO3g008mS1Rg009HS1Sg009dS1Tf5!uJ$:BS1Uf!t?/!s%~!s%p:!v4%VO1!s$1S1W!s93!sI5X!sIC!s$ES1YO2O2Q1S!w8'p,4len0!vv%^!xQ&Q!zT$<4S1ZQ1>Q!{H$<PS1[g00=0S1\!z|$=\S1]Q!s3&><S1^!sP%>ZS1_Q1>f2O2f1g00?8S1`Q1>O1O4S1ag00?VS1b!s8$g00@4S1cg00@XS1d!s;'ACS1eg00AbS1fQ1fg00BBS1gg00BbS1hQ!sQ&Q1eQ!sG$Q!sB$CFS1i!tU%D1S1j!u5$!yr,kg00DTS1lg00E;S1m!sF$2!sF+nO4g00E^S1oO7g00F>S1pQ1f!ta$F`S1q!tF7Q!t]9Q!tX$Q!t3&3O2S1rQ1lQ1rO4Q1oO7!s^Brg00GDS1sg00GkS1t!s<%Q1nO3S1u!sk&O7O8g00HN!sq,gO2S1vg00I0f0f2g00IbS1wg00J<S1xg00J\S1yO2S1z!}}$xg00K<f0f!y2$yO3dg00Kh!t>$Tf1O3O4S1{i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4!yl%!zE-f1O2Q1RQ1Sf!s2&U!yQ$LGS1|f1f2O!s$$pB1000pB1123!s+$4f0!{$&!zy&f2O3i257__arith!tY$5i26;liafast_de!t}%6!{Y$LdS1}Q!#8[%8O1S1~O1S20Q20!t]$?g00M>S21Q1]Q20O1S22O1S23g00M`S24g00NaS25p,1mQ1Lg00PJS26g00PiS27!{Y$28g00QHS29Q22g00QjS2:Q20f0Q1[!s|&;O3!#7G-IQ1;g00RJS2<Q1~f0!}m%!s=&S4Q!t@%!#79&3S2=O2S2>O3O2S2?i271b!w1$7S2@O2Q1}Q20Q2@Q1}Q1=!s%$Rg00T8S2AQ25g00U<S2Bp,2fxf<Q1A!#7;&!#4l-1!s%$!s82!sD2!#8F$2CO1S2D!#4#,2EO1S2F!s4'GO1S2H!sD,IQ1CO3S2J!uL%3romO5Q!t_'0f;!s>/O3!wb%!#9v%0!#9v&G!sk&KO2S2L!vL+V>S2Mf:Q2:Q1>Q2=Q1[!#4;$3S2N!yn$3g00WNS2Of<!w0%O2i281r!v`$8O2f!x~$2?!tE&23Q28Q!x<$Q!x7%1Q!x/7Q!x&%1!x&$2>O3!wD/Q!w?$!uY+@Q!ur<?!ur;!uZ'Q2Mf>Q!uB'Q2Of@!u='!u8-!u/83!u/?4!u/+g00XX!z''1!}_%Q1TQ!z4%PQ1U!vv$BQ1VO1S2QO2S2R!|o$Z3fA!sX-g00[:S2SfAO!~D$SQ!s2%!#?n&!s%F!yr%T!yR,U!s1,!#<G'S2WO1S2XO2!tT$\?fB!tT1]FS2YfB!tT+!s2$Q!sW+^K!wo;F!wo=E!woGD!wo&S2Z!wr%F!wr1g00^eS2[Q!s%dfE!#Cj0MO1S2\O1S2]!|7&^!te'YfCO1O2S2_O3S2`!s^,2DO1S2a!sV&b!|b+_iS2cfCg00`FS2d!#31&!~\&e!#3A,N!wW'fO2S2g!uq%hO3S2iQ2KQ1QO3S2jQ!t&'Q2S!tZ'kO3S2lQ2K!zA$S2m!te'J!t]&n!#Dk,!x]$oO2S2pO3S2q!sR'O!sR&r!sR-2!s%R1!s%~11Q2!#D&C!s$'S2s!sKE!s$1S2t!s3/uO2S2vO3S2wQ!v^0!uf-!|T'S2x!s,%yO2S2zO3S2{Q!vg0!u;/!t50|O2S2}O3S2~!xS$!sX%|!xK&!#3=$30O2S31O3S32!xm,1x!#CD$`cS33Q2yQ!sM%4!#>g&Q1Tn010!s#$20000S35O2S36O3S37Q!za-a@S38Q1TQ35!z3$39O3S3:!u8-xQ1>Q34Q2|Q1Ti291cn01129!t%$10!tG$;O3S3<!tn-B!yJU!sVF!xGU!s$'S3=O1S3>O2S3?O3S3@!w8+g00a]S3AQ30O1S3BO2S3CO3S3DQ!~Y+1|Q3B!~_,3EO2S3FO3S3G!y7-!vH%!wV%!sH$H!wV>IO2S3JO3S3K!t6,2cQ3EQ2dQ!~{&9O1S3LO2S3MO2S3NO2S3OO3S3P!tE,!x,&I!x,%QO3S3R!wP<3=!v2/SO2S3TO3S3U!u=4HQ3S!u,%!xZ2VO3S3W!sV,2cQ3AQ3EO1Q!tt%XO2S3YO3S3Z!w'/bbS3[Q3XQ3B!ty%\O3S3]g00c?S3^!#971E!#971S3_!sB'Q3]fD!sB1`!#@{0Q3]Q2KO2S3a!ts'MfCQ2!v^$bO2O3S3cQ2OfEQ3]O2S3dO2g00cZS3eQ25Q!t:-1xQ1=g00d^S3fQ1!#Ug&2]!#TW+2]!#TW$3g!#6M&T!#Tt,T!sC&hO3S3ifE!#9i$3gg00eKS3jQ1@fEQ1HO2Q2<!t/,3L!sj,3L!sj&k!#@J$!ya01g00fPS3l!#Ee%2I!s_';Q2I!s_&m!xv$7O1S3nO2S3o!#=2/3`Q1wQ21Q1<O1S3pQ1p!s1$O2S3qg00gT!v&%25fEQ3m!sb,g00h\S3rQ3gQ1HQ3kg00ikQ1w!#MC$k:S3sQ3rO1!v}$l:O=g00mIS3tQ16f0O1Q16f1!#?Y%?Q16f2O1f1f0!#BG%>Q2<f3f2!v:$f3f1!x%%u!#LO$!sI,2f1!sI%2f0!#C+'6f3O1!sA$3!sV%S3vQ3u!sB&4O1!t$$!sB&g00mgf2!tJ%f0n20!w&'1!}f$000i2:2b!#?e$:i2;2b!#Nr$;i2<1n!s1$<S3wQ!uR43vpB112:!s+$;!s+$<S3xf0!|{$!#Ja11Q!#If,3y!#=,$3zQ3lQ2JQ!x'%{!w#$>Q3yO2!uz+!~h$z!y[&;Q3{O2O3dO4i2=1HpB212=!|,'!tA$!t&$!y=&3y!y=&|Q3oO3g00nKS3}Q1<Q3zQ1<!}Q1Q2[fGQ2^Q!zz%G!|x&~!z}5O3!zn%f0!#D96!#C2U!s%5!tX%!~B&YfE!zs$40O3S41!#Ad,cfEQ!#B4%42O3S43!#B4&!#B1/!se$O3!#B'&Q2nQ2pO3Q2rQ2v!s6&z!s6&}!sN%!#8n'!se%!#=K$44!sm%b!#8h544O2S45!#8h<46!sc1!#8-$!s<$!s>$!#=/045!#=/$!#7N2!sh%3?!tt/3AQ44O1S47!sF%!#:|,47!v]-8!sE%!#:v648O2S49!u4>:!t&12cQ48Q3M!u4'!#:T0!sT$!tz'T!tC549!#9|8!sP/!#9v$48!#9v&4;!x2'!t8&[Q4;Q!uj$2O3fF!#90/4<O3!#UX$g00ngS4=!#OE'fDO2S4>!{f?f0Q3L!t<$3z!{I0!s},Q!sx-g00oES4?g00oeS4@fD!vf$XO1S4AO2!sr$S4BO2!tB<f0!t:D>Q2YfDO1!s0$!u-8!uT%0O2S4C!su9i2>1z!sz$>Q!#;X$!sj-F!}$0D!|A%S4D!so3!#<0/Q!#<'/a!#<',a!#4&$4EQ3hO3S4FQ4DQ2[Q4DQ4Eg010ES4GQ1@Q4D!#;l+0!#Nf$4HQ1AQ4HQ2f!sx&!s2$!sx&IO2S4JO!#;w3Q3lQ3|!#6K$4K!#4Iy4D!#4,/D!#4,%O!#4#8D!#4#`D!#4#'LO!#4#<!yt$M!}q>NO!#4#6N!#4#9M!#4#PLO1S4OO!#4#3O!y\+S4PO!#4#<PO2S4Q!u4>RO!#4#3P!#4#<R!#4#AQ!#4#KP!#4#'SO!#4#3SQ!uj$2S4TO3S4U!#XL0Q3qg011IS4V!#B@&Q4DQ3|!#BA-12PS4WQ4EQ1HQ4Ig013_!#BA$Q3sQ4W!#B<$14nO=Q3wQ!#?@:!#?C$GO1S4!#p1'S4Y!#?H$4Z!{{$z!{{&[!#?H%4Y!#?H14Z!#?H'4[O!#?H$!#?C5!s}$!#?C%4Y!}E&\Q4KO3Q!#?>$4Z!#5:6Q2[fH!#3e/F!y/%]O3S4^Q2bQ!~j&^Q2K!tY%!~b1O3O2S4_O!#?\~!tW%!~9+F!#?@'`O3S4a!#ZN'4b!~B0F!~BaF!~B+c!~B>cO2S4d!|4>e!~B8e!~B:d!~BQcO1S4f!~B5f!x9-g!~B>gO2S4h!u4>i!~B5g!~B=i!~BBh!~BLg!~B+j!~B5jQ!uj$2O3fG!#?C0k!#>D13~!{\8!{@'f0Q!zy%Q4Z!#=&0k!#?56fEO2S4l!syC2f!syH42!so=f0!sg@!#>a04!sQ4!#>H7H!#>-%mQ43!t7$3!s:$l!~=$3Q3hO2g016=S4nQ10Q1NO1S4o!~J$o!y8,!#>3$!s7+!#3q%pO!#S-21!#>5$4\!#58%q!#A&1!#70$6e!#7,+3Q4\!#7,/7lS4r!u-%Q4pg019;!#7,,!#RC%1:J!#7,@1Q!#6}-s!#6}%t!tk$Z!tk&u!#6}&s!#6}2t!#6}+uO!#6}<s!#6},s!v2&vQ4q!#6}+t!#6}9Q2[fI!#7$/G!}m%w!#3<-2cfGQ2!}d$xO2S4yO3S4zQ2K!x-'z!#XX-O3S4{O2Q4nQ!x/6!#7X$|O!#7X{!tg%!#78$}!#78/!uQ&~O3S50!#7>ZG!#7>&51O!#7>;51O2S52!#50<53O!#7>553!#7>852!#7>O51O1S54O!#7>254!xO,55O!#7>;55O2S56!u4>!#P_12cQ55!#7>;57!#7>@56!#7>J55!#7>&5!#Qj%!#7>,58Q!uj$2O3fH!#7>/59!#6M2@fHQ4{O2S5:!#5\8!{C&f0Q!zi%Q4t!zj0!sy,S5;!#7K-Q1TO2S5<Q!s=3|!|'$!#4e&!#OZ8!tF%!#6|$!t>;!#6|2b!sQ3!#6|04FQ4b!t%$b!#Mv$;YS5=!}k$bQ4EO2Q!#MI3!#6:&v!#4M$5>!#8V1!#6:$<]!#6:+bQ4v!#6:/=dS5?Q4E!s%$Ig01?3!#6:+5?!#6:%@B!#FAC!#FJ-FO1S5@O1S5AO1S5BO1S5C!#6Z'5D!#4%$5E!u3$t!u3&F!#6Z%5D!#6Z15E!#6Z'5F!#6Z<!s}$!#6Z%5DO2dO3Q5>!#6W'5E!#6W<Q2[fJ!#6Z/HO!#3:12cfH!#P83S5GQ2bQ!wl%!s2$O2Q!#Fb{!t;%!t]&S!tq'S5H!#5w&S5I!#5zRH!#5z'JO!#5z<JO2S5K!#3l=!#R;1!#3T%L!#5z9K!#5zPJO1S5MO!#5z3M!wo+S5NO!#5z<NO2S5O!u4>PO!#5z3N!#5z<P!#5zAO!#5zKN!#5z'QO!#5z3QQ5!tP&fI!#5z0R!#DN2y!{@8!zZ'!#F:+5!#RA0!so4!tK%4?Q4@Q4xQ1YO2Q2fO2S5S!#5\9!t2$f0!t&D>!#<~&!#^95!tw&4C!sl>!#^'250!sQ3!s@-!#C_4!#4'-T!#3+,!#r`%5U!#7h1!#66$AQ!#66'!t>2g01B\Q1PQ1H!t<$0Q2\O1S5V!tD01F!tD,W!tD&5VQ5W!#4J%Ug01C!#qJ'1E:O2S5Xg01EZ!#;D+IQ2rO2S5Y!s6$!$@:$1FiS5Zf0Q1@Q!~\$O!$@F&!x=1Q!sZ+Q5ZQ1@fJ!ss$f0!sTEf0Q1Q!sM5xg01GkS5[Q4@!|_,YO2S5\Q5\O2!{k$?Q1xf0!sb3!$E_'!s1$!t6%[f0!t\1!$AM$>!#s}&!sI$1!sI+!#8e$!#s@$S5]!#ss-!#tJ,!s[$!#t#$!s~%1!~D$^Q5]!sF,3!$Cr'!#sm&1HH!t9%!#sk:?1m!tr$?!s+$<!tx&5^pB1!s;$112<f0!u\,!#Lx,ZQ1[Q1\O1Q!$JP%Q!$J/%Q!$I}%!$G1Akg01HhS5_Q1k!$Gc'vQ1{!$Eb$!$EV$!$EM$!#<%%!tT2O3f0!$D:&@7!$D:%!s7$@O3!#<;%5\g01IO!u/S!$J1V!$K^$TO2S5`Q1l!uL/!u~AQ1s!sd'!z4$a!$I|'!v-=!$=C&!#CY'Q1U!z{0O2!v;'!v0&2O6!|@$Q!{k$g01JV!vo4!sJ$YfBO6!}=$0!}=$g01KZS5bfIQ2:g01LgQ16Q15O1S5cQ1<O2S5dg01MGS5eQ!s9$Q2bQ4~O4Q2:Q5dQ!s=,KQ1QO4S5f!s@4bQ4y!sW6^Q4wO4Q1[Q5dO1S5gO3O3O3S5hO3S5!$9d%Q5XQ1wQ3pQ29!~U%O2O2O6!u=,r!u=$MgS5jfIQ5iQ2rQ3qO4O6!#D0-3lQ5E!#C@%k!#B`&!#Pb%5l!#CQ&T!#CQ2k!#CQ+lO!#CQ-O@!#815l!#GU=!#WS'4{O3!u/$[Q50Q1H!#<R&<Q1~f<!#Vn:5l!u3&m!#8J7O5!#8J/l!#8J/P;!t5$K!#S8&T!#X<,!#9I&nf<g01QJQ5Xg01RY!#7x/!tG$o!#6n%23Q2!$L>&!#L7%!#T=-T!#}E'Q26Q!$Mh$!$FA/=!$FA%S5p!#7y2L!t1<1T!sv0!sa5!#BD%!$X_'!}b$q!#>E$!sx2f0!sp9!#3F%>!#3I4_Q1>f1O2S5r!#5WIrQ5_Q!$UX'5`O3!#5]A!tR$3!#9a&>f0Q1|!un&O!$SA$3f!$S:&O1!~\-6!sW%!uo'5!#Z9&!s8+!sy%!vq04C!wb:>!$J}'!#:|$f9Q5qf0O6!#6q%3l!wk$T!}%$ShS5s!w7/O6Q5ofC!}Q,nO2Q!}L+n!}L&O?!#msC!#N@$!$@0'S5u!}_&vQ5m!}b'u!}b3v!}b,mO!#N5<u!#B/,u!{d&wQ5m!#N8+vQ!#N8>Q2[f!$;o-YfI!#N;5I!#wM@!sY&S5x!#Gl+!~`%>!#Gk%!#NNq!t7%!#],-S5y!#N4JI!#N4'zO!#N4<zO2S5{!#K~=|O!#N46|!#N49{!#N4PzO1S5}O!#N43}!wh+S5~O!#N4<~O2S60!u4=61O!#N43~!#N4;!sT$!#N4=60!#N4K~!#N4&6!ye,!t8%[Q62Q!uj$2O3f!$@3063!#5x12!$,V7!y-%!#M$$v!z00!sg-!#;/1I!sQ3!#;/7K!#k\$64Q5I!t7$IQ1Kg01TjS65g01UmS66Q!#kY%2!#KC%S67Q1AQ67!$?\+!s2$!}]%68O2Q1OO2O1!#;i7w!#;i$69!#NS1!#;i$VMS6:!#;l+IQ5w!#;l/WSS6;Q1KQ68g01Xb!#\E+6;!#\E%Z1O<!#kY@!#4c,6<!#4c$6=!tk$!#^2%6>!#4n%6<!#4n16=!#4n'6>O!#4n;!s}$!#4n%6<!v7&?Q69!#4n'6=!#4nBQ2[fL!#4q/J!#4q5J!#4q@!sY+!#Zk%6@Q2nQ65Q!xE%!x81O3!x%-!#52o!tE%!#\2-S6A!#5#BJ!#5#&6B!#5#<6BO2S6C!~q>D!#5#6!s<$!#5#56C!#5#O6BO1S6E!#5#36E!wv+S6F!#5#<6FO2S6G!u4>H!#5#36F!#5#<H!#5#AG!#5#J6F!#5#'I!#5#4IQ!uj$2O3f!$5g/S6J!#Cy74@Q66!yz$OO2S6K!#M7%!{h8!yA$f0O3Q6=!#5B0J!#5B:y!sQ3!#5B7P!#5B%LQ5yQ2[Q5yQ1P!{q61!$ZW1!$\7,S6M!#5G+6M!~6&N!#5G?6?!#3Z%O!#7`1Q3qQ!#5B-yQ6?!#5B/[@S6P!tr$Ng01\O!#5B,P!#5B%]^!#5B@!#5H'AO1S6QO1S6R!uC,S!#5R%T!tv$=!tv&U!#5R&S!#5R2T!#5R+U!#5R=S!#5R,S!vB&VQ6O!#5R+T!#5REQ2[fM!#5U/K!|]%WO!#5X0K!$0_&6XO!#5[8!s_&YO3!#B=36ZQ2r!xs6!xW$!#5fy!tB%!#5[$[!#5[&S6\!#5^:K!#5^']!#5^=]O2S6^!#3P=_!#5^7_!#5^9^!#5^P]O1S6`!#5^4`!x#-a!#5^=aO2S6b!u4>c!#5^4a!#5^<c!#5^Ab!#5^Ka!#5^'d!#5^4dQ!uj$2O3fL!#5^0e!#5^<g01^mS6f!$`=$6g!#5k%h!#5k?ZQ2r!#5k$T!#3M0e!#5k96A!sQ3!#5k064Q6A!t%$A!#Cy$_KS6iQ1@!s7%!$'F5!#5j-U!#5j-j!#WP+6j!~N&!$\i4!#5e&V!#3m%!#Y}06J!#D-$`PS6m!#5j'6AQ6V!#5j/aXS6nQ1KQ1KQ6kg01bg!#5m,n!#5m%d6!$0dB!#5]-o!#5]%p!tn$T!tn&q!#5]&o!#5]2p!#5]+q!#5]=o!#5],o!v5&rQ6l!#5]+p!#5]HQ2[fN!#5`/L!|_%sO!#5`0L!#5`'tO!#5`8!s_&uO!#5`3!#4A+vQ2nQ!xy&v!#Uu$!xy/!x]$O3O2S6wO!#Rbl!tE%!#5`$x!#5`&S6y!#5c2L!#5c'!#RD=6zO2S6!#RD=6!#RD76!#RD96!#RDP6zO1S6!#RD46}!x&-!#RD=6~O2S7!#RD=7!#RD46!#RD<7!#RDA7!#RDK6!#RD'7!#RD472Q6!#RD&M!#5c/7!#RD3!{_9!z8'f0Q!yq%Q6p!yr0!so4!tK$g01eES74Q4@Q38Q2oQ3LO2Q4AO2O1!#6N:v!#E;'!t1<!#6N1\!sQ3!#6N1LQ6\!t%$\Q1P!|N'\Q1P!#6I42TO1S75!#65+75!~~%76!#65;r!#4E$77!#8M1Q3qQ!#60-\Q6r!#60/fDS78Q1PQ1PQ76g01gS!#60+78!#60%hb!$OuE6QO1S79!#68'7:!#68$7;!tq$p!tq&<!#68%7:!#6817;!#68'7<!#68<!s}$!#68%7:!v8&=Q77!#68'7;!#68KQ2[fO!#6;/M!}7$7>O!#6;0M!#6;&7!~-'!#6;2!s_&@O!#6;;!#4q'7AQ2r!xs&!s2$!xs2!xk$O3O2S7B!#6Cj!tB%2}O3S7C!#652M!#65&7DO2S7EO3S7F!#6;8!sH%!#QJ=7H!#6;67H!#6;87G!#6;O7DO1S7I!#6;37I!x&-J!#6;<7JO2S7!$2u=7L!#6;37J!#6;<L!#6;AK!#6;J7J!#6;'M!#6;4MQ!uj$2O3fN!#6;0N!#6;2!#io8!z0'f0Q!yi%Q7!%=5/Q!so4!tK%!#66$1|Q2uQ75!#66B!t4$f0!t+@!#661y!sQ3!#6604mQ6yQ2[Q6yQ1Hg01j1S7OQ1@Q6y!$?G$!s1%1H!#5q:7!#Qo%7P!#7p1!#E$$k4S7!$0B+6yQ7=!#5v/l:S7RQ1H!$^p$g01mI!#5v,R!#5v%nX!#E$B!#5n-!#S_%7T!tn$;!tn&!#S_&7!#S_27!#S_+7!#S_=7!#S_,7!#S_%7VQ7P!#5n+T!#5nNQ2[fP!#5q/N!|m%!#Sh2N!#5q'!#Sh:!s_&!#Sh5Q!#n|9S7ZQ2KQ!xY%7Z!$@4$!s1&KO2S7[!#5ng7Z!#5`2N!#5`'\O2S7]O3S7^!#5`9!sH$_!#3R=`O2S7aO3S7b!#5f3`!#5f9_!#5fP\O1S7c!#5f4c!ww-d!#5f=dO2S7e!u:>f!#5f4d!#5f<f!#5fAe!#5fKd!#5f'g!#5f4gQ7!#Tr%f!#^v/S7h!#4u17@!#4X8!yu&f0Q!ya%Q7!#Rm0!so4!#q29!zf+7Y!%+\%!soC7E!so=!#6:$!sg<!#6:07F!sQ3!#6:1FQ7F!t%$F!$N[$ogS7!#?Z$F!#Tr$!s1&!#6:<!#T<%7j!#7t1Q3qg020kS7k!#6:'7FQ7!#T</222S7lQ4EQ1KQ1Hg023A!#6:,l!#6:$24P!$NfI1Q5@O1S7mO1S7nO1S7o!#6R+p!#6R%q!u-$!#TT%7r!#6R&p!#6R2q!#6R+r!#6R=p!#6R,p!#6R%sQ7j!#6R+q!#6RQQ2[fQ!#6U/O!}\%tO!#6U0O!#6U'!#T>%!#6U3!s_&vO!#6UK!#5D2O!#5D'wO2S7xO3S7yQ2bQ!y>&y!#U7$!s1&KO2S7z!#6wd!t1%!#4;5!tS$!#TF=7|O2S7}O3S7~!#6O3|!vK$80O3S81!#6U3!#TRP7wO1S82!#6U382!ww,83!#6U<83O2S8!%G#=85!#6U383!#6U;!sT$!#6U=84!#6UJ83!#6U&86!#6U386Q!uj$2O3f!#Ad/S87!#5d2!%707!xH&7if0Q!y?%Q7!$j:0!so47]!so@Q2zf0O2S88!srGa!sr=!#6X$!sg<!#6X1b!sQ3!#6X4b!t%$!$^5$25_S89!|5$bQ3h!|@&!$^@$!#6X9s!#4P$8:!#8:1!#6X$6bS8;!#6X+bQ7s!#6X/7hS8<Q4EQ3h!tO%97!#6X+8<!#6X%:F!#ElC!#6@+8=!#6@$8>!tn$q!tn&?!#6@%8=!#6@18>!#6@'8?!#6@<!s}$!#6@%8=!#6@$8@Q8:!#6@'8>!#6@TQ2[fR!#6C/P!}J%AO!#6C0P!#6C&8BO!#6C8!s_&CO!#6C[P!#6C&8DO2S8E!t//!~s0!sE$F!~s>GO2S8HO3S8IQ2bQ!yi%8IQ4{!yi%!s=$O2S8J!#7'a!t-%!#3i/!tJ$KO2S8LO3S8M!#6@28F!#6@6S8NO2O3S8O!#6F78DO1S8P!#6F4P!wz-Q!#6F=QO2S8R!vQ>S!#6F4Q!#6F<S!#6FAR!#6FKQ!#6F'T!#6F4TQ8!$_X%fQ!#6F0U!#Sl2@fQ!$mB$8V!{m8!xx'f0Q!xd%Q8!$jP0!sy47}!so@Q1@fR!tA$!#F-%!svC5<!tgDH!soH80!so=f0!sg@!#7E081!sQ3!#7E06LQ81!t%$1Q1Pg02;US8W!|O$1!#V3'!sB$!#7E:8@!#5U%X!#9#1!#7E$<XS8Y!#7E'81Q8@!#7E/=^S8ZQ1PQ4E!tO%>m!#7E,Z!#7E%@<!#e'E7nO1S8[!#7M+\!#7M%]!tv$>!tv&^!#7M&\!#7M2]!#7M+^!#7M=\!#7M,\!#7M%_Q8X!#7M+]!#7MWQ2[fS!#7P/QO!$9]4Q!$9]@!sY+!#7GXQ!#7G'`!tH1!#3q/`O2S8a!#3q=b!sc1!#3Y%b!#9U$cO3S8dQ2rQ!z$&d!#WZ'!s=$O2S8eO!#7\]!t'%!#4\/a!#FRBS8f!#750`O1S8!#SV%!#75-g!w_+S8hO!#75<hO2S8i!vB>jO!#753h!#75<j!#75Ai!#75Kh!#75'kO!#753kQ8!yt&fR!#750l!#4Q2L!#4Q8!xG&f0Q!x3%Q8]!~w1!so32}!so@Q8c!#6|&!soB!u<$g02AKS8mQ8KQ2|O!$+5:!t+$!#6H$!s|@>Q8NQ!$o<6!tm%4C!sh>!$o<28O!sQ3!#GQ38O!t&$OQ4E!$;V9!%k?R!%y?'!s$=S8n!$<:+8n!#5$%oO!$<:>8_!#6L%!#wp08U!$<:18OQ8_!#8?/AiS8qQ4EQ8og02C8!#8<,q!#8<%DG!$JVB!#84-r!#84%s!tf$]!tf&t!#84&r!#842s!#84+tO!#84<r!#84,r!v2&uQ8p!#84+s!#84ZQ2[fT!#87/R!#3V$vO!#8:0R!#Ha'wO!#8=8!s_&xO!#8@[R!#8@'yO2S8zO!#8C:!sE$!#Vp=8|O2S8}O!#8F4!#Vm%~O!#fA38!#Vj7S90O2S91O3S92Q2b!{q6!zq$!$>Td!t,%3?O3S9!#H]1yO1S94O2S95O3S96!#8T/94!w|,97!#8T<97O2S98!vS=99!#8T397!#8T;!sT$!#8T=98!#8TJ97!#8T&9:!#8T39:Q9!%7#&S!#8T/9;!#6r6!$Jt%6fQ11Q2xO1S9<O1!$<<$9=!$<<>!wF$!#7,$s!x,0!t7-!#6C1f!sQ3!#6C1mQ8fQ2[Q8fQ1H!#o|%!s2$!#?H%f!#FJ>u!#3D$9!#H+1lQ3qQ!#uR,8fQ8u!#5+/EVS9?Q1H!s%$Pg02Fe!#5/+9!%5~%2H4!#f>F1Q7mO1S9@O1S9A!#5?'9B!#5?$9C!ty$!#Xd%9D!#5?%9B!#5?19C!#5?'9D!#5?<!s}$!#5?%9B!#5?$9EQ9!%5q+9C!#5?]Q2[fU!#5B/S!|D%FO!#5B0S!#5B&9GO!#5B8!s_&HO!#5B[S!#5B&9IO2S9JO!#5B9!sE%!$%1=9LO2S9MO!#5B39L!u:%NO!#5B39!%5-9S9OO!#E]+9PQ!#ws'!s2$!zu%9P!#G?$9QO!#G?W!s}%!#54'9IO1S9RO2S9SO3S9T!#540R!wn-UO2S9VO!#57:!sE$W!vH>X!#574U!#57<X!#57AW!#57KU!#57'Y!#574YQ9!%a~%f!#ru/S9Z!#Fe2!#f<8!wm'f0Q!wY%Q9C!#4o0!so391!so@Q9J!#Fe%!soC!wm+8yQ90!#6Y<P!#u{&!sw<S9[!tk'5Q9[!#6h196!s`3!#6h03iQ96!t8$6Q3g!zq'6!#6h'!s=$!#6h:9!%#C%9\!#8E1!#6h196Q9!%6X/2ICS9]!&$F&gg02JR!#6h,]!#6h%Ka!#fNB!#6X-^!#6X%_!ti$C!ti&`!#6X&^!#6X2_!#6X+`!#6X=^!#6X,^!#6X%aQ9\!#6X+_!#6X`Q2[fV!#6[/T!#V05T!#V0@T!#V0`T!#6R'!#UK1!#3,/bO2S9c!#3,=d!sc1!~m&d!u-'!#6I1c!#tQO9bO1S9eO2S9fO3S9gQ2^!zn'g!#6a+gQ2^O2S9hO!#6aT!sz%!#6@+e!wS+S9iO2O3S9j!#6@9iO2S9k!v9>lO!#6@3i!#6@<l!#6@Ak!#6@Ki!#6@'mO!#6@3mQ9!%hJ%f!%AU/S9n!#5O2S!#4N8!wL&f0Q!w8%Q9_!~j1!so4F!so@Q9f!#6@&!soCV!so=!#60$!sg;g02M0Q9!&6h$Zp-0p-!%+`$>Q2:Q1\g02N=S9og02NiS9pQ1>g02ORS9q!sJ$6!%+w'1S9rO2S9sQ!sL$Q!sG,7O1O2!s6'7O2S9tO3S9uO3S9vg02P;S9wO2!%0E&O3!%0G+a!%0=+c!%0=8!%<|U!%<q%!&_|&S9xg02PgS9y!s[7f4O6O7Q!&aM%!tVvn!tV+zQ!tQ:5!tQ1!s{F!&ad&S9{O8O8!%3<@!s+$4i2A4__p!&8Z$Ai2B4__p!sH%BS9|!y20!%?J&f0O2S9}!%E2$!s:'2O2S9~f4O2!%?o&|f2f3O2S:0O2S:1!&`d'!&`j1!s+$A!s+$BS:2f0Q2R!&V1%UO!&T[$Q2=!s5&fCfD!%3^%!%4w%!tR-Q9R!tL%9RQ9IO2O2!#>J2j!{z3!#>J064Q9j!|R$jQ1K!$/9%!s2$!#6Z%j!#>J>a!#<_$:3!}+2Q3qQ!$5L,9jQ9a!#>J/QKS:4!$bb%3gg02RZ!#>J+:4!#>J%Si!#mSE9@O1S:5!#>R':6!#>R$:7!tq$!#^,%:!#]E$>Q:6!#>R1:7!#>R':8O!#>R;!s}$!#>R%:6!#>R$:9Q:3!#>R':7!#>RcQ2[fX!#>U/VO1O2S::O!#>X0V!#N2&:;O!#>[8!s_&<O!#>^[V!#>^&:!s'$!$UC/!#;N-!sE%?!#;N<:@O2S:!$$D/!#;9$:@!u:%BO!#>g3:?!#N29:CO!#>j8:=O1S:DO2S:EO!#li0:D!vi-FO2S:GO3S:HQ2n!{X&!s2$!{X%:H!#?4$:I!#?4R!sw%!v?6!tA$J!v?>KO2S:LO3S:!$wU-cQ:!%$6&S:NO3S:O!#>s2:K!#>s@:J!#>sJ:!%$<':P!#>s3:PQ:!%'t%fW!#>s/:Q!#m'2!#N58!w3'f0Q!vw%Q:!$_m0!so4!x++3A!zO&U!zO+RO1S:SQ2YfU!xC%TO2S:U!tH>88!tAM!x%/!t#$V!x%>WO2S:X!tH=f0!tG@!#7T0!~{C!s%5fW!#35/!v,&YO!#350U!#35'ZO!#358!s_&[O!#35U:RO2S:\O!~~;!sE$]!vb>!|}$_O!~~5^!u'%`O!~~5]!~~;aO!~~6:SO2S:bO!~v$:UO3S:cQ2nQ:XO3S:d!wg3!#S63:dQ2[Q:dQ3g!&4~%!s2$!#90$!&4~'!%<z'!s2$!#8r%e!#<+::9!#:9%f!#3iI:d!~{1T!#Jj;:W!~uBV!~uLT!~u+!$Pq4:g!vw$!~u$V!u;03qQ!&;g,:dQ:9!#>>/U8S:hQ3gQ3gQ:eg02VG!#>>,h!#>>%WV!#UbB!#>6-i!#>6%j!v{$7!v{&k!#>6&i!#>62j!#>6+k!#>6=i!#>6,i!xB&lQ:f!#>6+j!#>6fQ2[fY!~&0W!}I%mO!~&1W!~&+nO!~&9!s_&oO!#>9[W!#6h'pO2S:qO!~9;!sE$r!~9>sO2S:!$Nt/!z`&s!u:%uO!~95r!~9;!#vd%!#>94pO1S:wO2S:xO!#>91w!vi-yO2S:!um$!#==7!sE$!#u~=:|O2S:}O3S:~Q2^!~g'~Q2^!~g7O3O2S;0!#?+O!t#%!~A,y!#>>&;1O3S;2!~G4!#wH$;3O3S;4!~M<{!~MLy!~M';5!~M4;5Q:w!~M&!$8B/S;6!#<81:G!#;X8!vV&f0Q!v7%Q:!$Y+0!so5N!so=!#<I$!sg<!#<I0:O!sQ3!#Lw3:O!t%$OQ1K!$E,%:O!$Kp'!s=$!#7q;!%bS%;!#=~2Q3qQ!$Kk,:OQ:!%bQ/2XeS;8!%Ok$Q1Kg02Z4!#5_+;!$yQ%2[C!&',L2Q11Q2E!#5l%;9O1S;:O1S;;!#6%';!%N0%;=!u3$j!u3&!%N0&;!%N02;!%N0+;!%N0=;!%N0,;!%N0%;?Q;!$yk+;=!#6%iQ2[fZ!#6+/X!~A$;@O!#6+0X!#6+&;AO!#6+8!s_&!$Li%!#6+VX!#6+&;CO2S;DO!#6+9!sE%E!#3g<;FO2S;GO!#6+3;F!u:%HO!#6+3;E!#6+9;IO!#6+8;CO1S;JO2S;KO!#6+0;J!vi-LO2S;MO!#6+9!sE%N!uC>OO2S;PO!#d/0;L!#5$'QO3S;RQ2n!|{&;R!$O&'!s=$O2S;S!#6<L!sq%!vT0!&Tv$;TO3S;U!#5s&S;V!uH3;N!#5vJ;L!#5v'W!#5v4WQ;J!#5v%Y!#5v0X!#K02@fY!$LA$;Y!{y8!v7'f0Q!u{%Q;!%Mv0!sy4:}!so@Q1@fZ!$LA-!svC!$LA9!tg/P!soH;3!so=f0!sg@!#7i0;4!sQ3!#7i04FQ;4!t%$4Q4E!#=5%!s2$!#=52n!#Hv,!$;=%;Z!#8':;!%PL%;[!#9`1!#Fd1;4Q;!%PL/2\RS;\!&<2%;Zg02]a!#8',\!#8'%_0!#FdB!#7a-!'4Q%;^!ti$!$}N%;_!#7a&]!#7a2^!#7a+_!#7a=]!#7a,!&{c%;`Q;[!#7a+^!#7alQ2[f[!#7d/Y!#3y$aO!#7d0Y!#7d'bO!#7d8!s_&cO!#7d[Y!#7d'dO2S;eO!#7d:!sE$f!#5G=gO2S;hO!#7d4!u:&iO!#7d4f!#7d:jO!#7d9dO1S;kO2S;lO!#7d1k!vi-mO2S;nO!#7d:!sE$o!uC>pO2S;qO!#7d1m!#7d'rO!#Q+3!sZ%sO2S;tO3S;uQ!&a4'!s2$!}<7!#GK$v!#85I!sy%!#7l$w!#7l3o!#7l6S;xO2O3S;y!#7r3m!#7r'z!#7r4zQ;!%MW%f!&Xi/S;{!#5613?!#568!uu&f0Q!uV%Q;^!#3G0{!#\m72cQ3>!'2o%3n!tQ$2!t/=!#6?$!t#<!#6?1V!sQ3!#G&3;V!t%$VQ1K!$TS%!s2$!#=,%V!$kt=;`!#4:%|!#7t1Q3qQ!$[P,;VQ;`!#5}/`?S;}!#l{%4Eg02aN!#5},}!#5}%b]!#l{E!#Fh$~!#6,'<0!#6,$<!tq%^!tq%<2!#6,%<0!#6,1<1!#6,'<2!#6,<!s}$!#6,%<0!#6,$<3Q;|!#6,'<1!#6,oQ2[f\!#60/Z!~E$<4O!#600Z!#60&<5O!#608!s_&6O!#60[Z!#60&<7O2S<8O!#609!sE%!'#`=<:O2S<;O!#603<:!u:%<O!#603<9!#609<=O!#608<7O1S<>O2S<!sA$!#60,<>!vi-@O2S<AO!#609!sE%B!uC>CO2S<DO!#600<@!#3i$<EO2S<FO!#633<C!ua%!#Il%3TO3S<!#i%$!}5$<!#nX+<H!$o@$<!#nXG<!#nL3<B!#5w7<JO2S<KO3S<L!#5z2<@!#5z&<!s'$NO3S<O!#6$/<MQ<!&&j&!#AX/S<P!#D82!&cJ8!ue'f0Q!uQ%Q<1!uR0!so43T!so@Q<G!#Fc%!soC!u<%8mQ;sQ3S!#6i;<!#l8'!swA>Q;!w0$!th:4C!sh>!$[{2;y!sQ3!#7S4yQ2[Q;yQ1!$Dg&;y!#hd$!s1%!#WW<<3!#5`%Q!#901!$<t1;yQ<3!#7S/clS<R!#}M$!#WW$e!&jr,<!%C2%2f!&jrC!#7K-!%C2%<T!ti$1!ti&!%C2&<!%C22<!%C2+<!%C2=<!%C2,<!%C2%<VQ<Q!#7K+T!#7KrQ2[f]!#7N/[!#3c$!%CV2[!#7N'!%CV:!s_&!%CVM!#7N2[!#7N'ZO2S<[O!#7N:!sE$\!#51=]O2S<^O!#7N4]!u:%_O!#7N4\!#7N:`O!#7N9ZO1S<aO2S<!#q_%!#7N+a!vi-cO2S<dO!#7N:!sE$!%BK=<fO2S<gO!#7N1c!#FX&<hO!#7K4f!sA%iO!#7K'!#6[3!%BT9S<jO3S<kQ2n!}Z&<k!#gW$!s1&!{R$l!#7xC!sh%!#7B/c!#7B'mO2S<nO3S<o!#7B0mQ<a!u1%pO3S<qf!$HD/S<r!#5f1<!$<X8!u5'f0Q!ty%Q<!%AK0!so5K!so@Q<h!#7H&!soB!xr,EQ<J!#7H<k!#7H'!sw;S<s!tk'NQ<s!#6m1<O!s`3!#6m04mQ<O!t8$O!%BF$gYS<t!x3$O!#GG'!sB$!#6r;!%Co%<u!#8O1!${v$h[!#6t'<OQ<!%Cl0i`S<v!&J{&Hg02jo!#6t,v!#6t%l>!$\TH;!%S-'!#6~$w!#6~%x!tu$!%C^%<y!#6~&w!#6~2x!#6~+y!#6~=w!#6~,wO2dO3Q<u!#6{+x!#6{uQ2[f^!#6~/\O!$M-4\!$M-@!sY+!#6uX\!#6u'!%p,=<zO2S<!#ss=<!%p,7<!%p,9<!%BYP<zO1S<!%p,4<}!vQ+S<!%p,=<~O2S=!%p,==!%p,4<!%p,<=!%p,A=!%p,K<!%p,'=2O2S=3O3S=4Q2KQ!}b%=4!#Gt'!s=$O2S=5O!#6z?!se%!#6Q'=2Q<!%pr%S=6f!$w}/S=!%Ad2<n!{K8!ta'f0Q!tM%Q<x!tN0!so5b!so@Q=3!#6N&!soCp!so=!#6>$!sg<!#6/1q!sQ3!s@,g02mMS=8f\!%k9%5nO2O2!#7?1!#5N$nP!#5N+!sy1g02oYQ1EQ5nf\g030hQ5Xg03!#jd-]Q1!'r%'!zH$CO3S=9O2S=:!sI$?Q1<f0f]!#8T'=!&}l%f\Q=!#F9$<f\O2Q=:fY!&SX$<qQ=9!&SX$]!&_d5<p!&_J5nQ<n!s=9j!s=6!{M$4S=<!sW7i!&`Q7<h!t,9g!sT9d!&ao7<b!t[9?O4S==!s@4rQ<`!sW8<_!s=9^!tD9[!s=6rQ2}O4S=>!uK62zO4S=?!sZ7vO4S=@!sZ7pO4S=A!tM62>O4S=B!t~7Y!tg,!&d|6<X!v{9WO4Q!&dt&!s$IS=CO3Q=9!&Z9&>!zB+1!}C3=6!#4:1!}8,g033F!|7$rO2Q!|m$1TO2fZO6O7Q<tQ<nQ<bO2g034J!#D''!{:%o!$^,$5bf]Q=C!x{%!&fr2<bO2!&fr+<o!&\G%!sY'nQ<n!sY4n!sY+<y!&]W+O7!#C?/!#V~3!#AQ+0O2!u#$5JQ<@!sF$CQ1ZQ9|Q:2f0!+#i%\!$R4&1SQ<}Q<zO2!s='<}f8fI!$R?0!#@G%38Q1YQ2cQ1BQ9<O1S=D!#8j%!#cK$4O6Q7OQ<FQ<K!tR$6ZS=F!#E?'!u{%L!u{+\!z46<K!y8+!~'9G!yX9F!~'9D!sT9A!|e9?!tJ,!}r8=!}[9<!s=9;!t398!t3,!}a'!}P+!}?+!}-+!|u96!|uB5!um94!|uRS=G!wZ%!zc4K!{>0L!#N>$!xA$=G!wV%!sY4F!{>,U!{>08m!#@D%1!#n4&!#A</!#@/&000O2Q3S!yo$7[S=H!#n_$!yo$8WQ;tQ3T!sC$8iS=I!#\o'!tq$;w!#p=$5bf[!vx'!yu7;t!vX8;r!yu8;q!sT9!#:W6KQ;l!yuA;!#:w8;i!s=9h!t39e!yue;c!yuA;b!um9a!yuPS=J!#=N$!y@33T!ys/;w!#36'[Q=J!wk%!sY3;t!ys,2!ys04GQ3!$#U$g039jS=KQ3>!$$>&!&~ka!$cx%jQ1!%L?$!&~nCSQ1!#Or$!&{L13!ua&U!zc+Z!v~4nQ;T!w=9Q!zZ9P!sT9M!yM9K!zZBI!zC9H!s=9G!t39D!zZfB!zZBA!um9@!zZN!zU$?!zU4?!yz+;_!#4o09Q5<Q:}!yz$:lS=L!$D8'6Q;Yg03;mS=MfYO1!xW&2!{:+Y!t{71!x@8:}!uQ8:z!w38:x!x@A:v!x%8:u!s=9t!t39q!x@e:o!x@A:n!um9m!x@LS=N!v^%!xA3:}!#3p/2!$;5$5jfYQ=NQ4{!'&l&;>!#3Z2:G!&B/$=KQ:F!$Ve&!#3UnLO2S=O!#3XIL!#3X::M!#=0'X!vb4nQ:L!vy9!}u9:E!yhBC!yQ9B!s=9!#Bb8:>!yhf<!yhB;!um9:!yhJ!vB%!yc4G!yc+:k!yF07iQ2zQ:U!~~$=3S=P!$cP$!yKK!$x0\!yb$2yO2S=Q!'7^G=QQ1sQ!'7SO2yO2Q1UQ2y!'7I7S=R!$}y5!$~#,Q9o!$}O3!s%'9rO1S=SO1S=TO1S=UO1O2!sT0=TO2S=VQ9t!w`$9wO2!s}9=U!s`3SO2S=WQ9v!s`,!$~G'!$~I-^!t|$!s+%!wa%f2!'0$%3O2O4f1!sD24!sD&4O2O4O4!%#0Y9x!'0xC1l!'0x&m!vX$CO2S=X!+`V&MO2S=Y!'16'!%#1[9z!tWBn!z&-XO2S=Z!tAd!%#t86O6!z}BXQ1lQ!tN|7!tNDY!'A,+2QO2S=[!tY6!tB:{!w,Bu!}Q2S=\O8!s$%!%&DHC4__x!s4%Ci2D4__x4!s4$D!s+$A!s+$B!}^61RQ9}Q1Sf0Q1|!'H_$O!%&W%9~Q1Sf2!+W6%Q1Rf6Q1Sf5!s7-8Q1Uf5!v-$O!'Ck-|f4f5O2S=]!#3G$=]!#3G%!%'+1!%'8<C!s+$D!%'D-f0Q2P!#4H&!$eP%!$do+!$bY%Q:wf3fDfEfFO:!#4[,6O4!#;~%c!#;~'W!#8x6U!#:Z8b!#;gAa!#;P8!#aI8:_!t39\!#;ge[!#;gAZ!#;g8Y!#;gGS=^!vC%!#;h3U!#BM-:c!#G''WQ=^!#c,$!sY32zO2O2S=_!#<F$8!#<F-i2E3Hc!{P%EQ7OQ9SQ9FO2Q=F!%MN-!t<%9T!x@+U!vt69S!x%A9O!wj89N!s=9!#M{89J!x%e9H!x%A9!#^^89F!x%FS=`!sR%!wL39F!x#/9T!#d$'UQ=`!v]%!sY4S!sY+9`!#cM88y!#[8%!%bY,!#cM4>5Q8y!sF$!#cM/!%6^'T!%6^0TO1fBfC!#cE==!%%n$!#c2%8zQ91!yJ%!%O'&!u[%3!&]7$5bfT!y/@!#Nj6bQ8~!s=9!#O%6KQ8z!y/e8x!y/A8w!y/88v!y/DS=a!u`%!xR41!y,03!y,+TQ=a!uN%!sY38z!y,,D!y,065Q9=O1g03?CS=b!s3$O6Q8t!#ab>!&3^2!#ab02|O2Q=H!&1{$!#a]&8LQ2}O2Q=I!%tF'!u5$8M!x_+R!v]7L!x?9H!x?9E!x?fC!x?BB!x?9A!x?@S=c!#s1$!#6h3!#Rj/8M!#\y'RQ=c!ux%!x;4L!sY+8^!#X`57!w-$LQ!&E~&6Q8VQ=MfQ!#XV&7~!t4+Q!uX67!|<97x!v{e7v!v{A7!#XU6^Q7t!v{>S=d!u+%!vF37!vy07~!#Ve'QQ=d!#Ve,8?!#PE57]O2Q!#P@$7\Q!#Mc&Q!#MW7=V!#LP&s!#M#>=WQ9u!#La?a!#Kz~!#Hnf!#KYEsQ!#HK6!#GZ$!#GVF!#Fz4!#FQ'Q9~Q1Uf2!#FR,:1Q1UQ:0!#FA8!,+3,!#:F%PO1f>f?!$7N%!#EU17^!#6I'P!{g7]!{gf!#}@A7!#}@87!#}@<S=e!tk%!{e4]!{e0^!#C}'PQ=e!#C}+!#Cj%7r!{k1OQ7@Q2>!#=9$!&qk,!st&C!vH+O!v1d@!v1B?!v19>!v1:S=fQ2KQ2>!#6i3>!v/0C!#5['OQ=f!tX%!vb4@!sY+7!#v<06iQ2vQ75O2g03@D!&nq&!t&%6x!#:s'N!v4Z6u!v4A6!#v086s!v48!$,I$!v/4v!uT,<!uT4pQ6g!uT$AGQ2oQ6gQ3L!#CX%1|!s5%!#CX'1@Q6[!yw+M!uaR!{zB6!{z96!{z7!$/h$!u_4p!u_+6q!#A526hO1Q=b!s-$O6Q6U!sG4K!sG&K!sG%>!#G~52<Q1~f=O2O2f8O6Q5m!sK/O7Q5Sg03BNfG!#_|'!vg$!#bb1!'fm-!#8PR!#Y393!%[Q/9x!#7+GAS=g!tq'RQ9}!'xz$S!,=C$2S=h!#6a3AS=if0Q1UfIQ1YO2fIfCO3!#6d/2O6Q5=Q4yQ2f!yo$C\Q4x!+Hs$!yY$4}!}I+IQ5hQ2bQ4y!x:34y!x:+5F!wP03lQ5<!#Eo&O2Q5sQ!+9^/6Q5:Q=MfH!#A>&4a!#>Q'H!z664!#Uw6^Q4]!z6+!#?',4u!#nj24l!uQ$Q=KfE!+`4&!#nim!vU$!#nfG2f!#nf73~!'wB&41!#7t%jfG!ug70!ug&Q2K!ue+[!ue1Bg03Dbf!+8p$ZQ=gQ!x}'F!x}%Ff@!x}63jQ4!#q+$g03F0fD!#r2msQ!#r#EU!#r#?fF!v7$fAO6Q3{!z'1^Q3cQ3d!$e_&\Q!$BC+Q2!%zP+3}Q1>Q3[Q38Q2cQ1|Q38Q30!$Jd&4Q=D!$JT3O2S=jQ!,&Q'=kQ3MO2!$K?/=kO2Q=E!sa6Q=jO2S=l!}r$?!|@$TQ4C!$e3+!t_%B!sF0!$IL'!tt'f0Q!+bz'=m!tN6m!tN;f0!}V$!t=2X!t=8f0!+aZ%!sU+1w!vl%O2!vF$N!tC'H!t;9g03G3Q3E!~0$=jg03HDQ30!~?%?!w_'!t<$=lO2O3eQ3bg03IMfCQ2=!#IK,!#7/m!#HYC!#GI/S=n!#GL+n!#7DB!#78'Q1Uf0!#G/,=hQ1Uf1!s8&!#7E-f0Q2=f4O2!}40!~`$aQ5bfE!~Q4KQ3\!#5Q5nQ3Y!s=9V!#G?+!$7D63!$/Q6^Q3O!st9J!sT9!$>i6KQ3!#T]+!#[o73!#yk6bQ39!s=96!t39!#\\+!#Fe[2k!#@t@2!$8g6^Q2_!$>;QO3!#7O%\!#<$23\!#<$&g03J\Q3dg03K7S=og03L:S=pfFQ4UO!+7W%Q=oQ=p!,2F$!,Dv$Q4U!yq'g03MH!,2b%g03NTS=q!sT&Z!tL&!s7+W!yQ%!s7,U!yK%!s7,R!wB$T!s7,P!yM%!s7,K!yG%!s7,G!yA%!s7,D!y;%!s7,@!y5%!s7,!xP%?!s7,:!y7%!s7,7!y1%!s7,!&F[$6!s7+!,?T$31!s7,{!#Zu%!s7+w!#Mq%!s7+q!#HK%!s7+m!#E{%!s7+!,EY%!s7,j!yG%!s7,!+3b&!s7+`!yI%!s7'fE!yB%g03O[!s8$!w]$PcS=rQ2^Q=pQ1zO3S=sO7Q=rQ2b!s9,t!s9&K!s9,uO7Q!s>%u!sC&n!sC,v!s9&r!s9,wO7Q!s>%w!s[+t!s'+w!st1s!sS+!s0,t!s0+v!sN&O4!s$%i2F3HhipB212Fi2G3Hlo!s3$Gi2H2Hb!s2$Hi2I3Eb0pB012Ii2J3H!s3&J!+?X$n211100001012!#99%!sF$=i2K2!sR&K!sR%i2L1xn20!sW-12L000i2M1e!t>$Mi2N2Hl!s\$Ni2O2Ha!s2$Oi2P3R1!#7R$Pi2Q3R1!%{e$Qi2R3R1!t7%Ri2S2R!s?%Si2T4Hret!s4$Ti2U1!sr%Ui2V4retw!s4$Vi2W4regs!s4$Wo").
Qed.

  Lemma d16_seg0 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x278)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x2b8)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RN Hp1 Hp2.
    destruct (rd1 (p + 0) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (p + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (p + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (p + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    destruct (rd1 (p + 4) ltac:(lia)) as (b4 & Hb4 & Eb4).
    destruct (rd1 (p + 5) ltac:(lia)) as (b5 & Hb5 & Eb5).
    destruct (rd1 (p + 6) ltac:(lia)) as (b6 & Hb6 & Eb6).
    destruct (rd1 (p + 7) ltac:(lia)) as (b7 & Hb7 & Eb7).
    replace (p + 0) with p in Hb0, Eb0 by lia.
    eexists. split.
    - lbu_pl F_1d4a8 D_1d4a8 Hb0 Eb0.
      lbu_pl F_1d4ac D_1d4ac Hb1 Eb1.
      lbu_pl F_1d4b0 D_1d4b0 Hb2 Eb2.
      lbu_pl F_1d4b4 D_1d4b4 Hb3 Eb3.
      stepz F_1d4b8 D_1d4b8.
      stepz F_1d4bc D_1d4bc.
      stepz F_1d4c0 D_1d4c0.
      stepz F_1d4c4 D_1d4c4.
      stepz F_1d4c8 D_1d4c8.
      stepz F_1d4cc D_1d4cc.
      stepz F_1d4d0 D_1d4d0.
      lbu_pl F_1d4d4 D_1d4d4 Hb4 Eb4.
      lbu_pl F_1d4d8 D_1d4d8 Hb5 Eb5.
      lbu_pl F_1d4dc D_1d4dc Hb6 Eb6.
      lbu_pl F_1d4e0 D_1d4e0 Hb7 Eb7.
      stepz F_1d4e4 D_1d4e4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma d16_seg1 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 16 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 17 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 5 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 6 = Z_to_bv 64 (BA (p + 7)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x2b8)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x2e8)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_1d4e8 D_1d4e8.
      stepz F_1d4ec D_1d4ec.
      stepz F_1d4f0 D_1d4f0.
      stepz F_1d4f4 D_1d4f4.
      stepz F_1d4f8 D_1d4f8.
      stepz F_1d4fc D_1d4fc.
      stepz F_1d500 D_1d500.
      lbu_pl F_1d504 D_1d504 Hb8 Eb8.
      lbu_pl F_1d508 D_1d508 Hb9 Eb9.
      lbu_pl F_1d50c D_1d50c Hb10 Eb10.
      lbu_pl F_1d510 D_1d510 Hb11 Eb11.
      stepz F_1d514 D_1d514.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma d16_seg2 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 16 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 17 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 5 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 6 = Z_to_bv 64 (BA (p + 11)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x2e8)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x318)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_1d518 D_1d518.
      stepz F_1d51c D_1d51c.
      stepz F_1d520 D_1d520.
      stepz F_1d524 D_1d524.
      stepz F_1d528 D_1d528.
      stepz F_1d52c D_1d52c.
      stepz F_1d530 D_1d530.
      lbu_pl F_1d534 D_1d534 Hb12 Eb12.
      lbu_pl F_1d538 D_1d538 Hb13 Eb13.
      lbu_pl F_1d53c D_1d53c Hb14 Eb14.
      lbu_pl F_1d540 D_1d540 Hb15 Eb15.
      stepz F_1d544 D_1d544.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma d16_seg3 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 16 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 17 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 5 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 6 = Z_to_bv 64 (BA (p + 15)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x318)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x340)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 15 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    eexists. split.
    - stepz F_1d548 D_1d548.
      stepz F_1d54c D_1d54c.
      stepz F_1d550 D_1d550.
      stepz F_1d554 D_1d554.
      stepz F_1d558 D_1d558.
      stepz F_1d55c D_1d55c.
      stepz F_1d560 D_1d560.
      stepz F_1d564 D_1d564.
      stepz F_1d568 D_1d568.
      stepz F_1d56c D_1d56c.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg0 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x150)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x190)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 Hp1 Hp2.
    destruct (rd1 (p + 0) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (p + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (p + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (p + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    destruct (rd1 (p + 4) ltac:(lia)) as (b4 & Hb4 & Eb4).
    destruct (rd1 (p + 5) ltac:(lia)) as (b5 & Hb5 & Eb5).
    destruct (rd1 (p + 6) ltac:(lia)) as (b6 & Hb6 & Eb6).
    destruct (rd1 (p + 7) ltac:(lia)) as (b7 & Hb7 & Eb7).
    replace (p + 0) with p in Hb0, Eb0 by lia.
    eexists. split.
    - lbu_pl F_1d380 D_1d380 Hb0 Eb0.
      lbu_pl F_1d384 D_1d384 Hb1 Eb1.
      lbu_pl F_1d388 D_1d388 Hb2 Eb2.
      lbu_pl F_1d38c D_1d38c Hb3 Eb3.
      stepz F_1d390 D_1d390.
      stepz F_1d394 D_1d394.
      stepz F_1d398 D_1d398.
      stepz F_1d39c D_1d39c.
      stepz F_1d3a0 D_1d3a0.
      stepz F_1d3a4 D_1d3a4.
      stepz F_1d3a8 D_1d3a8.
      lbu_pl F_1d3ac D_1d3ac Hb4 Eb4.
      lbu_pl F_1d3b0 D_1d3b0 Hb5 Eb5.
      lbu_pl F_1d3b4 D_1d3b4 Hb6 Eb6.
      lbu_pl F_1d3b8 D_1d3b8 Hb7 Eb7.
      stepz F_1d3bc D_1d3bc.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg1 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 31 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 8 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 9 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 18 = Z_to_bv 64 (BA (p + 7)) ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x190)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x1c0)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_1d3c0 D_1d3c0.
      stepz F_1d3c4 D_1d3c4.
      stepz F_1d3c8 D_1d3c8.
      stepz F_1d3cc D_1d3cc.
      stepz F_1d3d0 D_1d3d0.
      stepz F_1d3d4 D_1d3d4.
      stepz F_1d3d8 D_1d3d8.
      lbu_pl F_1d3dc D_1d3dc Hb8 Eb8.
      lbu_pl F_1d3e0 D_1d3e0 Hb9 Eb9.
      lbu_pl F_1d3e4 D_1d3e4 Hb10 Eb10.
      lbu_pl F_1d3e8 D_1d3e8 Hb11 Eb11.
      stepz F_1d3ec D_1d3ec.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg2 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 31 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 8 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 9 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 18 = Z_to_bv 64 (BA (p + 11)) ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x1c0)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x1f0)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_1d3f0 D_1d3f0.
      stepz F_1d3f4 D_1d3f4.
      stepz F_1d3f8 D_1d3f8.
      stepz F_1d3fc D_1d3fc.
      stepz F_1d400 D_1d400.
      stepz F_1d404 D_1d404.
      stepz F_1d408 D_1d408.
      lbu_pl F_1d40c D_1d40c Hb12 Eb12.
      lbu_pl F_1d410 D_1d410 Hb13 Eb13.
      lbu_pl F_1d414 D_1d414 Hb14 Eb14.
      lbu_pl F_1d418 D_1d418 Hb15 Eb15.
      stepz F_1d41c D_1d41c.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg3 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 31 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 8 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 9 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 18 = Z_to_bv 64 (BA (p + 15)) ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x1f0)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x214)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 30 = Z_to_bv 64 (p + 16)
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    eexists. split.
    - stepz F_1d420 D_1d420.
      stepz F_1d424 D_1d424.
      stepz F_1d428 D_1d428.
      stepz F_1d42c D_1d42c.
      stepz F_1d430 D_1d430.
      stepz F_1d434 D_1d434.
      stepz F_1d438 D_1d438.
      stepz F_1d43c D_1d43c.
      stepz F_1d440 D_1d440.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma d16_body : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x278)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x340)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 15 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RN Hp1 Hp2.
    destruct (d16_seg0 regs A B p c RC R14 R13 RN Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & N1 & K1).
    destruct (d16_seg1 r1 _ _ p c C1 A1 B1 T1 T2 T3 T4 N1 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & N2 & K2).
    destruct (d16_seg2 r2 _ _ p c C2 A2 B2 U1 U2 U3 U4 N2 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & N3 & K3).
    destruct (d16_seg3 r3 _ _ p c C3 A3 B3 V1 V2 V3 V4 N3 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & N4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  Lemma b16_body : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x150)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x214)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 30 = Z_to_bv 64 (p + 16)
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 Hp1 Hp2.
    destruct (b16_seg0 regs A B p RC R14 R13 Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & K1).
    destruct (b16_seg1 r1 _ _ p C1 A1 B1 T1 T2 T3 T4 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & K2).
    destruct (b16_seg2 r2 _ _ p C2 A2 B2 U1 U2 U3 U4 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & K3).
    destruct (b16_seg3 r3 _ _ p C3 A3 B3 V1 V2 V3 V4 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  Lemma d16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    getr regs 15 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + rest) ->
    getr regs 11 = Z_to_bv 64 15 ->
    0 <= rest < 16 -> adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) + rest <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x278)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x344)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 15 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ getr r 12 = Z_to_bv 64 rest
      /\ getr r 11 = Z_to_bv 64 15
      /\ lkeeps LD regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n rest RC R14 R13 RN R11 Hrest Hq Hfit.
    - destruct (d16_body regs _ _ (q + Z.of_nat n) _ RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      assert (E11 : getr r1 11 = Z_to_bv 64 15) by (rewrite (K1 11%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R11).
      eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_1d570 D_1d570 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + gres. rewrite N1. zbv.
      + gres. exact E11.
      + solve_ka.
    - destruct (d16_body regs _ _ (q + Z.of_nat n) _ RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      assert (E11 : getr r1 11 = Z_to_bv 64 15) by (rewrite (K1 11%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R11).
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      replace (16 * Z.of_nat (S (S k)) + rest - 16) with (16 * Z.of_nat (S k) + rest) in N1 by lia.
      destruct (IH r1 ab q (n + 16)%nat rest C1 A1 B1 N1 E11 Hrest Hq ltac:(lia))
        as (r2 & M2 & A2 & B2 & C2 & N2 & E2 & K2).
      eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_1d570 D_1d570 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + exact N2.
      + exact E2.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  Lemma b16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 30 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 29 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k)) ->
    adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x150)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x218)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 30 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ lkeeps LB regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n RC R14 R13 RE Hq Hfit.
    - destruct (b16_body regs _ _ (q + Z.of_nat n) RC R14 R13 ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & K1).
      assert (E29 : getr r1 29 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat 1)) by (rewrite (K1 29%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact RE).
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_1d444 D_1d444 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + solve_ka.
    - destruct (b16_body regs _ _ (q + Z.of_nat n) RC R14 R13 ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & K1).
      assert (E29 : getr r1 29 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S (S k)))) by (rewrite (K1 29%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact RE).
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      replace (q + Z.of_nat n + 16 * Z.of_nat (S (S k))) with (q + Z.of_nat (n + 16) + 16 * Z.of_nat (S k)) in E29 by lia.
      destruct (IH r1 ab q (n + 16)%nat C1 A1 B1 E29 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & C2 & K2).
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_1d444 D_1d444 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  Lemma sb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 12 = Z_to_bv 64 (q + Z.of_nat n + Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x88)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0xa0)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps LS regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n R11 R12 R14 R13 Hq Hfit.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + lbu_pl F_1d2b8 D_1d2b8 Hb0 Eb0.
        stepz F_1d2bc D_1d2bc. stepz F_1d2c0 D_1d2c0. stepz F_1d2c4 D_1d2c4. stepz F_1d2c8 D_1d2c8.
        stepb_ft F_1d2cc D_1d2cc ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans RSEGS _ (fun r => mkst r ((symaddr ((SymR2P.s_adler32_z + 0x88)%Z)) : word) m rom)
               (fun r => getr r 11 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 12 = Z_to_bv 64 (q + Z.of_nat (S n) + Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps LS regs r)).
      { eexists. split.
        - lbu_pl F_1d2b8 D_1d2b8 Hb0 Eb0.
          stepz F_1d2bc D_1d2bc. stepz F_1d2c0 D_1d2c0. stepz F_1d2c4 D_1d2c4. stepz F_1d2c8 D_1d2c8.
          stepb_tk F_1d2cc D_1d2cc ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. post. }
      cbv beta. intros r1 (S11 & S12 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S11 S12 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  Lemma tb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 15 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 12 = Z_to_bv 64 (q + Z.of_nat n + Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x34c)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x364)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps LT regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n R15 R12 R14 R13 Hq Hfit.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + lbu_pl F_1d57c D_1d57c Hb0 Eb0.
        stepz F_1d580 D_1d580. stepz F_1d584 D_1d584. stepz F_1d588 D_1d588. stepz F_1d58c D_1d58c.
        stepb_ft F_1d590 D_1d590 ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans RSEGS _ (fun r => mkst r ((symaddr ((SymR2P.s_adler32_z + 0x34c)%Z)) : word) m rom)
               (fun r => getr r 15 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 12 = Z_to_bv 64 (q + Z.of_nat (S n) + Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps LT regs r)).
      { eexists. split.
        - lbu_pl F_1d57c D_1d57c Hb0 Eb0.
          stepz F_1d580 D_1d580. stepz F_1d584 D_1d584. stepz F_1d588 D_1d588. stepz F_1d58c D_1d58c.
          stepb_tk F_1d590 D_1d590 ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. post. }
      cbv beta. intros r1 (S15 & S12 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S15 S12 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  Lemma AMAGIC_range : 0 <= AMAGIC < two64.
  Proof. rewrite AMAGIC_val. lia. Qed.

  Ltac step_auipc F D := stepi F D; znorm;
    try match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.

  Ltac srli_z F D x := stepi F D; znorm; rewrite (zv_srli x) by first [assumption | lia
      | apply amag_u_range; assumption | apply amag_v_range; assumption].
  Ltac mulhu_z F D x := stepi F D; znorm;
      first [ rewrite (zv_mulhu x 4223091239536077) by first [assumption | rewrite <- AMAGIC_val; apply AMAGIC_range]
            | rewrite (zv_mulhu x AMAGIC) by first [assumption | apply AMAGIC_range] ];
      first [ change (x * 4223091239536077 / two64) with (amag_t x) | change (x * AMAGIC / two64) with (amag_t x) ].

  Lemma smod_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0xa0)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0xf0)%Z)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((B mod BASE) * 2 ^ 16) (csub A))
      /\ lkeeps LM regs r.
  Proof.
    intros regs A B R14 R13 HA HB.
    pose proof (amag_t_range B HB) as Ht. pose proof (amag_q_range B HB) as Hq.
    eexists. split; [|split].
    - stepz F_1d2d0 D_1d2d0. stepz F_1d2d4 D_1d2d4. step_auipc F_1d2d8 D_1d2d8. stepz F_1d2dc D_1d2dc.
      stepz F_1d2e0 D_1d2e0.
      ld_amag F_1d2e4 D_1d2e4.
      stepi F_1d2e8 D_1d2e8; znorm. rewrite (zv_sltu 65520 A) by lia.
      stepz F_1d2ec D_1d2ec.
      stepz F_1d2f0 D_1d2f0. rewrite land_negflag.
      stepz F_1d2f4 D_1d2f4. rewrite (csub_machine A) by (lia || reflexivity).
      mulhu_z F_1d2f8 D_1d2f8 B.
      stepz F_1d2fc D_1d2fc.
      srli_z F_1d300 D_1d300 (B - amag_t B).
      stepz F_1d304 D_1d304.
      srli_z F_1d308 D_1d308 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_1d30c D_1d30c.
      stepz F_1d310 D_1d310.
      stepz F_1d314 D_1d314. rewrite (amag_mod B HB).
      stepz F_1d318 D_1d318.
      stepz F_1d31c D_1d31c.
      apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  Lemma tmod_run : forall regs (A B : Z),
    getr regs 10 = Z_to_bv 64 AMREF -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x364)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x3a8)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ lkeeps LR regs r.
  Proof.
    intros regs A B R10 R14 R13 HA HB.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split]].
    - ld_amag F_1d594 D_1d594.
      mulhu_z F_1d598 D_1d598 A.
      mulhu_z F_1d59c D_1d59c B.
      stepz F_1d5a0 D_1d5a0.
      srli_z F_1d5a4 D_1d5a4 (A - amag_t A).
      stepz F_1d5a8 D_1d5a8.
      stepz F_1d5ac D_1d5ac.
      srli_z F_1d5b0 D_1d5b0 (B - amag_t B).
      stepz F_1d5b4 D_1d5b4.
      stepz F_1d5b8 D_1d5b8. stepz F_1d5bc D_1d5bc.
      srli_z F_1d5c0 D_1d5c0 (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      srli_z F_1d5c4 D_1d5c4 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_1d5c8 D_1d5c8. stepz F_1d5cc D_1d5cc.
      stepz F_1d5d0 D_1d5d0. rewrite (amag_mod A HA).
      stepz F_1d5d4 D_1d5d4. rewrite (amag_mod B HB).
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  Lemma comb_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x3a8)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x3b0)%Z)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor (B * 2 ^ 16) A)
      /\ lkeeps LR regs r.
  Proof.
    intros regs A B R14 R13.
    eexists. split; [|split].
    - stepz F_1d5d8 D_1d5d8. stepz F_1d5dc D_1d5dc. apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  Lemma bmod_run : forall regs (A B bp rem i : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 17 = Z_to_bv 64 4223091239536077 -> getr regs 7 = Z_to_bv 64 65521 ->
    getr regs 15 = Z_to_bv 64 bp -> getr regs 5 = Z_to_bv 64 5552 ->
    getr regs 12 = Z_to_bv 64 rem -> getr regs 16 = Z_to_bv 64 i ->
    0 <= A < two64 -> 0 <= B < two64 -> 0 <= rem < two64 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x218)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x25c)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ getr r 15 = Z_to_bv 64 (bp + 5552)
      /\ getr r 29 = Z_to_bv 64 (Z.shiftr rem 4)
      /\ getr r 16 = Z_to_bv 64 (i + 1)
      /\ lkeeps LE regs r.
  Proof.
    intros regs A B bp rem i R14 R13 R17 R7 R15 R5 R12 R16 HA HB Hrem.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
    - mulhu_z F_1d448 D_1d448 A.
      mulhu_z F_1d44c D_1d44c B.
      stepz F_1d450 D_1d450.
      srli_z F_1d454 D_1d454 (A - amag_t A).
      stepz F_1d458 D_1d458.
      stepz F_1d45c D_1d45c.
      srli_z F_1d460 D_1d460 (B - amag_t B).
      stepz F_1d464 D_1d464.
      stepz F_1d468 D_1d468.
      srli_z F_1d46c D_1d46c (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      stepz F_1d470 D_1d470.
      stepz F_1d474 D_1d474. rewrite (amag_mod A HA).
      srli_z F_1d478 D_1d478 rem.
      srli_z F_1d47c D_1d47c (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_1d480 D_1d480.
      stepz F_1d484 D_1d484. rewrite (amag_mod B HB).
      stepz F_1d488 D_1d488.
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.
End ADL.
End FXG.
