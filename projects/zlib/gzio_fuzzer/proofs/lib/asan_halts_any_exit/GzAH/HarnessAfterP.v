(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessAfterP — gzopen's return on gzio_fuzzer's PATCHED ASan harness ([after_proof] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessLoop.v on the patched harness)

    [hwp_after]: from gzopen's return with input left: the handle kept in s10, the loop counter 1, the jump table's
    address, the shadow base stored at sp1 + 72 (g14a; sp1 + 80 and a `li s2,79` on the old build), up to the first
    loop head, with the fake frame's shadow in s3.  [hwp_after_e]: with no input left, the handle kept in s10, then
    the exit with the result 0 (no store).  (Below, "+80" names the shadow base's slot; it is +72 on g14a.)

    [afterA]: the same at the A level, as implMA of the rest of fuzz_one_p after gzopen (the operations, then
    [epikP]), from the world at gzopen's return ([hworldA_j] with the slot +80 not stored yet; harness patch 05 stores
    every other frame slot before gzopen).
    - With input left, the store gives [hworldA 0] at the first loop head, and HarnessLoopP's [lh1A] runs the loop.
    - With no input left, the exit is reached with +80 still junk.  The epilogue does not read it (it reads +40, +48,
      +56, +64, +72, +128 and f + 120; s10 holds the handle), so it is stated over the weaker world: [epi_stmtA_j],
      with [hworldA_j] at +80 = any 8 bytes.  [epi_of_j] gives HarnessDefsP's [epi_stmtA] from it, for the loop. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit
  R_cache_defs R_isPoisoned RT_trans R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import KitA ImplMA GzContractsA WalkA GzKeepA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessLoopP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_HarnessAfterP () := KReplay.lz_vm "#$;|I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!up,4Init9Datatypes6option00!sH<4list!sF45Logic3and00C56Stdlib6ZArith6BinInt1Z2le!vP>Z02!s`>t!sB<3pow!t\82eq!t[>6modulo!t_@1!tC=addC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cells!stc6ImageA5asegsK!x+A2I!t;b5Cells4cell00K!ssn5!u0<3nat!|=/!sE71!unB1!w'c3Mem7mem_inv!src5Frame:munch_refl!}%=prod!#3t-!sF81!t_i5!t_$!uSjwmono!uS$!tkj!sw$!}L<>pow_pos_nonneg!~t84True!~v>:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&K!#45:!#6o<:comparison!tc>7!sL%eI!t`5:ZM!s1';!s\%!v|$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!{_=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op2!t^G3!#:@?3K!vZA1!wA<8B!v3&C!yj@CZ!sT$Checker_sou!wv?bool!#4W>!sF$1!t@A=!t@0C!zf<4find!#=7<subC!}E76eq_in!#=SdExec3evtI!#Bz9?!s<2>Riscv!sE+=machine_state!#B-92ex00!#>WcMState2MS!#7&h3mkRC!#GB?7Z_to_bv!#BZ<shiftr!y><!#E\&2!u$_6Common8PropExec7seg_rom!#@=n1!yy88!yy%_r!u5o6v_addi!w@A9bv_signedK!#L+C1!sqAD!x3&_obligation_!#G6<7add_0_r!szA;bv_un!to%!#GdgD!st'_!t|'add!#MD@3Sem5alu64K!sN@5Instr5aluop01!#N@H4sext!xco8alu!xe%!vLb8StepFast;sf_evt_step!uwHinstr08K!uwItree02!sSO1!~dD!wC<!#6aA:fetch_word!#:0A2!t0Z8is_ecallI!vhM0!yaBDecodeC:d!s-$_any!xjl8sf_congTK!ueY>!#:R&result01!yWN5!sRG;branch_cond!}&K6bv_eqb!vCt1!#3MD2w0!#5F@6!#4?%!tjk<sf_!vA&pc!#@l;sym!#AM<eq!#AM83no!#YY<7eqb_neq!#J5E8!sJF5!#GCH3!sqF!sJG7!#B:75False!#B=k<!#:$'lit!uVI5!#IsD7!#A7ov_auipc!#BuAl!#=0gF!#=06!#>^B9bv_conca!#<3o7b!un%!#4\M!#8_[store_ok!sfZ<write_to_mem!sjK6BvBase=!w/$le_byte!#b,c3Mem2wa!yB=of_natC3!x>%7tac!u7$f_equal_help!y_h=wa_of!y\'!#H>;trans!t|<9add_assoc!#EMh!#f3&_!x^'_!zqa!#Jv+7cell_at!#Sj;3nat!#4dd!t;%5csize!|zo9b_add!#G,b!#;;/=sf!w,&goal!}{N7!sRHmsize04!t}l@sf_install!u,%I!#?-C4core00K!sOJ1!tzl7sf!#esg!sw+:!#J|%mem!|wh7zhandle!ssh5z!{Tc!|H,:!~]&!swf!tj$>!#3X'bou!#]4d3Tac5dfact!#5Fh!#oY%!}>&cbytes!#ic7!#j|$1!tDhA!#6d3!x&i6c!#;hg!w~2writ!ysj8cell_up!#Xrh4ztgtC!#Sk;length!z/gA!wm%lb_of!{,m!s|&u!s|-!#G]4;ZifyClasses7rew_iff!sMB5mkrel!#?68if!#5n%!siA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!#Ag14Znat5Nat2Z9i!#vE&!#O}<div_mo!#kK=mul!sC=di!#gH<=mod_po!#5e%!#Z];!#v<-2!z+c9LiaTuning9zify_done!#PmE6!#l%8or!#C+eFrame6inside!|[g4zin!#5Oc9StoreFast=!$$K$!#K{$n!tog:zin!#8>%!v[i;!$#i$!#7Dg4Exec8evt!y1&!#qh91!s@83an!$'&a4GzAH<HarnessDefsP4JT_P!syq:loopP_head!t#d;!t#&ProP8HW_RA_GO".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** gzopen's return with input left ([n] bytes, at [dp]). *)
Lemma hwp_after : forall (usp sp1 f n dp msz file : Z)
    (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (j80 : list byte),
  1 <= n < 2 ^ 31 -> sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  rw_cells asegs m (sp1 + 72) [CB 8 j80] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (a0' : word),
      ms = MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0' a1 a2 a3 a4 a5 a6 a7
                   (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz 1) (wz n) (wz JT_P) (wz (sp1 + -64)) (wz dp)
                   (wz (f + 32)) (wz file) (wz 2147450880) t3 t4 t5 t6)
              F (wz loopP_head) fc None m' (seg_rom asegs)
      /\ munch [(sp1 + 72, sp1 + 80)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (sp1 + 72) [C8 (wz 2147450880)])
    (MS (mkR ra (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
             (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz n) (wz msz) (wz (sp1 + -64)) (wz dp) (wz (f + 32))
             s10 (wz 2147450880) t3 t4 t5 t6)
        F (wz HW_RA_GO) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessAfterP ()) [] "#&;hp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10Q!s%4g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Ug002YQ!tM$3ES1<!tD$!t<&=O1S1>Q1;O2Q11Q12Q!t@%?O1S1@!sc%3jS1A!sD'6!s^%BO1pB1!uo$Cg004LS1DQ1BO1S1Eg004lS1Fg005GS1Gg005cS1H!tC$fIO2g006AS1IfIg006]S1JQ1H!td/K!s6$<!s%-!s?$!sC%LO1S1MO2S1NO2!ss$7:S1O!w6%7TS1PfL!sf$!u?$Q!sH$84S1RO3Q1G!t8'!s%e<!s%:!sA>!s%%L!uB'!uJ,S!s,%T!s@3!s$UfMO2Q!w:$8RS1UfN!ug1<!x0&!s$&2fOO2Q1IfPQ1JQ!w>3!y3$V!sQ%S1WO2S1X!vm%oS1Yg00:=S1Zf6Q1UfP!t64!{/$[O1S1\!si']!sd$;JS1^g00;jS1_g00=7S1`g00>DS1aQ!s%7g00>cS1b!uc3S1cf5!sz$?BS1dQ1_O1O3O4g00?bS1eQ1Zf7!sF$@nQ!tB$B?S1f!}T%O2S1gg00B_S1h!}j'UfRQ1]O2!s0&!yB2!v/$iO1S1j!tM%kO1S1lO2O4Q1dQ1gO1S1mO3S1nf8!tF$C?S1oQ1nf8f8O3g00DKQ1Zf9!sC$E\S1p!s5$f9!sC$FhS1q!wM$!w3$rQ1IQ1RQ1KO2S1s!z|$R!sB$!s?'XO2!}='t!s/'u!sN'!s\$vg00GPS1wg00GlS1x!t,%f1O3pB0000i202HapB0120S1yQ1vQ1w!si'XO2S1z!t$%pB1!sI${g00HPS1|fVQ1Q!z+$Q1RfV!s0'!s;$S1}!s4'PfX!s9$!ty'!s+%Q!u_&!~#$~Q!uT,M!uT,N!uT+2!s\&S21!to'!u?%M!u?,!u9&22!u91NO2S23!u9024f1g00IAS25g00I[S26g00JA!vU'O2Q1seS27O1S28Q20f5Q!s3%9Q1t!y?$dg00JbS2:O1Q1DQ2:O1g00KNQ10f1O2S2;g00KlS2<Q10!sB$LJS2=g00LnS2>!s;'MYS2?g00N8S2@Q2@g00NXS2Ag00O8S2B!#5+$Oc!s-%PF!tJ$4O2S2Cg00PiS2D!s9$H!#4M6!#6L$2EO1S2F!|@&2GO1S2HO2!z/$QLS2Ig00R3S2JQ10Q2CQ!sx$g00RVS2KQ!sV%LO2!|f&S4S2MO7g00STQ!u>&Q2AO2S2Ng00T6f0f2Q!vv$ThS2Og00UHS2PO2S2QQ1OQ!s9%hf0f2O2Q2PO3dg00VT!u=$Rf!}v$S2Ri214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xs$4!sr$!#8`%W3S2Sf0Q2H!~4%0Q!uD%!xz$4f0f\O1i257__arith!su$5i267__sat85!s7$6i27!s7&2!s7$7i28!s7&1!s7$8!s='9!s=&3!s7$9i2:!s7&4!s7$:!sv%!tm%Q2SfT!th+T!th&g00WPS2T!sG&U!sG$S2U!uF&lS2VQ1Zg00Y5S2Wg00Z<S2XQ1CQ1CQ2X!#>6&F!w4$Wf2g00ZVS2Yg00[`S2ZfSg00\jS2[Q1:Q2SfY!t0$O2S2\fRfQfPfOfNQ!sE$fZO2S2]!s3&YO2S2^f0fMfLfKfJfIfHfGQ!so+UQ!#=|%!st%_!s@&1Ug00]PS2`fX!#9X&!zZ&aO2!#=$T<Q!#;pFS2b!tU%c!tU'!tj'S2d!uG&WO2S2e!sF-!t/+!t>2!s%/8!tD>2S2f!ul+fYQ2KQ19O1S2g!tZ%h!tG&VO2S2i!sP,!#5y&S2j!sH&TO2S2k!vz'bO2S2lfEfDfCfBOOfA!u'4!u-+<!u14!s2/7O1S2mO1S2n!u21S2o!s,%p!uF1qf@g00^0S2rQ1;O1S2sf1g00^RS2tQ1ZO1O7O3!z-$oQ1^Q1gQ!#<>-YQ1]O2S2u!s3&!#;t%mO3f?f1!s_&pQ1Z!s5-eQ1Z!#6D$vQ1Y!s3$Q2u!t'$_g00_fQ2lO1S2wQ!#>3'S2xO4O2!s$%i2;3a0'!~k$;O2i2<2m!s4%<O2i2=2ms!s4$=S2yQ2YQ2ZfP!w=&0O2S2zfOfN!{K%Q2eQ!wo'fQO2S2{!{^'fFfEfD!{d,R!{d1|!xL+Q2`fUQ!{R$!zR'}!s{$!xM&fRO2S2~!x|,VQ!yF&30!sH&SO2S31!sH,U!yF'32fCQ2lfBfAf@f?OOf>!y07!y,'!xR&33O1S34!xU-35f=Q2sf<Q!xC-i2>1z!vH$>g00a3S36!#J1$aQS37!ti&PO2S38g00bdS39Q12Q2FO1S3:g00cLS3;Q3:Q1Rg00coS3<!s4%O2O3S3=O2S3>O2Q1;Q1OQ1;f0Q2{O3i2?1b!tF$?S3?Q!tD$!ur,PQ3>O2O2Q!sA&0fP!#8?&;Q2z!sh$!u'%Q25Q1;Q38O2!sE&38Q38O3e!#F1%RO2g00dbfPO1O6!t1+g00eCS3@Q1:!sc%!t?%g00emS3A!tP'6g00gGS3Bg00goS3CQ!u~$h[S3D!u]$:Q3=O3S3EO3S3Fg00iFS3G!tS$!sA%O6!tf'FQ38Q1;eO3g00j[S3HQ1ZQ2y!zZ-Q2SfV!#7Q&3I!zb5!zX4|Q!z#,~Q30Q31Q!yG7!xk4Q3;Q1?!#J+,3!#3`6!#3Z'k!#3L,3JO!#3]/O1S3KQ3<Q1?Q3K!xf%Lg00l0S3MQ3C!t9$>!zl'<Q2EO1S3NO1O1!s\$!sA$!s{$2O3!sS-iO1S3O!sI&3O!sD%=O4S3!#KQ$5O1S3QQ2Yg00l\S3R!w,$!s+?g00mI!#59$3Sg00n6S3TQ1;f?O2Q3SO4Q!s5%FO2S3U!s8/KO2S3V!sr'S!s<%Q30!s^&!sN+OO2S3W!tH1!sT'2}!t41JO2S3X!sL4l!sL&S3Y!t#-!}:$Z!uO7!s_&fD!s^+[!sq'iO2S3\!u+42!u+3MO2S3]!u+:kO2S3^!t%&_!sX&HO2S3`!tQ3A!tQ+aO4!t-$2s!wX=!s\'E!s\+b!tB'eO2S3c!u/41O2S3d!sS&e!u5+NO2S3f!t'4\!sO&g!sM&IO2S3h!tL3B!tL+i!v0,Q3IO2!u&>Q2|!x:0Q2{O2S3j!sM-j!w%1LO2S3k!ss:~O2S3l!tU&m!sX&GO2S3n!t}3@!t}+o!w%%O4S3p!#8a5<Q!#8L+S3qO2S3r!#8O3Q25Q1AQ1@O1S3s!t1$@Q3!tz$t!#6P$3sg00nXS3uQ1ZQ35O2Q3tO3dQ25!#I_$oZS3vO2S3w!#Ir&10:S3xQ3LO1Q3v!sR&1AQ1fg011:S3y!#TJ$3zO1S3{Q3TQ3zQ1hQ!s?$Q3PQ3QO4O2S3|!tR&{g011fS3}!s{&|O3dg012WS3~Q!#^@%13iS40Q2WQ2Y!z2=!s+%oQ3n!x+&k!wS4!#9{&W!#=9%!|;-Z!x-:!#>D,V!#>D-!y:+VQ!~'0QO2S41!ss1bQ!{W5!#>m,!#>K$!tZ-f!tZ>fUO2S4!sT'S43Q3hQ!{F%O4S4!}MD!#5Q$S45!s{0XO2S46O2S47Q3_O4Q!#5?5c!s`&8Q!#503fC!t^+9!tV%:!u]02SfW!#;B%O2S4!tj;!sX1S!#Bp-!t-+<Q3l!tL30O2S4=!sG&>O4Q!#5G+eQ3`Q3aO4S4?!vB%f?Q3rf>Q2sf=!#Ae,2i2@1tpB012@Q3BQ3CQ2{Q3EO3Q2{f0O5Q!#=k'!}J$!}$4!#<d9!#KH-!s22!#Im4!#L%1!sV+[!#=&14@!s3/A!sD1!s$5S4B!#=Z%4BO2O3S4Cg0151g015]!#=+,<Q1iO!#=Q/!t&$!#=Q,R!sA-@!sA-2Q3NO1S4D!#NF0!s%1!#Wm&!ti1EQ3<Q4DQ4E!ti%FO4S4GQ3Q!~K$pf>Q2O!~d%6OS4H!y3$!#Mp&1RO2S4IO3S4J!#G_>!t`0!s2'!#MY2!tg3KO2S4L!s}7<Q33O1S4M!sS,NO2S4On010!s#$20000S4P!#7<7!#74'4CO2S4Q!#74&Q!#7/%rO2Q4QO3dQ!#6w&Q3xQ4C!#6r-!#6Z4!vR$O4O2S4R!#6Z&Q3}!s^%4R!#6U$7<Q1;Q!#6J1!#3;-4:Q!}U2!}$&m!|e%!|T'S4Sf?f0!|V8A1y!|V$A!x$%Q!w{'g018NS4TO3g0193S4UQ1:Q3rQ3DQ4DQ1:Q4FO3O3Q!s?+!wB%3QO2S4VO3!v}-101Q4Pg019XQ4JQ3qQ4KQ4NQ3Q!yb$FQ25!v3$KO2!s1'NO2O9O4g01:nS4WQ2O!s`$v!sF&!yb%X!#Zz%1RQ!#J`$4IO2S4YO3S4ZdQ4ZQ!#Zy$1R!#K|%2Og01;JS4[!sW&2iO2f0O2!wr$!#L8%!#LW$U!sY+Q4[f!t@%!sL/!#S|%F!sJ,1!so+g01;gS4\!tm%f2f1O!zA$]!#eg%!s@+1f0O3O1!sj,2f1!t5+1!zT$^Q4]!sF,3f2!sF0g01<@!tH%f0n20!w:'1!{:$!#f%&Ai2B1x!s1$B!u/&4^pB112A!s+$Bf0fV!vD$rQ1uQ1yQ1{Q1|fZ!#hD-ZO2Q!#h9-\!#h97~Q21Q22Q24Q28Q20Q29Q1tp-!vL%dQ!#fD-Q2;Q!#f3'1<aS4_!#cn+?Q2@!s%$Ag01=ES4`!sB7Q2=!s=9!u^$!#f0+4O1O2g01=iS4aQ2CO4Q2MO7S4bg01>P!sj7f3O6S4cO7Q2rQ2@!tr$?4!tSVCQ2I!tY'!zu$d!tL&O6O8Q2NQ2R!#eQ$!#eE$!#e<$!#e4$i2C4__p!#eB$C!vd'F!#v[&4O!xh$S4e!yM$!yj&Q1R!zA$?XS4f!wd/!#e^$!s+$Cf0Q1If^Q1NO2f^fDO!#ds$!#eZ%!#e8$!#eD-!#e9$!#e--O3i2D1H!s3$D!}6'2!w+$@5fU!yb3Y!yb/Y!yb2[!#nu=H!#`e$4gO2S4h!#n}+4g!#n}+JQ1K!s7$S4i!#o0'4j!s/'k!#o0/4g!#o034l!#o0/4iO2S4m!#o0/4n!{C5f4Q27O1Q4jf8!s0%!#nq&!{N;Q!{I9Q!{D:4b!yrCg01AIS4og01B0S4p!{]-KO2S4qQ12!#{N$3!z4'!{7+Q!|bW4dQ!|P/!{bD4oQ!td%4qQ1:!tT-!{bC!{Q&4eQ1If0!zg$O2!{c'R!{W%If1!ws$!yP-!#n$$`fFO!st%5i2E!#m,%!{'%E!{'-!{IBi2F!sa&!{x%F!sg%O2O6Q4Yf0O!s=%D!#7F'!#9L&kO2Q4Y!#7P%e!sE'J!s5%O4!#>f&vQ4JO3Q2T!s4&2OQ2VQ1ZQ2WQ!#m}>!#dw%U!#HM+[!#]C&4rfTfS!#mr$!#JM%\O2S4s!s3&[O2S4tf0!#]i+fJfI!#Ip-!#e0-4u!#Mj/Z!#e0/4vQ2dQ2^Q!#kN-[!#d~&4wQ4!#`u+!#9A%O2S4xQ2iQ2l!#^y&OOfCQ2qfBQ2sf1Q!#i^F[!#i^$4y!s3&!#i^,A!#i^0!s5+!#iT,4yQ!#i7-!#i0&!#i&&!#h|%4z!#QuEaQ3`!#Pg%]!#M081UfX!#Qu3!#Q$2!#Qu6W!#Qu7k!#Qu0RO2S4{!#D/05Q47!tZ<W!#Qu4!#PI'gQ3XQ!#Ox$O4S4|!#QRB!#Tg$S4}!t3'^O2S4~Q43O4S50!#TS547!sY%51Q3VQ3[!u@,!z>,X!#Q0+5!#[?@!sX'T!#Q05Q3dQ!#]-$!#TL'_!#T%+S53!s,%4f@!#Ft$f0Q4LQ!#J12f?Q2sf>!zR/!#jH$!#jE%37Q4TQ39Q3:Q!#kB%!tX%Q!#kB%!tf+3S55O2S56!#kG1d!sx'S57!#kB1Q1RQ56!uH$5!#[e$;Q2d!#j|'2d!sd$!#vO'UQ4Y!sV'3A!sc+6!#R|%4TQ!#jG'55O3O3S58Q3G!s?$!s9&!#j?&58Q2d!#j?$!#SM%4zQ!vJ$4O!v12!#i3E!#S549!#Nz159!#O535:!#Ra%5:!v\%;Q!#i82j!#RX-!si$!#RX6Q!s<$55O4S5<!#Q]&!|7%!{G4!zr8!z'&d!#Wy&5=!zz-52Q!ya%f@!#Q03<Q!#Q$,5>O2S5?!yg4!#Po/5;O2S5@!#Po14OO2Q5@!#Po25;!#Po@!ud$O4O2S5A!#Po-!s^$5A!su$!#`A%Q!#`<Ji!|Q$S!|e0!v@+h!#56,{!vd:c!}U+]!#4w0SO2S5B!s\04}Q4~!sh4jO!#a;448!wY,O4S5C!#4hB!#7Z$S5D!s|']O2S5EQ3gO4S5F!#7F+4>Q3kQ3bO4S5G!#4Z+\O2S5H!t':!sI%_!yF+IQ3^!#`4143!#6i&S5JO4S5K!yZ$AQ5?f@Q2sf?!#TQ-!#]|%!}L$!#]q$!#xh$1BSQ5?g01CgQ!#x[$1jO1S5LQ3;Q5L!}K1!}T/S!|{3MO1S5NQ3<Q5LQ5N!}$%OO2Q1H!#[M$2S5P!#4h1!{T41<!~V7!s8$2m!~?3!tL/QO2S5R!#5_+S!#5_25PQ5!#y|$5S!#5_%5R!#5_'5RQ5R!#5_/5P!#Be%5?!#8a$g01DGQ5>Q5P!#CA$U!sD%Q3DQ1?Q1:g01EcQ1?Q5LQ3:Q5OQ2[!#|''!#6+%Tg01FKQ5?Q5O!sl$!tM&TQ5R!#6'/!#CBHV!#:_+\!#CB&5UfU!#CD&!sE%f!zX$VQ4sf0!$2J$!#C:&!#;x-!#C8-5W!#?,/[!#C8/5XQ2dQ2]!#C8/\!#C8&5YQ2^!s>,!#NR&S5ZQ2eQ2l!#{5&OOfDQ2qfC!#C8L\!#C8$5[!s3&!#C8,B!#C80B!#C855[!#C8E!|j&!~\5!~//5=!~/'O4S5\Q5HQ!}3=!#:{3!#fu4!s8-5M!{;/]!{N5^!#:q&^!|o%_g01G_!#:P%!#|M'1HQ!sc$2O3!z#$S5`!#:U/!uV/!u7%!ub0I!#4/%5RO2S5a!#4#'5J!#5t$!$4;83Q2pO1S5!$I++2S5c!#4:3!#:L0_O2S5d!#:L15?O2Q5d!#:L3_!#:LA`!#:L'e!#:L/_O1Q5e!#:LV49Q3X!#9d%W!#7F3!{K'Z!{c+f!#9P+!#:$1!#Hn7Y!|g1g!#:x'f!#:x0TO2S5h!wk1DQ5E!t`<Y!},+i!#JP551!{#,O4S5j!#;2B!#=G$S5k!t6&4tO2S5lQ48!#=?-5=Q3]Q45!s{%m!tb02SfZ!#4P'nO2S5o!t::!s[1V!#4F0p!#;X'qQ4=Q43!#=Y-3g!#=Y&S5r!zh&BQ5cfAQ2sf@!#;U6TQ5R!#;U+Q37Q5R!#HZ3!}_5<Q!$RB&!}P,sO1S5t!#I'%5t!}U%uO2S5v!#;<1f!#:E+w!#:E3QQ5v!#:E$w!#H~&f!#H~+f!sd$!#:E,!#:B%RO2!s^'3A!sk+!#I-&5R!#I-,u!#:$$xQ3G!s?$!s9&!#:%'xQ2f!#:%UW!wz,]!xW&fV!#:$&!#9~%^O2S5yQ5Vf0!$EL&!$5#&!sb'Y!x^/!|:0\!|:/Q2dQ4t!#9x/]!};&Q!$F<&!#8t%!{n$Q46Q2l!$6'&OOfEQ2qfD!#9rL]!#9r%z!s3&!#9r,C!#9r0C!#9r6z!#9rM!}D-5mQ!|625qQ5a!#R|%{Q3ZQ!{P?!$7|H!#:/4!#:21s!{M/|!{^1O1S5}!s95~!#:E&~!{n$60Q!$8J5VO1S6!#yr/!sq$!#N@+!#:n/|!#:n&uO4S62!#:n0!vR:!vA%!#3h8!#7Q&S63!#Ip-!vh$!#:|2<Q!#:t/64!#3Y3!#:t/60O2S65!#:t2cO2Q65!#:t260!#:t@!ua$O4O2S66!#:t-!s^$66!#NBW[!uh$S!#6;/!v7'4w!#:b,h!v[94v!#:H'W!#:H0UO2S67!zq1kQ5!$'F2Q4x!#OP>4~!wa&8!#9H+O4S69!#:GB!#=B$S6!$,b&4sO2S6;Q51!#=$-5=Q3fQ4}!s{%<!sR'rO2S6=!t$:!sI%u!un'5a!#OO$6>Q41Q5G!yQ&CQ6!yV$sfA!#9e6xQ2f!#9e02]!#9e0]!#[<&]!|G%?O2S6@!#97+AQ1CO1S6AQ2OQ6Ag01HKS6B!#c,$0Q1c!wP&Cg01IKS6CfAf0g01JOS6DQ1c!#h&&lO2O2S6EO3O2Q2r!s|&F!#|]/0!sp%Q6CfAg01KLS6GQ1UQ4yg01LSS6HQ1b!}L$1Q!t'%2bO2S6IO3S6JO2S6K!#;0'6L!$IL2ZQ6@O2O2Q!sA%2OQ2PQ2OQ1OQ!uT'f!tP/!s`&4yO2Q!t1%MO2Q!u%4!tB,g01M3S6NQ1E!sj&@Q!u7%!#gp$]O2S6OQ!u<+S6PO1S6QO2!sR%!t>%6OO2S6R!tC$!s%$N!wQ$EQ1C!#rw%6S!sV$O1!s,+QQ6R!#=S%6S!#t6%!sB%O2Q4W!s>$RQ6Qg01MPS6TQ6PQ6Og01NcS6U!~S$PQ6OQ6O!sT$0!u#&UQ1]!t},O2Q6Pg01OA!uC$!s?+3O4S6V!s_&!sk%!$$|$!u@%WO4O6O3O4O8!s>$EQ6IO2O8!yt$!vD'Q!w$&X!s6&R!s6$!#m{$1CQ6JQ1C!wo&!wg$!$$B$!wq'B!w,&5[Q!y90!sy$YO2O3i2G1o!wl$GQ25Q6AQ6KO2Q6M!#ot,!{;%!tK$1cO4g01Od!s8&O!$Up$Q1`Q1cf!|1$Z!$Up,6[Q1bQ6ZQ1cQ6Rf9Q!$?W%_O1!ts$_Q6ZO2S6\!#B6%!sA%g01Q>Q!sb$O2Q6\O3eQ25g01RLS6]Q1cO2S6^!ul$]Q1cg01RkS6!sr$1O3e!xF'!xj$6T!w@$PQ!x<&O!s5'W!w^'!xN%V!wS+<!$QD,!}Z']O2!|2'3A!|>'!#Vw&2]!#CZ+6?O3S6`O3S6ag01T!#3]$!s>%!#C_$6Ag01UM!v^&a!v8$EO5S6b!w}'XO2S6c!#sn%6AQ6bQ6cQ6A!#D6RX!#CR+^!#D6&W!#D8&!#D6%_O2S6dQ5yf0!$b^+fMfL!sb,Z!#D6;]!#D63s!#D6/^!#D6&4t!#DK-!#D6%2^Q2l!$S=&OOfFQ2qfE!#D6L^!#3>%e!s3&!#D6,D!#D60D!#D656e!#D6L!#;3-6<Q!#:7'!#9h$!s2&3!#O/-O4S6f!#9y6!$?N?!#C|7!#DB1!s>-6!#Ch$6g!#Cu,6h!#D02!s$3S6i!#D@%6i!#:w$jg01Vdg01WP!#DD,[!#D<-!s}$!$U[0<Q!$V$2!tW$2O3Q6?O4S6k!#DF%!v#$!#x_%Q6J!xJ,S6l!#C20jO2S6m!#C2164O2Q6m!#C23j!#C2Ak!#C2'n!#C2/jO1Q6n!$<?$X<!|\$!t_%fA!~-&4tQ6`O3!}P%!#6`%40!$M<$YVS6oQ1CO2Q1hQ!s1$g01Z?!#AA<!s+%b!y4$S!#x{/!#@Y&5Y!#B_+!#C71!sJ,X!#Cm'Z!#Cm0VO2S6p!s\06:Q6!sh5Z!#X_>5E!#X='!#Bk$!$UyD!#F5&!t+%VO2Q68!#F#-5=Q3WQ5D!tz,Q5UO!#xR?5W!#C[,!#Wx063!#EV-O4S6qfD!ww&64Q4VO3fCQ2sO5f0O4!}w&B!#HU%6lO2S6rf0g01ZhQ6rO1O;Q25!#<0$!#9r%CQ6JQ6J!#6v%!s5'Q1CeO3g01\9!#6xLY!#6<+_!#6x&X!#6z&!#6x%`O2Q6df0!$'c&!#6w$!s_,[!#6u;^!#6u25V!#6u/_!#6u's!#72-!#6u&]Q2l!$sH&OOfGQ2qfF!#6uL_!#6u%s!s3&!#6u,E!#6u0E!#6u6s!#6uF!xJ$!#h`%Q6YQ6Y!}[+0g01]MS6tQ1D!#?-$!#?g-AO2!#?d+O2!sJ+!$DS%HQ16O1S6uO2S6vg01^ZS6w!sL+5zf0Q6Hg01_ef0!#6'$xQ6uO5g01a6Q1ZfDQ6ef1f=!s9$bJQ!$4,&Q6eO!$:k$UQ6eQ6HQ1cO1S6yO2!$4?%O1f0!sU-s!sU,sQ!sM-S6zeQ6zg01cTQ1ZfF!#GO+`!w@&{!#CR-S6|Q2wf>g01dnS6}g01eJ!s_&{f3Q1b!v9&EO2S6~Q6_Q2wO1f?!#Bi5~!y7%5Q6]Q6!s6$1O2O:O7!$ru$Q6CfFQ6|g01fa!sl$S70O3O2g01gnQ1ZfGQ1Ufa!tu%71f4!tL,FO2S72Q2wf@!tG57!$'o$6^Q6}O;!yB%Q6CfG!ur&71!#F</70O3Q71g01iBS73!t5%2wO3O4Q!y--73f5!s@+!xy,6vQ!xa-1Ufc!t~$f0Q!xZ&Q!vc$jQQ1Ufd!%3X$6uQ1RO3S74eQ74!#I;&Hg01k[Q1BQ70O2S75O1S7!#Uo%10Q76Q6uO3g01l;Q1Uff!v6&7Q6y!xq$uf6Q2QO6!$A,&UQ77!#Js-S78eQ78g01m!t[$g!sg&9!sg,7!sg,U!sg$9!sg,Q6u!yl&S7:eQ7:g01ngS7;!sU,1Ufh!s{&<!#N<,7=!sb$S7>!se$!t,-<!$Le$!t$-?g01oNS7@!#3$&GQ10f!$A~$B!s4%Q10g0203Q1G!$K`$O!$F>$A!sK%S7AQ7>!t0-!se-RO1S7BO2S7C!tC$g020QS7D!t;'!s%/U!s`0!s19!$O'$0!x0%g0217!tn+1ZQ1U!tn&4O2i2H1m!s]$Hi2I1n!s1$IS7EQ7=Q7CQ!tR_7EQ7<Q7<!y_&7<O2!wD'Q7Bg022>S7FQ6]!t$,6H!sH$!sx86]!zP+f0O1!#;B&S7G!}6$RQ4XO<S7HOBQ6u!s%$vOBQ4iQ4i!s_&!xT%!zt$!s=$O3eS7IO<f0O4Q7?Q!yJ&R!yJ&i!yJ&J!yJ/KO2!{/-J!#|Z$2S7LQ!y2=7!%7]$RQ4XQ7K!s_&7BO2!v}dJQ7J!v}'J!v}0Q7HOBO<f2O4Q7L!uQ$!#7;&1Ufj!uQ&MO2S7N!{`&7MQ6yO2S7O!{[&PO2Q1FQ!sG0u!#7i+7Qg022cQ7NQ7P!sL0!w|/uO1S7RO2S7S!s_$g023L!sZ$NQ25p-0Q7N!w]$!s1%Q7NO3eO3!vmA7OQ7S!v\dMQ7M!v\'MO2Q6yQ7RQ!zQN7GQ1c!z%&<!z'+7IO<O6f:O4Q!vA$42Q75O1!wD&!#69$!$P30n!$P3-nO!$P30p!$P364hQ4kQ4lQ!$N^0g024Wfs!su%!$Ye&Q1QQ1R!$Yg&10ftQ1Ug0258Q1Qg025Uft!#Am&1P!s2&S7TO2!$Ye+262!s?$Q25Q26g026YO!$Q='QO2e!#AH%!uY%T!sB%7T!s}'6}g027?fu!t&&UeQ7Uf0Q1wQ1vf5f0f1O2i2J1!%Cm$JQ1vQ2!%;G$Jf6!$Pr$20f3!sW&:!sW%!sR,4m!sR&;!$QP'6!sR&@!sR31z!sR&A!$Qr&!$ZEE28S!$QwN!$P+@!%@V/!#eO&7VQ4aQ7V!$PoH!si$7V!si&6uO2O3Q4a!t&4lO2!$R`-!$Zv$!$Q5>!s+$!$Yi%g0297S7W!xH'!wx$]O2S7XQ7X!#;x'7X!~u%!sF%l!#Fq$!w:%!$Yo/4fp+01AO!$QW%!$QL,Fi2K2z!%@h$K!$Q@,9!s8-!$Qj-KQ!tc/v!tc&YQ7Y!tc,Y!tc+v!tc+Q4fO2ei2L2H!uq%Li2M2H0!s2$M!#a=$!t5-!$Ry5!t}%!s+$Ei2N4cstr!s4$Ni2O3HB!sq%Oi2P6Ha_st!s6%Pi2Q6Hl!s6+Qg029Q!#K<27<!#@8%!#K2+S7ZQ7<Q6uO3eg02:^Q!s7,S7[eQ7[g02;g!sq4J!#:_%!sq/\fOfOQ7KQ70Q6uf3f2f1fFg02=?Q7\Q7J!#D/$Q6uf0Q2QO7O;Q1oQ7\fOQ6CfOQ6GQ7K!#Ep%O3g02>NQ1ZfPfP!#F@&M!#I&/7]Q70fFO6!#M@%PQ6CfPQ!s=$O3O3Q6CfQ!#Io+k!#E\%!#G&21Cg02?`!#QNLi!#Pm+o!#QN&hfgfffef!%B6&p!#P|&foO2S7^f0fcfbfaf`f_f^f]!si,k!#QX;n!#QX2!sw%mO2S7_!#Qb/o!#~i'!sH$lO2S7`!sE,n!#Ql'!sE$jO2S7aQ2lf[fZfYfXOOfWQ2qfV!#QvLo!{{&b!s3&!#Qv,U!#Qv0U!#Qv57b!#QvF!#xED!#XF&67!#Y<,f\O2S7c!s8/aO2S7d!#Xv2!v>+l!$4]&7e!#Z|+!s`%eO2S7!%#r>!wr&k!$4g/7!$4g+!sl$`O2S7h!#\`0fO2S7i!#Zf=f!#\Y&S7j!t@&7!so$!%'Z<k!$5<&7l!u?3cO2S7m!u?97a!t8+n!sU&^O2S7o!t`3!#\G&S7p!#]tH!s\$[!s\+q!t?'_O2S7r!u>8fiO2S7s!sZ+t!u9+dO2S7u!s[&5=!s<&!sq$v!tB3!#`w&S7w!#^x,!}'+l!$6y&7xO!$X^Hh!}]/S7y!#_I,!u<8gO2S7z!wL3bO2S7!#_s-!s<$!|X$|!sn,6p!u2&!#az%O4fTQ2qfSQ2sf0!#fy,7~g02@nS80!#4c:!|SE7pQ7o!uB%!y6,!yp4n!|1'81!uJ3gO2S82!v]?!|1%m!|1083!v`'7{!|#1h!wX;!~2&S8!x=0fnO2S85O2S86!u5<m!|#'87!u5,!~657!#h+%7!%;M3!#h'&S88!{`H7|!sp%!tV%7^!uJ,!y=1kO2S89!t'+:O4Q!~s+5=Q7dQ7j!{#7n!{#'8;!{#Jj!{#08<!{#-!|r$!|h+63Q7vQ!|F%!z:$VQ2qfUQ2sf2!$2>-YQ2ZfhQ8;!#;A&fcQ7^Q85f0!#;0-f\Q8<Q83Q2dQ7`Q2fQ81Q89Q87Q7sQ2l!#9y$fWOO!t7-!#9{Hn!#9{$8=!s3&!#9{,T!#9{0T!#9{58=!#9{=f0Q80Q!|ZT}!xg+!~D+!zK7!|Z'>!zK-i!x-?!|P%l!|P1!%Hd'7d!|P'!}>27qQ!#6d9!#;=$!{{'@!tV-!xu'8:!xu/!{U984Q86Q7n!|[/5=Q7hQ!|5%!zB3m!zt+A!ztJi!zt1B!#6uBhO2S8C!uE-!#5%&63Q7oQ!#:V&O4fUQ2qfT!z'2!{<&gQ8A!{:'fbQ85Q7_f0!{:/f[Q8BQ8?Q2dQ89!{<$>Q7aQ8@Q8CQ2l!{:%fVOO!t79!{<>m!{<&D!s3&!{<-S!{<1S!{<7D!{<6Q5Rg02AHS8E!{1&7~!ua&fQ7x!u_'faQ7_Q7`Q5R!u`/fZQ7yQ7g!}x$aQ2fQ7eQ7sQ7lQ7zQ2l!#qK&OO!#:E98F!ue>l!ue&G!s3&!ue-Rf0O3S8H!uh,!s8&I!s8$eQ1Zf0O2S8J!uu&0Q8G!uu$S8KO2S8LO2S8M!#kT$2WQ8FO2Q8EQ8HQ8Mf!s1%IQ8Lf1!s1$JQ8Kf;f:!y9'!s$%i2R2m!#Mn$Ri2S2W!#O/$Si2T2MU!s2$Ti2U3zhI!s3$Ui2V5Hl_s!%k_$Vi2W5Ha!s5'Wi2X5Hn!s5'Xi2Y3zhT!s3$Yi2Z4zhS!t;%Zi2[4zhL!s4%[i2\2C!%+E$\i2]2M!t<%]i2^2HB!s2$^i2_3zh!s3%_i2`3zhS!s3$`i2a3zhL!s3$aO<i2b3sf!#R{$bOB!s-A!$|'OTQ5n!#w2+Q4tQ2]f0!${[-fHQ5pQ5!yd$46Q2fQ5fQ2eQ5iQ42Q2l!$z^$fCOOfBQ2q!$E/$!|HF6OQ!$8d$!yW-@!|>1@!#vI6O!#KQI4Sf?Q4O!%=D43e!%=4%42Q4IO3!$7Y+OB!vb+1UfUQ2LO2!sD,!s+$!wf%T!w&PO!#5u&UO2!$cA-iQ42f0!%^?-fC!#6H+Q!#Pv;T!#Pv2!%e>&g02Ac!sS-fU!#Pv'!%f&,!#_l'38Q2l!%_;$f>OOf=!sl+C6O2f<!#5YLU!~r&N!s3&!xA-;!xA1;!#5Y6N!xAJ2Z!$6`'1UfR!%t+$2!%r6,31!u`+fMO2!vs'!%aq$!vy,N!vy<Q!vy1~!vB$!su$N!vv/R!#Tn0O!sB/Q!v}&f?Q2lf>f=f<f;OOf:!v|+DOO2f9Q2sf8!zU0!u_$]i2c3H8!#gy$ci2d4Hu47!s4$di2e3Hsu!s3$ei2f3Hsl!s3$fi2g4Hs3!vJ%gi2h2H!#qr$hi2i3j!su&i!s+$Hi2j2fc!s2$ji2k1F!s1$ki2l2t6!s2$li2m2t5!s2$mi2n2t!#a?$ni2o2t!#aQ$oi2p3s1!t$%pi2q2a!tu%qi2r2a!so%ri2s2a!so%si2t2a!so%ti2u2a!so%ui2v2a!u1%vi2w2a!#v#$wi2x2t!s>%xi2y2t!s>%yi2z2t!tF%zi2{2tp!s2${i2|2g!s2%|i2}2r!#gd$}i2~4fil!v~%~i303mszpB0130i312d!sY$3!t'%Ii321f!s7$2i333s!%>t$33i343us!sQ%4o").
Qed.

(** gzopen's return with no input left: the handle kept in s10, the result 0, the exit; no store. *)
Lemma hwp_after_e : forall (usp sp1 f dp msz file : Z)
    (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  evt asegs (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
                         (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz 0) (wz msz) (wz (sp1 + -64)) (wz dp)
                         (wz 0) (wz file) (wz 2147450880) t3 t4 t5 t6)
                    F (wz loopP_exit) fc None m (seg_rom asegs)))
    (MS (mkR ra (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
             (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz 0) (wz msz) (wz (sp1 + -64)) (wz dp) (wz (f + 32))
             s10 (wz 2147450880) t3 t4 t5 t6)
        F (wz HW_RA_GO) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros Hs32 Hsl Hsu Hu47.
  unfold HW_RA_GO, loopP_exit.
  replace (sp1 + -96) with (sp1 - 96) by lia.
  zstep. zstep. if_true. zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** ** The A level *)

(** [hcellsP] without its frame cells at [sp1]: the last VLA's base at sp1 + 128, the junk up to the saved
    registers, the saved registers, the fake frame's descriptor, the name and the shadow, the mode cell's VLA. *)
Definition hcellsP_rest (m : mem) (usp sp1 f : Z) (rsav : list word) : Prop :=
  (exists vb, rw_cells asegs m (sp1 + 128) [C8 (wz vb)] /\ vb_okP usp sp1 vb)
  /\ (exists jb, rw_cells asegs m (sp1 + 136) [CB (Z.to_nat (usp - 104 - (sp1 + 136))) jb])
  /\ rw_cells asegs m (usp - 104) (map C8 rsav) /\ length rsav = 13%nat
  /\ rw_cells asegs m f hw_hd
  /\ rw_cells asegs m (f + 32) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]
  /\ rw_cells asegs m (f ≫ 3 + 2147450880) hw_sh
  /\ (exists jv, rw_cells asegs m (sp1 - 96) [CB 96 jv])
  /\ (exists je, rw_cells asegs m (f + 64) [CB 4 je])
  /\ (exists ve, rw_cells asegs m D_defs.ERRNO_A [C4 ve]).

(** The harness's memory before the loop's frame slot is stored (gzopen's return, and the exit when no operation
    ran): [c80] at the shadow base's slot +80. *)
Definition hcellsP_j (m : mem) (usp sp1 f : Z) (rsav : list word) (c80 : cell) : Prop :=
  (exists j0 j1 j2, rw_cells asegs m sp1
     [CB 32 j0; C8 (wz (f + 64)); C8 (wz sp1); C8 (wz (f + 32)); C8 (wz f); C8 (wz f);
      c80; CB 8 j2; CB 32 j1; C8 (wz f)])
  /\ hcellsP_rest m usp sp1 f rsav.

Lemma hwa_rw_addr : forall (m : mem) A A' cs, A = A' -> rw_cells asegs m A cs -> rw_cells asegs m A' cs.
Proof. intros m A A' cs E H. subst A'. exact H. Qed.

Lemma hwa_size_map_C8 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; cbn [map cells_size csize length]; lia. Qed.

(** The frame at [A] in five pieces around its three 8-byte slots +40, +72, +80. *)
Lemma hwa_frame5_split : forall (m : mem) A (pA pB pC : list cell) (x40 x72 x80 : cell),
  cells_size pA = 40%nat -> cells_size pB = 24%nat -> csize x40 = 8%nat -> csize x72 = 8%nat -> csize x80 = 8%nat ->
  rw_cells asegs m A (pA ++ x40 :: pB ++ x72 :: x80 :: pC) ->
  rw_cells asegs m A pA /\ rw_cells asegs m (A + 40) [x40] /\ rw_cells asegs m (A + 48) pB
  /\ rw_cells asegs m (A + 72) [x72] /\ rw_cells asegs m (A + 80) [x80] /\ rw_cells asegs m (A + 88) pC.
Proof.
  intros m A pA pB pC x40 x72 x80 SA SB S40 S72 S80 H.
  apply (proj1 (rw_cells_app m A pA (x40 :: pB ++ x72 :: x80 :: pC))) in H as [HA H]. rewrite SA in H.
  apply (proj1 (rw_cells_app m _ [x40] (pB ++ x72 :: x80 :: pC))) in H as [H40 H]. cbn [cells_size] in H.
  rewrite S40 in H.
  apply (proj1 (rw_cells_app m _ pB (x72 :: x80 :: pC))) in H as [HB H]. rewrite SB in H.
  apply (proj1 (rw_cells_app m _ [x72] (x80 :: pC))) in H as [H72 H]. cbn [cells_size] in H. rewrite S72 in H.
  apply (proj1 (rw_cells_app m _ [x80] pC)) in H as [H80 HC]. cbn [cells_size] in HC. rewrite S80 in HC.
  split; [exact HA|].
  split; [eapply hwa_rw_addr; [| exact H40]; lia|].
  split; [eapply hwa_rw_addr; [| exact HB]; lia|].
  split; [eapply hwa_rw_addr; [| exact H72]; lia|].
  split; eapply hwa_rw_addr; [| exact H80 | | exact HC]; lia.
Qed.


(** The frame at [A] in two pieces around its 8-byte slot +72 (the shadow base's slot on the g14a build; +80 on the
    old one). *)
Lemma hwa_frame1_split : forall (m : mem) A (pA pC : list cell) (x80 : cell),
  cells_size pA = 72%nat -> csize x80 = 8%nat ->
  rw_cells asegs m A (pA ++ x80 :: pC) ->
  rw_cells asegs m A pA /\ rw_cells asegs m (A + 72) [x80] /\ rw_cells asegs m (A + 80) pC.
Proof.
  intros m A pA pC x80 SA S80 H.
  apply (proj1 (rw_cells_app m A pA (x80 :: pC))) in H as [HA H]. rewrite SA in H.
  apply (proj1 (rw_cells_app m _ [x80] pC)) in H as [H80 HC]. cbn [cells_size] in HC. rewrite S80 in HC.
  split; [exact HA|].
  split; eapply hwa_rw_addr; [| exact H80 | | exact HC]; lia.
Qed.

Lemma hwa_frame1_join : forall (m : mem) A (pA pC : list cell) (x80 : cell),
  cells_size pA = 72%nat -> csize x80 = 8%nat ->
  rw_cells asegs m A pA -> rw_cells asegs m (A + 72) [x80] -> rw_cells asegs m (A + 80) pC ->
  rw_cells asegs m A (pA ++ x80 :: pC).
Proof.
  intros m A pA pC x80 SA S80 HA H80 HC.
  apply (proj2 (rw_cells_app m A pA (x80 :: pC))). split; [exact HA|]. rewrite SA.
  apply (proj2 (rw_cells_app m _ [x80] pC)). cbn [cells_size]. rewrite S80.
  split; eapply hwa_rw_addr; [| exact H80 | | exact HC]; lia.
Qed.

(** hcellsP_j's frame run, its first 72 bytes (g14a: the fake frame's shadow is in s3, no frame cell). *)
Definition hwa_pA (sp1 f : Z) (j0 : list byte) : list cell :=
  [CB 32 j0; C8 (wz (f + 64)); C8 (wz sp1); C8 (wz (f + 32)); C8 (wz f); C8 (wz f)].

(** The stack from the VLA's base to [usp]: the VLA, the frame, the last VLA's base, the junk, the saved
    registers. *)
Lemma hwa_rest_stk : forall (m : mem) usp sp1 f rsav,
  hcellsP_rest m usp sp1 f rsav -> stk asegs m sp1 (sp1 + 128) -> sp1 + 136 <= usp - 104 -> 96 <= sp1 ->
  stk asegs m (sp1 - 96) usp.
Proof.
  intros m usp sp1 f rsav ((vb & VBC & _) & (jb & JB) & SAV & LEN & _ & _ & _ & (jv & VLA) & _ & _) STF H1 H2.
  pose proof (stk_of_rw_cells asegs m _ _ JB) as S1.
  pose proof (stk_of_rw_cells asegs m _ _ SAV) as S2.
  pose proof (stk_of_rw_cells asegs m _ _ VLA) as S3.
  pose proof (stk_of_rw_cells asegs m _ _ VBC) as S4.
  rewrite hwa_size_map_C8, LEN in S2. cbn [cells_size csize] in S1, S3, S4.
  rewrite Nat.add_0_r, Z2Nat.id in S1 by lia.
  replace (sp1 + 136 + (usp - 104 - (sp1 + 136))) with (usp - 104) in S1 by lia.
  replace (usp - 104 + Z.of_nat (8 * 13)) with usp in S2 by lia.
  replace (sp1 - 96 + Z.of_nat (96 + 0)) with sp1 in S3 by lia.
  replace (sp1 + 128 + Z.of_nat (8 + 0)) with (sp1 + 136) in S4 by lia.
  apply (stk_merge asegs m _ sp1 _ S3); [| lia].
  apply (stk_merge asegs m _ (sp1 + 128) _ STF); [| lia].
  apply (stk_merge asegs m _ (sp1 + 136) _ S4); [| lia].
  exact (stk_merge asegs m _ (usp - 104) _ S1 S2 ltac:(lia)).
Qed.

(** A write inside the frame's slots [sp1 + 40, sp1 + 88) keeps [hcellsP_rest]. *)
Lemma hwa_rest_store : forall (m m' : mem) usp sp1 f rsav,
  hcellsP_rest m usp sp1 f rsav -> munch [(sp1 + 40, sp1 + 88)] m m' -> wmono asegs m m' ->
  sp1 + 136 <= usp - 104 -> usp <= 0x800000000000 -> 0 <= f -> f + 128 <= sp1 - 96 -> 0x7fff7f800000 <= sp1 ->
  hcellsP_rest m' usp sp1 f rsav.
Proof.
  intros m m' usp sp1 f rsav ((vb & VBC & VB) & (jb & JB) & SAV & LEN & HD & NM & SH & (jv & VLA) & (je & ERR)
    & (ve & ENO)) MU WM H1 H2 H3 H4 H5.
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (Q : f / 8 < 17592186044416) by (apply Z.div_lt_upper_bound; lia).
  assert (Q0 : 0 <= f / 8) by (apply Z.div_pos; lia).
  split; [exists vb; split; [| exact VB]; apply (rw_cells_transport asegs _ m m' _ _ VBC MU WM);
          cbn [cells_size csize disjoint_from Nat.add]; split; [right; lia | exact I]|].
  split; [exists jb; apply (rw_cells_transport asegs _ m m' _ _ JB MU WM); cbn [disjoint_from];
          split; [right; lia | exact I]|].
  split; [apply (rw_cells_transport asegs _ m m' _ _ SAV MU WM); cbn [disjoint_from]; split; [right; lia | exact I]|].
  split; [exact LEN|].
  split; [apply (rw_cells_transport asegs _ m m' _ _ HD MU WM); unfold hw_hd; cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  split; [apply (rw_cells_transport asegs _ m m' _ _ NM MU WM); cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  split; [apply (rw_cells_transport asegs _ m m' _ _ SH MU WM); unfold hw_sh; cbn [cells_size csize disjoint_from Nat.add];
          rewrite E3; split; [left; lia | exact I]|].
  split; [exists jv; apply (rw_cells_transport asegs _ m m' _ _ VLA MU WM); cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  split; [exists je; apply (rw_cells_transport asegs _ m m' _ _ ERR MU WM); cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  exists ve. apply (rw_cells_transport asegs _ m m' _ _ ENO MU WM). cbn [cells_size csize disjoint_from Nat.add].
  split; [left; lia | exact I].
Qed.

Section AfterA.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable cr_of : gz_fn -> Z.
(** The open handle's potential (HarnessDefsP's [hpot]). *)
Variable hpot : option G -> Z.
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law asegs addr zri iblocks.
Hypothesis Hpush : cl_push_laws addr env frame client cl_live cl_frames cl_push.

Local Notation gzf := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation hpostA := (hpostA addr env frame cl_live cl_frames RT).
Local Notation epikP := (epikP gops hops gfuel).

(** HarnessDefsP's [hworldA] with its harness cells [hcellsP m ..] replaced by [CL m]. *)
Definition hworldA_c (CL : mem -> Prop) (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT)
    (lo usp : Z) (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp : Z) (rest : list Z) : Prop :=
  envA Σ0 c s0st m00 [] (wz usp) tp lo /\ ART RT Σ0 m00 /\ frame c s0st s m00 m (wz usp) ERRNO_IV
  /\ envA Σ (cl_push c (f, 1%nat)) s m (owned r) (wz (sp1 - 96)) tp lo /\ gzf s m file r /\ mode_ok r /\ api_ok r
  /\ CL m
  /\ bytes_at asegs m dp (gz_bytes rest) /\ Forall (fun x => 0 <= x < 256) rest
  /\ (0 < zlen rest -> acc asegs m dp (zlen rest))
  /\ client (cl_push c (f, 1%nat)) s (wz (sp1 - 96)) dp (zlen rest) /\ 0 < dp /\ dp + zlen rest <= lo
  /\ zlen rest < 2 ^ 31
  /\ (sp1 = usp - 256 \/ sp1 = usp - 272) /\ sp1 mod 32 = 0 /\ usp mod 16 = 0
  /\ lo + FUZZ_STACK_GZ <= usp /\ usp + 16 <= USTACK_TOP
  /\ 0 < f /\ f mod 64 = 0 /\ f + 128 <= rt_sp0 RT Σ0 - STACK_WIN /\ (f + 128 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ ART RT Σ m /\ mem_inv asegs m /\ stk asegs m lo (sp1 - 96)
  /\ rt_frames RT Σ = (f, 1%nat) :: rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ (length fs <= 1 + i)%nat
  /\ rt_credit RT Σ0 - rt_credit RT Σ + hpot r <= HARNESS_FRAME_CR + fold_right Z.add 0 (map cr_of fs)
  /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0) + live_used i)%nat
  /\ rt_sp0 RT Σ0 - STACK_WIN <= lo
  /\ (length (rt_frames RT Σ0) + FUZZ_FK_GZ <= FRAMES_MAX)%nat
  /\ FUZZ_CR_GZ <= rt_credit RT Σ0
  /\ Z.of_nat (length (rt_live RT Σ0)) + FUZZ_LIVE_GZ <= LIVE_MAX
  /\ (0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp /\ dp + zlen rest <= p + n)
  /\ (forall x, f <= x < f + 128 \/ f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 16 ->
        ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x)
  /\ rt_vsh RT Σ = vsh ++ zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0 /\ vsh_okP vsh
  /\ usp <= rt_ceil RT Σ0
  /\ sz_ok r.

(** The world before the loop's frame slots are stored, with [c80] at the handle's slot. *)
Definition hworldA_j (c80 : cell) (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT)
    (lo usp : Z) (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp : Z) (rest : list Z) : Prop :=
  hworldA_c (fun m0 => hcellsP_j m0 usp sp1 f rsav c80) i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp
    rest.

Lemma hworldA_of_c : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest,
  hworldA_c (fun m0 => hcellsP m0 usp sp1 f rsav) i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file
    dp rest ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest.
Proof. intros until rest. intros H. exact H. Qed.

(** The epilogue over the weaker world: [hworldA_j] with any 8 bytes at +80 (what the exit after an empty input
    has; the epilogue does not read +80). *)
Definition epi_stmtA_j : Prop :=
  forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (fx : option G) (file dp : Z) (rest : list Z)
    (stop : bool) (j80 : list byte) (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (PMc : Model -> Prop) (cf : config),
  hworldA_j (CB 8 j80) i fs c s0st m00 Σ0 lo usp tp
    (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) sp1 f vsh s m Σ fx file dp rest ->
  frm0 fc -> gz_room fx 0 -> (i <= 2)%nat -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 s2v (wz (f ≫ 3 + 2147450880)) s4v s5v s6v s7v s8v (wz (if stop then -1 else 0)) (wz file)
                 (wz 2147450880) t3 t4 t5 t6)
            F (wz loopP_exit) fc None m (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (epikP (fx, stop)) s
    (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf.

(** The loop's world gives the weaker one: the slot +80 forgotten. *)
Lemma hworldA_j_of : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest,
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  hworldA_j (CB 8 (cells_bytes [C8 (wz 2147450880)])) i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp
    rest.
Proof.
  intros until rest. intros HW.
  destruct HW as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & ((j0 & j1 & j2 & FR) & REST) & H9).
  unfold hworldA_j, hworldA_c.
  do 7 (split; [assumption|]). split; [| exact H9]. split; [| exact REST].
  pose proof (hwa_frame1_split m sp1 (hwa_pA sp1 f j0) [CB 8 j2; CB 32 j1; C8 (wz f)] (C8 (wz 2147450880)) eq_refl eq_refl FR)
    as (FA & F80 & FC).
  exists j0, j1, j2.
  exact (hwa_frame1_join m sp1 (hwa_pA sp1 f j0) [CB 8 j2; CB 32 j1; C8 (wz f)] (CB 8 (cells_bytes [C8 (wz 2147450880)]))
           eq_refl eq_refl FA (rw_C8_CB m _ _ F80) FC).
Qed.

Lemma epi_of_j : epi_stmtA_j ->
  epi_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
    cl_push RT nstep cr_of hpot.
Proof.
  intros EJ. unfold epi_stmtA. intros until cf. intros HW FRM ROOM HI FDO MST HA.
  unfold epi_stmtA_j in EJ.
  apply (EJ i fs c s0st m00 Σ0 lo usp gp tp sp1 f vsh s m Σ fx file dp rest stop (cells_bytes [C8 (wz 2147450880)])
           ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v
           s7v s8v t3 t4 t5 t6 F fc PMc cf);
    [apply hworldA_j_of; exact HW | exact FRM | exact ROOM | exact HI | exact FDO | exact MST | exact HA].
Qed.

(** Writes inside the frame's slots [sp1 + 40, sp1 + 88), with the stack from the VLA to [usp] whole, keep the world
    but its harness cells: the gz layer's [env] by popping to the entry's [usp] (GzEnvLaws' [law_pop]) and pushing
    back ([law_push]), the frame by [law_own_write] there, the handle (its blocks are outside the stack:
    [law_stack_sep]), the runtime (the slots are the harness's stack: [ART_of_munch]). *)
Lemma hworldA_c_store : forall (CL CL' : mem -> Prop) (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem)
    (Σ0 : rts RT) (lo usp : Z) (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m m' : mem)
    (Σ : rts RT) (r : option G) (file dp : Z) (rest : list Z) (W : list (Z * Z)),
  hworldA_c CL i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  stk asegs m (sp1 - 96) usp -> munch W m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  (forall x, outside [(sp1 + 40, sp1 + 88)] x -> outside W x) -> CL' m' ->
  hworldA_c CL' i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m' Σ r file dp rest.
Proof.
  intros until W. intros HW STK MU WM MI' SUB CLm'.
  destruct HW as (ENV0 & ART0 & FR & ENV & GZF & MOK & API & _ & DATA & DRNG & ACC & CLI & DPOS & DLO & DLEN & HSP
                  & S32 & U16 & LOU & UT & F0 & F64 & FLO & FHI & ARTm & MI & STK1 & FRS & SP0 & LFS & CR & LV & BSP
                  & BFK & BCR & BLV & INC & NFA & VSA & V12 & CEA).
  pose proof Hlaws as (_ & _ & L_sep & _ & L_own & L_push & L_pop & _ & _ & L_trans & L_mono & _).
  pose proof Hpush as (_ & _ & P_envin & _ & P_frout & _).
  set (c1 := cl_push c (f, 1%nat)) in *.
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  pose proof STK1 as (LO0 & _ & _).
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  assert (ES : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (MU0 : munch [(sp1 + 40, sp1 + 88)] m m') by exact (munch_weaken W _ m m' SUB MU).
  assert (MUL : munch [(lo, usp)] m m').
  { apply (munch_weaken [(sp1 + 40, sp1 + 88)] _ m m'); [| exact MU0].
    intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia | exact I]. }
  assert (MUO : munch ((lo, usp) :: fp_of addr (owned r)) m m').
  { apply (munch_weaken [(lo, usp)] _ m m'); [| exact MUL].
    intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [exact Hx | exact I]. }
  pose proof ENV0 as (E0 & _). destruct ENV as (E1 & TPA & OWN & CLL & CLF & LEN).
  (* the entry's env at the pushed client: the fake frame lies below lo, and nothing is owned there *)
  assert (E0' : env c1 s0st m00 [] (wz usp) tp lo).
  { apply (P_envin c (f, 1%nat) s0st m00 [] (wz usp) tp lo E0); [| constructor |].
    - cbn [fst snd]. change (fs_size 1) with 128. pose proof FLO as B. pose proof BSP as B'. lia.
    - exact (proj2 (af_frames_align RT AF Σ m f 1%nat ARTm ltac:(rewrite FRS; left; reflexivity))). }
  assert (EU1 : env c1 s m (owned r) (wz usp) tp lo).
  { apply (L_pop c1 s m (owned r) (wz usp) (wz (sp1 - 96)) tp lo s0st m00 [] E1 E0'); rewrite ?EU, ?ES;
      [lia | exact STK]. }
  assert (E1' : env c1 s m' (owned r) (wz (sp1 - 96)) tp lo).
  { apply (L_push c1 s m m' (owned r) (wz usp) (wz (sp1 - 96)) tp lo EU1); rewrite ?EU, ?ES;
      [lia | exact MUO | exact WM | exact MI']. }
  destruct (L_own c1 s m m' (owned r) (wz usp) tp lo EU1 ltac:(rewrite EU; exact MUO) WM MI') as [_ FR1].
  pose proof (L_trans c s0st s s m00 m m' (wz usp) ERRNO_IV FR
                (L_mono c s s m m' (wz usp) (wz usp) [] ERRNO_IV (P_frout c (f, 1%nat) s s m m' (wz usp) [] FR1)
                   (Z.le_refl _) (fun _ _ => I))) as FR'.
  pose proof (L_sep c1 s m (owned r) (wz usp) tp lo EU1) as SEP. rewrite EU in SEP.
  assert (GZF' : gzf s m' file r).
  { destruct r as [g|]; [| exact GZF].
    destruct (API g eq_refl) as (SRC & _ & _).
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m' file g GZF SRC).
    eapply munch_keeps; [exact MUL | exact WM |].
    exact (outside_one_of _ lo usp SEP). }
  assert (DATA' : bytes_at asegs m' dp (gz_bytes rest)).
  { apply (bytes_at_transport asegs _ m m' _ _ DATA MU0). cbn [disjoint_from]. split; [| exact I].
    left. unfold gz_bytes, zlen in *. rewrite length_map. lia. }
  assert (ACC' : 0 < zlen rest -> acc asegs m' dp (zlen rest)).
  { intros Hn. apply (acc_transport _ m m' dp (zlen rest) (ACC Hn) MU0 Hn). cbn [disjoint_from]. split; [| exact I].
    left. unfold shad, SHB.
    assert (Q : (dp + zlen rest - 1) / 8 < 17592186044416) by (apply Z.div_lt_upper_bound; lia).
    assert (Q0 : 0 <= dp / 8) by (apply Z.div_pos; lia).
    lia. }
  assert (ART' : ART RT Σ m').
  { apply (ART_of_munch RT AF Σ m m' _ lo ARTm ltac:(rewrite SP0; exact BSP) MU0 WM).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  assert (STK' : stk asegs m' lo (sp1 - 96)).
  { apply (stk_transport_disjoint asegs _ m m' lo (sp1 - 96) STK1 MU0 WM). cbn [disjoint_from].
    split; [lia | exact I]. }
  exact (conj ENV0 (conj ART0 (conj FR' (conj (conj E1' (conj TPA (conj OWN (conj CLL (conj CLF LEN)))))
          (conj GZF' (conj MOK (conj API (conj CLm' (conj DATA' (conj DRNG (conj ACC' (conj CLI (conj DPOS
          (conj DLO (conj DLEN (conj HSP (conj S32 (conj U16 (conj LOU (conj UT (conj F0 (conj F64 (conj FLO
          (conj FHI (conj ART' (conj MI' (conj STK' (conj FRS (conj SP0 (conj LFS (conj CR (conj LV (conj BSP
          (conj BFK (conj BCR (conj BLV (conj INC (conj NFA (conj VSA (conj V12 CEA)))))))))))))))))))))))))))))))))))))))).
Qed.

(** The store after gzopen's return (the shadow base at +80) gives the loop's world. *)
Lemma hworldA_of_go : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT)
    (lo usp : Z) (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m m' : mem) (Σ : rts RT)
    (r : option G) (file dp : Z) (rest : list Z) (j80 : list byte),
  hworldA_j (CB 8 j80) i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(sp1 + 72, sp1 + 80)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  rw_cells asegs m' (sp1 + 72) [C8 (wz 2147450880)] ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m' Σ r file dp rest.
Proof.
  intros until j80. intros HW MU WM MI' C80.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & ((j0 & j1 & j2 & FR) & REST) & _ & _ & _ & _ & _ & _ & _
                    & HSP & _ & _ & LOU & UT & F0 & _ & FLO & _ & ARTm & _ & _ & _ & SP0 & _ & _ & _ & BSP & _).
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  assert (FLO' : f + 128 <= lo) by (pose proof FLO as B; pose proof BSP as B'; unfold STACK_WIN in B, B'; lia).
  pose proof (stk_of_rw_cells asegs m _ _ FR) as STF. cbn [cells_size csize Nat.add] in STF.
  replace (sp1 + Z.of_nat 128) with (sp1 + 128) in STF by lia.
  pose proof (hwa_frame1_split m sp1 (hwa_pA sp1 f j0) [CB 8 j2; CB 32 j1; C8 (wz f)] (CB 8 j80) eq_refl eq_refl FR)
    as (FA & _ & FC).
  pose proof (hwa_rest_stk m usp sp1 f rsav REST STF ltac:(lia) ltac:(lia)) as STK.
  assert (MU0 : munch [(sp1 + 40, sp1 + 88)] m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia | exact I]. }
  apply hworldA_of_c.
  apply (hworldA_c_store (fun m0 => hcellsP_j m0 usp sp1 f rsav (CB 8 j80))
           (fun m0 => hcellsP m0 usp sp1 f rsav) i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m m' Σ r
           file dp rest _ HW STK MU WM MI').
  - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia | exact I].
  - split.
    + exists j0, j1, j2.
      apply (hwa_frame1_join m' sp1 (hwa_pA sp1 f j0) [CB 8 j2; CB 32 j1; C8 (wz f)] (C8 (wz 2147450880)) eq_refl eq_refl).
      * apply (rw_cells_transport asegs _ m m' _ _ FA MU WM). unfold hwa_pA.
        cbn [cells_size csize disjoint_from Nat.add]. repeat split; lia.
      * exact C80.
      * apply (rw_cells_transport asegs _ m m' _ _ FC MU WM). cbn [cells_size csize disjoint_from Nat.add].
        repeat split; lia.
    + apply (hwa_rest_store m m' usp sp1 f rsav REST MU0 WM); lia.
Qed.

Hypothesis CASES : forall cs, 0 <= cs < 26 ->
  case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
    cl_push RT nstep cr_of hpot cs.
Hypothesis EPIJ : epi_stmtA_j.

(** gzopen's return (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessPro's AFTER on the patched build): the handle kept in s10, then the loop's first
    iteration (the shadow base stored), or the exit for an input with no operation byte; as implMA of the rest of
    fuzz_one_p. *)
Lemma afterA : forall (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp msz : Z) (rest : list Z) (j80 : list byte)
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  hworldA_j (CB 8 j80) 0 fs c s0st m00 Σ0 lo usp tp (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o)
    sp1 f vsh s m Σ r file dp rest ->
  frm0 fc -> open_ok r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
                 (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz (zlen rest)) (wz msz) (wz (sp1 + -64)) (wz dp)
                 (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6)
            F (wz HW_RA_GO) fc None m (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (gbind gops (run_ops_p gops hops gfuel r (ops_kP 1 rest)) epikP) s
    (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf.
Proof.
  intros until cf. intros HW FRM OPEN FDO MST HA.
  pose proof OPEN as [_ USED].
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & ((j0 & j1 & j2 & FR) & REST) & _ & _ & _ & _ & _ & _ & DLEN
                    & HSP & S32 & _ & LOU & UT & _ & _ & _ & _ & ARTm & MI & _ & _ & SP0 & _ & _ & _ & BSP & _).
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  pose proof (hwa_frame1_split m sp1 (hwa_pA sp1 f j0) [CB 8 j2; CB 32 j1; C8 (wz f)] (CB 8 j80) eq_refl eq_refl FR)
    as (_ & F80 & _).
  (* gzopen's handle: position 0, no seek pending, so both rooms are whole *)
  assert (ROOM : hroomP 2 r).
  { assert (E : Z.of_nat 2 * 2 ^ 61 = POS_MAX) by reflexivity.
    split; intros g Hg; specialize (USED g Hg); unfold gz_used in USED; rewrite E; lia. }
  destruct rest as [|b d'].
  - change (zlen (@nil Z)) with 0 in HA.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
    { intros ms <-. apply (hwp_after_e usp sp1 f dp msz file ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 F fc
                             m); lia. }
    intros c1 Hc1. destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & <- & Hc1'). clear Hc1.
    assert (ROOM0 : gz_room r 0).
    { destruct ROOM as [U _]. intros g Hg. specialize (U g Hg).
      assert (E : Z.of_nat 2 * 2 ^ 61 = 4611686018427387904) by reflexivity. lia. }
    apply (igbA gops nstep Hnobs GBIND _ _ (run_ops_p gops hops gfuel r (ops_kP 1 [])) epikP s
             (fun y s' c' => y = (r, false) /\ s' = s /\ c' = c1)).
    { cbn [ops_kP dec_op run_ops_p]. rewrite GRET. apply (implMA_retF nstep). split; [reflexivity | split; reflexivity]. }
    intros y s' c' (-> & -> & ->).
    eapply (EPIJ 0%nat fs c s0st m00 Σ0 lo usp gp tp sp1 f vsh s m Σ r file dp [] false j80)
      with (PMc := pin PMc (cfg_model cf)) (cf := c1) (s3v := wz 0);
      [exact HW | exact FRM | exact ROOM0 | lia | exact (pin_fdfs_only PMc _ FDO) | exact (pin_mat_stable PMc _ MST)
      | exact Hc1'].
  - assert (ZL : 1 <= zlen (b :: d')) by (rewrite zlen_consP; unfold zlen; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
    { intros ms <-. apply (hwp_after usp sp1 f (zlen (b :: d')) dp msz file ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10
                             t3 t4 t5 t6 F fc m j80); try assumption; lia. }
    intros c1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m' & a0' & -> & MU & WM & MI' & C80) & Hc1').
    clear Hc1.
    pose proof (hworldA_of_go 0 fs c s0st m00 Σ0 lo usp tp _ sp1 f vsh s m m' Σ r file dp (b :: d') j80 HW MU WM MI'
                  C80) as HW'.
    apply (igbA gops nstep Hnobs GBIND _ _ (run_ops_p gops hops gfuel r (ops_kP 1 (b :: d'))) epikP s
             (fun y s' cf' => implMA asegs node nstep obsF (epikP y) s'
                (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf')).
    { eapply (lh1A gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live
                cl_frames cl_push RT AF nstep Hnobs cr_of hpot GBIND GRET CASES (epi_of_j EPIJ) fs c s0st m00 Σ0 lo usp
                gp tp
                ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o sp1 f vsh s m' Σ r file dp b d')
        with (PMc := pin PMc (cfg_model cf)) (cf := c1);
        [exact HW' | exact FRM | exact ROOM | exact (pin_fdfs_only PMc _ FDO) | exact (pin_mat_stable PMc _ MST)
        | exact Hc1']. }
    intros y s' cf' H. exact H.
Qed.

End AfterA.
