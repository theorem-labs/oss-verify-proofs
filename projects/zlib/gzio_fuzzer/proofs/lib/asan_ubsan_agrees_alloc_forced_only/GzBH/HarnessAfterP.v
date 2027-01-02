(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_cache_defs R_isPoisoned RT_trans R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require R_depot_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB GzKeepB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessLoopP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HarnessAfterP () := KReplay.lz_vm "#$OMI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!up,4Init9Datatypes6option00!sH<4list!sF45Logic3and00C56Stdlib6ZArith6BinInt1Z2le!vP>Z02!s`>t!sB<3pow!t\82eq!t[>6modulo!t_@1!tC=addC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4Step8rw_cells!t+s6ImageA5bseg!t'p4GzBH=HarnessAfterP9hframeP_jK!u<r5Cells4cell05K!zb;3nat!|i/!sE71!w#s3Mem7mem_inv!t&s5Frame:munch_reflK!}UA2!}u=prod!#4h-!sF81!t-B1!uWy5!uW$!v[zwmono!v[$!u3z!t/$!#38;>pow_pos_nonneg!#4`74True!#4b=:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&K!#5y:!#8[<:comparison!tc>7!sL%eI!t`5:ZM!s1';!s\%!w4$00K!sR56VarMap1!z{$!sD>!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!|W=uni!t\?4kin!|W$!tXK!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op2!t^G3!#<+?3K!vZA1!wA<8B!v3&C!yj@CZ!sT$Checker_sou!wv?bool!#5O>!sF$1!t@A=!t@0C!zf<4find!#>{<subC!}E76eq_in!#??tExec3evtI!#Dv9?!s<2>Riscv!sE+=machine_state!#D&92ex00!#@CsMState2MS!#7Zx3mkRC!#I^?7Z_to_bv!yN<!#GX&2!tpo6Common8PropExec7seg_romI!#B,}0!#C2~1!#EHs;!#EH%ProP;lxor_ones6!#5y6!#9}:2!#5_C5Psatz06!sOK2!tLN1!#;K?3!sD@1!#;KE8!#85H3!sMI5!#8\D7!tcF5!#5k;4lxor!~Ds8StepFast;sf_evt_stepK!#U/C1!~rAD!~r&_obligation_1K!#TR?5Instr5inst!vG$!sRFmsize04K!#URG4tree02!sSO1!#5%C1C!#8~X<write_to_mem!#M}v2wa!#U-<of_nat!tEw3le8!v1Z:fetch_word!#?hA2!t0Z8is_ecallI!zGM0!#\GADecodeC:d!s-$_any!}W|@sf_install_store!}9A6bv_add!#^WH4sext!vuK6BvBase=!~B$le_bytes!t[A;bv_unsignedK!x+Y>!#BA&result01!x4A3Sem4core00K!sOJ1!x%~f!wy%8_direct!#HR;3nat!#DSt!tW+=sf_addr_ztobv!#H078eq_trans!#C4~9b_add!z3$!#I@rStepD!z&'_!#9~&!#bku!vs+6!vs$2!t-|7sf!#Z3w!vI$7zhandle!t'x5zsiz!t%t!#G\$:cells_!t/w!u2$>!#h5&_bou!#Q$t3Tac5dfac!{hz!#e=%!#3}$_cbytesK!#_8<1!tTxA!vb+!tU%ok!xzy5c!y~}6!vZ%!yz~lls_writ!u7z8cell_up!#qDx4ztgtC!#GN;length!|KwA!yi%lb_of!}Y}!t4&u!t4~Tac?!}\&tx_introK!t2v4ibn!#nu4!#z4,1!#>M77f_equal!#_t;sym!#K0;9add_assoc!#6=wib!#3Xu3Tac9!wV+!t+w6wds_okI!v1wwdesc!#]?t!t&-1!v1w>!#w^$!#Rt$w!|rt!#cQ$;!#u6$!t3$!#W2M5!sRG;branch_co!|X%!#N3F6bv_eqb!ucs!#Df'8sf_cong!t]B3Sem2w!#K:|<sf_!v<&pc!#l`<eqb!#KV;ind_r!sD83no!$-v<7eqb_neq!#_\E3!sJF7!#lD75False!#lG{<!#L9'lit!ztN6!x>|?!#W-,load!#UP@:bv_extract!#ua=N!#_0L!#V|%@!#Vw&_to_wor!#X7I9bvmap_set!v>~f!v6$!#UB&!t7o!#SN26v_xori!wIA9bv_!yZ%!ujs7ZBridgeBinr64_!zi/!t9{6zr!t,$!#5%C5alu64!|@Haluop!|@q!wo38alu!wq$!}yN8!#8h~_congT!zZ~c6v_addi!wHN1!wH~!wH%addi!t3~c7v_aui!#;,=6shift!#ZixF!#^46_r!~{Econca!#4V~c7b!v6%!{dN!#_6s4!xt$evt_done!$7S9x!#|vu<!#|v%DefsP4JT_P!t1~fsP:loopP_head!t7t!$#:-8HW_RA_GO".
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

(** The frame's first run at [sp1] (HarnessDefsP's [hcellsP], its first conjunct), with the cells at sp1 + 8 and
    sp1 + 72 as parameters: [c8] is the complement of whences' address once the loop is entered, [c72] the handle
    once gzopen has returned and the first instruction after it has run. *)
Definition hframeP_j (sp1 f : Z) (j0 j16 j1 : list byte) (c8 c72 : cell) : list cell :=
  [CB 8 j0; c8; CB 8 j16; C8 (wz (f + 128)); C8 (wz sp1); C8 (wz f); C8 (wz f); C8 (wz (f + 64));
   C8 (wz (f + 32)); c72; C8 (wz 2147450880); CB 32 j1; C8 (wz f)].

(** gzopen's return with input left ([n] bytes, at [dp]): the handle stored at sp1 + 72, the complement of whences'
    address at sp1 + 8, the counter 1, the jump table's address; the first loop head. *)
Lemma hwp_after : forall (usp sp1 f n dp file : Z)
    (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem) (j0 j8 j16 j72 j1 : list byte),
  1 <= n < 2 ^ 31 -> sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  0 <= f -> f + 64 <= sp1 ->
  rw_cells bsegs m sp1 (hframeP_j sp1 f j0 j16 j1 (CB 8 j8) (CB 8 j72)) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (a0' : word),
      ms = MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0' a1 a2 a3 a4 a5 a6 a7
                   s2 s3 (wz 1) (wz n) s6 (wz JT_P) s8 (wz dp) s10 s11 t3 t4 t5 t6)
              F (wz loopP_head) fc None m' (seg_rom bsegs)
      /\ munch [(sp1 + 8, sp1 + 16); (sp1 + 72, sp1 + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' sp1
           (hframeP_j sp1 f j0 j16 j1 (C8 (wz (18446744073709551615 - (f + 64)))) (C8 (wz file))))
    (MS (mkR ra (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 (wz n) s6 s7 s8 (wz dp) s10 s11 t3 t4 t5 t6)
        F (wz HW_RA_GO) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessAfterP ()) [] "#'0~p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10Q!s%1g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%jg002YQ!tb$3ES1<!tY$!tQ&=O1S1>Q1;O2Q11Q12Q!tU%?O1S1@!sc%3jS1A!sD'6!s^%BO1pB1!v%$Cg004LS1DQ1BO1S1EQ!s%-g004lS1Fg005GS1Gg005cS1H!tO$fSO2g006AS1IfSg006]S1JQ1H!tp/K!s6$<!s%-!s?&L!s,%MO1S1NO2S1OO2!sv$7:S1P!wZ%7TS1QfV!si$!uN$R!sH$84S1SO3Q1G!t;'!s%e<!s%:!sA>!s%%MO1!s$/S1TO1S1U!s2%V!sC1!s$WS1WfWO2Q!wC$8RS1XfX!um1<!xE&!sV'YO2fYO2Q1IfZQ1JQ!wJ3=!sM%ZO1S1[O1S1\O2S1]!t2$Q1S!sb%GQ1XfZ!s_$!{:$^O2f[!wD%oS1_g00:MS1`f<f\g00;jS1af\f[f;f9f7g00=SS1bg00?0S1cQ!s%7g00?OS1d!t\%eO1S1f!s2%g!u@'hf:O2Q1bQ1hf8O2O7O4g00?nS1iQ1`f=!t^$AJg00BkS1jg00CKS1k!~2%O2S1lg00CkS1m!~H'Xf^!uJ$!}m$nO2!s8,!}z$oO2O4Q1jQ1lQ!s[5!w8/!~[$pO1S1q!t|'r!su/!yr/!}\$sO1S1t!sR'uO2!uB$DKS1vQ1lO1S1wO3O3S1xf>!uN$DkS1yQ1xf>f>O3g00FGQ1`f?!sC$GhS1z!s5$f?!sC$IDS1{!xY$!x<$|Q1IQ1SQ1KO2S1}!xH%!sB$!s?']O2!~a'~!s/&20!sN'KO2S21g00IlS22g00JHS23!t,%f1O3pB0000i202HapB0120S24Q21Q2!y[&!t--pB1!sF$5g00JlS26fbQ1R!z++b!s0'!s;$S27!s4'Qfd!s9$!sn-000Q!u\&NO2S28Q!uQ,N!uQ,O!uQ+29!s/':!tl&!u<&N!u<,!u6';!u61O!u63<f1g00K]S2=g00L7g00L]!vL'O2Q1}eS2>O1S2?Q29f5Q!s3%@Q1~!y\$vg00M>S2AO1Q1DQ2AO1g00MjS2BQ10f1O2S2Cg00NHS2DQ10!sE$NfS2Eg00OJS2F!s;'P5S2Gg00PTS2HQ2Hg00Q4S2Ig00QTS2J!#6;$R?!s-&bS2K!tP$4O2S2Lg00SES2M!s9$H!#5_6!#7H$2NO1S2O!zp&2PO1S2QO2!z+$ShS2Rg00TOS2SQ10Q2LQ!sx$g00U2Q!sS%TO2O3!{L$UPS2UO7g00V0Q!u>&Q2IO2S2Vg00VRf0f2Q!vv$WDS2Wg00WdS2XO2S2YQ1PQ!s9$XDf0f2O2Q2XO3dg00Y!}U%Sf1O3O4S2Zi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xp$4!sr$!#9o%YOS2[f0Q2Q!~2%0Q!uD%!xz$4f0fhO1i257__arith!su$5i267__sat77!s7$6i27!s7&4!s7$7i28!s7&3!s7$8!s='9!s=&5!s7$9i2:!s7&6!s7$:!sv%!tm%Q2[f`!th+`!th&g00YlS2\!sG&a!sG$S2]!uF%ZHS2^Q1`g00[aS2_g00\hS2`Q1CQ1CQ2`!#?T&F!w4$_f2g00]BS2ag00^\S2bf`g00`6S2cQ1:Q2[fe!t0$O2f_f^f]f\f[Q!sB$ffO2!s0&eO2S2df0fZfYfXfWfVfUfTfSfR!sG%Q!#?/%O2S2e!sZ&cO2S2ffP!sH-!#=7-!#=F:8O1S2gO1!s$:2S2hfN!t1&bO2S2ifMfLfKfJfIfHOOfG!t?7!{~2!s22!tH%7!|,%j!t<,S2k!s3/l!tT/mfFg00`\S2nQ1;O1S2of1g00a>S2pQ1`O1O7O3!wN$y!#9~5eQ!#:S&eQ!#:K;eQ!#:%&eQ!#9_$Q!#9R$fEf1!t'&zQ1`!s5-iQ1`!#40$qQ1_!s3$feQ1jg00bbS2r!#<r%DO2Q1jQ2rg00d?S2s!vS&2[!#Cl3!s%~!s%OVO1S2tO1!s$~!s$$S2uQ1XfdQ1^O2S2vO2O2O1!vK%!v[&BO2S2w!s9&!vY+!s[%!z3%9O1S2xO1S2y!sf02sQ2d!s40!{-$dO2S2zO1S2{!sA'{!t,3!tX$1!tC9R!t34!s}$aO2S2|O1S2}!s^4!#H<Q!w@F2O1S2~!vG-c!s%jh!tID!s$2S30f@!{G'!vi$vQ2rO1O3!s$<4!v`$2O2i2;3a0'pB012;O2i2<2m!s4%<O2i2=2ms!s4$=S31Q2aQ2bf]!w5&0O2S32f\f[!#5}$Q2fQ2i!sC&^O2S33!#68-fQfPfO!#4z'`O2S34!#4z$!s9&_O2S35!#5/$fGfFfEOOfD!#55<!|7%3Q!#4d&S36O1S37!v:-2S38fCQ2ofBQ!#4U,i2>1z!uN$>g00e\!#:-$!{h$39Q1|Q20Q24Q25Q26fc!#C{-cO2Q!#Cp-e!#Cp=!su$:!#Cp,^!#Cp+J!sH,;!#C{'3<!s/'=!#C{0^!#C{33>!#C{/!sk,!#C{%3?Q28Q2:Q2;Q2<Q!#C`$4!#C`$3@Q3<f8!s3&A!#Cm&!s%%jQ2Ag00gEg00h1S3B!#<v$hZS3C!sG$gO2Q!s<$Q!s7&f!s73eO2!s1'dO2!z0%g00iCO2!zY$AO1O3!#Dx,ioS3D!sf$!s+$!#E+$2O2f3g00jMS3EQ10O1O4f1!sI03O2f3Q!sD+O4Q!#EU+jkS3F!#C8+GQ2H!s%$IQ2E!s=9J!t#$!#DB/!wg$O3S3Gg00kOS3HQ!#Eg%5O2S3IO4Q2UO7Q2nQ2HO1Q!t@X!t7%SO2S3JQ3HQ2L!s}&S3K!t$a!ty%=O2S3Lg00l6S3Mg00l]S3N!tI-KO2S3OQ12Q1[O1O3!uLh!vf$3I!t2'YO2O3Q3HQ3L!vSnWO2!sz$!wO3g00m@S3P!t#U!wI%3G!sw+!sS@GQ3MQ!vj%3OQ1:O3S3Q!sa&O7O8!s$'Q2VQ2Z!#IR$!#IF$!#I=$!#I5$i2?4__x2!s4$?i2@4__x!sB%@S3RQ!}R,G!#IH$1^O2f1!#4A'1O2S3SQ1If4Q!#X['Xf4!w<$f5!s7&W!s0%F!#4:&Xf5!#4-%T!#4D$3TQ3;!#4y2!s+8124!s+$?!s+$@S3Uf0fmflfkf@fAfBfCfDO8!#Jy&A!#J/%9!s7$A!#J5,7!#Ji-!#J^$!#JS-i2B!sa&!sI%B!sg%O2!#L['mdS3VQ39Q2uO2Q2[Q2uQ39O2S3WO3g00nBS3XQ1`Q31!#:W,Q2[fb!#Iz%S3Y!#:_3!#:U9!#:K'!#:A5!#9[3g00ogS3ZQ1?!#E7,3!#:a3!s5/<!s/-!#;04q!#;$$[!#>5-\O1!s$AS3]g010JS3^Q1?Q3]!#4}$_g011=S3`g011iS3aQ3ZQ1>!tx$pO1S3bQ3^!s7&!t3$!}s$!sI+sO1S3c!sI-[!sI-2Q2OO1S3dQ1rQ3^Q!s/$!tE%eO4S3f!si$5O1S3gQ2ag012US3hQ1;Q!s+@g013B!#K@$3ig013oS3jQ1;fEO2Q3iO4Q!s5%SO2S3k!s8/XO2S3l!sr'i!s<&L!s]&S3m!sP+\O2S3n!tJ1!sV'O!t51WO2S3o!sK3I!sK&O4S3p!sR+]O2S3q!uO7!s^'Q!t[+r!s8%Q2iO2!sL2Q35O2S3s!t0&!sa&ZO2S3t!s}8Q34!s~+u!sU&UO2S3v!tN3G!sN+wO4!#<8$o!wU=!s\'R!s\+x!u+'fO2S3y!sO3K!sO+z!u-+[O2S3{!t#9N!sV+|!s8&VO2S3}!sN3H!sN+~!v0,Q3Y!vY,!t+7P!s\'40!sX'3!w34fJ!sL+1!u&+YO2S42!s|9M!sV+3!s8&TO2S44!sN3F!sN+5!w1%O4!#Fb5!~R$37O1S4!#j@'S47O2S4!#3q$g014QS49fBg015US4:Q1Xfbg016lS4;!#K<T!s%j30O1!s$QS4<!sIE=O1S4>O2S4?O1g017LS4@Q33O1O3S4A!#IR+S4BQ2=Q1AQ1@O1S4C!w=$@Q3_O2S4D!#93$4Cg018dS4EQ1`Q38O2Q4DO3dQ2=Q2Wg019fS4FO2S4G!#`R&1:FS4HQ3_O1Q4F!sR&1AQ1kg01;FS4IQ10O2S4JO1S4KQ3jQ4JQ1mQ!s?$Q3fQ3gO4O2S4L!tR&Kg01<2S4M!s{&LO3dg01<cS4NQ1`!uI'!xO$>MS4OQ1:Q2ig01?2S4PQ3dQ1:Q3eO3O3S4QQ1hg01?]S4R!s1%@ZS4S!sI$3O2O2Q4AQ1Cg01ADS4T!u-%BLS4UQ1CO2S4V!t{$U!sJ%C5S4W!~_=!s+$45Q44!#5i$42Q43O4Q!#5;'40Q3lQ41!#4V,^O2S4X!sn1xQ3yQ3uO4Q!~h:Q2|!#6u'}Q!~D%!#4KD!#8L-Q2zO2Q!#82$nQ!#7;+!#>I+c!#>I%!#3;2rQ3sQ!#4_$!#6]'|Q3vQ!#5z&O4fEQ!w]%38!sv&3gO2S4YO3fDQ2oO5f0O4O2i2C1xpB012CQ4TQ2_Q4BO2S4Zg01C^S4[Q1`fBfb!#Yl/A!#U$'!s6%@!s62?!#UH+!#Xl,aQ!#Yy5iO1S4\!s7'}!s/4!sf01^!#YT7!sC&R!#[f5!}N$]!sV'!#Xa,30f=!tt,}!#W>DS4^Q4=Q4]Q4QQ33f5!|t&2rO1Q3!sm$4]!wq$2=g01EHS4_Q1hO2S4`g01EgS4aQ4QQ1XfbQ1rO2S4bQ4?g01GNS4c!zY$Q!uF+Q!|-%2iO2!#@2$!#f}%Q4bO2g01GlS4dQ2iQ3d!|v$g01IRS4e!t&&O6g01K<S4f!s7$Q4=!t|$0!sC%4O5O<g01L\S4gQ4ZO1O;g01N=S4hQ1D!uI%4^O2!s3+!sc%2yO2S4ig01OZS4j!sD'fcf0Q4;g01Q5f0!#5k$kQ2yO5g01RVQ1`fDfdf1f7!s8$T:S4l!#Id'fd!#J4'dQ!#8k~!#8kA!s%S4=!#8hB!s$uS4mO2!#Lx%O1f0!vc,e!vc+eQ!sK-S4neQ4ng01UTS4oQ1`fFQ!#<}$fQ4>O2O1S4pQ4\f8g01W>S4qg01WZS4r!sR$fff3!yR$wg01YAS4sQ4\O1f9!{b52w!{b&Q4_Q4sQ2wO1O2O:O7!#j#$Q49fFQ4pg01Z]S4t!so$O3!{3$\:S4uQ1`fGfgf4Q4=!}s&CO2S4v!~E$fO1S4wf:!}'6v!#99$`Q4qO;!#k/$Q49fG!u_&g!u_&Q4tQ4wO1O3fgg01]^S4x!t;%4wO3O4Q!{b/xf5!un${O3!{l-4iQ!{\-if0Q!{N&Q!vV$_=S4yfjQ2yQ1rO3S4zeQ4z!|J&!|-$`WS4{Q1BQ4t!#gA+gO2!xM$!wS$|!#PQ&Q4|Q1n!~7$a7S4}flQ4mQ1rQ1nf6Q2YO6!#S4+l!uY%2S4~eQ4~g01b]S50fm!sY,7!sY,XQ1Xfm!sY$!#o_$3;O2S51eQ5!~G'1Xfn!sG$S5!vz$l!tb&52!sA%!#ML$O1g01dCS53Q1Xfo!sW&4Q4;Q!u\5k!u\-55fog01egS56Q3j!#4F&S57!s4'uO2S58Q2n!#X-%!s--lO1S59O5S5:f2f1g01gBS5;!tp'4!tZ%!sv%<!#q@%!sA$1XQ54Q55O2S5=!sL&uO2O3S5>Q1FQ22!s+&22O2S5?O2S5@O2f0Q5;Q5>Q5@Q4c!so,!#s:%Q5<!s1$S5A!sz&X!w9%!wW$5Bg01g]S5C!#Xy,Xf0!sF$i2D1tpB012DS5D!tk$<f0O6g01h:S5E!uF$BQ5Ag01hVS5F!uN$!y+$O4O6Q5;Q22Q5?Q4q!s2&22Q4qQ4qO4S5GO4S5HO4O4g01i9S5Ifo!t2$=Q5:O4eO7g01jSS5J!v5%fo!s>$Q5;!vQ/fp!uT&KQ5KO3S5L!sD3oO2S5MQ5MO3S5NQ!vV%OO!#Zn$!sQ1!wZ$PQ5PO3S5Q!sD3!xb$RQ5RO3S5S!so&TO2S5U!wY$!wM$LQ5O!zc&5K!s:&NQ5?!s:'MO2Q5GO4!u?%!s`$!s/$QQ5T!sJ'P!s^&S!s^-R!s^,4q!vS&l1S5VfpQ!#x[15KQ5M!#xr45PQ5R!#xd'Q1jg01mLS5Wg01nhS5X!{B'!vm$Y!s4'!v]$Z!{P3!t,%5WQ5XQ57Q!{q5O4Q1vQ5W!#@@$S5[O3S5\eQ5\g020DS5]Q!#zb4q!#{/'q!#{/<q!#{/'q!#{/0S5^fQfQ!s@%!~J%_!~A0m!~A%S5`fqQ5:Q5[f1f0fBQ2YO<Q1yQ5^fQQ49fQQ4:Q5_O1Q5`O3O3g021gS5aQ1`fRfR!#7_%r!#:@&5b!t50n!t5'cfBO6!#|d%RQ49fRQ5bQ5c!wF$49fS!so&s!#8P,!sl+o!#4>%3Q1CQ!#_p$2_Q!$'C>!#si%r!#Hm+w!#`8&5dfqfpfofnfm!t-&xO2S5!$&^&wO2S5ff0flfkfjfifhfgfffefdQ!$'&'!{e$gfbQ2hf`!s:&tO2S5h!$+;+fZOOfYQ2mfXQ2of1Q!$$mFw!xd+w!xd=w!xd+w!$$m1W!$$m0!s5+!$$c,w!#HA/VO2S5i!#Hq2!#d0$1Xfv!#fY$5j!vX%kO1S5l!sg0!~R$m!#IZ5v!#J_55fO1S5n!sT2fvO2S5oO1S5p!sA&!s/+!sx+!tQ$!#Jj6v!#}];sO2S5q!s>,!#Jo0R!#Jo'5p!#{/N!#{$&!#zz&!#zt$!#PV<!#Pb1o!#Pb,feO2S5r!s8/jO2S5s!sV,4X!#['$5t!sI+nO2S5u!#RE7fa!#[[&5v!s8&iO2S5w!sN-{!sG&xO4S5y!s|+oO2S5z!u':!sH$c!t&+{!#RY%5hO2S5|!sO2!wD&q!yI%}!sZ$!t5+lO2S5~!t/8!s^&rO2S60O2S61!t=%62!sb&gO2S63!v:-!t^&64O!#bJLd!u<'65!u<'!s~$6!sO-q!sH&7!u,+mO2S68!sx9`!sx+9!s8&hO2S6:!sN-t!sG&;!v$,!#4G+t!#V69!t41b!t4+<!vM0p!s_/iQ3n!sL&=!u2+kO2S6>!s|9_!s|+?!s8&fO2S6@!sN-l!sG&A!#WS&S6BfVQ48fUQ2of0!#5,&Q!#nc><!#nZ3!#nr4!#o54!s%%Z!#Ml/6C!s3/DO1!s$AS6EQ!#nr$6EO2O3S6Fg023Ig0245!#nI,<Q1sO1O1!#nK+!t&$!#nn,S!sA-C!#nf/1<Q2NO1S6GO1S6HQ!$<`8!s2$6G!tq7IQ3^Q6HQ6I!tq%JO4S6KQ3gQ2aQ!w4$2WQ1;g024gS6LQ1:Q60!#5X&SO2S6MO3S6!$/8%!$-`3!wU8!s/$!$<b-!tg7OO2S6!$?/6!#gs,6QO2S6Rn010!s#$20000S6S!y52O7Q2=Q!#du'6FO2S6T!#MW$4CQ!#dp$48O2Q6TO3dQ!#d`&Q4HQ6F!#d[-!#dC4!vJ$O4O2S6U!sx&KQ4M!s^%6UO3dg025TQ1;!#^t%2a!#3/<!s+$6AQ6@!#7>$6>Q6?O4Q!#5s'6<Q5sQ6=O4S6V!|t+pO2S6!#cq065Q66Q62O4Q!#3B9Q5q!}7+XQ6:Q!#3$$O4S6Y!#4|A!#9,%S6Z!sq'oO2S6[Q5tO4Q5uQ5yO4S6\!#3t2u!#3t'S6]!s{05{Q5}Q67O4Q!#7H'69Q63Q6!t`$^!ti'_fWf0fV!#@c22i2E1ypB012E!zo%Q!zj'g0276S6`O3!#cn%48Q4PQ6H!sE$J!#D2$!s?+YO3!yd-101Q6Sg027[Q6NQ47Q6OQ6QQ3g!|A$J!#J3%6O!#Ww$10Q6QO2O9O4Q5!tV$6NQ4F!#S2&S!#Ta'1S!#`E%6MO2S6aO3S6bdQ6bQ!$Iy$1S!s+$!#k|$29AS6c!sW&5hO2f0O2!zQ$!$7c&29^S6dQ10fs!s^+Q6cf!tB&!sQ,!#CM&F!sJ,1!st+g02:<S6e!tr%f2f1O3O1S6f!$7w%!s@+1f0O3O1!sj,!$'O$!t5%1!}8$gQ6f!sF,3f2!sF0g02:U!tH%f0n20!w7'1!}v$!$8-&E!#h;%!u&%6gpB1!s;$112Cf0ft!vD$!$:D0x!$:D-x!$:D1z!$:D6!$8n3Q2@Q1~p-!vG%!$7O$!$7M&Q2C!$6\&!$1h:!$0~V!$T{+4O1O2!$5V06hg02;6!se7f3O6!$2N-2;Z!tKVLQ2RQ3J!$1h&6!$1`DF4__p!$S}$F!vG'!#b>$!$h$%0O2S6i!$1T$!yH%Q1S!yw$<>!$0U9Ff0Q1If|Q1OO2f|fXO!$Sj$!$SY$6!$09FO3i2G1H!s3$G!|='qO2g02<[fs!yB3w!$]H$6j!yE&w!yE2y!yE6S6kQ3:Q3=Q3>Q!$?D6Q3@Q3<Q!$?6+!yWk6h!x5D!$7,/2!$iQ$!$:f&!$9a-!t/93K!t/H!$8$-!y>A!y,&6iQ1If0!xF$!#[2$!$7M$1!$6g2!$Z8$~fZO2!xh-!$6%M!s+$!$5v'O6Q6af0O!s=%!#=g&!#6F'60O2Q6a!#4E%e!sE'N!s5%O4!#>?&FQ6NO3Q2\!s4&2WQ2^!#UZLt!#;C+y!#UZ&6lfsfr!#U^$!#Go%zO2S6!#Ug&yO2S6nf0fn!$9F%!#U^'Q2eQ5ffdQ2hfbQ5ofaf`!#UJ&OOf[Q2mfZ!#UFLy!#UF'y!#UF<y!#UF'y!#UF1Y!#UF0Y!#UF5y!#T]/XO2!#UC;x!#UC$6o!#SU$S6!#T<'i!#S~5x!#U656nO1S6q!#UG,eO1S6r!s7&!s/+!sn+!t:$!#U+6x!#U+55g!#Tz:T!uL+6r!#TzLS6s!#T};!#DPD4Q63!#DP$5~Q69O4Q!#D,'5{Q6>Q67O4S6!#Tf+qO2S6!#Tf06ZQ6[Q6X!#C8$!#Ch2|!#Ch%vQ5wQ5x!#B]&w!#DHA!#F7%S6!$5c&5fO2S6y!#FE'6VO4S6z!#DH2v!#DH,!$%|065Q61!#E/$!#FG'5v!#F-&S6|!ti'}fX!#D$$f0Q6PQ!#J42fWQ2of2!$R_0H1b!w:$H!#`gO!z{,fx!$du&!~-&fnQ6nQ5e!$D:'!#`R,!}t$ofcQ2hfaQ5g!}r,f[OOfZQ2mfY!}tMx!}t+x!}t=x!}t+x!}t2X!}t1X!}t6x!}t0WO2S6~!}w<w!}w%70!}w&7!$&=0UO2S7!$'r6w!~%3!}_+!#`:'!#`C3Q!t4$!}q7w!}q7h!}q;S!#_m+n!#_mdS73Q6_fWQ6R!#Kg1!#WE<!#W0:!$G&:!s%%L!#R]%74!#S7,75!#SJ376!s957!#W9%77O2O3S78g02>?Q3aQ2X!#Vm%!$FU-!si$!sO$9!sD'!$G>,!tB$!#W3%3d!s8$4O1S7:!$Fs%7:!sb%;O5S7<!#VS%!~6&!#Ps,6\Q!#Ov4!#3$-1Xft!yv&=O2S7>O2!#P;'!#P&&fW!#V&3!v['36O1S7?O1S7@!v&+2S7A!#PW3S7B!#V%/78O2S7C!#V%16RO2Q7C!#V%278!#V%@!ux$O4O2S7D!#V%-!s^$7D!#V%$>k!$;>-1!#QQ%5gQ!$;4'7;O3O3S7EQ1hQ1Eg02@TQ1:g02A=!s-&[f0O1O4i2I2b!$cA$IQ7>Q!#W&$!$;+,Q4Wg02B[!x=$;Q79f0Q6}O5fX!tF&6RQ4YO3fW!$7o$2O4!{T&!$7j&7BO2S7Fg02CK!#3<$uf<Q4<Q7>Q7Ef=!$+-5sQ7>!yM$2Q4aQ7EQ1Xfu!yA$S7G!s3%4;Q4<O1O2Q!$4^$7E!xw+!#IO&gO2!yu%!$4^&7GO2Q4dQ5g!z8$;O3Q4e!t#&O6Q4f!s2$Q4<!#T=%!s>$4O5O:Q4gQ7FO1O;Q6d!#^&$E4Q7>g02FWS7HQ3d!{G,1TO1S7I!{G'!#^t$7J!tW$1!$#C$;f!#^_&3V!uF%!zy%KQ2uO2S7LO2S7M!#TB%H!tB$0Q7!#Uz$P!{[,3Vf0!sX$O2Q!sU+>!u4$!sI,Q7=!sJ&S7NO2!v<&7>O2S7Og02G?Q7=g02Hj!t0$!#Lq,6jQ!#L<O3RQ3Uf0p+01Bp+01Ap+01@fTfUfVfWfX!$X;&!#I,a2O6!u|2Q7O!u}+NO3eg02JIS7Pg02K1S7QQ7>!|'-JO3S7RO3S7Sg02K]Q7>!wo$JO3!t$+7SQ7NQ1;eO3!#>7L!#A+;!#4q$=Q5!$QK$!#`;+!#ms+h!#_P&7T!#Bq'sO2S7U!se'xQ5uQ69!#kj+ftO2S7V!t?7iQ6:!su&W!t0&6n!#kO-6[!sE$O4Q6!#C`36y!sa&XQ5~Q5tO!#n}F5w!s[&Y!t>'mO2S7ZQ6<!t~+rO2S7[!s`3!uw&e!uw+\Q68Q6?!u_,Q6l!#n<:!#Fc%S7]!t2&0O2S7^Q5v!#Fp-65!#Fp&!#8W%!#Lv:!#HA<S7_!ss'!#F`,6zQ!#Ec4!#:5-7KO2S7`O2!#Ev'!#Ee&fXQ7A!#EI1!#>D9!#j=1!s8>!s+%T!#=d-a!#=w4b!s95c!#>2&c!#4\$dg02MBS7eQ7Q!#>26b!#n</!sA0a!sA&7JO4S7f!#=i0!vZI7M!vO9!#=T2<Q!#=D0g!#I93!#=A0dO2S7h!#=A17AO2Q7h!#=A3d!#=AA!$Qa'7i!#=A/dO1Q7i!#=A$MnS7!uH$!#lJM;!}r'Q68!{-&u!v?,!}H+Q!|X26xQ6yQ6v!#3e/!s+%iQ66!#4#%!#m0$O4O4S7k!~19!|Y'Q5eO2S7l!#PL'6tO4S7m!sD'!vk$!$a<06ZQ7^!#O/%!u&+<!#P-&S7o!x8&YQ7g!$,M$3!#kh-!|x$DQ7PQ7QQ7`Q7RO3Q7Mf0O5!#;I%!#Jj$!|c%p!s7$^!#7Bh7Q6>!w;&WQ7TO4Q!#6W'7]Q5z!wO$!#4w'uO2S7!$c007YQ7ZQ7X!w_53iQ7l!x?+!#5-$!#6MD!#8x$S7r!#3U-f{O2O2Q5{O4Q!#8g'7\!#8g2!#Q3+z!#}S87W!wn$<!yr0Z!#8<-O4f\Q2mf[!#P|Lz!#P|'z!#P|<z!#P|'z!#P|1Z!#P|0Z!#P|5z!#P>/Y!#[r=y!#B-%s!#PF0~!#Ov5y!#[o6m!sZ,q!s/3!#Pq+s!#Pq9y!#Pq2!$2N+!#Pl0U!#[_+q!$1[e!{M+!~9/7mQ!}\5!y=%32O2!}d+!}SB!#E2&!#AC$!#;SYpO2S7t!#8&5S7ufXQ!#7f3Q!$rxe!%3h'S7v!#;>2!s$3S7w!#;N&w!#;N$xQ3`Q!$rW'!#R7/v!#;I83c!#RM-n!$r:&n!sv%yO4S7z!#;Z%!uk$!#QH5<Q!#Q@${!th+2S7|!v:$Q49f2!$?2%vQ4;Q1hO1S7}O2S7~O1Q4@Q7tO1O3S8!$$j,S81!#;O0xO2S82!#;O2gO2Q82!#;O3x!#;OAz!#;O&83!#;O/xO1Q83!su$!$f$/2!#Qh&o!#Hc,yO3O3S84Q1hQ4R!s+$!#Kn$tO2O2Q80Q1C!#QQ4!{VQ5k!{V9!t]%7g!#R#$X!$bp,!#R#/81O2S85Q!$bf$2fvf=Q1hQ5mQ84Q7tf>!#R$45m!u4$4`Q4aQ84!w|%1nO2S86Q7~!#Qr%84!#Qr3oO!$Ro$!#Qr'86!#Qr%oQ3d!vM$Q4e!ss&!#Qr$vQ1nQ1h!$#1&n!$_C&Q4gQ85O1O;fA!#w+&SfvO!$ZD&v!$ZD/87eQ87Q!$Z?$3!z$&wQ7}O2O1S88Q5lf@Q4qQ!$Z5$3fwf>Q1hQ72Q4sQ5lO1f?!u~57!#9z$!$Z0'72!$Z043Q88Q4t!sj$O3O2Q!$Y~$4fxf?!w-$iQ71f@!w'6i!w'+!$Yl/4!u4&x!u4&Q4tQ71O1O3fxQ4!s|&71!$Yg5@Q1hQ6p!$Yg=z!$Yg/Q4yf{Q2yQ1nO3S89eQ8!$],$0!$W#7!#:F+{!$gm&!$W7+8:O!$+2&8:!sw$Q4}f}Q4m!xN$!$Yh4}!uU%2S8;eQ8;Q50f~!sT,!$Yc2~!sT$!#=A$3;O2S8<eQ8!#X@&1Xp+01@!sJ$S8=!$Yf-8=!sD+!#4{$O1Q53!s:&A!sX&>!ufA!se&!ui4?!sj%56Q5YQ!$Q84Q59O5S8@f2f1Q!$YU'8>!tK+!|`%A!$YX18>Q8?O2S8B!sO,oO2O3S8CQ!$YE+!s3$!$YE+8>!#@V&Q8!t$'D!sg,X!vv%!w7%EQ!$YC'5D!t>$Af0O6Q!$X~$8EQ8DQ5F!tr'Q!$X|+HO4O4Q5I!sA%8>Q8BQ8@O4eO7Q5J!u0%!sB&@O!$XV2p+01B!th&FQ8FO3S8G!sG6oO2S8HQ8HO3S8I!$Wk$8JO!$X\2!sT&rO2S8KQ8KO3S8L!sG6uO2S8MQ8MO3S8!$YS%8OO2S8P!$Xb'8GQ8!$4a&8F!s:&I!$X&+8H!$Xb/!s`$!s/$LQ8!$YB&8!$YB%8!$YB,8M!$Xb2Q5V!tf&!#E:08FQ8H!#EQ48KQ8M!$X`+5[O3S8QeQ8QQ!$WE6p+01C!xv'!s3&!#FQ9!sD&r!sQ/!$WQ/8Rfbf!zj'C!|7&S!|-<B!|-0S8T!s]%8@!$Wj&@!$Wj'8RfbQ49f>Q4:Q8SO1Q8T!uU%aQ1`fcf?!#5X$p+01D!#7i'U!tI<C!tI2Vf@!$W{'cQ49f?Q8UQ8VO!$W{%@!t,,E!#6b,!t&8D!~U13Q1C!#dy'OPS8WQ6`Q!#dw24!$F0$!s4,!}t%XO2S8YO!#d|0e!#d\&S8Z!t$%!#<C+1SQ8YO2O2Q8Z!#dL&e!#6e%;Q2e!sd$e!sV,6a!sV'4e!sc+6Q7Pg02Q3S8[Q6`!#@J+8X!xV%\g02Q_S8]Q6`Q3d!s>%!#b/&8\Q2e!#b/p!s+&iQ5~!#P;$8^!#QV%zO2S8_!s;&`!s;%p+01@O2S8aQ!#bA+!w`$O2S8b!sz3!so%v!#_{&8c!s8&~O2S8d!sN,6W!sG&eO4S8f!t#/EO2S8g!u%9!ss%xO2S8h!sg&!$S-/p+01JO2S8jO2S8k!s_2!sJ,GO2S8lO2S8m!sm&n!tQ/BO2S8o!tK8!sj,HO2S8pO2S8!$Rx%8!#S{%f|O2S8!$WU,5u!sG&tO4O4S8uO4S8v!$TGGyO2S8!#dR%8x!tQ3KO2S8!sI$!#g@,7!#ez$S8{!uI/CO2S8!$W;&7!$G#%f}O2S8!%7_,5z!sb&~!tx$90!t@/Q2[!v~$!$&0+91!u2?wO2S9!xw&93Q7^!sG,6!v0&94!tr/AO2S95!ss37V!sR&!$pw$;f{O2S97!ss-8!sG&8O4S99!#P%%9:fkQ2mfj!#W1K!uS%!#7d,J!#7d?J!#7d-J!#7d19;fi!#W@0i!#W@4!s_&!#WC,hO2S9<Q!#WF9p+01I!#WI$9=O!#V$-!sd%fO!$%>5!s[%!#WS48jO1S9>!sW2!sT$O2S9?O1S9@!sD&!s/+!s~+!tN$1!t<;!$bZ9p+01FO2S9A!$%n:d!u8+9@!%-NE9B!$b`a7YQ!z`&Q8sQ8eO4Q!z?6U!yv&CQ97Q98O4O4Q8!}s8iQ7!~k&9DQ8m!{x2!u|,DO2!#5y%O4Q!#5n+!sT:EO2S9!%Go&S9FQ8!$cA,!#b_%S9G!{_'H!#3`88cQ8qQ8~O4S9IQ8!#8u&8{Q8_Q8^O!#a>4p+01G!~L-J!sv0!}F'!zc6F!#=L+2Q8tO4Q!#3k'94Q8hQ7r!ty%KO4O4fhQ7|fg!$-WF!#Z^:3Q2x!#Z0/9L!s5/!s9%M!#ZC%9MO2O3S9NQ7eQ8[Q!$^-+t!$^%-!si$!$^%6R!s<$8XO4S9O!#nf/!wA5!w0/7\!w0-9JQ!ut+!|K&!#n^-!#Zb'S9PO2S9Q!v>2!#na19NO2S9RO!#Z81|O2Q9R!#Z829N!#Z8@!uK$O4O2S9!$Uo%!#Z8$!s^$9SO3dQ!#n\R7rQ!#=G%Q8}Q9!|O096!}2$!#n\$!#:A'!zr/9FO4!ve,!s+&!|4'9A!|#+T!v~,O4S9U!{n99!%Ix%Q9?O2S9V!~U$S9W!~X7^!t$&X!~X-!|25H!|2-Y!t:1D!|2<G!|20~!~f/8{Q8wQ9GO4S9ZO4S9[!y?$iQ9Qfh!$>k2!#oe&8\Q2e!#oZ';g02SDQ9Qg02ThQ7HQ12!{F$S9\Q3ZQ9\!z-'!#d213Q!&8r$!|G/]O1S9^Q3^Q9\Q9!%eK$9_O2Q1HQ2OO1O2S9`O!$,|51!$fr1<!t71!s%$!%|L<S9aO2S9b!#Hp'9c!#Hp29`Q9P!v`$9c!#Hp%9b!#Hp'9bQ9b!#Hp/9`!#^h%9!ww&g02UHQ9PQ9`!#^O$O!sD%Q4PQ1?!$4c$W4Q1?Q9\Q3dQ9_Q2cQ3dQ1SO2O5!#9|$dg02W\Q9QQ9_!$,=,9dQ9b!#I2p98Q97!|V%95!#H_$!#GQ'93Q8a!|j$!#B2-FO2S9e!sk08xQ8zQ8r!|}53iQ9!#BL&fQ8}!zV$!|[%g!#F,A!#JV&9h!#:\2LO2S9iO2S9jQ9CO4Q!#JT'7\Q8d!}5$O4S9k!|h6K!|h-l!u;1!}T$8{!#3P/D!#3P&S9m!u/%flQ2mfk!$<;29n!#D5@K!#D5-K!#D5?K!#D5-K!#tL1j!#D20j!#D28K!#CL/iO2!#D/>J!#D/%!$QF%!sa0gO2S9p!#Bt8J!#D26yO1S9!#tP&!#D;'!#DD3Q9o!#Cu<J!#Cu58l!#Ch:e!#Ch+>!$QKM9r!#ChA!#8<4!#7x-7\!#7g+S9sQ9YQ!#6S<!#?b3!#r|1!#?_09]!#4`-!&$#3S9u!#?]&!%<X$9vg02Y@!$/%5!sc$2O3Q9_O2S9w!#?A0!uV-!u7%!ub0!#9^&9bO2S9x!#9G'9Z!{n&i!#7933Q!&2a/9y!#9R3!#?I0vO2S9z!#?I19QO2Q9z!#?I3v!#?IAw!#?I'{!#?I/vO1Q9{!#?IV9GQ!#S/&9|Q8d!~z&|!~z-!#4~$S9}!#43-!sE&3Q9VQ9T!#Iw-8n!yK/~O4S:0!#H%9iQ8k!#@e17\!#@e+S:1!#535I!#53+:!$&G08cQ7^!#KU$!#A,'9C!#@l&S:3!xC&jQ9yfi!$/7:9dQ9b!#>P+Q8WQ9b!#^k3!#Gv0!$Nw/:4O1S:5!#_2%:5!z~$:6O2S:7!#>,1h!#=;':8!#=;3aQ:7O2O2Q:8!#_,&h!#=;'2h!sd$!#=;,!#=8%bO2!s^'4e!sk+6Q7PQ8[Q9b!#_0+:6O3O3S:9Q8]Q9b!t{$6!#_',:9Q2h!#<wp8tQ8!$B4%8o!#<w$!#<T'8iQ95!z=$!#<w-G!$/s19hQ9jQ9f!zJ53!yd$!t&%!#;e&!$1pC!#>U&!#<k1M!#AS$6!#>g-7\!#>g2!zU0L!$1s88xQ7^!#=W%!|c'8c!#>c-O4fmQ2mfl!#YhOL!#<Y-L!#<Y?L!#<Y-L!#<Y1k!#<Y0k!#<Y8L!#;v/j!#<Y@!&1y%::!#:}/!#Z>4!sT'!#<O49i!s],q!s/3!sf+!t/$!#<L9K!#<L6pO1S:;!#<O8!#[K+9!$2;eS:<!xZ&!#5R-:1Q!#4`49x!#4`'!#4O$S:=!#4R8!#U3B!#<d:!#<g0:!#4Y/>O!#<g2:?!s95@!#<z%:@!#4z$A!#UY3Z!#UY-!si$!$EF8!t?$2O3Q:6O4S:B!#=C/!s+5!#:1$!#I#$|Q!#9x&9~!~6%!vG&2m!#7s3S:C!#<t/:AO2S:D!#<t2yO2Q:D!#<t2:A!#<t@!u+$O4O2S:E!#<t-!s^$:E!#<tP8`Q8aQ9X!uP%8f!#3x$8u!#4h-90Q!#gY193Q9x!#<$$95Q!#f;$S:FO4!#f;,4!#:z5:9Q2hf0O5g02YlQ1`Q:<Q:Cg02[JS:G!#8%:!#B-,!#L?,9kQ!#J|49x!#J|'!#Jk55!#A\,9nO3Q!#Ew4f3Q:G!tN<!#ln$!u`=Q2aQ!#i9/4!#6O59;fif4!#h40!s5'iQ1`f4O2!#5T%4!#Hy$!#d`4Q9b!$%S%2_Q:CQ:C!#7V@I!#7V-I!#7V?I!#7V-I!#7V1hf3O3S:H!u2,!s8&I!u5,3O2S:J!u8&3!sl&!#52$p!#7_>H!#7_%KO!#M:4eO!#jC9H!#7f2!#il'!#6i'!#6r+!#7a'K!#7a<H!#7a59E!#M/:c!tf+:;!#7^FS:LO2S:MO2S:N!$5;$!x/$!$%<$:HQ:Nf5!s1$IQ:Mf4!s1$JQ:Lf@f!$J'%!s$+Bi2J3sfEpB212JOB!s-1i2K2m!%%~$Ki2L2WM!s2$Li2M2MU!s2$Mi2N3dWD!s3$Ni2O3dSC!s3$Oi2P3dHd!s3$Pi2Q5Hl_s!&^#$Qi2R5Ha!s5'Ri2S5Hn!s5'Si2T3zhT!s3$Ti2U3zhS!s3$Ui2V4zhL!tb%Vi2W2C!%0+$Wi2X2MI!s2$Xi2Y2H!u:%YOBQ7LfDO6!uS,!$O'%73Q2a!$p,9O7O3e!%<^%5qQ6MO3!%'?+OBi2Z2m0!s4$!%,C$L!s+$!v=%N!s+$O!s+$P!s+$Q!s+$R!s+$!u?%Ti2[4zhS!sj%[i2\4zhL!s4%\!s+$W!s+$X!s+$Yi2]3zh!u7%]!s+$Ui2^3zh!tF%^OBi2_2E!sT%_Q!%yf$TO2!u&,!s+$!tt&!%+]O\!|t']O2S:O!&<B&fWQ2iQ2|f0!&Op6eQ35fLQ2hfJQ33!&<C+fDOOfCQ2mfB!#DYKfa!#3~&fa!$ON<a!$ON'a!#3u1A!#DM0A!$ON5aQ1afaf`f@f>f<!~+,3W!}z$!s6'f]O2!tz$!#WB&:P!#WB;!v[%Y!~u+f^!&dE$2!&bU+Q35Q33!t%&ZO2!va/!&aB&!sD&\O2!vc%!s6&[O2!vm%fCfBfAOOS:Qf@Q38f?Q2of>!{,1!x]Q!xRSc!#dZ$[dO2!x\:!sH&]GO2!xf7!vdA!uO$!si'_0O2!uY7!sU$Xi2`2FR!s2$`i2a2Hf!s2$ai2b3Hf!%B`$bi2c4Hu47!s4$ci2d3Hsu!s3$di2e3Hsl!s3$ei2f4Hs3!tX%fi2g2Hn!s2$gi2h2j!%>j$hi2i3j7!sK%ii2j3j16!s3$ji2k2j8!s2$ki2l2j!tN%li2m1m!s1$mi2n2fc!s2$ni2o1F!s1$oi2p2t!sl%pi2q2t5!s2$qi2r2t4!s2$ri2s2t!#T#$si2t3s1!t_%ti2u3s1!t:%ui2v2s!tR%vi2w2s!ul%wi2x2s!t0%xi2y2s!s|%yi2z2s!s|%zi2{2s!uO%{i2|2a!sb%|i2}2a!sb%}i2~2a!tl%~i302a!sn$30i312a!sn$31i322a!sn$32i332a!tw$33i342t!s>%4i352t!s>%5i362t!u6$36i372tp!s2$7i382g!s2%8i392ra!s2$9i3:4fil!xq$3:i3;2d!sL%;i3<1!wy$3<i3=1!x{$3=i3>3s!%Cq$3>i3?3us!sV%?o").
Qed.

(** gzopen's return with no input left: the handle stored at sp1 + 72, the result 0 in s10, the exit. *)
Lemma hwp_after_e : forall (usp sp1 f dp file : Z)
    (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem) (j0 j8 j16 j72 j1 : list byte),
  sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  rw_cells bsegs m sp1 (hframeP_j sp1 f j0 j16 j1 (CB 8 j8) (CB 8 j72)) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
                   s2 s3 s4 (wz 0) s6 s7 s8 (wz dp) (wz 0) s11 t3 t4 t5 t6)
              F (wz loopP_exit) fc None m' (seg_rom bsegs)
      /\ munch [(sp1 + 72, sp1 + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' sp1 (hframeP_j sp1 f j0 j16 j1 (CB 8 j8) (C8 (wz file))))
    (MS (mkR ra (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 (wz 0) s6 s7 s8 (wz dp) s10 s11 t3 t4 t5 t6)
        F (wz HW_RA_GO) fc None m (seg_rom bsegs)).
Proof.
  intros until j1. intros Hs32 Hsl Hsu Hu47 FR MI.
  unfold HW_RA_GO, loopP_exit. unfold hframeP_j in *.
  pose proof (munch_refl [(sp1 + 72, sp1 + 80)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  replace (sp1 + -96) with (sp1 - 96) by lia.
  (* 0x86864 sd a0,72(s1); beqz s5 (taken); 0x87634 li s10,0; j 87678 *)
  lstep. zstep. if_true. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact FR].
Qed.

(** ** The A level *)

(** [hcellsP] without the frame's first run at [sp1]: the last VLA's base at sp1 + 128, the junk up to the saved
    registers, the saved registers, the fake frame's descriptor, the name and the shadow, the mode cell's VLA,
    whences' and errnum's bytes, musl's errno. *)
Definition hcellsP_rest (m : mem) (usp sp1 f : Z) (rsav : list word) : Prop :=
  (exists vb, rw_cells bsegs m (sp1 + 128) [C8 (wz vb)] /\ vb_okP usp sp1 vb)
  /\ (exists jb, rw_cells bsegs m (sp1 + 136) [CB (Z.to_nat (usp - 104 - (sp1 + 136))) jb])
  /\ rw_cells bsegs m (usp - 104) (map C8 rsav) /\ length rsav = 13%nat
  /\ rw_cells bsegs m f hw_hd
  /\ rw_cells bsegs m (f + 32) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]
  /\ rw_cells bsegs m (f ≫ 3 + 2147450880) hw_sh
  /\ (exists jv, rw_cells bsegs m (sp1 - 96) [CB 96 jv])
  /\ (exists jw, rw_cells bsegs m (f + 64) [CB 20 jw])
  /\ (exists je, rw_cells bsegs m (f + 128) [CB 4 je])
  /\ (exists ve, rw_cells bsegs m D_defs.ERRNO_A [C4 ve]).

(** The harness's memory at gzopen's return, before the handle and the loop's cell are stored: [c8] at sp1 + 8 and
    [c72] at sp1 + 72. *)
Definition hcellsP_j (m : mem) (usp sp1 f : Z) (rsav : list word) (c8 c72 : cell) : Prop :=
  (exists j0 j16 j1, rw_cells bsegs m sp1 (hframeP_j sp1 f j0 j16 j1 c8 c72))
  /\ hcellsP_rest m usp sp1 f rsav.

Lemma hwa_rw_addr : forall (m : mem) A A' cs, A = A' -> rw_cells bsegs m A cs -> rw_cells bsegs m A' cs.
Proof. intros m A A' cs E H. subst A'. exact H. Qed.

Lemma hwa_size_map_C8 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; cbn [map cells_size csize length]; lia. Qed.

(** Any 8 bytes at sp1 + 8 are a word's (HarnessDefsP's [hcellsP] states that cell as a word). *)
Lemma hwa_frame_w8 : forall (m : mem) sp1 f (j0 j8 j16 j1 : list byte) (c72 : cell),
  rw_cells bsegs m sp1 (hframeP_j sp1 f j0 j16 j1 (CB 8 j8) c72) ->
  rw_cells bsegs m sp1 (hframeP_j sp1 f j0 j16 j1 (C8 (le_bytes_to_word j8)) c72).
Proof.
  intros m sp1 f j0 j8 j16 j1 c72 H. pose proof H as [[WF _] _]. unfold hframeP_j in *.
  cbn [cells_wf cell_wf] in WF. destruct WF as (L0 & L8 & L16 & _ & _ & _ & _ & _ & _ & L72 & _ & L1 & _).
  apply (rw_cells_recast m sp1 _ _ H).
  - cbn [cells_wf cell_wf]. repeat split; assumption.
  - cbn [cells_bytes cbytes]. rewrite (R_depot_defs.dep_le8_of_bytes j8 L8). reflexivity.
Qed.

(** The stack from the VLA's base to [usp]: the VLA, the frame, the last VLA's base, the junk, the saved
    registers. *)
Lemma hwa_rest_stk : forall (m : mem) usp sp1 f rsav,
  hcellsP_rest m usp sp1 f rsav -> stk bsegs m sp1 (sp1 + 128) -> sp1 + 136 <= usp - 104 -> 96 <= sp1 ->
  stk bsegs m (sp1 - 96) usp.
Proof.
  intros m usp sp1 f rsav ((vb & VBC & _) & (jb & JB) & SAV & LEN & _ & _ & _ & (jv & VLA) & _) STF H1 H2.
  pose proof (stk_of_rw_cells bsegs m _ _ JB) as S1.
  pose proof (stk_of_rw_cells bsegs m _ _ SAV) as S2.
  pose proof (stk_of_rw_cells bsegs m _ _ VLA) as S3.
  pose proof (stk_of_rw_cells bsegs m _ _ VBC) as S4.
  rewrite hwa_size_map_C8, LEN in S2. cbn [cells_size csize] in S1, S3, S4.
  rewrite Nat.add_0_r, Z2Nat.id in S1 by lia.
  replace (sp1 + 136 + (usp - 104 - (sp1 + 136))) with (usp - 104) in S1 by lia.
  replace (usp - 104 + Z.of_nat (8 * 13)) with usp in S2 by lia.
  replace (sp1 - 96 + Z.of_nat (96 + 0)) with sp1 in S3 by lia.
  replace (sp1 + 128 + Z.of_nat (8 + 0)) with (sp1 + 136) in S4 by lia.
  apply (stk_merge bsegs m _ sp1 _ S3); [| lia].
  apply (stk_merge bsegs m _ (sp1 + 128) _ STF); [| lia].
  apply (stk_merge bsegs m _ (sp1 + 136) _ S4); [| lia].
  exact (stk_merge bsegs m _ (usp - 104) _ S1 S2 ltac:(lia)).
Qed.

(** A write inside the frame's first run [sp1, sp1 + 128) keeps [hcellsP_rest]. *)
Lemma hwa_rest_store : forall (m m' : mem) usp sp1 f rsav,
  hcellsP_rest m usp sp1 f rsav -> munch [(sp1, sp1 + 128)] m m' -> wmono bsegs m m' ->
  sp1 + 136 <= usp - 104 -> usp <= 0x800000000000 -> 0 <= f -> f + 256 <= sp1 - 96 -> 0x7fff7f800000 <= sp1 ->
  hcellsP_rest m' usp sp1 f rsav.
Proof.
  intros m m' usp sp1 f rsav ((vb & VBC & VB) & (jb & JB) & SAV & LEN & HD & NM & SH & (jv & VLA) & (jw & WH)
    & (je & ERR) & (ve & ENO)) MU WM H1 H2 H3 H4 H5.
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (Q : f / 8 < 17592186044416) by (apply Z.div_lt_upper_bound; lia).
  assert (Q0 : 0 <= f / 8) by (apply Z.div_pos; lia).
  split; [exists vb; split; [| exact VB]; apply (rw_cells_transport bsegs _ m m' _ _ VBC MU WM);
          cbn [cells_size csize disjoint_from Nat.add]; split; [right; lia | exact I]|].
  split; [exists jb; apply (rw_cells_transport bsegs _ m m' _ _ JB MU WM); cbn [disjoint_from];
          split; [right; lia | exact I]|].
  split; [apply (rw_cells_transport bsegs _ m m' _ _ SAV MU WM); cbn [disjoint_from]; split; [right; lia | exact I]|].
  split; [exact LEN|].
  split; [apply (rw_cells_transport bsegs _ m m' _ _ HD MU WM); unfold hw_hd; cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  split; [apply (rw_cells_transport bsegs _ m m' _ _ NM MU WM); cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  split; [apply (rw_cells_transport bsegs _ m m' _ _ SH MU WM); unfold hw_sh; cbn [cells_size csize disjoint_from Nat.add];
          rewrite E3; split; [left; lia | exact I]|].
  split; [exists jv; apply (rw_cells_transport bsegs _ m m' _ _ VLA MU WM); cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  split; [exists jw; apply (rw_cells_transport bsegs _ m m' _ _ WH MU WM); cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  split; [exists je; apply (rw_cells_transport bsegs _ m m' _ _ ERR MU WM); cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  exists ve. apply (rw_cells_transport bsegs _ m m' _ _ ENO MU WM). cbn [cells_size csize disjoint_from Nat.add].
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
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Hypothesis Hpush : cl_push_laws addr env frame client cl_live cl_frames cl_push.

Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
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
  /\ envA Σ (cl_push c (f, 2%nat)) s m (owned r) (wz (sp1 - 96)) tp lo /\ gzf s m file r /\ mode_ok r /\ api_ok r
  /\ CL m
  /\ bytes_at bsegs m dp (gz_bytes rest) /\ Forall (fun x => 0 <= x < 256) rest
  /\ (0 < zlen rest -> acc bsegs m dp (zlen rest))
  /\ client (cl_push c (f, 2%nat)) s (wz (sp1 - 96)) dp (zlen rest) /\ 0 < dp /\ dp + zlen rest <= lo
  /\ zlen rest < 2 ^ 31
  /\ (sp1 = usp - 256 \/ sp1 = usp - 272) /\ sp1 mod 32 = 0 /\ usp mod 16 = 0
  /\ lo + FUZZ_STACK_GZ <= usp /\ usp + 16 <= USTACK_TOP
  /\ 0 < f /\ f mod 64 = 0 /\ f + 256 <= rt_sp0 RT Σ0 - STACK_WIN /\ (f + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo (sp1 - 96)
  /\ rt_frames RT Σ = (f, 2%nat) :: rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ (length fs <= 1 + i)%nat
  /\ rt_credit RT Σ0 - rt_credit RT Σ + hpot r <= HARNESS_FRAME_CR + fold_right Z.add 0 (map cr_of fs)
  /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0) + live_used i)%nat
  /\ rt_sp0 RT Σ0 - STACK_WIN <= lo
  /\ (length (rt_frames RT Σ0) + FUZZ_FK_GZ <= FRAMES_MAX)%nat
  /\ FUZZ_CR_GZ <= rt_credit RT Σ0
  /\ Z.of_nat (length (rt_live RT Σ0)) + FUZZ_LIVE_GZ <= LIVE_MAX
  /\ (0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp /\ dp + zlen rest <= p + n)
  /\ (forall x, f <= x < f + 256 \/ f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 32 ->
        ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x)
  /\ rt_vsh RT Σ = vsh ++ zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0 /\ vsh_okP vsh
  /\ usp <= rt_ceil RT Σ0
  /\ sz_ok r.

(** The world at gzopen's return, before the frame cells +8 and +72 are stored: [c8] and [c72] there. *)
Definition hworldA_j (c8 c72 : cell) (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT)
    (lo usp : Z) (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp : Z) (rest : list Z) : Prop :=
  hworldA_c (fun m0 => hcellsP_j m0 usp sp1 f rsav c8 c72) i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp
    rest.

Lemma hworldA_of_c : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest,
  hworldA_c (fun m0 => hcellsP m0 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav) i fs c s0st m00 Σ0 lo
    usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest.
Proof. intros until rest. intros H. exact H. Qed.

(** Writes inside the frame's first run [sp1, sp1 + 128), with the stack from the VLA to [usp] whole, keep the world
    but its harness cells: the gz layer's [env] by popping to the entry's [usp] (GzEnvLaws' [law_pop]) and pushing
    back ([law_push]), the frame by [law_own_write] there, the handle (its blocks are outside the stack:
    [law_stack_sep]), the runtime (the cells are the harness's stack: [ART_of_munch]). *)
Lemma hworldA_c_store : forall (CL CL' : mem -> Prop) (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem)
    (Σ0 : rts RT) (lo usp : Z) (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m m' : mem)
    (Σ : rts RT) (r : option G) (file dp : Z) (rest : list Z) (W : list (Z * Z)),
  hworldA_c CL i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  stk bsegs m (sp1 - 96) usp -> munch W m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  (forall x, outside [(sp1, sp1 + 128)] x -> outside W x) -> CL' m' ->
  hworldA_c CL' i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m' Σ r file dp rest.
Proof.
  intros until W. intros HW STK MU WM MI' SUB CLm'.
  destruct HW as (ENV0 & ART0 & FR & ENV & GZF & MOK & API & _ & DATA & DRNG & ACC & CLI & DPOS & DLO & DLEN & HSP
                  & S32 & U16 & LOU & UT & F0 & F64 & FLO & FHI & ARTm & MI & STK1 & FRS & SP0 & LFS & CR & LV & BSP
                  & BFK & BCR & BLV & INC & NFA & VSA & V12 & CEA).
  pose proof Hlaws as (_ & _ & L_sep & _ & L_own & L_push & L_pop & _ & _ & L_trans & L_mono & _).
  pose proof Hpush as (_ & _ & P_envin & _ & P_frout & _).
  set (c1 := cl_push c (f, 2%nat)) in *.
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  pose proof STK1 as (LO0 & _ & _).
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  assert (ES : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (MU0 : munch [(sp1, sp1 + 128)] m m') by exact (munch_weaken W _ m m' SUB MU).
  assert (MUL : munch [(lo, usp)] m m').
  { apply (munch_weaken [(sp1, sp1 + 128)] _ m m'); [| exact MU0].
    intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia | exact I]. }
  assert (MUO : munch ((lo, usp) :: fp_of addr (owned r)) m m').
  { apply (munch_weaken [(lo, usp)] _ m m'); [| exact MUL].
    intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [exact Hx | exact I]. }
  pose proof ENV0 as (E0 & _). destruct ENV as (E1 & TPA & OWN & CLL & CLF & LEN).
  (* the entry's env at the pushed client: the fake frame lies below lo, and nothing is owned there *)
  assert (E0' : env c1 s0st m00 [] (wz usp) tp lo).
  { apply (P_envin c (f, 2%nat) s0st m00 [] (wz usp) tp lo E0); [| constructor |].
    - cbn [fst snd]. change (fs_size 2) with 256. pose proof FLO as B. pose proof BSP as B'. lia.
    - exact (proj2 (af_frames_align RT AF Σ m f 2%nat ARTm ltac:(rewrite FRS; left; reflexivity))). }
  assert (EU1 : env c1 s m (owned r) (wz usp) tp lo).
  { apply (L_pop c1 s m (owned r) (wz usp) (wz (sp1 - 96)) tp lo s0st m00 [] E1 E0'); rewrite ?EU, ?ES;
      [lia | exact STK]. }
  assert (E1' : env c1 s m' (owned r) (wz (sp1 - 96)) tp lo).
  { apply (L_push c1 s m m' (owned r) (wz usp) (wz (sp1 - 96)) tp lo EU1); rewrite ?EU, ?ES;
      [lia | exact MUO | exact WM | exact MI']. }
  destruct (L_own c1 s m m' (owned r) (wz usp) tp lo EU1 ltac:(rewrite EU; exact MUO) WM MI') as [_ FR1].
  pose proof (L_trans c s0st s s m00 m m' (wz usp) ERRNO_IV FR
                (L_mono c s s m m' (wz usp) (wz usp) [] ERRNO_IV (P_frout c (f, 2%nat) s s m m' (wz usp) [] FR1)
                   (Z.le_refl _) (fun _ _ => I))) as FR'.
  pose proof (L_sep c1 s m (owned r) (wz usp) tp lo EU1) as SEP. rewrite EU in SEP.
  assert (GZF' : gzf s m' file r).
  { destruct r as [g|]; [| exact GZF].
    destruct (API g eq_refl) as (SRC & _ & _).
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m' file g GZF SRC).
    eapply munch_keeps; [exact MUL | exact WM |].
    exact (outside_one_of _ lo usp SEP). }
  assert (DATA' : bytes_at bsegs m' dp (gz_bytes rest)).
  { apply (bytes_at_transport bsegs _ m m' _ _ DATA MU0). cbn [disjoint_from]. split; [| exact I].
    left. unfold gz_bytes, zlen in *. rewrite length_map. lia. }
  assert (ACC' : 0 < zlen rest -> acc bsegs m' dp (zlen rest)).
  { intros Hn. apply (acc_transport _ m m' dp (zlen rest) (ACC Hn) MU0 Hn). cbn [disjoint_from]. split; [| exact I].
    left. unfold shad, SHB.
    assert (Q : (dp + zlen rest - 1) / 8 < 17592186044416) by (apply Z.div_lt_upper_bound; lia).
    assert (Q0 : 0 <= dp / 8) by (apply Z.div_pos; lia).
    lia. }
  assert (ART' : ART RT Σ m').
  { apply (ART_of_munch RT AF Σ m m' _ lo ARTm ltac:(rewrite SP0; exact BSP) MU0 WM).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  assert (STK' : stk bsegs m' lo (sp1 - 96)).
  { apply (stk_transport_disjoint bsegs _ m m' lo (sp1 - 96) STK1 MU0 WM). cbn [disjoint_from].
    split; [lia | exact I]. }
  exact (conj ENV0 (conj ART0 (conj FR' (conj (conj E1' (conj TPA (conj OWN (conj CLL (conj CLF LEN)))))
          (conj GZF' (conj MOK (conj API (conj CLm' (conj DATA' (conj DRNG (conj ACC' (conj CLI (conj DPOS
          (conj DLO (conj DLEN (conj HSP (conj S32 (conj U16 (conj LOU (conj UT (conj F0 (conj F64 (conj FLO
          (conj FHI (conj ART' (conj MI' (conj STK' (conj FRS (conj SP0 (conj LFS (conj CR (conj LV (conj BSP
          (conj BFK (conj BCR (conj BLV (conj INC (conj NFA (conj VSA (conj V12 CEA)))))))))))))))))))))))))))))))))))))))).
Qed.

(** The stores after gzopen's return (the handle at +72; with input left also ~(f + 64) at +8) give the loop's
    world: the frame's first run at [m'] with the handle and a word [w8] at +8 that is ~(f + 64) when [hcellsP]'s
    [live8] holds. *)
Lemma hworldA_of_go : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT)
    (lo usp : Z) (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m m' : mem) (Σ : rts RT)
    (r : option G) (file dp : Z) (rest : list Z) (j8 j72 : list byte) (W : list (Z * Z))
    (j0 j16 j1 : list byte) (w8 : word),
  hworldA_j (CB 8 j8) (CB 8 j72) i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch W m m' -> (forall x, outside [(sp1, sp1 + 128)] x -> outside W x) -> wmono bsegs m m' -> mem_inv bsegs m' ->
  rw_cells bsegs m' sp1 (hframeP_j sp1 f j0 j16 j1 (C8 w8) (C8 (wz file))) ->
  (((0 <? zlen rest) || (0 <? Z.of_nat i)) = true -> w8 = wz (18446744073709551615 - (f + 64))) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m' Σ r file dp rest.
Proof.
  intros until w8. intros HW MU SUB WM MI' FR' L8.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & ((k0 & k16 & k1 & FR) & REST) & _ & _ & _ & _ & _ & _ & _
                    & HSP & _ & _ & LOU & UT & F0 & _ & FLO & _ & ARTm & _ & _ & _ & SP0 & _ & _ & _ & BSP & _).
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  assert (FLO' : f + 256 <= lo) by (pose proof FLO as B; pose proof BSP as B'; unfold STACK_WIN in B, B'; lia).
  pose proof (stk_of_rw_cells bsegs m _ _ FR) as STF. unfold hframeP_j in STF. cbn [cells_size csize Nat.add] in STF.
  replace (sp1 + Z.of_nat 128) with (sp1 + 128) in STF by lia.
  pose proof (hwa_rest_stk m usp sp1 f rsav REST STF ltac:(lia) ltac:(lia)) as STK.
  assert (MU0 : munch [(sp1, sp1 + 128)] m m') by exact (munch_weaken W _ m m' SUB MU).
  apply hworldA_of_c.
  apply (hworldA_c_store (fun m0 => hcellsP_j m0 usp sp1 f rsav (CB 8 j8) (CB 8 j72))
           (fun m0 => hcellsP m0 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav) i fs c s0st m00 Σ0 lo
           usp tp rsav sp1 f vsh s m m' Σ r file dp rest W HW STK MU WM MI' SUB).
  split.
  - exists j0, j16, j1, w8. split; [exact FR' | exact L8].
  - apply (hwa_rest_store m m' usp sp1 f rsav REST MU0 WM); lia.
Qed.

Hypothesis CASES : forall cs, 0 <= cs < 26 ->
  case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
    cl_push RT nstep cr_of hpot cs.
Hypothesis EPI :
  epi_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
    cl_push RT nstep cr_of hpot.

(** gzopen's return: the handle stored in the frame, then the loop's first iteration (the loop's cell +8 stored), or
    the exit for an input with no operation byte; as implMA of the rest of fuzz_one_p.  The registers at the
    return: the handle in a0, the fake frame's shadow address in s2, the input left in s5 and its address in s9;
    the code reads no other one before it writes it. *)
Lemma afterA : forall (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp : Z) (rest : list Z) (j8 j72 : list byte)
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3v s4v s6v s7v s8v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (PMc : Model -> Prop) (cf : config),
  hworldA_j (CB 8 j8) (CB 8 j72) 0 fs c s0st m00 Σ0 lo usp tp
    (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) sp1 f vsh s m Σ r file dp rest ->
  frm0 fc -> open_ok r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
                 s3v (wz (f ≫ 3 + 2147450880)) s4v (wz (zlen rest)) s6v s7v s8v (wz dp) s10v s11v t3 t4 t5 t6)
            F (wz HW_RA_GO) fc None m (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (gbind gops (run_ops_p gops hops gfuel r (ops_kP 1 rest)) epikP) s
    (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf.
Proof.
  intros until cf. intros HW FRM OPEN FDO MST HA.
  pose proof OPEN as [_ USED].
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & ((j0 & j16 & j1 & FR) & REST) & _ & _ & _ & _ & _ & _ & DLEN
                    & HSP & S32 & _ & LOU & UT & F0 & _ & FLO & _ & ARTm & MI & _ & _ & SP0 & _ & _ & _ & BSP & _).
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  assert (FLO' : f + 256 <= lo) by (pose proof FLO as B; pose proof BSP as B'; unfold STACK_WIN in B, B'; lia).
  (* gzopen's handle: position 0, no seek pending, so both rooms are whole *)
  assert (ROOM : hroomP 2 r).
  { assert (E : Z.of_nat 2 * 2 ^ 61 = POS_MAX) by reflexivity.
    split; intros g Hg; specialize (USED g Hg); unfold gz_used in USED; rewrite E; lia. }
  destruct rest as [|b d'].
  - change (zlen (@nil Z)) with 0 in HA.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
    { intros ms <-. eapply (hwp_after_e usp sp1 f dp file); first [exact FR | exact MI | lia]. }
    intros c1 Hc1. destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m' & -> & MU & WM & MI' & FR') & Hc1').
    clear Hc1.
    (* the cell +8 was not stored: its 8 bytes as a word; [live8] is false for an empty input at round 0 *)
    pose proof (hwa_frame_w8 m' sp1 f j0 j8 j16 j1 _ FR') as FR8.
    assert (L8 : ((0 <? zlen (@nil Z)) || (0 <? Z.of_nat 0)) = true ->
                 le_bytes_to_word j8 = wz (18446744073709551615 - (f + 64)))
      by (intros H; vm_compute in H; discriminate H).
    assert (SUB : forall x, outside [(sp1, sp1 + 128)] x -> outside [(sp1 + 72, sp1 + 80)] x).
    { intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia | exact I]. }
    pose proof (hworldA_of_go 0 fs c s0st m00 Σ0 lo usp tp _ sp1 f vsh s m m' Σ r file dp [] j8 j72 _ j0 j16 j1 _
                  HW MU SUB WM MI' FR8 L8) as HW'.
    assert (ROOM0 : gz_room r 0).
    { destruct ROOM as [U _]. intros g Hg. specialize (U g Hg).
      assert (E : Z.of_nat 2 * 2 ^ 61 = 4611686018427387904) by reflexivity. lia. }
    apply (igbA gops nstep Hnobs GBIND _ _ (run_ops_p gops hops gfuel r (ops_kP 1 [])) epikP s
             (fun y s' c' => y = (r, false) /\ s' = s /\ c' = c1)).
    { cbn [ops_kP dec_op run_ops_p]. rewrite GRET. apply (implMA_retF nstep). split; [reflexivity | split; reflexivity]. }
    intros y s' c' (-> & -> & ->).
    eapply (EPI 0%nat fs c s0st m00 Σ0 lo usp gp tp sp1 f vsh s m' Σ r file dp [] false)
      with (PMc := pin PMc (cfg_model cf)) (cf := c1);
      [exact HW' | exact FRM | exact ROOM0 | lia | exact (pin_fdfs_only PMc _ FDO) | exact (pin_mat_stable PMc _ MST)
      | exact Hc1'].
  - assert (ZL : 1 <= zlen (b :: d')) by (rewrite zlen_consP; unfold zlen; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
    { intros ms <-. eapply (hwp_after usp sp1 f (zlen (b :: d')) dp file); first [exact FR | exact MI | lia]. }
    intros c1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m' & a0' & -> & MU & WM & MI' & FR') & Hc1').
    clear Hc1.
    assert (SUB : forall x, outside [(sp1, sp1 + 128)] x -> outside [(sp1 + 8, sp1 + 16); (sp1 + 72, sp1 + 80)] x).
    { intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia | split; [lia | exact I]]. }
    pose proof (hworldA_of_go 0 fs c s0st m00 Σ0 lo usp tp _ sp1 f vsh s m m' Σ r file dp (b :: d') j8 j72 _ j0 j16 j1
                  _ HW MU SUB WM MI' FR' (fun _ => eq_refl)) as HW'.
    apply (igbA gops nstep Hnobs GBIND _ _ (run_ops_p gops hops gfuel r (ops_kP 1 (b :: d'))) epikP s
             (fun y s' cf' => implMA bsegs node nstep obsF (epikP y) s'
                (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf')).
    { eapply (lh1A gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live
                cl_frames cl_push RT AF nstep Hnobs cr_of hpot GBIND GRET CASES EPI fs c s0st m00 Σ0 lo usp
                gp tp
                ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o sp1 f vsh s m' Σ r file dp b d')
        with (PMc := pin PMc (cfg_model cf)) (cf := c1);
        [exact HW' | exact FRM | exact ROOM | exact (pin_fdfs_only PMc _ FDO) | exact (pin_mat_stable PMc _ MST)
        | exact Hc1']. }
    intros y s' cf' H. exact H.
Qed.

End AfterA.
