(* SPDX-License-Identifier: MIT *)
                                                  
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import SysStep ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P Require Import Printf_sn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import FX_lib F_memset F_memcpy F_fwritex F_pop_arg F_printf_iface F_printf_core.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import F_printf_snsink F_sn_write F_towrite F_vfprintf F_vsnprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import F_pkit R_m2s I_consts I_qck F_achk F_fpA_kit FX_Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import I_pck I_pcbits I_pchead I_pcfmt I_vprintfw I_vfsnw I_vsnw2 I_snpw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3B Require Import IWalk IVsn PcomOk ISnWalk ISn ISnFmt ISnS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ISnSSS () := KReplay.lz_vm "#$AvI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only5GzFPA3Lib5Fcsr05fcsr000I!tW+4Init9Datatypes6option!sH/!v]4Z!sf>3nat!sE>4list00C!uYn4GzFP3Lib4Step8rw_cellsC!vdx6ImageA5bsegsK!u\A2I!u\w5Cells4cell00K!t0~!t0$5!uZB1!x8x3Mem8bytes_at!x7tB1A6FX_lib2zb!#3+=Z!~_?1Z!urq!th,_achk4chkrC56Stdlib6ZArith6BinInt1Z2le!sB<3add!tgw9FX_Layout<STATIC_SPLITC9!t9pC3B4ISnS4sarg!#3L15Logic2or!#3Fu4Spec6Prelim7zlength!w%<6of_natC!tm2Peano2l!s>3!#6Z,!s~&!#6:;app!xF=sub!v/83and00!yB>t!sz=pow!}wx5Frame3stk!y6u3ISn9ISN_DEPTH!{Q~out;GLOBALS_TOP!zL9eq!wB>6modulo!tr~out9ssp!#;9t!#72/7mem_inv!u?w>F_printf_iface4frm0!yKu6ISnFmt9dst_apar!#9Lw5R_m2s>kHighShadowEnd!#8s~ictx!t-~7rod_chk!z~y_fpA_kit:!t4&_fp!t7~kit8frx!|7$!t5w:I_v!{-%w7pf!#EXxB1A7I_vsnw28vsn!t3|!xm&9SHADOW_LO!t3~!t3'HI!#4lw4Exec3evt!#9~x:isn_c_post!u5x6MState2MS!#==~mkRC!#SV?7Z_to_b!#8Nt!#QP,3fcvK!#QLB2!x5o6Common8PropExec7seg_rom!#FQy;sarg_str_ok!#;#{6!t-&!#6GvI_memcpyw6i!#4%{!t3%setw9!t3%_ms!#7Uystrnlen!t7+sn!#>R|9m2s_!vS|8I_pchead4p!#>Oq!#YR2o!u;%!#Vu~cell01!t0~!t0%4K!#Mb;!#U-xI_pcrr6p!xt~_pcbits3zb8!#7Pt1A6!#FR$2z8C!vZ8notC4!#Lx%5Lists4List2In!#MQ75False00!ss87f_equal!#:6@;bv_unsigned!sm86eq_ind!tN84True!#gM-!sB41!sz89!u-$_i!#IQx5I_pck7cstr!#^:{_achk;chkr_chk!#8}y5I_qck6!t/zA1P9P!#PE$sn>!#ZO%_nonneg!w|88!xx%_rK!#Tu:!x\-!z|%7ListDef3map!{?7:!tD&!sE/9micromega;ZifyClasses7rew_iff!sMB5mkrel!#VL24Znat5Nat2Z6inj_!#Zn4!sH-9is!u|'!#W;:>pow_po!sND:pow!vp+!u-49SatDivModCZ_mod!sP&!s,&I!sW5:ZM!uj,!t8$!xv$00K!sR56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula04!sh6=Ring!t{+7!sQ'0C!su;5eK!#3k4!#jH,uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vV8!sI22!t?D3Op201K!uNA1!v5<8B!u#&C!x|@CZ!sT$Checker_sou!vj?bool!#7[3!sF31!t@A=!t@0C!yZ<4f!#83v!#4i/;!#4i&app!#QYx;isn!#_G%c!#yPt4Spec;!uE%Model4parg!#tGp!t8@!z]-!#7\06Forall!{M8!#3&+!|YF1!|6I3!zr<:comparison!zx>!sL/2!uKC1!#Ue}5munch!}8=prod!}8?!sF$!#Gjw!#gQ16arg!#SR{SSS9sarg_arg1!#9?E8!y_E4!v2~!v2'7args!v3~S9model_sss!#H?;sym!u`~!u`';fpcall_stmt!vw~!vw+SINK!#Uzy!t928TOPO!t:~!t:0OUTFP_s!#Na,!#3x80C!#7x~!#7x$8fp_ca!#R}y;F_v!#;P&9vsn_fp_ok!~8F5!#8NH5!~_E7K!#?}?!#G=/!#B|D5Psatz06!sOK2!#7Y;3nat!sEC1!u2N1!#LVA;!#L}%_rev!#Nk8!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#N\D!#C'w!#f8%>pcom_ok_sn_sss!t6|@vf_silent!t8&!#Ro8or!#Ip3!s@,2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition dir_s : dir := {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 115; d_ty := T_PTR |}.

(** one "%s" step of printf's pieces loop (the directive followed by at least one more code: the next directive or
    the NUL; parse_dir looks at the code after the conversion) *)
Lemma loop_s : forall fuel c rest s args cnt, 0 <= cnt -> zlength s < INT_MAX - cnt ->
  printf_pieces_loop (S fuel) (37 :: 115 :: c :: rest) (PA_s s :: args) cnt =
  match printf_pieces_loop fuel (c :: rest) args (cnt + zlength s) with
  | Some (ps, r) => Some ([] :: [[]; s] ++ ps, r)
  | None => None
  end.
Proof.
  intros fuel c rest s args cnt Hc Hs.
  change (printf_pieces_loop (S fuel) (37 :: 115 :: c :: rest) (PA_s s :: args) cnt) with
    (let? (ps1, cnt') := conv_pieces cnt dir_s (PA_s s) in
     let? (ps, r) := printf_pieces_loop fuel (c :: rest) args cnt' in Some ([] :: ps1 ++ ps, r)).
  unfold dir_s. rewrite (conv_pieces_s_at cnt s Hc Hs). reflexivity.
Qed.

Lemma pieces_sss : forall s1 s2 s3, zlength s1 + zlength s2 + zlength s3 <= 80 ->
  printf_pieces [37; 115; 37; 115; 37; 115; 0] [PA_s s1; PA_s s2; PA_s s3]
  = Some ([[]; []; s1; []; []; s2; []; []; s3], zlength s1 + zlength s2 + zlength s3).
Proof.
  intros s1 s2 s3 H. pose proof (zlength_nonneg s1). pose proof (zlength_nonneg s2). pose proof (zlength_nonneg s3).
  unfold printf_pieces. cbn [Datatypes.length].
  rewrite (loop_s 6 _ _ s1 _ 0) by (unfold INT_MAX; lia).
  rewrite (loop_s 5 _ _ s2 _ (0 + zlength s1)) by (unfold INT_MAX; lia).
  rewrite (loop_s 4 _ _ s3 _ (0 + zlength s1 + zlength s2)) by (unfold INT_MAX; lia).
  cbn. repeat f_equal. all: lia.
Qed.

Lemma model_sss : forall s1 s2 s3, zlength s1 + zlength s2 + zlength s3 <= 80 ->
  printf_model OUT_sn OUTFP_sn [37; 115; 37; 115; 37; 115; 0] [PA_s s1; PA_s s2; PA_s s3] []
  = ITree.Ret (Ok (zlength s1 + zlength s2 + zlength s3, s1 ++ s2 ++ s3)).
Proof.
  intros s1 s2 s3 H.
  rewrite (printf_model_sn _ _ [[]; []; s1; []; []; s2; []; []; s3] (zlength s1 + zlength s2 + zlength s3)).
  - cbn [concat app]. rewrite !app_nil_r. reflexivity.
  - exact (pieces_sss s1 s2 s3 H).
  - cbn [concat app]. rewrite !app_nil_r. rewrite !zlength_app.
    unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.F_printf_iface.SN_CAP,
      OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P.F_printf_iface.SN_CAP. lia.
Qed.

(** one string slot, after the interceptor's writes *)
Lemma sarg_arg1 : forall m m' lo usp D dn S s slack,
  sarg m lo usp S s slack -> munch [(lo, usp); (D, D + Z.of_nat dn)] m m' ->
  (S + zlength s + 1 + zlength slack <= D \/ D + Z.of_nat dn <= S) -> (D + Z.of_nat dn <= SHADOW_LO \/ SHADOW_HI <= D) ->
  kHighShadowEnd + 8 <= lo -> lo + 232 <= usp ->
  arg_ok lo lo 0 m' lo usp lo (Z_to_bv 64 S) (PA_s s).
Proof.
  intros m m' lo usp D dn S s slack SA MU SD DSH HS LU.
  pose proof (sarg_arg_ok m m' lo usp D dn S s slack (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                SA MU SD DSH HS LU) as H.
  cbn [args_ok] in H. exact (proj1 H).
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

(* a side condition over the layout's constants and literal lengths *)
Local Ltac knum := unfold ISN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, kHighShadowEnd, SHADOW_LO, SHADOW_HI in *;
  unfold zlength in *; cbn [length] in *; lia.

(** gz_error's snprintf(D, n, "%s%s%s", S1, S2, S3): the interceptor's whole call, the text kept *)
Theorem isnp_sss : forall (ra gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (usp D n A : Z) (dn : nat) (junkd : list byte) (lo : Z) (canary : word)
    (S1 S2 S3 : Z) (x1 x2 x3 : list Z) (sl1 sl2 sl3 : list byte),
  rw_cells bsegs m D [CB dn junkd] ->
  bytes_at bsegs m A (zb [37; 115; 37; 115; 37; 115; 0]) -> chkr m A 7 -> 65536 <= A -> A + 7 <= STATIC_SPLIT ->
  sarg m lo usp S1 x1 sl1 -> (S1 + zlength x1 + 1 + zlength sl1 <= D \/ D + Z.of_nat dn <= S1) ->
  sarg m lo usp S2 x2 sl2 -> (S2 + zlength x2 + 1 + zlength sl2 <= D \/ D + Z.of_nat dn <= S2) ->
  sarg m lo usp S3 x3 sl3 -> (S3 + zlength x3 + 1 + zlength sl3 <= D \/ D + Z.of_nat dn <= S3) ->
  zlength x1 + zlength x2 + zlength x3 <= 80 -> (length (x1 ++ x2 ++ x3) < dn)%nat ->
  zlength x1 + zlength x2 + zlength x3 <= n - 1 -> 1 <= n < 2^31 ->
  stk bsegs m lo usp -> lo <= usp - ISN_DEPTH -> GLOBALS_TOP <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  ssp_cells m canary -> mem_inv bsegs m -> frm0 fc ->
  dst_apart lo usp D dn -> D + Z.of_nat dn < 2^47 -> kHighShadowEnd + 8 <= lo -> ictx m ->
  (forall p n, lo <= p -> p + n <= usp -> chkr m p n) -> rod_chk m -> chkr m D n ->
  rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
  evt bsegs (isn_c_post ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd
               (zlength x1 + zlength x2 + zlength x3) (x1 ++ x2 ++ x3) lo canary m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A)
             (Z_to_bv 64 S1) (Z_to_bv 64 S2) (Z_to_bv 64 S3) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x473c8) fc None m (seg_rom bsegs)).
Proof using RIP.
  ltac2:(KReplay.run1z (kr_t_ISnSSS ()) [] "#%pzp%1p%2p%3p%4p%5p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19Q!s%gg002;Q!t\$2gS1:!tS$!tK&;O1Q19O2g003L!sR%50Q10Q11Q!tc%<O1S1=O1pB1!uS$>g005RS1?Q!s%'g0060S1@g006OS1AQ1=O1S1B!sD$9!sM+Q1AQ1?O1!s-5B!s%%g006og008RS1CfAf?g00:5S1Dg00:US1Eg00<7f<f;!t~$=YS1FQ1EO1O3O4g00>9S1GQ1CfBf>g00?[S1HQ1D!tp%A9S1IQ!us&:Q14O1!s$%S1J!sK%Q!sF&:!wn'!s2%!vG&KO1S1L!s[,M!s['!sd+!s8<g00AWS1NQ1F!ug$O3S1OO3S1PO3S1QO3S1RO3S1SO3S1TO3S1UO1!uH$B5S1VfCf!tj%!tQ$WO3g00CUS1X!s;$2!s%@7!t{%Y!u-'O1S1Z!s1,[f@O2Q1Xg00D1S1\fAQ1W!v{$DNS1]!s0$F9S1^fFf?fEf=f:f7O6g00GUS1_Q1XQ1\!s%%!w9$GoS1`Q1?f;O2O2!tn$3O1O2Q1`Q1=f8O2O2fE!tA$Q1\fEg00ITS1afBO1O2f>!s\%^fHfAfGf>f;f8O6Q!t72?!st$?f<!t289!t2$G!t2+GQ1afD!t,$?!t,'JfCfIf?f<f9!t,5@!t,&=!t,8:!t,$I!t,+IQ1afF!t,$@!sW%!sq+!sl$@O2S1b!s3&!tO&!s2$>!t,+!wv/;!wo/c!wF$J4S1dg00JLS1e!yd%JlS1fQ1?fAQ!s-%@f?O3O3O2fH!tQ5B!tB+A!tB%b!s~$KIS1gfK!uX,!s<%fS1hQ!yr&3O1fL!s=$LAS1ifLg00L]S1j!u-'!|&&k!|I-K!s9%lO1S1mO2S1n!t$&M:Q1CfPfIfOO4Q1XfJQ1gfPg00NYS1o!v[&g00P9S1pfK!s5$fRQ1jQ!t/0:!vD+S1qO1S1rO2S1s!t2$QcS1t!vB%R=S1ufS!s_$6O1S1vO2Q1N!|L$R]fUfM!sX$TEQ1CfV!s2$UffXO1g00WNS1wfQfWfVfSO4Q1iQ1\fWQ1afT!xz%s!w,'g00Y1!t3$5O1S1xO2S1yfS!sv$ZZf[O1!#5S&XfWf1!yN+2f1O2f^O2Q1Vf`f3f2O3!#6`$!s+%i201npB1120i211p!s1$1g00\:f]O1Q1Vf^f\f[!uF$]]S1zf_!u2$_FS1{f`!s2$`mfa!s/$bTfbO1f:Q1wf\fbfaf^O4Q1h!{b+fbQ1af_O1O2S1|f]!wC%cfb!w]%!sO+|Q1[!u:&p!sC'!s@&g00d9S1}!x5'e^S1~!sJ%!v+$gCS20Q1Cg00haS21p+01@fdf~f}fyfxfuftfsfrfqfpfofnfmflfgfcf`f_!{50Y!{5+X!|]-W!s2%!{t$Y!s-&XfWO3O3f^f]feOIg00jBS22g00kaS23!tO$g00m@S24Q18fdO2!t\$|f{fzfyfxQ!s>%cO2!s0&b!s0+a!s0+\!s0+[!s0+ZO2fwfv!uJ8kfjfifhOOfg!sT%!~c1!#9t1:!s875!{f&25!#35+!s$42S26g00mfS27ff!xu$oFS28Q19O1S29feg00ohS2:Q1CO1O7O3f0!y#,dQ1afaO1O2f_!x|%efd!x|2\feQ1afb!t<%;!y2/e!y2-2;Q!y,&Q1~!s@%!sm2fQ1afc!sm%<!sm/f!sm/<!sm/!s@%!yh$Q!yc%Dfhp+01Cp+01B!x5$yfx!wM4kfgfdfc!yi0]!y]+\!yi-[!yi-]!s-&!}$$O3!|Q$iOIQ22Q!y_%D!xh&hO2!tS,p+01A!{N%!yn$!sJ&g!y>+f!s0+e!s0+`!s0+_!s0+^O2!zR'!yn;OOfkQ26Q27fjO1Q29fiQ!xI:hQ1afe!#4w$!w1,h!~+/\fiQ1aff!sK%!w<,i!~'%11LS2=flfefk!}Y$]fUO7g012oS2>!s>'Q1Hf`O1O5Q2=fmfffl!sR&TO7Q2>!s9'!sM0nfgfm!sM&S!sM%!s9&!sM,1hg014OS2?foO1!s5%64S2@!s5,7\S2AfoO1g019ES2Bfo!#;%&1:iS2CfpO1fCQ2?fq!sZ'<KS2DQ1Cfr!#=,3!}?5!}`/!}l2!#;[$2EO1S2F!s2%GO1S2HO1S2I!}h=S2!#Dg$Eg01=nS2K!~}:!t[/:!tm7!s8$2E!s|'L!tA=!sG%MO2O1Q!#Gr'S2N!#8k$!v+8:!tC7!s+'2H!t8AO!uW%Q!uR0:!t%7!w/5:Q!u@EP!u@3Q!u@>!xI8!t=/G!t=CR!uE7!vH;2!s54!s%$2FO1S2S!t9A!zz$!uO0T!uO12M!tY@!s%G:!s%Cl!tX%S2U!tyB!s$5!u32VO4!u0,P!{[+?P!u2$<!#Ei,!s]0WO4!#92+2@fs!}p$Q2A!s0$2Bfs!~B%Q2Cft!#Qg&f0!t9&tQ2JQ!{A1uQ2OQ!y:1uQ2RQ!v|1uQ2MQ!u&-uQ2PQ!t[2!s?$v!su5v!su5v!su2v!su/!uP&w!uP+w!uP%w!uP,x!uP4x!tF5y!tF5y!tF2y!tF4!s=$z!s`5z!s`2z!s`,!t~&{!t~+{!t~%{!t~,|!t~4|!t15}!t12}!t12!s;$~!sK2~!sK'!tT%p+01@!tW'!s3'2B!s0&!t]&p+01A!t`3!s;$!t'1p+01B!t-5C!t-/C!t-+C!t-&!sN+D!sN/D!sN+DO1!tT+EO1f0!sU&F!sU/G!sU+G!#<m$!s?'H!s?+!s0$!sl$I!sl%!sF$J!sF+KO1g01A2S2X!s8&L!s8%M!s2&f0Q2X!u`,L!|&+!s9/!v-%fFf:O4O4i223M2SpB0122i233_H0!s3$3f1f0O2n20010!s#$12!s/&i241H!sK$4i252_!s2%5!sW=!sR'62RI!s2$6i273SHC!s3$7!s_'11!s_;82RM!s2$8!sRE92G1!s2$9!sRE:2G2!s2$:!sRC!uS=Q2CfoO1Q2XQ!#]>$pflQ1fQ1=g01BoS2Y!#\BL!s81!#\F'2ZO3S2[O3S2\O3S2]O3S2^O3O1S2_!sW$=g01DPS2`!s\$=O1O3!#^}$1Eng01FGS2aQ1=Q2`Q2_O3S2bO1S2cf]Q2bQ1_Q1t!sD$!#7N$JO2S2dQ2`O3S2eQ!s`,YQ2^!t_%fg01F^S2gf0Q2eg01G;S2hQ1=Q1?g01GXS2iQ1<O1S2jQ!sr$f0O6!t5$?Q!sA$Q2dO2!s1'`O2S2kO3g01HBS2l!v%'?Q1?p-!~0$gg01H^S2mQ2gi2;1zn0112;0003!wZ&!s'$i2<1e!wy$<S2ng01I:S2oQ1N!tN$!sl$IVQ2gf0O2S2ppB2!xw$=1E!s1$=!sa$=f0O1S2qQ2f!v;4MO2S2r!v;&s!v;1]!v;%t!t-$Q2sQ!v1'Q2jQ!s[$!u|5rO2Q2kO3Q!ul&MQ2nQ!u$/Q!tt'!to5uQ2tQ1_Q!wk3\!tV%v!tV&qQ2v!sM$!t}2[!sM%w!sM&uQ2w!st7Z!sM%x!st,x!st6!zl'!sR$y!sy,y!u9$gf0n!|H'!|`'0O1!|^-2!}/$1!sFC1!sFS1!sF{Q2ce!|p$J5!~Q$2_!z~$KWfqfmQ1Wf]!sD$M>!s6&!sD$N_S2zQ1?ffO2S2{Q1XQ1N!#QP%fO2O2S2|Q2{Q!s+,zQ1=!sT%}!sT-=!sT'~Q2}Q!s++!#kB%g01PLS30Q1@Q1eQ1?!{T$31!s6$!z;$1af0O1Q1a!sF&1O2O1O3!uP$0g01PjS32!sO%Q31!#:O$e!#3m$Q!#4N$!{=%4Q1<f0O!#6C$;S33f0O4O2g01Q`!sM&!s:&!{]'!tA&=Q1Hf0!#D<&`!tr&O3S34ei2>1x!sx$>!#md'34pB112>Q30!sl$!#U;&mO2S35!s3%!#T|%lfkO3S36O2S37O!u<%t!t/$!#Uu/nO2S38Q35O!#Uq&lO2S39O2S3:!v%&;!t=,39!sL&kO2S3;!s~-!sD$8f0O2Q!s_,g01R?S3<Q1d!w%%!tk&mQ36O3S3=O2S3>ftO2Q1i!w+$>O1S3!w`$tO1O2S3@g01RfS3A!w}$?!sp$aQ1ig01SKS3BQ3>Q3?Q!wn%3?O2ft!sd&!s:&!sq'O<f[O4Q!sw$SmS3CfuO1!yc'afu!xM$3C!tv0o!s-&nfm!#hR$S3D!s[-Q3DO1!xV$TRS3EQ1kQ1rO2S3F!uE$NQ1!vE$G!sW'r!u^&NQ1sO2!#dA-S3H!sK'!sY$IQ2mg01U:S3J!s}%f!zW%000i2?2Ha!w#$?S3KQ!sS$!sd'!s~/!sF$Lg01U^S3Mf}Q!#gN$XQ1Nf!#XE&N!s;$S3N!s4'up+01@!s<$!tq1Q!uW&!z&$OQ!uL,m!uL,n!uL3P!tl&!u<&m!u<,!u6'Q!u61n!u63R!wT$!s%%Fg01VOS3SO1Q1AQ3S!~C$W;S3T!#<`$WYS3UQ1?f2O2S3Vf1Q!s5%!x$$WO4S3Xg01X7S3Y!#3%&XUS3Zg01Y9S3[!s;'YdS3\g01ZCS3]Q3]g01ZcS3^g01[CS3_!t<%[nS3`!s1%\QS3a!tr$!t9$bQ!s?$Q!s:&!#md%2S3c!s9':!s9+dO3O3g01]4S3e!s^'!s+%bQ3cO3S3fQ3dO3S3gO4g01][S3hO7g01^;Q!u&&Q3^O2S3ig01^]f0f2Q32g01_OS3jg01_oS3!yn$lQ1tQ!s9$`Of0f2O2Q3kO3dg01a;!tg$Nf1O3O4S3mi2@4__ffpB212@i2A8__varma!#<x$Ai2B5__wit!s5$Bi2C4__x!#EL$Ci2D4__x!#5i$Di2E4__x!~t%E!x@-!#3@%f0Q1\f1!w}%nO2!#t]%0f!v@$o!s>%pO3!y'$C!s+$D!s+$Ef0!#4?%t!#4o'u!s0+vO2O3i2F7__arith!tw$Fi2G7__sat65!s7$Gi2H!s7&6!s7$Hi2I!s7&7!s7$Ii2J!s7&8!s7$Ji2K!s7&9!s7$Ki2L5cstr0!s5$Li2M4cstr!s4$Mi2N5ROOM!sC%NQ37g01aZS3q!#7P'O6!#7d%!#5j$rQ!sB%!#6#$!#9,'3r!#7c%35Q39O2Q3;O2!yT$cDp,3RIPp+01Up+01Tp+01Sp+01Rp+01Qp+01!sD$Op+01N!#eS%qO2S3s!s3&p!#ej'o!#fh$!#Mh$p+01Kp+01Jp+01Ip+01Hp+01Gp+01Fp+01Ep+01Dp!#gB;!#f^2Q1UQ1Dg01dfS3tg01fPS3ufnO1Q1DQ3tQ3ufm!s3/l!#X{$3t!#II%3S3vfsfrQ3:!#7H&!#9P&fl!sF%wfsfsQ1Nfsfhfgg01h:S3x!z6'!#xU$Nf0O2Q1if0Q1IQ1YO1S3yO2O2i2O1c!zk$OS3zQ1JQ1TQ2X!#4S&JO2S3{Q1iQ1JQ3yO2Q!#;%-3wO2S3|!zF%!#:t$|O1S3}!#9]'S3~Q!#:o3Q3BQ3|Q3}!#:j&}O2fu!sZ&!#:j+u!#:j%\O4S40Q3~Q3Cfv!#:h-v!t1$41!#:k2p!#:s&fn!#:k%42O1S43!#:n+!s7%4O2S45Q3FQ3HQ3KQ3LQ3Mf~!#8x$46!vY&~O2Q!#9,1A!#9,5S47Q3OQ3PQ3QQ3R!x5$!#7f0h[S48!#4t%!#7=$Q3Z!#5/+\Q3]!s%$^Q!#6w&i9S4!$0J$NO2S4:g01i\S4;Q!s<&JO2O4Q3hO7Q3iQ3m!#4p$!#4d$!#4[$Q3{f!}D%F!~b%!~W%!~L%!~A%!~6%!~,%!}}%!}t'2g01jCg01jiO2S4<O4S4=Q!ys%3zQ1MQ1S!yD-MO2S4>!xy$M!yD%!w~041Q43Q!w6246Q!vVAQ!vQOQ4:Q!v<,M!v<E4>!v<\!v,%?!v,-JQ1RQ!v?3QQ!sJ3P!sJ4O!sJ1!$3&'!vz-!xn$@!#?e%!vz~!vzE:!vrD@!vr`g01kOS4A!v+%O2O6!s$/Q3lQ1>g01l0!#6X$mQS4!$9[$?O2S4Cg01n1S4!#K|$?ftfzO4Q1DQ4CQ!s;+yQ1\fy!#3I,EO4Q1FQ4C!#6u$f{f0O3Q2Xg01nQS4FfufuQ1Nf1fuf{fu!#93%sO2S4GQ3ufpO1O9Q1hQ!sQ;rO2S4HQ3ufoO1O9S4I!sT93sQ!#8n$O9S4JQ2mO2S4KO2g020;S4Lf|!sQ&zfwfsfpfmfef0fdf@!#7@%42fw!#75$44Q1a!#hB$S4M!#7,842Q44!#6q%44O2fw!sZ&!#7,+!#i'$<f^O4S4NQ4MQ3Cfx!#7,-x!t1%O!#7,2r!s-&qfp!#7,&PO1S4Q!#7,,P!sb%R!#7&1!#6b+S4S!sU%!s9$!#704C!sL&T!#732U!{_1?!{b4!#GW$!tM$V!{g'g021^S4W!{l9!|'?!#FG$!#4#%I!#q?E!s%/2!sVRZ!#qbC!s$BS4XO2!t|'xO2O3S4YQ4;Q3b!~<&S4ZQ28Q3]O1Q4ZO8!~L;!#G'$S4[!sq$XQ1\Q4X!sz$S4\!#?\$XQ4\!w-%]!#L`,CS4^f0f~fZO2!#34Y!t$%uO2S4_eQ4_e!tO$yfuO2eS4`Q!zm04OQ4QQ!z$24SQ!y?6!yB6T!xR$Vf!#61'O4S4a!#66'!yHXbQ4;g022BS4b!s7$c!yV-!#w~0!#wT0S4cO2S4dO3!ws+e!ws+!zdF3b!t77:Q!$FX+O1S4fO2O3!y&$c!t5&!xtC!#Lq$!va'Xf0Q1gf1Q4cO2O2S4g!y6%f1Q4fO2f!#Au-!#LZ'f0p+01Ef~fcO3!y,]1\fu!t4%{O2S4heQ!s&&S4iO?Q2XQ4IQ4KQ!#6O1rfoflfcf0fbf@Q4`Q!sT+JQ2m!sT3qfnfkfaf0f`!sT/oO4O4O4g022e!#8,21DQ19Q4G!s/'!$K`$9Q3s!s/%p+01O!s1,!#>G$9!#J&&O3O3!#JI+p!#JV-o!s3/n!#Jc2O9ei2P3MU'!wi$Pi2Q2m!s2%Qg024P!$:4%]!u,$63!x-$!yA%wO2S4jQ3:f0O4!xI'!#aF$!$No$9Q1AQ1EO1Q1>Q1z!#bF${f1O1Q4AQ4B!s%'CQ1?O2!s',S4kg026O!#a%&f:f9Q1cg028>f:f7f6f5f4f3f9f8O8g029if8O1g02;Uf2O8S4lO2g02=AQ4kQ4lg02=b!#9v&UO2S4m!#N<$!v3&y!v@/x!s3/w!vM43O3e!#Z['000i2R2m!#m}$Ri2S5frest!s5$Si2T4lbfw!s4$Ti2U2j!#Ua$Ui2V2j!#U{$Vi2W3fl!#[Q$Wi2X3TOP!s3$Xi2Y1!|M%Yi2Z2Fp!s2$Zg02?NQ1UQ3vO2ef\!#bw%3:!|i/x!$&B,!#ei%!#DDX?!s%-!#5P8!s+%UQ1?f4O2S4nf2!#5`+f1Q3WO4!#5d`gQ4;Q!#5_%!#\$$4!#:A+!u]'S4o!#5K,p!#:@+p!#4JH!s+$Ei2[4__x4!s4$[!uu1XQ3pQ1gf3!vz/!#:w%3nf3O2Q1gf4!w@1!#4t2!#ZP$!s+$[!#5$$A!#kB+u!#iz$!s5'v!s51wO2O1fdO5!#5S^!s%$!sx'n!t/1mO2O1O2!s7,l!s7'gfw!w0/qO2e!v-$:Q4qO2S4reQ!s&$jf0O6!z#\!#KH2V!yMBg02A8!yfU4o!#@]/!#<yBg02A\S4sg02BCS4tQ!#CS+kO2S4uQ11!$5S$!z='O7S4v!z?,v!z?C!sr$!$S[/!#Z1+n!$,N&!sD-!wY$if1!sD&!y{/!yi&fc!#Ap\!t90!#JO$fw!t9&S4weQ!s&&fY!#3X^!xZ3!#AgC!#@V,4e!#?UO4gQ1Xf1Q1gf2!#?X%!#?D:Cf|faO3S4x!v\[XfsQ1gfy!#@i'yeQ4ye!s?-!$Wq$e!|4~!|41!{sB!#E,9!s%9!#K]-!$A:$!$@#D!s$$S4zO2!#Jd1{!x?,{!|1HXQ4z!#JV'zf1!{a3f|f`!#JP_z!#Tf$|eQ4|!#JP$pfs!wr~!wrR3bQ4;Q!#40%!#3}$qO1O3S4}!vs+~!vs,~!vsIf0!$]E&f1!#v:2!#3V%Cf_!vv^fy!s}$S50eQ!s&&S51!#?uaDQ3Sg02BfS52g02CRS53Q1?g02D;S54!s1&dS55Q!s%'g02ECS5!$pS$57O1S58O1S59O2Q!sc$Q!s^$Q58O2S5:!s4'5Q!sY$2S5;O3O3g02EbS5<O2!xM'O3!#AI8!s+%Wf3!#AE,3!#AQ0!sI$!s8&f3Q3VO4!#AcD!~EX:!}3$!#At$5O2S5=!#;E&!yF+!s}\!#3J%v!#e&+!#Q$G!tb&!~o'O8O8!t[aY!uZ-KO2S5>!uZg3bQ3e!#cb+S5?!su`5>!#FL+5=Q!#TY,!s}+5?O8!s$%!#F7LQ!|%,XQ1Nf2O2S5@Q3NQ5@!$$P/!#Xh$2O2!$/1%!$ik$Q1Xf4Q1gf5!#:W%!sD&4!sD$!sg/!s+2!#z%3!#<5%Q4Tf3fXf^faO7!#3AZ!#{`$ufyQ!$kd'S5AeQ!s&&S5BfTfSfR!#<:~!#<:T[!#;025C!xI,C!#;0I1[!#;0&1[!#;04!#yN$n!#;3^1[fvO2S5DeQ!s&&S5Eg02F!#Xt&vQ1a!#6:'Q59!#=_%5FO1S5GO2S5H!#>vJ!$]l?5!$v'+vQ1WO2S5JQ5IO2S5KQ3A!{<-?f!#S,$>!s4%!#82$G9Q1X!$Gz$O1i2\1y!sJ$\!sP&5HQ5Jg02GW!|0-!s%+\!s{0!s19\!sS&32!t?%H=!tJ+H`!$'9$0O2O4O2i2]1m!s]$]!s+$0fvfv!s^%fvO2Q5GQ1Wg02ID!#k6&!s%%a!s%$!tL9@!#k5+0O1!#Tz%>Q5FQ1W!sA'WO2O<OBQ5IQ5I!s;&5IO2O<!#@G~!#@GN!#b:1WO2O3S5L!#93+!t}$!|='M!|=,M!|=K\f0!s~$Q!ye-1!s8,!|M7m!|M[S5NO4!|4/4mO1!t7&e!s>,!$?/$UO2O2S5O!sD,5OQ1]O2efCf?!#MY~!#MY3!wjAfQ4sQ!#Dx+5P!wL,P!#f]PiQ3o!#E&%iQ3n!#E'3!#N0&Q1af~O1p+01BfY!#fS\iQ1\fx!$,0+5Q!#EG%ReQ!s&'!w-W4[Q4^f0f|fX!#Ju_\f!t\$SeQ5S!#nG&sO2eS5TfNfMfffLfKf>fJfIfHfGg02Ii!$48$fsfvfyp!$3M'fz!$r1$Q1H!#fI$H!$2B$HflO1f9!#GzeQ5!#G3':!s/';!#G1&6!}n%UO3Q!#G#@V!#F[6W!#F[F!#ChFc!#C]gc!#Bf,>!#Bf7!s}:!#4N,!#Cp@L!#p11!#CXZ4]Q1Xf2!#bZ$!#B}&XQ1\f2!#5J33!s8$f4O2!#C5O!#5h$XfafmO6!{Q]5J!{Q%VeQ!s&&S5Wf8f:f=f<f;!#[w~!#[w>!#S\F!#vfB1:Q!%&,2S5XO2!#a++!#]&[!sm$!#5x5Q!#\ue!t&%S5YeQ!s&&S5ZQ5TQ51Q5BOHg02KQ!#3s-fxfu!#3wL5EQ5NQ5Ke!s&$!xp$!#:{$Q!xf'!#n]&8!up$!%;Q+fr!#F_$!#g|&fy!#Zw%EfrO2S5[!#@z%;Q!%<-1qQ38!s_/S5!$T6$=fk!ua%]fx!sq%5QfqO2!tC1!$FT%!%8]%!sj,^!tN$5[O2fb!sU&5^!s~&lO2!tn%g02M;S5!sv-s!sv&p!sv1fzO2S5`!}J&z!$0<+5a!|/%b!$#h^!#7T7!#7H$7O2Q!#7FE!#7A/2Q4n!#q`h!#Vd-2EO2S5!#7Qh!$O6-fQ4oO3S5dQ5c!$#k%d!#VuO5d!s[0!#7;P!s+$[S5e!wR1XQ1N!#r_$!zg'3n!x|-4O2!sD0f!s5&!sG/!#7O@!s+$[S5f!$Nj%=fv!$J}$D!z?&yO2f|f?f9!#7eZO3i2^2H5!uX$^f0O1Q5[g02MUS5gQ5`Q!zrd!#y52X!#F-c!x5-S5h!#F-+h!xAOS5i!x80!$S1$!s0$nf3O!#wj;S5jf0f|Q1ap!$y&%+01Df9O4!wG[!wA,!$h\8Q!$cx-nO1O2O1f1!s0$6f<!#6g&5Q!#6g1q!#6g;qO2S5k!#6g:p!$cX%!#5{+l!z:&j!#6g$m!#6g,p!#6g'5\!#6I$kO2f`!s7$]!s7%!sD%^!#5r$n!s3$a!#8:$o!ypX5eQ!{v-u!{v1xO2f{f>!{v_!{p/kQ5gQ5nQ!ty[iQ!yD${!yD~!yD@m!yD+m!yD$!$h]&39!yD3p!yD<pO2S5p!yD;o!$YC$!s_+!w]&iO2O2!y>-o!y>,l!y,%pO2f^!s7$m!y>/\!y>%q!y>&!zi$r!y>ft!y>1wO2fzf=!y>kp!y>$qQ!ty[!y>&z!y>~!y>@l!y>+l!y>$QQ!#D\&OOp$1Di2_3LZ!#TX$_i2`2LZ!s2$`i2a2H!tr%ai2b2H!sJ%bi2c2H!#SC$ci2d2H1!s2$di2e2H!$O2$e!s+$4i2f4CKA'!s4$fi2g2CS!s2$gi2h3PCX!s3$hi2i4SOK!t,%ii2j4SOK!t/%ji2k4SOK!t1%ki2l3DA!uv%li2m3DA!zz%m!%&a11!%'U4n3DA!$6_$n!sS+1!sS5!u-%o3VSN!sS$oi2p3PF!#9V$pi2q3FRX!s3$qi2r4RODF!s4$ri2s3CH!#9x$si2t3RO!s3%ti2u4STK!si%ui2v2I!s2%vi2w2H!%0-$wi2x3DH!%/%$xi2y2DA!s2$yi2z3F!%-a%zi2{2M!sK%{i2|3SS!$8i$|i2}3S16!s3$}i2~3SP!%0I$~i303GLOpB0130i312!s2&1i322ST!s2$2i333Hn!v>$33i342Hn!s2$4i354ROO!tM$35i362SL!s2$6i373SD!wS$37i383S!w`%38i393SD!w`$39i3:3S!wm%3:i3;3SD!t5%;i3<3S!wZ%3<i3=2A!v%$3=i3>3A64!s3$>i3?3CK!v&$3?i3@2BY!s2$@i3A3D!u6&Ai3B3sl!tN%Bi3C3sl!tA%Ci3D3sl!t4%Di3E2!$k6$3Ei3F2!$kP$3Fi3G2!$kj$3Gi3H2S!sJ%Hi3I2S!sJ%Ii3J2S!sJ%Ji3K6canary!s6$Ki3L2lo!s2$Li3M5junkd!s5$Mi3N2d!vk%Ni3O1!u@%!wI$20i3P1!y<$3Pi3Q3usp!s3$Q!sD$]i3R2fc!s8$Ri3S1!z$$3Si3T2t!xX$3Ti3U2t5!s2$Ui3V2t!vT%Vi3W2t!u;%Wi3X3s1!u0%Xi3Y3s1!{|$3Yi3Z2s9!s2$Zi3[2s8!s2$[i3\2s7!s2$\i3]2s!t<%]i3^2s!t<%^i3_2s!t<%_i3`2s!t<%`i3a2s!vQ%ai3b2a!sn%bi3c2a!sn%ci3d2s!t_%di3e2s!t^%ei3f2t!sb%fi3g2t!sJ%gi3h2t!sJ%hi3i2t!vE%ii3j2g!s2%ji3k2ra!s2$ko").
Qed.
End WithRIP.
