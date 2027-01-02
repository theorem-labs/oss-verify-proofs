(* SPDX-License-Identifier: MIT *)
(* gz_error's snprintf(q, n, "%s%s%s", s1, s2, s3) through the ASan interceptor, text kept, in
   GzFPA's world: printf's model of "%s%s%s" (the text is the three strings), the three strings as printf_core's
   arguments, and isnp_sss, ISn.isnprintf_c at that format from the strings' facts at the entry memory. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import SysStep ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.P Require Import Printf_sn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import FX_lib F_memset F_memcpy F_fwritex F_pop_arg F_printf_iface F_printf_core.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import F_printf_snsink F_sn_write F_towrite F_vfprintf F_vsnprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import F_pkit R_m2s I_consts I_qck F_achk F_fpA_kit FX_Layout Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import I_pck I_pcbits I_pchead I_pcfmt I_vprintfw I_vfsnw I_vsnw2 I_snpw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzC3A Require Import IWalk IVsn PcomOk ISnWalk ISn ISnFmt ISnS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ISnSSS () := KReplay.lz_vm "#$=DI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only5GzFPA3Lib5Fcsr05fcsr000I!tQ+4Init9Datatypes6option!sH/!vW4Z!sf>3nat!sE>4list00C!uSh4GzFP3Lib4Step8rw_cellsC!vXr6ImageA5asegsK!uPA2I!uPq5Cells4cell00K!t&}5!uNB1!wxr3Mem8bytes_at!wwo1A6FX_lib2zb!~Z>Z!~5?1Z!ufk!tb,_achk4chkrC56Stdlib6ZArith6BinInt1Z2le!sB<3add!taq9FX_Layout<STATIC_SPLITC9!t3jC3A4ISnS4sarg!~n25Logic2or!~hp4Spec6Prelim7zlength!vo<6of_natC!tg2Peano2l!s>3!#5v,!s~&!#5V;app!x4=sub!v%83and00!y0>t!sz=pow!}Sr5Frame3stk!x|o3ISn9ISN_DEPTH!{3{;GLOBALS_TOP!z49eq!w0>6modulo!tl{9ssp!#:Cn!#6N/7mem_inv!u3q>F_printf_iface4frm0!y,o6ISnFmt9dst_apar!#8\q5R_m2s>kHighShadowEnd!#8'xictx!t$x7rod_chk!zTs_fpA_kit:!t-&_fp!t1{8frx!{_$!t/q:I_v!z\%w7pf!#D+s1A7I_vsnw28vsn!t,v!xO&9SHADOW_LO!t,~W_HI!#3|q4Exec3evt!#8vr:isn_c_post!u%r6MState2MS!#;{xmkRC!#QL?7Z_to_b!#7Lo!#OF+3fcvK!#OBB2!wui6Common8PropExec7seg_rom!#Dqs;sarg_str_ok!#9qu6!t$&!#5QpI_memcpyw6i!#3?u!t,%setw9!t,%_ms!#6Ysstrnlen!t1+sn!#=2v9m2s!#Tgt1A8I_pchead4p!#=/k!#Vp2o!u/%!#TG}1!t&~4K!#KR;!#R^rI_pcrr6p!xV{bits3zb8!u,r!#D`$2z8C!vH8notC4!#Jh%5Lists4List2In!#KA75False00!ss87f_equal!#94@;bv_unsigned!sm86eq_ind!tN84True!#dA-!sB41!sz89!u-$_i!#G_r5I_pck7cstr!#[Lu_achk;chkr_chk!#8/s5I_qck6!t%vP9P!#N/$sn>!#Wm%_nonneg!wd88!x`%_rK!#RM:!xD-!zd%7ListDef3map!{#7:!tD&!sE/9micromega;ZifyClasses7rew_iff!sMB5mkrel!#S|24Znat5Nat2Z6inj_!#X44!sH-9is!u|'!#Tk:>pow_po!sND:pow!vp+!u-49SatDivModCZ_mod!sP&!s,&I!sW5:ZM!uj,!t8$!xp$00K!sR56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula04!sh6=Ring!t{+7!sQ'0C!su;5eK!#3S4!#gB,uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vV8!sI22!t?D3Op201K!uNA1!v5<8B!u#&C!x|@CZ!sT$Checker_sou!vj?bool!#7C3!sF31!t@A=!t@0C!yZ<4f!#7sr!#4c,;!#4c&app!#P#r;isn!#\}%c!#uxn4Spec;!u9%Model4parg!#q%j!t2@!zE-!#7D06Forall!{58!~j,!|AF1!{vI3!zZ<:comparison!z`>!sL/2!uKC1!#T,w5munch!|r=prod!|r?!sF$!#Fzq!#do16arg!#Q~uSSS9sarg_arg1!#8mE8!yME4!u~~ce7args!v#zmodel_sss!#GI;sym!uT~ce;fpcall_stmt!ve~ce7SINK!#THs!t328TOPO!t4~!t4&OUTFP_s!#MS,!#3B80C!#7<~8fp_ca!#Q]s;F_v!#:Z&9vsn_fp_ok!}`F5!#7dH5!~/E7K!#>{?!#F;/!#AzD5Psatz06!sOK2!#6u;3nat!sEC1!u2N1!#KTA;!#K{%_rev!#Mi8!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#MZD!#B/q!#d-%>pcom_ok_sn_sss!t0v@vf_silent!t2&!#Qa8or!#Hb3!s@,2".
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
    unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A.F_printf_iface.SN_CAP,
      OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.P.F_printf_iface.SN_CAP. lia.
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
  rw_cells asegs m D [CB dn junkd] ->
  bytes_at asegs m A (zb [37; 115; 37; 115; 37; 115; 0]) -> chkr m A 7 -> 65536 <= A -> A + 7 <= STATIC_SPLIT ->
  sarg m lo usp S1 x1 sl1 -> (S1 + zlength x1 + 1 + zlength sl1 <= D \/ D + Z.of_nat dn <= S1) ->
  sarg m lo usp S2 x2 sl2 -> (S2 + zlength x2 + 1 + zlength sl2 <= D \/ D + Z.of_nat dn <= S2) ->
  sarg m lo usp S3 x3 sl3 -> (S3 + zlength x3 + 1 + zlength sl3 <= D \/ D + Z.of_nat dn <= S3) ->
  zlength x1 + zlength x2 + zlength x3 <= 80 -> (length (x1 ++ x2 ++ x3) < dn)%nat ->
  zlength x1 + zlength x2 + zlength x3 <= n - 1 -> 1 <= n < 2^31 ->
  stk asegs m lo usp -> lo <= usp - ISN_DEPTH -> GLOBALS_TOP <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
  dst_apart lo usp D dn -> D + Z.of_nat dn < 2^47 -> kHighShadowEnd + 8 <= lo -> ictx m ->
  (forall p n, lo <= p -> p + n <= usp -> chkr m p n) -> rod_chk m -> chkr m D n ->
  rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
  evt asegs (isn_c_post ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd
               (zlength x1 + zlength x2 + zlength x3) (x1 ++ x2 ++ x3) lo canary m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A)
             (Z_to_bv 64 S1) (Z_to_bv 64 S2) (Z_to_bv 64 S3) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x471c4) fc None m (seg_rom asegs)).
Proof using RIP.
  ltac2:(KReplay.run1z (kr_t_ISnSSS ()) [] "#%pmp%1p%2p%3p%4p%5p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19Q!s%gg002;Q!t\$2gS1:!tS$!tK&;O1Q19O2g003L!sR%4jQ10Q11Q!tc%<O1S1=O1pB1!uS$>g005LS1?Q!s%'g005jS1@g006IS1AQ1=O1S1B!sD$9!sM+Q1AQ1?O1!s-5B!s%%g006ig008FS1CfAf?g009cS1Dg00:CS1Eg00;_f<f;!t~$=;S1FQ1EO1O3O4g00=[S1GQ1CfBf>g00?7S1HQ1D!tp%@OS1IQ!us&:Q14O1!s$%S1J!sK%Q!sF&:!wn'!s2%!vG&KO1S1L!s[,M!s['!sd+!s8<g00@mS1NQ1F!ug$O3S1OO3S1PO3S1QO3S1RO3S1SO3S1TO3S1UO1!uH$AKS1VfCf!tj%!tQ$WO3g00BeS1X!s;$2!s%@7!t{%Y!u-'O1S1Z!s1,[f@O2Q1Xg00CAS1\fAQ1W!v{$C^S1]!s0$ECS1^fFf?fEf=f:f7O6g00FYS1_Q1XQ1\!s%%!w9$G3S1`Q1?f;O2O2!tn$3O1O2Q1`Q1=f8O2O2fE!tA$Q1\fEg00HRS1afBO1O2f>!s\%^fHfAfGf>f;f8O6Q!t72?!st$?f<!t289!t2$G!t2+GQ1afD!t,$?!t,'JfCfIf?f<f9!t,5@!t,&=!t,8:!t,$I!t,+IQ1afF!t,$@!sW%!sq+!sl$@O2S1b!s3&!tO&!s2$>!t,+!wv/;!wo/c!wF$I2S1dg00IJS1e!yd%IjS1fQ1?fAQ!s-%@f?O3O3O2fH!tQ5B!tB+A!tB%b!s~$JGS1gfK!uX,!s<%dS1hQ!yr&3O1fL!s=$K?S1ifLg00K[S1j!u-'!|&&k!|I-K!s9%lO1S1mO2S1n!t$&L8Q1CfPfIfOO4Q1XfJQ1gfPg00MQS1o!v[&g00NkS1pfK!s5$fRQ1jQ!t/0:!vD+S1qO1S1rO2S1s!t2$POS1t!vB%PiS1ufS!s_$6O1S1vO2Q1N!|L$QIfUfM!sX$RkQ1CfV!s2$TFfXO1g00UhS1wfQfWfVfSO4Q1iQ1\fWQ1afT!xz%s!w,'g00WE!t3$5O1S1xO2S1yfS!sv$Xhf[O1!#5S&XfWf1!yN+2f1O2f^O2Q1Vf`f3f2O3!#6`$!s+%i201npB1120i211p!s1$1g00ZBf]O1Q1Vf^f\f[!uF$[_S1zf_!u2$]BS1{f`!s2$^cfa!s/$`DfbO1f:Q1wf\fbfaf^O4Q1h!{b+fbQ1af_O1O2S1|f]!wC%cfb!w]%!sO+|Q1[!u:&p!sC'!s@&g00acS1}!x5'cBS1~!sJ%!v+$daS20Q1Cg00f9S21p+01@fdf~f}fyfxfuftfsfrfqfpfofnfmflfgfcf`f_!{50Y!{5+X!|]-W!s2%!{t$Y!s-&XfWO3O3f^f]feOIg00gTS22g00hmS23!tO$g00jFS24Q18fdO2!t\$|f{fzfyfxQ!s>%cO2!s0&b!s0+a!s0+\!s0+[!s0+ZO2fwfv!uJ8kfjfifhOOfg!sT%!~c-:!~i-:!#:'0!s8/5!{f&25!#35+!s$42S26g00jlS27ff!xu$lFS28Q19O1S29feg00lhS2:Q1CO1O7O3f0!y#,dQ1afaO1O2f_!x|%efd!x|2\feQ1afb!t<%;!y2/e!y2-2;Q!y,&Q1~!s@%!sm2fQ1afc!sm%<!sm/f!sm/<!sm/!s@%!yh$Q!yc%Dfhp+01Cp+01B!x5$yfx!wM4kfgfdfc!yi0]!y]+\!yi-[!yi-]!s-&!}$$O3!|Q$iOIQ22Q!y_%D!xh&hO2!tS,p+01A!{N%!yn$!sJ&g!y>+f!s0+e!s0+`!s0+_!s0+^O2!zR'!yn;OOfkQ26Q27fjO1Q29fiQ!xI:hQ1afe!#4w$!w1,h!~+/\fiQ1aff!sK%!w<,i!~'&nFS2=flfefk!}Y$]fUO7g00ocS2>!s>'Q1Hf`O1O5Q2=fmfffl!sR&TO7Q2>!s9'!sM0nfgfm!sM&S!sM%!s9&!sM,1hg011=S2?foO1!s5%2\S2@!s5,4>S2AfoO1g015aS2Bfo!#;%&17?S2CfpO1fCQ2?fq!sZ'8[S2DQ1Cfr!#=,3:!s+4!}K2!s5/!#;[$2EO1S2F!s2%GO1S2HO1S2I!}h=S2!#Dg$Eg01:8S2K!~}4!~b/:!tm7!s%'!tF%!s$AS2LO2O1Q!#Gj'S2M!#8c$!u|8!tD/!#GH0!uJAN!uJ%Q!uE0!#H11!vz;!tK-2E!t3=!s$,S2O!uJ3P!uJ>!uS5!vb/H!t8AQ!uO7!s{2!vV2!t;/q!t+?!zj$!u=0R!u=12L!tLC!s%D:!s%Cl!u`'S!tyB!s$5!u32TO4!u0,O!{K+;T!u2$<!#EY,!s]0UO4!#8z+2@fs!}`$Q2A!s0$2Bfs!~2%Q2Cft!#QW&f0!t9&tQ2JQ!{91uQ2NQ!y$1uQ2QQ!v|1uQ2LQ!u&-uQ2OQ!t[2!s?$v!su5v!su5v!su2v!su/!uP&w!uP+w!uP%w!uP,x!uP4x!tF5y!tF5y!tF2y!tF4!s=$z!s`5z!s`2z!s`,!t~&{!t~+{!t~%{!t~,|!t~4|!t15}!t12}!t12!s;$~!sK2~!sK'!tT%p+01@!tW'!s3'2B!s0&!t]&p+01A!t`3!s;$!t'1p+01B!t-5C!t-/C!t-+C!t-&!sN+D!sN/D!sN+DO1!tT+EO1f0!sU&F!sU/G!sU+G!#<]$!s?'H!s?+!s0$!sl$I!sl%!sF$J!sF+KO1g01=0S2V!s8&L!s8%K!s2&f0Q2V!u`,L!|&+!s9/!v-%fFf:O4O4i223M2SpB0122i233_H0!s3$3f1f0O2n20010!s#$12!s/&i241H!sK$4i252_!s2%5!sW=!sR'62RI!s2$6i273SHC!s3$7!s_'11!s_;82RM!s2$8!sRE92G1!s2$9!sRE:2G2!s2$:!sRC!uS=Q2CfoO1Q2VQ!#]-$pflQ1fQ1=g01>gS2W!#\2L!s81!#\6'2XO3S2YO3S2ZO3S2[O3S2\O3O1S2]!sW$=g01@BS2^!s\$=O1O3!#^m$1AZg01B3S2_Q1=Q2^Q2]O3S2`O1S2af]Q2`Q1_Q1t!sD$!#7N$JO2S2bQ2^O3S2cQ!s`,WQ2\!t_%dg01BJS2ef0Q2cg01BgS2fQ1=Q1?g01CDS2gQ1<O1S2hQ!sr$f0O6!t5$?Q!sA$Q2bO2!s1'^O2S2iO3g01CnS2j!v%'?Q1?p-!~0$eg01DJS2kQ2ei2;1zn0112;0003!wZ&!s'$i2<1e!wy$<S2lg01DfS2mQ1N!tN$!sl$EBQ2ef0O2S2npB2!xw$=1E!s1$=!sa$=f0O1S2oQ2d!v;4MO2S2p!v;&q!v;1[!v;%r!t-$Q2qQ!v1'Q2hQ!s[$!u|5pO2Q2iO3Q!ul&MQ2lQ!u$/Q!tt'!to5sQ2rQ1_Q!wk3Z!tV%t!tV&oQ2t!sM$!t}2Y!sM%u!sM&sQ2u!st7X!sM%v!st,v!st6!zl'!sR$w!sy,w!u9$ef0n!|H'!|`'0O1!|^-2!}/$1!sFC1!sFS1!sF{Q2ae!|p$Ea!~Q$2]!z~$G=fqfmQ1Wf]!sD$H^!s6&!sD$J9S2xQ1?ffO2S2yQ1XQ1N!#Q@%fO2O2S2zQ2yQ!s+,xQ1=!sT%{!sT-=!sT'|Q2{Q!s++!#k2%g01K`S2}Q1@Q1eQ1?!{T%~!s6$!z;$1af0O1Q1a!sF&1O2O1O3!uP$0g01L>S30!sO%Q2~!#:O$e!#3m$LX!s>$!{=%4Q1<f0O!#6C$;S31f0O4O2g01M4!sM&!s:&!{]'!tA&=Q1Hf0!#D<&`!tr&O3S32ei2>1x!sx$>!#mT'32pB112>Q2}!sl$!#U'&mO2S33!s3%!#Tl%lfkO3S34O2S35O2!s?$t!t/$!#Ue/nO2S36Q33O!#Ua&lO2S37O2S38!v%&;!t=,37!sL&kO2S39!s~-!sD$6f0O2Q!s_,g01MSS3:Q1d!w%%!tk&mQ34O3S3;O2S3<ftO2Q1iQ1aQ3<O1S3=Q1aftO1O2S3>g01N:S3?!w}$?!sp$aQ1ig01N_S3@Q3<Q3=Q!wn%3=O2ft!sd&!s:&!sq'O<f[O4Q!sw$OAS3AfuO1!yc'afu!xM$3A!tv0o!s-&nfm!#hB$S3B!s[-Q3BO1!xV$OfS3CQ1kQ1rO2S3D!uE$NQ1!vE$E!sW'r!u^&NQ1sO2!#d1-S3F!sK'!sY$GQ2kg01PNS3H!s}%f!zW%000i2?2Ha!w#$?S3IQ!sS$!sd'!s~/!sF$Jg01Q2S3Kf}Q!#g>$XQ1Nf!#X5&N!s;$S3L!s4'up+01@!s<$!tq1Q!uW&!z&$MQ!uL,m!uL,n!uL3N!tl&!u<&m!u<,!u6'O!u61n!u63P!wT$!s%%Fg01QcS3QO1Q1AQ3Q!~C$ROS3R!#<`$RmS3SQ1?f2O2S3Tf1Q!s5%!x$$UO4S3Vg01SKS3W!#3%&SiS3Xg01TMS3Y!s;'U8S3Zg01UWS3[Q3[g01V7S3\g01VWS3]!t<%WBS3^!s1&eS3_!tr$!t9$`Q!s?$Q!s:&!#mT%2S3a!s9':!s9+bO3O3g01XHS3c!s^'!s+%`Q3aO3S3dQ3bO3S3!#6h$XoS3fO7g01YOQ!u&&Q3\O2S3gg01Z1f0f2Q30g01ZcS3hg01[CS3iO2S3jQ1tQ!s9%cf0f2O2Q3iO3dg01\O!tg$Nf1O3O4S3ki2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x!#EL$Ci2D4__x!#5i$Di2E4__x!~t%E!x@-!#3@%f0Q1\f1!w}%lO2!#tM%0f!v@$m!s>%nO3!y'$C!s+$D!s+$Ef0!#4?%t!#4o'u!s0+vO2O3i2F7__arith!tw$Fi2G7__sat65!s7$Gi2H!s7&6!s7$Hi2I!s7&7!s7$Ii2J!s7&8!s7$Ji2K!s7&9!s7$Ki2L5cstr0!s5$Li2M4cstr!s4$Mi2N5ROOM!sC%NQ35g01\nS3o!#7P'O6!#7d%!#5j$pQ!sB%!#6#$!#9,'3p!#7c%33Q37O2Q39O2!yT$^Rp,3RIPp+01Up+01Tp+01Sp+01Rp+01Qp+01!sD$Op+01N!#eC%qO2S3q!s3&p!#eZ'o!#fX$Mp+01Lp+01Kp+01Jp+01Ip+01Hp+01Gp+01Fp+01Ep+01Dp!#g2;!#fN2Q1UQ1Dg01_nS3rg01aRS3sfnO1Q1DQ3rQ3sfm!s3/l!#X{$3r!#II%3S3tfsfrQ38!#7H&!#9P&fl!sF%ufsfsQ1Nfsfhfgg01c6S3v!z6'!#xE$Nf0O2Q1if0Q1IQ1YO1S3wO2O2i2O1c!zk$OS3xQ1JQ1TQ2V!#4S&JO2S3yQ1iQ1JQ3wO2Q!#;%-3uO2S3z!zF%!#:t$zO1S3{!#9]'S3|Q!#:o3Q3@Q3zQ3{!#:j&{O2fu!sZ&!#:j+u!#:j%\O4S3}Q3|Q3Afv!#:h-v!t1%~!#:k2p!#:s&fn!#:k%40O1S4!#:n,!s7%2O2S43Q3DQ3FQ3IQ3JQ3Kf~!#8x$44!vY&~O2Q!#9,1A!#9,5S45Q3MQ3NQ3OQ3P!x5$!#7f0cWS46!#4t%!#7=$Q3X!#5/+ZQ3[!s%$\Q!#6w&d5S47!#4\$O2S48g01dXS49Q!s<&JO2O4Q3fO7Q3gQ3k!#4p$!#4d$!#4[$Q3yf!}D%F!~b%!~W%!~L%!~A%!~6%!~,%!}}%!}t'0g01e?g01eeO2S4:O4S4;Q!ys%3xQ1MQ1S!yD-MO2S4<!xy$M!yD&!w~/3~Q41Q!w6244Q!vVAQ!vQOQ48Q!v<,M!v<E4<!v<\!v,%=!v,-JQ1RQ!v?3QQ!sJ3P!sJ4O!sJ1!$2r'!vz-!xn$>!#?e%!vz~!vzE8!vrD>!vr`g01fKS4?!v+%O2O6!s$/Q3jQ1>g01fl!#6X$hGS4!#3e$?O2S4Ag01hgS4!$9^$?ftfzO4Q1DQ4AQ!s;+yQ1\fy!#3I+4CO4Q1FQ4A!#6u$f{f0O3Q2Vg01iGS4DfufuQ1Nf1fuf{fu!#93%sO2S4EQ3sfpO1O9Q1hQ!sQ;rO2S4FQ3sfoO1O9S4G!sT93qQ!#8n$O9S4HQ2kO2S4IO2g01jkS4Jf|!sQ&zfwfsfpfmfef0fdf@!#7@%40fw!#75$42Q1a!#hB$S4K!#7,840Q42!#6q%42O2fw!sZ&!#7,+!#i'$<f^O4S4LQ4KQ3Afx!#7,-x!t1%M!#7,2r!s-&qfp!#7,&NO1S4O!#7,,N!sb%P!#7&1!#6b+S4Q!sU%!s9$!#704C!sL&R!#732S!{_1?!{b4!#GW$!tM$TQ!#GM+lHS4U!{l9!|'?!#FG$!#4#%I!#q?E!s%/2!sVRZ!#qbC!s$BS4VO2!t|'xO2O3S4WQ49Q3`!~<&S4XQ28Q3[O1Q4XO8!~L;!#G'$S4Y!sq$XQ1\Q4V!sz$S4Z!#?\$XQ4Z!w-%[!#L`,CS4\f0f~fZO2!#34Y!t$%uO2S4]eQ4]e!tO$yfuO2eS4^Q!zm04MQ4OQ!z$24QQ!y?6!yB6R!xR$Tf!#61'O4S4_!#66'!yHX`Q49g01llS4!#G7$a!yV-!#w~0!#wT0S4aO2S4bO3!ws+c!ws+!zdF3`!t77:Q!$FH+O1S4dO2O3!y&$a!t5&!xtC!#Lq$!va'Xf0Q1gf1Q4aO2O2S4!we%\f1Q4dO2f!#Au-!#LZ'f0p+01Ef~fcO3!y,]1\fu!t4%{O2S4feQ!s&&S4gO?Q2VQ4GQ4IQ!#6O1rfoflfcf0fbf@Q4^Q!sT+HQ2k!sT3qfnfkfaf0f`!sT/mO4O4O4g01mO!#8,21DQ19Q4E!s/'F!s/&3q!s/%p+01O!s1,!#>G$9!#J&&O3O3!#JI+p!#JV-o!s3/n!#Jc2O9ei2P3MU'!wi$Pi2Q2m!s2%Qg01o4!$9|%]O4g020Q!x-$!zR%!|l$hQ38f0O4!xI'!#aF$!$N_$9Q1AQ1EO1Q1>Q1z!#bF${f1O1Q4?Q4@!s%'AQ1?O2!s',S4ig020m!#a%&f:f9Q1cg022Vf:f7f6f5f4f3f9f8O8g024;f8O1g025af2O8S4jO2g027GQ4iQ4jg027h!#9v&UO2S4k!#N<$!v3&y!v@/x!s3/w!vM43O3e!#Z['000i2R2m!#m}$Ri2S5frest!s5$Si2T4lbfw!s4$Ti2U2j!#Ua$Ui2V2j!#U{$Vi2W3fl!#[Q$Wi2X3TOP!s3$Xi2Y1!|M%Yi2Z2Fp!s2$Zg029NQ1UQ3tO2ef\!#bw%38!|i/x!$&B,!#ei%!#DDX?!s%-!#5P8!s+%SQ1?f4O2S4lf2!#5`+f1Q3UO4!#5d`eQ49Q!#5_%!#\$$4!#:A+!u]'S4m!#5K,n!#:@+n!#4JH!s+$Ei2[4__x4!s4$[!uu1XQ3nQ1gf3!vz/!#:w%3lf3O2Q1gf4!w@1!#4t2!#ZP$!s+$[!#5$$A!#kB+u!#iz$!s5'v!s51wO2O1fdO5!#5S^!s%$!sx'n!t/1mO2O1O2!s7,l!s7'gfw!w0/oO2e!v-$8Q4oO2S4peQ!s&$hf0O6!z#\!#KH2T!yMBg02;2!yfU4m!#@]/!#<yBg02;VS4qg02<=S4rQ!#CS+kO2S4sQ11!$5S$!z='O7S4t!z?,t!z?C!sr$!$SK/!#Z1+n!$,N&!sD-!wY$if1!sD&!y{/!yi&fc!#Ap\!t90!#JO$fw!t9&S4ueQ!s&&fY!#3X^!xZ3!#AgC!#@V,4c!#?UO4eQ1Xf1Q1gf2!#?X%!#?D:Cf|faO3S4v!v\[XfsQ1gfy!#@i'weQ4we!s?-!$Wa$e!|4~!|41!{sB!#E,9!s%?!$@'&2GO1S4xO1!s$CS4yO2!#Jb1z!x=,z!|/HXQ4y!#JT'yf1!{_3f|f`!#JN_y!#Td${eQ4{!#Eg$pfs!wp~!wpR3`Q49Q!#4-%!#3{$qO1O3S4|!vs+}!vs,}!vsIf0!$]3&f1!#v82!#3T%Cf_!vv^fy!s}$S4~eQ!s&&S50!#?saDQ3Qg02<`S51g02=LS52Q1?g02>5S53!s1&^S54Q!s%'g02?=S55!zN$56O1S57O1S58O2Q!sc$Q!s^$Q57O2S59!s4'4Q!sY$2S5:O3O3g02?\S5;O2!xM'O3!#AG8!s+%Uf3!#AC,3!#AO0!sI$!s8&f3Q3TO4!#AaD!~CX8!}3$!#Ar$5O2S5<!#;C&!yF+!s}\!#3H%v!#e$+!#P~G!tb&!~o'O8O8!t[aW!uZ-KO2S5=!uZg3`Q3c!#c`+S5>!su`5=!#FJ+5<Q!#TW,!s}+5>O8!s$%!#F5LQ!|%,XQ1Nf2O2S5?Q3LQ5?!$$N/!#Xf$2O2!$//%!$iY$Q1Xf4Q1gf5!#:U%!sD&4!sD$!sg/!s+2!#z#3!#<3%Q4Rf3fXf^faO7!#3AZ!#{^$ufyQ!$kR'S5@eQ!s&&S5AfTfSfR!#<8~!#<8T[!#;025B!xI,B!#;0I1[!#;0&1[!#;04!#yL$n!#;3^1[fvO2S5CeQ!s&&S5Dg02@H!#JE$fvQ1a!#6:'Q58!#=_%5EO1S5FO2S5G!#>tK:Q!#>c@S5!$t4'fvQ1WO2S5IQ5HO2S5JQ3!{A/?f!#S0$>!s4%!#87$A!{#$1f0O2O1i2\1y!sJ$\!sP&5GQ5Ig02AQ!|5-!s%+\!s{0!s19\!sS&30!t?%B7!tJ+BZ!$'<$0O2O4O2i2]1m!s]$]!s+$0fvfv!s^%fvO2Q5FQ1Wg02C>!#k9&!s%%a!s%$!tL9@!#k8+0O1!#T}%>Q5EQ1W!sA'WO2O<OBQ5HQ5H!s;&5HO2O<!#@L~!#@LN!#b=1WO2O3S5K!#98+!t}$!|B'L!|B,L!|BK\f0!s~$Q!ye-1!s8,!|R7m!|R[S5MO4!|9/4kO1!t7&e!s>,!$?2$UO2O2S5N!sD,5NQ1]O2efCf?!#M\~!#M\3!wjAdQ4qQ!#D}+5O!wL,O!#f`PiQ3m!#E/%iQ3l!#E03!#N3&Q1af~O1p+01BfY!#fV\iQ1\fx!$,3+5P!#EL$5QeQ!s&'!w-W4YQ4\f0f|fX!#Jz_Zf!t\$ReQ5R!#nJ&sO2eS5SfNfMfffLfKf>fJfIfHfGg02Cc!$4;$fsfvfyp!$3P'fz!$q|$Q1H!#fL$H!$2E$HflO1f9!#H#eQ51!#G8&9!s/':!#G6&5!}n%TO3Q!#G+@T!#F`6U!#F`F!#CmFa!#Cbga!#Bk,=!#Bk7!s}:!#4N,!#Cu@K!#p41!#C]Z4[Q1Xf2!#b]$!#C&&XQ1\f2!#5J33!s8$f4O2!#C:O!#5h$XfafmO6!{Q]5I!{Q%UeQ!s&&S5Vf8f:f=f<f;!#[z~!#[z>!#SaF!#viB1:Q!%%x2S5WO2!#a/+!#],[!sm$!#5x5Q!#\xe!t&%S5XeQ!s&&S5YQ5SQ50Q5AOHg02EE!#3s-fxfu!#3wL5DQ5MQ5Je!s&$!xp$!#:{$Q!xf'!#n`&6!up$!%;D+fr!#Fd$!#h#&fy!#Z|%CfrO2S5Z!#@z%;Q!%;y1qQ36!s_/S5[!$Wr%k!ua%\fx!sq%5PfqO2!tC1!$FW%!%8P%!sj,]!tN$5ZO2fb!sU&5]!s~&lO2!tn%g02FiS5^!sv,s!sv&p!sv1fzO2S5!%%T&z!$0?+5`!|/%a!$#k^!#7T7!#7H$6O2Q!#7FE!#7A/2Q4l!#qch!#Vi-2EO2S5b!#7Qg!$O9-dQ4mO3S5cQ5b!$#n%b!#VzO5c!s[0!#7;P!s+$[S5d!wR1XQ1N!#rb$!zg'3l!x|-4O2!sD0f!s5&!sG/!#7O@!s+$[S5e!$Nm%=fv!$K$$D!z?&yO2f|f?f9!#7eZO3i2^2H5!uX$^f0O1Q5Zg02GCS5fQ5_Q!zrd!#y82V!#F-c!x5-S5g!#F-+g!xAOS5h!x80!$S4$!s0$lf3O!#wm;S5if0f|Q1ap!$y,%+01Df9O4!wG[!wA,!$h_8Q!$c{-nO1O2O1f1!s0$6f<!#6g&!~g$!#5J-q!#6g;qO2S5j!#6g:p!$c[%!#5{+k!z:&j!#6g$l!#6g,p!#6g'5[!#6I$jO2f`!s7$\!s7%^!s3$]!#5r$m!s3$`!#8:$n!ypX5dQ!{v-u!{v1xO2f{f>!{v_!{p/jQ5fQ5mQ!ty[hQ!yD${!yD~!yD@m!yD+m!yD$!$h`&37!yD3p!yD<pO2S5o!yD;o!$YF$!s_+!w]&iO2O2!y>-o!y>,k!y,%oO2f!y1%l!y>/[!y>%p!y>&!zi$q!y>ft!y>1wO2fzf=!y>ko!y>$pQ!ty[!y>&z!y>~!y>@l!y>+l!y>$QQ!#D\&OOp$1Di2_3LZ!#TX$_i2`2LZ!s2$`i2a2H!tr%ai2b2H!sJ%bi2c2H!#SC$ci2d2H1!s2$di2e2H!$O5$e!s+$4i2f4CKA'!s4$fi2g2CS!s2$gi2h3PCX!s3$hi2i4SOK!t,%ii2j4SOK!t/%ji2k4SOK!t1%ki2l3DA!uv%li2m3DA!zz%m!%&d11!%'X4n3DA!$6b$n!sS+1!sS5!u-%o3VSN!sS$oi2p3PF!#9V$pi2q3FRX!s3$qi2r4RODF!s4$ri2s3CH!#9x$si2t3RO!s3%ti2u4STK!si%ui2v2I!s2%vi2w2H!%01$wi2x3DH!%/+$xi2y2DA!s2$yi2z3F!%-d%zi2{2M!sK%{i2|3SS!$8l$|i2}3S16!s3$}i2~3SP!%0L$~i303GLOpB0130i312!s2&1i322ST!s2$2i333Hn!v>$33i342Hn!s2$4i354ROO!tM$35i362SL!s2$6i373SD!wS$37i383S!w`%38i393SD!w`$39i3:3S!wm%3:i3;3SD!t5%;i3<3S!wZ%3<i3=2A!v%$3=i3>3A64!s3$>i3?3CK!v&$3?i3@2BY!s2$@i3A3D!u6&Ai3B3sl!tN%Bi3C3sl!tA%Ci3D3sl!t4%Di3E2!$k9$3Ei3F2!$kS$3Fi3G2!$km$3Gi3H2S!sJ%Hi3I2S!sJ%Ii3J2S!sJ%Ji3K6canary!s6$Ki3L2lo!s2$Li3M5junkd!s5$Mi3N2d!vk%Ni3O1!u@%!wI$20i3P1!y<$3Pi3Q3usp!s3$Q!sD$]i3R2fc!s8$Ri3S1!z$$3Si3T2t!xX$3Ti3U2t5!s2$Ui3V2t!vT%Vi3W2t!u;%Wi3X3s1!u0%Xi3Y3s1!{|$3Yi3Z2s9!s2$Zi3[2s8!s2$[i3\2s7!s2$\i3]2s!t<%]i3^2s!t<%^i3_2s!t<%_i3`2s!t<%`i3a2s!vQ%ai3b2a!sn%bi3c2a!sn%ci3d2s!t_%di3e2s!t^%ei3f2t!sb%fi3g2t!sJ%gi3h2t!sJ%hi3i2t!vE%ii3j2g!s2%ji3k2ra!s2$ko").
Qed.
End WithRIP.
