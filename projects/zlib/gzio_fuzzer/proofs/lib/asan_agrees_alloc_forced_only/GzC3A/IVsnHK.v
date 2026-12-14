(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import I_pck I_pcbits I_pchead I_pcfmt I_pcseg I_vprintfw I_vfsnw I_vsnw2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require F_printf_snfp F_ifrexpl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.P Require F_printf_snfp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzC3A Require Import IWalk IVsn PcomSil PcomOk ISnFmt ISnS IVsnH IVsnK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_IVsnHK () := KReplay.lz_vm "#$JyI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only5GzFPA3Lib5Fcsr05fcsr000!vv,4Init9Datatypes6option!sH>3nat!sE>4lis!sF55Logic2or!s@;eq!wr@Z02C!v/h4GzFP3Lib4Step8rw_cellsC!w4r6ImageA5asegsK!vJA2I!uPq5Cells4cell00K!t&}5!uNB1!wxr3Mem8bytes_at!wwo1A6FX_lib2zb!zB@1!tDs_achk4chkrC56Stdlib6ZArith6BinInt1Z2le!sB<3add!taq9FX_Layout<STATIC_SPLIT!t3s_pop_arg7va_area!~r83and00!us=opp!sC=pow!vq>t!sB<6moduloC!#9P?;bv_unsigned!}ssITree5itree00!t'sNodes4node00I;!u/v3Exc3exc!#8o>prod00!yio4Spec;PrintfModel<p!s2$_model!z{q>F_!t'&iface6OUT_sn!t2~ce8OUTFP_snI!vR~l4parg!#9#j!t2@3K!|B~1K!{>~c!#D<-!{>8!#;;n!v]$6Prelim7zlengthC!#6$1Peano!#5#?to_na!sF=3min!sC=sub!#=\q5Frame3stkC9!z$jC3A4IVsn:IVSN_DEPTH!#;\z;GLOBALS_TOP!t2{9ssp!#Eln!#Aw/7mem_inv!#4_~e4frm!#=O=mul!xjo6ISnFmt9dst_apar!{r>of!{r$!urp5R_m2s>kHighShadowEnd!#DWxictx!t$x7rod_chk!#CnsfpA_kit:!t-&_fp!t1{8frx!|D$!t/q:I_v!{A%w7pf!#P:s1A7I_vsnw28vsn!t,v!xO&9SHADOW_LO!t,~W_HI!#4aq4Exec3evt!#37n5IVsnK=ivsn_c_post_k!u-r6MState2MS!#<,xmkR!#Ki@7Z_to_b!#86o!#\5+3fcvK!#\1B2!wzi6Common8PropExec7seg_rom!#3OqI_memcpyw6i!}=v!t,%setw9!t,%_ms!#4Wsstrnlen!t1+!#K]r!#;0$9m2s!#^st1A8I_pchead4p!#;,k!#`|2o!u/%!#^S}1!t&~4K!#Xu;!#]0rI_pcrr6p!xV%!#6zm7PcomSil:dlast_stmtC!uL78eq_ind_r!tKw7!tK%d!t&~cC!#j^;app!|Hvbits3zb8!xwr!#FP$2z8!wl83notC4!#H<%5Lists4List2In!#`a75False00!ss87f_equal!sC86!x~%!s|84True!#mU-!sB41!sz89!t\$_i!#H}r5I_pck7cstr!#hxu_achk;chkr_chk_ok!u3tqck6!t%&!#BTs>ivsn!#P:%c_k!x>,!yT%7ListDef6Forall!xC/!sG92!z=+9micromega;ZifyClasses7rew_iff!#QD=ax!sjB5mkrel!sh34Znat5Nat2Z6inj_lt!smEapp!sK68ZifyInst@!#QV$_!#ZQ$_eq!{982eq01!t\>9is_nonneg!uk<8min_spec!sH>ax!sH%!t~59SatDivModCZ_mod!t<&!tCC>pow_po!tkD:pow!sJ&I!tK5:ZM!v{,!s_$!zV$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eK!#4s4!#ay,uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#8@3!sF31!t@A=!t@0C!y7<4f!wz?:comparison!t_>!sL/2!#5&B!#CSo!#kJ38pass1!#9-k!#QP15munch!#:1p!#b<17args!#;>s!t32;fpcall!#Ew$!uD~e7SINK!#sH~face8TOPO!t4s!yp5fp_calls!#Fz;6!#o'%!ubp;F_!#?:'9vsn_fp_ok!}A<3nat02!#K;8iff_refl!#=`A6mkapp!#?aB3inj!#>+>7Inj_Z_Z!#=a=8inj_succ!#:{?2!#:]E8!sJF5!#8|D2!#8|H!spF7!uI@3!sgE4K!#8+?!#>[/!u,E5Psatz06!sOK2!yvA1!tkN!#=;E3!w=I1!zPB;!#G3%_rev!sQB8or_morph!sNB9and!sO%!ywF6!sJF3!#5_~e6fmt_ok!~>Ceq!#JR?7div_mod!#Js<div!sC<=mod_pos_bou!#Q1j!#<t'9LiaTuning9zify_done!w<F7!zBE5!#OssH<pcom_v_dlast!}0K5!sOK7!u#u:vf!t}'".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** printf's model of a vsnprintf call: the text of the format (given without its NUL) and the arguments is [out]
    (the form the theorems below take, for the bridge HGVS_A) *)
Definition vsn_modelA (fmt : list Z) (args : list parg) (out : list Z) : Prop :=
  printf_model OUT_sn OUTFP_sn (fmt ++ [0]) args [] = ITree.Ret (Ok (zlength out, out)).

Section WithRIP.
Hypothesis RIP : rip_stmt.

(* a side condition over the layout's constants and literal lengths *)
Local Ltac knum := unfold IVSN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, kHighShadowEnd, SHADOW_LO, SHADOW_HI, fmt_ok in *;
  unfold zlength in *; cbn [length] in *; lia.

Theorem ivsn_dc_k : forall (t : Z) (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (usp D n A VA : Z) (dn : nat) (junkd : list byte) (lo : Z) (canary : word)
    (w : word) (ws : list word) (v r : Z) (o : list Z),
  (t = 100 \/ t = 99) ->
  rw_cells asegs m D [CB dn junkd] ->
  bytes_at asegs m A (zb [37; t; 0]) -> chkr m A 3 -> 65536 <= A -> A + 3 <= STATIC_SPLIT ->
  va_area m VA (w :: ws) -> -2^31 <= v < 2^31 -> bv_unsigned w mod 2^32 = v mod 2^32 ->
  printf_model OUT_sn OUTFP_sn [37; t; 0] [PA_i v] [] = ITree.Ret (Ok (r, o)) -> r = zlength o ->
  (Z.to_nat (Z.min (zlength o) (n - 1)) < dn)%nat -> zlength o + 1 < 2^31 -> 1 <= n < 2^31 ->
  stk asegs m lo usp -> lo <= usp - IVSN_DEPTH -> GLOBALS_TOP <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
  usp <= VA -> VA + 8 * zlength (w :: ws) < 2^63 ->
  dst_apart lo usp D dn -> (D + Z.of_nat dn <= VA \/ VA + 8 * zlength (w :: ws) <= D) -> D + Z.of_nat dn < 2^47 ->
  kHighShadowEnd + 8 <= lo -> ictx m -> (forall p n, lo <= p -> p + n <= usp -> chkr m p n) -> rod_chk m -> chkr m D n ->
  rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
  evt asegs (ivsn_c_post_k ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd r o
               (Z.to_nat (Z.min (zlength o) (n - 1))) lo canary m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A) (Z_to_bv 64 VA)
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x471bc) fc None m (seg_rom asegs)).
Proof using RIP.
  ltac2:(KReplay.run1z (kr_t_IVsnHK ()) [] "#&gBp%1p%2p%3p%4p%5p%6p%7p'2p'3p'4g0000S10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%mg002YQ!te$3ES1<!t\$!tT&=O1Q1;O!sB$j!sR%5HQ11Q12Q!tl%>O1S1?O1pB1!ud$@Q10!s%/g005jS1Ag006IS1BQ1?O1S1C!sD$!tP%BQ1;O1S1D!s['BQ10O1g006iS1Eg007CS1FQ10f[g007]S1G!vT'<!s/-!u&&HO1S1IO1S1JO1!s9%KO3Q!sg&Q1G!sS$!s_%I!sF%LO1S1MO1S1NO3!ud$8;g009XS1Of?f=g00;5S1Pg00;US1Qg00=1f9f8!sR$>MS1RQ1QO1O3O4g00>mS1SQ1Of@f<g00@IS1TQ1P!uR$G!tI'<Q!xR%U!ts'V!sI%f]!s-%g00AaS1WQ1R!v,$O3S1XO3O3O1!t3$B?S1YfAf=!sz'!uu&ZO3g00CYS1!ub%3!s%@9!s[%\!tS%!s3%]!s1,^f>O2Q1[g00D5S1_f?Q1Z!uk$DR!s,$F7S1`fDf?!u'$;f:f9O3!tP$GWS1a!sa%H2g00HOS1b!t`'!tz&c!wT-<!u;/dO1S1eO1S1fO1S1gO2S1hO1S1if9!tF$HlS1jf9Q1hO2O2!xK%g00IHS1kg00IhS1lQ1:f<O2Q1bQ!t8&!|T$mO2S1nO2Q1kf:Q1nO2!y4$g00JRg00KoS1og00MKg00NjS1p!zR-O2S1qO1S1rO2S1sg00OJS1t!zq-Q4S1ug00RXS1v!xc'!xI'dQ!x1%Q!ya$T>S1wg00UbS1xf;O1!xY$wO1O3!xc+6g00WFS1yQ1oQ1rg00XcS1zQ1qg00ZBS1{!tl-!wD$4O2!t1%!{V$;g00ZbS1|Q10f:O2!wa$\AS1}g00\YS1~g00]9S20Q!sJ%!~K%]VS21fF!vS$4O1O2O2O1fCO2Q1jQ1_!sR&!v{$!sH'!wQ$Q!xa$!s;'fH!sW$fH!wm&g00^3Q1OfLfDfKO4Q1[fEQ21fLg00_LS22!x;%[g00`hS23fF!s5$fN!x2-!yA+=O1S2!yF%25O1S26O2S27!x|'Q1kfO!sX$7O1S28O2Q1W!uu$bLfQfH!t]$cnQ1Of!{1%eIfTO1Q1[fSfO!u`'fPg00fkS29!sq$6O1S2:!uu$;!{X&KfJO3O!u0&!tt/fO1S2;O1S2<O2S2=!t3$gHS2>fNfUfTfPO4Q1E!vN$_fUg00heS2?fQO1O2fR!up$Q1_fRQ29Q!tC2MfL!tC'fU!tI%!t|$VQ2?fR!wU$!v$%[Q1_g00iEQ2:O2fQ!tS$jhfZO1!#6l&[fUf1!t<+2f1O2f]O2Q1Yf_f3f2O3!#8&$!s+%i201npB1120i211p!s1$1g00lBf\O1Q1Yf]f[f!#44$m_S2@f^!|#$oBS2Af_O1g010cf`!s/$2DfaO1f;Q2>fZfaf`f\O4!y[$!v6'aQ2?f]!}0$2Bf[!x~%bfa!uk%!sO'2BQ1^!u:%23!sC'!s@&g013cS2C!yp&15BS!tE$!v\$g016aS2EQ1Og0189S2Fp+01Afcp+01@f~fzfyftfsfrfqfpfofnfmflfkfffbf^f]fWfVQ1~Q!|O+VO2Q21fa!|J2\f[fdOJg019YS2Gg01;2S2H!t;$g01<KS2IQ1:fcO2S2J!tK'}f|f{fzfyQ!sD%bO2!s0&a!s0+`!s0+_O2fxfwfvfu!u%8jfifhfgOOff!sX%Q!#<7/<!#;_,!s/+!sD2!{g$K!#8|+!s$82S2Lg01=1S2Mfe!xW$>KS2N!#=~$2Ofdg01>mS2PQ1OO1O7O3f0!xa,cQ2?f_O!zF+[fdfc!x^11_fdQ2?f`!t<%Q!xl/d!xl/QQ!xg&Q2D!s@%!sm2eQ2?fa!sm%R!sm/e!sm/R!sm/!s@%!yJ$Q!yE%Efgp+01Dp+01C!w}$!wM7j!yJ$af[fZ!yH0Z!yH%e!yH2`f_fhOJQ2GQ!y>%E!xU&gO2!t<,p+01B!y\$!yJ+!sM&f!y-+e!s0+dO2Q2J!yk'!yC?OOfjQ2LQ2MfiO1Q2OfhQ!wv:gQ2?fc!#8R$!v^,gO2S2S!va+1_fhQ2?fd!#4K$!vl,!#=W%ag01@KS2TfkO1!s5%AjS2U!s5,CLS2Vfk!ye$DoS2Wfk!vJ%g01FMS2XflO1f@Q2Tfm!sZ'GiS2YQ1Ofn!#AB3<!s+4!s%+MO1S2Z!{G=S2[Q1PQ1Qg01IFS2\!|\4!|_5!tC2!s%%J!t2=!t8']O2!#>W%QO1O3S2^!#5w$!uM8!}x2!s;-!uEA_!uE%Q!u@0!sg11!vK;!tK/HO1S2`!t8=!t@,a!uM3b!uM>!uV5!s%/M!t8Ac!uR7!s{2!vY2!t;-25!t+?!z>$!u=0d!u=12]!tLC!s%D<!s%?2;!tmB!s$9!u'2eO4!u$,a!{A+Jb!u&$>!#4F,!s]0fO4!#6O+2Ufo!}+$Q2V!s0$2Wfo!}V%Q2Xfp!#P0&f0!t9&pQ2[Q!{41qQ2_Q!xx1qQ2cQ!vt1qQ2]Q!u&-qQ2aQ!t[2!s?$r!su5r!su5r!su2r!su/!uP&s!uP+s!uP%s!uP,t!uP4t!tF5u!tF5u!tF2u!tF4!s=$v!s`5v!s`2v!s`,!t~&w!t~+w!t~%w!t~,x!t~4x!t15y!t12y!t12!s;$z!sK2z!sK'!tT&{!tT+{!tT%{!tT,|!tT4|!st2}!st2~!st+~!st%~!st&!sE$p+01@!sH'!s3'2W!s0&!tB$p+01AO1f0!sU&B!sU/C!sU+C!#:g$!s?'D!s?+!s0$!sl$E!sl%!sF$F!sF+GO1g01L>S2g!s8&H!s8%Y!s2&f0Q2g!uT%!s8$!{g+!s9/!uz%fFf:O4O4i223M2SpB0122i233_H0!s3$3f1f0O2n20010!s#$12!s/&i241H!sK$4i252_!s2%5!sW=!sR'62RI!s2$6i273SHC!s3$7!s_'11!s_;82RM!s2$8!sRE92G1!s2$9!sRE:2G2!s2$:!sRC!uS=Q2X!#?%$E!#O}$p+01JQ!#[X+!s6&NO3g01N5S2h!#Tc1p+01K!#Y{+O3S2iO1f]!se,K!su$S2jg01OTS2k!se$K!s+$SQ1OfofkQ!#[H+!#Uc&0!#Uc%O1S2lO4!sv$sQ!#VK+Q1uQ!#VA41!s\&S2m!s8$wQ1xfdO!#V:,S2n!#V=+Q!#V8&Q1zQ1qQ!#V-0cfb!#V-$S2oO3Q!ur4f2!uo/O1S2pi2;5MODELpB112;i2<2BY!s2$<i2=1t!wV$=S2q!ur&nfj!ur5!v<$XO3S2rO3S2sO1S2t!uy=2s!ua,c!ua1u!uaKbfa!ua'v!xZ$P!yq%;!s+$<p+01Lf0f]fVO8!yj&!tO$!xS-NO3S2wQ!xN&NQ!uZCN!uZ&xO3S2yO1S2z!uZ>yQ!uC0!tt&QN!ttF!{^-2!|/$!s'$Q!{18J!x@1Q2g!u;&mfig01RjQ1?g01SGS2{Q2iO1S2|!sd$?g01TbS2}!sg$?!sg&4g01V:S2~g01VSS30Q1?Q2}Q2|O3O1f\Q1EQ2jQ2wQ2~Q!sD,{!th6L!th1!sf$^!wG,L!}k%!|l5pflQ!|O?!|7/e!yT031!yTKdfc!#_?'2p!uBAf3!|C232O3O1i2>3SEG!|9$>!|K%!|E%!|@&33!#34,!{tB!~@0!}q9Q!#4c-S34O3S35O1S36!u10!s:%7O3S38!#5z&?!#C}&VO2S39Q2}O3S3:!s^14!s~%;g01VjS3<f0Q3:g01WGS3=Q1?!tQ$lQ1>O1S3>Q!sm$f0O6!#`'&lQ1>Q39O2!s1&2}O2S3?!{[$WdS3@!uC'0Q10p-0f0Q3<g01X@S3AQ3<i2?1zn0112?0003!{g&!s'$i2@1e!vt$@S3Bg01X\S3CQ1W!tN$!sl$Y8Q3<f0O2S3DpB2124i2A1E!s1$A!sa$Af0O1S3EQ3;!v64KO2S3F!v6&G!xy1!w9&!v;$H!t3$Q3GQ!v1+3>Q!s`$!v%5FO2Q3?O3Q!uq&KQ3BQ!u,/Q!ty'!tt3Q!t7$!t:$n!~f'0!~|,S3I!#3#4!sI1!#3G8!sF%!{S$8O!vp&>!#4=2Mf0f^fWf2O9!#656LQ1N!}l,NQ!{L1!#5fA!{LGN!{L/JO3S3KO1S3L!zl1!s:$MO3S3NQ1EQ!{33J!se%O!wv&EQ3O!xc4NO2S3P!xc&QQ!xK+Q!xK1P!xK8P!xK2N!xKN!x+eN!x+Q!sv9O4g01YWS3RfmfiQ2|!}a$[3!#;D$Zf\!sG$\T!s6&!sD$]op,3RIP!xx$p+01Kp+01Jp+01Ip+01Hp+01Gp+01!#_,$p!#]m>!#]LF!#ci$!#9S5M!#Am&3S!s;$;fefdO3Q2ufg!#_}%gfgQ1Wfgf_f^!#D]/M!#Cf$3T!s90NO3S3Ug01_PS3!#4V%Q!#oe%Wf0O2Q1jf!#x?$\O1S3WO2O2i2B1c!w0$BS3X!tv6N!tv+YO3f`!t@,N!tS&Z!#;H5rfnQ2lO4S3[!#;KFgO!#sp7!#;H@ffe!#;H&S3\Q2pQ3RfufqQ32O3S3]Q!uz%!uK4f4!uH+^O3i2C2CSpB112C!#;P<_!uN&qfmQ2tO4S3`!#;S=!uN+f!#=s0a!uQKefd!#DI%3bO3S3cQ36Q3RftfpQ!#;a$dg01`1S3e!uY'VQ2rQ2g!x[%!#;o%fQ1jQ1VQ3WO2g01`RS3gQ1}!#fi/g!#fi$r!#YI+S3hO2S3iO1S3jfo!yM$g01a9S3kQ1WQ3iO2Q2?!#YB$S3lg01aVS3mQ1A!u:$}Q2?!sY%b;S3nQ3j!tr$k!zC&S3oi2D1x!vy$DS3pQ3iO1g01b]S3q!sh$A!zz'~Q10f!#3>$DQ2?Q3pg01cBS3rQ3iQ3ig01coS3s!t/$iO2O<fo!ti&Q!s<%!tv'O<f[O4S3tQ!u#$dIS3ufpO1!vN&2?fp!uE%vg01dnS3w!v>&iO2S3xQ21ft!vA/yO2S3z!}K$aQ1jQ3xQ3yO!#x7&20!s7'S3{Q3xO3O!#z#&3yQ3x!sO+3{Q3y!#v6$S3|!w\,j!w\%u!#kG-S3}Q10g01eP!vi+~!tP,!~A'!s~%of0!tC,f0Q1W!sB-Q1W!tB&4!w_'1O2S41!t-%f2S42foQ1nO2S43!#3F%!xw$!ys%!s>$4!s4'kfq!$$B$2!#w<-S45g01fcS46Q1cQ2<O2S47!tw%Q1cO2S48!wC'<!yz$!s1$=!sl39!t5'!sY$:Q3Ag01gKS4;!s}%f1O3pB0000i2E2Ha!yC$ES4<Q!sS$!t1'!s~/!sF$=Q!tg&6O2S4>Q!t\,6!t\,7!t\3?!s|&!tL&6!tL,!tF'@!tF17!tF3A!tF&1mO2S4B!tF,1m!tF+!w#%C!tI1D!tI01m!tI5E!sH'4!tA1FQ42p+01BQ28O2S4G!t@%!s9$!xC+!sA%H!xC+p+01D!s<&I!u}3J!u;'gO2S4K!u;-g!u;,h!s\3L!u81g!u85M!v[0!sh0!sF$NQ4!#Hl$:f{O2S4O!vI&P!sX&4OO2Q!zX-!sR&}O2!z`8QQ1Rg01goS4RO1Q1BQ4RO1g01h[S4SQ10!s3$i9S4T!s3+WS4Ug01j;S4V!s;'jfS4Wg01kES4XQ4Xg01keS4Yg01lES4Z!|e%m0S4[Q1!}B%S4\g01mSS4]Q!s<&VO2O4g01n:S4^O7g01nZQ!t3&Q4YO2S4_g01o<f0f2Q3sg01onS4`g020NS4aO2S4bQ1FQ!s9%nf0f2O2Q4aO3dg021Z!tJ%f1O3O4S4ci2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wit!s5$HQ3ff0i2I7__arith!s<$Ii2J7__sat67!s7$Ji2K!s7&8!s7$Ki2L!s7&9!s7$Li2M!s7%70!s7$Mi2N!s7&1!s7$Ni2O!s7&2!s7$Oi2P!s7&3!s7$Pi2Q!s7&!#Eu$Qi2R!s7&5!s7$Ri2S!s7&6!s7$Si2T!s7&!tx%Ti2U3z6!sD%Ui2V3H!s3&Vi2W3z6!so%Wi2X3H!s3&Xi2Y4cstr!s4$Yi2Z5ROOM!u>%Z!wZ$229g022_O2S4dO4S4eQ!#=;+KQ1X!#=;,KO2S4!#=;$KQ3WO2Q3tQ3lQ!#:9%3vQ3zQ3|Q3}!sg$~Q40Q41Q10Q43Q45Q47Q49Q4<Q4=Q4>Q4?Q4@Q4AQ4BQ4DQ4EQ4FQ4GQ4JQ4KQ4LQ4MQ4NQ4PQ!{`$Q!{[/Q!{V&Q!{Q&Q4U!z:,WQ!{=$Q4YQ!{3$Q4\Q!zv,KO2O4Q4^O7Q4_Q4c!v'$F!s+$G!s+$HQ4ff!vB%I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$ZQ4dO4!w>-!$?Y'!wC-!};$g!#4[%!wC~!wC{\!w;Dg!w;~!w;;g023ES4h!w@%O2O6S4iO6O6pB012C!#OZ8Of0f`fYf4f3O:!#O\+!#K1/NO3S4j!#Te,!#Ha/zO4S4k!#Th=!#HJ/3bO3S4lQ3L!#G{'MO3S4mQ!#Gv/xQ!}s0N!}s1NO2S4n!yV$N!}s~!}s~!vg$!}sFn!}s~!}s<!yL\!#hI91EQ3TQ3U!#;g'3fS4oQ3YO1Q4aO3f`Q!#R$13[Q!#Pe%]!s[%Q4oQ3^!sV&!#P@A4pQ3`Q!#Nw%dQ4b!{fW!{V/4pQ4kQ!zs%4m!swY!v99fZQ1@g025LQ1PQ!$J;%0O2S4!#QM'0fhfoO4Q1PQ!s;/nQ1_fnQ2?fjO1!y_$1RQ4q!#h5$fpf0O3!|?$a!#W+&ife!#W+$e!$Gf%S4r!#],&!#C3&g!#C3%Q1kfe!$L;%S4sO2g026gS4tfifiQ1Wf1fifpfiff!#Si'9Q2gQ4rQ4sf[fZO4!~e$;Q1`frf!#Vl$;fhf0!$Jk$j!u3&!$E`3if1!$F}'2=O!$8=,rQ2?fnO1O2!#L|'_fo!si6jf2!$FK'r!so$4tfmfmQ1Wf5fmftfm!#kZ%!u,$i2[3DVA!yW$[i2\4VAHI!s4$\i2]3VA!sA%]ffQ1`fqfl!t5&g!si$;O1S4u!uK-m!t`6hQ!sI$!uL7qQ2?fm!uL$n!uL+!v78!sj-fq!sp$3!z?%[!s+$\!s+$]!sW$DQ1`fufp!sa&k!s-&1!wD%!ty+q!t56!uT'2!wN$!u&9uQ2?fq!u&$r!u&+r!ss6!xe'3!wX$!u3'u!u3<i2^2ws!s2$^i2_1!|u%_!#}d$i2`1ln10112`0102012112_12`f\fKfIO3O4Q!z_4!ws'ffO3Q31O9!#d$$5i2a2m'!s2$a!$HB$!$\R'?Q1C!s%$!$\:$QO1Q1@Q2@!~t$2Af1O!#~}0X!#~}1X!#iZ$3V!~,$!s%$4q!~3$!s',S4vg028LS4w!#\f';f!$7u4=O1S4xO1S4y!$6j$S4zg02:5S4{f;f8f7f6f5f4f:f9O8g02;ZS4|f9O1Q1vf3!s9$=@S4}g02>fS4~!uX$!#bE3Y!#_{&50O2Q5!sI%wQ1x!$7'$!#_'&O3O3fk!u`,Y!#w&:}fy!#w&Kr!#b]Vqfp!#w#-3Rp+01Af|Q32!wA%4vQ!vy-Af@Q4zQ4{fAf>f=f<f;f:f@f?O8Q4|f?!vM%9O8Q4}Q!vC%3^O2Q3^!tv,u!v$3!#9{A51!v'&|fxQ!$$]Jq!t3/S52!v-Kpfo!#c:%53O3!#c7$p+01@f{Q37O3Q4h!v12@f?!v1&@!v/+9f?f>!v1%>!v1%8O8S54O2S55!vt&54!vB,2sO2!u50t!u516O3O3e!#;r>Zf0fkfd!tF$:i2b2H!$2+$b!#EY0Y!#s=1!vz1!#s=@!vc0!v<%L!v</MO3Q!uT9yO2!sg$!u=R!u7,!#>1'1!#q@1!s++i2c2m!t%%ci2d5fres!$/Z$di2e4lbfw!s4$ei2f2j!$,y$fi2g2j!vF%gi2h3fl!#Zb$hi2i3TOP!s3$ii2j1B!s1$ji2k2Fp!s2$kg02?FQ3SQ2uO2efUfTQ3!#NG$_fj!#7j%2?g02@jS57!v%$;fdO2S58O1S59O1S5:O2S5;O2S5<!#8i%!se01_Q2?Q!sV%=!$Q</2S5>!sX$S5?Q3m!#6p&j!#h8-!s4$Q10g02AIS5@Q1j!#8O$O1i2l1y!sM$l!sS%S5AQ5<!tJ0!so-0Q1_!#q%%!tO$!sZ'BQ5=O1S5CO1S5DO2S5EO2S5Fg02AgS5GQ10!s%4_!t$1!s18_!sS&3s!u5%BMS5H!uC+C0S5IQ1!#:l%O4O2i2m1m!sc$!s+%0S5Jfjfj!sg%fjO2Q5;Q5EQ!ta829!taE!sJ$!ta+Q!t\'Q5IQ!$;w&O4!v7&!tR+K!xq$:!#l2&!x[$LQ5:Q5DQ3q!#m7,0Q2?Q2?!tU;A!#lt+0!wE/MQ59Q5C!sr'!su'57!su&5Bg02CTS5NQ58Q5=!u3'=O2O<O<OBOBS5OQ2=Q2!sB'!yi%P!#FL%!s@$O3eS5QO<fIO4S5RQ5?Q!#q6-2?!~D%fbO2O1S5SQ21fm!#m{,5TO2S5UO1S5V!wQ$1j!#kt$Q5U!#q9$j!sN%WQ!#q43Q3nQ5VQ3pQ20!v1/5SO1Q!t#%XO1Q!#q#DQ3rQ5UQ5X!uz'XO!#m_&!s=$O3eO<fj!t\&!w6,!#J0$<fVO4S5YQ5WQ3u!$@E$!#h=$?!$X:$S5ZQ3u!v#&!~B$[O1S5\!sM+Q5[!sN%]!sN';fhO2S5^O1S5_!sN-^!sN%`Q3w!vz,f!vz%aQ21fq!vz/bO2S5c!#pM+5aQ5bO!#qw,!s7&S5dQ5a!#qw,5bQ5a!uz,dQ5b!#p[%5e!xE0g!tI%fQ3!t~$gQ!#U]22fl!#i6$5h!u=%fl!#i50fn!#i,65i!#V:H2f~!#l-$5j!t,&~O2Q!#lQ1A!sI$!t03k!#Vr0!#k:&xO2S5!u&'m!sn&5l!#k:7zO2S5!u69o!z%$!#Wi0g02D8S5pQ10f!wf$q!#Ws&g02DVS5r!#Wx6g02E:S5s!#X<8!#XS?!#XM$!x~,tQ4]g02E^S5u!sA$4O2S5v!#Xk'!ss?5vg02FAS5wg02FhS5x!t1-cO2S5yQ12Q1fO1!#JA$^O7O7S5zQ2NQ4XO1Q5zO8!#Yw:i2n4__x!#<\$n!sz$!$tA/!$'_+!$bW&!sD/1!sD%1!sD&!#p^,nf0p+01BfhO!#k,$!#Z~}i2o5cstr!#lO$oi2p!s5$!#\F$!#n-$!#[D%i2q5VAHI!sA%q!uD2l!uD%l!#V=&5{eQ!s&&fRQ!#6b$!#3t/5ZQ5\Q5]Q5_Q5`Q5cQ5eQ!}B55hQ!|eJ5jQ!|,25mQ!{9&!{<7GKS5|!t1$!{B$!u'$}f!#`A'O4!#`C'!{I9!z8C!zu%GiS5~!s7$!z{%!%#w%2S6!{Q/!$_t6!$_V4S6!s_$2!zi+S63!zg+63!zg=!z_%i2r4__x!#<Z$r!v6'[f0Q21f1Q6!$X1%[f1Q21f2!s7&!zV/!s+$r!z\%Df|ffO!#rT$!#b^~B212o!s+$!zL0!s+$qQ1[fgQ21fn!t|&S64eQ64e!s?-!$~$$e!zB~!zBI!#g@1!#6F+!yvX!yRA!s%9!$h@'LO1S6!$h<B!z/$6O2Q4]Q!#6m'S67!z0,7!z0C!yw%Q66!#5a$!s0$1!#5A2f|fe!#5>~!#5>$!s+$!y^?Q66fgO2S68eQ68eQ2S!yI~!yI~!yI=5v!x9$x!s2$yQ12!$n0$!#3S+9!xI,9!xIIf0!%+&&f1!$/y2!#:d%Dfd!xL~!xLKfn!tm$S6:eQ!s&'!#:3~!#:3I0Q1PQ4Rg02HLS6;g02I8S6<!#O{$IaS6=!t=$7!s%+g02JJS6>!}T%?O1S6@O1S6AO2S6BQ!sa$Q!s\%6@O2S6CQ!sj+!s\$2S6DO3O3g02JiS6EO2!y}'O3!z#,!#;^$!s+$!#;U%f3Q!#;t-3O2S6Ff3!#;t+S6GO4f!sb15}!sH/!s2/!#<LD!#5kW\!{H$u!s2$xO2S6H!#DU&!#CV'!s}\!#6p$28O2S6I!s}3!teG!#6B+JO8O8!ta_g02KUS6KQ!#8X/<!s%O3!sVR]!#8{B!s$CS6LO2!vd':O2S6MO3S6N!wy,1UO2S6O!vE+P!w|`5vg02L8S6Q!$&q+S6R!sz`6O!t|$~!s2$HQ!#Bi/S!#6<+RO8!s$%!#6B@!#Bg$i2s4__x3!s4$sQ!~x,[Q1Wf2O2S6TQ4HQ6T!#Nk-!sE$_Q6L!vj&Uf2!#RY&f!%>|$Q1[f4Q21f5!#Ca'!sD$4!sD$!sr/!s+2!#Co'!s+$s!#Cu'Q4If4fZfcffO!$6h$!#7x~!#7xA!#z9%fnQ!%Ae'S6VeQ!s&&fMfLfKf\g02L_S6W!#tO+kQ2?Q!#63$XO2S6Y!#A{K<Q!#Aj@S6ZO2S6[!$Hi%jfkO2S6\Q1[Q6Y!#\u$6]O2S6^O!#v/,kQ1!s]$_Q!se%`Q1aQ!s\&_!s\&aO2S6bO2g02MJS6cQ6[Q6^Q6`Q6b!#dY,[!#_I/!~u%0Q5@Q1[!#dT&!sC$!#dO&6dQ6YQ6_Q!#c]^5Jfkfk!#bu%!uh$eQ6XQ1Z!#aFN5MQ6@!sZ$!{g%ZO2O<OBS6fQ6ZQ6!s>'6!s>$g02N2Q6\Q6]!s+$aQ5@Q6\O1!v%>!ua+6f!#aS%5PO<O6O6!#>E~!#>EBp-!#QR6!#Cnb!#8e$5v!#8h&!ym$gO3S6h!#:f+!z'%i!#4l'j!#4l&g02N[S6k!t/86jg02O?S6l!sE7f3O6O!#J3Ci2t4__p!zI%t!uy'[!#kV%ZO2!tj$!|/,1!s;,f!#QF6tf!#Yn%p+01@p+01A!#K3$1_!#_-$!se$2=O2!%?r$Afp!#Qm~!#QmFO4!#4>1!#yM%SO2!#C%$m!uz&!~h+m!u7&O2e!#3A/|!s^'S6nO2S6o!s_3o!s_,g02OcfkQ6nfjO3efJfIf9fGf5fFQ!#5x-mQ2?fi!tW%p!~1%!#M7$YfmO2S6r!wd%!s;&_!s;%sO2Q6cQ6qQ6r!s+$sg02QGS6t!s4$qQ3sp-0Q6qO2O3!}_Ifmfm!#3^%!t1$uO<O6Q3g!tx&6pfjO2S6vQ1[Q5<!sJ%w!tj&!s;%>fm!#Uk$x!tj$vQ6w!uZ+!#jm/!ue$1O2!sx%y!sc$FfmO2Q6t!s^$y!u6'!$[Q$!s1$vQ6yO3e!uEC5<Q5FQ5O!uE$!u;%fGO4Q6x!#v[+k!#v['Q!#vV'eO2S6zO1S6{O1S6|O2S6}O2S6~!#vV-k!#vV/!sV$70!#vV0!#9;$71!#vS=5AQ6~!su0!#7B,BQ70O1S72O1S73O2S74O2!#9&f6eQ6}Q74!#tr_!#tA'5LQ6|Q73!#9nR{Q72!#sv=Q5NQ6zQ7!#u~&70!#sq+!#9A&QO<fJO4Q71!#sN8cO!vZ$5!#]#$!#iR+76O2S77O1S78fkO!#sN,77!#sN$!#qA$79!#sN878!#sN475O1Q!t#%:!#sNK77Q7!#w{&7:!#DY&!s=%!#sN$k!t\&!#sN+!%L@$<fWO4Q79Q3ufl!#sK-lO1O2!#sH+eO2S7;!sG-Q7;!sH/;fiO2S7<!sH0<!sH%wQ!#qb%!#rs,!s7'!#rJ$gQ5f!$ea-hQ5f!sD/3h!#rh$!w\0hO2O1Q21fs!|>/Q!#rk4m!$@E%[Q1W!~s$!#rh-o!#pX5!#reIp+01@!#F>%[!$`F%@!#rh4B!#rh5!#re8yO2S7=!t|-Q7=!#rb1!$_@&7>O2S7?!sz/g02QmS7@Q!#r|%Q2~!#H6&n!$h#$1S7A!s9&4OQ1_!}Z$ng02RNS7B!t&'O2Q7>O!%_r'g02RkS7C!sE%Q4dQ4CeS7DO3Q1aQ7!{2$7>!s`'3Cg02SRS7E!uJ&|O!$Dd$S7FeQ7FQ7@p+01G!vU%!tp+28!#Iy$7G!$29-H!tr&28Q7B!s7%!vi%!vx&!s5%S7H!t|,Q7C!s@'Q4dQ!$gU%8O2e!t~%!vu&!%gT$Q7!sw+3CQ7Ep+01I!sz&IeQ7IQ7@f~!vk%!vX'!xc%!vZ'!tf&@!uu'!tf%!s5%S7J!tf4@!sZ$D!tZ0J!tZ&J!vb,!tZ&A!sn&KeQ7K!#BH&!s%APQ4RQ6;!#\8/!#\n,Q6AO1S7L!#Lb%2S7M!sQ'!#\X&6!yp$NO3O3Q6EO2S7O!s}3!s[,!sX%?O2S7PQ!#]0$!s[&Q!s[&!s/,O!#]@+!$EA&!#]F5!s+0pQ10f9O2f;!#\u,;!sD0;O2f5!#]/-f2!#^81;!sP&7O2!sF$1!t8<:!t85!s>$6O2O4!#_$14O2S7R!sI+8!t'%!#^VZg02U5!#JIUIQ!#Xm-O6!#]gH!#ZM%IO2S7SQ6Q!#K9$g02UYS7T!t#&!#_m%yO2O3!s3&2`O2S7U!#|Y+!#^CC!#KN9!$#?W\Q5w!tW'KO2S7VO!$#&G!uc%7O2S7WQ6QQ!s^+O7!tW;!#M69=O6!t:A!t/%!wV,7!#c@g!u8&e!$[X+!sz_7WQ5wQ60!srJ!x0:!#QxH60O3S7X!$]m,^O2S7Y!tJ'6!v?c!#b]-2!}I$Z!vBhS!w>-3Q1d!#6&$[!t&hU!y:0!sraZ!#cV+7S!#cV-!vta!x-%!uu%<!#Fl'\Q6gO3S7]Q4]Q!#Vz'!u7aYQ4]Q7!v'4!z4W!y~%!sr,!sSA]!#lB/O7!#fq&!s$1!#g#F!s+$si2u4__x4!s4$ui2v4__x5!s4$vi2w4__x!$dc$wi2x4__x7!s4$xi2y4__x!%My$yi2z4__x!%;h$zi2{5__x1!#If${i2|!s5$!#Yq$|!s+$t!#>UG7GQ3<!#hG&FQ10f5!#B9'f;O2f6!#@8,!%-7-!#Jj'f9f:!#Hp%f<!s9'!%-,'!#H&%9O2Q1jf;f4O!#[G,4f5O!%qe+66f!%bU%[Q6Uf!#Gc$f!&/d%!s}$<!#iu';Q21f<!$-X+Q1_f;!#\R-[Q1^!s`%!t;';f<O2f=!sU+=!sU$f;!#HO2!s+\!#j|1!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!#^1+[fG!%1s$!#Dq$NQ28O2fGfE!#LP&;p+01DO2O1p!%SS$k!sN,!s0$p!%@`&KQ2?p+01I!sQ%Mf6fFfIfLfTfdfifmfpfzf{O!zz%I!vK+p+01L!sa&HO1!s|%JO!#_c,J!v\$!sN$O2O2ei2}2H!#mR$}i2~2H!$}-$~i302H5pB2130i312H4!s2$1i322H3!s2$2i332H2!s2$!#`M$bi342H0!s8$!$~k$!s+%!#`_~!#`_9i354DVA!tZ%5!#`m$!#^^%m!#\r$e!s9-o!#],%7^eQ7^efEfDfCf]fBfAf4f@f?f>f=g02V<!%Ei$fgfkfjfnfo!$_E5M!$W$'3O3S7_f2Q3sQ1A!#G|%`f1!$$w~!$$wQ!#Jx,C!s/'DQ7NO3S7a!#Iq%!$#v<}!#HI'6G!$#3P!#>BE!#@_K!srA0!#xo,O!#<?N!#kH+!t0Bh!t|0!#9]R!wW-[Q6!&5d&f2Q21f3!#6$02!#6$1_f3!#5c$4!#5a9!#y/:p+01AfZfffpO!~O%!$7O~!$7OD_fgO2S7beQ!s&&S7cf0f3fQfEfOfN!|?~!|?O!|B3g02W[!s-%XDQ!$%|%!#SI%7LO2O3!|a'BQ!#T-,!}0<7PQ7a!sM-!#Sc+!$2#?4!}:'Ff4Q7R!#Rq6}f4!#Rd,4!}`l!#L=$!#Gmh!#K&'!#Qg%M!s8&7[Q5t!#V^%5w!$;50;O1O3S7d!~1K!$-?`6H!#E9/!t<D!$,W+!#QL:J!t?A5vQ5wQ!uU+!#FR-!#3gL!#F>$Q!{,0[Q1Wf3O!#nr&1!#nr'f4!#ni5!#4H%!sV$[f5!s/+Q21f6!#4Q'!%Wd&5!s}$f5!#x0&!#B^Wf!#g=';fy!#Ah&!#4h%@f@fDfZf_ffO!%@7$!#4l~!#4lA!ul'!$ak$fj!ul&S7eeQ!s&&S7fOBg02Xm!#>|1mfifoQ7_f2Q7`f1f\f[Q!#5O%HfEQ7fODp$1Ji364CKA'pB213!#7U$C!s+$>i373PC!tr$37i383DA3pB0138i393DA2!s3$9!%{#11!%{s33:3DA1!sS$!%{t'!$n}$!sS12!sS$;3VSN!sS$;i3<3PFC!s3$<i3=3FRX!s3$=i3>4RODF!s4$>i3?3CHD!s3$?i3@3RO!s3%@i3A4STK!si%Ai3B2I!s2%Bi3C2HS!s2$Ci3D3DHI!s3$!s_$2[i3E2DA!s8$E!s8$\i3F3QV!s9%Fi3G3F!&#@$3Gi3H2M!sd%Hi3I3SSP!s3$Ii3J3S16!s3$Ji3K3SP!|P$3Ki3L3GLO!s3$Li3M2!s2&Mi3N2ST!s2$Ni3O3Hn!vW%Oi3P2RB!s2$Pi3Q4ROO!tM%Qi3R2HR!s2$!s+$2;i3S2Hw!s8$Si3T2Hv!s2$!s}$2]i3U2A!up%Ui3V3A64!s3$Vi3W3CK!uX%W!sR$<i3X3D!t^&Xi3Y2Ht!s2$Yi3Z1o!s1$Zi3[1!~k$3[i3\1!t:%!%&d$^i3]1!tW%]i3^6canary!s6$^i3_2l!si%_i3`5junkd!s5$`i3a2dn!s2$ai3b2!w<&bi3c1!s1%!%c/$0i3d1!xX%di3e3usp!s3$!$u[$mi3f2f!sP$3fi3g1!yD%gi3h2t!w[%hi3i2t5!s2$ii3j2t!v%%ji3k2t!{S%ki3l3s!#SK$3li3m3s!#Sg$3mi3n2s9!s2$ni3o2s8!s2$oi3p2s7!s2$pi3q2s!t<%qi3r2s!t<%ri3s2s!t<%si3t2s!t<%ti3u2s!|h%ui3v2a!sn%vi3w2a!sn%wi3x2a!sn%xi3y2a!sn%yi3z2s!tw%zi3{2s!tv%{i3|2t!sz%|i3}2t!sJ%}i3~2t!sJ%~i402t!v]$40i412g!s2%1i422ra!s2$!$[P$=o").
Qed.

(** "%f" of a promoted double in the first va slot *)
Theorem ivsn_f_k : forall (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (usp D n A VA : Z) (dn : nat) (junkd : list byte) (lo : Z) (canary : word)
    (w : word) (ws : list word) (d r : Z) (o : list Z),
  rw_cells asegs m D [CB dn junkd] ->
  bytes_at asegs m A (zb [37; 102; 0]) -> chkr m A 3 -> 65536 <= A -> A + 3 <= STATIC_SPLIT ->
  va_area m VA (w :: ws) -> PSF.promoted_double d -> bv_unsigned w = d ->
  printf_model OUT_sn OUTFP_sn [37; 102; 0] [PA_g d] [] = ITree.Ret (Ok (r, o)) -> r = zlength o ->
  (Z.to_nat (Z.min (zlength o) (n - 1)) < dn)%nat -> zlength o + 1 < 2^31 -> 1 <= n < 2^31 ->
  stk asegs m lo usp -> lo <= usp - IVSN_DEPTH -> GLOBALS_TOP <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
  usp <= VA -> VA + 8 * zlength (w :: ws) < 2^63 ->
  dst_apart lo usp D dn -> (D + Z.of_nat dn <= VA \/ VA + 8 * zlength (w :: ws) <= D) -> D + Z.of_nat dn < 2^47 ->
  kHighShadowEnd + 8 <= lo -> ictx m -> (forall p n, lo <= p -> p + n <= usp -> chkr m p n) -> rod_chk m -> chkr m D n ->
  rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
  evt asegs (ivsn_c_post_k ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd r o
               (Z.to_nat (Z.min (zlength o) (n - 1))) lo canary m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A) (Z_to_bv 64 VA)
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x471bc) fc None m (seg_rom asegs)).
Proof using RIP.
  intros until o. intros DST BY CKA A64 AS VAA PD Hw MODEL HR ROOM RB Hn1 ST LO GLO SPH S16 SSP MI FRM QVA VAHI DA DVA DHI
    HS IC STKC ROD CHD RODF FRX PFC VSN.
  pose proof DA as (DA1 & DA2 & DA3).
  assert (PCX : pctx m) by (destruct IC as ((G2 & G1 & RM & SHC & RI) & _ & _ & M2S); split; [exact M2S| split; assumption]).
  assert (CS : cstr_at m A (zb8 [37; 102])).
  { split; [exact BY|].
    intros [E|[E|[]]]; apply (f_equal (@bv_unsigned 8)) in E; unfold z8 in E; vm_compute in E; discriminate. }
  pose proof (chkr_chk_ok _ _ _ CKA) as CKA'.
  destruct (ASF.printf_f_model d PD) as (r' & o' & _ & _ & _ & _ & FPCS).
  apply (ivsnprintf_c_k RIP) with (fmt := [37; 102; 0]) (slots := w :: ws) (args := [PA_g d]) (F0 := lo) (B0 := lo) (BS0 := 0)
                              (ap0 := lo);
    first [ exact DST | exact BY | exact VAA | exact MODEL | exact HR | exact ROOM | exact RB | exact ST | exact SSP | exact MI
          | exact FRM | exact IC | exact STKC | exact ROD | exact CHD | exact RODF | exact FRX | exact PFC | exact VSN | exact CKA
          | exact QVA | exact VAHI | exact DVA | exact DA1 | exact DA2 | exact DA3 | exact DHI | exact HS | exact A64
          | reflexivity
          | (lazymatch goal with |- Forall _ _ => repeat constructor; lia end)
          | (lazymatch goal with |- forall _, munch _ _ _ -> args_ok _ _ _ _ _ _ _ _ _ =>
               intros m' _; cbn [args_ok arg_ok]; split; [exact Hw | destruct ws; exact I] end)
          | (lazymatch goal with |- vsn_fp_ok _ _ =>
               unfold vsn_fp_ok; intros Fp B TOP fl0 j1 j2 lbfw frest me ROD' FRX';
               eapply Forall_impl; [| exact FPCS]; intros c Hc;
               exact (ASF.sn_fpcall RIP (AIX.ifrexpl_proof RIP) Fp fl0 j1 j2 lbfw frest B TOP me c ROD' FRX' Hc) end)
          | (apply (pcom_v_dlast RIP lo A VA usp m [37; 102]);
               first [exact dlast_f | reflexivity | exact CS | exact CKA' | exact PCX | assumption | knum])
          | (apply (vf_v_dlast RIP lo A VA usp D dn m [37; 102]);
               first [exact dlast_f | reflexivity | exact CS | exact CKA' | exact PCX | exact DA | assumption | knum])
          | knum ].
Qed.

(** "%s" of the C string the first va slot points to, at or above the va area *)
Theorem ivsn_s_k : forall (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (usp D n A VA : Z) (dn : nat) (junkd : list byte) (lo : Z) (canary : word)
    (w : word) (ws : list word) (s : list Z) (slack : list byte) (r : Z) (o : list Z),
  rw_cells asegs m D [CB dn junkd] ->
  bytes_at asegs m A (zb [37; 115; 0]) -> chkr m A 3 -> 65536 <= A -> A + 3 <= STATIC_SPLIT ->
  va_area m VA (w :: ws) -> sarg m lo usp (bv_unsigned w) s slack -> VA <= bv_unsigned w ->
  (bv_unsigned w + zlength s + 1 + zlength slack <= D \/ D + Z.of_nat dn <= bv_unsigned w) ->
  printf_model OUT_sn OUTFP_sn [37; 115; 0] [PA_s s] [] = ITree.Ret (Ok (r, o)) -> r = zlength o ->
  (Z.to_nat (Z.min (zlength o) (n - 1)) < dn)%nat -> zlength o + 1 < 2^31 -> 1 <= n < 2^31 ->
  stk asegs m lo usp -> lo <= usp - IVSN_DEPTH -> GLOBALS_TOP <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
  usp <= VA -> VA + 8 * zlength (w :: ws) < 2^63 ->
  dst_apart lo usp D dn -> (D + Z.of_nat dn <= VA \/ VA + 8 * zlength (w :: ws) <= D) -> D + Z.of_nat dn < 2^47 ->
  kHighShadowEnd + 8 <= lo -> ictx m -> (forall p n, lo <= p -> p + n <= usp -> chkr m p n) -> rod_chk m -> chkr m D n ->
  rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
  evt asegs (ivsn_c_post_k ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd r o
               (Z.to_nat (Z.min (zlength o) (n - 1))) lo canary m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A) (Z_to_bv 64 VA)
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x471bc) fc None m (seg_rom asegs)).
Proof using RIP.
  intros until o. intros DST BY CKA A64 AS VAA SA VS SD MODEL HR ROOM RB Hn1 ST LO GLO SPH S16 SSP MI FRM QVA VAHI DA DVA DHI
    HS IC STKC ROD CHD RODF FRX PFC VSN.
  pose proof DA as (DA1 & DA2 & DA3).
  assert (PCX : pctx m) by (destruct IC as ((G2 & G1 & RM & SHC & RI) & _ & _ & M2S); split; [exact M2S| split; assumption]).
  assert (CS : cstr_at m A (zb8 [37; 115])).
  { split; [exact BY|].
    intros [E|[E|[]]]; apply (f_equal (@bv_unsigned 8)) in E; unfold z8 in E; vm_compute in E; discriminate. }
  pose proof (chkr_chk_ok _ _ _ CKA) as CKA'.
  pose proof (sarg_str_ok _ _ _ _ _ _ SA) as SOK.
  assert (SL : ro_cells asegs m VA [C8 (Z_to_bv 64 (bv_unsigned w))])
    by (rewrite Z_to_bv_bv_unsigned; exact (va_slot0 _ _ _ _ VAA)).
  pose proof (zlength_nonneg s). pose proof (zlength_nonneg slack).
  assert (LZ : Z.of_nat (length (zb s)) = zlength s) by (unfold zb, zlength; rewrite length_map; reflexivity).
  apply (ivsnprintf_c_k RIP) with (fmt := [37; 115; 0]) (slots := w :: ws) (args := [PA_s s]) (F0 := lo) (B0 := lo) (BS0 := 0)
                              (ap0 := lo);
    first [ exact DST | exact BY | exact VAA | exact MODEL | exact HR | exact ROOM | exact RB | exact ST | exact SSP | exact MI
          | exact FRM | exact IC | exact STKC | exact ROD | exact CHD | exact RODF | exact FRX | exact PFC | exact VSN | exact CKA
          | exact QVA | exact VAHI | exact DVA | exact DA1 | exact DA2 | exact DA3 | exact DHI | exact HS | exact A64
          | reflexivity
          | (lazymatch goal with |- Forall _ _ => repeat constructor; lia end)
          | (lazymatch goal with |- forall _, munch _ _ _ -> args_ok _ _ _ _ _ _ _ _ _ =>
               intros m' MU'; apply (sarg_arg_ok_v m m' lo usp D dn w ws s slack);
               first [exact SA | exact MU' | exact SD | exact DA3 | knum] end)
          | (lazymatch goal with |- vsn_fp_ok _ _ => unfold vsn_fp_ok; intros; cbn; constructor end)
          | (apply (pcom_v_s RIP lo A VA usp m (bv_unsigned w) (zb s));
               first [exact CS | exact CKA' | exact PCX | exact SL | exact SOK | assumption | knum])
          | (apply (vf_v_s RIP lo A VA usp D dn m (bv_unsigned w) (zb s) (zlength (w :: ws)));
               first [exact CS | exact CKA' | exact PCX | exact SL | exact SOK | exact DA | exact DVA | exact VS
                     | (rewrite LZ; destruct SD; [left | right]; lia) | assumption | knum])
          | knum ].
Qed.

(** a text with no '%' (possibly empty), static or at or above the va area, and no arguments *)
Theorem ivsn_t_k : forall (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (usp D n A VA : Z) (dn : nat) (junkd : list byte) (lo : Z) (canary : word)
    (slots : list word) (l : list Z) (r : Z) (o : list Z),
  rw_cells asegs m D [CB dn junkd] ->
  bytes_at asegs m A (zb (l ++ [0])) -> Forall (fun c => 0 < c < 256 /\ c <> 37) l -> chkr m A (zlength l + 1) ->
  65536 <= A -> (A + zlength l + 1 <= STATIC_SPLIT \/ VA <= A) -> A + zlength l + 1 <= 2^47 ->
  (D + Z.of_nat dn <= A \/ A + zlength l + 1 <= D) -> zlength l <= INT_MAX ->
  va_area m VA slots ->
  printf_model OUT_sn OUTFP_sn (l ++ [0]) [] [] = ITree.Ret (Ok (r, o)) -> r = zlength o ->
  (Z.to_nat (Z.min (zlength o) (n - 1)) < dn)%nat -> zlength o + 1 < 2^31 -> 1 <= n < 2^31 ->
  stk asegs m lo usp -> lo <= usp - IVSN_DEPTH -> GLOBALS_TOP <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
  usp <= VA -> VA + 8 * zlength slots < 2^63 ->
  dst_apart lo usp D dn -> (D + Z.of_nat dn <= VA \/ VA + 8 * zlength slots <= D) -> D + Z.of_nat dn < 2^47 ->
  kHighShadowEnd + 8 <= lo -> ictx m -> (forall p n, lo <= p -> p + n <= usp -> chkr m p n) -> rod_chk m -> chkr m D n ->
  rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
  evt asegs (ivsn_c_post_k ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd r o
               (Z.to_nat (Z.min (zlength o) (n - 1))) lo canary m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A) (Z_to_bv 64 VA)
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x471bc) fc None m (seg_rom asegs)).
Proof using RIP.
  intros until o. intros DST BY TX CKA A64 AS AH DAF LI VAA MODEL HR ROOM RB Hn1 ST LO GLO SPH S16 SSP MI FRM QVA VAHI DA DVA
    DHI HS IC STKC ROD CHD RODF FRX PFC VSN.
  pose proof DA as (DA1 & DA2 & DA3).
  assert (PCX : pctx m) by (destruct IC as ((G2 & G1 & RM & SHC & RI) & _ & _ & M2S); split; [exact M2S| split; assumption]).
  pose proof (chkr_chk_ok _ _ _ CKA) as CKA'.
  pose proof (zlength_nonneg l) as L0.
  assert (NP : Forall (fun c => c <> 37) l) by (eapply Forall_impl; [| exact TX]; intros c [_ H]; exact H).
  assert (NZ : Forall (fun c => 0 < c < 256) l) by (eapply Forall_impl; [| exact TX]; intros c [H _]; exact H).
  assert (ZL : zlength (l ++ [0]) = zlength l + 1) by (rewrite zlength_app; reflexivity).
  apply (ivsnprintf_c_k RIP) with (fmt := l ++ [0]) (slots := slots) (args := []) (F0 := lo) (B0 := lo) (BS0 := 0) (ap0 := lo);
    first [ exact DST | exact BY | exact VAA | exact MODEL | exact HR | exact ROOM | exact RB | exact ST | exact SSP | exact MI
          | exact FRM | exact IC | exact STKC | exact ROD | exact CHD | exact RODF | exact FRX | exact PFC | exact VSN
          | exact QVA | exact VAHI | exact DVA | exact DA1 | exact DA2 | exact DA3 | exact DHI | exact HS | exact A64
          | (rewrite ZL; exact CKA)
          | (rewrite ZL; exact DAF)
          | exact (pass1_ok_text l NP LI)
          | (lazymatch goal with |- Forall _ _ =>
               apply Forall_forall; intros c Hc; apply in_app_or in Hc;
               destruct Hc as [Hc|[<-|[]]]; [rewrite Forall_forall in NZ; specialize (NZ c Hc); lia | lia] end)
          | (lazymatch goal with |- forall _, munch _ _ _ -> args_ok _ _ _ _ _ _ _ _ _ =>
               intros m' _; destruct slots; exact I end)
          | (lazymatch goal with |- vsn_fp_ok _ _ => unfold vsn_fp_ok; intros; rewrite fp_calls_nil; constructor end)
          | (lazymatch goal with |- fmt_ok _ _ _ =>
               unfold fmt_ok; rewrite ZL; unfold STATIC_SPLIT in AS; destruct AS; [left | right]; lia end)
          | (lazymatch goal with |- pcom_ok _ _ _ _ _ _ =>
               destruct l as [|c0 rest];
               [ apply (pcom_v_empty RIP lo A VA usp m);
                   first [exact BY | exact CKA' | exact PCX | assumption | (destruct AS; [left | right]; knum) | knum]
               | assert (CS : cstr_at m A (zb8 (c0 :: rest)))
                   by (split; [unfold zb in BY; rewrite map_app in BY; exact BY | exact (zb_nz _ NZ)]);
                 apply (pcom_v_txt RIP lo A VA usp m (c0 :: rest));
                   first [ exact (txt_ok_of _ TX) | exact CS | exact PCX | (cbn [length]; lia)
                         | (unfold zlength in *; exact CKA') | assumption
                         | (destruct AS; [left | right]; knum) | knum ] ] end)
          | (lazymatch goal with |- vf_silent _ _ _ _ _ _ _ =>
               destruct l as [|c0 rest];
               [ apply (vf_v_empty RIP lo A VA usp D dn m);
                   first [exact BY | exact CKA' | exact PCX | exact DA | assumption
                         | (destruct AS; [left | right]; knum) | knum]
               | assert (CS : cstr_at m A (zb8 (c0 :: rest)))
                   by (split; [unfold zb in BY; rewrite map_app in BY; exact BY | exact (zb_nz _ NZ)]);
                 apply (vf_v_txt RIP lo A VA usp D dn m (c0 :: rest));
                   first [ exact (txt_ok_of _ TX) | exact CS | exact PCX | exact DA | (cbn [length]; lia)
                         | (unfold zlength in *; exact CKA') | (unfold zlength in *; exact DAF) | assumption
                         | (destruct AS; [left | right]; knum) | knum ] ] end)
          | assumption
          | knum ].
Qed.

End WithRIP.
