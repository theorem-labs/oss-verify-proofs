(*                      (           's              e1, Sp kits under       ) (api r2         , ASAN+UBSAN pin                     , lps         ):                             ,                
   11-15 ASan+UBSan text D17b/Both/D6A/AMemcpyW.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpX -> DU/Tr2/PSpX). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(* reloc14 04e7434e4b5b3a2120dadb51ccde9dbb *)
(* mmap-port (A-RT, ASan line,           ): the walk of __asan_memcpy ([a1115], the instrumented code's memcpy) on
   the set-16 dsl ASan image, in the u2h-s16 kit's evt form, after          's AsanW/I_memcpy (the interceptor at
   [a1115] runs the same checks; this frame is 2144 bytes, not 2160, saves ra / s0 - s7, not s8, and keeps src + n in
   s5, dst + n in s3, the frame base in s4). The flag replace_intrin_cached is 1; the ranges do not overlap. Then the
   checks of src (LR..), then of dst (LW..), each: for n = 0 nothing, for n > 64 __asan_region_is_poisoned (F_rip),
   for 1 <= n <= 64 the aligned shadow-word check and on a nonzero word the byte check; then REAL(memcpy) = musl's
   memcpy (F_memcpy). D6A/AsanMemcpy6a bridges this to Callee6a r3's asan_memcpy_run6a. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import RtCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import ShadowTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_memcpy. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_rip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_AMemcpyW () := KReplay.lz_vm "#%$sC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeK47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2l!tm?Z01!ufA;!uf-!t2>t!slA:bv_modulus!sk<3pow!tx@2I!sD?0C!v;8not!vT82eq00!s@29Datatypes6option00I!uM@2bv00C4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewC<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr25AsanW4AImg5asegsC9!s~Z3Lib3Mem2waK!v<C2!vx:x00!tNd3mrd!tOD1!yc=sub!|aG1!tw\4LibA6Shadow5KHIGH!t[=add!t6h4KEND!sp]Spec9AsanEmbed4sha!~1=6shiftr!}G@3!sd=!~K$o!y69or!y6^!v,1LOW!~U88eq_ind_r!vKk6ASHOFF!xQ=div!sC<7div_mo!w3=3mul!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA3>pow!th$nonneg!x\84True!#:==:pow!sf&!~M<4list02I4!sj&9micr!u$$:ZM!s1';!t#%!xR$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK5!sOK7!sOK2!v:<3nat!sEC1!t5K4!sO67EnvRing3Pol!sp8!vv;2!sRN1!xjB1I!sFA!x^76VarMap1t!xP8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!wDC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x+8!t|34K!t|L1!yD>5PExpr!z8F3Op205K!uOA!u/G5!t9I3!u'E2!t<F3!sJF7!t`I!veF!u'F5!sIE7!sIE4!uMF6!zc<8B!sJ&!sH6!~X-CZ!sT$Checker_soun!#Cq2!#Hr+!~X>bool00K!sFA1!tZA=!tZ0!sR6!~J&4f!}55!ts%5Fals!#;$>?!#B$$_div_pow2!t36;ZifyClasses7rew_iff!sv<4of_N!skB9and_morph!sOB6eq!t;$!sLA5mkrel!#BH8iff_refl!t7Cmkapp!usC3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#P==N!#Ob=3nat!#P\3!#KB,length!#Fy<to_na!#Ak<6of!sF@3max!w087iff_sym!s`34Znat5Nat2Z7inj!x=:!va+@!tN%_!tu%_eq!sv>9i!#Cb&!t}<8max_spec!#IHg8shad_divC>!#Rvg3D6A8AMemcpyW7CANSEC1!sv&3BND!t5~!t5+INV!#Rl_4Step8rw_cellsI!sq_5Cells4cell00K!spk1!uU`5Frame3stk!smf5munch!#9%<prod!#9%>!sF$!uFg5wmono!#XTc7mem_inv!#_D@7Z_to_bv!y}go!y}%!~+h:unpoisoned!v$d5wr_at!tea5ExecF4evtFC=!~W}<am!s7$_post!uo`6MState2MS!|qgmkR!sm`8PropExec7seg_rom!#6<~!#6<%5BL_ok!t7~!t7'2BL!ysg8rng_sub'!ssg3rng!wxi6v_xori!#3M@9bv_!#lW$K!#ilC!#mLAD!#4@%_obligation_!#f'<4lxor!#59Abv_wrap!#k3:5Riscv3Sem5alu64K!sN@5Instr5aluop06!szA7Prelude4sext!wTi8alu!wV%!y;aStepF<sf_evtF_step!umHinstr08K!umItree02!sSO1!#oxY:fetch_wo!#lh=!#O;$2!t0Z8is_ecallI!vFM0!y5BDecodeC:d!s-$_any!y;a!xC$ast8sf_congTK!ubY>machine_result01I!snY=!sn'state!#As3!#fd-1!z=N5!sRG;branch_cond05!}^I6bv_ltu!wKq!#5EA6bv_!#rB^!tB0<sf_!un&pc!#Op76!#oD$!#PQ<ltb!tZ`7ZBridgeBinr64!$$~+lit!s~h6zr!sr$!#S&;ltb_lt!us89False!uv@!se$ge!#8RM1!#8#maddi!#=Lk!ss$!#;:C2w!#|_`4StepD!xU+!#=S&!{9c!#F=%6w0_lit!~OT6!#Yz;4negb!tigA!{A/!#?G%!#`r6proj!#b$+4Bool!s'$=negb_true_iff!uXT2!#5%Leqb!~N=!sC?7eqb_neq!#{n;trans!vkg=!yN'plus0!sxg;lit_add!yUK!#9R%3!#7/h:sf!v;%MR!swi7sf_btgt!#C}f=stk_lo!#`,&!w3f<!#85g!#Lz-evtF_cut!$4So5F_rip8rip!#Sf$!t&zspec!#Q,~!#Q,%6BND_o!#^9`6ExElim:ex_elim_15!#7\gret_pc!sq`3Tac5dfact!smd>call_ctx_introI!svc4ibnd!#d3a!sn,1!#G<73and01!#CI;!#l:5!#7\+add_0!$4-]!tn'6ibs!ywc3Tac8!wF'!sp`!#\x$?wr_at!#6Z$por!y3eF!#j<&!sz,!#F&c!ty%B!t$5!#{iE!#ghf=disjoint_from!swaCells:!u>%size!w7fo!w7zFstk!s{-!u{'!t$f;munch!#@}e!su%<!su%weaken!#vo59SatDivModCZ_mod!#=@%!#=Gf9LiaTuning9zify_done!uHf7outsid!sqg6sub_fp!w|gwmono!#E{l;!#:u$_even!#H~S!#cI<6eqb_eq!#hw~!#hw&LW!#?~~!#?~&inv_of!#5BE2!#M,5>negb_f!#TW$ff!w~`!#n4+v_auipc!wJ=shiftl!t<`4StepF!#Rh6_r!#j\Dconca!#gKi7b!ue%!#LfM!$CM,5Lists7ListDef6Forall02!ti\!#IM,6acc_in!sqb!#L3$rng_acc_litZ'!u4C!$7q,!sG90!vJN6!sRHmsize04!x@a!#Oe&?sf_install_load!$^1Dextract!$SK=N!#k4L6BvBase@le_bytes_to_wordI!#\MC4core!v|C!sO,1!#W|H9bvmap_set!v}mload8_direc!s|j=sf_addr_zto!$&@a!~9+9b_add!#sVd!#VV-refl!}IgAeff_fp!vh$!#N%$!xeE3eff!$^Hb!tL%;sf!~n$conv!v:i6!x-$4!x#i6v_srli!#h#M7!#ySIz!#ySp!ttL!#5c$9!tIi5!#ole!#;E'!#ji%!u<N:!xSlandi!$$<=and!xqN:!xFn!tg$!|v`!$6Y%=s!s,$_probe8!#_'o7RtCells=no_image_asan!#}HY=ov_read!#:Q$!vh`3Mem3le8!skd8load_u6!#>Ui<!#:V%_goa!$M:87f_equal!y_i4v_or!#y2=or!{CN!#3@i6alu_o!#^+`!#yS/!srj7zr_word!$I^~!$I^&LR!$=<\6Common6StrFun?land_align_down!v%h<zb_lxor_ones".
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.StoreFast.lia3 ::= lia3_u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.

Section CANSEC1. Context {rc : runConstT}.
(* the run returns to ra with every callee-saved register, sp and a0 kept; memory changes only in the stack window
   below sp and in [dst, dst + n), which ends holding src's bytes; src's bytes are still there *)
Definition amemcpy_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (src : list byte) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 2240, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at asegs m' (bv_unsigned a1) src.

Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (src junk : list byte) (RLO1 RHI1 RLO2 RHI2 : Z).
  Notation D := (bv_unsigned a0).
  Notation S := (bv_unsigned a1).
  Notation n := (bv_unsigned a2).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2240)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis LAY : rt_layout m.
  (* replace_intrin_cached's .got slot and the flag (1), and REAL(memcpy) *)
  Hypothesis FG1 : ro_cells asegs m AddrAU.a___asan_memcpy_1 [C8 (Z_to_bv 64 AddrAU.d__ZN6__asan21replace_intrin_cachedE)].
  Hypothesis FG2 : ro_cells asegs m AddrAU.d__ZN6__asan21replace_intrin_cachedE [C1 (Z_to_bv 8 1)].
  Hypothesis REAL : ro_cells asegs m AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy)].
  Hypothesis SRC : bytes_at asegs m S src.
  Hypothesis LEN : length src = Z.to_nat n.
  Hypothesis DST : rw_cells asegs m D [CB (Z.to_nat n) junk].
  Hypothesis SEP : (S + n <= D \/ D + n <= S)%Z.
  Hypothesis SEPS : (S + n <= bv_unsigned sp - 2240 \/ bv_unsigned sp <= S)%Z.
  Hypothesis SEPD : (D + n <= lo \/ bv_unsigned sp <= D)%Z.
  Hypothesis APPS : app_blk S (S + n).
  Hypothesis APPD : app_blk D (D + n).
  Hypothesis USRC : unpoisoned m S (S + n).
  Hypothesis UDST : unpoisoned m D (D + n).
  Hypothesis NSZ : (n <= 2^40)%Z.
  Hypothesis R1 : (RLO1 <= S /\ S + n <= RHI1 /\ RLO1 mod 64 = 0 /\ RHI1 mod 64 = 0 /\ 0 <= RLO1 /\ RHI1 <= KEND)%Z.
  Hypothesis R2 : (RLO2 <= D /\ D + n <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z.
  Hypothesis WR1 : wr_at asegs m (shad RLO1) (shad RHI1 - shad RLO1).
  Hypothesis WR2 : wr_at asegs m (shad RLO2) (shad RHI2 - shad RLO2).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RS : rng RNG S n.
  Hypothesis RD : rng RNG D n.
  Hypothesis RSH1 : rng RNG (shad RLO1) (shad RHI1 - shad RLO1).
  Hypothesis RSH2 : rng RNG (shad RLO2) (shad RHI2 - shad RLO2).

  Notation POST := (amemcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src lo m).

  Definition INV (mc : word -> option byte) : Prop :=
    rw_cells asegs mc (bv_unsigned sp + -72) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk asegs mc lo (bv_unsigned sp + -2144)
    /\ stk asegs mc (bv_unsigned sp + -2144) (bv_unsigned sp + -72)
    /\ munch [(bv_unsigned sp + -2240, bv_unsigned sp)]%Z m mc
    /\ wmono asegs m mc /\ mem_inv asegs mc
    /\ rt_got mc /\ rt_shbase mc /\ rt_layout mc /\ ro_cells asegs mc AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy)]
    /\ unpoisoned mc S (S + n) /\ unpoisoned mc D (D + n)
    /\ wr_at asegs mc (shad RLO1) (shad RHI1 - shad RLO1) /\ wr_at asegs mc (shad RLO2) (shad RHI2 - shad RLO2).

  Definition BND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2240 /\ KHIGH <= lo /\ 0 <= n < 2^64 /\ n <= 2^40
     /\ 0 <= S /\ S + n + 8 <= KEND /\ 0 <= D /\ D + n + 8 <= KEND
     /\ 2147450880 <= shad RLO1 /\ shad RLO1 <= shad S /\ shad (S + n - 1) + 1 <= shad RHI1 /\ shad RHI1 <= KHIGH
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= KHIGH
     /\ 0 <= Z.shiftr S 3 < 2^44 /\ -1 <= Z.shiftr (S + n + -1) 3 < 2^44
     /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ shad RLO1 mod 8 = 0 /\ shad RHI1 mod 8 = 0 /\ shad RLO2 mod 8 = 0 /\ shad RHI2 mod 8 = 0
     /\ RLO1 <= S /\ S + n <= RHI1 /\ RLO2 <= D /\ D + n <= RHI2
     /\ RLO1 mod 64 = 0 /\ RHI1 mod 64 = 0 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0)%Z.

  Lemma BND_ok : BND.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AMemcpyW ()) [] "#'urp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3p'4g0000g000cS10g001AS11Q!s%1g001fS12O1O1S13O1S14O1S15O1S16O1S17O1S18p,2a2O2g002KS19g002fS1:g003BS1;g003`S1<Q!sP+S1=O2S1>g004JS1?Q1=g004fQ18O1O2O2p,2STQ19Q1:Q1;p,2loO2S1@!s9'!sr&spO2S1Ag005OS1Bg005lS1C!u4$!u+&DQ1CQ!tv%EO2S1F!tv$6JS1G!ss%!t'$f0O2Q1?f0Q1AO2O2Q!u<$6hS1Hg007AS1Ig007[g008=Q10Q14!t,%JO1S1Kg008`g009]S1Lp,1mg00;5S1Mf1O1O3g00<9S1NQ1JO1O3O1g00<[Q1J!s%$IQ!sg$=5Q!sb%Q1Mf2!s]&>:Q1Jf0O2O3i201bpB0120!v@$B1000i211apB1121O2S1O!u0$Q1@Q1O!s/'!uZ+g00>\S1PQ1AQ!vB&!x\3?9S1QQ1Q!uU$S1RO1S1SO1!s$/S1TO!x0$U!t%%g00?^S1V!wj&!s;$9Q1>Q!xD$Q1FO2S1WO2S1X!x''=Q1BQ!w_&!tM+Q!w{/YO1S1ZO1S1[O1S1\O1S1]O2S1^O2S1_!y/+!xw+a!uu$`O2S1a!tf+@iS1bQ1bQ1`Q!z/%c!tB$!uR$dO2S1eg00AFS1fO2S1g!s}60O2S1hO2S1i!sD'!sx%h!sx&jQ!sp%kQ!sk%l!sM'!w#6!s%@Q!s%O!vE&mO1S1nO1S1o!wk1!s$KS1pg00BPS1qp,4RL!s<$2!u9'!s:,Q1qQ1`O1S1r!sE,b!s<$PQ!vt&2O!wJ$sO1S1t!s8,!sm&HI!t%$S1u!t+0!s=$Q1V!s|,p!tF+!sw&v!t]22!t]&hO1S1wO2S1x!t`4j!t`/yO1S1z!t`6!sF&{!t`22!t`/!y$&g00C]S1|!ya$C!wJ/}O2S1~O2!{V$~!{@4QQ!{3$20O1S21O1S22O1S23O2S24!|W$25!t7+g00D=S26!t'$Q1|!uH$cQ!s7&O2S27Q!t?$28!t?%28Q!sl'9!t}/!sb$h!sR&:!sR&:!sR+;!sR,!t;2j!t;/<!sg&=!sg&=!sg+>!sd$IQ1Gg00D[S2?!yD1dO2Q1;O3!sM+Q!sH+!x`&!sH>!xQ&!sj@!sH5:!tM&Q!~d$2!#8x'c!tC'2S2A!sP/2Q!~7$2B!sP'j!t%'2S2C!tD/!t$+EO2S2D!tB$S2E!sI3HI!sI'F!sI&G!sl52!sI&H!sI&I!si2!sF'J!sF&KO2!s$/S2LO2S2MO2S2NO2S2O!sF1!s$AS2Pf0!#8l$p,4APPS!ur'`Q1cO2S2Qg00E;S2R!s?$a!sB$eg00EUS2SO2!}],V!w-$Q1g!s~%T!s@%2QQ2TQ!t4$!s1$!t4%D!s['hQ1jO2S2UQ!t/&i!s=$kQ!t&4hO2Q1l!t&%!}A&2UQ2V!t&&UQ2Vp,2R1!s?$!xZ$!xK%!w\%!w?&!#>y$!zS%2!xf&!wk$!#7BR!s%q7O1S2W!#7,/2XO1!s$gS2Y!x^/p,2R!vZ%!{K$!{<%2I!s+$K!vA22!vA-2Q!sn1g00F_S2ZQ1GQ1bg00G=S2[g00HLS2\!|,+dO2S2]O2S2^Q!#B<%!}=%!#>i%!#;[~!s%$!veeS2_!#EC&2`!u+$!#@D$!#?Y$!#?A%Q1e!v?$S2!s7%!#>Y'k!s=&b!s7'pf0O2S2c!s6%f0Q!#<-'!#;M62_O2S2d!s@$!#;<$!#:x$!#:?6!sR%eQ19Q!#97$!#8O$!#8%$!#7F,Q2?f0!#6%+S2fQ!#3:Pi221zpB0122Q!xp'Q2[Q2\Q1`!xb&gO2S2h!xb6!vb;!vW/!vL-Q2^O2S2!vn'2^!#He$!vM'!v9;!u}IQ2^!u~/j!u~:S2k!s=7O2O2!u|:s!u|&lO2S2m!u|`!uq-Q2hO2S2n!s7&1bf0!#@c,2o!#B60Q!u+R!#5a'!u0$pO2S2q!u0f!t}-Q2m!t~/r!x9+:f0!z|&s!s6$!x=R2j!s+$fQ2N!uh;!s$9!u~<LO2!u~&tO2S2u!u~o2rQ2qO2S2!#FD&2q!us&w!sN$!~x-w!v>&!uzL!{?,q!{?/!vh$2fQ2M!v2E!s$1!{F:h!v<&yO2S2z!v<l!v1%!u~%!~\&uO2S2!#5D&2u!yI+!y,M!y]%!v7+u!v7/|!v16S2}O2!s$A!v4:y!v4&~O2S30!v4x!v%-Q2zO2S31!s7'o!#L30Q!u=Z!#EJ'dO2S32O2S33!uA~!u6+1bQ3!#4}-34!xZ'!~s%!xTG2|!s+$fQ2L!urC!s$5!v+0!#:i%!#Nx$}O2S35O2S36!v$~!v$+34Q33O2S37!s7'3!#3#$38!s7$!vM%;!#]6+24O2S39O2S3:Q!vCJ!{w+33!#ML,!vV,S3;O2S3<O2S3=O2!s$G!v_327Q!vT%>!vT~!vT%!vI%!v>1Q36!v?$Q36!#Q[&3?!sG,!#R3%!vd$!vZ%@Q!u`[1h!u`&A!u`~!u`5!uE6Q3>!uk&>!uk+B!sR$:Q3<O2!s$I!x84<!uV&C!uV~!uV;!u6%1!xD+A!uW&A!uW+D!sM$@Q3;O2!s$K!uY%g00HiS3E!#Kv-Q1H!|+&1d!#8u$3FO1S3G!s<%!sQ+bg00IJS3HQ1dQ2]O2!#Um-dO2S3IO2O3!#ek$g00IgS3J!t71?Q1;!sR&!#N:+Q3I!uX&I!sB$!#fV&g00JNS3L!si4!tt$2S3M!si$!s7$!si%:!si$;!si0K5S3N!si03F!~k']!ue$!sQ,[S3O!sQ93I!s>&!sU'!sc$G!t>$GQ3E!#I~&Q!vT'!s7$bQ!vK&g!vK$!#JK'3P!vG,Q3J!sc,!v3/P!v3&P!v30Q3L!sU,!uw/P!uw&P!uw0Q3N!sU,!un+g!un-Q3O!sH53PQ1`!ua,g!s:'!ua%s!ua3s!ua-l!ua&!#J0%3Q!ua2s!ua6Q!ua&Q!ua5s!ua6Q!ua&Q!ua5s!ua3l!ua3!sH33QQ1s!ua,l!s:'GQ!|4%!#J@&Q!{v/!s;$!ui+p!{q+!#Jm'3R!um0!so1!uq/R!uq&R!uq3!sY1!uu/R!uu&R!uu3!sY1!uy+p!uy1!sL93R!s>&!v%,p!s>%!v%,!#JC&!v%0!s;$!v%+t!~t-!#B1&S!v%4!so,!v%/S!v%&S!v%7!sY,!v%/S!v%&S!v%7!sY,!v%+t!v%5!sL53S!s>&!v%,t!s>%!{g'h!u}1!s7$!uy+y!{g&!#JQ%3T!{g2h!uq6T!uq&T!uq3!sU,!um/T!um&T!{g5h!ui3y!{g3!sH33TQ1h!ua,y!s:'!ua%y!ua3y!ua-~!ua&!#I~%3U!ua2y!ua6U!ua&U!ua5y!ua6U!ua&U!ua5y!ua3~!ua3!sH33UQ1y!ua,~!s:'!~J,!{G6!s;$!ui'32!~J-!{G'V!~J6!{G7V!uq&V!uq3!sY1!uu/V!uu&V!~J9!zy42!~J7!sL4V!s>&!sP,2!s>%!xd'`Q35O!#>W,35!s~$S3WO1S3X!xz'!#;%&35!#ER$!#;%$!#Ap$Y!#;%3!sy%?!v%$!sI$Z!v:-Y!v:&Y!sB$!#;41!s`'!tU%2S3[!vA&35!s`&:Q3Y!#;?6!s`$3W!u='6!#;?4!sH2Y!#;?-!#Lm$3Y!v5&!#IV%Q!uw+27!uw->!uw%!#I{'\!uw1!sc+!ul/\!uN&\!ul4!sU+!ua/\!ua&\!ua4!sU+!u?+>!ua2!sH5\Q27!sH,>!s:&!xp&h!ua2!#59'35!#Eh$!#59$!ua%]!#593!ua5]!ua&]!xO5h!ua6]!ua&]!#596!u?2A!#594!sH2]!#59-!#K{$3]!xD'<!xD3<!ua-C!xD&!#J/&^!xD2<!ua6^!ua&^!xD5<!ua6^!ua&^!xD5<!u?3C!xD3!sH4^Q2<!sH,C!s:&!xD&bQ1pf~O!#5<1!s>%p+01@O2S3_!#80,\Q3_!#4\%Q2?!s3,!uz/!s;&!#5B/2?!s{,AO2S3!#Fx&a!v:&a!#8M33!#FT5!sm/BO2S3b!sm&c!vR&c!vR4!sI&!#8e,\!sj,CO2S3d!sG%!vg1!s<'!s],!tI-DO2S3e!sG&e!s]+2\Q!s<'!sW2E!w%'!w>/p!s;&S3f!wA2fqO2S3g!w>1g!w>/g!w>2S3h!wA$!s>%S3i!wD8frO2S3!$0m%3k!wA&k!wA0S3l!wD$!sL'm!wG8fsO2S3n!sJ&o!wD&o!wD0S3p!wG$!sL'q!wJ5ftO2S3r!wG3S3s!wJ$!s?%S3t!wM5fuO2S3!#cR%3u!s`,v!vK$!s?%S3w!sZ0v!w8+x!wP$fQ3hQ3iQ3lQ3mQ3pQ3qQ3sQ3tQ3vQ!sb%!sP&!wz'b!|:9fcO2S3y!ww1y!ww/y!ww2!wt$!#AF5!tz+!tu$z!t}&{!wq&{!wq0!wn$!sI%!wk9eO2S3|!sj&}!wk&}!|15!sI%!we6fO2S3~!we3!wb$~!sZ3!tC'gO2S4!#v]%40!|'/!s<'!sT/hO2S4!#Tz&!#Jw+!$+d$!#W0,E!#?W$42O1S43!s<%!sQ+!w<%EQ!#|f,EO2S44O2Q2D!#K55!t,'!#V~$!sR$5!wJ-D!sB%2D!sB$!#Bw1!sd0!te$2S46!wD'E!sd&:!sd$!#KK6!sd&42!uQ&44Q!#KK5!sL32Dp!#Vo144!s>%!vU,!$0;&Q!v?/!#QQ,E!#u;-!uk$7O2Q2F!#QQ8!so$!v4/F!v4&F!v47!sY,!v%/F!v%&FQ!#QQ:!v%17Q!#QQ8!v%1Fp!#QQ147!s>%!yX/2!v%5!#QQ,E!#u>-!v%$8O2Q2H!#QQ8!v%4H!v%&H!y792!v%6H!v%&HQ!#QQ:!v%18Q!#QQ8!v%1Hp!#QQ148!s>%!y+/!v%6!#L3,E!#oZ-!v%$9O2Q2J!#L38!v%4J!v%&J!y+9!v%7J!v%&JQ!#L3:!v%19Q!#L38!v%1!tr'!v%,9!s>%!$<@$LAS4:!#o4&!~X'DO2S4;!uA&1}O2S4<Q3Z!sg%!sm&!sC&!sQ$=g00LiS4>g00MES4?!sw%f!zI$0000i232HapB0123Q4=Q4>!sf&35!u^'pB1!sC$!t[$23O2Q!tP+!s4$!ti%24!sV-!uD$!ss$!t@%23!t@,!t:6!sb0!t:,1]!t:/1]!u},^!t:>1]!t:@!sb0!t:-E!t:0E!t:,F!t:?E!t:AF!t:1p-0!s%;Q1G!s%~!s%Xg00MiS4@g00NIS4Ag00O5S4Bg00OaS4C!sI%PJS4D!s1%Q3S4E!sb$dO2S4Fg00Q\S4!sr&RES4HQ!s%~!s%~!s%/g00RdS4IO1O1S4J!s,%KO1S4!$MP$1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_!t/%`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4h!sU%iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O2S57O3Q!yW'SCS58!s1&lS5!#5Z$6Q2WO1O2S5:Q!yW$Q4yO2S5;!s_'Q!z3$Q4F!sE']O2S5<!sE+!sy$Q!st+14!st%=!sU'[O2S5>!st<RO2S5?O3!s?'!{=%EO2!sG'IO2S5@O3S5AO3!s$'Q4B!tM:!$%X$5B!se'HQ56O1S5CO2S5D!tU<zO2S5E!uK,<!sN'!sE%\O2S5F!t;'!t'+SO2S5G!te,g00TMS5H!t31!uI%CQ15!tj%I!tj,!{C$2S5JO3S5K!s]05IQ!um%L!tY1HQ5CO1S5MO2S5N!sB1TO2S5OQ5?O3S5P!tb+U9S5QO2O2O2S5RQ4@Q4AQ!tt,!sb%_O2S5S!s:1^O2S5T!v23!u|+!xE-5O!vq,!u,%U!wt-5QO2S5V!tH&!x&3BQ5N!w_<|O2!sB,!s9%bO2S5W!s:1aO2S5X!wg4QO2!tU,S5Y!tJ,!vl,MO1S5ZO2S5[!tf'X!to3!sT&`!t[$!vx'!va,5J!s/'@!s`:~O2S5\O3!s6'JO2S5]!v=-!wc%^!wc:cO2S5_!vU4X!v93OO2Q!w@'!w<&`!w<3!w$3HQ5ZO1S5!va$b!~63!~t'50O2S5c!wn<fO2S5d!sd3!~d+dO2S5e!sd<XO2S5fO3Q!~C@!~3/aO1S5gO2S5h!s|;5!|i$i!tb,d!vK1eO2S5j!t'4YO2S5k!tU-!xU,!}X'!}J6gO1S5lO2S5m!sB1!yp$nQ5fO3!x]4o!x]:hO2S5p!s:1!ub$q!uA3!xz,!v{,5nQ!}46r!}4=m!v`<3!}45kO2S5s!s:1jO2S5t!vh4W!}41u!vh-U!v_4lO1S5vO2S5w!to1!yZ'54O2O3S5x!sE't!u?3!ss&i!u'-5n!s/'f!#4O,J!te,!wZ0S5y!wX:!xH$z!vX4t!v<3U!}75{!sy:oO2!u7:mO2S5|!t%3KO2S5}!s:1L!t=&S5~!tB/60!tB:nO2S61!tE'|!s/'O!sL1PO2S6!u>,!s|+3!s|:r!u@<pO2S64O3Q!tn%!sn&5!sn:q!sn+64!ti36!t1+}!uh%66!tl27!s|:u!tl<sO2S68!w-3MO2S69Q!t-'!t+&:!t+:tO2S6;!ts'8!sC1NO2S6<!y#26=!sq:x!tw<vO2S6!#<[+69!sy3?!sy:wO2S6!#:2&6>!s/'<!uT3A!~{=7!~{5!#DK,5F!s/'>!sZ-?O!|h,!sy,D!sn3!ts&{O2S6B!#914!#Bn-T!tf4FO3Q!#BZ-!t7-N!sp3!t+/S!sp4!#FJ,!#@T-]O3S6C!t/-!#4l+]!s/'J!#Cj33O1O2Q5@!v}0D!#8?%6E!w-,!#?s-!#?`'!tL,\!v-5!vM&}!#55-e!uD4WO3!wG;b!w$4!t4-j!sp4_!sC,GQ!v$0!uG,F!yO=b!yO6c!t>6e!sZ-f!u-8h!sn3!v$%5!tP$G!yO6!#>2,q!tf4jO3Q!#=v/!t7,m!sp3!t+/p!sp4!#@},n!v?;H!x`-u!t9-w!uJ:5O2S6I!t#,!#;4'|!tM4sO3!vP:!y@&HQ5v!zM$!uL3!t-,!#8[+!s}+z!tK,k!uL;J!uL&!s/,!u^'!y$+!{R+!#3c'!#4T'!#5X'!#6T'!#7c'!#8j'!#9c'!#:j+!#<7'!#=;'!#@b&!#B#+!#Fl&!#Gp+!#K<&!#Lg+R!sA4^!se4o!t14y!tU3!tg+!ty,!u3+!uE+!uW'!wa+!#8z-6<O!#3^0@Q5JO!#?s'6K!sl'!#8,3!#7z4!#@w'!xj&VO2Q!#;i3L!sw'!wb+!wt+!x-+!xIPL!tp3!u&,!xI~!xI5g00UeS6MQ4AO1!zp,!s$~!s$^g00VES6N!t{$g00VeS6O!x;$!s+9g00WCS6PQ1GfPO2f@Q!s2%`O2O4f8!sQ'!s:$XO2fHg00WaS6QQ1GO1O4O4f4!s|1!sQ$TO2fDQ!sL+f<!sD0\O2fL!sD,!sl$2!tp7!sT$RO2fB!sr-:!sD0ZO2fJ!sr/f6!sj6VO2fF!sj->!sD0^O2fN!t^1O4f1!vR;!s\&QO2fA!s2&a!vM$9!sF0YO2fI!th05!sl6UO2fE!th-=!sD0]O2fM!vH23!t`<SO2fC!sr-;!sD0[O2fK!t^07!sj6WO2fG!sj-?!sD0_O2fO!vH3O4g00X?S6R!s=$g00X]S6Sg00YAS6T!s;'YlS6Ug00ZKS6VQ6Vg00ZkS6WQ6SQ!sL&Q6UQ!sB$Q6Wg00[KS6X!sB;oS6Y!{#%\ZS6!$d:$;O2S6[g00]=S6\Q!s<&EO2S6]!tt$]dS6^O7S6_Q1NQ6V!tg$^DS6`!t57Q!tL9Q!tG$Q!t7$^hS6ag00_OS6b!t<$!%:\$mO1S6cO1O2S6dO4Q6^O7g00`2S6e!sz7fcO6O7O8!te'!v3:!vJ=`VS6f!u;V]g00a:S6gQ6[!tv&O6S6h!tW,!se@!uj/!$}|$!%5c$6iO1S6j!uw%kQ6gg00aaS6l!wy%bDS6m!tN%!sj06jO1S6nO1O2O3Q6dO3!tb'!v8ZQ!xX,Q!xSYQ6a!tq'1Q!xA'o!te&Q!x<:d!x<_Q!wDQ6nO2S6pQ6gQ!v}$Q!vx31Q!vp,o!vp~!vpVQQ1QQ!yB%q!vx%r!vxBe!vx~!vx31QQ20O1S6sO2S6t!w$=QQ6s!w$'r!zr~!zrY!vx&u!vxBf!vx~!vx32!t`$v!zr@!vp+u!vpf!vNC!#8{'dO2S6w!t>&S6x!{RpZO1S6yO2S6z!wS+!sf@z!th$!t]'!uw_!#8jVwQ!#8e2{!xSJ!xB%!vp%pO2S6|!#4[&qO2S6}O3S6~!xl4w!}--1!xl'z!xlf!x4n[O2S70!x+H70!x+l!w>Q!w3'1ZO2S71O3S72!w3<22!w-$70!w-~!w-V!%=_$3O1S7!s'$4O2S75!w>I5!w>~!w>G73O2S76O3S77!{K?6y!{K&75!wC~!wCV1Q!w;%8O2S79!w;I9!w;~!w;G6iO2S7:O3S7;!w;=1!w;-9!#9N~!#9N&g00bgS7<!s7$!#5g$DO2S7!%aq$!#GV&O3S7>!#9k&7?!|Up[O1O2S7@!x5I@Q6\Q!tZ+!#9h~!#9h57>!#9h27A!x{P!s+%!uq%YO2S7B!v#-!$15$7CO3S7D!wS&!$1M+7EO3!yN37>!se'RO2S7FO3Q7@!yLe!xOo\O2S7G!xJIG!xJk!w\K7B!vp=5O2S7HO3Q7G!vp~!vpVQQ7!$8v$7I!vuII!vu~!vu8!{S63O2S7JQ!{C%KQ!{3AnO2S7LO3Q7I!wA~!wAV1!wA+M!wAIM!{8~!{89J!vu<6cO2S7NO3Q7M!#B&~!#B&V78!vu%O!vuIO!#=b~!#=b7k!#=I6}O3Q7O!#AQ~!#AQW!vj&P!vj+!#SV8g!#SV`!vXIg00cJS7Q!w}$!#:s&!%Gt+7R!~f5!#AC'6jO2S7SO3Q7P!w'~!w',!vF9hO6!wFB!w@%SO2S7T!zX~!zX8!#:a4!#MP+0O2S7UO3Q7T!zc~!zcX1R!xn%V!~OIV!~O~!~O9!#c64wQ71O3Q7V!#Q?~!#Q?W!$M2$7W!vjIW!vj~!vj9t!vj76O3Q7W!vj~!vjV6O2S7X!#66Ai!#66~!#66&Q!#61%KQ!#5y?14O2S7YO3Q7X!#5y~!#5yAj!#5yIoO2S7Z!#5y~!#5y7J!v^=mO2S7[O3Q7Z!#5y~!#5yWn!~5%\!~5I\!~5~!~59v!~57:O3Q7\!vjO!vHWpQ6aQ7B!t3&S7]!smX7D!w7$k!sm+^!t\Yo!#Ul/S7_!smYd!sm2`!y\_p!yLH6k!sS$!#Vi$YO2S7a!yW,!s$&!x/xv!x/$J!ub+b!x/YK!u5$t!sm+c!t\Yu!w@2d!smYr!sm2e!x/_v!x/It!vg$!w|Tg00cmS7f!x@m[!}I2g!sVBl!}8'wO3S7h!uj$|!u=+!tRY!{-%_O2S7i!t]0!y]Bh!vc0S7j!{^H!sy@B!sy$D!tN'!srB!wOu!|i,k!wOHK!wO&l!wOg!wD&J!wDIl!wD2m!#3|{!v9%C!t8+n!#@_:kO6!xocC!t:$<!s2$!#jk$\O1!#;^'S7o!t,a!w$$!#>j%2O2S7!#8?&S7q!t$a!#<J$Q!vO$!#?r'!%wb$!#Tm%TO2!u?-r!#A'e!u4+!sj;7r!s@<q!tF<!sW:n!x$E\!x$-8!#@[+!tm=o!s@<k!s@<m!s@<g!s@<j!w'Y|!w'$;!w'B!v5A;!z0$!#Cu$|Q7[!v5+!taY!#gJ-|Q!#L2$RO3!tw$7!tw`7!sj$i!tl`!vO%2!tV`2!vO1U!vOqS!vO-6~!t$`~!vOI!t%W!~<%N!#8WHN!}/10Q22!#yq$s!}7D!wgXE!tk$L!tkIL!tk$!tXy!vE&H!tXIH!tX~!v2&F!tXIF!tXK!sl@9!#G]/!sjY5!sjf0!sje6z!sjH!#L]<!#L0<!#RB<!#Qm<!#L7<!#Kb<7_Q7`!#Jh-!s$X8!s$~!s$$g00dQ!u7,WO2S7tg00e3f0f2g00eeS7ug00f?S7vg00f_S7wO2Q1IQ!s6$g?f0f2O2Q7wO3dg00gkQ1GQ1;f1O3O4S7xi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!&'W$8i294__x3!s4$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?i2@5__x1!%C$$@i2A!s5$!t\%Ai2B!s5$!t]%Bi2C!s5$!t^%Ci2D!s5$!t_%Di2E!s5$!t`%Ei2F!s5$!ta%Fi2G!s5$!tb%Gi2H!s5$!tc%Hi2I!s5$!td%Ii2J5__x2!td%Ji2K!s5$!td%Ki2L!s5$!td%Li2M!s5$!td%Mi2N!s5$!td%Ni2O!s5$!td%Oi2P!s5$!td%Pi2Q!s5$!td%Qi2R!s5$!td%Ri2S!s5$!td%Si2T5__x3!td%Ti2U!s5$!td%Ui2V!s5$!td%Vi2W!s5$!td%Wi2X!s5$!td%Xi2Y!s5$!td%Yi2Z!s5$!td%Zi2[!s5$!td%[i2\!s5$!td%\i2]!s5$!td%]i2^5__x4!td%^i2_!s5$!td%_i2`!s5$!td%`i2a!s5$!td%ai2b!s5$!td%bi2c!s5$!td%ci2d!s5$!td%di2e!s5$!td%ei2f!s5$!td%fi2g!s5$!td%gi2h4__p!tT%hi2i4__p!tS%ii2j4__p!tR%ji2k4__p!tQ%ki2l4__p!tP%li2m4__p!tO%mi2n4__p!tN%ni2o4__p!tM%oi2p4__p!tL%p!%Jj~!%Jjt!%T1-fMO2S7yfb!%SO'42g00hJS7z!s7%S7{!%S'$fJ!%UK'fbO2fNO!%S4,!sx-NO2S7|fe!sx+!sg+K!sg,cO2fO!sg:OO2S7}fh!sg5L!sg,dO2fP!sg:PO2S7~fk!sg5M!sg,eO2f!&2m/KQ19Q7yQ1?fM!%dX1FQ!v++80!%V1%!%b`$FO2S8!&15+ff!v72!s|&|Q1?fN!s|1!sp2EO2S8!%~[+fg!v@2!sp&}Q1?fO!sp:!tX/h!v?2!sf&~Q1?fP!sf;!tN-i!v>3!%tC+fiO2Q1?fi!%tA1W!vE-3!uS-bfFfDO2!$=|+!t4&35fRO2fj!t4:j!t4%j!t41!t$'fH!sl,SO2fk!sl:!%ng$fk!sl9!tn&IfH!tn9TO2fl!t$:l!t$%l!tn:K!sl,UO2fm!wR4!sl%m!sl%m!wY9fb!wX,VO2fn!sl:nO2S84!%uw%!xE31PQ1bfPfNO2!&vs-!s~'WO2fo!s~3p+01DQ1?fo!tg:R!sg,XO2fp!tg:pO2S85Q1?fp!so:!%tX+fYO2fq!so:q!vF%q!sl:!&5K+fZO2fr!sl:rO2p+01K!vC;WfV!vC9[O2fs!vC7NQ1?fs!td:Y!sg,\O2ft!td:t!uR%t!sl:m!sl,]O2fu!sl-!si$fof\O!&~D+f\!uy$p!s9&!si$s!%oh$86!s9,!&9u$S87!tV,!%w1$fp!&n+1!t4&n!t43[!yO%!sy,r!sy&8Q19Q!t:%84!to$!sx3!&su%!tD$!&$A%!}@%^!t3%dO2S89Q1p!tN,Q2_!sQ'89!sv+Q1:f_Q1bf_f]!t$4_O2S8:!t',!sg&!t'$;!t'4!sT$<!t-$;!t--9Q8:p+01W!t;%`Q1^O2Q!sO$f`Q1Pfa!#bI$!v9+;fa!vR+aQ1Pfb!sG12_!sG+!sW'cO!xo$cQ1F!w7-c!t9%!sL+d!s3,!uE$dfcO2S8=!%uW$2Y!sR/e!sR2e!sR%>!sR5pQ3~!s4+3~Q40!sa/41!{t11pfiO2S8?!sK+8?Q2_!su/!sL%jO2S8@!sL,@!s>&k!vI/!'11$p!#6I$!t52mO2S8A!sg,A!t5,!ym%?fn!&Q;%Q1!&VV2!zU$?fo!sG1!#47&!s\;!#3j'!sG,!{20!|9%!{Q$u!{Q$!sf%fv!wa-8=f!&g_&:fx!wN-8>fy!s3&!sh$z!sh,!s6${!s62|!s6&!s3$}!s3$O2!s$a!#3;$!s+~!s+~!s+~!s+5127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!'?f$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$pf0Q1W!#4Q$p+0!'5L%p+02!&'L&!s@&1\!s@'1!&Hj$Q!#Gg$!%rj$fG!s0+@!s0+9!s0$f:fAfHfOfVf]fdfkfqfxp+01@p+01Gp+01N!s{$!t2$p+01cp+01j!tQ$!t`$p+02?f9f@fGf!%yJ&!%{n%!s4%1!s4%1fUf\fcfjfrfyp+01Ap+01Hp+01Op+01Vp+01]p+01dp+01kp+022p+029p+02@Q1hQ1`Q1=Q1A!'F/$>f?fEfFfLfMfSfTfZf[fafbfhfifofpfvfwf}f~p+01Ep+01Fp+01Lp+01Mp+01Sp+01Tp+01Zp+01[p+01ap+01bp+01hp+01ip+01op+020p+026p+027p+02=p+02>p+02Dp+02Ep+02Fp+02Gp+02Hp+02Ip+02Mp+02Wp,3NSZp,3KLOp,2LOp$1[i2q7__arithpB212qi2r7__sat99!s7$ri2s8!s7$100!s8$si2t!s8'1!s8$ti2u!s8'2!s8$ui2v!s8'3!s8$vi2w!s8'4!s8$wi2x!s8'5!s8$xi2y!s8'6!s8$yi2z3r18!s3$zi2{3q!s3&{i2|3H9!s3%|i2}3H97!s3$}i2~3H9!sg%~i303H9!t-$30i313H9!tM$31i323r1!sZ$32i333q!s3&3i343H9!u-$34i353H9!uM$35i363H9!ul$36i373H9!v3$37i383H8!vR$38i393r1!tP$39i3:3q!s3&:i3;3H8!u+$3;i3<3H8!tC%<i3=3H8!sM%=i3>3H8!u+%>i3?3H8!u+%?i3@3r1!s@%@i3A3q!s3&Ai3B3H8!u+%Bi3C3H8!u+%Ci3D3H8!u+%Di3E3H8!u+%Ei3F3H7!u+%Fi3G3r1!t6%Gi3H3q!s3&Hi3I3H7!u+%Ii3J3H7!u+%Ji3K3H7!u+%Ki3L3H7!t]%Li3M3H7!sg%Mi3N3r1!tj%Ni3O3q!s3&Oi3P3H7!s3%Pi3Q3H7!u+%Qi3R3H7!u+%Ri3S3H7!u+%Si3T3H6!u+%Ti3U3r1!sZ%Ui3V3q!s3&Vi3W3H6!u+%Wi3X3H6!u+%Xi3Y3H6!u+%Yi3Z3H6!u+%Zi3[3H6!u+%[i3\3r1!tP%\i3]3q!s3&]i3^3H6!u+%^i3_3H6!tC%_i3`3H6!sM%`i3a3H6!u+%ai3b3H5!u+%bi3c3r1!s@%ci3d3q!s3&di3e3H5!u+%ei3f3H5!u+%fi3g3H5!u+%gi3h3H5!u+%hi3i3H5!u+%ii3j2r!t5%ji3k2q!s2%ki3l3H5!u&%li3m3H5!u&%mi3n3H5!u&%ni3o3H5!t[%oi3p3H4!sg%pi3q2r!tg%qi3r2q!s2%ri3s3H4!s3%si3t3H4!u$%ti3u3H4!u$%ui3v3H4!u$%vi3w3H4!u$%wi3x2r!sY%xi3y2q!s2%yi3z3H4!u$%zi3{3H4!u$%{i3|3H4!u$%|i3}3H4!u$%}i3~3H3!u$%~i402r!tM$40i412q!s2%1i423H3!u$$42i433H3!tA$43i443H3!sM%4i453H3!u$$45i463H3!u$$46i472r!s?%7i482q!s2%8i493H3!u$$49i4:3H3!u$$4:i4;3H3!u$$4;i4<3H3!u$$4<i4=3H2!u$$4=i4>2r!t3%>i4?2q!s2%?i4@3H2!u$%@i4A3H2!u$%Ai4B3H2!u$%Bi4C3H2!t[%Ci4D3H2!sg%Di4E2r!tg%Ei4F2q!s2%Fi4G3H2!s3%Gi4H3H2!u$%Hi4I3H2!u$%Ii4J3H2!u$%Ji4K3H1!u$%Ki4L2r!sY%Li4M2q!s2%Mi4N3H!#7S$4Ni4O3H!#6]$4Oi4P3H!#5g$4Pi4Q3H!#4q$4Qi4R3H!#3{$4Ri4S2r!tM%Si4T2q!s2%Ti4U3H!#3E$4Ui4V3H!~O%4Vi4W3H!}Y%4Wi4X3H!|c%4Xi4Y2H!u#%Yi4Z2r!s>%Zi4[2q!s2%[i4\2H!t~%\i4]2H!t}%]i4^2H!t|%^i4_2H!t{%_i4`2H!tz%`i4a1r!s1$ai4b1q!s1$bi4c2H!tw%ci4d2H!tv%di4e2H!tu%ei4f2H!tP%fi4g1H!s1$!'XQ$!&x~~!&x~7!&xc$!#Ms/!&Wd$1?Q3C!#Mu&!&y$NeQ2=g00hgS8BQ2<Q1}g00iPS8!'O?$!']4'BQ1Dg00j7S8DQ18O1S8EO2S8FO2S8GO2Q1Xg00jUQ1>Q8G!s_2Q1Gf0i4h1xpB014hQ1EO1S8HO2S8IO2g00k>!sY$>Q7up-0Q1>O2Q1I!s1%Q1>O3eO3g00kdS8J!#k7&?!s}$!sx'?!s=%g00lIQ1?f1f0O2O1i4i1y!sJ$i!sP'=Q1=Q7!':\$=O2S8KQ8FQ8Ig00lgQ!#lH5B!t70!s19B!sS&!s~$g00mM!t^+n0Q1B!t^&4O2i4j1m!s]$ji4k1n!s1$k!vD$D!te'DO2Q8EQ8Hg00nTS8Lg00o9S8M!td,8DQ8D!t\:8M!so&8Df0O1O2!sI'8Q1E!t2'EO2O<OBO<O6fAO4Q1XQ8CQ1Ig00oWS8Ng0106Q1Jp,3srcO2S8Og010VS8PQ1=O1S8Q!#SM&g0116S8RQ8OO1S8Sg011VS8TQ1;!w%&UO3S8VQ8JQ8N!tL$IQ8NO1Q8R!sh%O1Q8NQ!tC$2!#gi&8Rf1!sI$!u:$!s<$8N!vf$3g012P!vq&3!xL08OQ8S!ut'SO2Q8Q!s1$TQ!'2z$!sM%S8W!u:$Q8L!sD$N!vs'P!ve0RQ8Wg0133!yK&8KO<O<p,3LENO4Q8Vg013`!ul$!#Mx$!tA$g014E!uq'!#^v&?!s7+!uS&UQ1=O3!#Wl'1=Q1;!sD0!#W>%!s2$GQ!%_G%Q!%]R%!%Vc&Q!%VT%!$3#F!$B]%}O!$:6'7tQ7xpB21!#9{$!#:6$26Q4<f!#Ji$qi4l3z!#7e%l!s+$Vi4m4cst!#6L$mi4n4LEN!#5w$ni4o3Rn!s3%oS8XO3O6Q2:Q8BQ1hQ1}Q!s9'8Q8BQ27!s9-1~!sL$`!s9/!'=P+g014gS8Y!s7+O6Q1zQ8YQ1y!s3%w!s3$h!s3%!'^],!sZ%!'dS$6!'PT/!st'1!s@%t!sg$s!s3%r!s3$`!st0!sZ,!&@S$6i4p3R2'!ud$pi4q3R1!s3%qQ2Pei4r2AD!ya$ri4s3LE!s3%s!zv%n201100001012!s/$!#N}%1i4t2AS!sR$ti4u3LE!s3%u!s_Ev2_H!sR$vi4w2L!{/%w!s^=i4x1s!u%$xi4y2Rn!s2$yg0165eo").
Qed.

  Ltac acc_facts B ::= pose proof BND_ok as B; unfold BND, KHIGH, KEND in B.

  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2240 /\ 17594333495296 <= lo /\ 0 <= n < 2^64 /\ 0 <= S /\ S + n + 8 <= 2^47 /\ 0 <= D /\ D + n + 8 <= 2^47
     /\ 0 <= Z.shiftr S 3 < 2^44 /\ -1 <= Z.shiftr (S + n + -1) 3 < 2^44 /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ 2147450880 <= shad RLO1 /\ shad RLO1 <= shad S /\ shad (S + n - 1) + 1 <= shad RHI1 /\ shad RHI1 <= 17594333495296
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= 17594333495296)%Z.
  Lemma BL_ok : BL. Proof. pose proof BND_ok as B. unfold BND, KHIGH, KEND in B. unfold BL. lia. Qed.

  Ltac inv_open H :=
    destruct H as (FR & ST1 & STP & MU1 & WM1 & MI1 & GOT1 & SHB1 & LAY1 & REAL1 & US1 & UD1 & WR11 & WR21).

  Ltac prep IV :=
    pose proof IV as IV0; inv_open IV;
    let B := fresh "BL" in pose proof BL_ok as B; unfold BL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2240) 2240) by (eapply rng_sub'; [exact RSTK| lia]);
    change (?P) with (sf_hide P) in SRC; change (?P) with (sf_hide P) in DST;
    change (?P) with (sf_hide P) in SEP; change (?P) with (sf_hide P) in SEPS; change (?P) with (sf_hide P) in SEPD;
    change (?P) with (sf_hide P) in R1; change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO; change (?P) with (sf_hide P) in NSZ.

  Lemma inv_of : forall mc,
    rw_cells asegs mc (bv_unsigned sp + -72) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk asegs mc lo (bv_unsigned sp + -2144) ->
    stk asegs mc (bv_unsigned sp + -2144) (bv_unsigned sp + -72) ->
    munch [(bv_unsigned sp + -2240, bv_unsigned sp)]%Z m mc -> wmono asegs m mc -> mem_inv asegs mc ->
    rt_got mc -> rt_shbase mc -> rt_layout mc -> ro_cells asegs mc AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy)] ->
    INV mc.
  Proof.
    intros mc FR ST1 STP MU1 WM1 MI1 G1 G3 G5 G6. pose proof BND_ok as B. unfold BND, KHIGH, KEND in B.
    split; [exact FR|]. repeat (split; [assumption|]).
    assert (SS : forall lo' hi', (0 <= lo' -> hi' + 8 <= 2^47 -> shad (hi' - 1) + 1 <= 17594333495296)%Z).
    { intros lo' hi' H1 H2. rewrite shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia. }
    split. { eapply unpoisoned_munch; [exact USRC | exact MU1 |]. cbn [disjoint_from]. pose proof (SS S (S + n)%Z). lia. }
    split. { eapply unpoisoned_munch; [exact UDST | exact MU1 |]. cbn [disjoint_from]. pose proof (SS D (D + n)%Z). lia. }
    split; eapply wr_at_transport; eassumption.
  Qed.

  (* [a1115]: REAL(memcpy), then the epilogue *)
  Lemma LX : forall mc x1 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31,
    INV mc ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f___asan_memcpy + 0xf0))) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV. prep IV.
    assert (SRC1 : bytes_at asegs mc S src).
    { unfold sf_hide in *. eapply bytes_at_transport; [exact SRC | exact MU1 |]. rewrite LEN. cbn [disjoint_from]. lia. }
    assert (DST1 : rw_cells asegs mc D [CB (Z.to_nat n) junk]).
    { unfold sf_hide in *. eapply rw_cells_transport; [exact DST | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize Nat.add]. lia. }
    zstep. zstep. zstep.
    unfold sf_hide in SEPD.
    apply (munch_weaken _ [(bv_unsigned sp + -2240, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z) in MU1.
    2:{ unfold sub_fp; cbn [outside]; intros; lia. }
    clear GOT1 SHB1 LAY1 REAL1 WR11 WR21.
    call memcpy_spec; [exact SRC1 | exact LEN | exact DST1 | unfold sf_hide in SEP; exact SEP | exact MI1 |].
    do 12 zstep.
    pose proof (stk_merge asegs _ _ _ _ ST1 STP ltac:(lia)) as ST1'. clear ST1 STP.
    release_frame FR ST1' (bv_unsigned sp). finish.
  Qed.

  (* [a1115]: dst's byte loop *)
  Lemma LWL : forall mc (k : nat) (c : Z) x1 x5 x6 x7 x9 x16 x17 x18 x21 x23 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    Z.to_nat (shad (D + n - 1) - c) = k -> (shad D <= c < shad (D + n - 1))%Z ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (D + n + -1) 3)) (Z_to_bv 64 0) x16 x17
               x18 (Z_to_bv 64 (D + n + -1)) (Z_to_bv 64 (bv_unsigned sp + -2144)) x21 (Z_to_bv 64 (n + -65)) x23
               s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f___asan_memcpy + 0x418))) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV N1 Hk Hc. prep IV.
    revert c x16 Hk Hc. induction k as [|k IH]; intros c x16 Hk Hc; [exfalso; lia|].
    assert (SL : (shad (D + n - 1) = 2147450880 + Z.shiftr (D + n + -1) 3)%Z) by (unfold shad, ASHOFF; f_equal; f_equal; lia).
    pose proof (unpoisoned_full_rd asegs mc D (D + n) c UD1 ltac:(lia)
                  ltac:(rewrite !shad_div in Hc; unfold ASHOFF in *; Z.div_mod_to_equations; lia)) as RDc.
    zstep. cbv beta. zsimp. zstep. zstep. fold_lits. zstep. if_cases K; zify_cond K.
    - apply IH; lia.
    - zstep. zstep. if_cases K'; zify_cond K'. 2:{ exfalso. clear - K'. cbv in K'. lia. }
      eapply LX; eassumption.
  Qed.

  (* [a1115]: dst's byte check *)
  Lemma LWS : forall mc x1 x5 x6 x7 x9 x15 x16 x17 x18 x21 x23 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 (2147450880 + Z.shiftr D 3)) (Z_to_bv 64 (2147450880 + Z.shiftr (D + n + -1) 3)) x15 x16 x17
               x18 (Z_to_bv 64 (D + n + -1)) (Z_to_bv 64 (bv_unsigned sp + -2144)) x21 (Z_to_bv 64 (n + -65)) x23
               s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f___asan_memcpy + 0x3fc))) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV N1. prep IV.
    destruct (unpoisoned_check_rd asegs mc D (D + n) (D + n + -1) 1 UD1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
    unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
    zstep. rewrite sxb_sval. do 5 zstep.
    rewrite land7_mod. rewrite (aip_zero ((D + n + -1) mod 8) (sval b2)) by (Z.div_mod_to_equations; lia).
    zstep. if_cases K6; zify_cond K6.
    - zstep. zstep. if_cases K7; zify_cond K7. 2:{ exfalso. clear - K7. cbv in K7. lia. }
      eapply LX; eassumption.
    - eapply LWL; [exact IV0 | assumption | reflexivity |].
      unfold shad, ASHOFF in K6 |- *. rewrite !Z.shiftr_div_pow2 in K6 |- * by lia. change (2^3)%Z with 8%Z in K6 |- *.
      Z.div_mod_to_equations; lia.
  Qed.

  (* [a1115]: dst's checks *)
  Lemma LW : forall mc x1 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x21 x23 x28 x29 x30 x31,
    INV mc ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 (Z_to_bv 64 (D + n)) (Z_to_bv 64 (bv_unsigned sp + -2144)) x21 (Z_to_bv 64 (n + -65)) x23
               s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f___asan_memcpy + 0xa8))) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV. prep IV.
    zstep. rewrite zb_lxor_ones by lia. zstep. if_cases K1; zify_cond K1. { exfalso. lia. }
    zstep. zstep. if_cases K2; zify_cond K2.
    - (* n = 0 or n > 64 *)
      zstep. if_cases K3; zify_cond K3.
      2:{ zstep. eapply LX; eassumption. }
      do 5 zstep.
      call_sp rip_spec;
        [ exact MI1 | exact ST1 | lia | unfold KHIGH; lia | exact GOT1 | exact SHB1 | exact LAY1 | exact APPD | exact UD1
        | pose proof BND_ok as B; unfold BND in B; lia
        | eapply rng_sub'; [exact RSTK | lia] | ].
      do 5 zstep. if_cases K4; zify_cond K4. 2:{ exfalso. clear -K4. cbv in K4. lia. }
      eapply LX; eapply inv_of; eassumption.
    - (* 1 <= n <= 64 *)
      assert (N1 : (1 <= n <= 64)%Z) by (clear - K2 BL0; Z.div_mod_to_equations; lia).
      do 10 zstep.
      change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by lia. zsimp.
      unfold sf_hide in R2.
      destruct (shadow_probe8 asegs mc RLO2 RHI2 D WR21 ltac:(apply no_image_asan; pose proof BND_ok as B; unfold BND in B; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R2; lia)) as [w1 P1].
      destruct (shadow_probe8 asegs mc RLO2 RHI2 (D + n + -1) WR21 ltac:(apply no_image_asan; pose proof BND_ok as B; unfold BND in B; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R2; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      zstep. zstep. zstep. zstep. (*                 the 11-15 `do 4 zstep` split into four sentences *) if_cases K5; zify_cond K5.
      + eapply LWS; eassumption.
      + eapply LX; eassumption.
  Qed.

  (* [a1115]: src's byte loop *)
  Lemma LRL : forall mc (k : nat) (c : Z) x5 x6 x7 x9 x16 x17 x18 x23 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    Z.to_nat (shad (S + n - 1) - c) = k -> (shad S <= c < shad (S + n - 1))%Z ->
    evtF asegs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (S + n + -1) 3)) (Z_to_bv 64 0) x16 x17
               x18 (Z_to_bv 64 (D + n)) (Z_to_bv 64 (bv_unsigned sp + -2144)) (Z_to_bv 64 (S + n + -1)) (Z_to_bv 64 (n + -65)) x23
               s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f___asan_memcpy + 0x374))) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV N1 Hk Hc. prep IV.
    revert c x16 Hk Hc. induction k as [|k IH]; intros c x16 Hk Hc; [exfalso; lia|].
    assert (SL : (shad (S + n - 1) = 2147450880 + Z.shiftr (S + n + -1) 3)%Z) by (unfold shad, ASHOFF; f_equal; f_equal; lia).
    pose proof (unpoisoned_full_rd asegs mc S (S + n) c US1 ltac:(lia)
                  ltac:(rewrite !shad_div in Hc; unfold ASHOFF in *; Z.div_mod_to_equations; lia)) as RDc.
    zstep. cbv beta. zsimp. zstep. zstep. fold_lits. zstep. if_cases K; zify_cond K.
    - apply IH; lia.
    - zstep. zstep. if_cases K'; zify_cond K'. 2:{ exfalso. clear - K'. cbv in K'. lia. }
      eapply LW; eassumption.
  Qed.

  (* [a1115]: src's byte check *)
  Lemma LRS : forall mc x5 x6 x7 x9 x15 x16 x17 x18 x23 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    evtF asegs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 (2147450880 + Z.shiftr S 3)) (Z_to_bv 64 (2147450880 + Z.shiftr (S + n + -1) 3)) x15 x16 x17
               x18 (Z_to_bv 64 (D + n)) (Z_to_bv 64 (bv_unsigned sp + -2144)) (Z_to_bv 64 (S + n + -1)) (Z_to_bv 64 (n + -65)) x23
               s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f___asan_memcpy + 0x358))) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV N1. prep IV.
    destruct (unpoisoned_check_rd asegs mc S (S + n) (S + n + -1) 1 US1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
    unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
    zstep. rewrite sxb_sval. do 5 zstep.
    rewrite land7_mod. rewrite (aip_zero ((S + n + -1) mod 8) (sval b2)) by (Z.div_mod_to_equations; lia).
    zstep. if_cases K6; zify_cond K6.
    - zstep. zstep. if_cases K7; zify_cond K7. 2:{ exfalso. clear - K7. cbv in K7. lia. }
      eapply LW; eassumption.
    - eapply LRL; [exact IV0 | assumption | reflexivity |].
      unfold shad, ASHOFF in K6 |- *. rewrite !Z.shiftr_div_pow2 in K6 |- * by lia. change (2^3)%Z with 8%Z in K6 |- *.
      Z.div_mod_to_equations; lia.
  Qed.

  (* [a1115]: after the overlap test; src's checks *)
  Lemma LR : forall mc x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x22 x23 x28 x29 x30 x31,
    INV mc ->
    evtF asegs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 (Z_to_bv 64 (D + n)) (Z_to_bv 64 (bv_unsigned sp + -2144)) (Z_to_bv 64 (S + n)) x22 x23
               s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f___asan_memcpy + 0x5c))) fc None mc (seg_rom asegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_AMemcpyW ()) [] "#5FDp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2p'3p'4p'5g008=S10g000cS11g001AS12Q!s%1g001fS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g007[S1;Q10Q11Q15!s\%<O1pB1000S1=Q1:!s%Pg017\S1>f@O1f0Q1>fAO1g002KS1?g019CS1@g009]S1AfBg00@iS1Bg003`S1CQ19p,2spO2S1Dg00D=S1E!uS/?9S1FQ!uO%GO1S1H!u&%IO1S1JO2S1Kg00MiS1Lg01:NS1Mg01;XS1Np,2s7O1Q1LQ1MQ!s6%6!s625!s624!s623!s622!s621!s620!s61ra!v'$UeS1OQ1MO1O3!s$3S1PO4Q!vJ$<bS1QQ1AfBp,2loQ1BQ1DQ!v--!s%'F!s%$6O1!s$1S1RO2S1S!sv$Q!sq&Q1SQ1K!t1'=iS1TQ!vJ$?2S1Ug006JS1VQ1VO2S1Wg01?RS1XQ!s9$!tP=!tS+5!tS5YO1S1ZO2S1[Q1DO4Q1OQ1WO1S1\O3S1]p,1mfBO3!t`%@2S1^Q1A!s<1A;S1_!u6$O2!uC$@Q!yU&5lS1`!t^7!td+!s>>FQ!|8'aO1S1bO1S1c!s7%d!u?5e!s51f!xH+g01BDS1gQ19Q!t[0!t4+F!s8-F!sG1!sJ2!t^&hO1S1iO1S1jO1S1k!s<%l!tc3!s$0!zK/Q!t\9!tY>!s;+b!t:%m!t:@!t<]!s++mO1S1n!t2?S1oO2S1pO1S1q!t;C2!uE:FQ!t35S1rO1S1s!s:-!uEC!ss%!s]$t!s]Q!t4-S1u!sX%!~\5S1v!}^&!{A%Q1o!t#C!s%DF!s%O!z7&wO1S1xO1S1y!u+,z!s,%{O1S1|O1S1}!s@'~!v&-!s$8S20O2S2!s0$2!uo,S23!ue2u!ue7F!s%~!u2E!s$AS24!xo8g003BS25O2S26O1S27!sG&27!xg1S28!#7-&BjS29!v#&!|S5!{G/!s%/d!tmA:!}VI!|J5F!s/1aO1S2;O1S2<!t??!s$$!{D0S2=!uW'D5S2>fBQ!#=y&a1O2S2?Q1BQ2?!s<,2O2S2@O2S2AO3Q1?Q!s[1!ya$B!s[$BQ!sN%C!#8q&EES2D!#8d&BPS2Ep,4RLO1O1g00>\S2FQ!s:%HI1O1Q!sF-O2S2GO4Q!sf&!sA+2O1Q!s\-2!s\-2!s\%HO4O2!s$9g01FLS2IQ1Ap,3RNGg01GUp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!v?$!vy$!vh$p,3srcp,2lop,1mOHS2Jg01I>S2Kg01JES2L!t\$!y3'SO2S2M!te,fBfAf@!tz$f?!t'2f>f=f<f;f:f9!sf&2CO2S2NQ2M!s7'AO2S2Of8f!u0:f6f5f4f3OOp,1F!zb4F!s/4!{z22Q1jO1S2PO1S2QO1S2RO1S2S!zI%S2T!s,%UO1S2V!zb/S2W!vP$g00<9S2XQ1:O1S2YfCg01KLS2ZQ1AO1O7O4f1!#4P%DQ1KQ!#Bz%!#B&%E!#Bu%!#B?/E!#B?,Q1TQ!#@n%E!{5%!#@i+!s7'_!s[$!#@d-EQ1fQ!#8\0EQ1oQ!#600EQ1uQ!#3G%Q!#3B$EQ2:Q!}%&Q2>fEQ2?Q!|W-E!|D$!|?%!{R&E!{m/Q2GO4S2[!sB4!{_$!{Q>!ut,F!v17F!v19F!v13F!v1/F!v1/F!v15F!v15F!v1'S2\!v4,F!v42F!v42F!v45F!v44!s?4!v1AQ!~U-Q2JQ2KQ!|{'!|p0FfEfD!|p%C!|p3!}4$f?f>f=Q!|e%2Of<f;!|Z::f9f8f7!|Z&!{G&Q2YfGQ!{5/0!wZ&H!wo7I!wo9I!wo3I!wo/I!wo/I!wo5I!wo5I!zz5I!wl2I!wl2I!wl5I!wl;I!wlK!uo+J!uo9J!uo3J!uo/J!uo/J!uo5J!uo5J!uo5J!uo'S2]!ub&J!ur2J!ur5J!ur;J!urH!z^KJfI!y@$spfG!z^3!zz$fCfBfA!z^,@f?!z^:!#9#%!z^5K!z^8L!wX9M!wX3MO3S2^!w[,M!w[/M!w[5M!w[5M!w[5M!zL2M!wX2M!wX5M!wX;M!wXI!u]0N!u]3N!z7/N!uZ/N!uZ5N!uZ5N!uZ5N!uZ2N!uZ2N!uZ5N!uZ;N!uZF!z2KNfMfL!z2%K!z23!zN$fGfFfE!z2,DfC!z2:!#6A%!z25O!z23!w@+P!w@3Q!w@/Q!w@/Q!w@5Q!w@5Q!w@5Q!w@2Q!w@2Q!w@5Q!w@;Q!w@G!uG0R!uG/R!uG/R!uG5R!uG5R!uG5R!uG2R!uG2R!uG5R!uG;R!uGD!y_KRfQfP!y_%O!y_3!y{$fKfJfI!y_,HfG!y_:!#5B%!y_5S!y_3!w,+T!w,/U!w,/U!w,5U!w,5U!w,5U!w,2U!w,2U!w,5U!w,;U!w,E!u4+V!u4/V!u45V!u45V!u45V!u42V!u42V!u45V!u4;V!u4B!y9KVfUfT!y9%S!y93!yU$fOfNfM!y9,LfK!y9:!#4I%!y95W!y93!vr$X!vr/Y!vr5Y!vr5Y!vr5Y!vr2Y!vr2Y!vr5Y!vr;Y!vrC!tW+Z!t}5Z!t}5Z!t}5Z!t}2Z!t}2Z!t}5Z!t};Z!t}@!xoKZfYfX!xo%W!xo3!y3$fSfRfQ!xo,PfO!xo:!#3Y%!xo5[!xo3!v=$\!vc5]!vc5]!vc5]!vc2]!vc2]!vc5]!vc;]!vcA!tU+^!th5^!th5^!th2^!th2^!th5^!th;^!th>!xKK^f]f\!xK%[!xK3!xg$fWfVfU!xK,T!~d$!xK7!~k&!xK5_!xK8`!vN5a!vN5a!vN2a!vN2a!vN5a!vN;a!vN?!tS+b!tS5b!tS2b!tS2b!tS5b!tS;b!tS<!wyKbfaf`!wy%_!wy3!x=$f[fZfY!wy,X!}n$!wy7!}u&!wy5c!wy8d!v95e!v92e!v92e!v95e!v9;e!v9=!t>+f!t>2f!t>2f!t>5f!t>;f!t>:!wOKffefd!wO%!#b72!wk%f_f^f]!wO,\!|r$!wO7!|y&!wO5g!wO2!u|%h!u|2i!u|2i!u|5i!u|;i!u|;!sq%j!t%2j!t%5j!t%;j!t%8!v}Kjfifh!v}%g!v}3!wA$fcfbfa!v},`!{v$!v}7!{}&!v}5k!v}3>fl!ug2m!ug5m!ug;m!ug9!so%n!so5n!so;n!so6!vVKnfmfl!vV%k!vV3!vr$fgfffe!vV,d!z}$!vV7!{+&!vV5o!vV5p!uU5q!uU;q!uU7!s]+r!s];r!s]4!v2Krfqfp!v2%o!v23!vN$fkfjfi!v2,h!z2$!v27!z9&!v25s!v23!u&$t!uC;u!uC4g01LZg01NCg01OiS2_!uO%!#be$2FQ1D!s1$O2S2`Q1[Q1`Q1YO1S2ap,4RSTKg00iPS2bg007AS2cg00oWS2dg0106Q1<p,3srcO2S2eg010VS2fQ2@O1S2gO3Q2cQ1Vg0116S2hQ2eO1S2ig011VS2jQ25!#sT%kO3S2lg00kdS2mQ2dQ1VQ2cQ2dO1Q2h!sm%O1Q2dQ!tH$2!t$&Q2hf!uz$hf0O1!t>%2df1f0O3g012P!s1$2O3i201ypB0120i211x!s1$1Q2eQ2ig00eeS2n!sv$iO2Q2g!s1$jQ25f0O2!sR%S2o!uN$g00nTS2p!sI$d!$0o%2fQ1Vf0!s|'hQ2og0133Q2@!s%$!t&%@O2O<O<p,3LENO4S2qQ2lg013`!v8&rg002fS2s!v8$iO2S2tg014E!vH,ug00E;S2vQ1?g004JS2w!sD'!v2'kQ2@O3!{e&s!tO$5!sD05O3O2O2S2xQ2k!$3&&VQ1Og00NIS2y!u]$VES2zQ!s3'eS2{!x:$0WCS2|Q1Vf!si$}f1g00WaS2~!wj$O4S30g00X?S31!s8$g00X]S32g00YAS33!s;'YlS34g00ZKS35Q35g00ZkS36g00[KS37Q!sQ&Q34Q!sG$Q!sB%oS38!tX%_OS39!u0$3O2S3:g00^hS3;g00cJS3<Q1VQ!sG&!$1Y%2S3=g00\ZS3>!v+$aO2S3?O3O4g00]dS3@O7S3AQ2XQ35!tu$^DS3B!tZ7Q!tq9Q!tl$Q3:Q!tW$aaS3C!s7$=Q!tB%1ZO2S3DO3S3EO4Q3@O7!sqB!sf%EQ3?O3Q3;!s7':Q!uY&=Q3:O3O3S3F!sw&O7O8g00dQ!s},6O2S3Gg00e3f0f2Q2ng00f?S3Hg00f_S3IO2S3JQ2cQ!s9$g?f0f2O2Q3IO3dg00g!yA$25f1O3O4S3Ki224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!|4$5i264__x!|l%6!z@&2sf0Q2Ff1!w_$O2S3L!{'%f1Q1Bf2!vZ&MO2Q2sQ1BQ3M!sP$Q1Bf1Q2Ff2f1!#Cg&!$AB$pB1125!s+$6f0!#5E&p,2LOO3i277__arith!tq$7i283z32!s3$8i293H!s3&9i2:4cstr!s4$:i2;4LEN0!s4$;O7g01Q6S3N!#9+%1[Q2aO3g00F_S3O!$B>$R>p,2a1g01SKS3PQ11Q2;O1S3Qg01T3S3RQ3QQ1`Q1|O1S3Sg01TVS3TQ3QQ3SO2O3S3UO2S3VO2S3WQ1:!~0$:f0!$-~&1UIS3XQ2?!$1:Y24O!$,25S3Y!s1,Z!s1,[O2S3\O2S3]O3i2<1b!x9$<Q2nQ1:Q3]!#3y%:!$#H%!th$g01UgS3^!s7$V!#DD%3]O3e!sR&3W!s5%g01VMS3_g01W5S3`!vZ'WaS3a!vG$9Q3UO3S3bO3S3cg01XL!sK$!vN$UO3O6!sy'cQ3]Q1:eO3g01Y[S3d!#=w0!#=t6xfwfv!#=t$u!#=t2tfs!#><$fo!#=t+nfm!#=t9!#>G%!#=t4y!#=t&Q3RQ11Q17O1S3e!x+-!$&p7!sA/!$2o-!sG+|!x'/fO!x>4g!s95hQ3TQ3eQ3h!z#%ig01ZlS3jQ3`!tl'hO1S3k!tl$bO1S3l!sZ$!s7$!sy$2O3Q3R!s8&1iO1S3m!sI-f!sI'UO4S3n!sK$4O1S3oQ2Kg01[XS3p!wv$!s+?g01\E!$+g$3qg00>:S3rQ1:fiO2Q3qO4Q!s5%rO2S3s!s8/vO2S3t!sr'q!s<&m!s]&S3u!sP'!xt$O2S3v!tM1!sY&Q2N!sZ+w!sX+a1O2S3x!sR2!xp%!sU+yO4S3zO4S3{!s_+raO2S3|!uf7!tr'p!sg+}!s8&uO2S3~!t;42s9!sQ'40O4S41!sV&xO2S42!uE:O!sZ+3!s9&!}r$!tS2k!sL+4O!s$$Q2Y!wq=!s\'q!s\+5!ts,pO2S46!u468!sT+7!wS-t!sV$8!u4:MO2S49!s]&:!wV,2O2S4;!t^3l!t0+<!u:$49!u4?o!sT+=!t#,0O2S4>!u443s10!sU+?!z4+wO2S4@!t,9n!sV+A!s8&sO2S4B!sN3j!sN+C!wA%S4DO4!$6{7!~b$2VO1S4E!~<+4FO2S4G!#3~4O7Q2nQ!$VG$3eO1S4HO1S4IQ3rQ4HQ3iO2S4J!#7n$4Ig01]2S4KQ1AQ2WO2Q4JO3dQ2nQ3Hg01^4S4LO2S4M!#?%&1^TS4NQ3iO1Q4L!sR&1;Q1Ug01_TS4O!$Qf$4PO1S4Q!tD$PQ1XQ!s?$Q3nQ3oO4O2S4R!tR&Qg01`@S4S!s{&RO3dg01a1S4TQ!$Wo&b@S4Ug01cHS4VQ2K!zd=!s+$4CQ4B!#3/$4@Q4AO4Q3vQ!}]$4WQ!}P245Q3tQ!|k%X!we&yO2S4!{r'!|R'f!y=$ZQ!y~%!|<E!#4Y$S4[Q46Q!{e$!{X+4:Q4;Q3u!zo8}Q4>Q!z-$!~>+!zk'ftO2S4\Q!}g'S4]!yL&!xz-z!#Pp,2i2=1tpB012=!#;|$f0O5g01dOS4^Q3!w\$2FQ3[Q2?O2S4_!s7$!#S53!vO0!va-4XQ!vF4!{$%!vL%`O2S4a!vQ0!u%C4i2>1z!u%$>Q!#=n1!vF0{!tU-1!vJ-!tU0Q4_O2S4bO2S4cQ!#5?-4DO4S4d!tY3!#=X/!#=P5!#=D7!#=M7!sY8FQ1GO1S4!}Q$fO1S4!#=Q%S4hO1S4i!~A,j!#=j2!s$3S4k!#=z%4kO2O3S4lg01dkS4mg01eW!#=Q%!#=l-!s{$!#=l/2;O1S4n!sI-h!sI,11!#>W$4o!#4?/!u&'O1S4pQ3TQ4oQ4p!tQ%!{Y$rQ3oQ2KQ!v}&3H!}}%fIS4s!w[$b!#7v$3S4t!$U9<!s//FQ2SO1S4u!v#9vO2S4w!$F75!#62-xO2S4yn010!s#$20000S4z!#6C:!#63'4lO2S4{!#63&Q!#6-$4GO2Q4{O3dQ!#5v&Q4NQ4l!#5q-!#5Y4!v:$!#5Y$|!#5Y&Q4S!s^&|!#5T$g6S4}!{3$UQ!#5G4!}7>4c!|z8f0!~|9!#Y5$!wf%Q4tg01hES4~!wi$GQ3aQ4o!s2$qO3O3Q!s?+!#It%oO2S50O3!vp-101Q4zg01hjS51Q4tQ4FQ4vQ4xQ3o!y=$q!#Y1%4vO2!s1'xO2O9O4Q4^Q4tQ3H!#9w$f0O2S52!vy'tf0O3S53Q3HQ53!#4RA!s+6uQ3t!#8b$!#6I$zO2S54Q45!#8l+Q!#C;:4\!#7r$55Q4YQ40!sk+|O2S56!wF1=!#8mH~!sy&7!#8m;}!#@^?!#;$%S58!#8~'!tb%{O2S5!s['4[!#;I&!s$%!}F,f1Q4wQ!{v3!y>+}!#790?2K1pB112?f1!wX+Q3IO3g01j=S5:Q1V!$Uu$Q4bO2S5;Q!#a#$3Hg01jYS5<f0!#^0$5=!s_$!#81$f0Q4_g01k6S5>!s1%lNS5?Q4_Q2qQ2lQ2rQ2tQ2uQ!#]r&p-0!s%/!#Vg%1LQ2yg00TMS5@g00OaS5A!#\C$Q\S5B!s1%RES5CQ!s%$g00RdS5D!~{$5EO1S5FO2S5GQ!s^$Q!sY$!sQ$DO1O2S5H!s9'DO2S5IO3S5JO3g00U9S5KO2Q1OQ2yO1O3S5LQ!#_O%Q2{!v#$!s+%}f2Q!#_<+5Mf1!s5/NQ!#_F%Q32!#\'8B!#_$9`2S5O!sB7f4O6S5P!s`:Q!s[:5O6S5Q!s[R6O6S5R!s[;!#_WW!#`_$5O2S5SQ3;!#a0&4O2S5T!#_O&!t]:7O6S5UO7!tHX!t=&:!t2&S5V!u7YC!s+-:Q5TO3!#ah&`Q15O1S5WO2S5XO3!#b9$bgS5Y!uq,!#:h%!$g7$5ZO2S5[Q11!#?6&iO1S5\O1S5]!z4%^!v2B8O6S5_O7!s$,S5`!#dG&!vG_<!u&,3[O2S5aQ3:O3S5b!#d=G5bg00]=S5cQ!uu%5[Q19O3S5d!#d+,Q3GQ3K!#by$!#bm$!#bd$!#b\$!#bT$i2@4__p!#bp$@i2A4__p!#;-$Ai2B4__p!#4#$Bi2C4__p!sd%Ci2D4__p!sl%D!#3h9?f2Q1?f3Q1?f!$,g$!#kT$5f!~~$ef5!#kh+5!#:]$f!s6&1BQ1Bf0f1O2Q5WO2g005OS5gQ5ZQ1`Q5]O1S5hO2S5iO2f6!#cx&O2O2S5j!s{+!#Hz$!t=%kO2Q2wQ5kQ!sm+18O1S5lO2S5m!#d_8!s+$@!s+$A!s+$B!s+$C!s+$Df0!t8-BO2S5n!u6,2C!u0$S5oQ5iO2S5p!uy/g00C]S5q!#c2,!zu&rO2S5s!t{&s!t{,2PO1S5tO2S5u!u^%v!sw,1E!sf$Q5q!tI$A!s7'O2S5wQ!sz%x!sz&xQ!sg'y!t`/Q5qQ2B!sR&z!sR&z!sR+{!t;<C!t;,!sd&|!sd&|!sd+}!t5'0!#w`-O2S5~!s@'!#ww-EQ2?O1S60O2S61!vr-EQ2F!uU$`!t@&O1S62!s5,S63!sp&HI!t/%64!t/0!$ja$1!$t?~1F!sk:8!#HU16!%#Z3!s$SS66O2S67!v|5!$lU$68!v|22!v|&B!sE%9!vy4C!vy/!s2,!v\+!s~&:!vp/2O1Q!tW%;!};+6<!s,%=!s6'>O2S6?!s4'@Q2wQ2@Q5mO2S6AQ2sQ66!#|v&6BQ2s!#}6,!#oq&6C!zh%!sN+DQ2@Q2?f:O8!#n|$!#nu$!#nn$!#nf$!#n^%!se$E!#j/$3HQ5<Q4_!#B<$6FQ3IO3!#4b'!sH+!#|#$S6G!sF%2w!#pi$!%3#%6HQ2w!sI'I!s[,!sJ$S6J!s[$S6K!sU%Q6KQ2wf3f!tV$L!s;%g01mZ!si%f1n20!#E/&12!s-%0i2E1mpB012Ei2F1n!s1$FS6M!t{&6HpB112E!s+$FS6Nf0!uM%f1O3S6OQ2w!u]'g01n:S6P!#I~S4=Q4!#g}%56Q58!#ItE!#JV%S6QQ59!#It-~O2S6R!t#'!#It$5!#Z8%6S!#IwA4@!s|&T!#Iw:4[!sp%U!#Iz257!#Ii&S6V!tZ&}O2S6W!sG'5Q4Y!#J_%!sj%X!#X6$w!#IV&p+01@!#IY-!#H;I!#;W0!#Fn$!#Fi15Mf2Q!$#5$!yQ$YO4!#FVC!#A{?<!s|$a!#Au$5c!#D4&F!#5y'Z!#?K&!#@X'!#GeNQ!#GE=!#G&<!#Fg;5U!s@<_!#Dsc5TQ6ZO3Q!#D`%Q!#CxC9O6S6[!#Cx-!vC+!sX::O6S6\O8!#BNH!#BF$!#B>$!#B6$!#B-$!#A~$i2G4__p!sL%Gi2H4__p7!s4$H!yo?2wQ5kf0O!#BM0f5Q1?f6Q1?f7Q!#B5-2!#B5'Q5iO2f8O!#Au,f:!#A<'!#ABO!s+$G!s+$Hf0g00hJS6]Q6@!#?D%2?O2S6^!#?U+2@O2Q6AO2S6_Q6BQ6CQ6DQ2?Q2@f5f=O;!#7yB!s-$?i2I1H!s1$I!s7%!vM$?!#S{+4LO3Q!#Sv$!#Sk,Q5=!s@$!sT$!#S\$Q!#8o,6F!s^%!#8d16G!s=%2sf1!#7r$`!#8^&aQ2s!#F/$S6b!sU'J!sU$S6c!#8U&cQ2sf2f3O2S6d!#8U'nY!#8U>!tq$!$5p%S6e!tb&6a!w2$!wh%1S6fQ6O!vx$@Q4_O2!#g12!#5$&y!#5$7!#f;9!#ei:!#AS72!#A>9yO1S6!#f4&6h!s/'iO1S6!#f2'S6k!#@j4!%>33S6!#|=$eQ6mO2O3S6nQ3jg01o9S6o!#|i,jO1S6p!#e{+!sq$!#fF+!#f>-!tG$!sA'Q!s8$!ti$q!sI$QQ6q!t8%rO4S6s!#f#%!#9,$!#:R-!#9l-6VQ!#9Q'!#;\+!#k',1BQ2@Q1E!vA$7O1S6tO1S6uO2S6vO2S6w!#uF&6x!#:80!#uI:!#fq$UO1S6!w6$z!vS+2S6{!#:d9!#f4/6nO2S6|!#f42yO2Q6|!#f426n!#f4@!vG$O4O2S6}!#f4-!s^$6}!su$!#t]%!#f28!s+6}!v$$qO4Q6WQ5!#be,S6~!#?r26TQ56!#tS$70!wA%!ur$O2S71!#>s&!#?g$[!#>1%72!#?gB!wY&73!#?g:58!sp%!#bc36Q!#?g'75Q!#A9'!t%,Z!t%&6Q!#e9%!x\-!x,1A!#h^3=Q3_Q6op,2a2Q!$28'6rO3S77O3Q6wg01oeS78!sI&Q!sC$O5Q!#u$%:g0214S79g022AS7:Q3P!sL&2S7;O2Q!$6#2Q!zi$7<!#6=%<S7=!sp%Q26!sS+Q79f0Q!sf$!sP,!sM&!{m,5!sH$O2Q7=!$5M%7<O2!sG,!#dQ$26O2S7>!sR&S7?g022fS7@!sg+!$4Y&7?!t<$!$5c&79Q26!tS,eQ7:g024=O6!vT%Q7:Q77O3S7AQ78Q7:!v=+!sw+AQ7<!$5R$!#v]8!yO/!xi/!xX/6x!xG/S7B!xJA!#75B!#v27!s%1!#6Y,7C!#6F37D!s95E!#6Y%7EO2O3S7FQ3jQ!#6T'!#ul-!sd$!#6L+25!sA-C!sA&6rO4S7G!#6-/!v&&!}d-70Q!}F/!#5z$7<O2S7H!}Q+Q2YQ7BO4S7I!#5U7FQ!#5E+S7JO2S7K!|A:!#5H/7FO2S7L!#5H16{O2Q7L!#5H27F!#5H@!ua$O4O2S7M!#5H-!s^$7M!#5HV45Q54!#5H%RQ57!#5H,7N!#5H273Q6W!#5H%O!#5H+AO2S7P!w$,4Z!#4T%!#q#C!#6k%S7Q!#5E;!{5$!#5B3T!#pn'!xI+6xQ59!#6i,R!{e&!wn1B!#515!}4$f0!#4[%!}51!x}&!x[:!$#vHF!s;1F!|j7!s2'5]!y|,S!|H/T!|Y1!s$5S7U!|k'U!|k%VQ4mg025H!|m7T!|m0!#@V-!tF$!sA&!$#K/!t{'5\!t>%W!tI,X!$#X%7X!tI%YO4S7Z!}O&!vb&!$#X%26:S7[Q!$#[$7<Q6wO3O1S7\!$5|8!vt24uO1S7]O1S7^O1S7_!tP'`!t[,aO2S7b!su96yO1S7c!sS,dO2S7e!$#g17f!~:HVO2S7g!~:27KO2Q7g!~:4V!~:BZ!~:+h!~:0VO1Q7h!su$!$#e<!}b/7OQ!}D/7H!}D0!{~'!$#e+!{}9!$#h&7\!$#J%7K!$#c+7Y!$#c,7KQ!$#X57fQ51Q7\Q7JQ7aQ7d!$#S%7Y!$#H%7a!$#S'7d!$#S+7\Q3HQ!$#I'7\f0O3S7i!s3$i!#\IS55Q6W!$#I,!uc$O2S7jQ73!#\VE5!$@B%7kQ7P!#\V,p+01DO2S7l!w006Q!#5NG56!s|&m!#5N:6TO!$#O>!#7Z%S7n!$#O0p+01CO2S7o!sR&6x!#7~&O!$#R47bQ!{a3!y'/E!$#U0J2K2pB112J!$#U'7\!#c>%!x5$1!$R,72Q!$QP+!},,pO!$^$&7p!#B^%!#=%$qO3S7rdS7sQ7r!$:k%7q!#SY+7[Q5<f0!sZ&6wO2S7tO2O1S7u!$$Q-1Q7pf0!#Sr'!s]$Q7pQ!sS'v!u0%!#Tb$7t!t/2!sc%!sO$w!$%O/g00D[S7xQ6v!#g~$7yg026XQ6vO1S7z!t?6y!sn%{!$&x%27nS7|!sL4!sx$!#mIS!s%~!s%3!#m_&S7}!x=3!s$QS7!%aQGS80O2S81O2S82O1S83!#ie$84!vZ&82!#XG$85!#XG%85Q84!#X>&28IS86Q82O1f0O4Q85Q6eQ6ff0Q7pQ81f1O3S87Q2sQ81Q!zN$!$@#>!s+47QQ7o!#3_1GO2S8!$Lp'q!#4$&S89!#3pE7P!sS&:!sw,FO2S8;!#3}1IO2S8<!#34&3Q7HQ7k!#3}G7j!t1&=!#3}:7m!#3}?71!sg&>!#3}4HO2S8?!sR&6xQ7lQ7n!#3}&S8@!#A~$b!#3g-J!#A~SF!sG4!s>+!#uO'S8AO!yrDB!#Ab%8BO2O3S8C!#Ab$8jS8D!#Z_5!sy$!#KT817!#Ae9xO1S8E!t=%F!#AV%8F!t=%GO4S8H!#AV%!v:&!#<^%[g029\S8I!%f3&Q26O3O1S8J!#K\5!s+/7^O1S8K!t@%L!ud/MO2S8!%hv4FQ!#Am,8OO2S8P!#A@18Q!ww8!#A@18CO2S8R!#A@2bO2Q8R!#A@28C!#A@@!v6$O4O2S8S!#A@-!s^$8S!#A@A!s+57nQ7l!}`%!z^+3qQ6R!{2&T!}S=8=Q88!}52JO2S8U!|D'!}5%m!}5I!#36$S8V!}5;89!}578:!||+!~V+6x!t`,EO2S8W!~c+!#Cf6K!#Cf<[Q!z%-7:O3O1!#C_&b!#Cx+8G!#Cx-b!#Cx68QQ51Q8JQ7aQ8MQ8O!#Cx%8G!#>^%8M!#Cx'8O!#Cx+8J!#Cx/8Jf0O3S8X!s3$X!#CxS89Q88!#7?1KO2S8YQ8=!#R=,8Z!#71;8!#7^&[Q8U!#RN$8\!st,!|\$]!x#'!xp$8>!xpH8;!t#&^!xp<:!#6,$_!#7&<!{2%S8`!#`~'8a!tk,LO2S8b!sU&6xQ8?Q8T!#7'&c!#D/18NQ!~P3!yL/N!#D/0K2K3pB112K!#D/'8J!#D/-25O2S8d!#C_%25Q7>O3S8edS8fQ8e!#CT&>!#BK-g02:IS8gQ2@!#BP%8h!#CN025!#CN0!sR$!t:&iO1S8j!#>W%kQ7|Q8k!ti'i!#>]%l!#>]&lQ8k!s2'6Q8i!#>X&lQ!#q818g!$&S%8m!sj$g006hS8n!uO%f2!#>z$o!&7/'8pQ!sC+1!z|%qO!vA+g!$'6%8r!t_&s!tS's!s],3f2O3S8t!sz'g02:f!#qgK8u!u9&8p!#qg/8vf0!vK%!u%%w!t?+!va&3S8xO1!#A0P8=Q8!#ZV%8y!z7,OO2S8zQ8^!|r/{!|r=<!si&|!si,NO2S8}!}#&~!s>,QO2S90!|6'!}#%`!}#IU!t4%91!}#<!$'W$92!}#<8?!sj&3!}#+9!#3b,PO2S95!sU&6xQ8bQ8VO4S96!t#%7O4S98!},$8N!|l/R!#e`S2!#A13hO1S99O1S9:O1S9;O1S9<O1O1S9=!#=n%9>O!#A429?!#A4%9?O2O3S9@!#e]/!tW%!s}%AO1S9B!#@|+!st$!$\[/!sN%C!sI&9C!sx%!#A{$Q!#A`&Q!}f$O3S9EO4S9F!#f15!yB/8~Q!x^+!wN+4>!wN&G!xo'S9HO4S9IO4S9JQ2YQ!w3%K!#to:FQ8LO1S9!#AR+2S9M!wZ8!#@o19@O2S9N!#@o18NO2Q9N!#@o29@!#@o@!uu$O4O2S9O!#@o-!s^$9O!#fEV8VQ8b!v=&PQ!zM+3q!#;R&S9Q!}N-9R!}N391Q8z!}0%9S!{C,RO2S9T!sJ&76!w?$[!}0I!#3%%9U!}0<^!|/%V!#@~3|!|w,W!xw,6xQ8]!xf&X!sa%Y!#:n%!x31S!#tm>0!#tm+9EO3S9ZO3S9!%Qx$g02;GS9\!v/$[!#sG,B!z}%2!sg%!#u;$0Q3Q!si$g02;eS9]!$s|$1O6S9^!#gr7!zW&!z0:!~dC!~a12Q!~-/_!~A5`!~A'`!}-%a!~A0!}f+1`Q!sd$!~1,!$~L'3!$%5$9bQ!}k%c!}k0!}#%!s2&!#6;393Q3x!#F1$95Q!#5a&dO4S9e!#pn9!}L1f!}LHaO2S9!#eW29MO2Q9!#eW39a!}LBc!}L+!#eW/!s^$9h!}LE!|c/9SQ!|E+!#4^%[O4S9iO4S9j!|K/!{e9Z!vZ&0Q!{Q%!{N'f!{NL1Q!{@%k!s3&!{;%k!{;-?!{;-1!{;&1!{;'Q!{6%1!{6%l!{69e!tc6!#:tN!s>'2R!zv,!&FW3S9n!{1'n!zO%o!#:L25\O1S9!#o%,!sl$2O3Q!z{+q!#9h5!w;0yQ8z!s8'qQ3x!#4l%rO4S9s!#P--9I!x,%!{4%t!#9b:!#9h'KO1S9uO1S9vO1S9w!{L/x!{LHoO2S9y!{L3fO2Q9y!{L4o!{LBq!{L+z!{L0oO1Q9z!#9rP!#9a$76!#SG0!{FF!~z+!{F'S9{!{I'x!{IC!{9+!zT:t!sn6!zTR!#BG32;O1S9!%6p-9}!s,%!#cR3S:0!zn&:0!zn$:1!$$s0!%6+,!sd$!$8A54!{P%:2!z|%:3!z|<!zZ&!s8%wQ4;Q3yO4S:4O4S:5!zn4:6!#6|:!zV/:7!zVG:!sQ$8!zV3xO2Q:8!zV3:1!zVA!uY$!zV$:9!zV/!s^$:9!zVW!}r$::!v>1Z!v>&;!zj1!z=+!uq1!#6`?2!#6`$:<!s3&\Q1:Q:<!$<,/!#6`+2Q!$52,!#6`,2O1O6S:=!{28!wu&!wV:!#JVG!zf&:!#I|4:!#I|&:!#I|$:!#I|4GO1S:A!zn,:!#It&!zX+B!zX6!z6%!~Q24!#i=%90Q9H!#Dn&9d!$>l<FQ9vO1S:!$2w'S:DO2S:E!zZH@O2S:F!zZ2:7O2Q:F!zZ4!#H~A!u[$!zZ%G!zZ0@O1Q:G!zZK!zI%!}P%H!#HN54Z!v@&TQ9i!v@+!zW+E!zWC!zG'!yb+!$:d0:DQ3oO2!$;p6!~g/!w6/IO2S:J!$;]'!$;A$:JO2!#a>%:EQ50O3S:Kg02=7!t1+!$:5&:KQ:J!$:5>!v7&!v+8;!v+0S:L!v/I!{{4!#7x-!#mR42!s87!s%'!$J#&!s$;S:M!s95N!|d'N!|d%Og02>GS:P!|f-3O1!|c-MO!%0k-9AO1S:Q!w[0!u;54eO1S:R!tb7SQ3TQ:QQ:!%P\$:TO2S:U!}^7H!#OO$!xA$S:VQ!w&/S:W!#8y9!vX3!tm+!&d-;S:XO2S:Y!{$:S:Z!}s1OO2S:[!}s3EO2Q:[!}s4O!}sBU!}s+\!}s0OO1Q:\O3dg02?3!}o9!v@,KO2Q!zA4!{l+3aQ:Q!s2$TO3O3S:]!}c<!t7,!w#&!sRE:ZO2!#UhT`Q8]!#i}$90Q9r!#C&$!#4+$^Q4Z!|~1U!|~+!#UQ'SO2S:_!sG'!#L2$!#T`$:`!#UTD!#W3%:a!#UT:9QO4S:bO4S:c!#PL31!#DP+!#M\&6xQ8}!#V{'S:!#90&!v]1T!#5n6KQ:J!$=5$!#s=<:^Q:VQ!uP'!t+'!#pS0!t'50Q:]Q:Yg02@DS:eQ:DQ:X!}2$T!#j1%:XO2O5O4!#79$2MQ1:!#6F$f0!$/$%:f0Q2MO3!$Kc&!sI%cQ1!%0I%!$^q$SO3i2L3sp!#fq$Lg0000!&w6+!$]H+1DO2S:fQ2wQ1Dg004fQ19O1O2O2g02ARQ1Ap+01V!&I8$fxO5!s_'S!sH$BdQ1SQ2bQ1?Q!sm'!$x-$g00j7S:g!sv$S:hO2S:iO2S:j!tN%!sT,mO2O2S:kg00jUQ:fQ:j!sr2!%jf-5lO1S:lO2S:mO2g00k>!sZ$fQ2np-0Q:f!vH$!s1%Q:fO3eO3Q2mQ!$b6'!%k[-w!s=%g00lIQ6IO1!#jG-Q1DQ1D!wa&1DO2Q:iQ:mg00lg!su&!s%/5g!t%/!s195!s_'!s{$g00mM!tP+n0Q5!#ma%O4!yI&E!s+$FQ5ZQ5Z!tX&5ZO2Q:hQ:lQ2pg00o9S:n!tU,:gQ:!tX;:n!z#'gf0O1!t3&1Q19Q5l!t,'lO2O<OBO<O6f1O4Q:k!$m0=!tC$!$ls16Y!%44X!$h^:3O6S:o!%jxC5cQ!%+['S:p!$l{E!%-UE!%js'!%0\$RO2S:qO3S:r!t8+s!%/eB:s!t9A:r!u20O7!$kAI@!wF'?f1Q2wf0!|Z&!}Y'Bf1!u$&t!~R0Bf2!s>&uO2Q2wQ:uQ!%+\1!$jF0@f!|[$1Df5f6O4!$i<@i2M2H1!s2$MO2i2N2H!%j1$N!#4V-Q2M!#4W%e!$i`$!{_$6!#4y/1!sH&g02D5!#D>'g02EBS:vQ:Jf2!&k?0pp,2a2p+01LQ2Nf!#eW%6wp!%e}%!&k8Alop+01VOD!#~xH^Q8z!#;y$:_!#;y/Q:V!#;-9!#<Q$S:w!#</4UO2S:!%aa&!#</$93!#jZH}!s|&y!#<+4!sK+!t6$f2O2S:!u'&4;Q8|!t,$:z!sT0:a!#<>'!tl+TO2S:{!sG&6xQ95Q9!$ES%!#<H&!#C6/V!#;C+g02F^!#IA%!wy2+01U!t+$p+01S!x0-!%ju'!#Rj%<p+01Pp+01Op+01Np+01M!xVQ+01Ip+01Hp+01Gp+01F!xj,+01V!xo$fl!$#]%1S!s+$Q!#;G%W!sD%0O!}6%>!#<m/!sL2Q1S!sM&Lf|f2f1O6!{7&!wE$|!{N$!t4/!%+H+f0Q1`Q9<O1S:}!}G%!t<4!%+v-SQ!sM-L!$}W@Q!#8p%!#7S130!#7SZ!${z;3AQ5Q!$y_/!%{[D!%>?&!%{\&!#6c$~!#6v%:}O2S;0O3!#5y&!$z8T!%<u5Q3Lf3!#6/%f1Q2FQ:u!vo+1!$xy=!%;'$6B!s+$_!s+$^!%3=,A!%;+$;1!%;+$;2Q6@O2O2S;3O2S;4O2Q6D!%yl&fSO5!#6O@!yY&!yO-!xy,g00?^S;!%2^';6!xyG!#=Nr:o!y;V!%I,D66O2S;7!%Gn0;8!ys&!yu-;!#;vJB!%$3,!v$0?f1!y++2sQ66f0O2!y3%!#<>$66!%5@+!#;`-!y#%!s+$Bf0Q;4!$~3$!xIJQ;6e!xM%fhfdf`p,4APPSfXg02H:S;9g0165S;:!%R#N!xD~!xDD!%/UV!~{F!%II+1Q9;O1!~g+S;;Q5U!%-Y5;;!y%VB!%-6+!vw7!y;-!%I8,2sf0!%Ei+9;O1S;<O2S;=O2f5O!%,\'!#3k$;=!y\C!s+$!%Gt/!#3c';1g00AFS;>!#CV$!%H&'5oQ!s:+~!sY$1!s+$!%Co6;!%K%%!%A?$!%@~$6:!sO22!sO-!%G{$!%G@$!%Fr$!%F:%!$YG$x!%E~/5WO2Q25!&B<%!sH1!tN%!#5r$?!sK;!%Bo$!sK%@!sp=!sK,A!sK,s!tV&!%0h$;B!uK'A!tL'2S;C!sP/2!%Kj$;D!sP'C!t+'2S;E!tG/!t$'5lO2S;F!$:l$;G!sI3HI!sI'H!sI&I!sl52!sI&J!u0%!sf1!sC'K!&<@'!s$3S;L!s=7!s$1Q6_Q;6!%3H&@f5O7!#49@i2O1B!s1$Op,2RI!#@0/!&43&!#@6+!#9g%!$Ao&!#:5/!sT3Q1S!#:>'M!sX&LQ!&Dd1`!s-%;Mp!&DQ$!#5H:Q!#@UD!#3m[!#9\'!%<=G!&;p&:~!&;p%!si$!&;s+!#@1F!uD'!#3M$!#[+$sQ1Bf0Q2FQ:tf0!x;$!s7&!#Us%!s$$!#@&-!&9z+O2!xTAO7!#?40!wK'!&Is1Q6!tN$63Q60O2!wX$H1!%CfO!s%8!x,-!%D%:!s+&|Q1Vf4O2!%cs-f1!s>&3O2S;NO4S;O!#F:Z!%BZo6[!s@<\!st<!#X98;O6S;!%eBR<O6S;!%eBR=O6S;R!s[R>O6S;S!s[R?O6S;T!s[R@O6S;U!s[RAO6S;V!s[RBO6S;W!#3<^=!#?s'X!smYCQ1VQ6Z!%f1,!%K]$;YO3S;ZQ3;Q!%h{CCO6S;!%Hu/!s$5!#]?B;X!#5OG=!#5O%;ZQ3=!#5O'!#5k05T!#5k%O!%eTRP4__x!#8s$Pi2Q4__x!sH%Q!#C8AB012G!s+$Hi2R4__p8!s4$Ri2S4__p9!s4$Si2T5__p1!#dB$Ti2U!s5$!#fx$Ui2V!s5$!#SY$Vi2W!s5$!t^%Wi2X!s5$!t_%X!#5PZ!%KS7f8Q1?f9Q1?f:Q1?f;Q1?f<Q1?f=Q1?f>Q1?f?Q1?f@Q1?Q6b!#@A%!#`\$!yI'f3O2fAO!#>Y@1?Q6`!sb+2FQ1Bf3!sj-!sL&!&Ll%4!&Ll>!s+$P!s+$Q!#FI@!s+$!%L{%!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$Xf0Q6<Q5~Q5}Q5{Q5yQ5vQ5pQ5nQ;2Q6^Q!%M?/!#E<,62Q6!%e//fSOC!#;bBOaQ4VQ!#b9$3!#b9:MQ2N!sD$!#b9TWf0OEg02IdQ1:!s%L=!sSR?Q2cQ4Vf@Q2KQ2LQ:JfC!&KK,>f=f<!uI,Q26!'Ny$f8f7f6f5p+01]Q2N!'E\%!uZAf4f3f2f1!&KN$g02K3Q:JO1S;\!#aE&f0!#u_,3Q1!':z$LQ1WQ!'gr'2F!#^`%CO2S;]Q:}O2Q;]O4Q1\O3p+01gf0!sc&^!#_S%!s8,_Q1A!#uN$Q!s0$!#Dx%]O!&qN'S;^i2Y2m'!}n$Yi2Z2t!#Xx$Zi2[2t!#4'$[i2\2t!~:%\i2]2t!~U%]i2^2a!%Vs$^i2_2a!sb%_i2`2a!sb%`i2a2a!sb%ai2b2a!sb%bi2c2a!#3T$ci2d2a!#3o$di2e2t!s>%ei2f2t!s>%fi2g2t!#4J$g!$h\1f1!&u:$!x|O;^!y#,A!y#,D!y#-?f>f=!y#1<!y%/p+01^Q2N!s[$!y#D5!y%%!&QO%!xu-1!xuNDO2S;_!xu&_!xu-hf1!xu2!s8,!xu$1!xu+1!xu&_O!&v,8fB!&it$!v9$C!v9,F!v9-A!'FC&!v9,!'X;,f8p+01`Q2N!s[$!v9D!|m$f4!v953!v9NGO2S;`!v9&`!v9-kf4!v92!s8,!v9$4!v9+4!v9&`O!&vB,!tB>HO2S;a!tB&a!tB-lf5!tB2!s8,!tB$5!tB+!#c%$!se$!wS7F!'BZ'!tR:JO2S;b!tR&b!tR-nf7!tR2of8!tR/8!tR+8!tR%!sw%K!#|U$!us&!sb&20f9!sb/9!sb+9!sb/L!sb%!u;3J!'>6,+022f;!sr/<!sr+<!sr/O!sr&!sN+=!sN+=!sN/PO2O!&sN2fN!'9=,?!s^+@!s^/S!s^$3O!$-E%!{K%T!{K-OfNfM!{K1!'AE%!'H-$!w'$Q2N!s[$!{KD!'Oo%!{K5!%?~-4!&IX2f0O4i2h3ms!#7I$hQ3r!xv01f!$C62!'q1-S;cO4O2S;dQ1;Q1WO1!#BX6LQ2yQ5@Q!&7;&SCS;e!s1&lS;f!sK$!%~c';gQ5GO3!&710EO2S;hQ5JO3O3Q!&6q0!#R$2}f1Q;NO!%nya:g00a:S;i!#JE+:q!#G}'!%nnZQ!#KoX=!#q`+6ZQ!&oI$!#Y#%!suV!#lI%!#MU&Q5R!#Km0g00cmS;j!u99U!#mYF;cO2!#sd,:Q;0O3S;kO!$&IQ!#>/$P!s+$!#m]=!#4a$cQ1Vf0Q:u!~\$!#gL'2Q2Ff3!%}P%!s:%Q66f2!#gM+Q2vf7Q2sQ;cQ2Ff2!#uN%lO!$&y<!#HP-!#nK22s!~a&VO2S;mQ1fO2S;nQ;4!#t-,Q;mfTfr!%~m&g02L>Q2v!sc,UO2S;o!sc$!ti+Q;o!#v#%O2O1S;peQ;pg02MEQ1A!#7i5;m!uA&qQ;m!#7b%S;rp+02:fCQ;mQ1Lg02NUS;sg02O]!~]$!}D$9<O1S;tO2!s9&!&yl$X!xe%!s-';dO5Q1OQ;sO1O3S;uf;f7g02PeS;vQ!#eW';qQ1BQ;mQ;tO2S;wO3S;x!sE-m!sE&25O2S;yO3S;z!&{Y$LiS;{Q1?Q;{Q2vQ;n!v%&;q!#E5$|O2S;!uX$~O2S<0O2Q;{Q;vQ;xQ<0!$5p%;wO2!s:$zQ;~g02Q@S<1!s?$yQ;mg02Q\S<2Q;mO1O4!sO${Q;}Q4^!s2'|Q4^f0!$&U&Q4^O4g02R=!uI$rQ;uO3eO9g02SE!#9y%!v|&;uO5g02TOS<3!s@&;fD!&/%0Hftf8O7!''|%!sC3O4Q!sa+<!'mA3fvf9O7Q2[g02UbS<4!sP&=f!#=U&YO2Q;u!'<F$f2p+01HQ3JO:Q2\Q!sU+>fG!sU&Z!sU&oQ23f3p+01M!sU%!'=7$G!'B2'!sb+?fH!sb&[!sb&fQ1vf4p+01R!sb/H!'H;&g02W:!zn9!so%\O2S<5!zx%<6Q<5!zx'<7p+02@fI!'rf$!#BJ$Af=!$&D_!#6wA;iQ!$9&+<8!#ZiC!#649P!#80G!$:T1JO2!#Zg,g02XP!sj7O5S<9!$&{Q!%}G+cQ1V!&}$$0Q1RO2O3S<!#tE$vf3!#6>$!$:0$J!#6'%;{!$'-<!#5T%B!wg$`Q1IO1O2!xH,]O2S<;!#4q%Q<;Q1Df[!$:7&!tB%!sf,2hQ!&No&!s%~!s%~!s%5FO1S<<O1S<=O1S<>O1S<?O1S<@O1S<AO1S<BO1S<CO1S<DO1S<EO1S<!s]$GO1S<HO1S<IO1O1S<JO1S<KO1!s$~!s$12Q<6!#:'$<5Q1K!x{+eg02Y4S<LQ<7!x#%g02ZEQ1P!s]$3e!~b+!}o&!~b$[S!#3H%AfJQ<;Q;u!'EK$!#RW$!#4T&]g02\k!#34>^O2S<M!#34%NQ<M!#34'Op+02BfK!$Ls$p+01efCf?!#34^!~_~Q3;!#3p+O7Q!~1]!}u3:t!}nNS!vx$K!+,a$<PO2S<Q!w3,_O2S<R!w3&SO2Q<RQ1Df]!}z5<QQ<N!yD&M!st$!yD'Q<LQ<OQ1SQ<P!y3&QQ1A!wn'!y3$^E!'l{%p+02CfLp+01bg02_!#Q_3<SQ<R!xa+TQ1]!sY&!sF$?Q8!&L6'[!#x5$wf0Q1D!#Ax$!t_$g02`dS<U!#~c-Q!&B|%!#<w$!$Hh&5lO2S<V!s4&;JO2S<W!#DO-Q!sl'1!sl41O2S<XQ!sd,FO2S<Y!sd/g00LAS<ZQ5ZQ5hO2S<[Q!'=g$5ZO2S<\!tU'h!u>$!s1$i!#Ex0S<]!sK'!sY$^Q;{g00MES<_!s}%f1O3pB0000i2i2Ha!yS$iS<`Q!sS$!sd'!s~/!sF$aQ!tg&tO2S<bQ!t\,t!t\,u!t\3c!s|&!tL&t!tL,!tF'd!tF1u!tF3e!tF&;<O2S<f!tF,;<!tF+!$1S/!tF$g!tF0;<!tF5h!tF0!$2=1iS<iQ<UQ6vQ80!xm+6v!s1+!s<-8!xH$j!xu1!vI%!yE$kQ<\!xe$!vA%m!ty3l!vA1l!ty5m!vA1m!ty3n!z5&!$-C&!z5,HI2O2!z2-KO2S<o!ty1!sa&!zp3HI1!sa0HO2S<p!sa/g00HiS<q!sf/S<r!%Dk+5l!$0Z$<sO1S<t!s<%!sT'1Bg00IJS<uQ5lg00HLS<v!sq1wO2!tF$O3!vJ'xg00IgS<y!sO1z!v{'!s4${Q1?Q<pQ2wQ;H!$Xe$!vO&S<|g00JNS<}!sg1~Q2w!t}&2S=!&XY$!s7$;H!v2%!$2u$!so,=1g00K5S=2!so0=3Q<s!ut&<w!ut$!sW'4g00K[S=5!sW16!sW,;H!w>'!s[+7Q4^g02aUS=8!s^19eQ=9Q!wC'!$4'%=:Q!w,12Q1BQ!w$$Q!v{'!sQ';O2!x~$!t;,<Q!vv'!sJ'=Q!vk&o!vk$K!vk1=>Q!vf'!sW'?Q!v[0K!v[&K!v[2@Q!vV'!s_'A!u},=;!vV0BQ!vQ'!sR'C!vQ-K!sA&!sV,DQ4^Q!vL'!sY'EeQ=EQ<q!~/'S=F!ze,80!ze%=GO1!s9&6v!vW&80Q<v!s\,HO2!~N$!t=,IQ<y!sF,J!zG&!s4%K!vZ$jQ2wQ81!s:$!uy,LQ<}!s^,M!sJ$!tV$!#WH$!s4$81!v^%81!v^2NQ=2!sc,OQ=G!vZ'H!vZ0PQ=5!sN,Q!sN,81Q6v!sN,R!vR%!sQ,SeQ=S!yt&!$<+'=T!yt0LO1!yt3!sQ,UO2Q;F!vG/V!yt&!sJ,W!yt'Y!yt$F!yt2X!yt&!sW,Y!yt1F!yt&F!v<2Z!yt&!s_,[!yt-U!v@0\!yt&!sR,]!yt-F!sA&!sV,^!yt,!sY,_eQ=_!vL+!z2'`!vL2!}B4!sQ,aO2Q;J!vL/b!vL+!sJ'c!vL'W!vL$J!vL2d!vL+!sW'e!vL1J!vL&J!vL2f!vL+!s_'g!vL-a!vL0h!vL+!sR'i!vL-J!sA&!sV,j!vL/!sY'keQ=k!#gG=Q!&w,';hQ5I!#fo'S=l!sP=e!s+$gQ;hO3Q5H!#gL5!#gN4!s+$;N!$:I2!s2'!&w8\VS=m!sYN!$1rF5TQ3D!$1g%=!$@{H=Q5c!$4,+O7O6Q5Q!$j{a3:Q!#j/'5T!#j/8!uZ9!v0n;k!u}T!$DO'!u}$!#Mp$!#hNU!zs0!&mY&3Mf1O2!&dq$!#Xo$6]!{g%f3O!$xK$!#YV%3!#YV%!sb,;l!sJ$6L!s\-!#Nf0!#Cm&!#hD5f0Q;{Q1Df]!#N[$p!%^Z$f\p+01LO6!#NP+!#Lr'!#O-&p!%hn%=nQ:}O2f\!u7%\Q=n!#M/,ei2j3H!$0{%ji2k3H!$16%ki2l3H!$1I%li2m3H2!t>%mi2n3H2!$Y6$ni2o3H2!#P&$oi2p3H!w&&pi2q3H!w=&qi2r3H2!$n:$ri2s3H2!$n9$si2t3H1!tP%ti2u3H1!tP%ui2v3H1!tP%vi2w3H1!tP%wi2x3H1!tP%xi2y3H1!tP%yi2z3H1!tP%zi2{3H1!tP%{i2|3H1!tP%|i2}3H1!tP%}i2~2H!tO%~i302H!tN$30i312H!tM$31i322H!tL$32i332H!tK$33i342H!tJ$34i352H!tI$35i362H!tH$3!u&%M!s+$Ni377__sat!'\W$37i38!s7&!s`%8i39!s7&!s}%9i3:!s7&!tB%:i3;!s7&!t_%;i3<!s7&!t|%<i3=!s7&!uA%=i3>!s7&!u^$3>i3?!s7%4!u{$3?i3@!s7&!vA$3@i3A!s7&!tx%Ai3B!s7&!tx%Bi3C!s7&!tx%C!#LB,1Q1Vg02bfS=oQ1]f0O2Q=o!#[$;aO2S=p!$#i$=p!#UB%!$`e11eg02d1Q<TQ1]O2efDO6O6!+DC,LO3g02e;Q1A!#VV&DfMp+01_fAO6Q2^Q<1Q1:Q;\Q:Jg02fJQ:I!$R+<!$Lt2!#9,$!$R'_!$zY%!$jX$IO2S=q!#5:G=q!$y~1!#5/:!~d'5!t,$Q2wQ:I!$y8%f!{U%!$cx<8dO3O4Q2!%=I$JQ;\!&5-%!s4$1:!'v$7Q:Jfc!+2+7!$%%'[!+1}-p+02=Q2N!+$~%!$%%A!+8#%!$%%$!'@7,P!$1M,!#7s$<Q!'9\,fbO2!s3$QQ1AfPp,!$s$/f>Q1Sf`O6!sF&O!$'Z%SO4!$sC4fQ!sD-!uw;1!uw-`f_f^!uw1!+/w'fXfWp+02?Q2N!s[$!uwD!+0,0:J!ux+!%Fo,O4i3D4POSTpB113!$H=$L!us0!uS&!'d72Q:J!'d50_f^f]!u31!u1-fVp+02>!'d3$!u4G!+=0%!u45Q!%L%M!%T50!&JK+O1O1S=r!#i:2S=s!%BW%=sO2O3S=t!%S};!sd$!%S}+!%\$'9p!s<$9EO4S=u!%[xA!$}e7R!&dB%!s5&XO2S=v!s8/]O2S=w!%$''3z!%$'=!sX%V!&e=&=x!%$20f_O2S=y!sV&9G!s<&ZO2S=z!sl3T!sl+{!%<0%=|!%$TA!s_%W!s_+}!%$[&S=~!%=d/!sO%[O2S>0!se3U!se'>1O!&8h>!%$f&2>!v`0!&_;$>2!'FJ-^O2S>3!sa&!&/-&fYO2S>4!tM3S!tM+5O4S>6O4S>7!uu$>8p!%Q/9!%Q2$uO1S>9O1S>:!#p5+S>;!{25!%Q11=tO2S><O!%F<1JO2Q><!%F<2=t!%F<@!zD$O4O2S>=O!%F<,!s^$>=O!%s1U>5Q>!&ZP%>3!%Xs$>>Q3vQ:;!zJ5=}!z22`O2S>!&5\&9GQ>0Q!xH%S>@!%/>C!{q&S>A!ya+>B!ya6\O2S>CQ=x!yII?!yI'!y>'!{{+6xQ=zQ={O4S>DO4S>E!%/D'!x8-R!%Dc5!%bCA!yT&!x}7!%q~E!#57-I!#4q,>F!#5+3>G!#5+%>GO2O3S>H!#5+/!&?J-!sd$!#5++!%ZV':A!#5++>I!#5+/!~b5!~924;!xM+JQ49Q!|K'!%|Q8FQ!|;1L!|;D>HO2S>M!|;2>;O2Q>M!|;3>H!|;A!uS$!|;%N!|;/!s^$>N!|;K!{t%!#7@&>@O4S>O!vF3!zv24Z!zl-!y|/L!y|@!%ZQ3!y|2K!sk3!y|O!%a5$!&+5&>P!yr5Q!yr'Q!yr%R!%a73HO1S>S!yz-P!yz&9D!yg&T!yg<!yH%!}q8>!#7<&U!}j+>3Q>6!#:9%>V!#7B:FQ!#7:$W!y}/X!y}ERO2S>Y!y}3LO2Q>Y!y}4R!y}BT!y}+Z!y}0RO1Q>Z!y}?!y^E;!y^&S>[!v\376!#57->DO!%=A+!uy-!y}7!&sL$26!%i#$>\!s1$\!tM$!&dd'BQ7>!#aw%!%i8,5!s9'78Q26!%i1'!&u&$!sA$6!zx9V!tf3!zxT!#6019AO1S>!&iT%S>^!{+,!&%34>!&%3&>!&%3$>!&%3<>!&%30!&4Y'9B!#63,b!{JN>U!&-;'>c!{<1d!#63:!&j#+>eO2S>f!{7EaO2S>!&%02>XO2Q>!&%03>!&%0A!uV$!{7%!&%0/!s^$>h!{7K!zp5>U!&$X'!zp4f!#<m@!&0_$Q!&/p9!vi&!vG7!yu:!%c--!yx:1!#=B:!sb'!,;g$S>i!z%/!'qH,S>!'2>3!s$3S>l!zY'l!zY%m!&V7$gZ!z@&!#6l/!'1m-!&V40>!'qk,!&ps5F!ue12Q1wO1S>nO1S>o!te7!'qi&>!'qi$>qO4S>!'qi&>!'qi,!&OT$Q26Q26O3S>s!#Gi;!vS&TO1S>tO1S>!'q^/S>vO2S>w!&%r<!sn'7]!u#7xO2S>!'qo2>z!|HEmO2S>!'qo2>fO2Q>!'qo3>m!|HB!'qo'>!'qo/!s^$>!'3X$}!|EN>c!|73!#XK,!|650!wY37:!&Sj'>f!&T'+>!'qb->f!&T'6>zQ51Q>sQ>eQ>vQ>!'qR&>!'qR&!wu%}!s4'!'qU,>sQ!&T-->sf0O3S>~!s3$~!&T-S=xQ>C!#S9-aO2S?0!#S9H=!%Ri$S?1!#K~1cO!'~J&9GQ>3Q>!'od%!#KxA>0!sv&2!'qH;!sQ+!&pa%?3O!#K|/>c!tQ&b!tQ+6xQ=wQ=!';70!&SZ&>wQ>!'q7:U!#[D0E2K4pB113E!&SW'>s!&SW$!&S7:8g!%4C$S?4!&S+=8g!#=v&S?5!'V978m!t6&!$3:%S?6Q8q!sC'r!&SX$?7!#o_%?7Q8t!s2%g02hL!&QOC!%dT%S?8!tG&?!#p/$!'U]&?9f0!tq%f1O3S?!%jP&!u+%3S?;g02hlS?<fXQ:J!+d_'a2!+dL-6p,!+C9&!#^-&g02jRfXf>f7!$mk%Hf?f@fAf=O;!$zN$3EpB!'HX&!s2,013E!wJ,4L!wJ>?4!sF$!wA9?5!sc&uQ8vQ?:Q8nQ?;O1Q!'W~U?3Q=y!|Y/dO2!|VJw!s]%!|S1f!|S/?0Q?2!|SI3!ss&!|PC!~U%!|M:e!|M/>?Q?1!|M0>!'Ik'fX!|4/p-0!#lAD!#{w9!%h3X;iQ5SO!#|'0g02l<!s]7O5O8!'T+B2O6!#zqA@p-0Q?;!#z>+1!#pO,@f0Q6]!#pd$2127!s-%!{+=n0112<01!#8h$f0O1!sJ-<OD!s$'!sT$Dfcfbf0!%Eb$3DQ;\f0!#z?%Ii3F3WM!sd%Fi3G3MU!s3%Gi3H3STP!s3$Hi3I5REAL!sB%Ii3J2FR!s2$Ji3K4GOT!s@%Ki3L4SHB!s4%Li3M4LAY!s4%Mi3N4WR!#x6$3Ni3O4WR!#yn$3Oi3P3dC!}r%Pi3Q4dCPQ!s4$Qi3R9diet_hull!s9$RfQf=O6!uS%i3S3MI0!s3$S!#4c$!#4a/1!#4a+3Di3T3WMc!s3$T!sSA2Ii3U3MU!sS%U!sS'1!sS<V1E!sQ$V!sQ+1!tS;W3x!$$q$3Wi3X3x!y9%3Xi3Y3x21!s3$Yi3Z3x!%ul$3Zi3[3x19!s3$[i3\3x!%6'$3\i3]3x!%6G$3]i3^3x!%6c$3^i3_2x8!s2$_i3`2!%7x$3`i3a2!%8:$3ai3b2!+ZX$3bi3c2!+Zr$3ci3d2x!sn%dpB0121OC!u4%!s4$hO7i3e3Hsp!wW$ei3f3E!s3&!+\3$LODi3g3sf!zR$3g!zR/212!|4%I!s2-!s8+012K!#:C&J!#7L@8h!#7L=8j!sC$S?=Q7|Q?=!s='i!#;?%>!#;?&>Q?=!#;?'l`S??!&g_+?>Q?8Q?9Q8wQ8x!&E^3!&a&%P!#5-&p!&=R?F!#Iq02!#H\8!s%62!s+4cO1S?@!#HC4!s$7S?A!s95!&{c&?!&{c$?CQ!&4l'!#L2-!sa$!#L2%!&4_2!s+8{O!tR:DQ!&4a$?D!t?%EO2S?!&a[&!vg&>w!vg8!#J=1?CO2S?G!#J=18PO2Q?G!#J=2?!&z$A?!&`7'?H!#J=-!s^$?H!#J=;!#<R%!&Uf9!&i7%!&_,,!&]^&!&-,0!&=z40!#Iy%8P!&3x+?EO3O3Q>wQ:eQ8OQ>v!vg$EQ>}O5!#IW$?<!vP$!,cc$+01Qp!%qr0!%r+%Lp+0!$_3$Jp!%qR'Q2!sJ$Fp+01Ep+01Dp+01Cp+01Bp+01@OC!}lI!#:48!sJ&<!sj&J!sj-J!s+4!sp%!+i1%Q7\!~^%!'87;u!~^1!'7u0v!sc%!'7e5w!s]/0Q7yQ!'7<-{!tC&!'7#&83!#3O%!'v]&8!+jh$S?J!#3I&JQ?I!s2'?!'3W+?JQ6MQ6NQ87Q2w!'3[$O2Q=FQ=IQ=JQ=LQ=MQ=NQ=OQ=PQ=QQ=RQ=HQ!$I[$1VQ<[Q<]Q<`Q<aQ<bQ<cQ<dQ<eQ<kQ<lQ<mQ<n!%Fr<!+;_%O5S?K!$BI2!%&x$<<O2S?!uR$M!$Bt,!$C=%!%'z+PJS?N!+<B%3S?!wN$80O2!sQ$S?P!%'u/<>O2S?Q!s:1=O2S?RQ5GO3!$Ce'O2!$DA%!tm+!tT0H!tT0Q!t4+!t%+?R!sK&!sv-!$D_A!#E+%f3!+=523!$Du,!s2-!$E'$!sa>;N!sa=O4!#F<y5c!$3n%80O2S?!#FG2!%->>!$BL?!'wF$HO2S?TQ5cQ!t$+O7!#G$,!uBQ!$Di:!tW??!#Ho0O6!%zqI!$w#06uO2O3!$Fq'g00bDS?U!t/&!uc%4e!sJ$?T!%{'-!$H2_!tI$7pO2!v_$T!wa4!%^p~!%^pA!sW;VQ:pO7S?VQ!'yh+!ybC!$IZ@Y!%fVN:!$;~+5lO2S?W!z4-!s$%!%32_B!%sf@!s%$=K!%3:$2wf2!$[2/Q=G!$IR+!#Wf$1Bf2!ys$!$\T'f4!%zU%!$SB%!#8:$f!,'>$!%Ve1!$=\'!$J~$wf3!$=Z&:O!%V%,2sQ1!%Uq$f4O2S?XQ2sf4!$V5/!s+8!%4PC!s+$!%u?+;3!%Tx,!te$7O2f8f7Q2@f<f=f>fPO<!w4$7i3h6!$DC$pB213hi3i!s6%!$F;$ii3j!s6%!$F:$ji3k!s6%!#Q/$ki3l!s6%!$F8$li3m!s6%!$F7$mi3n1r!s1$ni3o1q!s1$o!s+$!t0%!$H=/!s+$I!vJ1!,/b%sQ2@!yb&YO2!$>7$g02mBQ7eg02nPQ!+}K$9:O1S?ZQ3RQ?Z!#Hv/>nO1S?[!#F8$\O1S?]Q3TQ?ZQ?]!#F=$^O2Q4nO2S?_O2S?`Q!&Yh=2!#IA0!s;4!#nl-!#Ga6aO2S?b!#@?%<S?c!&[>2?_!'Xn$2Q?cQ!&Za$?b!#xs-?_!$At$Q7e!yz%S?dg02o0S?eQ7dQ?_!&Zq,?dQ?b!'ny+?`!s5&!'=o%eQ3aQ3eQ19g030IQ3eQ?ZQ3QQ?^Q1g!'+6'5O3O3S?fg0311Q7eQ?^!t2/fQ?b!&[}D!s+57k!'<i&Q8<Q8>!#^g+S?g!&br3VQ8?!'%$$?hQ8Y!#Hl09!#^X>8`!'$b;!'Ym78=!'B_+!'D$&6xQ8!'MF&O4S?i!#^F%7e!#Iz-L!#P>>2!yK-!#PJ0?\!y9/!+g[3S?!+gK&?!+gK$?lg032?!#OJ%!'ff-?!#tV&?^O2S?m!$AK5!vy/!vh2!$=Z$?bO2S?n!vs0!uf+!#|=4!'e4+O2S?o!v,8!#O\2!~-$p!#O\17eO2Q?p!#O\3!+edA!u[$!#O\$q!#O\/lO1Q?qO!$<bU7m!'CA&Q8UQ8:!zW/r!zW4`Q8<!zW&sQ!'Bj'!'p#$!'Bj&!zW:!+s^;!'E7$!zW4V!zW,!sv'6xQ88!wr+S?t!wo&!wP1M!#~35!}n$!'on%g032kS?uQ1UQ1:Q2dO2S?vg033LS?w!~/%O1Q1X!sD%!#y{<!-He0?xO2S?yQ<@O4S?zQ1OQ?vO1S?{g034WS?|!#32%1`Q7}O1S?}!#z9<2!t;4!#WY09|O1S?!'\[H@0Q?xQ<@Q5W!&'3$!&T%%WO2S@1Q3J!$Vn~!$Vn3!#Ah$?}O2S@2!#Ay+!v\$@3!#BYHCQ1VQ@!+?=+!s7&2!sr&@!&z{$@4O!$WBI?}!tN$Q!%3T$?x!&3_$1BQ?}!ss$S@5!$WUFO:g035iQ?vQ!y^,O2S@6O6g036JS@7!sC1Q1L!s7$zQ?{!%ur$!#9J<!}D/!}32?n!}30!{~C!$-F<2!y{0!s/6!s5-4!$-&-@8!z559!s95:!#8&%@:!wh%;g036kS@<g037WS@=Q3I!#885!sq$!sW$>!sD78!$-I,QQ1`!ti$S@!&y:$QQ@!&y:$@@O5S@A!#8t6!vx=!#8t$1pO2S@B!w'9!$,;=>tO1S@CO1S@DO1S@!+x''O2S@F!#4b9S@G!#97/@;O2S@H!#971?oO2Q@H!#972@;!#97@!uv$O4O2S@I!#97-!s^$@!,GM$38CS@JQ!'xj+!to%!#A}$?b!'?K+@@O3O3S@KQ<@Q2zQ1<O1S@Lg039YS@M!#BH$:BS@N!s1&`S@Of0O1O4S@Pi3p2bspB013pS@QQ1!w:%UQ1Ug03;`S@RQ1=O2S@SQ1XQ!s4$g03<IS@Tg03=2S@U!xp$:Q@>f!'Gy0!'XO-8\Q!'Wx-?n!'Wx/8cO4O5!x7$!uW&oQ50O3!wc'O5S@Vp+01NO!&dU&1!#<I%@GO2S@Wg03=bS@X!%DG$1!-2Y%Q<HQ1pQ@Kf_Q2!,3:$MO!,:k$MQ1qO2O2g03?8S@YQ@KQ?xQ1BQ1fQ2hQ<HO1O!'';&@K!#G4+!#G1$?bO2!{:%!#GO-a!s9&g03@LS@Z!wo$Q!wi$Q7@!sF+6S@[!#8N%?xO2O5O:g03A\S@\Q@WO1O;g03BjS@]!#4T/9!tV$:g03D@S@^Q@VO1i3q1v!x,$qg03DhS@!&8,&@KQ?yQ<@Q@[f0O6!w?$^!sP%S@`O6Q?u!#5]2!#<Z'p!#<-$@aQ?{Q!#;y'?}Q@0Q1o!#:d-!#:Y~!#:Y8!#:N-1oO2S@b!#:NNb!#:N'!#:8O1o!#:8'1o!#:8$!#:,JQ@6O6Q!#9k9!w%$!#9kB!|W>@B!|W+S@c!|Z'!|X$!#520N!#9nJ!#P~1FQ?@O1S@!-Vk,S@e!#9K4f!#9K&f!#86$gQ@<Q!#9A-1`!#Rw$@h!#9',e!#9I&i!#9I23!$A5$@jQ9EO5S@k!#9%/!ua%!v0&!'cQ,8aQ!'bz-!$aY%1O2S@l!'c,+@mO4S@n!#J}9!#8o0o!vc8O7S@p!#8o0gO2S@q!#8o1@FO2Q@q!#8o3g!#8oAk!#8o'r!#8o/gO1Q@rO3dQ!#8j3N!#69%1p!$O+$@s!~[$QQ21!yB$UQ!#7i,Q@TQ!#7_+i!#7_1!s+58T!']<&!'\m&!#Kf'@t!#Kf3^Q8!,-o$S@uQ8}!zl1:!#Kf>9!+<V;8=!x%%v!#Ki3[!$Mf'@w!|&,6x!#U9&!s$&!#9U-@F!#9U3xp+01O!#9U4pO2S@yQ!#9P'!-B<%Q5DQ21Q@sf\!#9P42!#_p$@YQ@sQ1!-qp$oQ2h!,+C%!#9K&s!#9K21pO2!$Si31o!s9'@ZQ1p!$Si-!sA'6S@zg03F8Q1oQ5D!$wW$5O:Q@\Q@yO1O;Q!#9A4s!tR$^Q@x!&{I$3qQ!#92+s!#8R$Q@zf0O6Q@`O6!#4O2!|N&!|/:!#3l9!#W542!#420!s8/!++5'S@!#~W3S@|!s95}!#42&}!#3B$~!$U+0!'bD,!sd$!$U+51`Q!t:$!sA$UO4SA0!'b$6!#769!s+&!+X505wO2SA!,Tk'A2!#7Z-Q2YQ@m!#FB<FQ@DO1SA3!u]+2SA4!#4A9!#4>0~O2SA5!#4>2oO2QA5!#4>3~!#4>@!u|$O4O2SA6!#4>/~O1QA6!#X@D!#3'-!~r/76!~r9!~E/!~42@l!#;8+A7!vY&!v21O!#Vz5!$]y%OQ3bO3SA8QA!'WZ&A8!}>32OO2!&#=+O2QA1Q78!sc$!,aJ$Q7@!,#E/!$]{'!#gS$3GESA!-i]$!sx$1!-jc$A:Q3RQA:Q5rQ3T!s/%!zg$A;O2SA<O2SA=Q!#g135sO2SA>!#f@&!#ey%A>!wO%!s1$QA>!#eI+!s\&qQ2?QA<!u6%!sE-A=!s5&3_g03HRSA?!tx$g03I>QA:Q19QA;O3SA@O3SAAg03IiSAB!uE%A!+Ve-AAQA>!#e^D!xk;!{q&!xk-!x>C!#3\K!#3e0!#@K$SA!+UY/SA!+UU4A!+UU&A!+UU$AFg03K8SAGQA!#d'6A!+UZ0!%#%-!tB$2O3QA;O4SAH!#3M5!v6>!#3G$A>O2SAI!vA9!#@G4!#3+0J!{x:!#3+/AFO2SAK!#3+1A4O2QAK!#3+2A!+UTAA!+/~'AL!#3+-!s^$AL!#dFV8>!'wn&!'ka&!#?^'AM!'IK3QQ8b!#?^$AN!'_T+A2Q4Z!#>~%!#?^;!+cU;8VO!#dF6^!#dF+!w}'!#4J%!wr&SAO!{2'!wP0P!#4J5!|V$!+U6'O!u'$9QA1!}u$SAPQ!~r5xO2SAQ!~r+!$4L$5wQ!%w=%!~d,f0!#3l$2Q!sU+>!#3I&QO2!#5H%A!yI$RQ5>Q5wQ5?Q5w!&a2RQ!$2W,Q=l!$/t+SAS!%p5M!%ok9!%;[Y5c!&3s-P!&4dY!%pp$!$Nr+!'$y22!u%l!$%3%!&5v/!$+,Z!&c]~!&c]-!,E|g3=O3SAT!,$25;PO!&]fM!y#C!#hv'AT!#VB&!&>='AUO3SAV!#VLGAV!'<o5!,%4f!s+$!&]j%!s+$R!}#B2!&5D$w!,D@%f!$+2'f!%a2$!'-n%!$+E0!&9x%!&\w9!$'S%!s]-!,%h%3!,%h/!,:F'!t/-25!sS&3f4O2SAW!v~/XO2Q2wQAX!'>z8!$,[6!&\KMf0Q6@!&[d/?YQ!%SJ&25O3SA!s6-@O3SAZ!,;A%2f9fLO=!#ZhA2!#A1,!#BC'AR!#6^-e!sE6!#Bb&!sE-AP!s5&3_QA?QA1Q!#BK$[QAB!s4$!#BD/[QAQ!#BDD!#;V-!#;E1AI!#SE&A\!#?+%!#:;A!#BGE!$#L4!$#C'!$-y$A!$qM3SA^!s95_!#BQ&_!#BQ$`Q!#BL-1`!+Kn$Aa!#BT,^!#N{;!tB$!#BT+b!%BAG8>!#BN&QO2SAc!#?V7Q3|Q!v\4!#n48FQ@CO1SAdO1SA!#^i+2SAf!#>H9!#Br0`O2SA!$}Q2AJO2QA!$}Q3A`!#BrA!$}Q'A!$}Q/!s^$Ah!#BrW:!+}A&!'Y#&!vB/!sP/93Q8]!#Bo%i!+2S+!zP&V!zP%j!$$:;|!#Br;`!#Br69!,#F'!{c,!#Br%!#D&%SAk!{]'!wP0Q!#Br6[QAQ!#Br/g03KdSAlQ21!#Hh%mQ!$6v4BQ20!#Nq%nO2SAo!$68'Ap!$6822!+a\&!su%!&E/$ArQ!sP+AoQAp!#C4&o!#OW+oQAoO3eQArQ?eQ5sQ20O2O6!#Q~3!z3$sQ!t$'tQ7@Q20!s6%!#3e't!ss&!s5&m!s5&!#S7%!ub$3SAug03M0SAv!uu'!sg,uQAo!$6LV8:Q!|{+!y_1SAw!|~$!y2&!w}C!#4\<!#4M6!s%+A!+~Q4Ax!s95y!#4O&y!#4O$zg03N>SA{!+~V8!si$!#4L+!#ie-A!+~V&@jO4SA|!#4L5!uo%!s2&!|B1!#4R%oO2SA}!|M&!v>2!#Oz5!#4-/~!{\:!#4-0zO2SB0!#4-2fO2QB0!#4-3z!#4-A|!#4-&B1!#4-/zO1QB1!#4-W=!yM,!+IE1B2!#`#,!+C%,!#Oi%!+Ha3!+8f-94Q!+GL-@l!w%+SB3!z>'!v_0!%3^6!{s$!#O11!#38$QO2SB4Q!#38:xO2SB5O2SB6!#38'B7!#38<!su$8!~6$B9Q!sP+B6QB7!#38%B6!#38'B6QB6O3eQB9Q?eQ5x!#383AsQ!su':!#3,%!s6$!~D'B:!sh&!s5&4!s5&!#3,+QO3SB;Q!#3$%Q!sb/;QB6!#3$D!x+>A}!x++SB<Q2YQ!wZC!~rC!#@S-2!s%1!s>'!+dJ%B=!s,%!+$o4B?!s95@!#34%B@O2O3SBAQ!#3/-!~l/!sd$!#3/8B!+L30!#A3'Aa!s{%BO4SBC!#3E/!v4%!{=D!#3K$B6O2SBD!{H+!#hO>AdO1SB!#uj-BF!{l:!#3M/BAO2SB!$jG2A~O2QB!$jG3BA!#3M@!uc$!#3M$!$jG/!s^$BH!#3MWV!#3M'!']1%!#@U4!$jt-!zD&!+T<$BIO4SB!+E8-!+9<,!+J21!#4$,!w-&!v_1!+&I6!|@$!#?d2NjSBKQAo!,?@%3!-Ng'!wt+!,7h%SBLO1SBM!yL$QQBM!yL%NO2SBOO2SB!#\@4g03P7SBQQAn!sy0!-N$,BR!~}%S!#\d1A!+_A$!#Lf,BQf0Q!sU'TQ!sX+!#\g&BS!#\g+oO2SBUQ5>QAnQ5?QAn!'>sUQ1!'Q{~!'Q{y!#Z?~!#Z?-!#ZV=!$^YA!,up/1Q2P!'SM-BV!#Z;3!#ZAq!#Z>$20O2SBW!,x%$BX!#Z<GBX!#Z<1SBY!'U3a!#Z54B012SSBZ!zVC!'UZ7!'7p6Q1?Q5f!'qM%uO2SB[O2SB\f9!#Y_-O!#Ye42!,Y$$B]!#YV$B]!'{h&B^!#YM3!'6lSSB_f0Q6?!'6B;5sfO!,\VD!#Y23BQQBU!#3+%QBS!#Y22!sE%!-Z@$!#4c$`!sP4BP!s5&3_g03PUSBaQAo!$@i+BNO3SBbO3SBcg03QASBd!sG$Q!sA$!#@-+cQBS!#@->!#88IBD!#@4,e!#8;@!#YXT!s552QB!+W:%SBf!s,%!-YJ4B!+8r3SBi!#@3&i!#8h$jQ3jQBa!#?U21`QBh!#u80!#LW,B!-Yc&BNO4SBk!#YbH!,mQ%QBSO2SBl!#<o;B!+J4%!vf+!#LJ4!#?{0m!#<B9!#?{0jO2SBn!#?{1BFO2QBn!#?{3j!#?{A!$6d'Bo!#?{/jO1QBo!#?{W`!#YR'90Q9!,=W=9UQ95!%Ar$!+5['!#@1%!+5[$Bp!#LX-!+4r7!#X}&!+4r-BD!#@r'qO4SBr!{,'!v~0!+4u6!|T$!#Li0BKQB6!}u&sQ!#Li3BQQB5!#>g't!#?>1B5!#?>+BTQ!sF+!#?+'t!#?+'!#FN$uQ5>QB5Q5?QB5!'VyX!#?/~!#?/~!#?/~!#?/'!'Vd<!#>$VAU!$wN0!#?6$Q!#?64!#?8,!#=\z!s+$TSBv!y4F!#=eK!$vp-!#ok%f0O2QB[!$vn-!#=k/!#=Ff!s+$TSBwf0Q6>!'Lk>5x!$v]+!#=OQu!#=O't!#=O6uQ!#=D&!sE-Bs!s5&3_QBa!~w$bO3SBxQBdQB6!#=+4xQBt!#b6W`Q!#9O'!#6C4BpO4SByQ2YQ!#53B!#=:B!#V36!#=7'!#=$&z!#<m4!$?t4B|!#=$&|!#=$$}!#=$/1`Q16O1SB~!#<m,{!#V=<z!#=0-C!$?i0!uq%!v`<!$?c&Bt!&%'&!#kK,:b!#k=$BqO!,pU@2Q>uO1SC1O1SC2!u_+2SC3!#9=9!#==0}O2SC4!#==2mO2QC4!#==3}!#==@C!$?c'C5!#==/}O1QC5!#==W[!yx,TQ8|!#==<:aQ90!#==%!+4{&!#==$!+4{$SC6!#of:76!+Ka;3O4SC7!#oi5!%rz'!#>S+!#=j%!#>S$C8!x#+!wP1U!#=g6xQBt!#=g-VQ2FQAnQ7xQAn!'z_%5rO2SC9O2O2SC:!sJ$!,:nR[Q4a!vk<!v>=!s+&!$GT0!#?9$2FQ5mQC9O2SC;O2SC!#|q$!{53!va'!v4H!&C'%!v#,B5Q7xQB5Q!ut'=!utZ!u6/C:!sr%>!v/_!vm'!uabg03RPSC?!$Qp%T!&bY%p!&l|%2?fNg03ScSC@!'8'0!'~y-9Q!+,aK!#<e?!#Bs~!#Bs~!#Bs~!#Bs@!'r><!'q{<!'q`<!#Yf@W!#CR0;T!#CM6!#CS1!$yWE1!$|HUFQ!$|@ICAO2!u,0!#E2~!s+$U!s+$V!s+$WSCB!{fO!#EMP!'l~1Q2sQ2!%qM$CCf=!#ER6!s$%Q2sQCA!+9nD!#E_L!s+$!'km/SCDf0Q6=!'kgM!'kU$RO?!#F'@!s+$OO3!#3vFQ1!&lo6!%Pq+HO3Q5I!&l:3SCE!#42'!-d%Z!$CIF!&j\'SCFQ5PO7SCG!$COZ!+;gu!%LP-SCH!+;W'!tq+CH!$@]bSCI!wv7!$?m/!$@>%SCJ!{x0QAY!-\|&Q2cQ1Vf!+8o$SCK!$>kRSCL!+;X$!+6T$<X!+7o%HI1Q;>O2SCMO2SCNO2SCOQ;CQ;BQ?YQ2@Q;Ff>p,2R1!-RuB!-mHP!z>P!yJ~!yJ5!#;8<CHQ!-f?+!y9n!s+$DSCP!vI:J!#5~4QAYf7!#5D'!x~U!s+$DSCQf0QCNQ;G!xb1H!xb'9!xbm!#A0~!#A0wV!+GF85V!+GF~!+GF-5f!+G+/5e!#:kLf0QCMQ;I!xH+!#Fs'2R1!+@_BSCR!#9qN!s%$!-vs,!+9RD!$X's!+2B,R!$X'Y5T!$X'1UO!$X'\CFQ5_!sd\!+5c_3=!-uA%;Q!-Z:+!%\B$!#zpB!+4sC=Q5c!s|,!$UCS!%[_$!+4;<!yr;!$U1-3O2f!/gq&sf3!$U1$!$xy%?Q?Xf7!s0%6d!#<R&Bf3f5!s\%!#yx$!sb'!sn$2wf4f!'1E,!%ZiE!+1e;!#<P%GQCOO2SCSQ?YQAYQAZQ2@!#P|+!}@&f2!#6b&;!#6b~!#6b~!#6be!'o1B!%bv,1`Q7~O1SCT!'w}$@O!#NLT!+Xa$d!#M?h!#7nJf5!+X8$!u/$!#Ki-f1!'Ji2!#7|D<X!#7|2HI!#7|JUO<g00<[SCVQ!#a^$2cQ1;Q@LO1SCWg03UFSC!%'h&Ug00;5SCYQ2F!'JJ$G=SCZ!$O;$C[Q7xQC[Q5W!uE$1SC\Q<@O4Q3rQ@Lg03VKSC]!+{q$SC^O3i3r1wpB013rO2Q!tP/CWQ!tC+VQ!sn'C^!#u~$3r!#\zT^!#\z/!#`{/WO2SC_O2SC`O2SCaO2SC!,/j$Q:_Q91O!#d1<wQ9T!#d1%!+st&!#d1%!+stH!tb2!#_^'!tb%cO2SCdO2SCe!#`q1SCf!$UP3!+t,$!#de1:a!#de+!+sx,BD!+sx2!#^q0!+sx,!+5|&!w\2X!w\0Q!#_1'Y!#_115wfSQ!#_+ZQCBQ!#SYZW!#SYbQCIQCLf0Q!#Ll4C!#Ll_QCPQ!#H4<C!#H4H!#BnU!$ss,!#Bn~!#Bn9!#?`+!#Bn[6Z!#Bnm!#WPE!u%-!#C@~!#C@@6ZO3SCg!#Y0/!#CCI!#<6F!t5$CgQAUO3SCh!t/'!sa@Ch!'FD2!#C{~!#C{82!#C{/2!#C{1!#Y?,3O2!#D/3AWf5!#D%2!$qS%4!$r[$!$qP'Ci!$>x$Ci!#Yn$!#DAg!#D6,!#D3'@!#D6/C!#D6HCUO<!#<#;ZQ!#=?&QCZ!$Y=$CjQ7xQCj!#=:,k!#<J2!#<y=[Q!sU5!#<yS9UQ!#<M&3r!,/8%XO2SCl!#;^+!,2&%!#<h<!sP+9T!sP$SCm!st,WO2SCn!,211ZO2SC!-M1&!#=;$:w!#=;8!#<K4:y!#<K6!tS,!&]A%Cp!-AR4YO2SCq!sR&!#<i$:a!#<i=[!#<iC]!wL0!$9F%79QCa!$R]%9EO2SCrO2SC!$9Q';!/qH$Ct!#Cd$QCt!sw,_f0!#C/'1:Q@PO2SCuQ2Yn101!&LS$21013p0!-oR%f7O2SCv!$_t'Cw!$_t2C`QC!$xJ$!sB&VQC`!}z$cQ!tR9Q4`!uK&!tH:!t>+>Q3OQCW!#E,$QC]f6O1O2QCW!t'2f0!sr;SCx!su$i3s1o!{,$s!u7%f!-mu&CtQ4Z!tA,<Q2nQCt!ut&6O2SCyO2Q@MQ19Q@N!s+$O!tY'1O4g03WPSCz!s6$6!u\,^QCa!u\$f5O6!vF&25O2SC{Q<2QC`O1SC|!$nm4!#Ek$}!vr&SC~Q7@!w&+6!vs<^QC~!vsBy!$44%!sf;s!sfG!%Oa$Ca!%R}$D0Q@Z!zL$!%Mf$SD1!tr'g03XZSD2!t-+D0!%SQ$O5SD3!t\0!s5$QCteO3!%_6=!vm&SD4!%_6/!+q71C`!%_?&!+q2$!%_A$!#EQ$!z[%!#5z$!'d_,WO2SD5O2SD!+s]$?!#No%`O!%]C&C`!sL&7!+si'!#FW,!+sb$SD8!#9'$!zu$!&F0$!tj/!t$%6D!s+$CQ!,4v1!&/W$;=O2SD!,#@$!,$J+QCTO2SD:Q!,$H1!s=%;Q1?QCC!u,+6!/12$!,$R%!/Bn$!,$A46!s]$!,$0Bf0!,#~,!+|+F!s$,!u~%f0QD6g014gSD<!v&+O6SD=Q!v+>!uy/!un/!uc%2sQ20QD6O2SD>!s7&D6!uopQD6!upFSD?!s?;@!z'6HI!z''AO2SDB!z'+QD6!z+$SDC!s4$7Q1BQD6!,?~$D6!sx%DO!yt360!ykB!veA!vZ-f0O2Q!uC;!x8+!uB'Q2?!u>&EO2SDFQD<Q2?!xE%G!t^hQDF!t_>SDH!v|&!tZ%C9O2SDI!vm,!$s%$!~1%J!#AM%!#~w%DK!xL$K!#AL%SDL!~C+DL!%{r'!s\-QDAO2QDJ!v+1SDM!/7n&s!wK`!{2&JO2SDN!uv'J!tI'E!tr%O!sh$!{=FB\Q!{=BJ!{=8SDPO2!s$E!~2,Ig00hgSDQ!xz$r!%ny\!#P[A!&E,+rO2SDR!#KM%SDS!%n';!$aF$!sV%T!%mnBSDUO3SDVO6SDWQ!zy]!x%$!wnM!xg&5QD!'[M%DI!/WE%Q!wPISDX!'xl-!}C$Y!++#,W!#~h$DZO1SD[!s<%!sT'!'u\%W!|/$!,6`-!sl$\O!'sF+D]!'y&-!sE$^!#NR$!s4&_!u@-!'i9$QD\!|i&!sj'`!'y=-!s\$aQ2w!tq&2SD!+w6$!s7$!sj%sQD\Q!'uz/Dc!'yH-!sj$dQDZ!uc&D!&z'$!sR'e!'yH-!sR$f!sR-\!#9{&!sV+gQD5!sA%Q1VQ<q!#54+hQ!vY'Q!1GK$!vU&E!vU$!sN,i!vQ/jQ<y!sA,kQ!vB0!#Po%Di!vB2lQ<}!s[,mQ!v30i!v3&i!v32nQ=2!s[,o!u[-E!v/0pQ=5!sN,q!sN-iQ2?!sN,rQDE!s=&!v#$!#:Q0sQ!y^/!+2_$!v/'A!y^+!sV,t!v3/uQ!+2P,!sE$v!v71!+9y%Dt!v72wQ!+2H,!s_$x!v;1t!v;&t!v;2yQ!+28,!s_$z!uo-A!v?0{Q!+23,!sR$|!sR-t!sA&!sV,}QDA!sA%!yH&!#9U$8!%IM%SD~!yO,!sA%9O2SE0!vP,<vQE!#B9$!ya%!s3+!t3+E1Q<y!s>'SE2!vM07x!s~&:O2SE3!sJ&!#t~$QE4!vb1E5Q<}Q!sL+6!v^0!sp+;O2SE7!sJ&8!vs%E8!vs1E9Q=2Q!sL+:!vC,<v!sm&<O2SE;!sG$!w%/E<Q=5Q!s?&SE=!s`,!tO+=O2SE>!s`%E>!s`,?!vK$!s?%SE@!sZ0>O2SE!,UK%EB!wS0F!%Mz&!wP2GO2SEC!wP1C!wP/C!wP2!wM$!s;%!wJ9HO2SED!tS&E!wJ&E!wJ0!wG$!sI%!wD9IO2SEF!sj&G!wD&G!wD0!wA$!sI%!w>6JO2SEH!w>3!w;$H!sZ2!tC+KO2SEI!w8&I!uf,vQ!s<'!sT/L!vo'!#5{%!#lF,!u,%J!#6+,!sC-!w0/!s[5KO2Q;?!{^/LQ<y!sO6M!wC0;?!w-%;?!w-0SENQ<}!sd6O!w=0!sd%sQ;?!{F2PQ=2!sd6Q!v[,EK!{=0RQ=5!sW6S!sW,;?!sF/!s`,TQEK!sF&!vo/!,NC,EU!vo3!sC%!vo5!s[/VO2Q;@!vo/W!vo,!sO/X!vo1@!vo&@!vo2Y!vo,!sd/Z!vo1!&ZQ%;@!vo2[!vo,!sd/\!vo-V!vo0]!vo,!sW/^!vo-@!sF/!s`,_QEV!sF&!z`1!sl,`!z`5!vo9!s[/aO2Q;A!vo/b!z`/!sO,c!vo1A!vo&A!vo2d!z`/!sd,e!vo1A!vo&A!vo2f!z`/!sd,g!vo-!+8@/Eh!z`/!sW,i!vo-A!sF/!s`,jQEa!sF&1VQ=TQ=VQ=WQ=XQ=YQ=ZQ=[Q=\Q=]Q=^Q=U!sP$F!wA$rQ<xQ<zQ<|Q<~Q=1Q=3Q=4Q=6Q=7Q<w!sP$H!sz$`Q=bQ=cQ=dQ=eQ=fQ=gQ=hQ=iQ=jQ=!tL%J!sP$:Q=<Q==Q=>Q=?Q=@Q=AQ=BQ=CQ=DQ=;!sP$K!xg&!#}~&Ek!x^,An!xU0!sI+lO2QC_!xL/mQ<y!sF,n!xC0C_!xC%C_!xC2oQ<}!s[,p!x:0!s[%sQC_!x:2qQ=2!s[,r!x1-l!x10sQ=5!sN,t!sN,C_QAn!sN,uQEl!s=&!v#%!$#C&Ev!v#,B5!v#0!sI+wO2QCc!v#/xQ<y!sF,y!v#1c!v#&c!v#2zQ<}!s[,{!v#1c!v#&c!v#2|Q=2!s[,}!v#-!+N@/E~Q=5!sN+F0!v#-cQB!sN,F1QEw!s=&1V!&}@M!#Q{:!&}L/!&}d-fQ<gQ<hQ<i!&}d=!s%wQ!#v%-!s%B!&}505H!&}k0FO2SF2!$UN0!,'V'5O1O2SF3!sS'BO2SF4!,'a1<?O2SF5!$V92?Q!sN,GQ;hO3SF6O!1vh'!t`$IQ!'$d;HO2SF7!t93CO2SF8!s:&F4Q?M!st-!sO%I!sX1EO2SF9!'$C%!tC&!'#v+N!s+$!%xD$!yk$:!'%E$F;!u1,!so&IO2SF<!'$7,!s$'!w$3F9!uI3!vQ-?L!'&y%!'%M-!t<+!sX,2!up3DO!wk'!uv+?Q!w4-R!vy,!'&%M!'&557!,[P/=O2SF=f>!'&,/4!sY2>!sS&9O2!sF$2!si08O2f5!t91!s>$;O2SF>!t%/!t51!''>-!t=3!ss4:O2SF?!ss3!sG->O2SF@!t043!t&26!t&6<O2SFA!tw?O4!%|~~!%|~8!''o$wO2SFB!#^T&FCQ;!0A,ZFB!$0?/SFDQ;V!$0BG!s=9!'+cWW!'+c1SFE!$ByI!v,%5O2SFF!+LQ+!'+Y%W!sF'k!$~i$!s3$99O2SFG!'+dN!u`m5X!u`4H!u`IBX!uU35X!uH';O2O3SFI!s6&>oO2SFJ!uXe!zNF5!%Jq&SFK!$3r_!#fs$!$6M+!$84B!tJ/O7O8SFL!u\Z!wHK!wB%BW!&&L$FM!wV<:RO2SFNO3Q6Z!wKe!vvE;W!|3G4fO2SFO!w{2P!th_!vWJ!}P55XQ5TO3SFQQFO!vA~!vA+!#n-F!03i'H!#A5$!#n3'FSQ;[!vF~!vF'!tP&aO2SFT!yt7!z6$UQFR!vQO!$SI9!']b8DO6SF!,l?REO6SFW!s[RFO6SFX!s[RGO6SFY!s[RHO6SFZ!s[RIO6SF[!s[RJO6SF!,t0RKO6SF]!s[RLO6SF^!s[RMO6SF!0:/XBXQ3;QFM!#7D'!tGPNO6SF`!s[ROO6SFa!s[RPO6SFb!s[RQO6SFc!s[RRO6SFd!s[RSO6SFe!s[RTO6SFf!s[RUO6SFg!s[RVO6SFh!s[RWO6SFi!ylXFJ!'kT0!tGQXO6SFj!s[RYO6SFk!s[RZO6SFl!s[R[O6SFm!v6X!#8F$FTQFBO3SFn!}2$!--f&SFo!tXR\O6SFp!s[R]O6SFq!s[R^O6SFr!xzYG!%&50Fs!t3;_O6SFt!$fE-!s$U!#;|Y!u8@!$Ug$!#NT,u!u8;`O6SFv!$TKa!#79$!,Y^$FM!$UZ$Fw!#GeG!yv&w!'2[1BX!-O;/BW!$rq$BXO!-#=-SFx!'NZ&!s$1!$U2Ri3t4__x!'os$ti3u4__x!'r8$ui3v4__x7!s4$vi3w4__!'o6%wi3x4__x!'ow$xi3y5__!'o_&yi3z!s5$!&js$zi3{!s5$2!s5${i3|!s5$!$QN$|i3}!s5$!'p'$}!te$!%:@k!s+$Xi3~5__p1!u\%~i40!s5$!u]$40i41!s5$!u^$41i42!s5$!u_$42i43!s5$!u`$43i445__p!'ru$44i45!s5$!u`$45i46!s5$!u`$46i47!s5$!u`$47i48!s5$!u`$48i49!s5$!td$49i4:!s5$!td%:i4;!s5$!td%;i4<!s5$!td%<i4=!s5$!td%=i4>5__p3!td%>i4?!s5$!td%?i4@!s5$!td%@i4A!s5$!td%A!#d0U!s%SQ1!#d`K!$\%-5O2f>!$[?'!+0:$f!',F$<s!'Ul'SFy!#hX$f8!#j|&lf?!$[|%!#|F&DZ!sV-z!#i0%!#|J$3O2SF{!#k_'!sa$;!sa/!#kA+f6O2Q2wf6!#k?0F|Q!sz26O2SF}!sz,@!$]r$!sz1fFQ2wf!#xB0!so+f=!sd,:O2SF~fA!tc:AO2fI!sg:F~fB!s]-1?fKQ1?fLQ1?fMQ1?fNQ1?fOQ1?fPQ1?fQQ1?fRQ1?fSQ1?fT!t4&E0QE!'YD%UQ1?fVQ1?fWQ1?fXQ1?fYQ1?fZQ1?f[Q1?f\Q1?f]Q1?f!,|u&1Vf!-K7'f!ur$`Q1?faQ1?f!-1I,=f>!xP%Q1?fcQ1?fdQ1?fe!sl,!-LJ$ffO2!s$_!t@'!$bX%?O2fh!s<+E7Q2FQE;f=O2SG!-E2'QG!$Me%1B!sI'AQE!%7-'!w#%!s+b!$b};3t!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}pB!%Ftn!s+$X!t$$~pB114!u&$41!s+$2!s+$3!s+$4!s+$!uB$4!uB$47!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$!u0$4Af0Q?Y!xr,Y!y`%!s3%R!s3$O2SG!,>|%fg!s8$SG2Q;EQ;DQ;B!s?&n!s?&!sa'u!s6&!+w=$Vf|!s6&5!$tq+!|r'!$bv%Q2w!$f-$!$Cu%6;Q6:Q69Q68Q67Q6!$F>$0!~c%p+01!,o[$D;Q5nQD:Q6^QD9!$u_0!sw$Y!yp%!t9+!/wK%1Vf9!tb&6!s6,@O3SG7fap!'x|&L!sY$!sn$p+01Df`!$#7$!$hz&+01Sp!'ym&Z!te$f:ffp!'y{&Pp!'zN&Wp+01Xp+01^p+01_p+01g!+f|$j!$HY$i4!,$7%75pB214Bi4!,$7%76!s7$Ci4D!s7&7!s7$Di4E!s7&8!s7$Ei4F!s7&9!s7$Fi4G!s7%80!s7$Gi4H!s7&1!s7$Hi4I!s7&2!s7$Ii4J3z74!s3$Ji4K3H!s3&K!$J?-i4L3r!,-0$4Li4M3q!s3&Mi4N3H7!s3%Ni4O3H7!t$%Oi4P3H7!tF%Pi4Q3H7!td%Qi4R3H6!u&%Ri4S3r!,-~$4Si4T3q!s3&Ti4U3H6!ub%Ui4V3H6!v$%Vi4W3H6!vF%Wi4X3H6!vd%Xi4Y3H6!u8%Yi4Z3r!+6d$4Zi4[3q!s3&[i4\3H6!u+%\i4]3H6!tC%]i4^3H6!sM%^i4_3H6!u+%_i4`3H5!u+%`i4a3r!,0j$4ai4b3q!s3&bi4c3H5!u+%ci4d3H5!u+%di4e3H5!u+%ei4f3H5!u+%fi4g3H5!u+%gi4h2r!t5%hi4i2q!s2%ii4j3H5!u&%ji4k3H5!u&%ki4l3H5!u&%li4m3H5!t[%mi4n3H4!sg%ni4o2r!tg%oi4p2q!s2%pi4q3H4!s3%qi4r3H4!u$%ri4s3H4!u$%si4t3H4!u$%ti4u3H!,/y$4ui4v2r!sY%vi4w2q!s2%wi4x3H!,0W$4xi4y3H!,0u$4yi4z3H!,1;$4zi4{3H!,1Y$4{i4|3H!,1w$4|i4}2r!tM%}i4~2q!s2%~i503H!,2U$50i513H!,2s$51i523H!'j}$52i533H!'k8$53i543H!,3u$54i552r!s?%5i562q!s2%6i573H!,4S$!w|%29i583H3!ty$58i593H3!ty$!xx%2ji5:2r!s}%:i5;2q!s2%!$tv$k!s+$l!s+$m!s+$n!s+$oi5<2r!t6%<i5=2q!s2%!&g\$!1n%$q!s+$!1kc$s!s+$ti5>2r!va$5>i5?2q!s2%!%'}$u!s+$v!s+$w!s+$x!s+$yi5@2r!u7%@i5A2q!s2%A!sD$z!s+${!s+$|!s+$}!s+$~i5B2r!u`%Bi5C2q!s2%!+@#$!,6N$!+@@$!tR$!,8#%!'p^$!uZ$!'oVB!s+$OQ5sQDVO6Q1?Q!$a,3QDB!$a-&G8O2O2!/'2$O!$7P'1O1Q!$e#$!$?>$6!sF0!$h?$!$eG/!sF%!'G,AD4!'G,E!s+<qQ95!$ur$G9!$xE4]O2SG!sR-:{!sR&;O!$xHDCn!sS&<!sw,\O2!$xE1_O2SG=!s\&!$xE$CmO4O4SG>!$xHF!tj,_!t=&?!$xY?!tG+!,+&'G@!$xc4^O2SGA!s\&!$xc$Cp!$#\$SGB!$xf7`!%|iA!%fp1!&:e'=!%fV,G!&_}4GD!%|M%G!+<n$GE!'J<2!&:R-G!&_M%SGFQBB!'Iv$GG!&:=GG9!$v<%!1g%&QG:Q!xW3!wZ'!uz+!&:94!%{z/GH!vA8O7SGI!%{}/GEO2SG!1co'!%{}%C3O2QGJ!%{}2GE!%{}@G!0_2'G!'1V&QQ4S!s^%GKO!'Iz6`!$uA'f8Q!'Ik@GF!'IkCCp!|[+!y]+3qQ:!/i1%GL!|NG!02k%GMQG:!|D2`O2SGN!sR&!|D%!{^%!|AGG;!|07G<!{m+!}F+!{`&!'vG%!'J$1C3!'J$2GOp+01a!'J$3GIO2SGPf1Q@\QGP!'G|8D0Q!'G|$GO!'G|4D0!$y@$!'?^%D!&<5&C{O2SGQQCa!s@31BQC}!$@B%QGQQD1!$}%%!s9$6g03YmSGRQ1!%/q$g!/G`$GSQC{QC`QC|O6O6!'I8,!%'K'eQCrO2SGTQ!%#p'!$}/4a!%'8&!%',@!za$UO!%',&GV!%',3d!%',&!sB&VQC!26X&!tG9!%',C!t>+!%',33!%',0Cx!sR+!%&]'3Q!%&]-!u1,!%&]/3O2SGW!%&]7!'<U$4QCz!s1$!%&X,`QCe!%&X$2!%&X%d!wq$SGXQ<2QCdO1SGY!%&X5eO2SGZ!%&X&G[!xU$d!%&XB`QG[!vFBW!%&X>`QGT!sfG!|9&e!%&X$G\Q@ZQCe!%&X'G]!tr+!%&S'`QG\!%&S'G^!tW0!s5$!%&SD!vh%SG_!%&S?d!%&SB!%&91d!#Xb'Cd!$BY$G`Q!%%w/D=Q!$|3'!${q2dO2SGaQ2sQG`Q!${_/DGQ!$xk-5wQC9O2QDMQDWQDXQDYQD]QD^QD`QDaQDcQDdQDeQDfQ!$lw45w!#S[$!$MS'5wQ!$MS-!sF&SGb!$ar$!s6+c!$au0!sn+!$MX,G!$MX%G!$MX0Q<}!sU,!$MR,!sU%sQG!$MR0Q=2!sU,!$L|&GbQ!$a90!sH5cQ5w!sH+Gb!s:&1VQDsQDuQDvQDwQDxQDyQDzQD{QD|Q!$im1D~QE1QE2QE5QE6QE9QE:QE<QE=QE?Q!$f#$!$ej$DhQDjQDkQDlQDmQDnQDoQDpQDqQ!$n23!#d'%M!$f<9NO2SGd!wK0G!yV%!wH%!s3+!wE/!s;&!$f<8OO2SGe!w~&f!wZ&f!wZ4!sI&!$f<8PO2SGg!sj&h!wo&h!wo4!sI&!$f<5QO2SG!$rr$!x%2!s<'!$f<4RO2SG!%B{$QGj!uf,vQ!s<'!sT/S!$f<,EJQELQEMQENQEOQEPQEQQERQESQ!$bu1EUQEWQEXQEYQEZQE[QE\QE]QE^Q!$_V1E`QEbQEcQEdQEeQEfQEgQEhQEiQ!$\7~!$\7}EvQExQEyQEzQE{QE|QE}QE~QF0Q!$V_1EkQEmQEnQEoQEpQEqQErQEsQEtQ!$Z21!$W1~!$W1~!$W1j!s%%!$S51<!$R[/F3QF9!$R['F4!$Rx2!$Rm%@O2SGkO3Q!$VR+!$VPBJO!$S[+!$X@'F9!$VB>F7!$V79!$Uv5KO2O!$UsE7!$UA3!ud,?R!$Us5!$WJ/l!+Yf%!sk'h!vZ4<!st,!s_$F:!to'G!uv-!sB+!$Vg,!w2+!sV&A!$Vp'Gk!u'45!tR,!tI'?QO3!$W-1O!$W6e8!s6&F@f@!$W+2!$T>'2!sa89!$Tu/?O2!sh2!$UC0FA!sE/!sQ1!$W2;!$X#0F>!si2F?O!$Vd67!s\1=!tG3!u+-@!u+3O!$VnuFCQ;W!$6v<FD!$Fv$!$UaZ!$TsJ!$Th=5]!z|$!$T]f!$Soe>]!$VF,?[O2SGl!tgN!$QX~!vg%!$QJ,FI!$Q4~!$Q4,F!&{PAFN!$TZ3!u}~!u}$!yf-FQQFN!$Pp~!$PpMFO!tU&Q!$S}~!$S}'!uw&nQAU!+d:,QFU!$Sz~!$Sz,FSQFW!$S=~!$S=0hO2SGm!}r7:O3!$S:g!$Qe<!$QJ<!$Q/<!$Pl<!$PQ<!$P6<!$Os<!$OX<!$NQ<!$N6<!$Ms<!$MX<!$M=<!$Lz<!$L_<!$LD<!$L%<!$Kf<!$J_<!$JD<!$J%<!zf@Gl!$L\G!$JR<!$I:<!$Hw<!t`AmQ3;QFT!t`C!$K7;!$Ib<Ft!s@<v!s@<!$Ii;aO6O7!s$_!~P[!$I9;bO6!s|-!$G9:O!%uIY3t!s+$u!s+$!+DO$!&/'$x!s+$y!s+$z!s+${!s+$|!s+$}i5D5__x!$ED$5Di5E!s5$!t-$5!,HC$!$F^qpB013~pB014!$D0$!$D#$!$Cv$!$Cm$!$EJ$!$EA$!$E8$!$E/$!$D~$!$Du$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$!u0$!$Dc~!$DcV!s%%!$Di-6O2f@!$Di'6Q25!/IX&Q!$D]'9!#]a&lfA!&zm%!#Zg&!$CU'!$DG-AO2f<!sK/!$C},!$Cs-B!$Cs7HQ2wfB!#]r0!$C2'>Q!$C2$C!$Ci9C!$EN$C!se9Q!%{X$>!$Ap$!2/i'!sy%D!sy:DO2fM!tX5!%S1+f;O2fE!$Dk0!$DW?!$DIT!$D96fc!$>$+DQ!$Db&!$D6'f!27?%f?!xN,Q1Bf@!we$!4-Z$fgQ1?fhQ1?fi!ss,C!ss$fjO2!s$_!t@'!$Di%BO2fl!$Di+>!$DF$f?O2SGn!$Di+!%8N$Q1B!sI&!#aN$@!%MD$!t$&!w+%!s+n!$D|w5D!s+$!,Uz$!$E0~!$E0~!$E01G1Q!$D\'G3QG4Q!$D2:L!$D2'L!$D2?!$D/'hO2SGo!s6,!-o6+0QGo!$DJF!#i-%!tQ+YO2QG6Q!$D0/Sp!$D'&`p!$C9%!$D54!#s9$p!$D2&Rp+01!si$h!$D</!$D26ep+01!sI$lp+01mp+01np+02HO!$8g$!$<$$G!s+$H!s+$Ii5!$Cl%8!$8r$Fi5!$Cl&!$9a$Gi5!$Cl&!$:e$Hi5!$Cl&!$;P$Ii5J!s7&!$;n$Ji5K3z!$De$5Ki5L3H!s3&L!tU$!$C}&5M3r!-K<$5Mi5N3q!s3&Ni5O3H!$E^$5Oi5P3H!$E|$5Pi5Q3H!$FB$5Qi5R3H!$F`$5R!uE$K!s+$!t4$4M!s+$N!s+$O!s+$P!s+$Q!s+$!sV%S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$!x#$4o!s+$p!s+$q!s+$r!s+$s!s+$t!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!$CW$!$Cj$!$C}$!$D8$!$Dc$!$Dv$!$E1$!$@F&!s2$!wg%!$@8%!s2$!xH$!$@+B!sJ$<!s+$!$?xA!sJ$>!s+$!$?lA!sJ$@!s+$!$?`A!sJ$B!s+$!$?TsxQDQQ5wQ5rQD!3&-$1?Q!#|s'!$?L~!$?L2G_!$?LW!&7\&f:O2SGp!$5h%=QG@!$5WFq!$5W%qQGA!$5W1aO2SGr!$5W0;!#e}$SGs!$5ZELO4SGt!$5]5M!$5]+N!$5]/!$6_$SGuO!&8#&!$:|0b!$>?J!$>K36t!$>10vO!$>D3w!$>D&w!$=u$x!$>D2!';f-!sg$!sM$y!sD3B~O2!-&Z$5SGz!$>W/!vU5!wV2!x8%5!'3T5!vg'!v:-!';c5FQC!uB$!'>B+2SG|!va8O7SG}!$>_0xO2SG~!$>_1GHO2QG~!$>_3x!$>_Az!$>_&H0!$>_/xO1QH0!$>_7b!$1M'f5Q!$>_Ay!$>_CG?!vm&;!$BL'NQG<!{|G!1Px%H1QG=!{|2bO2SH!,l9&!{|&L!zt$H3O4SH!$>[F@O4SH5!|#6q!|#,!}/'!|#&!}/$SH!-0[$!$>a-GH!$>a2H7p+01c!$>a4}O2SH8!$>a$H8!$>a8G!+a3$^QH7!$>a4G\!$5N$!$>G%G!-6<&GXO2SH!$7&$!s@11BQGZ!$>a&H9QG]!$92%!$>a$Q!$>\'GSQGXQCdQGY!$>T5g03ZJf5f:O2SH!&_I'!'mu-[USH;!-XU%6O!'Th%f;O2SH!2Q\$H=!$<7-!$>?'!s[+5!s[+!t3$>!s[%?!$ae%:QH?QH?!'K5+H:!s5&3_g03\2SH@!tn$3SHAg03\^!t|%!'K5'HAQH?!'K5>H!&]~BCy!~r4!yZ'H6O4SH!$JN&!~N1c!'K5D!'a:72!#6X2!2=v'H!$MX4H!+WS4H!+WS&H!+WS$HFQA{QH@!$Mh5H!+WN0!#6e-H!+-R&BBO4SH!$M}I!~W&QH=!~X>H3!$I?$H!t$$H!$N%9!#6H+SHIO2SHJ!v{8O!'K$0HFO2SH!+W_2G|O2QH!+W_3H!+W_AH!$N%'H!+W_/!s^$H!+W_WG;!'a?'GrQGM!#5jE!#5W'[!$U'&HMQGN!#5t1cO2SH!$MK1@!#4i$O!&fHCCv!{H4!sB%!#65%!3:'7H!'bG+H!,|P,BD!#7=%O4SHP!|$&!x'1d!'K[53_QH@f6f;O3QH=!2-S9!yC&!xy:!#@%<!|j22!||7!s8->^O1SH!1F#-H!0{75!s$1SHS!},'!0{E$HTQ4mQ!1k['!},0R!},0!,oA-!tD$!sA&!-<M79A!tD1UQ!-<-$H!2/b$HVO4SHW!}d&!vN&!1d_0QH=!1k`&HX!#@Y6!t?'7!-F_1SHYO2SHZQ>w!-;E1H[!}RHTO2SH\!}R2HJO2QH\!}R4T!}RBW!}R+]!}R0TO1QH]!su$!1k3NG;!#4i%!#:<17!#:<'<O2SH^!#:<$_!#55'!}{5!|~'!{c'!,pk0!{b50!wf6!1iE/HJ!-<@+HVO3!-<@'HJ!-<@6H[Q51QHXQHIQHYQ>v!-<@%H!0s1%QHYO2Q>}!-<5&HXQ!2-7/!tU+_!y=&f0O3Q3H!sF3!vG29!vG+>O2SH!'a^$!sg-!&_PR!$e0&!t6,H>!t/&?O2SH!2i+$HbO!-f5-!w$$O2QH!#6WFGA!s`%H!#6J2!-3u+!#6G%!-2{&!#6D@!#Oi&!#6D9H!-hW@G:!sd&!$f,2!-4-/BD!z-$!s$%!~;,f1Q!}N6!z6/!3vT/i5S2K5pB115S!-=X'!xG;8!xG+=O2SHc!xG-SHd!->4@!1il$!$Ws$!x6,<!sv&@O2SHeO2SHf!x;%gf!1jh$H!1jhD!sz%!xm$25!s[%i!2/@-Hg!tT2f0!sO+j!2/@/QHfQ5>QHfg03]kQH<QHeg03_7SHkf;O1QHkf@O1!#3r$l!tU2Hf!s|+!-@#%!2/I-8g!uf$^!uf&!#qb$25O2SHnO1SHo!1nC%!sV$!sS&c!sS&B!sS-pQ4L!#nq'!sT%Hn!,xN$Hq!t=,HpO1SH!-A:$!sS&86QHn!,xG%Hq!-=s$f0!t7$`Q;]O2SHs!-@[&Ht!&H>+!s<$O3SHuO1g03`Dp!#dW&kp+01jp+01ip+01h!xF-aQ;_!x7%vf?p+01cp+01bp!#fB&_p!#eX&]p+01\p+01ZfQO!#\y$S!#[e+!s2%!s+/!,|r$5S!ut'd!ut$!z6<H!-0R>H!1po$!y?6Hj!s]/!y0$!x`-H!1pc$!xP,Ho!s7%!s4&p!w?/!wl+3IO3SHw!s7'r!x9/??!wd-w!-1K%HtQHu!-%r%l!-%r'!w=4AoQB6Q!w01QA1!w3A!-Dw$!w1I!-%o8!sJ&<!-5K&3gODi5T3sfA!sE$T!s;'!s4/i5U2P2!s}$Ui5V2w!s2%!-9K'0!-9K$1012!$bH%i5W1e!si$Wi5X2P1!sW$Xi5Y2w!s2%Y!sc=!s^%!'05T`Q!'ev'!'sf8!'/7MC=!}v$!#8_2!'px5!'pI;O4eQC<g03akSH!'0$$!&W><BvQ!'xiHQ!'xiB!&XI\!$-i8DS!$2J@DRQ3;Q!,v_,!,G\>DTQ2sQ5r!,s{%!&X\CHyO4O6Q!+F?$C;O2QH!'5N$!vh>ZQ!+:yEQ!&z}C!tI%!|4,!s-K!|I'!s-13gi5Z2N!}:%Z!t1$!-3{G!-4m9!sJ%!}|0!s8$?!sz-!2rK%!sh:?!sh'Q3\g03c!1eo$!'XAN!'M9,!'XAD!3=q,?V!+vOg!tb9jQ1?Q5eQ2w!'?t%!$$S,!'VDI!+sw%A!#{<,@Q2?f7!3/oE!yF+i5[5RSTK'pB215[i5\3BL!#50$\pB013O!s+$N!-If11!-I935]3UD!#61$]!sSE^3US!sS%^!#6^6!sS/!tN$I!-J61!sL9M!sLHL!sLHK!sLCi5_3MI!u;%_!u;HF!sLHG!tmHH!tmE`3ST!tm%`!tGHJ!sy=i5a3IV!y,%ai5b2IV!t#$bi5c3x!%X:$5ci5d3x!%XV$5di5e3x!%Xr$5ei5f3x!%Y6$5fi5g3x!%Z6$5gi5h3x!%ZR$5hi5i3x!%[C$5ii5j3x!%[_$5ji5k3!$=]&ki5l3!$=y&li5m3!%]W%5mi5n3!%]s%5ni5o2!%^c$5oi5p2!%_3$5pi5q2!%_M$5qi5r2!%_g$5ri5s2mc!s2$so").
Qed.

  Lemma amemcpy_body :
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrAU.f___asan_memcpy) fc None m (seg_rom asegs)).
  Proof.
    pose proof (munch_refl [(bv_unsigned sp + -2240, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof BL_ok as BL0. unfold BL in BL0.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2240) 2240) by (eapply rng_sub'; [exact RSTK| lia]).
    assert (LO' : (lo <= bv_unsigned sp - 2144)%Z) by lia.
    change (?P) with (sf_hide P) in SEP; change (?P) with (sf_hide P) in SEPS;
    change (?P) with (sf_hide P) in R1; change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO; change (?P) with (sf_hide P) in NSZ.
    change (?P) with (sf_hide P) in SRC; change (?P) with (sf_hide P) in DST.
    pose proof ST as ST0. change (?P) with (sf_hide P) in ST.
    change (?P) with (sf_hide P) in WR1; change (?P) with (sf_hide P) in WR2.
    carve_frame 72%nat ST0.
    destruct (stk_split asegs _ lo (bv_unsigned sp + -2144) (bv_unsigned sp + -72) ST0 ltac:(lia)) as [ST0' STP]. clear ST0. rename ST0' into ST0.
    do 12 zstep.
    do 3 zstep. cbv beta. zsimp. zstep. if_cases K0; zify_cond K0. { exfalso. clear - K0. cbv in K0. lia. }
    do 4 zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (IV : INV m1) by (eapply inv_of; eassumption) end.
    zstep. if_cases K1; zify_cond K1.
    { eapply LR; exact IV. }
    zstep. if_cases K2; zify_cond K2.
    { eapply LR; exact IV. }
    zstep. if_cases K3; zify_cond K3. { exfalso. unfold sf_hide in SEP. lia. }
    eapply LR; exact IV.
  Qed.
End Proofs.

Lemma amemcpy_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (src junk : list byte) (RLO1 RHI1 RLO2 RHI2 : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2240)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_layout m ->
  ro_cells asegs m AddrAU.a___asan_memcpy_1 [C8 (Z_to_bv 64 AddrAU.d__ZN6__asan21replace_intrin_cachedE)] -> ro_cells asegs m AddrAU.d__ZN6__asan21replace_intrin_cachedE [C1 (Z_to_bv 8 1)] ->
  ro_cells asegs m AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy)] ->
  bytes_at asegs m (bv_unsigned a1) src -> length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells asegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1)%Z ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned sp - 2240 \/ bv_unsigned sp <= bv_unsigned a1)%Z ->
  (bv_unsigned a0 + bv_unsigned a2 <= lo \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  app_blk (bv_unsigned a1) (bv_unsigned a1 + bv_unsigned a2) ->
  app_blk (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
  unpoisoned m (bv_unsigned a1) (bv_unsigned a1 + bv_unsigned a2) ->
  unpoisoned m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
  (bv_unsigned a2 <= 2^40)%Z ->
  (RLO1 <= bv_unsigned a1 /\ bv_unsigned a1 + bv_unsigned a2 <= RHI1 /\ RLO1 mod 64 = 0 /\ RHI1 mod 64 = 0 /\ 0 <= RLO1 /\ RHI1 <= KEND)%Z ->
  (RLO2 <= bv_unsigned a0 /\ bv_unsigned a0 + bv_unsigned a2 <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z ->
  wr_at asegs m (shad RLO1) (shad RHI1 - shad RLO1) -> wr_at asegs m (shad RLO2) (shad RHI2 - shad RLO2) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (bv_unsigned a1) (bv_unsigned a2) -> rng RNG (bv_unsigned a0) (bv_unsigned a2) ->
  rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF asegs RNG (amemcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f___asan_memcpy) fc None m (seg_rom asegs)).
Proof. intros. eapply amemcpy_body; eassumption. Qed.

(** n = 0: no shadow check runs (each size test sends it on at once), so nothing is assumed of the ranges but their
   place relative to the stack and each other *)
Section Proofs0.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (src junk : list byte).
  Notation D := (bv_unsigned a0).
  Notation S := (bv_unsigned a1).
  Notation n := (bv_unsigned a2).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2240)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis FG1 : ro_cells asegs m AddrAU.a___asan_memcpy_1 [C8 (Z_to_bv 64 AddrAU.d__ZN6__asan21replace_intrin_cachedE)].
  Hypothesis FG2 : ro_cells asegs m AddrAU.d__ZN6__asan21replace_intrin_cachedE [C1 (Z_to_bv 8 1)].
  Hypothesis REAL : ro_cells asegs m AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy)].
  Hypothesis SRC : bytes_at asegs m S src.
  Hypothesis LEN : length src = Z.to_nat n.
  Hypothesis DST : rw_cells asegs m D [CB (Z.to_nat n) junk].
  Hypothesis SEP : (S + n <= D \/ D + n <= S)%Z.
  Hypothesis SEPS : (S + n <= bv_unsigned sp - 2240 \/ bv_unsigned sp <= S)%Z.
  Hypothesis SEPD : (D + n <= lo \/ bv_unsigned sp <= D)%Z.
  Hypothesis N0 : n = 0%Z.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RS : rng RNG S n.
  Hypothesis RD : rng RNG D n.

  Notation POST := (amemcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src lo m).

  Definition INV0 (mc : word -> option byte) : Prop :=
    rw_cells asegs mc (bv_unsigned sp + -72) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk asegs mc lo (bv_unsigned sp + -2144)
    /\ stk asegs mc (bv_unsigned sp + -2144) (bv_unsigned sp + -72)
    /\ munch [(bv_unsigned sp + -2240, bv_unsigned sp)]%Z m mc
    /\ wmono asegs m mc /\ mem_inv asegs mc
    /\ ro_cells asegs mc AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy)].

  Definition BL0 : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2240 /\ 17594333495296 <= lo /\ n = 0 /\ 0 <= D < 2^64 /\ 0 <= S < 2^64
     /\ bv_unsigned sp < 2^64)%Z.
  Lemma BL0_ok : BL0.
  Proof.
    pose proof (bv_unsigned_in_range 64 a0) as R0. pose proof (bv_unsigned_in_range 64 a1) as R1.
    pose proof (bv_unsigned_in_range 64 sp) as R2.
    unfold bv_modulus in R0, R1, R2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R0, R1, R2.
    destruct ST as (L0 & _). unfold BL0, KHIGH in *. lia.
  Qed.

  Ltac acc_facts B ::= pose proof BL0_ok as B; unfold BL0 in B.

  Ltac inv_open0 H := destruct H as (FR & ST1 & STP & MU1 & WM1 & MI1 & REAL1).

  Ltac prep0 IV :=
    pose proof IV as IV0; inv_open0 IV;
    pose proof BL0_ok as BB; unfold BL0 in BB;
    change (?P) with (sf_hide P) in SRC; change (?P) with (sf_hide P) in DST;
    change (?P) with (sf_hide P) in SEP; change (?P) with (sf_hide P) in SEPS; change (?P) with (sf_hide P) in SEPD;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO.

  Lemma inv0_of : forall mc,
    rw_cells asegs mc (bv_unsigned sp + -72) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk asegs mc lo (bv_unsigned sp + -2144) ->
    stk asegs mc (bv_unsigned sp + -2144) (bv_unsigned sp + -72) ->
    munch [(bv_unsigned sp + -2240, bv_unsigned sp)]%Z m mc -> wmono asegs m mc -> mem_inv asegs mc ->
    ro_cells asegs mc AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy)] ->
    INV0 mc.
  Proof. intros. unfold INV0. repeat (split; [assumption|]). assumption. Qed.

  Lemma LX0 : forall mc x1 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31,
    INV0 mc ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f___asan_memcpy + 0xf0))) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV. prep0 IV.
    assert (SRC1 : bytes_at asegs mc S src).
    { unfold sf_hide in *. eapply bytes_at_transport; [exact SRC | exact MU1 |]. rewrite LEN. cbn [disjoint_from]. lia. }
    assert (DST1 : rw_cells asegs mc D [CB (Z.to_nat n) junk]).
    { unfold sf_hide in *. eapply rw_cells_transport; [exact DST | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize Nat.add]. lia. }
    zstep. zstep. zstep.
    unfold sf_hide in SEPD.
    apply (munch_weaken _ [(bv_unsigned sp + -2240, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z) in MU1.
    2:{ unfold sub_fp; cbn [outside]; intros; lia. }
    clear REAL1.
    call memcpy_spec; [exact SRC1 | exact LEN | exact DST1 | unfold sf_hide in SEP; exact SEP | exact MI1 |].
    do 12 zstep.
    pose proof (stk_merge asegs _ _ _ _ ST1 STP ltac:(lia)) as ST1'. clear ST1 STP.
    release_frame FR ST1' (bv_unsigned sp). finish.
  Qed.

  Lemma LW0 : forall mc x1 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x21 x23 x28 x29 x30 x31,
    INV0 mc ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 (Z_to_bv 64 (D + n)) (Z_to_bv 64 (bv_unsigned sp + -2144)) x21 (Z_to_bv 64 (n + -65)) x23
               s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f___asan_memcpy + 0xa8))) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV. prep0 IV.
    zstep. rewrite zb_lxor_ones by lia. zstep. if_cases K1; zify_cond K1. { exfalso. lia. }
    zstep. zstep. if_cases K2; zify_cond K2.
    - zstep. if_cases K3; zify_cond K3.
      { exfalso. clear - K3 BB. lia. }
      zstep. eapply LX0; exact IV0.
    - exfalso. clear - K2 BB. Z.div_mod_to_equations; lia.
  Qed.

  Lemma LR0 : forall mc x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x22 x23 x28 x29 x30 x31,
    INV0 mc ->
    evtF asegs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 (Z_to_bv 64 (D + n)) (Z_to_bv 64 (bv_unsigned sp + -2144)) (Z_to_bv 64 (S + n)) x22 x23
               s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f___asan_memcpy + 0x5c))) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV. prep0 IV.
    zstep. rewrite zb_lxor_ones by lia. zstep. if_cases K1; zify_cond K1. { exfalso. lia. }
    zstep. zstep. zstep. if_cases K2; zify_cond K2.
    - zstep. if_cases K3; zify_cond K3.
      { exfalso. clear - K3 BB. lia. }
      zstep. eapply LW0; exact IV0.
    - exfalso. clear - K2 BB. Z.div_mod_to_equations; lia.
  Qed.

  Lemma amemcpy0_body :
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrAU.f___asan_memcpy) fc None m (seg_rom asegs)).
  Proof.
    pose proof (munch_refl [(bv_unsigned sp + -2240, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof BL0_ok as BLz. unfold BL0 in BLz.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2240) 2240) by (eapply rng_sub'; [exact RSTK| lia]).
    assert (LO' : (lo <= bv_unsigned sp - 2144)%Z) by lia.
    change (?P) with (sf_hide P) in SEP; change (?P) with (sf_hide P) in SEPS;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO.
    change (?P) with (sf_hide P) in SRC; change (?P) with (sf_hide P) in DST.
    pose proof ST as ST0. change (?P) with (sf_hide P) in ST.
    carve_frame 72%nat ST0.
    destruct (stk_split asegs _ lo (bv_unsigned sp + -2144) (bv_unsigned sp + -72) ST0 ltac:(lia)) as [ST0' STP]. clear ST0. rename ST0' into ST0.
    do 12 zstep.
    do 3 zstep. cbv beta. zsimp. zstep. if_cases K0; zify_cond K0. { exfalso. clear - K0. cbv in K0. lia. }
    do 4 zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (IV : INV0 m1) by (eapply inv0_of; eassumption) end.
    zstep. if_cases K1; zify_cond K1.
    { eapply LR0; exact IV. }
    zstep. if_cases K2; zify_cond K2.
    { eapply LR0; exact IV. }
    zstep. if_cases K3; zify_cond K3. { exfalso. clear - K2 K3 BLz. lia. }
    eapply LR0; exact IV.
  Qed.
End Proofs0.

Lemma amemcpy0_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (src junk : list byte),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2240)%Z -> (KHIGH <= lo)%Z ->
  ro_cells asegs m AddrAU.a___asan_memcpy_1 [C8 (Z_to_bv 64 AddrAU.d__ZN6__asan21replace_intrin_cachedE)] -> ro_cells asegs m AddrAU.d__ZN6__asan21replace_intrin_cachedE [C1 (Z_to_bv 8 1)] ->
  ro_cells asegs m AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy)] ->
  bytes_at asegs m (bv_unsigned a1) src -> length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells asegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1)%Z ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned sp - 2240 \/ bv_unsigned sp <= bv_unsigned a1)%Z ->
  (bv_unsigned a0 + bv_unsigned a2 <= lo \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  bv_unsigned a2 = 0%Z ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (bv_unsigned a1) (bv_unsigned a2) -> rng RNG (bv_unsigned a0) (bv_unsigned a2) ->
  evtF asegs RNG (amemcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f___asan_memcpy) fc None m (seg_rom asegs)).
Proof. intros. eapply amemcpy0_body; eassumption. Qed.
End CANSEC1.
