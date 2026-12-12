(*                         (                    ;            's route       ): the AU twin                               ,
                       placed ASan r2                               (           's                      paths and AddrA ->
   AddrAU only, 0 REVIEW lines).             (normalised sha, asan vs asan-ubsan): ___interceptor_memcpy          equal
   (380 insns), __interceptor_trampoline_memcpy, __asan_memcpy, __asan_region_is_poisoned, __sanitizer_internal_memcpy equal.
   One      speed edit (proof only): in LW / LR the two              facts P1 / P2 are moved to the bottom of the context
   right before the load that reads each (zstep tries the newest read fact first). Statements unchanged.
   Original header: *)
(*                               r2 retarget (ASan pin         ) of 11-15 D17b/AsanW/I_memcpy.v (                                                                       md5                                 ), by hand. Hand rows: the eight walk pcs are offsets in the memcpy interceptor, now AddrAU.f____interceptor_memcpy + off (RELOC-UB in                   , 1520 bytes in both builds). The decimals 2147450880 and 17594333495296 are KLOW and KHIGH (ASan runtime layout, outside the image), kept. Imports AsanW/F_memcpy (        's port) and F_rip, RtCells, AImg; AsanW/ShadowTac and the rest unchanged. *)
(* reloc14 be85ed81055ff36880044f15beb38d9d *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import RtCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import ShadowTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_memcpy. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_rip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_I_memcpy () := KReplay.lz_vm "##[PC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeK47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2l!tm?Z01!ufA;!uf-!t2>t!slA:bv_modulus!sk<3pow!tx@2I!sD?0C!v;8not!vT82eq00!s@29Datatypes6option00I!uM@2bv00C4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewC<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr25AsanW4AImg5asegsC9!s~Z3Lib3Mem2waK!v<C2!vx:x00!tNd3mrd!tOD1!yc=sub!|aG1!tw\4LibA6Shadow5KHIGH!t[=add!t6h4KEND!sp]Spec9AsanEmbed4sha!~1=6shiftr!}G@3!sd=!~K$o!y69or!y6^!v,1LOW!~U88eq_ind_r!vKk6ASHOFF!xQ=divK!#7D;!zf=7div_mo!wN=3mul!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA3>pow!th$nonneg!xw84True!#:X=:pow!sf&!~h<4list01I4!sj&9micr!u$$:ZM!s1';!t#%!xm$!#8C=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!vY<8B!u#&C!yJ@CZ!sT$Checker_soundK!#?/:1!wP=bool00K!sFA1!tZA=!tZ0C!z@<4find!z}@3!sD@!x0F4!yJF5!sJF!xQF7!yCI!t<G6!t<E3!#3iA2K!wi@!#3i/3!u0D5Psatz!tf8!sO84!u7>3Pol!|hF!sp&!|G=3nat!sEC1!u|N2!taK5!sOK7!tLN!#53F!yxJ!{}F5!#;#75Fals!#;$>?!#BC$_div_pow2!~96;ZifyClasses7rew_iff!sv<4of_N!skB9and_morph!sOB6eq!t;$!sLA5mkrel!#Bc8iff_refl!t7Cmkapp!usC3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#PX=N!#>`=!{j$!#Pw2!#K],length!#G<<to_na!#Ak<6of!sF@3max!w087iff_sym!s`34Znat5Nat2Z7inj!x=:!va+@!tN%_!tu%_eq!sv>9i!#Cb&!t}<8max_spec!#Icg8shad_divC>!#S9m8I_memcpy7CANSEC1!sx&3BND".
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
(* [comment removed for export] *)
Definition memcpy_i_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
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
  Hypothesis RIC : rt_got_ric m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis LAY : rt_layout m.
  Hypothesis REAL : rt_real_mem m.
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

  Notation POST := (memcpy_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src lo m).

  (* [comment removed for export] *)
  Definition INV (mc : word -> option byte) : Prop :=
    (* [comment removed for export] *)
    rw_cells asegs mc (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk asegs mc lo (bv_unsigned sp + -2160)
    /\ stk asegs mc (bv_unsigned sp + -2160) (bv_unsigned sp + -80)
    /\ munch [(bv_unsigned sp + -2240, bv_unsigned sp)]%Z m mc
    /\ wmono asegs m mc /\ mem_inv asegs mc
    /\ rt_got mc /\ rt_got_ric mc /\ rt_shbase mc /\ rt_inited mc /\ rt_layout mc /\ rt_real_mem mc
    /\ unpoisoned mc S (S + n) /\ unpoisoned mc D (D + n)
    /\ wr_at asegs mc (shad RLO1) (shad RHI1 - shad RLO1) /\ wr_at asegs mc (shad RLO2) (shad RHI2 - shad RLO2).

  (* [comment removed for export] *)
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
    ltac2:(KReplay.run1z (kr_t_I_memcpy ()) [] "#-?up%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000g000cS10g001AS11Q!s%1g001fS12O1O1S13O1S14O1S15!s7%6O1S17p,2a2O2g002KS18g002fS19g003BS1:g003`S1;Q!sP+S1<O2S1=g004JS1>Q1<g004fQ17O1O2O2p,2STQ18Q19Q1:p,2loO2S1?!s9'!sr&spO2S1@g005OS1Ag005lS1B!u1$!u%&CQ1BQ!tv%DO2S1E!tv$6JS1F!ss%!t'$f0O2Q1>f0Q1@O2O2Q!u<$6hS1Gg007AS1Hg007[g008=Q10Q14!t,%IO1S1Jg008`g009]S1Kp,1mg00;5S1Lf1O1O3g00<9S1MQ1IO1O3O1g00<[Q1I!s%$HQ!sg$=5Q!sb%Q1Lf2!s]&>:Q1If0O2O3i201bpB0120!v@$B1000i211apB1121O2S1N!u0$Q1?Q1N!s/'!uZ+g00>\S1OQ1@Q!vB&!xY3?9S1PQ1P!uU$S1QO1!s$1S1RO!x,$S!s~%g00?^S1T!wg&!s;$8Q1=Q!xA$Q1EO2S1UO2S1V!x$'<Q1AQ!w\&!tJ+P!wx/WO1S1XO1S1YO1S1ZO1S1[O2S1\O2S1]!y++!xt+a!ur$^O2S1_!tf+@iS1`Q1`Q1^Q!z+%a!tB$!uO$bO2S1cg00AFS1dO2S1e!s}60O2S1fO2S1g!sD'!sx%f!sx&hQ!sp%iQ!sk%j!sM'!v|6!s%@P!s%O!vE&kO1S1l!wh3!s$KS!zb$BPS1np,4RL!s<$2!u6'!s:,Q1nQ1^O1S1o!sE,`!s<$OQ!vq&2O!wG$pO1S1q!s8,!sm&HI!t%$S1r!t+0!s=$Q1T!s|,m!tF+!sw&s!t]22!t]&fO1S1tO2S1u!t`4h!t`/vO1S1w!t`6!sF&x!t`22!t`/!x}&g00C]S1y!y^$B!wG/zO2S1{O2!{S${!{=4PQ!{0%|!sT%}O1S1~O2S!}u%S21!t4+g00D=S22!t$$Q1y!uE$aQ!s7&O2S23Q!t<$24!t<%24Q!sl'5!tz/!sb$f!sR&6!sR&6!sR+7!sR,!t;2h!t;/8!sg&9!sg&9!sg+:!sd$HQ1Fg00D[S2;!yA1bO2Q1:O3!sM+Q!sH+!x]&!sH>!xN&!sj@!sH59!tM&Q!~^$2<!v&'a!tC'2S2=!sP/2Q!~1$2>!sP'h!t%'2S2?!tD/!t$+DO2S2@!tB$S2A!sI3HI!sI'B!sI&C!sl52!sI&D!sI&E!si2!sF'F!sF&GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2!s$MS2Rf0!#8u$p,4APP!#7v%!{K$aO2S2Sg00E;S2!#<s$_!sB$cg00EUS2UO2!}l,T!w@$Q1e!s~%V!s@%2SQ2VQ!t4$!s1$!t4%D!s['fQ1hO2S2WQ!t/&g!s=$iQ!t&4fO2Q1j!t&%X!t&&WQ2X!t&&WQ2Xp,2R!|[$!xl%!x]%!wn%!wQ&!#?&$!ze%2S2Y!x{&!x$$!#7QR!s%q6!#7<12ZO1!s$gS2[O2S2\O2S2]!xd'p,2R!v`%!{c$!{T%2E!s+$G!vG2!w7$^!vG+2Q!sw%_O2S2`!sw'g00F_S2aQ1FQ1`g00G=S2bg00HLS2c!|N+bO2S2dO2S2eQ!#BT%!|w%!z4+!#;v~1PQ!vteS2f!#E[&2!#>K$!#@_$!#?t$!#?\%Q1c!vE&hQ!{;&8!{>'!s=$i!s7'mf0O2S2!#>n%f0Q!#<L'!#;k62fO2S2k!s@$!#;Z$!#;>$!#:]6!sR%lQ18Q!#9X$!#8p$!#8J$!#7g,Q2;f0!#6J+S2mQ!#3IPi221zpB0122Q!xp'Q2bQ2cQ1^!xb&nO2S2o!xb6!vb;!vW/!vL-Q2eO2S2p!s7&2e!#H}$!vM'!v9;!u}IQ2e!u~/q!u~:S2r!s=7O2O2!u|:p!u|&sO2S2t!u|`!uq-Q2!zC$!#A0+f0!#A%,2v!#BT0Q!u+R!#5m'!u0$wO2S2x!u0f!t}-Q2t!t~/y!x9+9f0!z|&z!s6$!x=R2q!s+$mQ2P!uh;!s$9!u~<LO2!u~&{O2S2|!u~o2yQ2xO2S2}!s7'x!us&~!sN$!~x-t!v>&!uzL!{?,x!{?-30Q!v>&O!v2E!s$1!{F:f!v<%31O2S32!v<l!v1%!u~%!~\&|O2S3!#Cv%Q2|!yI+!v1L!us%!v7,|!v7/4!v16S35O2!s$A!v4:v!v4&6O2S37!v4x!v%-Q3!t{$!#IM'v!#LQ0Q!u=Z!#Ek'!uA$9O2S3:!uA~!u6+1`Q37!~}-3;!xZ'!~s%!xTG34!s8$mQ2N!urC!s$5!v+0!#:i%!#O>$zO2S3<O2S3=!v$~!v$+3;Q3:O2S3!#Kn&3:!#3#$3!tD%!vM%:f0O2S3@!#]Q$2!s3$AO2S3BQ!vFJ!{z+3:!#Mp,!vY,S3CO2S3DO2S3EO2!s$G!vb323Q!vW%F!vW~!vW%!vL%!vA1Q3=O2S3GQ1>Q3=!vC&HO2S3I!sM,!#R]%!z+$!v`%JQ!uf[1f!uf&K!uf~!uf5!uE6Q3FO2S3L!uq$F!uq&MO2S3N!sX$BQ3D!uVE!s$%!xD48!u\&O!u\~!u\;!u6%1!xP+KO2S3P!u]$K!u]&QO2S3R!sS$JQ3C!uWE!s$'!u_%g00HiS3S!#F5_1`Q1mQ2dO2S3TO2S3U!sB&3T!sB'nO!|s$!#dM'`!s?'sO2!#]O-!s;%wO2S3WO2S3X!sp'W!~u&Y!tE4{O2S3ZO2S3[!sS'Z!sB&31!tE%\!tE336!tE6!#8O$]O2S3^!sp']!tE&!uv$!w[/!w:%1!zE1OO2S3`!wf$O!wf&aO2S3b!sO$!#41'T!#=,-c!sB1W!sB/d!sB1Z!sB/e!sB1]!sB/fQ2NO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3!w^$xO2S3yO2S3zO2S3!wE$|O2S3}O2g00IDS3~!#[T/40Q1G!ty&1!#[`%41O1S42!s<%!sT+`g00IeS43Q1D!#Et-!sl$4O2Q2DO2O3!#m&$S45g00JBS46!sO17Q1>Q1:!s4&!|N-2DO!#`y$D!sB$!#ms&S49g00JiS4:!so1;!so$!u$$2S4!#_Z$!s7$!so%9!so$:!so/=g00KPS4>!so1?Q41!uw&44!uw$!sW'@g00L6S4A!sW1B!sW,2D!sA&!s[,C!sl$F!tM$FQ!w4%!#_B'4DQ!vv/!s>$`Q!vq/!sQ,EO2Q2F!t%/FQ!vl%!sJ,GQ!va0F!va&F!va2HQ!v\%!s_,IQ!vQ0F!vQ&F!vQ2JQ!vL%!s_,K!vL-E!vL0LQ!vG%!sR,M!vG-!uf'!sV,N!sg$F!tC$!vG'!#cq'4O!vG0!s>$!vG1!sQ,PO2Q2@!vG/Q!vG&!sJ,R!vG1@!vG&@!vG2S!vG&!s_,T!vG1@!vG&@!vG2U!vG&!s_,V!vG-P!vG0W!vG&!sR,X!vG-@!sA&!sV,Y!sg$F!tC$!yh,!sb'Z!yh2!vG4!sQ,[O2Q2B!vG/\!yh+!sJ']!vG1B!vG&B!vG2^!yh+!s_'_!vG1B!vG&B!vG2`!yh+!s_'a!vG-[!vG0b!yh+!sR'c!vG-B!sA&!sV,d!sg$F!tC$Fg00L\S4eQ1CQ1[O2S4f!#4%&CO2S4!#fl$:!sB$!s?'\!tv'!sx'h!sK'!sY$ig00MDS4jg00M`S4k!t&%f!tQ$0000i232HapB0123S4lQ4iQ4j!si'!t'/!sF$mQ!tl&!uQ$nQ!ta,D!ta,E!ta3o!s|&!tL&D!tL,!tF'p!tF1E!tF3q!v<%NDS4rg00NdS4sO1g00OPS4tQ!s3&P0S4uQ1Ff1O2S4vg00PNS4wQ1F!sE%lS4xg00QPS4y!s;'R;S4zg00RZS4{Q4{g00S:S4|g00SZS4}Q!sQ&Q4zQ!sG$Q!sB$T>S4~!tc%TiS50!x2$fO2S51g00ULS52g00V3S53Q1FQ12O2S54O4g00VVS55O7S56Q1MQ4{O1Q!t59Q!t0$Q!t'%1:O2S57Q52Q54O4Q!si%8O8g00W6!se,|O2S59g00WXf0f2g00XJS5:g00XdS5;g00YDS5<O!}7$!s6%df0f2O2Q5<O3dg00Z!}q$1:f1O3O4S5=i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!xK$!#Ty$9Q2ff0O2S5>!xR%!wi$5?!xT-7f0p,2lop,3KLOO2S5@i287__arith!t$$8i297__sat19!s7$9i2:!s7%20!s7$:i2;!s7&1!s7$;i2<!s7&2!s7$<i2=2r!s2%=i2>2q!s2%>i2?3H18!s3$?i2@3H17!s3$@i2A3H16!s3$Ai2B3H15!s3$Bi2C3H14!s3$Ci2D2r!tD%Di2E2q!s2%Ei2F3H13!s3$Fi2G3H1!tA%Gi2H3H1!sM%Hi2I3H1!u=%Ii2J2H!uZ%Ji2K2r!s>%Ki2L2q!s2%Li2M2H!t~%Mi2N2H!t}%Ni2O2H!t|%Oi2P2H!t{%Pi2Q2H!tz%Qi2R1r!s1$Ri2S1q!s1$Si2T2H!tw%Ti2U2H!tv%Ui2V2H!tu%Vi2W2H!tP%Wi2X1H!s1$XQ3SQ1SQ3}Q40Q45Q47Q49Q4;Q4=Q4?Q4@Q4BQ!#?O14DQ4FQ4GQ4HQ4IQ4JQ4KQ4LQ4MQ!#<X14OQ4QQ4RQ4SQ4TQ4UQ4VQ4WQ4XQ!#9a14ZQ4\Q4]Q4^Q4_Q4`Q4aQ4bQ4cQ!#6j0Q4fQ4hQ4lQ4mQ4nQ4oQ4pQ4q!zm$FQ4rQ4sO1Q!#3c+ZoS5A!sA$uQ1Ff!~/$Bf1g00[MS5C!}5$O4S5DQ!#3x%Q4x!~49!~K@4Q52g00[kS5!uw$!#3F%!$1]%2S5!~o+RO2O3!~h+G!#3S'5GO8Q59Q5=!wa$!x`%!xr%6!}I%i2Y4__x!#Nq$Y!uh&!#dd$Of1!t$%2Q19f1Q1Of2!s7&!}b/!s+$Yf0Q1@!}k&2LOO!yQ%!zQ%!z{%:!s+$;!s+$<!s+$!tc%>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!z0%I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$!{2$2gQ3|!{2~!{2~!{21!{/2Q4v!z^C!#:6,56!yaC!za$>!#8/%1!y;1Q5!xI%!y#~!y#~!y#21VQ3{!s/$=Q1U!y0~!y0~!y0,p-0!y3Xg00\NS5H!yO98g00]2S5I!sE7f3O6O7S5J!yt,8!#4WDZ4__p!#?0$Z!u'&18Q3@!#>~$KQ!#?%0!s+$Zf0Q1UQ1<fb!#4@~!#4@~!#4@3!#47~!#47~!#47_!#;oG]VS5LQ!#GM+CO2S5MQ10Q1ZO1!#;g,N!#H<I4g00^9S5OQ!s~&MQ17!sn+!#5fF!#<8$\O2S5PQ1>f1!#L?27f0Q1<p,3NSZO2S5!xx%!zd~!zd~!zd-O4Q3SQ1]Q3z!#<$~!#<$~!#<$a!yz,5N!#<$GP!#BD%\!#<$2!y%~!y%~!y%4!y#$_Q3y!#;w~!#;w~!#;w,!#;z]^`S5R!yI9JQ!#<<:6Q!#<794O6S5SO7O7!#<9M!#<1$i2[4__p!#Ip$[S5T!uN,2TQ5KQ18Q5>f2O2O2!#<J7!s+$[S5Uf0Q2!#\Y$cQ1mO2S5VQ1^fXO!tJ%!#I{~!#I{~!#I{0hQ3x!zx~!zx~!zx7!z{6!#QdD!zv;!zs:S!#<L?g00_DS5WQ1FQ!s+&4Q5FO3S5X!#=W&bO2S5YO3S5ZQ52!s<'!yx$[!#<s&7!tN<!|@95O6S5\!#>7A!t=-2[O2S5]!#>z'^!|{1^!|{HY!#F4%!|y&_!wO02TQ18f2Q!#y;&f0!#FP$`!uw&a!ui$O2Q18f3Q19Q5a!td$!#TH%!s[&1!#W,$b!#wR$2[!#TS6!}n1cf0!#Nk$!$Tg$5dQ1_Q1<!}q%!u:%!#9k~!#9k~!#9k0gQ3w!#?l~!#?l~!#?l'5TQ!#6h$i!xb$i!{n&eQ1ffS!#6h~!#6h~!#6h7iQ3v!wu~!wu~!wu/_Q!|o/fO2S5fQ1g!|o$ffS!|o~!|o~!|o93UQ3u!#{I-bO2S5g!$&x,b!$&x$5hO1S5i!#{_7bQ2dO2!$a&-!sl$j!#x>,5k!#{_-!sE$l!#so&!s4$m!#xI+5j!#t3$5j!sB$!#wh'5n!#{j-!s\$o!sj$b!#pe%p!#xT&b!sj&9!sj$!#xT-5q!#{u-!sj$rQ5h!#x$&d!#xT-5s!#{u-!sR$t!sR,5j!#{u25u!sg$F!tC$F!#?W~!#?W~!#?W0!#;4/!s%'g00_gS5vQ4sg00`GS5wg00a3S5x!sD%a\S5y!s1%bES5z!t;$!$jA'5{g00bfS5|!sI%cOS5}Q!s%1g00cnS5~O1O1S60O1S6!s0$2O1S63O1S64O2S65O3Q!tC$Q!ss$Q62O2S66!s:11O2S67Q!t`$Q5{!s='0O2S68O3S69O3O3O3g00dMS6:Q!u='e9S6;!s1&bS6<Q!#@g&6=!sk&5~O2S6>O3S6?!tC05}Q64O1S6@O2S6A!sB&67!s/'8Q!t$$Q!sp,}Q!ud$2S6B!t]%!ta&fKS6CO2O2!#C|&O3S6D!#D%+A!sd$!s+%!#n}$f5!s<0!#oO$5O2S6Ef5!sK'O4!s2/S6FO4f1!s^63O2S6G!s^3!t=02!sQ&!wX$HO4S6IO4O4!#[^C!#M}:g7S6J!sY9!#|OEDO2S6Kg00g[S6LQ57!#ED&6S6M!#\'I!#qc$kO2S6NQ6L!#Fc$g00hBS6O!w}$K!#r0,PQ1!zP$PO1O2O3S6Q!sC&6PO2S6R!#\d-!tN+!v2O!t|B7Q5OQ5Y!#Fe&6S!#Fa+H!suY2!uT'lO2S6T!t$+U!saA6T!tX0O7O8S6V!ujZ!xqXYQ!xa3W!xaI!xV-Q!xQ%5YQ54O3S6XQ6TO3S6Y!x4L!#LDP!tu$Z!s[R8O6S6[!xOX6R!vC0S6\!tJR9O6S6]!ys^6N!tJ+^!t3;:O6S6_!y[$7!#Nu/!t-A[!z{$W!s2'!x/$`!t<+aO8!s$%!#O^Fi2\4__x3!s4$\i2]4__x4!s4$]i2^4__x5!s4$^!#P0-i2_4__p!s\%_i2`4__p!s\%`!#<A=Q41g00heS6b!#?4%6c!#?O$f!$BG+f5O2f3!#B4+Q!#Al,!#8/$dQ1>f5!#Am/Q5hQ!s{,e!s{&4!#CB'!#80$ff6!s~-18f8Q18f9!$J''f5!#D5$6gQ18f:!tE,4O2S6hf;O!$Oh'!s?$!$M]%!sE%i!$8X0!s+2!#RA0\!s+$]!s+$^!#RS-!s+$_!s+$`S6jf0Q2\Q6gQ2=Q2<f=fQf<!#Bo%fRfBfVfWfYO!xQ%8i2a!$2\%!x\%ai2b!s7&!xg%bi2c!s7&!$0A$ci2d!s7&!$0^$di2e2r!#t7$ei2f2q!s2%fi2g3H2!s3%gi2h3H!$3i%hi2i3H!$4/%ii2j3H!$4M%ji2k3H!$4k%k!s+$!#JM~!#JMnVQ3tQ5gQ5kQ5lQ5nQ5oQ5qQ5rQ5sQ5tQ!#G&13~!$t}&Q!#JZ&!s7$!#JV'nO2Q2;!$uJ'6k!zD-46!sc,!#J=,6k!#J=$6k!{N14:!sU,!#J$,!sU%9!sU$!#J$,Q4>!sU,!#Iv'n!#Iv,Q4A!sH56kQ1^!sH+2n!s:'!#Ie~!#Ie~!#Ie4Q!#4G11FQ5vQ4sQ!#G?&!#Gf&3O2S6l!#FO&6!#Fa39!s/'BQ6?O3S6mO3O3S6nO3O3Q6C!#FP0o!#FP8!s+-6Ef4!#E\,6!s2-2Q6G!#F>3!#FD-6O2S6p!sZ0!s2-S6q!s5/!#F9ZQ!#BXD6[!#EPGQO2S6r!#C]1s!#B-$t!#B-ZW!#F{O!#FV$!%<Z$6uO2S6v!#AX6FO3Q6rO3S6w!#Fcb!#F6n5O2S6x!vY+yQ6]!v\%z!v\~!v\-4O2S6{!vO-XQ6xO3S6|!#Dsb!#Ca@{Q52Q6v!t3&Q6_!#AoJ6`!#Ao0FO3S6}!v_+~!#Ao&!#jQM\!#Aa$!#AY$i2l4__x!sL%l!#Ag-!#A_$!#4,?mQ18f7Q1>f6!#8A0!#@]06ff7!#AS97O2f:!s]57!#A<+4O2S70f8!#A</Q19f7f6O2f<!#kv+mf5O2S71!s3&6O2S72!#@p?!#@vHl!#@|4S73f!%#_$=!#Bh+<!#Bh$74Q18Q6gQ2]O2S7!tb$!tZ$!vG$X!#<>$7!uw'QO2S79fQfX!#]g'^fRfYfVfWf]f^f`O!#?c$8i2m!#A/%!#@-$mi2n!s7%3!#@L$ni2o!s7&!#@j$oi2p!s7&!#A0$pi2q2r!y4%qi2r2q!s2%ri2s3H!#dg%si2t3H!#B<%ti2u3H!#BZ%ui2v3H!yn&vi2w3H!z%&w!s+$e!s+$!$Q=$g!s+$!$O~$i!s+$j!s+$!#B4~!#B4tXQ3sQ3~!%4c&!#Ab,p!#Ab,s!#Ab%!%50%7:!#Ab1p!#Ab47:!#Ab$7:!#Ab4p!#Ab4!sU%9!sU$!#Ab2p!#Ab2s!#Ab2!sH37:Q1p!#Ab+s!s:'!$a@/!u@$;Q!#h$-!$a@,bQ2w!#h$'!sV,<!#h$,7=!$a@-!sE$>!uz1<!uz&<!uz0S7?!$a@-!s_$@!v+1!~S&7<!#gj07A!$a@-!s_$B!v6-w!#gj-7C!$a@-!sR$D!v@-<p!$a@17E!sg$F!tC$!#gj~!#gj~!#gj7!#8&81!#E:05w!#E:&y!s+${Q6A!#fa'65!s/'l!sF-BO3S7F!#d]$!sf-!#e\'@O1S7GO2S7H!se-!t326!t3,7Q68!#eU&!#Fr+6B!s/'>!sF&Q!#el$!#FD/7I!#FDC!#Ef$7O2S7Jf9!#Ef,!s2-S7Kf2Q6H!#FQ?8O2S7L!#eo/3!sG09O2!s{1M!t4%!#Gs$p!sB/!#Fr^!#e&I!#\d%!#Dm,!#dr+PQ1X!#dj%7N!s;'|O2S7O!#djd!#E,D!#\p9;O6S7PQ!#HF%7Q!#Dh~!v?+!#Gm~!#Gm&6y!ui;<O6S7R!uf%S!#GP~1FQ!$]n%!y#%v!xd'WO2S7TO3S7U!#l?&!%:,'7VO3!vB$|!#e`y=O6S7W!#HHW7UQ52Q6R!#HH&!tGQ>O6S7X!tGYO!#fL/!t0;?O6S7Y!#d{Q!wb%`Q!w?$52Q!#J/+7Z!#J/+!#J1Z!#J%$i2x4__x!sL%xi2y4__x8!s4$yi2z4__x9!s4$z!#JS5B012`i2{4__p!#eb${!#9iM!#e8'5!#e8+9O2!#d8/!#KB$;Q1>f9!#KB97Q1`Q70f:!#KB9:O2f>!s]4Q1OQ1`f8!#8Y$[!%2T0!#KY$5O2f;!#el0@!s}&7[f9!$8d$!%d?+f:Q1:O3fB!#e_/`Q7!%3Y3!tB%\!#KzE!#L$Nx!s+$y!s+$z!#L:4!s+$`!s+${S7]f0Q2]Q74Q2<Q78Q79f6fQfXf5!#Ac'^Q1<fRfYf;!#Kk,!#Hv$!#J`$m!s+$n!s+$o!s+$!$t7$!$o,$!$o>$s!s+$!$t@$u!s+$v!s+$!#Jh~!#Jh~!#JhBYQ3rQ7;Q7=Q7>Q7?Q7@Q7AQ7BQ7CQ7DQ!#E6~!#E6~!#E6G!~N0!#c;'6nQ6CO2S7^!#C0-_!#C0>Bf3!#B50!s2+!sU+!$%2%3!s646GO4S7`O4S7a!#b$~UQ5\!#=@$b!#@$~!#\D$6LQ!#{F{6O6S7c!u^<Z!#dz=!s@;!#z;;6_!#_#F!$Ii'!#yuR!#_+%1!#;m'd!#;gW!#;'5!#:{$i2|4__p!s^%|!{d@!#9w,3O2S7ef4!#:Y43!#9c+2O2f4!#9c06!#_]%!#x[,f:Q19f3!$KJ'!#9_/1m!t9%fQ2f!#9R9!#9@6!#8t;!s+$|S7gf0Q2YQ6gQ74!#x=$Q1>fQ!#SU%hfQ!#9%%fR!#xD%!$Ax$!#8s$a!s+$b!s+$c!s+$d!s+$!#8I~!#8I~!#8I<[Q3qQ!%Fb,!v<$i!#YP/L!#?E,Q2{!$BR,!sV'!$BR-7!$BR+!sE'l!#YP0!$BG%7!$BG17mQ!%F2,!s_$n!#YP0!$B<%7!$B<17oQ!%Ez,!s_$p!#YP,{!#YP/qQ!%Eu,!sR$!$Bh,7!$B<%!uD-s!sg$F!tC$!$B<~!$B<~!$B<FQ!$=t96F!#V'/!$>9:6G!$=9-Bf5Q6HO4S7t!#U{~!#U{%!#L;%!#U{06xO3!#V$+6u!#Or$u!#UpM!$9:\W!u-O!#;hd!#;3V!tgAu!$7R07v!#;zT!#vtE7O!t/+wQ!$6t7!$69P!#;R,!#P;-!#;^5Q!$2$$_!#:o%C!#p&%xQ2?Q2>fKfQfJ!~h&fRfPfVfWfX!$25&!s+$!#8o~!#8o~!#8oT\Q3pQ7iQ7kQ7lQ7mQ7nQ7oQ7pQ7qQ7rQ!#5x13~!%sk&!#nN,f!#96+31!#nN%!%t8%7y!#nN1!sc'!#9$-y!#9$%y!#SS04:!sU,!#8v-y!#8v%y!#nN4!sU'!#8@&31!#nN2!sH37yQ1f!sH+31!s:'!$12~!$12~!$12G!$0#H!$/?06HO4f2!#8z56qf6Q6G!#8XF!$,~~!#H:$N!#d^Q!$+&~!$+&-1!#:B'z!#c4h!#80@z!$G8/!$'y0!$'>d!s+$!$'65Q!$$$'?!#\o+J!#6|%{Q18Q7xQ2`O2S7|O2S7}O2S7~!#[0%!$#l'2Q1f!$#l/_!$#l&!s+$!#[#~!#[#~!#[#~^Q3oQ3~!&$x&!#7A,v!#7A,6!#7A%!&%E%80!#7A1v!#7A48!&Y:$Q80!#7A4v!#7A4!sU%9!sU$!#7A2v!#7A26!#7A2!sH380Q1v!#7A+6!s:'!%gm/!u@$1!#~i1!#L?,39!#~i,!sV'2!#Iy,83!%gm-!sE$4!uz12!uz&2!uz0S85!%gm-!s_$6!v+1!#Rd%82!#L?087!%gm-!s_$8!v6-9!#L?-89!%gm-!sR$:!v@-2!sA&!sV,;!sg$F!tC$!#~i~!#~i~!#~iV!#|T97K!#:R7!sI0L!#|a/3Q6E!#{Z,7Mf4Q6p!#{U~!#{U'!#Hg%!#{U9!$aA'8<Q6T!#LXM!#zD~!u--!#<dM!#y>~!#y>4NQ7TO3S8=Q!#x{l!#x`Y8=Q52Q7u!#x`A!#xEY6T!#xE0!#x&5!#wJl!s+$x!s+$y!s+$!#w2;!s+${Q!#r=$`Q7{Q2>!#>3%DfQfXfC!#57'f!#r=&I!#><,!#r=~!#r=~!#r=~!#r=-_Q3nQ81Q83Q84Q85Q86Q87Q88Q89Q8:Q!#8b~!#8b~!#8bG!#8e/!#qw@!#qT+BO4S8>!#qz1!#qPF!#pe~!#I0&!#[{g!#pJ~!#pJN!#KP$!#pJ>!#our!s+$|Q!#m7$^Q7xQ7{!#[?$Q!#m,+2!#m,%X!#m,~!#m,~!#m,aIQ3m!s/$GQ3H!$e#%3<O2S8?!%0t+3!$O{%8@O1S8A!#Jq&!$e@&3<Q3=!$e@'!sd%!&&+-8C!$eC%!sA%DQ!%0h$!s4%E!#H-,!&&3%8B!sB$!#GM+F!$eT%!sX%!&Cs$!$G\$S8H!#H5%3<!sf&9Q8!&&:18I!$ee%!sf%JQ8@!uO'=!#H1/K!$ek%!sN%L!sN,8B!$en,S8M!s_$!s=%!#6E~!#6Eqe!&LZ'8N!&&3,!s7$OQ8E!uU%!u['P!&&-0z!&&-38Q!&&-/3<!#w|,!sF$R!#]$M!$g'1!%-I/mO3S8SO3S8T!$fW$!$ID1!sS0B!$H$1>!s9$Q!%-c2O3S8U!#8r2!#8f%!s6+Bf3Q7`!#If]!#j;C!%a6-0!$dB+O3S8V!#jS&8!#9$+!#6z9!%K<B!%%p$!sx-XO7O8S8Y!#:bZ!%%sU8VQ!%%s18Z!#;PIT!#L{28VQ54O3!%%p$8!%No'8S8\!#;lC!%PxO!#oCF!%->&Q7c!#I><!soA1!so16ZO!%Ym2!#;^c!}$58EQ18f4Q1>f3!#6n/Q8@!$}i+8]!#`L%!$+;&3<f2O2S8^!$+>/!&x8$7ef6O!&x/&2ff3O2f7!}-$7e!#3c-!#3,,!$'wAS8_!%[J$5V!$-,%SO2S8`fSQ1^fTfXfYfaO!$b%$!#=Q;i2}!$bR%!sI%}!s+$!#J_$!#=h~!#=h~!#=h88?Q8CQ8DQ8FQ8GQ8IQ8JQ8KQ8LQ!#:S~!#:S}8NQ8PQ8QQ8R!#:_&~O2S8a!#:_,~O!&=l&20!$2x0S8b!#:d0~!#:d4c!#:d/!sh0!sF$d!#pfS!#:j26!$[W37O3Q8S!$[-'S8e!s[&8e!#:A0f!#:A17t!#p|+G!%@y35Q6E!#]6_!#9aD6U!#4M$!#KUC!#71D!#:Q@v!$s8+!$Tn+3O2S8gO3S8h!#:j'i!#8Ap!$|2C!%b6,7TQ!t\%jQ5YO3S8k!u'$!#:/&S8l!#8`<6]!#;vAk!#MF/S8m!$>gL54!#?@3}!%zE-8n!$&Ms!{r;!#IV$6df6!#9U+!#9I&4Q1`Q8^f6O2S8o!#9B'19f5Q1`f5f3O2O2!%cL%9Q!$>E%`f5f4O2S8!$ng%8q!%cL,:Q19Q8q!%cL,>f!';V$S8r!#9y7!$Q:H!#:3/f0Q!%cY%>fU!#JK%sfUQ1f!$Pe%VfZf[f_fc!#PcG!#:,-!#]f-!#:9~!#:9~!#:97!%}M$3NQ3l!s/$LQ3MQ3~!&mV'8tQ!#Pg'2!#?R+Q3F!#Pg$!sN+u!#Pg-vQ46!sA,wQ!#P\/u!#P\%u!#P\1xQ4:!s[,yQ!#PQ/u!#PQ%u!#PQ1zQ4>!s[,{!#PQ,F!#PQ/|Q4A!sN,}!#PQ,uQ23!sN,~!s_$!s=$!#<|~!#<|~!#q`Z!#;e2!%7K,8T!%6|690!#`[8B!$,c&!#;Y,6!#;Y4p!#;Y~!#9$$!#Mg$!#MdY!#LvJ!#9j$8j!%sE&!%]H'91!#o3$!#Lx-92!#afY!#=+@N!#Kp0!#a\V!#c-:P!sZ<^Q7R!#af5!vm;i!vmI91Q!&WM-O8S93!$/2v!s+$!#bq&!|'D!#NT$!%3T%!#NT0!#;}%!#;K%4f3O2S94!xv/5!#<?%!%3n-18Q19f6f4!#;g$!$Sm&8f;!#6%'!%3I&O!$Sw+f6Q1`!s\%!#5g$!&|2&4O2S96!#<8]!%3N5!s+$!$TD%!%MO$!#>^$7!#bT$97!s6&>!s6$Q2=Q8`fSp!%30&!#<d&!#Ot$[f]O!#;J$!#<dL!#Ok~!#Ok~!#Ok9tQ8vQ8wQ8xQ8yQ8zQ8{Q8|Q8}Q!#9m~!#9m~!#9m,8aQ8bQ8cQ!#NWR!#9m$7^Q7_O3S98!#9J:4!$@$6Gf4!#9O14!$Qo$99!#N,~Q6UQ7c!#4K$:!#5OB!#8AE!#LxPZQ!#L/?[Q!#KZ1!#Ju&!#6>W!#JmE!#Jj%hf5!#Bv'9;!#5n+!#5U'5O2S9<!#]20f7!#J^%94!#JU$9=!#JU,8Q19Q9=!#JU'S9>!#^V$!#VO2!#5=E!#]V09?!#JL'!#JB$!#J?,cO!%}/$!#J=~!#J=~!#J=tRQ3k!s/$PQ3Q!$P1%3<O2S9@!#J=+!$P4'3<Q3K!$P4'!sN%A!#J=,9B!$P7%!sA%C!#J=/9A!#J=$9A!#J=09D!$P=%!s[%E!#J=/!s[%9Q9A!#J=09F!$PC%!s[%G!#J=,K!#J=-9H!$PI%!sN%I!sN,9A!$PL,S9J!s_$!s=%!#J=~!#J=~!#J=@Q!~5,!#q>28>!$&cI!#o#[!#HAJ!%VT$!#G~/K!#6cp!#mxE!%S7+!#mxa!%T$,!#mxtQ!#kp$iQ5eQ!#kf$f!#Bp%\!#kfB!s+$!#Bn~!#Bn~!#BnD9@Q9BQ9CQ9DQ9EQ9FQ9GQ9HQ9IQ!~F~!~F~!~F0!#Bn[!#iR3!#B`,!%d^0!#BP'!#BK$S9L!~wC!#AcEK!#Acs!#TkFh!#gO$9M!#gO/!#BC?!#Q{@M!$5l3S9N!#S%M!#g1a!#C<E!#C%,f4Q!#Bv,9>!#fi$8pO2S9OQ!#ewY!#eq3fQ1gQ!#eg'!#BK&^f_O!&@P$!#BM~!#BM~!#BMtbQ3j!s/$`Q3aQ3~!'Nv'9P!#ed,8!#BM,O!#ed%!sN'Q!#BM-RQ46!sA,S!#BM0Q!#BM%Q!#BM1TQ4:!s[,U!#BM0Q!#BM%Q!#BM1VQ4>!s[,W!#BM,O!#BM/XQ4A!sN,Y!#BM,QQ28!sN,Z!s_$!s=$!#ed~!#ed~!#edW!#e0<5!#7&8!#yh&6H!#yc~!#yc'Z!#e0~!#e03hQ!#dx7[!#8xC!#BpU7O!#Bp0!#8N<!#e:nwQ7P!#dx5!#d#e!#cyZ!#cv$6!&27$!#cv895Q!#xl-8Q19!#xQ$!%8J38Q6d!&1b/9OQ!#c3_!#c,?!$~T&!'N+$!s3&L!#c&%?!#c&,!$W5&!#G5$Zf]!$nE/!#G7~!#G7~!#G7]PQ9RQ9SQ9TQ9UQ9VQ9WQ9XQ9YQ!#70~!#70~!#70,!#G7[!#bq,!#F`g!#4fC!#DW,!#`IlQ!#^0$!#Bc9!#^0~!#^0~!#^0{cQ3i!&9hQ`Q1mf1O!$q|%9\!$wK,!sA$2O2S9]!$tg+2cQ9!'co$!#CC$!s3+!#A6+^Q46!s>'S9_!$td/2;Q7!%0R%9`!#CK%`!$to09aQ4:!sL,b!$tk/2;Q6i!s@&c!#CV%c!#CV1dQ4>!sL,e!%B3,cQ7!+Bt,!sV'fQ4A!s?'S9g!sV-;Q7!v7%Q7!uV-h!so$!vP'i!sP'\!s7&!%BQ~!%BQ~!%BQ7Q!#<P1!s%%!%to:7H!%sb-!$Re'!%ta46>!s/'AQ65!sB'6>!$'O,!&[9$!&\6$DO2Q6>!&]V1!&^@'7G!+;B%2!t^1!&_1'4!sB$!tk/A!$A;3l!sC,6!&\^+67!%uu&!%u{&!'r='!$,%-k!%3~F7!#ri+S9lf7!s@&7J!s@1mO4!s7/!$xj76p!$gK/!sU/7Q!&\@^!%u9LN!$xb<YO2O3Q!&Zjf!%t~E8!$?cG!&Y]/9n!t][W!#IxN5[Q6T!#Ix$!vF/5YQ6rO3Q54!v>-S9o!vA|6y!x9Bx!vA6p!vA~!yV95Y!vM&xO3S9q!yQL!#L@m6\!#L@'!xWJ4!%K909r!#^>&O!$zel!&>:K1!%rE,!&XW,7!&XW0S9s!%^p/!$En%!%2d19t!%qt+7!%q^,8O2S9u!sv1v!sv08!sv%8!sv2w!%_p+6Q1`Q9uf9!sk/xQ18f<Q18f=Q18Q97f>!#6f%!s[+:O3S9y!#N?=!#NKN!%q~-!#|S1zf0Q75!&X{'RfXfY!&Y#+Q!&Y#%!%qZ$!#D8$!$~C~!$~C~!$~C~!$~C$dQ3h!%qZM9\Q9^Q9_Q9aQ9bQ9dQ9eQ9fQ9gQ9hQ!#BJ$9!%]j~!%]j~!%]jJ!s%%!#?;H2!#>E;!sI&G!s=/!#?5<!#?i/{f7Q!#?n&!sM%!#`?%7Q6H!%9%~!%9%'!&Ov-!&5=+XO2S9|!#?=M!#>$D!#<fD!#;Q~!#;Q$!ub$!#;8~!#;8<!$Ff<!#s/@|!%781R!#a<4!#;Q~!#;Q$B!&m>B!|W&sQ9tQ9vQ9wQ!#9]1f>!#9b%?!#`s+!#9W~B!&k],9}!&+E+=Q2<f6!#9`%!&+D&fQ!&+</!#8$$!#9`~!#9`~!#9`~!#9`$eQ3g!%a$M!#9`~!#9`~!#9`\Q!#9]T!#Q]$!#9K39m!#9K?9{f7!#rO$!#96'B!#91~!#910!%pf/QQ!%pKO!#8~~!#8~k!uW%!#8~~!#8~=v!#M84!#88~!#88$Q!#Ha$|!%oO'!#6#$!%oS'Q!%oS%!%G~$!#Ha~!#Ha~!#Ha~!#Ha-fQ2N!%G~M!#Ha~!#Ha~!#Ha~!#Ha6!#6&$B!#G\8G!#5}:!#6[9!#6&~!#6&-z!#6&+8<!&t},k!$`Q$~!#6:~!#6:~!#6:;z!#H:~!#H:x~!#H:~!#H:OQ!#F2$`!%KA'fD!#71%!%X9&fQ!%X1/!#F2~!#F2~!#F2~!#F2,2<Q2M!#65~!#65~!#65,Q!#5u$!'jHU!{vV54Q52Q5F!#eJ&:0Q5S!{s-:0!{iNZS:1!#8=,8Q19!'g}$!#dE$9!'gU$!#OZ9ZS:2f0Q77Q1^!#aT&R!'bA~!'bA~!'bA7=Q2L!#=m~!#=m~!#=m0!xP'!zd6!#Kh&1Q6G!#<`D!zq:5\!{3YXQ!'0W+!%MF%2!{@+3!$k5$!{B-3!$XeZS:4!#@h38f!+}4&5`!&LB'2!s6$bf3!{]<!%FW/S:5f0Q76Q2!&wE&!'p%%RO!'$/$!{o~!{o~!{o3>Q2K!{o~!{o~!{o,Q:1Q!#4_$~Q1f!#MR'!#4_~!#4_~!#4_7?Q2J!wn~!wn~!wn/4Q!|d%}Q2!&&/+<Q1ffQ!|d~!|d~!|d:AQ2I!vxO!xFw!#PDr!+BRUx!#9-U7Q5OQ6K!#J3&!#8o&5JO8S:6!#LDY5S!#:}T9r!#:C%!#KV3!#:GE!#K&5S:7!vq48Q18Q5?!#Bi+S:8!#:]&f!,2:+f!&FT$S:9f5!#~z/!+|B%::!#l19!#ke6:;!#~D,Q1>fJ!'ie$:<fJfOfRO!'<;$!}?~!}?~!}?3CQ2H!{qO!#6_~!#6_D!$\KK!}BU!|I~!|I5!%zk<9r!$uk%!|el!s+${S:=!vE6!|[2f5Q18Q:9f6!#uk'!|HO!s+${S:>!#u5$!'al&Q!|G+!|A%!|G~!|G~!|G3EQ2G!#?V~!#?V~!#?V+7Q!#5D$!#k#%!wq'Q!#5:~!#5:~!#5:3!w>N!x:M!wh~!wh4=Q!|^%`Q!&`=&!wk,!|^~!|^~!|^4!#ig$!s$]Q1!,Bw~!,Bw:!,BV%b!,BVOeQ29g00iBS:?Q28Q1zg00ikS:!'3y$!-#:'AQ1Cg00jRS:AQ17O1S:BO2S:CO2S:DO2Q1Vg00k0Q1=Q:D!s_2Q1Ff0i2~1!#fM$~Q1DO1S:EO2S:FO2g00kY!sY$=Q5:p-0Q1=O2Q1H!s1%Q1=O3eO3g00l?S:GQ!#V2%>!s}$!sx'>!s=%g00ldQ1>f1f0O2O1i301ypB013!sP+<Q1<Q5!,S`$<O2S:HQ:CQ:Fg00mBQ!#W:+!s%+A!t70!s19A!sS&!s~$g00mh!t^+nKQ1A!t^&4O2i311m!t`$1i321n!s1$2!vD$C!te'CO2Q:BQ:Eg00noS:Ig00oTS:J!td,:AQ:!tg;:J!so&:Af0O1O2!sI'7Q1D!t2'DO2O<OBO<O6fAO4Q1VQ:@Q1Hg0102S:Kg010QQ1Ip,3srcO2S:Lg0111S:MQ1<O1S:N!$lK&g011QS:OQ:LO1S:Pg0121S:QQ1:!w%&RO3S:SQ:GQ:!,N^$HQ:KO1Q:O!sh%O1Q:KQ!tC$2N!$Hz%:Of1!sI$!u:$!t9$:K!vf$3g012k!vq&3!xL0:LQ:P!ut'PO2Q:N!s1$Q!,Te%!sM%S:T!u:$Q:I!sD$K!vs'M!ve0OQ:Tg013N!yK&:HO<O<p,3LENO4Q:Sg014;!ul$!$aJ%:PO2g014`!uq'!,vi&>!s7+!uS&RQ1<O3O!,vt'!&65$!sD-:O!%kl$:RQ!#Dn5!#wS%!#Ds+!#NaB!+SR'z!#`d'!#CE:Q8Of!'a&$8i333z!,-/$3!'{2$Gi344cstr!s:$4i354LEN!sU$35i363Rn!s3%6S:UO3O6Q26Q:?Q1fQ1zQ!s9'4Q:?Q23!s9-1{!sL$^!s9/!,_;+g015BS:V!s7+O6Q1wQ:VQ1v!s3%t!s3$f!s3%!-$i,!sZ%!--\$6!,r?/!st'1!s@%q!sg$p!s3%o!s3$^!st0!sZ,!-1-$6i373R2'!ud$7i383R1!s3%8Q2Rei392AD!z[$9i3:3LE!s3%:!zv%n201100001012!s/$0!w:%1i3;2AS!sR$;i3<3LE!s3%<!s_E=2_H!sR$=i3>2L!{/$3>!s^=i3?1s!u%$?i3@2Rn!s2$@g016Peo").
Qed.

  Ltac acc_facts B ::= pose proof BND_ok as B; unfold BND, KHIGH, KEND in B.

  (* [comment removed for export] *)
  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2240 /\ 17594333495296 <= lo /\ 0 <= n < 2^64 /\ 0 <= S /\ S + n + 8 <= 2^47 /\ 0 <= D /\ D + n + 8 <= 2^47
     /\ 0 <= Z.shiftr S 3 < 2^44 /\ -1 <= Z.shiftr (S + n + -1) 3 < 2^44 /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ 2147450880 <= shad RLO1 /\ shad RLO1 <= shad S /\ shad (S + n - 1) + 1 <= shad RHI1 /\ shad RHI1 <= 17594333495296
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= 17594333495296)%Z.
  Lemma BL_ok : BL. Proof. pose proof BND_ok as B. unfold BND, KHIGH, KEND in B. unfold BL. lia. Qed.

  Ltac inv_open H :=
    destruct H as (FR & ST1 & STP & MU1 & WM1 & MI1 & GOT1 & RIC1 & SHB1 & INI1 & LAY1 & REAL1 & US1 & UD1 & WR11 & WR21).

  (* [comment removed for export] *)
  Ltac prep IV :=
    pose proof IV as IV0; inv_open IV;
    let B := fresh "BL" in pose proof BL_ok as B; unfold BL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2240) 2240) by (eapply rng_sub'; [exact RSTK| lia]);
    change (?P) with (sf_hide P) in SRC; change (?P) with (sf_hide P) in DST;
    change (?P) with (sf_hide P) in SEP; change (?P) with (sf_hide P) in SEPS; change (?P) with (sf_hide P) in SEPD;
    change (?P) with (sf_hide P) in R1; change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO; change (?P) with (sf_hide P) in NSZ.

  (* [comment removed for export] *)
  Lemma inv_of : forall mc,
    rw_cells asegs mc (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk asegs mc lo (bv_unsigned sp + -2160) ->
    stk asegs mc (bv_unsigned sp + -2160) (bv_unsigned sp + -80) ->
    munch [(bv_unsigned sp + -2240, bv_unsigned sp)]%Z m mc -> wmono asegs m mc -> mem_inv asegs mc ->
    rt_got mc -> rt_got_ric mc -> rt_shbase mc -> rt_inited mc -> rt_layout mc -> rt_real_mem mc ->
    INV mc.
  Proof.
    intros mc FR ST1 STP MU1 WM1 MI1 G1 G2 G3 G4 G5 G6. pose proof BND_ok as B. unfold BND, KHIGH, KEND in B.
    split; [exact FR|]. repeat (split; [assumption|]).
    assert (SS : forall lo' hi', (0 <= lo' -> hi' + 8 <= 2^47 -> shad (hi' - 1) + 1 <= 17594333495296)%Z).
    { intros lo' hi' H1 H2. rewrite shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia. }
    split. { eapply unpoisoned_munch; [exact USRC | exact MU1 |]. cbn [disjoint_from]. pose proof (SS S (S + n)%Z). lia. }
    split. { eapply unpoisoned_munch; [exact UDST | exact MU1 |]. cbn [disjoint_from]. pose proof (SS D (D + n)%Z). lia. }
    split; eapply wr_at_transport; eassumption.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma LX : forall mc x1 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x28 x29 x30 x31,
    INV mc ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f____interceptor_memcpy + 0xf4))) fc None mc (seg_rom asegs)).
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
    clear GOT1 RIC1 SHB1 INI1 LAY1 REAL1 WR11 WR21.
    call memcpy_spec; [exact SRC1 | exact LEN | exact DST1 | unfold sf_hide in SEP; exact SEP | exact MI1 |].
    do 13 zstep.
    pose proof (stk_merge asegs _ _ _ _ ST1 STP ltac:(lia)) as ST1'. clear ST1 STP.
    release_frame FR ST1' (bv_unsigned sp). finish.
  Qed.

  (* [comment removed for export] *)
  Lemma LWL : forall mc (k : nat) (c : Z) x1 x5 x6 x7 x9 x16 x17 x18 x19 x23 x24 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    Z.to_nat (shad (D + n - 1) - c) = k -> (shad D <= c < shad (D + n - 1))%Z ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (D + n + -1) 3)) (Z_to_bv 64 0) x16 x17
               x18 x19 (Z_to_bv 64 (D + n + -1)) (Z_to_bv 64 (bv_unsigned sp + -2152)) (Z_to_bv 64 (n + -65)) x23 x24
               s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f____interceptor_memcpy + 0x480))) fc None mc (seg_rom asegs)).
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

  (* [comment removed for export] *)
  Lemma LWS : forall mc x1 x5 x6 x7 x9 x15 x16 x17 x18 x19 x23 x24 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 (2147450880 + Z.shiftr D 3)) (Z_to_bv 64 (2147450880 + Z.shiftr (D + n + -1) 3)) x15 x16 x17
               x18 x19 (Z_to_bv 64 (D + n + -1)) (Z_to_bv 64 (bv_unsigned sp + -2152)) (Z_to_bv 64 (n + -65)) x23 x24
               s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f____interceptor_memcpy + 0x464))) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV N1. prep IV.
    destruct (unpoisoned_check_rd asegs mc D (D + n) (D + n + -1) 1 UD1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
    unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
    zstep. rewrite sxb_sval. do 5 zstep.
    rewrite land7_mod. rewrite (aip_zero ((D + n + -1) mod 8) (sval b2)) by (Z.div_mod_to_equations; lia).
    zstep. if_cases K6; zify_cond K6.
    - (* [comment removed for export] *) zstep. zstep. if_cases K7; zify_cond K7. 2:{ exfalso. clear - K7. cbv in K7. lia. }
      eapply LX; eassumption.
    - eapply LWL; [exact IV0 | assumption | reflexivity |].
      unfold shad, ASHOFF in K6 |- *. rewrite !Z.shiftr_div_pow2 in K6 |- * by lia. change (2^3)%Z with 8%Z in K6 |- *.
      Z.div_mod_to_equations; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma LW : forall mc x1 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x23 x24 x28 x29 x30 x31,
    INV mc ->
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 (D + n)) (Z_to_bv 64 (bv_unsigned sp + -2152)) (Z_to_bv 64 (n + -65)) x23 x24
               s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f____interceptor_memcpy + 0xac))) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV. prep IV.
    zstep. rewrite zb_lxor_ones by lia. zstep. if_cases K1; zify_cond K1. { exfalso. lia. }
    zstep. zstep. if_cases K2; zify_cond K2.
    - (* [comment removed for export] *)
      zstep. if_cases K3; zify_cond K3.
      2:{ (* [comment removed for export] *) zstep. eapply LX; eassumption. }
      do 5 zstep.
      call_sp rip_spec;
        [ exact MI1 | exact ST1 | lia | unfold KHIGH; lia | exact GOT1 | exact SHB1 | exact LAY1 | exact APPD | exact UD1
        | pose proof BND_ok as B; unfold BND in B; lia
        | eapply rng_sub'; [exact RSTK | lia] | ].
      do 5 zstep. if_cases K4; zify_cond K4. 2:{ exfalso. clear -K4. cbv in K4. lia. }
      eapply LX; eapply inv_of; eassumption.
    - (* [comment removed for export] *)
      assert (N1 : (1 <= n <= 64)%Z) by (clear - K2 BL0; Z.div_mod_to_equations; lia).
      do 10 zstep.
      change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by lia. zsimp.
      unfold sf_hide in R2.
      destruct (shadow_probe8 asegs mc RLO2 RHI2 D WR21 ltac:(apply no_image_asan; pose proof BND_ok as B; unfold BND in B; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R2; lia)) as [w1 P1].
      destruct (shadow_probe8 asegs mc RLO2 RHI2 (D + n + -1) WR21 ltac:(apply no_image_asan; pose proof BND_ok as B; unfold BND in B; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R2; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      move P1 at bottom. zstep. move P2 at bottom. zstep. zstep. zstep. if_cases K5; zify_cond K5.
      + eapply LWS; eassumption.
      + eapply LX; eassumption.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma LRL : forall mc (k : nat) (c : Z) x5 x6 x7 x9 x16 x17 x18 x23 x24 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    Z.to_nat (shad (S + n - 1) - c) = k -> (shad S <= c < shad (S + n - 1))%Z ->
    evtF asegs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (S + n + -1) 3)) (Z_to_bv 64 0) x16 x17
               x18 (Z_to_bv 64 (S + n + -1)) (Z_to_bv 64 (D + n)) (Z_to_bv 64 (bv_unsigned sp + -2152)) (Z_to_bv 64 (n + -65)) x23 x24
               s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f____interceptor_memcpy + 0x380))) fc None mc (seg_rom asegs)).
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

  (* [comment removed for export] *)
  Lemma LRS : forall mc x5 x6 x7 x9 x15 x16 x17 x18 x23 x24 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    evtF asegs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 (2147450880 + Z.shiftr S 3)) (Z_to_bv 64 (2147450880 + Z.shiftr (S + n + -1) 3)) x15 x16 x17
               x18 (Z_to_bv 64 (S + n + -1)) (Z_to_bv 64 (D + n)) (Z_to_bv 64 (bv_unsigned sp + -2152)) (Z_to_bv 64 (n + -65)) x23 x24
               s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f____interceptor_memcpy + 0x364))) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV N1. prep IV.
    destruct (unpoisoned_check_rd asegs mc S (S + n) (S + n + -1) 1 US1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
    unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
    zstep. rewrite sxb_sval. do 5 zstep.
    rewrite land7_mod. rewrite (aip_zero ((S + n + -1) mod 8) (sval b2)) by (Z.div_mod_to_equations; lia).
    zstep. if_cases K6; zify_cond K6.
    - (* [comment removed for export] *) zstep. zstep. if_cases K7; zify_cond K7. 2:{ exfalso. clear - K7. cbv in K7. lia. }
      eapply LW; eassumption.
    - eapply LRL; [exact IV0 | assumption | reflexivity |].
      unfold shad, ASHOFF in K6 |- *. rewrite !Z.shiftr_div_pow2 in K6 |- * by lia. change (2^3)%Z with 8%Z in K6 |- *.
      Z.div_mod_to_equations; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma LR : forall mc x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x22 x23 x24 x28 x29 x30 x31,
    INV mc ->
    evtF asegs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 (Z_to_bv 64 (S + n)) (Z_to_bv 64 (D + n)) (Z_to_bv 64 (bv_unsigned sp + -2152)) x22 x23 x24
               s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAU.f____interceptor_memcpy + 0x60))) fc None mc (seg_rom asegs)).
  Proof.
    intros until x31. intros IV. prep IV.
    zstep. rewrite zb_lxor_ones by lia. zstep. if_cases K1; zify_cond K1. { exfalso. lia. }
    zstep. zstep. zstep. if_cases K2; zify_cond K2.
    - (* [comment removed for export] *)
      zstep. if_cases K3; zify_cond K3.
      2:{ (* [comment removed for export] *) zstep. eapply LW; eassumption. }
      do 6 zstep.
      (*     size gate (          ): the 11-15 `call_sp rip_spec; [ ... ]` was one 2.07 s u sentence; here the same
         eleven side goals, in the same order, as one sentence each (the twelfth goal continues the walk). *)
      call_sp rip_spec.
      1: exact MI1. 1: exact ST1. 1: lia. 1: (unfold KHIGH; lia). 1: exact GOT1. 1: exact SHB1. 1: exact LAY1.
      1: exact APPS. 1: exact US1.
      1: (pose proof BND_ok as B; unfold BND in B; lia).
      1: (eapply rng_sub'; [exact RSTK | lia]).
      do 5 zstep. if_cases K4; zify_cond K4. 2:{ exfalso. clear -K4. cbv in K4. lia. }
      eapply LW; eapply inv_of; eassumption.
    - (* [comment removed for export] *)
      assert (N1 : (1 <= n <= 64)%Z) by (clear - K2 BL0; Z.div_mod_to_equations; lia).
      do 10 zstep.
      change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by lia. zsimp.
      unfold sf_hide in R1.
      destruct (shadow_probe8 asegs mc RLO1 RHI1 S WR11 ltac:(apply no_image_asan; pose proof BND_ok as B; unfold BND in B; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R1; lia)) as [w1 P1].
      destruct (shadow_probe8 asegs mc RLO1 RHI1 (S + n + -1) WR11 ltac:(apply no_image_asan; pose proof BND_ok as B; unfold BND in B; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R1; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      move P1 at bottom. zstep. move P2 at bottom. zstep. zstep. zstep. if_cases K5; zify_cond K5.
      + eapply LRS; eassumption.
      + eapply LW; eassumption.
  Qed.

  (* [comment removed for export] *)
  Lemma memcpy_i_body :
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrAU.f____interceptor_memcpy) fc None m (seg_rom asegs)).
  Proof.
    pose proof (munch_refl [(bv_unsigned sp + -2240, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof BL_ok as BL0. unfold BL in BL0.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2240) 2240) by (eapply rng_sub'; [exact RSTK| lia]).
    assert (LO' : (lo <= bv_unsigned sp - 2160)%Z) by lia.
    change (?P) with (sf_hide P) in SEP; change (?P) with (sf_hide P) in SEPS;
    change (?P) with (sf_hide P) in R1; change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO; change (?P) with (sf_hide P) in NSZ.
    (* [comment removed for export] *)
    change (?P) with (sf_hide P) in SRC; change (?P) with (sf_hide P) in DST.
    pose proof ST as ST0. change (?P) with (sf_hide P) in ST.
    change (?P) with (sf_hide P) in WR1; change (?P) with (sf_hide P) in WR2.
    carve_frame 80%nat ST0.
    destruct (stk_split asegs _ lo (bv_unsigned sp + -2160) (bv_unsigned sp + -80) ST0 ltac:(lia)) as [ST0' STP]. clear ST0. rename ST0' into ST0.
    do 13 zstep.
    do 3 zstep. cbv beta. zsimp. zstep. if_cases K0; zify_cond K0. { exfalso. clear - K0. cbv in K0. lia. }
    do 4 zstep.
    (* [comment removed for export] *)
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

Lemma memcpy_i_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (src junk : list byte) (RLO1 RHI1 RLO2 RHI2 : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2240)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_got_ric m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_mem m ->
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
  evtF asegs RNG (memcpy_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f____interceptor_memcpy) fc None m (seg_rom asegs)).
Proof. intros. eapply memcpy_i_body; eassumption. Qed.
End CANSEC1.
