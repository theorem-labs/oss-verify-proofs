(*                      D17b/DP/Tr2/Sp/P_fr_core.v, library piece               for        (           ,    ;       's word of
         ). The 11-15 frame lemmas below, carried to the r2 vocabulary D17b/DP/Tr2/{PSpFrame, ArmStmtP} (api r2         ,
   PLAIN pin            , lps         ), 11-15 names, Section variables and argument order kept, so ported call sites read
   the same (e.g. [aminv_machine hp F ..], [ainv_reframeL librep hp LR_FRAME LR_VM F ..], [minvK_reframeL librep hp LR_FRAME F ..]).
   Sources (w2 plain-tactic copies of the 11-15 texts):
     D17b/DP/Sp/P_fr_mut.v  : noteW l.74, presP_arm_of_note l.84, aminv_machine l.197, presP_of_munch_in l.219,
                              pscratch_frame l.244, rw_cells_presP_none l.542 (helper), pscratch_presP_none l.553
     D17b/DP/Sp/P_fr_mut2.v : AINV l.142, AINV_minv l.156 (plus AINV_minvc l.154, minvc_AINV l.158, same few lines)
     D17b/DP/Sp/P_arm_lib.v : ainv_reframeL l.81, minvK_reframeL l.160, slot_factsL l.136
     D17b/DP/Sp/PA_hput.v   : hs_rel_nth_error l.265 (helper of slot_factsL)
   Statement changes from 11-15 (frame literals -> Tr2/PSpFrame names, and the r2 band shapes):
     - noteW: V + 144 .. V + 168 written as ac_sp F + P_V_OFF + 144 .. + 168 (11-15: + 536 + 144).
     - aminv_machine: ac_sp F + P_TR_FRAME <= 2^47 (11-15: + 1344).
     - pscratch_frame: the window side condition is the 11-15 four-way split with the r2 names: band A
       [SPF + P_BAND_OFF, SPF + P_HN_OFF) (11-15: [SPF+96, SPF+288)), V .. locals [SPF + P_V_OFF, SPF + P_LOCALS_OFF)
       (11-15: [SPF+536, SPF+1184)), below SPF, at/above SPF + P_SAVES_OFF (11-15: SPF+1240). Its proof transports the FOUR r2
       pscratch bands (scratch 80 @SPF, op spill 8 @P_HN_OFF, line 240 @P_S_OFF, locals 56 @P_LOCALS_OFF; 11-15: three).
     - pscratch_presP_none: same statement; the proof walks the four r2 bands.
     - ainv_reframeL / minvK_reframeL: wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF) (11-15: + 1184).
     - AINV: the body of Tr2/ArmStmtP.MemInvPc (text-identical to the 11-15 body over the r2 names).
   Not in the piece: hs_rel_clearL (needs P_hclear.hclear_list:       's module), acct_postL (      's acct_tailK_r2 site).
   Imports: built w2 modules only (Tr2 PSpFrame / ArmStmtP 4b15e327 / PSpInv, D17b/DP/Sp/PSpPres, D17b/DP/Tr2/Pf/P_fr_lib beaa8010).
   r1 (      ): after                    C1 (pactx_ok's 7th conjunct pk_cfg (ac_k F) = ac_cfg F) every pactx_ok destruct takes a
   7th name PKC; no statement changed. (r0 59f28469 was built against the 6-conjunct ArmStmtP 5b0ceef1.)
   r2 (      ,       's word,           ): noteW is no longer a Definition here but a parsing Notation for the published site's
   anote_siteL_r2.noteW_r2 (                                       , same text), so one constant names the note footprint. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require anote_siteL_r2.   (* noteW_r2 (   ), not imported *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_fr_core () := KReplay.lz_vm "#$N>I;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DP3Tr28ArmStmtP5actxP00I9!swU7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj!v7Y4!v4$P!v4%!s,%00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option!x}a7VmCells3vmc00!t:<4list!yC`<!s,%Blocks5blockC!{~k8pactx_ok!u625Logic3and!uQ4!sA%2eq!s@/!x74Z00C56Stdlib6ZArith6BinInt1Z6moduloC!~;n_sp!yl>Z!yG?1Z01!ty<2le!x$W3Lib8RunConst4ATOP!ucplo!u#<3add!t:l;ARM_STACK_!u7ePSpFrame:P_TR_FRAME!v3pab!v3=pow!#38F1C4!sh&5Lists4List2In!tvl6ac_buf!x{qb!wal6pk_cfg!tml4ac_k!v[pcfgC!#7ZfVATC:!tf]5DPImg5psegs!wDl7P_V_OFF!uW_5VmRep6vm_rel!w@ppayI!tgd5vm_wf!#;TX!sp1;arena_chain!y$g8mv_!sy$C!#DPd7d!sq&!yx^=R!#>4$_iface5RHEAPC!#?J:3app!#?Gj8blk_addrC!#D@\relim7zlength!vof5d!~Wc!#I2'_prog!vJpsize!#Dvf6vmc!|'%!#?s<t!{Qg7mv!u|\!sr3;!sr&_len!#A_c7ATOP_lo!|F_>!|F0PG!|G$_block_range_proof!#>#69in_or_ap!#Dy,!#Fp-or01!~1m<r!tc-I!t?;0C<!t?]3Tr22Pf8P_fr_lib@!#62$head!tE%!u^<2!y2g5mv_pc!}lf4d!snb!t`'9mv_op_off!tdf8d!srf!th'<mv_frame_end!vQife!tgg6mv!#BSj:!sq%!#31Z!su7repeats!vOf9d!ssg!#?4-ters!wI`!#@w$2zb!uUf7d!t^e!#8B-step_max!tif:d!sth!~B/budget!~Bi!sre!y'/steps!x>i!sqd!#>N-n_ok!tef6d!spd!y|/n_liberr!y|i!stg!y|/n_skip!y|i!sre!th'=mv_saw!vXm<d!svj!#7_-last_r!#>[f9d!ssg!}Z/n_chk!}Zi!sqd!z-1fail!z-k!src!th/failed!thi!sre!{p/!#H?$ba!#;@`!{p,!svi!tp'<mv_out_byte!#8df;d!sui!tn'>!tn&writt!#C<`!tp&=d!swk!z>/diges!#>-i!sre!th'6mv_rn!#W]f5d!soc!#>&-liv!{tg6d!spd!#c4%hs_re!#5/f3d_h!vDg4mv!soi7mv_bi!#Kgg6d!spd!#;'/!tej7d!sq&!#WNm9!#i5$_w!#SaW6Common7RunDraw:atop!#X=$!#_?24Znat5Nat2Z9is_nonneg!#e;;6!#cU%!#zt;of_nat!sF<>pow_po!t6'!#[974True!#a8=:pow!tv+!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!s{;7div_modC!#~A7no!uI=3mul!sC=div!sC<=mod!v'$bound!sMAneg!sM25!ue$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!wE=1!z4W3Lib9LiaTuning9zify_don!#_I9eq01!$+`;:comparison!xy>7!sL%!t/3!$,O22I!y>5:ZM!s1';!s|%!u[$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N!sRO3!u5K5!sOK7!sOK4!sO67EnvRing3Pol01!$-S?3!y0B!u|76VarMap1t!un8!sD,2!sD@1I!sD?!y|75Tauto8GFormula08I!vBC7!sQ'0C!su;5eKind!$6W<uni!t\?4kind!vD8!t|37!sJF4K!uHL1!xf>5PExpr!sI8!st13Op2!y7/!us8!sF=!$;$&2!tZE!sIF3!sIE5!uHI3!w1F5!sJF6!t=I5!u/E7!z><8B!t<&!sH6!#3u,CZ!sT$Checker_sou!zs?bool!$A8-!sF81!t@A=!t@0!sR6!}c&4f!|N5!#:_$5False!~%H3!#?=75proj!#;I<3nat!$+T`!#\[-scratc!#IGg6h!#Sc$!#Flm;VAT_!#E2$s!#>l73and!#?{X!#Io3wf!$-cd!#M;'zu64!xK88eq_ind_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** P_fr_mut.v l.42-45 (for       's accounting tail): two pure facts, text identical *)
Lemma fnv_fold2_acct : forall d op rc, fnv_fold d [op; rc] = acct_digest d op rc.
Proof. intros. unfold fnv_fold, acct_digest. cbn [fold_left]. rewrite !fnv_step_spec. reflexivity. Qed.
Lemma norm_rc_small : forall r, 0 <= r <= 2 -> norm_rc r = r.
Proof. intros r Hr. unfold norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP. destruct (Z.eqb_spec r 0); destruct (Z.eqb_spec r 1); cbn; lia. Qed.

Section FrCore.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the law texts (fields of Tr2/ArmStmtP.arm_machP), as 11-15 P_arm_lib's Section hypotheses, same names and order *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).

  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation MINVc := (MemInvPc librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  (* ==================================================================== *)
  (** ** P_fr_mut.v: the note's footprint and what it leaves of the caller's facts *)
  (* ==================================================================== *)
  (** P_fr_mut.v l.74: r2 = the site's definition (                               noteW_r2; RULING      one constant per
      footprint), kept under the 11-15 name for the ported call sites *)
  Notation noteW := anote_siteL_r2.noteW_r2 (only parsing).

  (** P_fr_mut.v l.84: the arm's window takes the note's V writes; the rest of the footprint is not the caller's *)
  Lemma presP_arm_of_note : forall F st L m m',
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch (noteW F) m m' -> wmono psegs m m' -> presP F (winArmP F) m m'.
  Proof.
    intros F st L m m' HP AOK MU WM a Ha HC. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_P in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold anote_siteL_r2.noteW_r2, pclient, PRELRO_LO, winArmP, plib_w, GLOBALS_TOP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF, P_V_OFF in *. cbn.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - repeat split; lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
      repeat split; lia.
    - repeat split; try lia.
  Qed.

  (** P_fr_mut.v l.197 *)
  Lemma aminv_machine : forall F (d : DS) st m c LA LBL,
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c
    /\ ATOP + 65536 <= ac_sp F /\ AddrP.img_hi + 65536 <= ac_sp F /\ ac_sp F + P_TR_FRAME <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP <= ac_lo F /\ ac_lo F + 65536 <= ac_sp F
    /\ 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP
    /\ mv_prog c + mv_prog_len c <= ATOP /\ 0 <= mv_arena c < 2^64.
  Proof.
    ltac2:(KReplay.run1z (kr_t_P_fr_core ()) [] "#+Vip%1p%2p%3p%4p%5p%6p%7p'2g0000g001Ag002MS10g003VS11g004WS12O3g005Zg006cS13g007FS14g007dS15Q!s%1g008IS16O1O1S17O1S18O1S19!s7%:O1S1;O1g008nQ13Q14Q18!sB%<O1pB1!t]%9Pg00:ZS1=g00;:S1>O1Q1=Q1>!sb$<Hp,2rcf6O2g00=ZS1?g00>5S1@g00>OS!uE$>mS1Bg00?MS1Cf7!s`$@\S1DQ19O1S1E!sd$A:S1FO3Q!si$AXS1Gg00B4S1!t2%!s\$C:S1If7O1O2Q1?Q!sI$DIS1JQ!s=%g00DfS1KO2Q!t8%!sN'Q1JQ!tJ+F;S1L!tB$GOS1M!sN1M!sK&H^S1NQ1D!vm$!ve&OQ1Dg00I;S1PQ!s%,!sG,QO1S1R!s2%SO1S1TO2S1U!t+$g00I`S1VQ1>g00J7S1W!t9&KGS1X!tT$3Q1@Q!vR$LVS1Yg00MfS1Z!sB$1g00O4S1[!sP%O2!s$'g00PDS1\g00QLS1]f5!ud&8!sZ$RTS1^O2f4O4g00SeS1_Q11Q12p,2hpg00TnS1`f9O1Q1[f9O1f8f5O7g00V>S1a!sR%f9!z=$WHS1bQ1]f8g00XVS1c!u9&YcS1dQ10!sT&:O4f6O5g00ZnS1e!y;%:g00\>S1fQ1>Q1Xf<O1Q!s3$f7f6O3O3f9O4!xB%\[S1gQ1Wf=O1!tf%=!wj%!x7%[f!z=%]lS1h!vN%_4S1i!tO,=O4O2O2Q1`f>!s`/`f?O1Q!s['`=S1j!s[,>!s['JQ!tL%?!w=&aGS1k!s7+!sJ%?g00bXS1l!u>%!y{+!zl'!yQ'!s%>:!st$!s$4S1mO2S1nQ1Cf@!{%2!szD!s%%P!s+'!s/+!z_&oO1S1p!tF9!tP/qQ!tS%r!tS7!s8$Q1LO2Q!{B&!zu%Q1B!sC+EO2Q!~,&!s]$!v5,I!sv4!s8$!t?$!t</g00ceS1sQ1F!wU&@!tj%t!sc0tQ!wa%!sC$O2!t8,!sL-g00dAS1uf<!x=$eMS1vf<!sU;FQ1c!sD's!s2&Q1NQ!~]$!w|$S1wO2S1x!}:,!s$1!#6=$!s+Mf0!v_09!v_C:!v_4:O1Q!#5M&!sD3!s8$!wu&M!sD1!s5$!x3,V!}P$W!s;%X!sQ$!#4@%Q1YQ1Z!s8$!}E$:!#410!ts7;!ts4;!ts-!sD3!s8$!ts+!sD0!s5$!ts5!s;$X!sQ$!ts1;!ts';!ts/Q1\Q1]f9!t<&!xB$^O2f8O4Q!#5h/Q1`f=O!#3{&f<f9O7Q!#5^'=O3Q!#5Y$<Q1c!tS%d!#3I/f:O5Q!#5J&>Q!#5E'!{J$fQ1>f;f:O3O3f=O4!uW$!{C$A!u+'AO!#4^,[fBO!#4^%Q!#56-A!#56+B!sV/`fC!sV,!#51,B!#512C!t=%k!s2+!x5+l!tx%!wB%nQ1CfD!wT/r!s84J!s8&!~p=!sC$!{7?!sv3!s8$!~p+!sD,!~k-D!~k%y!s^0y!uH&D!~k>Q1u!uX%v!#3q&!~a:!sD&s!s2&Q!~Nq!ux2=!ux4>O!|<,>!w64>!w6+M!sD1!s5$!|<5!s;$X!sQ$!|<1>!z6'>!|<1!tX-?!tX-?!tX4?!tX-!sD0!s5$!tX5!s;$X!sQ$!tX1?!tX'?!tX,!}l&=!t:&!wM$^O2f<!}l7AO!|O'f@f=!}l/A!}l+@Q1c!tQ%d!|+0f>!}l-B!}l,!zF$!}l$?f>!}l$A!}l/E!u&'E!}</[fFO!}l7E!}l,F!sV/`fGO!}l7F!}l3G!}l-G!}l2!tx$!}l-HO!}l3H!x&4HO!}l>!sC$!}l?!sv3!s8$!}l+!sD,!}l-H!}l%z!s^0z!uH&H!}lB!uX$v!~m'!}l:!sD&s!s2&!}lu!u_$!z%$!{y&A!vu4B!vu+M!#7E&!{y'!sA$!{y3!s;$X!sQ$!{y1B!yu'B!{y/!t8-C!t8-C!t81C!t87!s;$X!sQ$!t81!#8^%[!sA%O!}1,A!t8&!vj$^O2f@!}17EO!{l'fDfA!}1/E!}1+DQ1c!tO%d!{I0fB!}1-F!}1,!yc$!}1$CfB!}1$E!}1/I!u$'I!}11JO!}17I!}1,J!}11KO!}17J!}13K!}1-K!}12!tx$!}1-L!}14L!y:4LO!}1>!sC$!}1?!sv3!s8$!}1+L!}17L!}1%{!s^0{!uH&L!}1B!uX$v!~2'!}1:H!}1-!sW$!}1vC!z%%!{Y&E!{Y1FO!{Y6!s;$XfF!{Y4F!yW'F!{Y,!sp'G!sp7!s;$XfG!sp4!#7=%[!sA%O!|I'E!#6d-^O2fD!|I7IO!{+'fHfE!|I/I!|I+HQ1c!tM%d!za0fF!|I-J!|I,!x{$!|I$GfF!|I$I!|I/M!t~'M!|I1NO!|I7M!|I,N!|I1OO!|I7N!|I3O!|I-O!|I2!tx$!|I-P!|I4P!|I4PO!|I>!sC$!|I?!sv3!s8$!|I+P!|I7P!|I%|!s^0|!uH&P!|IB!uX$v!}J'!|I:L!|I-!sW$!|IsM!y~%!{93JO!{9$J!{94J!y9'J!{9'!s\-K!s\%K!s\4!#5{%[!sA'!{m$I!#5H-^O2fH!{m7MO!zP'fLfI!{m/M!{m+LQ1c!tK%d!z,0fJ!{m-N!{m,!xG$!{m$KfJ!{m$M!{m/Q!t|'Q!{m1RO!{m7Q!{m,R!{m1SO!{m7R!{m3S!{m-S!{m2!tx$!{m-T!{m4T!{m4TO!{m>!sC$!{m?!sv3!s8$!{m+T!{m7T!{m%}!s^0}!uH&T!{mB!uX$v!|n'!{m:P!{m-!sW$!{mp!z}'!z%$XfM!z}4N!y#'N!z}-L!w5&OO!z}&K!z}7!t|$[fPO1fOfL!z}/P!z}+OQ1c!#6b$d!ym0fM!z}-Q!z},!yn$!z}$NfM!z}$P!z}&}Q1[!wj'!zt'U!zt8T!zt,U!zt1V!zt8U!zt3V!zt-V!zt'g00f]!yc+G!#bvK!s%DP!s%:!sA>!s%56O1!s$=S1~!sE?!s$IS20!{&/S21g00gf!x0%V!x0,X!x0+SfRO3S22O3fUQ1WfXO1f4g00iIS23!sT-22!sD&g00igS24!zu,!ss$!sL$O3!s<1!s}$:O3O!#k~$jA!tW$!x/&X!u#%5!x2&!s5&6!~t&!~=-Y!s@%7!#3S127!#3O4F!ss&!sY&8!~J/27Q28O2S29!vA/g00kXS2:Q1GQ29!#3n%GQ1qQ27!~4,!#5d%!zY$!#5d,Z!#5d3Z!#5d3ZO!#k94!yR+5Q1QO1S2;!x75<O!#6?8!sv$!#6?>!tQ3!s8$!#6?'Z!#6?6Z!tA%=!vM0=!vj&!sC$O!#6?<!v3$v!}:$!#6?<V!#6?,!sW$!#6?;f0!ti0[!tL'!u|/!s@$\!u'%>!xt=!sH&?!uM0>Q2?O2S2@!tz0!xo&@!xo0>!xo2!tN1]!t+%A!tN=!sH&B!tN0AQ2BO2S2C!tN7C!tN0A!tL0l!x6%!z=-^!z=4^!z=4^O1Q!yb<^!ybC!sv3!s8$!yb+^!yb7^!uk%D!uk0D!v0&^!ybB!uX$v!zc'!yb:Z!yb-Z!ybD!w{1_O1!uj7!wx'`!u3%E!te0g!s@-FQ2EO2S2G!x+7G!x+0F!x+0!t3-a!sq%H!t35!s@&IQ2HO2S2J!t37J!t30I!y70^!y72b!y74b!y74b!y7?b!y7C!sv3!s8$!y7+b!y77b!u[%K!s^/2K!v:&b!y7B!uX$v!z8'!y7:^!y7-^!y7D!w`-c!#3s,!w]-d!u$%L!sL&!s5$O2S2M!wf7M!wf0L!xq1!sx'e!sx%N!sx&e!sx'O!sx7O!sx0N!x^-b!x^2f!x^4f!x^4f!x^?f!x^C!sv3!s8$!x^+f!x^7f!ub%P!s^/2P!up&f!x^B!uX$v!y_'!x^:b!x^-b!x^G!wM'gO!#Dr+g!tX6!wG%!sU+h!u@%Q!sX&h!sX'!wd-QO!#E\$l2!sl$fg!#BR+iO!#BR&dfcO3O3ffQ1cfeO!#HF0hO4fdfFfE!s]$VQ1>f0feO3Q!#Bm'k!so+ffeO3S2Rf1g00mO!sU&1!sK&!#Bl&f1Q2R!sg'fffef1Q!#CF&f1ff!sN,feO3f0O3O5O3O5i202HbpB0120i211!s1%1O:!wC0e!wC-e!wC+fI!#KQ4jO1Q1[fjO1fiffO7!z;-ufgO1Q1`!u,'!s?+v!s?%!#J,3jO4O2!sP-g00miS2SfgO1g00o3S2T!sT1!sR/10;S2U!sR%11IS2V!sR>2US2W!sR&3fS2X!sR>4nS2Y!u%%[!uB2g0169S2Z!uG/i!uG?17HS2[!tG&8WS2\!tG>9dS2]!sR&;1S2^g01<6S2_!sZ1!t_2=AS2`!s\&>QS2a!t0>?_S2b!sR&@mS2c!sR>B9S2d!sR&CFS2e!sR>DQS2f!sR&E]S2g!sR>FgS2h!sR&H7S2i!sR>IES2j!sR&JSS2k!sR>K_S2l!w_$!vW$M1S2m!vW@NAS2n!t'&OPS2o!t'>P]S2p!sR&QjS2q!sR>S5S2r!sR&TCS2s!sR>UOS2t!u',V]S2u!u'@WiS2v!t'&Y;S2w!t'>ZKS2x!sR&[\S2y!sR>\kS2z!sR&^>S2{!sR>_OS2|!sR&`]S2}!sR>aiS2~!sR&c4S30!sR>d=S31!sR&eIS32!sR5g01fSS33!$>`+1g\S34!sP0g01hcS35fgO1O4!t0/ilS36!t0&k8S37!t04!sO&lBS38!sO&mOS39!sO2!#:::!s$A!tY$lfh!#>01l!#>03l!#>03l!#>0>l!#>0B!sv3!s8$!#>0'l!#>06lO1O1S3:!s^/3:!#;|%l!#>0A!uX$vfh!#>0?h!#9k,hO!#IyHu!#<p$`fm!#9Z3j!#9Z7m!#791Q2S!sP$!#9P-m!zG0Q2U!sH%V!sH=W!sH%X!sH=Y!#;p&n!tw12Z!tw/i!tw?[!t3%\!t3=]!sH%^Q!#8q-m!#3;1Q2!#=L$!#8g-!so3b!sH%c!sH=d!sH%e!sH=f!sH%g!sH=h!sH%i!sH=j!sH%k!sH=l!ui+m!ui?n!sM%o!so=p!sH%q!sH=r!sH%s!sH=t!t[+u!t[?!zZ%!#7Q-!so3x!sH%y!sH=z!sH%{!sH=|!sH%}!sH=~!sH$!#7%-!sH231!sH%2!sH6!#6r+Q!#6m-mO4Q35fj!#6h/Q36!so%7!so4!sE%8!sE%9!sE2!~^;!s$A!tE,1v!#G~$!~d4n!~d6kO!~d1n!vL2U!sH%V!sH=W!sH%X!sH=Y!t^%[fo!~d4k!~d8!tw5[!t3%\!t3=]!sH%!~d1n!~d6!sM$a!so=b!sH%c!sH=d!sH%e!sH=f!sH%g!sH=h!sH%i!sH=j!sH%k!sH=l!ui+m!ui?n!sM%o!so=p!sH%q!sH=r!sH%s!sH=t!t[+u!t[?!zZ%!~d/!so3x!sH%y!sH=z!sH%{!sH=|!sH%}!sH=~!sH$!~d/!sH231!sH%2!sH6!~d:n!~d%k!~d4k!~d2!so&!sE%8!sE%9!sE2!~PE!s$5!tC$l!#@d$!#B8,p!#B83p!#B83pO!#B8=p!#B8B!sv3!s8$!#B8'p!#B86p!#B8$;!#B8/;!#B8%p!#B8A!uX$v!#C9&!#B89l!#B8,l!#B8Ivfm!#697p!#695nO!#690q!yy2U!sH%V!sH=W!sH%X!sH=Y!sH$1[fr!#693n!#697q!#695!t3$\!t3=]!sH%!#690q!#695!sM$a!so=b!sH%c!sH=d!sH%e!sH=f!sH%g!sH=h!sH%i!sH=j!sH%k!sH=l!ui+m!ui?n!sM%o!so=p!sH%q!sH=r!sH%s!sH=t!t[+u!t[?v!sM%w!so=x!sH%y!sH=z!sH%{!sH=|!sH%}!sH=~!sH$!#69-!sH231!sH%2!sH6!#699q!#69$n!#693n!#691!so&!sE%8!sE%9!sE2!~E;!s$?g01nZ!#`n's!}'%sO1frfofRfQg0200S3<!#5K'?Q21!#5^1!$'$~!s%&!$&7f3=O2S3>O2S3?g021>S3@g021cS3AQ!#3U1sO4O2S3BO1S3C!#6Y$g022CS3DQ3BO1O2S3EQ3@Q!sa&!#61,tO4S3FO2S3GO1S3H!#7?%3DQ!s7%IO2S3Jg022cS3KQ1OQ1TO2S3L!#8u&OO2S3M!#7v&T!#7r%FQ1U!$3b&S3N!s/'O!sN'!s\$Pg023KS3Qg023gS3R!t,%f1O3pB0000i222HapB0122S3SQ3PQ3Q!si'UO2S3T!$4I'!sI$UQ!tr&wO2S3VQ!tg,w!tg,x!tg,W!s/'X!t&&!tR&w!tR,!tL'Y!tL1xO2S3Z!tL1[g024KS3\!#<'%z!x7%]Q1EO2S3^!vz']O2!sm'!s?$_!s4'!#y'&|!s_%`!sF$!$7I0S3aQ3\Q1Cf{!#>,%S3b!sf'!s;$O2Q!sx0Cf}!sP+c!ss3dg025<S3eQ1Cf|!sN+fg025]!}w&1EQ1FO3S3gO1S3h!s<'!s~&Jg0266S3iQ1Eg026SS3j!tC/O2Q3cO2O3!tA'kg0270S3l!ti1m!we'!s4$nQ1?!u:0~!sO+o!x8%3o!v<0S3pg027WS3q!sU1r!s~$!u9$2S3s!s~$!s7%BQ1Cp+01!$pu&S3t!w_%3t!sT$!t%,ug028>S3v!sX4wQ3g!#5>&j!sD&AO!#Bf,!si'xg028dS3y!sK2S3z!si,!ta+B!sD+{!s8,!ss,|g029JS3}g029fS3~!s]340eS41Q40Q3e!yj%p+01!$WA%!sG$2Q!x8,!sF'!$g0$43Q1JQ!x>$Q3jQ43!x5'1B!s3,!tZ+44Q3l!s>'S45Q!x%3!t''E!t'%6!sO&7!x4%47!x4148Q3qQ!sL+9Q!wx3!su'F!su%:!sO&;!x$%4;!x$14<Q3vQ!sL+=!wt1!sr'G!sr%>!w|44?Q3yQ!s?&S4@!wp1!se'!$_q$4!$0f$S4BQ4A!sh,CQ3}Q3~Q!sE+DeS4EQ4Df4g02;2S4Fg02;LS4Gg02<2S4H!{l'O2Q3neS4IO1S4J!vt9I!tJ%K!t'&L!vt&L!sg&S4Mf;Q!sh%N!|a2p+01J!x~+O!s`&O!s`+Pf2Q3QQ3PfBf0f1O2i231!#73$3S4QQ3PQ3ZpB1!s5$RfCQ4FQ4GQ!u6&O!u6%MeS4SO1S4TQ3Wf5!sw&G!sw%!sr'U!sr$T!sr'VfHQ!s[%WQ3N!w4$!s%Eg02<SS4Xg02=3S4Yg02=_S4Zg02>KS4[!sI%?4S4\!s1&]S4]Q!s%Ig02@<S4!$30$4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4!#}Y$4iO1S4jO2S4kQ!t[$Q!tV$Q4hO2S4l!s:1fO2S4m!s:1cO2S4n!s4'^O2S4oO3!s$%g02@[S4pO2S4qQ4XQ!uu$AGS4r!sk1!uE%j!ta%sO2!sD1eO2S4t!s4'dO2S4uO3O3S4vQ4ZQ!vb'B3!s-&!sN$!|A$4oO3S4w!sI+CES4x!s1&n!s-%DO!$D}$2S4y!t]-sO1S4zO2O3S4{!t]'!vA+x!s+$yQ4mO3S4|!s='n!u-1bO2S4}!s{-^!t6%~O3S50!vC'O3Q4p!zS$!v?$!uH+!s^'iO2S51!s:1gO2S5!vD+}!sC1aO2S53!ur%54!t1-!t/'qg02DmS55Q4YO1!tT+1=!s6$g02EMS56Q1AQ!s+-g02EkS57Q1Af6O2S58f4Q!s5%:O2O4f2!sT/!s@&=O2f8g02FIS59Q1AO1O4f=Q!s2+O4f1Q!t94!sc&<O2f7!sR,f5!s>&;!t=$3!sR09O2S5:!t%1O4S5;g02FgS5<!s<$g02GES5=g02GiS5>!s;'HTS5?g02I3S5@Q5@g02ISS5AQ5=Q!sL&Q5?Q!sB$Q5Ag02J3!s?;WS5B!sB:K;S5C!vi%KfS5DQ!ze&S5Eg02LIS5FQ!s<&FO2S5GO4g02M0S5HO7O6S5Ig02MPS5JQ5@O1Q!t79Q!t2'N2S5K!st$PQ17O1S5LO2S5MQ5Fg02NUS5N!sO%O8S5O!vj$EQ!sX&5Q5LO1O2O3!s8'pO2S5PO3S5QO4Q!t`$8S5RQ!t[+!vI8!s=<IQ!u<G!tK'QO2S5SQ5FQ!u&$Q!t}3P!%@%$2O3S5T!u:,!~7&5UO3S5V!u,-W!u,D!tc@Gg02O[S5X!t9'RO2S5Y!t/&S5Z!t,bQ!t$+2;O2S5[!t$+\!t$Bg02PBS5]!tDV!z7$20O2S5^!tO,!$St&2S5_!tT+`!sqB_!sf$!sw$3=O2!s^+aO7S5b!u9FfS5c!u9V!y2%M!xo-o!u1%dO3S5e!td,1mO2S5f!tg&!v7G1qO2S5g!si$M!y`'7S5h!xYa!tb%!vx,i!suaP!|1$G!su+j!{NeQJS5k!uj,S5l!sza!wj%!wg%6O2S5mQ5YO3!u~$e!wW+!t0k8O2S5nQ5[O3S5o!t3$m!t3hM!sr$n!v4+p!u&m7O2S5qQ5fO3S5r!t6$S!u&h!}M%q!u&+s!suaU!z'2t!su,!#4-VG!wd0S5u!sVBmQ5kg02R1S5vQ!}^,OO2S5wQ1;O3!sq+xO7S5yO8O8O8S5z!s/%!s$5g02RT!tA,AO2S5{g02S6f0f2Q4Fg02ShS5|g02THS5}O2Q1@Q!s6%hf0f2O2Q5}O3dg02UT!t]$Ff1O3O4S5~i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!#K`$8i294__x3!s4$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?i2@5__x1!#\T$@i2A!s5$!t\%Ai2B!s5$!t]%Bi2C!s5$!t^%!wd$!s%G3gg02V!#QG&6!#pS%f7!#U<'f=O2S61f;O2S6!#U0'Q!sP+6Q1JQ61f3!#UM,63!#PY$f:O2S64Q6!#g6$GQ20f6O2Q1Gf6!#:3$2S65!$K^'f;f>O!$KG-f;!#VY$!sC$<f?O2f8!x]%1AfA!#\f$66!#[a$!sa%!sP$9fAO2Q1Jf?fB!sg-?fAO2f:!tN%Af@!s?,!tA$!s7&f?!s/%!t2$?!$YM0f?O2Q1sf?!#t6%!#^l-!uq'7!s;5!s+\127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$Cf0!#W{/!%XK$68!#Fy$69!#]6+R!#UK&6:Q1BQ!sI+!#w}%!sc-<Q3D!#gZ4p+01!$wj$1S6=!sI-i!sI9>!t1$[!tI+!tS,I!s0+!#ke+B!tt4?Q1`!s8&f>fDfKfLfMfXfYfafefjfkflp+01@p+01D!#Z/$Li2D7__arith!~F$Di2E7__sat53!s7$Ei2F!s7&2!s7$Fi2G2z!sT%Gi2H!sC&1!s7$Hi2I!s7&0!s7$I!sN'J2H!s8%Ji2K2H6!s2$K!#Ya,`!#ZE&!#hN$!s5'!yv&ei2L3H1!si%Li2M2H9!s2$Mi2N2H8!s2$Ni2O2H7!s2$O!t/%i2P2H5!s2$Pi2Q2H4!s2$Qi2R2H!uX%Ri2S2H!uS%Si2T2H!uB%T!t}'U1H!s1$Ui2V!uS%4!t>%Vi2W!s7&!t[%W!s+$!uj%!sZ%F!s+$Ei2X5cstr!u6%Xi2Y4cstr!s4$Yi2Z5ATOPR!s5$Z!v2/fs!v/,!#q}$!v+%Q!#qq+3?Q3CQ3EQ3HQ3JQ3LQ3OQ3SQ3UQ3VQ3XQ3YQ3[Q3^Q3aQ3bQ3dQ3fQ3kQ3mQ3pQ3rQ3uQ3wQ3xQ3zQ3|Q!#d>$42Q44Q45Q48Q49Q4<Q4=Q4?Q4@Q4CQ4EQ4DQ4JQ4MQ4NQ!#^B&4QQ4RQ!#]Z,4UQ4VQ!#]6N!#Vt3!#X3&!#Vr+!#[L'm!#X73}Q!#[4+!#Vf'S6@!s|'rQ!#ZB,Q!#Z$&Q!#YI+|Q!#XX&!#XT952Q54!#Wg06@Q!#Wb9Q5;Q!#UB%!#QGznQ5FQ!#Rb,!#AzC!#PzD!#P=gM!#DQJ!#N>BQ!#N9]nQ5dO3S6A!ta$!#MvIg!#Gq/!#Fca!tI&_!v+K!#M8bQ5k!#I},6B!#I}f[Q5YO3S6CQ5XQ6A!#M'mmQ5M!#N&%[!s}hn!#Mi9!#H2;Q5{Q5~pB212!#8h$!#8z$!#Ew$!#Eo$!#Eg$!#E_$:!#FE$!#F=$!#F5$!#F,$!#E}$!#Et$!#Ek$!#Eb$!#EYP!#Dy,!#E7-3Q6!%0T$Ff9O2Q!#DV-:!#DV2:!#Cm,;!#DV'!#DI'=!sC+@!#DI&>!#DI/:f@O2!sA%Gf@f;O2Q!#CO~!#COa69Q6:Q6;Q6<Q6=!#A6+Q!#B'%!#Ay?6?!#BL+!#AgK!y5$D!#=l$!#=x,G!#>2,I!s8-J!s+$!#@v-[!#@v0[!#@v1!sV$!t4%M!s+$N!s+$!#@]%!s+$P!s+$Q!s+$!#>r$S!s+$T!t@-U!s+$V!s+$!#?|;!s+$X!s+$Y!s+$!#?b-[!#?b,[!#?b~!#?b~!#?b%p-0!},?!#>[+!#=y&!#?5'5!#>J%!#>q4!#q&'lO3!s_4t!sL4nO3S6D!sO'!sX'!#p1%`O2S6E!s:1_O2S6FQ4~!#@^-!#@#=!#AD+!tK+u!s/'!#AV&!t2+6F!sA'~!#qO$6G!t14!#@c-S6H!#@b+!#p-93O2S6If9!s5&7O2S6JO4f9!sR1:f5!#pS,9!#q3>!sn$4O2S6K!s}+8O2S6L!#r>-8!sk1O4S6M!#BTC!#m?D!#iQB!#\D9g02VPS6N!sB7f;O6S6OQ5aO7S6P!t/D!#fKDi!#?7e!#dogYQ5m!#ddo!#dK$Y!srK!#cv,xO8S6Q!#>%~!#]$$[4__p!#\p$[!#3gA!#=n'4!#\;+9O2S6Rf8!#[s-S!#=|%5O2Q1?f;Q1Gf3!#[e'T!#>5+6f9!#>506!sI%U!sF&7f:O2f5O2S6V!tI&<!#[k%W!#>H%!tN$X!sV&<f7!#>K$:!#]{$Y!#>N,<O2!#>u%f<f;O2Q1sf:!$=t-6Z!#>L~!#>L7[f0Q21Q69!#>:%!#>73[!#>,5=f>!#=w4O!#=b$!#=hUs!#[;;H!#Zp$!vB$!#=g~!#=gGs!$Tn5rO4O2!tm%!#=d~!#=d~!#=d<!#:I,!#8Wg!#RmC!#7p~!#7p~!#7p1!#OF$!#uKon!#8d+!#OF3!#7I~!#7I$!#7AH!#6r&6O2Q6TQ6UQ6VQ6WQ!#5r';f<O2Q!#5i/8O2!s;%!#5P~!#5PH!#Ld0!#5P9>f>fK!#5Pxi!#5P~!#5Pii!#5P~!#5P~!#5P2!|c$!#Hd$!#H]+7Q1Af1O2S6[!#5DCy!~4,y!|}C!vY$!#rM&0O2S6\Q1sf0!$TB$6]O!$h-+!tM%^Q1sf!xj%S6_!#rr,127f0Q1cp+01NO1fWO!#k4$!#SM^!ss$E!$iJ+!s5&!#SM~!#SMWcfo!$k?,o!tp,g02W4Q1@g02WOS6`!|_$<g02Wn!sY&4]!s%~!s%TzO1!s$~1S6aO3S6bQ1@Q!v'-Y=Q35!v-$!v0~!v0Z!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%}6a!~eC!s$~!s$~!s$~!s$~!s$~!s$~!s$b3g02ZHfp!%'o%sO!%{j%ofSO4O3Q6beO=Q1lfoO1g02[`S6cQ1l!%'H$!#=l$nQ1CftO!%&?,r!s84J!s8&!%+t<tO!$i4,!s]'!%+t-!sv3!s8$!%+t'!sD,!%+t,tO1O1S6d!s^/6d!%+t%!sC$O!%+t<!uX$v!%,u&!%+t9p!#@[,pO!%+t<f0g02\;fpf0O2g02]H!sd'1g02^QS6e!v%$`fuO1!#E@,!vz$vO1O2S6f!v}0!s;&g!w$0v!w$/S6h!w'3v!w'/S6i!w-7!t#&j!w10v!w1-!sG&k!w43v!w4%lO2S6m!w7-l!w7&v!w75S6!$k|'Jf0Q1vfr!w5@r!w5-r!w5+S6o!w85i2\1zpB012\Q!v{&hQ1AQ3FO2S6p!w&&!vs%!vd%!vM%!v3%!uu%!uZ%!uC%!tx-Q1`fvO1f0!tx2!tU7!tP'c!x=,u!up%qQ!x=/!s;&r!t3-!s;$!x=/!$nQ$!x=-u!x=1tQ!x=6!t#&u!t#-!s;$!x=+!sG&vQ!x=2u!x=%wO2S6x!sd,6w!x=&u!x=7y!vC0uO1Q3I!sJ3zQ!xA/q!s;%{!xD&q!xD&S6|O2S6}O2S6~O2S70O2S71O2S72O2S73O2S74O2S75O2!#Qq1@!#T;4fuO!sS$6O1S77!tL&3DQ7!$XK$78!%$48v!s\%9O1S7:!s\-9!s\%;!#Ry<\Q!$|5%S7<!s_'`!${i2!w-$~O!$ut&!${k17=!$|`%!$zK'7>!sc'!s;$!su/3t!sd3?Q!$|L$!$z1'7@!$vz,!$yF+!$vr,!$y\0O2!s|$!#kU'7AQ3l!$z$27B!$vx3!$y^07C!}h%7C!uZ0S7DQ3q!sS4E!$vw/3{O2Q1GQ3{!$v]07FQ!${Z'!$yr'7G!${Z5C!|0/!sd'HQ!${U'!sF'S7I!${U5!&c=+!s5'!sk,J!$v_%!sP1S7KeS7LQ7KQ3e!$yF'7M!w@,4:!w90!$xr%O2Q4;!w2/NQ3l!$y7'7O!w'3!$xj&7P!v|&P!v|2QQ3q!sL,R!vu04B!vu%4B!vu2SQ3v!$y$'7T!vn0!$x:%!vg0UQ3y!s?'S7V!$zE8JO1O1S7W!se%7W!se,X!va&!sB&S7YeS7ZQ7YQ!$ym:K!sr%[!sV&\!us&\!us&S7]Q!$yf7!&SU&S7^!sY&^!sY+_!#k$Z!$#W1!$#3/o!#~u5!#~pC5O2S7`f4!#~N,2!s2-!s_88f6!sI-!s2/3!#~D-S7a!$Ap~1!$[v'!#_z$TQ5_!$Z?'!$A{E!$\?V^!$::0!$#I98O6S7b!#l,D!$=qb!$`W$U!#mCgm!$`W/!sra_!$`T/!x9J!$?4'f!#nl%!uN'S7c!#n^o!#nL9!#~^'2!#~^+6O2S7d!$[S-!~F&20f1O2!#}G$s!#nx%S7e!#?l$f6!$l{$7ff4O2Q1Gf4!sP%@!$\z%FO3Q1GQ7ff7!$Yl6!s+8!#njH[f0Q3>!#:%+!&NO&S7g!#5#+!&Mh$7h!$<?%!sJ$B!sW4i!s8/!#B%&fDfMfgp+01Bp+01F!#6j$=!wH$!#gpU!#Et%!#6d&!#gY~!#gYG6cQ6rQ75!#Cb077Q78Q7:Q!#BZ=7<Q7=Q7>Q7?Q7@Q7AQ7BQ7DQ7EQ7FQ7GQ7HQ7IQ7JQ!#=?$7MQ7NQ7OQ7QQ7RQ7SQ7TQ7UQ7VQ7XQ!#:/'!#9R$!#8}c!$;\&!$:['!$:r+~O3!#90'!$;g4!$9t3!$;<'6EQ6F!$:o4!#9o4!#8S~!#8S$mQ5FQ!$|z-7j!#8KZ`Q!#7^~!#7^0!$s;K!$pbDt!#6bOg!#6b+!tR'!#6_~!#6_31Q1JQ7df2!#6U63O2S7kf7O2Q!#6N$7ff3!#6D$6!#6D,6!#6D'1rf6!#6Dx7gQ!#5{0!#RA'!#5s-!#5itr!#5i~!#5iVsQ74!#5i~!#5iyQ!#5c@4}Q6G!#5M7!$IZ46E!#61+!#5MH!#G]46K!$G\/!#H4B7`!sU03!%9l0!#H4+!#6\B!#5cD!#4}bSQ5XQ!${w%wQ14Q1SO1O3S7lO!$\Uo!%2l$<O2O3S7!#F-$!%$SK!#5xI!s}%!u/+!#5kbQ!#5Y?!#E:$5O2!#5`0sQ1F!#Dg'!#i,%GQ1Jf3!us$!$E/$!sl$5!#5[+Jf5!#`D+!#5]^f0!#5N&M!#5N&!#5D1gfyf}!#5<$:!u{$!#5<XJ!#5<+!u0,!#5D~!#5DJtQ73!#D/~!#D/~!y|$!$3d3!#UQ92O2S7n!#47/!#4C1!s2'!#CHC!#B,9u!#S$:4O6!#BE~!#BE$m!%2k07o!su+7o!~4R!#@a-?Q6\f2!#O`'2!}E+!#sM&!s3$3!#]K,!}4@[!&dB$7i!#]B%hQ7if7!#?8$JO!$|R$!|pV!#b30K!#bq-!|s~!|sLuQ72!#?9~!#?9~!|p;7n!|B/S7p!|ED!#Z0E!#XT+q!z},q!zyI!zp'!%\1%Q1Gf1f2!$=k0!zH%f0!#Ff6p+0!{'%!#83[!#rs,!#FP~!#FPSvQ71!z=~!z=~!z=7!z$E7c!yS,c!ySR!#{m%mO2!y[&Q1Jf!#wq$!yc=!#\%+!ym'p+01B!yc`J!y\,!#y?&!yk~!ykUxQ70!yk~!yk~!yh4!$KME!#4j?!%$R$!%G_'7r!z=,r!$KzGs!$Kw%!s0&1!$KP37hfg!$KI\sQ1FQ7[!yN~!yNNyQ6~!#Se~!#Se~!#;UB6I!#DlE!#OeHUO3S7sQ!%0Y-S7!#O>+7t!#NdN!u3,!#57%f1!#4}$!#56&f2O2f3!#556!#MJ$f!'0Z,!%D:+!#jy%uQ7hf[O!tR%!#5CZ7[!s~,K!$-v4!zx~!zxLzQ6}!#jJ~!#jJ~!#jJ3!s%+!$}'2n!%>+,!#|GG!#D1$f4Q!${'/6J!#{q-!#|J::!${P-!#[H:!|bF!s=:!%iZPoO2S7v!#|R0q!#|Re`Q6O!#[]h[!%=t$7w!~v0!t$a!#:[$!%:'g!#4^$7w!#^GmS!#l+'7v!s}h_!#_0P!sr@q!#~887t!#mw-O!$m<~!$m<=!%ZB0Rf4!#n>07k!%X\%Q1Jf8f9O2S7xf4O2!$m]+4!#_c$Jf:!%Z&/!'>X$!%YB&8!s/%!t9$:!#~'+xf:!#neK!#`:I!s+$!$m{>!#o'%uQ7h!#Ha6Q7i!#:c,!${P:S!$l~&`p!#oX,[fg!%;`$!#o\-B!x3$!#IT[`!#IT&!tY;!'cf$!#;O~!#;OY{Q6|!#;O~!#;O~!#ItW!#a#R3O6S7y!#3e-u!~cH!~3+?Q6\f1O2Q6^!|%4!#_%%!$mW$!'T0&!s5,fY!#Q,_!$ng&G!z'~!z'L!yz~!yz~!yzo7yQ5x!y_/x!y_Rf1Q6]O2Q6_!y_9!xa-!'Zx%!y_gs!y\,!$|H~!$|HJ!%A\$!s$1!|s$q!s+$r!s+$s!s+$t!s+$u!s+$v!s+$x!s+$!$S=46p!#7@0Q6}O!$V[3eQ1vfqO1f3O6Q1u!s1$7O6i2]2RA!tk$]O4i2^3WFC!s5$^i2_2_H!x4$_i2`2E!$WG$`f1f0O2n201100001012!s/$0!%s$$Ui2a2E!%=3$a!sR?!%fU$b2H!w&%bi2c2R!%t[$ci2d2R!%tu$d!t>Ee2R!%sw$e!sREf2R!u>%f!sREg2R!u>%g!u>C!wZ$l!'dD$!wd%nQ1CfXO!$]+,r!s84J!s8&!'ep<!sC$!$cp>!sv3!s8$!$ZN'!sD,sQ1FQ25!sR/25Q26O!$c[<!uC$v!'ap&!$_L9!sD&s!s2&!$c[;O2ei2h2A!}0%hi2i3IB!w{%ii2j3IB!w\%ji2k3IB!w=%ki2l2HP!s2$li2m2C!zM%mi2n2WF!s2$ni2o3REL!s3$oi2p1V!s1$pi2q3PKC!s3$qi2r3IN!%[Y$r!x;+0!xg;s4AB4!#4o$s!sTEt3AA!t%%t!sSEu3ALO!s3$u!sSEv2CE!s2$v!zkEw3A1!#6x$w!sSEx3LB!vQ%xi2y2L!%^q$yi2z1c!s1$zi2{1m!s1${i2|2st!s2$|i2}1d!s1$}i2~1!wJ%~o").
Qed.

  (** P_fr_mut.v l.219 *)
  Lemma presP_of_munch_in : forall F st L (Wl : list (Z * Z)) m m',
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_sp F ->
    munch Wl m m' -> wmono psegs m m' -> Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> winArmP F a) Wl ->
    presP F (winArmP F) m m'.
  Proof.
    intros F st L Wl m m' HP SPA MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ winArmP F x -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. apply Hx. apply F1. exact R. }
    apply OUT. unfold pclient, winArmP, PRELRO_LO, GLOBALS_TOP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [exact H2| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - lia.
  Qed.

  (** P_fr_mut.v l.244, over the four r2 pscratch bands *)
  Lemma pscratch_frame : forall F m m' W,
    pscratch F m -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_sp F + P_BAND_OFF <= fst iv /\ snd iv <= ac_sp F + P_HN_OFF) \/ (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_LOCALS_OFF)
                              \/ snd iv <= ac_sp F \/ ac_sp F + P_SAVES_OFF <= fst iv) W ->
    pscratch F m'.
  Proof.
    intros F m m' W. unfold pscratch, P_BAND_OFF, P_HN_OFF, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF. intros (S1 & S2 & S3 & S4) MU WM FW.
    destruct S1 as [scr S1]. destruct S2 as [hn S2]. destruct S3 as [hl S3]. destruct S4 as [lc S4].
    assert (DJ : forall A n, (ac_sp F <= A /\ A + n <= ac_sp F + 80) \/ (ac_sp F + 264 <= A /\ A + n <= ac_sp F + 272)
                             \/ (ac_sp F + 280 <= A /\ A + n <= ac_sp F + 520) \/ (ac_sp F + 1168 <= A /\ A + n <= ac_sp F + 1224) -> disjoint_from W A n).
    { intros A n HA. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2]. }
    split; [| split; [| split]].
    - exists scr. eapply rw_cells_transport; [exact S1| exact MU| exact WM| change (Z.of_nat _) with 80; apply DJ; lia].
    - exists hn. eapply rw_cells_transport; [exact S2| exact MU| exact WM| change (Z.of_nat _) with 8; apply DJ; lia].
    - exists hl. eapply rw_cells_transport; [exact S3| exact MU| exact WM| change (Z.of_nat _) with 240; apply DJ; lia].
    - exists lc. eapply rw_cells_transport; [exact S4| exact MU| exact WM| change (Z.of_nat _) with 56; apply DJ; lia].
  Qed.

  (** P_fr_mut.v l.542 (helper of pscratch_presP_none) *)
  Lemma rw_cells_presP_none : forall F m m' A cs,
    rw_cells psegs m A cs -> presP F (fun _ => False) m m' -> ac_sp F <= A -> rw_cells psegs m' A cs.
  Proof.
    intros F m m' A cs [[Hwf HB] HW0] PR LoA. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| intros X; exact X])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| intros X; exact X])) as [_ X]. apply X. apply W2'. exact Hi.
  Qed.

  (** P_fr_mut.v l.553, over the four r2 pscratch bands *)
  Lemma pscratch_presP_none : forall F m m', pscratch F m -> presP F (fun _ => False) m m' -> pscratch F m'.
  Proof.
    intros F m m' ((scr & S1) & (hn & S2) & (hl & S3) & (loc & S4)) PR. unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF in *.
    split; [exists scr| split; [exists hn| split; [exists hl| exists loc]]]; (eapply rw_cells_presP_none; [eassumption| exact PR| lia]).
  Qed.

  (* ==================================================================== *)
  (** ** P_fr_mut2.v: the relation with V's record and the block lists in view (= the body of Tr2/ArmStmtP.MemInvPc) *)
  (* ==================================================================== *)
  (** P_fr_mut2.v l.142 *)
  Definition AINV (F : actxP) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) (errv : word) : Prop :=
      VAT psegs m (ac_sp F + P_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ PCONSTS_any F m
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_ok m d LA
      /\ RHEAP s (ac_lb F ++ LA ++ LBL) m /\ librep m d (pws c) LA LBL
      /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (ps_so s)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
      /\ rw_cells psegs m RERRNO [C4 errv] /\ stdout_ptr_cells m /\ prelro_cells0 m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F).

  (** P_fr_mut2.v l.154-159 *)
  Lemma AINV_minvc : forall F d s m c LA LBL errv, AINV F d s m c LA LBL errv -> MINVc F d s m c.
  Proof. intros F d s m c LA LBL errv H. exists LA, LBL, errv. exact H. Qed.
  Lemma AINV_minv : forall F d s m c LA LBL errv, AINV F d s m c LA LBL errv -> MINV F d s m.
  Proof. intros F d s m c LA LBL errv H. exists c, LA, LBL, errv. exact H. Qed.
  Lemma minvc_AINV : forall F d s m c, MINVc F d s m c -> exists LA LBL errv, AINV F d s m c LA LBL errv.
  Proof. intros F d s m c (LA & LBL & errv & H). exists LA, LBL, errv. exact H. Qed.

  #[local] Abbreviation AINVx := AINV.

  (* ==================================================================== *)
  (** ** P_arm_lib.v *)
  (* ==================================================================== *)
  (** P_arm_lib.v l.81: the opened relation through a silent fragment writing only inside the frame below the saves *)
  Lemma ainv_reframeL : forall F (d d' : DS) st m m' W (c c' : vmc) LA LBL errv,
    AINVx F d st m c LA LBL errv -> pactx_ok F -> PCONSTS_any F m' ->
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    AINVx F d' st m' c' LA LBL errv.
  Proof.
    intros F d d' st m m' W c c' LA LBL errv AI AOK BAND' MU WM WB MI' ST' V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN.
    destruct AI as (V & REL & WF & BAND & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_LOCALS_OFF in *.
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    unfold AINV.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| exact ET].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { unfold pws. rewrite EHC. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold allocinj_cells. rewrite EC, ES, EN. eapply allocinj_cells_frame; [exact ALLOCINJ| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  (** PA_hput.v l.265 (helper of slot_factsL) *)
  Lemma hs_rel_nth_error : forall hs cs i kd p n,
    hs_rel hp hs cs -> nth_error cs i = Some (kd, p, n) -> h_rel hp (nth i hs h_empty) (kd, p, n).
  Proof.
    intros hs cs i kd p n R E. pose proof (hs_rel_length _ _ _ R) as L.
    assert (Hi : (i < length cs)%nat) by (apply nth_error_Some; congruence).
    rewrite <- (nth_error_nth _ _ hzero E). apply hs_rel_nth; [exact R| lia].
  Qed.

  (** P_arm_lib.v l.136 *)
  Lemma slot_factsL : forall F (d : DS) c m ps LA LBL i,
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> librep m d ps LA LBL -> 0 <= i < 16 ->
    exists kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n)
      /\ kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ hp (h_p (nthN (Z.to_N i) (d_h d) h_empty)) p /\ 0 <= p < 2^64
      /\ n = h_n (nthN (Z.to_N i) (d_h d) h_empty)
      /\ (kd = K_DEF <-> exists z ds, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_def z ds))
      /\ (kd = K_INF <-> exists z st, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_inf z st))
      /\ (kd = 0 -> h_p (nthN (Z.to_N i) (d_h d) h_empty) = None)
      /\ 0 <= kd <= 64.
  Proof.
    intros F d c m ps LA LBL i REL WF LR IR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat i)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    exists kd, p, n. split; [reflexivity|].
    pose proof (hs_rel_nth_error _ _ _ _ _ _ HS E) as HR. rewrite nthN_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
    destruct HR as (E1 & E2 & E3 & E4).
    assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
    pose proof (LR_KINDS m d ps LA LBL _ LR IN) as (KD & KI & K0 & _).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
    subst kd n. repeat (split; [first [assumption| reflexivity]|]). exact KR.
  Qed.

  (** P_arm_lib.v l.160: the destructor's PRE from the opened relation, through a silent fragment that cleared V's slot [i] *)
  Lemma minvK_reframeL : forall F (d : DS) i st m m' W (c c' : vmc) LA LBL errv,
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    rauxv_ok m (ac_ab F) ->
    PCONSTS_any F m' ->
    pactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) (hclr i d) c' -> mv_arena c' = mv_arena c ->
    pws c' = set_nthN i (pws c) 0 -> (N.to_nat i < length (mv_h c))%nat ->
    MemInvPKc librep hp F i (nthN i (pws c) 0) d st m' c' LA LBL.
  Proof.
    intros F d i st m m' W c c' LA LBL errv V REL WF CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX BAND AOK PEND CEND ABO MU WM WB MI' ST' V' REL' EAR PWSC IL.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_LOCALS_OFF in *.
    assert (PWR : set_nthN i (pws c') (nthN i (pws c) 0) = pws c).
    { rewrite PWSC, !set_nthN_set_nth, nthN_nth.
      assert (SR : forall {A} (l : list A) k v dd, (k < length l)%nat -> set_nth k (set_nth k l v) (nth k l dd) = l).
      { intros A l. induction l as [|x l IH]; intros [|k] v dd H; cbn in *; try lia; [reflexivity|]. rewrite IH by lia. reflexivity. }
      apply SR. unfold pws. rewrite length_map. exact IL. }
    exists errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF|]. split; [exact BAND|].
    split. { rewrite EAR. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| reflexivity].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { rewrite PWR. apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split; [eapply allocinj_cells_frame; [exact ALLOCINJ| exact MU| exact WM| exact WB| lia]|].
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.
End FrCore.
