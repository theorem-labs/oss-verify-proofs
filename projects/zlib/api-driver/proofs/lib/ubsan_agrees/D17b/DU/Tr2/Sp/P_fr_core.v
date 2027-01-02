(*                        for        (           ,    ; claim                 ;       's message          of       ):
   D17b/DU/Tr2/Sp/P_fr_core.v =         's D17b/DP/Tr2/Sp/P_fr_core.v (md5                                 ) carried to the r2
   UBSAN vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP, PSpInv}, D17b/DU/Sp/USpPres and the UBSan image modules (AddrU, DUImg,
   DU RMalloc_ifaceP / RMallocRep / RMallocTree / RMalloc_iface / StdioFiles / RDriver_iface). Same lemma names, Section
   variables and argument order (11-15 sources: see the DP file's header: P_fr_mut.v, P_fr_mut2.v, P_arm_lib.v, PA_hput.v).
   Statement changes from the DP r2 text (the r2 UBSan frame: 1312, V @504, locals @1152, saves @1208; NO hn / op spill word
   and NO prime cell: P_HN_OFF and P_PRIME_OFF do not exist on DU):
     - noteW: a Notation for the published DU site's anote_siteL_r2.noteW_r2 (                                  l.61; the DP
       text's list, V's offset spelt 504 = P_V_OFF; SPF + 648 .. 672 on DU) (rev. 2,       's     request; rev. 1 bab505f6 had
       its own Definition of the same list).
     - aminv_machine: AddrU.img_hi (DP: AddrP.img_hi); P_TR_FRAME is the DU 1312.
     - pscratch_frame: the window side condition lists the DU frame's NON-scratch windows: band C [SPF + P_BANDC_OFF, SPF + 64),
       band A [SPF + P_BAND_OFF, SPF + 144), band B [SPF + P_BANDB_OFF, SPF + P_S_OFF), V [SPF + P_V_OFF, SPF + P_LOCALS_OFF),
       below SPF, at/above SPF + P_SAVES_OFF (DP: band A [SPF + P_BAND_OFF, SPF + P_HN_OFF) and V .. locals, below, above).
       The proof transports the FIVE DU pscratch bands (scratch 48 @SPF, 32 @SPF+64, 8 @SPF+144, line 240 @P_S_OFF, locals 56
       @P_LOCALS_OFF; DP: four).
     - pscratch_presP_none: same statement; the proof walks the five DU bands.
     - presP_arm_of_note / presP_of_munch_in: same statements; DU winArmP has four pieces ([SPF, +48), [+64, +96), [+144, +152),
       [P_S_OFF, P_SAVES_OFF)).
     - AINV: the body of D17b/DU/Tr2/ArmStmtP.MemInvPc (text-identical to the DP body).
     - ainv_reframeL / minvK_reframeL: same text (wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF), DU 1152).
   Proof changes: pactx_ok is read through pactx_parts (a projection, so the conjunct RULING R6 appends does not matter).
   Not in the piece (as DP): hs_rel_clearL, acct_postL.
   The frame-library lemmas the piece uses (wbelow, wbelow_disjoint / _outside, VAT_lengths, in_lib_arena, scratch_ok_frame,
   arena_head_range, hs_rel_wf, vm_rel_wf, to_bytes_length, arena_chain_frame, arena_chain_blocks_of,                ,
   stdout_file_frame, stdout_ptr_cells_frame, prelro_cells0_frame, bytes_at_block_frame) come from the built DU twin
   D17b/DU/Tr2/Sp/P_fr_lib.v (           ,         ; rev. 3,       's request 40b8164: rev. 1-2 had local     copies, so
   wbelow was a second constant). Imports: built       modules only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require anote_siteL_r2.   (* noteW_r2: the DU note footprint (      ,    ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib.   (* LAST: the built DU twin (                    ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_fr_core () := KReplay.lz_vm "#$MQI;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DU3Tr28ArmStmtP5actxP00I9!swU7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj!v7Y4!v4$P!v4%!s,%00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option!x}a7VmCells3vmc00!t:<4list!yC`<!s,%Blocks5blockC!{~k8pactx_okC!v$gVATC:!th]5DUImg5psegsC56Stdlib6ZArith6BinInt1Z3addC!~un_sp!sudPSpFrame7P_V_OFF!vk_5VmRep6vm_rel!u_l6ac_pay!svpcfgI!u_d5vm_wf!|-Y!sp1;arena_chain!{4g8mv_!sy$C!#9&d7d!sq&!|+^=R!~f%_iface5RHEAPC!#3|:3app!|4plb!}H<2le!#54j8blk_addr!zgpbufC!#:}\relim7zlengthI!#:Y<Z!{'a!y@&5d_cfg!sof6d_prog!w`psizeC<!w`a2Sp9P_fr_core;!#9u$parts!#<015Logic3and!#<K3!sA%2eq00!zS<6modulo!#?Q=Z!#?+>1Z01!vYW3Lib8RunConst4ATOP!}<qo!sul;ARM_STACK_P!#;Gk:P_TR_FRAME!unpa!#4+<3pow!#D<F1C4!sh&5Lists4List2In!#D1f6vmc!#:d$!#5z<t!#:2f7mv!~4\!sr3;!sr&_len!{Qd7ATOP_lo!#;#^>!#;#/PGRHEAP_block_range_proof!x679in_or_appK!#317or01!#<jl<r!tc-I!t?;0!#6$e8P_fr_lib@!#@k$head!tE%!u^<2!y2g5mv_pc!#9|e4d!snb!t`'9mv_op_off!tdf8d!srf!th'<mv_frame_end!vQife!tgg6mv!#?2b!sq':!sq%!#31Z!su7repeats!vOf9d!ssg!#Im-ters!wI`!#KX$2zb!uUf7d!t^e!#8B-step_max!tif:d!sth!~B/budget!~Bi!sre!y'/steps!x>i!sqd!#>N-n!#Z\a!#JN+n!#[Ni;!td$liberr!y|i!stg!y|/n_skip!y|i!sre!th'=mv_saw!vXm<d!svj!#7_-last_r!#>[f9d!ssg!}Z/n_chk!}Zi!sqd!z-1fail!z-k!src!th/failed!thi!sre!{p/!#H?$ba!#;@`!{p,!svi!tp'<mv_out_byte!#8df;d!sui!tn'>!tn&writt!#C<`!tp&=d!swk!z>/diges!#>-i!sre!th'6mv_rn!#_mf5d!soc!#>&-liv!{tg6d!spd!#ne%hs_re!#5/f3d_h!vDg4mv!soi7mv_bi!#Kgg6d!spd!#;'/!tej7d!sq&!#WNm9!#tf$_w!#SaW6Common7RunDraw:atop!#X=$!#_?24Znat5Nat2Z9is_nonneg!#ot;6!#l'$!#gS<of_nat!sF<>pow_po!t6'!#[974True!#a8=:pow!tv+!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!s{;7div_modC!#jZ7no!uI=3mul!sC=div!sC<=mod!v'$bound!sMAneg!sM25!ue$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!wE=!#kz[9LiaTuning9zify_don!#_I9eq01!$'s;:comparison!xy>7!sL%!t/3!$+b22I!y>5:ZM!s1';!s|%!u[$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N!sRO3!u5K5!sOK7!sOK4!sO67EnvRing3Pol01!#t%?3!y0B!u|76VarMap1t!un8!sD,2!sD@1I!sD?!y|75Tauto8GFormula08I!vBC7!sQ'0C!su;5eKind!$5j<uni!t\?4kind!vD8!t|37!sJF4K!uHL1!xf>5PExpr!sI8!st13Op2!y7/!us8!sF=!$:;&2!tZE!sIF3!sIE5!uHI3!w1F5!sJF6!t=I5!u/E7!z><8B!t<&!sH6!#3u,CZ!sT$Checker_sou!zs?bool!$@K-!sF81!t@A=!t@0!sR6!}c&4f!|N5!#:_$5False!~%H3!#?=75proj!#;I<3nat!$/0`!#\[-scratc!#IGg6h!#Sc$!#Flm;VAT_!#E2$s!#>l73and!#?{X!#Io3wf!$9Dd!#M;'zu64!xK88eq_ind_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the six parts of [pactx_ok] the piece reads (by projection, so an appended conjunct (RULING R6) does not matter) *)
Lemma pactx_parts {rc : runConstT} : forall F, pactx_ok F ->
  ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_P <= ac_sp F /\ ac_sp F + P_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
  /\ In (ac_buf F) (ac_lb F).
Proof. intros F H. unfold pactx_ok in H. tauto. Qed.

(* ===================================================================== *)
(** ** The piece (DP r2 D17b/DP/Tr2/Sp/P_fr_core.v over the DU vocabulary) *)
(* ===================================================================== *)
(** P_fr_mut.v l.42-45 (for       's accounting tail): two pure facts, text identical *)
Lemma fnv_fold2_acct : forall d op rc, fnv_fold d [op; rc] = acct_digest d op rc.
Proof. intros. unfold fnv_fold, acct_digest. cbn [fold_left]. rewrite !fnv_step_spec. reflexivity. Qed.
Lemma norm_rc_small : forall r, 0 <= r <= 2 -> norm_rc r = r.
Proof. intros r Hr. unfold norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP. destruct (Z.eqb_spec r 0); destruct (Z.eqb_spec r 1); cbn; lia. Qed.

Section FrCore.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the law texts (fields of D17b/DU/Tr2/ArmStmtP.arm_machP: lr_frame l.354, lr_vm l.363, lr_kinds l.397), as 11-15 P_arm_lib's
      Section hypotheses, same names and order *)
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
  (** P_fr_mut.v l.74: the note's footprint is the published DU site's [noteW_r2] (                                  l.61:
      the same list, V's offset spelt 504 = P_V_OFF), so the note site's [munch (noteW_r2 F)] is this lemma's premise as is
      (      's     request         ,        agreed) *)
  Notation noteW := anote_siteL_r2.noteW_r2 (only parsing).

  (** P_fr_mut.v l.84: the arm's window takes the note's V writes; the rest of the footprint is not the caller's *)
  Lemma presP_arm_of_note : forall F st L m m',
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch (noteW F) m m' -> wmono psegs m m' -> presP F (winArmP F) m m'.
  Proof.
    intros F st L m m' HP AOK MU WM a Ha HC. destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold ARM_STACK_P in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold anote_siteL_r2.noteW_r2, pclient, PRELRO_LO, winArmP, plib_w, GLOBALS_TOP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF, P_V_OFF in *. cbn.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - repeat split; lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
      repeat split; lia.
    - repeat split; try lia.
  Qed.

  (** P_fr_mut.v l.197 (AddrU) *)
  Lemma aminv_machine : forall F (d : DS) st m c LA LBL,
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c
    /\ ATOP + 65536 <= ac_sp F /\ AddrU.img_hi + 65536 <= ac_sp F /\ ac_sp F + P_TR_FRAME <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP <= ac_lo F /\ ac_lo F + 65536 <= ac_sp F
    /\ 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP
    /\ mv_prog c + mv_prog_len c <= ATOP /\ 0 <= mv_arena c < 2^64.
  Proof.
    ltac2:(KReplay.run1z (kr_t_P_fr_core ()) [] "#+5ap%1p%2p%3p%4p%5p%6p%7p'2g0000g001Ag002MS10g003VS11g004WS12O3g005Zg006cS13g007FS14g007dS15Q!s%1g008IS16O1O1S17O1S18O1S19!s7%:O1S1;O1g008nQ13Q14Q18!sB%<O1pB1!t]%9Pg00:ZS1=g00;:S1>O1Q1=Q1>!sb$<Hp,2rcf6O2g00=Zg00>bS1?f4g00?jS1@g00@GS1Af7!sW$AVS1BO2f3O4g00BgS1CQ11Q12p,2hpg00D0S1Df8!sS$E@S1Ef8O1f7f4O7g00FP!sT%f8!v+$GZQ1?f7g00HhS1Ff6!s]$J5S1GQ10!sQ&9O4f5O5g00K@!t|%9g00LPS1HQ1>g00LmS1If;O1Q!s8$f6f5O3O3f8!tr$N<S1Jg00NXS1Kg00OiS1Lf<O1O1Q1E!s/$2Q1JQ1@Q1Ef=!tP$Q9S1Mg00RAS1Ng00R_S1O!t`,<O4O2O2Q1Df=!se/Df!v|$MQ!s[$ShS1P!s[,=!s['@Q1KQ1Lf>O1!t;$U2S1Q!s7+O2!wQ$VC!ua%?!vH&W\S1Rg00X7S1S!t-%XQS1TQ1Af?!sm$Y1S1UQ19O1S1V!sj$YOS1WO3Q1RQ!ux$YmS1X!s}$!sW$[3S1Yf?!u7%R!u:'Y!su&\BS1ZO2!t-&!sI0!t@']WS1[!t8$^kS1\!sN1\!sK&`:S1]Q1U!{<$!{4&^Q1Ug00`WS1_Q!s%,!sG,`O1S1a!s2%bO1S1cO2S1d!t:$a<S1eQ1>Q1Lf?O1Q1I!tG$3O2!s$'!tQ$SQ1NQ!v>%@O1Q1VO2Q!v+,Q!v#+Q1Yf@!uz4!sY$!uu&!sD3!sw&[O2Q1\!sD1!s5$Q1dO2Q!tr+!s8$I!sN$3!tp-g00aSS1ff=O1!t'-!te,UQ!~r4!s%1:!yE$!s$4S1gO2S1hQ1AfA!u12!szD!s%5!wa%!w^&i!tA9!s$/S1jQ!tP%k!tP7!s8$!v[&d!wq5A!wqC!sv3!s8$!t?$!t</g00b`S1lQ1W!|{&A!tj%m!sc0mQ!}/%!sC$O2!t8,!sL-g00c<S1n!~x&dHS1o!~T'!sU5WQ1F!sD'l!s2&Q1]Q!{Y$!wy$S1pO2S1q!zm,!s$1f0!v/0B!v/CC!v/4C!zz-!sD3!s8$!zz+!sD0!s5$!zz2!s8$I!sN$!zz/!tS4D!tS4D!tS-!sD3!s8$!tS+!sD0!s5$!tS2!s8$I!sN$3!tQ-f!xh%!s^%!{T$E!sp/k!s84@!s8&!z<=E!w3C!sv3!s8$!z<+!sD,!z7-E!z7%r!s^0r!z7&E!z7>Q1n!uX%o!{='!z,:A!z,-!sW$!yr@!uH2F!uH4G!x$-G!v^4G!x$-!sD0!s5$!x$2!s8$I!sN$3!yS1!t8$H!t8-H!t84H!t8-!sD0!s5$!t82!s8$I!sN$3!y8-E!y82I!y84I!tF4I!y8?I!y8C!sv3!s8$!y8+I!y87I!y8%s!s^0s!y8&I!y8B!uX$o!z9'!y8:E!y8-E!y8G!u/$J!we-J!vE4K!we-K!we1K!we4!s8$I!sN$3!xu2AfL!sp-L!sp1L!sp4!s8$I!sN$3!sP&f!w%%!xU-M!xU4M!u64M!xU?M!xUC!sv3!s8$!xU+M!xU7M!xU%t!s^0t!xU&M!xUB!uX$o!yV'!xU:I!xU-I!xUJAfN!wE-N!wE1O!wE4!s8$IfO!wE-!sP$P!sP4!s8$IfPO1!v`&f!vA%!wm-Q!wm4Q!wm4Q!wm?Q!wmC!sv3!s8$!wm+Q!wm7Q!wm%u!s^0u!wm&Q!wmB!uX$o!xn'!wm:M!wm-M!wmG\fR!v}4S!v}%SO1O3g00e!ul,J!#CmW!s%8_!s%:!sA>!s%/!#D\;S1v!sA;!s$MS1w!w%/S1xg00fa!s7$fS!#Oq$Q1IfUO!#O~&PfOO3S1yO3fRQ1LfUO1fIg00hDS1z!sT/y!sD&g00hbS1{!w=,!sE$!sL$O3!s<2yO3f1O3O5O7g00i<!tW$!yk&U!u#%|!y]&!s5&}!zs&!z<-V!s@%~!{R3~!{N5W!ss&!sY%20!zI0~Q20O2S21!vA/g00jSS22Q1JQ2!{m'JQ1jQ1~!z3,!}c&S!}c2W!}c4W!}c4WO!#K~7_!s/'`O1S23!x7424O!~>9W!~>C!tQ3!s8$!~>+W!~>7W!tA%5!s^/25!vj&!sC$O!~>=!v3$o!}+$!~>=S!~>-S!~>D!ti-X!tL'!u|/!s@$Y!u'%6!xt=!sH&7!uM06Q27O2S28!tz0!xo&8!xo/26!xo2!tN1Z!t+%9!tN=!sH&:!tN09Q2:O2S2;!tN7;!tN09!tL0f!x6%!z=-[!z=4[!z=4[O1Q!yb<[!ybC!sv3!s8$!yb+[!yb7[!uk%<!uk0<!v0&[!ybB!uX$o!zc'!yb:W!yb-W!ybD!w{1\O1!uj7!wx']!u3%=!te0K!s@->Q2=O2S2?!x+7?!x+0>!x+0!t3-^!sq%@!t35!s@&AQ2@O2S2B!t37B!t30A!y70[!y72_!y74_!y74_!y7?_!y7C!sv3!s8$!y7+_!y77_!u[%C!s^/2C!v:&_!y7B!uX$o!z8'!y7:[!y7-[O!#?3E!w`'`!#3s,!w]-!#_[$2D!sL&!s5$O2S2E!wf7E!wf0D!xq1!sx'b!sx%F!sx&b!sx'G!sx7G!sx0F!x^-_!x^2c!x^4!v`3!s8$!x^=c!x^C!sv3!s8$!x^+c!x^7c!ub%H!s^/2H!up&c!x^B!uX$o!y_'!x^:_!x^-_O!#IZH!ti$d!~l%Q!s2+!t3222!sU0e!u@%I!sX&e!sX'!wd-IO!#hy$jm!sl$fd!#BR+fO!#BR&af`O3O3fcQ1FfbO1Q!#lH-eO4faf[fZ!s]$eQ1>f0fbO3Q!#Bm'h!so+cfbO3S2Jf1g00lJ!sU&1!sK&!#Bl&f1Q2J!sg'fcfbf1Q!#CF&f1fc!sN,fbO3f0O3O5O3O5i202HbpB0120i211!s1%1O:!wC0b!wC-b!wC+f^Q!#ok/Q1DfgO1Q1EfgO1fffcO7!z;-nfdO1Q1D!u,'!s?+o!s?%M!s3$!#mO,gO4O2!sP-g00ldS2KfdO1g00mnS2L!sT1!sR0o6S2M!sR%10DS2N!sR=11PS2O!sR&2aS2P!sR>3iS2Q!u%%E!uB2g0154S2R!uG/O!uG?16CS2S!tG&7RS2T!tG>8_S2U!sR&9lS2Vg01;1S2W!sZ1!t_2<<S2X!s\&=LS2Y!t0>>ZS2Z!sR&?hS2[!sR>A4S2\!sR&BAS2]!sR>CLS2^!sR&DXS2_!sR>EbS2`!sR&G2S2a!sR>H@S2b!sR&INS2c!sR>JZS2d!w_$!vW$KlS2e!vW@M<S2f!t'&NKS2g!t'>OXS2h!sR&PeS2i!sR>R0S2j!sR&S>S2k!sR>TJS2l!u',UXS2m!u'@VdS2n!t'&X6S2o!t'>YFS2p!sR&ZWS2q!sR>[fS2r!sR&]9S2s!sR>^JS2t!sR&_XS2u!sR>`dS2v!sR&aoS2w!sR>c8S2x!sR&dDS2y!sR5g01eNS2z!#}-+1fWS2{!sP0g01g^S2|fdO1O4!t0/hgS2}!t0&j3S2~!t04!sO&k=S30!sO&lJS31!sO2!#:::!s$A!tY$ffe!#>01i!#>03i!#>03i!#>0>i!#>0B!sv3!s8$!#>0'i!#>06iO1O1S3!#A-/32!#;|%i!#>0A!uX$ofe!#>0?e!#9k,eO!#IyHn!#<p$Dfj!#9Z3g!#9Z7j!#791Q2K!sP$!#9P-j!zG0Q2M!sH%N!sH=O!sH%P!sH=Q!#;p&k!tw12R!tw/O!tw?S!t3%T!t3=U!sH%VQ!#8q-j!#3;1Q2X!sM%Y!so=Z!sH%[!sH=\!sH%]!sH=^!sH%_!sH=`!sH%a!sH=b!sH%c!sH=d!ui+e!ui?f!sM%g!so=h!sH%i!sH=j!sH%k!sH=l!t[+m!t[?n!sM%o!so=p!sH%q!sH=r!sH%s!sH=t!sH%u!sH=v!sH%w!sH=x!sH%y!sH6!#6r+Q!#6m-jO4Q2|fg!#6h/Q2}!so%~!so4!sE$30!sE$!#6T-!sE$!~^;!s$A!tE,1o!#G~$!~d4k!~d6hO!~d1k!v&2M!sH%N!sH=O!sH%P!sH=Q!t^%Efl!~d4h!~d8!tw5S!t3%T!t3=U!sH%!~d1k!~d6!sM$Y!so=Z!sH%[!sH=\!sH%]!sH=^!sH%_!sH=`!sH%a!sH=b!sH%c!sH=d!ui+e!ui?f!sM%g!so=h!sH%i!sH=j!sH%k!sH=l!t[+m!t[?n!sM%o!so=p!sH%q!sH=r!sH%s!sH=t!sH%u!sH=v!sH%w!sH=x!sH%y!sH6!~d:k!~d%h!~d4!so$~!so4!sE$30!sE$!~d/!sE$!~PE!s$5!tC$f!#@d$!#B8,m!#B83m!#B83mO!#B8=m!#B8B!sv3!s8$!#B8'm!#B86m!#B8$3!#B8/3!#B8%m!#B8A!uX$o!#C9&!#B89i!#B8,i!#B8Iofj!#697m!#695kO!#690n!yW2M!sH%N!sH=O!sH%P!sH=Q!sH$1Efo!#693k!#697n!#695!t3$T!t3=U!sH%!#690n!#695!sM$Y!so=Z!sH%[!sH=\!sH%]!sH=^!sH%_!sH=`!sH%a!sH=b!sH%c!sH=d!ui+e!ui?f!sM%g!so=h!sH%i!sH=j!sH%k!sH=l!t[+m!t[?n!sM%o!so=p!sH%q!sH=r!sH%s!sH=t!sH%u!sH=v!sH%w!sH=x!sH%y!sH6!#699n!#69$k!#693!so$~!so4!sE$30!sE$!#69-!sE$!~E;!s$?g01mU!#`n'p!}'%pO1foflfgffg01nkS34!#5K'RQ1x!#5^1!$&v~!s%&!$&7f35O2S36O2S37g0209S38g020^S39Q!#3U1pO4O2S3:O1S3;!#6Y$g021>S3<Q3:O1O2S3=Q38Q!sa&!#4y,qO4S3>O2S3?O1S3@!#7?%3<Q!s7%AO2S3Bg021^S3CQ1^Q1cO2S3D!#8u&^O2S3E!#7v&c!#7r%WQ1dO2!$Wg$S3F!s/'G!sN'!s\$Hg022FS3Ig022bS3J!t,%f1O3pB0000i222HapB0122S3KQ3HQ3I!si'dO2S3L!t$%pB1!sI$MQ!tr&pO2S3NQ!tg,p!tg,q!tg,O!s/'P!t&&!tR&p!tR,!tL'Q!tL1qO2S3R!tL1Sg023FS3!#xJ&w!x7%UQ1VO2S3V!vz'UO2!sm'!s?$W!s4'!s_'y!s_%X!sF$!t|'!ty'YQ3TQ1Afx!#>,%S3Z!sf'!s;$O2Q!sx0Afz!sP+[!ss3\g0247S3]Q1Afy!sN+^g024X!}w&1VQ1WO3S3_O1S3`!s<'!s~&@g0251S3aQ1Vg025NS3b!tC/O2Q3[O2O3!tA'cg025kS3d!ti1e!we'!s4$f!}q$!u:-{!sO+g!x8%3g!v<0S3hg026RS3i!sU1j!s~$!u9$2S3k!s~$!s7%!s~$|!sO+l!w\%3l!sQ$!s~,mg0279S3n!sU1oQ3_!#58&!ug$}O!#B],!sc'pg027_S3q!sH/S3r!sc,!tU%~!sA+s!s5&!sj,tg028ES3ug028aS3v!sW1weS3xQ3wQ3]!yU%p+01@O!$#]&S3yQ!w{,!sF'!$SP$3zQ1@Q!x%$Q3bQ3z!wx'1T!s3,!tW,{Q3d!s>'S3|Q!wl3!t''B!t'%}!sO&~!ww&~!ww140Q3iQ!sL'41Q!wc3!su'C!su$42!sO&3!wn%43!wn144Q3nQ!sL+5!we1!sr'D!sr%6!wp447Q3qQ!s?&S48!wg1!se'!$On$4!$0Q$S4:Q49!sh,;Q3uQ3vQ!sE+<eS4=Q4<f4g029mS4>g02:GS4?g02:mS4@!{W'O2Q3feS4AO1S4B!vt9F!tJ%C!t'&D!vt%4D!sg&S4Ef;Q!sh%F!|L2p+01G!x~'4G!s`&G!s`+Hf2Q3IQ3HfBf0f1O2i231!#6v$3S4IQ3HQ3RpB1!s5$JfCQ4>Q4?Q!u6&^!u6%EeS4KO1S4LQ3Of5!sw&G!sw%!sr'M!sr$L!sr'NfHQ!s[%OQ3F!w4$!s%Eg02;NS4Pg02;nS4Qg02<ZS4Rg02=FS4S!sI%=oS4T!s1%>XS4UQ!s%Ig02?7S4!$<~$4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`!sZ%aO1S4bO2S4cQ!t[$Q!tV$Q4`O2S4d!s:1^O2S4e!s:1XO2S4f!s4'!wy$gO3!s$%g02?VS4hO2S4iQ4PQ!uu$@BS4j!sk1!uE%!$'}$4kO2!sD1]O2S4l!s4'\O2S4mO3O3S4nQ4RQ!vb'@n!s-%AW!w@$VO2Q4gO3S4o!sI+B@S4p!s1&i!s-%CJ!$bI$2S4q!t]-kO1S4rO2O3S4s!t]'!vA+p!s+$qQ4eO3S4t!s='f!u-1WO2S4u!s{-V!t6%vO3S4wO3S4x!vH'Q4h!zV$!vB$!uK+!sa'aO2S4y!s:1_O2S4z!s:'u!s/'v!uj&{O3S4|!t%+!t#'ig02ChS4}Q4QO1!tL+1=!s6$g02DHS4~!sp$!s+3g02DfS50Q1Nf<O2f8g02EDS51Q1NO1O4f4Q!sC%;O2O4f2!sb&!s:%:O2f6Q!sR+O4f1!t05!sR&=O2f9!sR,f5!s2-3!sJ&7O2S52O4O4S53g02EbS54!sK$g02F@S55g02FdS56!s;'GOS57g02GnS58Q58g02HNS59Q55Q!sL&Q57Q!sB$Q59g02Hn!s?:IRS5:!sB:J6S5;!vL%JaS5<Q!zI&S5=g02KDS5>Q!s<&WO2S5?O4g02KkS5@O7O6S5Ag02LKS5BQ58O1Q!t79Q!t2'LmS5C!st$!$o0%2S5DQ5>g02MPS5E!sL%N3S5F!w#$=Q!sU&_!$wa$2O3Q!sg,!#JF$!$k?$5G!st%HO3O4Q!tl$8S5IQ!tg+!vU8!s=<AQ!uHG!tZ&23O2S5JQ5>Q!u9$Q!u439!}O$5K!s6'iO2S5L!tx0M!txD!tV@?g02NVS5!ta'1`O2S5O!t/&S5P!t,bQ!t$,!{2$Q!t$+R!t$Bg02O=S5S!tDV!z6%wO2S5T!tO-8O2S5U!tO&!siBU!s^$!so$35O2!u++VO7S5W!u1Fa!u-V!xr%D!t~&5G!xl%X!tY,1gO2S5Y!u9I!sX%jO2S5Z!si$D!yM'7S5[!xFa!tb%!vj'S5\!suaH!{i$?!su+]!{;ePES5^!uj,S5_!sza!wb%!#3['7!#3<$`Q5YO3!v'$J!t8+a!t8a!z9%`!su+b!suaL!vz2c!u~m6O2S5dQ5O!uy&X!zW+!w0n!#8<%eQ5QO3S5f!t8$d!t8hD!sr$e!v9+g!su,!#3}V?!ti0S5h!sVBdQ5^g02PlS5iQ!}h,^O2S5jQ1;!#86'S5kO7S5lO8!s$?g02QO!t>,9O2S5mg02R1f0f2Q4>g02RcS5ng02SCS5oO2Q1SQ!s6%cf0f2O2Q5oO3dg02TO!tZ$Wf1O3O4S5pi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!#K7$8i294__x3!s4$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?i2@5__x1!#[n$@i2A!s5$!t\%Ai2B!s5$!t]%Bi2C!s5$!t^%!z6%!s%F3_g02Tn!#Pv%5q!#QO$f2!#Tk'f=O2S5rf;!#T\,5sQ!sP+;Q1@Q5rf8!sF/t!#P0$f!|i$uQ5u!#PC&wf;O2Q1Jf;!#:/$2S5v!$Jx'f6f:O!$Ja-f6!sI%w!sF&7f;O2!t_%x!tM&A!#\-$5y!#[%$f!yF$z!sV&A!sr$fBO2S5{Q1JfA!s2%|Q5y!sI&<f@O2Q1@f=fAO2S5}!tJ&@f?f@O2S5~f=!u$%!s6$!#R['f?O2Q1lf?!#s[%S60!#^<-!s+t127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$Cf0!#W]/OO1O1S6!#Tp%62!#\a$!s@&!s;&3Q1TQ!sI+4!sF/Y!s0+!#i}+T!sg4!$dn%!t>-6Q3<!#gZ4p+01NO4O2O1S67!sI-O!sI98Q1E!t8'61Q1D!s3&f>fDfKfLfMfXfYfafefsfwf{p+01@p+0!tn%BOLi2D7__arith!~Q$Di2E7__sat53!s7$Ei2F!s7&2!s7$Fi2G2z!sT%Gi2H!sC&1!s7$Hi2I!s7&0!s7$I!sN'J2H!s8%Ji2K2H6!s2$K!#YC,D!#Z#&!#gs$!s5'!yv&ei2L3H1!si%Li2M2H9!s2$Mi2N2H8!s2$Ni2O2H7!s2$O!t/%i2P2H5!s2$Pi2Q2H4!s2$Qi2R2H!uX%Ri2S2H!uS%Si2T2H!uB%T!t}'U1H!s1$Ui2V!uS%4!t>%Vi2W!s7&!t[%W!s+$!uj%!sZ%F!s+$Ei2X5cstr!u6%Xi2Y4cstr!s4$Yi2Z5ATOPR!s5$Z!v2/fp!v/,!#qJ$!v+%Q!#q>+37Q3;Q3=Q3@Q3BQ3DQ3GQ3KQ3MQ3NQ3PQ3QQ3SQ3VQ3YQ3ZQ3\Q3^Q3cQ3eQ3hQ3jQ3mQ3oQ3pQ3rQ3tQ!#cx%yQ3{Q3|Q40Q41Q44Q45Q47Q48Q4;Q4=Q4<Q4BQ4EQ4FQ!#]|&4IQ4JQ!#]<,4MQ4NQ!#\pN!#VS3!#Wm'!#VQ'!#[-'e!#Wq3uQ!#Zn$S69!#WS/S6:!t#'jQ!#Z#,Q!#Ye&Q!#Y-+tQ4w!#X6@zQ4{!#WQ06:Q!#WL9Q53Q!#UC%!#@m;!#Q^D!#P-D!#OIge!#BoJ!#MRBQ!#KaE!#K4D!#J_D!#J,D!#I=D!#HhD!#H;gQ!#H04S6;!t$gdQ5e!t$&Q!#Gxm!#Hl4!#F9AQ5mQ5!#Dw$!#6d$!#6v$!#C~$!#Cv$!#Cn$!#Cf$:!#DL$!#DD$!#D<$!#D4$!#D+$!#C{$!#Cr$!#Ci$!#C`P5sQ5tQ5u!#@>%5O2S6<Q5vQ5wQ5xQ5yQ5zQ5{Q!#AD'5~Q!#A5,=f?O2!#A%$Jf?f>O2Q!#@q~!#@qs62Q63Q!#@:C65Q66Q67!#>y+Q68Q61!#?>+!#?1K!x[$D!#;6$!#;B,G!#;T,I!s8-J!s+$!#>@-E!#>@0E!#>@1!sV$!t4%M!s+$N!s+$!#>#%!s+$P!s+$Q!s+$!#<<$S!s+$T!t@-U!s+$V!s+$!#=F;!s+$X!s+$Y!s+$!#=+-E!#=+,E!#=+~!#=+~!#=+%p-0!|S?!#;z+!#;@'!s/%!#lE$ZO2S6=!s4'YO2S6>!#<#$!#<N4!#nD'dO3!su4l!sL4!sy%[O2S6?O3S6@!sH&6>Q!#nG+!#=;>e!t&4m!si'?!s8'fQ!#n4$!sp-!#=^-S6A!#=]'!#ln52!#m['8O2S6BO4f2!s7&6O2S6C!#mO?9O2S6D!#mR>!#n>+S6E!#?'e!#f&B!#X~9g02UKS6F!sB7f;O6S6GQ5VO7S6H!#>T~!#>To!#<DEOQ5d!#^Po!#^2$O!srK!#]],kO8S6I!#<_~!#Ye$[4__p!#YU$[!~wB!#Xx6!{8$J!#XX/6K!#<m%4O2Q1Rf;Q1Jf8!#XJ&6L!#XJ+4f8!#XJ04!sI%M!sF&5f9O2f:O2S6N!tI&<!#XJ$6O!#XJ%7O2S6P!sV&;f7!#X#$8f<O2S6Q!#=p':f;O2S6Rf<!#=s$!s6$Q1lf:!$9v-6S!#=_~!#=_7[f0Q1xQ62Q64!#=9-6!#=30!#UH/67f>!#=2-!#=+2!#<~$!#=+Ul!#WF;E!#V{$!vK$!#='~!#='Gl!$Py5oO!z+$q!#=$~!#=$~!#=$?!#:1,!#8cg!#PFC!#7|~!#7|p!#Mdhe!#8F+!#Md3!#7'~!#7'$!#6{G6KQ6<Q6LQ6MQ6NQ6OQ!#5M$6RQ!#5>/8O2f;O2Q!#4z~!#4zS!#K2/!#4z08f>fK!#4z~!#dw3!#4z~!#4z\O!#4z~!#4z~!#4z2Q1N!#Gv&!#^N+0Q1Nf1O2S6T!#4nCl!~0,l!|yC!vY$!#n]&0O2S6UQ1lf0!$Ow$6VO!#n|,!tM$WQ1lf!xj%S6X!$N=,127f0Q1Fp+01KO1fWO!#gD$!#R;^!ss$B!$e#+!s5&!#R;~!#R;WFfl!$ft,l!tp,g02UoQ1Sg02VJS6Y!|_$<g02Vi!sY&4U!s%~!s%TrO1!s$~1S6ZO3S6[Q1SQ!v'-X8Q2|!v-$!v0~!v0Z!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%}6Z!~eC!s$~!s$~!s$~!s$~!s$~!s$~!s$b3g02YCfm!%#L%pO1Q1BO2flfhO4O3Q6[eO=Q1fflO1g02Z[S6\Q1f!$~}$!#=l$hQ1AfqO!$}t,k!s84@!s8&!%$Q<qO!$dr,!s]'!%$Q-!sv3!s8$!%$Q'!sD,!%$Q,qO1O1S6]!s^/6]!%$Q%!sC$O!%$Q<!uX$o!%%R&!%$Q9m!#@[,mO!%$Q<f0g02[6fmf0O2g02\C!sd'1g02]LS6^!v%$DfrO1!#E@,!vz$sO1O2S6_!v}0!s;&`!w$0s!w$/S6a!w'3s!w'/S6b!w-7!t#&c!w10s!w1-!sG&d!w43s!w4%eO2S6f!w7-e!w7&s!w75S6g!sO+f0Q1ofo!w5@o!w5-o!w5+S6h!w85i2\1zpB012\Q!v{&MQ1NQ3>O2S6i!w&&!vs%!vd%!vM%!v3%!uu%!uZ%!uC%!tx-Q1DfsO1f0!tx2!tU7!tP'\!x=,r!up%jQ!x=/!s;&k!t3-!s;$!x=/lQ!x=2r!x=1mQ!x=6!t#&n!t#-!s;$!x=+!sG&oQ!x=2r!x=%pO2S6q!sd,6p!x=&r!x=7r!vC0rO1Q3A!sJ3sQ!xA/n!s;%t!xD&n!xD&S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{O2S6|O2S6}O2!#Qq18!#T;4frO4O2S6~O1S7!%jg&3<Q6~!tM$71!${i8s!s\$72O1S73!s\,72!s\%4!#Ry<TQ!$wj%S75!s_'X!$wF2!w-${O!$qf&!$wH176!$x=%!$v$'77!sc'!s;$!su/3l!sd38Q!$x%$!$uf'79!$rl,!$t~%!$ra,!$u9,O2!sv$!#k,'7:Q!$wZ$!$uZ'7;!$ra3!$u;,7<!}\%7<!uN0S7=Q!$wJ$!sP,>!$rZ/3sO!$w0$s!$r@07?Q!$w'$!$uR'7@!$w'1p!$uQ$!{v,!sa'AQ3q!sF2S7B!$w+1p!$uo$!sd&!s5'!sk,C!$r?%!sP1S7DeS7EQ7DQ3]!$t~'7F!w-,42!w&0!$tR%O2Q43!v~/GQ3d!$to'7H!vz3!$tJ&7I!vv&I!vv2JQ3i!sL,K!vr04:!vr%4:!vr2LQ3n!$t`'7M!vn0!$sr%!vg0NQ3q!s?'S7O!$u}8GO1O1S7P!se%7P!se,Q!va&!sB&S7ReS7SQ7RQ!$uM:H!sr%T!sV&U!us&!%&3$O2S7VQ!$uF7!&C'&S7W!sY&!$vi&S7X!#j@Z!#~>'69!#}_1!#}Z=!s+%6C!$ku-!s20!$lG05O2S7Y!sG/S7Z!#}|3!sR%4O2S7[!sR1\!#}m0!#^=C!s=:!$h,JD!$gz,KQ5`!$gY,!#jHC!$XIVT!$8F0!#~q98O6S7]!#|<b?Q5^!$?WM!#lgEJQ5YO3S7^!$dU/!t$ad!$aK/!sra`!$`Q/!xqJ!$=x'!$c#&!$d9'7_!#o+o!#nr9!#~f66O2S7`f4!#6_+!#3&&wf1O2!#}O$l!#~t'JQ1@f7!$il$7a!s:&!#~n&!t&$8!#KZ%!sP$6!$W[$7!#<]0!s+>!#oIH[f0Q36!#:i+!&FY&S7b!$;_%!s8$T!sE4c!#6-+!&F9$7d!sJ/!#BW&fDfMfgfufyf}O=!wC$!#h=U!#FA%!#7C&!#g~~!#g~G6\Q6kQ6}!#D/070Q71Q73Q!#C#=75Q76Q77Q78Q79Q7:Q7;Q7=Q7>Q7?Q7@Q7AQ7BQ7CQ!#=v$7FQ7GQ7HQ7JQ7KQ7LQ7MQ7NQ7OQ7QQ!#:f'!#:1$!#9\c!$:o&!$9M'!$9o+vO3!$PS%!$:d6!$9:36>!$9C,u!$:55!#:dN3!#:d;!#:E/7\!%$,0!#9~~!#4,%!#9~-UO3S7!#7`&O8S7f!#:+}!$pP&Q!#9iG!$8H`!#91%d!#8=j!#91kU!$r\07g!#94OZ!#94+!uQ'!#91~!#9131Q1@Q7`f3!#9#64!#9#/!%?#%7a!s0&f7!#8u,7!#8u+kf6!#8nx!#8\0!#U>'7cQ!#8E-!#8;kk!#8;~!#8;VlQ6|!#8;~!#8;yQ!#85A=!$`@%!#7w3!$Jv/!#7n'!#8['!#7w_7Y!#7w/!$IT-2!s2-!sg'!s8&f5!se'[!sY/!#86F!#7/E!$GAa!$Yt$aO2S7hQ5NQ!${9%jQ14Q1bO1O3S7i!#IJmd!$|=%24O2O3S7jQ5NQ7h!t0J!#5~J!s}&i!#5s3!#5qXQ!#5_?!#Gj$5O2!#5f0lQ1Wf2O2S7kQ1Jf5!#l2%JQ1@f3!uv$f6!#5`'6!#GW-5!#cI+!#5b^f0Q7bQ1\!#5S&!#5I4gfmfqf}O:!u{$!#5GX@!#5G+!u,,!#5O~!#5OJmQ6{!#Fd~!#Fd~!#5I$!$6f1!#Wr-!yn$lf1!#Wr-m!#DdC!#C;9h!#Uo:4O6!#C%~!#Eb-!#AA+n!su+7n!}kR!#@F-RQ6Uf2O2Q7k!#RO+W!%jG&f3!#`7,!|a@[!&bQ$7c!#`-%dQ7cf7fgf}O!${9$!|EVS!tp$T!|H-!#aq'!|H~!|HLnQ6z!#>q~!#>q~!|E5!{~F!#[xE!#ZD+o!z^,o!zZI!zQ'J!%Z=$Q1Jf1f2!$@,0!z0%f0!#F'6fyO!%$g$!#7HX!#u2,!#Ep~!#EpSoQ6y!y}~!y}~!y}Y7!#6#+7_!yPR!#~+%gO2!yX&Q1@f!#z0$!y`=!#]j+!yj'fu!y``@!yY,!#{S&!yh~!yhUqQ6x!yh~!yh~!ye4!$MaE!#kTE!%F3'7p!z:,p!$N6Gl!$N3%!s0&1!$Md37dfg!$M]\lQ1WQ7T!yN~!yNNrQ6w!#S&~!#S&~!#DY=!#DO$0Q1Nf3!%X:$!yh_!#N~'DO3S7qQ5!%Mz-7r!yv,r!#M}N!u:,!#5;%f1!#5%$!#5:&f2!#Mo$!#L`:f0!#;$-Q!#lG0sQ7df[O!tR%!#5JZ7T!s~,H!$194!{#~!{#LsQ6v!#l@~!#l@~!#l@3!{<,!$~?06?!%<T-!#kLLD!#k@/4!$#256B!$}L-!#~}4!%l?03Q7Y!#kk~!#kk&JQ5>Q!#k],!#M}C!#kZ\!#}L'6G!#[,hQQ5LO3S7t!t,1!t$`!#:q$!%:oK!%`=ae!#nk0!#]/M!t<V!#6M$7t!t<37r!#lF-O!$n[~!$n[<!#^+'8Q1@Q6Jf6!#le63!$}c$!#]Y&f6O2!#~X$l!%XF%!s@&:!#F3$!%XD%7!s/%!t,$;!#^B-!#m=$6R!s^+8!$~m&!#^QC!#^cO!s+$!$oZ>!#mY%!#Gr4Q7cQ7sQ7d!#9v,!$|P:P!$nT&D!#_c+Mf[!#n0&p+01BOB!x8$!#Hh[D!#Hh&!tS;G!tS%!#:\~!#:\XtQ6u!#:\~!#:\~!#I0W!#_nR3O6S7u!#44-h!~hH!~8+RQ6Uf1O2Q6W!{{4!#]w%!$o#$!'M4&!s5,fY!#PA_!$p7&D!z'~!z'L!yz~!yz~!yzo7uQ5k!y_/k!y_Rf1Q6VO2Q6X!y_9!xa-!'S|%!y_gl!y\,!$}p~!$}pJ!#wc$!s$1!|s$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$q!s+$!$Te46i!#7@0Q6vO!$X'3eQ1ofnO1f3O6Q1n!s1$7O6i2]2RA!tk$]O4i2^3WFC!s5$^i2_2_H!x4$_i2`2E!$Xo$`f1f0O2n201100001012!s/$0!%pk$Ui2a2E!%>9$a!sR?!%d5$b2H!w&%bi2c2R!%rF$ci2d2R!%r`$d!t>Ee2R!%qb$e!sREf2R!u>%f!sREg2R!u>%g!u>C!wZ$f!']H$!wd%hQ1AfUO!$^T,k!s84@!s8&!'^t<!sC$!$e@>!sv3!s8$!$[v'!sD,!$[s$|!sR0|Q1}O!$e'<!uC$o!'_`&!$`t9!sD&l!s2&!$e';O2ei2h2A!}0%hi2i3IN!%Y}$ii2j4AB4!#37$j!w1+0!w];k3AA!sa%k!sSEl3ALO!s3$l!sSEm2CE!s2$m!sREn3A1!#5@$n!y4B3i2o3IB!za%oi2p3IB!zB%pi2q3IB!y{%qi2r2HP!s2$ri2s2C!}3%si2t2WF!s2$ti2u3REL!s3$ui2v1V!s1$vi2w3AOK!s3$wi2x3LB!sK%xi2y2L!%^5$yi2z1c!s1$zi2{1m!s1${i2|2st!s2$|i2}1d!s1$}i2~1!tD%~o").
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
    apply OUT. unfold pclient, winArmP, PRELRO_LO, GLOBALS_TOP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [exact H2| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - lia.
  Qed.

  (** P_fr_mut.v l.244, over the five DU pscratch bands; the windows are the DU frame's non-scratch pieces (header) *)
  Lemma pscratch_frame : forall F m m' W,
    pscratch F m -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_sp F + P_BANDC_OFF <= fst iv /\ snd iv <= ac_sp F + 64) \/ (ac_sp F + P_BAND_OFF <= fst iv /\ snd iv <= ac_sp F + 144)
                              \/ (ac_sp F + P_BANDB_OFF <= fst iv /\ snd iv <= ac_sp F + P_S_OFF)
                              \/ (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_LOCALS_OFF)
                              \/ snd iv <= ac_sp F \/ ac_sp F + P_SAVES_OFF <= fst iv) W ->
    pscratch F m'.
  Proof.
    intros F m m' W. unfold pscratch, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
    intros (S1 & S2 & S3 & S4 & S5) MU WM FW.
    destruct S1 as [scr S1]. destruct S2 as [sc2 S2]. destruct S3 as [sc3 S3]. destruct S4 as [hl S4]. destruct S5 as [lc S5].
    assert (DJ : forall A n, (ac_sp F <= A /\ A + n <= ac_sp F + 48) \/ (ac_sp F + 64 <= A /\ A + n <= ac_sp F + 96)
                             \/ (ac_sp F + 144 <= A /\ A + n <= ac_sp F + 152) \/ (ac_sp F + 264 <= A /\ A + n <= ac_sp F + 504)
                             \/ (ac_sp F + 1152 <= A /\ A + n <= ac_sp F + 1208) -> disjoint_from W A n).
    { intros A n HA. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2]. }
    split; [| split; [| split; [| split]]].
    - exists scr. eapply rw_cells_transport; [exact S1| exact MU| exact WM| change (Z.of_nat _) with 48; apply DJ; lia].
    - exists sc2. eapply rw_cells_transport; [exact S2| exact MU| exact WM| change (Z.of_nat _) with 32; apply DJ; lia].
    - exists sc3. eapply rw_cells_transport; [exact S3| exact MU| exact WM| change (Z.of_nat _) with 8; apply DJ; lia].
    - exists hl. eapply rw_cells_transport; [exact S4| exact MU| exact WM| change (Z.of_nat _) with 240; apply DJ; lia].
    - exists lc. eapply rw_cells_transport; [exact S5| exact MU| exact WM| change (Z.of_nat _) with 56; apply DJ; lia].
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

  (** P_fr_mut.v l.553, over the five DU pscratch bands *)
  Lemma pscratch_presP_none : forall F m m', pscratch F m -> presP F (fun _ => False) m m' -> pscratch F m'.
  Proof.
    intros F m m' ((scr & S1) & (sc2 & S2) & (sc3 & S3) & (hl & S4) & (loc & S5)) PR. unfold pscratch, P_S_OFF, P_LOCALS_OFF in *.
    split; [exists scr| split; [exists sc2| split; [exists sc3| split; [exists hl| exists loc]]]];
      (eapply rw_cells_presP_none; [eassumption| exact PR| lia]).
  Qed.

  (* ==================================================================== *)
  (** ** P_fr_mut2.v: the relation with V's record and the block lists in view (= the body of DU Tr2/ArmStmtP.MemInvPc) *)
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
    destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_LOCALS_OFF in *.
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
    destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_LOCALS_OFF in *.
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
