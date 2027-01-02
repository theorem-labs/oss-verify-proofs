(*                      (        R3, R7,    ,    ,    ,    ,    ,    ,     b; claim                           , for       ;
                's order       ): the PROOF of the site                                        (         ) at the concrete
   representation LibRepP.librepP / hpP. Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.deflateParams_siteO_r2_proof.
   ROUTE: the 11-15 arm 4 text w2 D17b/DP/Sp/P_dparams.v l.821-980 (the call of deflateParams from the inlined arm at
   sp = SPF): the slot (Tr2/Sp/PA_defslotO.def_slot_lowO), the table (LibRepP.lux_trep), the slot's header facts
   (LibRepP.lux_slot_ok), the call law ZdStmt2DP.zd2_params, the block fact after the call (11-15 BlkApi.blk_params_pm, here
   the R3 site sites/blk_params_pm_r2), the scratch layer after the call (scratch_ok_out4), the re-file
   Tr2/Sp/PA_refileOG.refile_def_outG at the SAME n.
   THE CORE carries the two premises the lead ruled missing from the site's first text (   ): `0 <= sout < 2^64` (      ) and
   `Z.land hnv DEF_USED <> 0` (the 11-15 n was hn | DEF_USED, P_dparams.v l.688, and the re-file's DEF step l.975-978 needs
   it); the site's revision 3 (9f5addea) states both, in the same places, and [deflateParams_siteO_r2_proof] is the core.
   SECTION HYPOTHESES = the 11-15 Section Arm4O laws this step uses, by name (P_dparams.v): srep_def_frame :297,
   srep_inf_frame :299, srep_def_map :301, srep_inf_map :303, trep_frame :305, trep_fp :307, ZD2 :314 (    b),
   SREP_DEF_RDI_P :320, SREP_DEF_R4Z_P :333, TREP_BYX_P :338; and the R3 site blk_params_pm_r2 (11-15 BlkApi.blk_params_pm,
   cited at l.932; its module cannot build on r2 yet). Local pure lemmas (RULING    ) name their 11-15 source. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU ZtKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader DeflateGz.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiBlkDefU ZdHdrpApiU ZdRdiDefU ZdRdiStmtU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A_deffU A4_bk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZArmsDef2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZdStmtDP ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_model PA_supd PA_supdS.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require P_infO_lib.   (* rw_cells_nil17, rw_cells_C8_eqO *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require PA_refileOG PA_defslotO.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2 LibRepCurDef_r2 blk_params_pm_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import deflateParams_siteO_r2.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_deflateParams_siteO_r2_proof () := KReplay.lz_vm "##f-I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj00!vY<4list!sF?prod!sF/!xQ4Z!vIY3Lib5Frame3ivl!tN25Logic2eq!th?bool00C!v;^8zt_in_okC!yNe3d_tK!tzA1!tz_9zt_out_ok!sl_:zt_dic!smc9zt_w!vX\3Lib4Step8rw_cellsC:!slU4D17b2DP5DPImg5psegsC56Stdlib6ZArith6BinInt1Z3add!t3e<PDSL_STATICS!#5L=Z!#5#-!}#82I!|A[Cells4cell00K!skf1C!#8/?7Z_to_bv!uFB1!tYg5C!t313Nat;of_num_uin!|m36!w=%4uint01!sC27Decimal!sD%:!sD@3!sD@;!sD@4!sD@!tdA8!sD@5!sD@6!sD@9!#6N73and00!|2<2le!{:@1!#85`5munch!sjbwmono!sja=disjoint_from!#38<subC!{[;6length!sc<6to_nat!sF=of!sF$!u?Z3TacA!#6:&_split_CB!#;p;3nat00C!y%78eq_ind_r!}163add!s[86!s[%!uT34Znat5Nat2Z9is_nonnegI4!sK&9micromega:ZM!s1';!s`%!uq$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#?{<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!spG3!sIE2!sIE4K!v<A1!v{<8B!um&C!yL@CZ!sT$Checker_soundK!zg72eq!t<8!sr-=!sr0C!yz<4f!{X<Z2Nat7inj_add!zFF8!sJF5!xBI3!sqF3!wU<!#MM&2!uN+5!uM$8PeanoNa!~d+K!#3`?1!se?7add_0_r!#5A^7sum_nat!#75;3app!t/_;mk_CB!#Ea%!t3+5Lists7ListDef6firstn!sE;5skipn!#6,75proj!#<'\Cells:!#89%ize!#QNWCommon;Startup_kit<!#96'appC;!#GA\3Tr28ArmStmtP:scratch_ok!~d=prod!#AQ-!#UI<!}s7;ZifyClasses;rew_iff_rev!#=`<max!snB5mkrel!#;h8!t,%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#<o=!#4=&!t:?@!#?k$_!#@:$_eq!v`<8max_spec!#TU8or!#E+?tK!#7$?!#>B/2!#5NC5Psatz06!sOK2!#4k@!t?L4!#;?=3Pol!{7?1Z!#7P7!u{;!#=@6!#@y+!#8BF6!#GI`B!~z+transport!#;A=2id!#5N<2!#=/73a!#A<9!u],1!#7w^>!u7+merge!#6z`;!sp%bytes!}%>3inj!#]]9x!#b+_<!s,%Blocks5block!#@|9x01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** local pure lemmas (RULING    ; 11-15 D17b/DP/Sp/P_dparams.v)     *)
(* ===================================================================== *)
(** 11-15 P_dparams.v:134: a scratch-tail block is apart from a library stream's z_stream and blocks *)
Lemma strm_scr_apart4 {rc : runConstT} : forall st (LB LA LBL : list block) m (L : N -> option block) ids sblk pv bt,
  RHEAP st (LB ++ LA ++ LBL) m -> In sblk (lib_arena LA) -> pv = blk_addr sblk + 16 -> 16 + 112 <= blk_size sblk ->
  (forall b blk, In b ids -> L b = Some blk -> In blk LBL) -> In bt (scr_tail LA) ->
  Forall (fun iv : Z * Z => blk_addr bt + blk_size bt <= fst iv \/ snd iv <= blk_addr bt) ((pv, pv + ZSTRM_SIZE) :: blk_ivls L ids).
Proof.
  intros st LB LA LBL m L ids sblk pv bt HP Hs EPV SZ HL Hbt.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (H2 : In bt (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hbt).
  assert (APART : forall b0, In b0 (LB ++ LA ++ LBL) -> b0 <> bt ->
                    blk_addr bt + blk_size bt <= blk_addr b0 \/ blk_addr b0 + blk_size b0 <= blk_addr bt).
  { intros b0 Hb0 NE. destruct (bptr_eq_dec (blk_id b0) (blk_id bt)) as [E|NEi].
    - exfalso. apply NE. exact (nodup_map_inj blk_id _ b0 bt ND Hb0 H2 E).
    - pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb0 H2 NEi). lia. }
  constructor.
  - cbn [fst snd]. unfold ZSTRM_SIZE.
    assert (Hs' : In sblk (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hs).
    assert (NE : sblk <> bt) by (intros ->; exact (lib_arena_not_tail st LB LA LBL m bt HP Hs Hbt)).
    destruct (APART sblk Hs' NE); lia.
  - apply PA_refileOG.blk_ivls_forallG. intros b blk Hb E. cbn [fst snd].
    assert (Hblk : In blk LBL) by exact (HL b blk Hb E).
    assert (Hblk' : In blk (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hblk).
    assert (NE : blk <> bt) by (intros ->; exact (lbl_not_tail st LB LA LBL m bt HP Hblk Hbt)).
    destruct (APART blk Hblk' NE); lia.
Qed.

(** 11-15 P_dparams.v:160: sc_out's block is apart from sc_in's and sc_dict's *)
Lemma scr_blocks_apart4 {rc : runConstT} : forall st (LB LA LBL : list block) m LA0 p1 p2 p3 p4 A1 A2 A3 A4,
  RHEAP st (LB ++ LA ++ LBL) m -> LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
  (A2 + 16400 <= A1 \/ A1 + 8208 <= A2) /\ (A2 + 16400 <= A3 \/ A3 + 32784 <= A2).
Proof.
  intros st LB LA LBL m LA0 p1 p2 p3 p4 A1 A2 A3 A4 HP ELA.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (I1 : In (p1, A1, 8208) (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
  assert (I2 : In (p2, A2, 16400) (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity).
  assert (I3 : In (p3, A3, 32784) (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; left; reflexivity).
  assert (D12 : blk_id (p2, A2, 16400) <> blk_id (p1, A1, 8208)).
  { intros E. pose proof (nodup_map_inj blk_id _ _ _ ND I2 I1 E) as X. inversion X. }
  assert (D23 : blk_id (p2, A2, 16400) <> blk_id (p3, A3, 32784)).
  { intros E. pose proof (nodup_map_inj blk_id _ _ _ ND I2 I3 E) as X. inversion X. }
  pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP I2 I1 D12) as X1. cbn in X1.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP I2 I3 D23) as X3. cbn in X3.
  split; lia.
Qed.

(** 11-15 P_dparams.v:180: the scratch layer after a call wrote a prefix of sc_out's payload (bs, then junk, n bytes in all)
    and nothing else of it *)
Lemma scratch_ok_out4 : forall m m' (d : DS) LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 W n (bs junk : list byte),
  zt_in_ok (d_t d) = true -> zt_out_ok (d_t d) = true -> zt_dict_ok (d_t d) = true -> zt_win_ok (d_t d) = true ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))] ->
  rw_cells psegs m (A1 + 16) [CB 8192 j1] -> rw_cells psegs m (A2 + 16) [CB 16384 j2] -> rw_cells psegs m (A3 + 16) [CB 32768 j3] ->
  0 <= n <= 16384 -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (PDSL_STATICS + 8) 32 -> disjoint_from W (A1 + 16) 8192 -> disjoint_from W (A3 + 16) 32768 ->
  disjoint_from W (A2 + 16 + n) (16384 - n) ->
  rw_cells psegs m' (A2 + 16) [CB (length bs) bs; CB (Z.to_nat (n - Z.of_nat (length bs))) junk] -> Z.of_nat (length bs) <= n ->
  scratch_ok m' d (LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
Proof.
  ltac2:(KReplay.run1z (kr_t_deflateParams_siteO_r2_proof ()) [] "#%:Bp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q15!sV%:O1pB1!t7$;Q1;g002]g003iS1<g0052S1=g0063S1>O3g0076S1?g007VS1@Q1@Q!sN$86S1AO2S1BQ!s-%CO1Q1<!s%-A!s%-?Q1:O1S1DQ!s%&?g008TO1!sD$DQ1Dg009VS1Eg00:0S1Fg00:PS1Gg00;US1H!sy$=Q1>f@O4!uP$<\S1IO3Q1EQ!sU$=<S1JQ!sP/AO4O1Q!sK0>BS1K!sK0B!sK5?IS1L!sK0C!sK+g00@OS1Mg00AUS1NfFg00B]S1Og00C:g00DIS1P!w5%2S1Qg00DgS1Rg00EGS1Sg00FLS1Tg00GQS1UQ19Q1Of>Q1PQ!x1%VO2O2O1Q1RQ1SQ1TQ!sK+=Q!sC><!sC?;!sC+g00H7S1WQ1SO1O3!s$&4Q1MQ1NfGQ1Of?!sS$S1X!so%g00HWS1Yg00I\S1Zg00J;S1[g00JXS1\g00K6S1]g00KTg00L2S1^g00LPS1_O1!s$,S1`f;O2Q!tK,!tE'HQ!t;'Q1YQ1ZQ1[Q!sw$LnS1ag00MLS1bQ!t:$MjQ!s}1O1S1c!t#:I!t#7bQ!tn$NHQ1aQ1\!su6d!su3g00NfS1eg00OAS1fg00O]S1gf:O2Q1ff:!x,$2!s%:8!s|%hO1S1iO1S1j!t7'kO1S1lO1S1mO2O2g00P;f<fKfJ!z%$Q?Q1NfLfK!s4$RCS1nf>Q1Q!t<$7O1O3Q1nf?Q1OfF!w{$!s?$k!s?'@Q1OfE!s?,2Q1l!tH$!sD$AQ1OQ1OfG!sG$f@!tM$SOS1oQ1mf@O2O3!vd&PQ1OfH!sn&!vk&g00SlS1pQ1:f@O2S1qf@!sE1TLS1rQ1ofAg00TlS1sQ1qO1O2O1f?!v}0!wv$fQ1sQ!sv%A!sJ$B!t_$ULQ1NfSQ1OfJ!zV&t!sa'Q1cfF!s3,Rg00VZS1uQ1rfC!{n&uQ!tS$Q1mfCO2S1vO1S1w!s[$u!tK%S1xf:g00W9S1y!sW$w!s+$EQ1ug00WWS1zQ1rfDO1f0O2Q1cO3i201npB0120g00WnS1{!t9'OfCQ1vO2S1|O1!so+f0!s^$!sY+XJS1}!ue&BO2S1~O1S20!u}$g!v$$~O1O2S2!#5y$Wg00XoS2!~<$?Q2!~#%Y[S23Q1Af!sP$4g00Z9S25Q1A!sE$ZWS26g00[;S27!s;'[fS28g00\ES29Q29g00\eS2:g00]ES2;Q1Ag00^0S2!#7j$mO2S2=g00^SS2>g00_:S2?!sL%_]S2@!sL$3O2S2Ag00`@S2BQ1AQ2=Q2AO3S2C!|N&`cS2DO7g00aCQ!t^&Q2:O2S2Eg00aef0f2g00bWS2FQ1FQ1IO2!#7:'c1f0f2O2Q1IO3dg00c]!tG$gf!}V$S2Gi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!wX$4!sr$E!ug%Q1Of0!yI&0O2O2O3pB1124f0fEO1i257__arith!sp$5i264cstr!s4$6!sm-|O3Q1{!s4'!t/%!zZ$0!zy$O3i271z!tO$7Q2F!sC$cO2Q1OfD!tN&DO2O2f0O6i281H!t0$8Q!zM%!{G$w!|2$d<!z2$Q20Q21p-0!yI%Q!yD/Q24Q!y0,d_S2H!wK,8Q!xy$Q!xt$eCS2I!sB7Q26!s=9;!x^$!yE%gO2S2Jg00egS2KQ2AO4Q2DO7S2Lg00fNS2M!sk7f3O6S2N!y5$g2S2OQ29O1Q2LO8Q2EQ2G!xD%!x8%!x/%!x#%i294__p!x5%9!ur'e!|V%f0O2f1O2!s4&1O2!#A1$!x=%!s+$9f0Q1ffE!{O$fEf:O3!xD%!x<&!vqIQ!vl9Q!vg;N!vjBAQ2KQ2=!vZ&O7Q!v/+!s]@J!s]$C!s]'!vYB!vQ%S2P!vT+f1Q1ff0!v&$!vT'!zG&1O2S2Q!v_7S2Rf!#4f%fE!vb7O4O6g00gTS2SQ1wg00h4S2T!zx$hSS2UQ1wO1O6!#6p'i7Q1x!|1&eO:!#9{%SQ1tg00j;S2VQ1S!#8E'!s4$g00jXQ1xfF!#9O2g00k`S2WQ1:!#7k&GO3Q1DQ!s:'!uX&E!#AT%l?!sQ&EO1fHO3!sS$g00l]!tW&VQ1OfM!#:&$2X!tN%!#?J,rfFO1!z4%!tV'S2Y!sG/!t?&FO2!#9H&!sO,Z!#;S$e!t:&WQ1OfN!t:&[!t40GO1!#5g$!sc,\O4S2]!sa-Q2[Q1sg00m8S2^Q2\O1O1!#=<,!t[,G!t[$!u+2_O4S2`!xc'!td,VQ2XQ2Y!#BD'V!t9$XQ1sQ2^Q2Y!t4&2ZO4O2S2a!t`+2[!vM&2\Q2_O3O4!t%%g00nAS2b!t'-Q2ZO5f2O4Q2aQ1eQ2]Q2`g00oUS2cfWfV!sp$CfU!uC$Cg010iS2dQ1!#9t$d!#KJ$fQfMO4!#B{1g011IS2eQ!#Bf&!#Bl%2fO4!st%Q!so5RfNO4Q!sI@SfO!t:4Q2eQ1i!t51g!sj>TfP!sj9h!sj1hO4!wp$CO1S2i!#I>'3O3f0!w5&YQ1OfP!#C<0Q1rfIO1f4O!#GT6Z!#D@%Q!s[&!x=$!sa/JO1f5!sa0!yf;J!yf$!t52g011nS2j!#;j&!t;$R!{D&kfKO2S2l!yb$kQ1s!#;-%KO1Q2TO2S2mO1S2nO2S2oO3S2p!sm&!sY,Og012YS2qQ1g!st%r!#:0%sO2S2tO3g0136S2u!tM$!#>1%O1Q1Af0i2:1xpB012:!s>-Q1Ag013[!s9%f1f0O3O1i2;1y!sR$;!sX%S2vQ2l!s%$F!tb%O2Q2oQ2tg0149S2w!t@'!s%/O!tG$!tB'!s19O!sS&!s~$g014_!td+5BQ1O!ta$2O4O2i2<1m!s]$<!#E=$S2xQ2k!s%$!tc%kO2Q2nQ2sg015fS2!#Fl$!t]+s!s%$!tU9u!sj&1sf0O1O2!um'zQ2mQ2sQ2!#GZ$u!sx02S!s{'s!wc%6KS2{!xC+rQ2y!sP$!sY+r!tB0s!sj$q!#=_%!t@'|g016nS2}fKfK!td%fKO2O<Q2TQ1g!tv'!xe$~OBO<OBO<Q!#H;'JO2S30O1!#H8+3!uG$g017[S31Q1gfL!s5$8=S32Q1eg018WS33!s@&!z4'q!s6&S34fLO3O2!#?]$fL!tJ$!sL&34Q1gO3O2O2!sX&MO2Q1Ap-0!#<d&!s%%RQ22g0193S35g019_S36!xT%:HS37!s1%;1S38Q!s%%2T!~g$39!}7$!sS';P!s-%<9!s-&ZQ13!sH%7!t^$9O2S3:O3!s6&!|g$3;O3S3<!|+$=8S3=!~0%22Q35!t$%Q3:!s/'!sm%!tN&2Q3;O3O3Q!sZ2<!s7&!#Ag$!#4F$S3>!#L%+1=dS3?!tP$3Q1Af2O2S3@f1!s5&3O2S3AO!#B>Bg01>BS3B!#BZO!#EV85O6!#B;A@!s+$e!vn&S3CQ2>!s<&12!s<+D!#C:,!#GlU3DQ2KQ2J!sl&!sSB!tQ%!sS'!#DW0!#EgP!#E,D!uP+!v`;6O6S3E!#F&K?!s+-!#J\'VO2O3S3FQ3DO3S3G!uV$!sJ$3F!s/'CQ2J!#V2%!#Fd$!#JAD=4__x!#3G$=i2>4__x!sB%>!s+$9i2?4__p!sH%?!}R3!~c$f!#aU$Af2f1!~K-1!~K-f2!~J,!#KH'2O2!#;x$!#;8,2!#;8$3H!{N%IQ1OQ3HQ1Of4!su$!#Q$%!#H6$!#H<0=!s+$>!#HH$!s+$?!#L/$OQ1mO2Q!#4T$OO2f1fOfVf2fDO7!#Q]&@2z!#Ha$@i2A2H!s2%A!#Hs&Q2pQ1y!tt,S!tt&J!#<y+LO!#<y$!#>2$A!#>t%]f0!#>?5MO2S3KO1S3Lf7!#>E-S3MO!#KB$7f1!uq$J!#6E$Nf0O6!sz&\Q3N!s{6LO2O1f6!#?<3>fS3OQ1NfNf]f\!u7&T!#]n$!tW$PQ3Mf0fAf@!uZ$uQ3LQ1uQ1nfO!sT&U!ue&QfNO2S3R!#;0&!#ZQ%!v9&3K!un$nfOQ3Rf0!sD&7f<Q1sQ3LO1g01@7S3S!sP$!#9j&!uU$T!#9j/!#6<$2PQ!#MT,OO2fOfD!#MT12O6Q2SQ3L!wA$Q2U!t6$O6Q1nfNQ3P!#C,%3MO1O1!#MG-\Q!um$!v?$@U!ws'Q3Q!#Ky3!ts$!vF$U!s,%V!wB2fN!u'$UO1S3WO2S3XO1S3Y!uO%Z!#N/-S3[!w~6N!w~$8!xu1\!#LY0^Q1OfV!wL&]!tl3!w[$^!s,%_!tl3O!tl$^!#7$$`O1S3a!u>%b!ti1c!#Fh'^!z7$]!vZ'c!#FF;O!u0$9!u01dO4!#M'4!vx$3[O4S3!s9,1OQ3Q!t4'[!t4&3\O4S3fO2!t[+3]!wZ&3cQ3d!#M-+Q!#M%$!t%&Q3\O5g01A0S3gQ3eQ3ff<Q!#Gu'3R!t=,1zQ3U!s+$Y!#=z%hO2S3iO1S3jO2S3kO3S3l!s`4OQ3!#PF$qQ1gQ3XO2S3m!#B'$3nO2S3oO2S3pO3Q!#Gj7!#C@&!s9&2vQ3RQ3R!#Br%3RO2Q3kQ3pQ!#G6^2x!v,$Q!s|'QO2Q3jQ3oQ!#FOM2zQ3i!sZ$!#F7DQ2{Q3UQ3W!t@'WO2Q3hQ3n!sdLYQ3m!#FlC2|Q2}Q3XQ3X!t8'X!#FW-~OB!#FN-3U!#3X'!t`%1!s1$`O2!#:Q$!#8[$!s7%!#F2,!s7$S3qQ3`!#:g+Q3`!#F5/q!#F51Q1ofP!uF$!}D$OO2S3rO1S3sO2S3tO!#FR%!wB-AQ!#Cv+Q!#Cq$!#Cw-4O2f2g01AKS3u!yD$O4f1Q!#C{EQ!#CvP3E!#C^F14O2S3vQ2>Q!#i5$3DQ3CO3S3w!#CWaw!#CWNv!#CWT!#DOB!#C@/!#BxF!#BT;?!tq'!#B]$!#B_L!#BW$!#BO$i2B4__x!s:%B!#B]$!yO42Q1ef4!#B4%3Q1of1!#J@$x!zp/x!#BZ-3!#BZ,ff3!#^X$!{2%!#B>0Of5!#BC&!#BEHB!#gN'!|^%1ofR!{p,QO2O1S3yO2O2f1Q3yfRfYf2f?!#BU&!#BO$!#BI13l!#m/&OQ3]fO!#B,-_!#B,7PO2S3zO1S3{!#yj$!#A6+!#B&/]!#8L&^!s+$a!#C6$2O1!#m]$!tP$8Q3feO4!#;S'!#>R-!#e'-!tU&!#>L'3ZQ3\!#d?$!#e8-S3|eQ3|g01Ai!#:m'!so'!s`&!#=I&3b!#:~$3S3}!sJ'f0O7!#;P4!sg11YQ2^Q3}O1g01C4!s0$O!#fh31D>!ul$r!#F-$Q3tO1S3~!s:${!#;N$40O2S41O2S42!v|$mO1S43!#Fx&!#q^'!#94$z!xT&PO2S44!s|&1ofQQ1sQ44O1S45O2S46O1S47!sF+Q1m!y/&48!wG'2S49!ub$!#Da%!#H:+3s!st$1O1S4:!xx&!{:$0Q1m!sU51sQ3~O1S4;!s]$0O1S4<!s]-Q1OQ45!#g~$!se:{O1S4=Q1s!#Tt&!sb1!sM&47!#hm$!so73t!sZ5f0!s_'8O1!t',!sg:z!tC646!sm&!sb<}Q3rO1S4>!#;?&sO2S4?!sl$!#qW4!#9m%@f1Q!#9['S4@!#9W+!#QXE!s/+!#8e&2AO3!s:02=Q3DO3!#5n'Q2>!#qr+!#5pF!u4'!v'&!vf&o!#`h$Q1OQ2Q!#4a'!v+&!#4X+f0fRQ3yO2!#JS-Q4=Q3SQ3zQ4>Q4?!#K-1RO2fRfG!#K-54;!s]$t!s]&!vt9!v_/!#:3V!#X1$A!#:3O!#u1%!w6%A!w6$O!#u<M!w%+f!vs'!yT%x!#u#5=f0!#7m$?!v?7<Q2{!#3S&O6Q4:!s6$~Q40!s6$1sQ42O1!s;$rQ41!s;+3O1Q3SQ1m!zc5!zX%!zSJJ!#xh/!uq;!#Pw&mO2f0!u;%O2O6!$:B%uQ42Q43!$$+%uQ49Q1u!#7$%aQ1OfY!#ND$4A!#6|'f0Q2VQ1:f!#8w$:fP!s-&<Q1W!$=3$4B!#`v%4C!#:>50f1Q43!#U8,`Q1OfX!t7&D!#85+43!t02O!s-&;Q!t0'!t,1Q3g!uL$FQ1G!$<c/`O4S4EO!$=3&e!sL'JQ!s<+S4F!s?-K!s?/G!s?-L!s?/Hg01D]S4IQ1?g01E7S4J!x=%!s-$4I!$@O%!s/B!zN$!s/BDQ1D!s/6!tg&!t?&!#u]$k!v`$!#sX6gfcO4S4KQ2fO4S4L!sO<hfdO4S4M!#u;@ifeO4S4NQ!#tu?jffO4Q2hO4Q!#tL-Q2VQ4Jf;!s^<7f!~6$!tx$O!sL<8f4!sL+P!sL<9f5O4!tu$S4Q!sL<:f6!tx5S4R!t}$!#U3'mQ1Q!zb'!$AM,6!z~&S!$Am95!sF&T!sF:4!sF&U!sF:3!#dA$!sC$!#V}'4VO3S4WO3S4XO3S4Y!#Y<-mQ4!#Zx-`!#~a14Z!sS2T!sS-c!#~>14[!#DQ'mQ4U!sP-d!$$E14\O4!#Gy%2i2C2j!#6{$CO2i2D2j!#e/$DO2i2E2j!$0z$EO2i2F2A!~}%FO2i2G2A!s^%GO2i2H2A!s^%HO2i2I2A!s^%IO2i2J2p!s^%JO2i2K2p!s^%KO2i2L2!#fG%LO2i2M2!$2:%MO2i2N3LA!#Sw$NS4]O2S4^O2S4_O2S4`O2fOQ3gQ4FQ4`fN!s1$GQ4_fM!s1$HQ4^fLg01FES4a!~N,]f_Q4a!~S~!~S=j!{<<ffbO4S4b!|3&c!sO&!~\54M!~#84N!}s<jQ!|'3lQ1QQ!zE1lQ4SQ!z'1lQ4TQ!yi-lQ4UQ!yO/!yI'!yC'!y='!y7'!y1'!y''!x}'!xw'!xq'!xk'!xe%f^!wdC!w[ri!w[<efaO4S4d!w[&e!w['c!wD4K!w[9M!w[<!tC'!#63'!#5n'!#5Q=h!#5Q6!xI1k!xI5k!xI5k!xI2k!xI~12Lf]!xA:!x8rh!vX<d!#?C$f!x8&g!w2'e!wy4b!x89K!x8<h!x8<!~D7!#;$&!sI<g!xREj!xR5j!xR5j!xR2j!xRyf\!xJ1!xArg!vG<cf_O4S4h!xA&!|_+!sX44d!xA9b!xA<g!xA3!yg7!#@`&!sI<e!x[Ef!x[Ei!x[5i!x[5i!x[2i!x[qf[!xS$!xJrf!v6<bf^O4S4j!xJ&!#GR&4!#7Q34f!xJ9d!xJ<!tC?3!xACc!xdEd!xdEe!xdEh!xd5h!xd5h!xd2h!xdifZ!x\C!xSNe!u}<af]O4S4l!xS&m!xS'!#M034h!xS9f!vb,S4n!xV2!tF?!xVDb!xVEc!xV,!tJ,!x1/g!#KH8`!#J`%oO2O1Q4X!#|B0gQ4o!xS2g!xS2g!xSafY!xK:!xBNd!v4<`f\O4S4p!xB&q!xB'm!x'4j!xB9h!{~/S4r!xB0!tF?!xBDa!xB,!s}'!wu/f!wu9_!wu&s!#OW9^!sF&t!#gd$uQ4W!t$$!x/-fQ4s!xB2fQ4t!xB/f!xBYfX!x:1!x1Nc!vF<_f[O4S4v!x1&w!x1'q!wr4l!x19j!#510S4x!x1-!tF?!x1+!sX%!wd/e!wd,4u!wM6]!wM&y!wM%z!sI6\!sI&{!sI%|Q4V!xt&!w_-e!w_$Z!s92y!wr/eQ4{!wrNfW!wj$!waNb!vA<^fZO4S4}!wa&~!wa'w!wJ4p!wa9l!#Y-350!wa+bQ50!w<1d!w<-!vq'4|!vz6[!vz%51!vz$52!sI6Z!sI&3!sI%4!#ri/!wL2d!w9$Z!s92{!wL/dQ51!wLFfV!wD6!w;7a!w;<]fYO4S55!w;%56!w;'~!v|4v!w;9p!w;57!w;+aQ57!w;1c!w;-!w2'!vp+54!vy34A!vo%8!vo?cQ4{!s_'YQ1`fX!#ei1!sP-51!w-/cQ53!w->Q4C!w#,!vv7`!vv<\fX!~N&S59!sL&!v|+!v\,}!vs9v!vs5:!vs+`Q5:!vs1b!vs,!vj558!vs4D!vs%;!vs?bQ51!vs0W!vs;bQ53!sP-c!v:$:fR!s-&!#ki&=!#jO:!sl'4A!wQ6fT!#jo&!w?0_!w?<[fW!#;r0!wE+!sR+55!w<9}!w<5<O3S5=!w?&_Q!s6%>!wB/a!wB-!w945;!wB31OfW!#dt5!t>'?O4S5@!t+/!vz0`fV!#co/5AO4S5B!sV/!#p4,Q1cQ!#od2S5C!sQ,!#oN,1dfT!t%1DO4S5EO2S5FO2S5GO2Q2F!wM+5>O2Q3gQ5@Q5GQ!$F+$Sfb!v,%5?fKfFfEfDQ1nfS!v@$sQ2^Q5?!$C\+3gQ5BQ5F!sc053Q5AfJ!sc$C!sc%53!sc'A!sc1CQ5Ef0!se04DQ5DfH!se$B!se%4D!se'D!se+O4!s$IQ2cfaf`Q5=O3ei2O3J2mpB212Oi2P2EN!s2$P!s8'Q3J2n!s3$Qi2R4J2t'!s4$Ri2S3J2!$wO$S!s+$8!{C$Si2T2_H!s2$T!#xX$n201100001012!s/$0!#v/$8i2U2j!sj%Ui2V2j!$wU$Vi2W3J2s!s3$Wi2X2BL!sw$Xi2Y3OUT!s3$Yi2Z2D!#hr$Zi2[2D!#hp$[i2\2D!|y%\i2]2D!#hl$]i2^2WM!s2$^i2_2MU!s2$_i2`2NR!s2$`i2a2J!sn%ai2b2J!sn%bi2c2J!sn%ci2d2SC!s2$di2e2T!tR%ei2f2T!sb%fi2g2T!sb%gi2h2T!sb%hi2i4junk!s4$ii2j2bs!s2$j!s+$0i2k1W!s1$!sI%!t5%D!s+$E!s+$F!s+$G!s+$!w,%I!s+$J!s+$K!s+$!vL%!ua%Ni2l1d!s1$li2m2m'!s2$!$bd%o").
Qed.

Section DparSiteProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis ZD2 : zd_lib2DP srep_def trep.
  Hypothesis SREP_DEF_RDI_P : forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.
  Hypothesis SREP_DEF_R4Z_P : forall m L HA pv z ds, srep_def m L HA pv z ds ->
      ZdRdiStmtU.rdi_r4 ds
      /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ -2^31 <= zs_data_type z < 2^31.
  Hypothesis TREP_BYX_P : forall m t LA HA g, trep m t LA HA ->
      Forall (fun b => 0 <= b < 256) (match GzHeader.gzh_extra (hd_lookup (zt_heads t) g) with Some l => l | None => [] end).
  Hypothesis blk_params_pm_r2 : blk_params_pm_r2_stmt.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  #[local] Abbreviation MINVC := (MemInvPc (librepP srep_def srep_inf trep tfp) hpP).

  (** THE CORE: the site's statement with the two     premises (`Z.land hnv DEF_USED <> 0` after the slot,
      `0 <= sout < 2^64` after the cursors) *)
  Theorem deflateParams_siteO_r2_core :
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state)
           (hnv lvl strat oc sout : Z)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MINVC F d st m c -> dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      Z.land hnv DEF_USED <> 0 ->
      rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
      zs_curwR m (nthN slot (pws c) 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 oc) ->
      0 <= sout < 2^64 ->
      0 <= oc <= 16384 -> -1 <= lvl <= 9 -> 0 <= strat <= 4 ->
      ZArmsD.dslp_params_d2 ds lvl strat = false ->
      (ZArmsD.dslp_params_flush ds lvl strat = false
       \/ ZArmsD.dslp_deflate_bad (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds 0 oc Z_BLOCK = false) ->
      ZArmsD.dslp_params_c1 ds lvl strat = false ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (dpar_postO LIB hpP F d st m c slot z ds hnv lvl strat oc sout FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (Z_to_bv 64 lvl) (Z_to_bv 64 strat) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATEPARAMS_r2) fc None m (seg_rom psegs)).
  Proof.
    intros F d st m c slot z ds hnv lvl strat oc sout x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MIc DI SLT NTH USED SOC CUR SOR OCR LVR STR ED2 EFL EC1 X1E FRM.
    pose proof MIc as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct LR as [HA LRX].
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    (* r2 speed (    ): every lia below runs on a cleared context (the either-side block facts make lia split) *)
    assert (SPR : 0 <= ac_sp F < 2^64) by (clear - AAB AB47 ALO CE AL; lia).
    assert (SLT' : (N.to_nat slot < 16)%nat) by (clear - SLT; lia).
    set (pv := nthN slot (pws c) 0) in *.
    assert (PWSL : nthN slot (pws c) 0 = pv) by reflexivity.
    (* ---- the slot's stream, the table, the laws of the representation at the stream ---- *)
    destruct (PA_defslotO.def_slot_lowO srep_def srep_inf trep tfp F d st m c LA LBL HA slot z ds hnv pv HP LRX SLT NTH PWSL)
      as (SREP & (sblk & _ & INsblk & EPV & SBSZ & SB1 & SB2 & SB4 & SB5) & SIV).
    pose proof (LibRepP.lux_trep LRX) as TR.
    set (L := bmap (d_blocks d) LBL) in *.
    pose proof (SREP_DEF_RDI_P _ _ _ _ _ _ SREP) as RDI.
    destruct (SREP_DEF_R4Z_P _ _ _ _ _ _ SREP) as (R4 & TI & TO & DT).
    assert (BLK : ZdRdiBlkDefU.dsk_blk ds)
      by exact (LibRepP.lux_slot_blk LRX (N.to_nat slot) z ds SLT' ltac:(rewrite <- nthN_nth, NTH; reflexivity)).
    (* ---- the scratch layer: sc_out's block A2; its payload address is sout ---- *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [_ SCC2]. cbn [cells_size csize Nat.add] in SCC2.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC2) as [SOb _]. cbn [cells_size csize Nat.add] in SOb.
    change (Z.of_nat 8) with 8 in SOb.
    replace (PDSL_STATICS + 8 + 8) with (PDSL_STATICS + 16) in SOb by lia.
    clear SCC2.
    assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2) as (W1 & W2 & W3 & W4 & W5). cbn in W1, W2, W3, W4, W5.
    assert (ESO : sout = A2 + 16).
    { pose proof (P_infO_lib.rw_cells_C8_eqO _ _ _ _ SOC SOb) as EA. apply (f_equal bv_unsigned) in EA.
      rewrite !unsigned_lit in EA by (clear - SOR W1 W4 AH; lia). exact EA. }
    subst sout. clear SOb.
    assert (TL : forall b, In b [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b (scr_tail LA)).
    { intros b Hb. unfold scr_tail. rewrite ELA, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. cbn. exact Hb. }
    (* the output region: the first oc bytes of sc_out's payload *)
    pose proof (rw_cells_split_CB psegs m (A2 + 16) [] 16384 j2 [] [Z.to_nat oc; Z.to_nat (16384 - oc)] J2
                 ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, <- Z2Nat.inj_add by lia; replace (oc + (16384 - oc)) with 16384 by lia; reflexivity)) as J2s.
    cbn [mk_CB_cells app] in J2s.
    lazymatch type of J2s with rw_cells _ _ _ (CB _ ?y1 :: CB _ ?y2 :: _) => set (jh := y1) in J2s; set (jt := y2) in J2s end.
    pose proof (proj1 (rw_cells_app psegs m (A2 + 16) [CB (Z.to_nat oc) jh] [CB (Z.to_nat (16384 - oc)) jt]) J2s) as [JO _].
    (* ---- the slot's header facts (ztinv through the library representation) ---- *)
    pose proof (lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX SLT') as ZOK.
    rewrite <- nthN_nth, NTH in ZOK. unfold LibRepP.zt_slot_ok in ZOK. cbn [h_p h_n] in ZOK.
    destruct ZOK as (GZ & DH).
    (* ---- the model's call ---- *)
    destruct (DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl strat) as [ds' zr] eqn:ESP.
    (* ==== deflateParams(strm, level, strategy) at callee level (ZdStmt2DP.deflateParams_stmtP) ==== *)
    unfold wz, P_DEFLATEPARAMS_r2 in *.
    eapply evt_cut.
    { eapply (zd2_params _ _ ZD2 L HA LA (d_t d) m FR fc _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _
                (ac_lo F) pv lvl strat (A2 + 16) oc z ds jh);
        [ exact SREP | exact TR
        | unfold zd_pre; rewrite (unsigned_lit (ac_sp F)) by exact SPR; split; [exact MEMI|]; split; [exact ST|];
          split; [unfold ZD_STACK_P; clear - ALO; lia|]; split; [exact A16|]; split; [exact X1E| exact FRM]
        | unfold stk_apart; rewrite (unsigned_lit (ac_sp F)) by exact SPR; eapply Forall_impl; [| exact SIV];
          intros [l h] (H1 & H2 & _); cbn [fst snd] in H1, H2 |- *; right; clear - H2 CE; lia
        | exact UR
        | exact CE
        | rewrite EPV; clear - SB5 SBSZ; lia
        | exact CUR
        | exact JO
        | clear - OCR; lia
        | clear - W5 OCR; lia
        | clear - W1; lia
        | rewrite (unsigned_lit (ac_sp F)) by exact SPR; right; clear - W4 OCR CE; lia
        | clear - LVR; lia | clear - STR; lia
        | exact EFL
        | exact ED2
        | exact EC1
        | intros a Ha; split;
            [ intros Fs; apply (PA_refileOG.scr_blk_apartG st (ac_lb F) LA LBL m (p2, A2, 16400) sblk a HP ltac:(apply TL; right; left; reflexivity) (or_intror INsblk));
              [unfold fp_strm in Fs; change (Z.of_N SIZEOF_z_stream) with 112 in Fs; clear - Fs EPV SBSZ; lia| cbn; clear - Ha OCR; lia]
            | intros (b0 & blk0 & Hb0 & Hblk0 & R0);
              apply (PA_refileOG.scr_blk_apartG st (ac_lb F) LA LBL m (p2, A2, 16400) blk0 a HP ltac:(apply TL; right; left; reflexivity) (or_introl ltac:(eapply bmap_In; exact Hblk0)) R0);
              cbn; clear - Ha OCR; lia ]
        | rewrite (unsigned_lit (ac_sp F)) by exact SPR; clear - AAB AB47; lia
        | pose proof SIV as SIVh; unfold strm_ivls in SIVh; apply Forall_inv in SIVh; cbn [fst snd] in SIVh; unfold ZSTRM_SIZE in *; clear - SIVh AH; lia
        | clear - W4 OCR AH; lia
        | exact (PA_refileOG.trep_munch_outG srep_def srep_inf trep tfp trep_frame trep_fp F d st m c LA LBL HA slot z ds hnv pv
                   [(A2 + 16 - 1, A2 + 16 + oc)] (ac_lo F) _ HP LRX DI SLT NTH PWSL
                   ltac:(constructor; [exists (p2, A2, 16400); split; [apply TL; right; left; reflexivity| cbn; clear - OCR; lia]| constructor])
                   CE)
        | exact (proj1 DH)
        | intros NZ; destruct GZ as [G0|(_ & (N1 & N2) & XL & _)]; [contradiction| exact (conj N1 (conj N2 XL))] ]. }
    intros msQ POQ. rewrite ESP in POQ. cbv beta iota in POQ.
    destruct POQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fcQ & mQ & -> & FRMQ & RCR & MUQ & WMQ & MIQ & STQ
                     & SREPQ & CURQ & (junk' & OUTQ) & OLEN & OBY & HDRPQ).
    rewrite unsigned_lit in MUQ, STQ by exact SPR.
    clear SB5.
    assert (EBLK : def_blks ds' = def_blks ds)
      by exact (ZArmsDef2.def_blks_of_bk _ _ (A4_bk.params_bk _ _ _ _ _ _ _ ESP)).
    (* ---- the block fact AFTER the call (the R3 site for 11-15 BlkApi.blk_params_pm) ---- *)
    assert (BLKQ : ZdRdiBlkDefU.dsk_blk ds').
    { pose proof (blk_params_pm_r2 (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds z oc lvl strat R4 RDI TI TO DT
                    ltac:(clear - OCR; lia) (proj1 DH)
                    ltac:(intros NZ; destruct GZ as [G0|(_ & (N1 & N2) & XL & _)]; [contradiction| exact (conj N1 (conj N2 XL))])
                    (fun _ => TREP_BYX_P m (d_t d) LA HA (ds_gzhead ds) TR) BLK) as BKQ.
      rewrite ESP in BKQ. exact BKQ. }
    clear GZ.
    (* ---- the scratch layer at mQ: the call wrote a prefix of sc_out's payload ---- *)
    pose proof (scr_blocks_apart4 st (ac_lb F) LA LBL m LA0 p1 p2 p3 p4 A1 A2 A3 A4 HP ELA) as (SB12 & SB23).
    assert (HLB : forall b blk, In b (def_blks ds) -> L b = Some blk -> In blk LBL) by (intros b blk _ E; eapply bmap_In; exact E).
    pose proof (strm_scr_apart4 st (ac_lb F) LA LBL m L (def_blks ds) sblk pv (p1, A1, 8208) HP INsblk EPV SBSZ HLB ltac:(apply TL; right; right; left; reflexivity)) as SA1.
    pose proof (strm_scr_apart4 st (ac_lb F) LA LBL m L (def_blks ds) sblk pv (p2, A2, 16400) HP INsblk EPV SBSZ HLB ltac:(apply TL; right; left; reflexivity)) as SA2.
    pose proof (strm_scr_apart4 st (ac_lb F) LA LBL m L (def_blks ds) sblk pv (p3, A3, 32784) HP INsblk EPV SBSZ HLB ltac:(apply TL; left; reflexivity)) as SA3.
    cbn [blk_addr blk_size fst snd] in SA1, SA2, SA3.
    assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
    assert (IN3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1) as (Q1a & _ & _ & Q4a & _). cbn in Q1a, Q4a.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN3) as (U1a & _ & _ & U4a & _). cbn in U1a, U4a.
    assert (DW : forall A n (Pq : Z * Z -> Prop), Forall Pq (strm_ivls L pv ds) -> (forall iv, Pq iv -> A + n <= fst iv \/ snd iv <= A) ->
                   (A + n <= A2 + 16 \/ A2 + 16 + oc <= A) -> A + n <= ac_lo F ->
                   disjoint_from ((strm_ivls L pv ds ++ [(A2 + 16, A2 + 16 + oc)]) ++ [(ac_lo F, ac_sp F)]) A n).
    { intros A n Pq FPq FPA FO FS. apply PA_refileOG.disjoint_of_forallG. apply Forall_app. split; [apply Forall_app; split|].
      - eapply Forall_impl; [| exact FPq]. exact FPA.
      - constructor; [cbn [fst snd]; clear - FO; lia| constructor].
      - constructor; [cbn [fst snd]; clear - FS; lia| constructor]. }
    (* the statics block (image) apart from the call's write set *)
    assert (DST : forall k, 0 <= k -> k + 8 <= 88 -> disjoint_from ((strm_ivls L pv ds ++ [(A2 + 16, A2 + 16 + oc)]) ++ [(ac_lo F, ac_sp F)]) (PDSL_STATICS + 8 + k) 8).
    { intros k K0 K8. apply (DW _ _ _ SIV).
      - intros [l h] (X1 & X2 & X3). cbn [fst snd] in X3 |- *. clear - X3 K0 K8. unfold PDSL_STATICS. lia.
      - clear - W5 OCR K0 K8. unfold PDSL_STATICS. lia.
      - clear - AL CE K0 K8. unfold PDSL_STATICS. lia. }
    assert (DST32 : disjoint_from ((strm_ivls L pv ds ++ [(A2 + 16, A2 + 16 + oc)]) ++ [(ac_lo F, ac_sp F)]) (PDSL_STATICS + 8) 32).
    { apply (DW _ _ _ SIV).
      - intros [l h] (X1 & X2 & X3). cbn [fst snd] in X3 |- *. clear - X3. unfold PDSL_STATICS. lia.
      - clear - W5 OCR. unfold PDSL_STATICS. lia.
      - clear - AL CE. unfold PDSL_STATICS. lia. }
    assert (SCRQ : scratch_ok mQ d LA).
    { rewrite ELA. eapply (scratch_ok_out4 m mQ d LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 _ oc (to_bytes (zr_output zr)) junk');
        [ exact T1 | exact T2 | exact T3 | exact T4 | exact SCC | exact J1 | exact J2 | exact J3 | clear - OCR; lia | exact MUQ | exact WMQ
        | exact DST32
        | apply (DW _ _ _ SA1); [intros [l h] X; cbn [fst snd] in X |- *; clear - X; lia| clear - SB12 OCR; lia| clear - Q4a CE; lia]
        | apply (DW _ _ _ SA3); [intros [l h] X; cbn [fst snd] in X |- *; clear - X; lia| clear - SB23 OCR; lia| clear - U4a CE; lia]
        | apply (DW _ _ _ SA2); [intros [l h] X; cbn [fst snd] in X |- *; clear - X OCR; lia| clear - OCR; lia| clear - W4 CE; lia]
        | replace (length (to_bytes (zr_output zr))) with (length (zr_output zr)) by (unfold to_bytes; rewrite length_map; reflexivity);
          exact OUTQ
        | clear - OLEN; unfold to_bytes; rewrite length_map; unfold zlength in OLEN; lia ]. }
    clear SB12 SB23.
    (* ---- THE RE-FILE after the library call, at the SAME n (the inlined arm's sp and no frame) ---- *)
    pose proof (PA_refileOG.refile_def_outG srep_def srep_inf trep tfp srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame trep_fp
                  F d st m mQ c LA LBL HA errv slot z (zr_strm zr) ds ds' hnv pv
                  (strm_ivls L pv ds ++ [(A2 + 16, A2 + 16 + oc)]) [(A2 + 16, A2 + 16 + oc)] (ac_sp F) []
                  AOK V REL WF CH SCR HP LRX ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX DI SLT NTH PWSL
                  (incl_refl _)
                  ltac:(constructor; [exists (p2, A2, 16400); split; [apply TL; right; left; reflexivity| cbn; clear - OCR; lia]| constructor])
                  ltac:(clear - ALO; lia) (P_infO_lib.rw_cells_nil17 m (ac_sp F) ltac:(clear - SPR; lia)) ltac:(cbn; clear; lia)
                  MUQ WMQ MIQ STQ SREPQ EBLK
                  (ZtKeepD.dparams_gzhead _ _ _ _ _ _ _ ESP)
                  ltac:(intros D; apply (A_deffU.dho_used_on _ _ ds ds' D);
                        [ exact USED | exact HDRPQ
                        | exact (ZtKeepD.dparams_gzhead _ _ _ _ _ _ _ ESP)
                        | pose proof (ZdHdrpApiU.wr_params_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl strat) as WR;
                          rewrite ESP in WR; exact WR ])
                  SCRQ BAND BLKQ) as RF.
    cbv zeta in RF. destruct RF as (MCQ & _ & PRPQ & DIQ & _).
    (* ---- the statics' sc_out cell at mQ; the output's bytes ---- *)
    assert (SOQ : rw_cells psegs mQ (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact SOC| exact MUQ| exact WMQ|].
      change (Z.of_nat (cells_size [C8 (Z_to_bv 64 (A2 + 16))])) with 8.
      replace (PDSL_STATICS + 16) with (PDSL_STATICS + 8 + 8) by (clear; lia). apply DST; clear; lia. }
    assert (OUTB : bytes_at psegs mQ (A2 + 16) (to_bytes (zr_output zr))).
    { pose proof (proj1 (proj1 (rw_cells_app psegs mQ (A2 + 16) [_] [_]) OUTQ)) as O1.
      pose proof (rw_cells_bytes_at _ _ _ _ O1) as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
    (* ==== the post ==== *)
    apply evt_done. unfold dpar_postO. rewrite ESP. cbv beta iota.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fcQ, mQ.
    split; [reflexivity|]. split; [exact FRMQ|]. split; [exact RCR|]. split; [exact MCQ|]. split; [exact DIQ|].
    split; [exact CURQ|]. split; [exact OLEN|]. split; [exact OBY|]. split; [exact OUTB|]. split; [exact SOQ| exact PRPQ].
  Qed.

  (** THE SITE (revision 3, md5         ,            the two     premises in the core's places) at the concrete instance *)
  Theorem deflateParams_siteO_r2_proof : deflateParams_siteO_r2_stmt LIB hpP.
  Proof. exact deflateParams_siteO_r2_core. Qed.
End DparSiteProof.
