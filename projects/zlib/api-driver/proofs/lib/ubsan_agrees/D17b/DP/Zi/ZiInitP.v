(* mmap-port            (the team     's        move and        order, option (a), on env14 / set-16): ZI_INIT__P, plain
(* reloc_lits: moved to the unpatched link (          ) *)
   arm 14's inflateInit_ contract (ZiStmt2DP.inflateInit__stmtP, with             's        block premise) on the concrete
   srep_infP (ZiRepP). The walk: the prologue's checks and frame, the zalloc hook (HookRawP), the denied branch
   (Z_MEM_ERROR, the z_stream as it was), the granted branch's stores and        's inflateReset2 run (H_ir2RunP), the
   epilogue. The twin of the model's state reads the grant's own bytes ([init_st (bor body) b],             's
   ZdInitCellU pattern); [seq_init] makes it SEQ to the G0 state. NEW.
                    , zlib 1.4 (the walk re-read against the plain 1.4 image, AddrP.f_inflateInit_ = longest_match+0x144, 344
   bytes;                P inflateInit_): the lemmas and the post are DU/Zi/ZiInitU's 1.4 text under the name map the
   two 1.3.1 twins show (                ). What is the plain build's own: the checks and the two hook tests come
   BEFORE the frame; the zalloc hook returns to + 0x60; **the memset zeroes [S + 8, S + 7176) only** (a0 = state + 8,
   a2 = 7 << 10 = 7168; + 0x78, back at + 0x7c), the strm cell at S is stored right after it, so [init_rep] takes the
   zero block at S + 8 and the strm cell comes from the grant's first 8 bytes; `jal inflateReset` returns to + 0xc4
   (H_ir2RunP.ir_run_keep); the epilogue ends `mv a0,a3 ; ret`. The model reads the zero oracle and the twin is the
   model's own state ([init_st (fun _ => 0) b]). The statement is unchanged. *)
(*                      (      G10, r2): decimal addresses: 17 literal(s) of r2a held an 11-15 code or data address in DECIMAL, which       's rs2 relabel
   (hex only) left unchanged;                           wrote them by rs2's own map (11-15 twin -> r2 twin, same
   file, name and size; offset kept): 4 as symaddr ((SymR2P.s_<sym> + 0x<off>)%Z) (AddrP form first, SymR2P since rs5 added the symbols), 13 as symaddr ((SymR2P.s_<sym> + 0x<off>)%Z). *)
(*           decmap: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require SymR2P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool FMapPositive.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP ZRepP RMalloc_ifaceP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import HookRawP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import HookP ZiStmtDP ZiStmt2DP.   (*      HookP ZiStmtDP ZiStmt2DP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiInitCellP H_reset2P H_ir2RunP H_uwrunP ZiReset2KitP HookRawPProof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiInitP () := KReplay.lz_vm "##MNI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib4Step8rw_cellsC:!slU4D17b2DP5DPImg5psegsK!uD;4list02I!t|Z5Cells4cell00K!skf1C!xq@7Z_to_bv!xt>Z01!udB1C56Stdlib6ZArith6BinInt1Z3add!t%@2!uZg!z?H1!t8g5!v$<3nat!tW/!sE71C;!z<]2Zi7ZiInitP2zbC<!sp]3Tr22Sp8ZiStmtDPBP_FA_ZALLOC_HOOK''!t,oA!t,%FREE!t+'!vD15Logic3iffI!s?8and00!yy<6of_natC!xL`5csize!tf,7Classes9Morphisms5flip2!sH-Program6Basics4impl!sf?Iiff_flip_impl_subrelation!y'b>ZiCopyWalkPLem>!#5@&_cons2!ta?NReflexive_partial_app_m!sF&!sa?:respectful!v1=flip!sk?B!u{-_proper!sU5>!sU+_Prop@and_iff!tt+!#4I<unit01!tO?F!tO/!uH8!sY4@!sY1f!sS@Fr!w#,!uU$_proxy!y=@!sY,!sc0!s\7?R!yX'!s6%=iff_!xB+I4!|?&9micromega:ZM!s1';!|T%!z,$!#<h-!#8-70K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKindI!x}A!t\=4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op201!v8<8B!u&&C!y%@CZ!sT$Checker_sound!|l2!#77$2eq01!w/=bool!#E,-!sF81I!t$;0!ttA=!tt0C!z9<4find!#9_76eq_i!uQ:3and01!#9BZ7InitMem?!#7&'recast!tU,5Lists7ListDef6repeat!vi<3nat!}S4!tw%4True!w+4!sB/1!#;X`8!u7%wf!sma;!sm%bytes!spa:!sp%size!#@+nDfresh_zstream!w}%'".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
(*               speed,      step 1 (as in ZiCopyViewP / ZiCopyTailP) *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** ** the fresh z_stream (dsl.c's new_stream), field by field *)
Definition zb (n : nat) : list byte := repeat (Z_to_bv 8 0) n.

Lemma fresh_split : forall (m : mem) pv, rw_cells psegs m pv fresh_zstream_cells' ->
  rw_cells psegs m pv [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 P_FA_ZALLOC_HOOK'')] /\ rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 P_FA_ZFREE_HOOK'')]
  /\ rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 104) [C8 (Z_to_bv 64 0)].
Proof.
  intros m pv H. unfold fresh_zstream_cells' in H.
  rewrite !rw_cells_cons2 in H. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in H.
  destruct H as (H64 & HZA & HZF & HOP & H24).
  apply (recast_CB m pv 64 _ [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (zb 4); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
                              C4 (Z_to_bv 64 0); CB 4 (zb 4); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]) in H64;
    [| cbn; repeat split; reflexivity| reflexivity| reflexivity].
  apply (recast_CB m (pv + 64 + 8 + 8 + 8) 24 _ [C4 (Z_to_bv 64 0); CB 4 (zb 4); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]) in H24;
    [| cbn; repeat split; reflexivity| reflexivity| reflexivity].
  rewrite !rw_cells_cons2 in H64. rewrite !rw_cells_cons2 in H24. cbn [csize] in H64, H24.
  repeat match goal with
  | H : context [Z.of_nat ?n] |- _ => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in H
  end.
  destruct H64 as (C0 & C8' & C12 & C16 & C24 & C32 & C36 & C40 & C48 & C56).
  destruct H24 as (C88 & C92 & C96 & C104).
  repeat match goal with
  | H : rw_cells _ _ (?a + ?x + ?y) _ |- _ =>
      is_Zlit x; is_Zlit y; let v := eval vm_compute in (x + y) in replace (a + x + y) with (a + v) in H by lia
  end.
  repeat match goal with |- rw_cells _ _ _ _ /\ _ => split; [assumption|] end; assumption.
Qed.

(** and back, for a call that leaves it as it was *)
Lemma fresh_join : forall (m : mem) pv,
  rw_cells psegs m pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 12) [CB 4 (zb 4)] -> rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 36) [CB 4 (zb 4)] -> rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 P_FA_ZALLOC_HOOK'')] -> rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 P_FA_ZFREE_HOOK'')] ->
  rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 92) [CB 4 (zb 4)] -> rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m (pv + 104) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m pv fresh_zstream_cells'.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiInitP ()) [] "#${Zp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q!sJ%:O1S1;O1pB1000g002]S1<g003;S1=g004AS1>f1f0g005IS1?g005iS1@g006nS1Ag0083S1BQ19g008YS1CO2S1DO1S1Eg0097S1FQ1@O1O3S1GO4Q1=Q1>f2g009WS1Hf1g00:4S1I!tb&JO2Q1?Q!t1$:RQ!sq%KQ!sl-L!sl+3Q1Hf2Q1I!v%+;WS1MQ!v+'NO1S1OO1S1P!s|-<<S1Qg00=AS1RQ!s%'g00=`O1!s$%S1Sg00>?Q1SO1O2S1T!tO/U!tO+4Q1Hf3!tO$!w6$VO2Q!u\-5Q1Hf4!tn'!tW$WO1S1X!sM16Q1Hf5!sM$!ww$YO2Q!u\-7Q1Hf6!u\+Q1MQ14!tv'ZO1S1[O2Q!td-8Q1Hf7!sW-!sZ%2!v6+\!sd']O1S1^!t\19Q1Hf8!sd'!t~$_O1S1`!sM1:Q1Hf9!t34!wC'!vh,a!s^1;Q1Hf:!s^$!zW$b!w`'Q1AQ!y_'?IO2O1S1c!w=/d!sj+<Q1Hf;!tJ'Z!t6%e!so7@h!so%f!so/g!so+=Q1Hf<!so']!so%h!u#1>Q1Hf=!u_4\O1S1i!u],j!w{1?Q1Hf>!w{1!sT-k!wx1@Q1Hf?!sT'_!sJ%l!tV1AQ1Hf@!tV4N!w2/m!sY&g00BFS1n!sa&BfA!v9'E!s/'K!s/'T!sA4!sJJGO3S1oO3S1pO3S1qO3S1rO3S1sO3S1tO3S1uO3S1vO3S1wO4S1xg00B_S1y!tf/GO4S1z!s8'Q1HfAg00C:S1{g00CZS1|Q1E!uV%}O2S1~Q1vO4S20O2O2g00D^S21p-0Q1np-0p-0g00E@S22f0f1O2i201ypB0120i211x!s1$1S23g00E^S2!v~'CfBQ1wO4Q!tm+!s8$GO4S25!s8'Q1HfBQ!tV$26!tV&7O2f0O7i225lemma!t/$2g00FTS28!u[%E!vk$uO5Q1nQ20!t2,BQ1~!yN$S29!uz-!s<${Q1|Q1K!uq$2:O2S2;Q1uO4S2<!uq&H1S2=!uk%p-0i231BpB1123Q1ng00HlS2>!sB%!s7%IS!sS+Q22O4S2?O4S2@Q1yg00J1!sD+!sl%!#8f$Q!sj'!s>%000!u;$!t#,Q1nO4S2A!vZ$g00J`S2B!s\2!tb%Q2@!z[$KRS2Cg00L2S2D!sM6!t{$Le!t,%O2S2EQ2AQ2@Q!sT'!sK%Q2E!s+$?Q!xo'Q23Q24O4O8O8O7S2FQ25g00MRS2G!u|+NE!s1+O;O3S2HQ25O4S2IQ27!xm-Q26!wa&J!xn-Q26Q!wT%K!wT&LO2S2Mf0O;!xi%Q28!xF&K!|I$t!xe&<!xe/2;!~_$S2N!xe/2;!xe'T!xe%OO2S2PQ1tO4S2QO2O2Q!x`-!vw/Q1yQ!uf$Q2IQ2M!s5$J!uD0K!t@&R!uD0KQ!t3%S!t3&TO2S2UO2S2V!t9:A!t&$BQ2JQ!vt'Q2HQ2JO4S2WQ2LQ2Uf0O;!v-12;!v'$EQ1s!v-&Q!v-0P!|z&X!v-0P!|{&YQ1sO4S2Z!uyMV!uy,2R!v#0S!t9&[!v#0S!t9&\!t9&]O2S2^O2S2_O2S2`!v+FWQ2UQ2_!sPCR!vV1RO4S2aQ2TQ2^!vV%!vX2P!vU$EQ1r!vX&Z!vX0Y!uE&b!vX0Y!uE&cQ1rO4S2d!vXM`!vX32[!v^0\!t?&e!v^0\!t?&f!t?&gO2S2hO2S2iO2S2jO2S2k!vcI_Q2j!vcFaQ2^Q2i!sPC[!w51[O4S2lQ2]Q2h!w5'!w72Y!#7X&q!w7&d!w70c!~u&m!w70c!~u&nQ1qO4S2o!w7Mk!w792e!w=0f!tE&p!w=0f!tE&q!tE&rO2S2sO2S2tO2S2uO2S2vO2S2w!wBIjQ2v!wBIiQ2u!wBFlQ2hQ2t!sPCe!wl1eO4S2xQ2gQ2s!wl,!wn2c!#6a&p!wn&o!wn0n!#5G%y!wn0n!#5G%zQ1pO4S2{!wnMw!wn?2p!wt0q!tK&|!wt0q!tK&}!tK&~O2S30O2S31O2S32O2S33O2S34O2S35!wyIvQ34!wyIuQ33!wyItQ32!wyFxQ2sQ31!sPCp!xK1pO4S36Q2rQ30!xK/!xM2n!#9$&o!xM&{!xM0z!#45$37!xM0z!#45$38Q1oO4S39!xML35!xME2|!xS0}!tQ&:!xS0}!tQ&;!tQ&<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3C!xXH34Q3B!xXH33Q3A!xXH32Q3@!xXH31Q3?!xXE36Q30Q3>!sPC|!y&1|O4S3DQ2~Q3=!y&1!y+2z!#;T&G!y+%39!y+/38!#MK-!y%$38!wV$!s>$O2S3E!x~KC!x~K3:!y+/3;!tQ/!y%$3;!tQ1FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2!x}IBQ3L!x}IAQ3K!x}I@Q3J!x}I?Q3I!x}I>Q3H!x}E3DQ3=Q3G!sPB3:!yO03:O4Q3<Q3F!yL3!yN138!yN'!#U`%5Q1<Q1Fg00OkS3MO1g00PWS3NQ!s3&Q7Q1<f1O2S3Og00QUS3PQ1<!sB$R3S3Qg00RWS3R!s;'SBS3Sg00SaS3TQ3Tg00TAS3Ug00TaS3VQ1<g00ULS3W!s1&o!tR$3O2S3Xg00VRS3Y!s9$PO2O3S3Zg00W5S3[Q!sY$!s+'XQ!sM&!yJ$\O3!s6'IQ14O1S3]O2S3^O3O4Q2CO7g00W\Q!tw&Q3UO2S3_g00X>f0f2g00Y0S3`g00YJS3ag00YjS3bO2g00ZJS3cQ!s;$Zdf0f2O2Q3bO3dg00[P!tC$Cf1O3O4S3di244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!wm$7!uP$c!sx$Hf0!uy$S3eQ1H!s6&!ub$fQ!uR%gO3!y1$7f0fBO1i287__arith!t%$8!sp,A!sp$!sm&A!sm$!sj$O3g00[oS3h!sO&B!tA&i!s6$!~,'DfC!~+&!s8+Q1HfC!so%!#[8$!sR,0!#Zt%!sR00!u&&j!so6Q3j!uP&k!sD8k!sD&l!t93!sD$l!t$&m!tE6Q3m!sD&n!t$8n!t$&o!#4[-!sA%o!uS&GO4O2!s$3i291z!wx$9!|O%!|=$Q!|E&Q3OQ!|4&Q3Q!z1,SQ!{x$Q3UQ!{n$!{04V!{W%pQ!{R,ZQ!{%-Q3_Q3d!yo%!yc%!yZ%!yR9VO2S3q!uC$e!x\&!yE+CO1!y:3B!sX$!sU$i!sU&Q!y-+C!su&r!y-0EfD!vu2EQ1HfD!y-7!s@'P!#a+'!sl,0!sl43f!t#6!s<$!wv$s!t'6Q3s!xZ&t!t/3!sD$t!sD&u!t$8u!t$&v!xx/!sA%v!xx?!xsuX!xs%w!xs-pQ3\!xsZXO2S3x!u>$q!u>$!xs-D!xs5C!sX$!sU$r!sU&!xs,D!su&y!xs0FfE!vp2FQ1HfE!xs7!s@'!xs5!s@'!#mT+!t-,!y5%S3z!sU/3f!t&43g!s{6Q3g!xg&{!tu6Q3{!xg&|!xg/!sA%|!xg~!xg6Y!xg%}!xg-w!xg]YO2S3~!u>$x!xg3E!xg5D!sX$!sU$y!xg4E!su%40!xg0GfF!vp2GQ1HfF!xg7!s@'!xg5!s@'!xg5!s@'X!s@5f0!t-43j!t#6Q3j!xk%41!t'6Q41!xk%4!#m{/!sA%2!xk~!xk6[!xk$43!xk-}!#8I\[O2S44!uw$~!#8I2F!xk5E!sX$!um$0!#8I3F!su&5!xk0HfG!vp2HQ1!s;$!xk5!s@'!xk5!s@'!xk5!s@'X!s@<Y!t65!#?a3!#?A$!se2!#?L'!s6'l!xT~!xT1^!xT%6!xT,43!xT]^O2S47!w}$4!xT3G!xT5F!sX$!sU$5!xT4G!su&8!xT0IfH!v]2IQ1HfH!xT7!s@'!xT5!s@'!xT5!s@'X!s@<Y!t6<[!t65!#8x&4!#Rl,I!#?2+!s6's!x^~!x^1`!x^%:!x^-6!#7y\`O2S4;!x/$7!#7y2H!x^5G!sX$!sU$8!#7y3H!su&<!x^0JfI!v`&=!s;-Q1HfI!xa,S4>!sC5!xd'S4?!sC5!xg'S4@!sC5!xj'S4A!sC5!xm'S4B!sC5!xp'S4C!sC5!$'X&S4D!uV/0!xz/J!y2'!xz~!xz+a!wG%!xw+:!xw]a!xE&;!xt3I!xt5H!sU,<!xt4I!sC$S4E!xt0KfJ!}D2KQ1HfJ!~T7!s@'!~T5!s@'!~T5!s@'X!s@<Y!t6<[!t6<^!st<!$1+1K!xs&!xc;g00\KS4FQ!{k%!{T%!{=%!z~%!zg%!zP%!z9%!yz0!vw&!|m$!#;k$S4H!sC+4!#GT$S4IO2S4JO2S4KO2S4LO2S4MO2S4NO2S4OO2S4PO2fHQ4FQ4>Q4PfG!s1$?Q4OfF!s1$@Q4NfE!s1$AQ4MfD!s1$BQ4LfC!s1$CQ4KfB!s1$DQ4JfA!s1$HQ4If@f?O4!s$3!y=$!#=Z$f0O6i2:1H!yg$:Q!#V:$H!w-&!sG&!sB0G!wd%3]!sB6F!xB%!sB8E!xx&!sz7D!yV&!sB7C!z4%!sz8B!zj%!sB3yQ1zQ1yQ29!s+$N!s+$X!s+$b!s+$m!s+$yQ1yQ37Q3E!y83e!yK5Q1xQ!$3+'!$/C&jO2S4Q!$2b6oO3S4RO3S4SO4S4T!yO,CQ4Q!#5C%U!su-Q4Q!#u4$4VQ4RO4S4W!tE$!$'u0!sW&!#Z6&!tN$XQ4S!{v/DQ4X!t/&Y!sV-Q4X!t/&Z!t/&[!$1D$!{u$2Q28!ti&!#sm$!#nF%4W!u00V!#70%\!u00V!#rH$4]!#ls$4^O!#nFD4Y!#ca/4YO4S4_Q4[!u?0Z!t>&`!u?0Z!t>&a!t>&bO2S4c!$,l0!t{%T!#j\-4^!uB0]!#34-!u?%]!#i1/4d!u<G4_Q4cQ1yQ4`!u10a!t,/!u-%a!t,1e!#irC4`!vC1`O4Q4bQ4e!$,J2!uE%!#fr6!#:thk!#@p$fQ!#eu;j!sH%g!#Ff\kO2S4hQ!#d3'!{C$i!#]iHk!#;B%Q!#]i6!t#$j!#;B/!#]=&!t2$k!#\U2!#K#3E!#K#+!s6'k!#9S,!#?+tl!vl%l!#?/,f!vx]lO2S4m!v?$h!vn3!#[d8l!vn&j!vn4D!su&n!vn0!#Zv&!$Ca&S4o!sC5!$CP&S4pQ1yQ3!$@X&F!#B~0!vlum!#Br1l!#Br\m!v7&m!#Br2!#Yc8!sU'n!#Br3E!sC$S4q!vf0!#X[&jO!#YQ:kO!#YQ:!$G'1G!#A6/!vs&4FQ!w`%4p!wf5!xF$r!#@F%s!sC+4q!s9&tO2S4uO2f7!sn$pQ4uf6!s1$sQ4tf5f!#?E-r!#>$;k!#=d74X!#=]54U!s+$\Q4dO!#=,+Q4Tg00\fS4vQ1!#nu%w!#<j&QQ!$Q`,!s%~!s%rS!$Kb+!s$AS4w!sKE!s$QS4xg00^6S4yQ1;Q1BQ1:Q1CO2S4zQ4xO3O2S4{!$O},4|f1Q4FQ3cg00^US4}Q4x!sP$g00_4S4~Q3`Q!s<$O2g00_PS50O4g00_lS51Q4|O1eQ3`Q3NQ1;O1S52g00a3S53Q1wO1O2!sf%g00b=S54!s;&O!$Im&DfCQ4|O4Q!xo%EQ4kQ4S!xp,4wQ!uA%4zQ4w!u6$55!u6-56!u6'!ts$w!sK$Q!u+,wO2Q50O4Q51Q56!tz&52Q53Q4S!tm,Q54!s6&!th+!tY$56O4!#DZ+Ff!$Op&4{!tq'c!s/'f!$P3+56O3S57O3S58O3S59O3S5:!~G/FfE!um$S5;!}p2{Q1|Q4{!x;$5<O2S5=Q59O4S5>!#Ds<GfFQ!t/1GfF!t/&?!#3b0!sz%@!sz&A!#Df2!tg${Q1cQ58!#BI$5!#V:,FQ5=Q1dO4S5B!u--!s<$!$I7$c!u/%CO2S5DQ58O4S5E!#DrE5?!#AU/5?O4S5FQ5!#V`,GQ5@!tK&G!uJ-Q5@Q!t>%H!t>&IO2S5J!#Dr0!u0%cQ1fQ57!uO&E!uO0DQ1gO4S5K!uO0D!uO'f!uO%LO2S5MQ57O4S5N!uOI5FQ5JQ1yQ5G!uD0H!t@&O!uD0HQ!t3%P!t3&QO2S5RO2S5S!#E9A5G!vb1GO4S5TQ5IQ5R!#E<2!ug%f!zl&!v-%N!v-0M!#9x-!v'%M!#Fs$56O4O2S5U!usKS!us,5O!uy0P!#;,/!t3$P!t31VO2S5W!#H,C5GQ5TQ5RQ5W!sPCO!vD1OO4Q5QQ5V!$KK4!u|%EQ!#3x,!#HYoeO2O3S5X!#HY<b!#?P$!#@qZeO2S5Y!#HV+b!#TH%!#msCeO!$,R&E!s\/!#mz/!t'$Z!#A&/HfG!#7t$!s8,Q!#Vf$!sj$d!s@0f0!{f$!sR/!#fw0HQ3s!xv&!#D}zh!wH%[!wH,5X!w5]hO2S5\!{+$Y!w-3!#lM8h!w-%5Z!w#4G!su&]!w#0IfH!#7}%!#R_,!#j~&!w&'S5_!sC5!x@$gO4S5`Q1yQ4!#;,&IQ3f!w'r4g!vm-[!vmW4i!v4$\!vc3!#jR8j!vc&]!vc4H!#O}$5a!vc0JfI!zd2!#a8&!zd5!s@'!v]'!s@5!$jW1Jf0!vm74FQ!wy%!wb%5`!wh5!x]$b!#Ho$5c!sC+5a!sv$S5dO2S5!}'$fO2f4!sy$_Q5ff=!s1$`Q5ef<!s1$cQ5df;f3!#a[-5b!#a:;eO!#`>9F!~Z,!#IC05;!s+$B!s+$KQ5U!ub%!#_R'!u3&FfEg00cFO4ei2;3B!xc&;i2<3B6!s3%<i2=3H!s@&=i2>3H!s@&>i2?4C104!va$?i2@3C9!yA%@i2A3C9!v{%Ai2B3C88!s3$Bi2C3COP!s3$Ci2D3CZF!s3$Di2E3CZA!s3$Ei2F3C5!st%Fi2G3C4!sg%Gi2H3C40!s3$Hi2I3C3!sM%Ii2J3C3!tC%Ji2K3C2!tj%Ki2L3C1!sM%Li2M3C1!sM%Mi2N3C8'!s3$Ni2O2C!t$%Oi2P2pv!s2$Pi2Q1m!s1$Qo").
Qed.

(** ** the fresh grant's bytes: a slice of them, and any 8 / 4 bytes read as one cell *)
Lemma piece_cb : forall (m : mem) A (b : list byte) (o n : nat), rw_cells psegs m A [CB (length b) b] ->
  (o + n <= length b)%nat -> rw_cells psegs m (A + Z.of_nat o) [CB n (ZiInitCellP.sl b o n)].
Proof. intros m A b o n H L. destruct (H_uwrunP.cb_split3P m A b o n H L) as (_ & H2 & _). exact H2. Qed.

Lemma cells4_val : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_size cs = 4%nat ->
  rw_cells psegs m A [C4 (Z_to_bv 64 (bytes_le_to_Z (cells_bytes cs)))].
Proof.
  intros m A cs H Sz. pose proof H as [[W _] _].
  eapply rw_cells_recast; [exact H| cbn; tauto| |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z_to_le_bytes_mod by (cbn; lia).
    rewrite <- (cells_bytes_length cs W) in Sz. rewrite <- Sz. apply ZiInitCellP.le_roundtrip.
  - cbn [cells_size csize]. rewrite Sz. reflexivity.
Qed.

Lemma cells8_c8 : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_size cs = 8%nat -> exists v, rw_cells psegs m A [C8 v].
Proof.
  intros m A cs H Sz. pose proof H as [[W _] _].
  exists (Z_to_bv 64 (bytes_le_to_Z (cells_bytes cs))).
  eapply rw_cells_recast; [exact H| cbn; tauto| |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z_to_le_bytes_mod by (cbn; lia).
    rewrite <- (cells_bytes_length cs W) in Sz. rewrite <- Sz. apply ZiInitCellP.le_roundtrip.
  - cbn [cells_size csize]. rewrite Sz. reflexivity.
Qed.

Lemma cells4_c4 : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_size cs = 4%nat -> exists v, rw_cells psegs m A [C4 v].
Proof.
  intros m A cs H Sz. pose proof H as [[W _] _].
  exists (Z_to_bv 64 (bytes_le_to_Z (cells_bytes cs))).
  eapply rw_cells_recast; [exact H| cbn; tauto| |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z_to_le_bytes_mod by (cbn; lia).
    rewrite <- (cells_bytes_length cs W) in Sz. rewrite <- Sz. apply ZiInitCellP.le_roundtrip.
  - cbn [cells_size csize]. rewrite Sz. reflexivity.
Qed.

(** the same with the value (cells4_val's 8-byte twin) *)
Lemma cells8_val : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_size cs = 8%nat ->
  rw_cells psegs m A [C8 (Z_to_bv 64 (bytes_le_to_Z (cells_bytes cs)))].
Proof.
  intros m A cs H Sz. pose proof H as [[W _] _].
  eapply rw_cells_recast; [exact H| cbn; tauto| |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z_to_le_bytes_mod by (cbn; lia).
    rewrite <- (cells_bytes_length cs W) in Sz. rewrite <- Sz. apply ZiInitCellP.le_roundtrip.
  - cbn [cells_size csize]. rewrite Sz. reflexivity.
Qed.

(** a 4-byte cell holds its value's low 32 bits only *)
Lemma c4_low : forall (m : mem) A v w, rw_cells psegs m A [C4 (Z_to_bv 64 v)] -> v mod 2^32 = w mod 2^32 ->
  rw_cells psegs m A [C4 (Z_to_bv 64 w)].
Proof.
  intros m A v w H E. eapply rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r, !CellBridge.le4_Z_to_bv.
  rewrite <- (Z_to_le_bytes_mod 4 w 32), <- (Z_to_le_bytes_mod 4 v 32) by (cbn; lia).
  rewrite E. reflexivity.
Qed.

(** ** zlib 1.4: inflateInit_ zeroes the state (zmemzero), so the grant's bytes are never read. A zero block's byte
    oracle is 0 everywhere *)
Lemma nth_zb : forall n k, nth k (zb n) (Z_to_bv 8 0) = Z_to_bv 8 0.
Proof. unfold zb. induction n as [|n IH]; intros [|k]; cbn [repeat nth]; first [reflexivity| apply IH]. Qed.

Lemma bor_zb : forall n a, ZiInitCellP.bor (zb n) a = 0.
Proof. intros n a. unfold ZiInitCellP.bor. destruct (_ && _); [rewrite nth_zb; reflexivity| reflexivity]. Qed.

Lemma u16_zb : forall n base i, init_u16 (ZiInitCellP.bor (zb n)) base i = 0.
Proof. intros n base i. unfold init_u16. rewrite !bor_zb. reflexivity. Qed.
Lemma u32_zb : forall n base i, init_u32 (ZiInitCellP.bor (zb n)) base i = 0.
Proof. intros n base i. unfold init_u32. rewrite !u16_zb. reflexivity. Qed.
Lemma u64_zb : forall n base i, init_u64 (ZiInitCellP.bor (zb n)) base i = 0.
Proof. intros n base i. unfold init_u64. rewrite !u32_zb. reflexivity. Qed.

(** the model: inflateReset2(strm, 15) on a state with a valid mode and no window is pure: zlib 1.4's four stores
    (wrap, reqwrap := 5; wbits, reqbits := 15), then inflateReset *)
Lemma ir2_init_m : forall {St : Type} (hooks : zhooks St) (s : inflate_state) (z : zstrm) (g : St),
  Inflate.inflateStateCheck s = false -> is_window_blk s = None ->
  Inflate.inflateReset2 ivar_16 hooks s z DEF_WBITS g
  = Prog.MRet (Inflate.inflateReset ivar_16 (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s 5) 5) 15) 15) z, g).
Proof.
  intros St hooks s z g CK WB. unfold Inflate.inflateReset2. rewrite CK. rewrite WB. reflexivity.
Qed.

(** ** the state inflateInit_ leaves: the oracle's fresh state (zlib 1.4's model reads the ZERO oracle), no window,
    HEAD, then inflateReset2(15)'s pure part *)
Definition init_pre (g : Z -> Z) (b : Prog.blk) : inflate_state :=
  iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap
    (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) g b) None) (arr_make 0 0)) HEAD) 5) 5) 15) 15.
Definition init_st (g : Z -> Z) (b : Prog.blk) : inflate_state := fst (fst (Inflate.inflateReset ivar_16 (init_pre g b) zstrm0)).

(** inflateReset's state does not read the z_stream *)
Lemma reset_fst : forall s z z', fst (fst (Inflate.inflateReset ivar_16 s z)) = fst (fst (Inflate.inflateReset ivar_16 s z')).
Proof.
  intros s z z'. unfold Inflate.inflateReset, Inflate.inflateResetKeep.
  destruct (Inflate.inflateStateCheck s); [reflexivity|].
  destruct (Inflate.inflateStateCheck _); reflexivity.
Qed.

(** inflateReset on inflateInit2_'s state: init_st, the stream's totals and msg cleared and adler = wrap & 1, Z_OK; over
    an abstract oracle *)
Lemma reset_init : forall g b, Inflate.inflateReset ivar_16 (init_pre g b) (zs_set_msg MSG_NULL zstrm0)
  = (init_st g b, mkZS 0 0 1 0 MSG_NULL, Z_OK).
Proof.
  intros g b. unfold init_st. rewrite (reset_fst (init_pre g b) zstrm0 (zs_set_msg MSG_NULL zstrm0)).
  unfold init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity.
Qed.

(** two oracles give SEQ-equal states: every core field is set, and HEAD reads no other *)
Lemma seq_init : forall g g' b, InflateIeq.SEQ (init_st g b) (init_st g' b).
Proof.
  intros g g' b. unfold init_st, init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn.
  unfold InflateIeq.SEQ, InflateIeq.SEQX. cbn.
  repeat split; try reflexivity; try discriminate; try (intros; discriminate); try (intros; lia).
Qed.

(** the fields the post reads: the grant's id, no window, no header, an empty window *)
Lemma init_st_self : forall g b, is_self_blk (init_st g b) = b.
Proof. intros g b. unfold init_st, init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st_wblk : forall g b, is_window_blk (init_st g b) = None.
Proof. intros g b. unfold init_st, init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st_head : forall g b, is_head (init_st g b) = 0.
Proof. intros g b. unfold init_st, init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st_wsize : forall g b, is_wsize (init_st g b) = 0.
Proof. intros g b. unfold init_st, init_pre, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.

(** ** the oracle's readers: ranges, shifts, and the arrays it builds *)
Lemma wrap8_rng : forall x, 0 <= wrap8 x < 256.
Proof. intros x. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.

Lemma u16_rng : forall g base i, 0 <= init_u16 g base i < 2^16.
Proof.
  intros g base i. unfold init_u16.
  pose proof (wrap8_rng (g (base + 2 * i))). pose proof (wrap8_rng (g (base + 2 * i + 1))). lia.
Qed.

Lemma u32_rng : forall g base i, 0 <= init_u32 g base i < 2^32.
Proof.
  intros g base i. unfold init_u32.
  pose proof (u16_rng g base (2 * i)). pose proof (u16_rng g base (2 * i + 1)). lia.
Qed.

Lemma u64_rng : forall g base i, 0 <= init_u64 g base i < 2^64.
Proof.
  intros g base i. unfold init_u64.
  pose proof (u32_rng g base (2 * i)). pose proof (u32_rng g base (2 * i + 1)). lia.
Qed.

Lemma u16_shift : forall g base i, init_u16 g base i = init_u16 g (base + 2 * i) 0.
Proof.
  intros g base i. unfold init_u16.
  replace (base + 2 * i + 2 * 0) with (base + 2 * i) by lia. replace (base + 2 * i + 2 * 0 + 1) with (base + 2 * i + 1) by lia.
  reflexivity.
Qed.

Lemma u32_shift : forall g base i, init_u32 g base i = init_u32 g (base + 4 * i) 0.
Proof.
  intros g base i. unfold init_u32, init_u16.
  replace (base + 4 * i + 2 * (2 * 0)) with (base + 2 * (2 * i)) by lia.
  replace (base + 4 * i + 2 * (2 * 0) + 1) with (base + 2 * (2 * i) + 1) by lia.
  replace (base + 4 * i + 2 * (2 * 0 + 1)) with (base + 2 * (2 * i + 1)) by lia.
  replace (base + 4 * i + 2 * (2 * 0 + 1) + 1) with (base + 2 * (2 * i + 1) + 1) by lia.
  reflexivity.
Qed.

Lemma arr_get_init : forall {A : Type} n (f : Z -> A) i, arr_get (arr_init n f) i = f i.
Proof. intros A n f i. unfold arr_get, arr_init. destruct (_ && _); [rewrite PositiveMap.gempty|]; reflexivity. Qed.

(** zlib 1.4's state after inflateInit_, field by field: the stores' values, zero elsewhere (the three arrays read the
    zero oracle), the requested pair (5, 15) *)
Definition ist0 (b : Prog.blk) : inflate_state :=
  mkIS HEAD 0 5 0 (-1) 32768 0 0 0 15 0 0 0 (arr_make 0 0) None 0 0 0 0 0 (CDyn 0) (CDyn 0) 0 0 0 0 0 0 0
       (iarr_u16_of (fun _ : Z => 0) 152 320) (iarr_u16_of (fun _ : Z => 0) 792 288) (iarr_u32_of (fun _ : Z => 0) 1368 1444)
       1 (-1) 0 b 5 15.
Lemma init_st_eq : forall b, init_st (fun _ : Z => 0) b = ist0 b.
Proof. intros b. reflexivity. Qed.

Lemma arr16_zero : forall off n i, arr_get (iarr_u16_of (fun _ : Z => 0) off n) i = 0.
Proof. intros off n i. unfold iarr_u16_of. rewrite arr_get_init. reflexivity. Qed.
Lemma arr32_zero : forall off n i, arr_get (iarr_u32_of (fun _ : Z => 0) off n) i = 0.
Proof. intros off n i. unfold iarr_u32_of. rewrite arr_get_init. reflexivity. Qed.

(** ** the twin's exact part after zlib 1.4's inflateInit_ (the twin IS the model's state: both read zeros): the
    written fields from their cells, every other field and the three arrays from the memset's zero bytes.
    [mb] is the memory right after the memset, [m'] the memory at the return. Cells as the 1.4 code leaves them:
    inflateReset's (H_ir2RunP.ir_new) and inflateInit_'s own (strm; reqwrap at S + 20; reqbits, wbits at S + 64).
    The PLAIN build's memset zeroes [S + 8, S + 7176) (the strm cell at S is stored after it): the zero block is at
    S + 8; every field read from it lies at S + 36 or above *)
Lemma init_rep : forall (mb m' : mem) S pv b,
  rw_cells psegs mb (S + 8) [CB 7168 (zb 7168)] ->
  (forall x, S + 36 <= x < S + 48 \/ S + 84 <= x < S + 96 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
             \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m' (wa x) = mb (wa x)) ->
  0 <= S -> S + 7176 <= 2^64 -> 0 <= pv < 2^64 ->
  rw_cells psegs m' S [C8 (Z_to_bv 64 pv)] -> rw_cells psegs m' (S + 8) [C8 (Z_to_bv 64 16180)] ->
  rw_cells psegs m' (S + 16) [C4 (Z_to_bv 64 5)] -> rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 5)] ->
  rw_cells psegs m' (S + 24) [C8 (Z_to_bv 64 18446744069414584320)] ->
  rw_cells psegs m' (S + 32) [C4 (Z_to_bv 64 32768)] ->
  rw_cells psegs m' (S + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 56) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 15)] -> rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 15)] ->
  rw_cells psegs m' (S + 72) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 96) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 104) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 120) [C8 (Z_to_bv 64 (S + 1384))] -> rw_cells psegs m' (S + 128) [C8 (Z_to_bv 64 (S + 1384))] ->
  rw_cells psegs m' (S + 160) [C8 (Z_to_bv 64 (S + 1384))] ->
  rw_cells psegs m' (S + 7160) [C8 (Z_to_bv 64 18446744069414584321)] ->
  IS6P.is6_scalars m' S (ISLayout.ISP pv 0) (iset_head (init_st (fun _ : Z => 0) b) 0)
  /\ IS6P.is6_arrays m' S (init_st (fun _ : Z => 0) b)
  /\ ZiRepP.isk_ranges (init_st (fun _ : Z => 0) b).
Proof.
  intros mb m' S pv b B AG S0 SH PVR C0 C8 C16 C20 C24 C32 C48 C56 C64 C68 C72 C80 C96 C104 C120 C128 C160 C7160.
  assert (LBD : length (zb 7168) = 7168%nat) by (unfold zb; apply repeat_length).
  assert (B' : rw_cells psegs mb (S + 8) [CB 7168 (ZiInitCellP.sl (zb 7168) 0 7168)]).
  { unfold ZiInitCellP.sl. rewrite skipn_O, firstn_all2 by (rewrite LBD; apply Nat.le_refl). exact B. }
  (* 7168 is a large nat literal (Nat.of_num_uint), opaque to lia: bound in Z, bridge to nat by hand *)
  assert (L0 : (0 + 7168 <= length (zb 7168))%nat) by (rewrite LBD; apply Nat.le_refl).
  assert (SZ : S + 8 + Z.of_nat (0 + 7168) <= 2^64) by (change (Z.of_nat (0 + 7168)) with 7168; lia).
  assert (NB : forall (f w : nat), Z.of_nat f + Z.of_nat w <= 7168 -> (f + w <= 0 + 7168)%nat).
  { intros f w H. apply Nat2Z.inj_le. rewrite !Nat2Z.inj_add. change (Z.of_nat 0 + Z.of_nat 7168) with 7168. exact H. }
  assert (S80 : 0 <= S + 8) by lia.
  (* an unwritten field: the memset's zero, unchanged since. First at the block's own base S + 8 (J*b), then at S *)
  assert (J4b : forall f, 0 <= f -> f + 4 <= 7168 -> (forall x, S + 8 + f <= x < S + 8 + f + 4 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + 8 + f) 4 0).
  { intros f F0 Hf Ag.
    assert (H : MemRel.cell psegs m' (S + 8 + f) 4 (init_u32 (ZiInitCellP.bor (zb 7168)) f 0)).
    { rewrite <- (Z2Nat.id f F0) in Hf, Ag |- *. eapply ZRepLawsP.cell_agree; [| exact Ag| lia| lia].
      eapply (ZiInitCellP.piece_u32 mb (S + 8) _ 0 7168 (zb 7168) (Z.to_nat f) B');
        [reflexivity| exact L0| lia| exact (NB (Z.to_nat f) 4%nat Hf)| exact S80| exact SZ]. }
    rewrite u32_zb in H. exact H. }
  assert (J8b : forall f, 0 <= f -> f + 8 <= 7168 -> (forall x, S + 8 + f <= x < S + 8 + f + 8 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + 8 + f) 8 0).
  { intros f F0 Hf Ag.
    assert (H : MemRel.cell psegs m' (S + 8 + f) 8 (init_u64 (ZiInitCellP.bor (zb 7168)) f 0)).
    { rewrite <- (Z2Nat.id f F0) in Hf, Ag |- *. eapply ZRepLawsP.cell_agree; [| exact Ag| lia| lia].
      eapply (ZiInitCellP.piece_u64 mb (S + 8) _ 0 7168 (zb 7168) (Z.to_nat f) B');
        [reflexivity| exact L0| lia| exact (NB (Z.to_nat f) 8%nat Hf)| exact S80| exact SZ]. }
    rewrite u64_zb in H. exact H. }
  assert (J2b : forall f, 0 <= f -> f + 2 <= 7168 -> (forall x, S + 8 + f <= x < S + 8 + f + 2 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + 8 + f) 2 0).
  { intros f F0 Hf Ag.
    assert (H : MemRel.cell psegs m' (S + 8 + f) 2 (init_u16 (ZiInitCellP.bor (zb 7168)) f 0)).
    { rewrite <- (Z2Nat.id f F0) in Hf, Ag |- *. eapply ZRepLawsP.cell_agree; [| exact Ag| lia| lia].
      eapply (ZiInitCellP.piece_u16 mb (S + 8) _ 0 7168 (zb 7168) (Z.to_nat f) B');
        [reflexivity| exact L0| lia| exact (NB (Z.to_nat f) 2%nat Hf)| exact S80| exact SZ]. }
    rewrite u16_zb in H. exact H. }
  assert (J4 : forall f, 8 <= f -> f + 4 <= 7176 -> (forall x, S + f <= x < S + f + 4 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + f) 4 0).
  { intros f F0 Hf Ag. replace (S + f) with (S + 8 + (f - 8)) by lia.
    apply J4b; [lia| lia| intros x Hx; apply Ag; lia]. }
  assert (J8 : forall f, 8 <= f -> f + 8 <= 7176 -> (forall x, S + f <= x < S + f + 8 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + f) 8 0).
  { intros f F0 Hf Ag. replace (S + f) with (S + 8 + (f - 8)) by lia.
    apply J8b; [lia| lia| intros x Hx; apply Ag; lia]. }
  assert (J2 : forall f, 8 <= f -> f + 2 <= 7176 -> (forall x, S + f <= x < S + f + 2 -> m' (wa x) = mb (wa x)) ->
            MemRel.cell psegs m' (S + f) 2 0).
  { intros f F0 Hf Ag. replace (S + f) with (S + 8 + (f - 8)) by lia.
    apply J2b; [lia| lia| intros x Hx; apply Ag; lia]. }
  (* the written int pairs, split *)
  apply ZiReset2KitP.rw_cells_split8P, rw_cells_cons2 in C8. destruct C8 as (C8a & C8b).
  apply ZiReset2KitP.rw_cells_split8P, rw_cells_cons2 in C24. destruct C24 as (C24a & C24b).
  apply ZiReset2KitP.rw_cells_split8P, rw_cells_cons2 in C72. destruct C72 as (C72a & C72b).
  apply ZiReset2KitP.rw_cells_split8P, rw_cells_cons2 in C7160. destruct C7160 as (C7160a & C7160b).
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in C8b, C24b, C72b, C7160b.
  replace (S + 8 + 4) with (S + 12) in C8b by lia. replace (S + 24 + 4) with (S + 28) in C24b by lia.
  replace (S + 72 + 4) with (S + 76) in C72b by lia. replace (S + 7160 + 4) with (S + 7164) in C7160b by lia.
  (* a written cell's value, as the field holds it *)
  Ltac w8 C := let H := fresh in pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ C) as H; rewrite unsigned_lit in H by lia; exact H.
  Ltac w4 C v := let H := fresh in pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ C) as H; rewrite unsigned_lit in H by lia;
                 apply (ZiReset2KitP.cell_eqm32P _ _ _ v H); reflexivity.
  Ltac jz J AG := apply J; [lia| lia| let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply AG; lia].
  rewrite init_st_eq.
  split; [|split].
  - (* the 34 scalars, in the layout's order *)
    unfold ist0. cbn.
    split; [rewrite Z.add_0_r; w8 C0|].
    split; [w4 C8a HEAD|]. split; [w4 C8b 0|]. split; [w4 C16 5|]. split; [w4 C24a 0|].
    split; [w4 C24b (-1)|]. split; [w4 C32 32768|].
    split; [jz J8 AG|].
    split; [w8 C48|]. split; [w8 C56|]. split; [w4 C68 15|]. split; [w4 C72a 0|].
    split; [w4 C72b 0|]. split; [w4 C80 0|]. split; [jz J8 AG|]. split; [w8 C96|]. split; [w4 C104 0|].
    split; [jz J4 AG|]. split; [jz J4 AG|]. split; [jz J4 AG|].
    split; [rewrite Z.mul_0_r, Z.add_0_r; w8 C120|]. split; [rewrite Z.mul_0_r, Z.add_0_r; w8 C128|].
    split; [jz J4 AG|]. split; [jz J4 AG|]. split; [jz J4 AG|].
    split; [jz J4 AG|]. split; [jz J4 AG|]. split; [jz J4 AG|].
    split; [rewrite Z.mul_0_r, Z.add_0_r; w8 C160|].
    split; [w4 C7160a 1|]. split; [w4 C7160b (-1)|].
    split; [jz J4 AG|].
    split; [w4 C20 5|]. split; [w4 C64 15| exact I].
  - (* the arrays: the memset's zeros *)
    split; [|split]; intros i Hi; unfold ist0; cbn [is_lens is_work is_codes];
      first [rewrite arr16_zero| rewrite arr32_zero].
    + replace (S + 168 + 2 * i) with (S + (168 + 2 * i)) by lia. jz J2 AG.
    + replace (S + 808 + 2 * i) with (S + (808 + 2 * i)) by lia. jz J2 AG.
    + replace (S + 1384 + 4 * i) with (S + (1384 + 4 * i)) by lia. jz J4 AG.
  - (* the ranges: literals and zeros *)
    unfold ZiRepP.isk_ranges, ist0.
    cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize is_whave is_wnext
         is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen
         is_ndist is_have is_next is_sane is_back is_was is_lens is_work is_codes is_window].
    unfold HEAD, SYNC.
    repeat match goal with |- _ /\ _ => split end; try
      first [ lia
            | intros i Hi; first [rewrite arr16_zero| rewrite arr32_zero]; lia
            | intros i Hi; cbn in Hi; lia
            | cbn; lia ].
    all: match goal with |- ?G => idtac "INITREP-RNG" G end.
Qed.

(** a z_stream cell across the prologue's stores (the frame and strm->msg) *)
Ltac zs_to_m0 C MU WM := eapply rw_cells_transport; [exact C| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia].

(** memset_spec with Z arguments, a zero fill, and the post handed to a continuation (ZiCopyWalkUProof.memset_Z0's
    text, which lives in a section over the hook premises). zlib 1.4's inflateInit_ / inflateInit2_ zero the fresh
    state with it.        's H_ir2RunP.ir2_run_keepP (the 1.3.1 no-window run without a wbits premise) is gone with its need:
    at 1.4 the wbits cell is a memset zero, and inflateInit_ calls inflateReset itself *)
Lemma memset_Z0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (D n : Z) (junk : list byte),
  0 <= D -> D + n <= 2^64 -> 0 < n < 2^64 ->
  rw_cells psegs m D [CB (Z.to_nat n) junk] -> mem_inv psegs m ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     munch [(D, D + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' D [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
     evt psegs Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 0) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_memset) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 DH N0 DST MI K.
  eapply evt_cut.
  { eapply DP.F_memset.memset_spec with (junk := junk);
      rewrite ?(unsigned_lit D), ?(unsigned_lit n) by lia; [exact DST| exact MI]. }
  cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & DC).
  subst ms'. rewrite ?(unsigned_lit D), ?(unsigned_lit n), ?(unsigned_lit 0) in * by lia.
  change (0 mod 256) with 0 in DC.
  eapply K; eassumption.
Qed.

Section InitP.
  Context {rc : runConstT}.

  (** a z_stream cell across a hook call: the z_stream is a client block, off the hook's statics *)
  (** r13: the z_stream lies in a heap block of LB ++ LBL, or in the caller's frame (at or above the entry sp): a
      client range / write / address goal for its cells, by the case at hand *)
  Ltac plc PLC := let pb := fresh "pb" in let PBin := fresh "PBin" in let PB0 := fresh "PB0" in
    let PB1 := fresh "PB1" in let F0 := fresh "F0" in let F1 := fresh "F1" in
    destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)];
    [ right; right; exists pb; cbn [fst snd]; simpl_sizes; split; [first [exact PBin| right; exact PBin]| lia]
    | left; cbn [fst snd]; simpl_sizes; lia ].
  Ltac zs_over_hook C RP PLC := eapply rpres_rw_cells; [exact RP| exact C| plc PLC
                                                     | simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia].
  Hypothesis ZAD : zalloc_hook_denied.
  Hypothesis ZAG : zalloc_hook_granted.

  (** ZiStmt2DP.inflateInit__stmtP on ZiRepP.srep_inf with the premise asked for at         the z_stream lies in a block
      of LB ++ LBL (r9's rule), in place of `rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE'` *)
  Definition inflateInit__stmtP2 : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv : Z) (errv : word),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      rw_cells psegs m pv fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE' <= ab)) ->
      pv + ZSTRM_SIZE' <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist)
                              /\ ZiRepP.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells'
                          /\ exists ma, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma
                                       /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 P_ZLIB_VERSION_STR') (Z_to_bv 64 ZSTRM_SIZE') a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATEINIT_) fc None m (seg_rom psegs)).

  (**               speed,     (3): the walk lemma split. [init_granted] is init__P2's granted-zalloc branch from the
      branch point on (the hook call, the memset, the init stores, inflateReset, the return and the post), so each Qed
      checks about half the walk. Its premises are init__P2's context at that point, its conclusion that point's goal
      (the post as [init_postP2], which is init__P2's statement's post written once). init__P2's statement is unchanged. *)
  Definition init_postP2 (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab pv : Z) :=
    (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
       exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
              (nb : list (N * (bptr * Z))) (NL : list block),
         ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                  FR' (ret_pc ra) fc' None m' (seg_rom psegs)
         /\ frm0 fc'
         /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
         /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS
         /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
         /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
         /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'
         /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
         /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m'
         /\ -2^31 <= zr_rc zr < 2^31
         /\ match os with
            | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist)
                          /\ ZiRepP.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0
            | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs m' pv fresh_zstream_cells'
                      /\ exists ma, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma
                                   /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]
            end).

  (** a cell across inflateReset's write set (init__P2's tr7, defined here once: init_post_ok and init_granted use it) *)
  Ltac tr7 C MU7 WM7 ARB := eapply rw_cells_transport; [exact C| exact MU7| exact WM7|
                  unfold H_reset2P.ir_body_W; cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
  (**               (3), second cut: the post of the granted branch (after the return), at the facts it reads. *)
  Lemma init_post_ok : forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m m0 m3 m5 m6 m7 : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (t0m t1m t2m a6m a7m t3m t4m t5m t6m z11 z12 z14 z15 : word) (FR' : bvmap 5 word) (fc' : bv 32)
      (lo ab pv : Z) (errv3 : word) (q1 : bptr) (pst3 : PState) (A1 S : Z) (body1 : list byte),
    RHEAP st (LB ++ LBL) m -> ATOP <= lo -> lo + ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    0 <= d_alloc_n d -> d_alloc_n d + ZI_TICKS < 2^31 -> pv mod 8 = 0 -> 0 < pv ->
    hide ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b)
          \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab)) ->
    pv + 112 <= ab ->
    ((pv + 112 <= ATOP /\ (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv))
     \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2^47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)) ->
    rw_cells psegs m pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegs m (pv + 12) [CB 4 (zb 4)] -> rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 0)] ->
    rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m (pv + 36) [CB 4 (zb 4)] ->
    rw_cells psegs m (pv + 92) [CB 4 (zb 4)] -> rw_cells psegs m (pv + 104) [C8 (Z_to_bv 64 0)] ->
    rw_cells psegs m0 (pv + 80) [C8 (Z_to_bv 64 0)] ->
    munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0 -> wmono psegs m m0 ->
    frm0 fc' -> RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3 -> ps_so pst3 = ps_so st ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d) -> rauxv_ok m3 ab ->
    rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3 ->
    S = A1 + 32 -> 0 < A1 -> A1 mod 16 = 0 -> A1 + (32 + 1 * 7176) <= ATOP ->
    (A1 + (32 + 1 * 7176) <= AddrP.img_lo \/ AddrP.img_hi <= A1) ->
    hide (rw_cells psegs m3 RERRNO [C4 errv3]) ->
    (pv + 112 <= S \/ S + 7176 <= pv) ->
    rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))] ->
    rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))] ->
    hide (rw_cells psegs m3 S [CB 7176 body1]) ->
    hide (munch [(S + 8, S + 8 + 7168)] m3 m5) -> hide (wmono psegs m3 m5) ->
    hide (rw_cells psegs m5 (S + 8) [CB 7168 (zb 7168)]) ->
    rw_cells psegs m6 (pv + 56) [C8 (Z_to_bv 64 S)] ->
    munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); (S + 16, S + 24); (S + 64, S + 72)] m5 m6 -> wmono psegs m5 m6 ->
    rw_cells psegs m6 S [C8 (Z_to_bv 64 pv)] -> rw_cells psegs m6 (S + 20) [C4 (Z_to_bv 64 5)] ->
    rw_cells psegs m6 (S + 64) [C4 (Z_to_bv 64 15)] ->
    munch ((bv_unsigned sp + -32 - 32, bv_unsigned sp + -32) :: (S + 68, S + 72) :: H_reset2U.ir_body_W pv S) m6 m7 ->
    wmono psegs m6 m7 -> mem_inv psegs m7 -> rw_cells psegs m7 (S + 68) [C4 (Z_to_bv 64 15)] ->
    H_ir2RunP.ir_new pv S m7 5 (Z_to_bv 64 0) -> stk psegs m7 lo (bv_unsigned sp) ->
    init_postP2 d st LB LBL HA m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab pv
      ((Some (init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))),
        zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK),
       sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d))
         (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d;
                     zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}))
      pst3
      (MS
         (TNode
            (TNode
               (TNode
                  (TNode (TNode (TNode TEmpty (Some t6m) TEmpty) (Some z15) TEmpty) (Some t2m) (TNode TEmpty (Some s7) TEmpty))
                  (Some gp)
                  (TNode (TNode TEmpty (Some s3) TEmpty) (Some z11) (TNode TEmpty (Some s11) TEmpty)))
               (Some ra)
               (TNode
                  (TNode (TNode TEmpty (Some a7m) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty))
                  (Some t0m)
                  (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some t4m) TEmpty))))
            None
            (TNode
               (TNode
                  (TNode (TNode TEmpty (Some a6m) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty))
                  (Some tp)
                  (TNode (TNode TEmpty (Some s4) TEmpty) (Some z12) (TNode TEmpty (Some t3m) TEmpty)))
               (Some sp)
               (TNode
                  (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some s10) TEmpty))
                  (Some t1m)
                  (TNode (TNode TEmpty (Some s6) TEmpty) (Some z14) (TNode TEmpty (Some t5m) TEmpty)))))
         FR' (ret_pc ra) fc' None m7 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m m0 m3 m5 m6 m7 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t0m t1m t2m a6m a7m t3m t4m t5m t6m z11 z12 z14 z15 FR' fc' lo ab pv errv3 q1 pst3 A1 S body1
      HP ATL LOSP SPAB AN0 AN1 PV8 PV0 PLC PVAB PVB K0 K8 K12 K24 K32 K36 K92 K104 ZOP MU WM
      FRM3 HP3 SO3 AEF3 AUX3 RP3 ES RA1 RA2 RA4 RA5 ERR3h PVS ZZA3 ZZF3 BODYh MU5h WM5h ZBh Z56m MU6 WM6 C0 C16b C64a
      MU7 WM7 MI7 N68 NEW7 ST7.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ZI_STACK_P in LOSP. unfold ZI_TICKS in AN1.
    pose proof (conj PVS (conj PVB (conj ES (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0))))))))) as ARB0.
    match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
    set (ist1 := init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))).
    unfold init_postP2.
        unfold hide in ZBh, ERR3h, MU5h, WM5h, BODYh. unfold RERRNO in ERR3h.
        assert (EI : ist1 = init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) by reflexivity.
        set (L1 := (q1, A1, req_fa 1 7176) : block).
        destruct NEW7 as (N8 & N16 & N24 & N32 & N48 & N56 & N72 & N80 & N96 & N104 & N120 & N128 & N160 & N7160
                          & P16 & P40 & P48 & P88 & P96).
        (* the three steps since the hook (the memset, the init stores, inflateReset) as ONE write set *)
        assert (MU37 : munch [(bv_unsigned sp - 64, bv_unsigned sp - 32); (pv + 16, pv + 24); (pv + 40, pv + 64); (pv + 88, pv + 92);
                              (pv + 96, pv + 104); (S, S + 7176)] m3 m7).
        { eapply munch_trans; [eapply H_ir2RunP.munch_sub; [| exact MU5h]; intros x H; cbn [outside] in H |- *; lia|].
          eapply munch_trans; [eapply H_ir2RunP.munch_sub; [| exact MU6]; intros x H; cbn [outside] in H |- *; lia|].
          eapply H_ir2RunP.munch_sub; [| exact MU7]. intros x H. unfold H_reset2P.ir_body_W. cbn [outside] in H |- *. lia. }
        assert (WM37 : wmono psegs m3 m7) by (eapply wmono_trans; [exact WM5h| eapply wmono_trans; [exact WM6| exact WM7]]).
        Ltac tr37 C MU37 WM37 ARB := eapply rw_cells_transport; [exact C| exact MU37| exact WM37|
                        cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
        (* the write set lies in the grown heap's client blocks (or the frame below sp) *)
        assert (WK37 : Forall (rclient_write_ok (L1 :: LB ++ LBL))
                         [(bv_unsigned sp - 64, bv_unsigned sp - 32); (pv + 16, pv + 24); (pv + 40, pv + 64); (pv + 88, pv + 92);
                          (pv + 96, pv + 104); (S, S + 7176)]).
        { constructor; [left; cbn [fst]; clear - ATL LOSP; lia|].
          do 4 (constructor; [plc PLC|]).
          constructor; [right; right; exists L1; split; [left; reflexivity| unfold L1, req_fa; cbn [blk_addr blk_size fst snd]; clear - ES; lia]|].
          constructor. }
        assert (HP7 : RHEAP pst3 (L1 :: LB ++ LBL) m7) by (eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU37| exact WM37| exact WK37]).
        assert (AUX7 : rauxv_ok m7 ab).
        { eapply rauxv_ok_frame; [exact AUX3| exact MU37| exact WM37|]. unfold RAUXV_CELL.
          repeat (constructor; [cbn [fst snd]; clear - PVAB PVB ES RA1 RA4 RA5 ATL LOSP SPAB AL; lia|]). constructor. }
        assert (ERR7 : rw_cells psegs m7 RERRNO [C4 errv3]) by (unfold RERRNO; tr37 ERR3h MU37 WM37 ARB).
        assert (AEF7 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m7 (dd_tick d)).
        { destruct AEF3 as (E1 & E2 & E3 & (rst & RL3 & E4)). unfold PAEF_BLOCK, PAEF_EXT in *.
          split; [tr37 E1 MU37 WM37 ARB|]. split; [tr37 E2 MU37 WM37 ARB|]. split; [tr37 E3 MU37 WM37 ARB|].
          exists rst. split; [exact RL3|].
          (*               speed: the CB 4096's size given by change (tr37's simpl_sizes ran cbn over the unary 4096: 13.7 s) *)
          eapply rw_cells_transport; [exact E4| exact MU37| exact WM37|].
          match goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096%Z end.
          cbn [disjoint_from]. clear - ARB. unfold hide in ARB. lia. }
        (* the client addresses the run keeps: off the z_stream, the fresh block and the frames *)
        assert (CLI : forall a, rclient_addr (LB ++ LBL) (bv_unsigned sp) a -> ~ ziiX pv a ->
                        ~ (pv <= a < pv + 112) /\ ~ (A1 <= a < A1 + 7208) /\ ~ (bv_unsigned sp - 80 <= a < bv_unsigned sp)).
        { intros a HC HX. split; [intros H; apply HX; left; exact H|]. split.
          - pose proof (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 (req_fa 1 7176) (bv_unsigned sp) a HP3 HC ltac:(clear - ATL LOSP; lia)) as NF.
            unfold req_fa, ZRepP.HOOK_HDR in NF. clear - NF. lia.
          - destruct HC as [H|[(H & _)|(b & Hb & Hr)]]; [clear - H; lia| clear - H AL ATL LOSP; lia|].
            pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _).
            clear - Hr R4 ATL LOSP. lia. }
        assert (RP7 : rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m3 m7).
        { eapply rpres_of_munch'; [exact MU37| exact WM37|]. intros a Ha HC HX. destruct (CLI a HC HX) as (NA1 & NA2 & NA3).
          cbn [outside]. clear - NA1 NA2 NA3 ES. repeat split; try exact I; lia. }
        (* the z_stream's cells at m7 *)
        assert (OPQ7 : rw_cells psegs m7 (pv + 80) [C8 (Z_to_bv 64 0)]).
        { assert (C : rw_cells psegs m3 (pv + 80) [C8 (Z_to_bv 64 0)]) by zs_over_hook ZOP RP3 PLC. tr37 C MU37 WM37 ARB. }
        Ltac zs_m7 K m0 m3 MU WM RP3 PLC MU37 WM37 ARB :=
          match type of K with rw_cells _ _ ?A ?cs =>
            let C := fresh "C" in let C' := fresh "C" in
            assert (C : rw_cells psegs m0 A cs) by zs_to_m0 K MU WM;
            assert (C' : rw_cells psegs m3 A cs) by zs_over_hook C RP3 PLC;
            tr37 C' MU37 WM37 ARB
          end.
        assert (Y0 : rw_cells psegs m7 pv [C8 (Z_to_bv 64 0)]) by zs_m7 K0 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y8 : rw_cells psegs m7 (pv + 8) [C4 (Z_to_bv 64 0)]) by zs_m7 K8 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y24 : rw_cells psegs m7 (pv + 24) [C8 (Z_to_bv 64 0)]) by zs_m7 K24 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y32 : rw_cells psegs m7 (pv + 32) [C4 (Z_to_bv 64 0)]) by zs_m7 K32 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y104 : rw_cells psegs m7 (pv + 104) [C8 (Z_to_bv 64 0)]) by zs_m7 K104 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
        assert (Y56 : rw_cells psegs m7 (pv + 56) [C8 (Z_to_bv 64 S)]) by tr7 Z56m MU7 WM7 ARB.
        assert (Y64 : rw_cells psegs m7 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))]) by tr37 ZZA3 MU37 WM37 ARB.
        assert (Y72 : rw_cells psegs m7 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by tr37 ZZF3 MU37 WM37 ARB.
        (* isk_wr r7 (pc-inflate): the z_stream's 112 bytes are writable at m7, piece by piece (the padding at 12 / 36 / 92
           carried as the other fresh cells are) *)
        assert (WZ7 : wr_at psegs m7 pv 112).
        { assert (Y12 : rw_cells psegs m7 (pv + 12) [CB 4 (zb 4)]) by zs_m7 K12 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          assert (Y36 : rw_cells psegs m7 (pv + 36) [CB 4 (zb 4)]) by zs_m7 K36 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          assert (Y92 : rw_cells psegs m7 (pv + 92) [CB 4 (zb 4)]) by zs_m7 K92 m0 m3 MU WM RP3 PLC MU37 WM37 ARB.
          apply ZiRepP.wr_at_strm_parts;
            [exact (proj2 Y0)| exact (proj2 Y8)| exact (proj2 Y12)| exact (proj2 P16)| exact (proj2 Y24)| exact (proj2 Y32)
            | exact (proj2 Y36)| exact (proj2 P40)| exact (proj2 P48)| exact (proj2 Y56)| exact (proj2 Y64)| exact (proj2 Y72)
            | exact (proj2 OPQ7)| exact (proj2 P88)| exact (proj2 Y92)| exact (proj2 P96)| exact (proj2 Y104)]. }
        (* the state struct at m7: the init stores' cells, inflateReset's, and the memset's zeros elsewhere *)
        assert (AG : forall x, S + 36 <= x < S + 48 \/ S + 84 <= x < S + 96 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
                             \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m7 (wa x) = m5 (wa x)).
        { intros x Hx. assert (X0 : 0 <= x < 2^64) by (clear - Hx ES RA1 RA4 AH; lia).
          transitivity (m6 (wa x)).
          - apply MU7. rewrite wa_unsigned by (clear - X0; lia). unfold H_reset2P.ir_body_W. cbn [outside].
            clear - Hx PVS ES RA4 ATL LOSP. repeat split; try exact I; lia.
          - apply MU6. rewrite wa_unsigned by (clear - X0; lia). cbn [outside].
            clear - Hx PVS ES. repeat split; try exact I; lia. }
        assert (C0' : rw_cells psegs m7 S [C8 (Z_to_bv 64 pv)]) by tr7 C0 MU7 WM7 ARB.
        assert (N20 : rw_cells psegs m7 (S + 20) [C4 (Z_to_bv 64 5)]) by tr7 C16b MU7 WM7 ARB.
        assert (N64 : rw_cells psegs m7 (S + 64) [C4 (Z_to_bv 64 15)]) by tr7 C64a MU7 WM7 ARB.
        destruct (init_rep m5 m7 S pv (Z.to_N (d_alloc_n d)) ZBh AG
                    ltac:(clear - ES RA1; lia) ltac:(clear - ES RA4 AH; lia) ltac:(clear - PV0 PVB AH; lia)
                    C0' N8 N16 N20 N24 N32 N48 N56 N64 N68 N72 N80 N96 N104 N120 N128 N160 N7160) as (IS1 & IS2 & IS3).
        assert (WA5 : wr_at psegs m5 S 7176).
        { (* the plain memset leaves the first 8 bytes: the whole block is writable since the grant *)
          eapply wr_at_transport; [| exact WM5h].
          eapply rw_cells_wr_at; [exact BODYh|]. change (Z.of_nat (cells_size [CB 7176 body1])) with 7176. lia. }
        (* the post, conjunct by conjunct *)
        do 16 eexists. exists m7, errv3, [(Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state))], [L1].
        split; [reflexivity|]. split; [exact FRM3|].
        split; [rewrite d_alloc_n_sd; reflexivity|].
        split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by (clear - AN0 AN1; lia); unfold ZI_TICKS; clear - AN0 AN1; lia|].
        split.
        { intros b0 Hb. cbn [map fst In] in Hb. destruct Hb as [<-|[]]. rewrite d_alloc_n_sd. cbn [zg_tick].
          rewrite m32_small by (clear - AN0 AN1; lia). rewrite Z2N.id by (clear - AN0; lia). clear - AN0 AN1. lia. }
        split; [cbn [map fst]; constructor; [intros []| constructor]|].
        split; [unfold L1; cbn; repeat split|].
        split; [eapply DP.RMalloc_iface.RHEAP_perm; [exact HP7| cbn [app]; apply Permutation.Permutation_middle]|].
        split; [exact SO3|].
        split; [unfold dd_tick in AEF7; exact AEF7|].
        split; [exact MI7|]. split; [exact ST7|]. split; [exact ERR7|]. split; [exact AUX7|].
        split.
        { eapply rpres_trans; [eapply rpres_trans|].
          - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| clear - AL ATL; lia].
            constructor; [right; cbn [fst snd]; clear - LOSP; split; lia|
                          constructor; [left; cbn [fst snd]; intros a Ha; unfold ziiX, ZSTRM_SIZE'; left; clear - Ha; lia| constructor]].
          - eapply rpres_weaken; [exact RP3| clear - LOSP; lia| auto| intros a Ha; right; exact Ha].
          - exact RP7. }
        cbn [zr_rc zr_strm zret0].
        split; [unfold Z_OK; clear - AN0; lia|]. split; [reflexivity|].
        rewrite EI.
        split; [unfold inf_blks; rewrite init_st_self, init_st_wblk; cbn [map fst oblk]; apply Permutation.Permutation_refl|].
        split; [| apply init_st_head].
        unfold ZiRepP.srep_inf, ZiRepP.srep_inf_hz, ZiRepP.srep_inf_x, ZiRepP.srep_inf_x_hz.
        (* the twin is the model's own state: zlib 1.4 zeroes the grant, so neither reads its bytes *)
        exists (init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))). split; [split; [apply seq_init| reflexivity]|].
        exists S, 0, 0. unfold ZiRepP.srep_inf_at, ZiRepP.srep_inf_at_hz.
        split.
        { unfold ZRepP.zsrep, ZRepP.zsrep_hz. cbn [zs_total_in zs_total_out zs_data_type zs_adler zs_msg].
          split; [exact Y56|]. split; [exact Y64|]. split; [exact Y72|]. split; [exact OPQ7|].
          split; [exact P16|]. split; [exact P40|]. split; [exact P88|]. split; [exact P96|].
          split; [exists 0; split; [reflexivity| exact P48]|].
          split; [exists (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0);
                  split; [rewrite Z.add_0_r; exact Y0| split; [exact Y8| split; [exact Y24| split; [exact Y32| exact Y104]]]]|].
          clear - PV0 PV8 PVB AH. repeat match goal with |- _ /\ _ => split end; lia. }
        split; [rewrite init_st_head; exact eq_refl|].
        split; [exact IS1|]. split; [exact IS2|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [exact IS3|].
        split.
        { unfold ZiRepP.isk_blocks, ZiRepP.isk_blocks_hz. rewrite init_st_self, init_st_wblk. split; [| exact eq_refl].
          unfold ZRepP.grant_at, ZRepP.grant_at_hz. exists L1. split; [cbn [bmap app]; rewrite N.eqb_refl; reflexivity|].
          unfold L1, ZiRepP.IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, req_fa. cbn [blk_addr blk_size fst snd]. clear - ES. lia. }
        split.
        { unfold ZiRepP.isk_wr. split; [| split; [intros H; exfalso; apply H; reflexivity| exact WZ7]].
          unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE.
          eapply wr_at_transport; [eapply wr_at_transport; [exact WA5| exact WM6]| exact WM7]. }
        split; [unfold ZiRepP.isk_apart, ZiRepP.IS_SIZE, ISLayout.isl_SIZE; split; [exact PVS| intros H; exfalso; apply H; reflexivity]|].
        unfold ZiRepP.isk_inv, ZiRepP.IS_SIZE, ISLayout.isl_SIZE. rewrite init_st_wblk, init_st_wsize.
        split; [clear - ES RA2; lia|].
        split; [clear - ES RA1 RA5; lia|].
        split; [clear - ES RA4 AH; lia|].
        split; [split; intros _; reflexivity|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [left; reflexivity|].
        split; intros H; exfalso; apply H; reflexivity.
  Qed.

  Lemma init_granted : forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m m0 : mem)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo ab pv : Z) (errv : word) (rest junk : list byte),
    RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL ->
    rw_cells psegs m0 PAEF_BLOCK [C1 (Z_to_bv 8 1)] ->
    rw_cells psegs m0 (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))] ->
    rw_cells psegs m0 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))] ->
    rw_cells psegs m0 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)] ->
    rauxv_ok m ab -> mem_inv psegs m0 ->
    ATOP <= lo -> lo + ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
    bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
    ids_ok (d_blocks d) (d_alloc_n d) -> pv mod 8 = 0 -> 0 < pv ->
    hide ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b)
          \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab)) ->
    pv + 112 <= ab ->
    ((pv + 112 <= ATOP /\ (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv))
     \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2^47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)) ->
    hide (pv + 112 <= ATOP \/ bv_unsigned sp <= pv) ->
    rw_cells psegs m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))] ->
    rw_cells psegs m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))] ->
    rw_cells psegs m0 (pv + 80) [C8 (Z_to_bv 64 0)] ->
    hide (rw_cells psegs m pv [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 0)]
          /\ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 0)]
          /\ rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 0)]
          /\ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 0)]
          /\ rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 0)]
          /\ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 0)]
          /\ rw_cells psegs m (pv + 104) [C8 (Z_to_bv 64 0)]) ->
    rw_cells psegs m RERRNO [C4 errv] ->
    munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0 -> wmono psegs m m0 ->
    rw_cells psegs m0 (pv + 48) [C8 (Z_to_bv 64 0)] ->
    stk psegs m0 lo (bv_unsigned sp + -32) ->
    rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
    bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32 ->
    rw_cells psegs m0 RERRNO [C4 errv] ->
    Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)] ->
    RHEAP st (LB ++ LBL) m0 -> rauxv_ok m0 ab ->
    hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x60)%Z)))
      (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab ->
    allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false ->
    evt psegs
      (fun ms' : machine_state =>
         implM psegs
           ((match
               Prog.mbind
                 (Prog.MRet
                    (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)),
                     {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d;
                        zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}))
                 (fun p : option (Prog.blk * (Z -> Z)) * zghost =>
                    (match fst p with
                     | Some (b, _) =>
                         fun s : zghost =>
                           Prog.mbind
                             (Inflate.inflateReset2 ivar_16 (hooksD req_fa G0)
                                (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) b) None)
                                                        (arr_make 0 0)) HEAD)
                                (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |}))
                                DEF_WBITS s)
                             (fun p1 : inflate_state * zstrm * Z * zghost =>
                                (let '(s12, z, ret) := fst p1 in
                                 if negb (ret =? Z_OK)
                                 then fun s13 : zghost =>
                                        Prog.mbind
                                          (Prog.MRet (tt, {| zg_tick := zg_tick s13; zg_sched32 := zg_sched32 s13; zg_cfg := zg_cfg s13;
                                                             zg_log := ZF b :: zg_log s13 |}))
                                          (fun p3 : unit * zghost => ZIface.sret (None, zret0 z ret) (snd p3))
                                 else ZIface.sret (Some s12, zret0 z ret)) (snd p1))
                     | None =>
                         ZIface.sret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |}))
                                                  Z_MEM_ERROR)
                     end) (snd p))
             with
             | Prog.MRet (a, g) =>
                 replayD raw_malloc raw_free (rev (zg_log g));;;
                 modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a
             | _ => unrD
             end) d)
           st (init_postP2 d st LB LBL HA m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab pv) ms')
      (MS
         (TNode
            (TNode
               (TNode
                  (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty))
                  (Some gp)
                  (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty)))
               (Some (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x60)%Z))))
               (TNode
                  (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s9) TEmpty))
                  (Some t0)
                  (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z))))
                         (TNode TEmpty (Some t4) TEmpty))))
            None
            (TNode
               (TNode
                  (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty))
                  (Some tp)
                  (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty)))
               (Some (Z_to_bv 64 (bv_unsigned sp + -32)))
               (TNode
                  (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some s10) TEmpty))
                  (Some t1)
                  (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 112)) (TNode TEmpty (Some t5) TEmpty)))))
         FR (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z))) fc None m0 (seg_rom psegs)).
  Proof.
    intros d st LB LBL HA m m0 ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      lo ab pv errv rest junk HP LBL0 AR NC EL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC
      PVAB PVB PVB2 ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1.
    pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_P in LOSP. unfold ZI_TICKS in AN1. unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
    unfold init_postP2.
    (* ---- init__P2's granted branch, unchanged from here ---- *)
      cbn [Prog.mbind fst snd].
      rewrite ir2_init_m by reflexivity.
      cbn [Prog.mbind fst snd].
      (* inflateReset's result by reset_init, over the model's ZERO oracle (zlib 1.4's zmemzero) *)
      match goal with |- context [Inflate.inflateReset ivar_16 ?s0 ?z0] =>
        change (Inflate.inflateReset ivar_16 s0 z0)
          with (Inflate.inflateReset ivar_16 (init_pre (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) (zs_set_msg MSG_NULL zstrm0))
      end.
      rewrite reset_init.
      set (ist1 := init_st (fun _ : Z => 0) (Z.to_N (d_alloc_n d))).
      cbn [negb Z.eqb Z_OK ZIface.sret].
      apply evt_done. cbn [rev app zg_log replayD].
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
      cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A1
                  & E4 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4. rewrite USP in RP3, ST3.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x60)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x60)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      (* the grant: its block, the state struct S = A1 + 32 and its 7176 junk bytes *)
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
      unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
      unfold HOOK_HDR in *.
      change (Z.to_nat (1 * 7176)) with 7176%nat in BODY1.
      assert (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv3])) by exact ERR3.
      (* the new block lies apart from the z_stream's block (a client block of the old heap) *)
      assert (PVS : pv + 112 <= A1 + 32 \/ A1 + 32 + 7176 <= pv).
      { apply apart_of_pointwise; [lia| lia|]. intros a Ha Hb.
        apply (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 _ (bv_unsigned sp) a HP3); [| lia| unfold req_fa; lia].
        plc PLC. }
      remember (A1 + 32) as S eqn:ES.
      pose proof (@ATOP_hi rc) as AH.
      (* the placement facts, hidden: the context's other lia calls do not split their disjunctions *)
      pose proof (conj PVS (conj PVB (conj ES (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0))))))))) as ARB0.
      match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      (* the z_stream's cells the walk reads and inflateReset overwrites, at m3 *)
      assert (K56' : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K56 MU WM.
      assert (Z56 : rw_cells psegs m3 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_over_hook K56' RP3 PLC. clear K56'.
      assert (ZZA3 : rw_cells psegs m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))]) by zs_over_hook ZZA RP3 PLC.
      assert (ZZF3 : rw_cells psegs m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by zs_over_hook ZZF RP3 PLC.
      assert (K16' : rw_cells psegs m0 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K16 MU WM.
      assert (Z16 : rw_cells psegs m3 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_over_hook K16' RP3 PLC. clear K16'.
      assert (K40' : rw_cells psegs m0 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K40 MU WM.
      assert (Z40 : rw_cells psegs m3 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_over_hook K40' RP3 PLC. clear K40'.
      assert (Z48' : rw_cells psegs m3 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_hook Z48 RP3 PLC.
      assert (K88' : rw_cells psegs m0 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K88 MU WM.
      assert (Z88 : rw_cells psegs m3 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_over_hook K88' RP3 PLC. clear K88'.
      assert (K96' : rw_cells psegs m0 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K96 MU WM.
      assert (Z96 : rw_cells psegs m3 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_over_hook K96' RP3 PLC. clear K96'.
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegs m3 A cs)
          by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      (* the grant's own bytes: their length, the whole block (kept hidden, for the writability at the end), the first
         8 bytes (the strm cell, stored after the memset) and the 7168 bytes the plain memset zeroes *)
      assert (BODYS : rw_cells psegs m3 S [CB 7176 body1]) by (first [exact BODY1 | rewrite ES; exact BODY1]).
      assert (LBODY : length body1 = 7176%nat) by (destruct BODYS as [[[W _] _] _]; exact W).
      assert (BODYh : hide (rw_cells psegs m3 S [CB 7176 body1])) by exact BODYS.
      rewrite <- LBODY in BODYS.
      pose proof (piece_cb m3 S body1 0 8 BODYS ltac:(rewrite LBODY; apply Nat.leb_le; vm_compute; reflexivity)) as P0.
      pose proof (piece_cb m3 S body1 8 7168 BODYS ltac:(rewrite LBODY; apply Nat.leb_le; vm_compute; reflexivity)) as PT.
      change (Z.of_nat 0) with 0 in P0. rewrite Z.add_0_r in P0. change (Z.of_nat 8) with 8 in PT.
      destruct (cells8_c8 _ _ _ P0 eq_refl) as (v0 & C0m3). clear P0 BODYS.
      clear LBODY.   (*               speed: length body1 = 7176%nat, dead from here *)
      (* beqz a0 ; mv s0,a0 ; add a0,a0,8 ; li a2,7 ; sll a2,a2,10 ; li a1,0 ; jal memset (zlib 1.4's zmemzero; the
         plain build zeroes the state from its second field on: [S + 8, S + 7176)) *)
      match type of PVB with ?T => change (hide T) in PVB end. unfold hide in PVB2.   (*            PVB2 for PVB, RA5 hidden *)
      match type of RA5 with ?T => change (hide T) in RA5 end.
      zstep. bf B7. zstep. zstep. zstep. zstep. zstep. zstep.
      unfold hide in PVB, RA5. match type of PVB2 with ?T => change (hide T) in PVB2 end.
      eapply memset_Z0 with (D := S + 8) (n := 7168) (junk := ZiInitCellP.sl body1 8 7168);
        [clear - ES RA1; lia| clear - ES RA4 AH; lia| lia| exact PT| exact MI3|].
      intros t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x7c)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x7c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      (* what the walk needs across the memset: the frame, the stack, the z_stream's cells *)
      Ltac tr5 C MU5 WM5 ARB := eapply rw_cells_transport; [exact C| exact MU5| exact WM5|
                        cbn [disjoint_from]; simpl_sizes; clear - ARB; unfold hide in ARB; lia].
      match type of FR1 with rw_cells _ _ ?A ?cs => assert (FR5 : rw_cells psegs m5 A cs) by tr5 FR1 MU5 WM5 ARB end.
      assert (ST5 : stk psegs m5 lo (bv_unsigned sp - 32)).
      { eapply stk_transport_disjoint; [exact ST3| exact MU5| exact WM5|]. cbn. clear - ARB. unfold hide in ARB. lia. }
      assert (Z56m : rw_cells psegs m5 (pv + 56) [C8 (Z_to_bv 64 0)]) by tr5 Z56 MU5 WM5 ARB.
      assert (ZZA5 : rw_cells psegs m5 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z)))]) by tr5 ZZA3 MU5 WM5 ARB.
      assert (ZZF5 : rw_cells psegs m5 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z)))]) by tr5 ZZF3 MU5 WM5 ARB.
      assert (Z16m : rw_cells psegs m5 (pv + 16) [C8 (Z_to_bv 64 0)]) by tr5 Z16 MU5 WM5 ARB.
      assert (Z40m : rw_cells psegs m5 (pv + 40) [C8 (Z_to_bv 64 0)]) by tr5 Z40 MU5 WM5 ARB.
      assert (Z48m : rw_cells psegs m5 (pv + 48) [C8 (Z_to_bv 64 0)]) by tr5 Z48' MU5 WM5 ARB.
      assert (Z88m : rw_cells psegs m5 (pv + 88) [C4 (Z_to_bv 64 0)]) by tr5 Z88 MU5 WM5 ARB.
      assert (Z96m : rw_cells psegs m5 (pv + 96) [C8 (Z_to_bv 64 0)]) by tr5 Z96 MU5 WM5 ARB.
      assert (C0 : rw_cells psegs m5 S [C8 v0]) by tr5 C0m3 MU5 WM5 ARB.
      clear FR1 Z56 Z16 Z40 Z48' Z88 Z96 C0m3.
      (* the memset's own facts, hidden from the stepper: it is to find one munch / wmono ending at m5 *)
      assert (MU5h : hide (munch [(S + 8, S + 8 + 7168)] m3 m5)) by exact MU5.
      assert (WM5h : hide (wmono psegs m3 m5)) by exact WM5. clear MU5 WM5.
      (* the zero block (at S + 8), and the cells of it the walk stores into or inflateReset overwrites *)
      change (Z.to_nat 7168) with 7168%nat in ZB. change (repeat (Z_to_bv 8 0) 7168) with (zb 7168) in ZB.
      assert (LZ : length (zb 7168) = 7168%nat) by (unfold zb; apply repeat_length).
      assert (ZBl : rw_cells psegs m5 (S + 8) [CB (length (zb 7168)) (zb 7168)]) by (rewrite LZ; exact ZB).
      assert (ZBh : hide (rw_cells psegs m5 (S + 8) [CB 7168 (zb 7168)])) by exact ZB. clear ZB.
      (* [o] is the offset in the zero block; the cell is named at S + (8 + o) *)
      Ltac zc8 ZBl LZ S o NM :=
        let P := fresh "P" in
        pose proof (cells8_val _ _ _ (piece_cb _ (S + 8) (zb 7168) o 8 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
        change (bytes_le_to_Z (cells_bytes [CB 8 (ZiInitCellP.sl (zb 7168) o 8)])) with 0 in P;
        let z := eval vm_compute in (Z.of_nat o) in
        let zo := eval vm_compute in (8 + Z.of_nat o) in
        (change (Z.of_nat o) with z in P; replace (S + 8 + z) with (S + zo) in P by ring); rename P into NM.
      Ltac zc4 ZBl LZ S o NM :=
        let P := fresh "P" in
        pose proof (cells4_val _ _ _ (piece_cb _ (S + 8) (zb 7168) o 4 ZBl ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as P;
        change (bytes_le_to_Z (cells_bytes [CB 4 (ZiInitCellP.sl (zb 7168) o 4)])) with 0 in P;
        let z := eval vm_compute in (Z.of_nat o) in
        let zo := eval vm_compute in (8 + Z.of_nat o) in
        (change (Z.of_nat o) with z in P; replace (S + 8 + z) with (S + zo) in P by ring); rename P into NM.
      zc4 ZBl LZ S 0%nat CM. zc4 ZBl LZ S 4%nat Q12. zc8 ZBl LZ S 8%nat C16.
      zc8 ZBl LZ S 16%nat Q24. zc4 ZBl LZ S 24%nat Q32. zc8 ZBl LZ S 40%nat Q48. zc8 ZBl LZ S 48%nat Q56.
      zc8 ZBl LZ S 56%nat C64. zc8 ZBl LZ S 64%nat Q72. zc4 ZBl LZ S 72%nat Q80. zc8 ZBl LZ S 80%nat C88.
      zc8 ZBl LZ S 88%nat Q96. zc4 ZBl LZ S 96%nat Q104. zc8 ZBl LZ S 112%nat Q120. zc8 ZBl LZ S 120%nat Q128.
      zc8 ZBl LZ S 152%nat Q160. zc8 ZBl LZ S 7152%nat Q7160.
      clear ZBl LZ.   (*               speed: LZ (length (zb 7168) = 7168%nat) dead from here; the stores below took 4.1-5.0 s with it *)
      pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); (S + 16, S + 24); (S + 64, S + 72)] m5) as MU6.
      pose proof (wmono_refl psegs m5) as WM6.
      (* + 0x7c: lui a0,4 ; mv a1,s1 ; ld a2,64(s1) = zalloc ; add a0,a0,-204 ; sd s1,0(s0) (strm) ; sw a0,8(s0)
         (mode := HEAD) ; sd s0,56(s1) (strm->state) ; beqz a2 (zalloc is set: the inlined inflateStateCheck passes) *)
      match type of PVB with ?T => change (hide T) in PVB end. unfold hide in PVB2.   (*            PVB2 for PVB, RA5 hidden *)
      match type of RA5 with ?T => change (hide T) in RA5 end.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. bf B8.
      (* li a0,5 ; li a2,15 ; sll ; sll ; add ; add ; sd a0,16(s0) (wrap, reqwrap := 5) ; sd a2,64(s0) (reqbits,
         wbits := 15) ; mv a0,a1 ; jal inflateReset *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      unfold hide in PVB, RA5. match type of PVB2 with ?T => change (hide T) in PVB2 end.
      match type of MU6 with munch _ _ ?mm => rename mm into m6 end.
      (* the two 8-byte stores as their int halves *)
      first [ match type of C16 with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] => pose proof (ZiReset2KitP.rw_cells_split8P _ _ v C16) as H16 end
            | match type of C16 with ?T => idtac "INIT-C16" T end; fail ].
      apply rw_cells_cons2 in H16. destruct H16 as (C16a & C16b).
      cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in C16b. replace (S + 16 + 4) with (S + 20) in C16b by lia.
      apply (c4_low _ _ _ 5) in C16a; [| reflexivity]. apply (c4_low _ _ _ 5) in C16b; [| reflexivity].
      first [ match type of C64 with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v)] => pose proof (ZiReset2KitP.rw_cells_split8P _ _ v C64) as H64 end
            | match type of C64 with ?T => idtac "INIT-C64" T end; fail ].
      apply rw_cells_cons2 in H64. destruct H64 as (C64a & C64b).
      cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in C64b. replace (S + 64 + 4) with (S + 68) in C64b by lia.
      apply (c4_low _ _ _ 15) in C64a; [| reflexivity]. apply (c4_low _ _ _ 15) in C64b; [| reflexivity].
      (* inflateReset:        's run re-cut on the 1.4 code (H_ir2RunP.ir_run_keep): reqbits = wbits, nothing freed *)
      assert (SPZ : bv_unsigned sp + -32 = bv_unsigned sp - 32) by lia.
      eapply (H_ir2RunP.ir_run_keep FR' fc' (bv_unsigned sp + -32) lo pv S
                ltac:(clear - LOSP; lia) ltac:(clear - SPAB AB; lia) ltac:(clear - PV0 PV8 PVB AH; lia)
                ltac:(clear - ES RA1 RA2 RA4 AH; lia) ltac:(clear - PVB ATL; lia) ltac:(clear - ES RA4 ATL; lia)
                ltac:(clear - AL ATL; lia) ltac:(clear - ES RA5; lia) ltac:(clear - PVB; lia) PVS)
        with (W := 0) (rb := 15) (wbits := 15) (rqw := 5) (za := (symaddr ((SymR2P.s_fa_zalloc_hook + 0x0)%Z))) (zf := (symaddr ((SymR2P.s_fa_zfree_hook + 0x0)%Z))) (mode := 16180)
             (p96 := Z_to_bv 64 0).
      + unfold H_reset2P.ir2_pre. rewrite SPZ.
        split; [exact ST5|]. split; [exact MI5|]. split; [exact Z56m|]. split; [exact ZZA5|]. split; [exact ZZF5|].
        split; [apply (proj2 (rw_cells_cons2 _ _ _ _ _)); split; [exact C0| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; exact CM]|].
        lia.
      + exact C16b.
      + exact C64a.
      + exact C64b.
      + exact C88.
      + lia.
      + lia.
      + lia.
      + lia.
      + intros (NE & _). apply NE. reflexivity.
      + exists (Z_to_bv 64 5). exact C16a.
      + unfold H_ir2RunP.ir_old.
        split.
        { apply (cells8_c8 _ _ [C4 (Z_to_bv 64 16180); C4 (Z_to_bv 64 0)]); [| reflexivity].
          apply (proj2 (rw_cells_cons2 _ _ _ _ _)). split; [exact CM|].
          cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]. replace (S + 8 + 4) with (S + 12) by lia. exact Q12. }
        split; [eexists; exact Q24|]. split; [eexists; exact Q32|]. split; [eexists; exact Q48|].
        split; [eexists; exact Q56|]. split; [eexists; exact Q72|]. split; [eexists; exact Q80|].
        split; [eexists; exact Q96|]. split; [eexists; exact Q104|]. split; [eexists; exact Q120|].
        split; [eexists; exact Q128|]. split; [eexists; exact Q160|]. split; [eexists; exact Q7160|].
        split; [eexists; exact Z16m|]. split; [eexists; exact Z40m|]. split; [eexists; exact Z48m|].
        split; [eexists; exact Z88m| exact Z96m].
      + intros m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 ST7 N68 NEW7.
        (*            tr7 is defined before init_post_ok now (both lemmas use it) *)
        match type of FR5 with rw_cells _ _ ?A ?cs => assert (FR7 : rw_cells psegs m7 A cs) by tr7 FR5 MU7 WM7 ARB end.
        apply implM_prefix'.
        replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0xc4)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0xc4)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        (* + 0xc4: beqz a0 (taken, to + 0x138) ; li a3,0 ; ld ra / s0 / s1 / s2 ; addi sp ; mv a0,a3 ; ret *)
        match type of PVB with ?T => change (hide T) in PVB end. unfold hide in PVB2.   (*            PVB2 for PVB, RA5 hidden *)
        match type of RA5 with ?T => change (hide T) in RA5 end.
        zstep. bt B9. zstep. zstep. zstep. zstep. zstep. release_frame FR7 ST7 (bv_unsigned sp). zstep. zstep. zstep.
        unfold hide in PVB, RA5. match type of PVB2 with ?T => change (hide T) in PVB2 end.
        apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done. cbn [fst snd].
        apply implM_modify_ret'. apply evt_done.
        (* ---- the post ---- *)
        (*               (3): the post is init_post_ok (above), at the facts it reads *)
        exact (init_post_ok d st LB LBL HA m m0 m3 m5 m6 m7 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t0m t1m t2m a6m a7m t3m t4m t5m t6m z11 z12 z14 z15 FR' fc' lo ab pv errv3 q1 pst3 A1 S body1
                 HP ATL LOSP SPAB AN0 AN1 PV8 PV0 PLC PVAB PVB K0 K8 K12 K24 K32 K36 K92 K104 ZOP MU WM
                 FRM3 HP3 SO3 AEF3 AUX3 RP3 ES RA1 RA2 RA4 RA5 ERR3h PVS ZZA3 ZZF3 BODYh MU5h WM5h ZBh Z56m MU6 WM6 C0 C16b C64a
                 MU7 WM7 MI7 N68 NEW7 ST7).
  Qed.

  Theorem init__P2 : inflateInit__stmtP2.
  Proof.
    unfold inflateInit__stmtP2. intros until errv.
    intros HP LBL0 ALLOCINJ ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZSF PV8 PV0 PVBLK PVAB.
    destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)).
    match type of RL with ?T => change (hide T) in RL end.   (*               speed: the nat equation over 4096 out of every lia *)
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
    unfold ZI_STACK_P in LOSP. unfold ZI_TICKS in AN1. unfold ZSTRM_SIZE', P_ZLIB_VERSION_STR', P_INFLATEINIT_ in *.
    (* the z_stream's block: off the image, below ATOP *)
    rename PVBLK into PLC.
    assert (PVB : (pv + 112 <= ATOP /\ (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv))
                  \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2^47 /\ AddrP.img_hi <= pv /\ ATOP <= pv)).
    { destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)]; [left| right; lia].
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP PBin) as (QB0 & QB1 & QB2 & QB3 & QB4). lia. }
    (*               speed (     step 2): the placement disjunctions out of the stepper's lias. PLC hidden (plc destructs
       it through hide). After the prologue, each zstep run sees PVB2 (2 cases: the frame below sp lies apart from the
       z_stream) in place of PVB (3 cases; the prologue's z_stream store needs its image part); outside the runs PVB is
       visible and PVB2 hidden *)
    match type of PLC with ?T => change (hide T) in PLC end.
    assert (PVB2 : pv + 112 <= ATOP \/ bv_unsigned sp <= pv) by (clear - PVB; lia).
    match type of PVB2 with ?T => change (hide T) in PVB2 end.
    destruct (fresh_split m pv ZSF) as (Z0 & Z8 & Z12 & Z16 & Z24 & Z32 & Z36 & Z40 & Z48 & Z56 & ZZA & ZZF & ZOP & Z88 & Z92 & Z96 & Z104).
    clear ZSF.
    (* the cells the prologue only keeps, hidden from the stepper *)
    assert (ZKh : hide (rw_cells psegs m pv [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegs m (pv + 104) [C8 (Z_to_bv 64 0)])) by (unfold hide; tauto).
    clear Z0 Z8 Z12 Z16 Z24 Z32 Z36 Z40 Z56 Z88 Z92 Z96 Z104.
    assert (ERRh : hide (rw_cells psegs m RERRNO [C4 errv])) by exact ERR. clear ERR.
    unfold P_FA_ZALLOC_HOOK'', P_FA_ZFREE_HOOK'' in *.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    unfold zliftD. apply implM_getD'. unfold Inflate.inflateInit2_m.
    apply implM_prefix'.
    (* li a3,-6 ; beqz a1 ; li a4,112 ; bne a2,a4 ; lbu a1,0(a1) ; li a2,49 ; bne a1,a2 ; beqz a0 *)
    zstep. zstep. bf B0. zstep. zstep. bf B1. zstep. zstep. zstep. bf B2. zstep. bf B3.
    (* zlib 1.4, plain: the two hook tests come before the frame: ld a3 = zalloc ; sd zero,48(a0) ; beqz a3 ;
       ld a1 = zfree ; beqz a1 *)
    zstep. zstep. zstep. bf B4. zstep. zstep. bf B5.
    (* addi sp,sp,-32 ; sd ra / s0 / s1 / s2 *)
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
    (* mv s1,a0 ; ld a0 = opaque ; lui a1,2 ; addw a2,a1,-1016 (= 7176) ; li a1,1 ; jalr a3 (the zalloc hook;
       ra = + 0x60) *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    (* the memory after the prologue is [m0] below, whatever name the stepper gave it *)
    match type of MU with munch _ _ ?mm => first [constr_eq mm m0 | rename mm into m0] end.
    (* the hook's PRE at m0 *)
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32) by (rewrite unsigned_lit by lia; lia).
    unfold hide in ERRh.
    assert (ERR0 : rw_cells psegs m0 RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERRh| exact MU| exact WM| cbn [disjoint_from]; unfold RERRNO; simpl_sizes; lia]. }
    assert (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)]).
    { constructor; [left; cbn [fst]; lia| constructor; [| constructor]].
      plc PLC. }
    assert (HP0 : RHEAP st (LB ++ LBL) m0) by (eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| exact WOKS]).
    assert (AUX0 : rauxv_ok m0 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]. }
    assert (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x60)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab).
    { unfold hook_preR. rewrite USP.
      split; [exact HP0|].
      split; [unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
              exists rest; split; [exact RL| exact EXT]|].
      split; [exact ERR0|]. split; [exact AUX0|]. split; [exact MI|].
      split; [match type of ST with stk _ _ _ ?h => replace (bv_unsigned sp - 32) with h by lia; exact ST end|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
      split; [lia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [lia|]. exact CFG. }
    clear RL.   (*               speed: a nat equation over 4096, dead from here, kept out of every later lia *)
    unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log].
    destruct (allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:GB1.
    - (* the state's zalloc is refused: Z_MEM_ERROR *)
      cbn [Prog.mbind fst snd].
      eapply evt_cut.
      { eapply ZAD with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
      cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2
                            & E1 & FRM' & HP' & ALLOCINJ' & MI' & ST' & ERR' & AUX' & RP').
      subst ms1. rewrite USP in RP', ST'.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x60)%Z)))) with (Z_to_bv 64 (symaddr ((SymR2P.s_inflateInit_ + 0x60)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegs m2 A cs)
          by (eapply rpres_rw_cells; [exact RP'| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      (* beqz a0 (taken, to + 0x10c) ; li a3,-4 ; j ; ld ra / s0 / s1 / s2 ; addi sp ; mv a0,a3 ; ret *)
      match type of PVB with ?T => change (hide T) in PVB end. unfold hide in PVB2.   (*            PVB2 for PVB in the run *)
      zstep. bt B6. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR1 ST' (bv_unsigned sp). zstep. zstep. zstep.
      unfold hide in PVB. match type of PVB2 with ?T => change (hide T) in PVB2 end.
      apply evt_done.
      cbn [rev app zg_log replayD zg_tick].
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      (* the z_stream at m2: fresh as it was, msg = 0 *)
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      assert (FRESH2 : rw_cells psegs m2 pv fresh_zstream_cells').
      { unfold P_FA_ZALLOC_HOOK'', P_FA_ZFREE_HOOK''.
        apply fresh_join.
        - assert (C : rw_cells psegs m0 pv [C8 (Z_to_bv 64 0)]) by zs_to_m0 K0 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 8) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K8 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 12) [CB 4 (zb 4)]) by zs_to_m0 K12 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K16 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 24) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K24 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 32) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K32 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 36) [CB 4 (zb 4)]) by zs_to_m0 K36 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K40 MU WM. zs_over_hook C RP' PLC.
        - zs_over_hook Z48 RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K56 MU WM. zs_over_hook C RP' PLC.
        - zs_over_hook ZZA RP' PLC.
        - zs_over_hook ZZF RP' PLC.
        - zs_over_hook ZOP RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K88 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 92) [CB 4 (zb 4)]) by zs_to_m0 K92 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K96 MU WM. zs_over_hook C RP' PLC.
        - assert (C : rw_cells psegs m0 (pv + 104) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K104 MU WM. zs_over_hook C RP' PLC. }
      assert (MSG2 : rw_cells psegs m2 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_hook Z48 RP' PLC.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM'|].
      split; [apply sd_alloc_n_selfx|].
      split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by lia; unfold ZI_TICKS; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP'|].
      split; [reflexivity|].
      split; [unfold dd_tick in ALLOCINJ'; exact ALLOCINJ'|].
      split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|].
      split.
      { eapply rpres_trans.
        - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
          constructor; [right; cbn [fst snd]; split; lia| constructor; [left; cbn [fst snd]; intros a Ha; unfold ziiX, ZSTRM_SIZE'; left; lia| constructor]].
        - eapply rpres_weaken; [exact RP'| lia| auto| intros a Ha; right; exact Ha]. }
      cbn [zr_rc zr_strm zret0 zs_msg zs_set_msg zc_strm]. split; [unfold Z_MEM_ERROR; lia|].
      split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact FRESH2|].
      exists 0. split; [reflexivity| exact MSG2].
    - (* the state's zalloc is granted *)
      (*               (3): the granted branch is init_granted (above), at this point's context *)
      exact (init_granted d st LB LBL HA m m0 ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
               lo ab pv errv rest junk HP LBL0 AR NC EL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC
               PVAB PVB PVB2 ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1).
  Qed.
End InitP.

(** the hook steps from malloc's contract (pc-inflate's HookRawPProof), as ZiSetdictPProof discharges them *)
Section Discharge.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.

  Theorem init__P2_ok : inflateInit__stmtP2.
  Proof. exact (init__P2 HookRawPProof.zalloc_hook_denied_ok (HookRawPProof.zalloc_hook_granted_ok MALLOC)). Qed.
End Discharge.
