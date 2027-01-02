(*                   (api r2          UBSAN pin         , lps         ):                           , the UBSan (DU) twin (   )
   of       's D17b/DP/Tr2/Sp/P_fr_note.v (md5         ); its note_siteP proves                                 's body.
   Changes: (1) names: D17b.DP -> D17b.DU, AddrP -> AddrU, DPImg -> DUImg,            ->           ; the DU P_fr_lib twin sits at
   D17b/DU/Tr2/Sp/P_fr_lib (           ,         ); (2) C1's 7th pactx_ok name PKC is plain-only (DU pactx_ok has six conjuncts):
   the two destructs drop it; (3) the r2 UBSan frame literals: frame 1328 -> 1312, locals 1168 -> 1152, V 520 -> 504, the stack
   words' bound 80 -> 48 (DU P_BANDC_OFF: the scratch band [SPF, SPF+48) below band C, as du/note_siteP_r2.v); (4) DU P_vnote's
   note specs take vA mod 8 = 0 (lia from ac_sp F mod 16 = 0); (5) the DU P_fr_lib.spriv_frame states its two disjointness
   premises with P_V_OFF / P_LOCALS_OFF / P_TR_FRAME (plain: literals), so the two lia bullets unfold those names. *)
(*                   (api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/P_fr_note.v = w2 D17b/DP/Sp/P_fr_note.v (md5         )
   retargeted to the r2 vocabulary (    path, same names; owner        by agreement with       ). Changes: imports (Tr2/PSpFrame,
   Tr2/ArmStmtP, Tr2/PSpInv,           's Tr2/Pf/P_fr_lib (   ), Tr2/Seg/SegBase for the 11-15 PSpFrags helpers spctx_ok /
   spconst / dconst, Tr2/Sp/P_vnote); the r2 frame literals: frame 1344 -> 1328, locals 1184 -> 1168, V 536 -> 520, the arms'
   outgoing-args band 96 -> 80 (r2 P_BAND_OFF). *)
(*                       (G2 ORIG_S): Orig/ edition r0b of                  ,                 issued-build text
   (md5                                 ; inlined design, frame 1344; target_run equal to the original up to relocation,           
                                a56b1ab7). Mechanical part by                          imports to the Orig/ twins;
   every address literal by        scan r3 (60c4311b) or by MEANING (       data-object names 2105bf23). NOT COMPILED. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_vnote.                  
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.   (* LAST;        r2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_model PA_note.   (*      vnote_d / vnote_em are PA_model's (one constant); PA_note.vnote_wf *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_fr_note () := KReplay.lz_vm "##tEI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib5Frame3ivlI!ub=Z00I!t-V7DslSpec6DState6dstate!tzY6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj!uCY!v7'5VmRep>!uP$inj_cellsC:!swU4D17b2DU5DUImg5pseg!snf:PAEF_BLOCK!sse8!ss$EXT!{025Logic3and!{']4Step8rw!v_%K!|9A2I!|9[Cells4cell00K!skf4C!#40?7Z_to_bv!#43=Z!#3f-!ud81C56Stdlib6ZArith6BinInt1Z3add!u<g2C!~ye9d_sched3!ssj!|`$_n!uUg1!t`W4!t]$Prelim7zlength!|QW6Common3Dsl8DslBytes4byte!ssf!vJ%!w=$_ext!w?f5d_cfg!~>82ex!#:b3!s@'q!#:|=3nat00C!#;e;!vy&!sF13Nat3subK!s|@2!sEA1!ySg5!u0<3app!sC,5Lists7ListDef3map!#=f`5munch!sjbwmonoC<!#8G\3Tr22Sp9P_fr_note5wnote!#4@;2le!#AdF1K!#98;1!uiaB!#99&_transport!uvp>!uv$_disjoint!v#<6of_natC!z@`:!u@%sizeC4!t7&9micromega;ZifyClasses7rew_iff!#8y<max!#9|?!#9\=sub!tMB5mkrelC!xC77iff_sym!t,34Znat5Nat2Z7inj_iffK!#3c:1!tMB6mkapp2!t1+5!t0$8PeanoNa!#3S'!tQ>;inj_sub_max!sM>9is_nonneg!vL<8max_spec!#6%8or00!|L>tI!u`5:ZM!uk,!sW$!y_$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Li<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#Cd=!ur$1!sF<!#PG&2!utF6!tWE3!smF3!x6<8B!sJ&C!z_@CZ!sT$Checker_sou!xk?bool!#TP-!sF81!t@A=!t@0C!{[<4find!|@@!#:382ex!#:2]Cells8!#7m$!#8\\3Mem5wr!sh^!#;c$=!#:U&_from!uKhwf!uK_8byte!v8_!tZ%;!tZ%!ss$!#9{78eq_ind_rI!#J$\!#XO$!s,%!#XO_<!s,%Blocks5blockC;!#@1`8ArmStmtP:scratch_okC!#Xg]8zt_in_ok!#Jqe3d_t!tZ_9zt_out!uHb:zt_dic!smc9zt_w!v8$!#5+<prod!#5+>!sF$1!#Z,d<PDSL_STATICS!#MV5;of_num_uint!t\26!#D-$4uin!#5N47Decimal!sD%:!sD@3!sD@;!sD@4!sD@!tdA8!sD@5!sD@6!sD@9!w__=R!~:%_iface5RHEAP!#:1'!#P0$4List2In!#5HZ8RunConst4ATOP!sld7ATOP_lo!ul_>!ul0PG!um$_block_range_proof!vwm<r!t'-!#70j8blk_addr!swpsiz!#S4<6modulo!t?X!#[P$7RunDraw:atop!v-%!#@r?3!#FVH5!#DZE5!{?79in_or_app!#B'8or02!#M/75False!#653!s],!#H`6!#M0:2!u\D5Psatz!#G]7!sO82!tLN1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ====================================================================== *)
(** ** Footprints "the spine's stack window, or exactly the stdout FILE / its buffer" *)
(* ====================================================================== *)
Definition wnote (W : list (Z * Z)) (lo hi : Z) : Prop :=
  Forall (fun iv : Z * Z => (lo <= fst iv /\ snd iv <= hi) \/ (fst iv = RSTDOUT /\ snd iv = RSTDOUT + 232) \/ (fst iv = RSTDOUT_BUF /\ snd iv = RSTDOUT_BUF + 1024)) W.

Lemma wnote_disjoint : forall W lo hi A n, wnote W lo hi -> (A + n <= lo \/ hi <= A) ->
  (A + n <= RSTDOUT \/ RSTDOUT + 232 <= A) -> (A + n <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) -> disjoint_from W A n.
Proof.
  intros W lo hi A n HW HA HB HC. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Lemma wnote_outside : forall W lo hi x, wnote W lo hi -> (x < lo \/ hi <= x) ->
  ~ (RSTDOUT <= x < RSTDOUT + 232) -> ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024) -> outside W x.
Proof.
  intros W lo hi x HW Hx HB HC. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Lemma wnote_of_wbelow_app : forall W lo hi, wbelow W lo hi -> wnote (W ++ [(RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]) lo hi.
Proof.
  intros W lo hi HW. apply Forall_app. split.
  - eapply Forall_impl; [| exact HW]. intros [l h] [F1 F2]. left. cbn in *. lia.
  - constructor; [right; left; cbn; lia|]. constructor; [right; right; cbn; lia| constructor].
Qed.

(** a prefix of stored words as the va_list tail (the P callers store the >6 arguments at [SPF, SPF+8k)) *)
Lemma bytes_at_u64s_prefix : forall m A (ws : list word) (rest : list byte) k,
  bytes_at psegs m A (u64s ws ++ rest) -> bytes_at psegs m A (u64s (firstn k ws)).
Proof.
  intros m A ws rest k B. rewrite <- (firstn_skipn k ws) in B. rewrite u64s_app, <- app_assoc in B.
  exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)).
Qed.

Lemma mod16_mod8_off : forall sp k, sp mod 16 = 0 -> (sp + 8 * k) mod 8 = 0.
Proof.
  intros sp k H. pose proof (Z_div_mod_eq_full sp 16) as E. rewrite H, Z.add_0_r in E. rewrite E.
  replace (16 * (sp / 16) + 8 * k) with ((2 * (sp / 16) + k) * 8) by lia. apply Z_mod_mult.
Qed.

(* ====================================================================== *)
(** ** Length facts of the kit's renderers (the lines are short: vsnprintf's int result, the 239 clip) *)
(* ====================================================================== *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma udecN_length : forall n, (1 <= length (udecN n) <= 24)%nat.
Proof. intros n. unfold udecN. apply udecZ_length. Qed.
Lemma hex_aux_length : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_length : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_length. reflexivity. Qed.

(* ====================================================================== *)
(** ** The D-state after a note, and the bridge to the P-monad core *)
(* ====================================================================== *)
(*            (      's request       ): the 11-15 text defined vnote_d / vnote_em here AND in PA_model (same bodies); on r2
   they are PA_model's, so the note posts of P_fr_note, P_arm_note and A_noteGO name one constant. *)
Abbreviation vnote_d := PA_model.vnote_d (only parsing).
Abbreviation vnote_em := PA_model.vnote_em (only parsing).

Lemma vnote_d_same : forall fold l (d : DS),
  d_arena (vnote_d fold l d) = d_arena d /\ d_h (vnote_d fold l d) = d_h d /\ d_t (vnote_d fold l d) = d_t d
  /\ d_blocks (vnote_d fold l d) = d_blocks d /\ d_prog (vnote_d fold l d) = d_prog d /\ d_cfg (vnote_d fold l d) = d_cfg d
  /\ d_sched32 (vnote_d fold l d) = d_sched32 d /\ d_alloc_n (vnote_d fold l d) = d_alloc_n d
  /\ d_pc (vnote_d fold l d) = d_pc d /\ d_fe (vnote_d fold l d) = d_fe d /\ d_live (vnote_d fold l d) = d_live d.
Proof.
  intros fold l d. unfold vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.

Section FrNote.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis TW : towrite_stmt.

  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  (* -------------------------------------------------------------------- *)
  (** ** transports across a note's footprint *)
  (* -------------------------------------------------------------------- *)
  Lemma arena_chain_frame_note : forall st LB m m' W lo hi head ar LA,
    arena_chain psegs m head ar LA -> RHEAP st LB m -> (forall b, In b LA -> In b LB) ->
    munch W m m' -> wmono psegs m m' -> wnote W lo hi -> ATOP <= lo ->
    arena_chain psegs m' head ar LA.
  Proof.
    intros st LB m m' W lo hi head ar LA CH HP SUB MU WM WB CE. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & R5). cbn in R4, R5.
      (*             the one-line [cbn; lia] x3 took 6 s on r2; the case split on R5 made explicit *)
      eapply wnote_disjoint; [exact WB| | |].
      { left. cbn. lia. }
      { cbn. destruct R5 as [R5|R5]; [left|right]; lia. }
      { cbn. destruct R5 as [R5|R5]; [left|right]; lia. }
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  Lemma allocinj_cells_frame_note : forall m m' W lo hi (d : DS),
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' -> wnote W lo hi -> AddrU.img_hi <= lo ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d.
  Proof.
    ltac2:(KReplay.run1z (kr_t_P_fr_note ()) [] "#''tp%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;Q10Q11Q!sG%9O1S1:O1pB1!t7$;Q1;g002]S1<g003=!s[$4?S1=Q1=g004]g005iS1>g0072S1?g0083S1@O3g0096S1AQ1?Q1@g00:GS1Bg00;OS1Cg00<\S1Df5f0O7g00=gS1Eg00>BS1FQ1Bf6Q!sL$?HS1Gg00?hS1Hg00@mg00B2S1IQ19g00BXS1JQ!uc$2!tm$C6S1KQ1HO1O3S1LO4Q1EQ!sy&g00CVS1MQ1CQ1JQ!v:%NO2S1OQ1GQ!t/$D3S1PQ1IQ18g00E8S1QQ1>!u<%f1O4O2O1!sS%Q!sN-FES1R!sN6!tX'O3!tW0Q!tR,6O1S1SO2S1T!tR+GRS1U!t&+HWS1Vg00I_S1Wg00JlS1Xg00L>S1Y!tB11O2!tF24g00MGS1ZQ1<Q1:O1S1[Q1[Q!w3$MaS1\g00N;S1]g00NZS1^Q1:f0O2S1_g00O:S1`g00OQS1aQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00P0O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$>S1bQ1^Q1WQ1XQ!%a3-2O4O1S1cO2O2O3!%bE%7Q1D!%b2'POS1dQ1bg00QTS1eQ1:g00R1S1fQ1=Q1:Q1IQ!%g%$gQ1cO4f0O3O2!%b%-O2i204restpB0120!t;$2g00RMS1hf5f7f6O3g00SQS1iQ1Bf8f7!s7$TUS1jf7f6f5!s6$UhS1kQ1JQ!%i33!s%Ag00VDS1lQ1l!%fr$!v2$mO!vUDnf7O2Q!%h\&Q1BQ1CQ1Df:f6O7!%if$!s+5f0!vg&8!sT$!%gr/9Q!%gZ&!%g,'Q!%gP-4!%gP7Q!%gK-4!%gK@9Q!%g8&Q!%g3&Q1V!xj64!%fw8Q1ZQ!%fj&Q1\Q1]Q1_Q1`Q!yZ;5!yZ%o!yZ0:!yZ+Q!yU$Q!yP$Q!yK,gQ1o!yC9!y;/!uM,:!vWB5!vWE5!vWA:!vW=o!vEf6!vE%p!vE0;!vEFp!vECQ1hf9f;f:O3Q!|N%<f;O3Q1jf;f:f9O3Q1kQ1nf;!{28>f:!{2F<!wFB7!wFE7!wFA=!zwK8!zwj9!wX%q!wX0>!wXFq!wXEE!su,!uK;q!u9f:!u9%r!u90?!u9Fr!u9AQ1hf=f?f>!yi+@f?!yi%?f>f=!yi+?!yi8Bf>!yiF@!x_K;!x_j=!vL%s!vL0B!vLFs!vLC!tWR>!tW%t!tW0C!tWFt!tW?Q1hfAfCfB!w{+DfC!w{%CfBfA!w{+C!w{8FfB!w{A!uUL@!uU%u!uU0E!uUFu!uU9!tF-^Q1:f1O2!tM?A!tM%v!tM0F!tMFvO4f1!tM3Q1hfEfGfF!vt+HfG!vt%GfFfE!vt+G!vt8JfF!vtA!uN-3!uNAC!{m+!uK'I!uKF!sj1D!sj$4f4!u]7HfJfI!u]+KfJ!u]%JfIfH!u]+JO2g00ViS1w!tT&M!#BpE!#BY$!s/+lQ14!#B@$x!#BaBy!#Ax1MQ1MQ1yQ!&&_$z!#:2>I!#:2DI!#:24S1{O4S1|!tA6SO2S1}!#4bGI!zC%~!#4e2S20O4S21!#3:SJ!sw$22O2S23!xr-N!wDL!wG%!w7C24!yhB22O4S25!#46<S26O2S27O2S28!yD$WDS29Q1BfLfNf!vi%LfEf3f2g00XUS2:fLfKfJQ1yg00Z1S2;g00ZQS2<Q1L!te%=f1g00[ZS2>!|C09O2S2?!vX1~O2S2@O2S2AO3S2B!sW$=Q2;Q2?O1S2Cg00\AS2Dg00\^S2Eg00]<S2F!vj:7!v<,G!s/'H!su$@O1S2I!}K%S2Jg00]YS2K!tm$=!tv%O1Q2;!tP%O1!s?$]g00^>!tc+f1!sI$f0O1O3!sZ%f1f0O3g00^[!s1$2O3i211y!w#$1i221x!s1$2S2LQ2?Q!uH$_>S2M!sy$CO2Q2A!tP$=Q2DQ2EQ2F!so&2i231m!sd$3i241n!s1$4S2NQ2HQ2I!ww$_XS2O!tz%!uA'!&6z%`>S2P!uq$!s%%Ng00`^S2QQ1b!sg$!tP%HO2S2RQ2@Q2I!s:'IO2OBO<f5O4S2SQ!vL$aES2TQ23O1S2UQ1k!ty$;!s7$O2S2VQ2T!xV&;O2S2WO1S2X!sN-W!sN%Yg00ajS2Z!ua%!tW$;!|V9L!|V%[O2!sa%\O2S2]g00bLS2^!&4O$bfS2_!sq$\O2!wn'D!s7'S2`Q2\!{d%E!tZ$\Q2E!sO,`Q2EO3O!}`$a!wE+!tb?M!tb%b!tb%O2S2cQ1=p-0!w=$Kg00cBS2dO1Q1<Q2dO1g00cnQ1=f!u9$eg00dLS2f!yy$g00djS2gg00eNS2h!s;'f9S2ig00fXS2jQ2jg00g8S2kg00gXS2lQ!sQ&Q2iQ!sG$Q!sB$h<S2m!xj%hgS2n!ta$n!y<$iJS2og00j1!s;$3O2S2pO4g00jTS2qO7S2rg00k4S2sQ2j!tT$kVS2t!t97Q!tP9Q!tK'l:S2u!v~$!tQ%yO2S2v!s4'!&<z'3S2wQ2oQ2pO4Q2qO7g00l]!t$7f3O6S2xO7O8g00mA!sJ,kO2S2yg00mcf0f2Q2Mg00nUS2zg00o5S2{!x[%!s6%Uf0f2O2Q2{O3dg010!}/$2Ef1O3O4S2|i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!}N$8i294__p!s4%9!y%'kQ1nf0O2S2}Q2^!s6$!#6U$!u~'S2~f1O2f2O2!#?W'128!s+$9f0Q1kfP!vb$fQf6O3i2:7__arith!tS$:i2;2z5!s2$;i2<2H!s2%<i2=5cstr0!s5$=i2>4cstr!s4$>i2?3LR!sA%?!tf02=O2S30fKO2Q1kfJ!tI$O2eQ1KQ!{>110`S31!wO&!{7%Q!yGVQ!xt&!y4+!#;X7!s2+!#@012!#[o/32O!#;w=O1S33O2S34!z/&!tfB!{&$34!ti7lQ!#]&-S35!{6$36!u@$v!t,&O7Q2yQ2|!yd%!yX%!yO%!w8&2~Q33!w-$Q1MQ33Q35O2S37!|A%38O2f!wi%:!sW&30!sW%38!wX6Q!wS~!wS$l!wY7!#@B,!wDCO1S39O2S3:!wFO:!t\,2GO1S3;!w2%<!w2U9!w2,9Q3;O2S3!#4M%3>!w289O2Q3>O2eO9O:Q1wQ1|Q28Q!#AX/zQ1{fAf3f2Q!#AS+zQ2;Q2<Q1{!um%?f1Q2SQ2JQ2UQ2VQ2XQ2YQ2]Q2aQ!#980!xA12e!x<,g!vJ9rQ!#7Y%!x^Yu!s+-!#7J'N!w%%@!xw-5O1S3AO2S3BO3S3C!#7`/Q!#7C$!wI;!#5v$!#5n/!#5d/zQ!t$%D!#5_Ez!#5_&!ws%!s+$;!s+$<!s+$=!s+$>!s+$?!t21?O2S3E!#50,z!#507!|Vh!v?%!#3pI!#3>$3@!{2K3D!#3>'37!u=$S3F!{#5E!#33%F!u[~2oQ!~,J!}g%!u[Q!}g&3=!u[&G!u[8!}\$G!}\-21Q27!}\1}Q20f=!}\2}!}\&20!}\%H!}\~!}\vS!}\%IQ!}I%J!}Io}!}I&K!}IF}!}IZ}Q3HO2S3L!}I-}!}I~J!}IUI!zlLK!}I0}O2S3M!zl5L!}I&M!u[~!}IT!u[P!}I-!u[$N!u[8!}I$N!}I&g011>Q1[Q26f9!}V$B!#ZM'!#WjC1~O4f9!#Wg0S3OO4f5!~@024Q3Of4!~@$1Eg011XS3P!#Ym$!sB$O4g012_S3Q!s;+!~\%3OO1O1!sE$3aS3R!ss%!#=V%!tj425f:!#YE11O1O3f4Q!t=%P!uJF!#Pb0K!#`x%;!#`x4Eg014mS3S!#[0B[O4f<!vD3TO1g0164S3UQ1BfQQ24g0179S3VQ3TO1O4Q!v+%R!uh?!t60bO4f=!uv64Q3R!t/$!smH!uw2N!uw&>!u73W!vz%!#eY'3SQ3WO1Q!uF%T!xG$V!t:QO!t:&?!u;4!v''U!u<ZP!t$&@!v=81[Q2Ri2@2bspB012@Q1[!#^',!t:0f0!sg3Q2H!u}$12@Q2:fUfTfS!tuZRO4O1S3XO4fBO3S3Y!t:3S3Zf:g018CS3[!tn$H!s+$!#7^&24f0O2S3\fU!#7]$TQ24!#]E$A1z!uS$AQ!#a11BO2S3]!#a1/3XO2S3^O2S3_!#_3%!v%$3]O1S3`!#Z+23^O1S3a!#`N%3bQ!#`I>2LQ3]Q3`!#]f%3`O2Q3_Q!#^w$3aO2Q!#^r6Q!#^m0Q!#^h+RQ3^Q3a!su'a!#^]%>O4Q3b!#^7&!#[r3S!#lt$S3cO1Q!#^G'3cO1O2!#^l+DO2S3d!sH0d!sH%!#^aEU!#n#%!t5$eO2!wl$EQ!#^Q$!s7$!#^Q-3eO2S3fQ3e!#^Q,3e!#^Q-3f!#^Q'!#^NGV!tO,O2!#AX~!#AXHn!s+$4O2S3g!s4'H!yH%h!#AUm24!#df$3i!#AUBY!t\$fZf?!#AUO3ifT!|k%S!|k&eQ3Zf0Q3YO1S3jO6Q!}R53\!#?j-!u|%k!#lY%A!#?Txh!#B1Tg!#?TKi!#Ac%kO2S3l!#?L'3leQ3ZQ!u{>!#@2+!u{%m!u{~!u{+!#BQO!u{P9O2Q3mO2S3n!u{,n!u{+O9i2B3CS4!sA$Bi2C3_H0!ug$Ci2D2_H!s2$Di2E3Hwf!s3$E!#my$n211100001012!s/$00i2F1!sX%F!sK=O:O4!s$'!#|95MfIO7ei2G2GT!sq$Gi2H2WB!s2$Hi2I2WM!s2$Ii2J2MU!s2$Ji2K2A4!s2$Ki2L2LR!s2$L!tU=!tu%!s+$0!sL'0!sL-122!sL+i2M2A3!s2$M!sR7!sx/i2N2A!yJ%N!tLCi2O2A!#fs$O!s~EP1d!s1$Pi2Q2hi!s2$Qi2R2lo!s2$Ri2S1W!s1$Si2T2m'!s2$!vd%3o").
Qed.

  Lemma stdout_ptr_cells_frame_note : forall m m' W lo hi,
    stdout_ptr_cells m -> munch W m m' -> wmono psegs m m' -> wnote W lo hi -> AddrU.img_hi <= lo -> stdout_ptr_cells m'.
  Proof.
    intros m m' W lo hi UU MU WM WB GT. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UU as [U1 U2]. split.
    - eapply rw_cells_transport; [exact U1| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
    - eapply rw_cells_transport; [exact U2| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
  Qed.

  Lemma prelro_cells0_frame_note : forall m m' W lo hi,
    prelro_cells0 m -> munch W m m' -> wnote W lo hi -> AddrU.img_hi <= lo -> prelro_cells0 m'.
  Proof.
    intros m m' W lo hi UR MU WB GT a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha).
    apply MU. unfold wz. rewrite unsigned_lit by lia. eapply wnote_outside; [exact WB| lia| lia| lia].
  Qed.

  Lemma bytes_at_block_frame_note : forall st LB m m' W lo hi b A bs,
    bytes_at psegs m A bs -> RHEAP st LB m -> blk_addr b <= A -> In b LB -> A + zlength bs <= blk_addr b + blk_size b ->
    munch W m m' -> wnote W lo hi -> ATOP <= lo ->
    bytes_at psegs m' A bs.
  Proof.
    intros st LB m m' W lo hi b A bs BA HP IB HIN END MU WB CE.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HIN) as (_ & _ & _ & R4 & R5).
    eapply bytes_at_transport; [exact BA| exact MU|]. eapply wnote_disjoint; [exact WB| unfold zlength in END; lia| unfold zlength in END; lia| unfold zlength in END; lia].
  Qed.

  Lemma scratch_ok_frame_note : forall st LB m m' W lo hi (d d' : DS) LA,
    scratch_ok m d LA -> RHEAP st LB m -> (forall b, In b LA -> In b LB) ->
    munch W m m' -> wmono psegs m m' -> wnote W lo hi -> ATOP <= lo -> d_t d' = d_t d ->
    scratch_ok m' d' LA.
  Proof.
    ltac2:(KReplay.run1z (kr_t_P_fr_note ()) [] "#'vVp%1p%2p%3p%4p%5p%6p'2g018ag002]S10g019jS11O1g0000S12g000SS13g0011S14Q!s%1g001VS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;!sw$2;Q12Q13Q17!sV%<O1pB1!t7$=Q1=Q10g003=!sS$4?S1>Q1>g004]g005iS1?g0072S1@g0083S1AO3S1BQ1BQ10Q!u+%1;8S1Cf7f2f0O3g00=gS1Dg00MaS1Eg00nUS1Fg01<LS1Gg01=QS1HQ1?Q1@Q1Af3O4S1I!tP$o5S1JO3Q1DQ1EQ!s[$>XS1KQ1IO1Q!sA3?^S1L!sA9@eS1M!sA,g00MGS1N!u''!s-,N!tV$?!s/C>!s%$!s/A0Q1<O1S1OQ1O!s7$!s/2!tl%!tG%f=g00QTS1PQ11f;g00?HS1Qg01AkS1RQ1R!tH$>O2S1S!s-&Tg01BKS1UQ!s9$Q1U!sJ%f7f3O4g00BXS1V!yA2VDS1W!yX1:!xx%XO1S1YO1S1ZO1!s$,S1[O4S1\Q1QQ1TQ!t<58f4O4Q!sL%]!sL<9f5O4Q!t]1Q1WQ1Y!t;1^O4S1_!sm<:f6!sm9X!sm1`!uw$C6S1aQ1TO1S1bO3!s$%S1cO3S1d!y7$g00>BS1eg00:GS1ffDg00CVS1gg01Bk!t8$!|\$hO2S1iQ1Qg00?hS1jg00GRS1kg00B2S1lQ1;Q1gf6!sY$!}2$mO2S1nO2O1S1o!uH$jQ1kQ!sQ+5Q!sI%p!sI%q!sI64!sI&r!sI%s!sI63!sI&tO2O1Q1aQ1jO1O3S1uO3S1vO3S1wO3S1xO4!z1$eQ1ffDQ1n!sr%g00POS1yg01D:S1zg01DYS1{g01E6S1|g01ETS1}g01F2g01FPS1~g01FnS20!w:021f2O2!tP-22!tA2p!u5'yQ1zQ1{Q!s}$GLS23g01GjS24Q!t@$HHQ!t'1O1S25f1!t,1!xx$!t&'r!t&324Q!tw$HfQ23Q1|!sx67f0!sx18O4O2!s$%i202j3pB0120O2i212j2!s4$1O2i222j1!s4$!sP$32A4!s4$3O2i242A!s^%4O2i252A!s^%5O2i262A!s^%6O2i272p!s^%7O2i282p!s^%8O2i292p!s^%9O2i2:2p!s^%:O2i2;3LA0!s5$;!t}'g01IDS29p,2rcf;f:f9O4Q11g01JTS2:Q11f0f4O3Q!s2%1f=O3!#8G$i2<1bpB112<g00RMS2;f9f;f:O3g00SQS2<Q1ff<f;!s7$TUS2=!t0&3g00UhS2>g01JkS2?!tM$O1f;O2Q1EQ1@Q!#8#-9O4S2!s91:O4S2AO3Q1Cf?!sz%!td%!s+Gf0!#8-$Q1G!s{05O4!#8Q2Q1K!sI06O4S2B!sL5LQ!s<7M!s</!#9'~Q!#8{H@Q!#4m%!{f&GQ1iQ!~@1GQ1nQ!}81GQ1pQ!|D-GQ1rQ!{Z/!{T'!{N'!{H'!{B'!{<'!{6'!{0'!{&'!z|'!zv'!zp'!zi1!wZ<7O4S2C!wZ8C!wZ8C!wZ~!wZTA!wZ2H!wZ5H!wZ5H!wZ2H!wZ~!wZ<Q!#3>&?f>f=O4Q11!#3,%0f8!#39,A!}S-12<Q2;f=f?f>O3Q!#3&$@f?O3Q2=!so&3Q2>Q!~s,?!~s8=O4S2D!s90>O4S2E!~s%C!sp%!~sWKQ2@!yd8A!yd8A!yd~!ydTD!yd2K!yd5K!yd5K!yd2K!yd~!yd=!w2/!xE/;O4S2F!wB8F!wB~!wBTE!wB2L!wB5L!wB5L!wB2L!wB~!wB:!}~+CfBfA!}~1<!}~-E!}~5AfCfB!}~+DfC!}~%!so%!}~2C!}~8AO4S2!#<v0BO4!}{%G!sm%!}{WLQ2D!yI8E!yI~!yITH!yI2O!yI5O!yI5O!yI2O!yI~!yI;!vr/!x&/?!#Az,!w#~!w#KI!w#2P!w#5P!w#5P!w#2P!w#~!w#8!}H+GfFfE!}H1@!}H-I!}H5EfGfF!}H+HfG!}H%!so%!}H2G!}H8!t>$!s6-F!}E'K!sj%!}EWMQ2G!y-~!y-TL!y-2S!y-5S!y-5S!y-2S!y-~!y-9!vZ~!vZLM!vZ2T!vZ5T!vZ5T!vZ2T!vZ~!vZ6!|`+KfJfI!|`1D!|`-M!|`5IfKfJ!|`+LfK!|`%!so%!|`2K!|`8I!|`2J!|`'O!sj%!|`Q!xf~!xf@O!xf2V!xf5V!xf5V!xf2V!xf~!xf0!v?~!v?:PQ!#e]$<Q1cO3!vI/W!vI5W!vI5W!vI2W!vI~!vI-!|%+OfNfM!|%1H!|%-Q!|%5MfOfN!|%+PfO!|%%!so%!|%2O!|%8M!|%2N!|%'S!sj%!|%Q!xZ~!xZ2R!xZ&>!xZ4Y!xZ5Y!xZ5Y!xZ2Y!xZ~!xZ$!v8~!v81S!v8&?!#kS&!#lq'!#lT'!#kn<;!#kn$`O4Q!#k@+!v~1Z!v~5Z!v~5Z!v~2Z!v~~129!|R+SfRfQ!|R1L!|R-U!|R5QfSfR!|R+TfS!|R%!so%!|R2S!|R8Q!|R2R!|R'W!sj%!|Ri!y7lU!y7&A!y7W=!y7E\!y75\!y75\!y72\!y7{!vm~!vm$V!vm&B!vm=!#ue55O4Q1^O4!sI<>!w/E]!w/5]!w/5]!w/2]!w/y!}8+WfVfU!}81P!}8-Y!}85UfWfV!}8+XfW!}8%!so%!}82W!}88U!}82V!}8'[!sj%!}8`!y@lX!y@&D!y@N<!y@E@!y@E_!y@5_!y@5_!y@2_!y@s!vvzY!vv&E!vv4!$$]5!$%'&!#58=!w8DA!w8E`!w85`!w85`!w82`!w8q!}J+[fZfYO!}J0T!}J-]!}J5Yf[fZ!}J+\f[!}J%!so%!}J2[!}J8!t>$!s6-Z!}J'_!sj%!}JW!yIl[!yI&G!yIE;!yIE?!yIEC!yIEb!yI5b!yI5b!yI2b!yIk!w#q\!w#&H!v0<8f3!vvC<!wAE@!wAED!wAEc!wA5c!wA5c!wA2c!wAi!}\+_f^f]O!}\0X!}\-a!}\5]f_f^!}\+`f_!}\%!so%!}\2_!}\8!t>$!s6-^!}\'c!sj%!}\Q!yRi^!yR&J!xA<:!yRE>!yREB!yREF!$,H$H!yUAe!yU5e!yU5e!yU2e!yUc!w3h_!w3&K!#5W=!w3D?!w3EC!w3EG!$+y$I!w3Af!w3$!$;V37!$;V$2JO2O1S2KQ1wO3!wE/fQ2J!wX2f!wX2f!wXa!~#+cfbfaO!~#0\!~#-e!~#5afcfb!~#+dfc!~#%!so%!~#2c!~#8!t>$!s6-b!~#'g!sj%!~#i!yiHa!yi&M!xX<=!yiEA!yiEEf5O4S2L!ylAI!$9v$M!ylAh!yl99!yl&N!yl%O!yl4hQ2N!yl2h!yl2h!yl[!wJ_b!wJ&N!#5w=!wJDB!wJ<2H!w;AJ!$=x$P!w;Ai!w;9:!w;&Q!w;%R!sI'oQ1v!si$!w3-iQ2Q!wF2iQ1n!wF/i!wFY!~++gfffeO!~+0`!~+-i!~+5efgff!~++hfg!~+%!so%!~+2g!~+8!t>$!s6-f!~+'k!sj%!~+`!yWHd!yW&P!xR<@!yWED!$P2+2S!sL<Hf8O4S2T!yiALf<O4S2U!yiAk!yi9<!yi&V!yi%W!sI68!sI&X!sI%Y!z'6kQ2V!z'2kQ2X!z'/k!z'S!waVe!wa&Q!#6;=!wa;2L!s=9M!wCAM!$=F$Z!wCAl!wC9=!vx&[!vx%!#N%$jQ2O!sR'qQ1u!st&!vy-lQ2[!w42lQ2N!w4/lQ1p!w4N!~1+kfjfiO!~10d!~1-m!~15ifkfj!~1+lfk!~1%!so%!~12k!~18!t>$!s6-j!~1'o!sj%!~1W!yEHg!yE&!}7=C!yE=I!}t&!#]8<K!$=w$^!yWAOf?O4S2_!yWAn!yW9?!yW&`!yW%a!sI6;!sI&b!sI%c!yz'K!yq8nQ2`!yq2nQ2b!yq/nQ2J!yqH!wOMh!wO&T!vD&!#5i42T!wL9U!v{APf@O4S2d!v{Ao!v{9@!vX&e!vX%f!vX'!#5z&2Y!s['s!$Y&+!vq5oQ2e!vq2oQ2V!vq/oQ2X!vqF!}\+ofnfm!}\1h!}\-q!}\5mfofn!}\+pfo!}\%!so%!}\2o!}\8m!}\2n!}\'s!sj%!}\Q!y&Ej!y&&V!xb4H!xy9P!}G&g!x|<N!$M_$h!yJARfBO4S2i!yJAq!yJ9B!yJ&j!yJ%k!sI6>!sI&l!sI%m!yd'!#CT-!yd=qQ2j!yd2qQ2l!yd/qQ2Q!yd@!wBDk!wB&W!}F'!#5;32^!wK9_!vzASfCO4S2n!vzAr!vz9C!vW&o!vW%!$dk&!#5L'!#52/!v`=rQ2!$hK'yQ21f3O!$cz,!sP2`!vw/rQ2b!vw>!}U+sfrfq!}U1l!}U-u!}U5qfsfr!}U+tfs!}U%!so%!}U2s!}U8q!}U2r!}U'w!sj%!}U]!y00m!y0&Y!xh4M!y#9Z!}L&q!y&<Q!$M@$r!yPAUfEO4S2s!yPAt!yP9E!yP&t!yP%u!sI6A!sI&v!sI%w!ya'!#Br-!yj=tQ2t!yj05!yj;tQ2v!yj/tQ2[!yj8!wH;n!wH&Z!vI&!#5F42h!wQ9i!w$AVfFO!#g4Au!v}9F!vZ&x!$q$$!vN%!#5Q&!#57/!v`=uQ2x!v`06!v`;uQ2j!sP-5!$ps0!vw+uQ2l!vw6!}[+wfvfu!}[1p!}[-y!}[5ufwfv!}[+xfw!}[%!so%!}[2w!}[8u!}[2v!}['{!sj%!}[T!y00p!y0&!#qh32U!y#9d!#QZ@TfDO!#bwAXfH!yJCw!yJ9H!yJ&y!|~%z!sI6D!sI&{!sI%|!y^'!#Bg-!yg=wQ2y!yg08!yg;wQ2{!yg04!yg8wQ2e!yg0!wE2q!wE&!#;r&!#5I42r!wN9s!w'AY!$H5$!w'?x!w'9I!v`&}!v`%~!vW'!#5W&!#5=/!vi=xQ2}!vi09!vi;x!#5^05!#5^4!sM'v!sM-7!$zg0!w$'!}a+{fzfyO!}a0t!}a-}!}a5yf{fz!}a+|f{!}a%!so%!}a2{!}a8!t>$!s6-z!}a&p+01@!sm%!}dQ!y?,s!y?&!$8Z32_!y69n!}^AWfGO!}^B[fK!yYC{!yY9L!yY%30!#8&-!}d'!}J0!yV={Q30!yV0<!yV;{!}k15!}k5!sM'!}h/7!}h3!}V-!sV$|!uR9M!uR&1!uR/!|38!uR=|Q31!uR0=!uR;|!|T15!|T5!sM'!|Q/7!|Q3!|$/!zK%~f}!|'1x!|',p+01B!|-5}!s`&!|1'p+01A!s:$!|7$!s~,!|:1!sH%!|=7}!|=2~!|=-D!sp%!|=Q!v&$~!w~9O!w~$!w{-!sC/K!sC?G!sC32p!xK>!ue$Q1gfP!y?&2!xX0@!xX:!s]%!{Y05!{Y5!sP,!{Y07!{Y3!{00!wn$Q1gfQ!t`&3!t`0A!t`>A!zg15!zg5!sP,!zg07!zg3!z>1Dp+0!xV%B!zD1|!zD1F!zD4!sZ$!si,!zJ/E!s=$!zJ+!t2/!zP5D!zP7!t_+!s91C!zV-H!s|/!z\U!sd$Q1gfS!wR&4!wR0C!wR>DQ!ya05!ya5!sP-!y^/7!y^3!y22EQ!y$05!y$5!sP-!x}/7!x}4!xQ-!vG$Gp!x3$!xQ/p+01A!xT1J!xT8F!sl,!xT/I!s=$!xT+!t5/!xT5H!xT;F!xT5G!xT-L!s|/!xTYGQ!xJ05!xJ5!sP'H!xG17!xG4!vt-Kp+01J!u~$!vt4D!vt1M!vt8I!sl,!vt/!ug$K!vt+!t5/!vt5K!vt;I!vt5JO4O3g01L1!sg&Q2>!%Dh3!s%\W!s%:!sA>!s%5!%Nr$35!%@#0!%@1,36!sA;!s$MS37!vc,O2S38!#BD$Q1>!w{$!#B_62f1O4f0O4!x=&S39g01M:!x|+Wp+01Vp+01U!se63f2O4f1O4S3:f;f:Q3:f0O2O7g01N]!sk$g01P4S3;Q3:O1g01QES3<!s3$O3!%Hf$bfS3=g00\^S3>Q3;!t664f3O4f2O4S3?O1S3@O!#LT'>g01RVS3AQ3!#j7$Q3>!#Dn$2>Q3>Q3<Q!sZ%B!sZ%2>Q1gQ3@Q3BO2S3C!vQ/g00bLS3!sa%C!yZ:!%MK%S3EO1S3FO1S3G!s7%HO2!z9Z35O1S3IO!xPDJQ3@!#ON&!uF%3=Q3>!#E?$!uS&!vL$2S3K!uQ/Q!uL&KQ!tu'3Jf!#PA'f0!sn%!wD96f5O4f4O4!so$!w>'Q3A!sU97f6O4f5O4S3LO1S3M!w];!sD$N!w]0MQ3NO2S3O!u27O!u2-Q3M!u~1!tbA8f7O4f6O4S3PO1S3Q!tb;!sD$R!tb0QQ3RO2S3S!tb7S!tb0Q!w`58!w`/8f7O2S3T!sp7T!w`/8!w`-!uPA:f9O4f8!%+4$!uJ8!sZ5;f:O4f9O4S3UO1S3V!uf0;Q!s<%WQ3VO2S3X!t|7X!un0W!un/!tG><f;O4f:O4S3YO1S3Z!tG3!s<$[Q3ZO2S3\!tG7\!tG0[!w53<!w5/<f;O2S3]!sn7]!w5/<!w5-!u5>>f=O4f<!{o,!u/+!sR5?f>O4f=O4S3^O1S3_!yu$^!#7@$`!t`7`!uP0_!vo0!t4;@f?O4f>O4S3aO1S3b!t4$a!t4%c!t47c!t40b!v\1@!v\/@f?O2S3d!sl7d!v\/@!v\1!tz;BfAO4f@O4S3eO1!tw$e!sz$!t-5!si;CfBO4fAO4S3fO1S3g!sl$f!s`%!uM-gO!%S1$S6S3h!#>T&1DQ38Q!#?P-!#>d~!#>d$WQ!#=pfO2S3iO2S3j!v+$!s%%ag00cBS3k!%,q$3kO1g01TDS3l!%fI$cnS3mQ1>f2O2S3nf1Q!s5%3O2S3oO4g00dLS3pQ1>O1g00djS3qg00eNS3r!s;'f9S3sg00fXS3tQ3tg00g8S3ug00kVS3vQ!sQ&Q3sQ!sG$Q!sB$gXS3w!sB:h<S3x!tq%l:S3y!s1%j1S3z!uO$5O2S3{Q!s4&4!#At$2S3|O3S3}g00iJS3~g00hgS40Q1>!xi$S41!uI$jTS42O7Q!tM9Q!tH$Q!s]&JO2Q3~Q3{O4Q42O7S43O7S44g00k4S45Q3tO1Q3q!sp9!t/?3}!t#$!u9%!#D/%2S46!t7+7Q!t,_!u6&>!{K$Tb!u8/8!t#'g01UIS49!sm848Q!s@;7Q44O7O7O8O8O8g00mA!sO,uO2S4:g00mcf0f2g00_>S4;Q1FQ1JO!#I&$Fg00oUf0!#og$JO3dg010A!u$%f1O3O4S4<i2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x!%^[$@i2A4__x!#pJ$Ai2B4__x!%_;$B!|1,!#3R&f0f!#3#0f0O2S4=!#C5%gf1f2O2f3O2!#5]%2O2S4>!#5m+3!#5m-3f4O2S4?f5!#4]'4?!t'/3!#5e&!#O&712@!s+$A!s+$Bf0!#4=+fDfEf2f3f?O6i2C7__arith!uw$Ci2D5ATOPR!s5$Di2E2R5!uh$Ei2F2R!%b?$Ff1f0O2n201100001012!s/$00i2G1H!sK$Gi2H3_H!%b8$H!sX=!sS'I2_!s_%I!sREJ2R!wj%J!sR?2!sR$K3Hin!sS$Ki2L2sz!s2$Li2M1A!s1$Mi2N1p!s1$N!#L:+39Q1DQ!wf%!wY%2f!|l$@!#9@54@!wa/2!wa412L!s+$M!s+$Ng018CS4A!#j3&!#j1%!#m+$!#MW6ffVO!$Fo%4B!sL<jfZ!sL+C!sL<nf^O4S4DQ1!s-$E!sO<rfbO4S4FQ1`O4S4G!#j[,S4HO3!u4+!#O]:sfcO4S4!$Yo$S4Jf0O3i2O2L!w>%Og01UmS4K!ur%4HQ4Gg01VKS4L!#UV$Q4G!#yj$!s3&Q4HO3S4MQ4L!~b$1Q4BQ4GO3Q3D!s7'C!s7$S4N!s:-E!s:&O!s:-G!s:&Pg01VeS4QO2S4RO2S4SO2Q4LQ4NQ4S!s/$OQ4Rg01WBS4TQ4PQ4QQ4;!sk%O2!#mb'4MeO3O5p+01KfFO6!v5&4G!#W8&!x^4w!wA<gfW!x8+U!sL<kf[!sL+V!sL<of_O4S4W!x^&X!sO&4J!x>0Y!x>Fpf!x6$Z!sp&[f0O!#5d$OQ!x3%wQ4YQ4XQ!x-,X!#~f$!s3&Q4YO3S4\!x--UQ4X!x-0V!s7$S4]!s:-X!s:&^!s:-J!s_%!w~%_O2S4`!w~&]Q4`Q4TQ4^Q4_!wp'X!wp'Q4\!wn+LfG!wn,X!s8$!wn7x!vz<hfX!wH+a!sL<lf\!sL+b!wE'[!sU<tfdO4S4c!|E&d!wn0e!wnFm!$kE$!t>$f!wk4xQ4eQ4b!wk-b!#pB+!s?$eO3S4g!wk-aQ4b!wk0b!s7$S4h!s:-[!sK3d!s7%4QO2O2S4iO2!w\$hQ4i!w\'b!w\%Q4g!wZ+MfH!wZ,b!#[w%f3fufeQ1`f!$=R%!#;x$e!#;x-eQ1`O2S4j!#7F6j!#7F-e!#Jh'4frfbQ1^!s}1bO2S4k!t$,bQ1^O2S4l!t$7l!t$/!s`$!#pr$2f5fof_Q1[!t'1_!u&/_Q1[O2S4n!t$7n!t$/!#Ng%O2!z]$!#c73SO4S4o!s6$!wF%FQ1Gf0O!%tf4!s;7L!s;7M!s;-!%Pm~!%PmHp+01^!%K00p+01dQ1!$p11!s<&!$p41!s<&!$do-!s9&!%P|~!%P|2!t4'O2i2P1!#?o$Pg00ViS4p!w}+Q4o!w~6!s<,S4q!x&/!s?/r!x-/!s?/s!x2~!x2P]!x25c!x28c!x28c!x25c!x2~!x26S4tO2S4uO2S4vO2S4wO2p+01MQ4pQ4qQ4wp+01I!s4$rQ4vp+01E!s4$sQ4up+01Ag011>S4x!wO+4tf|Q4x!wT~!wT:!%&,%p+01H!%Kx2p+01b!wa8b!wa8b!wa5b!wa~!wa-fx!v[C!vRo[!vR,!%1]4!%F%Dp+01!%1+Dp+01a!wC8a!wC8a!wC5a!wC~129ft!w;:!w2oZ!w2,F!w2=!#A73}!$~SCp+01B!wLH`!wL8`!wL8`!wL5`!wLyfp!wD1!w;oY!w;,!%@IEx!$|?D|!wUHA!wUH_!wU8_!wU8_!wU5!%Djqfl!wM$!wDoX!wD,D!vp<s!$uzDw!w^E{!w^H@!w^H^!w^8^!w^8^!w^5^!w^ifh!wVC!wMKW!wM,!#YA<r!wMEv!wMEz!%41D~fn!wJF]!$>/8n!$6`$4y!$=P$w!$6O3]Q4y!wl5]!wl5!%TRafd!wd:!w[KV!w[,!#^D<q!w[Eu!w[EyfiO4S4z!w^A}!$lG$!w^B\!w^9m!w^&{!$BM9i!sF&|O2O1S4}!$~x4!t'%4{!x'5\Q4|!x'2!%]`Yf`!w{1!wrKU!wr,A!v^<p!wr<4c!wfAxfhO4S4~!wfA|fl!wfF[!wf9l!wF%50!wf:h!sF&1!wf$52!sI6d!sI&3!sI%4!$y+6!tP%50!x35[Q51!x32[Q53!x3Nf\!x'$!wzKT!wz,@!wW4W!wn9I!#9}BgO!#53A{fk!wkFZ!wk9k!w$&5!wk:g!sF&6!sF:c!sF&7!sF:_!sF$O!&Ws/!x18ZQ55!x15ZQ56!x12ZQ57!x1FfX!x%7!wx3!%pd&~!w^4D!wu9F!#:MBf!wuCzfj!wuFY!wu9j!w5&8!w5:f!sF&9!sF:b!sF&:!sF:^!wuKYQ58!sf'yQ21fZO!$K8<YQ59!x42YQ5:!x4>fT!x+-!w{3!%xs&!$P6$TQ4f!w3<q!%Gg$!#:k@e!wy:4z!wmDX!wm,4}!vn6e!w6&;!w6:a!sF&<!sF:]!wVKXQ4|!wV0Y!wV>XQ5;!sS-5fUO!$Jq9XQ5<!wm6fPQ!#_W%!w\,Q!w\&|!w\'b!vn4Z!#:I;!wD7~!wDDW!wD,!#95'54!ve6`!w,&=!w,:\!w,<S5>!v[2WQ5!$Qr-1fX!v[/S5?O4S5@!sY3!$Rw0T!sY1AO4S5B!sV0=!sV-7fP!sV1CO4S5DO2S5EO2S5FO2S5GfL!wZ$!v:-g!$5P0W!s+1W!s21!s/+!$4xES5HQ1hO2S5IQ!v>$5Fg00WDS5J!tL&V!yS$!uB&IQ5>fHf<f;g00XUS5K!sI+Up+01TQ5I!ty$9O1S5Lf:Q!$7u+3jp-0p-!%;a$>Q1QQ3kg01W\g01XHS5M!$J:$Y1S5N!$3i$OQS5OQ5Og00P0S5P!u%$2Q!sP$Q!sK$Q5OQ!s>$2!s6'P!#pV$g01Y!#4v%3k!w1%QQ!$6t%Q!$6o%10`S5RQ1>O1f1Q3nO4Q!$6[%!$2B:!$199!$2YF7O2S5SQ3~Q!$3['g00l]S5T!sc7f4O6S5UO!$3}a6!$6,/!sr,v!$5xUy!s+,!uJ%5HO2!s1&1hO2O3S5V!sA'L!s6%W!tN1!ub:5O6S5X!$4p$Q4:Q4<!$3k$!$3_$!$3V$pB012@!s+$Ai2Q4__!&k?%Qi2R4__!&k[%R!yz1!$A3$7f1O2f2O2Q2!$SH$!$@E,5I!t{$S5Yf2O2f5O2!$2^?Q!s+$Rf0Q2>!{a$Q5IO2Q3i!#te+!|9$f1f;O6!$2h$!$2_$!{p0!zV'!zQ+!zF&!z?,!whV!w4%!wW&V!$A%94!#3A3!s5/!$X?%S5ZO!#3=A[O2S5\!xG'!yPF5\!ti7WQ!$SL-S5]!yN%^Q3~Q5V!t,&O7!y+;!x6&5YQ5[!$8l&Q5[Q5]O2S5_!wc$O2f0!wO~!wORW!wU7!#7m,!w@CO1S5`O2S5a!wBOa!t\-ZO1S5b!w-%c!w-U`!w-,`Q5bO2S5d!w-8O9O:Q4pQ5@Q5EQ!#9F81Q5?fDf<f;Q!#9A51Q1VQ3EO1S5e!#9A7!~K1>Q!#822!s+'of2!xG'O4f!xS+O4S5f!#8Bv!#87$!$D|%6O2S5g!#5Y'XO7S5h!#7}B!tD:!#6?96O6S5i!tyX!#7}%{!y7'`!y/%j!y/$g!#7_A7O6S5k!yO%!#:E]5g!vM$|!$G:&5l!#:Hk!uO,m!uO%m!#:@&e!s6%n!tI0!u_;8O6S5o!$H2&!#:BF!s+$B!#:@$!#:8$i2S4__!'#1%Si2T4__!'#M%T!{59!#:]'!$Fl%S5pQ1Df5Q!$/\'1!ww$f3O2f6O!#;#%!$b+$5q!#;&+1t!ue$f4O2f9O!$FeG!#;3-!s+$S!s+$T!#;?-8!#<6,fj!$3:$5r!$0y-j!tb$!$1d$jO2S5s!#;p5jf1f4f;O:!#7K;!v6-!#7T1!$S#$1O2S5t!~#Z!x`:3O6S5!s[=U!#8gX!|e$41!#Bn'3O7O7O7S5v!{X`!{+%!#<}I!#<K%m!||+wO7!{:HQ!#B@3Df1Q1Df!xu-0!xu$!xr%4=!#Pw$S5x!zJ-!zs$mO2S5y!zT$S5z!#=S'5_Q5yO2S5{!zd-!zX'!#BY-Q5r!$86/5sfjf4O4S5|!y\V!yRE!wfi!#=IH!#='%!wf,}!wf[!w>+5z!#=N'5d!w%&~!w%=Q!vd1!#=_'BQ5D!#=_93Q5Af@!#=_:3Q1VQ3FO1S60!#=_R!#=8D!#<<\!#;yh^O2O3S61!#;y1!#;^G!#;1g!#:s'60!tY%2!#:s1!#:Xa!#:P$!#:H>!#:76^!#:7/!#:-160!#:-t9!#:--f!$E@$63!#:--f!#:-,fO2S64!#:-5ff1f3!#:-Y!#9|\!#9ar!zM%!#9a565!z0`!yr%!#9a+!#94r^!#94366!#T\,y!yP$S67!#9&$!#8wD63!#8w/64fff3O4S68!xMx!v|i!#8w'!#8J\!vT+67!#8J$!#8??!v+1O9O:!#869=Q5Cf?!#86:=Q1VQ3GO1S69!#86~!#86~!#86<[!#6[$:!#86~!#86I9!tY%;!#86~!#86J[!#86?9!#86t:!#86-b!tO$S6<!#3<%mO2Q4k!#7}5bf1f2!#7}~!#7}~!#7}+:!#7}:=!#4#`;!#7}~!wj$!#7}2>!#7}09O2S6?!#7}K<!#7}/4kfbf2O4S6@!#7}x!v|h!#7}f!vT'6?!#7}F@!#7}2O4O4O4Q5Ge!s0%!s$?!$^X2RO4f8O6!%FN%W!s9$p+01QO3ei2U2R3!t6$Ui2V2R2!s2$V!s+$Ji2W2I!sD%Wi2X2I!sD%Xi2Y2I1!s2$Yi2Z1!$v&$Zi2[2AL!s2$[i2\2ET!u}$\i2]2CE!s2$]i2^2WN!s2$^i2_2WM!s2$_i2`2MU!s2$`i2a3SU!#59$ai2b2HP!s2$bi2c2J!#Z#$ci2d2J!#mS$d!$uY'01!$v,9e2J!#n5$e!$vYDf2PC!s2$f!sR'1!sR<g3E!$r&%g!sSC!s+$0!sL%i2h1x!tR112h!sQ11!tx7!sL42!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLCi2i2O!#a;$i!yhEj2!$n@%j!sREk!$'i&k!sREl2O!{<%l!sRC!s+$Oi2m2d'!s2$mi2n1d!s1$ni2o2hi!s2$oi2p2lo!s2$pi2q1W!s1$qi2r2m!s`%ri2s1m!s1$si2t2L!}_%ti2u2st!s2$uo").
Qed.

  (** [presU] for the spine's window out of a note's footprint *)
  Lemma presP_of_munch_note : forall F st LB m m' W,
    RHEAP st (ac_lb F ++ LB) m -> ATOP <= ac_lo F -> ac_lo F <= ac_sp F -> munch W m m' -> wmono psegs m m' ->
    wnote W (ac_lo F) (ac_sp F + 1312) ->
    presP F (winF F) m m'.
  Proof.
    intros F st LB m m' W HP CE LS MU WM WB a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia.
    unfold pclient, PRELRO_LO, winF, P_TR_FRAME, plib_w, GLOBALS_TOP in *.   (* r2: winF names P_TR_FRAME *)
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - eapply wnote_outside; [exact WB| lia| lia| lia].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
      eapply wnote_outside; [exact WB| lia| lia| lia].
    - eapply wnote_outside; [exact WB| lia| |]; intros X; apply NU; [right; right; left; exact X| right; right; right; exact X].
  Qed.

  Lemma minv_reframe_note : forall F (d d' : DS) st st' m m' W (c c' : vmc) LA LBL errv,
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    rauxv_ok m (ac_ab F) ->
    PCONSTS_any F m' ->
    pactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
    (* the note *)
    munch (W ++ [(RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]) m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + 1152) ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (ps_so st') -> ps_heap st' = ps_heap st ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINV F d' st' m'.
  Proof.
    intros F d d' st st' m m' W c c' LA LBL errv V REL WF CH SC HP LR ALLOCINJ PAY CFG IB1 IB2 IB3 ERR UP UR AUX BAND
           AOK PEND CEND ABO MU WM WB MI' ST' SO' HEQ V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (wnote_of_wbelow_app _ _ _ WB) as WN.
    exists c', LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame_note st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WN| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame_note st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WN| exact CE| exact ET].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_iface.RHEAP_ext with (s := st); [| unfold ps_heap in HEQ; congruence| unfold ps_heap in HEQ; congruence].
             eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             apply Forall_app. split.
             - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia.
             - unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. constructor; [right; left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
    split. { unfold pws. rewrite EHC. apply (lr_vm _ _ _ _ _ _ _ AMP m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (lr_frame _ _ _ _ _ _ _ AMP m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : (0 <= a < ATOP /\ (a < AddrU.img_lo \/ AddrU.img_hi <= a)) \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wnote_outside; [exact WN| lia| lia| lia]. }
    split. { rewrite <- EC in *. unfold allocinj_cells. rewrite EC, ES, EN. eapply allocinj_cells_frame_note; [exact ALLOCINJ| exact MU| exact WM| exact WN| lia]. }
    split; [exact SO'|].
    split. { rewrite EP. eapply (bytes_at_block_frame_note st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame_note st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame_note; [exact UP| exact MU| exact WM| exact WN| lia]|].
    split; [eapply prelro_cells0_frame_note; [exact UR| exact MU| exact WN| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    apply Forall_app. split.
    - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
    - unfold RAUXV_CELL. constructor; [cbn; lia|]. constructor; [cbn; lia| constructor].
  Qed.

  (** the limits record of the target (the two fields the note reads) — declared here so that the transports above do not
      pick up spurious section hypotheses through [lia] *)
  Variable L : dsl_limits.
  Hypothesis LLINE : DslState.DSL_LINE_MAX L = 240%N.
  Hypothesis LOUT : DslState.DSL_OUT_MAX L = 262144%N.

  (** the monadic bridge: gs's dsl_vnote_v over the P-monad core U_vnote proves *)
  Lemma implM_dsl_vnote_v : forall (fold : bool) (line : list Z) (d : DS) (st : PState) (em : bool)
      (Q : unit * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    em = vnote_em d (zlength (firstn 239 line)) ->
    implM psegs (if em then stdout_fwritex ps_so set_so_ps (firstn 239 line) else mret tt) st
          (fun _ st' ms' => Q (tt, vnote_d fold (firstn 239 line) d) st' ms') ms ->
    implM psegs (DslPrimD.dsl_vnote_v ps_so set_so_ps L fold line d) st Q ms.
  Proof.
    intros fold line d st em Q ms EM H.
    unfold DslPrimD.dsl_vnote_v, DslPrimD.note_clip. rewrite LLINE, LOUT.
    change (N.pred 240%N) with 239%N. rewrite KitFacts.ltakeN_firstn. change (N.to_nat 239%N) with 239%nat.
    change (Z.of_N 262144%N) with 262144.
    apply implM_getD. apply implMD_modify_bind.
    unfold vnote_d, vnote_em in *.
    destruct (d_terse d) eqn:TE.
    - cbn [negb andb] in EM. subst em. apply implMD_ret. exact H.
    - cbn [negb andb] in EM.
      destruct (Z.leb_spec (d_out_written d + zlength (firstn 239 line)) 262144) as [LE|GT].
      + replace (262144 <? d_out_written d + zlength (firstn 239 line)) with false in * by (symmetry; apply Z.ltb_ge; lia).
        subst em. apply implMD_modify_bind. unfold DslPrimD.emitD. eapply implMD_liftP; [exact H|].
        intros [] s' ms' HQ. apply evt_done. dvcbn_in HQ. dvcbn. exact HQ.
      + replace (262144 <? d_out_written d + zlength (firstn 239 line)) with true in * by (symmetry; apply Z.ltb_lt; lia).
        subst em. apply implMD_ret. exact H.
  Qed.

  (* -------------------------------------------------------------------- *)
  (** ** THE note-site lemma: `dsl_vnote(&V, fmt, a2..a7, stack words)` from target_run (sp = SPF, V = SPF+536, the stack words
      [stw] = what the caller stored at the bottom of the scratch band [SPF, SPF+8k), read back as [bytes_at]) under [MemInvP]:
      returns [MemInvP] of [vnote_d], the callee-saved registers, [spriv] and [presP] *)
  (* -------------------------------------------------------------------- *)
  Lemma note_site_gen : forall (fold : bool) F K (d : DS) st m s sv (fmt line : list Z) (args : list parg) (A : Z) (stw : list word)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_ok F K -> MINV F d st m -> spriv F s sv m -> dconst K d ->
    fmt_static A fmt = true -> args_static ([x12; x13; x14; x15; x16; x17] ++ stw) args -> renders fmt args line ->
    fp_calls (length fmt) fmt args = [] -> 1 <= zlength line < 2^31 -> Forall (fun c => 0 <= c < 256) line ->
    bytes_at psegs m (ac_sp F) (u64s stw) -> 8 * zlength stw <= 48 ->
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_vnote_v ps_so set_so_ps L fold line d) st
      (fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
           ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                    FR' (ret_pc x1) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m m'
           /\ snd r = vnote_d fold (firstn 239 line) d)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + 504)) (wz A) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (if fold then P_DSL_NOTE else P_DSL_VNOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros fold. intros until fc. intros SP MI SPR DC FS AS [ps [PP CAT]] FPC LLR BY STWB KLE OBR FRM.
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BAND0 & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof SP as ((A16 & CE & ALO & AAB & AB47 & INB) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM). pose proof (proj1 SP) as AOK.
    pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_out_written _ WF) as ROW. pose proof (vw_out_bytes _ WF) as ROB.
    unfold wz in *.
    assert (LSW : 0 <= zlength stw) by (unfold zlength; lia).
    (* the heap gives the canary; the invariant's relro cells *)
    pose proof (RHEAP_ssp _ _ _ HP) as SSP.
    assert (SPC : stdout_ptr_cells m) by (destruct UP as [U1 U2]; split; [exact U1| exact U2]).
    subst line.
    (* the model *)
    eapply (implM_dsl_vnote_v fold (concat ps) d st (vnote_emitted c (zlength (firstn (Z.to_nat DSL_LINE_CLIP) (concat ps))))).
    { unfold vnote_emitted, vnote_em, P_vnote.DSL_OUT_MAX, DSL_LINE_CLIP. rewrite E9, E23. change (Z.to_nat 239) with 239%nat.
      destruct (d_terse d); cbn [zb Z.eqb negb andb]; reflexivity. }
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat.
    eapply implM_post_evt_sp.
    { eapply implM_keeps with (f := ps_heap).
      2:{ destruct (vnote_emitted c (zlength (firstn 239 (concat ps)))); [apply stdout_fwritex_k; intros; reflexivity| apply keeps_ret]. }
      destruct fold;
      [ eapply (P_dsl_note_spec ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) TW vsnprintf_c_proof
                (ac_sp F) (ac_sp F + 504) (ac_lo F) A c st CAN fmt args ps (zlength (concat ps)) stw m FR fc)
      | eapply (P_dsl_vnote_spec ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) TW vsnprintf_c_proof
                (ac_sp F) (ac_sp F + 504) (ac_lo F) A c st CAN fmt args ps (zlength (concat ps)) stw m FR fc) ];
        [ lia | unfold P_VNOTE_DEPTH; lia | lia | lia | exact A16 | lia
        | exact V | exact WFC | rewrite E22; lia | rewrite E23; lia
        | exact FS | exact AS | exact PP | exact FPC | exact LLR | exact BY | exact STWB
        | exact ST | exact SO | exact SSP | exact SPC | exact MEMI | exact FRM
        | lia | unfold P_VNOTE_DEPTH; lia | lia | lia | exact A16 | lia
        | exact V | exact WFC | rewrite E22; lia | rewrite E23; lia
        | exact FS | exact AS | exact PP | exact FPC | exact LLR | exact BY | exact STWB
        | exact ST | exact SO | exact SSP | exact SPC | exact MEMI | exact FRM ]. }
    cbv beta. intros [] st2 ms2 [PO HEQ].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SO' & SSP' & SPC').
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat in V'.
    apply evt_done. exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. cbn [snd].
    assert (SPR' : spriv F s sv m') by (eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; lia| cbn; unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; lia]).
    pose proof (spriv_band _ _ _ _ SPR') as BAND'.
    pose proof (vnote_d_same fold (firstn 239 (concat ps)) d) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
    split; [| split; [| split; [| reflexivity]]].
    - eapply (minv_reframe_note F d (vnote_d fold (firstn 239 (concat ps)) d) st st2 m m' [(ac_lo F, ac_sp F); (ac_sp F + 504 + 144, ac_sp F + 504 + 168)] c _ LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact BAND'| exact AOK| exact MU| exact WM| exact MI'| exact ST'| exact SO'| exact HEQ| exact V'
                  | exact Q1| exact Q2| exact Q3| exact Q4| exact Q5| exact Q6| exact Q7| exact Q8].
      + rewrite DCF. unfold zlength in *. lia.
      + eapply arena_chain_blocks_of. exact CH.
      + unfold wbelow. repeat constructor; cbn; lia.
      + (* vm_rel of the two updated states *)
        unfold vnote_d, vnote_vmc_f, vnote_vmc, vnote_emitted, P_vnote.DSL_OUT_MAX. rewrite E9, E23, E24. cbn [zb].
        pose proof REL as RR. unfold vm_rel in RR |- *.
        destruct (d_terse d) eqn:TE; cbn [zb Z.eqb andb negb].
        * dvcbn_in RR. dvcbn. rewrite ?TE. repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence.
        * destruct (Z.leb_spec (d_out_written d + zlength (firstn 239 (concat ps))) 262144) as [LE|GT].
          -- replace (262144 <? d_out_written d + zlength (firstn 239 (concat ps))) with false by (symmetry; apply Z.ltb_ge; lia).
             dvcbn_in RR. dvcbn. rewrite ?TE. repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence.
          -- replace (262144 <? d_out_written d + zlength (firstn 239 (concat ps))) with true by (symmetry; apply Z.ltb_lt; lia).
             dvcbn_in RR. dvcbn. rewrite ?TE. repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence.
      + (* vm_wf *)
        assert (LLn : 0 <= zlength (firstn 239 (concat ps)) <= 239) by (unfold zlength; rewrite length_firstn; lia).
        pose proof (KitFacts.fnv_fold_range (firstn 239 (concat ps)) (d_digest d) (vw_digest _ WF)) as FFR.
        (* r2      the 11-15 field-by-field case split took 2-10 s; PA_note.vnote_wf is the same fact *)
        exact (PA_note.vnote_wf d fold (firstn 239 (concat ps)) WF LLn OBR).
      + unfold vnote_vmc_f, vnote_vmc. dvcbn. reflexivity.
      + unfold vnote_vmc_f, vnote_vmc. dvcbn. reflexivity.
    - exact SPR'.
    - eapply (presP_of_munch_note F st (LA ++ LBL)); [exact HP| exact CE| lia| exact MU| exact WM|].
      (* r2      element by element (the one-line repeat constructor; cbn; lia took 1.9-2.2 s) *)
      unfold wnote; repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
        first [ right; left; split; reflexivity | right; right; split; reflexivity | left; split; lia ].
  Qed.

  (** the VM's lines (dsl_vnote, not folded) and the ops' lines (dsl_note, folded into the digest) *)
  Lemma note_siteP : forall F K (d : DS) st m s sv (fmt line : list Z) (args : list parg) (A : Z) (stw : list word)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_ok F K -> MINV F d st m -> spriv F s sv m -> dconst K d ->
    fmt_static A fmt = true -> args_static ([x12; x13; x14; x15; x16; x17] ++ stw) args -> renders fmt args line ->
    fp_calls (length fmt) fmt args = [] -> 1 <= zlength line < 2^31 -> Forall (fun c => 0 <= c < 256) line ->
    bytes_at psegs m (ac_sp F) (u64s stw) -> 8 * zlength stw <= 48 ->
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_vnote ps_so set_so_ps L line d) st
      (fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
           ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                    FR' (ret_pc x1) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m m'
           /\ snd r = vnote_d false (firstn 239 line) d)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + 504)) (wz A) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_VNOTE) fc None m (seg_rom psegs)).
  Proof. intros. unfold DslPrimD.dsl_vnote. eapply (note_site_gen false); eassumption. Qed.

  Lemma dnote_siteP : forall F K (d : DS) st m s sv (fmt line : list Z) (args : list parg) (A : Z) (stw : list word)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_ok F K -> MINV F d st m -> spriv F s sv m -> dconst K d ->
    fmt_static A fmt = true -> args_static ([x12; x13; x14; x15; x16; x17] ++ stw) args -> renders fmt args line ->
    fp_calls (length fmt) fmt args = [] -> 1 <= zlength line < 2^31 -> Forall (fun c => 0 <= c < 256) line ->
    bytes_at psegs m (ac_sp F) (u64s stw) -> 8 * zlength stw <= 48 ->
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_note ps_so set_so_ps L line d) st
      (fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
           ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                    FR' (ret_pc x1) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m m'
           /\ snd r = vnote_d true (firstn 239 line) d)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + 504)) (wz A) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_NOTE) fc None m (seg_rom psegs)).
  Proof. intros. unfold DslPrimD.dsl_note. eapply (note_site_gen true); eassumption. Qed.
End FrNote.
