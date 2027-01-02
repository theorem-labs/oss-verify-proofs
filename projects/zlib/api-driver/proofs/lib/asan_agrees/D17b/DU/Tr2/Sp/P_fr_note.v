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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require Import P_vnote.                  
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.   (* LAST;        r2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require PA_model PA_note.   (*      vnote_d / vnote_em are PA_model's (one constant); PA_note.vnote_wf *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_P_fr_note () := KReplay.lz_vm "##[RI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib5Frame3ivlI!ua=Z00I!t,U7DslSpec6DState6dstate!txX6Malloc8ProgDeps4bptrI8!taXZlib2zt00!sf^4zobj!u@X!v3'5VmRep9aef_cellsC:!sqT4D17b2DU5DUImg5pseg!sme:PAEF_BLOCK!srd8!sr$EXT!zz25Logic3and!zu\4Step8rw!v[%K!|&A2I!|&ZCells4cell00K!sje4C!#3w?7Z_to_bv!#3z=Z!#3U-!ub81C56Stdlib6ZArith6BinInt1Z3add!u;f2C!~hd9d_sched3!sri!~y$_n!uRf1!t^V4!t[$Prelim7zlength!|HV6Common3Dsl8DslBytes4byte!sre!vF%!w8$_ext!w:e5d_cfg!~382ex!#:I3!s@'q!#:c=3nat00C!#;L;!vv&!sF13Nat3subK!s|@2!sEA1!yNf5!u/<3app!sC,5Lists7ListDef3map!#=L_5munch!siawmonoC<!#88[3Tr22Sp9P_fr_note5wnote!#44;2le!#AGF1K!#9%;1!ug`B!#9&&_transport!uto>!ut$_disjoint!u}<6of_natC!z:_:!u>%sizeC4!t6&9micromega;ZifyClasses7rew_iff!#8j<max!#9m?!#9M=sub!tMB5mkrelC!x@77iff_sym!t,34Znat5Nat2Z7inj_iffK!#3\:1!tMB6mkapp2!t1+5!t0$8PeanoNa!#3L'!tQ>;inj_sub_max!sM>9is_nonneg!vL<8max_spec!#5z8or00!|I>tI!u`5:ZM!uk,!sW$!y^$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#LI<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#CU=!ur$1!sF<!#P#&2!utF6!tWE3!smF3!x6<8B!sJ&C!z_@CZ!sT$Checker_sou!xk?bool!#T0-!sF81!t@A=!t@0C!{[<4find!|@@!#:082ex!#:/\Cells8!#7l$!#8Z[3Mem5wr!sg]!#;^$=!#:Q&_from!uHgwf!uH^8byte!v4^!tX%;!tX%!sr$!#9u78eq_ind_r".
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

  Lemma aef_cells_frame_note : forall m m' W lo hi (d : DS),
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' -> wnote W lo hi -> AddrU.img_hi <= lo ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
  Proof.
    ltac2:(KReplay.run1z (kr_t_P_fr_note ()) [] "#''tp%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;Q10Q11Q!sG%9O1S1:O1pB1!t7$;Q1;g002]S1<g003=!s[$4>S1=Q1=g004\g005gS1>g006oS1?g007oS1@O3g0091S1AQ1?Q1@g00:<S1Bg00;CS1Cg00<OS1Df5f0O7g00=YS1Eg00>4S1FQ1Bf6Q!sL$?9S1Gg00?YS1Hg00@]g00AaS1IQ19g00BGS1JQ!uc$2!tm$BeS1KQ1HO1O3S1LO4Q1EQ!sy&g00CES1MQ1CQ1JQ!v:%NO2S1OQ1GQ!t/$CbS1PQ1IQ18g00DfS1QQ1>!u<%f1O4O2O1!sS%Q!sN-F2S1R!sN6!tX'O3!tW0Q!tR,6O1S1SO2S1T!tR+G>S1U!t&+HBS1Vg00IIS1Wg00JUS1Xg00KfS1Y!tB11O2!tF24g00LnS1ZQ1<Q1:O1S1[Q1[Q!w3$MHS1\g00MbS1]g00NAS1^Q1:f0O2S1_g00NaS1`g00O8S1aQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00OWO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$>S1bQ1^Q1WQ1XQ!%a3-2O4O1S1cO2O2O3!%bE%7Q1D!%b2'P6S1dQ1bg00Q:S1eQ1:g00QWS1fQ1=Q1:Q1IQ!%g%$gQ1cO4f0O3O2!%b%-O2i204restpB0120!t;$2g00R3S1hf5f7f6O3g00S6S1iQ1Bf8f7!s7$T9S1jf7f6f5!s6$UKS1kQ1JQ!%i33!s%Ag00UgS1lQ1l!%fr$!v2$mO!vUDnf7O2Q!%h\&Q1BQ1CQ1Df:f6O7!%if$!s+5f0!vg&8!sT$!%gr/9Q!%gZ&!%g,'Q!%gP-4!%gP7Q!%gK-4!%gK@9Q!%g8&Q!%g3&Q1V!xj64!%fw8Q1ZQ!%fj&Q1\Q1]Q1_Q1`Q!yZ;5!yZ%o!yZ0:!yZ+Q!yU$Q!yP$Q!yK,gQ1o!yC9!y;/!uM,:!vWB5!vWE5!vWA:!vW=o!vEf6!vE%p!vE0;!vEFp!vECQ1hf9f;f:O3Q!|N%<f;O3Q1jf;f:f9O3Q1kQ1nf;!{28>f:!{2F<!wFB7!wFE7!wFA=!zwK8!zwj9!wX%q!wX0>!wXFq!wXEE!su,!uK;q!u9f:!u9%r!u90?!u9Fr!u9AQ1hf=f?f>!yi+@f?!yi%?f>f=!yi+?!yi8Bf>!yiF@!x_K;!x_j=!vL%s!vL0B!vLFs!vLC!tWR>!tW%t!tW0C!tWFt!tW?Q1hfAfCfB!w{+DfC!w{%CfBfA!w{+C!w{8FfB!w{A!uUL@!uU%u!uU0E!uUFu!uU9!tF-^Q1:f1O2!tM?A!tM%v!tM0F!tMFvO4f1!tM3Q1hfEfGfF!vt+HfG!vt%GfFfE!vt+G!vt8JfF!vtA!uN-3!uNAC!{m+!uK'I!uKF!sj1D!sj$4f4!u]7HfJfI!u]+KfJ!u]%JfIfH!u]+JO2g00VLS1w!tT&M!#BpE!#BY$!s/+lQ14!#B@$x!#BaBy!#Ax1MQ1MQ1yQ!&&_$z!#:2>I!#:2DI!#:24S1{O4S1|!tA6SO2S1}!#4bGI!zC%~!#4e2S20O4S21!#3:SJ!sw$22O2S23!xr-N!wDL!wG%!w7C24!yhB22O4S25!#46<S26O2S27O2S28!yD%gS29Q1BfLfNf!vi%LfEf3f2g00X7S2:fLfKfJQ1yg00YRS2;g00Z2S2<Q1L!te%=f1g00[:S2>!|C09O2S2?!vX1~O2S2@O2S2AO3S2B!sW$=Q2;Q2?O1S2Cg00[aS2Dg00\>S2Eg00\\S2F!vj:7!v<,G!s/'H!su$@O1S2I!}K%S2Jg00]9S2K!tm$=!tv%O1Q2;!tP%O1!s?$]g00]^!tc+f1!sI$f0O1O3!sZ%f1f0O3g00^;!s1$2O3i211y!w#$1i221x!s1$2S2LQ2?Q!uH$^^S2M!sy$CO2Q2A!tP$=Q2DQ2EQ2F!so&2i231m!sd$3i241n!s1$4S2NQ2HQ2I!ww$_8S2O!tz%!uA'!&6z%_^S2P!uq$!s%%Ng00`>S2QQ1b!sg$!tP%HO2S2RQ2@Q2I!s:'IO2OBO<f5O4S2SQ!vL$`eS2TQ23O1S2UQ1k!ty$;!s7$O2S2VQ2T!xV&;O2S2WO1S2X!sN-W!sN%Yg00aJS2Z!ua%!tW$;!|V9L!|V%[O2!sa%\O2S2]g00alS2^!&4O$bFS2_!sq$\O2!wn'D!s7'S2`Q2\!{d%E!tZ$\Q2E!sO,`Q2EO3O!}`$a!wE+!tb?M!tb%b!tb%O2S2cQ1=p-0!w=$Kg00bbS2dO1Q1<Q2dO1g00cNQ1=f!u9$eg00clS2f!yy$g00dJS2gg00dnS2h!s;'eYS2ig00f8S2jQ2jg00fXS2kg00g8S2lQ!sQ&Q2iQ!sG$Q!sB%\S2m!xj%hGS2n!ta$n!y<$hjS2og00iQ!s;$3O2S2pO4g00j4S2qO7S2rg00jTS2sQ2j!tT$k6S2t!t97Q!tP9Q!tK'kZS2u!v~$!tQ%yO2S2v!s4'!&<z'3S2wQ2oQ2pO4Q2qO7g00l=!t$7f3O6S2xO7O8g00la!sJ,kO2S2yg00mCf0f2Q2Mg00n5S2zg00nUS2{!x[%!s6$o5f0f2O2Q2{O3dg00oa!tt$Ef1O3O4S2|i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!}N$8i294__p!s4%9!y%'kQ1nf0O2S2}Q2^!s6$!#6U$!u~'S2~f1O2f2O2!#?W'128!s+$9f0Q1kfP!vb$fQf6O3i2:7__arith!tS$:i2;2z5!s2$;i2<2H!s2%<i2=5cstr0!s5$=i2>4cstr!s4$>i2?3LR!sA%?!tf02=O2S30fKO2Q1kfJ!tI$O2eQ1KQ!{>110@S31!wO&!{7%Q!yGVQ!xt&!y4+!#;X7!s2+!#@012!#[o/32O!#;w=O1S33O2S34!z/&!tfB!{&$34!ti7lQ!#]&-S35!{6$36!u@$v!t,&O7Q2yQ2|!yd%!yX%!yO%!w8&2~Q33!w-$Q1MQ33Q35O2S37!|A%38O2f!wi%:!sW&30!sW%38!wX6Q!wS~!wS$l!wY7!#@B,!wDCO1S39O2S3:!wFO:!t\,2GO1S3;!w2%<!w2U9!w2,9Q3;O2S3!#4M%3>!w289O2Q3>O2eO9O:Q1wQ1|Q28Q!#AX/zQ1{fAf3f2Q!#AS+zQ2;Q2<Q1{!um%?f1Q2SQ2JQ2UQ2VQ2XQ2YQ2]Q2aQ!#980!xA12e!x<,g!vJ9rQ!#7Y%!x^Yu!s+-!#7J'N!w%%@!xw-5O1S3AO2S3BO3S3C!#7`/Q!#7C$!wI;!#5v$!#5n/!#5d/zQ!t$%D!#5_Ez!#5_&!ws%!s+$;!s+$<!s+$=!s+$>!s+$?!t21?O2S3E!#50,z!#507!|Vh!v?%!#3pI!#3>$3@!{2K3D!#3>'37!u=$S3F!{#5E!#33%F!u[~2oQ!~,J!}g%!u[Q!}g&3=!u[&G!u[8!}\$G!}\-21Q27!}\1}Q20f=!}\2}!}\&20!}\%H!}\~!}\vS!}\%IQ!}I%J!}Io}!}I&K!}IF}!}IZ}Q3HO2S3L!}I-}!}I~J!}IUI!zlLK!}I0}O2S3M!zl5L!}I&M!u[~!}IT!u[P!}I-!u[$N!u[8!}I$N!}I&g010^Q1[Q26f9!}V$B!#ZM'!#WjC1~O4f9!#Wg0S3OO4f5!~@024Q3Of4!~@$1Eg0118S3P!#Ym$!sB$O4g012>S3Q!s;+!~\%3OO1O1!sE$3?S3R!ss%!#=V%!tj425f:!#YE11O1O3f4Q!t=%P!uJF!#Pb0K!#`x%;!#`x4Eg014JS3S!#[0B[O4f<!vD3TO1g015PS3UQ1BfQQ24g016TS3VQ3TO1O4Q!v+%R!uh?!t60bO4f=!uv64Q3R!t/$!smH!uw2N!uw&>!u73!%-M$3!#eY'3SQ3WO1Q!uF%T!xG$V!t:QO!t:&?!u;4!v''U!u<ZP!t$&@!v=81[Q2Ri2@2bspB012@Q1[!#^',!t:0f0!sg3Q2H!u}$12@Q2:fUfTfS!tuZRO4O1S3XO4fBO3S3Y!t:3S3Zf:g017]S3[!tn$H!s+$!#7^&24f0O2S3\fU!#7]$TQ24!#]E$A1z!uS$AQ!#a11BO2S3]!#a1/3XO2S3^O2S3_!#_3%!v%$3]O1S3`!#Z+23^O1S3a!#`N%3bQ!#`I>2LQ3]Q3`!#]f%3`O2Q3_Q!#^w$3aO2Q!#^r6Q!#^m0Q!#^h+RQ3^Q3a!su'a!#^]%>O4Q3b!#^7&!#[r3S!#lt$S3cO1Q!#^G'3cO1O2!#^l+DO2S3d!sH0d!sH%!#^aEU!#n#%!t5$eO2!wl$EQ!#^Q$!s7$!#^Q-3eO2S3fQ3e!#^Q,3e!#^Q-3f!#^Q'!#^NGV!tO,O2!#AX~!#AXHn!s+$4O2S3g!s4'H!yH%h!#AUm24!#df$3i!#AUBY!t\$fZf?!#AUO3ifT!|k%S!|k&eQ3Zf0Q3YO1S3jO6Q!}R53\!#?j-!u|%k!#lY%A!#?Txh!#B1Tg!#?TKi!#Ac%kO2S3l!#?L'3leQ3ZQ!u{>!#@2+!u{%m!u{~!u{+!#BQO!u{P9O2Q3mO2S3n!u{,n!u{+O9i2B3CS4!sA$Bi2C3_H0!ug$Ci2D2_H!s2$Di2E3Hwf!s3$E!#my$n211100001012!s/$00i2F1!sX%F!sK=O:O4!s$'!#|95MfIO7ei2G2GT!sq$Gi2H2WB!s2$Hi2I2WM!s2$Ii2J2MU!s2$Ji2K2A4!s2$Ki2L2LR!s2$L!tU=!tu%!s+$0!sL'0!sL-122!sL+i2M2A3!s2$M!sR7!sx/i2N2A!yJ%N!tLCi2O2A!#fs$O!s~EP1d!s1$Pi2Q2hi!s2$Qi2R2lo!s2$Ri2S1W!s1$Si2T2m'!s2$!vd%3o").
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
    intros st LB m m' W lo hi d d' LA (O1 & O2 & O3 & O4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & PC & J1 & J2 & J3) HP SUB MU WM WN CE ET.
    pose proof ATOP_lo as AL.
    assert (R : forall p A sz, In (p, A, sz) LA -> 0 < A /\ A + sz <= ATOP /\ (A + sz <= AddrU.img_lo \/ AddrU.img_hi <= A)).
    { intros p A sz Hin. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ Hin)) as (R1 & _ & _ & R4 & R5). cbn in R1, R4, R5. lia. }
    assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (R _ _ _ I1) as R1. pose proof (R _ _ _ I2) as R2. pose proof (R _ _ _ I3) as R3.
    unfold scratch_ok. rewrite ET. split; [exact O1|]. split; [exact O2|]. split; [exact O3|]. split; [exact O4|].
    exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
    unfold PDSL_STATICS in *.
    split; [eapply rw_cells_transport; [exact PC| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 32; eapply wnote_disjoint; [exact WN| lia| lia| lia]]|].
    split; [eapply rw_cells_transport; [exact J1| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 8192; eapply wnote_disjoint; [exact WN| lia| lia| lia]]|].
    split; [eapply rw_cells_transport; [exact J2| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 16384; eapply wnote_disjoint; [exact WN| lia| lia| lia]]|].
    eapply rw_cells_transport; [exact J3| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 32768; eapply wnote_disjoint; [exact WN| lia| lia| lia]].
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
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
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
    intros F d d' st st' m m' W c c' LA LBL errv V REL WF CH SC HP LR AEF PAY CFG IB1 IB2 IB3 ERR UP UR AUX BAND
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
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame_note; [exact AEF| exact MU| exact WM| exact WN| lia]. }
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
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BAND0 & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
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
        try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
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
