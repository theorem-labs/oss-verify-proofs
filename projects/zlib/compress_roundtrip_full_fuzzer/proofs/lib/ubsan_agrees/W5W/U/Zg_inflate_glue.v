(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W at 1.4 (                  , DEV;                     ): the 1.3.1 W5W text W5W/Zg_inflate_glue.v re-based onto route Z's 1.4 W5U/U text W5U/Zg_inflate_glue.v by declaration blocks (base = the 1.3.1 U text W5V/Zg_inflate_glue.v). NOT A DELIVERABLE until checked. *)
(* W5W (                  , the UBSan bridge):        's N4 step (W5N/P/Zg_inflate_glue.v md5                                  over W5R/P/Zg_inflate_glue.v) on W5V/U/Zg_inflate_glue.v md5                                 , by declaration blocks: blocks N4 left as they were keep W5V's text (KReplay records); blocks N4 changed are W5N's, renamed to the U trees and marked [N4->U] (                 r2). *)
(* W5V (                  , the UBSan bridge): copy of                         md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Zg_inflate_glue.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Z_infl_top_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_inflate_glue.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5N.P.Zg_inflate_glue.   (*         (U): updw_core_wbytes / updw_core_facts, N4 *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_updwin_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_updwin_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_inflate_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.HarnessSmall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefZApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateRel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateSafeTY2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateEqS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateCall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateFrameIn.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZApiInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZTaintI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefUpdWin1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefInflateEqB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_updwin_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_updwin_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZG.RefInflateEqS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZG.InflateFrameIn.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZG Require Import RefInflateEqB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep ] ]
        | lia ].
Ltac2 kr_t_Zg_inflate_glue () := "C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface3arrC47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z:RefUpdWin19updw_coreC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState9is_windowC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState8is_wsizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState8is_wnextC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState8is_whaveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U=Z_updwin_pure6uw_setC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7is_backI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState;iset_windowC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState:iset_wsizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState:iset_wnextC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState:iset_whaveI47Corelib4Init9Datatypes6option00K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState=inflate_state01K47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U=Z_updwin_pure?updw_core_shapeI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState=inflate_state00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z5ZProg3blkI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7codeptr00K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState2iw01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U<Zg_infl_defs4PATGC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState3w_sK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState8is_wbitsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7is_headC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState8is_flagsK47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7is_modeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState3w_rK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState3w_cC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs8ix_inputC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5PATIqC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState8ic_inputC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState9ic_outbufC56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5bk_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs3ISRC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7is_lastC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState;is_havedictC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs4OBYTC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7is_wrapI47Corelib4Init5Logic3and00K47Corelib4Init5Logic2or01K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2or02K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega5Tauto8GFormula07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5bkmaxC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs8bkmax_leK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr02C56Stdlib6ZArith6BinInt1Z3eqbI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState6ir_putC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState6ir_outC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7ir_leftC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState=is_window_blkC47Corelib4Init5Logic3notC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs7ix_haswC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs8ix_rest0C47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface7arr_getK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState4HEADC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState3BADK47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState5FLAGSC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState4HCRCC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState3MEMK46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs4ictx00I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState5icall00I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState5iregs00K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init5Logic5False00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState6LENEXTC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState4DISTC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7DISTEXT".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma W0_PATG : forall X s zc,
  PATIq0 s -> ix_input X = arr_of_list (zc_input zc) -> zlength (zc_input zc) < 2^31 ->
  zc_avail_out zc = Z.of_nat (length (ix_rest0 X)) -> Z.of_nat (length (ix_rest0 X)) < 2^31 ->
  (is_window_blk s <> None <-> ix_hasw X = true) ->
  is_wbits s = ix_wb X ->   (* [N4] *)
  bk_ok s ->   (*         (U,                  ,                W193 refuted without it): PATG's bk_ok, as W5V's text
                  and W0_PATG0 / W0_PATGz *)
  PATG X (W0 s zc).
Proof.
  intros X s zc (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8) EIN LIN EAO LR0 HW HWB PBK.
  assert (EM : is_mode (s_entry s) = (if is_mode s =? TYPE then TYPEDO else is_mode s)) by (destruct (s_entry_facts s) as (_&_&_&_&_&_&_&_&_&_&E&_); exact E).
  assert (EQ : forall A (f : inflate_state -> A), (forall x v, f (iset_mode x v) = f x) -> f (s_entry s) = f s).
  { intros A f Hf. unfold s_entry. destruct (is_mode s =? TYPE); [apply Hf| reflexivity]. }
  unfold PATG, W0, OBYT, ISR. cbn [w_s w_c w_r ir_put ir_out ir_left ic_input ic_outbuf icall_of_zcall].
  rewrite (EQ _ is_wrap), (EQ _ is_wbits), (EQ _ is_head), (EQ _ is_flags), (EQ _ is_check), (EQ _ is_window_blk), (EQ _ is_last), (EQ _ is_havedict), (EQ _ is_window) by reflexivity.
  rewrite EM.
  split; [exact P1|]. split; [exact HWB|]. split; [exact P3|].
  split. { destruct P4 as [F0|(F1 & HM)]; [left; exact F0| right]. split; [exact F1|]. split; [|split; reflexivity].
           destruct HM as [E|E]; rewrite E; [left| right]; reflexivity. }
  split. { destruct (Z.eqb_spec (is_mode s) TYPE) as [E|E]; [unfold TYPEDO, FLAGS, HCRC; lia| exact P5]. }
  split; [exact (proj1 HW)|]. split; [symmetry; exact EIN|]. split; [rewrite EIN, arr_len_of_list; exact LIN|].
  split; [unfold arr_make; rewrite arr_len_init; exact EAO|]. split; [exact LR0|].
  split; [split; assumption|].
  split.
  { split; [intros i Hi; lia|]. split; [exact P8|]. split; [lia|]. split; [unfold NOPUTb; apply andb_false_r| exact (proj2 HW)]. }
  unfold bk_ok. rewrite (EQ _ is_back) by reflexivity. rewrite EM.
  unfold bk_ok in PBK.
  destruct (Z.eqb_spec (is_mode s) TYPE) as [E|E]; [| exact PBK].
  rewrite E in PBK. assert (HB : bkmax TYPE = bkmax TYPEDO) by reflexivity. rewrite <- HB. exact PBK.
Qed.
(* [N4->U] new in W5N *)
Lemma W0_PATG0 : forall X s zc,
  WRAPOK (is_wrap s) -> is_head s = 0   (* [N4b] was is_wrap s = 5 *) -> is_flags s = -1 -> is_window_blk s = None -> is_wsize s = 0 ->
  ((is_mode s = HEAD /\ is_wbits s = 0 /\ HDR0 X (W0 s zc)) \/ (is_mode s = BAD /\ (is_wbits s = 0 \/ 16 <= is_wbits s <= 23))) ->
  (is_last s = 0 \/ is_last s = 1) -> (is_havedict s = 0 \/ is_havedict s = 1) ->
  (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256) ->
  ix_input X = arr_of_list (zc_input zc) -> zlength (zc_input zc) < 2^31 ->
  zc_avail_out zc = Z.of_nat (length (ix_rest0 X)) -> Z.of_nat (length (ix_rest0 X)) < 2^31 ->
  ix_hasw X = false ->
  bk_ok s ->   (*         (U,           ): PATG0's bk_ok *)
  PATG0 X (W0 s zc).
Proof.
  intros X s zc P1 P3 P4 P6 P7 P9 PL PH P8 EIN LIN EAO LR0 HW PBK.
  assert (EM : is_mode (s_entry s) = (if is_mode s =? TYPE then TYPEDO else is_mode s)) by (destruct (s_entry_facts s) as (_&_&_&_&_&_&_&_&_&_&E&_); exact E).
  assert (EQ : forall A (f : inflate_state -> A), (forall x v, f (iset_mode x v) = f x) -> f (s_entry s) = f s).
  { intros A f Hf. unfold s_entry. destruct (is_mode s =? TYPE); [apply Hf| reflexivity]. }
  unfold W0 in *. unfold PATG0, OBYT, ISR. cbn [w_s w_c w_r ir_put ir_out ir_left ic_input ic_outbuf icall_of_zcall].
  rewrite (EQ _ is_wrap), (EQ _ is_wbits), (EQ _ is_head), (EQ _ is_flags), (EQ _ is_window_blk), (EQ _ is_wsize), (EQ _ is_last), (EQ _ is_havedict), (EQ _ is_window) by reflexivity.
  rewrite EM.
  split; [exact P1|]. split; [exact P3|]. split; [exact P4|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact P6|]. split; [exact HW|]. split; [exact P7|].
  split. { destruct P9 as [(M & W & H)|(M & W)]; [left| right]; rewrite M.
           - split; [reflexivity|]. split; [exact W| exact H].
           - split; [reflexivity| exact W]. }
  split; [symmetry; exact EIN|]. split; [rewrite EIN, arr_len_of_list; exact LIN|].
  split; [unfold arr_make; rewrite arr_len_init; exact EAO|]. split; [exact LR0|].
  split; [split; assumption|].
  split.
  { split; [intros i Hi; lia|]. split; [exact P8|]. split; [lia|]. split; [unfold NOPUTb; apply andb_false_r| rewrite HW; intros E; discriminate E]. }
  (*         (U): bk_ok at W0: s_entry keeps state->back, and HEAD / BAD are not TYPE *)
  unfold bk_ok in PBK |- *. rewrite (EQ _ is_back) by reflexivity. rewrite EM.
  destruct P9 as [(M & _)|(M & _)]; rewrite M in PBK |- *; exact PBK.
Qed.

(** [N6] a gzip header at the call's entry: PATGz at W0 (the saved bits are W0's register bits) *)
(* [N4->U] new in W5N *)
Lemma W0_PATGz : forall X s zc,
  PATIqh s -> ix_input X = arr_of_list (zc_input zc) -> zlength (zc_input zc) < 2^31 ->
  zc_avail_out zc = Z.of_nat (length (ix_rest0 X)) -> Z.of_nat (length (ix_rest0 X)) < 2^31 ->
  (is_window_blk s <> None <-> ix_hasw X = true) ->
  is_wbits s = ix_wb X ->
  bk_ok s ->   (*         (U,           ): PATGz's bk_ok *)
  PATGz X (W0 s zc).
Proof.
  intros X s zc (P1 & P2 & P3 & P4 & P5 & P6 & PB & PL & PH & P8) EIN LIN EAO LR0 HW HWB PBK.
  assert (EM : is_mode (s_entry s) = (if is_mode s =? TYPE then TYPEDO else is_mode s)) by (destruct (s_entry_facts s) as (_&_&_&_&_&_&_&_&_&_&E&_); exact E).
  assert (EQ : forall A (f : inflate_state -> A), (forall x v, f (iset_mode x v) = f x) -> f (s_entry s) = f s).
  { intros A f Hf. unfold s_entry. destruct (is_mode s =? TYPE); [apply Hf| reflexivity]. }
  assert (MT : is_mode s <> TYPE) by (destruct P4 as [M|M]; [unfold TYPE, FLAGS, HCRC in *; lia| rewrite M; unfold TYPE, BAD; lia]).
  replace (is_mode s =? TYPE) with false in EM by (symmetry; apply Z.eqb_neq; exact MT).
  unfold PATGz, W0, OBYT, ISR. cbn [w_s w_c w_r ir_put ir_out ir_left ir_bits ic_input ic_outbuf icall_of_zcall].
  rewrite (EQ _ is_wrap), (EQ _ is_wbits), (EQ _ is_head), (EQ _ is_flags), (EQ _ is_check), (EQ _ is_window_blk), (EQ _ is_last), (EQ _ is_havedict), (EQ _ is_window) by reflexivity.
  rewrite EM.
  split; [exact P1|]. split; [exact HWB|]. split; [exact P3|]. split; [exact P4|]. split; [exact P5|]. split; [exact P6|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact (proj1 HW)|]. split; [symmetry; exact EIN|]. split; [rewrite EIN, arr_len_of_list; exact LIN|].
  split; [unfold arr_make; rewrite arr_len_init; exact EAO|]. split; [exact LR0|].
  split; [split; assumption|].
  split.
  - split; [intros i Hi; lia|]. split; [exact P8|]. split; [lia|]. split; [unfold NOPUTb; apply andb_false_r| exact (proj2 HW)].
  - split; [exact PB|].
    (*         (U): bk_ok at W0: s_entry keeps state->back, and the mode is not TYPE (MT) *)
    unfold bk_ok in PBK |- *. rewrite (EQ _ is_back) by reflexivity. rewrite EM. exact PBK.
Qed.

Definition zi_stepG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_inflate_glue.zi_stepG.
Definition sA_facts := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_inflate_glue.sA_facts.
Definition updw_core_wbytes := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5N.P.Zg_inflate_glue.updw_core_wbytes.
Definition updw_core_facts := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5N.P.Zg_inflate_glue.updw_core_facts.

Lemma updw_core_back : forall s src e copy, is_back (updw_core s src e copy) = is_back s.
Proof. intros s src e copy. rewrite (updw_core_shape s src e copy). cbv zeta. unfold uw_set. destruct s; reflexivity. Qed.

(* [W14-CONFLICT] both W5W and route Z changed this block; W5W text kept *)
Lemma PATIq_of_PATG : forall X s c r s_f, PATG X (mkW s c r) ->
  8 <= ix_wb X <= 15 ->   (* [N4] *)
  is_wrap s_f = is_wrap s -> is_wbits s_f = is_wbits s -> is_head s_f = is_head s -> is_flags s_f = is_flags s ->
  (is_mode s_f = is_mode s \/ (is_mode s_f = MEM /\ is_flags s = 0)) -> is_last s_f = is_last s -> is_havedict s_f = is_havedict s ->
  (forall i, 0 <= i < arr_len (is_window s_f) -> 0 <= arr_get (is_window s_f) i < 256) ->
  (GZF (is_flags s) -> 0 <= is_check s_f < 2^32) ->   (* [N6] the final check of a gzip stream is a crc32 value *)
  is_back s_f = is_back s ->   (*         (U,                  , pc-inflate        /                W194): U PATIq has bk_ok s_f *)
  PATIq s_f.
Proof.
  intros X s c r s_f (P1 & P2 & P3 & P4 & P5 & _ & _ & _ & _ & _ & [P11 P12] & _ & PBK) XWB E1 E2 E3 E4 E5 E6 E7 HWB HCKf EB. cbn [w_s w_r] in *.
  split.
  - left; unfold PATIq0. rewrite E1, E2, E3, E4, E6, E7. split; [exact P1|]. split; [left; rewrite P2; exact XWB|]. split; [exact P3|].
    split. { destruct P4 as [[[F0|(G & _)]|(W0 & F0r)]|(F1 & HM & _)];
             [left; left; left; exact F0| left; left; right; split; [exact G| exact (HCKf G)]| left; right; split; [exact W0| exact F0r]|].
             destruct E5 as [E5|(_ & E5)]; [right; rewrite E5; split; assumption| left; left; left; exact E5]. }
    split. { destruct E5 as [E5|(E5 & _)]; rewrite E5; [exact P5| unfold MEM, FLAGS, HCRC; lia]. }
    split; [exact P11|]. split; [exact P12| exact HWB].
  - unfold bk_ok in *. rewrite EB.
    destruct E5 as [E5|(E5 & _)]; rewrite E5; [exact PBK|].
    pose proof (bkmax_le (is_mode s)) as BM. assert (bkmax MEM = 1050) by (unfold bkmax, MEM, LENEXT, DIST, DISTEXT; reflexivity). lia.
Qed.

