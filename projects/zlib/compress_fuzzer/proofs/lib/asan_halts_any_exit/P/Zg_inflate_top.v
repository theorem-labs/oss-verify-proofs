(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths for zlib/compress_fuzzer. *)

(* Modified by Theorem Labs, 2026-12. Use the shared stream postcondition. *)
(* Modified by Theorem Labs, 2027-01: 32 lemmas that no proof uses are taken out; files that nothing here uses are no
   longer loaded. *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.Contracts.Stream Require Private.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.Contracts.Framework Require Spatial.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr Ceiling.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Stdio Prog ZTarget Target ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Rnd Layout Drv_kit F_fwrite Z_kit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_irep Z_ikit Z_infl_defs Z_infl_defs2 Zg_infl_defs Z_infl_loop Zg_infl_arms Z_updwin_pure Z_updwin Zg_updwin_pure Zg_updwin_iface Z_infl_leave Zg_infl_leave Z_infl_leave2
  Z_infl_top_pure Z_inflate_glue Zg_inflate_glue Zg_inflate_mem Zg_infl_iface Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate HarnessSmall RefInflateSafeD RefInflateSafeTY RefInflateEqS
  RefInflate_runA RefUpdWin1 RefInflateRel RefInflateEqB InflateFrameIn ZApiInst ZTaintI.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Transparent the_zapi.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Section TOP.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.

  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
  Variables (st : PState) (LB : list block) (S C U cl size : Z) (comprc uc : list Z) (x : istream).
  Variables (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word).
  Variables (s_a : inflate_state) (Awl : Z) (ain no aout : Z).

  Notation ti := (zs_total_in (iz_z x)).
  Notation to := (zs_total_out (iz_z x)).
  Notation zc := (zi_zcall comprc x ain aout).
  Notation OW := (iblk_list w Awl sp_ As).
  Notation L := (Z_irep.mkIL S As Awl (C + ti) (U + no)).
  Notation rest0 := (firstn (Z.to_nat aout) (skipn (Z.to_nat no) (to_bytes uc))).
  Notation hasw := (match w with Some _ => true | None => false end).
  Definition topX : ictx :=
    mkIX L 0 lo (arr_of_list (zc_input zc)) rest0 hasw m sp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc.

  Hypothesis ENV : lx_env m st OW LB sp tp B lo errv canary.
  Hypothesis INC : exists b, In b LB /\ blk_addr b = C /\ blk_size b = cl.
  Hypothesis INU : exists b, In b LB /\ blk_addr b = U /\ blk_size b = size.
  Hypothesis LCL : Prelim.zlength comprc = cl.
  Hypothesis LUC : Prelim.zlength uc = size.
  Hypothesis RTI : 0 <= ti /\ 0 <= ain /\ ti + ain <= cl /\ ain < 2^31.
  Hypothesis RNO : 0 <= no /\ 0 <= aout /\ no + aout <= size /\ aout < 2^31.
  Hypothesis RTO : 0 <= to /\ to + aout < 2^63.
  Hypothesis SEPCU : U + size <= C \/ C + cl <= U.
  Hypothesis SIF : strm_in_frame sp S B.
  Hypothesis LOSP : lo <= bv_unsigned sp - Z_INFLATE_STACK.
  Hypothesis HWA : w <> None -> Awl = Aw.

  Lemma top_lens : arr_len (arr_of_list (zc_input zc)) = ain /\ Z.of_nat (length rest0) = aout.
  Proof.
    split.
    - rewrite arr_len_of_list. unfold zi_zcall. cbn [zc_input]. unfold zfirstn, zskipn, ZIface.zlength. unfold Prelim.zlength in LCL.
      rewrite length_firstn, length_skipn. lia.
    - unfold Prelim.zlength in LUC. unfold to_bytes. rewrite length_firstn, length_skipn, length_map. lia.
  Qed.

  Hypothesis ARMS : arms_okg 0.
  Hypothesis ADLER32 : adler32_stmt.
  Hypothesis UPDW_HAVE : updwin_have_stmt.
  Hypothesis UPDW_BLOCK : updwin_ret_block_stmt.
  Hypothesis HWb : w = None <-> is_window_blk s_a = None.
  Hypothesis HZQ : izq m L (iz_z x).
  Hypothesis HIST : IST m L s_a.
  Hypothesis HIREL : IREL s_a x.
  Hypothesis HATY : ATY s_a.
  Hypothesis HPQ : PATIq s_a.
  Hypothesis PUB : rw_cells psegs m S (zs_pub (C + ti) ain ti (U + no) aout to p1 p2).
  Hypothesis CARR : u8arr psegs m C (to_bytes comprc).
  Hypothesis CBYT : Forall (fun c => 0 <= c < 256) comprc.
  Hypothesis UARR : u8arr psegs m U (to_bytes uc).

  Lemma top_INV : INV s_a.
  Proof. destruct HIREL as (_ & _ & H & _). exact H. Qed.

  Definition lv_S0 (w' : iw) := s_rest (w_s w') (w_r w').
  Definition lv_C0 (w' : iw) := c_rest (w_c w') (w_r w').
  Definition lv_o (w' : iw) := ir_out (w_r w') - ir_left (w_r w').
  Definition asked (stop : istop) (w' : iw) : bool :=
    match stop with SRet _ => false | SLeave => lv_cond 0 (lv_S0 w') (lv_C0 w') (w_r w') && no_window (w_s (lv_w w')) end.
  Definition fin_w (stop : istop) (w' : iw) : iw :=
    match stop with
    | SRet _ => w'
    | SLeave => if lv_cond 0 (lv_S0 w') (lv_C0 w') (w_r w')
                then mkW (updw_core (w_s (lv_w w')) (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w')) (w_c (lv_w w')) (w_r w')
                else lv_w w'
    end.
  Definition fin_rc (stop : istop) (w' : iw) : Z :=
    match stop with
    | SRet rc => rc
    | SLeave => ret_model 0 (wrap32 (ir_in (w_r w') - ir_have (w_r w'))) (wrap32 (ir_out (w_r w') - ir_left (w_r w'))) (w_r w')
    end.

  Lemma top_wfacts : forall w', WINV w' -> PATG topX w' ->
    WFACTS (w_s (lv_w w')) /\ 16180 <= is_mode (w_s w') <= 16211 /\ 0 <= is_wsize (w_s w') <= 32768
    /\ 0 <= lv_o w' <= aout /\ lv_o w' <= ir_put (w_r w') /\ 0 <= ir_put (w_r w') <= aout /\ 0 <= ir_left (w_r w') <= aout /\ 0 <= ir_have (w_r w') <= ain
    /\ is_window_blk (w_s (lv_w w')) = is_window_blk (w_s w') /\ is_mode (w_s (lv_w w')) = is_mode (w_s w') /\ is_wsize (w_s (lv_w w')) = is_wsize (w_s w')
    /\ ic_next_out (w_c (lv_w w')) = ir_put (w_r w') /\ ic_outbuf (w_c (lv_w w')) = ic_outbuf (w_c w').
  Proof.
    intros [s c r] HW HP. destruct top_lens as (LI & LR).
    destruct HW as (HCORE & HREGS & HMF & _). cbn [w_s w_c w_r] in *.
    destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & _ & _ & _).
    destruct HP as (Pw & Pwb & _ & _ & _ & _ & Pin & Pin1 & Pout & Pout1 & _ & (_ & _ & POL & _ & _)). cbn [w_s w_c w_r topX ix_input ix_rest0] in *.
    rewrite Pin, LI in Rnh. rewrite Pout, LR in Rpl.
    pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM in RM.
    destruct HCORE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & _).
    unfold lv_w, lv_o. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst snd].
    assert (WF0 : WFACTS s).
    { unfold WFACTS, uw_wnext0, uw_whave0. split; [exact Pwb|]. split; [intros NE; rewrite (C3 NE), Pwb; reflexivity|].
      destruct (Z.eqb_spec (is_wsize s) 0) as [E|NE]; [split; [lia|]; split; [lia|]| pose proof (C3 NE) as E3; rewrite Pwb in E3; change (shl32 1 15) with 32768 in E3; pose proof (C7 NE); split; [lia|]; split; [lia|]];
        intros NB; destruct (C2 NB) as [E2 _]; rewrite E2, Pwb; reflexivity. }
    split. { destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); exact WF0. }
    split; [lia|]. split. { destruct WF0 as (_ & W2 & _). destruct (Z.eq_dec (is_wsize s) 0); [lia| rewrite (W2 n); lia]. }
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); repeat split; reflexivity.
  Qed.

  Lemma lv_cond_v : forall s c r, 0 <= ir_out r - ir_left r < 2^32 ->
    lv_cond 0 (s_rest s r) (c_rest c r) r = lv_condv 0 (is_mode s) (is_wsize s) (ir_out r - ir_left r).
  Proof.
    intros s c r H. unfold lv_cond, lv_condv, s_rest, c_rest.
    cbn [is_wsize is_mode iset_bits iset_hold ic_avail_out icset_avail_in icset_next_in icset_avail_out icset_next_out].
    rewrite wrap32_id by lia. reflexivity.
  Qed.

  Lemma c_rest_proj : forall c r, ic_outbuf (c_rest c r) = ic_outbuf c /\ ic_next_out (c_rest c r) = ir_put r
    /\ ic_avail_out (c_rest c r) = ir_left r /\ ic_avail_in (c_rest c r) = ir_have r.
  Proof. intros. unfold c_rest. repeat split; reflexivity. Qed.

  Lemma top_model_noask : forall stop w' ans,
    inf_loop ivar_ref 0 (W0 s_a zc) = (stop, w') -> WINV w' -> PATG topX w' -> asked stop w' = false ->
    inflate_p ans s_a zc 0 = ((w_s (fin_w stop w'), zret_of_icall (w_c (fin_w stop w')) (fin_rc stop w')), false).
  Proof.
    intros stop w' ans EL HW' HP' HASK.
    rewrite (inflate_p_shape ans s_a zc 0 (RefInflateSafeS2.INV_check _ top_INV)), EL.
    destruct stop as [|rc]; [|reflexivity]. cbn [fin_w fin_rc].
    destruct (top_wfacts w' HW' HP') as (_ & _ & _ & RO & _ & _ & _ & _ & _ & _ & _ & _ & _).
    destruct (c_rest_proj (w_c w') (w_r w')) as (Q1 & Q2 & Q3 & Q4).
    unfold leave_res. cbv zeta. unfold asked, lv_S0, lv_C0 in HASK. unfold lv_S0, lv_C0. rewrite Q1, Q2, Q3, Q4.
    unfold lv_o in *. rewrite !(wrap32_id (ir_out (w_r w') - ir_left (w_r w'))) by lia.
    unfold lv_w. cbn [w_s w_c].
    destruct (lv_cond 0 (s_rest (w_s w') (w_r w')) (c_rest (w_c w') (w_r w')) (w_r w')) eqn:EC; [|reflexivity].
    cbn [andb w_s w_c] in HASK |- *. unfold uw_pure, no_window. unfold no_window, lv_w in HASK. cbn [w_s] in HASK.
    destruct (is_window_blk (fst (lv_pre (s_rest (w_s w') (w_r w')) (c_rest (w_c w') (w_r w')) (w_r w')))) as [b|]; [reflexivity| discriminate HASK].
  Qed.

  Definition fin_c (stop : istop) (w' : iw) : icall := match stop with SRet _ => w_c w' | SLeave => w_c (lv_w w') end.

  Lemma lvw_fields : forall w', let s1 := w_s (lv_w w') in let s := w_s w' in
    is_wrap s1 = is_wrap s /\ is_wbits s1 = is_wbits s /\ is_head s1 = is_head s /\ is_flags s1 = is_flags s /\ is_mode s1 = is_mode s
    /\ is_last s1 = is_last s /\ is_havedict s1 = is_havedict s /\ is_window s1 = is_window s /\ is_window_blk s1 = is_window_blk s.
  Proof.
    intros [s c r]. cbv zeta. unfold lv_w. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst].
    destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); repeat split; reflexivity.
  Qed.

  Variable R : zreps.
  Hypothesis ER : zr_i R = zr_i_def.
  Hypothesis FRM0 : frm0 fc.

  Lemma top_model_ask : forall w' ans,
    inf_loop ivar_ref 0 (W0 s_a zc) = (SLeave, w') -> WINV w' -> PATG topX w' -> asked SLeave w' = true ->
    inflate_p ans s_a zc 0
    = (match ans with
       | None => (iset_mode (w_s (lv_w w')) MEM, zret_of_icall (w_c (lv_w w')) Z_MEM_ERROR)
       | Some (b, g) => (updw_core (iset_window (iset_window_blk (w_s (lv_w w')) (Some b)) (iarr_u8_of g 0 32768)) (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w'),
                         zret_of_icall (w_c (lv_w w')) (fin_rc SLeave w'))
       end, true).
  Proof.
    intros w' ans EL HW' HP' HASK.
    rewrite (inflate_p_shape ans s_a zc 0 (RefInflateSafeS2.INV_check _ top_INV)), EL.
    destruct (top_wfacts w' HW' HP') as ((Hwb & _) & _ & _ & RO & _).
    destruct (c_rest_proj (w_c w') (w_r w')) as (Q1 & Q2 & Q3 & Q4).
    unfold leave_res. cbv zeta. unfold asked, lv_S0, lv_C0 in HASK. rewrite Q1, Q2, Q3, Q4. cbn [fin_rc].
    unfold lv_o in *. rewrite !(wrap32_id (ir_out (w_r w') - ir_left (w_r w'))) by lia.
    apply andb_prop in HASK. destruct HASK as [EC ENW]. rewrite EC.
    unfold lv_w in *. cbn [w_s w_c] in *. unfold uw_pure, lv_mem. rewrite ENW. unfold no_window in ENW.
    destruct (is_window_blk (fst (lv_pre (s_rest (w_s w') (w_r w')) (c_rest (w_c w') (w_r w')) (w_r w')))) as [b|]; [discriminate ENW|].
    rewrite Hwb. change (shl32 1 15) with 32768.
    destruct ans as [[b g]|]; reflexivity.
  Qed.

  Definition topXm (mb : mem) : ictx :=
    mkIX L 0 lo (arr_of_list (zc_input zc)) rest0 hasw mb sp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc.

  Definition topX2 (A : Z) (mb : mem) : ictx :=
    mkIX (il_setw L A) 0 lo (arr_of_list (zc_input zc)) rest0 true mb sp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc.

  Notation s_blk w' junk := (updw_core (iset_window (iset_window_blk (w_s (lv_w w')) (@Some ZProg.blk 6%N)) (iarr_u8_of (gwb junk) 0 32768)) (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w')) (only parsing).

  Lemma zi_step_eq : forall s_a0 x0 comprc0 gw ok ans s' zr ask,
    IREL s_a0 x0 -> ATY s_a0 -> ZC (zi_zcall comprc0 x0 ain aout) -> ans = wans_g gw ok ->
    inflate_p ans s_a0 (zi_zcall comprc0 x0 ain aout) 0 = (s', zr, ask) ->
    exists s_c', zi_inflate comprc0 x0 ain aout ok
                 = (mkIZ s_c' (zr_strm zr), ZIface.zlength (zc_input (zi_zcall comprc0 x0 ain aout)) - zr_consumed zr, aout - ZIface.zlength (zr_output zr), zr_output zr, zr_rc zr)
                 /\ IREL s' (mkIZ s_c' (zr_strm zr)) /\ ATY s'.
  Proof.
    intros s_a0 x0 comprc0 gw ok ans s' zr ask HI HA HZ -> E.
    destruct (zi_stepG s_a0 x0 comprc0 ain aout gw ok HI HA HZ) as (s_c' & EZI & HIREL' & HATY' & _). cbv zeta in EZI, HIREL', HATY'.
    change Z_NO_FLUSH with 0 in EZI, HIREL', HATY'. rewrite E in EZI, HIREL', HATY'. cbn [fst snd] in EZI, HIREL', HATY'.
    exists s_c'. split; [exact EZI|]. split; [exact HIREL'| exact HATY'].
  Qed.

  Lemma PATIq_of_PATG_w : forall X w' s_f, PATG X w' ->
    is_wrap s_f = is_wrap (w_s w') -> is_wbits s_f = is_wbits (w_s w') -> is_head s_f = is_head (w_s w') -> is_flags s_f = is_flags (w_s w') ->
    (is_mode s_f = is_mode (w_s w') \/ (is_mode s_f = MEM /\ is_flags (w_s w') = 0)) -> is_last s_f = is_last (w_s w') -> is_havedict s_f = is_havedict (w_s w') ->
    (forall i, 0 <= i < arr_len (is_window s_f) -> 0 <= arr_get (is_window s_f) i < 256) -> PATIq s_f.
  Proof. intros X [s c r] s_f. apply PATIq_of_PATG. Qed.

  Lemma s_blk_facts : forall s wb junk src e copy, WFACTS s -> 0 <= copy < 2^32 ->
    (forall j, e - copy <= j < e -> 0 <= arr_get src j < 256) ->
    let s' := updw_core (iset_window (iset_window_blk s (Some wb)) (iarr_u8_of (gwb junk) 0 32768)) src e copy in
    is_wrap s' = is_wrap s /\ is_wbits s' = is_wbits s /\ is_head s' = is_head s /\ is_flags s' = is_flags s
    /\ is_mode s' = is_mode s /\ is_last s' = is_last s /\ is_havedict s' = is_havedict s
    /\ (forall i, 0 <= i < arr_len (is_window s') -> 0 <= arr_get (is_window s') i < 256)
    /\ is_window_blk s' = Some wb.
  Proof.
    intros s wb junk src e copy (Hwb & Hws & Hwn & Hwh & _) RC HS. cbv zeta.
    change (iset_window (iset_window_blk s (Some wb)) (iarr_u8_of (gwb junk) 0 32768)) with (s_fresh s wb junk).
    assert (HWF' : is_wbits (s_fresh s wb junk) = 15 /\ (is_wsize (s_fresh s wb junk) <> 0 -> is_wsize (s_fresh s wb junk) = 32768)
                  /\ 0 <= uw_wnext0 (s_fresh s wb junk) < 32768 /\ 0 <= uw_whave0 (s_fresh s wb junk) <= 32768) by exact (conj Hwb (conj Hws (conj Hwn Hwh))).
    destruct HWF' as (Hwb' & Hws' & Hwn' & Hwh').
    destruct (updw_core_facts (s_fresh s wb junk) src e copy Hwb' Hws' Hwn' Hwh' RC
                ltac:(unfold s_fresh; cbn [is_window iset_window iset_window_blk]; intros i Hi; unfold iarr_u8_of; rewrite arr_get_init; apply junk_bytes) HS)
      as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
    rewrite G1, G2, G3, G4, G5, G6, G7, G9. unfold s_fresh. cbn [is_wrap is_wbits is_head is_flags is_mode is_last is_havedict is_window_blk iset_window iset_window_blk].
    repeat (split; [reflexivity|]). split; [exact G8| reflexivity].
  Qed.

End TOP.
End WithCeiling0.
