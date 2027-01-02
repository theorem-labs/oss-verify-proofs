(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_inflate_ok.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr Ceiling.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio Prog ZTarget Target ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd Layout Drv_kit F_fwrite Z_kit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_irep Z_ikit Z_infl_defs Z_infl_defs2 Zg_infl_defs Z_infl_pro Zg_infl_pro Z_infl_loop Zg_infl_loop Zg_infl_arms Z_updwin_pure Z_updwin Zg_updwin_pure Zg_updwin_iface Z_infl_leave Zg_infl_leave
  Z_infl_top_pure Z_inflate_glue Zg_inflate_glue Z_inflate_mem Zg_inflate_mem Zg_infl_iface Zg_zlib_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_infl_leave2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Zg_inflate_top.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate HarnessSmall RefZApi RefInflateSafeD RefInflateSafeTY RefInflateSafeTY2 RefInflateEqS
  RefInflate_runA RefUpdWin1 RefInflateRel RefInflateEqB InflateCall InflateFrameIn ZApiInst ZTaintI ZInflF ZInflRq.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma zi_stepGF : forall s_a x comprc ain aout gw ok fl,
  IREL s_a x -> ATY s_a -> ZC (zi_zcall comprc x ain aout) ->
  let zc := zi_zcall comprc x ain aout in
  let r_a := inflate_p (wans_g gw ok) s_a zc fl in
  let zr := snd (fst r_a) in
  exists s_c', zi_inflateF comprc x ain aout ok fl = (mkIZ s_c' (zr_strm zr), zlength (zc_input zc) - zr_consumed zr, aout - zlength (zr_output zr), zr_output zr, zr_rc zr)
               /\ IREL (fst (fst r_a)) (mkIZ s_c' (zr_strm zr)) /\ ATY (fst (fst r_a))
               /\ zi_wantsF comprc x ain aout fl = snd (inflate_p (wans_g gw true) s_a zc fl)
               /\ rq s_c' = rq (iz_s x).
Proof.
  intros s_a x comprc ain aout gw ok fl HI HA HZ. cbv zeta.
  pose proof (IREL_step s_a x (zi_zcall comprc x ain aout) gw ok fl HI HZ) as (E1 & _ & E3). cbv zeta in E1, E3.
  pose proof (IREL_step s_a x (zi_zcall comprc x ain aout) gw true fl HI HZ) as (_ & E2' & _). cbv zeta in E2'.
  pose proof (inflate_p_rq (wans ok) (iz_s x) (zi_zcall comprc x ain aout) fl) as RQ.
  unfold zi_inflateF, zi_wantsF.
  destruct (inflate_p (wans ok) (iz_s x) (zi_zcall comprc x ain aout) fl) as [[s_c' zr_c] ask_c] eqn:EC. cbn [fst snd] in E1, E3, RQ.
  exists s_c'. rewrite <- E1. split; [reflexivity|]. split; [rewrite E1; exact E3|]. split; [|split; [symmetry; exact E2'| exact RQ]].
  destruct HI as (_ & _ & INVa & _).
  pose proof (inflate_p_pure (wans_g gw ok) s_a (zi_zcall comprc x ain aout) fl (RefInflateSafeS2.INV_check _ INVa)) as PP.
  destruct (fst (inflate_p (wans_g gw ok) s_a (zi_zcall comprc x ain aout) fl)) as [sa' zra] eqn:EA. cbn [fst].
  exact (inflate_aty s_a _ _ _ sa' zra INVa HA PP).
Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Section TOPFL.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
  Variables (S C U cl size : Z) (comprc uc : list Z) (x : istream).
  Variables (w : option bptr) (As : Z) (lo : Z).
  Variables (s_a : inflate_state) (Awl : Z) (ain no aout : Z).
  Variable fl : Z.

  Notation ti := (zs_total_in (iz_z x)).
  Notation to := (zs_total_out (iz_z x)).
  Notation zc := (zi_zcall comprc x ain aout).
  Notation L := (Z_irep.mkIL S As Awl (C + ti) (U + no)).
  Notation rest0 := (firstn (Z.to_nat aout) (skipn (Z.to_nat no) (to_bytes uc))).
  Notation hasw := (match w with Some _ => true | None => false end).
  Definition topX : ictx :=
    mkIX L fl lo (arr_of_list (zc_input zc)) rest0 hasw m sp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc.

  Hypothesis LCL : Prelim.zlength comprc = cl.
  Hypothesis LUC : Prelim.zlength uc = size.
  Hypothesis RTI : 0 <= ti /\ 0 <= ain /\ ti + ain <= cl /\ ain < 2^31.
  Hypothesis RNO : 0 <= no /\ 0 <= aout /\ no + aout <= size /\ aout < 2^31.

  Lemma top_lens : arr_len (arr_of_list (zc_input zc)) = ain /\ Z.of_nat (length rest0) = aout.
  Proof. exact (Zg_inflate_top.top_lens cl size comprc uc x ain no aout LCL LUC RTI RNO). Qed.

  Definition asked (stop : istop) (w' : iw) : bool :=
    match stop with SRet _ => false | SLeave => lv_cond fl (Zg_inflate_top.lv_S0 w') (Zg_inflate_top.lv_C0 w') (w_r w') && no_window (w_s (lv_w w')) end.
  Definition fin_w (stop : istop) (w' : iw) : iw :=
    match stop with
    | SRet _ => w'
    | SLeave => if lv_cond fl (Zg_inflate_top.lv_S0 w') (Zg_inflate_top.lv_C0 w') (w_r w')
                then mkW (updw_core (w_s (lv_w w')) (ic_outbuf (w_c w')) (ir_put (w_r w')) (Zg_inflate_top.lv_o w')) (w_c (lv_w w')) (w_r w')
                else lv_w w'
    end.
  Definition fin_rc (stop : istop) (w' : iw) : Z :=
    match stop with
    | SRet rc => rc
    | SLeave => ret_model fl (wrap32 (ir_in (w_r w') - ir_have (w_r w'))) (wrap32 (ir_out (w_r w') - ir_left (w_r w'))) (w_r w')
    end.

  Lemma top_wfacts : forall w', WINV w' -> PATG topX w' ->
    WFACTS (w_s (lv_w w')) /\ 16180 <= is_mode (w_s w') <= 16211 /\ 0 <= is_wsize (w_s w') <= 32768
    /\ 0 <= Zg_inflate_top.lv_o w' <= aout /\ Zg_inflate_top.lv_o w' <= ir_put (w_r w') /\ 0 <= ir_put (w_r w') <= aout /\ 0 <= ir_left (w_r w') <= aout /\ 0 <= ir_have (w_r w') <= ain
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
    unfold lv_w, Zg_inflate_top.lv_o. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst snd].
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
    lv_cond fl (s_rest s r) (c_rest c r) r = lv_condv fl (is_mode s) (is_wsize s) (ir_out r - ir_left r).
  Proof.
    intros s c r H. unfold lv_cond, lv_condv, s_rest, c_rest.
    cbn [is_wsize is_mode iset_bits iset_hold ic_avail_out icset_avail_in icset_next_in icset_avail_out icset_next_out].
    rewrite wrap32_id by lia. reflexivity.
  Qed.

  Hypothesis HIREL : IREL s_a x.

  Lemma top_INV : INV s_a.
  Proof. destruct HIREL as (_ & _ & H & _). exact H. Qed.

  Lemma top_model_noask : forall stop w' ans,
    inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> PATG topX w' -> asked stop w' = false ->
    inflate_p ans s_a zc fl = ((w_s (fin_w stop w'), zret_of_icall (w_c (fin_w stop w')) (fin_rc stop w')), false).
  Proof.
    intros stop w' ans EL HW' HP' HASK.
    rewrite (inflate_p_shape ans s_a zc fl (RefInflateSafeS2.INV_check _ top_INV)), EL.
    destruct stop as [|rc]; [|reflexivity]. cbn [fin_w fin_rc].
    destruct (top_wfacts w' HW' HP') as (_ & _ & _ & RO & _ & _ & _ & _ & _ & _ & _ & _ & _).
    destruct (Zg_inflate_top.c_rest_proj (w_c w') (w_r w')) as (Q1 & Q2 & Q3 & Q4).
    unfold leave_res. cbv zeta. unfold asked, Zg_inflate_top.lv_S0, Zg_inflate_top.lv_C0 in HASK. unfold Zg_inflate_top.lv_S0, Zg_inflate_top.lv_C0. rewrite Q1, Q2, Q3, Q4.
    unfold Zg_inflate_top.lv_o in *. rewrite !(wrap32_id (ir_out (w_r w') - ir_left (w_r w'))) by lia.
    unfold lv_w. cbn [w_s w_c].
    destruct (lv_cond fl (s_rest (w_s w') (w_r w')) (c_rest (w_c w') (w_r w')) (w_r w')) eqn:EC; [|reflexivity].
    cbn [andb w_s w_c] in HASK |- *. unfold uw_pure, no_window. unfold no_window, lv_w in HASK. cbn [w_s] in HASK.
    destruct (is_window_blk (fst (lv_pre (s_rest (w_s w') (w_r w')) (c_rest (w_c w') (w_r w')) (w_r w')))) as [b|]; [reflexivity| discriminate HASK].
  Qed.

  Lemma top_model_ask : forall w' ans,
    inf_loop ivar_ref fl (W0 s_a zc) = (SLeave, w') -> WINV w' -> PATG topX w' -> asked SLeave w' = true ->
    inflate_p ans s_a zc fl
    = (match ans with
       | None => (iset_mode (w_s (lv_w w')) MEM, zret_of_icall (w_c (lv_w w')) Z_MEM_ERROR)
       | Some (b, g) => (updw_core (iset_window (iset_window_blk (w_s (lv_w w')) (Some b)) (iarr_u8_of g 0 32768)) (ic_outbuf (w_c w')) (ir_put (w_r w')) (Zg_inflate_top.lv_o w'),
                         zret_of_icall (w_c (lv_w w')) (fin_rc SLeave w'))
       end, true).
  Proof.
    intros w' ans EL HW' HP' HASK.
    rewrite (inflate_p_shape ans s_a zc fl (RefInflateSafeS2.INV_check _ top_INV)), EL.
    destruct (top_wfacts w' HW' HP') as ((Hwb & _) & _ & _ & RO & _).
    destruct (Zg_inflate_top.c_rest_proj (w_c w') (w_r w')) as (Q1 & Q2 & Q3 & Q4).
    unfold leave_res. cbv zeta. unfold asked, Zg_inflate_top.lv_S0, Zg_inflate_top.lv_C0 in HASK. rewrite Q1, Q2, Q3, Q4. cbn [fin_rc].
    unfold Zg_inflate_top.lv_o in *. rewrite !(wrap32_id (ir_out (w_r w') - ir_left (w_r w'))) by lia.
    apply andb_prop in HASK. destruct HASK as [EC ENW]. rewrite EC.
    unfold lv_w in *. cbn [w_s w_c] in *. unfold uw_pure, lv_mem. rewrite ENW. unfold no_window in ENW.
    destruct (is_window_blk (fst (lv_pre (s_rest (w_s w') (w_r w')) (c_rest (w_c w') (w_r w')) (w_r w')))) as [b|]; [discriminate ENW|].
    rewrite Hwb. change (shl32 1 15) with 32768.
    destruct ans as [[b g]|]; reflexivity.
  Qed.

  Lemma zi_step_eqF : forall s_a0 x0 comprc0 gw ok ans s' zr ask,
    IREL s_a0 x0 -> ATY s_a0 -> ZC (zi_zcall comprc0 x0 ain aout) -> ans = wans_g gw ok ->
    inflate_p ans s_a0 (zi_zcall comprc0 x0 ain aout) fl = (s', zr, ask) ->
    exists s_c', zi_inflateF comprc0 x0 ain aout ok fl
                 = (mkIZ s_c' (zr_strm zr), ZIface.zlength (zc_input (zi_zcall comprc0 x0 ain aout)) - zr_consumed zr, aout - ZIface.zlength (zr_output zr), zr_output zr, zr_rc zr)
                 /\ IREL s' (mkIZ s_c' (zr_strm zr)) /\ ATY s' /\ rq s_c' = rq (iz_s x0).
  Proof.
    intros s_a0 x0 comprc0 gw ok ans s' zr ask HI HA HZ -> E.
    destruct (zi_stepGF s_a0 x0 comprc0 ain aout gw ok fl HI HA HZ) as (s_c' & EZI & HIREL' & HATY' & _ & RQ). cbv zeta in EZI, HIREL', HATY'.
    rewrite E in EZI, HIREL', HATY'. cbn [fst snd] in EZI, HIREL', HATY'.
    exists s_c'. split; [exact EZI|]. split; [exact HIREL'|]. split; [exact HATY'| exact RQ].
  Qed.
End TOPFL.
End WithCeiling0.
