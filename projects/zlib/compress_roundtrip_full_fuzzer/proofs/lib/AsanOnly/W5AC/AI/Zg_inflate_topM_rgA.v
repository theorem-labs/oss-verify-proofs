(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(** * W5A.A.Zg_inflate_topM_rgA — the MODEL half of the ASan region top, over W5N's types (pc-inflate           , (B):
      the region top re-pointed onto        's W5N-tier A tree r9b).

    r2 (this text). The A tier now speaks W5N's plain types: the call context ictx carries the call's window bits
    ix_wb, and the loop's invariant is LINV (PATG, or PATG0 at the header window 0, or PATGz inside a gzip header).
    So this kit is W5N/P/Zr_inflate_top_rgM's model half, at the A tier's region call zi_zcallPA (word for word
    W5N's zi_zcallP, so W5N's lemmas apply by conversion):
    - topX is W5N's topX: its window bits are wbX (the stream's wbits at 8..15, else the zlib header's own).
    - Lemmas that W5N proves without the machine are CITED (P.Zr_inflate_top_rgM.x below).
    - Lemmas that W5N proves through its machine hypotheses (the leave facts LINV_leave need ix_ok topX, which W5N
      gets from lx_env) are COPIED, with the leave facts taken as the Section hypothesis LVL. The A top meets LVL
      with        's OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_linvA.LINV_leaveA
        at its own context (ixP of it is this topX).
    r1 (the W5P form, the flush layer F and the region form) is kept at pc-inflate gd/parked/wb1--W5A__A__Zg_inflate_topM_rgA.v.f072254d. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Zg_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zg_infl_leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_leave2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zg_infl_leave2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_top_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_inflate_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_inflate_glueM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Zg_inflate_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zr_infl_rg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Zn_head0_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Zn_win.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_ret_mode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zr_inflate_top_rgM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.HarnessSmall
  ubsan_halts.Z.RefInflateSafeD ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.RefInflateEqS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflate_runA
  ubsan_halts.Z.RefUpdWin1 ubsan_halts.Z.RefInflateRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.RefInflateEqB
  ubsan_halts.ZG.InflateFrameIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefZApi
  ubsan_halts.Z.InflateCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeTY2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zg_infl_iface_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Transparent the_zapi.

(** W5N Zr_infl_rg.zi_stepP at the A tier's region call (the same bodies) *)
Lemma zi_stepPA : forall fl s_a x inp aout gw ok,
  IREL s_a x -> ATY s_a -> ZC (zi_zcallPA inp x aout) ->
  let zc := zi_zcallPA inp x aout in
  let r_a := inflate_p (wans_g gw ok) s_a zc fl in
  let zr := snd (fst r_a) in
  exists s_c', zi_inflatePA fl inp x aout ok = (mkIZ s_c' (zr_strm zr), ZIface.zlength (zc_input zc) - zr_consumed zr, aout - ZIface.zlength (zr_output zr), zr_output zr, zr_rc zr)
               /\ IREL (fst (fst r_a)) (mkIZ s_c' (zr_strm zr)) /\ ATY (fst (fst r_a))
               /\ zi_wantsPA fl inp x aout = snd (inflate_p (wans_g gw true) s_a zc fl).
Proof. exact zi_stepP. Qed.

(** W5N Z_inflate_glueM.final_leave_factsM: the leave's totals at any 64-bit stream totals, mod 2^64 *)
Lemma final_leave_factsMA : forall s c r TI0 TOT0 NO,
  REGS c r -> BK NO TOT0 (mkW s c r) -> ic_total_in c = TI0 -> ir_in r = arr_len (ic_input c) ->
  let c1 := snd (lv_pre (s_rest s r) (c_rest c r) r) in
  ic_next_in c1 = ir_next r /\ ic_avail_in c1 = ir_have r /\ ic_next_out c1 = ir_put r /\ ic_avail_out c1 = ir_left r
  /\ ic_total_in c1 = wrap64 (TI0 + ir_next r) /\ ic_total_out c1 = wrap64 (TOT0 + ir_put r)
  /\ ic_outbuf c1 = ic_outbuf c /\ ic_input c1 = ic_input c.
Proof. exact final_leave_factsM. Qed.

Section TOPM.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
  Variables (S P Q : Z) (inp old : list Z) (x : istream).
  Variables (w : option bptr) (As : Z) (lo : Z).
  Variables (s_a : inflate_state) (Awl : Z) (ain aout : Z).
  Variable fl : Z.

  Notation ti := (zs_total_in (iz_z x)).
  Notation zc := (zi_zcallPA inp x aout).
  Notation L := (Z_irep.mkIL S As Awl P Q).
  Notation rest0 := (to_bytes old).
  Notation hasw := (match w with Some _ => true | None => false end).

  (** the call's window bits: W5N's wbX *)
  Definition wbX : Z := if (8 <=? is_wbits s_a) && (is_wbits s_a <=? 15) then is_wbits s_a else hd_len0 (W0 s_a zc).
  Lemma wbX_range : 8 <= wbX <= 15.
  Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.wbX_range inp x
    s_a aout). Qed.
  Lemma wbX_win : 8 <= is_wbits s_a <= 15 -> wbX = is_wbits s_a.
  Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.wbX_win inp x s_a
    aout). Qed.

  Definition topX : ictx :=
    mkIX L fl lo (arr_of_list (zc_input zc)) rest0 hasw m sp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc wbX.
  Lemma topX_eq : topX = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.topX ra
    sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x w As lo s_a Awl aout fl.
  Proof. reflexivity. Qed.

  Hypothesis LCL : Prelim.zlength inp = ain.
  Hypothesis LUC : Prelim.zlength old = aout.
  Hypothesis RTI : 0 <= ti /\ 0 <= ain /\ ain < 2^31.
  Hypothesis RNO : 0 <= aout /\ aout < 2^31.

  Lemma top_lens : arr_len (arr_of_list (zc_input zc)) = ain /\ Z.of_nat (length rest0) = aout.
  Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.top_lens inp old
    x ain aout LCL LUC). Qed.

  Hypothesis HIREL : IREL s_a x.

  Lemma top_INV : INV s_a.
  Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.top_INV x s_a
    HIREL). Qed.

  Definition lv_S0 (w' : iw) := s_rest (w_s w') (w_r w').
  Definition lv_C0 (w' : iw) := c_rest (w_c w') (w_r w').
  Definition lv_o (w' : iw) := ir_out (w_r w') - ir_left (w_r w').
  Definition asked (stop : istop) (w' : iw) : bool :=
    match stop with SRet _ => false | SLeave => lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w') && no_window (w_s (lv_w w')) end.
  Definition fin_w (stop : istop) (w' : iw) : iw :=
    match stop with
    | SRet _ => w'
    | SLeave => if lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w')
                then mkW (updw_core (w_s (lv_w w')) (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w')) (w_c (lv_w w')) (w_r w')
                else lv_w w'
    end.
  Definition fin_rc (stop : istop) (w' : iw) : Z :=
    match stop with
    | SRet rc => rc
    | SLeave => ret_model fl (wrap32 (ir_in (w_r w') - ir_have (w_r w'))) (wrap32 (ir_out (w_r w') - ir_left (w_r w'))) (w_r w')
    end.
  Definition fin_c (stop : istop) (w' : iw) : icall := match stop with SRet _ => w_c w' | SLeave => w_c (lv_w w') end.

  Lemma top_wfacts : forall w', WINV w' -> PATG topX w' ->
    WFACTS (w_s (lv_w w')) /\ 16180 <= is_mode (w_s w') <= 16211 /\ 0 <= is_wsize (w_s w') <= 32768
    /\ 0 <= lv_o w' <= aout /\ lv_o w' <= ir_put (w_r w') /\ 0 <= ir_put (w_r w') <= aout /\ 0 <= ir_left (w_r w') <= aout /\ 0 <= ir_have (w_r w') <= ain
    /\ is_window_blk (w_s (lv_w w')) = is_window_blk (w_s w') /\ is_mode (w_s (lv_w w')) = is_mode (w_s w') /\ is_wsize (w_s (lv_w w')) = is_wsize (w_s w')
    /\ ic_next_out (w_c (lv_w w')) = ir_put (w_r w') /\ ic_outbuf (w_c (lv_w w')) = ic_outbuf (w_c w').
  Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.top_wfacts ra sp
    gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x w As lo s_a Awl ain aout fl LCL LUC). Qed.

  (** [N6] at a gzip header (PATGz) *)
  Lemma top_wfacts_z : forall w', WINV w' -> PATGz topX w' ->
    WFACTS (w_s (lv_w w')) /\ 16180 <= is_mode (w_s w') <= 16211 /\ 0 <= is_wsize (w_s w') <= 32768
    /\ 0 <= lv_o w' <= aout /\ lv_o w' <= ir_put (w_r w') /\ 0 <= ir_put (w_r w') <= aout /\ 0 <= ir_left (w_r w') <= aout /\ 0 <= ir_have (w_r w') <= ain
    /\ is_window_blk (w_s (lv_w w')) = is_window_blk (w_s w') /\ is_mode (w_s (lv_w w')) = is_mode (w_s w') /\ is_wsize (w_s (lv_w w')) = is_wsize (w_s w')
    /\ ic_next_out (w_c (lv_w w')) = ir_put (w_r w') /\ ic_outbuf (w_c (lv_w w')) = ic_outbuf (w_c w').
  Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.top_wfacts_z ra
    sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x w As lo s_a Awl ain aout fl LCL LUC). Qed.

  Lemma lv_cond_v : forall s c r, 0 <= ir_out r - ir_left r < 2^32 ->
    lv_cond fl (s_rest s r) (c_rest c r) r = lv_condv fl (is_mode s) (is_wsize s) (ir_out r - ir_left r).
  Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.lv_cond_v fl).
    Qed.

  Lemma c_rest_proj : forall c r, ic_outbuf (c_rest c r) = ic_outbuf c /\ ic_next_out (c_rest c r) = ir_put r
    /\ ic_avail_out (c_rest c r) = ir_left r /\ ic_avail_in (c_rest c r) = ir_have r.
  Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.c_rest_proj. Qed.

  Lemma lvw_fields : forall w', let s1 := w_s (lv_w w') in let s := w_s w' in
    is_wrap s1 = is_wrap s /\ is_wbits s1 = is_wbits s /\ is_head s1 = is_head s /\ is_flags s1 = is_flags s /\ is_mode s1 = is_mode s
    /\ is_last s1 = is_last s /\ is_havedict s1 = is_havedict s /\ is_window s1 = is_window s /\ is_window_blk s1 = is_window_blk s.
  Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.lvw_fields. Qed.

  Lemma lvw_wbits : forall w', is_wbits (w_s (lv_w w')) = is_wbits (w_s w').
  Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.lvw_wbits. Qed.

  (** The leave facts at topX (W5N Zg_infl_defs.LINV_leave's conclusion at X := topX), as a hypothesis: W5N proves
      them from ix_ok topX; the A top proves them by
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_linvA.LINV_leaveA at its own
        context. *)
  Hypothesis LVL : forall w', WINV w' -> LINV topX w' ->
    let s := w_s w' in let r := w_r w' in
    WRAPR (is_wrap s) /\ (is_window_blk s <> None -> is_wbits s = ix_wb topX) /\ is_head s = 0
    /\ (FLW (is_wrap s) (is_flags s) (is_check s)
        \/ ((is_flags s = -1 \/ (FLAGS <= is_mode s <= HCRC) \/ is_mode s = BAD)
            /\ (is_mode s = HEAD \/ is_mode s = BAD \/ (FLAGS <= is_mode s <= HCRC)) /\ ir_put r = 0 /\ ir_out r = ir_left r))
    /\ (~ (FLAGS <= is_mode s <= HCRC) \/ ir_put r = 0)
    /\ (is_window_blk s <> None -> ix_hasw topX = true)
    /\ ic_input (w_c w') = ix_input topX /\ arr_len (ix_input topX) < 2^31
    /\ arr_len (ic_outbuf (w_c w')) = Z.of_nat (length (ix_rest0 topX)) /\ Z.of_nat (length (ix_rest0 topX)) < 2^31
    /\ ISR s /\ OBYT topX w' /\ 0 <= is_wsize s <= 32768.

  (** [N4] W5N's top_wfacts_gen, with LVL for LINV_leave *)
  Lemma top_wfacts_gen : forall w', WINV w' -> LINV topX w' ->
    16180 <= is_mode (w_s w') <= 16211 /\ 0 <= is_wsize (w_s w') <= 32768
    /\ 0 <= lv_o w' <= aout /\ lv_o w' <= ir_put (w_r w') /\ 0 <= ir_put (w_r w') <= aout /\ 0 <= ir_left (w_r w') <= aout /\ 0 <= ir_have (w_r w') <= ain
    /\ is_window_blk (w_s (lv_w w')) = is_window_blk (w_s w') /\ is_mode (w_s (lv_w w')) = is_mode (w_s w') /\ is_wsize (w_s (lv_w w')) = is_wsize (w_s w')
    /\ ic_next_out (w_c (lv_w w')) = ir_put (w_r w') /\ ic_outbuf (w_c (lv_w w')) = ic_outbuf (w_c w').
  Proof.
    intros [s c r] HW HP. destruct top_lens as (LI & LR).
    destruct (LVL (mkW s c r) HW HP) as (Pw & _ & _ & _ & _ & _ & Pin & Pin1 & Pout & Pout1 & _ & (_ & _ & POL & _ & _) & RWS).
    destruct HW as (HCORE & HREGS & HMF & _). cbn [w_s w_c w_r topX ix_input ix_rest0] in *.
    destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & _ & _ & _).
    rewrite Pin, LI in Rnh. rewrite Pout, LR in Rpl.
    pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM in RM.
    unfold lv_w, lv_o. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst snd].
    split; [lia|]. split; [exact RWS|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); repeat split; reflexivity.
  Qed.

  (** [N4] W5N's top_model_noask (at LINV) *)
  Lemma top_model_noask : forall stop w' ans,
    inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> LINV topX w' -> asked stop w' = false ->
    inflate_p ans s_a zc fl = ((w_s (fin_w stop w'), zret_of_icall (w_c (fin_w stop w')) (fin_rc stop w')), false).
  Proof.
    intros stop w' ans EL HW' HP' HASK.
    rewrite (inflate_p_shape ans s_a zc fl (RefInflateSafeS2.INV_check _ top_INV)), EL.
    destruct stop as [|rc]; [|reflexivity]. cbn [fin_w fin_rc].
    destruct (top_wfacts_gen w' HW' HP') as (_ & _ & RO & _).
    destruct (c_rest_proj (w_c w') (w_r w')) as (Q1 & Q2 & Q3 & Q4).
    unfold leave_res. cbv zeta. unfold asked, lv_S0, lv_C0 in HASK. unfold lv_S0, lv_C0. rewrite Q1, Q2, Q3, Q4.
    unfold lv_o in *. rewrite !(wrap32_id (ir_out (w_r w') - ir_left (w_r w'))) by lia.
    unfold lv_w. cbn [w_s w_c].
    destruct (lv_cond fl (s_rest (w_s w') (w_r w')) (c_rest (w_c w') (w_r w')) (w_r w')) eqn:EC; [|reflexivity].
    cbn [andb w_s w_c] in HASK |- *. unfold uw_pure, no_window. unfold no_window, lv_w in HASK. cbn [w_s] in HASK.
    destruct (is_window_blk (fst (lv_pre (s_rest (w_s w') (w_r w')) (c_rest (w_c w') (w_r w')) (w_r w')))) as [b|]; [reflexivity| discriminate HASK].
  Qed.

  Lemma top_hasw_iff : forall w', PATG topX w' -> (w = None <-> is_window_blk (w_s w') = None).
  Proof.
    intros w' (_ & _ & _ & _ & _ & Pwin & _ & _ & _ & _ & _ & (_ & _ & _ & _ & PHW)). cbn [topX ix_hasw] in Pwin, PHW. split.
    - intros E. destruct (is_window_blk (w_s w')) eqn:EB; [|reflexivity]. exfalso. specialize (Pwin ltac:(discriminate)). rewrite E in Pwin. discriminate Pwin.
    - intros E. destruct w as [wp|] eqn:EW; [|reflexivity]. exfalso. exact (PHW eq_refl E).
  Qed.

  (** W5N's top_succ_noask: the stream after a call that leaves at PATG without asking *)
  Lemma top_succ_noask : forall stop w', WINV w' -> PATG topX w' -> asked stop w' = false ->
    PATIq (w_s (fin_w stop w')) /\ (w = None <-> is_window_blk (w_s (fin_w stop w')) = None)
    /\ is_wbits (w_s (fin_w stop w')) = wbX.
  Proof.
    intros stop w' HW' HP' HASK. pose proof (top_hasw_iff w' HP') as HIFF.
    pose proof (PATG_wb _ _ HP') as PW. cbn [topX ix_wb] in PW.
    destruct (lvw_fields w') as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9). cbv zeta in *.
    pose proof HP' as HP0. destruct HP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB & POW & POL & _)).
    assert (HIFF1 : w = None <-> is_window_blk (w_s (lv_w w')) = None) by (rewrite F9; exact HIFF).
    assert (HPQ' : forall s_f, is_wrap s_f = is_wrap (w_s w') -> is_wbits s_f = is_wbits (w_s w') -> is_head s_f = is_head (w_s w') -> is_flags s_f = is_flags (w_s w') ->
                    is_mode s_f = is_mode (w_s w') -> is_last s_f = is_last (w_s w') -> is_havedict s_f = is_havedict (w_s w') ->
                    (forall i, 0 <= i < arr_len (is_window s_f) -> 0 <= arr_get (is_window s_f) i < 256) ->
                    (GZF (is_flags (w_s w')) -> 0 <= is_check s_f < 2^32) -> PATIq s_f).
    { intros s_f E1 E2 E3 E4 E5 E6 E7 HB HCK. destruct w' as [s' c' r']. exact (PATIq_of_PATG topX s' c' r' s_f HP' wbX_range E1 E2 E3 E4 (or_introl E5) E6 E7 HB HCK). }
    assert (HCK0 : GZF (is_flags (w_s w')) -> 0 <= is_check (w_s (lv_w w')) < 2^32).
    { intros GZ. destruct (top_wfacts w' HW' HP') as (_ & _ & _ & _ & _ & RP0 & _). destruct w' as [s' c' r']. cbn [w_s w_c w_r] in *.
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.lvw_check_gz; [exact
        GZ| exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.PATG_gz_check
        topX s' c' r' HP' GZ)| exact POL| lia| exact POB]. }
    destruct stop as [|rc]; cbn [fin_w].
    2:{ split; [|split; [exact HIFF| exact PW]]. apply HPQ'; try reflexivity; [exact POW|].
        intros GZ. destruct w' as [s' c' r']. exact
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.PATG_gz_check topX s'
          c' r' HP' GZ). }
    destruct (lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w')) eqn:EC; cbn [w_s].
    2:{ split; [|split; [exact HIFF1| rewrite F2; exact PW]]. apply HPQ'; try assumption. rewrite F8. exact POW. }
    destruct (top_wfacts _ HW' HP') as ((Hwb & Hws & Hwn & Hwh & _) & _ & _ & RO & ROP & _).
    destruct (updw_core_facts (w_s (lv_w w')) (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w') Hwb Hws Hwn Hwh ltac:(lia)
                ltac:(rewrite F8; exact POW) ltac:(intros j Hj; apply POB; unfold lv_o in *; lia)) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.updw_core_cb (w_s
      (lv_w w')) (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w')) as (GC & _).
    split; [| split; [rewrite G9; exact HIFF1| rewrite G2, F2; exact PW]].
    apply HPQ'; [rewrite G1; exact F1| rewrite G2; exact F2| rewrite G3; exact F3| rewrite G4; exact F4| rewrite G5; exact F5| rewrite G6; exact F6| rewrite G7; exact F7| exact G8
                | rewrite GC; exact HCK0].
  Qed.

  (** [N4] the header window 0 (PATG0): no window and no output, so the leave does not ask *)
  Lemma top_lvcond0 : forall w', PATG0 topX w' -> lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w') = false.
  Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.top_lvcond0 ra sp
    gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x w As lo s_a Awl aout fl). Qed.
  Lemma asked0 : forall stop w', PATG0 topX w' -> asked stop w' = false.
  Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.asked0 ra sp gp
    tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x w As lo s_a Awl aout fl). Qed.
  Lemma top_w0 : forall w', PATG0 topX w' -> w = None.
  Proof. intros w' (_ & _ & _ & _ & _ & _ & HH & _). cbn [topX ix_hasw] in HH. destruct w; [discriminate HH| reflexivity]. Qed.

  (** [N4] W5N's top_succ_noask0: the stream after a call that ends at PATG0 *)
  Lemma top_succ_noask0 : forall stop w', WINV w' -> PATG0 topX w' ->
    PATIq (w_s (fin_w stop w')) /\ (w = None <-> is_window_blk (w_s (fin_w stop w')) = None).
  Proof.
    intros stop w' HW' HP0. pose proof (top_w0 w' HP0) as EWN.
    destruct (top_wfacts_gen w' HW' (or_intror (or_introl HP0))) as (_ & _ & _ & _ & _ & _ & _ & EWB & EMO & EWS & _).
    destruct (lvw_fields w') as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9). cbv zeta in *.
    pose proof HP0 as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & _ & _ & _ & _ & [PL PHD] & (_ & POW & _)).
    assert (HQ : forall s_f, is_wrap s_f = is_wrap (w_s w') -> is_wbits s_f = is_wbits (w_s w') -> is_head s_f = is_head (w_s w') ->
                   is_flags s_f = is_flags (w_s w') -> is_mode s_f = is_mode (w_s w') -> is_last s_f = is_last (w_s w') ->
                   is_havedict s_f = is_havedict (w_s w') -> is_window_blk s_f = is_window_blk (w_s w') -> is_wsize s_f = is_wsize (w_s w') ->
                   is_window s_f = is_window (w_s w') ->
                   PATIq s_f /\ (w = None <-> is_window_blk s_f = None)).
    { intros s_f E1 E2 E3 E4 E5 E6 E7 E8 E9 E10. rewrite EWN, E8, P6. split; [|split; intros _; reflexivity].
      left; unfold PATIq0. rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10.
      split; [right; exact P1|]. split. { right. split; [destruct P1 as [E|[E|E]]; lia|]. split; [exact P3|]. split; [exact P6|]. split; [exact P8|].
                                   destruct P9 as [(M & W & _)|(M & W)]; [left; split; assumption| right; split; assumption]. }
      split; [exact P2|]. split. { right. split; [exact P3|]. destruct P9 as [(M & _)|(M & _)]; [left| right]; exact M. }
      split. { destruct P9 as [(M & _)|(M & _)]; rewrite M; unfold HEAD, BAD, FLAGS, HCRC; lia. }
      split; [exact PL|]. split; [exact PHD| exact POW]. }
    destruct stop as [|rc]; cbn [fin_w].
    2:{ apply HQ; reflexivity. }
    rewrite (top_lvcond0 w' HP0). cbn [w_s].
    apply HQ; assumption.
  Qed.

  (** [N6] a gzip header (PATGz) at the leave *)
  Lemma top_hasw_iff_z : forall w', PATGz topX w' -> (w = None <-> is_window_blk (w_s w') = None).
  Proof.
    intros w' (_ & _ & _ & _ & _ & _ & _ & _ & Pwin & _ & _ & _ & _ & _ & (_ & _ & _ & _ & PHW) & _). cbn [topX ix_hasw] in Pwin, PHW. split.
    - intros E. destruct (is_window_blk (w_s w')) eqn:EB; [|reflexivity]. exfalso. specialize (Pwin ltac:(discriminate)). rewrite E in Pwin. discriminate Pwin.
    - intros E. destruct w as [wp|] eqn:EW; [|reflexivity]. exfalso. exact (PHW eq_refl E).
  Qed.

  Lemma asked_z : forall stop w', WINV w' -> PATGz topX w' -> asked stop w' = false.
  Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.asked_z ra sp gp
    tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x w As lo s_a Awl aout fl). Qed.

  (** [N6] W5N's top_succ_noaskz *)
  Lemma top_succ_noaskz : forall w', WINV w' -> PATGz topX w' ->
    PATIq (w_s (fin_w SLeave w')) /\ (w = None <-> is_window_blk (w_s (fin_w SLeave w')) = None)
    /\ is_wbits (w_s (fin_w SLeave w')) = wbX.
  Proof.
    intros w' HW' HP'. pose proof (top_hasw_iff_z w' HP') as HIFF.
    pose proof HP' as (_ & PW & _ & _ & _ & _ & _ & P8 & _ & _ & _ & _ & _ & _ & (POB & POW & _) & _). cbn [topX ix_wb] in PW.
    destruct (lvw_fields w') as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9). cbv zeta in *.
    destruct w' as [s' c' r']. cbn [w_s w_c w_r] in *.
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.lvw_cb0 s' c' r'
      P8) as (FC & FB).
    assert (HIFF1 : w = None <-> is_window_blk (w_s (lv_w (mkW s' c' r'))) = None) by (rewrite F9; exact HIFF).
    cbn [fin_w].
    lazymatch goal with |- context [if lv_cond ?a ?b ?c ?d then _ else _] => destruct (lv_cond a b c d) eqn:EC end; cbn [w_s].
    2:{ split; [|split; [exact HIFF1| rewrite F2; exact PW]].
        apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.PATIq_of_PATGz
          topX s' c' r' _ HP' wbX_range F1 F2 F3 F4 F5 FC FB F6 F7). rewrite F8. exact POW. }
    destruct (top_wfacts_z _ HW' HP') as ((Hwb & Hws & Hwn & Hwh & _) & _ & _ & RO & ROP & _).
    destruct (updw_core_facts (w_s (lv_w (mkW s' c' r'))) (ic_outbuf c') (ir_put r') (lv_o (mkW s' c' r')) Hwb Hws Hwn Hwh ltac:(lia)
                ltac:(rewrite F8; exact POW) ltac:(intros j Hj; apply POB; unfold lv_o in *; cbn [w_r] in *; lia)) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.updw_core_cb (w_s
      (lv_w (mkW s' c' r'))) (ic_outbuf c') (ir_put r') (lv_o (mkW s' c' r'))) as (GC & GB).
    split; [| split; [rewrite G9; exact HIFF1| rewrite G2, F2; exact PW]].
    apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.PATIq_of_PATGz topX s'
      c' r' _ HP' wbX_range); [rewrite G1; exact F1| rewrite G2; exact F2| rewrite G3; exact F3| rewrite G4; exact F4
       | rewrite G5; exact F5| rewrite GC; exact FC| rewrite GB; exact FB| rewrite G6; exact F6| rewrite G7; exact F7| exact G8].
  Qed.

  Lemma top_model_ask : forall w' ans,
    inf_loop ivar_ref fl (W0 s_a zc) = (SLeave, w') -> WINV w' -> PATG topX w' -> asked SLeave w' = true ->
    inflate_p ans s_a zc fl
    = (match ans with
       | None => (iset_mode (w_s (lv_w w')) MEM, zret_of_icall (w_c (lv_w w')) Z_MEM_ERROR)
       | Some (b, g) => (updw_core (iset_window (iset_window_blk (w_s (lv_w w')) (Some b)) (iarr_u8_of g 0 (iwsz (w_s (lv_w w'))))) (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w'),
                         zret_of_icall (w_c (lv_w w')) (fin_rc SLeave w'))
       end, true).
  Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.top_model_ask ra
    sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S P Q inp old x w As lo s_a Awl ain aout fl LCL LUC RNO
    HIREL). Qed.

  Lemma zi_step_eq : forall s_a0 x0 inp0 gw ok ans s' zr ask,
    IREL s_a0 x0 -> ATY s_a0 -> ZC (zi_zcallPA inp0 x0 aout) -> ans = wans_g gw ok ->
    inflate_p ans s_a0 (zi_zcallPA inp0 x0 aout) fl = (s', zr, ask) ->
    exists s_c', zi_inflatePA fl inp0 x0 aout ok
                 = (mkIZ s_c' (zr_strm zr), ZIface.zlength (zc_input (zi_zcallPA inp0 x0 aout)) - zr_consumed zr, aout - ZIface.zlength (zr_output zr), zr_output zr, zr_rc zr)
                 /\ IREL s' (mkIZ s_c' (zr_strm zr)) /\ ATY s'.
  Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.zi_step_eq aout
    fl). Qed.

  (** An ask happens only at PATG (PATG0 and PATGz never ask) *)
  Lemma top_asked_PATG : forall stop w', WINV w' -> LINV topX w' -> asked stop w' = true -> stop = SLeave /\ PATG topX w'.
  Proof.
    intros stop w' HW' [HP|[HP0|HPz]] EA.
    - destruct stop as [|rc]; [split; [reflexivity| exact HP]| discriminate EA].
    - rewrite (asked0 stop w' HP0) in EA. discriminate EA.
    - rewrite (asked_z stop w' HW' HPz) in EA. discriminate EA.
  Qed.

  (** the stream after a call that does not ask, at any of LINV's three cases (W5N top_stmtR's case split) *)
  Lemma top_succ_noaskL : forall stop w', inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> LINV topX w' -> asked stop w' = false ->
    PATIq (w_s (fin_w stop w')) /\ (w = None <-> is_window_blk (w_s (fin_w stop w')) = None)
    /\ (w <> None -> is_wbits (w_s (fin_w stop w')) = wbX).
  Proof.
    intros stop w' EL HW' [HP|[HP0|HPz]] HASK.
    - destruct (top_succ_noask stop w' HW' HP HASK) as (A1 & A2 & A3). split; [exact A1|]. split; [exact A2| intros _; exact A3].
    - destruct (top_succ_noask0 stop w' HW' HP0) as (A1 & A2). split; [exact A1|]. split; [exact A2|].
      intros NE. exfalso. exact (NE (top_w0 w' HP0)).
    - destruct stop as [|rc].
      2:{ exfalso. destruct (inf_loop_ret_mode fl (W0 s_a zc) rc w' EL) as (NH & NB).
          destruct HPz as (_ & _ & _ & [M|M] & _); [exact (NH M)| exact (NB M)]. }
      destruct (top_succ_noaskz w' HW' HPz) as (A1 & A2 & A3). split; [exact A1|]. split; [exact A2| intros _; exact A3].
  Qed.

  (** [N4] / [N6] W5N's top_W0 without the machine: LINV at the loop's entry, from the stream's PATIq (W5N's HWBR is
      PATIq0's window-bits conjunct) *)
  Hypothesis HATY : ATY s_a.
  Hypothesis HPQ : PATIq s_a.
  Hypothesis HWb : w = None <-> is_window_blk s_a = None.
  Hypothesis HZC : ZC zc.

  Lemma top_wb_win : w <> None -> 8 <= is_wbits s_a <= 15.
  Proof.
    intros NE. assert (NB : is_window_blk s_a <> None) by (intros E; apply NE; apply HWb; exact E).
    destruct HPQ as [(_ & [R|(_ & _ & NW & _)] & _)|(_ & R & _)]; [exact R| exfalso; exact (NB NW)| exact R].
  Qed.

  Lemma top_W0L : WINV (W0 s_a zc) /\ PHI (W0 s_a zc) < 64 * (ic_avail_in (w_c (W0 s_a zc)) + ic_avail_out (w_c (W0 s_a zc)) + 64)
                  /\ ATY (w_s (W0 s_a zc)) /\ LINV topX (W0 s_a zc).
  Proof.
    destruct (WINV_entry' s_a zc top_INV HZC) as [HW HPHI]. split; [exact HW|]. split; [exact HPHI|].
    split; [apply RefInflateSafeTY2.W0_aty; exact HATY|].
    destruct top_lens as (LI & LR). rewrite arr_len_of_list in LI.
    destruct HPQ as [HPQ0|HPQh].
    2:{ right; right. pose proof HPQh as (_ & RW & _).
        apply W0_PATGz; [exact HPQh| reflexivity| rewrite LI; lia| cbn [topX ix_rest0 zc_avail_out zi_zcallPA]; rewrite LR; reflexivity| cbn [topX ix_rest0]; rewrite LR; lia
                         | | cbn [topX ix_wb]; rewrite (wbX_win RW); reflexivity].
        cbn [topX ix_hasw]. split.
        + intros NE. destruct w as [wp|] eqn:EW; [reflexivity|]. exfalso. apply NE. apply HWb. reflexivity.
        + intros HH E. destruct w as [wp|] eqn:EW; [|discriminate HH]. apply (proj2 HWb) in E. discriminate E. }
    assert (HWBR : 8 <= is_wbits s_a <= 15 \/ (is_flags s_a = -1 /\ is_window_blk s_a = None /\ is_wsize s_a = 0
                      /\ ((is_mode s_a = HEAD /\ is_wbits s_a = 0) \/ (is_mode s_a = BAD /\ (is_wbits s_a = 0 \/ 16 <= is_wbits s_a <= 23))))).
    { destruct HPQ0 as (_ & [R|(_ & F1 & NW & WS0 & HM)] & _); [left; exact R| right; split; [exact F1| split; [exact NW| split; [exact WS0| exact HM]]]]. }
    destruct HWBR as [R|(F1 & NW & WS0 & HM0)].
    - left.
      apply W0_PATG; [exact HPQ0| reflexivity| rewrite LI; lia| cbn [topX ix_rest0 zc_avail_out zi_zcallPA]; rewrite LR; reflexivity| cbn [topX ix_rest0]; rewrite LR; lia
                      | | cbn [topX ix_wb]; rewrite (wbX_win R); reflexivity].
      cbn [topX ix_hasw]. split.
      + intros NE. destruct w as [wp|] eqn:EW; [reflexivity|]. exfalso. apply NE. apply HWb. reflexivity.
      + intros HH E. destruct w as [wp|] eqn:EW; [|discriminate HH]. apply (proj2 HWb) in E. discriminate E.
    - right; left. destruct HPQ0 as (Q1 & Q2 & Q3 & _ & _ & QL & QH & Q8).
      apply W0_PATG0; [destruct Q2 as [Q2|(NW0 & _)]; [exfalso; destruct HM0 as [(_ & Wz)|(_ & [Wz|Wz])]; lia| destruct Q1 as [E|E]; [exfalso; exact (NW0 E)| exact E]]| exact Q3| exact F1| exact NW| exact WS0| | exact QL| exact QH| exact Q8| reflexivity| rewrite LI; lia
                      | cbn [topX ix_rest0 zc_avail_out zi_zcallPA]; rewrite LR; reflexivity| cbn [topX ix_rest0]; rewrite LR; lia| ].
      + destruct HM0 as [(M & W0z)|(M & W)]; [left| right].
        * split; [exact M|]. split; [exact W0z|].
          unfold HDR0. destruct (NEEDBITS 16 (W0 s_a zc)); try exact I.
          cbn [topX ix_wb]. unfold wbX. rewrite W0z. reflexivity.
        * split; [exact M| exact W].
      + cbn [topX ix_hasw]. destruct w as [wp|] eqn:EW; [|reflexivity]. exfalso. apply (proj2 HWb) in NW. discriminate NW.
  Qed.
End TOPM.

(* section-free: W5N's PATIq_of_PATG_w (at the call's window bits, and the gzip check) *)
Lemma PATIq_of_PATG_w : forall X w' s_f, PATG X w' ->
  8 <= ix_wb X <= 15 ->
  is_wrap s_f = is_wrap (w_s w') -> is_wbits s_f = is_wbits (w_s w') -> is_head s_f = is_head (w_s w') -> is_flags s_f = is_flags (w_s w') ->
  (is_mode s_f = is_mode (w_s w') \/ (is_mode s_f = MEM /\ is_flags (w_s w') = 0)) -> is_last s_f = is_last (w_s w') -> is_havedict s_f = is_havedict (w_s w') ->
  (forall i, 0 <= i < arr_len (is_window s_f) -> 0 <= arr_get (is_window s_f) i < 256) ->
  (GZF (is_flags (w_s w')) -> 0 <= is_check s_f < 2^32) -> PATIq s_f.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zr_inflate_top_rgM.PATIq_of_PATG_w.
  Qed.
