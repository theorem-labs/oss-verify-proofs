(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/P/Z_inflate_top.v reused from c14 W5A/P/Z_inflate_top.v (no ASan image named), md5                                  *)
(* [N4a]                     c14 W5A/P/Z_inflate_top.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (12) *)
(* w5a-carry (            ): P/Z_inflate_top.v, source md5                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.SliaPin.S_W5N_P_Z_infl_defs.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.MallocP.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.F_fwrite.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_pro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.P.Z_infl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_leave2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_top_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_inflate_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_inflate_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.HarnessSmall
  ubsan_halts.Z.RefInflateSafeD ubsan_halts.Z.RefInflateSafeTY. From
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.RefInflateEqS.   (* [N6a] ZG
    *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflate_runA
  ubsan_halts.Z.RefUpdWin1 ubsan_halts.Z.RefInflateRel. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib
    Require Import ubsan_halts.ZG.RefInflateEqB
  ubsan_halts.ZG.InflateFrameIn. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
    ubsan_halts.Z.ZApiInst. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
    ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.SliaPin.S_W5N_P_Z_infl_defs.slia_W5N_P_Z_infl_defs.
  (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
Local Notation psegs := RtImage.rt_psegs.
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
  Variables (s_a : inflate_state) (Awl : Z).

  Notation ti := (zs_total_in (iz_z x)).
  Notation to := (zs_total_out (iz_z x)).
  Notation zc := (zi_zcall comprc x 1 1).
  Notation OW := (iblk_list w Awl 32768 sp_ As).   (* [N4a] the old top's window 15 *)
  Notation L := (Z_irep.mkIL S As Awl (C + ti) (U + to)).
  Notation rest0 := (firstn 1 (skipn (Z.to_nat to) (to_bytes uc))).
  Notation hasw := (match w with Some _ => true | None => false end).
  Definition topX : ictx :=
    mkIX L 0 lo (arr_of_list (zc_input zc)) rest0 hasw m sp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 15.   (* [N4a] window bits 15 *)

  Hypothesis ENV : lx_env m st OW LB sp tp B lo errv canary.
  Hypothesis INC : exists b, In b LB /\ blk_addr b = C /\ blk_size b = cl.
  Hypothesis INU : exists b, In b LB /\ blk_addr b = U /\ blk_size b = size.
  Hypothesis LCL : Prelim.zlength comprc = cl.
  Hypothesis LUC : Prelim.zlength uc = size.
  Hypothesis RTI : 0 <= ti < cl.
  Hypothesis RTO : 0 <= to < size.
  Hypothesis SEPCU : U + size <= C \/ C + cl <= U.
  Hypothesis SIF : strm_in_frame sp S B.
  Hypothesis LOSP : lo <= bv_unsigned sp - Z_INFLATE_STACK.
  Hypothesis HWA : w <> None -> Awl = Aw.

  Lemma top_lens : arr_len (arr_of_list (zc_input zc)) = 1 /\ length rest0 = 1%nat.
  Proof.
    split.
    - rewrite arr_len_of_list. unfold zi_zcall. cbn [zc_input]. unfold zfirstn, zskipn, ZIface.zlength. unfold Prelim.zlength in LCL.
      rewrite length_firstn, length_skipn. lia.
    - unfold Prelim.zlength in LUC. unfold to_bytes. rewrite length_firstn, length_skipn, length_map. lia.
  Qed.

  Hypothesis ARMS : arms_ok 0.
  Hypothesis HWb : w = None <-> is_window_blk s_a = None.
  Hypothesis HZQ : izq m L (iz_z x).
  Hypothesis HIST : IST m L s_a.
  Hypothesis HIREL : IREL s_a x.
  Hypothesis HATY : ATY s_a.
  Hypothesis HPQ : PATIq s_a.
  Hypothesis PUB : rw_cells psegs m S (zs_pub (C + ti) 1 ti (U + to) 1 to p1 p2).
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

  (* [N4a] the old top's window is 15: PATI's wbits link at ix_wb topX = 15, kept by the leave's pre *)
  Lemma top_wb15 : forall w', PATI topX w' -> is_wbits (w_s (lv_w w')) = 15.
  Proof.
    intros [s c r] HP.
    destruct HP as (Pw & Pwb & _). cbn [w_s w_c w_r topX ix_wb] in *.
    unfold lv_w. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst snd].
    destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); exact Pwb.
  Qed.

  Lemma top_wfacts : forall w', WINV w' -> PATI topX w' ->
    WFACTS (w_s (lv_w w')) /\ 16180 <= is_mode (w_s w') <= 16211 /\ 0 <= is_wsize (w_s w') <= 32768
    /\ 0 <= lv_o w' <= 1 /\ lv_o w' <= ir_put (w_r w') /\ 0 <= ir_put (w_r w') <= 1 /\ 0 <= ir_left (w_r w') <= 1 /\ 0 <= ir_have (w_r w') <= 1
    /\ is_window_blk (w_s (lv_w w')) = is_window_blk (w_s w') /\ is_mode (w_s (lv_w w')) = is_mode (w_s w') /\ is_wsize (w_s (lv_w w')) = is_wsize (w_s w')
    /\ ic_next_out (w_c (lv_w w')) = ir_put (w_r w') /\ ic_outbuf (w_c (lv_w w')) = ic_outbuf (w_c w').
  Proof.
    intros [s c r] HW HP. destruct top_lens as (LI & LR).
    destruct HW as (HCORE & HREGS & HMF & _). cbn [w_s w_c w_r] in *.
    destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & _ & _ & _).
    destruct HP as (Pw & Pwb & _ & _ & _ & _ & Pin & Pin1 & Pout & Pout1 & _ & (_ & _ & POL & _ & _)). cbn [w_s w_c w_r topX ix_input ix_rest0 ix_wb] in *.   (* [N4a] Pwb : wbits = 15 *)
    rewrite Pin, LI in Rnh. rewrite Pout, LR in Rpl. change (Z.of_nat 1) with 1 in Rpl.
    pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM in RM.
    destruct HCORE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & _).
    unfold lv_w, lv_o. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst snd].
    assert (WF0 : WFACTS s).
    { unfold WFACTS, uw_wnext0, uw_whave0, iwsz. rewrite Pwb. change (2 ^ 15) with 32768.   (* [N4a] the old top's window 15 *)
      split; [lia|]. split; [intros NE; rewrite (C3 NE), Pwb; reflexivity|].
      destruct (Z.eqb_spec (is_wsize s) 0) as [E|NE]; [split; [lia|]; split; [lia|]| pose proof (C3 NE) as E3; rewrite Pwb in E3; change (shl32 1 15) with 32768 in E3; pose proof (C7 NE); split; [lia|]; split; [lia|]];
        intros NB; destruct (C2 NB) as [E2 _]; rewrite E2, Pwb; reflexivity. }
    split. { destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); exact WF0. }
    split; [lia|]. split. { destruct WF0 as (_ & W2 & _). destruct (Z.eq_dec (is_wsize s) 0); [lia| rewrite (W2 n); unfold iwsz; rewrite Pwb; change (2 ^ 15) with 32768; lia]. }   (* [N4a] *)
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
    inf_loop ivar_ref 0 (W0 s_a zc) = (stop, w') -> WINV w' -> PATI topX w' -> asked stop w' = false ->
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
    inf_loop ivar_ref 0 (W0 s_a zc) = (SLeave, w') -> WINV w' -> PATI topX w' -> asked SLeave w' = true ->
    inflate_p ans s_a zc 0
    = (match ans with
       | None => (iset_mode (w_s (lv_w w')) MEM, zret_of_icall (w_c (lv_w w')) Z_MEM_ERROR)
       | Some (b, g) => (updw_core (iset_window (iset_window_blk (w_s (lv_w w')) (Some b)) (iarr_u8_of g 0 32768)) (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w'),
                         zret_of_icall (w_c (lv_w w')) (fin_rc SLeave w'))
       end, true).
  Proof.
    intros w' ans EL HW' HP' HASK.
    rewrite (inflate_p_shape ans s_a zc 0 (RefInflateSafeS2.INV_check _ top_INV)), EL.
    destruct (top_wfacts w' HW' HP') as (_ & _ & _ & RO & _). pose proof (top_wb15 w' HP') as Hwb.   (* [N4a] *)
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
    mkIX L 0 lo (arr_of_list (zc_input zc)) rest0 hasw mb sp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 15.   (* [N4a] *)

  Definition topX2 (A : Z) (mb : mem) : ictx :=
    mkIX (il_setw L A) 0 lo (arr_of_list (zc_input zc)) rest0 true mb sp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 15.   (* [N4a] *)

  Notation s_blk w' junk := (updw_core (iset_window (iset_window_blk (w_s (lv_w w')) (@Some ZProg.blk 6%N)) (iarr_u8_of (gwb junk) 0 (iwsz (w_s (lv_w w'))))) (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w')) (only parsing).   (* [N4a] *)

  Lemma zi_step_eq : forall s_a0 x0 comprc0 gw ok ans s' zr ask,
    IREL s_a0 x0 -> ATY s_a0 -> ZC (zi_zcall comprc0 x0 1 1) -> ans = wans_g gw ok ->
    inflate_p ans s_a0 (zi_zcall comprc0 x0 1 1) 0 = (s', zr, ask) ->
    exists s_c', zi_inflate comprc0 x0 1 1 ok
                 = (mkIZ s_c' (zr_strm zr), ZIface.zlength (zc_input (zi_zcall comprc0 x0 1 1)) - zr_consumed zr, 1 - ZIface.zlength (zr_output zr), zr_output zr, zr_rc zr)
                 /\ IREL s' (mkIZ s_c' (zr_strm zr)) /\ ATY s'.
  Proof.
    intros s_a0 x0 comprc0 gw ok ans s' zr ask HI HA HZ -> E.
    destruct (zi_step s_a0 x0 comprc0 gw ok HI HA HZ) as (s_c' & EZI & HIREL' & HATY' & _). cbv zeta in EZI, HIREL', HATY'.
    change Z_NO_FLUSH with 0 in EZI, HIREL', HATY'. rewrite E in EZI, HIREL', HATY'. cbn [fst snd] in EZI, HIREL', HATY'.
    exists s_c'. split; [exact EZI|]. split; [exact HIREL'| exact HATY'].
  Qed.

  Lemma s_blk_facts : forall s wb junk src e copy, WFACTS s -> 0 <= copy <= 1 ->
    (forall j, e - copy <= j < e -> 0 <= arr_get src j < 256) ->
    let s' := updw_core (iset_window (iset_window_blk s (Some wb)) (iarr_u8_of (gwb junk) 0 (iwsz s))) src e copy in   (* [N4a] *)
    is_wrap s' = is_wrap s /\ is_wbits s' = is_wbits s /\ is_head s' = is_head s /\ is_flags s' = is_flags s
    /\ is_mode s' = is_mode s /\ is_last s' = is_last s /\ is_havedict s' = is_havedict s
    /\ (forall i, 0 <= i < arr_len (is_window s') -> 0 <= arr_get (is_window s') i < 256)
    /\ is_window_blk s' = Some wb.
  Proof.
    intros s wb junk src e copy (Hwb & Hws & Hwn & Hwh & _) RC HS. cbv zeta.
    change (iset_window (iset_window_blk s (Some wb)) (iarr_u8_of (gwb junk) 0 (iwsz s))) with (s_fresh s wb junk).   (* [N4a] *)
    rewrite (updw_small (s_fresh s wb junk) src e copy Hwb RC Hws Hwn Hwh). unfold uw_set, s_fresh.
    cbn [is_wrap is_wbits is_head is_flags is_mode is_last is_havedict is_window is_window_blk iset_whave iset_wnext iset_wsize iset_window iset_window_blk].
    repeat (split; [reflexivity|]). split; [|reflexivity].
    apply window_blit_bytes; [|intros j Hj; apply HS; lia]. intros i Hi. unfold iarr_u8_of. rewrite arr_get_init. apply junk_bytes.
  Qed.

End TOP.
End WithCeiling0.
