(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , the iinit re-point,           s3): twin of unit-d's                      md5                                 ; 3-way merged with                     (N4 + W6); module paths of W5N's files and twins moved W5R / W6 -> W5N (                     ). Edits marked [RG]. *)
(* [RG] merged by git merge-file         (                       ): base = unit-d's r6 W5R/P/Zg_infl_pro.v, ours = W5N/P/Zg_infl_pro.v (N4 + W6), theirs = this file; 3 conflicts resolved by hand: the premises are theirs (next_in = NULL), the intros carry N4's HWB. Our Zg_infl_pro's header: *)
(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                     md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* [W6 into W5N]                     g-residue's w6-r1 change for this file merged by                     and                 (flush 0..6). *)
(* unit-d            (M0 inflate, the next_in = NULL case,          ): inflate's prologue at next_in = NULL with no input, flush 0..6, from W6/P/Zg_infl_pro.v md5                                  by                       with                    The machine's beqz on next_in (       ) is taken to        , which reads avail_in and, at 0, jumps back to        : the walk rejoins the non-NULL one there. Needs ix_ok's weakened xo_ni (W5R/P/Z_infl_defs.v). NEW file. *)
(* W6 (g-residue           ,            inflate at Z_BLOCK / Z_TREES): copy of rtw                     md5                                 ; module paths of the W6 cone moved W5R -> W6 (0 refs). *)
(* W6 edit (g-residue           ): inflate_prologueG at flush 0..6. *)
(* W5R (unit-d           , W5 §1): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; in W5R, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (                    ). *)
(* w5-carry r2 (unit-d): P/Zg_infl_pro.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma inflate_prologueG0 : forall (X : ictx) (s : inflate_state) (zc : ZCall)
         (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ix_m0 X = m -> ix_ok X ->
  izs m (ix_L X) (icall_of_zcall zc) -> IST m (ix_L X) s -> iin m X -> iout m (ix_L X) (ix_rest0 X) (icall_of_zcall zc) 0 ->
  stk psegs m (ix_lo X) (bv_unsigned (ix_sp X)) -> mem_inv psegs m ->
  (is_window_blk s <> None -> ix_hasw X = true) ->
  (is_window_blk s <> None -> is_wbits s = ix_wb X) ->   (* [N4] the call's window bits, when the stream has a window *)
  HEAD <= is_mode s <= SYNC -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2^64 ->
  0 <= zlength (zc_input zc) < 2^31 -> 0 <= zc_avail_out zc < 2^31 -> 0 <= ix_flush X <= 6 ->
  il_NI (ix_L X) = 0 -> zlength (zc_input zc) = 0 -> 0 < il_NO (ix_L X) < 2^63 ->
  evt psegs (fun ms' => exists x8, ILOOP X (W0 s zc) PC_DISPATCH x8 (wz (is_mode (w_s (W0 s zc)))) ms')
      (MS (mkR (ix_ra X) (ix_sp X) (ix_gp X) (ix_tp X) t0 t1 t2 (ix_s0 X) (ix_s1 X) (wz (il_S (ix_L X))) (wz (ix_flush X)) a2 a3 a4 a5 a6 a7
               (ix_s2 X) (ix_s3 X) (ix_s4 X) (ix_s5 X) (ix_s6 X) (ix_s7 X) (ix_s8 X) (ix_s9 X) (ix_s10 X) (ix_s11 X) t3 t4 t5 t6)
          (ix_F X) (wz Z_INFLATE) (ix_fc X) None m (seg_rom psegs)).
Proof.
  intros X s zc t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m EM0 XO ZS ST IN OUT STK MI HWIN HWB RM RB RH RAI RAO RF RNI RN0 RNO.   (* [RG] N4's HWB *)
  unfold Z_INFLATE, HEAD, SYNC in *. ix_open XO.
  pose proof (munch_refl (ix_W X) m) as MU. unfold ix_W in MU. pose proof (wmono_refl psegs m) as WM.
  unfold iin in IN. unfold iout in OUT.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) (icall_of_zcall zc) 0 ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_izs ZS. cbn [icall_of_zcall ic_next_in ic_avail_in ic_total_in ic_next_out ic_avail_out ic_total_out ic_msg ic_adler] in ZS.
  open_IST ST. open_isA GA.
  pose proof (munch_refl [(ix_lo X, bv_unsigned (ix_sp X)); (il_As (ix_L X), il_As (ix_L X) + 152)] m) as MUf. pose proof (wmono_refl psegs m) as WMf.
  carve_frame 224%nat STK.
  do 16 zs. br_true. do 2 zs. br_true. do 2 zs. br_true. do 2 zs. br_true. do 2 zs. br_true.
  do 6 zs. rewrite (swrap32_sub _ 16180) by (try reflexivity; lia).
  br_true. do 2 zs. br_true. do 2 zs. br_true. do 2 zs. br_true. do 6 zs.
  br_cases KT.
  -
    do 32 zs.
    itr_groups MUf WMf.
    apply evt_done. eexists.
    assert (ES : s_entry s = s) by (unfold s_entry; replace (is_mode s =? TYPE) with false by (symmetry; apply Z.eqb_neq; unfold TYPE; lia); reflexivity).
    unfold W0. rewrite ES. cbn [w_s].
    eapply ILOOP_intro; ired; [ireg .. |].
    apply IMEM_intro; ired.
    + eexists. unfold iframe_cells. ired. exact FR.
    + exact STK.
    + eexists _, _, _, _, _. unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE. cbn [app icall_of_zcall]. ired. exact ZS.
    + constructor; [unfold isA, isA_cells; exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
    + exact IN.
    + unfold iout. exact OUT.
    + eassumption.
    + rewrite EM0. exact MU.
    + rewrite EM0. exact WM.
  -
    do 3 zs. do 32 zs.
    itr_groups MUf WMf.
    apply evt_done. eexists.
    assert (ES : s_entry s = iset_mode s TYPEDO) by (unfold s_entry; replace (is_mode s =? TYPE) with true by (symmetry; apply Z.eqb_eq; unfold TYPE; lia); reflexivity).
    unfold W0. rewrite ES. cbn [w_s].
    eapply ILOOP_intro; ired; [ireg .. |].
    apply IMEM_intro; ired.
    + eexists. unfold iframe_cells. ired. exact FR.
    + exact STK.
    + eexists _, _, _, _, _. unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE. cbn [app icall_of_zcall]. ired. exact ZS.
    + constructor; ired; [unfold isA, isA_cells; ired; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
    + exact IN.
    + unfold iout. exact OUT.
    + eassumption.
    + rewrite EM0. exact MU.
    + rewrite EM0. exact WM.
Qed.
