(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [14] (pc-inflate           , zlib 1.4 on rt14): ILVMz restated in the 1.4 register allocation that route Z's W5W
   Z_infl_leave2 ILVT gives at the leave call (callee-saved s4..s11 = out-left, x20, x21, have, x23, x22, x25, ret; the
   updatewindow frame saves s5 s4 s3 s2 s1 s0 ra = x20, out-left, x18c, strm, next_out, state, PC_LV_BACK). The pcs and
   frame sizes named below in the 1.3.1 comments now come from the 1.4 W5W Z_updwin / Z_infl_leave2 by name. *)
(* W5W (pc-inflate           , the UBSan bridge,                s1): the U twin of                   md5                                  by hand,
   on the UBSan round-trip image (RtImageU). U updatewindow (       , frame -64 with an 8-byte pad under the seven
   saves) adds three traps before the ZALLOC: strm & 7, state == NULL, state & 7, and the UBSan shift check wbits >= 32
   (lw, then bgeu to the unimp at        ). The inflate frame is -256 (plain -224), so the leave call's updatewindow
   frame sits at ix_sp - 320. No DEV shim (Z_infl_defs2) is read. Edits marked [U]. *)
(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                   md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* unit-d           , W5 §1: inflate's window allocation on a harness stream. updatewindow's ZALLOC(strm, 1 << 15, 1)
   reaches rt_zalloc (the stream's zalloc word); these are W5's walks up to that call (Z_updwin.updwin_to_malloc and
   Z_infl_leave2.leave_call_to_malloc) cut at rt_zalloc's entry instead of walking zcalloc's body into malloc. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_leave2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5W.U.Zg_updwin.   (* [N4] sllw_1_wb,
  qualified *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.UU_rt_cur.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.RefInflateSafeD
  ubsan_halts.Z.RefUpdWin1 ubsan_halts.Z.RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation psegs := RtImageU.rtu_psegs.   (* [U] *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [U] the alignment traps: andi x, 7 then bne to the unimp *)
Local Ltac trap_false K :=
  if_cases K; zify_cond K;
  try (rewrite ?unsigned_lit in K by lia; rewrite ?UU_rt_cur.land7_mod8 in K by lia; exfalso; lia).

(** at rt_zalloc's entry: opaque, 1 << wbits items of 1 byte; return to         ([U])
    [N4] the item count is the parameter n (1 << wbits; was 32768) *)
Definition uw_at_zalloc (L : ilay) (copy E lo n : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' fj,
    ms' = MS (mkR (wz PC_UW_RET) (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz E) (wz copy) (wz 0) (wz n) (wz 1) a3 a4 a5 a6 a7
                  (wz 1) (wz (il_As L)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz Z_ZCALLOC) fc None m' (seg_rom psegs)
    /\ rw_cells psegs m' (bv_unsigned sp + -64) [CB 8 fj; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk psegs m' lo (bv_unsigned sp + -64)
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma updwin_to_zalloc : forall (L : ilay) (s : inflate_state) (c : icall) (copy E lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> izs m L c ->
  isA m L s -> is_window_blk s = None -> 8 <= is_wbits s <= 15 ->
  lo <= bv_unsigned sp - 64 -> 0x40000 <= lo -> bv_unsigned sp <= il_S L -> il_S L + 112 < 2^63 ->
  0 < il_As L -> il_As L + 7176 <= lo ->
  mem_inv psegs m ->
  il_S L mod 8 = 0 -> il_As L mod 16 = 0 ->   (* [U] the two alignment traps *)
  evt psegs (uw_at_zalloc L copy E lo (iwsz s) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (il_S L)) (wz E) (wz copy) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_UPDATEWINDOW) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK ZS GA HB Hwb LO1 LO2 SPS S63 As0 As1 MI S8 A16.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  open_isA GA. open_izs ZS.
  unfold Z_UPDATEWINDOW. carve_frame 64%nat STK.
  do 8 zs. do 2 zs.
  (* [U] strm & 7 *)
  zs. zs. trap_false KS.
  (* [U] state = strm->state; state == NULL; state & 7 *)
  zs. zs. br_false.
  zs. zs. trap_false KA.
  zs. zs. rewrite HB. cbn [win_addr]. zs. br_false.
  (* [U] lw wbits; the UBSan shift check wbits >= 32 *)
  zs. zs. zs. br_false.
  do 6 zs.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Zg_updwin.sllw_1_wb (is_wbits s)) in * by lia.
  apply evt_done. unfold uw_at_zalloc. do 14 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** inflate's leave at rt_zalloc's entry, the call updatewindow makes (U ILVM with the call's arguments) *)
Definition ILVMz (W : list ivl) (X : ictx) (w : iw) (Pm : mem -> Prop) : machine_state -> Prop :=
  fun ms => exists t0 t1 t2 a3 a4 a5 a6 a7 x18c x20 x21 x22 x23 x25 t3 t4 t5 t6 fj m,
    ms = MS (mkR (wz PC_UW_RET) (wz (bv_unsigned (ix_sp X) + -320)) (ix_gp X) (ix_tp X) t0 t1 t2
                 (wz (il_NO (ix_L X) + ir_put (w_r w))) (wz (ir_out (w_r w) - ir_left (w_r w))) (wz 0) (wz (iwsz (w_s w))) (wz 1) a3 a4 a5 a6 a7
                 (wz 1) (wz (il_As (ix_L X)))
                 (wz (ir_out (w_r w) - ir_left (w_r w))) x20 x21 (wz (ir_have (w_r w))) x23 x22 x25 (wz (ir_ret (w_r w)))   (* [14] *)
                 t3 t4 t5 t6)
            (ix_F X) (wz Z_ZCALLOC) (ix_fc X) None m (seg_rom psegs)
    /\ rw_cells psegs m (bv_unsigned (ix_sp X) + -320)   (* [14] updatewindow's saves s5 s4 s3 s2 s1 s0 ra *)
          [CB 8 fj; C8 x20; C8 (wz (ir_out (w_r w) - ir_left (w_r w))); C8 x18c; C8 (wz (il_S (ix_L X)));
           C8 (wz (il_NO (ix_L X) + ir_put (w_r w))); C8 (wz (il_As (ix_L X))); C8 (wz PC_LV_BACK)]
    /\ iframeL X (w_r w) m
    /\ stk psegs m (ix_lo X) (bv_unsigned (ix_sp X) + -320)
    /\ IREP m (ix_L X) (w_s w) (w_c w) /\ iin m X /\ iout m (ix_L X) (ix_rest0 X) (w_c w) (ir_put (w_r w))
    /\ mem_inv psegs m /\ munch W (ix_m0 X) m /\ wmono psegs (ix_m0 X) m /\ Pm m.

Lemma leave_call_to_zalloc : forall X w x10 x12 x14 ms,
  ILVT (ix_W X) X w PC_LV_CALL x10 x12 (wz (il_S (ix_L X))) x14 (wz (ir_out (w_r w) - ir_left (w_r w))) ms ->
  ix_ok X -> is_window_blk (w_s w) = None -> 8 <= is_wbits (w_s w) <= 15 -> ic_next_out (w_c w) = ir_put (w_r w) ->
  0 <= ir_put (w_r w) -> ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)) ->
  evt psegs (ILVMz (ix_W X) X w (fun _ => True)) ms.
Proof.
  intros X [s c r] x10 x12 x14 ms HL XO HB Hwb ENO RP RPL. cbn [w_s w_c w_r] in *.
  destruct HL as (x1 & x5 & x6 & x7 & x15 & x16 & x17 & x18 & x20 & x21 & x22 & x23 & x25 & x28 & x29 & x30 & x31 & m & -> & (retw & j0 & jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM).
  unfold iframe_cells in FRM; unfold iin in IN; unfold ix_W in MU; cbn [w_s w_c w_r] in *.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold iout in OUT.
  open_IST ST. pose proof ZS as ZS0. open_izs ZS.
  assert (E256 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
  unfold PC_LV_CALL. do 4 zs. rewrite ENO.
  eapply evt_cut.
  { eapply (updwin_to_zalloc (ix_L X) s c (ir_out r - ir_left r) (il_NO (ix_L X) + ir_put r) (ix_lo X)); rewrite ?E256;
      [ exact STK | exact ZS0 | exact GA | exact HB | exact Hwb | lia | lia | lia | lia | lia | lia | exact MI | lia | exact XAl ]. }
  intros ms' PO. unfold uw_at_zalloc in PO.
  destruct PO as (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & fj & -> & FRU & STK' & MUc & WMc & MIc).
  rewrite E256 in *. replace (bv_unsigned (ix_sp X) + -256 + -64) with (bv_unsigned (ix_sp X) + -320) in * by lia.
  clear STK ZS Gwin.
  itr_groups MUc WMc.
  transport_after_call psegs m m' MUc WMc.
  apply evt_done. unfold ILVMz. cbn [w_s w_c w_r]. do 20 eexists. split; [reflexivity|].
  split; [exact FRU|]. split; [exists retw, j0, jf; unfold iframe_cells; exact FRM|]. split; [exact STK'|].
  split; [split; [exact ZS0| constructor; try assumption; unfold iwin; rewrite HB; exact I]|].
  split; [unfold iin; exact IN|]. split; [unfold iout; exact OUT|]. split; [exact MIc|]. split; [unfold ix_W; exact MU|]. split; [exact WM| exact I].
Qed.
