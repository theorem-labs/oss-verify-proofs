(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W at 1.4 (pc-inflate           , DEV, route Z): the W layer's change replayed on my route Z W5U text (zl14lu's
   1.4 U kit carried to the round trip). Normalised 3-way merge (mine = route Z W5U, base = the W5U text the W5V copy
   was made from, theirs = the world's W5W text; the three md5s are in                        ), gd/tools/
                      ; conflicts resolved by                                no KReplay (route Z has none), the W
   layer's N4 / N6 edits (window bits, PATGz, LINV, the retired PATG-only loop). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_updwin_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_updwin.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_leave.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefUpdWin1 RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Definition PC_LV_CALL : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x2748)%Z).
Definition PC_LV_BACK : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x2758)%Z).
Definition lv_condv (flush mode wsize o : Z) : bool :=
  negb (wsize =? 0) || (negb (o =? 0) && (mode <? BAD) && ((mode <? CHECK) || negb (flush =? Z_FINISH))).
Definition WFACTS (s : inflate_state) : Prop :=
  (* [N4->U]         N4: every window 8..15 *)
  8 <= is_wbits s <= 15 /\ (is_wsize s <> 0 -> is_wsize s = (iwsz s)) /\ 0 <= uw_wnext0 s < (iwsz s) /\ 0 <= uw_whave0 s <= (iwsz s)
  /\ (is_window_blk s <> None -> arr_len (is_window s) = (iwsz s)).
Definition ILVM (W : list ivl) (X : ictx) (w : iw) (pc : Z) (a0v : word) (Pm : mem -> Prop) : machine_state -> Prop :=
  fun ms => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x18c x20 x21 x22 x23 x25 t3 t4 t5 t6 fj m,
    ms = MS (mkR (wz PC_UW_RET) (wz (bv_unsigned (ix_sp X) + -320)) (ix_gp X) (ix_tp X) t0 t1 t2
                 (wz (il_NO (ix_L X) + ir_put (w_r w))) (wz (ir_out (w_r w) - ir_left (w_r w))) a0v a1 a2 a3 a4 a5 a6 a7
                 (wz 1) (wz (il_As (ix_L X))) (wz (ir_out (w_r w) - ir_left (w_r w))) x20 x21 (wz (ir_have (w_r w))) x23 x22 x25 (wz (ir_ret (w_r w))) t3 t4 t5 t6)
            (ix_F X) (wz pc) (ix_fc X) None m (seg_rom usegs)
    /\ rw_cells usegs m (bv_unsigned (ix_sp X) + -320)
          [CB 8 fj; C8 x20; C8 (wz (ir_out (w_r w) - ir_left (w_r w))); C8 x18c; C8 (wz (il_S (ix_L X)));
           C8 (wz (il_NO (ix_L X) + ir_put (w_r w))); C8 (wz (il_As (ix_L X))); C8 (wz PC_LV_BACK)]
    /\ iframeL X (w_r w) m
    /\ stk usegs m (ix_lo X) (bv_unsigned (ix_sp X) + -320)
    /\ IREP m (ix_L X) (w_s w) (w_c w) /\ iin m X /\ iout m (ix_L X) (ix_rest0 X) (w_c w) (ir_put (w_r w))
    /\ mem_inv usegs m /\ munch W (ix_m0 X) m /\ wmono usegs (ix_m0 X) m /\ Pm m.
(* [N4->U] as W5R (unit-d           ): leave_call_to_malloc removed (it uses updwin_to_malloc, zcalloc's walk);
   the harness-stream twin, ending at rt_zalloc's entry, is in Zr_updwin. *)
Lemma leave_from_malloc_null : forall X w Pm ms,
  ILVM (ix_W X) X w PC_UW_RET (wz 0) Pm ms ->
  ix_ok X -> is_window_blk (w_s w) = None -> 0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)) ->
  evt usegs (IFIN (ix_W X) X Z_MEM_ERROR (mkW (iset_mode (w_s w) MEM) (w_c w) (w_r w))) ms.
Proof.
  (* [N4->U] pc-inflate             the W5U record rests on W5U ix_ok (0 < il_NI); W5W ix_ok admits il_NI = 0 with an
     empty input, so this is W5N proof walked on the U image: updatewindow (frame -64 under the inflate frame -256)
     returns 1 at PC_LV_BACK        ; ld a2,80(sp) (16209); ld a1,136(sp) (flush); beq a0,zero not taken;
     addi a0,a2,1; sw a0,8(s11) (mode := MEM); li a0,-4;           (the epilogue) *)
  intros X [s c r] Pm ms HL XO HB RP. cbn [w_s w_c w_r] in *.
  eapply evt_cut; [| intros ms1 H1; exact (epilogue_gen _ X _ _ ms1 H1 XO)].
  destruct HL as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x18c & x20 & x21 & x22 & x23 & x25 & t3 & t4 & t5 & t6 & fj & m & -> & FRU & (retw & j0 & jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM & _).
  unfold iframe_cells in FRM; unfold iin in IN; unfold ix_W in MU; cbn [w_s w_c w_r] in *.
  ix_open XO.
  (* [N4->U] the input / output regions apart from the state block, for the transport over the updatewindow call
     (W5W xo_ni admits an empty input at 0, so the stack bound alone does not place it) *)
  pose proof (xo_is _ XO) as XIS. pose proof (xo_os _ XO) as XOS. unfold apart in XIS, XOS.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold iout in OUT.
  open_IST ST.
  assert (E256 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
  replace (wz (bv_unsigned (ix_sp X) + -320)) with (wz (bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) + -64)) by (rewrite E256; f_equal; lia).
  eapply evt_cut.
  { eapply (updwin_ret_null fj (ix_L X) s (ir_out r - ir_left r) (il_NO (ix_L X) + ir_put r) (ix_lo X) (wz PC_LV_BACK) (wz (bv_unsigned (ix_sp X) + -256))); rewrite ?E256;
      [ replace (bv_unsigned (ix_sp X) + -256 + -64) with (bv_unsigned (ix_sp X) + -320) by lia; exact FRU
      | replace (bv_unsigned (ix_sp X) + -256 + -64) with (bv_unsigned (ix_sp X) + -320) by lia; exact STK
      | exact GA | exact HB | lia | lia | lia | lia | lia | exact MI ]. }
  intros ms' PO. unfold updwin_post in PO.
  destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUc & WMc & MIc & STK' & GA' & GW').
  rewrite E256 in *.
  clear GA Gwin STK FRU.
  itr_groups MUc WMc.
  transport_after_call usegs m m' MUc WMc.
  replace (ret_pc (wz PC_LV_BACK)) with (wz PC_LV_BACK) by (symmetry; apply ret_pc_even; [unfold PC_LV_BACK; lia| reflexivity]).
  open_isA GA'. unfold PC_LV_BACK.
  pose proof (munch_refl [(il_As (ix_L X), il_As (ix_L X) + 152)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  do 2 zs. zs. br_false. do 4 zs.
  itr_groups MUf WMf.
  apply evt_done. eapply IRETW_intro; try reflexivity.
  unfold IMEMLW. cbn [w_s w_c w_r].
  split; [exists retw, j0, jf; unfold iframe_cells; exact FRM|]. split; [exact STK'|].
  split. { split; [exact ZS|]. constructor; ired; [unfold isA, isA_cells; ired; close_cells GA'| exact GT| exact Gl| exact Gw| exact Gc| unfold iwin; ired; rewrite HB; exact I| exact ARRS| exact LAY]. }
  split; [unfold iin; exact IN|]. split; [unfold iout; exact OUT|]. split; [eassumption|]. split; [unfold ix_W; exact MU| exact WM].
Qed.
Lemma il_setw_id : forall L, il_setw L (il_Aw L) = L.
Proof. intros [a b c d e]. reflexivity. Qed.
