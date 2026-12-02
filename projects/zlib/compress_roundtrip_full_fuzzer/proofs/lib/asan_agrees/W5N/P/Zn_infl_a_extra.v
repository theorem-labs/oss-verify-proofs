(* W5N (                  , N6: gzip and auto-detect). NEW. inflate's EXTRA arm on rt292, at PATGz:
   -        : FEXTRA off (flags & 0x400 = 0) goes to length := 0, mode := NAME (       ) and on into NAME;
   -        : copy = min (length, have); copy 0 goes to        ;
   -         /        : state->head is NULL; with the header crc on, check = crc32(check, next, copy) (crc32_callK);
   -        : next += copy, have -= copy, length -= copy;        : length not 0 leaves (       ), else length := 0,
     mode := NAME, into NAME (       , Zn_infl_a_name.nm_core).
   The model: Zn_gzh_model.arm_EXTRA_* (      's J6U, moved). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zn_crc_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zn_gz_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zn_gzh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zn_gzh_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zn_infl_loop0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zn_infl_a_name.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.slia_W5N_P_Z_infl_defs. (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

(** lw length (sign-extended), subw copy: the stored word and the zero test *)
Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_l0 := solve [ sp_c1; Zify.zify; xlia Lia.zchecker ].
Local Ltac sp_d1 :=
  first [ sp_l0
        | match goal with
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              lazymatch G with context [B] => lazymatch G with context [D] =>
                solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ] end end
          end
        | match goal with
          | H : _ \/ _ \/ _ |- _ => solve [ let K := fresh "spK" in destruct H as [K|[K|K]]; sp_l0 ]
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              first [ lazymatch G with context [B] => idtac end | lazymatch G with context [D] => idtac end ];
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          | H : _ \/ _ |- _ =>
              lazymatch type of H with _ <= _ \/ _ <= _ => fail | _ => idtac end;
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          end ].
Local Ltac sp_cj :=
  idtac;
  lazymatch goal with
  | |- True => exact I
  | |- _ /\ _ => split; [ sp_d1 | sp_cj ]
  | |- _ => sp_d1
  end.
Local Ltac sp_orig :=
  tryif Crc32Iface.S1P.noncert_goal_has_var then ( Zify.zify; (xlia zchecker)) else (first [ solve [ Crc32Iface.S1P.noncert_clear_all; Zify.zify; (xlia zchecker) ] | Zify.zify; (xlia zchecker) ]).
Local Ltac sp_on := idtac.
Local Ltac Lia.lia ::=
  idtac;
  tryif sp_on then
    lazymatch goal with
    | |- (_ \/ _) /\ _ => solve [ sp_cj ]
    | |- _ <= _ \/ _ <= _ => solve [ sp_cj ]
    | |- _ => first [ solve [ sp_cj ]
                    | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                    | sp_orig ]
    end
  else sp_orig.
Lemma len_cell : forall L n, 0 <= L < 2^32 -> le4 (wz (bv_swrap 32 (bv_unsigned (sx32 (wz L)) - n))) = le4 (wz (L - n)).
Proof.
  intros L n HL. apply le4_wz_mod. unfold sx32. rewrite (unsigned_lit L) by lia. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 / 2) with 2147483648. change (2^32) with 4294967296 in *.
  Z.div_mod_to_equations. lia.
Qed.

Lemma len_sub_zero : forall L n, 0 <= L < 2^32 -> 0 <= L - n < 2^32 ->
  (Z.land (bv_swrap 32 (bv_unsigned (sx32 (wz L)) - n)) 18446744073709551615 = 0 <-> L - n = 0).
Proof.
  intros L n HL HN. unfold sx32. rewrite (unsigned_lit L) by lia. rewrite !Z_to_bv_unsigned.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 / 2) with 2147483648. change (2^32) with 4294967296 in *.
  split; intros E; Z.div_mod_to_equations; lia.
Qed.

Definition PC_EX_N : Z := (symaddr (Symbols.Plain.s_inflate + 0x1150)%Z).

(** the counts (       ..       : next += copy, have -= copy, length -= copy), then the length test (       ): the
    leave, or length := 0, mode := NAME, into NAME. s is the state with the check the header crc left *)
Lemma ex_cnt : forall X s c r q ms C,
  ILOOPg X (mkW s c r) PC_EX_N q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc27 q = wz C ->
  1 <= C <= ir_have r -> C <= is_length s ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXTRA -> 0 <= is_length s < 2^32 ->
  evt psegs (fun ms' =>
    IPOST X (if negb (is_length (iset_length s (wrap32 (is_length s - C))) =? 0)
             then ALeave (mkW (iset_length s (wrap32 (is_length s - C))) c (cm_r1 r C))
             else arm_NAME (mkW (iset_mode (iset_length (iset_length s (wrap32 (is_length s - C))) 0) NAME) c (cm_r1 r C))) ms'
    /\ LINV X (wof (if negb (is_length (iset_length s (wrap32 (is_length s - C))) =? 0)
                    then ALeave (mkW (iset_length s (wrap32 (is_length s - C))) c (cm_r1 r C))
                    else arm_NAME (mkW (iset_mode (iset_length (iset_length s (wrap32 (is_length s - C))) 0) NAME) c (cm_r1 r C))))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms C HL E26 E27 HC HCL XO HREGS HP HM HLEN.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (HISR : ISR s) by (split; assumption).
  assert (REGS1 : REGS c (cm_r1 r C)).
  { unfold cm_r1, REGS. ired. rewrite wrap32_id by lia.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [split; assumption|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  pose proof XO as XO0.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26 x27.
  pose proof HMEM as ((jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  unfold iin in IN. unfold iout in OUT. unfold ix_W in MU.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. cbn [w_s w_c w_r] in *. ifineS m.
  rewrite (wrap32_id (is_length s - C)) by lia.
  assert (EC32 : Z.land C 4294967295 = C) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  unfold PC_EX_N. do 7 zs. rewrite EC32.
  zs. Local Ltac sp_on ::= fail. br_cases KL. Local Ltac sp_on ::= idtac.
  - (* length not 0: the leave (       ) *)
    assert (L0 : is_length s - C <> 0) by (intros E; apply KL; apply (proj2 (len_sub_zero (is_length s) C HLEN ltac:(lia))); exact E).
    change (is_length (iset_length s (is_length s - C))) with (is_length s - C).
    replace (negb (is_length s - C =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact L0). cbv iota.
    zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. unfold cm_r1. rewrite ?(wrap32_id (ir_have r - C)) by lia. eapply ILEAVE_intro; ired; [ireg .. |].
      apply IMEML_intro; inorm.
      * eexists _, jf. exact FRM.
      * exact STK.
      * eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS.
      * constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA; apply len_cell; lia| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
      * exact IN.
      * unfold iout. exact OUT.
      * eassumption.
      * exact MU.
      * exact WM.
    + cbn [wof]. right; right. eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; ired; rewrite HM; unfold EXTRA, FLAGS, HCRC; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact HISR].
  - (* length 0: length := 0, mode := NAME (       ), into NAME *)
    assert (L0 : is_length s - C = 0) by (apply (proj1 (len_sub_zero (is_length s) C HLEN ltac:(lia))); exact KL).
    change (is_length (iset_length s (is_length s - C))) with (is_length s - C).
    replace (negb (is_length s - C =? 0)) with false by (symmetry; apply negb_false_iff, Z.eqb_eq; exact L0). cbv iota.
    do 3 zs.
    itr_groups MUf WMf.
    eapply (nm_core X (iset_mode (iset_length (iset_length s (is_length s - C)) 0) NAME) c (cm_r1 r C) (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + unfold cm_r1. rewrite ?(wrap32_id (ir_have r - C)) by lia. eapply ILOOPg_intro; ired; [ireg .. |].
      apply IMEM_intro; inorm;
        [ exists jf; exact FRM | exact STK
        | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
        | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
        | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
    + unfold cm_r1. cbn [sc26]. ired. ireg.
    + exact XO0.
    + exact REGS1.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold NAME, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact HISR].
    + reflexivity.
Qed.

Definition PC_EX_C : Z := (symaddr (Symbols.Plain.s_inflate + 0xf88)%Z).

(** from        , s11 = copy = min (length, have): copy 0 goes to the length test (       ); else the header crc
    over the copy bytes and the counts (       ..       ), then the length test *)
Lemma ex_tail : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_EX_C q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  sc27 q = wz (ex_copy s r) -> sc12 q = wz (is_flags s) -> (bv_unsigned (sc13 q) = 0 <-> is_length s = 0) ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXTRA -> 0 <= is_length s < 2^32 -> Z.land (is_flags s) 1024 <> 0 ->
  evt psegs (fun ms' => IPOST X (arm_EXTRA (mkW s c r)) ms' /\ LINV X (wof (arm_EXTRA (mkW s c r)))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 E27 E12 E13 XO HREGS HP HM HLEN F1.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (HISR : ISR s) by (split; assumption).
  assert (CR : 0 <= ex_copy s r <= ir_have r) by (unfold ex_copy; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
  assert (CRL : ex_copy s r <= is_length s) by (unfold ex_copy; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
  pose proof XO as XO0.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26 x27 x12.
  pose proof HMEM as ((jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  unfold iin in IN. unfold iout in OUT. unfold ix_W in MU.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. cbn [w_s w_c w_r] in *. ifineS m.
  unfold PC_EX_C. zs. br_cases KZ; rewrite ?unsigned_lit in KZ by lia.
  - (* copy 0: the length test (       ) *)
    rewrite (arm_EXTRA_zero_run s c r F1 KZ).
    zs. br_cases KL.
    + (* length not 0: the leave (       ) *)
      assert (L0 : is_length s <> 0) by (intros E; apply E13 in E; apply KL; exact E).
      replace (negb (is_length s =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact L0). cbv iota.
      zs.
      apply evt_done. split; [| cbn [wof]; right; right; exact HP].
      eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
    + (* length 0: length := 0, mode := NAME (       ), into NAME *)
      assert (L0 : is_length s = 0) by (apply E13; exact KL).
      replace (negb (is_length s =? 0)) with false by (symmetry; apply negb_false_iff, Z.eqb_eq; exact L0). cbv iota.
      do 3 zs.
      itr_groups MUf WMf.
      eapply (nm_core X (iset_mode (iset_length s 0) NAME) c r (mkSC x5 x6 x7 x8 _ x13 x14 x15 x16 x17 _ _ x28 x30)).
      * eapply ILOOPg_intro; ired; [ireg .. |].
        apply IMEM_intro; inorm;
          [ exists jf; exact FRM | exact STK
          | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
          | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
          | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
      * cbn [sc26]. ireg.
      * exact XO0.
      * exact HREGS.
      * eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold NAME, FLAGS, HCRC; cbn; lia
          | right; right; exact GZ| exact P6| reflexivity..| exact HISR].
      * reflexivity.
  - (* copy > 0: state->head is NULL (       ), the header crc (       ), then the counts (ex_cnt) *)
    rewrite (arm_EXTRA_copy_run s c r F1 KZ). unfold ex_s1.
    assert (CR1 : 1 <= ex_copy s r) by lia.
    assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct P1 as [E|E]; rewrite E; reflexivity).
    assert (L512 : Z.land (is_flags s) 512 = 0 \/ Z.land (is_flags s) 512 = 512)
      by (rewrite (land_pow2' (is_flags s) 9 512) by (reflexivity || lia); destruct (Z.testbit (is_flags s) 9); auto).
    assert (CKR : 0 <= is_check (cm_s1 s c r (ex_copy s r)) < 2^32).
    { unfold cm_s1. destruct (hcrc_on s); [|exact P6]. cbn [is_check iset_check].
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.FillWinModel.crc32_upd_range. intros b Hb.
      eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.FillWinModel.arr_slice_In; [|exact Hb]. intros i _. exact (Rin i). }
    assert (ECL : is_length (cm_s1 s c r (ex_copy s r)) = is_length s) by (unfold cm_s1; destruct (hcrc_on s); reflexivity).
    assert (ECM : is_mode (cm_s1 s c r (ex_copy s r)) = is_mode s) by (unfold cm_s1; destruct (hcrc_on s); reflexivity).
    zs. rewrite Phd. zs. try br_true.
    zs.
    destruct L512 as [H0|H1].
    + (* no header crc:         to the counts (       ) *)
      assert (ECS : cm_s1 s c r (ex_copy s r) = s) by (unfold cm_s1, hcrc_on; rewrite H0; reflexivity).
      rewrite ECS. rewrite H0. zs. try br_true.
      eapply (ex_cnt X s c r (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
      * eapply ILOOPg_intro; ired; [ireg .. | exact HMEM].
      * cbn [sc26]. ireg.
      * cbn [sc27]. ireg.
      * lia.
      * lia.
      * exact XO0.
      * exact HREGS.
      * exact HP.
      * exact HM.
      * exact HLEN.
    + (* the header crc (wrap & 4 is on): check = crc32(check, next, copy) over the input (       ..       ) *)
      rewrite H1. zs. try br_false.
      rd_sub GA 16%nat 0%nat 1%nat. Local Ltac sp_on ::= fail. zs. Local Ltac sp_on ::= idtac. clear RD.
      zs. rewrite zx8_lit by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4. zs. try br_false.
      pose proof (iin_slice_bytes m X (ir_next r) (ex_copy s r) IN ltac:(lia) ltac:(lia) ltac:(rewrite <- Pin; lia)) as BY.
      assert (LSL : Z.of_nat (length (map (Z_to_bv 8) (arr_slice (ix_input X) (ir_next r) (ex_copy s r)))) = ex_copy s r).
      { rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length. lia. }
      assert (E224 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -224)) = bv_unsigned (ix_sp X) + -224) by (apply unsigned_lit; lia).
      pose proof Rnh as Rnh'. rewrite Pin in Rnh'.
      do 4 zs. zs.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply evt_cut;
        [ eapply crc32_callK; [lia| lia| rewrite LSL; lia| rewrite LSL; lia| exact BY| eassumption| rewrite E224; exact STK| rewrite E224; lia
                              | rewrite E224; lia| left; rewrite LSL; lia| reflexivity| rewrite LSL; reflexivity]
        | cbv beta; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2C.Crc32Iface.crc32_postS; rewrite ?E224; post_call psegs mm ] end.
      try clear STK. match goal with H : stk psegs _ (ix_lo X) _ |- _ => rename H into STK end.
      rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2C.Crc32Iface.map_unsigned_bytes (arr_slice (ix_input X) (ir_next r) (ex_copy s r))).
      2:{ apply Forall_forall. intros b Hb. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.FillWinModel.arr_slice_In; [|exact Hb].
          intros i _. rewrite <- Pin. exact (Rin i). }
      rewrite <- Pin.
      do 7 zs.
      itr_groups MUf WMf.
      assert (ECS1 : cm_s1 s c r (ex_copy s r) = iset_check s (icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) (ex_copy s r))))
        by (unfold cm_s1, hcrc_on; rewrite H1, W4; reflexivity).
      rewrite ECS1 in CKR |- *.
      eapply (ex_cnt X (iset_check s (icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) (ex_copy s r)))) c r
                (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
      * unfold icrc32_upd. Local Ltac sp_on ::= fail. eapply ILOOPg_intro; ired; [ireg .. |]. Local Ltac sp_on ::= idtac.
        apply IMEM_intro; inorm;
          [ exists jf; exact FRM | exact STK
          | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
          | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
          | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
      * cbn [sc26]. ireg.
      * cbn [sc27]. ireg.
      * lia.
      * exact CRL.
      * exact XO0.
      * exact HREGS.
      * eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; ired; rewrite HM; unfold EXTRA, FLAGS, HCRC; lia
          | right; right; exact GZ| exact CKR| reflexivity..| exact HISR].
      * exact HM.
      * exact HLEN.
Qed.

(** the EXTRA arm from         at any registers (the dispatch's, or EXLEN's fall-through), at PATGz *)
Lemma ex_core : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_EXTRA q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXTRA -> 0 <= is_length s < 2^32 ->
  evt psegs (fun ms' => IPOST X (arm_EXTRA (mkW s c r)) ms' /\ LINV X (wof (arm_EXTRA (mkW s c r)))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 XO HREGS HP HM HLEN.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (HISR : ISR s) by (split; assumption).
  pose proof XO as XO0.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26.
  pose proof HMEM as ((jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  unfold iin in IN. unfold iout in OUT. unfold ix_W in MU.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. cbn [w_s w_c w_r] in *. ifineS m.
  unfold PC_EXTRA. zs. zs.
  assert (L1024 : Z.land (is_flags s) 1024 = 0 \/ Z.land (is_flags s) 1024 = 1024)
    by (rewrite (land_pow2' (is_flags s) 10 1024) by (reflexivity || lia); destruct (Z.testbit (is_flags s) 10); auto).
  destruct L1024 as [H0|H1].
  - (* FEXTRA off: length := 0, mode := NAME (       ), into NAME *)
    rewrite (arm_EXTRA_skip_run s c r H0). rewrite H0. zs. try br_true.
    do 3 zs.
    itr_groups MUf WMf.
    eapply (nm_core X (iset_mode (iset_length s 0) NAME) c r (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPg_intro; ired; [ireg .. |].
      apply IMEM_intro; inorm;
        [ exists jf; exact FRM | exact STK
        | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
        | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
        | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
    + cbn [sc26]. ireg.
    + exact XO0.
    + exact HREGS.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold NAME, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact HISR].
    + reflexivity.
  - (* FEXTRA on: copy = min (length, have) over the sign-extended length (       ..       ), then ex_tail *)
    assert (F1 : Z.land (is_flags s) 1024 <> 0) by (rewrite H1; discriminate).
    rewrite H1. zs. try br_false.
    zs. zs.
    destruct (Z_lt_le_dec (is_length s) (2^31)) as [LS|LB].
    + rewrite (sx32_small (is_length s)) by lia.
      zs. br_cases KB; rewrite ?unsigned_lit in KB by lia.
      * (* length < have: copy = length *)
        eapply (ex_tail X s c r (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
        -- eapply ILOOPg_intro; ired; [ireg .. | exact HMEM].
        -- cbn [sc26]. ireg.
        -- cbn [sc27]. f_equal. unfold ex_copy. destruct (Z.ltb_spec (ir_have r) (is_length s)); lia.
        -- cbn [sc12]. ireg.
        -- cbn [sc13]. rewrite unsigned_lit by lia. reflexivity.
        -- exact XO0.
        -- exact HREGS.
        -- exact HP.
        -- exact HM.
        -- exact HLEN.
        -- exact F1.
      * (* have <= length: copy = have *)
        zs.
        eapply (ex_tail X s c r (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
        -- eapply ILOOPg_intro; ired; [ireg .. | exact HMEM].
        -- cbn [sc26]. ireg.
        -- cbn [sc27]. f_equal. unfold ex_copy. destruct (Z.ltb_spec (ir_have r) (is_length s)); lia.
        -- cbn [sc12]. ireg.
        -- cbn [sc13]. rewrite unsigned_lit by lia. reflexivity.
        -- exact XO0.
        -- exact HREGS.
        -- exact HP.
        -- exact HM.
        -- exact HLEN.
        -- exact F1.
    + (* length >= 2^31: the sign-extended length is above have, so copy = have *)
      rewrite (sx32_big (is_length s)) by lia.
      zs. br_cases KB; rewrite ?unsigned_lit in KB by lia.
      * exfalso. lia.
      * zs.
        eapply (ex_tail X s c r (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
        -- eapply ILOOPg_intro; ired; [ireg .. | exact HMEM].
        -- cbn [sc26]. ireg.
        -- cbn [sc27]. f_equal. unfold ex_copy. destruct (Z.ltb_spec (ir_have r) (is_length s)); lia.
        -- cbn [sc12]. ireg.
        -- cbn [sc13]. rewrite unsigned_lit by lia. lia.
        -- exact XO0.
        -- exact HREGS.
        -- exact HP.
        -- exact HM.
        -- exact HLEN.
        -- exact F1.
Qed.

(** the EXTRA arm from its dispatch entry, at PATGz *)
Lemma arm_EXTRA_okz : forall flush, arm_stmtz flush EXTRA PC_EXTRA arm_EXTRA.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  eapply (ex_core X s c r (mkSC x5 x6 x7 (wz (-3)) x12 x13 x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
    [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | exact XO | exact HREGS | exact HP | exact HM | exact HLEN].
Qed.
