(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* [14] pc-inflate            (               s3: W5U/P/Z_infl_leave is a 1.3.1 copy, red in b16): the pure
   helpers bZ_map8 / bZ_slice / updw_core_wlen are taken from the plain 1.4 W5P/P leave texts (same statements,
   image-free: bZ, updw_core are Z-level), not from the W5U/P copies, so the W5U/P leave chain has no citer. *)
(* W5W at 1.4 (                  , DEV;                     ): the 1.3.1 W5W text W5W/Zg_infl_leave.v re-based onto route Z's 1.4 W5U/U text W5U/Zg_infl_leave.v by declaration blocks (base = the 1.3.1 U text W5V/Zg_infl_leave.v). NOT A DELIVERABLE until checked. *)
(* W5W (                  , the UBSan bridge):        's N4 step (W5N/P/Zg_infl_leave.v md5                                  over W5R/P/Zg_infl_leave.v) on W5V/U/Zg_infl_leave.v md5                                 , by declaration blocks: blocks N4 left as they were keep W5V's text (KReplay records); blocks N4 changed are W5N's, renamed to the U trees and marked [N4->U] (                 r2). *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* W5V (                  , the UBSan bridge): copy of                       md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* w5u-carry (       ): U/Zg_infl_leave.v, source md5                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Zg_infl_leave.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_leave.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZChkAdl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.AdlerModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeS2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateSafeOK3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateLz.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2C Require Import Crc32Null Crc32Iface.                                           
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_crc_kit.   (*         (U,       ): crc32_callU, the U crc32 contract; qualified *)
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | k1_zsep_fast | lia
                        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep | zsep ] ]
        | lia ].

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma iout_slice_bytes : forall m L rest0 c put a k, iout m L rest0 c put -> 0 <= a -> 0 <= k -> a + k <= put -> put <= Z.of_nat (length rest0) ->
  bytes_at usegs m (il_NO L + a) (map (Z_to_bv 8) (arr_slice (ic_outbuf c) a k)).
Proof.
  intros m L rest0 c put a k H Ha Hk Hak Hp.
  pose proof (iout_prefix_bytes m L rest0 c put H ltac:(lia)) as HB.
  rewrite <- (av8_sub (ic_outbuf c) put a k) by lia.
  rewrite <- (firstn_skipn (Z.to_nat a) (av8 (ic_outbuf c) put)) in HB. apply bytes_at_app in HB. destruct HB as [_ HB].
  rewrite length_firstn, av8_length, Nat.min_l in HB by lia.
  rewrite <- (firstn_skipn (Z.to_nat k) (skipn _ _)) in HB. apply bytes_at_app in HB. destruct HB as [HB _].
  replace (il_NO L + a) with (il_NO L + Z.of_nat (Z.to_nat a)) by lia. exact HB.
Qed.

(* [comment removed for export] *)
Definition bZ_map8 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Zg_infl_leave.bZ_map8.
Definition bZ_slice := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Zg_infl_leave.bZ_slice.

Lemma land64s : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof. intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small; lia. Qed.
Lemma b2z_shl6 : forall b, Z.shiftl (Z.b2z b) 6 = Z.b2z b * 64.
Proof. intros b. rewrite (b2z_shl b 6) by lia. reflexivity. Qed.
Lemma bv_eqb_refl_w : forall (x : word), bv_eqb x x = true.
Proof. intros x. unfold bv_eqb. first [apply Z.eqb_refl | apply bool_decide_eq_true; reflexivity]. Qed.
Lemma sh_b2z : forall b n, 0 <= n -> 0 <= Z.shiftl (Z.b2z b) n <= 2^n.
Proof. intros b n H. rewrite Z.shiftl_mul_pow2 by lia. destruct b; cbn; split; [lia|lia|lia|]; try lia. Qed.
Lemma sh_lor : forall a b n, 0 <= n -> 0 <= Z.shiftl (Z.lor (Z.b2z a) (Z.b2z b)) n <= 2^n.
Proof. intros a b n H. rewrite Z.shiftl_mul_pow2 by lia. pose proof (Z.pow_nonneg 2 n ltac:(lia)).
  destruct a, b; cbn [Z.b2z]; try change (Z.lor 0 0) with 0; try change (Z.lor 1 0) with 1; try change (Z.lor 0 1) with 1; try change (Z.lor 1 1) with 1; lia. Qed.
Ltac ubs_fix s r :=
  let SH6 := fresh "SH6" in let SH7 := fresh "SH7" in
  pose proof (sh_b2z (0 <? is_last s) 6 ltac:(lia)) as SH6;
  pose proof (sh_b2z (Z.lxor (is_mode s) 16191 <? 1) 7 ltac:(lia)) as SH7;
  let SH8 := fresh "SH8" in
  pose proof (sh_lor (Z.lxor (is_mode s) 16199 <? 1) (Z.lxor (is_mode s) 16194 <? 1) 8 ltac:(lia)) as SH8;
  change (2^8) with 256 in SH8;
  change (2^6) with 64 in SH6; change (2^7) with 128 in SH7;
  repeat (match goal with
    | |- context [bv_swrap 32 ?x] => rewrite (bv_swrap32_id x) by (cbn in *; lia)
    | |- context [Z.land ?x 18446744073709551615] => rewrite (land64s x) by (cbn in *; lia)
    end);
  first [rewrite bv_eqb_refl_w; cbn [negb]; cbv iota | br_false].
Ltac ptr_fix X r o :=
  replace (il_NO (ix_L X) + ir_put r <? o) with false by (symmetry; apply Z.ltb_ge; lia);
  replace (0 <? il_NO (ix_L X) + ir_put r) with true by (symmetry; apply Z.ltb_lt; lia);
  replace (Z.lxor (il_NO (ix_L X) + ir_put r) o <? 1) with false
    by (symmetry; apply Z.ltb_ge;
        assert (HX1 : 0 <= Z.lxor (il_NO (ix_L X) + ir_put r) o) by (apply (proj2 (Z.lxor_nonneg _ _)); lia);
        assert (HX2 : Z.lxor (il_NO (ix_L X) + ir_put r) o <> 0) by (intros HZ; pose proof (Z.lxor_eq _ _ HZ); lia); lia);
  replace (Z.land (Z.lxor (Z.b2z false) 18446744073709551615) (Z.lxor (Z.b2z true) (Z.b2z false))) with 1 by reflexivity.
Ltac to_call C := repeat (lazymatch goal with |- evt _ _ (MS _ _ (wz ?p) _ _ _ _) =>
    let c := eval vm_compute in C in tryif constr_eq p c then fail else zs end).
Ltac to_br s r := repeat (lazymatch goal with
    | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ubs_fix s r | fail 1]
    | _ => zs end).
Ltac leave_tail s r :=
  repeat ((let symaddr_p1 := constr:(symaddr (Symbols.Ubsan.s_inflate + 0x23c4)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (wz symaddr_p1) _ _ _ _) => fail | _ => first [zs | ubs_fix s r] end)).

Section Leave.
Hypothesis ADLER32 : adler32_stmt.

(* [W14-CONFLICT] both W5W and route Z changed this block; W5W text kept *)
Lemma adler32_callG : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (adler B len lo : Z) (d : list byte),
  0 <= adler < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
  bytes_at usegs m B d -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 -> (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
  len = Z.of_nat (length d) ->
  evt usegs (adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_spec adler B d) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz adler) (wz B) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_ADLER32) fc None m (seg_rom usegs)).
Proof using ADLER32. intros. subst. apply ADLER32; assumption. Qed.   (* route Z's 1.4 proof (the 1.3.1 KReplay replay of W5W's block fails at 1.4); statement unchanged *)
(* [N4->U] new in W5N.         (U,                  ,                W228): RESTATED on the U crc32 interface, =
   W5W/U/Zn_crc_kit.crc32_callU's statement: the post is W5V/U's adler32_postS over usegs (the plain crc32_postS of
   ZL2C/Crc32Iface is over psegs, so it could not hold), the frame is lo <= sp - 128, the input is apart from the frame
   on either side, the pc is the U crc32 (       ), and the plain `bv_unsigned ra mod 2 = 0` premise is gone. *)
Lemma crc32_callG : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (crc B len lo : Z) (d : list byte),
  0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
  bytes_at usegs m B d -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 -> (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
  len = Z.of_nat (length d) ->
  evt usegs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz B) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_crc_kit.Z_CRC32U) fc None m (seg_rom usegs)).
Proof using ADLER32. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_crc_kit.crc32_callU. Qed.
(* [N4->U] new in W5N *)
Lemma wrap32_wrap64 : forall x, wrap32 (wrap64 x) = wrap32 x.
Proof. intros x. unfold wrap32, wrap64. rewrite <- Z.land_assoc. reflexivity. Qed.

(* [W14-CONFLICT] both W5W and route Z changed this block; W5W text kept *)
(* [14] pc-inflate 11-11 (DEV): route Z's 1.4 walk of the leave (W5U/U/Zg_infl_leave.v leave_preG, l.74-189) with
   W's statement (LINV) and W's cases: [N7] raw (wrap & 4 clear: no check update), [N6] gzip (the check is crc32), and
   zlib (adler32, route Z's path). *)
Lemma leave_preG : forall X w ms,
  ILEAVE X w ms -> ix_ok X -> WINV w -> ATY (w_s w) -> LINV X w ->   (* [N4] LINV: PATG, or the header window 0's PATG0 *)
  ir_in (w_r w) = arr_len (ic_input (w_c w)) ->
  evt usegs (fun ms' => exists x12, ILVT (ix_W X) X (lv_w w) PC_LV_WIN (wz (is_mode (w_s w))) x12 (wz (il_S (ix_L X))) (wz (is_wsize (w_s w)))
                  (wz (ir_out (w_r w) - ir_left (w_r w))) ms') ms.
Proof using ADLER32.
  intros X [s c r] ms HL XO HW HA HP EIN. unfold lv_w. cbn [w_s w_c w_r] in *.
  pose proof (okL_WINV 0 _ HW HA) as HOK.
  (* [N4] the leave's facts from LINV (Zg_infl_defs.LINV_leave): PATG's shape, the wbits link under the window, RWS *)
  pose proof (LINV_leave X (mkW s c r) XO HW HP) as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW) & RWS).
  cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (RM : HEAD <= is_mode s <= MEM) by exact (MF_mode_range _ _ _ _ HMF). unfold HEAD, MEM in RM.
  assert (RL : 0 <= is_last s <= 1) by lia.
  assert (RIN : 0 <= ir_in r < 2^31 /\ ir_in r - ir_have r = ir_next r) by (rewrite Pin in *; lia).
  destruct RIN as [RIN EIH].
  set (o := ir_out r - ir_left r) in *.
  assert (RPUT : ir_put r < 2^31) by (rewrite Pout in Rpl; lia).
  assert (RO : 0 <= o <= ir_put r) by exact POL.
  rewrite lv_pre_shape. cbv zeta.
  assert (EO : wrap32 (ir_out r - ic_avail_out (c_rest c r)) = o) by (cbn [c_rest ic_avail_out icset_avail_in icset_next_in icset_avail_out]; fold o; apply wrap32_id; lia).
  assert (EI : wrap32 (ir_in r - ic_avail_in (c_rest c r)) = ir_next r) by (cbn [c_rest ic_avail_in icset_avail_in]; rewrite EIN, <- Rnh; replace (ir_next r + ir_have r - ir_have r) with (ir_next r) by lia; apply wrap32_id; lia).
  destruct Pw as [W0|Pw].
  { (* [N7] raw (wrap 0): wrap & 4 is clear, so the leave makes no check update; the wrap & 4 test jumps to the join
       that route Z's out = 0 case reaches *)
    assert (EW4 : (Z.land (is_wrap (s_rest s r)) 4 =? 0) = true)
      by (change (is_wrap (s_rest s r)) with (is_wrap s); rewrite W0; reflexivity).
    assert (ZW4 : Z.land (bv_unsigned (zx8 (wz (is_wrap s)))) 4 = 0) by (rewrite W0; reflexivity).
    rewrite EO, EI, EW4. cbn [negb andb].
    clear RH Rin HCORE HMF HWB PL PHD HREGS.
    destruct HL as (x1 & x5 & x6 & x7 & x10 & x12 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & (retw & j0 & jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM).
    unfold iframe_cells in FRM; unfold iin in IN; unfold iout in OUT; unfold ix_W in MU; cbn [w_s w_c w_r] in *.
    ix_open XO.
    pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
    pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
    open_IST ST. open_isA GA. open_izs ZS. ifineS m.
    unfold PC_LEAVE. do 3 zs. fold o. do 2 zs. rewrite EIH.
    do 4 zs. rewrite !land_u32_small by lia. do 3 zs. rewrite !land_u32_small by lia. zs.
    do 6 zs.
    zs. rd_sub GA 16%nat 0%nat 1%nat. zs. clear RD. do 2 zs.
    rewrite ZW4. do 3 zs. zs. br_true.
    do 3 zs.
    lazymatch goal with |- context [Z.b2z ?b] => pose proof (zb_b2z_range b) end.
    zs. rewrite (b2z_shl _ 6) by lia. change (2^6) with 64.
    do 2 zs. rewrite ?land_ones64, ?bv_swrap32_id by lia. gF.
    do 6 zs.
    lazymatch goal with |- context [Z.b2z (Z.lxor ?m ?k <? 1)] => pose proof (zb_b2z_range (Z.lxor m k <? 1)) end.
    zs. rewrite (b2z_shl _ 7) by lia. change (2^7) with 128.
    do 2 zs. rewrite ?land_ones64, ?bv_swrap32_id by lia. gF.
    do 8 zs. rewrite lor_b2z.
    lazymatch goal with |- context [Z.b2z (?a || ?b)] => pose proof (zb_b2z_range (a || b)) end.
    zs. rewrite (b2z_shl _ 8) by lia. change (2^8) with 256.
    do 2 zs. rewrite ?land_ones64, ?bv_swrap32_id by lia. gF.
    do 2 zs.
    itr_groups MUf WMf.
    apply evt_done. eexists. unfold s_rest, c_rest. cbn [fst snd]. eapply ILVT_intro; ired; [ireg .. |].
    apply IMEMLW_of_IMEML. apply IMEML_intro; inorm.
    + eexists _, j0, jf. exact FRM.
    + exact STK.
    + eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm. rewrite !wz_wrap64. close_cells ZS.
    + constructor; inorm; [unfold isA, isA_cells; inorm; rewrite !wz_wrap64; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
    + exact IN.
    + unfold iout. rewrite (iout_bytes_ext _ _ c) by reflexivity. exact OUT.
    + eassumption.
    + exact MU.
    + exact WM. }
  (* [N6] wrap 5, 6 or 7: wrap & 4 is set *)
  assert (EW4 : (Z.land (is_wrap (s_rest s r)) 4 =? 0) = false)
    by (change (is_wrap (s_rest s r)) with (is_wrap s); destruct Pw as [E|[E|E]]; rewrite E; reflexivity).
  assert (ZW4 : Z.land (bv_unsigned (zx8 (wz (is_wrap s)))) 4 = 4) by (destruct Pw as [E|[E|E]]; rewrite E; reflexivity).
  rewrite EO, EI, EW4. cbn [negb andb].
  clear RH Rin HCORE HMF HWB PL PHD HREGS.
  destruct HL as (x1 & x5 & x6 & x7 & x10 & x12 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & (retw & j0 & jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM).
  unfold iframe_cells in FRM; unfold iin in IN; unfold iout in OUT; unfold ix_W in MU; cbn [w_s w_c w_r] in *.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_LEAVE. do 3 zs. fold o. do 2 zs. rewrite EIH.
  do 4 zs. rewrite !land_u32_small by lia. do 3 zs. rewrite !land_u32_small by lia. zs.
  do 6 zs.
  zs. rd_sub GA 16%nat 0%nat 1%nat. zs. clear RD. do 2 zs.
  rewrite ZW4. do 3 zs. zs. br_false. zs. br_cases K.
  - assert (EO0 : o = 0) by lia. rewrite EO0 in *. change (0 =? 0) with true. cbn [negb].
    do 3 zs.
    lazymatch goal with |- context [Z.b2z ?b] => pose proof (zb_b2z_range b) end.
    zs. rewrite (b2z_shl _ 6) by lia. change (2^6) with 64.
    do 2 zs. rewrite ?land_ones64, ?bv_swrap32_id by lia. gF.
    do 6 zs.
    lazymatch goal with |- context [Z.b2z (Z.lxor ?m ?k <? 1)] => pose proof (zb_b2z_range (Z.lxor m k <? 1)) end.
    zs. rewrite (b2z_shl _ 7) by lia. change (2^7) with 128.
    do 2 zs. rewrite ?land_ones64, ?bv_swrap32_id by lia. gF.
    do 8 zs. rewrite lor_b2z.
    lazymatch goal with |- context [Z.b2z (?a || ?b)] => pose proof (zb_b2z_range (a || b)) end.
    zs. rewrite (b2z_shl _ 8) by lia. change (2^8) with 256.
    do 2 zs. rewrite ?land_ones64, ?bv_swrap32_id by lia. gF.
    do 2 zs.
    itr_groups MUf WMf.
    apply evt_done. eexists. unfold s_rest, c_rest. cbn [fst snd]. eapply ILVT_intro; ired; [ireg .. |].
    apply IMEMLW_of_IMEML. apply IMEML_intro; inorm.
    + eexists _, j0, jf. exact FRM.
    + exact STK.
    + eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm. rewrite !wz_wrap64. close_cells ZS.
    + constructor; inorm; [unfold isA, isA_cells; inorm; rewrite !wz_wrap64; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
    + exact IN.
    + unfold iout. rewrite (iout_bytes_ext _ _ c) by reflexivity. exact OUT.
    + eassumption.
    + exact MU.
    + exact WM.
  - assert (EO1 : 0 < o) by lia.
    assert (Pf0 : FL0 (is_flags s) (is_check s))   (* [N7] FLW's raw case is wrap 0 *)
      by (destruct Pfl as [[Pf|(W0' & _)]|(_ & _ & _ & Pf)]; [exact Pf| exfalso; destruct Pw as [E|[E|E]]; lia| exfalso; lia]).
    destruct Pf0 as [Pf0|GZ].
    2:{ (* [N6] gzip: the check is crc32 (UPDATE_CHECK with the flags set) *)
      destruct GZ as ((GZ1 & GZ2 & GZ3) & CKR).
      pose proof (iout_slice_bytes _ _ _ _ _ (ir_put r - o) o OUT ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BY.
      assert (LSL : Z.of_nat (length (map (Z_to_bv 8) (arr_slice (ic_outbuf c) (ir_put r - o) o))) = o).
      { rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length. lia. }
      replace (o =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      assert (EV : UPDATE_CHECK_bytes (s_rest s r) (is_check (s_rest s r)) (arr_slice (ic_outbuf (c_rest c r)) (ic_next_out (c_rest c r) - o) o)
                   = crc32_upd (wrap64 (is_check s)) (bZ (map (Z_to_bv 8) (arr_slice (ic_outbuf c) (ir_put r - o) o)))).
      { unfold UPDATE_CHECK_bytes, s_rest, c_rest. ired. replace (is_flags s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
        rewrite bZ_slice by (first [lia | intros i Hi; apply POB; lia]). unfold icrc32_upd, crc32_upd. rewrite wrap32_wrap64. reflexivity. }
      rewrite EV.
      zs. to_br s r. ptr_fix X r o. br_false. replace (il_NO (ix_L X) + ir_put r + - o) with (il_NO (ix_L X) + (ir_put r - o)) by lia.
      try rewrite <- (wz_wrap64 (is_check s)). to_call (symaddr Symbols.Ubsan.s_crc32).
      assert (E256 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply evt_cut;
        [ eapply crc32_callG; [first [lia | (rewrite wrap64_mod; apply Z.mod_pos_bound; lia)]| lia| rewrite LSL; lia| rewrite LSL; lia| first [exact BY | (replace (il_NO (ix_L X) + ir_put r + - o) with (il_NO (ix_L X) + (ir_put r - o)) by lia; exact BY)]| eassumption
                              | rewrite E256; exact STK| rewrite E256; lia| rewrite E256; lia| rewrite LSL; lia| rewrite LSL; reflexivity]
        | cbv beta; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.adler32_postS; rewrite ?E256; post_call usegs mm ] end.
      try clear STK. match goal with H : stk usegs _ (ix_lo X) _ |- _ => rename H into STK end.
      do 4 zs.
      first [lv_dt | (zs; lv_dt) | (zs; zs; lv_dt)].   (* the crc32 return path is one or two steps longer than adler32's *)
      itr_groups MUf WMf.
      apply evt_done. eexists. unfold s_rest, c_rest. cbn [fst snd]. eapply ILVT_intro; ired; [ireg .. |].
      apply IMEMLW_of_IMEML. apply IMEML_intro; inorm.
      + eexists _, j0, jf. exact FRM.
      + exact STK.
      + eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm. rewrite !wz_wrap64. close_cells ZS. all: try (unfold bZ; rewrite (wrap64_id (is_check s)) by lia; reflexivity).
      + constructor; inorm; [unfold isA, isA_cells; inorm; rewrite !wz_wrap64; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]. all: try (unfold bZ; rewrite (wrap64_id (is_check s)) by lia; reflexivity).
      + exact IN.
      + unfold iout. rewrite (iout_bytes_ext _ _ c) by reflexivity. exact OUT.
      + eassumption.
      + exact MU.
      + exact WM. }
    assert (HCK : adler_canon (is_check s)).
    { apply leave_okb_ok; [| destruct Pw as [E|[E|E]]; rewrite E; discriminate| exact Pf0].
      unfold okL in HOK. cbn [w_s] in HOK.
      destruct ((is_mode s =? DICT) || (is_mode s =? MEM) || (is_mode s =? SYNC)) eqn:EM; [|apply andb_prop in HOK; exact (proj1 HOK)].
      exfalso. apply orb_prop in EM. destruct EM as [EM|EM]; [apply orb_prop in EM; destruct EM as [EM|EM]|]; apply Z.eqb_eq in EM.
      - pose proof (NOPUTb_false _ _ PNP (or_intror (or_introl EM))). lia.
      - pose proof (NOPUTb_false _ _ PNP (or_intror (or_intror EM))). lia.
      - rewrite EM in RM. unfold SYNC in RM. lia. }
    destruct HCK as (CK1 & CK2 & CK3).
    pose proof (iout_slice_bytes _ _ _ _ _ (ir_put r - o) o OUT ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BY.
    assert (LSL : Z.of_nat (length (map (Z_to_bv 8) (arr_slice (ic_outbuf c) (ir_put r - o) o))) = o).
    { rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length. lia. }
    replace (o =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    assert (EV : UPDATE_CHECK_bytes (s_rest s r) (is_check (s_rest s r)) (arr_slice (ic_outbuf (c_rest c r)) (ic_next_out (c_rest c r) - o) o)
                 = adler32_z_spec (is_check s) (il_NO (ix_L X) + (ir_put r - o)) (map (Z_to_bv 8) (arr_slice (ic_outbuf c) (ir_put r - o) o))).
    { unfold UPDATE_CHECK_bytes, s_rest, c_rest. ired. rewrite Pf0. cbn [Z.eqb negb]. unfold iadler32_upd.
      rewrite (adler32_z_spec_any (is_check s) _ _ (conj CK1 (conj CK2 CK3))) by lia.
      rewrite bZ_slice by (first [lia | intros i Hi; apply POB; lia]). reflexivity. }
    rewrite EV.
    zs. rewrite Pf0. do 7 zs.
    replace (il_NO (ix_L X) + ir_put r <? o) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite xor_guard_sub by lia. cbn [Z.b2z]. change (Z.land (Z.lxor 0 18446744073709551615) 1) with 1.
    gT. gF.
    do 3 zs. replace (il_NO (ix_L X) + ir_put r + - o) with (il_NO (ix_L X) + (ir_put r - o)) by lia. zs.
    assert (E256 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut;
      [ eapply adler32_callG; [lia| lia| rewrite LSL; lia| rewrite LSL; lia| exact BY| eassumption| rewrite E256; exact STK| rewrite E256; lia| rewrite E256; lia
                            | rewrite LSL; lia| rewrite LSL; reflexivity]
      | cbv beta; unfold adler32_postS; rewrite ?E256; post_call usegs mm ] end.
    try clear STK. match goal with H : stk usegs _ (ix_lo X) _ |- _ => rename H into STK end.
    do 4 zs.
    lv_dt.
    itr_groups MUf WMf.
    apply evt_done. eexists. unfold s_rest, c_rest. cbn [fst snd]. eapply ILVT_intro; ired; [ireg .. |].
    apply IMEMLW_of_IMEML. apply IMEML_intro; inorm.
    + eexists _, j0, jf. exact FRM.
    + exact STK.
    + eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm. rewrite !wz_wrap64. close_cells ZS.
    + constructor; inorm; [unfold isA, isA_cells; inorm; rewrite !wz_wrap64; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
    + exact IN.
    + unfold iout. rewrite (iout_bytes_ext _ _ c) by reflexivity. exact OUT.
    + eassumption.
    + exact MU.
    + exact WM.
Qed.
End Leave.

