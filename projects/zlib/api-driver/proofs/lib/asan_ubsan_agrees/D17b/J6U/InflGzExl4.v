(*        (E12,           ): EXLEN's header-crc tail (inflate + 0x1470 .. + 0x1538 .. crc32 .. + 0x1564 .. + 0x1404 ..
   + 0x14b0 .. + 0x14b8): length := hold, hold's two low bytes at sp + 148 / 149 (the frame hole, InflGzLib),
   crc32(check, sp + 148, 2), check := the result, INITBITS, mode := EXTRA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_Check1 Callee6c InflGzChk InflGzHcrc2 InflGzLib InflGzExt1 InflGzExl1 InflGzExlM InflGzExl3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require CkZAgree.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section ExlCrc.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6_clear M -> ROM M.
  Hypothesis CRC : crc32_run6j ROM.

  Ltac open_elje HJ :=
    let X := fresh in pose proof HJ as X; unfold ELJE in X;
    destruct X as (HF & G12 & G9 & G22 & G24 & G25); open_fix HF.

  (** + 0x1470 .. the crc32 call: length := hold, hold's two bytes at sp + 148 / 149 *)
  Definition ECALL (r : iregs) (s : inflate_state) (R : bvmap 5 word) : Prop :=
    getr R 1 = zw (addr! (AddrU.f_inflate + 0x1558)) /\ getr R 2 = zw (cv_sp v - 256) /\ getr R 10 = zw (is_check s)
    /\ getr R 11 = zw (cv_sp v - 256 + 148) /\ getr R 12 = zw 2
    /\ getr R 8 = zw (cv_S v) /\ getr R 18 = zw (cv_ZP v) /\ getr R 23 = zw (ir_have r) /\ getr R 9 = zw (cv_P0 v + ir_put r)
    /\ getr R 26 = zw (cv_I0 v + ir_next r) /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4.

  Lemma exl_tc_call : forall s c r R M,
    hcrc_on s = true -> cv_hd v = 0 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> ELJE v (is_flags s mod 2 ^ 32) c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 AddrU.f_crc32)
           (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r)))
              (zw (cv_sp v - 256 + 148)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 256 + 149)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8))) s6u_rom)
      /\ ECALL r s R1.
  Proof.
    intros s c r R M Hon Hhd Hwr Hck HM RI HJ. open_elje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6_check_h _ _ _ _ Msc) as C32.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    unfold hcrc_on in Hon. apply andb_prop in Hon. destruct Hon as [F1 W1].
    apply Bool.negb_true_iff, Z.eqb_neq in F1. apply Bool.negb_true_iff, Z.eqb_neq in W1.
    assert (F1' : Z.land (is_flags s mod 2 ^ 32) 512 <> 0) by (rewrite land_mod32_m by lia; exact F1).
    arm_symexP elje_pins ilS 24%nat [true; false; true; true] [RVal (ELit 0); RVal (EVar 46%nat); RVal (EVar 47%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 8); (47%nat, 2 ^ 64)] v r [is_flags s mod 2 ^ 32; is_wrap s; is_check s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "ETC LEFT" G end.
    exists R1. split; [by_run Hms1|].
    unfold ECALL. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; reflexivity end
            | match goal with |- ?GG => idtac "ETC CLOSE LEFT" GG end ].
  Qed.
  (** the memory at the crc32 call *)
  Definition exl_mb (M : word -> option byte) (h : Z) : word -> option byte :=
    wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 h)) (zw (cv_sp v - 256 + 148)) (Z_to_le_bytes 1 h))
      (zw (cv_sp v - 256 + 149)) (Z_to_le_bytes 1 (h / 2 ^ 8)).
  Definition exl_crc2 (s : inflate_state) (h : Z) : Z := icrc32_upd (is_check s) [wrap8 h; wrap8 (Z.shiftr h 8)].

  (** the crc32 call, to its return at + 0x1564 *)
  Lemma exl_tc_crc : forall s c r R1 M,
    0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> ECALL r s R1 ->
    exists R2 mem3,
      msteps s6u_segs (mkst R1 (Z_to_bv 64 AddrU.f_crc32) (exl_mb M (ir_hold r)) s6u_rom)
        (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1558))) mem3 s6u_rom)
      /\ getr R2 10 = zw (exl_crc2 s (ir_hold r)) /\ getr R2 2 = zw (cv_sp v - 256)
      /\ getr R2 8 = zw (cv_S v) /\ getr R2 18 = zw (cv_ZP v) /\ getr R2 23 = zw (ir_have r) /\ getr R2 9 = zw (cv_P0 v + ir_put r)
      /\ getr R2 26 = zw (cv_I0 v + ir_next r) /\ getr R2 3 = getr (cv_R0 v) 3 /\ getr R2 4 = getr (cv_R0 v) 4
      /\ LMEM v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3 /\ RETC v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3
      /\ MFRAME v (ir_put r) (ir_put r) M mem3 /\ 0 <= exl_crc2 s (ir_hold r) < 2 ^ 32.
  Proof.
    intros s c r R1 M Hck HM HRC RI HC.
    destruct HC as (A1 & A2 & A10 & A11 & A12 & Q27 & Q8 & Q24 & Q9 & Q25 & Q3 & Q4).
    open_ictx C. pose proof HM as HM0. open_lmem HM0. open_rinv RI. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    set (Ma := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))).
    set (Mb := exl_mb M (ir_hold r)).
    set (L := wrap32 (ir_hold r)).
    assert (HMa : LMEM v (mkW (iset_length s L) c r) Ma)
      by abstract (unfold Ma; rewrite exl_le4_wrap32;
        apply (LMEM_store_scalar v C s c r _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity];
        apply (is6_upd_length_h M (cv_S v) _ s L (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]).
    assert (HRCa : RETC v (mkW (iset_length s L) c r) Ma) by abstract (unfold Ma; retc_tower C HRC).
    assert (AGb : agree_out (HOLE v) Ma Mb)
      by abstract (unfold Mb, exl_mb; fold Ma; apply (hole_wbytes v C); [apply (hole_wbytes v C); [apply agree_out_refl | lia | cbn; lia] | lia | cbn; lia]).
    assert (Gb : forall x, Ma x <> None -> Mb x <> None) by abstract (intros x Hx; unfold Mb, exl_mb; fold Ma; apply wbytes_grows; apply wbytes_grows; exact Hx).
    pose proof (LMEM_agree_hole v C _ c r Ma Mb HMa Hput AGb Gb) as HMb.
    pose proof (RETC_agree_hole v C (mkW (iset_length s L) c r) Ma Mb HRCa AGb) as HRCb.
    pose proof (lm_rod _ _ _ HMb) as Mrodb. pose proof (lm_map_f _ _ _ HMb) as Mmapb. unfold mapped, INF_FRAME, INF_SCRATCH in Mmapb.
    assert (D0 : cell s6u_segs Mb (cv_sp v - 256 + 148) 1 (ir_hold r))
      by abstract (unfold Mb, exl_mb; apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia | cbn; lia | cbn; lia]).
    assert (D1 : cell s6u_segs Mb (cv_sp v - 256 + 148 + 1) 1 (ir_hold r / 2 ^ 8))
      by abstract (replace (cv_sp v - 256 + 148 + 1) with (cv_sp v - 256 + 149) by lia; unfold Mb, exl_mb; apply cell_write_same; lia).
    pose proof (rdn2_cells Mb (cv_sp v - 256 + 148) (ir_hold r) (ir_hold r / 2 ^ 8) ltac:(lia) ltac:(lia) D0 D1) as Hrdn.
    remember (Z_to_le_bytes 1 (ir_hold r) ++ Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)) as d eqn:Ed in Hrdn.
    assert (Hlen : length d = 2%nat) by abstract (rewrite Ed; reflexivity).
    rewrite <- Hlen in Hrdn.
    destruct (CRC Mb R1 (is_check s) (cv_sp v - 256 + 148) d (cv_sp v - 256) (zw (addr! (AddrU.f_inflate + 0x1558))) Hrdn
                ltac:(clear - Hck; lia) ltac:(clear - Csp; lia) ltac:(rewrite Hlen; clear - Csp; cbn; lia) ltac:(rewrite Hlen; cbn; lia)
                ltac:(unfold CRC_FR6J; clear - Csp; lia) ltac:(clear - Csp; lia))
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { abstract (intros x Hx; apply Mmapb; unfold CRC_FR6J in Hx; clear - Hx; lia). }
    { abstract (intros _; right; lia). }
    { abstract (apply ROMok; exact Mrodb). }
    { abstract (apply ret_ok_lit; [lia | reflexivity]). }
    { abstract (exact A1). }
    { abstract (exact A2). }
    { abstract (exact A10). }
    { abstract (change (reg_get R1 11) with (getr R1 11); rewrite A11; reflexivity). }
    { abstract (change (reg_get R1 12) with (getr R1 12); rewrite A12, Hlen; reflexivity). }
    assert (Hbm : Forall (fun b => 0 <= b < 256) (map bv_unsigned d))
      by abstract (apply Forall_forall; intros b Hb; apply in_map_iff in Hb; destruct Hb as (y & <- & _);
        pose proof (bv_unsigned_in_range _ y) as Ry; unfold bv_modulus in Ry; change (2 ^ Z.of_N 8) with 256 in Ry; exact Ry).
    assert (EC0 : CkModel.crc32_z_model (cv_sp v - 256 + 148) (is_check s) (map bv_unsigned d) = icrc32_upd (is_check s) (map bv_unsigned d))
      by abstract (rewrite CkZAgree.crc32_z_agree by exact Hbm; reflexivity).
    assert (EC : CkModel.crc32_z_model (cv_sp v - 256 + 148) (is_check s) (map bv_unsigned d) = exl_crc2 s (ir_hold r))
      by abstract (rewrite EC0; unfold exl_crc2; f_equal; rewrite Ed, bytes2_val, !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.wrap8_mod, Z.shiftr_div_pow2 by lia; reflexivity).
    assert (HA32 : 0 <= exl_crc2 s (ir_hold r) < 2 ^ 32) by abstract (rewrite <- EC, EC0; apply icrc32_upd_range32; exact Hbm).
    rewrite EC in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) Mb mem3)
      by abstract (eapply agree_out_weaken; [exact AG|]; intros x Hx; unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6J in *; cbn in Hx |- *; clear - Hx; lia).
    assert (HFa : MFRAME v (ir_put r) (ir_put r) M Ma)
      by abstract (unfold Ma; apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
    pose proof (MFRAME_of_hole v C (ir_put r) Ma Mb AGb Gb) as HFb.
    assert (HFc : MFRAME v (ir_put r) (ir_put r) Mb mem3)
      by abstract (split; [lia|]; split; [exact Hgrow|];
        intros x N1 N2 N3 N4; rewrite (AG x) by (unfold in_franges, CRC_FR6J, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity).
    exists R2, mem3. split; [exact Hms2|]. split; [exact B10|]. split; [exact B2|].
    split; [rewrite (Hfr2 (8%bv : reg) eq_refl); exact Q27|]. split; [rewrite (Hfr2 (18%bv : reg) eq_refl); exact Q8|].
    split; [rewrite (Hfr2 (23%bv : reg) eq_refl); exact Q24|]. split; [rewrite (Hfr2 (9%bv : reg) eq_refl); exact Q9|].
    split; [rewrite (Hfr2 (26%bv : reg) eq_refl); exact Q25|]. split; [rewrite (Hfr2 (3%bv : reg) eq_refl); exact Q3|].
    split; [rewrite (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
    split; [exact (LMEM_agree_scratch v C (iset_length s L) c r Mb mem3 HMb Hput AG' Hgrow)|].
    split; [exact (RETC_agree_scratch v C (mkW (iset_length s L) c r) Mb mem3 HRCb AG')|].
    split; [exact (MFRAME_trans v _ _ _ _ _ _ (MFRAME_trans v _ _ _ _ _ _ HFa HFb) HFc) | exact HA32].
  Qed.
  (** + 0x1564 .. + 0x14b8: ra := 16209, INITBITS, check := the result, a1 := flush, a3 := s0, mode := EXTRA *)
  Lemma exl_tc_post : forall s c r R2 mem3 A,
    LMEM v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3 -> RINV (cv_NI v) (cv_NO v) r -> 0 <= A < 2 ^ 32 ->
    getr R2 10 = zw A -> getr R2 2 = zw (cv_sp v - 256) ->
    getr R2 8 = zw (cv_S v) -> getr R2 18 = zw (cv_ZP v) -> getr R2 23 = zw (ir_have r) -> getr R2 9 = zw (cv_P0 v + ir_put r) ->
    getr R2 26 = zw (cv_I0 v + ir_next r) -> getr R2 3 = getr (cv_R0 v) 3 -> getr R2 4 = getr (cv_R0 v) 4 ->
    exists R3,
      msteps s6u_segs (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1558))) mem3 s6u_rom)
        (mkst R3 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac)))
           (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) s6u_rom)
      /\ LFIX v R3 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R3.
  Proof.
    intros s c r R2 mem3 A HM3 RI HA B10 B2 P27 P8 P24 P9 P25 P3 P4.
    open_ictx C. pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. open_rinv RI. unfold mapped in *.
    arm_symexP [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (10, EVar 45%nat);
                (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (26, EAdd (EVar 43%nat) (EVar 44%nat))]
      ilS 14%nat (@nil bool) [RVal (ELit 16209); RVal (EVar 35%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [A] NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1558))) mem3 s6u_rom) R3 HR3 Hfr3 Hms3.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "ETP LEFT" G end.
    exists R3. split; [by_run Hms3|]. split.
    { unfold LFIX, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
        first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
              | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR3 n as G; rewrite G; reflexivity end
              | match goal with |- ?GG => idtac "ETP LFIX LEFT" GG end ]. }
    unfold LVARS; cbn [w_r]. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR3 n as G; rewrite G; reflexivity end
            | match goal with |- ?GG => idtac "ETP LVARS LEFT" GG end ].
  Qed.
  (** the two stores after the call (check := A, mode := EXTRA), generic over the stored values: the kernel never sees
      a concrete crc *)
  Lemma exl_tail_mem : forall Y A c r M mem3,
    0 <= A < 2 ^ 32 -> RINV (cv_NI v) (cv_NO v) r ->
    LMEM v (mkW Y c r) mem3 -> RETC v (mkW Y c r) mem3 -> MFRAME v (ir_put r) (ir_put r) M mem3 ->
    LMEM v (mkW (iset_mode (iset_check Y A) EXTRA) c (irset_bits (irset_hold r 0) 0))
      (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185))
    /\ RETC v (mkW (iset_mode (iset_check Y A) EXTRA) c (irset_bits (irset_hold r 0) 0))
      (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185))
    /\ MFRAME v (ir_put r) (ir_put r) M
      (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)).
  Proof.
    intros Y A c r M mem3 HA RI HM3 HRC3 HF3.
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (HMc : LMEM v (mkW (iset_check Y A) c r) (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A))).
    { apply (LMEM_store_scalar v C Y c r _ mem3 40 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_check_h mem3 (cv_S v) _ Y A (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HMd : LMEM v (mkW (iset_mode (iset_check Y A) EXTRA) c r)
                    (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185))).
    { apply (LMEM_store_scalar v C (iset_check Y A) c r _ _ 8 _ HMc); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_mode_h _ (cv_S v) _ (iset_check Y A) EXTRA (lm_sc _ _ _ HMc)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [apply (LMEM_regs v _ c r c _ _ HMd); reflexivity|].
    split; [apply (RETC_regs v (mkW Y c r)); [retc_tower C HRC3 | reflexivity]|].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF3 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.
  Lemma el_s1_on : forall s h, hcrc_on s = true -> el_s1 s h = iset_check (iset_length s (wrap32 h)) (exl_crc2 s h).
  Proof.
    intros s h Hon. unfold el_s1, exl_crc2. rewrite Hon.
    assert (E : is_check (iset_length s (wrap32 h)) = is_check s) by reflexivity.
    rewrite E. reflexivity.
  Qed.
  (** the three runs, joined *)
  Lemma exl_tail_run : forall s c r R M,
    hcrc_on s = true -> cv_hd v = 0 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r ->
    ELJE v (is_flags s mod 2 ^ 32) c r R ->
    exists R3 mem3,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom)
        (mkst R3 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac)))
           (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 (exl_crc2 s (ir_hold r)))) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) s6u_rom)
      /\ LFIX v R3 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R3
      /\ LMEM v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3 /\ RETC v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3
      /\ MFRAME v (ir_put r) (ir_put r) M mem3 /\ 0 <= exl_crc2 s (ir_hold r) < 2 ^ 32.
  Proof.
    intros s c r R M Hon Hhd Hwr Hck HM HRC RI HJ.
    destruct (exl_tc_call s c r R M Hon Hhd Hwr Hck HM RI HJ) as (R1 & Hms1 & HC).
    change (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r)))
              (zw (cv_sp v - 256 + 148)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 256 + 149)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)))
      with (exl_mb M (ir_hold r)) in Hms1.
    destruct (exl_tc_crc s c r R1 M Hck HM HRC RI HC) as (R2 & mem3 & Hms2 & B10 & B2 & P27 & P8 & P24 & P9 & P25 & P3 & P4 & HM3 & HRC3 & HF3 & HA).
    destruct (exl_tc_post s c r R2 mem3 _ HM3 RI HA B10 B2 P27 P8 P24 P9 P25 P3 P4) as (R3 & Hms3 & HF & HV).
    exists R3, mem3. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
    split; [exact HF|]. split; [exact HV|]. split; [exact HM3|]. split; [exact HRC3|]. split; [exact HF3|]. exact HA.
  Qed.
  Lemma exl_tail_crc : forall s c r R M,
    hcrc_on s = true -> cv_hd v = 0 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ELJE v (is_flags s mod 2 ^ 32) c r R ->
    exists R1 M1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac))) M1 s6u_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R1
      /\ LMEM v (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0)) M1
      /\ RETC v (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0)) M1
      /\ MFRAME v (ir_put r) (ir_put r) M M1 /\ 0 <= is_check (el_s1 s (ir_hold r)) < 2 ^ 64.
  Proof.
    intros s c r R M Hon Hhd Hwr Hck HM HRC RI CI HJ.
    destruct (exl_tail_run s c r R M Hon Hhd Hwr Hck HM HRC RI HJ) as (R3 & mem3 & Hms & HF & HV & HM3 & HRC3 & HF3 & HA).
    destruct (exl_tail_mem _ _ c r M mem3 HA RI HM3 HRC3 HF3) as (HMd & HRCd & HFd).
    rewrite (el_s1_on s (ir_hold r) Hon).
    exists R3, (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 (exl_crc2 s (ir_hold r)))) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)).
    split; [exact Hms|]. split; [exact HF|]. split; [exact HV|]. split; [exact HMd|]. split; [exact HRCd|]. split; [exact HFd|].
    assert (E : is_check (iset_check (iset_length s (wrap32 (ir_hold r))) (exl_crc2 s (ir_hold r))) = exl_crc2 s (ir_hold r)) by reflexivity.
    rewrite E. clear - HA. lia.
  Qed.
End ExlCrc.
End FXG.
