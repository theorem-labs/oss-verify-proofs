(*         TWIN-ONLY (P2-C,           , for        's P2-D re-cut):        's rename draft with P's crc frame (sp - 224, buffer sp + 116;                        ). *)
(*         P2-D             the plain-image (P) twin of                  (md5         ), by rename (                                FlGen6u=J6P.FlGen6p       FlInf6u=J6P.FlInf6p       IS6=DP.Zi.IS6P       InfcClPinvU=J6P.InfcClPinvP       InfcLlU=J6P.InfcLlP       InffastClPinvU=J6P.InffastClPinvP). NEW. *)
(*        (E12,           ): the header crc call of FLAGS / TIME / OS (CRC2 / CRC4): the caller has written hold's low
   bytes into the frame hole at sp + 116 (InflGzLib.HOLE) and calls crc32(check, sp + 116, n). Generic over the bytes, the
   check and the return address, so the kernel never meets a concrete crc. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6cp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6P Require Import InflGzChk0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzLibp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require CkZAgree.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section GzCrc.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.

  (** the registers at the `jal crc32`: ra, sp, a0 = check, a1 = sp + 116, a2 = n *)
  Definition CCALL (ret ck n : Z) (R : bvmap 5 word) : Prop :=
    getr R 1 = zw ret /\ getr R 2 = zw (cv_sp v - 224) /\ getr R 10 = zw ck /\ getr R 11 = zw (cv_sp v - 224 + 116)
    /\ getr R 12 = zw n.

  Lemma gz_crc_call : forall s c r R1 Ma Mb d ret ck,
    0 <= ck < 2 ^ 64 -> (1 <= length d <= 4)%nat -> ret_ok (zw ret) ->
    LMEM v (mkW s c r) Ma -> RETC v (mkW s c r) Ma -> RINV (cv_NI v) (cv_NO v) r ->
    agree_out (HOLE v) Ma Mb -> (forall x, Ma x <> None -> Mb x <> None) ->
    rdn DPImg.psegs Mb (zw (cv_sp v - 224 + 116)) (length d) = Some d ->
    CCALL ret ck (Z.of_nat (length d)) R1 ->
    exists R2 mem3,
      msteps DPImg.psegs (mkst R1 (Z_to_bv 64 AddrP.f_crc32) Mb s6p_rom) (mkst R2 (Z_to_bv 64 ret) mem3 s6p_rom)
      /\ getr R2 10 = zw (icrc32_upd ck (map bv_unsigned d)) /\ getr R2 2 = zw (cv_sp v - 224)
      /\ (forall q : reg, reg_in q Callee6p.c_clob = false -> getr R2 q = getr R1 q)
      /\ LMEM v (mkW s c r) mem3 /\ RETC v (mkW s c r) mem3 /\ MFRAME v (ir_put r) (ir_put r) Ma mem3
      /\ 0 <= icrc32_upd ck (map bv_unsigned d) < 2 ^ 32.
  Proof.
    intros s c r R1 Ma Mb d ret ck Hck Hlen Hret HMa HRCa RI AGb Gb Hrdn HC.
    destruct HC as (A1 & A2 & A10 & A11 & A12).
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (LMEM_agree_hole v C _ c r Ma Mb HMa Hput AGb Gb) as HMb.
    pose proof (RETC_agree_hole v C (mkW s c r) Ma Mb HRCa AGb) as HRCb.
    pose proof (lm_rod _ _ _ HMb) as Mrodb. pose proof (lm_map_f _ _ _ HMb) as Mmapb. unfold mapped, INF_FRAME, INF_SCRATCH in Mmapb.
    destruct (CRC Mb R1 ck (cv_sp v - 224 + 116) d (cv_sp v - 224) (zw ret) Hrdn
                ltac:(clear - Hck; lia) ltac:(clear - Csp; lia) ltac:(clear - Csp Hlen; lia) ltac:(clear - Hlen; lia)
                ltac:(unfold CRC_FR6pJ; clear - Csp; lia) ltac:(clear - Csp; lia))
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { intros x Hx; apply Mmapb; unfold CRC_FR6pJ in Hx; clear - Hx; lia. }
    { intros _; right; lia. }
    { apply ROMok; exact Mrodb. }
    { exact Hret. }
    { exact A1. }
    { exact A2. }
    { exact A10. }
    { change (reg_get R1 11) with (getr R1 11); rewrite A11; reflexivity. }
    { change (reg_get R1 12) with (getr R1 12); rewrite A12; reflexivity. }
    assert (Hbm : Forall (fun b => 0 <= b < 256) (map bv_unsigned d)).
    { apply Forall_forall; intros b Hb; apply in_map_iff in Hb; destruct Hb as (y & <- & _).
      pose proof (bv_unsigned_in_range _ y) as Ry; unfold bv_modulus in Ry; change (2 ^ Z.of_N 8) with 256 in Ry; exact Ry. }
    assert (EC : CkModel.crc32_z_model (cv_sp v - 224 + 116) ck (map bv_unsigned d) = icrc32_upd ck (map bv_unsigned d))
      by (rewrite CkZAgree.crc32_z_agree by exact Hbm; reflexivity).
    assert (HA32 : 0 <= icrc32_upd ck (map bv_unsigned d) < 2 ^ 32) by (apply icrc32_upd_range32; exact Hbm).
    rewrite EC in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) Mb mem3).
    { eapply agree_out_weaken; [exact AG|]; intros x Hx; unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6pJ in *; cbn in Hx |- *; clear - Hx; lia. }
    pose proof (MFRAME_of_hole v C (ir_put r) Ma Mb AGb Gb) as HFb.
    assert (HFc : MFRAME v (ir_put r) (ir_put r) Mb mem3).
    { split; [lia|]; split; [exact Hgrow|].
      intros x N1 N2 N3 N4; rewrite (AG x) by (unfold in_franges, CRC_FR6pJ, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity. }
    exists R2, mem3. split; [exact Hms2|]. split; [exact B10|]. split; [exact B2|]. split; [exact Hfr2|].
    split; [exact (LMEM_agree_scratch v C s c r Mb mem3 HMb Hput AG' Hgrow)|].
    split; [exact (RETC_agree_scratch v C (mkW s c r) Mb mem3 HRCb AG')|].
    split; [exact (MFRAME_trans v _ _ _ _ _ _ HFb HFc) | exact HA32].
  Qed.

  (** `sd a1, 32(s11)`: check := A *)
  Lemma gz_check_mem : forall s c r M A, RINV (cv_NI v) (cv_NO v) r ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M ->
    LMEM v (mkW (iset_check s A) c r) (wbytes M (zw (cv_S v + 40)) (Z_to_le_bytes 8 A))
    /\ RETC v (mkW (iset_check s A) c r) (wbytes M (zw (cv_S v + 40)) (Z_to_le_bytes 8 A))
    /\ MFRAME v (ir_put r) (ir_put r) M (wbytes M (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)).
  Proof.
    intros s c r M A RI HM HRC.
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    split.
    { apply (LMEM_store_scalar v C s c r _ M 40 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_check_h M (cv_S v) _ s A (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [apply (RETC_regs v (mkW s c r)); [retc_tower C HRC | reflexivity]|].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.

  (** INITBITS, then `sw a4, 8(s11)`: mode := m *)
  Lemma gz_mode_mem : forall s c r M m, RINV (cv_NI v) (cv_NO v) r ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M ->
    LMEM v (mkW (iset_mode s m) c (irset_bits (irset_hold r 0) 0)) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 m))
    /\ RETC v (mkW (iset_mode s m) c (irset_bits (irset_hold r 0) 0)) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 m))
    /\ MFRAME v (ir_put r) (ir_put r) M (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 m)).
  Proof.
    intros s c r M m RI HM HRC.
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    split.
    { apply (LMEM_regs v _ c r c _ _); [| reflexivity ..].
      apply (LMEM_store_scalar v C s c r _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M (cv_S v) _ s m (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [apply (RETC_regs v (mkW s c r)); [retc_tower C HRC | reflexivity]|].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.
End GzCrc.
End FXG.
