(*         TWIN-ONLY (P2-C, 2026-10-30, for        's P2-D re-cut):        's rename draft on P's HCRC walks (entry + 0x1350, the whole LFIX;                         ). *)
(* symoff: moved to the 1.4 link (zl14-85kb) *)
(*         P2-D 2026-10-30: the plain-image (P) twin of J6U/InflGzHcrc3.v (md5 87a0a89d), by rename (                  --pname --mod FlGen6u=J6P.FlGen6p --mod FlInf6u=J6P.FlInf6p --mod IS6=DP.Zi.IS6P --mod InfcClPinvU=J6P.InfcClPinvP --mod InfcLlU=J6P.InfcLlP --mod InffastClPinvU=J6P.InffastClPinvP). NEW. *)
(*        (E12, 2026-10-30): the HCRC arm (inflate + 0x19ac on U, + 0x1350 on P). Model: FHCRC clear -> check := strm->adler := crc32(0, NULL, 0)
   = 0, mode := TYPE; FHCRC set -> NEEDBITS(16), then the header-crc compare when wrap & 4 (mismatch: BAD), else INITBITS
   and the same reset. The walks are InflGzHcrc1 (the NEEDBITS loop) and InflGzHcrc2 (the body and the skip path). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun InflateInvC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflGzHcrc1p InflGzHcrc2p Callee6cp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmN6p.   (* P4c: the N-forms *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** the model *)
Lemma arm_HCRC_skip_run : forall s c r, Z.land (is_flags s) 512 = 0 ->
  arm_HCRC (mkW s c r) = ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r).
Proof.
  intros s c r Hf. unfold arm_HCRC. mstep1 (@gs_eq inflate_state). rewrite Hf. cbn [Z.eqb negb].
  rewrite abind_run, aret_eq. cbv beta iota. mstep1 set_adler_check_eq. apply set_mode_eq.
Qed.

Lemma arm_HCRC_ok_run : forall s c r r1, Z.land (is_flags s) 512 <> 0 ->
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  (Z.land (is_wrap s) 4 = 0 \/ ir_hold r1 = Z.land (is_check s) 65535) ->
  arm_HCRC (mkW s c r)
  = ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros s c r r1 Hf HN Hok. unfold arm_HCRC. mstep1 (@gs_eq inflate_state).
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, HN. cbv beta iota. mstep1 HOLD_eq. mstep1 (@gs_eq inflate_state).
  assert (Hc : negb (Z.land (is_wrap s) 4 =? 0) && negb (ir_hold r1 =? Z.land (is_check s) 65535) = false).
  { destruct Hok as [E | E]; [rewrite E; reflexivity | rewrite E, Z.eqb_refl; apply Bool.andb_false_r]. }
  rewrite Hc. cbv beta iota.
  mstep1 INITBITS_eq. rewrite aret_eq. cbv beta iota. mstep1 set_adler_check_eq. apply set_mode_eq.
Qed.

Lemma arm_HCRC_bad_run : forall s c r r1, Z.land (is_flags s) 512 <> 0 ->
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  Z.land (is_wrap s) 4 <> 0 -> ir_hold r1 <> Z.land (is_check s) 65535 ->
  arm_HCRC (mkW s c r) = ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1).
Proof.
  intros s c r r1 Hf HN Hw Hk. unfold arm_HCRC. mstep1 (@gs_eq inflate_state).
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, HN. cbv beta iota. mstep1 HOLD_eq. mstep1 (@gs_eq inflate_state).
  rewrite (proj2 (Z.eqb_neq _ _) Hw), (proj2 (Z.eqb_neq _ _) Hk). cbn [negb andb].
  mstep1 go_bad_eq. rewrite aret_eq. cbv beta iota. reflexivity.
Qed.

Lemma arm_HCRC_leave : forall s c r w1, Z.land (is_flags s) 512 <> 0 ->
  NEEDBITS 16 (mkW s c r) = ALeave w1 -> arm_HCRC (mkW s c r) = ALeave w1.
Proof.
  intros s c r w1 Hf HN. unfold arm_HCRC. mstep1 (@gs_eq inflate_state).
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, HN. reflexivity.
Qed.

(** the binary reads flags as a 32-bit word *)
Lemma land512_mod32 : forall a, Z.land (a mod 2 ^ 32) 512 = Z.land a 512.
Proof. intros a. rewrite <- (Z.land_ones a 32) by lia. rewrite <- Z.land_assoc. reflexivity. Qed.

Lemma hc_sr_head : forall s, SRNGq s -> is_head s = 0.
Proof. intros s H. do 30 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.
Lemma hc_sr_check : forall s, SRNGq s -> 0 <= is_check s < 2 ^ 64.
Proof. intros s H. do 6 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.

Section ArmHCRC.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  (** HCRC's code from its entry, with the whole LFIX (P's COMMENT exit reloads 16209 into s3 before + 0x1350) *)
  Lemma hcrc_core : forall v s c r R M, ictx v ->
    is_mode s = HCRC -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1348))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_HCRC (mkW s c r)) R' M' pc'.
  Proof.
    intros v s c r R M C Hmode Hhd Hckr HM HRC HX HF HV RI CI HN4.
    open_lx HX.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [Hf0 | Hf1].
    - (* FHCRC clear *)
      rewrite (arm_HCRC_skip_run s c r Hf0).
      destruct (hcrc_skip_call v C s c r R M Hhd ltac:(rewrite land512_mod32; exact Hf0) HM HF HV RI) as (R1 & Hms1 & HC1).
      destruct (hcrc_tail v C ROM ROMok CRCN s c r R1 M Hmode HM HRC HX RI HC1) as (R' & M' & pc' & Hms2 & HP2).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HP2].
    - pose proof (hcrc_need v C s c r R M ltac:(rewrite land512_mod32; exact Hf1) HM HRC HF HV RI CI HN4) as HN.
      destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
      + destruct HN as (r1 & R1 & -> & Hms1 & HJ1 & RI1 & S5 & Hb16).
        destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
        assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
        assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
        assert (HX1 : LX v (mkW s c r1)).
        { apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]. }
        destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W0 | W1];
          [| destruct (Z.eq_dec (ir_hold r1) (Z.land (is_check s) 65535)) as [K0 | K1]].
        * rewrite (arm_HCRC_ok_run s c r r1 Hf1 EN (or_introl W0)).
          destruct (hcrc_B_ok v C ROM ROMok CRCN s c r1 R1 M Hmode Hhd (or_introl W0) HM1 HRC1 HX1 HJ1 RI1 Hwr Hckr)
            as (R' & M' & pc' & Hms2 & HPOST).
          exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
          apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
        * rewrite (arm_HCRC_ok_run s c r r1 Hf1 EN (or_intror K0)).
          destruct (hcrc_B_ok v C ROM ROMok CRCN s c r1 R1 M Hmode Hhd (or_intror K0) HM1 HRC1 HX1 HJ1 RI1 Hwr Hckr)
            as (R' & M' & pc' & Hms2 & HPOST).
          exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
          apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
        * rewrite (arm_HCRC_bad_run s c r r1 Hf1 EN W1 K1).
          destruct (hcrc_bad_ok v C s c r1 R1 M Hmode W1 K1 HM1 HRC1 HX1 HJ1 RI1 Hwr Hckr) as (R' & M' & pc' & Hms2 & HPOST).
          exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
          apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
      + destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
        destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
        rewrite (arm_HCRC_leave s c r _ Hf1 EN).
        exists R1, M, pc6p_leave. split; [exact Hms1|].
        cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
        split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
        split; [| split; [apply same_blocks_refl | exact HL1]].
        apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.

  Theorem arm_HCRC_sim : arm_stmt0N HCRC.   (* P4c: the N-form *)
  Proof.
    intros v w R M (HN4 & _) HD0 C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode. cbn [w_r] in HN4.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_ref (cv_flush v) HCRC) with arm_HCRC.
    change (arm6p_pc HCRC) with (addr! (AddrP.f_inflate + 0x1348)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (hcrc_core v s c r R M C Hmode HD0 (hc_sr_check s SR) HM HRC HX HF HV RI CI HN4).
  Qed.
End ArmHCRC.
End FXG.
