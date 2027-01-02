(*         TRIAL 2026-10-30 (ZI_INFLATE_P converter route): J6S/InflA_Check3 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.   (* P2-A: addr! for the raw walks *)
(* tablify: table AddrEP.v md5 11db04b691a4262eab0cf7f64c3616fe *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun AdlerModel ZChecksum ZChkAdl.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import CalleeAny6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflArmLib6cp InflNeed6p InflA_Check1p InflA_Check2p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Callee6cp.   (* P2-A: crc32_run6pj, the gzip check (       ) *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require InflGzChkp.   (* P2-A (J6U's E12): CHECK on gzip (       ) *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmN6p.   (* P4c: the N-forms *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Lemma arm_CHECK_leave : forall s c r w1,
  (is_wrap s = 5 \/ is_wrap s = 1) -> NEEDBITS 32 (mkW s c r) = ALeave w1 -> arm_CHECK (mkW s c r) = ALeave w1.
Proof.
  intros s c r w1 Hw HN. unfold arm_CHECK. mstep1 (@gs_eq inflate_state). rewrite (wrap15_eqb0 _ Hw). change (negb false) with true. cbv iota.
  rewrite abind_run. rewrite abind_run, HN. reflexivity.
Qed.

(** P2-A (J6U's E10): raw inflate (wrap 0): LENGTH and CHECK skip (inflate.c `if (state->wrap ...)`) *)
Lemma arm_LENGTH_raw : forall s c r, is_wrap s = 0 ->
  arm_LENGTH (mkW s c r) = ALeave (mkW (iset_mode s DONE) c (irset_ret r Z_STREAM_END)).
Proof.
  intros s c r Hw. unfold arm_LENGTH. mstep1 (@gs_eq inflate_state). rewrite Hw. change (negb (0 =? 0) && negb (is_flags s =? 0)) with false.
  mstep1 (@aret_eq bool). mstep1 set_mode_eq. unfold arm_DONE. mstep1 ur_eq. rewrite aleave_eq. reflexivity.
Qed.

Lemma arm_CHECK_raw : forall s c r, is_wrap s = 0 ->
  arm_CHECK (mkW s c r) = ALeave (mkW (iset_mode s DONE) c (irset_ret r Z_STREAM_END)).
Proof.
  intros s c r Hw. unfold arm_CHECK. mstep1 (@gs_eq inflate_state). rewrite Hw. change (negb (0 =? 0)) with false. cbv iota.
  mstep1 (@aret_eq bool). mstep1 set_mode_eq.
  rewrite arm_LENGTH_raw by (destruct s; exact Hw).
  replace (iset_mode (iset_mode s LENGTH) DONE) with (iset_mode s DONE) by (destruct s; reflexivity). reflexivity.
Qed.

(* the raw walks run through +0x1058 (an arm_stops entry) to the leave in one piece *)
Definition ilRaw : cfg := CFG [] [] arm_rets [pc6p_ret; pc6p_leave] [].

Section CheckRaw.
  Variable v : icv.
  Hypothesis C : ictx v.

  (** LENGTH on wrap 0 (P: +0x42c -> +0x1058 -> +0x1d40 -> +0x1d50 -> pc6p_leave): mode := DONE, ret := Z_STREAM_END *)
  Lemma length_raw : forall s c r R M,
    is_mode s = LENGTH -> is_wrap s = 0 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x42c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc6p_leave) M' s6p_rom)
      /\ arm_post v (mkW s c r) M (ALeave (mkW (iset_mode s DONE) c (irset_ret r Z_STREAM_END))) R' M' pc6p_leave.
  Proof.
    intros s c r R M Hmode Hw0 HM HRC HX HF HV RI CI.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_fix HF. open_vars HV. open_rinv RI. open_cinv CI. open_frame Mfr.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. rewrite Hw0 in C16.
    arm_symex ilRaw 16%nat [true] [RVal (ELit 0)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x42c))) M s6p_rom) R' HR' Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LRAW LEFT" G end.
    set (M1 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16208)) in *.
    set (r' := irset_ret r Z_STREAM_END).
    assert (HM1 : LMEM v (mkW (iset_mode s DONE) c r') M1).
    { apply (LMEM_regs v (iset_mode s DONE) c r c r'); [| subst r'; reflexivity ..].
      apply (LMEM_store_scalar v C s c r _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M (cv_S v) _ s DONE Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    exists R', M1. split; [subst M1; by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split.
    2:{ subst M1 r'. cbn [ir_put irset_ret]. apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
    split; [exact HM1|]. split.
    { apply (LX_step0 v s c r _ c r' HX NH NB); subst r'; try reflexivity; [live_mode_tac | cbn; unfold Z_STREAM_END; lia | exact Xmsg | bk_side]. }
    split; [apply same_blocks_mode|].
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. subst r'. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_ret irset_ret].
    repeat match goal with |- _ /\ _ => split end;
      first [ assumption
            | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR' n as G; rewrite G; first [reflexivity | assumption | f_equal; lia] end
            | match goal with |- ?G => idtac "LRAW LEAVE LEFT" G end ].
  Qed.

  (** CHECK on wrap 0 (P: +0x3d0 -> +0x1050 mode LENGTH -> +0x1058 -> +0x1d40 -> +0x1d50 mode DONE -> pc6p_leave) *)
  Lemma check_raw : forall s c r R M,
    is_mode s = CHECK -> is_wrap s = 0 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x3d0))) M s6p_rom) (mkst R' (Z_to_bv 64 pc6p_leave) M' s6p_rom)
      /\ arm_post v (mkW s c r) M (ALeave (mkW (iset_mode s DONE) c (irset_ret r Z_STREAM_END))) R' M' pc6p_leave.
  Proof.
    intros s c r R M Hmode Hw0 HM HRC HX HF HV RI CI.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_fix HF. open_vars HV. open_rinv RI. open_cinv CI. open_frame Mfr.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. rewrite Hw0 in C16.
    arm_symex ilRaw 20%nat [true; true] [RVal (ELit 0)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x3d0))) M s6p_rom) R' HR' Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "CRAW LEFT" G end.
    set (M1 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16207)) in *.
    set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16208)) in *.
    set (r' := irset_ret r Z_STREAM_END).
    assert (HM1 : LMEM v (mkW (iset_mode s LENGTH) c r) M1).
    { apply (LMEM_store_scalar v C s c r _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M (cv_S v) _ s LENGTH Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM2 : LMEM v (mkW (iset_mode s DONE) c r') M2).
    { apply (LMEM_regs v (iset_mode s DONE) c r c r'); [| subst r'; reflexivity ..].
      replace (iset_mode s DONE) with (iset_mode (iset_mode s LENGTH) DONE) by (destruct s; reflexivity).
      apply (LMEM_store_scalar v C (iset_mode s LENGTH) c r _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M1 (cv_S v) _ (iset_mode s LENGTH) DONE (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    exists R', M2. split; [subst M2 M1; by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split.
    2:{ subst M2 M1 r'. cbn [ir_put irset_ret].
        apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
    split; [exact HM2|]. split.
    { apply (LX_step0 v s c r _ c r' HX NH NB); subst r'; try reflexivity; [live_mode_tac | cbn; unfold Z_STREAM_END; lia | exact Xmsg | bk_side]. }
    split; [apply same_blocks_mode|].
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. subst r'. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_ret irset_ret].
    repeat match goal with |- _ /\ _ => split end;
      first [ assumption
            | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR' n as G; rewrite G; first [reflexivity | assumption | f_equal; lia] end
            | match goal with |- ?G => idtac "CRAW LEAVE LEFT" G end ].
  Qed.
End CheckRaw.

Lemma sr_total : forall s, SRNGq s -> 0 <= is_total s < 2 ^ 64.
Proof. intros s H. do 7 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.
Lemma sr_check : forall s, SRNGq s -> 0 <= is_check s < 2 ^ 64.
Proof. intros s H. do 6 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.

Section ArmCHECK.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis ADLER : adler32_any_run6p ROM.
  Hypothesis CRC : Callee6cp.crc32_run6pj ROM.   (* P2-A (J6U's E12): the gzip check *)

  Theorem arm_CHECK_sim : arm_stmtN CHECK.   (* P4c: the N-form *)
  Proof.
    intros v w R M (HN4 & _) C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode. cbn [w_r] in HN4.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_ref (cv_flush v) CHECK) with arm_CHECK.
    destruct HE as (HM & HRC & HX & (HF & HV & G8)).
    arm_begin C HM HRC HX HF HV HP.
    destruct Xwrap as [[Xw15 | (Xw0 & Xwb8)] | Xwg].
    3:{ (* P2-A (J6U's E12): gzip / auto-detect (       's InflGzChkp) *)
        assert (Hw8 : 0 < is_wrap s < 8) by (clear - Xwg; destruct Xwg as [E|[E|[E|E]]]; rewrite E; lia).
        assert (Hw0 : is_wrap s <> 0) by (clear - Hw8; lia).
        assert (Hflr : - 2 ^ 31 <= is_flags s < 2 ^ 31)
          by (destruct Xflags as [F0 | [(F1 & _ & _) | [(F1 & _) | (_ & Fg)]]]; [rewrite F0; clear; lia | rewrite F1; clear; lia | rewrite F1; clear; lia | exact Fg]).
        pose proof (sr_total s SR) as Htot. pose proof (sr_check s SR) as Hck.
        pose proof (check_need v C s c r R M Hw8 HM HRC HF HV RI CI HN4) as HN.
        destruct (NEEDBITS 32 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
        - destruct HN as (r1 & R1 & -> & Hms1 & HJE & RI1 & S5 & Hb32).
          destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
          assert (Ho : 0 <= ir_out r1 - ir_left r1 < 2 ^ 32) by (pose proof RI1 as X; unfold RINV in X; clear - X CP0; lia).
          assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
          assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
          assert (HX1 : LX v (mkW s c r1)).
          { apply (LX_step v s c r s c r1 HX); try reflexivity; [exact Xlive | | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
            right; right; right. split; [exact Xwg | exact Hflr]. }
          rewrite (InflGzChkp.arm_CHECK_runG s c r c r1 Hw0 EN Ho).
          destruct (InflGzChkp.checkG_B_sim v C ROM ROMok ADLER CRC s c r1 R1 M Hmode Xwg Hflr Hck Htot (conj (proj1 Cto) (proj2 Cto)) HM1 HRC1 HX1 HJE RI1 CI
                      ltac:(pose proof (NEEDBITS_next _ _ _ _ _ _ EN) as Nx; cbn [w_r] in Nx; lia))
            as (R' & M' & pc' & Hms2 & HPOST).
          exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
          apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
        - destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
          destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
          rewrite (InflGzChkp.arm_CHECK_leaveG s c r _ Hw0 EN).
          exists R1, M, pc6p_leave. split; [exact Hms1|].
          cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
          split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
          split; [| split; [apply same_blocks_refl | exact HL1]].
          apply (LX_step v s c r s c r1 HX); try reflexivity; [exact Xlive | | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
          right; right; right. split; [exact Xwg | exact Hflr]. }
    2:{ (* P2-A (J6U's E10): raw *) rewrite (arm_CHECK_raw s c r Xw0).
        destruct (check_raw v C s c r R M Hmode Xw0 HM HRC HX HF HV RI CI) as (R' & M' & H1 & H2). exists R', M', pc6p_leave. split; [exact H1 | exact H2]. }
    assert (Hf : is_flags s = 0) by (destruct Xflags as [X0 | [(_ & XM & _) | [(_ & Xr0) | (Xg & _)]]];
      [exact X0 | exfalso; rewrite Hmode in XM; destruct XM as [E|E]; cbv in E; discriminate | exfalso; destruct Xw15 as [E|E]; rewrite E in Xr0; discriminate Xr0
      | exfalso; clear - Xw15 Xg; lia]).
    pose proof (sr_total s SR) as Htot.
    pose proof (check_need v C s c r R M ltac:(destruct Xw15 as [E|E]; rewrite E; clear; lia) HM HRC HF HV RI CI HN4) as HN.
    destruct (NEEDBITS 32 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
    - destruct HN as (r1 & R1 & -> & Hms1 & HJE & RI1 & S5 & Hb32).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      assert (Ho : 0 <= ir_out r1 - ir_left r1 < 2 ^ 32) by (pose proof RI1 as X; unfold RINV in X; clear - X CP0; lia).
      assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
      assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
      assert (HX1 : LX v (mkW s c r1)).
      { apply (LX_step v s c r s c r1 HX); try reflexivity; [exact Xlive | left; exact Hf | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]. }
      destruct Xw15 as [Hw5 | Hw1].
      + pose proof (sr_check s SR) as Hck.
        rewrite (arm_CHECK_run s c r c r1 Hw5 Hf EN Ho). rewrite Hw5 in HJE.
        destruct (check_B_sim v C ROM ROMok ADLER s c r1 R1 M Hmode Hw5 Hf Hck Htot (conj (proj1 Cto) (proj2 Cto)) HM1 HRC1 HX1 HJE RI1 CI Hb32) as (R' & M' & pc' & Hms2 & HPOST).
        exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
        apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
      + rewrite (arm_CHECK_run1 s c r c r1 Hw1 Hf EN Ho). rewrite Hw1 in HJE.
        destruct (check_B1_sim v C s c r1 R1 M Hmode Hw1 Hf Htot (conj (proj1 Cto) (proj2 Cto)) HM1 HRC1 HX1 HJE RI1 CI Hb32) as (R' & M' & pc' & Hms2 & HPOST).
        exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
        apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
    - destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (arm_CHECK_leave s c r _ Xw15 EN).
      exists R1, M, pc6p_leave. split; [exact Hms1|].
      cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
      split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
      split; [| split; [apply same_blocks_refl | exact HL1]].
      apply (LX_step v s c r s c r1 HX); try reflexivity; [exact Xlive | left; exact Hf | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.
End ArmCHECK.
End FXG.
