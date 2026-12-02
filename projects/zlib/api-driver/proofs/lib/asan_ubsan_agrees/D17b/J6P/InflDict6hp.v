(*         (P2-C,           ): the P twin of                  (      , E11). DICT with a dictionary set (havedict = 1,
   the state inflateSetDictionary leaves) on the dsl plain image. Machine (inflate + 0x488): `lw a1, havedict; bnez`,
   a0 = a1 = a2 = 0, s0 := ra (left), `jal adler32` (P's adler32 null path returns 1 and writes no memory:
   InflA_Head3bp's adler_null6p), back at + 0x4a8: ra := s0, mode := TYPE, check := 1, strm->adler := 1, a0 / a1 / t6 /
   t4 reloaded, into TYPE's code at + 0x4d0 (arm6p_pc TYPE). Model: set_adler_check iadler32_init ;; set_mode TYPE ;;
   arm_TYPE. dict1_core walks to + 0x4d0 and chains into InflA_Type2p.arm_TYPE_sim (pc-inflate's lifted text); its
   pinvc premise comes from InflDict6m. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import L1SymSplitArm6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflA_Head3bp InflA_Type2p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*     (         , step 2 of         's method): open disjunctions hidden from lia over each walk, shown again after it *)
Definition lia_hid_infldict6hp (P : Prop) : Prop := P.
Ltac hide_disj_infldict6hp := repeat match goal with H : ?A \/ ?B |- _ => change (lia_hid_infldict6hp (A \/ B)) in H end.
Ltac unhide_disj_infldict6hp := unfold lia_hid_infldict6hp in *.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the model (verbatim from J6U/InflDict6h): DICT with havedict <> 0 is TYPE's arm on the updated world *)
Lemma arm_DICT_run1 : forall iv flush s c r, is_havedict s <> 0 ->
  arm_DICT iv flush (mkW s c r) = arm_TYPE iv flush (mkW (iset_mode (iset_check s iadler32_init) TYPE) (icset_adler c iadler32_init) r).
Proof.
  intros iv flush s c r Hhd. unfold arm_DICT. mstep1 (@gs_eq inflate_state). rewrite (proj2 (Z.eqb_neq _ _) Hhd). cbv beta iota.
  mstep1 set_adler_check_eq. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_DICTID_run1 : forall iv flush s c r r1, is_havedict s <> 0 ->
  NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_DICTID iv flush (mkW s c r)
  = arm_TYPE iv flush (mkW (iset_mode (iset_check (iset_mode (iset_check s (ZSWAP32 (ir_hold r1))) DICT) iadler32_init) TYPE)
                           (icset_adler (icset_adler c (ZSWAP32 (ir_hold r1))) iadler32_init) (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros iv flush s c r r1 Hhd HN. unfold arm_DICTID. rewrite abind_run, HN. mstep1 HOLD_eq.
  mstep1 set_adler_check_eq. mstep1 INITBITS_eq. mstep1 set_mode_eq.
  rewrite arm_DICT_run1 by (destruct s; exact Hhd). reflexivity.
Qed.

Section DictH.
  Variable v : icv.
  Hypothesis C : ictx v.

  (** the registers at DICT's code (+ 0x488) that its havedict <> 0 path keeps: LFIX less the four it reloads
      (a0 / a1 / t6 / t4), and LVARS *)
  Definition DREGh (r : iregs) (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (cv_sp v - INF_FRAME) /\ getr R 8 = zw (cv_S v) /\ getr R 22 = zw (cv_S v + 168)
    /\ getr R 25 = zw A6P_JTAB /\ getr R 20 = zw 16209
    /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 1 = zw (ir_left r)
    /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r) /\ getr R 27 = zw (cv_I0 v + ir_next r).
  Definition dh_pins : list (Z * expr) := [(2, EVar 32%nat); (8, EVar 33%nat); (1, EVar 39%nat)].

  Lemma DREGh_of_arm : forall s c r R, LFIX v R -> LVARS v (mkW s c r) R -> DREGh r R.
  Proof.
    intros s c r R HF HV. unfold LFIX, LVARS, DREGh in *. cbn [w_r] in HV.
    destruct HF as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G19 & G3 & G4).
    destruct HV as (G9 & G18 & G1 & G22 & G23 & G26). repeat split; assumption.
  Qed.

  Lemma dict1_core : forall s c r R M,
    is_havedict s = 1 -> is_mode s = DICT ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> DREGh r R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW (iset_mode (iset_check s iadler32_init) TYPE) (icset_adler c iadler32_init) r) ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x488))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M
           (arm_TYPE ivar_16 (cv_flush v) (mkW (iset_mode (iset_check s iadler32_init) TYPE) (icset_adler c iadler32_init) r)) R' M' pc'.
  Proof.
    intros s c r R M Hhd Hmode HM HRC HX HD RI CI HP2.
    destruct HD as (P2 & P25 & P21 & P24 & P19 & P3 & P4 & P9 & P18 & P1 & P22 & P23 & P26).
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_lx HX. open_rinv RI. open_cinv CI.
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_havedict_h _ _ _ _ Msc) as C20. rewrite Hhd in C20.
    (* + 0x488 .. the call: havedict <> 0, a0 = a1 = a2 = 0, s0 := ra, jal adler32 *)
    hide_disj_infldict6hp. arm_symexP dh_pins ilS 12%nat [true] [RVal (ELit 1)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x488))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    all: unhide_disj_infldict6hp.
    all: try arm_side.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "DH1 LEFT" G end.
    symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (12%bv : reg) as A12. symex_reg HR1 (1%bv : reg) as A1. symex_reg HR1 (9%bv : reg) as A8.
    destruct (InflA_Head3bp.InflA_Head2.adler_null6p R1 M (addr! (AddrP.f_inflate + 0x4a8)) A11 A12 A1 ltac:(lia) ltac:(reflexivity))
      as (R2 & Hms2 & B10 & Hfr2).
    assert (B2 : getr R2 2 = zw (cv_sp v - 224)) by (rewrite (Hfr2 (2%bv : reg) eq_refl), (Hfr1 (2%bv : reg) eq_refl); exact P2).
    assert (B25 : getr R2 8 = zw (cv_S v)) by (rewrite (Hfr2 (8%bv : reg) eq_refl), (Hfr1 (8%bv : reg) eq_refl); exact P25).
    assert (B8 : getr R2 9 = zw (ir_left r)) by (rewrite (Hfr2 (9%bv : reg) eq_refl); exact A8).
    assert (B19 : getr R2 20 = zw 16209) by (rewrite (Hfr2 (20%bv : reg) eq_refl), (Hfr1 (20%bv : reg) eq_refl); exact P19).
    assert (B21 : getr R2 22 = zw (cv_S v + 168)) by (rewrite (Hfr2 (22%bv : reg) eq_refl), (Hfr1 (22%bv : reg) eq_refl); exact P21).
    assert (B24 : getr R2 25 = zw A6P_JTAB) by (rewrite (Hfr2 (25%bv : reg) eq_refl), (Hfr1 (25%bv : reg) eq_refl); exact P24).
    assert (B3 : getr R2 3 = getr (cv_R0 v) 3) by (rewrite (Hfr2 (3%bv : reg) eq_refl), (Hfr1 (3%bv : reg) eq_refl); exact P3).
    assert (B4 : getr R2 4 = getr (cv_R0 v) 4) by (rewrite (Hfr2 (4%bv : reg) eq_refl), (Hfr1 (4%bv : reg) eq_refl); exact P4).
    assert (B9 : getr R2 18 = zw (ir_have r)) by (rewrite (Hfr2 (18%bv : reg) eq_refl), (Hfr1 (18%bv : reg) eq_refl); exact P9).
    assert (B18 : getr R2 19 = zw (cv_P0 v + ir_put r)) by (rewrite (Hfr2 (19%bv : reg) eq_refl), (Hfr1 (19%bv : reg) eq_refl); exact P18).
    assert (B22 : getr R2 23 = zw (ir_hold r)) by (rewrite (Hfr2 (23%bv : reg) eq_refl), (Hfr1 (23%bv : reg) eq_refl); exact P22).
    assert (B23 : getr R2 24 = zw (ir_bits r)) by (rewrite (Hfr2 (24%bv : reg) eq_refl), (Hfr1 (24%bv : reg) eq_refl); exact P23).
    assert (B26 : getr R2 27 = zw (cv_I0 v + ir_next r)) by (rewrite (Hfr2 (27%bv : reg) eq_refl), (Hfr1 (27%bv : reg) eq_refl); exact P26).
    clear HR1.
    (* + 0x4a8 .. + 0x4d0: ra := s0, mode := TYPE, check := 1, strm->adler := 1, a0 / a1 / t6 / t4 reloaded *)
    hide_disj_infldict6hp. l1sx_armP [(2, EVar 32%nat); (8, EVar 33%nat); (9, EVar 39%nat); (10, ELit 1); (20, ELit 16209)] ilS 20%nat (@nil bool)
      [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 18446744073709535436)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals F0
      (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x4a8))) M s6p_rom) R3 HR3 Hfr3 Hms3.
    5: l1sx_cut_sok.
    7-10: l1sx_go.
    5-6: l1sx_go.
    4: l1sx_ob_fb.
    3: l1sx_ob_vb.
    2: l1sx_ob_pins.
    1: l1sx_ob_sc.
    all: unhide_disj_infldict6hp.
    2: try arm_side.
    1: try arm_side.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "DH2 LEFT" G end.
    set (Ma := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16191)) in *.
    set (Mb := wbytes Ma (zw (cv_S v + 40)) (Z_to_le_bytes 8 1)) in *.
    set (Mc := wbytes Mb (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 1)) in *.
    assert (Hms3' : msteps DPImg.psegs (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x4a8))) M s6p_rom)
                                       (mkst R3 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x4d0))) Mc s6p_rom)) by (by_run Hms3).
    set (s2 := iset_mode (iset_check s iadler32_init) TYPE). set (c2 := icset_adler c iadler32_init).
    assert (HMa : LMEM v (mkW (iset_mode s TYPE) c r) Ma).
    { apply (LMEM_store_scalar v C s c r _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M (cv_S v) _ s TYPE Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HMb : LMEM v (mkW (iset_check (iset_mode s TYPE) 1) c r) Mb).
    { apply (LMEM_store_scalar v C _ c r _ Ma 40 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_check_h Ma (cv_S v) _ _ 1 (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HMc : LMEM v (mkW s2 c2 r) Mc).
    { replace s2 with (iset_check (iset_mode s TYPE) 1) by (subst s2; unfold iadler32_init; destruct s; reflexivity).
      exact (LMEM_store_adler v C _ c r Mb 1 HMb Hput). }
    assert (HRC2 : RETC v (mkW s2 c2 r) Mc) by (subst Mc Mb Ma; apply (RETC_regs v (mkW s c r)); [retc_tower C HRC | reflexivity]).
    pose proof (icset_adler_facts c iadler32_init) as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
    assert (HX2 : LX v (mkW s2 c2 r)).
    { apply (LX_step0 v s c r s2 c2 r HX NH NB); subst s2 c2; try reflexivity; [live_mode_tac | exact Xret | rewrite U9; exact Xmsg | bk_side]. }
    symex_reg HR3 (10%bv : reg) as Q10. symex_reg HR3 (11%bv : reg) as Q11. symex_reg HR3 (1%bv : reg) as Q1.
    symex_reg HR3 (31%bv : reg) as Q31. symex_reg HR3 (29%bv : reg) as Q29.
    change 18446744073709535436 with ((-16180) mod 2 ^ 64) in Q31. rewrite zw_neg_mod in Q31.
    assert (HL2 : LREG_arm v (mkW s2 c2 r) R3).
    { unfold LREG_arm, LFIX, LVARS, INF_FRAME; cbn [w_r w_s]. split; [| split].
      - repeat match goal with |- _ /\ _ => split end;
          first [ exact Q10 | exact Q11 | exact Q31 | exact Q29
                | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
                | match goal with |- ?G => idtac "DH LFIX LEFT" G end ].
      - repeat match goal with |- _ /\ _ => split end;
          first [ exact Q1
                | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
                | match goal with |- ?G => idtac "DH LVARS LEFT" G end ].
      - subst s2. intros E. exfalso. destruct s; cbv in E; discriminate E. }
    destruct (InflA_Type2p.arm_TYPE_sim v (mkW s2 c2 r) R3 Mc C ltac:(subst s2; destruct s; reflexivity)
                (conj HMc (conj HRC2 (conj HX2 HL2))) HP2) as (R' & M'' & pc' & Hms4 & HPOST).
    rewrite dispatch_eq in HPOST. cbn [w_s] in HPOST.
    replace (is_mode s2) with TYPE in HPOST by (subst s2; destruct s; reflexivity).
    change (arm_for ivar_16 (cv_flush v) TYPE) with (arm_TYPE ivar_16 (cv_flush v)) in HPOST.
    change (arm6p_pc TYPE) with (addr! (AddrP.f_inflate + 0x4d0)) in Hms4.
    exists R', M'', pc'. split.
    { eapply msteps_trans; [| exact Hms4]. eapply msteps_trans; [| exact Hms3']. eapply msteps_trans; [| by_run Hms2]. by_run Hms1. }
    apply (arm_post_chain v (mkW s c r) (mkW s2 c2 r) M Mc); [subst s2; split; [destruct s; reflexivity | split; destruct s; reflexivity] | | exact HPOST].
    cbn [w_r]. subst Mc Mb Ma.
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.
End DictH.
End FXG.
