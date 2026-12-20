(*         TRIAL 2026-10-30 (ZI_INFLATE_P converter route): J6S/InflA_Dict2 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5 11db04b691a4262eab0cf7f64c3616fe *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflArmLib6dp InflNeed6p InflA_Check2p InflA_Dict1p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require InflDict6hp.   (* P2-A (J6U's E11): DICT with havedict = 1 (       ) *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require InflDict6m.   (* image-free: pinvc_dict1 / pinvc_dictid1 *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmN6p.   (* P4c: the N-forms *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
#[local] Transparent ZSWAP32.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition restore_c (c : icall) (r : iregs) : icall :=
  icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r).

(* s1 (            ) 2026-11-12, zlib 1.4 (rt14's arm_DICT, [14]), EXPERIMENT tree p10: the need-dictionary exit adds
   in - avail_in to total_in after the restore *)
Definition dict_c (c : icall) (r : iregs) : icall :=
  icset_total_in (restore_c c r)
    (wrap64 (ic_total_in (restore_c c r) + wrap32 (ir_in r - ic_avail_in (restore_c c r)))).

Lemma arm_DICT_run : forall iv flush s c r,
  is_havedict s = 0 ->
  arm_DICT iv flush (mkW s c r) = ARet Z_NEED_DICT (mkW (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) (dict_c c r) r).
Proof.
  intros iv flush s c r Hhd. unfold arm_DICT. mstep1 (@gs_eq inflate_state). rewrite Hhd. cbn [Z.eqb].
  unfold amodify, abind, areturn, RESTORE, restore_c, dict_c. cbn [w_s w_c w_r]. reflexivity.
Qed.

Lemma arm_DICTID_run : forall iv flush s c r c1 r1,
  is_havedict s = 0 ->
  NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c1 r1) ->
  arm_DICTID iv flush (mkW s c r)
  = ARet Z_NEED_DICT (mkW (iset_bits (iset_hold (iset_mode (iset_check s (ZSWAP32 (ir_hold r1))) DICT) 0) 0)
                          (dict_c (icset_adler c1 (ZSWAP32 (ir_hold r1))) r1)
                          (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros iv flush s c r c1 r1 Hhd HN. unfold arm_DICTID. rewrite abind_run, HN. mstep1 HOLD_eq.
  mstep1 set_adler_check_eq. mstep1 INITBITS_eq. mstep1 set_mode_eq.
  rewrite arm_DICT_run by (destruct s; exact Hhd). unfold dict_c, restore_c. irnorm. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition dstops : list Z := [pc6p_ret; pc6p_leave; pc6p_mem; AddrP.f_inflate_table; AddrP.f_inflate_fast; AddrP.f_adler32; AddrP.f_memcpy; AddrP.f_updatewindow] ++ arm6p_pcs.
Definition ilR : cfg := CFG [] [] arm_rets dstops [].

Section DictBody.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_dje HJ :=
    let X := fresh in pose proof HJ as X; unfold DJE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G12 & G26); open_fix HF.

  (* [comment removed for export] *)
  Definition DREG (r : iregs) (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (cv_sp v - 224) /\ getr R 8 = zw (cv_S v) /\ getr R 10 = zw (cv_ZP v)
    /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 1 = zw (ir_left r)
    /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r) /\ getr R 27 = zw (cv_I0 v + ir_next r)
    /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4.
  Definition dpins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 34%nat); (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (1, EVar 39%nat);
     (23, EVar 40%nat); (24, EVar 41%nat); (27, EAdd (EVar 43%nat) (EVar 44%nat))].

  (* [comment removed for export] *)
  Lemma dict_core : forall s c r R M,
    is_havedict s = 0 -> live_mode (is_mode s) -> is_mode s <> HEAD -> is_mode s <> BAD ->
    LMEM v (mkW s c r) M -> LX v (mkW s c r) -> DREG r R ->
    RINV (cv_NI v) (cv_NO v) r -> 4 <= ir_next r ->   (* s1 (1.4): the input position is past the pad, so `in - have` does not wrap *)
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x488))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (ARet Z_NEED_DICT (mkW (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) (dict_c c r) r)) R' M' pc'.
  Proof.
    (* s1 (            ) 2026-11-12, zlib 1.4, EXPERIMENT tree p10. + 0x488: lw a1,24(s0); bne a1,zero (no); j + 0x1d60:
       sw ra,32(a0); sd s7,96(s0); sw s8,104(s0); ld a1,16(a0); ld a2,56(sp); subw a2,a2,s2; zext32; add a1,a1,a2;
       sd s11,0(a0); sw s2,8(a0); sd a1,16(a0); sd s3,24(a0); s5 := 2; j pc6p_ret *)
    intros s c r R M Hhd Hlive NH NB HM HX HD RI HN4.
    destruct HD as (P2 & P25 & P10 & P9 & P18 & P1 & P22 & P23 & P26 & P3 & P4).
    pose proof RI as RI0. unfold RINV in RI0. destruct RI0 as (RA0 & RA1 & RA2 & _ & _ & _ & RA3 & _).
    open_ictx C. open_lmem HM. open_lx HX. open_rinv RI. open_zs Mzs. open_frame Mfr.
    unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_havedict_h _ _ _ _ Msc) as C20. rewrite Hhd in C20.
    pose proof (Z.mod_pos_bound (ic_total_in c) (2 ^ 64) ltac:(lia)) as HTb.
    pose proof (ic_I0 _ C) as CI0x.
    (* the cell at ZP + 16 does not bound total_in: the read is total_in mod 2 ^ 64 *)
    arm_symexP (@nil (Z * expr)) ilR 24%nat [false] [RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat)] dpins
      [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31)] v r [ic_total_in c mod 2 ^ 64; cv_NI v - 4] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x488))) M s6p_rom) R' HR' Hfr Hms.
    all: try arm_side.
    all: try exact (cell_read DPImg.psegs M _ 8%nat _ Z16).
    all: try (clear - HTb; lia).
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "DICT LEFT" G end.
    set (TI := wrap64 (wrap64 (ic_total_in c + wrap32 (ir_in r - ir_have r)) - IPAD)).
    (* the binary's value: (the cell's total_in + zext32 (in - have)) mod 2 ^ 64, with in = NI - 4 (slot 56) *)
    assert (ETI : TI = (ic_total_in c mod 2 ^ 64 + (cv_NI v - 4 - ir_have r)) mod 2 ^ 64).
    { unfold TI. rewrite !wrap64_mod, wrap32_mod, RA3.
      rewrite (Z.mod_small (cv_NI v - ir_have r) (2 ^ 32)) by (clear - RA0 RA1 RA2 HN4 CI0x; lia).
      rewrite Zminus_mod_idemp_l, Zplus_mod_idemp_l. f_equal. lia. }
    assert (EB : Z_to_le_bytes 8 (ic_total_in c mod 2 ^ 64 + (cv_NI v - 4 - ir_have r) mod 2 ^ 32) = Z_to_le_bytes 8 TI).
    { rewrite ETI, (Z.mod_small (cv_NI v - 4 - ir_have r) (2 ^ 32)) by (clear - RA0 RA1 RA2 HN4 CI0x; lia).
      symmetry. apply le8_mod64. }
    rewrite EB in Hms.
    pose proof (LMEM_store_avail_out v C s c r M (ir_left r) HM Hput) as H1.
    match type of H1 with LMEM _ (mkW _ ?c1 _) ?M1 =>
      assert (H2 : LMEM v (mkW (iset_hold s (ir_hold r)) c1 r) (wbytes M1 (zw (cv_S v + 96)) (Z_to_le_bytes 8 (ir_hold r)))) end.
    { eapply (LMEM_store_scalar v C s _ r _ _ 96 _ H1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_hold_h _ (cv_S v) _ s (ir_hold r) (lm_sc _ _ _ H1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    match type of H2 with LMEM _ (mkW _ ?c1 _) ?M2 =>
      assert (H3 : LMEM v (mkW (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) c1 r) (wbytes M2 (zw (cv_S v + 104)) (Z_to_le_bytes 4 (ir_bits r)))) end.
    { eapply (LMEM_store_scalar v C _ _ r _ _ 104 _ H2); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_bits_h _ (cv_S v) _ _ (ir_bits r) (lm_sc _ _ _ H2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    pose proof (LMEM_store_next_in v C _ _ r _ (ir_next r) H3 Hput) as H4. rewrite (Z.add_0_r (cv_ZP v)) in H4.
    pose proof (LMEM_store_avail_in v C _ _ r _ (ir_have r) H4 Hput) as H5.
    pose proof (LMEM_store_total_in14 v C _ _ r _ TI H5 Hput) as H6.
    pose proof (LMEM_store_next_out v C _ _ r _ (ir_put r) H6 Hput) as H7.
    match type of H7 with LMEM _ ?wF _ =>
      assert (EW : dict_fix Z_NEED_DICT (mkW (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) (dict_c c r) r) = wF)
        by (unfold dict_fix, dict_c, restore_c, TI, wset_c; change (Z_NEED_DICT =? Z_NEED_DICT) with true; cbv iota;
            destruct c; reflexivity)
    end.
    match type of H7 with LMEM _ _ ?Mx => set (M7 := Mx) in * end.
    exists R', M7, pc6p_ret. split; [subst M7; by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split.
    - split; [exact (eq_ind_r (fun w => LMEM v w M7) H7 EW)|]. split.
      { apply (LX_step0 v s c r _ _ r HX NH NB); unfold dict_c, restore_c; try reflexivity; try (destruct s; reflexivity); [destruct s; exact Hlive | exact Xret | destruct c; cbn in *; exact Xmsg | bk_side]. }
      split; [split; [destruct s; reflexivity | split; destruct s; reflexivity]|].
      split; [| refine (conj _ (conj _ _)); [unfold Z_NEED_DICT, Z_OK; lia | unfold Z_NEED_DICT, Z_OK; lia
                                             | cbn [w_c w_r]; unfold dict_c, restore_c; destruct c; reflexivity]].   (* P2-A (J6U's RR exits) *)
      symex_reg HR' (21%bv : reg) as G20'. unfold LREG_ret, INF_FRAME. regs_via Hfr; exact G20'.
    - subst M7.
      do 4 (apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia]).
      do 2 (apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
      apply MFRAME_refl.
  Qed.

  (* [comment removed for export] *)
  Lemma dictid_B_sim : forall s c r1 R M,
    is_mode s = DICTID -> is_havedict s = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> DJE v c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 32 <= ir_bits r1 -> 4 <= ir_next r1 ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x438))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r1) M
           (ARet Z_NEED_DICT (mkW (iset_bits (iset_hold (iset_mode (iset_check s (ZSWAP32 (ir_hold r1))) DICT) 0) 0)
                                   (dict_c (icset_adler c (ZSWAP32 (ir_hold r1))) (irset_bits (irset_hold r1 0) 0))
                                   (irset_bits (irset_hold r1 0) 0))) R' M' pc'.
  Proof.
    intros s c r1 R M Hmode Hhd HM HRC HX HJ RI CI Hb32 HN4. open_dje HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    rewrite <- (zswap_exec (ir_hold r1)).
    set (V := (Z.lor (Z.lor (ir_hold r1 * 2 ^ 24) (Z.land (ir_hold r1) 65280 * 2 ^ 8)) (Z.lor (Z.land (ir_hold r1 / 2 ^ 8) 65280) (ir_hold r1 mod 2 ^ 32 / 2 ^ 24))) mod 2 ^ 32).
    assert (HV : 0 <= V < 2 ^ 32) by (subst V; apply Z.mod_pos_bound; lia).
    arm_symexP arm_pins ilR 40%nat (@nil bool) (@nil (option expr))
      [(12, EAdd (EVar 43%nat) (EVar 44%nat))] (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x438))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTD" G end.
    fold V in Hms1.
    set (M1 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16190)) in *.
    set (M2 := wbytes M1 (zw (cv_S v + 40)) (Z_to_le_bytes 8 V)) in *.
    set (M3 := wbytes M2 (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 V)) in *.
    set (sB := iset_check (iset_mode s DICT) V). set (cB := icset_adler c V). set (r2 := irset_bits (irset_hold r1 0) 0).
    assert (HM1 : LMEM v (mkW (iset_mode s DICT) c r1) M1).
    { apply (LMEM_store_scalar v C s c r1 _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M (cv_S v) _ s DICT Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM2 : LMEM v (mkW sB c r1) M2).
    { apply (LMEM_store_scalar v C _ c r1 _ M1 40 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_check_h M1 (cv_S v) _ _ V (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM3 : LMEM v (mkW sB cB r2) M3).
    { apply (LMEM_regs v sB cB r1 cB r2); [exact (LMEM_store_adler v C sB c r1 M2 V HM2 Hput) | subst r2; reflexivity ..]. }
    pose proof (icset_adler_facts c V) as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
    assert (HX3 : LX v (mkW sB cB r2)).
    { apply (LX_step0 v s c r1 _ cB r2 HX NH NB); subst sB cB r2; try reflexivity; [live_mode_tac | exact Xret | rewrite U9; exact Xmsg | bk_side]. }
    assert (HD3 : DREG r2 R1).
    { symex_reg HR1 (23%bv : reg) as Q23. symex_reg HR1 (24%bv : reg) as Q8. symex_reg HR1 (27%bv : reg) as Q26.
      unfold DREG. subst r2. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
      regs_via Hfr1; first [exact Q23 | exact Q8 | exact Q26]. }
    assert (RI2 : RINV (cv_NI v) (cv_NO v) r2) by (subst r2; unfold RINV in *; cbn; clear - RI; change (2 ^ 0) with 1; lia).
    destruct (dict_core sB cB r2 R1 M3 ltac:(subst sB; destruct s; exact Hhd) ltac:(subst sB; live_mode_tac)
                ltac:(subst sB; destruct s; cbv; discriminate) ltac:(subst sB; destruct s; cbv; discriminate) HM3 HX3 HD3 RI2
                ltac:(subst r2; cbn [ir_next irset_bits irset_hold]; exact HN4))
      as (R' & M' & pc' & Hms2 & HPOST).
    exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; subst M3 M2 M1; by_run Hms1|].
    replace (iset_bits (iset_hold (iset_mode (iset_check s V) DICT) 0) 0) with (iset_bits (iset_hold sB (ir_hold r2)) (ir_bits r2)) by (subst sB r2; destruct s; reflexivity).
    apply (arm_post_chain v (mkW s c r1) (mkW sB cB r2) M M3); [subst sB; split; [destruct s; reflexivity | split; destruct s; reflexivity] | | exact HPOST].
    cbn [w_r]. subst r2 M3 M2 M1. cbn [ir_put irset_bits irset_hold].
    apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
    do 2 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
    apply MFRAME_refl.
  Qed.
  (** P2-A (J6U's E11): DICTID with a dictionary set (havedict = 1): the same walk, then DICT's havedict <> 0 path
      (       's InflDict6hp.dict1_core at +0x488) into TYPE *)
  Lemma dictid1_B_sim : forall s c r1 R M,
    is_mode s = DICTID -> is_havedict s = 1 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> DJE v c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 32 <= ir_bits r1 ->
    pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW (iset_mode (iset_check (iset_mode (iset_check s (ZSWAP32 (ir_hold r1))) DICT) iadler32_init) TYPE) (icset_adler (icset_adler c (ZSWAP32 (ir_hold r1))) iadler32_init) (irset_bits (irset_hold r1 0) 0)) -> 4 <= ir_next r1 ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x438))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r1) M (arm_TYPE ivar_ref (cv_flush v) (mkW (iset_mode (iset_check (iset_mode (iset_check s (ZSWAP32 (ir_hold r1))) DICT) iadler32_init) TYPE) (icset_adler (icset_adler c (ZSWAP32 (ir_hold r1))) iadler32_init) (irset_bits (irset_hold r1 0) 0))) R' M' pc'.
  Proof.
    intros s c r1 R M Hmode Hhd HM HRC HX HJ RI CI Hb32 HP2 HN4. open_dje HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    rewrite <- (zswap_exec (ir_hold r1)). rewrite <- (zswap_exec (ir_hold r1)) in HP2.
    set (V := (Z.lor (Z.lor (ir_hold r1 * 2 ^ 24) (Z.land (ir_hold r1) 65280 * 2 ^ 8)) (Z.lor (Z.land (ir_hold r1 / 2 ^ 8) 65280) (ir_hold r1 mod 2 ^ 32 / 2 ^ 24))) mod 2 ^ 32).
    fold V in HP2.
    assert (HV : 0 <= V < 2 ^ 32) by (subst V; apply Z.mod_pos_bound; lia).
    arm_symexP arm_pins ilR 40%nat (@nil bool) (@nil (option expr))
      [(12, EAdd (EVar 43%nat) (EVar 44%nat))] (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x438))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTD1" G end.
    fold V in Hms1.
    set (M1 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16190)) in *.
    set (M2 := wbytes M1 (zw (cv_S v + 40)) (Z_to_le_bytes 8 V)) in *.
    set (M3 := wbytes M2 (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 V)) in *.
    set (sB := iset_check (iset_mode s DICT) V). set (cB := icset_adler c V). set (r2 := irset_bits (irset_hold r1 0) 0).
    assert (HM1 : LMEM v (mkW (iset_mode s DICT) c r1) M1).
    { apply (LMEM_store_scalar v C s c r1 _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M (cv_S v) _ s DICT Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM2 : LMEM v (mkW sB c r1) M2).
    { apply (LMEM_store_scalar v C _ c r1 _ M1 40 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_check_h M1 (cv_S v) _ _ V (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM3 : LMEM v (mkW sB cB r2) M3).
    { apply (LMEM_regs v sB cB r1 cB r2); [exact (LMEM_store_adler v C sB c r1 M2 V HM2 Hput) | subst r2; reflexivity ..]. }
    pose proof (icset_adler_facts c V) as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
    assert (HX3 : LX v (mkW sB cB r2)).
    { apply (LX_step0 v s c r1 _ cB r2 HX NH NB); subst sB cB r2; try reflexivity; [live_mode_tac | exact Xret | rewrite U9; exact Xmsg | bk_side]. }
    assert (HD3 : InflDict6hp.DREGh v r2 R1).
    { symex_reg HR1 (23%bv : reg) as Q23. symex_reg HR1 (24%bv : reg) as Q8. symex_reg HR1 (27%bv : reg) as Q26.
      unfold InflDict6hp.DREGh. subst r2. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
      regs_via Hfr1; first [exact Q23 | exact Q8 | exact Q26 | match goal with |- ?G => idtac "DREGh LEFT" G end]. }
    assert (RI2 : RINV (cv_NI v) (cv_NO v) r2) by (subst r2; unfold RINV in *; cbn; clear - RI; change (2 ^ 0) with 1; lia).
    assert (HRC3 : RETC v (mkW sB cB r2) M3) by (subst M3 M2 M1; retc_tower C HRC).
    assert (CI3 : CINV (cv_NI v) (cv_NO v) cB).
    { subst cB. unfold CINV in *. rewrite U1, U2, U3, U4, U5, U6, U7, U8, U10, U11.
      destruct CI as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & _ & A14).
      refine (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8 (conj A9 (conj A10 (conj A11 (conj A12 (conj _ A14))))))))))))).
      clear - HV; lia. }
    destruct (InflDict6hp.dict1_core v C sB cB r2 R1 M3 ltac:(subst sB; destruct s; exact Hhd) ltac:(subst sB; destruct s; reflexivity)
                HM3 HRC3 HX3 HD3 RI2 CI3 HP2 ltac:(subst r2; irnorm; exact HN4)) as (R' & M' & pc' & Hms2 & HPOST).
    exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; subst M3 M2 M1; by_run Hms1|].
    apply (arm_post_chain v (mkW s c r1) (mkW sB cB r2) M M3); [subst sB; split; [destruct s; reflexivity | split; destruct s; reflexivity] | | exact HPOST].
    cbn [w_r]. subst r2 M3 M2 M1. cbn [ir_put irset_bits irset_hold].
    apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
    do 2 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
    apply MFRAME_refl.
  Qed.
End DictBody.

Lemma arm_DICTID_leave : forall iv flush s c r w1,
  NEEDBITS 32 (mkW s c r) = ALeave w1 -> arm_DICTID iv flush (mkW s c r) = ALeave w1.
Proof. intros iv flush s c r w1 HN. unfold arm_DICTID. rewrite abind_run, HN. reflexivity. Qed.

Theorem arm_DICT_sim : arm_stmtN DICT.   (* P4c: the N-form (DICT -> TYPE reads the input) *)
Proof.
  intros v w R M (HN4 & _) C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode. cbn [w_r] in HN4.
  rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_ref (cv_flush v) DICT) with (arm_DICT ivar_ref (cv_flush v)).
  destruct HE as (HM & HRC & HX & (HF & HV & G8)).
  pose proof HX as HX'. open_lx HX'. pose proof HP as HP'. open_pinv HP'.
  destruct Xhd as [Xhd | Xhd1].
  2:{ (* P2-A (J6U's E11): a dictionary is set (havedict = 1): DICT -> TYPE (       's InflDict6hp) *)
    rewrite (InflDict6hp.arm_DICT_run1 ivar_ref (cv_flush v) s c r ltac:(rewrite Xhd1; discriminate)).
    pose proof (InflDict6hp.DREGh_of_arm v s c r R HF HV) as HD.
    exact (InflDict6hp.dict1_core v C s c r R M Xhd1 Hmode HM HRC HX HD RI CI
             (InflDict6m.pinvc_dict1 _ _ _ _ (mkW s c r) HP Hmode) HN4). }
  rewrite (arm_DICT_run ivar_ref (cv_flush v) s c r Xhd).
  assert (HD : DREG v r R).
  { pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    unfold LFIX in HF. destruct HF as (_ & _ & _ & _ & _ & _ & _ & _ & _ & G3 & G4).
    unfold DREG. repeat split; assumption. }
  exact (dict_core v C s c r R M Xhd Xlive ltac:(rewrite Hmode; cbv; discriminate) ltac:(rewrite Hmode; cbv; discriminate) HM HX HD RI HN4).
Qed.

Theorem arm_DICTID_sim : arm_stmtN DICTID.   (* P4c: the N-form *)
Proof.
  intros v w R M (HN4 & _) C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode. cbn [w_r] in HN4.
  rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_ref (cv_flush v) DICTID) with (arm_DICTID ivar_ref (cv_flush v)).
  destruct HE as (HM & HRC & HX & (HF & HV & G8)).
  arm_begin C HM HRC HX HF HV HP.
  pose proof (dictid_need v C s c r R M HM HRC HF HV RI CI HN4) as HN.
  destruct (NEEDBITS 32 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
  - destruct HN as (r1 & R1 & -> & Hms1 & HJE & RI1 & S5 & Hb32).
    destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
    destruct Xhd as [Xhd | Xhd1].
    2:{ (* P2-A (J6U's E11): a dictionary is set: DICTID -> DICT -> TYPE *)
      rewrite (InflDict6hp.arm_DICTID_run1 ivar_ref (cv_flush v) s c r r1 ltac:(rewrite Xhd1; discriminate) EN).
      assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
      assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
      assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
      assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
      assert (HX1 : LX v (mkW s c r1)).
      { apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]. }
      destruct (dictid1_B_sim v C s c r1 R1 M Hmode Xhd1 HM1 HRC1 HX1 HJE RI1 CI Hb32
                  (InflDict6m.pinvc_dictid1 _ _ _ _ (mkW s c r) r1 HP Hmode EN)
                  ltac:(pose proof (NEEDBITS_next _ _ _ _ _ _ EN) as Nx; cbn [w_r] in Nx; lia)) as (R' & M' & pc' & Hms2 & HPOST).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST]. }
    rewrite (arm_DICTID_run ivar_ref (cv_flush v) s c r c r1 Xhd EN).
    assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | reflexivity]).
    assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (HX1 : LX v (mkW s c r1)).
    { apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]. }
    destruct (dictid_B_sim v C s c r1 R1 M Hmode Xhd HM1 HRC1 HX1 HJE RI1 CI Hb32
                ltac:(pose proof (NEEDBITS_next _ _ _ _ _ _ EN) as Nx; cbn [w_r] in Nx; lia)) as (R' & M' & pc' & Hms2 & HPOST).
    exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
  - destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
    destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
    rewrite (arm_DICTID_leave ivar_ref (cv_flush v) s c r _ EN).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    exists R1, M, pc6p_leave. split; [exact Hms1|].
    cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
    split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | reflexivity]|].
    split; [| split; [apply same_blocks_refl | exact HL1]].
    apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
Qed.
End FXG.
