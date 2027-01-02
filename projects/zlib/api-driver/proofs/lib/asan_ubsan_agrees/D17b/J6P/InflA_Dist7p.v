(*         TRIAL            (ZI_INFLATE_P converter route): J6S/InflA_Dist7 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase InflateInvTab.   (* [comment removed for export] *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p InflA_Match2p InflA_Distext2p InflA_Distext3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflDec6p InflA_Dist1p InflA_Dist2p InflA_Dist3p InflA_Dist4p InflA_Dist5p InflA_Dist6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import L1SymSplitArm6p.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
#[local] Transparent bkv sbv.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition ilDE : cfg := ilSx [(addr! (AddrP.f_inflate + 0x1724)); (addr! (AddrP.f_inflate + 0x16dc))] [].

Section DistCore.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_dfacts HD :=
    destruct HD as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & (ext & TD & Hext) & Hofs).

  Lemma dist_core : forall s c r R M,
    is_mode s = DIST -> dist_facts v s c -> RINV (cv_NI v) (cv_NO v) r ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x16a4))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_DIST ivar_16 (mkW s c r)) R' M' pc'.
  Proof.
    intros s c r R M Hmode HD RI HM HRC HX HF HV. pose proof HD as HD0. open_dfacts HD.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_fix HF. open_vars HV. pose proof RI as RI0. open_rinv RI. pose proof CI as CI'. open_cinv CI.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P25 & P10 & P11 & P21 & P31 & P29 & P24 & P19 & P9 & P18 & P1 & P22 & P23 & P26).
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof (tab_ok_root _ _ _ _ TD) as (Rt1 & Rt2 & Rt3).
    pose proof (ctab6p_range v (is_distcode s) C Hofs) as [HA0 HA1].
    pose proof (ctab6p_cells v s c r M (is_distcode s) C HM Hofs) as TAB.
    pose proof (BITSv_bound (ir_hold r) (is_distbits s) ltac:(lia)) as HJ1.
    pose proof (is6p_distbits_h _ _ _ _ Msc) as C124. pose proof (is6p_distcode_h _ _ _ _ Msc) as C112.
    change (codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix (cv_S v) (is_distcode s)) with (ctab6p v (is_distcode s)) in C112.
    set (last := dent1 s (ir_hold r)).
    pose proof (tab_root_entry DISTS _ _ _ (BITSv (ir_hold r) (is_distbits s)) TD HJ1) as (HB & _). change (cat _ _ _) with last in HB.
    pose proof (code_bits_range last) as Hcb.
    (* [comment removed for export] *)
    assert (ED1 : DECODE1 (is_distcode s) (is_distbits s) (mkW s c r)
                  = if code_bits last <=? ir_bits r then ARun last (mkW s c r)
                    else (PULLBYTE ;; DECODE_k 7 (is_distcode s) (fun h => BITSv h (is_distbits s)) code_bits)%am (mkW s c r)).
    { unfold DECODE1. rewrite DECODE_k_S. rewrite code_at_cat. reflexivity. }
    rewrite arm_DIST_dec1, ED1.
    destruct (Z.leb_spec (code_bits last) (ir_bits r)) as [LE|GT].
    - (* [comment removed for export] *)
      l1sx_arm ilDE 16%nat [true] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)] (@nil (Z * expr))
        [(45%nat, 16); (46%nat, 2 ^ 63); (47%nat, 16)] v r
        [is_distbits s; ctab6p v (is_distcode s); code_bits last] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x16a4))) M s6p_rom) R1 HR1 Hfr1 Hms1.
      5: l1sx_cut_sok.
      6: l1sx_go.
      5: l1sx_go.
      4: l1sx_cut_fb.
      6: l1sx_go.
      5: l1sx_go.
      4: l1sx_go.
      3: l1sx_cut_vb.
      18-34: l1sx_go.
      3-17: l1sx_go.
      2: l1sx_ob_pins.
      1: l1sx_ob_sc.
      6: try arm_side.
      5: try arm_side.
      4: try arm_side.
      3: try arm_side.
      2: try arm_side.
      1: try arm_side.
      all: rewrite ?idx0_probe by (first [exact Rhold64 | clear - Rt1; lia]).
      all: try (subst last; unfold dent1; tab_read TAB (BITSv (ir_hold r) (is_distbits s)); clear - HJ1 Rt2 Hext; lia).
      all: try (generalize HJ1; clear - HA0 HA1 Rt2 Hext; intro; lia).
      assert (HJE : DJE v s (ir_bits r) (ir_have r) (ir_next r) r R1).
      { symex_reg HR1 (17%bv : reg) as Q17. rewrite mask_reg in Q17 by (clear - Rt1; lia).
        symex_reg HR1 (15%bv : reg) as Q15. symex_reg HR1 (12%bv : reg) as Q12. symex_reg HR1 (26%bv : reg) as Q27. symex_reg HR1 (13%bv : reg) as Q13.
        symex_reg HR1 (16%bv : reg) as Q16. rewrite idx0_probe in Q16 by (first [exact Rhold64 | clear - Rt1; lia]).
        symex_reg HR1 (14%bv : reg) as Q14.
        unfold DJE, DK. split; [split; [apply (LFIX_frame v R R1 _ HF Hfr1); reflexivity|]|]; subst last; unfold dent1;
          regs_via Hfr1; first [exact Q17 | exact Q15 | exact Q12 | exact Q27 | exact Q13 | rewrite Q16; f_equal; lia | exact Q14
                               | match goal with |- ?G => idtac "DJE LEFT" G end]. }
      destruct (dist_Q v C s c r R1 M (ir_bits r) (ir_have r) (ir_next r) Hmode HD0 RI0 LE HM HRC HX HJE) as (R' & M' & pc' & Hms2 & HPOST).
      exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1 | exact HPOST].
    - (* [comment removed for export] *)
      l1sx_arm ilDE 16%nat [false] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)] (@nil (Z * expr))
        [(45%nat, 16); (46%nat, 2 ^ 63); (47%nat, 16)] v r
        [is_distbits s; ctab6p v (is_distcode s); code_bits last] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x16a4))) M s6p_rom) R1 HR1 Hfr1 Hms1.
      5: l1sx_cut_sok.
      5-6: l1sx_go.
      4: l1sx_cut_fb.
      6: l1sx_go.
      5: l1sx_go.
      4: l1sx_go.
      3: l1sx_cut_vb.
      11-34: l1sx_go.
      3-10: l1sx_go.
      2: l1sx_ob_pins.
      1: l1sx_ob_sc.
      6: try arm_side.
      5: try arm_side.
      4: try arm_side.
      3: try arm_side.
      2: try arm_side.
      1: try arm_side.
      all: rewrite ?idx0_probe by (first [exact Rhold64 | clear - Rt1; lia]).
      all: try (subst last; unfold dent1; tab_read TAB (BITSv (ir_hold r) (is_distbits s)); clear - HJ1 Rt2 Hext; lia).
      all: try (generalize HJ1; clear - HA0 HA1 Rt2 Hext; intro; lia).
      all: match goal with |- ?G => idtac "LEFTDE2" G end.
      assert (HJS : DJS v s (ir_bits r) (ir_have r) (ir_next r) r R1).
      { symex_reg HR1 (17%bv : reg) as Q17. rewrite mask_reg in Q17 by (clear - Rt1; lia).
        symex_reg HR1 (15%bv : reg) as Q15. symex_reg HR1 (12%bv : reg) as Q12. symex_reg HR1 (6%bv : reg) as Q6. symex_reg HR1 (5%bv : reg) as Q5. symex_reg HR1 (13%bv : reg) as Q13.
        unfold DJS, DK. split; [split; [apply (LFIX_frame v R R1 _ HF Hfr1); reflexivity|]|];
          regs_via Hfr1; first [exact Q17 | exact Q15 | exact Q12 | exact Q6 | exact Q5 | exact Q13 | clear; lia | clear - Rbits; lia
                               | match goal with |- ?G => idtac "DJS LEFT" G end]. }
      pose proof (dec_loop v s c (is_distcode s) (fun h => BITSv h (is_distbits s)) code_bits 15 (addr! (AddrP.f_inflate + 0x16dc)) (addr! (AddrP.f_inflate + 0x1724))
                    (DJS v s (ir_bits r) (ir_have r) (ir_next r)) (DJE v s (ir_bits r) (ir_have r) (ir_next r)) C ltac:(lia)
                    (fun h Hh => need1_bound DISTS _ _ _ h TD Hh)
                    CI'
                    (dist1_step_H v s c C (ir_bits r) (ir_have r) (ir_next r) (proj1 Rbits) Rnx0 ext TD Hext Hofs CI')
                    (dist1_step_E v s c C (ir_bits r) (ir_have r) (ir_next r) (proj1 Rbits) Rnx0 ext TD Hext Hofs CI')
                    (dist1_dry v s c C (ir_bits r) (ir_have r) (ir_next r) (proj1 Rbits) Rnx0 ext TD Hext Hofs CI')
                    7%nat r R1 M HM HRC HJS RI0
                    ltac:(cbv beta; change (code_at s (is_distcode s) (BITSv (ir_hold r) (is_distbits s))) with last; exact GT)
                    ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; clear - Rbits; lia)) as NL.
      destruct ((PULLBYTE ;; DECODE_k 7 (is_distcode s) (fun h => BITSv h (is_distbits s)) code_bits)%am (mkW s c r))
        as [last1 w1 | w1 | rc w1]; [| | destruct NL].
      + destruct NL as (r1 & R2 & -> & Hms2 & HJE & RI1 & S5 & Eh1 & Hb1 & HM1 & HRC1).
        destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
        assert (HX1 : LX v (mkW s c r1)) by (apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]).
        subst last1. change (code_at s (is_distcode s) (BITSv (ir_hold r1) (is_distbits s))) with (dent1 s (ir_hold r1)) in Hb1 |- *.
        destruct (dist_Q v C s c r1 R2 M (ir_bits r) (ir_have r) (ir_next r) Hmode HD0 RI1 (proj1 Hb1) HM1 HRC1 HX1 HJE) as (R' & M' & pc' & Hms3 & HPOST).
        exists R', M', pc'. split; [eapply msteps_trans; [| eapply msteps_trans; [exact Hms2 | exact Hms3]]; by_run Hms1|].
        apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
      + destruct NL as (r1 & R2 & -> & Hms2 & HL1 & RI1 & S5 & Hz & Hb1 & HM1 & HRC1).
        destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
        exists R2, M, pc6p_leave. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1|].
        cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
        split; [exact HM1|]. split; [| split; [apply same_blocks_refl | exact HL1]].
        apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.
End DistCore.

Theorem arm_DIST_sim : arm_stmt DIST.
Proof.
  intros v w R M C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
  rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) DIST) with (arm_DIST ivar_16).
  pose proof (dist_facts_of_pinv v s c r Hmode HP) as HD.
  destruct HE as (HM & HRC & HX & (HF & HV & G8)).
  pose proof HP as HP'. open_pinv HP'.
  change (arm6p_pc DIST) with (addr! (AddrP.f_inflate + 0x16a4)).
  exact (dist_core v C s c r R M Hmode HD RI HM HRC HX HF HV).
Qed.
End FXG.
