(*         (P2-C,           ): the P twin of                    (      , E12 follow-up): Module InflA_Head2c, head_ok's
   second case (wbits <> 0: `bgeu a3, a2` to + 0x1a70, `bnez a3` past the wbits store) and head_ok itself, on the dsl
   plain image. Made from InflA_Head3bp's head_ok0 by                            *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p InflDisp6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require L1SymSplitArm6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Head3ap InflA_Head3bp.

Module InflA_Head2c.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvKit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.IS6P OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflRod6p OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflCtx6p OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6p OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflArmLib6bp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflNeed6p OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.InflDisp6p InflA_Head1 InflA_Head2.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P.L1SymSplitArm6p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*     (         , step 2 of         's method): open disjunctions hidden from lia over each walk, shown again after it *)
Definition lia_hid_h3c (P : Prop) : Prop := P.
Ltac hide_disj_h3c := repeat match goal with
  | H : ?A \/ ?B |- _ => change (lia_hid_h3c (A \/ B)) in H
  | H : ?A -> ?B |- _ => lazymatch type of A with Prop => lazymatch type of B with Prop => change (lia_hid_h3c (A -> B)) in H end end
  end.
Ltac unhide_disj_h3c := unfold lia_hid_h3c in *.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section HeadBodyC.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_hje HJ :=
    let X := fresh in pose proof HJ as X; unfold HJE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G12 & G26 & G27); open_fix HF.
  Ltac regs_via3d HfrD Hfr3 :=
    repeat match goal with |- _ /\ _ => split end;
    try (rewrite HfrD by reflexivity);
    first [ assumption
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
          | lazymatch goal with |- getr ?R2 27 = _ =>
              match goal with H : getr R2 27 = getr _ 26 |- _ => rewrite H, (Hfr3 (26%bv : reg) eq_refl); assumption end end
          | match goal with |- ?G => idtac "REGS3 LEFT" G end ].

  (** head_ok's second case (wbits <> 0: no wbits store) *)
  Lemma head_ok1 : forall s c r1 R M, is_wbits s <> 0 ->
    is_mode s = HEAD -> (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (is_wbits s = 0 \/ 8 <= is_wbits s <= 23) -> cv_hd v = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 16 <= ir_bits r1 ->
    (((ir_hold r1 * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + ir_hold r1 / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64 < 595056260442243601 ->
    ir_hold r1 mod 2 ^ 4 = 8 -> ~ 15 < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8 -> (is_wbits s = 0 \/ ~ is_wbits s < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) ->
    let len := (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8 in
    let r2 := irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4) in
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xc10))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r1) M
           (ARun tt (mkW (iset_mode (iset_check (iset_flags (iset_dmax (if is_wbits s =? 0 then iset_wbits s len else s) (2 ^ len)) 0) 1) (if negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0) then DICTID else TYPE))
                         (icset_adler c 1) (irset_bits (irset_hold r2 0) 0))) R' M' pc'.
  Proof.
    intros s c r1 R M W0 Hmode Hw Hwb Hhd HM HRC HX HJ RI CI Hb16 DV M8 BW BW2 len r2. open_hje HJ.
    rewrite (proj2 (Z.eqb_neq _ _) W0). cbv iota.
    destruct BW2 as [BW2 | BW2]; [exfalso; exact (W0 BW2)|].
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (Hwb24 : 0 <= is_wbits s < 24) by (clear - Hwb; lia).
    change (@id Prop (is_wbits s = 0 \/ 8 <= is_wbits s <= 23)) in Hwb.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6p_wbits_h _ _ _ _ Msc) as C56.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia). assert (Hw1 : (Z.land (is_wrap s) 1 =? 0) = false) by (clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity).
    pose proof (mod31_cell M Mrod : cell DPImg.psegs M (0 + AddrP.a_inflate_10) 8 595056260442243601) as Crod.
    unfold head_B. cbn [w_s w_c w_r].
    assert (Hhx : 0 <= hx (ir_hold r1) < 2 ^ 57).
    { unfold hx. pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ 8) ltac:(lia)) as Hm8.
      assert (Hd8 : 0 <= ir_hold r1 / 2 ^ 8 < 2 ^ 56) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). clear - Hm8 Hd8; lia. }
    assert (Hq4 : 0 <= ir_hold r1 / 2 ^ 4 < 2 ^ 60) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (Hm4 : 0 <= (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
    assert (Hm4' : 0 <= ir_hold r1 mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
    assert (BW' : ~ 7 < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4) by (clear - BW; lia).
    (* + 0xc18 .. + 0x19f4 .. + 0x1a70 .. + 0x1a78 .. `jal adler32`: head NULL, wrap odd, mod 31 ok, method 8, window ok,
       wbits >= len *)
    hide_disj_h3c. l1sx_armP hje_pins ilS 60%nat [true; false; true; false; false; false; true; true]
      [RVal (ELit 0); RVal (ELit 595056260442243601); RVal (EVar 46%nat)]
      (@nil (Z * expr)) [(45%nat, 8); (46%nat, 24)] v r1 [is_wrap s; is_wbits s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xc10))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    5: l1sx_ob_sok.
    4: l1sx_ob_fb.
    3: l1sx_cut_vb.
    21-32: l1sx_go.
    9-20: l1sx_go.
    3-8: l1sx_go.
    2: l1sx_ob_pins.
    1: l1sx_ob_sc.
    all: unhide_disj_h3c.
    all: try wrap_brc Hw.
    all: try arm_side.
    all: try match goal with |- ?G => idtac "LEFTA" G end.
    set (k := (ir_hold r1 / 2 ^ 4) mod 2 ^ 4) in *.
    assert (Edm : zaluw ALU_SLL 256 k = 2 ^ len).
    { rewrite zaluw_sll_small; [| lia | clear - Hm4; lia | clear - BW' Hm4; assert (2 ^ k <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia); lia].
      subst len. change 256 with (2 ^ 8). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
    rewrite Edm in Hms1.
    set (MA1 := wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 0)) in *.
    set (MA := wbytes MA1 (zw (cv_S v + 32)) (Z_to_le_bytes 4 (2 ^ len))) in *.
    set (sA := iset_dmax (iset_flags s 0) (2 ^ len)).
    assert (HMA1 : LMEM v (mkW (iset_flags s 0) c r1) MA1).
    { apply (LMEM_store_scalar v C s c r1 _ M 28 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_flags_h M (cv_S v) _ s 0 Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HMA : LMEM v (mkW sA c r1) MA).
    { apply (LMEM_store_scalar v C _ c r1 _ MA1 32 _ HMA1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_dmax_h MA1 (cv_S v) _ _ _ (lm_sc _ _ _ HMA1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (12%bv : reg) as A12. symex_reg HR1 (1%bv : reg) as A1. symex_reg HR1 (9%bv : reg) as A8.
    destruct (adler_null6p R1 MA (addr! (AddrP.f_inflate + 0x1a98)) A11 A12 A1 ltac:(lia) ltac:(reflexivity)) as (R2 & Hms2 & B10 & Hfr2).
    pose proof HMA as HMA'. clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
    clear Fsv F104 F96 F88 F72 F56 F48 F40 F32 F24 F16 F8 Fd0.
    open_lmem HMA'. open_frame Mfr. unfold mapped in *.
    assert (B2 : getr R2 2 = zw (cv_sp v - 224)) by (rewrite (Hfr2 (2%bv : reg) eq_refl), (Hfr1 (2%bv : reg) eq_refl); exact G2).
    assert (B25 : getr R2 8 = zw (cv_S v)) by (rewrite (Hfr2 (8%bv : reg) eq_refl), (Hfr1 (8%bv : reg) eq_refl); exact G25).
    assert (B21 : getr R2 22 = zw (cv_S v + 168)) by (rewrite (Hfr2 (22%bv : reg) eq_refl), (Hfr1 (22%bv : reg) eq_refl); exact G21).
    assert (B24 : getr R2 25 = zw A6P_JTAB) by (rewrite (Hfr2 (25%bv : reg) eq_refl), (Hfr1 (25%bv : reg) eq_refl); exact G24).
    assert (B9 : getr R2 18 = zw (ir_have r1)) by (rewrite (Hfr2 (18%bv : reg) eq_refl), (Hfr1 (18%bv : reg) eq_refl); exact G9).
    assert (B18 : getr R2 19 = zw (cv_P0 v + ir_put r1)) by (rewrite (Hfr2 (19%bv : reg) eq_refl), (Hfr1 (19%bv : reg) eq_refl); exact G18).
    assert (B8 : getr R2 9 = zw (ir_left r1)) by (rewrite (Hfr2 (9%bv : reg) eq_refl); exact A8).
    assert (B22 : getr R2 23 = zw (ir_hold r1)) by (rewrite (Hfr2 (23%bv : reg) eq_refl), (Hfr1 (23%bv : reg) eq_refl); exact G22).
    assert (B23 : getr R2 24 = zw (ir_bits r1)) by (rewrite (Hfr2 (24%bv : reg) eq_refl), (Hfr1 (24%bv : reg) eq_refl); exact G23).
    assert (B26 : getr R2 27 = zw (cv_I0 v + ir_next r1)) by (rewrite (Hfr2 (27%bv : reg) eq_refl), (Hfr1 (27%bv : reg) eq_refl); exact G26).
    assert (B27 : getr R2 26 = zw (cv_I0 v + ir_next r1)) by (rewrite (Hfr2 (26%bv : reg) eq_refl), (Hfr1 (26%bv : reg) eq_refl); exact G27).
    assert (B3 : getr R2 3 = getr (cv_R0 v) 3) by (rewrite (Hfr2 (3%bv : reg) eq_refl), (Hfr1 (3%bv : reg) eq_refl); exact G3).
    assert (B4 : getr R2 4 = getr (cv_R0 v) 4) by (rewrite (Hfr2 (4%bv : reg) eq_refl), (Hfr1 (4%bv : reg) eq_refl); exact G4).
    clear HR1.
    rewrite bit13_exec by exact Rhold64.
    set (m := if negb (0 <=? szwrap 64 (ir_hold r1 * 2 ^ 50)) then DICTID else TYPE).
    assert (Hm : (0 <= szwrap 64 (ir_hold r1 * 2 ^ 50) /\ m = TYPE) \/ (szwrap 64 (ir_hold r1 * 2 ^ 50) < 0 /\ m = DICTID)).
    { subst m. destruct (Z.leb_spec 0 (szwrap 64 (ir_hold r1 * 2 ^ 50))); [left | right]; split; try reflexivity; lia. }
    (* + 0x1a98 .. `j + 0x1410` .. `j + 0x16c`: check := 1, strm->adler := 1, mode, INITBITS, a1 / a0 / s3, ra := s0, t6 / t4 *)
    assert (HB : exists R3,
      msteps DPImg.psegs (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1a98))) MA s6p_rom)
             (mkst R3 (Z_to_bv 64 pc6p_disp)
                (wbytes (wbytes (wbytes MA (zw (cv_S v + 40)) (Z_to_le_bytes 8 1)) (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 1)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 m)) s6p_rom)
      /\ getr R3 1 = zw (ir_left r1) /\ getr R3 10 = zw (cv_ZP v) /\ getr R3 11 = zw (cv_flush v)
      /\ getr R3 29 = zw 30 /\ getr R3 31 = zw (-16180) /\ getr R3 23 = zw 0 /\ getr R3 24 = zw 0 /\ getr R3 20 = zw 16209
      /\ (forall rg, reg_in rg [1; 10; 11; 12; 13; 14; 15; 20; 23; 24; 29; 31]%bv = false -> getr R3 rg = getr R2 rg)).
    { destruct Hm as [[Hs ->] | [Hs ->]].
      - hide_disj_h3c. l1sx_armP pinsB (ilSx [pc6p_disp] []) 30%nat [true]
          [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 16209); RVal (ELit 18446744073709535436)]
          (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals F0
          (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1a98))) MA s6p_rom) R3 HR3 Hfr3 Hms3.
      5: l1sx_cut_sok.
      9-10: l1sx_go.
      7-8: l1sx_go.
      5-6: l1sx_go.
      4: l1sx_cut_fb.
      6: l1sx_go.
      5: l1sx_go.
      4: l1sx_go.
      3: l1sx_cut_vb.
      22-28: l1sx_go.
      15-21: l1sx_go.
      8-14: l1sx_go.
      3-7: l1sx_go.
      2: l1sx_ob_pins.
      1: l1sx_cut_sc.
      2-7: l1sx_go.
      1: l1sx_go.
      5: first [ solve [arm_side] | unhide_disj_h3c; try arm_side ].
      4: first [ solve [arm_side] | unhide_disj_h3c; try arm_side ].
      3: first [ solve [arm_side] | unhide_disj_h3c; try arm_side ].
      2: first [ solve [arm_side] | unhide_disj_h3c; try arm_side ].
      1: first [ solve [arm_side] | unhide_disj_h3c; try arm_side ].
        all: unhide_disj_h3c.
        all: match goal with |- ?G => idtac "LEFTB1" G end.
        exists R3. split; [by_run Hms3|].
        symex_reg HR3 (1%bv : reg) as Q1. symex_reg HR3 (10%bv : reg) as Q10. symex_reg HR3 (11%bv : reg) as Q11.
        symex_reg HR3 (29%bv : reg) as Q29. symex_reg HR3 (31%bv : reg) as Q31.
        change 18446744073709535436 with ((-16180) mod 2 ^ 64) in Q31. rewrite zw_neg_mod in Q31.
        symex_reg HR3 (23%bv : reg) as Q22. symex_reg HR3 (24%bv : reg) as Q23. symex_reg HR3 (20%bv : reg) as Q19.
        repeat match goal with |- _ /\ _ => split end; try assumption. fr_weak Hfr3.
      - hide_disj_h3c. l1sx_armP pinsB (ilSx [pc6p_disp] []) 30%nat [false]
          [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 16209); RVal (ELit 18446744073709535436)]
          (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals F0
          (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1a98))) MA s6p_rom) R3 HR3 Hfr3 Hms3.
      5: l1sx_cut_sok.
      9-10: l1sx_go.
      7-8: l1sx_go.
      5-6: l1sx_go.
      4: l1sx_cut_fb.
      6: l1sx_go.
      5: l1sx_go.
      4: l1sx_go.
      3: l1sx_cut_vb.
      22-28: l1sx_go.
      15-21: l1sx_go.
      8-14: l1sx_go.
      3-7: l1sx_go.
      2: l1sx_ob_pins.
      1: l1sx_cut_sc.
      2-7: l1sx_go.
      1: l1sx_go.
      5: first [ solve [arm_side] | unhide_disj_h3c; try arm_side ].
      4: first [ solve [arm_side] | unhide_disj_h3c; try arm_side ].
      3: first [ solve [arm_side] | unhide_disj_h3c; try arm_side ].
      2: first [ solve [arm_side] | unhide_disj_h3c; try arm_side ].
      1: first [ solve [arm_side] | unhide_disj_h3c; try arm_side ].
        all: unhide_disj_h3c.
        all: match goal with |- ?G => idtac "LEFTB2" G end.
        exists R3. split; [by_run Hms3|].
        symex_reg HR3 (1%bv : reg) as Q1. symex_reg HR3 (10%bv : reg) as Q10. symex_reg HR3 (11%bv : reg) as Q11.
        symex_reg HR3 (29%bv : reg) as Q29. symex_reg HR3 (31%bv : reg) as Q31.
        change 18446744073709535436 with ((-16180) mod 2 ^ 64) in Q31. rewrite zw_neg_mod in Q31.
        symex_reg HR3 (23%bv : reg) as Q22. symex_reg HR3 (24%bv : reg) as Q23. symex_reg HR3 (20%bv : reg) as Q19.
        repeat match goal with |- _ /\ _ => split end; try assumption. fr_weak Hfr3. }
    clear Hm. destruct HB as (R3 & Hms3 & Q1 & Q10 & Q11 & Q29 & Q31 & Q22 & Q23 & Q19 & Hfr3).
    set (MB1 := wbytes MA (zw (cv_S v + 40)) (Z_to_le_bytes 8 1)) in *.
    set (MB2 := wbytes MB1 (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 1)) in *.
    set (MB := wbytes MB2 (zw (cv_S v + 8)) (Z_to_le_bytes 4 m)) in *.
    set (r3 := mkIR (ir_next r1) (ir_have r1) (ir_put r1) (ir_left r1) 0 0 (ir_in r1) (ir_out r1) (ir_ret r1)).
    set (c' := icset_adler c 1).
    set (s' := iset_mode (iset_check (iset_flags (iset_dmax s (2 ^ len)) 0) 1) m).
    assert (HMB1 : LMEM v (mkW (iset_check sA 1) c r3) MB1).
    { apply (LMEM_regs v (iset_check sA 1) c r1 c r3); [| reflexivity ..].
      apply (LMEM_store_scalar v C sA c r1 _ MA 40 _ HMA); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_check_h MA (cv_S v) _ sA 1 (lm_sc _ _ _ HMA)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HMB2 : LMEM v (mkW (iset_check sA 1) c' r3) MB2) by (exact (LMEM_store_adler v C _ c r3 MB1 1 HMB1 Hput)).
    assert (HMB : LMEM v (mkW s' c' r3) MB).
    { replace s' with (iset_mode (iset_check sA 1) m) by (subst s' sA; destruct s; reflexivity).
      apply (LMEM_store_scalar v C _ c' r3 _ MB2 8 _ HMB2); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h MB2 (cv_S v) _ _ m (lm_sc _ _ _ HMB2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (Hmv : m = TYPE \/ m = DICTID) by (subst m; destruct (0 <=? _); [left | right]; reflexivity).
    assert (Q25 : getr R3 8 = zw (cv_S v)) by (rewrite (Hfr3 (8%bv : reg) eq_refl); exact B25).
    assert (Q24 : getr R3 25 = zw A6P_JTAB) by (rewrite (Hfr3 (25%bv : reg) eq_refl); exact B24).
    assert (Hsm : is_mode s' = m) by (subst s'; destruct s; reflexivity).
    assert (Hrange : HEAD <= is_mode s' <= MEM) by (rewrite Hsm; clear - Hmv; destruct Hmv as [E|E]; rewrite E; cbv [HEAD TYPE DICTID MEM]; lia).
    destruct (disp6p v s' c' r3 R3 MB C HMB Q25 Q31 Q29 Q24 Hrange) as (R' & Hms4 & G8' & G26' & HfrD).
    pose proof (icset_adler_facts c 1) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    exists R', MB, (arm6p_pc (is_mode s')).
    split.
    { eapply msteps_trans; [| exact Hms4]. eapply msteps_trans; [| exact Hms3].
      eapply msteps_trans; [| exact Hms2]. subst MA MA1. by_run Hms1. }
    replace (irset_bits (irset_hold r2 0) 0) with r3 by (subst r2 r3; reflexivity).
    cbn [arm_post]. split; [reflexivity|]. split; [| split].
    - split; [exact HMB|]. split.
      { subst MB MB2 MB1 MA MA1. apply (RETC_regs v (mkW s c r1)); [retc_tower C HRC | reflexivity]. }
      split.
      + unfold LX; cbn [w_s w_c w_r]. subst s' c' r3. rewrite E9. cbn [ir_in ir_ret].
        replace (is_wrap (iset_mode _ m)) with (is_wrap s) by (destruct s; reflexivity).
        replace (is_wbits (iset_mode _ m)) with (is_wbits s) by (destruct s; reflexivity).
        replace (is_flags (iset_mode _ m)) with 0 by (destruct s; reflexivity).
        replace (is_mode (iset_mode _ m)) with m by (destruct s; reflexivity).
        replace (is_havedict (iset_mode _ m)) with (is_havedict s) by (destruct s; reflexivity).
        refine (conj Xwrap (conj (lxwb_to _ _ _ _ Xwbits (fun E => False_ind _ (W0 E))) (conj _ (conj (or_introl eq_refl) (conj Xin (conj Xret (conj Xmsg (conj Xhd (conj _ _)))))))));
          [destruct Hmv as [-> | ->]; live_mode_tac | destruct Hmv as [-> | ->]; bk_side | destruct Hmv as [-> | ->]; fg_side].
      + unfold LREG_arm. split; [| split].
        * unfold LFIX, INF_FRAME. regs_via3d HfrD Hfr3.
        * unfold LVARS; cbn [w_r r3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next]. regs_via3d HfrD Hfr3.
        * intros _; exact G8'.
    - subst s'. split; [destruct s; reflexivity | split; destruct s; reflexivity].
    - subst MB MB2 MB1 MA MA1 r3. cbn [ir_put].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
      do 3 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
      apply MFRAME_refl.
  Qed.

  Lemma head_ok : forall s c r1 R M,
    is_mode s = HEAD -> (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (is_wbits s = 0 \/ 8 <= is_wbits s <= 23) -> cv_hd v = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 16 <= ir_bits r1 ->
    (((ir_hold r1 * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + ir_hold r1 / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64 < 595056260442243601 ->
    ir_hold r1 mod 2 ^ 4 = 8 -> ~ 15 < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8 -> (is_wbits s = 0 \/ ~ is_wbits s < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) ->
    let len := (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8 in
    let r2 := irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4) in
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xc10))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r1) M
           (ARun tt (mkW (iset_mode (iset_check (iset_flags (iset_dmax (if is_wbits s =? 0 then iset_wbits s len else s) (2 ^ len)) 0) 1) (if negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0) then DICTID else TYPE))
                         (icset_adler c 1) (irset_bits (irset_hold r2 0) 0))) R' M' pc'.
  Proof.
    intros s c r1 R M. destruct (Z.eq_dec (is_wbits s) 0) as [W0|W0];
      [exact (InflA_Head2.head_ok0 v C s c r1 R M W0) | exact (head_ok1 s c r1 R M W0)].
  Qed.

End HeadBodyC.
End FXG.
End InflA_Head2c.
