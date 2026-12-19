(*        (E12, 2026-10-30): the NAME arm (inflate + 0x17a4), COMMENT's twin (InflGzCom3). FNAME clear: length := 0,
(* symoff: moved to the 1.4 link (zl14-ubsan) *)
   mode := COMMENT and COMMENT's code (nm_skip); FNAME set and no input: leave (nm_dry); else the byte loop (InflGzName1),
   the header crc over the bytes taken (nmx_crc), then leave or COMMENT (InflGzName2). COMMENT's code is entered by
   falling through + 0x18b8 with LFIX restored, so the COMMENT part is InflGzCom3.arm_COMMENT_core. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun InflateInvC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflA_Check1 InflA_Check2 Callee6c InflGzChk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflGzHcrc2 InflGzHcrc3 InflGzCom1 InflGzCom2 InflGzComM InflGzCom3 InflGzName1 InflGzName2 InflGzNameM.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflArmN6.   (* P4c (pc-inflate U5): the N-forms *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.cks Require CkModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Common Require CkZAgree.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac symex_read_hook ::= p4c_hook.   (* P4c (pc-inflate U5): the cells4 read branch (InflArmLib6) *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Section NameArm.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).

  (** FNAME clear: + 0x17a4 .. + 0x1aa0 .. + 0x18b8 (length := 0, mode := COMMENT; head is NULL) *)
  Lemma nm_skip : forall s c r R M,
    Z.land (is_flags s) 2048 = 0 -> cv_hd v = 0 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1798))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18ac))) (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)) s6u_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    intros s c r R M Hf Hhd HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (cm_flags_b1 v s M (is6_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 8 = 0) by (apply (proj2 (flagb1_bit (is_flags s) 3 ltac:(lia))); exact Hf).
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symex ilS 12%nat [false; true] [RVal (EVar 45%nat); RVal (ELit 0)] (@nil (Z * expr)) [(45%nat, 256)] v r [fb] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1798))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMS LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ =>
                let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [ reflexivity | f_equal; lia | match goal with |- ?GG => idtac "NMS REG" GG end ] end
            | match goal with |- ?GG => idtac "NMS CLOSE LEFT" GG end ].
  Qed.

  (** FNAME set and no input: + 0x17a4 .. + 0x2564 (s10 := the return code) .. the leave *)
  Lemma nm_dry : forall s c r R M,
    Z.land (is_flags s) 2048 <> 0 -> ir_have r = 0 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1798))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
      /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros s c r R M Hf Hh HM HRC HF HV RI.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (cm_flags_b1 v s M (is6_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 8 <> 0) by (intros E; apply Hf; apply (proj1 (flagb1_bit (is_flags s) 3 ltac:(lia))); exact E).
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symex ilS 12%nat [true; true] [RVal (EVar 45%nat); RVal (EVar 46%nat)] (@nil (Z * expr)) [(45%nat, 256); (46%nat, 2 ^ 64)] v r
      [fb; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1798))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMD LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ =>
                let G := fresh "G" in symex_reg HR1 n as G; rewrite G; first [ reflexivity | apply zw_neg_mod | match goal with |- ?GG => idtac "NMD REG" GG end ] end
            | match goal with |- ?GG => idtac "NMD CLOSE LEFT" GG end ].
  Qed.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6_clear M -> ROM M.
  Hypothesis CRC : crc32_run6j ROM.

  (** the header crc over the name bytes taken: + 0x185c .. crc32(check, next, copy) .. + 0x1884 (ra := 16209,
      check := the result) .. + 0x1894 *)
  Lemma nmx_crc : forall s c r copy len R M,
    hcrc_on s = true -> 0 < copy <= ir_have r -> 0 <= len < 256 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    CML v r copy R -> getr R 24 = zw len -> 4 <= ir_next r ->   (* P4c *)
    exists R1 M1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1850))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1888))) M1 s6u_rom)
      /\ CMX v r copy len R1 /\ LMEM v (mkW (cm_s1 s c r copy) c r) M1 /\ RETC v (mkW (cm_s1 s c r copy) c r) M1
      /\ MFRAME v (ir_put r) (ir_put r) M M1 /\ 0 <= is_check (cm_s1 s c r copy) < 2 ^ 64.
  Proof.
    intros s c r copy len R M Hon Hc Hl Hwr Hck HM HRC RI CI HL H23 HN4. pose proof Hon as Hon0.
    destruct HL as (HF & G24 & G9 & G22 & G18 & G25 & G11 & G19 & G20 & G26 & G21). open_fixa HF.
    open_ictx C. open_lmem HM. open_retc HRC. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6_check_h _ _ _ _ Msc) as C32.
    pose proof (cm_flags_b1 v s M (is6_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    unfold hcrc_on in Hon. apply andb_prop in Hon. destruct Hon as [F1 W1].
    apply Bool.negb_true_iff, Z.eqb_neq in F1. apply Bool.negb_true_iff, Z.eqb_neq in W1.
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 <> 0) by (intros E; apply F1; apply (proj1 (flagb1_bit (is_flags s) 1 ltac:(lia))); exact E).
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symexP cmx_pins ilNx 14%nat [false; false] [RVal (EVar 49%nat); RVal (EVar 50%nat); RVal (EVar 51%nat)] [(26, EAdd (EVar 43%nat) (EVar 44%nat))]
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 256); (49%nat, 256); (50%nat, 8); (51%nat, 2 ^ 64)] v r
      [ir_next r + copy; copy; 2 ^ 64 - 1 - (cv_I0 v + ir_next r); len; fb; is_wrap s; is_check s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1850))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMC1 LEFT" G end.
    symex_reg HR1 (10%bv : reg) as A10. symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (12%bv : reg) as A12. symex_reg HR1 (1%bv : reg) as A1.
    assert (A2 : getr R1 2 = zw (cv_sp v - 256)) by (rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2).
    set (n := Z.to_nat copy).
    assert (Hn : Z.of_nat n = copy) by (subst n; apply Z2Nat.id; lia).
    set (d := cbytes (arr_get (ic_input c)) (ir_next r) n).
    assert (Hlen : length d = n) by (subst d; apply cbytes_length).
    pose proof (cells4_rdn_bytes M (cv_I0 v) (cv_NI v) (arr_get (ic_input c)) (ir_next r) n Minp   (* P4c *)
                  HN4 ltac:(rewrite Hn; clear - Hc Rnx0 Rhv0 Rnh; lia) ltac:(clear - CI0; lia) ltac:(clear - CI0; lia)) as Hrdn.
    fold d in Hrdn. rewrite <- Hlen in Hrdn.
    destruct (CRC M R1 (is_check s) (cv_I0 v + ir_next r) d (cv_sp v - 256) (zw (addr! (AddrU.f_inflate + 0x1878))) Hrdn
                ltac:(clear - Hck; lia) ltac:(clear - CI0 Rnx0; lia)
                ltac:(rewrite Hlen, Hn; clear - CI0 Hc Rnx0 Rhv0 Rnh; lia) ltac:(rewrite Hlen, Hn; clear - CI0 Hc Rhv0 Rnh Rnx0; lia)
                ltac:(unfold CRC_FR6J; clear - Csp; lia) ltac:(clear - Csp; lia))
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { intros x Hx. apply Mmap_f. unfold CRC_FR6J in Hx. clear - Hx. lia. }
    { rewrite Hlen, Hn. intros _. specialize (CfI ltac:(clear - CI0; lia)). unfold sep, CRC_FR6J in *. clear - CfI Hc Rnx0 Rhv0 Rnh CI0 HN4. lia. }   (* P4c item 5 *)
    { apply ROMok. exact Mrod. }
    { apply ret_ok_lit; [lia | reflexivity]. }
    { exact A1. }
    { exact A2. }
    { exact A10. }
    { change (reg_get R1 11) with (getr R1 11). rewrite A11. reflexivity. }
    { change (reg_get R1 12) with (getr R1 12). rewrite A12, Hlen, Hn. reflexivity. }
    assert (Hbm : Forall (fun b => 0 <= b < 256) (map bv_unsigned d)).
    { apply Forall_forall. intros b Hb. apply in_map_iff in Hb. destruct Hb as (y & <- & _).
      pose proof (bv_unsigned_in_range _ y) as Ry. unfold bv_modulus in Ry. change (2 ^ Z.of_N 8) with 256 in Ry. exact Ry. }
    assert (EC0 : CkModel.crc32_z_model (cv_I0 v + ir_next r) (is_check s) (map bv_unsigned d) = icrc32_upd (is_check s) (map bv_unsigned d))
      by (rewrite CkZAgree.crc32_z_agree by exact Hbm; reflexivity).
    set (A := icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) copy)).
    assert (EC : CkModel.crc32_z_model (cv_I0 v + ir_next r) (is_check s) (map bv_unsigned d) = A).
    { rewrite EC0. subst A d. f_equal.
      pose proof (bZ_cbytes (ic_input c) (ir_next r) n) as HbZ. rewrite Hn in HbZ. apply HbZ.
      intros i Hi. apply Cinb. clear - Hi Hc Rnx0 Rhv0 Rnh. lia. }
    assert (HA32 : 0 <= A < 2 ^ 32) by (rewrite <- EC, EC0; apply icrc32_upd_range32; exact Hbm).
    rewrite EC in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) M mem3).
    { eapply agree_out_weaken; [exact AG|]. intros x Hx. unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6J in *. cbn in Hx |- *. clear - Hx. lia. }
    pose proof (LMEM_agree_scratch v C s c r M mem3 HM Hput AG' Hgrow) as HM3.
    pose proof (RETC_agree_scratch v C (mkW s c r) M mem3 HRC AG') as HRC3.
    assert (HF3 : MFRAME v (ir_put r) (ir_put r) M mem3).
    { split; [lia|]. split; [exact Hgrow|].
      intros x N1 N2 N3 N4. rewrite (AG x) by (unfold in_franges, CRC_FR6J, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity. }
    assert (P27 : getr R2 8 = zw (cv_S v)) by (rewrite (Hfr2 (8%bv : reg) eq_refl), (Hfr1 (8%bv : reg) eq_refl); exact G27).
    assert (P8 : getr R2 18 = zw (cv_ZP v)) by (rewrite (Hfr2 (18%bv : reg) eq_refl), (Hfr1 (18%bv : reg) eq_refl); exact G8).
    assert (P24 : getr R2 23 = zw (ir_have r)) by (rewrite (Hfr2 (23%bv : reg) eq_refl), (Hfr1 (23%bv : reg) eq_refl); exact G24).
    assert (P9 : getr R2 9 = zw (cv_P0 v + ir_put r)) by (rewrite (Hfr2 (9%bv : reg) eq_refl), (Hfr1 (9%bv : reg) eq_refl); exact G9).
    assert (P22 : getr R2 25 = zw (ir_hold r)) by (rewrite (Hfr2 (25%bv : reg) eq_refl), (Hfr1 (25%bv : reg) eq_refl); exact G22).
    assert (P18 : getr R2 19 = zw (ir_bits r)) by (rewrite (Hfr2 (19%bv : reg) eq_refl), (Hfr1 (19%bv : reg) eq_refl); exact G18).
    assert (P19 : getr R2 20 = zw (cv_I0 v + (ir_next r + copy))) by (rewrite (Hfr2 (20%bv : reg) eq_refl), (Hfr1 (20%bv : reg) eq_refl); exact G19).
    assert (P20 : getr R2 21 = zw copy) by (rewrite (Hfr2 (21%bv : reg) eq_refl), (Hfr1 (21%bv : reg) eq_refl); exact G20).
    assert (P26 : getr R2 27 = zw copy) by (rewrite (Hfr2 (27%bv : reg) eq_refl), (Hfr1 (27%bv : reg) eq_refl); exact G26).
    assert (P21 : getr R2 22 = zw (2 ^ 64 - 1 - (cv_I0 v + ir_next r))) by (rewrite (Hfr2 (22%bv : reg) eq_refl), (Hfr1 (22%bv : reg) eq_refl); exact G21).
    assert (P23 : getr R2 24 = zw len) by (rewrite (Hfr2 (24%bv : reg) eq_refl), (Hfr1 (24%bv : reg) eq_refl); exact H23).
    assert (P3 : getr R2 3 = getr (cv_R0 v) 3) by (rewrite (Hfr2 (3%bv : reg) eq_refl), (Hfr1 (3%bv : reg) eq_refl); exact G3).
    assert (P4 : getr R2 4 = getr (cv_R0 v) 4) by (rewrite (Hfr2 (4%bv : reg) eq_refl), (Hfr1 (4%bv : reg) eq_refl); exact G4).
    clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Mleftc Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
    clear Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb C16 C16b C32 C25 Mret.
    pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. unfold mapped in *.
    (* + 0x1884 .. + 0x1894: ra := 16209, check := the result *)
    arm_symexP [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (10, EVar 49%nat);
                (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (19, EVar 41%nat);
                (20, EAdd (EVar 43%nat) (EVar 45%nat)); (21, EVar 46%nat); (27, EVar 46%nat); (22, EVar 47%nat); (24, EVar 48%nat)]
      ilNx 10%nat (@nil bool) [RVal (ELit 16209)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 256); (49%nat, 2 ^ 32)] v r
      [ir_next r + copy; copy; 2 ^ 64 - 1 - (cv_I0 v + ir_next r); len; A] NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1878))) mem3 s6u_rom) R3 HR3 Hfr3 Hms3.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMC2 LEFT" G end.
    set (M4 := wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) in *.
    assert (Es1 : cm_s1 s c r copy = iset_check s A) by (unfold cm_s1; rewrite Hon0; reflexivity).
    rewrite Es1.
    assert (HM4 : LMEM v (mkW (iset_check s A) c r) M4).
    { apply (LMEM_store_scalar v C s c r _ mem3 40 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_check_h mem3 (cv_S v) _ s A (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    exists R3, M4. split.
    { apply (msteps_trans _ _ (mkst R1 (Z_to_bv 64 AddrU.f_crc32) M s6u_rom)); [by_run Hms1|].
      apply (msteps_trans _ _ (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1878))) mem3 s6u_rom)); [by_run Hms2|].
      subst M4. by_run Hms3. }
    split.
    { unfold CMX, LFIXa, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
        first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
              | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR3 n as G; rewrite G; reflexivity end
              | match goal with |- ?GG => idtac "NMC CMX LEFT" GG end ]. }
    split; [exact HM4|]. split; [subst M4; retc_tower C HRC3|].
    split; [subst M4; apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF3 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]|].
    change (is_check (iset_check s A)) with A. lia.
  Qed.
End NameArm.

Section ArmNAME.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6_clear M -> ROM M.
  Hypothesis CRC : crc32_run6j ROM.
  Hypothesis CRCN : crc32_null_run6j ROM.

  (** NAME's code from its entry *)
  Lemma arm_NAME_core : forall v s c r R M, ictx v ->
    is_mode s = NAME -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1798))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_NAME (mkW s c r)) R' M' pc'.
  Proof.
    intros v s c r R M C Hmode Hhd Hck HM HRC HX HF HV RI CI HN4.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (Z.eq_dec (Z.land (is_flags s) 2048) 0) as [F0 | F1].
    - (* FNAME clear *)
      rewrite (arm_NAME_skip_run s c r F0).
      destruct (nm_skip v C s c r R M F0 Hhd HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
      set (Ma := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) in *.
      set (M1 := wbytes Ma (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)) in *.
      assert (HMa : LMEM v (mkW (iset_length s 0) c r) Ma).
      { apply (LMEM_store_scalar v C s c r _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_length_h M (cv_S v) _ s 0 (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM1 : LMEM v (mkW (iset_mode (iset_length s 0) COMMENT) c r) M1).
      { apply (LMEM_store_scalar v C _ c r _ Ma 8 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h Ma (cv_S v) _ _ COMMENT (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HRC1 : RETC v (mkW (iset_mode (iset_length s 0) COMMENT) c r) M1) by (subst M1 Ma; retc_tower C HRC).
      assert (HX1 : LX v (mkW (iset_mode (iset_length s 0) COMMENT) c r)).
      { apply (LX_step0 v s c r _ c r HX NH NB); try reflexivity; first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
      destruct (arm_COMMENT_core ROM ROMok CRC CRCN v (iset_mode (iset_length s 0) COMMENT) c r R1 M1 C eq_refl Hhd Hck HM1 HRC1 HX1 HF1 HV1 RI CI HN4)
        as (R' & M' & pc' & Hms2 & HP2).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (arm_post_chain v (mkW s c r) (mkW (iset_mode (iset_length s 0) COMMENT) c r) M M1); [| | exact HP2].
      { unfold same_blocks; cbn [w_s]. split; [reflexivity | split; reflexivity]. }
      cbn [w_r]. subst M1 Ma.
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
    - destruct (Z.eq_dec (ir_have r) 0) as [H0 | H1].
      + (* FNAME set, no input *)
        rewrite (arm_NAME_dry_run s c r F1 H0).
        destruct (nm_dry v C s c r R M F1 H0 HM HRC HF HV RI) as (R1 & Hms1 & HL1).
        exists R1, M, pc6_leave. split; [exact Hms1|].
        cbn [arm_post w_r]. split; [reflexivity|]. split; [| apply MFRAME_refl].
        split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl | exact HL1].
      + (* the scan *)
        destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len] eqn:Esz.
        rewrite (arm_NAME_scan_run s c r copy len F1 H1 Esz).
        destruct (nm_entry v C s c r R M F1 ltac:(lia) HM HF HV RI CI) as (R1 & Hms1 & HL1).
        destruct (nml_loop v C (Z.to_nat (ir_have r)) s c r 0 R1 M 0 HM Hhd RI CI ltac:(lia) ltac:(lia) HL1 HN4)
          as (R2 & Hms2 & HL2 & H23 & Hcp & Hln).
        rewrite Z.sub_0_r, <- scan_zero_sz, Esz in HL2, H23, Hcp, Hln. cbn [fst snd] in HL2, H23, Hcp, Hln.
        assert (Hc : 0 < copy <= ir_have r) by (clear - Hcp; lia).
        set (s1 := cm_s1 s c r copy). set (r1 := cm_r1 r copy).
        assert (Es1w : is_wrap s1 = is_wrap s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1b : is_wbits s1 = is_wbits s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1f : is_flags s1 = is_flags s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1m : is_mode s1 = is_mode s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1h : is_havedict s1 = is_havedict s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1k : is_back s1 = is_back s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1d : is_head s1 = is_head s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (SB1 : same_blocks s s1) by (subst s1; unfold cm_s1, same_blocks; destruct (hcrc_on s); (split; [reflexivity | split; reflexivity])).
        assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
        assert (E1h : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity.
        rewrite wrap32_id in E1h by (clear - Hc Rhv0 Rnh Rnx0 CI0; lia).
        assert (RI1 : RINV (cv_NI v) (cv_NO v) r1).
        { unfold RINV. rewrite E1n, E1h. change (ir_put r1) with (ir_put r). change (ir_left r1) with (ir_left r).
          change (ir_in r1) with (ir_in r). change (ir_out r1) with (ir_out r). change (ir_bits r1) with (ir_bits r).
          change (ir_hold r1) with (ir_hold r). clear - Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Hc.
          repeat split; first [assumption | lia]. }
        assert (PRE : exists R3 M3,
                   msteps s6u_segs (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1850))) M s6u_rom) (mkst R3 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1888))) M3 s6u_rom)
                   /\ CMX v r copy len R3 /\ LMEM v (mkW s1 c r) M3 /\ RETC v (mkW s1 c r) M3
                   /\ MFRAME v (ir_put r) (ir_put r) M M3 /\ 0 <= is_check s1 < 2 ^ 64).
        { destruct (hcrc_on s) eqn:Hon.
          - exact (nmx_crc v C ROM ROMok CRC s c r copy len R2 M Hon Hc Hln Hwr Hck HM HRC RI CI HL2 H23 HN4).
          - destruct (nmx_nocrc v C s c r copy len R2 M Hon Hc Hln HM RI Hwr HL2 H23) as (R3 & Hms3 & HX3).
            assert (Es : s1 = s) by (subst s1; unfold cm_s1; rewrite Hon; reflexivity). rewrite Es.
            exists R3, M. split; [exact Hms3|]. split; [exact HX3|]. split; [exact HM|]. split; [exact HRC|].
            split; [apply MFRAME_refl | exact Hck]. }
        destruct PRE as (R3 & M3 & Hms3 & HX3 & HM3 & HRC3 & HF3 & Hck3).
        assert (HM3r : LMEM v (mkW s1 c r1) M3) by (apply (LMEM_regs v s1 c r c r1 M3 HM3); reflexivity).
        assert (HX1 : LX v (mkW s1 c r1)).
        { apply (LX_step0 v s c r s1 c r1 HX NH NB);
            first [ exact Es1w | exact Es1b | exact Es1f | rewrite Es1m; exact Xlive | reflexivity | exact Xret | exact Xmsg
                  | exact Es1h | rewrite Es1m, Es1k; exact Xbk | (rewrite Es1m; reflexivity) ]. }
        destruct (Z.eq_dec len 0) as [L0 | L1].
        * (* the name ends here: length := 0, COMMENT *)
          subst len. cbn [Z.eqb negb].
          destruct (nmx_ok v C s1 c r copy R3 M3 Hc HM3 RI HX3) as (R4 & Hms4 & HF4 & HV4).
          set (Ma := wbytes M3 (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) in *.
          set (M4 := wbytes Ma (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)) in *.
          assert (HMa : LMEM v (mkW (iset_length s1 0) c r1) Ma).
          { apply (LMEM_store_scalar v C s1 c r1 _ M3 108 _ HM3r); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
            apply (is6_upd_length_h M3 (cv_S v) _ s1 0 (lm_sc _ _ _ HM3r)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
          assert (HM4 : LMEM v (mkW (iset_mode (iset_length s1 0) COMMENT) c r1) M4).
          { apply (LMEM_store_scalar v C _ c r1 _ Ma 8 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
            apply (is6_upd_mode_h Ma (cv_S v) _ _ COMMENT (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
          assert (HRC4 : RETC v (mkW (iset_mode (iset_length s1 0) COMMENT) c r1) M4) by (subst M4 Ma; retc_tower C HRC3).
          assert (HX4 : LX v (mkW (iset_mode (iset_length s1 0) COMMENT) c r1)).
          { apply (LX_step0 v s1 c r1 _ c r1 HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB)); try reflexivity;
              first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
          destruct (arm_COMMENT_core ROM ROMok CRC CRCN v (iset_mode (iset_length s1 0) COMMENT) c r1 R4 M4 C eq_refl
                      Hhd Hck3 HM4 HRC4 HX4 HF4 HV4 RI1 CI ltac:(rewrite E1n; clear - HN4 Hc; lia)) as (R' & M' & pc' & Hms5 & HP5).
          exists R', M', pc'. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
            eapply msteps_trans; [exact Hms4 | exact Hms5]. }
          apply (arm_post_chain v (mkW s c r) (mkW (iset_mode (iset_length s1 0) COMMENT) c r1) M M4); [| | exact HP5].
          { cbn [w_s]. unfold same_blocks in *. change (is_self_blk (iset_mode (iset_length s1 0) COMMENT)) with (is_self_blk s1).
            change (is_window_blk (iset_mode (iset_length s1 0) COMMENT)) with (is_window_blk s1).
            change (is_wbits (iset_mode (iset_length s1 0) COMMENT)) with (is_wbits s1). exact SB1. }
          cbn [w_r]. subst M4 Ma. change (ir_put r1) with (ir_put r).
          apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
          apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF3 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        * (* the name goes on: leave *)
          rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
          destruct (nmx_leave v C s1 c r copy len R3 M3 Hc ltac:(clear - Hln L1; lia) HM3 HRC3 RI HX3) as (R4 & Hms4 & HL4).
          exists R4, M3, pc6_leave. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
          cbn [arm_post w_r]. split; [reflexivity|]. split; [| exact HF3].
          split; [exact HM3r|]. split; [exact HX1|]. split; [exact SB1 | exact HL4].
  Qed.

  Theorem arm_NAME_sim : arm_stmt0N NAME.   (* P4c: the N-form *)
  Proof.
    intros v w R M (HN4 & _) HD0 C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode. cbn [w_r] in HN4.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_ref (cv_flush v) NAME) with arm_NAME.
    change (arm6_pc NAME) with (addr! (AddrU.f_inflate + 0x1798)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (arm_NAME_core v s c r R M C Hmode HD0 (hc_sr_check s SR) HM HRC HX HF HV RI CI HN4).
  Qed.
End ArmNAME.
End FXG.
