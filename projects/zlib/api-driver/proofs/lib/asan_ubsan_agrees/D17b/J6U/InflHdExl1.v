(* E13 remainder (          ): EXLEN's head blocks (cv_hd v = H <> 0). FEXTRA clear, + 0x13ec: head->extra := Z_NULL
   (`sd zero, 24(head)`, + 0x1400), a1 := flush, a3 := s0, mode := EXTRA, into EXTRA's code at + 0x14b8 (exlh_clear).
   After NEEDBITS(16), + 0x1470: length := hold (+ 0x1474), head->extra_len := hold (`sw s6, 32(head)`, + 0x1488),
   a1 := flush, a3 := s0, then E12's walk from + 0x1494: no header crc (exlh_tail_nocrc) or the crc32 call
   (exlh_tc_call). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6 IS6h InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_Check1 Callee6c InflGzChk InflGzHcrc2 InflGzLib InflGzExt1
  InflGzExl1 InflGzExlM InflGzExl3 InflGzExl4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflHdS InflHd1 InflHd2 InflHdTm1 InflHdFl1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section ExlHead.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_elje HJ :=
    let X := fresh in pose proof HJ as X; unfold ELJE in X;
    destruct X as (HF & G12 & G9 & G22 & G24 & G25); open_fix HF.
  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia | match goal with |- ?GG => idtac "EXLH REG" GG end ] end
          | lia
          | match goal with |- ?GG => idtac "EXLH CLOSE LEFT" GG end ].

  (** FEXTRA clear, a header: + 0x13ec .. head->extra := NULL .. mode := EXTRA .. + 0x14b8 *)
  Lemma exlh_clear : forall s c r R M hb g,
    cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x13e0))) M s6u_rom)
                 (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac)))
                    (wbytes (wbytes M (zw (cv_hd v + 24)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) s6u_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    intros s c r R M hb g Hhd HC HH HM HF HV RI.
    pose proof (hfield_off_136 v hb g 24 8 HC ltac:(lia) ltac:(lia) ltac:(lia)) as Hsep136.
    open_ictx C. open_lmem HM. open_frame Mfr. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_head_h _ _ _ _ Msc) as C48.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _). unfold mapped in Hhmap.
    arm_symex ilS 14%nat [false; true] [RVal (EVar 45%nat); RVal (EVar 35%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 63)] v r [cv_hd v]
      NoVals (famA c s) (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x13e0))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXLHC LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** no header crc, a header: + 0x1470 .. length, head->extra_len .. mode := EXTRA .. + 0x14b8 *)
  Lemma exlh_tail_nocrc : forall s c r R M hb g,
    hcrc_on s = false -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> 0 <= is_wrap s < 8 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> ELJE v (is_flags s mod 2 ^ 32) c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac)))
           (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v + 32)) (Z_to_le_bytes 4 (ir_hold r)))
                   (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) s6u_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R1.
  Proof.
    intros s c r R M hb g Hon Hhd HC HH Hwr HM RI HJ.
    pose proof (hfield_off_136 v hb g 32 4 HC ltac:(lia) ltac:(lia) ltac:(lia)) as Hsep136.
    pose proof (hstruct_off_S v hb g HC) as HsepS.
    open_elje HJ. open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _). unfold mapped in Hhmap.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    unfold hcrc_on in Hon.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [F0 | F1].
    - assert (F0' : Z.land (is_flags s mod 2 ^ 32) 512 = 0) by (rewrite land_mod32_m by lia; exact F0).
      arm_symexP elje_pins ilS 16%nat [false; true; true] [RVal (EVar 46%nat); RVal (EVar 35%nat)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 63)] v r [is_flags s mod 2 ^ 32; cv_hd v] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXLHN0 LEFT" G end.
      exists R1. split; [by_run Hms|].
      unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0).
      { rewrite (proj2 (Z.eqb_neq _ _) F1) in Hon. cbn [negb andb] in Hon. apply Bool.negb_false_iff in Hon. apply Z.eqb_eq. exact Hon. }
      assert (F1' : Z.land (is_flags s mod 2 ^ 32) 512 <> 0) by (rewrite land_mod32_m by lia; exact F1).
      arm_symexP elje_pins ilS 18%nat [false; true; false; false] [RVal (EVar 46%nat); RVal (EVar 35%nat); RVal (EVar 47%nat)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 2 ^ 63); (47%nat, 8)] v r [is_flags s mod 2 ^ 32; cv_hd v; is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXLHN1 LEFT" G end.
      exists R1. split; [by_run Hms|].
      unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** the header crc on, a header: + 0x1470 .. length, head->extra_len, hold's two bytes .. the crc32 call *)
  Lemma exlh_tc_call : forall s c r R M hb g,
    hcrc_on s = true -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> ELJE v (is_flags s mod 2 ^ 32) c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 AddrU.f_crc32)
           (wbytes (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_hd v + 32)) (Z_to_le_bytes 4 (ir_hold r)))
              (zw (cv_sp v - 256 + 148)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 256 + 149)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8))) s6u_rom)
      /\ ECALL v r s R1.
  Proof.
    intros s c r R M hb g Hon Hhd HC HH Hwr Hck HM RI HJ.
    pose proof (hfield_off_136 v hb g 32 4 HC ltac:(lia) ltac:(lia) ltac:(lia)) as Hsep136.
    pose proof (hstruct_off_S v hb g HC) as HsepS.
    assert (Hsep148 : cv_sp v - 256 + 150 <= cv_hd v + 32 \/ cv_hd v + 36 <= cv_sp v - 256 + 136).
    { destruct HC as (HCf & _).
      destruct (Z_le_gt_dec (cv_sp v - 256 + 150) (cv_hd v + 32)) as [A | A]; [left; exact A|].
      destruct (Z_le_gt_dec (cv_hd v + 36) (cv_sp v - 256 + 136)) as [B | B]; [right; exact B|].
      exfalso. destruct (HCf (Z.max (cv_hd v + 32) (cv_sp v - 256 + 136))) as (N1 & _); [unfold hfp6; left; lia|].
      apply N1. unfold INF_FRAME, INF_SCRATCH. lia. }
    open_elje HJ. open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _). unfold mapped in Hhmap.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6_check_h _ _ _ _ Msc) as C32.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    unfold hcrc_on in Hon. apply andb_prop in Hon. destruct Hon as [F1 W1].
    apply Bool.negb_true_iff, Z.eqb_neq in F1. apply Bool.negb_true_iff, Z.eqb_neq in W1.
    assert (F1' : Z.land (is_flags s mod 2 ^ 32) 512 <> 0) by (rewrite land_mod32_m by lia; exact F1).
    arm_symexP elje_pins ilS 28%nat [false; true; false; true; true] [RVal (EVar 48%nat); RVal (EVar 35%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)]
      (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 8); (47%nat, 2 ^ 64); (48%nat, 2 ^ 63)] v r
      [is_flags s mod 2 ^ 32; is_wrap s; is_check s; cv_hd v] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXLHTC LEFT" G end.
    exists R1. split; [by_run Hms1|].
    unfold ECALL. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; reflexivity end
            | match goal with |- ?GG => idtac "EXLHTC CLOSE LEFT" GG end ].
  Qed.
End ExlHead.
End FXG.
