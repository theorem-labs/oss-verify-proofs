(*        (E12,           ): EXLEN after its NEEDBITS (inflate + 0x1470): length := hold (S + 108); no header crc ->
   INITBITS, mode := EXTRA, into EXTRA's code at + 0x14b8 (exl_tail_nocrc); with it (+ 0x1538): the two bytes go to
   sp + 148 / 149, crc32(check, sp + 148, 2), check := the result, INITBITS, a1 := flush, a3 := s0, mode := EXTRA
   (exl_tail_crc). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_Check1 Callee6c InflGzChk InflGzHcrc2 InflGzLib InflGzExt1 InflGzExl1 InflGzExlM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require CkZAgree.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition elje_pins : list (Z * expr) :=
  [(2, EVar 32%nat); (8, EVar 33%nat); (13, EVar 34%nat); (18, EVar 34%nat); (11, EVar 35%nat); (1, ELit 16209);
   (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (26, EAdd (EVar 43%nat) (EVar 44%nat));
   (12, EVar 45%nat)].

(** `sw s6, 92(s11)` stores hold's low word: the length field is wrap32 hold *)
Lemma exl_le4_wrap32 : forall x, Z_to_le_bytes 4 x = Z_to_le_bytes 4 (wrap32 x).
Proof.
  intros x. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  symmetry. exact (SymExec.Z_to_le_bytes_mod 4 x).
Qed.

Section ExlTail.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_elje HJ :=
    let X := fresh in pose proof HJ as X; unfold ELJE in X;
    destruct X as (HF & G12 & G9 & G22 & G24 & G25); open_fix HF.

  Lemma exl_tail_nocrc : forall s c r R M,
    hcrc_on s = false -> cv_hd v = 0 -> 0 <= is_wrap s < 8 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> ELJE v (is_flags s mod 2 ^ 32) c r R ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x14ac)))
           (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) s6u_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R1.
  Proof.
    intros s c r R M Hon Hhd Hwr HM RI HJ. open_elje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    unfold hcrc_on in Hon.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [F0 | F1].
    - assert (F0' : Z.land (is_flags s mod 2 ^ 32) 512 = 0) by (rewrite land_mod32_m by lia; exact F0).
      arm_symexP elje_pins ilS 12%nat [true; true] [RVal (ELit 0)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "ELTN0 LEFT" G end.
      exists R1. split; [by_run Hms|].
      unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. repeat match goal with |- _ /\ _ => split end;
        first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
              | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; reflexivity end
              | match goal with |- ?GG => idtac "ELTN0 CLOSE LEFT" GG end ].
    - assert (W0 : Z.land (is_wrap s) 4 = 0).
      { rewrite (proj2 (Z.eqb_neq _ _) F1) in Hon. cbn [negb andb] in Hon. apply Bool.negb_false_iff in Hon. apply Z.eqb_eq. exact Hon. }
      assert (F1' : Z.land (is_flags s mod 2 ^ 32) 512 <> 0) by (rewrite land_mod32_m by lia; exact F1).
      arm_symexP elje_pins ilS 14%nat [true; false; false] [RVal (ELit 0); RVal (EVar 46%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 8)] v r
        [is_flags s mod 2 ^ 32; is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1464))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "ELTN1 LEFT" G end.
      exists R1. split; [by_run Hms|].
      unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. repeat match goal with |- _ /\ _ => split end;
        first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
              | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; reflexivity end
              | match goal with |- ?GG => idtac "ELTN1 CLOSE LEFT" GG end ].
  Qed.
End ExlTail.
End FXG.
