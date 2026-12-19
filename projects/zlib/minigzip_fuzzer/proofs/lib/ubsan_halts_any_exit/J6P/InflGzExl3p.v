(*         (P2-C, 2026-10-30): the P twin of J6U/InflGzExl3.v (      , E12). EXLEN after its NEEDBITS on the dsl plain
(* symoff: moved to the 1.4 link (zl14-85kb) *)
   image (inflate + 0xef8): length := hold (S + 92); no header crc -> + 0xf1c INITBITS, + 0xf6c mode := EXTRA, into
   EXTRA's code at + 0xf74 (exl_tail_nocrc). With it (+ 0xf28) see InflGzExl4p. LFIX holds throughout. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflGzCom1p InflGzExt1p InflGzExl1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Definition elje_pins : list (Z * expr) := arm_pins ++ [(12, EVar 45%nat)].

(** `sw s6, 92(s9)` stores hold's low word: the length field is wrap32 hold *)
Lemma exl_le4_wrap32 : forall x, Z_to_le_bytes 4 x = Z_to_le_bytes 4 (wrap32 x).
Proof.
  intros x. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  symmetry. exact (SymExec.Z_to_le_bytes_mod 4 x).
Qed.

Section ExlTail.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_elje HJ :=
    let X := fresh in pose proof HJ as X; unfold ELJE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G12 & G26); open_fix HF.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR1 n as G; rewrite G; reflexivity end
          | match goal with |- ?GG => idtac "ELT CLOSE LEFT" GG end ].

  Lemma exl_tail_nocrc : forall s c r R M,
    hcrc_on s = false -> cv_hd v = 0 -> 0 <= is_wrap s < 8 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> ELJE v (is_flags s mod 2 ^ 32) c r R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c)))
           (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) s6p_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R1.
  Proof.
    intros s c r R M Hon Hhd Hwr HM RI HJ. open_elje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    unfold hcrc_on in Hon.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [F0 | F1].
    - assert (F0' : Z.land (is_flags s mod 2 ^ 32) 512 = 0) by (rewrite land_mod32_m by lia; exact F0).
      arm_symexP elje_pins ilS 14%nat [true; true] [RVal (ELit 0)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "ELTN0 LEFT" G end.
      exists R1. split; [by_run Hms|].
      unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
    - assert (W0 : Z.land (is_wrap s) 4 = 0).
      { rewrite (proj2 (Z.eqb_neq _ _) F1) in Hon. cbn [negb andb] in Hon. apply Bool.negb_false_iff in Hon. apply Z.eqb_eq. exact Hon. }
      assert (F1' : Z.land (is_flags s mod 2 ^ 32) 512 <> 0) by (rewrite land_mod32_m by lia; exact F1).
      arm_symexP elje_pins ilS 16%nat [true; false; false] [RVal (ELit 0); RVal (EVar 46%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 32); (46%nat, 8)] v r
        [is_flags s mod 2 ^ 32; is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "ELTN1 LEFT" G end.
      exists R1. split; [by_run Hms|].
      unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.
End ExlTail.
End FXG.
