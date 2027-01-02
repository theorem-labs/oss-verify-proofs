(*         (P2-C, 2026-10-30): the P twin of J6U/InflGzName1.v (      , E12). NAME's byte loop on the dsl plain image
(* symoff: moved to the 1.4 link (zl14-85kb) *)
   (inflate + 0x11bc .. + 0x1204, exit + 0x1208) and its entry (+ 0x1184). The same loop as COMMENT's (InflGzCom1p:
   LFIXc, CMLx, CML, cml_pins, sz_step), at other addresses, with the same registers. *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflGzCom1p.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac symex_read_hook ::= p4c_hook.   (* P4c: the cells4 read branch (InflArmLib6p) *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* the loop head and its exit; the input byte at s0 is family 0 at index next + k (var 45) *)
Definition ilNm : cfg := ilSx [(addr! (AddrP.f_inflate + 0x11b4)); (addr! (AddrP.f_inflate + 0x1200))] [AV (EAdd (EVar 43%nat) (EVar 45%nat)) 0 1 0 (EVar 45%nat)].

Section NameLoop.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixc HF :=
    let X := fresh in pose proof HF as X; unfold LFIXc, INF_FRAME in X;
    destruct X as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G3 & G4).

  Ltac cml_reg HR1 Hfr Hbm :=
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | f_equal; lia | cbn [famA]; rewrite Hbm; reflexivity
                    | cbn [famA]; rewrite Z.add_0_r, Hbm; reflexivity
                    | match goal with |- ?GG => idtac "CML REG" GG end ] end ].
  Ltac cml_close HR1 Hfr Hbm :=
    unfold CML, CMLx, LFIXc, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
    first [ cml_reg HR1 Hfr Hbm
          | intros; discriminate
          | intros _; cml_reg HR1 Hfr Hbm
          | match goal with |- ?GG => idtac "CML CLOSE LEFT" GG end ].

  Lemma nml_trip : forall s c r k R M,
    LMEM v (mkW s c r) M -> cv_hd v = 0 -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> CML v r k R -> 4 <= ir_next r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11b4))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (if negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (k + 1 <? ir_have r)
                              then addr! (AddrP.f_inflate + 0x11b4) else addr! (AddrP.f_inflate + 0x1200))) M s6p_rom)
      /\ CMLx v r (k + 1) R1
      /\ (negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (k + 1 <? ir_have r) = true -> getr R1 14 = zw (k + 1 + 1))
      /\ getr R1 20 = zw (arr_get (ic_input c) (ir_next r + k)).
  Proof.
    intros s c r k R M HM Hhd RI CI Hk HL HN4.
    destruct HL as ((HF & G9 & G18 & G1 & G22 & G23 & G26 & G12 & G8 & G27) & G14). open_fixc HF.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (cells4_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Cinb; clear - Hk Rnx0 Rhv0 Rnh; lia).
    assert (Hbm : bmod (arr_get (ic_input c)) (ir_next r + k) = arr_get (ic_input c) (ir_next r + k))
      by (unfold bmod; apply Z.mod_small; exact Hby).
    destruct (Z.eqb_spec (arr_get (ic_input c) (ir_next r + k)) 0) as [B0 | B1]; cbn [negb andb].
    - assert (B0' : famA c s 0 (ir_next r + k) = 0) by (cbn [famA]; rewrite Hbm; exact B0).
      arm_symexP cml_pins ilNm 20%nat [true; true] [RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31)] v r [ir_next r + k; k] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11b4))) M s6p_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "NML0 LEFT" G end.
      exists R1. split; [by_run Hms|]. cml_close HR1 Hfr Hbm.
    - assert (B1' : famA c s 0 (ir_next r + k) <> 0) by (cbn [famA]; rewrite Hbm; exact B1).
      destruct (Z.ltb_spec (k + 1) (ir_have r)) as [K1 | K1]; cbn [andb].
      + arm_symexP cml_pins ilNm 20%nat [true; false; true] [RVal (ELit 0)] (@nil (Z * expr))
          [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31)] v r [ir_next r + k; k] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11b4))) M s6p_rom) R1 HR1 Hfr Hms.
        all: try arm_side.
        all: match goal with |- exists _, _ => idtac | |- ?G => idtac "NML1 LEFT" G end.
        exists R1. split; [by_run Hms|]. cml_close HR1 Hfr Hbm.
      + arm_symexP cml_pins ilNm 20%nat [true; false; false] [RVal (ELit 0)] (@nil (Z * expr))
          [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31)] v r [ir_next r + k; k] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11b4))) M s6p_rom) R1 HR1 Hfr Hms.
        all: try arm_side.
        all: match goal with |- exists _, _ => idtac | |- ?G => idtac "NML2 LEFT" G end.
        exists R1. split; [by_run Hms|]. cml_close HR1 Hfr Hbm.
  Qed.

  (** the whole scan from k: the loop's exit state is scan_zero's result *)
  Lemma nml_loop : forall n s c r k R M x,
    LMEM v (mkW s c r) M -> cv_hd v = 0 -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> (Z.to_nat (ir_have r - k) <= n)%nat -> CML v r k R -> 4 <= ir_next r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11b4))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1200))) M s6p_rom)
      /\ CMLx v r (fst (loopZ (ir_have r - k) (sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x))) R1
      /\ getr R1 20 = zw (snd (loopZ (ir_have r - k) (sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)))
      /\ k < fst (loopZ (ir_have r - k) (sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)) <= ir_have r
      /\ 0 <= snd (loopZ (ir_have r - k) (sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)) < 256.
  Proof.
    induction n as [|n IH]; intros s c r k R M x HM Hhd RI CI Hk Hn HL HN4; [lia|].
    destruct (nml_trip s c r k R M HM Hhd RI CI Hk HL HN4) as (R1 & Hms1 & HX1 & H14 & H19).
    pose proof (ic_I0 _ C) as CI0. pose proof RI as RI0. open_rinv RI0. pose proof CI as CI1. open_cinv CI1.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Cinb; clear - Hk Rnx0 Rhv0 Rnh; lia).
    rewrite loopZ_step by lia.
    change (sz_step (ic_input c) (ir_next r) (ir_have r) (k, x))
      with (negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (wrap32 (k + 1) <? ir_have r), (wrap32 (k + 1), arr_get (ic_input c) (ir_next r + k))).
    cbv beta iota. rewrite (wrap32_id (k + 1)) by lia.
    destruct (negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (k + 1 <? ir_have r)) eqn:CT; try rewrite CT in Hms1.
    - specialize (H14 eq_refl).
      apply andb_prop in CT. destruct CT as [_ C2]. apply Z.ltb_lt in C2.
      destruct (IH s c r (k + 1) R1 M (arr_get (ic_input c) (ir_next r + k)) HM Hhd RI CI ltac:(lia) ltac:(lia) (conj HX1 H14) HN4)
        as (R2 & Hms2 & HL2 & H19' & Hf2 & Hs2).
      replace (ir_have r - k - 1) with (ir_have r - (k + 1)) by lia.
      exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HL2|]. split; [exact H19'|].
      split; [clear - Hf2; lia | exact Hs2].
    - exists R1. cbn [fst snd]. split; [exact Hms1|]. split; [exact HX1|]. split; [exact H19|]. split; [clear - Hk; lia | exact Hby].
  Qed.

  (** FNAME set, have > 0: + 0x1184 to the loop head with k = 0 *)
  Lemma nm_entry : forall s c r R M,
    Z.land (is_flags s) 2048 <> 0 -> 0 < ir_have r ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11b4))) M s6p_rom)
      /\ CML v r 0 R1.
  Proof.
    intros s c r R M Hf Hh HM HF HV RI CI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24.
    assert (C25 : cell DPImg.psegs M (cv_S v + 29) 1 ((is_flags s / 256) mod 256)).
    { replace (cv_S v + 29) with (cv_S v + 28 + 1) by lia. apply (cell_mod DPImg.psegs M _ 1 (is_flags s / 256)); [exact (cell_b1_4 _ _ _ C24)|].
      change (2 ^ (8 * Z.of_nat 1)) with 256. apply Z.mod_mod. lia. }
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 8 <> 0).
    { intros E. apply Hf. apply (proj1 (flagb1_bit (is_flags s) 3 ltac:(lia))). exact E. }
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symex ilNm 12%nat [true; false] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 256)] v r [fb] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NME LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold CML, CMLx, LFIXc, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | f_equal; lia
                    | match goal with |- ?GG => idtac "NME REG" GG end ] end
          | match goal with |- ?GG => idtac "NME CLOSE LEFT" GG end ].
  Qed.
End NameLoop.
End FXG.
