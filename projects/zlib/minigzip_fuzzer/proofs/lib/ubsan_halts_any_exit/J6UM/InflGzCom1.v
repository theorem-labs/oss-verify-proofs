(*        (E12, 2026-10-30): COMMENT's byte loop (inflate + 0x1900 .. + 0x1958, exit + 0x195c) and its entry (+ 0x18b8).
   Loop registers: s3 = the input pointer (next + k), s4 = k, s10 = k (32 bits), s5 = ~(next pointer at entry) (the
   overflow guard), a1 = have (zero-extended), s7 = the byte just read; head is NULL, so the head store is skipped.
   The model's scan_zero is loopZ over sz_step; cml_loop relates the two. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflA_Check1.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac symex_read_hook ::= p4c_hook.   (* P4c (pc-inflate U5): the cells4 read branch (InflArmLib6) *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** the second byte of a 4-byte cell *)
Lemma cell_b1_4 : forall mem a x, cell s6u_segs mem a 4 x -> cell s6u_segs mem (a + 1) 1 (x / 256).
Proof.
  intros mem a x H. unfold cell in *.
  pose proof (rdn_skipn s6u_segs mem 4 (zw a) _ 1 H ltac:(lia)) as H1.
  rewrite skipn_Z_to_le_bytes in H1 by lia.
  pose proof (rdn_firstn s6u_segs mem _ _ _ 1 H1 ltac:(lia)) as H2.
  rewrite firstn_Z_to_le_bytes in H2 by lia.
  change (a + 1) with (a + Z.of_nat 1). rewrite zw_add_nat. exact H2.
Qed.

Lemma gz_land_pow2_0 : forall x n, 0 <= n -> (Z.land x (2 ^ n) = 0 <-> Z.testbit x n = false).
Proof.
  intros x n Hn. split.
  - intros H. apply (f_equal (fun z => Z.testbit z n)) in H. rewrite Z.land_spec, Z.pow2_bits_true, andb_true_r, Z.bits_0 in H by lia. exact H.
  - intros H. apply Z.bits_inj'. intros m Hm. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec n m) as [<-|NE]; [rewrite H; reflexivity | apply andb_false_r].
Qed.

(** a flag bit of the header flags' second byte (`lbu 25(s11); andi 2 ^ j`) *)
Lemma flagb1_bit : forall a j, 0 <= j < 8 ->
  (Z.land ((a / 256) mod 256) (2 ^ j) = 0 <-> Z.land a (2 ^ (j + 8)) = 0).
Proof.
  intros a j Hj. rewrite !gz_land_pow2_0 by lia. change 256 with (2 ^ 8).
  rewrite Z.mod_pow2_bits_low by lia. rewrite Z.div_pow2_bits by lia. reflexivity.
Qed.

(** scan_zero's step *)
Definition sz_step (input : arr) (next have : Z) : Z * Z -> bool * (Z * Z) :=
  fun cl : Z * Z => let '(copy, _) := cl in
    let len := arr_get input (next + copy) in
    let copy := wrap32 (copy + 1) in
    (negb (len =? 0) && (copy <? have), (copy, len)).
Lemma scan_zero_sz : forall input next have, scan_zero input next have = loopZ have (sz_step input next have) (0, 0).
Proof. reflexivity. Qed.

(* the loop head and its exit; the input byte at s3 is family 0 at index next + k (var 45) *)
Definition ilCm : cfg := ilSx [(addr! (AddrU.f_inflate + 0x18f4)); (addr! (AddrU.f_inflate + 0x1950))] [AV (EAdd (EVar 43%nat) (EVar 45%nat)) 0 1 0 (EVar 45%nat)].

Section ComLoop.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).

  (** the registers at + 0x1900 after k bytes *)
  Definition CML (r : iregs) (k : Z) (R : bvmap 5 word) : Prop :=
    LFIXa v R
    /\ getr R 23 = zw (ir_have r) /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 26 = zw (cv_I0 v + ir_next r)
    /\ getr R 11 = zw (ir_have r) /\ getr R 20 = zw (cv_I0 v + (ir_next r + k)) /\ getr R 21 = zw k /\ getr R 27 = zw k
    /\ getr R 22 = zw (2 ^ 64 - 1 - (cv_I0 v + ir_next r)).

  Definition cml_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209);
     (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (19, EVar 41%nat);
     (26, EAdd (EVar 43%nat) (EVar 44%nat)); (11, EVar 36%nat);
     (20, EAdd (EVar 43%nat) (EVar 45%nat)); (21, EVar 46%nat); (27, EVar 46%nat); (22, EVar 47%nat)].

  Ltac cml_close HR1 Hfr Hbm :=
    unfold CML, LFIXa, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | f_equal; lia | cbn [famA]; rewrite Hbm; reflexivity
                    | cbn [famA]; rewrite Z.add_0_r, Hbm; reflexivity
                    | match goal with |- ?GG => idtac "CML REG" GG end ] end
          | match goal with |- ?GG => idtac "CML CLOSE LEFT" GG end ].

  Lemma cml_trip : forall s c r k R M,
    LMEM v (mkW s c r) M -> cv_hd v = 0 -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> CML r k R -> 4 <= ir_next r ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18f4))) M s6u_rom)
        (mkst R1 (Z_to_bv 64 (if negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (k + 1 <? ir_have r)
                              then addr! (AddrU.f_inflate + 0x18f4) else addr! (AddrU.f_inflate + 0x1950))) M s6u_rom)
      /\ CML r (k + 1) R1 /\ getr R1 24 = zw (arr_get (ic_input c) (ir_next r + k)).
  Proof.
    intros s c r k R M HM Hhd RI CI Hk HL HN4.
    destruct HL as (HF & G24 & G9 & G22 & G18 & G25 & G11 & G19 & G20 & G26 & G21). open_fixa HF.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (cells4_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Cinb; clear - Hk Rnx0 Rhv0 Rnh; lia).
    assert (Hbm : bmod (arr_get (ic_input c)) (ir_next r + k) = arr_get (ic_input c) (ir_next r + k))
      by (unfold bmod; apply Z.mod_small; exact Hby).
    destruct (Z.eqb_spec (arr_get (ic_input c) (ir_next r + k)) 0) as [B0 | B1]; cbn [negb andb].
    - assert (B0' : famA c s 0 (ir_next r + k) = 0) by (cbn [famA]; rewrite Hbm; exact B0).
      arm_symexP cml_pins ilCm 20%nat [false; true; true] [RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64)] v r [ir_next r + k; k; 2 ^ 64 - 1 - (cv_I0 v + ir_next r)] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18f4))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "CML0 LEFT" G end.
      exists R1. split; [by_run Hms|]. cml_close HR1 Hfr Hbm.
    - assert (B1' : famA c s 0 (ir_next r + k) <> 0) by (cbn [famA]; rewrite Hbm; exact B1).
      destruct (Z.ltb_spec (k + 1) (ir_have r)) as [K1 | K1]; cbn [andb].
      + arm_symexP cml_pins ilCm 20%nat [false; true; false; true] [RVal (ELit 0)] (@nil (Z * expr))
          [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64)] v r [ir_next r + k; k; 2 ^ 64 - 1 - (cv_I0 v + ir_next r)] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18f4))) M s6u_rom) R1 HR1 Hfr Hms.
        all: try arm_side.
        all: match goal with |- exists _, _ => idtac | |- ?G => idtac "CML1 LEFT" G end.
        exists R1. split; [by_run Hms|]. cml_close HR1 Hfr Hbm.
      + arm_symexP cml_pins ilCm 20%nat [false; true; false; false] [RVal (ELit 0)] (@nil (Z * expr))
          [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64)] v r [ir_next r + k; k; 2 ^ 64 - 1 - (cv_I0 v + ir_next r)] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18f4))) M s6u_rom) R1 HR1 Hfr Hms.
        all: try arm_side.
        all: match goal with |- exists _, _ => idtac | |- ?G => idtac "CML2 LEFT" G end.
        exists R1. split; [by_run Hms|]. cml_close HR1 Hfr Hbm.
  Qed.

  (** the whole scan from k: the loop's exit state is scan_zero's result *)
  Lemma cml_loop : forall n s c r k R M x,
    LMEM v (mkW s c r) M -> cv_hd v = 0 -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> (Z.to_nat (ir_have r - k) <= n)%nat -> CML r k R -> 4 <= ir_next r ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18f4))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1950))) M s6u_rom)
      /\ CML r (fst (loopZ (ir_have r - k) (sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x))) R1
      /\ getr R1 24 = zw (snd (loopZ (ir_have r - k) (sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)))
      /\ k < fst (loopZ (ir_have r - k) (sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)) <= ir_have r
      /\ 0 <= snd (loopZ (ir_have r - k) (sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)) < 256.
  Proof.
    induction n as [|n IH]; intros s c r k R M x HM Hhd RI CI Hk Hn HL HN4; [lia|].
    destruct (cml_trip s c r k R M HM Hhd RI CI Hk HL HN4) as (R1 & Hms1 & HL1 & H23).
    pose proof (ic_I0 _ C) as CI0. pose proof RI as RI0. open_rinv RI0. pose proof CI as CI1. open_cinv CI1.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Cinb; clear - Hk Rnx0 Rhv0 Rnh; lia).
    rewrite loopZ_step by lia.
    change (sz_step (ic_input c) (ir_next r) (ir_have r) (k, x))
      with (negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (wrap32 (k + 1) <? ir_have r), (wrap32 (k + 1), arr_get (ic_input c) (ir_next r + k))).
    cbv beta iota. rewrite (wrap32_id (k + 1)) by lia.
    destruct (negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (k + 1 <? ir_have r)) eqn:CT; try rewrite CT in Hms1.
    - apply andb_prop in CT. destruct CT as [_ C2]. apply Z.ltb_lt in C2.
      destruct (IH s c r (k + 1) R1 M (arr_get (ic_input c) (ir_next r + k)) HM Hhd RI CI ltac:(lia) ltac:(lia) HL1 HN4)
        as (R2 & Hms2 & HL2 & H23' & Hf2 & Hs2).
      replace (ir_have r - k - 1) with (ir_have r - (k + 1)) by lia.
      exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HL2|]. split; [exact H23'|].
      split; [clear - Hf2; lia | exact Hs2].
    - exists R1. cbn [fst snd]. split; [exact Hms1|]. split; [exact HL1|]. split; [exact H23|]. split; [clear - Hk; lia | exact Hby].
  Qed.

  (** FCOMMENT set, have > 0: + 0x18b8 to the loop head with k = 0 *)
  Lemma cm_entry : forall s c r R M,
    Z.land (is_flags s) 4096 <> 0 -> 0 < ir_have r ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18ac))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18f4))) M s6u_rom)
      /\ CML r 0 R1.
  Proof.
    intros s c r R M Hf Hh HM HF HV RI CI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_flags_h _ _ _ _ Msc) as C24.
    assert (C25 : cell s6u_segs M (cv_S v + 29) 1 ((is_flags s / 256) mod 256)).
    { replace (cv_S v + 29) with (cv_S v + 28 + 1) by lia. apply (cell_mod s6u_segs M _ 1 (is_flags s / 256)); [exact (cell_b1_4 _ _ _ C24)|].
      change (2 ^ (8 * Z.of_nat 1)) with 256. apply Z.mod_mod. lia. }
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 16 <> 0).
    { intros E. apply Hf. apply (proj1 (flagb1_bit (is_flags s) 4 ltac:(lia))). exact E. }
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symex ilCm 12%nat [true; false; false] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 256)] v r [fb] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x18ac))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "CME LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold CML, LFIXa, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | f_equal; lia
                    | rewrite Z.lxor_m1_r, Z.lnot_eq_pred_opp; apply zw_eqm;
                      match goal with |- ?a mod _ = _ mod _ => rewrite <- (Z.mod_add a 1 (2 ^ 64)) by lia; f_equal; lia end
                    | match goal with |- ?GG => idtac "CME REG" GG end ] end
          | match goal with |- ?GG => idtac "CME CLOSE LEFT" GG end ].
  Qed.
End ComLoop.
End FXG.
