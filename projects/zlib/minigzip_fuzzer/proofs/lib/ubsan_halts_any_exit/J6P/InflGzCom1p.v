(*         (P2-C, 2026-10-30): the P twin of J6U/InflGzCom1.v (      , E12). COMMENT's byte loop on the dsl plain image
(* symoff: moved to the 1.4 link (zl14-85kb) *)
   (inflate + 0x12a4 .. + 0x12ec, exit + 0x12f0) and its entry (+ 0x126c).
   Loop registers: s0 = the input pointer (next + k), s11 = k (32 bits), a4 = k + 1, a2 = have (zero-extended), s3 = the
   byte just read (so 16209 leaves s3 for the loop; the exit reloads it from 72(sp)). head is NULL, so the head store is
   skipped. The model's scan_zero is loopZ over sz_step; cml_loop relates the two. *)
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
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac symex_read_hook ::= p4c_hook.   (* P4c: the cells4 read branch (InflArmLib6p) *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** the second byte of a 4-byte cell *)
Lemma cell_b1_4 : forall mem a x, cell DPImg.psegs mem a 4 x -> cell DPImg.psegs mem (a + 1) 1 (x / 256).
Proof.
  intros mem a x H. unfold cell in *.
  pose proof (rdn_skipn DPImg.psegs mem 4 (zw a) _ 1 H ltac:(lia)) as H1.
  rewrite skipn_Z_to_le_bytes in H1 by lia.
  pose proof (rdn_firstn DPImg.psegs mem _ _ _ 1 H1 ltac:(lia)) as H2.
  rewrite firstn_Z_to_le_bytes in H2 by lia.
  change (a + 1) with (a + Z.of_nat 1). rewrite zw_add_nat. exact H2.
Qed.

(* the low byte / low half of a wider cell (J6U has them in InflGzHcrc2) *)
Lemma cell_lo1_4 : forall mem a x, cell DPImg.psegs mem a 4 x -> cell DPImg.psegs mem a 1 x.
Proof. intros mem a x H. unfold cell in *. rewrite (rdn_firstn DPImg.psegs mem 4 (zw a) _ 1 H) by lia. rewrite firstn_Z_to_le_bytes by lia. reflexivity. Qed.
Lemma cell_lo2_8 : forall mem a x, cell DPImg.psegs mem a 8 x -> cell DPImg.psegs mem a 2 x.
Proof. intros mem a x H. unfold cell in *. rewrite (rdn_firstn DPImg.psegs mem 8 (zw a) _ 2 H) by lia. rewrite firstn_Z_to_le_bytes by lia. reflexivity. Qed.

Lemma gz_land_pow2_0 : forall x n, 0 <= n -> (Z.land x (2 ^ n) = 0 <-> Z.testbit x n = false).
Proof.
  intros x n Hn. split.
  - intros H. apply (f_equal (fun z => Z.testbit z n)) in H. rewrite Z.land_spec, Z.pow2_bits_true, andb_true_r, Z.bits_0 in H by lia. exact H.
  - intros H. apply Z.bits_inj'. intros m Hm. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec n m) as [<-|NE]; [rewrite H; reflexivity | apply andb_false_r].
Qed.

(** a flag bit of the header flags' second byte (`lbu 25(s9); andi 2 ^ j`) *)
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

(* the loop head and its exit; the input byte at s0 is family 0 at index next + k (var 45) *)
Definition ilCm : cfg := ilSx [(addr! (AddrP.f_inflate + 0x129c)); (addr! (AddrP.f_inflate + 0x12e8))] [AV (EAdd (EVar 43%nat) (EVar 45%nat)) 0 1 0 (EVar 45%nat)].

Section ComLoop.
  Variable v : icv.
  Hypothesis C : ictx v.

  (** P's LFIX without s3 (x19): the gzip string loops keep their byte in s3 *)
  Definition LFIXc (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (cv_sp v - INF_FRAME) /\ getr R 8 = zw (cv_S v) /\ getr R 10 = zw (cv_ZP v) /\ getr R 11 = zw (cv_flush v)
    /\ getr R 22 = zw (cv_S v + 168) /\ getr R 31 = zw (-16180) /\ getr R 29 = zw 30 /\ getr R 25 = zw A6P_JTAB
    /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4.
  Lemma LFIX_LFIXc : forall R, LFIX v R -> LFIXc R.
  Proof.
    intros R HF. unfold LFIX in HF. destruct HF as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G19 & G3 & G4).
    unfold LFIXc. repeat split; assumption.
  Qed.
  Lemma LFIXc_LFIX : forall R, LFIXc R -> getr R 20 = zw 16209 -> LFIX v R.
  Proof.
    intros R HF H19. unfold LFIXc in HF. destruct HF as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G3 & G4).
    unfold LFIX. repeat split; assumption.
  Qed.

  Ltac open_fixc HF :=
    let X := fresh in pose proof HF as X; unfold LFIXc, INF_FRAME in X;
    destruct X as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G3 & G4).

  (** the registers at + 0x12a4 after k bytes, but a4; at the exit a4 is not k + 1 when the byte was 0 *)
  Definition CMLx (r : iregs) (k : Z) (R : bvmap 5 word) : Prop :=
    LFIXc R
    /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 1 = zw (ir_left r)
    /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r) /\ getr R 27 = zw (cv_I0 v + ir_next r)
    /\ getr R 12 = zw (ir_have r) /\ getr R 9 = zw (cv_I0 v + (ir_next r + k)) /\ getr R 26 = zw k.
  Definition CML (r : iregs) (k : Z) (R : bvmap 5 word) : Prop := CMLx r k R /\ getr R 14 = zw (k + 1).

  Definition cml_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 34%nat); (11, EVar 35%nat); (22, EAdd (EVar 33%nat) (ELit 168));
     (31, ELit (-16180)); (29, ELit 30); (25, ELit AddrP.a_inflate_1);
     (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (1, EVar 39%nat); (23, EVar 40%nat); (24, EVar 41%nat);
     (27, EAdd (EVar 43%nat) (EVar 44%nat));
     (12, EVar 36%nat); (9, EAdd (EVar 43%nat) (EVar 45%nat)); (26, EVar 46%nat); (14, EAdd (EVar 46%nat) (ELit 1))].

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

  Lemma cml_trip : forall s c r k R M,
    LMEM v (mkW s c r) M -> cv_hd v = 0 -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> CML r k R -> 4 <= ir_next r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x129c))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (if negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (k + 1 <? ir_have r)
                              then addr! (AddrP.f_inflate + 0x129c) else addr! (AddrP.f_inflate + 0x12e8))) M s6p_rom)
      /\ CMLx r (k + 1) R1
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
      arm_symexP cml_pins ilCm 20%nat [true; true] [RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31)] v r [ir_next r + k; k] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x129c))) M s6p_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "CML0 LEFT" G end.
      exists R1. split; [by_run Hms|]. cml_close HR1 Hfr Hbm.
    - assert (B1' : famA c s 0 (ir_next r + k) <> 0) by (cbn [famA]; rewrite Hbm; exact B1).
      destruct (Z.ltb_spec (k + 1) (ir_have r)) as [K1 | K1]; cbn [andb].
      + arm_symexP cml_pins ilCm 20%nat [true; false; true] [RVal (ELit 0)] (@nil (Z * expr))
          [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31)] v r [ir_next r + k; k] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x129c))) M s6p_rom) R1 HR1 Hfr Hms.
        all: try arm_side.
        all: match goal with |- exists _, _ => idtac | |- ?G => idtac "CML1 LEFT" G end.
        exists R1. split; [by_run Hms|]. cml_close HR1 Hfr Hbm.
      + arm_symexP cml_pins ilCm 20%nat [true; false; false] [RVal (ELit 0)] (@nil (Z * expr))
          [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31)] v r [ir_next r + k; k] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x129c))) M s6p_rom) R1 HR1 Hfr Hms.
        all: try arm_side.
        all: match goal with |- exists _, _ => idtac | |- ?G => idtac "CML2 LEFT" G end.
        exists R1. split; [by_run Hms|]. cml_close HR1 Hfr Hbm.
  Qed.

  (** the whole scan from k: the loop's exit state is scan_zero's result *)
  Lemma cml_loop : forall n s c r k R M x,
    LMEM v (mkW s c r) M -> cv_hd v = 0 -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> (Z.to_nat (ir_have r - k) <= n)%nat -> CML r k R -> 4 <= ir_next r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x129c))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x12e8))) M s6p_rom)
      /\ CMLx r (fst (loopZ (ir_have r - k) (sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x))) R1
      /\ getr R1 20 = zw (snd (loopZ (ir_have r - k) (sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)))
      /\ k < fst (loopZ (ir_have r - k) (sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)) <= ir_have r
      /\ 0 <= snd (loopZ (ir_have r - k) (sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)) < 256.
  Proof.
    induction n as [|n IH]; intros s c r k R M x HM Hhd RI CI Hk Hn HL HN4; [lia|].
    destruct (cml_trip s c r k R M HM Hhd RI CI Hk HL HN4) as (R1 & Hms1 & HX1 & H14 & H19).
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

  (** FCOMMENT set, have > 0: + 0x126c to the loop head with k = 0 *)
  Lemma cm_entry : forall s c r R M,
    Z.land (is_flags s) 4096 <> 0 -> 0 < ir_have r ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1264))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x129c))) M s6p_rom)
      /\ CML r 0 R1.
  Proof.
    intros s c r R M Hf Hh HM HF HV RI CI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24.
    assert (C25 : cell DPImg.psegs M (cv_S v + 29) 1 ((is_flags s / 256) mod 256)).
    { replace (cv_S v + 29) with (cv_S v + 28 + 1) by lia. apply (cell_mod DPImg.psegs M _ 1 (is_flags s / 256)); [exact (cell_b1_4 _ _ _ C24)|].
      change (2 ^ (8 * Z.of_nat 1)) with 256. apply Z.mod_mod. lia. }
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 16 <> 0).
    { intros E. apply Hf. apply (proj1 (flagb1_bit (is_flags s) 4 ltac:(lia))). exact E. }
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symex ilCm 12%nat [true; false] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 256)] v r [fb] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1264))) M s6p_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "CME LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold CML, CMLx, LFIXc, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | f_equal; lia
                    | match goal with |- ?GG => idtac "CME REG" GG end ] end
          | match goal with |- ?GG => idtac "CME CLOSE LEFT" GG end ].
  Qed.
End ComLoop.
End FXG.
