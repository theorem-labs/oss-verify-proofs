(* E24b, IbA_Cl12 (       ): CODELENS's repeat end over the relation, shared by 16 / 17 / 18. From the repeat's check
   at 0x8d8 (len in a3, copy in a4): too many lengths is "invalid bit length repeat" (cl_bad_rel), else the fill and
   the loop's head or end (cl_tail_rel), against cl_end. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbMem6 IbMem7 IbMem8 IbA_Tab7 IbA_Cl1 IbA_Cl2
  IbA_Cl3 IbA_Cl4 IbA_Cl6 IbA_Cl7 IbA_ClM IbA_Cl9 IbA_Cl11.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section ClTail.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** "invalid bit length repeat": msg and mode = BAD, then the dispatch *)
  Lemma cl_bad_rel : forall (pc : Z) (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    (pc = cl_B17 \/ pc = cl_B16) -> IBMEM v bx I0 M -> IBFIX v R -> IBVARS v (b_w bx) R ->
    exists R1 M1, msteps s6u_segs (mkst R (zw pc) M s6u_rom) (mkst R1 (zw pcb_disp) M1 s6u_rom)
      /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx (badw (b_w bx))) I0 M1 /\ IBFIX v R1 /\ IBVARS v (badw (b_w bx)) R1
      /\ getr R1 11 = zw (is_mode (w_s (badw (b_w bx)))).
  Proof.
    intros pc bx I0 R M Hpc HM HF HV.
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS _ _ DfZ _ _ _ DZS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr _ MmZ MmS _ _ _].
    destruct Mfr as (_ & _ & _ & _ & F72 & F64 & _).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4). pose proof HV as (V8 & V24 & V10 & V27 & V19).
    unfold IB_FRAME in *.
    destruct (cl_bad_rep M R pc (bc_sp v - 256) (bc_S v) (bc_ZP v) Hpc F2 F26 ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia) CZ3
                ltac:(clear - DZS; lia) ltac:(clear - DfZ; lia) F72 F64
                ltac:(intros x Hx; apply MmZ; lia) ltac:(intros x Hx; apply MmS; lia))
      as (R1 & MS & R1_11 & FR1).
    pose proof (ibmem_gobad v C bx I0 M MSG_invalid_bit_length_repeat HM) as HM1.
    change (ib_msg_addr MSG_invalid_bit_length_repeat) with AddrU.a_inflateBack_12 in HM1.
    exists R1. eexists. split; [exact MS|].
    split; [eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia];
            apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia|].
    split; [exact HM1|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
    split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV|].
    exact R1_11.
  Qed.

  (** the repeat's check onwards, against cl_end (Some (len, copy)) *)
  Lemma cl_tail_rel : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (len copy : Z),
    let w3 := b_w bx in let s3 := w_s w3 in
    IBMEM v bx I0 M -> IBFIX v R -> IBVARS v w3 R ->
    getr R 13 = zw len -> getr R 14 = zw copy -> 0 <= len < 65536 -> 3 <= copy <= 138 ->
    clcells v s3 M -> 257 <= is_nlen s3 <= 286 -> 1 <= is_ndist s3 <= 30 ->
    0 <= is_have s3 < is_nlen s3 + is_ndist s3 ->
    match cl_end (Some (len, copy)) w3 with
    | ARun true w' => exists R1 M1 pc1, msteps s6u_segs (mkst R (zw cl_F) M s6u_rom) (mkst R1 (zw pc1) M1 s6u_rom)
        /\ ib_mframe v M M1
        /\ pc1 = (if is_have (w_s w') <? is_nlen (w_s w') + is_ndist (w_s w') then cl_H else cl_X)
        /\ IBMEM v (bset_w bx w') I0 M1 /\ IBFIX v R1 /\ IBVARS v w' R1 /\ getr R1 12 = zw (is_nlen (w_s w'))
        /\ clcells v (w_s w') M1 /\ w_r w' = w_r w3 /\ w_c w' = w_c w3 /\ is_mode (w_s w') = is_mode s3
    | ARun false w' => exists R1 M1, msteps s6u_segs (mkst R (zw cl_F) M s6u_rom) (mkst R1 (zw pcb_disp) M1 s6u_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx w') I0 M1 /\ IBFIX v R1 /\ IBVARS v w' R1
        /\ getr R1 11 = zw (is_mode (w_s w'))
    | _ => False
    end.
  Proof.
    intros bx I0 R M len copy w3 s3 HM HF HV G13 G14 Hl Hc (C132 & C136 & C140 & C104 & C120) Hnl Hnd Hh.
    pose proof C as C'.
    destruct C' as [_ Csp _ CS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4).
    unfold IB_FRAME in *.
    destruct (Z_lt_le_dec (is_nlen s3 + is_ndist s3) (is_have s3 + copy)) as [Hbad|Hok].
    - rewrite (end_bad len copy w3 Hbad).
      destruct (cl_rep_bad M R (bc_S v) (is_have s3) (is_nlen s3) (is_ndist s3) copy F26 G14 ltac:(lia) ltac:(lia) CS3
                  ltac:(lia) ltac:(lia) ltac:(lia) Hc Hbad C140 C132 C136)
        as (R1 & MS1 & FR1).
      assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
      assert (HV1 : IBVARS v w3 R1) by (unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV).
      destruct (cl_bad_rel cl_B17 bx I0 R1 M ltac:(left; reflexivity) HM HF1 HV1)
        as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & G11).
      exists R2, M2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
      split; [exact MF2|]. split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2 | exact G11].
    - rewrite (end_ok len copy w3 Hok).
      change (w_s w3) with s3. rewrite (rep_fillf_eq copy len s3 ltac:(lia) ltac:(lia) ltac:(lia)).
      destruct (cl_rep_start M R (bc_S v) (is_have s3) (is_nlen s3) (is_ndist s3) copy F26 G14 ltac:(lia) ltac:(lia)
                  CS3 ltac:(lia) ltac:(lia) ltac:(lia) Hc Hok C140 C132 C136)
        as (R1 & MS1 & R1_11 & R1_15 & R1_16 & R1_12 & FR1).
      assert (HL : flr v bx I0 R1 M w3 len 0 (Z.to_nat copy)).
      { unfold flr. fold s3. cbn [fillL].
        split; [apply (ibmem_same v bx I0 M _ HM); try reflexivity; repeat split|].
        split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV|].
        split; [rewrite R1_11; f_equal; lia|]. split; [rewrite FR1 by reflexivity; rewrite G14; f_equal; lia|].
        split; [rewrite FR1 by reflexivity; exact G13|]. split; [exact R1_16|]. split; [exact R1_15|].
        split; [exact Hl|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [exact C132|]. split; [exact C136|]. split; [exact C104 | exact C120]. }
      destruct (cl_fill_rel v C (Z.to_nat copy) 0 bx I0 R1 M w3 len HL)
        as (R2 & M2 & pc2 & MS2 & MF2 & Epc & HM2 & HF2 & HV2 & FR2 & CC2).
      cbv zeta in *. fold s3 in Epc, HM2, CC2.
      replace (Z.of_nat (0 + Z.to_nat copy)) with copy in Epc, HM2, CC2 by lia.
      replace (0 + Z.to_nat copy)%nat with (Z.to_nat copy) in HM2, CC2 by lia.
      exists R2, M2, pc2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
      split; [exact MF2|].
      split; [rewrite Epc; reflexivity|].
      split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|].
      split; [rewrite FR2 by reflexivity; exact R1_12|]. split; [exact CC2 | split; [reflexivity | split; reflexivity]].
  Qed.
End ClTail.
