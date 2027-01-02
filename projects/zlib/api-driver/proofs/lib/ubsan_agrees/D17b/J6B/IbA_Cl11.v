(* E24b, IbA_Cl11 (       ): CODELENS's repeat fill over the relation (cl_fill_rel): the fill loop at 0x900 writes
   lens[have .. have + copy) = len one trip at a time (fillL), then have + copy to state + 140, then the loop's head or
   its end. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbMem6 IbMem7 IbA_Tab7 IbA_Cl1 IbA_Cl2 IbA_Cl6
  IbA_ClM IbA_Cl9.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma fillL_snoc : forall (j : nat) (L : arr) (h v : Z),
  fillL L h (S j) v = arr_set (fillL L h j v) (h + Z.of_nat j) (wrap16 v).
Proof.
  induction j as [|j IH]; intros L h v.
  - cbn [fillL]. f_equal. lia.
  - change (fillL L h (S (S j)) v) with (fillL (arr_set L h (wrap16 v)) (h + 1) (S j) v).
    rewrite IH. cbn [fillL]. f_equal. lia.
Qed.

Section ClFill.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** the fill loop's head after j trips, c to go *)
  Definition flr (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (w3 : iw) (len : Z)
             (j c : nat) : Prop :=
    let s3 := w_s w3 in let h := is_have s3 in
    IBMEM v (bset_w bx (wset_s w3 (iset_lens s3 (fillL (is_lens s3) h j len)))) I0 M
    /\ IBFIX v R /\ IBVARS v w3 R
    /\ getr R 11 = zw (h + Z.of_nat j) /\ getr R 14 = zw (Z.of_nat c) /\ getr R 13 = zw len /\ getr R 16 = zw 320
    /\ getr R 15 = zw (is_nlen s3 + is_ndist s3)
    /\ 0 <= len < 65536 /\ 0 <= h /\ h + Z.of_nat j + Z.of_nat c <= is_nlen s3 + is_ndist s3
    /\ is_nlen s3 + is_ndist s3 <= 316 /\ (1 <= c <= 138)%nat
    /\ cell s6u_segs M (bc_S v + 148) 4 (is_nlen s3) /\ cell s6u_segs M (bc_S v + 152) 4 (is_ndist s3)
    /\ cell s6u_segs M (bc_S v + 120) 8 (bc_S v + 1384) /\ cell s6u_segs M (bc_S v + 136) 4 (is_lenbits s3).

  Lemma cl_fill_rel : forall (c : nat) (j : nat) (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte)
                             (w3 : iw) (len : Z),
    flr bx I0 R M w3 len j c ->
    let s3 := w_s w3 in let h := is_have s3 in
    let s4 := iset_have (iset_lens s3 (fillL (is_lens s3) h (j + c) len)) (h + Z.of_nat (j + c)) in
    exists R1 M1 pc1, msteps s6u_segs (mkst R (zw cl_FL) M s6u_rom) (mkst R1 (zw pc1) M1 s6u_rom)
      /\ ib_mframe v M M1
      /\ pc1 = (if h + Z.of_nat (j + c) <? is_nlen s3 + is_ndist s3 then cl_H else cl_X)
      /\ IBMEM v (bset_w bx (wset_s w3 s4)) I0 M1 /\ IBFIX v R1 /\ IBVARS v w3 R1
      /\ (forall q, reg_in q [5; 11; 14; 17]%bv = false -> getr R1 q = getr R q)
      /\ clcells v s4 M1.
  Proof.
    induction c as [|c IH]; intros j bx I0 R M w3 len HL; cbv zeta.
    { destruct HL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hc & _). lia. }
    pose proof HL as (HM & HF & HV & G11 & G14 & G13 & G16 & G15 & Hl & Hh0 & Hhc & Hnn & Hc & C132 & C136 & C104 & C120s).
    pose proof C as C'.
    destruct C' as [_ Csp _ CS _ _ _ DfS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OS _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HM'. destruct HM' as [Mrod _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr _ _ MmS _ _ _].
    destruct Mfr as (_ & _ & _ & _ & _ & _ & _ & _ & F128 & F120 & _).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4).
    unfold IB_FRAME in *.
    pose proof (cell_neg8 M _ (bc_S v + 169) F120 ltac:(lia)) as C120'.
    set (s3 := w_s w3) in *. set (h := is_have s3) in *. set (L := is_lens s3) in *.
    set (i := h + Z.of_nat j) in *.
    assert (Hi : 0 <= i < 320) by lia.
    set (bxj := bset_w bx (wset_s w3 (iset_lens s3 (fillL L h j len)))) in *.
    pose proof (ibmem_lensw v C bxj I0 M i len HM Hi Hl) as HM1.
    assert (E1 : bset_w bxj (wset_s (b_w bxj) (iset_lens (w_s (b_w bxj)) (arr_set (is_lens (w_s (b_w bxj))) i len)))
                 = bset_w bx (wset_s w3 (iset_lens s3 (fillL L h (S j) len)))).
    { subst bxj. cbn [b_w bset_w w_s wset_s is_lens iset_lens]. rewrite fillL_snoc. rewrite wrap16_id by lia.
      reflexivity. }
    rewrite E1 in HM1. clear E1.
    destruct c as [|c'].
    - (* the last trip *)
      destruct (cl_fill_last M R (bc_sp v - 256) (bc_S v) i len (is_nlen s3 + is_ndist s3) F2 F26 G11
                  ltac:(rewrite G14; reflexivity) G13 G16 G15 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity)
                  ltac:(lia) ltac:(lia) CS3 Hi Hl ltac:(lia) ltac:(clear - DfS Sb; lia) OS Mrod C120' F128
                  ltac:(intros x Hx; apply MmS; lia) ltac:(intros x Hx; apply MmS; lia))
        as (R1 & pc1 & MS & Epc & FR1).
      replace (bc_S v + i * 2 ^ 1 + 168) with (bc_S v + 168 + 2 * i) in MS by lia.
      exists R1, (wbytes (wbytes M (zw (bc_S v + 168 + 2 * i)) (Z_to_le_bytes 2 len))
                         (zw (bc_S v + 156)) (Z_to_le_bytes 4 (i + 1))), pc1.
      split; [exact MS|].
      split.
      { eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia].
        apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia. }
      split; [rewrite Epc; replace (h + Z.of_nat (j + 1)) with (i + 1) by (unfold i; lia); reflexivity|].
      split.
      { pose proof (ibmem_sfree v C _ I0 (wbytes M (zw (bc_S v + 168 + 2 * i)) (Z_to_le_bytes 2 len))
                      (bc_S v + 156) (Z_to_le_bytes 4 (i + 1)) HM1
                      ltac:(right; right; rewrite length_Z_to_le_bytes; cbn; lia)) as HM2.
        apply (ibmem_same v _ I0 _ _ HM2); cbn [b_w bset_w w_s wset_s]; try reflexivity.
        split; [cbn [is_lens iset_have iset_lens]; f_equal; f_equal; lia|]. repeat split. }
      split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV|].
      split; [exact FR1|].
      unfold clcells. cbn [is_nlen is_ndist is_have is_lenbits iset_have iset_lens]. fold s3.
      split; [apply cell_write_other; [apply cell_write_other; [exact C132| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia|].
      split; [apply cell_write_other; [apply cell_write_other; [exact C136| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia|].
      split; [replace (h + Z.of_nat (j + 1)) with (i + 1) by (unfold i; lia); apply cell_write_same; lia|].
      split; [apply cell_write_other; [apply cell_write_other; [exact C104| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia|].
      apply cell_write_other; [apply cell_write_other; [exact C120s| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia.
    - (* more to come *)
      destruct (cl_fill_iter M R (bc_sp v - 256) (bc_S v) i (Z.of_nat (S (S c'))) len F2 F26 G11 G14 G13 G16
                  ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) CS3 Hi ltac:(lia) Hl
                  ltac:(clear - DfS Sb; lia) OS Mrod C120' F128 ltac:(intros x Hx; apply MmS; lia))
        as (R1 & MS & R1_11 & R1_14 & FR1).
      replace (bc_S v + i * 2 ^ 1 + 168) with (bc_S v + 168 + 2 * i) in MS by lia.
      assert (HL1 : flr bx I0 R1 (wbytes M (zw (bc_S v + 168 + 2 * i)) (Z_to_le_bytes 2 len)) w3 len (S j) (S c')).
      { unfold flr. fold s3 h L.
        split; [exact HM1|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV|].
        split; [rewrite R1_11; f_equal; unfold i; lia|]. split; [rewrite R1_14; f_equal; lia|].
        split; [rewrite FR1 by reflexivity; exact G13|]. split; [rewrite FR1 by reflexivity; exact G16|].
        split; [rewrite FR1 by reflexivity; exact G15|].
        split; [exact Hl|]. split; [exact Hh0|]. split; [lia|]. split; [exact Hnn|]. split; [lia|].
        split; [apply cell_write_other; [exact C132| ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [apply cell_write_other; [exact C136| ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [apply cell_write_other; [exact C104| ..]; rewrite ?length_Z_to_le_bytes; lia|].
        apply cell_write_other; [exact C120s| ..]; rewrite ?length_Z_to_le_bytes; lia. }
      destruct (IH (S j) bx I0 R1 _ w3 len HL1) as (R2 & M2 & pc2 & MS2 & MF2 & Epc2 & HM2 & HF2 & HV2 & FR2 & CC2).
      exists R2, M2, pc2.
      split; [exact (msteps_trans s6u_segs _ _ _ MS MS2)|].
      split; [eapply ib_mframe_trans; [| exact MF2]; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia|].
      replace (S j + S c')%nat with (j + S (S c'))%nat in Epc2, HM2, CC2 by lia.
      split; [exact Epc2|]. split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|].
      split; [intros q Hq; rewrite (FR2 q Hq); exact (FR1 q Hq)|]. exact CC2.
  Qed.
End ClFill.
