(* E24b, IbA_Cl10 (       ): CODELENS's literal length over the relation (cl_lit_rel): from here (clc) with val < 16
   to the loop's head or end (cle) at litw. bk_clinv at litw is a premise (the trip proof takes it from g-residue's
   codelens_body_clinv). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6 InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbPull6 IbMem6 IbMem7 IbA_Tab7 IbA_Cl1 IbA_Cl2
  IbA_Cl3 IbA_ClM IbA_Cl9.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section ClLit.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma cl_lit_rel : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    clc v bx I0 R M here -> code_val here < 16 -> bk_clinv (w_s (litw here (b_w bx))) ->
    exists R1 M1 pc1, msteps s6u_segs (mkst R (zw cl_C) M s6u_rom) (mkst R1 (zw pc1) M1 s6u_rom)
      /\ ib_mframe v M M1
      /\ pc1 = (if is_have (w_s (litw here (b_w bx))) <? is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx))
                then cl_H else cl_X)
      /\ cle v (bset_w bx (litw here (b_w bx))) I0 R1 M1.
  Proof.
    intros bx I0 R M here HC Hv HI'.
    destruct HC as (HM & HF & HV & Hb & Hh & Hin & (C132 & C136 & C140 & C104 & C120) & HI & Hm & Hn & Hz & Hlt
                    & G12 & G25 & G18 & G23 & Hhe & Hcb & Hcbb).
    pose proof C as C'.
    destruct C' as [_ Csp _ CS _ _ _ DfS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OS _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HM'. destruct HM' as [Mrod _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr _ _ MmS _ _ _].
    destruct Mfr as (_ & _ & _ & _ & _ & _ & _ & _ & F128 & F120 & _).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4). pose proof HV as (V8 & V24 & V10 & V27 & V19).
    pose proof HI as (Hnl & Hnd & Hhv & _).
    unfold IB_FRAME in *.
    set (w := b_w bx) in *. set (s := w_s w) in *.
    set (hold := ir_hold (w_r w)) in *. set (bits := ir_bits (w_r w)) in *.
    set (h := is_have s) in *. set (nl := is_nlen s) in *. set (nd := is_ndist s) in *.
    assert (H64 : 0 <= hold < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    pose proof (cell_neg8 M _ (bc_S v + 169) F120 ltac:(lia)) as C120'.
    pose proof (val_top16 here Hhe) as T16.
    pose proof (code_val_range here) as Rv.
    destruct (cl_lit M R (bc_sp v - 256) (bc_S v) hold bits h nl nd here F2 F26 V8 V24 G12 G25 G18
                ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) CS3 H64
                ltac:(lia) Hhe Hv ltac:(lia) ltac:(lia) ltac:(lia) Hlt ltac:(clear - DfS Sb; lia) OS Mrod
                C140 C132 C136 C120' F128 ltac:(intros x Hx; apply MmS; lia) ltac:(intros x Hx; apply MmS; lia))
      as (R1 & pc1 & MS & Epc & R1_8 & R1_24 & R1_12 & FR1).
    (* the memory: have + 1, then lens[h] *)
    set (Ma := wbytes M (zw (bc_S v + 156)) (Z_to_le_bytes 4 (h + 1))).
    pose proof (ibmem_sfree v C bx I0 M (bc_S v + 156) (Z_to_le_bytes 4 (h + 1)) HM
                  ltac:(right; right; rewrite length_Z_to_le_bytes; cbn; lia)) as HMa.
    fold Ma in HMa.
    pose proof (ibmem_lensw v C bx I0 Ma h (here / 2 ^ 16) HMa ltac:(lia) ltac:(lia)) as HMb.
    replace (bc_S v + h * 2 ^ 1 + 168) with (bc_S v + 168 + 2 * h) in MS by lia.
    fold Ma in MS.
    exists R1, (wbytes Ma (zw (bc_S v + 168 + 2 * h)) (Z_to_le_bytes 2 (here / 2 ^ 16))), pc1.
    split; [exact MS|].
    split.
    { subst Ma. eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia].
      apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia. }
    (* litw's fields *)
    assert (Lh : is_have (w_s (litw here w)) = h + 1)
      by (unfold litw, dropw; cbn [w_s wset_s wset_r is_have iset_have iset_lens]; apply wrap32_id; lia).
    assert (Lhold : ir_hold (w_r (litw here w)) = hold / 2 ^ code_bits here)
      by (unfold litw, dropw; cbn [w_r wset_s wset_r ir_hold irset_bits irset_hold]; apply Z.shiftr_div_pow2; lia).
    assert (Lbits : ir_bits (w_r (litw here w)) = bits - code_bits here)
      by (unfold litw, dropw; cbn [w_r wset_s wset_r ir_bits irset_bits irset_hold]; apply wrap32_id; lia).
    assert (Llens : is_lens (w_s (litw here w)) = arr_set (is_lens s) h (here / 2 ^ 16)).
    { unfold litw, dropw. cbn [w_s wset_s wset_r is_lens iset_have iset_lens]. fold s h.
      rewrite T16. rewrite wrap16_id by lia. reflexivity. }
    split; [rewrite Epc, Lh; reflexivity|].
    unfold cle. cbn [b_w bset_w b_i b_o].
    split.
    { apply (ibmem_same v (bset_w bx (wset_s w (iset_lens s (arr_set (is_lens s) h (here / 2 ^ 16))))) I0 _
               (litw here w) HMb); try reflexivity.
      cbn [b_w bset_w]. rewrite Llens. split; [reflexivity|]. repeat split. }
    split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
    split.
    { unfold IBVARS. cbv zeta. rewrite Lhold, Lbits. split; [exact R1_8|]. split; [exact R1_24|].
      rewrite !FR1 by reflexivity. split; [exact V10|]. split; [exact V27 | exact V19]. }
    rewrite Lbits, Lhold.
    split; [lia|].
    split; [split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]|].
    split; [exact Hin|].
    split; [exact R1_12|].
    split.
    { unfold clcells. change (w_s (litw here w)) with (iset_have (iset_lens (w_s (dropw (code_bits here) w))
                                (arr_set (is_lens (w_s (dropw (code_bits here) w))) (is_have (w_s (dropw (code_bits here) w)))
                                   (wrap16 (code_val here)))) (wrap32 (is_have (w_s (dropw (code_bits here) w)) + 1))).
      cbn [w_s dropw wset_r is_nlen is_ndist is_have is_lenbits iset_have iset_lens]. fold s h nl nd.
      rewrite wrap32_id by lia. subst Ma.
      split; [apply cell_write_other; [apply cell_write_other; [exact C132| ..]| ..];
              rewrite ?length_Z_to_le_bytes; lia|].
      split; [apply cell_write_other; [apply cell_write_other; [exact C136| ..]| ..];
              rewrite ?length_Z_to_le_bytes; lia|].
      split; [apply cell_write_other; [apply cell_write_same; lia| ..]; rewrite ?length_Z_to_le_bytes; lia|].
      split; [apply cell_write_other; [apply cell_write_other; [exact C104| ..]| ..];
              rewrite ?length_Z_to_le_bytes; lia|].
      apply cell_write_other; [apply cell_write_other; [exact C120| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia. }
    split; [exact HI'|]. split; [exact Hm|]. split; [exact Hn | exact Hz].
  Qed.
End ClLit.
