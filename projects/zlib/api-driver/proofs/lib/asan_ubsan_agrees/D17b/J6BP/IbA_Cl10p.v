(* ZIB_P, IbA_Cl10p (mmap-port): the P twin of              (       ): CODELENS's literal length over the relation
   (cl_lit_rel), on IbA_Cl2p.cl_lit: from here (clc, +0x6b0) with val < 16 to the loop's head or end (cle) at litw. P
   stores lens[have] = val first and have + 1 second, and sets s8 = 24 again (+0x610), so IBFIX holds at the end.
   bk_clinv at litw is a premise (the trip proof takes it from g-residue's codelens_body_clinv). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbMem6p IbMem7p IbA_Cl1p IbA_Cl2p
  IbA_ClMp IbA_Cl9p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section ClLit.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma cl_lit_rel : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    clc v bx I0 R M here -> code_val here < 16 -> bk_clinv (w_s (litw here (b_w bx))) ->
    exists R1 M1 pc1, msteps DPImg.psegs (mkst R (zw cl_C) M s6p_rom) (mkst R1 (zw pc1) M1 s6p_rom)
      /\ ib_mframe v M M1
      /\ pc1 = (if is_have (w_s (litw here (b_w bx))) <? is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx))
                then cl_H else cl_X)
      /\ cle v (bset_w bx (litw here (b_w bx))) I0 R1 M1.
  Proof.
    intros bx I0 R M here HC Hv HI'.
    destruct HC as (HM & HF & HV & G25 & C0 & Hb & Hh & Hin & (C132 & C136 & C140 & C104 & C120) & HI & Hm & Hn & Hz & Hlt
                    & (A & G12 & HA & HA2 & CA) & G24 & Hhe & Hcb & Hcbb).
    pose proof C as C'.
    destruct C' as [_ Csp _ CS _ _ _ DfS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OS _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HM'. destruct HM' as [Mrod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MmS _ _ _].
    pose proof HF as (F2 & F26 & F22 & F9 & (F23 & F24) & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    pose proof HI as (Hnl & Hnd & Hhv & _).
    unfold IB_FRAME in *.
    set (w := b_w bx) in *. set (s := w_s w) in *.
    set (hold := ir_hold (w_r w)) in *. set (bits := ir_bits (w_r w)) in *.
    set (h := is_have s) in *. set (nl := is_nlen s) in *. set (nd := is_ndist s) in *.
    assert (H64 : 0 <= hold < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    pose proof (code_val_range here) as Rv.
    destruct (cl_lit M R (bc_S v) A hold bits h nl nd here F26 F23 G12 V18 V21 G24 ltac:(lia) ltac:(lia) CS3 HA HA2
                H64 ltac:(lia) Hv ltac:(lia) ltac:(lia) ltac:(lia) Hlt CA C140 C132 C136
                ltac:(intros x Hx; apply MmS; lia) ltac:(intros x Hx; apply MmS; lia))
      as (R1 & pc1 & MS & Epc & R1_18 & R1_21 & R1_11 & R1_12 & R1_13 & FR1).
    (* the memory: lens[h] = val, then have + 1 *)
    pose proof (ibmem_lensw v C bx I0 M h (code_val here) HM ltac:(lia) ltac:(lia)) as HMa.
    set (Ma := wbytes M (zw (bc_S v + 168 + 2 * h)) (Z_to_le_bytes 2 (code_val here))) in *.
    pose proof (ibmem_sfree v C _ I0 Ma (bc_S v + 156) (Z_to_le_bytes 4 (h + 1)) HMa
                  ltac:(right; right; rewrite length_Z_to_le_bytes; cbn; lia)) as HMb.
    replace (bc_S v + h * 2 ^ 1 + 168) with (bc_S v + 168 + 2 * h) in MS by lia.
    fold Ma in MS.
    exists R1, (wbytes Ma (zw (bc_S v + 156)) (Z_to_le_bytes 4 (h + 1))), pc1.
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
    assert (Llens : is_lens (w_s (litw here w)) = arr_set (is_lens s) h (code_val here)).
    { unfold litw, dropw. cbn [w_s wset_s wset_r is_lens iset_have iset_lens]. fold s h.
      rewrite wrap16_id by lia. reflexivity. }
    split; [rewrite Epc, Lh; reflexivity|].
    unfold cle. cbn [b_w bset_w b_i b_o].
    assert (Wo : forall a n x, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> (a + Z.of_nat n <= bc_S v + 156 \/ bc_S v + 160 <= a) ->
                   (a + Z.of_nat n <= bc_S v + 168 + 2 * h \/ bc_S v + 168 + 2 * h + 2 <= a) ->
                   cell DPImg.psegs M a n x -> cell DPImg.psegs (wbytes Ma (zw (bc_S v + 156)) (Z_to_le_bytes 4 (h + 1))) a n x).
    { intros a n x H0 H3 H1 H2 Cx. subst Ma.
      apply cell_write_other; [apply cell_write_other; [exact Cx| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia. }
    split.
    { apply (ibmem_same v (bset_w bx (wset_s w (iset_lens s (arr_set (is_lens s) h (code_val here))))) I0 _
               (litw here w) HMb); try reflexivity.
      cbn [b_w bset_w]. rewrite Llens. split; [reflexivity|]. repeat split. }
    split; [apply IBFIXL_8; [unfold IBFIXL; rewrite !FR1 by reflexivity; exact HF]|].
    split.
    { unfold IBVARS. cbv zeta. rewrite Lhold, Lbits. split; [exact R1_18|]. split; [exact R1_21|].
      rewrite !FR1 by reflexivity. split; [exact V20|]. split; [exact V27 | exact V19]. }
    split; [rewrite FR1 by reflexivity; exact G25|].
    split; [unfold IB_FRAME; apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia |exact C0]|].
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
      rewrite wrap32_id by lia.
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia |exact C132]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia |exact C136]|].
      split; [subst Ma; apply cell_write_same; lia|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia |exact C104]|].
      apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia |exact C120]. }
    split; [exact HI'|]. split; [exact Hm|]. split; [exact Hn | exact Hz].
  Qed.
End ClLit.
