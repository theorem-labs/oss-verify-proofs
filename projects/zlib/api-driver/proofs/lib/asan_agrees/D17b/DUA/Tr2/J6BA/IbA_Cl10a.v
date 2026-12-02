(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 CODELENS's literal length over the
   relation (cl_lit_rel), on IbA_Cl2a.cl_lit: from here (clc, cl_C) with val < 16 to the loop's check (cle, cl_J) at
   litw. ASan stores have + 1 first and lens[have] = val second (as the order loop's IbA_Tab9a.ol_mem). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_Tab1a IbA_Tab3a IbA_Tab6a IbA_Tab8a IbA_Tab9a IbA_Tab11a IbA_Tab13a IbA_Tab16a IbA_Cl1a IbA_Cl1b IbA_Cl2a IbA_ClMa IbA_Cl9a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section ClLit.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> ib_mframe v M M' -> HP M'.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation NF := (bc_NF v).

  (** a literal's stores: have + 1, then lens[have] = val; IBMEM for the new state *)
  Lemma cl_lit_mem : forall (bx : ibst) (I0 : Z) (M : word -> option byte) (w : iw) (hb vl : Z),
    IBMEM v (bset_w bx w) I0 M -> 0 <= is_have (w_s w) < 316 -> 0 <= vl < 16 ->
    let w' := wset_s (dropw hb w) (iset_have (iset_lens (w_s (dropw hb w))
                (arr_set (is_lens (w_s (dropw hb w))) (is_have (w_s (dropw hb w))) (wrap16 vl)))
                (wrap32 (is_have (w_s (dropw hb w)) + 1))) in
    let M' := wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                     (zw (S + 168 + is_have (w_s w) * 2 ^ 1)) (Z_to_le_bytes 2 vl) in
    IBMEM v (bset_w bx w') I0 M' /\ ib_mframe v M M'.
  Proof.
    intros bx I0 M w hb vl HM Hh Hv w' M'.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (ibmem_sfree_a v C (bset_w bx w) I0 M (S + 156) (Z_to_le_bytes 4 (is_have (w_s w) + 1)) HM ltac:(lia)
                  ltac:(tb_len)) as HM1.
    pose proof (ibmem_sf v _ _ _ HM1) as SF1. cbn [b_w bset_w] in SF1.
    pose proof (sf_lens v C (w_s w) _ (is_have (w_s w)) vl SF1 ltac:(lia) ltac:(lia)) as SF2.
    assert (EM' : M' = wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                              (zw (S + 168 + 2 * is_have (w_s w))) (Z_to_le_bytes 2 vl)).
    { subst M'. f_equal. f_equal. lia. }
    assert (Es : w_s w' = iset_have (iset_lens (w_s w) (arr_set (is_lens (w_s w)) (is_have (w_s w)) vl))
                                    (wrap32 (is_have (w_s w) + 1))).
    { subst w'. cbn [w_s wset_s dropw wset_r]. rewrite wrap16_id by lia. reflexivity. }
    assert (SF3 : ib_sfields v (w_s w')
                    (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                            (zw (S + 168 + 2 * is_have (w_s w))) (Z_to_le_bytes 2 vl)))
      by (rewrite Es; exact SF2).
    pose proof (ibmem_sw1 v C (bset_w bx w) w' I0 (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                  (S + 168 + 2 * is_have (w_s w)) (Z_to_le_bytes 2 vl) HM1 ltac:(lia) ltac:(tb_len) SF3
                  eq_refl eq_refl eq_refl eq_refl) as HM2.
    rewrite bset_w_twice in HM2.
    rewrite EM'. split; [exact HM2|].
    apply (ib_mframe_trans v _ (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1))) _); clA_mfr 3.
  Qed.

  Lemma cl_lit_rel : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    clc v HP bx I0 R M here -> code_val here < 16 -> bk_clinv (w_s (litw here (b_w bx))) ->
    exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw cl_C) M s6a_rom) (mkst R1 (zw cl_J) M1 s6a_rom)
      /\ ib_mframe v M M1 /\ cle v HP (bset_w bx (litw here (b_w bx))) I0 R1 M1
      /\ getr R1 24 = zw (bc_S v + 1384).
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M here HC Hv HI'.
    destruct HC as (HM & HPM & HF & HV & TK & T2 & TC & G20 & G26 & C104 & C120 & C144 & Hnx & HI & Hm & Hn & Hz & Hlt
                    & (i & G11 & Hi & Ehere) & G19 & Hhe & Hcb & Hcbb).
    clA_ctx v C HM.
    pose proof (bm_arrs _ _ _ _ HM) as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & _).
    assert (C440 : cell s6a_segs M (FA + 440) 8 (S + 168)) by tb_fs.
    assert (C384 : cell s6a_segs M (FA + 384) 8 (S + 156)) by tb_fs.
    assert (C80 : cell s6a_segs M (FA + 80) 8 (S + 1384)) by tb_fs.
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20). pose proof HV as (V26 & V18 & V21).
    pose proof TK as (T22 & CL & TF & Hlf & CPt & Hb & Hh & Hin).
    pose proof TC as (A128 & A132 & A136 & A140).
    pose proof HI as (Hnl & Hnd & Hhv & _).
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HFN : 472 <= bc_sp v - FA) by lia.
    assert (WS : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (WL : forall x : word, S + 168 <= bv_unsigned x < S + 808 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    set (w := b_w bx) in *. set (s := w_s w) in *.
    set (hold := ir_hold (w_r w)) in *. set (bits := ir_bits (w_r w)) in *.
    set (h := is_have s) in *.
    assert (H64 : 0 <= hold < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    pose proof (code_val_range here) as Rv.
    subst here.
    pose proof (cl_lit RNG M R FA S (bc_sp v - FA) hold bits (code_bits (arr_get (is_codes s) i)) h i
                  (arr_get (is_codes s))) as W. clA_feed W.
    destruct W as (R1 & MS & R1_26 & R1_18 & R1_19 & FR1).
    destruct (cl_lit_mem bx I0 M w (code_bits (arr_get (is_codes s) i)) (code_val (arr_get (is_codes s) i))
                ltac:(rewrite bset_w_self; exact HM) ltac:(fold s h; lia) ltac:(lia)) as (HM1 & MF1).
    fold s h in HM1, MF1.
    set (Mp := wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (h + 1)))
                      (zw (S + 168 + h * 2 ^ 1)) (Z_to_le_bytes 2 (code_val (arr_get (is_codes s) i)))) in *.
    set (hb := code_bits (arr_get (is_codes s) i)) in *.
    set (vl := code_val (arr_get (is_codes s) i)) in *.
    assert (Ew : wset_s (dropw hb w) (iset_have (iset_lens (w_s (dropw hb w))
                   (arr_set (is_lens (w_s (dropw hb w))) (is_have (w_s (dropw hb w))) (wrap16 vl)))
                   (wrap32 (is_have (w_s (dropw hb w)) + 1))) = litw (arr_get (is_codes s) i) w) by reflexivity.
    rewrite Ew in HM1.
    exists R1, Mp. split; [exact MS|]. split; [exact MF1|]. split; [| exact R1_19].
    (* litw's fields *)
    assert (Lh : is_have (w_s (litw (arr_get (is_codes s) i) w)) = h + 1)
      by (unfold litw, dropw; cbn [w_s wset_s wset_r is_have iset_have iset_lens]; apply wrap32_id; lia).
    assert (Lhold : ir_hold (w_r (litw (arr_get (is_codes s) i) w)) = hold / 2 ^ hb)
      by (unfold litw, dropw; cbn [w_r wset_s wset_r ir_hold irset_bits irset_hold]; apply Z.shiftr_div_pow2; lia).
    assert (Lbits : ir_bits (w_r (litw (arr_get (is_codes s) i) w)) = bits - hb)
      by (unfold litw, dropw; cbn [w_r wset_s wset_r ir_bits irset_bits irset_hold]; apply wrap32_id; lia).
    assert (Lr : forall f : iregs -> Z, (forall r, f (irset_bits (irset_hold r (Z.shiftr (ir_hold r) hb))
                                                   (wrap32 (ir_bits r - hb))) = f r) ->
                 f (w_r (litw (arr_get (is_codes s) i) w)) = f (w_r w)).
    { intros f Hf. unfold litw, dropw. cbn [w_r wset_s wset_r]. apply Hf. }
    assert (Lc : w_c (litw (arr_get (is_codes s) i) w) = w_c w) by reflexivity.
    assert (Lst : forall f : inflate_state -> Z, (forall s0 x y, f (iset_have (iset_lens s0 x) y) = f s0) ->
                  f (w_s (litw (arr_get (is_codes s) i) w)) = f s).
    { intros f Hf. unfold litw, dropw. cbn [w_s wset_s wset_r]. apply Hf. }
    assert (Wo : forall a n y, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> (a + Z.of_nat n <= S + 156 \/ S + 160 <= a) ->
                   (a + Z.of_nat n <= S + 168 + h * 2 ^ 1 \/ S + 168 + h * 2 ^ 1 + 2 <= a) ->
                   cell s6a_segs M a n y -> cell s6a_segs Mp a n y).
    { intros a n y H0 H3 H1 H2 Cy. subst Mp.
      apply cell_write_other; [apply cell_write_other; [exact Cy| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia. }
    unfold cle. rewrite b_w_bset.
    split; [exact HM1|]. split; [exact (HP_mf M Mp HPM MF1)|].
    split; [unfold IBFIX; clA_keepr; exact HF|].
    split.
    { unfold IBVARS3. rewrite Lhold, Lbits. split; [exact R1_26|]. split; [exact R1_18|].
      clA_keepr. exact V21. }
    split.
    { unfold tkeep. cbv zeta. rewrite Lbits, Lhold.
      change (ir_left (w_r (litw (arr_get (is_codes s) i) w))) with (ir_left (w_r w)).
      change (ir_have (w_r (litw (arr_get (is_codes s) i) w))) with (ir_have (w_r w)).
      change (ir_next (w_r (litw (arr_get (is_codes s) i) w))) with (ir_next (w_r w)).
      change (ir_put (w_r (litw (arr_get (is_codes s) i) w))) with (ir_put (w_r w)).
      rewrite Lc.
      split; [clA_keepr; exact T22|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact CL]|].
      split; [subst Mp; apply tfr_w; [exact C | apply tfr_w; [exact C | exact TF | ..] | ..]; tb_len|].
      split; [exact Hlf|]. split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact CPt]|]. split; [lia|].
      split; [split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]|].
      exact Hin. }
    split.
    { destruct T2 as (B8 & B344 & B336). unfold tfr2.
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact B8]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact B344]
             | apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact B336]]. }
    split.
    { unfold tcells.
      rewrite (Lst is_ncode) by reflexivity. rewrite (Lst is_nlen) by reflexivity. rewrite (Lst is_ndist) by reflexivity.
      rewrite Lh.
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact A128]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact A132]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact A136]|].
      subst Mp. apply cell_write_other; [apply cell_write_same; tb_zl | ..]; tb_len. }
    split; [clA_keepr; exact G20|]. split; [clA_keepr; exact G26|].
    split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact C104]|].
    split; [rewrite (Lst is_lenbits) by reflexivity; apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact C120]|].
    split; [rewrite (Lst is_next) by reflexivity; apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact C144]|].
    split; [rewrite (Lst is_next) by reflexivity; exact Hnx|].
    split; [exact HI'|]. split; [rewrite (Lst is_mode) by reflexivity; exact Hm|]. split; [exact Hn | exact Hz].
  Qed.
End ClLit.
End FXG.
