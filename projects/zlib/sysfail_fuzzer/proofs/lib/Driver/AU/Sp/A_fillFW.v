(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_stageSU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import A_u16. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_fill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_fillF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_FILL_L : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_fill + 0x40)).
Definition A_FILL_X : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_fill + 0xbc)).

 
Lemma fill_shz_sub : forall (m : word -> option byte) (P len P' len' : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P len ->
  0 <= P -> P <= P' -> 0 < len' -> P' + len' <= P + len ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P' len'.
Proof.
  intros m P len P' len' (r & RL & U) P0 L1 L2 L3.
  set (g0 := Z.shiftr P 3). set (gl := Z.shiftr (P + len - 1) 3).
  set (g0' := Z.shiftr P' 3). set (gl' := Z.shiftr (P' + len' - 1) 3).
  assert (EQ : g0 = P / 8 /\ gl = (P + len - 1) / 8 /\ g0' = P' / 8 /\ gl' = (P' + len' - 1) / 8).
  { subst g0 gl g0' gl'. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. repeat split. }
  destruct EQ as (E0 & El & E0' & El').
  assert (M1 : g0 <= g0') by (rewrite E0, E0'; apply Z.div_le_mono; lia).
  assert (M2 : gl' <= gl) by (rewrite El, El'; apply Z.div_le_mono; lia).
  assert (M3 : g0' <= gl') by (rewrite E0', El'; apply Z.div_le_mono; lia).
  assert (NL : Z.of_nat (nshz P len) = gl - g0 + 1) by (unfold nshz; fold g0 gl; rewrite Z2Nat.id; lia).
  assert (NL' : Z.of_nat (nshz P' len') = gl' - g0' + 1) by (unfold nshz; fold g0' gl'; rewrite Z2Nat.id; lia).
  exists (if gl' =? gl then r else 0). split.
  - destruct (Z.eqb_spec gl' gl) as [Eg|Eg]; [| left; reflexivity].
    destruct RL as [R0|(R1 & R2)]; [left; exact R0| right; split; [exact R1|]].
    rewrite El, El' in Eg. Z.div_mod_to_equations. lia.
  - unfold u8ro, shadow_of in *. destruct U as (UA & UL & UB).
    unfold shz_bytes in *. rewrite length_app, repeat_length in UL. cbn [length] in UL.
    split; [lia|]. split.
    { rewrite length_app, repeat_length. cbn [length]. lia. }
    intros i Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
    replace (Z.shiftr P' 3 + SHB + Z.of_nat i) with (Z.shiftr P 3 + SHB + Z.of_nat (Z.to_nat (g0' - g0) + i)) by (fold g0 g0'; lia).
    rewrite (UB (Z.to_nat (g0' - g0) + i)%nat) by (rewrite length_app, repeat_length; cbn [length]; lia).
    assert (HN : (Nat.pred (nshz P len) = Z.to_nat (gl - g0))%nat) by lia.
    assert (HN' : (Nat.pred (nshz P' len') = Z.to_nat (gl' - g0'))%nat) by lia.
    rewrite HN, HN'.
    destruct (Nat.lt_ge_cases i (Z.to_nat (gl' - g0'))) as [Li|Li].
    + rewrite nth_error_app1 by (rewrite repeat_length; lia).
      rewrite nth_error_app1 by (rewrite repeat_length; lia).
      rewrite !nth_error_repeat by lia. reflexivity.
    + assert (Ei : i = Z.to_nat (gl' - g0')) by lia. subst i.
      rewrite (nth_error_app2 (repeat (Z_to_bv 8 0) (Z.to_nat (gl' - g0')))) by (rewrite repeat_length; lia).
      rewrite repeat_length, Nat.sub_diag. cbn [nth_error].
      destruct (Z.eqb_spec gl' gl) as [Eg|Eg].
      * rewrite nth_error_app2 by (rewrite repeat_length; lia). rewrite repeat_length.
        replace (Z.to_nat (g0' - g0) + Z.to_nat (gl' - g0') - Z.to_nat (gl - g0))%nat with 0%nat by lia. reflexivity.
      * rewrite nth_error_app1 by (rewrite repeat_length; lia). rewrite nth_error_repeat by lia. reflexivity.
Qed.

Section FillA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  

  Lemma fill_loopA : forall (k : nat) (Qp : machine_state -> Prop)
      (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (spf lo vA qA nb i : Z)
      (done rest : list byte) (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    vA mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= vA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA v ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc_wf v ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8arr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m qA (done ++ rest) ->
    0 < qA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng qA nb ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___asan_shadow_memory_dynamic_address + 8 <= qA ->
    (qA + nb <= vA \/ vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= qA) ->
    Z.of_nat k = nb - i -> 0 <= i < nb -> length done = Z.to_nat i -> Z.of_nat (length (done ++ rest)) = nb ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo spf ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m qA nb ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of vA)
      (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG qA nb ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of qA)
      (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz qA nb)) ->
    (forall (m' : word -> option byte) (y6 y7 y11 y13 y14 y28 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' vA
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_rng v
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fb_last k (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_rng v))) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' qA
         [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat nb)
            (done ++ map (Z_to_bv 8)
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fb_list k
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_rng v)))] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(vA + 168, vA + 176); (qA, qA + nb)] m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo spf ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Qp
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 spf) x3 x4 y11 y6 y7 x8 x9 (Z_to_bv 64 (vA + 168)) (Z_to_bv 64 qA) (Z_to_bv 64 0) y13 y14 (Z_to_bv 64 1) (Z_to_bv 64 (Z.shiftr vA 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB + 21)) (Z_to_bv 64 1332534557)
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
            F (Z_to_bv 64 A_FILL_X) fc None m'
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Qp
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 spf) x3 x4 (Z_to_bv 64 (qA + i)) x6 x7 x8 x9 (Z_to_bv 64 (vA + 168)) (Z_to_bv 64 qA) (Z_to_bv 64 (nb - i)) (Z_to_bv 64 (qA + i)) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (Z_to_bv 64 1) (Z_to_bv 64 (Z.shiftr vA 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB + 21)) (Z_to_bv 64 1332534557)
            x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 A_FILL_L) fc None m
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    induction k as [|k IH]; intros until x31;
      intros AL VIM RV V WF MI QA Q0 QAM QIM SEP KE IR LD LDR ST SZV SZQ FV FVS FQ FQS K; [lia|].
    unfold A_FILL_L, A_FILL_X in *. unfold VSIZE in *.
    pose proof (wf_rng v WF) as RR. unfold zu64 in RR.
    pose proof (munch_refl [(vA + 168, vA + 176); (qA, qA + nb)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (QB47 : 0 <= qA /\ qA + nb <= 2 ^ 47) by (unfold amem_rng, SHB in QAM; lia).
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof FVS as FVS0. pose proof FQS as FQS0.
    pose proof SZV as SZV'. unfold shz0 in SZV'. rewrite N81 in SZV'. unfold shadow_of in SZV'.
    rewrite N81 in FVS. unfold shadow_of in FVS, FQS. change (Z.of_nat 81) with 81 in FVS.
     
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 168, vA + 176); (qA, qA + nb)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SZQh : id (shz psegsAUS m qA nb)) by exact SZQ. clear SZQ.
    assert (SZVh : id (shz0 psegsAUS m vA 648)) by exact SZV. clear SZV.
    rewrite length_app in LDR.
    vat_open V.
    
    shz_rd SZV' 21. zstep. zstep. if_false. clear SZV'.
    
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. rewrite (xs_eq (mv_rng v)) by lia.
    pose proof (xorshift_next_range (mv_rng v) RR) as XR.
    set (x' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.xorshift_next (mv_rng v)) in *.
    zstep.
    
    zstep. brF_f K0. clear K0.
    zstep. zstep. zstep. replace (qA + i <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    if_false.
    zstep. brF_f U1. clear U1.
    
    zstep. zstep.
    
    lazymatch goal with M : munch _ m ?mf |- _ =>
      assert (SZQf : shz psegsAUS mf qA nb)
        by (unfold id in SZQh; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch;
            [| | | exact BAND| exact SZQh| exact M]; clear - QB47 IR; lia) end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      destruct (shz_read psegsAUS mc qA nb (qA + i) ltac:(clear - QB47 IR; lia) ltac:(clear - QB47 IR; lia)
                  ltac:(clear - QB47 IR; lia) SZQf ltac:(clear - QB47 IR; lia)) as (ks & RDP & AOK) end.
    unfold shadow_of in RDP. clear SZQf.
    assert (QSin : Z.shiftr qA 3 + SHB <= Z.shiftr (qA + i) 3 + SHB
                   /\ Z.shiftr (qA + i) 3 + SHB + 1 <= Z.shiftr qA 3 + SHB + Z.of_nat (nshz qA nb)).
    { clear - QB47 IR. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (qA / 8 <= (qA + i) / 8) by (apply Z.div_le_mono; lia).
      assert ((qA + i) / 8 <= (qA + nb - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
    set (QS := Z.shiftr (qA + i) 3 + SHB) in *.
    set (SQB := Z.shiftr qA 3 + SHB) in *. set (NQB := Z.of_nat (nshz qA nb)) in *.
    lazymatch type of RDP with mrd ?s ?mm (wa QS) = _ =>
      assert (RDQ : ov_read_bytes s mm (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
    zstep.
    destruct (Z.eqb_spec ks 0) as [KS0|KSN].
    
    1: (subst ks; zstep; if_false; zstep).
    
    2: (assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
        rewrite (sxb_small ks) by lia;
        zstep; brF_t K3; clear K3;
        zstep; zstep;
        rewrite (lts_land7 (qA + i) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia);
        zstep).
    
    all: zstep; zstep; zstep.
    
    all: pose proof (u8arr_store_ok psegsAUS _ _ _ i (wa (qA + i)) QA ltac:(rewrite length_app; lia) ltac:(f_equal; lia)) as SOK.
    all: zstep; rewrite (le1_fill x') by lia.
    all: pose proof (u8arr_write psegsAUS _ _ _ i (Z_to_bv 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.fill_byte x')) QA
                       ltac:(rewrite length_app; lia)) as QA2; clear QA; store_done; try clear SOK.
    all: destruct rest as [|x0 rest']; [cbn [length] in LDR; lia|].
    all: replace (Z.to_nat i) with (length done) in QA2 by lia; rewrite upd_at_app in QA2.
    
    all: zstep; zstep.
    all: destruct (Z.eq_dec (nb - i) 1) as [LAST|MORE].
    
    1,3: brF_f Br; clear Br; zstep; assert (k = 0%nat) by lia; subst k; cbn [fb_last fb_list map] in K;
         replace (nb - i + -1) with 0 by lia;
         destruct rest' as [|? ?]; [| cbn [length] in LDR; lia];
         pose proof (rw_cells_of_u8arr _ _ _ _ QA2) as QC2; rewrite length_app in QC2; cbn [length] in QC2;
         replace (length done + 1)%nat with (Z.to_nat nb) in QC2 by lia;
         eapply K; [unfold set_rng; vat_close; exact V| exact QC2| exact MU| exact WM| exact MI| exact ST].
     
    all: brF_t Br; clear Br.
    all: replace (qA + i + 1) with (qA + (i + 1)) by lia; replace (nb - i + -1) with (nb - (i + 1)) by lia.
    all: eapply (IH Qp RNG spf lo vA qA nb (i + 1)
                   (done ++ [Z_to_bv 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.fill_byte x')]) rest'
                   (set_rng v x'));
           [ exact AL | exact VIM | exact RV | unfold set_rng; vat_close; exact V | apply H_stageSU.set_rng_wf; [exact WF| lia]
           | exact MI | rewrite <- app_assoc; cbn [app]; exact QA2 | exact Q0 | exact QAM | exact QIM | exact SEP
           | lia | lia | rewrite length_app; cbn [length]; lia
           | rewrite <- app_assoc; cbn [app]; rewrite length_app; cbn [length] in LDR |- *; lia
           | exact ST
           | unfold id in SZVh; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch;
               [| | | exact BAND| exact SZVh| exact MU]; unfold VSIZE; lia
           | unfold id in SZQh; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch;
               [| | | exact BAND| exact SZQh| exact MU]; lia
           | exact FV | exact FVS0 | exact FQ | exact FQS0 |].
    all: intros m' y6 y7 y11 y13 y14 y28; cbn [fb_last fb_list map] in K; specialize (K m' y6 y7 y11 y13 y14 y28);
         cbn [mv_rng set_rng].
    all: intros V' BS' MU' WM' MI' ST'; eapply K; [| | | | exact MI'| exact ST'].
    all: try (unfold set_rng in V' |- *; vmcbn_in V'; exact V').
    all: try (rewrite <- app_assoc in BS'; exact BS').
    all: try (eapply munch_trans; [exact MU| exact MU']).
    all: try (eapply wmono_trans; [exact WM| exact WM']).
  Qed.

  Lemma dsl_fill_above_shadow_cells : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (sp vA : Z)
      (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) (qA nb : Z) (junk : list byte) (lo : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA v ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc_wf v ->
    vA mod 8 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= vA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE ->
     
    0 <= nb ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m qA
      [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat nb) junk] ->
    (qA + nb <= vA \/ vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= qA) ->
    (0 < nb ->
     0 < qA /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng qA nb
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___asan_shadow_memory_dynamic_address + 8 <= qA
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m qA nb) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp ->
    lo + 16 <= sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= lo ->
    (sp <= vA \/ vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= sp - 16) ->
    (sp <= qA \/ qA + nb <= sp - 16) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of vA)
      (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE)) ->
    (0 < nb ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG qA nb
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of qA)
          (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz qA nb))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillF.dsl_fill_postA
         x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 F fc x1 sp vA v qA nb lo m)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA)
            (Z_to_bv 64 qA) (Z_to_bv 64 nb) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillF.A_DSL_FILLF) fc None m
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros until x31. intros V WF AL RV VIM SZV NB0 QC SEPQ QF MI ST LO LOA SEPV SEPS SHB0 FSTK FIMG FV FVS FQF.
    unfold VSIZE in *.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (LJ : length junk = Z.to_nat nb) by (destruct QC as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
    pose proof (rw_cells_bound _ _ _ _ QC) as QB. cbn [cells_size csize Nat.add] in QB.
    assert (Hn' : 0 <= nb < 2^64) by lia.
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.
     
    assert (SHBh : id (shbase_ok psegsAUS m)) by exact SHB0.
    assert (SZVh : id (shz0 psegsAUS m vA 648)) by exact SZV.
    assert (BANDW : forall x, SHB <= x < HIGHMEM_LO -> outside (fillWA sp vA qA nb) x).
    { intros x Hx. unfold fillWA. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *.
      destruct (Z_lt_le_dec 0 nb) as [NP|NZ];
        [destruct (QF NP) as (_ & QAM & _ & _); unfold amem_rng, SHB, HIGHMEM_LO in QAM|];
        repeat split; try exact I; lia. }
    pose proof (munch_refl (fillWA sp vA qA nb) m) as MU. pose proof (wmono_refl psegsAUS m) as WM. unfold fillWA in MU.
    vat_open V.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillF.A_DSL_FILLF.
    
    zstep. carve_frame 16%nat ST. zstep.
    
    zstep.
    destruct (Z.eq_dec nb 0) as [N0|NP].
    - 
      brF_t K0. clear K0.
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillF.dsl_fill_postA.
      do 14 eexists. split; [reflexivity|].
      split; [unfold fillWA; exact MU|]. split; [exact WM|]. split; [exact MI|].
      subst nb. change (Z.to_nat 0) with 0%nat in *. cbn [fb_last fb_list map].
      split; [vat_close; exact V|].
      split; [destruct junk; [exact QC| cbn in LJ; lia]|].
      split; [exact ST|].
      split; [split; [exact GOT| exact SHV]|].
      split; [| intros H0; lia].
      unfold id in SZVh. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch;
        [| | | exact BANDW| exact SZVh| unfold fillWA; exact MU]; unfold VSIZE; lia.
    - brF_f K0. clear K0.
      assert (NPp : 0 < nb) by lia.
      destruct (QF NPp) as (Q0 & QAM & QIM & SZQ). destruct (FQF NPp) as (FQ & FQS).
      assert (QB47 : 0 <= qA /\ qA + nb <= 2 ^ 47) by (unfold amem_rng, SHB in QAM; lia).
      assert (SZQh : id (shz psegsAUS m qA nb)) by exact SZQ.
      
      zstep. zstep. rewrite (land7_mod8 vA) by lia. brF_f K1. clear K1.
      
      do 5 zstep.
      
      do 6 zstep.
      shr3_lit vA 168.
      replace (Z.shiftr vA 3 + 21 + SHB) with (Z.shiftr vA 3 + SHB + 21) by lia.
      
      replace (0 <? qA) with true by (symmetry; apply Z.ltb_lt; exact Q0).

       
      lazymatch goal with |- evtF _ _ ?post (MS _ _ _ _ _ ?mx _) =>
        pose proof (fill_loopA (Z.to_nat nb) post RNG (sp + -16) lo vA qA nb 0 [] junk v mx) as FLOOP;
        rewrite !Z.add_0_r, !Z.sub_0_r in FLOOP; eapply FLOOP;
          [ exact AL | exact VIM | exact RV | vat_close; exact V | exact WF | exact MI
          | cbn [app]; apply (u8arr_of_rw_cells _ _ _ _ _ QC) | exact Q0 | exact QAM | exact QIM | exact SEPQ
          | lia | lia | reflexivity | cbn [app]; lia
          | exact ST
          | unfold id in SZVh; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch;
              [| | | exact BANDW| exact SZVh| unfold fillWA; exact MU]; unfold VSIZE; lia
          | unfold id in SZQh; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch;
              [| | | exact BANDW| exact SZQh| unfold fillWA; exact MU]; lia
          | exact FV | exact FVS | exact FQ | exact FQS | ] end.
      intros m' y6 y7 y11 y13 y14 y28 V' BS' MU' WM' MI' ST'.
      unfold A_FILL_X.
       
      lazymatch type of FR with rw_cells ?sg _ ?a ?cs =>
        assert (FR' : rw_cells sg m' a cs)
          by (eapply rw_cells_transport; [exact FR| exact MU'| exact WM'|
                cbn [disjoint_from cells_size csize Nat.add length]; repeat split; try exact I; lia]) end.
      clear FR. rename FR' into FR.
      assert (GOT' : rw_cells psegsAUS m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.a___asan_memcpy_2
                       [C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___asan_shadow_memory_dynamic_address)])
        by (eapply rw_cells_transport; [exact GOT| exact MU'| exact WM'|
              cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia]).
      assert (SHV' : rw_cells psegsAUS m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___asan_shadow_memory_dynamic_address
                       [C8 (Z_to_bv 64 SHB)])
        by (eapply rw_cells_transport; [exact SHV| exact MU'| exact WM'|
              cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia]).
      clear ST. rename ST' into ST.
      
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillF.dsl_fill_postA.
      assert (MUT : munch (fillWA sp vA qA nb) m m').
      { unfold fillWA. eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU'].
        unfold sub_fp. intros xx Hxx. cbn [outside] in *. clear - Hxx. intuition lia. }
      do 14 eexists. split; [reflexivity|].
      split; [exact MUT|]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM')|]. split; [exact MI'|].
      split; [exact V'|].
      split; [cbn [app] in BS'; exact BS'|].
      split; [exact ST|].
      split; [split; [exact GOT'| exact SHV']|].
      split.
      + unfold id in SZVh. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch;
          [| | | exact BANDW| exact SZVh| exact MUT]; unfold VSIZE; lia.
      + intros _. unfold id in SZQh. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch;
          [| | | exact BANDW| exact SZQh| exact MUT]; lia.
  Qed.
  Lemma dsl_fill_specA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (sp vA : Z)
      (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) (qA nb : Z) (junk : list byte) (lo : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA v ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc_wf v ->
    vA mod 8 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= vA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE ->
     
    0 <= nb ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m qA
      [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat nb) junk] ->
    (qA + nb <= vA \/ vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= qA) ->
    (0 < nb ->
     0 < qA /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng qA nb
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= qA
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m qA nb) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp ->
    lo + 16 <= sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= lo ->
    (sp <= vA \/ vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= sp - 16) ->
    (sp <= qA \/ qA + nb <= sp - 16) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of vA)
      (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE)) ->
    (0 < nb ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG qA nb
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of qA)
          (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz qA nb))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillF.dsl_fill_postA
         x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 F fc x1 sp vA v qA nb lo m)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA)
            (Z_to_bv 64 qA) (Z_to_bv 64 nb) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillF.A_DSL_FILLF) fc None m
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros until x31. intros V WF AL RV VI SZ NN B AP QF MI ST LO ATP SV SQ SH FS FI FV FVS FQ.
    eapply dsl_fill_above_shadow_cells; try eassumption.
    intros POS. destruct (QF POS) as (QP & QA & IMAGE & QS). repeat split;try assumption;lia.
  Qed.
End FillA.
