(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmRep VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import H_hsetS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A04_hw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section Site_2228.
  

  Lemma s4_hset_loop : forall (k j : nat) (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (16 - j = k)%nat -> (j < 16)%nat -> vmc_wf v -> hset_updS (firstn j (mv_h v)) 3 old old n = None ->
    rw_cells psegsS m vA (vcells_lo v) -> rw_cells psegsS m (vA + 192) (hcells (mv_h v)) -> rw_cells psegsS m (vA + 576) (vcells_hi v) ->
    mem_inv psegsS m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y11 y13 y15 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> VAT psegsS m' vA (hset_vmcS v 3 old old n) ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y11 (Z_to_bv 64 n) y13 (Z_to_bv 64 3) y15 x16 x17 (Z_to_bv 64 old) x19 x20
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                       F (Z_to_bv 64 S4_BODY_W) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (vA + 208 + 24 * Z.of_nat j)) (Z_to_bv 64 n)
                          (Z_to_bv 64 (16 - Z.of_nat j)) (Z_to_bv 64 3) x15 x16 x17 (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
                    F (Z_to_bv 64 S4_HS_LOOP) fc None m (seg_rom psegsS)).
  Proof using Type.
    induction k as [|k IH]; intros j Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26
      x27 x28 x29 x30 x31 Hk Hj WF NONE VLO VH VHI MI HO HN VP VB K; [lia|].
    unfold S4_HS_LOOP, S4_BODY_W in *. unfold VSIZE in VB.
    pose proof (wmono_refl psegsS m) as WM.
    destruct (hslot_openS psegsS m vA v j WF Hj VH) as (pre & post & kj & pj & nj & SPLIT & LPRE & Wk & Wp & Wn & VPRE & VE & VPOST).
    destruct (firstn_split_atS (mv_h v) pre post (kj, pj, nj) SPLIT) as [FJ FJ1]. rewrite LPRE in FJ, FJ1. rewrite FJ in NONE.
    remember (vA + 192 + 24 * Z.of_nat j) as hA eqn:EhA.
    replace (vA + 208 + 24 * Z.of_nat j) with (hA + 16) by lia.
    pose proof (munch_refl [(hA + 16, hA + 24)] m) as MU.
    assert (NEXT : forall x15' : word, ((kj =? 3) && (pj =? old))%bool = false ->
      evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (hA + 16)) (Z_to_bv 64 n) (Z_to_bv 64 (16 - Z.of_nat j))
                            (Z_to_bv 64 3) x15' x16 x17 (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S4_HS_NEXT) fc None m (seg_rom psegsS))).
    { intros x15' MISS. unfold S4_HS_NEXT.
      pose proof (hset_updS_snoc_none pre (kj, pj, nj) 3 old old n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
      zstep. zstep. zstep.
      destruct (Nat.eq_dec j 15) as [J15|JLT].
      - br_f K9. try clear K9. zstep.
        apply K; [apply munch_refl| exact WM| exact MI|]. eapply hslot_close_missS; [exact WF| rewrite J15 in NONE1; exact NONE1| exact VLO| exact VH| exact VHI].
      - br_t K9. try clear K9.
        replace (hA + 40) with (vA + 208 + 24 * Z.of_nat (S j)) by lia.
        try replace (16 - Z.of_nat j + -1) with (16 - Z.of_nat (S j)) by lia.
        try replace (16 - Z.of_nat j - 1) with (16 - Z.of_nat (S j)) by lia.
        eapply (IH (S j)); try first [exact WF| exact NONE1| exact VLO| exact VH| exact VHI| exact MI| exact K| lia| unfold VSIZE; lia]. }
    zstep. rewrite (sx32_small kj) by lia.
    zstep.
    destruct (Z.eq_dec kj 3) as [EK|NK].
    2: { br_t K1. try clear K1. apply NEXT. replace (kj =? 3) with false by (symmetry; apply Z.eqb_neq; exact NK). reflexivity. }
    br_f K1. try clear K1.
    zstep. zstep.
    destruct (Z.eq_dec pj old) as [EP|NP].
    2: { br_f K2. try clear K2. apply NEXT. replace (pj =? old) with false by (symmetry; apply Z.eqb_neq; exact NP). rewrite Bool.andb_false_r. reflexivity. }
    br_t K2. try clear K2. subst kj pj.
    pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI VH.
    zstep.
    destruct KEEP as (VLO & VPRE & VPOST & VHI).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsS mx hA _ |- _ => rename H into VE' end | idtac "noVE"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU' end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM' end | idtac "noWM"];
      first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI' end | idtac "noMI"]
    end.
    apply K; [eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia| exact WM'| exact MI'|].
    subst hA. eapply (hslot_close_hitS psegsS m _ vA v j pre post 3 old n nj); try eassumption.
    all: try (unfold VSIZE; lia).
    all: eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia.
  Qed.
End Site_2228.
