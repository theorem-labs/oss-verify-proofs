(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_hget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_hgetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition dsl_hget0_postR (x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z)
    (m : word -> option byte) (r : option (Z * Z * Z)) : machine_state -> Prop :=
  fun ms' => exists (x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hget_p r)) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ munch [(vA + 16, vA + 24); (sp - 64, sp)] m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'
    /\ VAT psegsAUS m' vA (set_pc v (u8_pc v)) /\ u8ro psegsAUS m' (mv_prog v) payload /\ stk psegsAUS m' lo sp
    /\ shbase_ok psegsAUS m' /\ shz0 psegsAUS m' vA VSIZE /\ shz psegsAUS m' (mv_prog v) (mv_prog_len v).
Definition dsl_hget0_postA (x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (kind lo : Z)
    (m : word -> option byte) : machine_state -> Prop :=
  dsl_hget0_postR x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc ra sp vA v payload lo m
    (hget_res v payload kind).

Section Hget0A.
  Context {rc : runConstT}.
  Variables (RNG : footprint) (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA : Z) (v : vmc) (payload : list byte) (kind lo : Z)
            (m : word -> option byte).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis LO : lo + 64 <= sp.
  Hypothesis LOA : ATOP <= lo.
  Hypothesis SEPV : sp <= vA \/ vA + VSIZE <= sp - 64.
  Hypothesis SEPP : mv_prog v + mv_prog_len v <= lo.
  Hypothesis PLP : 0 < mv_prog_len v.
  Hypothesis SHB0 : shbase_ok psegsAUS m.
  Hypothesis SZV0 : shz0 psegsAUS m vA VSIZE.
  Hypothesis SZP0 : shz psegsAUS m (mv_prog v) (mv_prog_len v).
  Hypothesis RV : amem_rng vA VSIZE.
  Hypothesis RP : amem_rng (mv_prog v) (mv_prog_len v).
  Hypothesis VIM : AddrAUS.img_hi <= vA.

  Lemma band_out0 : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (sp - 64, sp)] x.
  Proof.
    intros x Hx. pose proof (@ATOP_lo rc) as ALO. cbn [outside].
    unfold amem_rng, SHB, HIGHMEM_LO in *. unfold VSIZE in *. repeat split; try exact I; lia.
  Qed.

  Lemma hget0_post_facts : forall m', munch [(vA + 16, vA + 24); (sp - 64, sp)] m m' -> wmono psegsAUS m m' ->
    u8ro psegsAUS m (mv_prog v) payload ->
    u8ro psegsAUS m' (mv_prog v) payload /\ shbase_ok psegsAUS m' /\ shz0 psegsAUS m' vA VSIZE
    /\ shz psegsAUS m' (mv_prog v) (mv_prog_len v).
  Proof.
    intros m' MU WM PB. pose proof (@ATOP_lo rc) as ALO.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV |- *.
    unfold amem_rng, SHB, HIGHMEM_LO in RV, RP. unfold VSIZE in *.
    split; [| split; [| split]].
    - unfold u8ro in *. eapply bytes_at_munch; [exact PB| exact MU|]. intros i Hi. cbn [outside]. repeat split; try exact I; lia.
    - unfold shbase_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR.
      split.
      + eapply rw_cells_munch; [exact GOT| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
      + eapply rw_cells_munch; [exact SHV| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
    - eapply shz0_munch; [lia| lia| lia| exact band_out0| exact SZV0| exact MU].
    - eapply shz_munch; [lia| lia| lia| exact band_out0| exact SZP0| exact MU].
  Qed.

  Local Ltac hideI H := let T := type of H in change (id T) in H.

  Local Ltac hpf0 PB0 mf H :=
    assert (H : u8ro psegsAUS mf (mv_prog v) payload /\ shbase_ok psegsAUS mf
                /\ shz0 psegsAUS mf vA VSIZE /\ shz psegsAUS mf (mv_prog v) (mv_prog_len v))
      by (eapply hget0_post_facts; first [eassumption | unfold id in PB0; exact PB0]).

  Lemma hget0_loopA : forall (c : nat) (t SV : Z) (y1 y11 y15 y16 y17 : word) (m1 : word -> option byte) (j0 : list byte),
    (0 < c <= 16)%nat -> (0 <= t /\ t + Z.of_nat c <= 300) ->
    id (SV = Z.shiftr vA 3 + SHB) ->
    0 <= SV -> SV + 81 <= lo -> (SV + 81 <= vA \/ vA + 648 <= SV) ->
    let v1 := set_pc v (u8_pc v) in
    rw_cells psegsAUS m1 vA (vcells_lo v1) -> rw_cells psegsAUS m1 (vA + 192) (hcells (mv_h v)) ->
    rw_cells psegsAUS m1 (vA + 576) (vcells_hi v1) ->
    mem_inv psegsAUS m1 -> stk psegsAUS m1 lo (sp + -48) ->
    rw_cells psegsAUS m1 (sp + -48) [CB 8 j0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    u8ro psegsAUS m1 SV (repeat (Z_to_bv 8 0) 81) ->
    munch [(vA + 16, vA + 24); (sp - 64, sp)] m m1 -> wmono psegsAUS m m1 ->
    u8ro psegsAUS m (mv_prog v) payload ->
    rng RNG lo (sp - lo) -> rng RNG vA 648 -> rng RNG SV 81 ->
    (forall r, hget_scan (mv_h v) t c kind = r ->
      evtF psegsAUS RNG
        (dsl_hget0_postR x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v
           payload lo m r)
        (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 0) (Z_to_bv 64 kind) (Z_to_bv 64 t) y11
                 (Z_to_bv 64 (vA + 192)) (Z_to_bv 64 (18446744073709551615 - (vA + 192))) (Z_to_bv 64 (Z.of_nat c))
                 y15 y16 y17 (Z_to_bv 64 vA) (Z_to_bv 64 SHB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 A_HGET_LOOP) fc None m1 (seg_rom psegsAUS))).
  Proof.
    induction c as [|c IH];
      intros t SV y1 y11 y15 y16 y17 m1 j0 Hc Ht ESV SV0 SVS SVV v1 VLO VH VHI MI ST FR SZV MU WM PB0
             FSTK FV FVS r Hr; [lia|].
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64 + 48) by (destruct ST as (? & ? & _); lia).
    pose proof (Z.mod_pos_bound t 16 ltac:(lia)) as TM.
    unfold amem_rng, SHB, HIGHMEM_LO in RV.

    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).

    lazymatch type of PB0 with ?T => change (id T) in PB0 end.

    destruct (nth_error (mv_h v) (Z.to_nat (t mod 16))) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
    destruct (nth_error_split (mv_h v) (Z.to_nat (t mod 16)) _ NE) as (pre & post & SPLIT & LPRE).
    pose proof (wf_h v WF) as WH. rewrite SPLIT in WH. apply Forall_app in WH. destruct WH as [_ WH].
    inversion WH as [|e' l We Wpost]; subst e' l.
    destruct e as [[kj pj] nj]. cbn in We. destruct We as (Wk & Wp & Wn). unfold zi31, zu64 in Wk, Wp, Wn.
    pose proof VH as VH0. rewrite SPLIT in VH0. apply (hcells_split3 psegsAUS) in VH0. destruct VH0 as (VPRE & VE & VPOST).
    rewrite LPRE, Z2Nat.id in VE by lia.
    unfold hcell in VE. remember (vA + 192 + 24 * (t mod 16)) as hA eqn:EhA. clear VPRE VPOST.

    hideI SVV. hideI SEP. hideI SEPV. hideI RV.
    cbn [hget_scan] in Hr. rewrite NE in Hr.
    unfold A_HGET_LOOP.

    zstep. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2 ^ 4) with 16.
    zstep. zstep. zstep. rewrite (shl_mod64_small (t mod 16) 5), (shl_mod64_small (t mod 16) 3) by lia.
    replace (t mod 16 * 2^5 - t mod 16 * 2^3) with (24 * (t mod 16)) by lia.

    zstep. brF_f K0. clear K0.

    zstep. replace (vA + 192 + 24 * (t mod 16)) with hA by exact EhA.

    zstep. zstep.
    assert (ESH : Z.shiftr hA 3 + SHB = SV + (24 + 3 * (t mod 16))).
    { rewrite EhA. unfold id in ESV. rewrite ESV.
      replace (vA + 192 + 24 * (t mod 16)) with (vA + 8 * (24 + 3 * (t mod 16))) by lia. rewrite shr3_add by lia. ring. }
    rewrite ESH. shz_rd SZV (24 + 3 * (t mod 16)).
    zstep. zstep. if_false.

    zstep. rewrite (sx32_small kj) by lia. zstep.
    destruct (Z.eq_dec kj kind) as [EK|NK].
    -
      brF_t K1. clear K1. replace (kj =? kind) with true in Hr by (symmetry; apply Z.eqb_eq; exact EK). subst r.

      zstep. brF_t KZ. clear KZ.

      zstep. zstep. zstep.
      assert (ESH8 : Z.shiftr (hA + 8) 3 + SHB = SV + (25 + 3 * (t mod 16))).
      { rewrite EhA. unfold id in ESV. rewrite ESV.
        replace (vA + 192 + 24 * (t mod 16) + 8) with (vA + 8 * (25 + 3 * (t mod 16))) by lia. rewrite shr3_add by lia. ring. }
      rewrite ESH8. shz_rd SZV (25 + 3 * (t mod 16)). zstep. zstep. if_false.
      zstep. zstep.

      zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      unfold id in SVV, SEP, SEPV, RV.
      apply evtF_done. unfold dsl_hget0_postR. cbn [hget_p]. do 8 eexists.
      hpf0 PB0 m1 HPF. destruct HPF as (PB' & SB' & SVf & SPf).
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [lazymatch goal with |- VAT _ ?mx _ _ => apply (proj2 (VAT_hsplit psegsAUS mx vA v1 HL)) end;
              split; [exact VLO| split; [exact VH| exact VHI]]|].
      split; [exact PB'|]. split; [assumption|].
      split; [exact SB'|]. split; [exact SVf| exact SPf].
    -
      brF_f K1. clear K1. replace (kj =? kind) with false in Hr by (symmetry; apply Z.eqb_neq; exact NK).

      zstep. replace (Z.of_nat (S c) + -1) with (Z.of_nat c) by lia. rewrite swrap32_id by lia.
      zstep. zstep.
      destruct (Nat.eq_dec c 0) as [C0|CP].
      +
        brF_f K3. clear K3. subst c. cbn [hget_scan] in Hr. subst r.

        zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
        unfold id in SVV, SEP, SEPV, RV.
        apply evtF_done. unfold dsl_hget0_postR. cbn [hget_p]. do 8 eexists.
        hpf0 PB0 m1 HPF. destruct HPF as (PB' & SB' & SVf & SPf).
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
        split; [lazymatch goal with |- VAT _ ?mx _ _ => apply (proj2 (VAT_hsplit psegsAUS mx vA v1 HL)) end;
                split; [exact VLO| split; [exact VH| exact VHI]]|].
        split; [exact PB'|]. split; [assumption|].
        split; [exact SB'|]. split; [exact SVf| exact SPf].
      + brF_t K3. clear K3. unfold id in PB0, SVV, SEP, SEPV, RV.
        eapply (IH (t + 1)); try eassumption; try lia.
  Qed.

  Lemma dsl_hget0_specA_ : forall (x13 x14 x15 x16 x17 : word),
    VAT psegsAUS m vA v -> u8ro psegsAUS m (mv_prog v) payload -> mem_inv psegsAUS m -> stk psegsAUS m lo sp ->
    rng RNG lo (sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    evtF psegsAUS RNG
      (dsl_hget0_postA x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v
                       payload kind lo m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 0) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_HGET) fc None m (seg_rom psegsAUS)).
  Proof.
    intros x13 x14 x15 x16 x17 V PB MI ST FSTK FIMG FV FVS0 FP FPS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl.
    pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (HLA : HIGHMEM_LO <= lo) by (unfold HIGHMEM_LO; lia).
    assert (SHBp : 0 < SHB) by (unfold SHB; lia).
    pose proof (amem_rng_bnd _ _ RP) as [_ PB47].
    pose proof (u8_val_range v payload) as BR.

    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.

    pose proof (nshz_alA vA 81 ltac:(lia) AL ltac:(lia)) as N81. change (8 * 81) with 648 in N81.
    change (Z.to_nat 81) with 81%nat in N81.
    pose proof (shadow_topA vA 648 RV ltac:(lia)) as [SV0 SVT].
    rewrite N81 in SVT. change (Z.of_nat 81) with 81 in SVT.

    pose proof FVS0 as FVS. rewrite N81 in FVS. change (Z.of_nat 81) with 81 in FVS.
    unfold shadow_of in FVS, SV0, SVT.

    pose proof (shadow_side2A vA 648 _ _ _ _ RV SV0 SVT SV0 SVT) as SVR.

    assert (PB0 : id (u8ro psegsAUS m (mv_prog v) payload)) by exact PB.
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 64, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    vat_open V.
    unfold A_DSL_HGET.

    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.

    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    clear GOT SHV.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsAUS mx vA v) by (vat_close; exact V) end. clear V.
    lazymatch goal with M : munch _ m ?mx, W : wmono _ m ?mx |- _ => hpf0 PB0 mx HPF end.
    destruct HPF as (PB1 & SB1 & SVf1 & SPf1).

    call (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -48) vA v payload lo);
      [exact V1| exact PB1| exact MI| exact PRE| exact ST| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| exact SB1
      | exact SVf1| exact SPf1| exact RV| exact RP| exact VIM|].
    clear V1. rename PC into V2. rename PC1 into ST2. rename MI0 into MI.

    zstep. zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.land7_mod8 vA) by lia. brF_f K0. clear K0.

    zstep. zstep. rewrite (lxor_ones64 (vA + 192)) by lia. zstep.
    pose proof (proj1 (VAT_hsplit psegsAUS _ vA (set_pc v (u8_pc v)) HL) V2) as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.

    lazymatch goal with M : munch _ m ?mx, W : wmono _ m ?mx |- _ => hpf0 PB0 mx HPL end.
    destruct HPL as (_ & _ & SZV & _).
    unfold shz0, VSIZE in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.
    pose proof ESV as ESV'. unfold id in ESV'. rewrite <- ESV' in SZV. clear ESV'.
    unfold id in PB0. unfold dsl_hget0_postA.
    change (Z_to_bv 64 16) with (Z_to_bv 64 (Z.of_nat 16)).
    try (change (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_hget + 0x48))) with (Z_to_bv 64 A_HGET_LOOP)).
    eapply (hget0_loopA 16 (u8_val v payload) SV); try eassumption; try lia; try reflexivity.
  Qed.

End Hget0A.

Section Hget0Top.
  Context {rc : runConstT}.

  Lemma dsl_hget0_specA : forall (RNG : footprint) (sp vA : Z) (v : vmc) (payload : list byte) (kind lo : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAUS m vA v -> u8ro psegsAUS m (mv_prog v) payload -> mem_inv psegsAUS m -> u8_pre vA v payload ->
    0 <= kind < 2^31 ->
    stk psegsAUS m lo sp -> lo + 64 <= sp -> ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 64) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegsAUS m -> shz0 psegsAUS m vA VSIZE -> shz psegsAUS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    AddrAUS.img_hi <= vA ->
    rng RNG lo (sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    evtF psegsAUS RNG
      (dsl_hget0_postA x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v
                       payload kind lo m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 0) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_HGET) fc None m (seg_rom psegsAUS)).
  Proof. intros. eapply dsl_hget0_specA_; eassumption. Qed.
End Hget0Top.
