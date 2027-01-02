(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_foldF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation wz z := (Z_to_bv 64 z).

Lemma nshz_valFo : forall P len, 0 <= P -> 0 < len ->
  Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len HP HL. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

Section FoldF.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  Local Ltac vrd H k :=
    lazymatch type of H with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
      let RD := fresh "RD" in
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (B + k)) H
                    ltac:(apply nth_error_repeat; lia) ltac:(lia) eq_refl) as RD
    end.

  Lemma fold_loopF : forall (k : nat) (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (P n i h0 : Z)
      (bs : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x7 x8 x9 x10 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < P -> P + n <= 2^47 -> Z.of_nat (length bs) = n -> 0 <= i < n -> Z.of_nat k = n - i ->
    0 <= h0 < 2^64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P bs ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (Z.shiftr P 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P n)) ->
    (forall (y7 y28 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 (wz (18446744073709551615 - P)) (wz 1099511628211) y7 x8 x9 x10
                  (wz (P + n)) (wz 0) (wz (P + n)) x14 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_fold h0 (map bv_unsigned bs))) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (wz n)
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
             F (wz (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_fold + 0x98))) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 (wz (18446744073709551615 - P)) (wz 1099511628211) x7 x8 x9 x10
               (wz (P + i)) (wz (n - i)) (wz (P + i)) x14
               (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_fold h0 (map bv_unsigned (firstn (Z.to_nat i) bs)))) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (wz i)
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_fold + 0x50))) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    induction k as [|k IH]; intros until x31;
      intros P0 P47 LEN Hi Hk Rh0 SZP MI PB RP RPS K; [lia|].
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (fnv_fold_range (map bv_unsigned (firstn (Z.to_nat i) bs)) h0 Rh0) as Rh.

    zstep. brF_f K0. clear K0.

    zstep. zstep.
    destruct (shz_read psegsAUS m P n (P + i) ltac:(lia) ltac:(lia) ltac:(lia) SZP ltac:(lia)) as (ks & RDP & AOK).
    unfold shadow_of in RDP.
    assert (QSin : Z.shiftr P 3 + SHB <= Z.shiftr (P + i) 3 + SHB
                   /\ Z.shiftr (P + i) 3 + SHB + 1 <= Z.shiftr P 3 + SHB + Z.of_nat (nshz P n)).
    { clear - P0 P47 Hi. rewrite nshz_valFo by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (P / 8 <= (P + i) / 8) by (apply Z.div_le_mono; lia).
      assert ((P + i) / 8 <= (P + n - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
    set (QP := Z.shiftr (P + i) 3 + SHB) in *.
    set (SPB := Z.shiftr P 3 + SHB) in *. set (NPB := Z.of_nat (nshz P n)) in *.
    lazymatch type of RDP with mrd ?s ?mm (wa QP) = _ =>
      assert (RDQ : ov_read_bytes s mm (wa QP) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
    zstep.
    destruct (Z.eqb_spec ks 0) as [KZ|KN].
    1: (subst ks; zstep; if_false).
    2: (assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
        rewrite (sxb_small ks) by lia;
        zstep; brF_t K4; clear K4;
        zstep; zstep;
        rewrite (lts_land7 (P + i) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia)).

    all: destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    all: pose proof (u8ro_read psegsAUS _ P bs i b (wa (P + i)) PB NB ltac:(lia) eq_refl) as RDB.
    all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.

    all: replace (wz (Z.lxor (fnv_fold h0 (map bv_unsigned (firstn (Z.to_nat i) bs))) (bv_unsigned b) * 1099511628211))
           with (wz (fnv_fold h0 (map bv_unsigned (firstn (Z.to_nat (i + 1)) bs))))
           by (rewrite Z.add_1_r, Z2Nat.inj_succ, (firstn_S_snoc _ _ _ NB), map_app by lia; cbn [map];
               rewrite fnv_fold_app1; unfold fnv_step, m64, ones64, fnv_prime; change 18446744073709551615 with (Z.ones 64);
               rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).

    all: zstep.
    all: destruct (Z.eq_dec (i + 1) n) as [END|MORE].

    1,3: brF_f Br; clear Br; zstep;
         replace (P + i + 1) with (P + n) by lia; replace (n - i + -1) with 0 by lia;
         replace (i + 1) with n by lia; rewrite firstn_all2 by lia; apply K.

    all: brF_t Br; clear Br.
    all: replace (P + i + 1) with (P + (i + 1)) by lia.
    all: replace (n - i + -1) with (n - (i + 1)) by lia.
    all: eapply (IH Q RNG P n (i + 1) h0 bs m F fc); try eassumption; try lia.
  Qed.

  Lemma dsl_fold_specA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (sp vA P n : Z) (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) (bs : list byte) (lo : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    vA mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= vA -> vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc_wf v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE ->
    Z.of_nat (length bs) = n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P bs ->
    (P + n <= vA \/ vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= P) ->
    (0 < n -> 0 < P /\ P + n <= 2^47 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp -> lo + 16 <= sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= lo ->
    (sp <= vA \/ vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= lo) -> (sp <= P \/ P + n <= lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (sp - lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of vA) 81 ->
    (0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P n))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_foldF.dsl_fold_postA x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 F fc x1 sp vA P n v bs lo m)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz P) (wz n) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_foldF.A_DSL_FOLDF) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros until x31.
    intros AL VI S47 AMR V WF SZV LEN PB APART HP MI ST LO LOA SEPV SEPP SHB0 FSTK FIMG FV FVS FP.
    unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_digest v WF) as Rdg. unfold zu64 in Rdg.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    assert (V0 : 0 <= vA) by lia.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.
    unfold shadow_of in FVS.

    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr vA 3 + SHB + 81 <= sp - 16).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).

    assert (SVR : Z.shiftr vA 3 + SHB + 81 <= vA \/ vA + 648 <= Z.shiftr vA 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 160, vA + 168); (sp - 16, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    set (SV := Z.shiftr vA 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity. clearbody SV.
    assert (HPh : id (0 < n -> 0 < P /\ P + n <= 2^47 /\ shz psegsAUS m P n)) by exact HP. clear HP.
    pose proof (munch_refl [(vA + 160, vA + 168); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    vat_open V.
    unfold A_DSL_FOLDF.

    zstep. carve_frame 16%nat ST. zstep.

    zstep. zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.land7_mod8 vA) by lia. brF_f K0. clear K0.

    zstep. zstep. zstep. zstep. zstep. zstep.

    vsh vA 160 SV ESV. vrd SZV 20. zstep. zstep. if_false.

    zstep. zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    -
      brF_t K1. clear K1.
      vrd SZV 20. zstep. zstep. if_false.
      zstep.
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold dsl_fold_postA.
      do 14 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split.
      { vat_close. destruct bs; [| cbn [length] in LEN; lia]. cbn [map]. rewrite fnv_fold_nil. exact V. }
      split; [exact PB|]. split; [exact ST|].
      split; [split; [exact GOT| exact SHV]|].
      split.
      { unfold shz0, VSIZE. rewrite N81. unfold shadow_of. unfold id in ESV. rewrite <- ESV. exact SZV. }
      intros NPOS. lia.
    - assert (NPOS : 0 < n) by lia.
      unfold id in HPh. destruct (HPh NPOS) as (P0 & P47 & SZP).
      destruct (FP NPOS) as (RP & RPS). unfold shadow_of in RPS.
      assert (SZPh : id (shz psegsAUS m P n)) by exact SZP. clear SZP.
      brF_f K1. clear K1.

      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (lxor_ones64 P) by lia.

      lazymatch goal with MUH : munch _ m ?m1 |- _ =>
        assert (SZP1 : shz psegsAUS m1 P n)
          by (unfold id in SZPh;
              eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch;
              [lia| lia| lia| exact BAND| exact SZPh| exact MUH]);
        pose proof (fold_loopF (Z.to_nat n)
                      (dsl_fold_postA x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 F fc x1 sp vA P n v bs lo m)
                      RNG P n 0 (mv_digest v) bs m1 F fc) as L0 end.
      rewrite !Z.add_0_r, Z.sub_0_r in L0.
      change (firstn (Z.to_nat 0) bs) with (@nil byte) in L0. cbn [map] in L0. rewrite fnv_fold_nil in L0.
      eapply L0; try eassumption; try lia.

      intros y7 y28.
      vrd SZV 20. zstep. zstep. if_false.
      zstep.
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold dsl_fold_postA.
      do 14 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [vat_close; exact V|].
      split; [exact PB|]. split; [exact ST|].
      split; [split; [exact GOT| exact SHV]|].
      split.
      { unfold shz0, VSIZE. rewrite N81. unfold shadow_of. unfold id in ESV. rewrite <- ESV. exact SZV. }
      intros _. unfold id in SZPh.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch; [lia| lia| lia| exact BAND| exact SZPh| exact MU].
  Qed.
End FoldF.
