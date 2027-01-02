(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_u16f.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_DSL_VOP_U64 : Z := AddrAS.f_dsl_vop_u64.

Definition vu1 (v : vmc) (payload : list byte) : vmc := set_pc v (u16_pc v payload).
Definition vu2 (v : vmc) (payload : list byte) : vmc := vu1 (vu1 v payload) payload.
Definition vu3 (v : vmc) (payload : list byte) : vmc := vu1 (vu2 v payload) payload.
Definition vu4 (v : vmc) (payload : list byte) : vmc := vu1 (vu3 v payload) payload.
Definition u64_val4 (v : vmc) (payload : list byte) : Z :=
  u16_val v payload + 65536 * u16_val (vu1 v payload) payload
  + 4294967296 * u16_val (vu2 v payload) payload + 281474976710656 * u16_val (vu3 v payload) payload.

Lemma u64_combine : forall a b c d, 0 <= a < 2^16 -> 0 <= b < 2^16 -> 0 <= c < 2^16 -> 0 <= d < 2^16 ->
  Z.lor (Z.lor (Z.shiftl (d mod 18446744073709551616) 48 mod 18446744073709551616)
               (Z.shiftl (c mod 18446744073709551616) 32 mod 18446744073709551616))
        (Z.lor (Z.shiftl (b mod 18446744073709551616) 16 mod 18446744073709551616) (a mod 18446744073709551616) mod 4294967296)
  = a + 65536 * b + 4294967296 * c + 281474976710656 * d.
Proof.
  intros a b c d Ha Hb Hc Hd.
  rewrite (Z.mod_small a), (Z.mod_small b), (Z.mod_small c), (Z.mod_small d) by lia.
  rewrite !Z.shiftl_mul_pow2 by lia.
  rewrite (Z.mod_small (b * 2 ^ 16)), (Z.mod_small (c * 2 ^ 32)), (Z.mod_small (d * 2 ^ 48)) by lia.
  rewrite (lor_pow2 16 a b) by lia. rewrite (Z.mod_small (a + b * 2 ^ 16)) by lia.
  rewrite (lor_pow2 48 (c * 2 ^ 32) d) by lia.
  replace (c * 2 ^ 32 + d * 2 ^ 48) with ((c + d * 2 ^ 16) * 2 ^ 32) by ring.
  rewrite (lor_pow2 32 (a + b * 2 ^ 16) (c + d * 2 ^ 16)) by lia.
  ring.
Qed.

Definition A_vop_u64_post (x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (u64_val4 v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsAS)
    /\ munch [(vA + 16, vA + 24); (sp - 48, sp)] m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m'
    /\ VAT psegsAS m' vA (vu4 v payload) /\ u8ro psegsAS m' (mv_prog v) payload /\ stk psegsAS m' lo sp
    /\ shbase_ok psegsAS m' /\ shz0 psegsAS m' vA VSIZE /\ shz psegsAS m' (mv_prog v) (mv_prog_len v).

Section VopU64.
  Context {rc : runConstT}.

  Lemma A_vop_u64F_spec : forall (RNG : footprint) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) payload -> mem_inv psegsAS m -> u8_pre vA v payload ->
    stk psegsAS m lo sp -> lo + 48 <= sp -> ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 48) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegsAS m -> shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAS.img_hi <= vA ->
    rng RNG lo (sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    evtF psegsAS RNG (A_vop_u64_post x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload lo m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_VOP_U64) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS.
    pose proof (u16_pre_next _ _ _ PRE) as PRE1. pose proof (u16_pre_next _ _ _ PRE1) as PRE2.
    pose proof (u16_pre_next _ _ _ PRE2) as PRE3.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).

    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
    pose proof SHB0 as [GOT SHV]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT, SHV.
    pose proof SZV as SZVr. unfold shz0, VSIZE in SZVr. rewrite N81 in SZVr.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (SV1 : shadow_of vA + 81 <= sp - 48).
    { unfold shadow_of, amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    pose proof SZP as (r & LAST & SZU).
    assert (SP1 : shadow_of (mv_prog v) + Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) <= sp - 48).
    { unfold shz_bytes, nshz. rewrite length_app, repeat_length. cbn [length].
      unfold shadow_of, amem_rng, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    vat_open V.
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 48, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold A_DSL_VOP_U64.

    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (V0 : VAT psegsAS mc vA v) by (vat_close; exact V);
      assert (SHB1 : shbase_ok psegsAS mc) by (split; [exact GOT| exact SHV]);
      assert (SZV1 : shz0 psegsAS mc vA VSIZE) by (unfold shz0, VSIZE; rewrite N81; exact SZVr);
      assert (SZP1 : shz psegsAS mc (mv_prog v) (mv_prog_len v)) by (exists r; split; [exact LAST| exact SZU])
    end.
    call (dsl_u16_specA RNG (sp - 32) vA v payload lo).
    all: try (first [eassumption | (unfold VSIZE; lia)]).

    zstep. zstep. zstep.
    call (dsl_u16_specA RNG (sp - 32) vA (vu1 v payload) payload lo).
    all: try (first [eassumption | (unfold vu1; vmcbn; unfold VSIZE; first [eassumption | lia])]).

    zstep. zstep. zstep. zstep. zstep. zstep.
    call (dsl_u16_specA RNG (sp - 32) vA (vu2 v payload) payload lo).
    all: try (first [eassumption | (unfold vu2, vu1; vmcbn; unfold VSIZE; first [eassumption | lia])]).

    zstep. zstep. zstep.
    call (dsl_u16_specA RNG (sp - 32) vA (vu3 v payload) payload lo).
    all: try (first [eassumption | (unfold vu3, vu2, vu1; vmcbn; unfold VSIZE; first [eassumption | lia])]).

    zstep. zstep. zstep. zstep.
    assert (UB : forall w, u8_pre vA w payload -> 0 <= u16_val w payload < 2^16).
    { intros w (_ & _ & _ & _ & _ & PF & _). exact (proj1 (u16_bounds (mv_frame_end w) payload (mv_pc w) PF)). }
    pose proof (UB v PRE) as B0. pose proof (UB (vu1 v payload) PRE1) as B1.
    pose proof (UB (vu2 v payload) PRE2) as B2. pose proof (UB (vu3 v payload) PRE3) as B3.
    rewrite (u64_combine (u16_val v payload) (u16_val (vu1 v payload) payload) (u16_val (vu2 v payload) payload)
               (u16_val (vu3 v payload) payload)) by lia.
    replace (sp - 32) with (sp + -32) in * by lia.
    match goal with H : stk psegsAS _ lo (sp + -32) |- _ => rename H into ST end.
    zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evtF_done. unfold A_vop_u64_post.
    do 8 eexists. split; [reflexivity|].
    repeat (split; [eassumption|]). eassumption.
  Qed.
End VopU64.
