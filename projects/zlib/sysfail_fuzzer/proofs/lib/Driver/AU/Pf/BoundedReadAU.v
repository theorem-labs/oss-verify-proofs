(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import AddrAUS DAUSImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag A_u32 A_take.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz := (Z_to_bv 64).
#[local] Abbreviation mem := (word -> option byte).

Definition bounded_post (x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA cap : Z) (v : vmc) (P : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms => exists (u1 u11 u12 u13 u14 u15 u16 u17 : word) (m' : mem),
    ms = MS (mkR u1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz ((u16_val v P) mod (cap + 1)))
               u11 u12 u13 u14 u15 u16 u17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ munch [(vA + 16,vA + 24);(sp - 48,sp)] m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'
    /\ VAT psegsAUS m' vA (set_pc v (u16_pc v P)) /\ u8ro psegsAUS m' (mv_prog v) P
    /\ stk psegsAUS m' lo sp /\ shbase_ok psegsAUS m' /\ shz0 psegsAUS m' vA VSIZE
    /\ shz psegsAUS m' (mv_prog v) (mv_prog_len v).

Lemma bounded_read_full {rc : runConstT} : forall (RNG : footprint) (sp vA cap : Z) (v : vmc) (P : list byte) (lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAUS m vA v -> u8ro psegsAUS m (mv_prog v) P -> mem_inv psegsAUS m -> u8_pre vA v P ->
    0 <= cap <= 65536 -> stk psegsAUS m lo sp -> lo + 48 <= sp -> ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 48) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegsAUS m -> shz0 psegsAUS m vA VSIZE -> shz psegsAUS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAUS.img_hi <= vA ->
    rng RNG lo (sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    evtF psegsAUS RNG (bounded_post x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA cap v P lo m)
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz cap) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros V PB MI PRE CAP ST ROOM LOA SEPV SEPP PLP SHB0 SZV SZP RV RP VIM FS FI FV FVS FP FPS.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPR & _).
  assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
  assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
  pose proof (munch_refl [(vA + 16,vA + 24);(sp - 48,sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16,vA + 24);(sp - 48,sp)] x).
  { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
  pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
  assert (FS1 : rng RNG lo (sp + -32 - lo)) by (eapply rng_sub'; [exact FS|lia]).
  pose proof (u8_pre_next vA v P PRE) as PRE1. pose proof (u16_two_u8A v P) as [VAL CUR].
  pose proof (u8_val_range v P) as R1. pose proof (u8_val_range (set_pc v (u8_pc v)) P) as R2.
  vat_open V.
  zstep. carve_frame 32%nat ST. do 7 zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (V1 : VAT psegsAUS mx vA v) by (vat_close; exact V);
    assert (SZV1 : shz0 psegsAUS mx vA 648) by (eapply shz0_munch; [lia|lia|lia|exact BAND|exact SZV|exact MU]);
    assert (SZP1 : shz psegsAUS mx (mv_prog v) (mv_prog_len v)) by (eapply shz_munch; [lia|lia|lia|exact BAND|exact SZP|exact MU]) end.
  clear V.
  call (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -32) vA v P lo);
    [exact V1|exact PB|exact MI|exact PRE|exact ST|lia|exact LOA|unfold VSIZE; lia|exact SEPP|exact PLP|split; [exact GOT|exact SHV]|exact SZV1|exact SZP1|exact RV|exact RP|exact VIM|].
  rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
  rename MI0 into MI2.
  do 3 zstep.
  call (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -32) vA (set_pc v (u8_pc v)) P lo);
    [exact V2|exact PB2|exact MI2|exact PRE1|exact ST2|lia|exact LOA|unfold VSIZE; lia|exact SEPP|exact PLP|exact SHB2|exact SZV2|exact SZP2|exact RV|exact RP|exact VIM|].
  rename PC into V3. rename PC0 into PB3. rename PC1 into ST3. rename PC2 into SHB3. rename PC3 into SZV3. rename POST into SZP3.
  match goal with H : mem_inv psegsAUS ?mm |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into MI3 end.
  rewrite <- CUR in V3.
  do 3 zstep. rewrite (lor_two_bytesA _ _ R1 R2), <- VAL.
  zstep. destruct (Z_lt_ge_dec cap 65536) as [small|full].
  2: assert (cap=65536) by lia.
  all: first [brF_t B; clear B | subst cap; brF_f B; clear B; zstep]; zstep; zstep.
  all: once (pose proof (u16_bounds (mv_frame_end v) P (mv_pc v) PCFE) as [RU PU]; fold (u16_val v P) in RU;
  rewrite H_bounded.v_remuw_small by lia;
  do 5 zstep; release_frame FR ST3 sp; zstep;
  apply evtF_done; unfold bounded_post; do 9 eexists; split; [reflexivity|];
  split; [exact MU|]; split; [exact WM|]; split; [exact MI3|]; split; [exact V3|];
  split; [exact PB3|]; split; [exact ST3|]; split; [exact SHB3|]; split; assumption).
Qed.

Lemma bounded_read {rc : runConstT} : forall (RNG : footprint) (sp vA cap : Z) (v : vmc) (P : list byte) (lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAUS m vA v -> u8ro psegsAUS m (mv_prog v) P -> mem_inv psegsAUS m -> u8_pre vA v P ->
    0 <= cap < 65536 -> stk psegsAUS m lo sp -> lo + 48 <= sp -> ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 48) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegsAUS m -> shz0 psegsAUS m vA VSIZE -> shz psegsAUS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAUS.img_hi <= vA ->
    rng RNG lo (sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    evtF psegsAUS RNG (bounded_post x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA cap v P lo m)
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz cap) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS)).
Proof.
  intros. eapply bounded_read_full; first [assumption|lia].
Qed.
