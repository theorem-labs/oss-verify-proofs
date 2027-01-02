(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_take.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32 ShadowKitA.
Import ListNotations. Open Scope Z_scope. Local Notation wz := (Z_to_bv 64).
Section Clear. Context {rc : runConstT}.
  Lemma take_after_clear : forall (RNG : footprint) (sp vA OA : Z) (v : vmc) (payload : list byte) (cap lo : Z) (junk : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sp <= OA -> VAT psegsAUS m vA v -> u8ro psegsAUS m (mv_prog v) payload -> mem_inv psegsAUS m -> u8_pre vA v payload ->
    0 <= cap <= 2 ^ 16 ->
    rw_cells psegsAUS m OA [C8 junk] -> OA mod 8 = 0 -> (OA + 8 <= vA \/ vA + VSIZE <= OA) -> (OA + 8 <= sp - 64 \/ sp <= OA) ->
    (OA + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= OA) ->
    stk psegsAUS m lo sp -> lo + 64 <= sp -> ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 64) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegsAUS m -> shz0 psegsAUS m vA VSIZE -> shz psegsAUS m (mv_prog v) (mv_prog_len v) -> shz0 psegsAUS m OA 8 ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> amem_rng OA 8 -> AddrAUS.img_hi <= vA -> AddrAUS.img_hi <= OA ->

    rng RNG lo (sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG OA 8 -> rng RNG (shadow_of OA) 1 ->
    evtF psegsAUS RNG (dsl_take_postA x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA v payload cap lo m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 cap) (Z_to_bv 64 OA) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_TAKE) fc None (write_to_mem m (wa OA) (le8 (wz 0))) (seg_rom psegsAUS)).

Proof.
  intros until x31. intros SOA V PB MI PRE CAP OC OAL OSV OSS OSP ST LO LOA SEPV SEPP PLP SHB0 SZV SZP SZO RV RP RO VIM OIM
    FSTK FIMG FV FVS FP FPS FO FOS.
  set (m0 := write_to_mem m (wa OA) (le8 (wz 0))) in *.
  pose proof PRE as (_ & _ & VP & _ & PL & _ & _ & PP & _).
  pose proof OC as [_ WR]. change (wr_at psegsAUS m OA 8) in WR.
  pose proof WR as (L & H & _).
  assert (MU : munch [(OA,OA+8)] m m0).
  { apply munch_write; [apply munch_refl|lia|rewrite length_le8;lia|rewrite length_le8; left;split;lia]. }
  assert (WM : wmono psegsAUS m m0) by (apply wmono_write, wmono_refl).
  pose proof (rw_cells_write psegsAUS m OA [C8 junk] 0 (C8 junk) (C8 (wz 0)) OC eq_refl eq_refl I) as OC0.
  rewrite Z.add_0_r in OC0.
  assert (M0 : mem_inv psegsAUS m0).
  { apply (mem_inv_store_cbytes psegsAUS m (wa OA) (C8 (wz 0))); [exact MI|exact I|].
    pose proof (wr_at_store_ok psegsAUS m OA 8 0 8 WR ltac:(lia) ltac:(lia)) as W. rewrite Z.add_0_r in W. exact W. }
  assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(OA,OA+8)] x).
  { intros x HX. cbn [outside]. unfold amem_rng in RO. split; [lia|exact I]. }
  eapply evtF_mono.
  { eapply (dsl_take_specA RNG sp vA OA v payload cap lo (wz 0) m0); try eassumption.
    - unfold VAT in *. eapply rw_cells_transport; [exact V|exact MU|exact WM|].
      rewrite vcells_size. cbn [disjoint_from]. split; [lia|exact I].
    - unfold u8ro in *. eapply ShadowKitA.bytes_at_munch; [exact PB|exact MU|].
      intros i Hi. cbn [outside]. split; [lia|exact I].
    - eapply stk_transport_disjoint; [exact ST|exact MU|exact WM|]. cbn [disjoint_from]. split; [left;lia|exact I].
    - destruct SHB0 as [A B]. split; eapply rw_cells_transport; [exact A|exact MU|exact WM| |exact B|exact MU|exact WM|];
        cbn [disjoint_from]; split; [left; change (A_SHGOT + 8 <= OA); unfold A_SHGOT;lia|exact I|left;change (A_SHVAR + 8 <= OA);unfold A_SHVAR;lia|exact I].
    - eapply A_u32.shz0_munch; [lia|unfold amem_rng, SHB in RV;lia|unfold VSIZE;lia|exact BAND|exact SZV|exact MU].
    - eapply A_u32.shz_munch; [lia|unfold amem_rng, SHB in RP;lia|lia|exact BAND|exact SZP|exact MU].
    - eapply A_u32.shz0_munch; [lia|unfold amem_rng, SHB in RO;lia|lia|exact BAND|exact SZO|exact MU]. }
  intros ms (q1 & q11 & q12 & q13 & q14 & q15 & q16 & q17 & mf & E & MUF & WMF & POST).
  exists q1,q11,q12,q13,q14,q15,q16,q17,mf. split; [exact E|]. split.
  - eapply munch_trans; [|exact MUF]. eapply munch_weaken; [|exact MU].
    intros z HX. cbn [outside] in *. tauto.
  - split; [eapply wmono_trans; eassumption|exact POST].
Qed.
End Clear.
