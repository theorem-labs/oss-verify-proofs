(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA DeflatePrimeReadsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Section Read.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Local Notation ctx04 := (DeflateParamsBodyA.ctx04 resv).
Local Notation st04c := (DeflateParamsBodyA.st04c LR HP AI).
Local Notation room04 := DeflateParamsBodyA.room04.
Local Notation u8D04 := DeflateParamsBodyA.u8D04.
Local Notation wres04 := DeflateParamsBodyA.wres04.
Lemma byte : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word),
    ctx04 F FB sv -> st04c F FB RNG d s m c sv hw -> 0 < zlength (d_prog d) ->
    exists P : list byte,
      VAT psegsAS m (V_A F) c /\ u8ro psegsAS m (mv_prog c) P /\ mem_inv psegsAS m /\ u8_pre (V_A F) c P
      /\ 0 < mv_prog_len c /\ shz0 psegsAS m (V_A F) VSIZE /\ shz psegsAS m (mv_prog c) (mv_prog_len c)
      /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c)
      /\ rng RNG (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
      /\ rng RNG (mv_prog c) (mv_prog_len c)
      /\ rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))
      /\ fst (u8D04 d) = u8_val c P /\ 0 <= u8_val c P < 256
      /\ (forall (d0 : DS) (k : Z), room04 d0 k d -> room04 d0 k (snd (u8D04 d)))
      /\ (dblk d -> dblk (snd (u8D04 d)))
      /\ (forall w pv, wres04 w d c pv hw -> wres04 w (snd (u8D04 d)) (VmCells.set_pc c (u8_pc c)) pv hw)
      /\ forall m' : mem,
           VAT psegsAS m' (V_A F) (VmCells.set_pc c (u8_pc c)) -> u8ro psegsAS m' (mv_prog c) P -> mem_inv psegsAS m' ->
           shz0 psegsAS m' (V_A F) VSIZE -> shz psegsAS m' (mv_prog c) (mv_prog_len c) ->
           munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
           st04c F FB RNG (snd (u8D04 d)) s m' (VmCells.set_pc c (u8_pc c)) sv hw
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.

Proof.
  intros F FB R d s m c sv hw ctx state live.
  destruct (DeflatePrimeReadsA.byte resv F FB R d s m c sv hw ctx state live) as
    (P & vat & data & mi & pre & length & vm_shadow & prog_shadow & vm_addr & prog_addr
       & vm_range & vm_shadow_range & prog_range & prog_shadow_range & value & bound & room & hit & advanced).
  exists P. repeat first [split; [eassumption |]].
  split.
  - intro blocks. unfold u8D04. destruct (d_fe d <=? d_pc d); exact blocks.
  - exact (conj hit advanced).
Qed.
End Read.
