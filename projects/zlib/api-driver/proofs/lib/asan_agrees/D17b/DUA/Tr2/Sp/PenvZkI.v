(* reloc14 4281d1bd9af99dda8bdbe1369bf85f89 *)
(* r2 (         , claim                ,                  ): port of         D17b/DUA/Sp/PenvZkI.v (replay 0) by
             's relabel_a1 + repath_a1 (                   , base         ), statements as 11-15 by symbol. Edits (          
              right by A_ksiteA's ACI_BUFH / ACI_RSEG forms), each row written as r2's ADslRanges.drv_img_ranges row:
   - ACI_BUFH: 11-15 buf + 0x20 (bound) and buf + 0x38 (row end), relabel UNMAPPED (r2 has three `buf` symbols) ->
     r2 AddrA.d_stdin__buf + 0x20 and AddrA.d_stdin__buf + 0x38;
   - ACI_RSEG: 11-15 seg1_lo + 0x1000, relabel LIT Allocator::ReInitialize + 0x170 (an 11-15 value coincidence) ->
     r2 AddrA.seg1_lo + 0x1000;
   - ACI_SSP row end: relabel LIT __abort_lock (an 11-15 value coincidence) -> r2 AddrA.d___stack_chk_guard + 8.
   aci_row takes constr arguments (AddrA names are notations), as ASpMachI's. *)
(*            (B4 PENV_ZK,                      item 2): SpineA's Hypothesis PENV_ZK (PenvA's memory half kept across
   an allocator call's writes) at THE instance AI_I (ASpMachI.AI_I).
   -          's A_ksiteA.penvA_m_zkeepA states exactly PENV_ZK; closed, it takes only AI and three client image
     ranges: ACI_SSP (__stack_chk_guard), ACI_BUFH (the stdio buffers) and ACI_RSEG (the R segment).
   - At AI_I each range is one drv_img_ranges row (aci AI_I = drv_img_ranges, ASpMachI.aci_I_eq): ([a1115], [a1115]),
     ([a1115], [a1115]) and ([a1115], [a1115]); closed by ASpMachI's aci_row form.
   - [penv_zkI] is PENV_ZK at AI_I, for the instance's SpineA application. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface AInstanceF ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_ksiteA ASpMachI.
Import ListNotations.
Open Scope Z_scope.

Section PenvZkI.
  Context {rc : runConstT}.

  Local Notation AI_I := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpMachI.AI_I.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI_I).

  (* one drv_img_ranges row covers [P, P + n) (ASpMachI's aci_row); r2: constr arguments (AddrA names are notations) *)
  Local Tactic Notation "aci_row" constr(lo) constr(hi) :=
    exists (lo, hi); split;
      [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_DRV_CI;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In];
        repeat (first [left; reflexivity | right])
      | cbn [fst snd]; split; apply Z.leb_le; vm_compute; reflexivity ].

  Lemma aci_sspI : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Proof. aci_row (AddrA.d___stack_chk_guard) (addr! (AddrA.d___stack_chk_guard + 8)). Qed.     (* __stack_chk_guard *)

  Lemma aci_bufhI : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Proof. aci_row (AddrA.d_ofl_lock) (addr! (AddrA.d_stdin__buf + 0x38)). Qed.     (* ofl_lock .. the stdio buffers *)

  Lemma aci_rsegI : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  Proof. aci_row (AddrA.img_lo) (addr! (AddrA.seg1_lo + 0x1000)). Qed.       (* the R segment *)

  (** SpineA's PENV_ZK at AI_I *)
  Lemma penv_zkI : forall F LB sp m m' L RNG st LB0 L' RNG' st' LB',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.actx_siteA F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zpresA AI_I LB sp
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.V_A F) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI_I L RNG st LB0 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI_I L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m'.
  Proof. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.penvA_m_zkeepA AI_I aci_sspI aci_bufhI aci_rsegI). Qed.
End PenvZkI.
