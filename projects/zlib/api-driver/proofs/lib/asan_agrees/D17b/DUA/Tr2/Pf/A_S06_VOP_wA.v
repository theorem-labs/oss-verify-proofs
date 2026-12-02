(*                          (api r2          ASAN): the VM frame's allocs line on the r2 ASan pin (row A_S06_VOP), footprint
   form. Port of the 11-15 ASan D17b/DUA/Sp/A_tr_V0A.v A_tr_VA to the r2 code: target_run+0xa74: jal tramp_alloc_count
   (             's r2 contract                                        ) ; lw alloc_base ; subw ; the format
   AddrA.d_dsl____str__4 (by name) ; a0 = V (s10) ; jal dsl_vnote (ra target_run+0xa90, A_S06_VOP_wH.A_tr_VAj).
   Kept apart from A_S06_VOP_wH (        , imported by the A_V rows) so that file's md5 stays stable. Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Pf Require U_S06_VOP_wH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_allocinjF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_S06_VOP_wH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section TrVA.
  Context {rc : runConstT}.

  (** the allocs line, + 0xa74: jal tramp_alloc_count (A_allocinjF) ; lw alloc_base ; subw a2 = n - base (32-bit) ;
      auipc ; add a1 = .str.4 ; a0 = V ; jal dsl_vnote (ra + 0xa90, which jumps to the join) *)
  Lemma A_tr_VA : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V SHF an : Z) (v : vmc)
      (bits : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= an < 2^31 ->
    VAT psegs m V v -> vmc_wf v ->
    rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] -> mem_inv psegs m ->
    rng RNG V VSIZE -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (y12 : word), bv_unsigned y12 mod 2^32 = (an - mv_alloc_base v) mod 2^32 ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF (Z_to_bv 64 A_TR_VAJ) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 AddrA.d_dsl____str__4)
                                     y12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V SHF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB AN V0 WF AEF MI RV RI K. unfold lregs0 in *. unfold VSIZE in *.
    pose proof (wf_alloc_base v WF) as R1. unfold zu32 in R1.
    unfold A_TR_VALLOC. vat_open V0.
    zstep.
    eapply evtF_cut; [eapply A_allocinjF.A_aef_count_spec; [exact AEF| exact AN| exact RI]|].
    cbv beta. intros ms' ->.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; lia) end.
    zstep. zstep. zstep. zstep. zstep. zstep.
    unfold A_TR_VAJ in K. eapply K. apply U_S06_VOP_wH.subw_mod32.
  Qed.
End TrVA.
