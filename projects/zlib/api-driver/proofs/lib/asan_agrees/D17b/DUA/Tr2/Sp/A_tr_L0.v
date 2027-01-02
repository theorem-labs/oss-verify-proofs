(*                        (              ,            ,    ,     /       the machine walk of the ASan row A_S03_L):
                             = the r2 twin of the 11-15 ASan                       (       , replay-free by grep -c), same
   names (A_TR_VOP0, A_TR_FL0, l0_vmcA, A_tr_L0), over the r2 ASan pin          (code read by symbol + offset:
   dis/tr_asan_800_8a0.dis in my folder) and the r2 ASan vocabulary in       (D17b/DUA/Tr2/{ShadowA, LayoutA, RTlsA}).
   The spent-budget half (A_tr_L0x) is              's r2 D17b/DUA/Tr2/Sp/A_tr_J (in      ), which also gives A_TR_LOOP0 and
   the r2 loop register file lregs0 (GP SPE S1 V FB ..).
   r2 code (target_run+0x830, 12 instructions and the dsl_frame_hdr call):
     ld a0,64(s10) [step_max] ; ld a1,72(s10) [budget] ; bltu a1,a0 -> +0x840 (taken: a live iteration) ;
     mv a0,s10 ; jal dsl_frame_hdr (            's r2 D17b/DUA/Tr2/Sp/A_frame_hdrF.A_frame_hdrF_spec         , at sp = S1) ;
     ld a1,72(s10) ; sw zero,580(s10) [nbits := 0] ; add a1,a1,1 ; sd a1,72(s10) [budget++] ; li a1,255 ;
     bne a0,a1 -> +0x898 (the dispatch block), else +0x860 (the VM frame).
   r2 changes, FORCED: the cut points (11-15 +0x818 / +0x848 / +0x880 -> r2 +0x830 / +0x860 / +0x898,           's trmap);
   V in s10 (11-15 s11) and the r2 register file A_tr_J.lregs0 (the fake frame base FB in place of the raw shadow value);
   the frame header model from       D17b/DP/Tr2/Sp/P_frame_hdr (A_frame_hdrF's,    ) in place of 11-15 D17b/DU/Sp/U_fetch /
   U_frame_hdr; V's placement premise is the r2 A_frame_hdrF_spec's (S1 <= V \/ V + VSIZE <= S1 - 16: the r2 fake frame
   is either the heap's __asan_stack_malloc_5 block or on the stack), where 11-15 had V + VSIZE <= S1 - 16. Statement and proof
   otherwise the 11-15 text. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require Import P_frame_hdr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_frame_hdrF A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_TR_VOP0 : Z := AddrA.f_target_run + 0x860.
Definition A_TR_FL0 : Z := AddrA.f_target_run + 0x898.

(** V after the loop head: the header's three fields, budget + 1, nbits := 0 (U_tr_L.l0_vmc) *)
Definition l0_vmcA (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmc v payload in
  VMC (mv_prog v1) (mv_prog_len v1) (mv_pc v1) (mv_op_off v1) (mv_frame_end v1) (mv_cfg v1) (mv_cfg_len v1) (mv_repeats v1) (mv_terse v1) (mv_step_max v1)
      (mv_budget v1 + 1) (mv_steps v1) (mv_n_ok v1) (mv_n_liberr v1) (mv_n_skip v1) (mv_saw_liberr v1) (mv_last_rc v1) (mv_n_chk v1) (mv_n_fail v1)
      (mv_failed v1) (mv_alloc_base v1) (mv_out_bytes v1) (mv_out_written v1) (mv_digest v1) (mv_rng v1) (mv_arena v1) (mv_live v1)
      (mv_h v1) (mv_bits v1) 0 (mv_scratch v1).

Section TrL0.
  Context {rc : runConstT}.

  Lemma A_tr_L0 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB lo : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    VAT psegs m V v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> fetch_pre V v payload ->
    stk psegs m lo S1 -> lo + 16 <= S1 -> ATOP <= lo ->
    (S1 <= V \/ V + VSIZE <= S1 - 16) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegs m -> shz0 psegs m V VSIZE -> shz0 psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng V VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrA.img_hi <= V ->
    rng RNG lo (S1 - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    mv_budget v < mv_step_max v ->
    (forall (m' : word -> option byte) (y1 y5 y6 y12 y13 y14 y15 y16 y17 : word),
       VAT psegs m' V (l0_vmcA v payload) -> stk psegs m' lo S1 ->
       munch [(V + 16, V + 40); (S1 - 16, S1); (V + 72, V + 80); (V + 580, V + 584)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q
         (MS (lregs0 GP SPE S1 V FB y1 y5 y6 x7 (Z_to_bv 64 (hdr_raw (mv_prog_len v) payload (mv_pc v))) (Z_to_bv 64 255)
                     y12 y13 y14 y15 y16 y17 x18 x19 x20 x28 x29 x30 x31)
             F (Z_to_bv 64 (if hdr_raw (mv_prog_len v) payload (mv_pc v) =? 255 then A_TR_VOP0 else A_TR_FL0)) fc None m'
             (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_LOOP0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V0 PB MI PRE ST LO LOA VPOS SEPP PLP SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS BLT K.
    unfold lregs0 in *.
    pose proof PRE as (WF & AL8 & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in VB, FV.
    pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. pose proof (wf_pc v WF) as R3.
    pose proof (wf_prog_len v WF) as R4. unfold zu64 in R1, R2, R3, R4.
    pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
    pose proof (munch_refl [(V + 16, V + 40); (S1 - 16, S1); (V + 72, V + 80); (V + 580, V + 584)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    unfold A_TR_LOOP0. vat_open V0.
    (* ld step_max ; ld budget ; bltu budget, step_max (taken) *)
    zstep. zstep. zstep.
    brF_t Br. clear Br.
    (* mv a0,s10 ; jal dsl_frame_hdr *)
    zstep. zstep.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx V v) by (vat_close; exact V0) end.
    clear V0.
    call (A_frame_hdrF_spec RNG S1 V v payload lo).
    all: try (first [eassumption | (unfold VSIZE in *; lia)]).
    match goal with H : VAT psegs _ V (hdr_post_vmc v payload) |- _ => rename H into V2 end.
    match goal with H : stk psegs _ lo S1 |- _ => rename H into ST2 end.
    vat_open V2. unfold hdr_post_vmc in V2. vmcbn_in V2.
    (* ld budget ; sw nbits := 0 ; addi ; sd budget ; li a1,255 ; bne raw,255 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec (hdr_raw (mv_prog_len v) payload (mv_pc v)) 255) as [E255|N255].
    - brF_f Br. clear Br.
      replace (if hdr_raw (mv_prog_len v) payload (mv_pc v) =? 255 then A_TR_VOP0 else A_TR_FL0) with A_TR_VOP0 in K
        by (rewrite E255; reflexivity).
      eapply K; [unfold l0_vmcA, hdr_post_vmc; vat_close; exact V2| exact ST2| eassumption| eassumption| eassumption].
    - brF_t Br. clear Br.
      replace (if hdr_raw (mv_prog_len v) payload (mv_pc v) =? 255 then A_TR_VOP0 else A_TR_FL0) with A_TR_FL0 in K
        by (rewrite (proj2 (Z.eqb_neq _ _) N255); reflexivity).
      eapply K; [unfold l0_vmcA, hdr_post_vmc; vat_close; exact V2| exact ST2| eassumption| eassumption| eassumption].
  Qed.
End TrL0.
