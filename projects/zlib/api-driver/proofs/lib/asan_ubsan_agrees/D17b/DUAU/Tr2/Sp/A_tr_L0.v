(*                        (               ,            ,    ,     ,    ,       the machine walk of the ASan+UBSan row
   AU_S03_L):                            = the r2 AU twin of the 11-15 ASan+UBSan                            (      package),
   same names (A_TR_VOP0, A_TR_FL0, l0_vmcA, A_tr_L0), over the r2 ASan+UBSan pin (dis/tr_au_600_680.dis) and the r2 AU
   vocabulary (D17b/DUAU/Tr2); the register file and A_TR_LOOP0 are            's r2 AU D17b/DUAU/Tr2/Sp/A_tr_J (aa9f43a1;
       one copy; its walks A_tr_J / A_tr_L0x are in its A_tr_JW         ).
   r2 AU code (target_run+0x610, 12 instructions and the dsl_frame_hdr call):
     ld a0,64(s10) [step_max] ; ld a1,72(s10) [budget] ; bltu a1,a0 -> +0x620 (taken: a live iteration) ;
     mv a0,s10 ; jal dsl_frame_hdr ; ld a1,72(s10) ; sw zero,580(s10) [nbits := 0] ; add a1,a1,1 ; sd a1,72(s10) [budget++] ;
     li a1,255 ; bne a0,a1 -> +0x67c (the dispatch block), else +0x640 (the VM frame).
   THE CALL: the AU site                                       (            ; module D17b.DUAU.Tr2.Sites.A_frame_hdrF_spec_r2,
       ), taken as the Section hypothesis A_FH until its proof stands (   ); its frame is 80 bytes (11-15 both: the same);
   its vocabulary is the UBSan site D17b/DU/Tr2/Sites/dsl_frame_hdr_spec_r2's (fetch_pre_r2, hdr_raw_r2, hdr_post_vmc_r2).
   r2 changes, FORCED: the cut points (+0x610 / +0x640 / +0x67c; 11-15 both +0x480 / +0x4ac / +0x4e4); the first branch's
   sense (r2: bltu taken on a live iteration; 11-15 both: bgeu not taken); V in s10 as 11-15 both; the frame header model is
   the UBSan site's (11-15 D17b/DU/Sp/U_fetch / U_frame_hdr); frame_hdr_fun_bounds over the site's frame_hdr_fun_r2 (my
   U_S03_L_proof's     copy of 11-15                         ) with hbyte_range from the UBSan site's proof; V's placement
   premise is the AU site's disjunction (SP <= V \/ V + VSIZE <= SP - 80; 11-15 both V + VSIZE <= SP - 80). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_frame_hdr_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require dsl_frame_hdr_spec_r2_proof.   (* hbyte_range, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import A_frame_hdrF_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_J.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_TR_VOP0 : Z := AddrAU.f_target_run + 0x640.
Definition A_TR_FL0 : Z := AddrAU.f_target_run + 0x67c.

(** 11-15 D17b/DP/Sp/P_frame_hdr.v (frame_hdr_fun_bounds; U_frame_hdr.v:53), over the UBSan site's [frame_hdr_fun_r2]
    (word for word my U_S03_L_proof's     copy) *)
Lemma frame_hdr_fun_bounds : forall pl payload pc0, 0 <= pc0 <= pl ->
  0 <= hdr_raw_r2 pl payload pc0 < 256 /\ pc0 <= hdr_pc_r2 pl payload pc0 <= hdr_fe_r2 pl payload pc0 /\ hdr_fe_r2 pl payload pc0 <= pl.
Proof.
  intros pl payload pc0 H0. unfold hdr_raw_r2, hdr_pc_r2, hdr_fe_r2, frame_hdr_fun_r2.
  pose proof (dsl_frame_hdr_spec_r2_proof.hbyte_range pl payload pc0 H0) as [R1 P1].
  destruct (hbyte_r2 pl payload pc0) as [raw pc1]; cbn [fst snd] in R1, P1.
  pose proof (dsl_frame_hdr_spec_r2_proof.hbyte_range pl payload pc1 ltac:(lia)) as [R2 P2].
  destruct (hbyte_r2 pl payload pc1) as [lenb pc2]; cbn [fst snd] in R2, P2.
  destruct (lenb =? 255).
  - pose proof (dsl_frame_hdr_spec_r2_proof.hbyte_range pl payload pc2 ltac:(lia)) as [R3 P3].
    destruct (hbyte_r2 pl payload pc2) as [lo pc3]; cbn [fst snd] in R3, P3.
    pose proof (dsl_frame_hdr_spec_r2_proof.hbyte_range pl payload pc3 ltac:(lia)) as [R4 P4].
    destruct (hbyte_r2 pl payload pc3) as [hi pc4]; cbn [fst snd] in R4, P4.
    destruct (Z.leb_spec (lo + 256 * hi) (pl - pc4)); lia.
  - destruct (Z.leb_spec lenb (pl - pc2)); lia.
Qed.

(** V after the loop head: the header's three fields, budget + 1, nbits := 0 (U_tr_L.l0_vmc) *)
Definition l0_vmcA (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmc_r2 v payload in
  VMC (mv_prog v1) (mv_prog_len v1) (mv_pc v1) (mv_op_off v1) (mv_frame_end v1) (mv_cfg v1) (mv_cfg_len v1) (mv_repeats v1) (mv_terse v1) (mv_step_max v1)
      (mv_budget v1 + 1) (mv_steps v1) (mv_n_ok v1) (mv_n_liberr v1) (mv_n_skip v1) (mv_saw_liberr v1) (mv_last_rc v1) (mv_n_chk v1) (mv_n_fail v1)
      (mv_failed v1) (mv_alloc_base v1) (mv_out_bytes v1) (mv_out_written v1) (mv_digest v1) (mv_rng v1) (mv_arena v1) (mv_live v1)
      (mv_h v1) (mv_bits v1) 0 (mv_scratch v1).

Section TrL0.
  Context {rc : runConstT}.
  (** dsl_frame_hdr's AU contract (     the site statement as a Section hypothesis until its proof stands) *)
  Hypothesis A_FH : A_frame_hdrF_spec_r2_stmt.

  Lemma A_tr_L0 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 V FB lo : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    VAT psegs m V v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> fetch_pre_r2 V v payload ->
    stk psegs m lo SP -> lo + 80 <= SP -> ATOP <= lo ->
    (SP <= V \/ V + VSIZE <= SP - 80) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegs m -> shz0 psegs m V VSIZE -> shz0 psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng V VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAU.img_hi <= V ->
    ExecF.rng RNG lo (SP - lo) -> ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    ExecF.rng RNG V VSIZE -> ExecF.rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    ExecF.rng RNG (mv_prog v) (mv_prog_len v) -> ExecF.rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    mv_budget v < mv_step_max v ->
    (forall (m' : word -> option byte) (y1 y5 y6 y12 y13 y14 y15 y16 y17 : word),
       VAT psegs m' V (l0_vmcA v payload) -> stk psegs m' lo SP ->
       munch [(V + 16, V + 40); (SP - 80, SP); (V + 72, V + 80); (V + 580, V + 584)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q
         (MS (lregs0 SP GP SPE S1 V FB y1 y5 y6 x7 (Z_to_bv 64 (hdr_raw_r2 (mv_prog_len v) payload (mv_pc v))) (Z_to_bv 64 255)
                     y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
             F (Z_to_bv 64 (if hdr_raw_r2 (mv_prog_len v) payload (mv_pc v) =? 255 then A_TR_VOP0 else A_TR_FL0)) fc None m'
             (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 SP GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_LOOP0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V0 PB MI PRE ST LO LOA VPOS SEPP PLP SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS BLT K.
    unfold lregs0 in *.
    pose proof PRE as (WF & AL8 & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in VB, FV.
    pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. pose proof (wf_pc v WF) as R3.
    pose proof (wf_prog_len v WF) as R4. unfold zu64 in R1, R2, R3, R4.
    pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
    pose proof (munch_refl [(V + 16, V + 40); (SP - 80, SP); (V + 72, V + 80); (V + 580, V + 584)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    unfold A_TR_LOOP0. vat_open V0.
    (* ld step_max ; ld budget ; bltu budget, step_max (taken) *)
    zstep. zstep. zstep.
    brF_t Br. clear Br.
    (* mv a0,s10 ; jal dsl_frame_hdr *)
    zstep. zstep.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx V v) by (vat_close; exact V0) end.
    clear V0.
    call (A_FH RNG SP V v payload lo).
    all: try (first [eassumption | (unfold VSIZE in *; lia)]).
    match goal with H : VAT psegs _ V (hdr_post_vmc_r2 v payload) |- _ => rename H into V2 end.
    match goal with H : stk psegs _ lo SP |- _ => rename H into ST2 end.
    vat_open V2. unfold hdr_post_vmc_r2 in V2. vmcbn_in V2.
    (* ld budget ; sw nbits := 0 ; addi ; sd budget ; li a1,255 ; bne raw,255 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec (hdr_raw_r2 (mv_prog_len v) payload (mv_pc v)) 255) as [E255|N255].
    - brF_f Br. clear Br.
      replace (if hdr_raw_r2 (mv_prog_len v) payload (mv_pc v) =? 255 then A_TR_VOP0 else A_TR_FL0) with A_TR_VOP0 in K
        by (rewrite E255; reflexivity).
      eapply K; [unfold l0_vmcA, hdr_post_vmc_r2; vat_close; exact V2| exact ST2| eassumption| eassumption| eassumption].
    - brF_t Br. clear Br.
      replace (if hdr_raw_r2 (mv_prog_len v) payload (mv_pc v) =? 255 then A_TR_VOP0 else A_TR_FL0) with A_TR_FL0 in K
        by (rewrite (proj2 (Z.eqb_neq _ _) N255); reflexivity).
      eapply K; [unfold l0_vmcA, hdr_post_vmc_r2; vat_close; exact V2| exact ST2| eassumption| eassumption| eassumption].
  Qed.
End TrL0.
