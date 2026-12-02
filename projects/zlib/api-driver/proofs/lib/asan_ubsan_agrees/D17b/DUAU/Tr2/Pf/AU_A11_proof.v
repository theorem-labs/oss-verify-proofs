(*                      (row AU_A11,              ;             ,     ,    ,    ): THE AU_A11 ROW PROOF, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A11_proof. Top theorem AU_A11_proof :
   D17b.DUAU.Tr2.Seg.AU_A11.AU_A11_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA (RA-1 edition 2,
   at LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA and LibRepA.hpA), lifted by
   ArmBudA.arm_stmtAxB_of0 from dquery_A_r2 (arm_stmtA 11 at the free srep_* and hp), in             's AU_A13_proof shape.
   ARM 11 (OP_DEF_QUERY) of the r2 ASan+UBSan target_run; symbol plus offset only. One self-contained file:
   (1) my walk au11_s1 .. au11_x (footprint form; below);
   (2) my model part: the note line of op_def_query (    copies of my U_A11_proof's model lemmas);
   (3) the arm top: want_def_siteA_r2 ED.3 (hn = s1 + A_SCR4), the dsl_u32 call by the PLACED proof
       Sites.dsl_u32_specA_r2_proof (closed with ArmTopKitA.closeVS), the two locals pend / bits of target_run's fake frame
       (F + 208 / F + 224: unpoisoned, zeroed, passed to my AU site deflatePending_siteO_r2, poisoned again; the band carried by
       ArmBandA and a two-word cut of          's band split), my AU site deflateBound_siteO_r2 (its gzhead-NUL premise from
       librepAx's ZtInvU.ztinv), compressBound's leaf body walked, note_siteA_r2 with one stacked argument (rc at sp - 16),
       acct_post_r2.acct_post_clamp_r2A_stmt (the accounting tail at target_run+0x35e4).
   Section hypotheses of Arm11AI, all at the instance: Z11 (RULING R4: ZArmsGen.op_def_query, as my U_A11_proof's Z11),
   LR_FRAMEc, LR_VM, GS_FRAME, ACI_FILE, ACI_BUF (acct_post_r2's laws), LAWS (AsanLawsA_r2, for closeVS), the sites WSITE,
   DPEND, DBOUND, NSITE, ACCT, and BK11 / BKK11 (RULING    , as          's AU_A07_proof /            's AU_A15_proof), and
   (ED.2,                    /       ) FKSHW, LAST:          's Sp/A1_callA law word for word (Sp/A_fkshwI.fkshw_I at the
   instance). ED.2 changes only this: DPEND is deflatePending_siteO_r2 ED.3 (         ,           the locals band's shadow
   writable at the call, ac_fr F + 64 <= pp / pb), its new premise by         's Sp/A_fkbandA.fkband_actxA (        ) at the
   call memory, no wmono.
   Reused by Require: Pf/AU_A13_proof (stk_room_subA, Vtop_A, mf_of_mfA, the hn-word frame lemmas, f160_slotA, ...),
   Pf/AU_A02_proof (scrkA and its carries), Pf/AU_A21_libF;     copies of AU_A07_proof's band_step7 / scrk_presF7 /
   fk_client7. *)
(* ====== (1) the walk (my src/au/AU_A11_walk.v, its header follows) ====== *)
(* the MACHINE WALK of AU arm 11 [def_query] on the r2
   ASan+UBSan pin (api r2         ,             api-driver.asan-ubsan 82286177, lps         ).
   ROUTE: the 11-15 unreplayed text                                                                   (a11A_s1 .. a11A_skip,
   cboundA; 0 replay lines), re-cut for r2 in the shape of             's AU_A13 walk: dsl_step is INLINED in target_run, the
   loop file is ArmStmtA.arm_regsA (s1 = the slot base, s7 = F's shadow, s10 = V), &pend / &bits /         come from the slots
   s1+104 / s1+96 / s1+224 (ASpFrame trslotsA: ta_pend495 = F + 208, ta_bits496 = F + 224, ta_kfffff), hn is at s1+504, s5 is
   reloaded from slot s1+368 (F + 160), and the arm ends in the shared re-poison block +0x258c and the accounting tail
   (+0x35e4, sites/au/acct_tailK_r2). compressBound's body is the 11-15 zlib 1.4 leaf, instruction for instruction.
   r2 code (symbol + offset, my dis/target_run_au.dis, dis/compressBound_au.dis):
   au11_s1  entry +0xab8: hn = 0 (slot s1+504) ; a1 = &hn ; a0 = V ; jal want_def (ra +0xac8)
   au11_u1  +0xac8: s2 = s ; a0 = V ; jal dsl_u32 (ra +0xad4)
   au11_s3  +0xad4 (a0 = u): unpoison pend (sb 4 at F's shadow + 26) and zero it, the same for bits (+ 28) ; s == NULL -> +0x2588 |
            s3 = slen = u &         ; s9 = s6 ; s6 = &pend ; deflatePending(s, &pend, &bits) (ra +0xb14)
   au11_s4  +0xb14: s4 = rc ; s5 = (hn & 255) - 64 ; deflateBound(s, slen) (ra +0xb2c)
   au11_s5  +0xb2c: s2 = bound ; compressBound(slen) (ra +0xb38)
   cboundAU compressBound's body (a leaf)
   au11_s6  +0xb38: pend, bits ; s6 = s9 ; sp -= 16 ; rc on the stack ; s5 = slot s1+368 ;
            dsl_note(V, .str.53 "def_query wb=%d len=%lu bound=%lu cbound=%lu pend=%u bits=%d rc=%d\n", ..) (ra +0xb70)
   au11_s7  +0xb70: sp += 16 ; s4 = (rc != 0) ; j +0x258c
   au11_skip +0x2588 (s == NULL): s4 = 2 ; falls into +0x258c
   au11_x   +0x258c: poison pend, bits again (sb -8) ; j +0x34f0 ; s8 = 1 ; j +0x35e4 (the accounting tail)
   Format string by name: auipc at target_run+0xb4c, add -264 = AddrAU.d___str__53 (                   ; content above by
                 ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition AU11_ENTRY : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xab8)).
Definition AU11_RET_WD : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xac8)).    (** ra of [jal want_def] *)
Definition AU11_RET_U32 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xad4)).   (** ra of [jal dsl_u32] *)
Definition AU11_RET_PEND : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xb14)).  (** ra of [jal deflatePending] *)
Definition AU11_RET_BOUND : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xb2c)). (** ra of [jal deflateBound] *)
Definition AU11_RET_CB : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xb38)).    (** ra of [jal compressBound] *)
Definition AU11_RET_NOTE : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xb70)).  (** ra of [jal dsl_note] *)
Definition AU11_SKIP : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x2588)).     (** s == NULL: s4 = 2 *)
Definition AU11_X : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x258c)).        (** poison pend, bits ; then the tail *)
Definition AU_ACCT11 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x35e4)).     (** the accounting tail (rc clamp) *)
Definition AU_FMT_def_query : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__53.                (** "def_query wb=%d len=%lu ... rc=%d\n" *)

(** small facts (     restated under their 11-15 names; the 11-15 texts are image-bound) *)
Lemma le1_Z : forall z, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le1. cbn. f_equal. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
  Z.div_mod_to_equations. lia.
Qed.

Lemma lbu_le8_0A : forall hn,
  bv_unsigned (zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (wz hn))))))) = hn mod 256.
Proof.
  intros hn. rewrite le8_Z_to_bv. cbn [Z_to_le_bytes skipn firstn]. rewrite zext_extract_byte. unfold zxb.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 8) with 8. change (Z.of_N 64) with 64.
  rewrite (Z.mod_small (hn mod 2 ^ 8) (2 ^ 64)) by (pose proof (Z.mod_pos_bound hn (2 ^ 8) ltac:(lia)); lia).
  reflexivity.
Qed.

(** compressBound's sum as the stepper leaves it is the model's compressBound_m, for a 20-bit slen (11-15 A11_segA.cbound_eqA) *)
Lemma cbound_eqA : forall slen, 0 <= slen < 2 ^ 20 ->
  slen + Z.shiftr slen 12 + (Z.shiftr slen 14 + Z.shiftr slen 25) + 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m slen.
Proof.
  intros slen H. unfold Deflate.compressBound_m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64.
  rewrite !Z.shiftr_div_pow2 by lia.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  assert (B1 : 0 <= slen / 2 ^ 12 <= slen) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  assert (B2 : 0 <= slen / 2 ^ 14 <= slen) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  assert (B3 : 0 <= slen / 2 ^ 25 <= slen) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  rewrite Z.mod_small by lia. lia.
Qed.

(** the shadow byte k of the 8-aligned fake frame F lies apart from any client range (LayoutA.shadow_apart_or at F + 8 k) *)
Lemma sh_apartA : forall FB A n k, amem_rng FB 1568 -> FB mod 8 = 0 -> amem_rng A n -> 0 <= k < 196 ->
  Z.shiftr FB 3 + SHB + k + 1 <= A \/ A + n <= Z.shiftr FB 3 + SHB + k.
Proof.
  intros FB A n k HF H8 HA Hk.
  assert (E : shadow_of (FB + 8 * k) = Z.shiftr FB 3 + SHB + k).
  { unfold shadow_of. rewrite shr3_add by (unfold amem_rng, HIGHMEM_LO, SHB in HF; lia). lia. }
  rewrite <- E. apply (shadow_apart_or FB 1568 A n); [exact HF| exact HA| lia].
Qed.

Section Seg.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variables (FR : bvmap 5 word) (fc : bv 32).
  Variables (SP S1 vA FB : Z).
  Let SB : Z := Z.shiftr FB 3 + SHB.

  (** [au11_s1] entry +0xab8: sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_def *)
  Lemma au11_s1 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (j8 : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 504) 8 ->
    (forall m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S1 + 504, S1 + 512)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (S1 + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 0)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz AU11_RET_WD) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 504)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (wz AU11_ENTRY) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH MI CL RF K. unfold AU11_ENTRY, AU11_RET_WD in *.
    pose proof (munch_refl [(S1 + 504, S1 + 512)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_def *)
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [au11_u1] back from want_def (a0 = s): mv s2,a0 ; mv a0,s10 ; jal dsl_u32 *)
  Lemma au11_u1 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz AU11_RET_U32) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_u32) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU11_RET_WD)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU11_RET_WD, AU11_RET_U32 in *.
    rewrite (ret_pc_even (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xac8))) by (cbn; lia).
    (* mv s2,a0 ; mv a0,s10 ; jal dsl_u32 *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [au11_s3] back from dsl_u32 (a0 = u): li a2,4 ; sb a2,26(s7) ; ld a1,104(s1) ; sw zero,0(a1) ; sb a2,28(s7) ; ld s8,96(s1) ;
      sw zero,0(s8) ; bnez s2 -> +0xaf8 | j +0x2588 ; +0xaf8: ld a2,224(s1) ; and s3,a0,a2 ; mv a0,s2 ; mv s9,s6 ; mv s6,a1 ;
      mv a2,s8 ; jal deflatePending *)
  Lemma au11_s3 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv u : Z) (b26 b28 : byte)
      (j1 j2 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 1568 -> FB mod 8 = 0 -> amem_rng S1 536 -> (FB + 1568 <= S1 \/ S1 + 536 <= FB) ->
    0 <= pv < 2 ^ 64 -> 0 <= u < 2 ^ 32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (FB + 224)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (FB + 208))] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 224) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 1048575)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 26) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b26] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 28) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b28] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (FB + 208) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 4 j1] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (FB + 224) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 4 j2] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 96) 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 224) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SB + 26) 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (FB + 208) 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (FB + 224) 4 ->
    (forall m', pv = 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SB + 26, SB + 27); (FB + 208, FB + 212); (SB + 28, SB + 29); (FB + 224, FB + 228)] m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SB + 26) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SB + 28) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (FB + 208) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz 0)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (FB + 224) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz 0)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz u) (wz (FB + 208)) (wz 4) x13 x14 x15 x16 x17
                                 (wz pv) x19 x20 x21 x22 (wz SB) (wz (FB + 224)) x25 (wz vA) x27 x28 x29 x30 x31)
                            FR (wz AU11_SKIP) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    (forall m', pv <> 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SB + 26, SB + 27); (FB + 208, FB + 212); (SB + 28, SB + 29); (FB + 224, FB + 228)] m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SB + 26) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SB + 28) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (FB + 208) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz 0)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (FB + 224) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz 0)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz AU11_RET_PEND) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz (FB + 208))
                                 (wz (FB + 224)) x13 x14 x15 x16 x17
                                 (wz pv) (wz (u mod 2 ^ 20)) x20 x21 (wz (FB + 208)) (wz SB) (wz (FB + 224)) x22 (wz vA) x27 x28 x29 x30 x31)
                            FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflatePending) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz u) x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU11_RET_U32)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros AF F8 AS1 FS PVR UR MI CS96 CS224 C26 C28 CP CBt R96 R224 R26 RP RBt KS KC.
    unfold AU11_RET_U32, AU11_SKIP, AU11_RET_PEND in *.
    (* the shadow bytes 26 .. 28 of F lie apart from the slots and from F's two words *)
    pose proof (sh_apartA FB S1 536 26 AF F8 AS1 ltac:(lia)) as P26. pose proof (sh_apartA FB S1 536 28 AF F8 AS1 ltac:(lia)) as P28.
    pose proof (sh_apartA FB FB 1568 26 AF F8 AF ltac:(lia)) as Q26. pose proof (sh_apartA FB FB 1568 28 AF F8 AF ltac:(lia)) as Q28.
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    assert (AS1' := AS1). assert (AF' := AF). unfold amem_rng in AS1', AF'.
    rewrite (ret_pc_even (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xad4))) by (cbn; lia).
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 26, Z.shiftr FB 3 + SHB + 27); (FB + 208, FB + 212);
                            (Z.shiftr FB 3 + SHB + 28, Z.shiftr FB 3 + SHB + 29); (FB + 224, FB + 228)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a2,4 ; sb a2,26(s7) *)
    zstep. zstep. rewrite ?le1_Z. try mem_after_store.
    (* ld a1,104(s1) ; sw zero,0(a1) ; sb a2,28(s7) *)
    zstep. zstep. zstep. rewrite ?le1_Z. try mem_after_store.
    (* ld s8,96(s1) ; sw zero,0(s8) ; bnez s2 *)
    zstep. zstep. zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_f B2. try clear B2. zstep.
      eapply KS; [reflexivity| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption].
    - brF_t B2. try clear B2.
      (* ld a2,224(s1) ; and s3,a0,a2 ; mv a0,s2 ; mv s9,s6 ; mv s6,a1 ; mv a2,s8 ; jal deflatePending *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      replace (Z.land u 1048575) with (u mod 2 ^ 20) by (change 1048575 with (Z.ones 20); rewrite Z.land_ones by lia; reflexivity).
      eapply KC; [exact P1| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** [au11_s4] back from deflatePending (a0 = rc): mv s4,a0 ; lbu a0,504(s1) ; add s5,a0,-64 ; mv a0,s2 ; mv a1,s3 ; jal deflateBound *)
  Lemma au11_s4 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv hn slen : Z) (rcw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2 ^ 47 -> 0 <= hn < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (wz hn))] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 504) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz AU11_RET_BOUND) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz slen) x12 x13 x14 x15
                              x16 x17 (wz pv) (wz slen) rcw (wz (hn mod 256 - 64)) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateBound) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              (wz pv) (wz slen) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU11_RET_PEND)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH HR C504 RF K. unfold AU11_RET_PEND, AU11_RET_BOUND in *.
    rewrite (ret_pc_even (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xb14))) by (cbn; lia).
    (* mv s4,a0 ; lbu a0,504(s1) ; add s5,a0,-64 ; mv a0,s2 ; mv a1,s3 ; jal deflateBound *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (lbu_le8_0A hn). exact K.
  Qed.

  (** [au11_s5] back from deflateBound (a0 = bound): mv s2,a0 ; mv a0,s3 ; jal compressBound *)
  Lemma au11_s5 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (slen : Z) (bw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz AU11_RET_CB) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz slen) x11 x12 x13 x14 x15
                              x16 x17 bw (wz slen) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compressBound) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) bw x11 x12 x13 x14 x15 x16 x17
                              x18 (wz slen) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU11_RET_BOUND)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU11_RET_BOUND, AU11_RET_CB in *.
    rewrite (ret_pc_even (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xb2c))) by (cbn; lia).
    (* mv s2,a0 ; mv a0,s3 ; jal compressBound *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [cboundAU] compressBound's body (a leaf, no frame): a0 = slen + (slen >> 12) + (slen >> 14) + (slen >> 25) + 13 *)
  Lemma cboundAU : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (slen : Z) (ra : word)
      (x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= slen < 2 ^ 20 ->
    (forall y11 y12 y13 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra x2 x3 x4 x5 x6 x7 x8 x9 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m slen)) y11 y12 y13 x14 x15
                                 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra x2 x3 x4 x5 x6 x7 x8 x9 (wz slen) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compressBound) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros SR K.
    (* the lemma is over FR and fc only *)
    clear SB. clear SP vA S1 FB.
    (* zlib 1.4: srl a1,a0,12 ; srl a2,a0,14 ; srl a3,a0,25 ; add a1,a0,a1 ; add a2,a2,a3 ; add a1,a1,a2 ; add a1,a1,13 ;
       sltu a0,a1,a0 ; neg a0,a0 ; or a0,a0,a1 ; ret: for a 20-bit slen the sum does not wrap, so a0 is the sum *)
    do 10 zstep.
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS ?r _ _ _ _ _ _) =>
      lazymatch r with
      | context [Z_to_bv 64 (Z.lor ?x ?y)] => replace (Z.lor x y) with (Deflate.compressBound_m slen)
      | _ => idtac "AU11-PROBE cboundAU regs:"; idtac r; fail 1
      end end.
    2:{ rewrite <- (cbound_eqA slen SR).
        assert (SBD14 : slen <= slen + Z.shiftr slen 12 + (Z.shiftr slen 14 + Z.shiftr slen 25) + 13 < 18446744073709551616).
        { rewrite !Z.shiftr_div_pow2 by lia. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia. }
        change 18446744073709551615 with (Z.ones 64). rewrite ?Z.land_ones by lia.
        rewrite ?(Z.mod_small (slen + Z.shiftr slen 12 + (Z.shiftr slen 14 + Z.shiftr slen 25) + 13))
          by (cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]; lia).
        replace (slen + Z.shiftr slen 12 + (Z.shiftr slen 14 + Z.shiftr slen 25) + 13 <? slen) with false
          by (symmetry; apply Z.ltb_ge; lia).
        change (0 + - Z.b2z false) with 0. rewrite ?Z.mod_0_l by (cbn; lia). rewrite ?Z.lor_0_l, ?Z.lor_0_r.
        reflexivity. }
    zstep. eapply K.
  Qed.

  (** [au11_s6] back from compressBound (a0 = cbound): lw a6,0(s6) ; mv s6,s9 ; lw a7,0(s8) ; mv a5,a0 ; add sp,sp,-16 ;
      auipc a0 ; add a1,a0,-264 (.str.53) ; sd s4,0(sp) ; mv a0,s10 ; mv a2,s5 ; ld s5,368(s1) ; mv a3,s3 ; mv a4,s2 ; jal dsl_note *)
  Lemma au11_s6 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pend bits f160 : Z)
      (cbw bw slw rcw wbw s9w : word) (j16 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x23 x27 x28 x29 x30 x31 : word),
    amem_rng FB 1568 -> 0 <= S1 -> S1 + 536 <= 2 ^ 47 -> 16 <= SP -> SP <= S1 ->
    0 <= pend < 2 ^ 32 -> -2 ^ 31 <= bits < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (FB + 208) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz pend)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (FB + 224) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz bits)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SP - 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j16] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 368) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz f160)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (FB + 208) 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (FB + 224) 4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SP - 16) 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 368) 8 ->
    (forall m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SP - 16, SP - 8)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SP - 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 rcw] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz AU11_RET_NOTE) (wz (SP - 16)) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz AU_FMT_def_query)
                                 wbw slw bw cbw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz pend)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz bits))
                                 bw slw rcw (wz f160) s9w x23 (wz (FB + 224)) s9w (wz vA) x27 x28 x29 x30 x31)
                            FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_note) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) cbw x11 x12 x13 x14 x15 x16 x17
                              bw slw rcw wbw (wz (FB + 208)) x23 (wz (FB + 224)) s9w (wz vA) x27 x28 x29 x30 x31)
                         FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU11_RET_CB)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros AF S0 SH SP16 SPS PR BR MI CP CBt CS C368 RP RBt RS R368 K. unfold AU11_RET_CB, AU11_RET_NOTE, AU_FMT_def_query in *.
    assert (AF' := AF). unfold amem_rng, HIGHMEM_LO, SHB in AF'.
    rewrite (ret_pc_even (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xb38))) by (cbn; lia).
    pose proof (munch_refl [(SP - 16, SP - 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    replace (SP - 16) with (SP + -16) in CS, MU by lia.
    do 14 zstep.
    replace (SP + -16) with (SP - 16) in * by lia.
    eapply K; eassumption.
  Qed.

  (** [au11_s7] back from the note: add sp,sp,16 ; snez s4,s4 ; j +0x258c *)
  Lemma au11_s7 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (rcw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz (Z.b2z (0 <? bv_unsigned rcw))) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (wz AU11_X) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP - 16)) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 rcw x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU11_RET_NOTE)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU11_RET_NOTE, AU11_X in *.
    rewrite (ret_pc_even (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xb70))) by (cbn; lia).
    (* add sp,sp,16 ; snez s4,s4 ; j +0x258c *)
    zstep. zstep. zstep.
    replace (SP - 16 + 16) with SP by lia.
    exact K.
  Qed.

  (** [au11_skip] +0x2588 (s == NULL): li s4,2 ; falls into +0x258c *)
  Lemma au11_skip : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz 2) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (wz AU11_X) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (wz AU11_SKIP) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU11_SKIP, AU11_X in *.
    zstep. exact K.
  Qed.

  (** [au11_x] +0x258c: li a0,-8 ; sb a0,26(s7) ; sb a0,28(s7) ; j +0x34f0 ; li s8,1 ; j +0x35e4 (pend and bits poisoned again) *)
  Lemma au11_x : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (b26 b28 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 1568 -> FB mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 26) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b26] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 28) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b28] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SB + 26) 3 ->
    (forall m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SB + 26, SB + 27); (SB + 28, SB + 29)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SB + 26) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 (-8))] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SB + 28) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 (-8))] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) (wz 1) x25 (wz vA) x27 x28 x29 x30 x31)
                            FR (wz AU_ACCT11) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (wz AU11_X) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros AF F8 MI C26 C28 R26 K. unfold AU11_X, AU_ACCT11 in *.
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    assert (AF' := AF). unfold amem_rng, HIGHMEM_LO, SHB in AF'.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 26, Z.shiftr FB 3 + SHB + 27);
                            (Z.shiftr FB 3 + SHB + 28, Z.shiftr FB 3 + SHB + 29)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a0,-8 ; sb a0,26(s7) ; sb a0,28(s7) ; j ; li s8,1 ; j *)
    zstep. zstep. rewrite ?le1_Z. try mem_after_store.
    zstep. rewrite ?le1_Z. try mem_after_store. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.
End Seg.

(* ====== (2) the model part: arm 11's note line (    copies of my U_A11_proof's model lemmas, l.543-665) ====== *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad DslPrimD DslRunD DslZlibD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma udigits_aux_length11 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length11 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length11 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length11 : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length11 (- v)). pose proof (udecZ_length11 v). destruct (v <? 0); cbn [length]; lia. Qed.

(** dsl.c "def_query wb=%d len=%lu bound=%lu cbound=%lu pend=%u bits=%d rc=%d\n" (ZArmsGen.op_def_query's note) *)
Definition query_line11A (wb slen bound cb pend bits rc : Z) : list Z :=
  s"def_query wb=" ++ sdecZ wb ++ s" len=" ++ udecZ slen ++ s" bound=" ++ udecZ bound ++ s" cbound=" ++ udecZ cb
  ++ s" pend=" ++ udecZ pend ++ s" bits=" ++ sdecZ bits ++ s" rc=" ++ sdecZ rc ++ DslZlib.nl.

Lemma zline_def_query11A : forall wb slen bound cb pend bits rc,
  -2^31 <= wb < 2^31 -> 0 <= slen < 2^64 -> 0 <= bound < 2^64 -> 0 <= cb < 2^64 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
  -2^31 <= rc < 2^31 ->
  renders ZF_def_query_wb [PA_i wb; PA_lu slen; PA_lu bound; PA_lu cb; PA_u pend; PA_i bits; PA_i rc] (query_line11A wb slen bound cb pend bits rc).
Proof. intros. unfold query_line11A, DslZlib.nl. pp_zline. Qed.

Lemma query_line11A_len : forall wb slen bound cb pend bits rc, 1 <= zlength (query_line11A wb slen bound cb pend bits rc) <= 239.
Proof.
  intros. unfold query_line11A, zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length11 wb) as L1. pose proof (udecZ_length11 slen) as L2. pose proof (udecZ_length11 bound) as L3.
  pose proof (udecZ_length11 cb) as L4. pose proof (udecZ_length11 pend) as L5. pose proof (sdecZ_length11 bits) as L6.
  pose proof (sdecZ_length11 rc) as L7. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6, L7.
  generalize dependent (sdecZ wb). generalize dependent (udecZ slen). generalize dependent (udecZ bound).
  generalize dependent (udecZ cb). generalize dependent (udecZ pend). generalize dependent (sdecZ bits). generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.

Lemma query_line11A_bytes : forall wb slen bound cb pend bits rc, Forall (fun ch => 0 <= ch < 256) (query_line11A wb slen bound cb pend bits rc).
Proof.
  intros. unfold query_line11A, DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** %u reads the low 32 bits of the sign-extended u32 *)
Lemma sx32_u32_low11A : forall p, 0 <= p < 2^32 -> bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 p)) mod 2^32 = p.
Proof.
  intros p Hp. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. Z.div_mod_to_equations. nia.
Qed.

(** %d of the sign-extended i32: the low 32 bits are the value's *)
Lemma sx32_i32_low11A : forall b, -2^31 <= b < 2^31 -> bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 b)) mod 2^32 = b mod 2^32.
Proof.
  intros b Hb. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. change (2^31) with 2147483648 in *. Z.div_mod_to_equations. nia.
Qed.

(** deflatePending's two cells hold the model's values on every path *)
Lemma pend_cells11A : forall ds rcv p b, DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 p) = Z_to_bv 64 p
  /\ (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 b) = Z_to_bv 64 b.
Proof.
  intros ds rcv p b E. unfold DeflateApi2.deflatePending14_m in E.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- <- <-; split; reflexivity.
Qed.

Lemma wb_of_mod11A : forall n, 0 <= n -> WB_OF n = n mod 256 - 64.
Proof. intros n Hn. unfold WB_OF, WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma compressBound_small11A : forall n, 0 <= n < 2^20 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m n = n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13
  /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m n < 2^21.
Proof.
  intros n Hn. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m, ZIface.wrap64. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^12) with 4096. change (2^14) with 16384. change (2^25) with 33554432.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2^64) with 18446744073709551616.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma fp_calls_dq11A : forall a b c e f g h,
  fp_calls (length ZF_def_query_wb) ZF_def_query_wb [PA_i a; PA_lu b; PA_lu c; PA_lu e; PA_u f; PA_i g; PA_i h] = [].
Proof. intros. vm_compute. reflexivity. Qed.

(* ====== (3) the arm top, under its own import list (the walk and the model above keep theirs) ====== *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14 GzHeader Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Step SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_ksiteS A_hnslotA LibRepAP AKitDefs LibRepDefA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZArmsD DslRunD DslZlibDA DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A11.   (* the row statement, RA-1 ed.2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_def_siteA_r2 deflatePending_siteO_r2 deflateBound_siteO_r2
  note_siteA_r2 acct_post_r2 acct_tailK_r2 dsl_u32_specA_r2 dsl_u32_specA_r2_proof dsl_u8_specA_r2_proof AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA StackA ShadowWrA ASpFrame LayoutA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_hsiteA A_zallocA AFpZoneA ArmKit25A ArmKitM1A ArmKitM2A
  A_ksiteA A_tr_T1 ArmTopKitA ArmBandA ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_fkbandA.   (* ED.2:         's fake-frame shadow kit 0ae87209 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFpZone ABytes AImg AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A02_proof AU_A13_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Module A13 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A13_proof.
Module A02 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.
Module L21 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.
Module TK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.
Module KM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.
Module BA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.

(* ===================================================================== *)
(** ** image-free helpers                                                 *)
(* ===================================================================== *)
(** the entry: op-table word 11 *)
Lemma AU11_ENTRY_arm : AU11_ENTRY = A_ARM_ENTRY 11.
Proof. vm_compute. reflexivity. Qed.

(** a 4-byte cell at an 8-aligned P whose shadow byte is 4 is addressable (ShadowA.shz, r = 4) *)
Lemma shz4_of11 : forall (m : word -> option byte) P, 0 <= P -> P mod 8 = 0 ->
  Step.rw_cells psegs m (shadow_of P) [C1 (Z_to_bv 8 4)] -> shz psegs m P 4.
Proof.
  intros m P P0 P8 H. exists 4. split.
  - right. split; [lia|]. clear - P0 P8. Z.div_mod_to_equations. lia.
  - unfold shz_bytes, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro.
    assert (N1 : nshz P 4 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((P + 4 - 1) / 8 - P / 8 + 1) with 1 by (clear - P0 P8; Z.div_mod_to_equations; lia). reflexivity. }
    rewrite N1. cbn [Nat.pred repeat app].
    pose proof (SysStep.rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes app] in B. exact B.
Qed.

(** a word cell as its four bytes (         's rw_cells_C4_CB7,    ) *)
Lemma rw_cells_C4_CB11 : forall (m : word -> option byte) A w,
  Step.rw_cells psegs m A [C4 w] -> Step.rw_cells psegs m A [CB 4 (cbytes (C4 w))].
Proof.
  intros m A w [[_ BA] WR]. split; [split|].
  - split; [exact (cbytes_length (C4 w) I)| exact I].
  - exact BA.
  - exact WR.
Qed.

(** a C8 cell as its eight bytes (my U_A11_proof's rw_cells_C8_CB11,    ) *)
Lemma rw_cells_C8_CB11A : forall (m : word -> option byte) A w, Step.rw_cells psegs m A [C8 w] -> Step.rw_cells psegs m A [CB 8 (Mem.le8 w)].
Proof.
  intros m A w H. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_merge psegs m A [] [C8 w] [] H) as X. cbn [cells_size csize cells_bytes cbytes app Nat.add] in X.
  rewrite app_nil_r in X. exact X.
Qed.

(** the locals band [B + 32, B + 480) cut at pending495.i [B + 208, + 212) and bits496.i [B + 224, + 228), and joined back *)
Lemma band_split11 : forall (m : word -> option byte) B (j : list byte),
  Step.rw_cells psegs m (B + 32) [CB 448 j] ->
  exists j0 x1 j1 x2 j2,
    Step.rw_cells psegs m (B + 32) [CB 176 j0] /\ Step.rw_cells psegs m (B + 208) [CB 4 x1] /\ Step.rw_cells psegs m (B + 212) [CB 12 j1]
    /\ Step.rw_cells psegs m (B + 224) [CB 4 x2] /\ Step.rw_cells psegs m (B + 228) [CB 252 j2].
Proof.
  intros m B j H.
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m (B + 32) [] 448 j [] [176; 4; 12; 4; 252]%nat) in H; [| reflexivity].
  cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells] in H.
  apply A02.rw_cells_consA in H as [H0 H]. apply A02.rw_cells_consA in H as [H1 H].
  apply A02.rw_cells_consA in H as [H2 H]. apply A02.rw_cells_consA in H as [H3 H4].
  do 5 eexists.
  split; [exact H0|].
  split; [eapply A02.rw_cells_eqaddrA; [exact H1| cbn [cells_size csize]; lia]|].
  split; [eapply A02.rw_cells_eqaddrA; [exact H2| cbn [cells_size csize]; lia]|].
  split; [eapply A02.rw_cells_eqaddrA; [exact H3| cbn [cells_size csize]; lia]|].
  eapply A02.rw_cells_eqaddrA; [exact H4| cbn [cells_size csize]; lia].
Qed.

Lemma band_join11 : forall (m : word -> option byte) B j0 x1 j1 x2 j2,
  Step.rw_cells psegs m (B + 32) [CB 176 j0] -> Step.rw_cells psegs m (B + 208) [CB 4 x1] -> Step.rw_cells psegs m (B + 212) [CB 12 j1] ->
  Step.rw_cells psegs m (B + 224) [CB 4 x2] -> Step.rw_cells psegs m (B + 228) [CB 252 j2] ->
  exists j, Step.rw_cells psegs m (B + 32) [CB 448 j].
Proof.
  intros m B j0 x1 j1 x2 j2 H0 H1 H2 H3 H4.
  assert (J : Step.rw_cells psegs m (B + 32) [CB 176 j0; CB 4 x1; CB 12 j1; CB 4 x2; CB 252 j2]).
  { apply A02.rw_cells_joinA; [exact H0|].
    apply A02.rw_cells_joinA; [eapply A02.rw_cells_eqaddrA; [exact H1| cbn [cells_size csize]; lia]|].
    apply A02.rw_cells_joinA; [eapply A02.rw_cells_eqaddrA; [exact H2| cbn [cells_size csize]; lia]|].
    apply A02.rw_cells_joinA; [eapply A02.rw_cells_eqaddrA; [exact H3| cbn [cells_size csize]; lia]|].
    eapply A02.rw_cells_eqaddrA; [exact H4| cbn [cells_size csize]; lia]. }
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_forget psegs m _ _ J) as (junk & J').
  exists junk. exact J'.
Qed.

(** the locals band's shadow [SB + 4, SB + 60) cut at the two locals' bytes SB + 26 / SB + 28 (fkband_sh indices 22 / 24, both
    0xf8; index 23 is 0xf2) *)
Lemma shband_split11 : forall (m : word -> option byte) SB,
  Step.rw_cells psegs m (SB + 4) ASpFrame.fkband_cells ->
  Step.rw_cells psegs m (SB + 4) (firstn 22 ASpFrame.fkband_cells) /\ Step.rw_cells psegs m (SB + 26) [C1 (Z_to_bv 8 248)]
  /\ Step.rw_cells psegs m (SB + 27) [C1 (Z_to_bv 8 242)] /\ Step.rw_cells psegs m (SB + 28) [C1 (Z_to_bv 8 248)]
  /\ Step.rw_cells psegs m (SB + 29) (skipn 25 ASpFrame.fkband_cells).
Proof.
  intros m SB H.
  assert (E : ASpFrame.fkband_cells = firstn 22 ASpFrame.fkband_cells ++ [C1 (Z_to_bv 8 248)] ++ [C1 (Z_to_bv 8 242)]
                                      ++ [C1 (Z_to_bv 8 248)] ++ skipn 25 ASpFrame.fkband_cells) by reflexivity.
  assert (S0 : cells_size (firstn 22 ASpFrame.fkband_cells) = 22%nat) by reflexivity.
  rewrite E in H.
  apply (proj1 (ABytes.rw_cells_app psegs m _ _ _)) in H as [H0 H].
  apply (proj1 (ABytes.rw_cells_app psegs m _ _ _)) in H as [H1 H].
  apply (proj1 (ABytes.rw_cells_app psegs m _ _ _)) in H as [H2 H].
  apply (proj1 (ABytes.rw_cells_app psegs m _ _ _)) in H as [H3 H4].
  rewrite S0 in H1, H2, H3, H4. cbn [cells_size csize Nat.add] in H2, H3, H4.
  split; [exact H0|].
  split; [eapply A02.rw_cells_eqaddrA; [exact H1| lia]|].
  split; [eapply A02.rw_cells_eqaddrA; [exact H2| lia]|].
  split; [eapply A02.rw_cells_eqaddrA; [exact H3| lia]|].
  eapply A02.rw_cells_eqaddrA; [exact H4| lia].
Qed.

Lemma shband_join11 : forall (m : word -> option byte) SB,
  Step.rw_cells psegs m (SB + 4) (firstn 22 ASpFrame.fkband_cells) -> Step.rw_cells psegs m (SB + 26) [C1 (Z_to_bv 8 248)] ->
  Step.rw_cells psegs m (SB + 27) [C1 (Z_to_bv 8 242)] -> Step.rw_cells psegs m (SB + 28) [C1 (Z_to_bv 8 248)] ->
  Step.rw_cells psegs m (SB + 29) (skipn 25 ASpFrame.fkband_cells) ->
  Step.rw_cells psegs m (SB + 4) ASpFrame.fkband_cells.
Proof.
  intros m SB H0 H1 H2 H3 H4.
  assert (E : ASpFrame.fkband_cells = firstn 22 ASpFrame.fkband_cells ++ [C1 (Z_to_bv 8 248)] ++ [C1 (Z_to_bv 8 242)]
                                      ++ [C1 (Z_to_bv 8 248)] ++ skipn 25 ASpFrame.fkband_cells) by reflexivity.
  assert (S0 : cells_size (firstn 22 ASpFrame.fkband_cells) = 22%nat) by reflexivity.
  rewrite E.
  apply (proj2 (ABytes.rw_cells_app psegs m _ _ _)). split; [exact H0|]. rewrite S0.
  apply (proj2 (ABytes.rw_cells_app psegs m _ _ _)). split; [eapply A02.rw_cells_eqaddrA; [exact H1| lia]|].
  cbn [cells_size csize Nat.add].
  apply (proj2 (ABytes.rw_cells_app psegs m _ _ _)). split; [eapply A02.rw_cells_eqaddrA; [exact H2| lia]|].
  cbn [cells_size csize Nat.add].
  apply (proj2 (ABytes.rw_cells_app psegs m _ _ _)). split; [eapply A02.rw_cells_eqaddrA; [exact H3| lia]|].
  cbn [cells_size csize Nat.add].
  eapply A02.rw_cells_eqaddrA; [exact H4| lia].
Qed.

(** the poisoned byte li a0,-8 stores is 0xf8 (         's bv8_m8_f8,    ) *)
Lemma bv8_m8_f8_11 : Z_to_bv 8 (-8) = Z_to_bv 8 248.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

(** the slots s1 + 96 (&bits = F + 224, &pend = F + 208: run 1's words 12 and 13) and s1 + 224 (the slen mask: run 2's word 6) *)
Lemma slots11A {rc : runConstT} : forall F (m : word -> option byte), pslotsA F m ->
  Step.rw_cells psegs m (ac_s1 F + 96) [C8 (wz (ac_fr F + 224)); C8 (wz (ac_fr F + 208))]
  /\ Step.rw_cells psegs m (ac_s1 F + 224) [C8 (wz 1048575)].
Proof.
  intros F m (s & SC & R1 & R2 & R3 & R4).
  unfold slots_ctxA in SC. cbv zeta in SC.
  assert (EB : ASpFrame.ta_bits496 s = ac_fr F + 224) by tauto.
  assert (EP : ASpFrame.ta_pend495 s = ac_fr F + 208) by tauto.
  assert (EK : ASpFrame.ta_kfffff s = ASpFrame.A_KFFFFF) by tauto.
  clear SC.
  unfold ASpFrame.slotsA_run1, ASpFrame.slotsA_run2, ASpFrame.wcells, ASpFrame.A_SLOT_RUN1, ASpFrame.A_SLOT_RUN2 in R1, R2.
  cbn [map] in R1, R2.
  pose proof (proj1 (Startup_kit.rw_cells_app psegs m _ [_; _; _; _; _; _; _; _; _; _; _; _] _) R1) as [_ R1b].
  pose proof (proj1 (Startup_kit.rw_cells_app psegs m _ [_; _; _; _; _; _] _) R2) as [_ R2b].
  rewrite EB, EP in R1b. rewrite EK in R2b.
  cbn [cells_size csize Nat.add] in R1b, R2b.
  split.
  - replace (ac_s1 F + 0 + Z.of_nat 96) with (ac_s1 F + 96) in R1b by lia. exact R1b.
  - replace (ac_s1 F + 176 + Z.of_nat 48) with (ac_s1 F + 224) in R2b by lia. exact R2b.
Qed.

(** the scratch back from its runs (A02.scrkA) and the two band clauses *)
Lemma pscratchA_of11 {rc : runConstT} : forall F (m : word -> option byte), A02.scrkA F m ->
  (exists j, Step.rw_cells psegs m (ac_fr F + 32) [CB 448 j]) ->
  Step.rw_cells psegs m (shadow_of (ac_fr F) + 4) ASpFrame.fkband_cells -> pscratchA F m.
Proof.
  intros F m (R1 & R2 & R3 & R4 & Z1s & W1s & Z2s & W2s & Z3s & W3s & Z4s & W4s) BAND SHB0.
  refine (conj R1 (conj R2 (conj R3 (conj R4 (conj _ (conj SHB0 (conj Z1s (conj W1s (conj Z2s (conj W2s (conj Z3s (conj W3s
            (conj Z4s W4s))))))))))))).
  unfold ASpFrame.A_TR_LOCALS. exact BAND.
Qed.

(** the six fixed pieces of the two bands around the two words and their two shadow bytes *)
Definition bandK11 (F : actxA) (m : word -> option byte) (j0 j1 j2 : list byte) : Prop :=
  Step.rw_cells psegs m (ac_fr F + 32) [CB 176 j0] /\ Step.rw_cells psegs m (ac_fr F + 212) [CB 12 j1]
  /\ Step.rw_cells psegs m (ac_fr F + 228) [CB 252 j2]
  /\ Step.rw_cells psegs m (shadow_of (ac_fr F) + 4) (firstn 22 ASpFrame.fkband_cells)
  /\ Step.rw_cells psegs m (shadow_of (ac_fr F) + 27) [C1 (Z_to_bv 8 242)]
  /\ Step.rw_cells psegs m (shadow_of (ac_fr F) + 29) (skipn 25 ASpFrame.fkband_cells).

Lemma bandK_munch11 : forall F (m m' : word -> option byte) W j0 j1 j2,
  munch W m m' -> wmono psegs m m' ->
  disjoint_from W (ac_fr F + 32) 176 -> disjoint_from W (ac_fr F + 212) 12 -> disjoint_from W (ac_fr F + 228) 252 ->
  disjoint_from W (shadow_of (ac_fr F) + 4) 22 -> disjoint_from W (shadow_of (ac_fr F) + 27) 1 ->
  disjoint_from W (shadow_of (ac_fr F) + 29) 31 ->
  bandK11 F m j0 j1 j2 -> bandK11 F m' j0 j1 j2.
Proof.
  intros F m m' W j0 j1 j2 MU WM D0 D1 D2 D3 D4 D5 (P0 & P1 & P2 & S0 & S1 & S2).
  split; [eapply rw_cells_transport; [exact P0| exact MU| exact WM| exact D0]|].
  split; [eapply rw_cells_transport; [exact P1| exact MU| exact WM| exact D1]|].
  split; [eapply rw_cells_transport; [exact P2| exact MU| exact WM| exact D2]|].
  split; [eapply rw_cells_transport; [exact S0| exact MU| exact WM| exact D3]|].
  split; [eapply rw_cells_transport; [exact S1| exact MU| exact WM| exact D4]|].
  eapply rw_cells_transport; [exact S2| exact MU| exact WM| exact D5].
Qed.

Section BandF11.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  (** an address of target_run's fake frame outside a window is a client address (         's fk_client7,    ) *)
  Lemma fk_client11 : forall F (W : Z -> Prop) a cf,
    In (ABase.mkABlock (ABase.ABFake cf) (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (ac_fk F) ->
    1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf ->
    ac_fr F <= a < ac_fr F + 1128 -> ~ W a -> aclientA AI F W a.
  Proof.
    intros F W a cf INF FS Ha NW. right; right; left. eexists. split; [exact INF|].
    cbn [ABase.ab_addr ABase.ab_size]. split; [lia| exact NW].
  Qed.

  (** a byte of the shadow band is a client address when its granule's tail [A, A + n) lies outside the window *)
  Lemma sh_client11 : forall F (W : Z -> Prop) cf A n a,
    In (ABase.mkABlock (ABase.ABFake cf) (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (ac_fk F) ->
    1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf ->
    ac_fr F = 8 * (ac_fr F / 8) -> 0 <= ac_fr F ->
    (A - ac_fr F) mod 8 = 0 -> ac_fr F + 32 <= A -> A + n <= ac_fr F + 480 -> 0 < n ->
    (forall x, A <= x < A + n -> ~ W x) ->
    shadow_of A <= a < shadow_of A + Z.of_nat (nshz A n) -> aclientA AI F W a.
  Proof.
    intros F W cf A n a INF FS F8 F0 EA H1 H2 H3 NW Ha.
    apply (L21.aclient_shadow_fk AI F _ _ A n a INF); cbn [ABase.ab_addr ABase.ab_size];
      first [exact NW | exact Ha | lia | (clear - EA F8 F0; Z.div_mod_to_equations; lia)].
  Qed.

  (** the six pieces ride through a presFA whose window misses the band but the two words *)
  Lemma bandK_presF11 : forall F (W : Z -> Prop) (m m' : word -> option byte) cf j0 j1 j2,
    In (ABase.mkABlock (ABase.ABFake cf) (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (ac_fk F) ->
    1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf ->
    ac_fr F = 8 * (ac_fr F / 8) -> 0 <= ac_fr F /\ ac_fr F + 2048 <= ATOP ->
    (forall a, ac_fr F + 32 <= a < ac_fr F + 208 -> ~ W a) -> (forall a, ac_fr F + 212 <= a < ac_fr F + 224 -> ~ W a) ->
    (forall a, ac_fr F + 228 <= a < ac_fr F + 480 -> ~ W a) ->
    presFA AI F W m m' -> bandK11 F m j0 j1 j2 -> bandK11 F m' j0 j1 j2.
  Proof.
    intros F W m m' cf j0 j1 j2 INF FSZ F8 FRB NW0 NW1 NW2 P (P0 & P1 & P2 & S0 & S1 & S2).
    assert (SHD : forall x, shadow_of x = x / 8 + SHB) by (intros x; apply A_minvA.shadow_of_div).
    split; [| split; [| split; [| split; [| split]]]].
    - eapply (L21.rw_cells_presFA AI); [exact P| |exact P0].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply (fk_client11 F _ a cf INF FSZ); [lia| apply NW0; lia].
    - eapply (L21.rw_cells_presFA AI); [exact P| |exact P1].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply (fk_client11 F _ a cf INF FSZ); [lia| apply NW1; lia].
    - eapply (L21.rw_cells_presFA AI); [exact P| |exact P2].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply (fk_client11 F _ a cf INF FSZ); [lia| apply NW2; lia].
    - eapply (L21.rw_cells_presFA AI); [exact P| |exact S0].
      intros a Ha. change (Z.of_nat (cells_size (firstn 22 ASpFrame.fkband_cells))) with 22 in Ha.
      apply (sh_client11 F _ cf (ac_fr F + 32) 176 a INF FSZ F8 (proj1 FRB));
        [replace (ac_fr F + 32 - ac_fr F) with 32 by lia; reflexivity| lia| lia| lia| intros x Hx; apply NW0; lia|].
      rewrite A_minvA.nshz_val by lia. rewrite !SHD in *. clear - Ha F8 FRB. Z.div_mod_to_equations. lia.
    - eapply (L21.rw_cells_presFA AI); [exact P| |exact S1].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      apply (sh_client11 F _ cf (ac_fr F + 216) 8 a INF FSZ F8 (proj1 FRB));
        [replace (ac_fr F + 216 - ac_fr F) with 216 by lia; reflexivity| lia| lia| lia| intros x Hx; apply NW1; lia|].
      rewrite A_minvA.nshz_val by lia. rewrite !SHD in *. clear - Ha F8 FRB. Z.div_mod_to_equations. lia.
    - eapply (L21.rw_cells_presFA AI); [exact P| |exact S2].
      intros a Ha. change (Z.of_nat (cells_size (skipn 25 ASpFrame.fkband_cells))) with 31 in Ha.
      apply (sh_client11 F _ cf (ac_fr F + 232) 248 a INF FSZ F8 (proj1 FRB));
        [replace (ac_fr F + 232 - ac_fr F) with 232 by lia; reflexivity| lia| lia| lia| intros x Hx; apply NW2; lia|].
      rewrite A_minvA.nshz_val by lia. rewrite !SHD in *. clear - Ha F8 FRB. Z.div_mod_to_equations. lia.
  Qed.

  (** a C4 word of the band, and a shadow byte of it, through such a presFA *)
  Lemma word_presF11 : forall F (W : Z -> Prop) (m m' : word -> option byte) cf A (w : word),
    In (ABase.mkABlock (ABase.ABFake cf) (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (ac_fk F) ->
    1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf ->
    ac_fr F + 32 <= A -> A + 4 <= ac_fr F + 480 -> (forall a, A <= a < A + 4 -> ~ W a) ->
    presFA AI F W m m' -> Step.rw_cells psegs m A [C4 w] -> Step.rw_cells psegs m' A [C4 w].
  Proof.
    intros F W m m' cf A w INF FSZ H1 H2 NW P C.
    eapply (L21.rw_cells_presFA AI); [exact P| |exact C].
    intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply (fk_client11 F _ a cf INF FSZ); [lia| apply NW; lia].
  Qed.

  Lemma shbyte_presF11 : forall F (W : Z -> Prop) (m m' : word -> option byte) cf A (b : byte),
    In (ABase.mkABlock (ABase.ABFake cf) (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (ac_fk F) ->
    1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf ->
    ac_fr F = 8 * (ac_fr F / 8) -> 0 <= ac_fr F /\ ac_fr F + 2048 <= ATOP ->
    (A - ac_fr F) mod 8 = 0 -> ac_fr F + 32 <= A -> A + 8 <= ac_fr F + 480 -> (forall a, A + 4 <= a < A + 8 -> ~ W a) ->
    presFA AI F W m m' -> Step.rw_cells psegs m (shadow_of A) [C1 b] -> Step.rw_cells psegs m' (shadow_of A) [C1 b].
  Proof.
    intros F W m m' cf A b INF FSZ F8 FRB EA H1 H2 NW P C.
    assert (SHD : forall x, shadow_of x = x / 8 + SHB) by (intros x; apply A_minvA.shadow_of_div).
    eapply (L21.rw_cells_presFA AI); [exact P| |exact C].
    intros a Ha. cbn [cells_size csize Nat.add] in Ha.
    assert (EA' : a = shadow_of A) by lia.
    (* the granule's byte A + 4: in target_run's fake frame, outside the window, the same shadow byte *)
    right; right; right; right. exists (A + 4). split.
    - right. eexists. split; [exact INF|]. cbn [ABase.ab_addr ABase.ab_size]. lia.
    - split; [apply NW; lia|].
      rewrite EA'. rewrite !SHD. clear - EA F8 FRB. Z.div_mod_to_equations. lia.
  Qed.
End BandF11.

(** the note's format at .str.53 is a row of the AU string table, every conversion modelled (computed once) *)
Lemma fmt_static_dq11A :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.fmt_staticA AU_FMT_def_query ZF_def_query_wb = true.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** ARM 11, the fragment (srep_* / hp free, LIB := librepA over them, as             's Arm13A) *)
(* ===================================================================== *)
Section Arm11A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable srep_defA : mem -> (N -> option (aptrA * Z * Z)) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option (aptrA * Z * Z)) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list (aptrA * Z * Z) -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list (aptrA * Z * Z) -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA).
  (** the arm family's equation (RULING R4: op_def_query = dsl.c fa6ddf48 l.1141-1154, kept; as my U_A11_proof's Z11) *)
  Hypothesis Z11 : zstepD 11%N = ZArmsGen.op_def_query (amallocD RESV) afreeD psa_so set_so_psa.
  (** the laws the accounting tail takes (acct_post_r2) *)
  Hypothesis LR_FRAMEc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIB.
  Hypothesis LR_VM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIB.
  Hypothesis GS_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACI_FILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACI_BUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  (** the AU law record (ArmTopKitA.closeVS, for the two closes after dsl_u32 and the stacked note argument) *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the sites (AU, at LIB / hp) *)
  Hypothesis WSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt3 RESV LIB hp AI glob_shzA.
  Hypothesis DPEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.deflatePending_siteO_r2_stmt LIB hp AI glob_shzA.
  Hypothesis DBOUND : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateBound_siteO_r2.deflateBound_siteO_r2_stmt LIB hp AI glob_shzA.
  Hypothesis NSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB hp AI glob_shzA.
  Hypothesis ACCT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_clamp_r2A_stmt LIB hp AI glob_shzA.
  (** ED.2:          's FKSHW (Sp/A1_callA), word for word as         's Sp/A_fkbandA takes it: the fake region's shadow is
      writable (for deflatePending ED.3's locals-band premise, by A_fkbandA.fkband_actxA at the call memory) *)
  Hypothesis FKSHW : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ).

  (** an exit through the accounting tail target_run+0x35e4 (the rc clamp: s4 = rcz any u64, s6 = 11): the arm's post, by ACCT *)
  Lemma acct_exitA11 : forall F RNG RNG4 (d d4 : DS) m m4 s4 c4 rcz rcv
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) FR fc,
    0 <= rcz < 2^64 -> rcv = Z.min rcz 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA LIB hp AI glob_shzA F RNG4 11%N d d4 m m4 s4 c4 rcv fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG4
      (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG4
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 11) rcv d4) s4
                    (fun r s' RNG' ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                       /\ arm_postA LIB hp AI glob_shzA F 11%N d m (wz (ac_gp F)) (wz RATP_A) s0 r s' RNG' ms'') ms')
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcz) (wz (Z.of_N 11)) s9 t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP) fc None m4 (seg_rom psegs)).
  Proof.
    intros until fc. intros RCZ -> FPK PRE.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono;
      [exact (ACCT LR_FRAMEc LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG4 11%N d d4 m m4 s4 c4 rcz
                ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc RCZ PRE)|].
    intros ms' G. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_goalA in G.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run RNG4 _
             (fun d0 => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 11) (Z.min rcz 2) d0)));
      [intros s0'; reflexivity|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. split; [exact FPK| exact G].
  Qed.

  (** a dsl_u32 call of the inlined arm at sp = ac_sp F (the placed site's post: V's pc cell and the 48 bytes below sp):
      MemInvAc at the model's next D-state with V's pc advanced (ArmTopKitA.closeVS), presFA over V (           's u8_closeA
      for u32) *)
  Lemma u32_closeA11 : forall F RNG (d : DS) s (m m' : mem) c,
    MemInvAc LIB hp AI glob_shzA F RNG d s m c -> actx_okA F ->
    VAT psegs m' (V_A F) (set_pc c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_pc c (to_bytes (d_prog d)))) ->
    Mem.mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    munch [(V_A F + 16, V_A F + 24); (ac_sp F - 48, ac_sp F)] m m' -> wmono psegs m m' ->
    MemInvAc LIB hp AI glob_shzA F RNG (snd (KM.u32f d)) s m'
      (set_pc c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_pc c (to_bytes (d_prog d))))
    /\ presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c MC AOK V' MI' ST' MU WM.
    pose proof (actx_okA_site F AOK) as AS.
    destruct (proj1 (A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _ & _ & HP & _).
    pose proof (KM.u32_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL2 & WF2 & K2 & _ & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    assert (HW : Forall (TK.VSw F) [(V_A F + 16, V_A F + 24); (ac_sp F - 48, ac_sp F)]).
    { unfold TK.VSw. constructor; [right; cbn [fst snd]; unfold A_V_SIZE; lia|].
      constructor; [left; cbn [fst snd]; lia| constructor]. }
    split.
    - hnf in K2.
      repeat match type of K2 with _ /\ _ => let X := fresh "KE" in destruct K2 as [X K2] end.
      eapply (TK.closeVS LIB hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG d (snd (KM.u32f d)) s m m' _ c _ LA LBL errv
                MO AS MU WM HW MI' ST' V' REL2 WF2);
        first [reflexivity| assumption].
    - apply (A_minvA.presF_armA AI F RNG s LA LBL m m' _ [] HP AS MU WM (TK.VS_warm F _ HW)). intros iv [].
  Qed.

  (** a store of the inlined arm into the stack below sp (the stacked note argument): MemInvAc kept, presFA over V *)
  Lemma stk_closeA11 : forall F RNG (d : DS) s (m m' : mem) c A (w : word),
    MemInvAc LIB hp AI glob_shzA F RNG d s m c -> actx_okA F ->
    munch [(A, A + 8)] m m' -> wmono psegs m m' -> Mem.mem_inv psegs m' ->
    Step.rw_cells psegs m' A [C8 w] -> ac_lo F + 4096 <= A -> A + 8 <= ac_sp F ->
    MemInvAc LIB hp AI glob_shzA F RNG d s m' c /\ presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c A w MC AOK MU WM MI' RW H1 H2.
    pose proof (actx_okA_site F AOK) as AS.
    destruct (proj1 (A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & _).
    pose proof (A13.Vtop_A F AOK) as VT. pose proof (@ATOP_lo rc) as AL.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    assert (HW : Forall (TK.VSw F) [(A, A + 8)]).
    { unfold TK.VSw. constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      cbn [disjoint_from]. unfold VSIZE, A_V_SIZE in *. lia. }
    pose proof (stk_of_rw_cells psegs m' A [C8 w] RW) as SW8. cbn [cells_size csize Nat.add] in SW8.
    replace (A + Z.of_nat 8) with (A + 8) in SW8 by lia.
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegs m (ac_lo F) A (ac_sp F) ST ltac:(lia)) as [SA SB].
      destruct (stk_split psegs m A (A + 8) (ac_sp F) SB ltac:(lia)) as [_ SC].
      eapply (stk_merge psegs m' (ac_lo F) A (ac_sp F)); [| | lia].
      - eapply stk_transport_disjoint; [exact SA| exact MU| exact WM|]. cbn [disjoint_from]. lia.
      - eapply (stk_merge psegs m' A (A + 8) (ac_sp F)); [exact SW8| | lia].
        eapply stk_transport_disjoint; [exact SC| exact MU| exact WM|]. cbn [disjoint_from]. lia. }
    split.
    - eapply (TK.closeVS LIB hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG d d s m m' _ c c LA LBL errv
                MO AS MU WM HW MI' ST' V' REL WF);
        reflexivity.
    - apply (A_minvA.presF_armA AI F RNG s LA LBL m m' _ [] HP AS MU WM (TK.VS_warm F _ HW)). intros iv [].
  Qed.

  (** deflateBound's header premise: LIB's model invariant (librepAx's ztinv: ZtInvU.DEF_GZHEAD_NUL) at the slot's stream *)
  Lemma gznul_of11 : forall m (d : DS) ps LA LBL (slot : N) z ds hnv, LIB m d ps LA LBL -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
    ds_gzhead ds <> 0 ->
    (forall l, GzHeader.gzh_name (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)
    /\ (forall l, GzHeader.gzh_comment (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l).
  Proof.
    intros m d ps LA LBL slot z ds hnv [HA LX] SLT NTH NZ.
    pose proof LX as (_ & _ & _ & _ & _ & _ & HL & _ & _ & ZI & _).
    pose proof ZI as (_ & _ & GN & _).
    assert (IN : In (nthN slot (d_h d) h_empty) (d_h d)) by (rewrite nthN_nth; apply nth_In; lia).
    rewrite NTH in IN.
    destruct (GN _ z ds IN eq_refl) as [E|[_ HN]]; [exfalso; exact (NZ E)| exact HN].
  Qed.

  (** the model's header read: no machine step *)
  Lemma implMDA_hd_get11 : forall {B} RNG (id : Z) (k : GzHeader.gz_header -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B)
      (d : DS) s Q ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (k (hd_lookup (zt_heads (d_t d)) id) d) s Q ms ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (bindD (ZArmsGen.hd_get id) k d) s Q ms.
  Proof.
    intros B RNG id k d s Q ms H.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG _ (fun d0 => (hd_lookup (zt_heads (d_t d0)) id, d0)));
      [intros s0; reflexivity| exact H].
  Qed.

  (** a walk step that writes only into the locals band or its shadow band (ArmBandA.bandA): the relation, the slots, the
      scratch runs (A02.scrkA) and the arm's window carry across it (         's band_step7,    ) *)
  Lemma band_step11 : forall F RNG d s c (mA mB : mem) W,
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    MemInvAc LIB hp AI glob_shzA F RNG d s mA c -> pslotsA F mA -> A02.scrkA F mA ->
    munch W mA mB -> wmono psegs mA mB -> BA.bandA F W -> Mem.mem_inv psegs mB ->
    MemInvAc LIB hp AI glob_shzA F RNG d s mB c /\ pslotsA F mB /\ A02.scrkA F mB /\ presFA AI F (winArmA F) mA mB.
  Proof.
    intros F RNG d s c mA mB W AOK ES1 S1T MC PSL SK MU WM BW MIB.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOKs as (A32 & ALO & LOS & _).
    unfold ARM_STACK_A in LOS.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (proj1 (A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG d s mA c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    fold (A_minvA.LBa F LA LBL) in HP.
    destruct (BA.frA_facts F AOKs) as (cf & INF & FSZ & FBK & F8).
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in FBK.
    pose proof (A_minvA.fk_fsize_2048 cf FSZ) as F2048.
    assert (SHF : forall x, shadow_of x = x / 8 + SHB) by (intros x; apply A_minvA.shadow_of_div).
    assert (BND : forall iv, (ac_fr F + 32 <= fst iv /\ snd iv <= ac_fr F + 480)
                           \/ (shadow_of (ac_fr F) + 4 <= fst iv /\ snd iv <= shadow_of (ac_fr F) + 60) ->
                  snd iv <= ac_s1 F /\ (snd iv <= shadow_of (ac_s1 F) \/ shadow_of (ac_s1 F) + 68 <= fst iv)).
    { intros [lo hi] HIV. cbn [fst snd] in *. rewrite !SHF in *.
      unfold SHB in *.
      clear - HIV FBK F2048 AL AH ALO LOS ES1 S1T. Z.div_mod_to_equations. lia. }
    assert (DJ1 : disjoint_from W (ac_s1 F) 536).
    { eapply A02.disjoint_of_ForallA; [exact BW|]. intros iv HIV. left. exact (proj1 (BND iv HIV)). }
    assert (DJ2 : disjoint_from W (shadow_of (ac_s1 F)) 68).
    { eapply A02.disjoint_of_ForallA; [exact BW|]. intros iv HIV. exact (proj2 (BND iv HIV)). }
    split; [exact (BA.minvc_bandA LIB hp AI glob_shzA LR_FRAMEc GS_FRAME F RNG d s mA mB c W MC AOKs MU WM BW MIB)|].
    split; [exact (A02.pslotsA_munchA F mA mB W PSL MU WM DJ1)|].
    split.
    { eapply A02.scrkA_munchA;
        [exact SK| exact MU| exact WM| lia| rewrite ES1; clear - A32; Z.div_mod_to_equations; lia| exact DJ1| exact DJ2]. }
    eapply BA.presFA_band_closeA; [exact AOKs|].
    eapply BA.presFA_bandA; [exact HP| exact AOKs| exact MU| exact WM| exact BW].
  Qed.

  #[local] Ltac scr_lia11 :=
    unfold ASpFrame.A_SCR1, ASpFrame.A_SCR2, ASpFrame.A_SCR3, ASpFrame.A_SCR4 in *;
    first [lia| Z.div_mod_to_equations; lia].

  (** the scratch runs and their shadow ride through a step that keeps the client addresses outside a window missing the
      real frame [s1, s1 + 536) (         's scrk_presF7,    ) *)
  Lemma scrk_presF11 : forall F (W : Z -> Prop) m m', actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ W a) -> presFA AI F W m m' -> A02.scrkA F m -> A02.scrkA F m'.
  Proof.
    intros F W m m' AOK S1 TOP NWs P (P1 & P2 & P3 & P4 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc). unfold ARM_STACK_A in ALS.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
    split; [destruct P1 as (j & P1); exists j; eapply (L21.rw_cells_presFA AI);
            [exact P| |exact P1]; intros a Ha; change (Z.of_nat _) with 64 in Ha;
            apply (L21.aclient_stk AI); [scr_lia11| apply NWs; scr_lia11]|].
    split; [destruct P2 as (j & P2); exists j; eapply (L21.rw_cells_presFA AI);
            [exact P| |exact P2]; intros a Ha; change (Z.of_nat _) with 8 in Ha;
            apply (L21.aclient_stk AI); [scr_lia11| apply NWs; scr_lia11]|].
    split; [destruct P3 as (j & P3); exists j; eapply (L21.rw_cells_presFA AI);
            [exact P| |exact P3]; intros a Ha; change (Z.of_nat _) with 8 in Ha;
            apply (L21.aclient_stk AI); [scr_lia11| apply NWs; scr_lia11]|].
    split; [destruct P4 as (j & P4); exists j; eapply (L21.rw_cells_presFA AI);
            [exact P| |exact P4]; intros a Ha; change (Z.of_nat _) with 32 in Ha;
            apply (L21.aclient_stk AI); [scr_lia11| apply NWs; scr_lia11]|].
    split; [eapply (L21.bytes_at_presFA AI); [exact P| |exact Z1]; intros a Ha;
            rewrite repeat_length in Ha;
            apply (L21.aclient_shadow_stk AI F W (ac_s1 F + ASpFrame.A_SCR1) 64 a);
            [scr_lia11| scr_lia11| scr_lia11| scr_lia11| lia| intros x Hx; apply NWs; scr_lia11| exact Ha]|].
    split; [eapply (L21.wr_at_presFA AI); [exact P| |exact W1]; intros a Ha;
            apply (L21.aclient_shadow_stk AI F W (ac_s1 F + ASpFrame.A_SCR1) 64 a);
            [scr_lia11| scr_lia11| scr_lia11| scr_lia11| lia| intros x Hx; apply NWs; scr_lia11| exact Ha]|].
    split; [eapply (L21.bytes_at_presFA AI); [exact P| |exact Z2]; intros a Ha;
            rewrite repeat_length in Ha;
            apply (L21.aclient_shadow_stk AI F W (ac_s1 F + ASpFrame.A_SCR2) 8 a);
            [scr_lia11| scr_lia11| scr_lia11| scr_lia11| lia| intros x Hx; apply NWs; scr_lia11| exact Ha]|].
    split; [eapply (L21.wr_at_presFA AI); [exact P| |exact W2]; intros a Ha;
            apply (L21.aclient_shadow_stk AI F W (ac_s1 F + ASpFrame.A_SCR2) 8 a);
            [scr_lia11| scr_lia11| scr_lia11| scr_lia11| lia| intros x Hx; apply NWs; scr_lia11| exact Ha]|].
    split; [eapply (L21.bytes_at_presFA AI); [exact P| |exact Z3]; intros a Ha;
            rewrite repeat_length in Ha;
            apply (L21.aclient_shadow_stk AI F W (ac_s1 F + ASpFrame.A_SCR3) 8 a);
            [scr_lia11| scr_lia11| scr_lia11| scr_lia11| lia| intros x Hx; apply NWs; scr_lia11| exact Ha]|].
    split; [eapply (L21.wr_at_presFA AI); [exact P| |exact W3]; intros a Ha;
            apply (L21.aclient_shadow_stk AI F W (ac_s1 F + ASpFrame.A_SCR3) 8 a);
            [scr_lia11| scr_lia11| scr_lia11| scr_lia11| lia| intros x Hx; apply NWs; scr_lia11| exact Ha]|].
    split; [eapply (L21.bytes_at_presFA AI); [exact P| |exact Z4]; intros a Ha;
            rewrite repeat_length in Ha;
            apply (L21.aclient_shadow_stk AI F W (ac_s1 F + ASpFrame.A_SCR4) 32 a);
            [scr_lia11| scr_lia11| scr_lia11| scr_lia11| lia| intros x Hx; apply NWs; scr_lia11| exact Ha]|].
    eapply (L21.wr_at_presFA AI); [exact P| |exact W4]; intros a Ha;
      apply (L21.aclient_shadow_stk AI F W (ac_s1 F + ASpFrame.A_SCR4) 32 a);
      [scr_lia11| scr_lia11| scr_lia11| scr_lia11| lia| intros x Hx; apply NWs; scr_lia11| exact Ha].
  Qed.

  Theorem dquery_A_r2 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 11%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK ES1 S1T FP [c MC] PSL PSC DI ROOM ARS NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & SMF3x & U2 & U1 & VR & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    unfold ARM_STACK_A in LOS.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FFK & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct ROOM as (ROOM0 & PRG).
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC)
      as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    pose proof (A13.Vtop_A F AOK) as VT.
    assert (S1T47 : ac_s1 F + 536 <= 2^47) by lia.
    destruct (A13.nshz_scr4A (ac_s1 F) ltac:(rewrite ES1; exact A32) ltac:(lia)) as (N32 & N8).
    (* the scratch run SCR4 at m: its first word, the hn word, as a cell of its own *)
    pose proof PSC as (_ & _ & _ & (j4 & P4) & _ & _ & _ & _ & _ & _ & _ & _ & Z4 & W4).
    assert (P4s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4)
                    ([CB 8 (firstn 8 j4)] ++ [CB 24 (skipn 8 j4)])).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells_cb_split psegs m _ [CB 32 j4] _ 0 8); [exact P4| reflexivity| reflexivity]. }
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [CB 8 (firstn 8 j4)] [CB 24 (skipn 8 j4)]) P4s)
      as [C504 _].
    (* ---- target_run's fake frame F and the separations of its two bands ---- *)
    destruct (BA.frA_facts F AOKs) as (cf & INF & FSZ & FBK & F8).
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in FBK.
    pose proof (A_minvA.fk_fsize_2048 cf FSZ) as F2048.
    assert (SHF : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply A_minvA.shadow_of_div.
    unfold SHB in SHF.
    assert (FRB : 0 <= ac_fr F /\ ac_fr F + 2048 <= ATOP) by (clear - FBK AL F2048; lia).
    assert (SBR : 0 <= shadow_of (ac_fr F) /\ shadow_of (ac_fr F) + 256 <= 2^47)
      by (rewrite SHF; clear - FRB AH; Z.div_mod_to_equations; lia).
    assert (SEPB : shadow_of (ac_fr F) + 60 <= ac_fr F + 32 \/ ac_fr F + 480 <= shadow_of (ac_fr F) + 4)
      by (rewrite SHF; clear - FBK FRB FSZ AL F2048; Z.div_mod_to_equations; lia).
    assert (SEPS : shadow_of (ac_fr F) + 60 <= ac_s1 F) by (rewrite SHF; clear - FRB ALO LOS AL ES1; Z.div_mod_to_equations; lia).
    assert (AMF : LayoutA.amem_rng (ac_fr F) 1568).
    { unfold LayoutA.amem_rng, LayoutA.HIGHMEM_LO, SHB. clear - FBK AL AH F2048. lia. }
    assert (AMS : LayoutA.amem_rng (ac_s1 F) 536).
    { unfold LayoutA.amem_rng, LayoutA.HIGHMEM_LO, SHB. clear - ALO LOS AL ES1 S1T47. lia. }
    assert (FR8 : ac_fr F mod 8 = 0) by (clear - FR32; Z.div_mod_to_equations; lia).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 11%N d)
      with (zstepD 11%N d).
    rewrite Z11. unfold ZArmsGen.op_def_query.
    change (ZArmsGen.want_def (amallocD RESV) afreeD psa_so set_so_psa)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_defA RESV).
    unfold arm_regsA. rewrite <- AU11_ENTRY_arm.
    (* ==== target_run+0xab8: hn := 0 ; want_def(V, &hn) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (au11_s1 FR fc (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m (firstn 8 j4));
      [ lia | lia | exact MI | exact C504
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in *; lia]
      | ].
    intros m1 MU1 WM1 MI1 C504'.
    replace (ac_s1 F + 512) with (ac_s1 F + 504 + 8) in MU1 by lia.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ---- the invariant and the frame across the store (         's A_hnslotA) ---- *)
    assert (MO1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo LIB hp AI glob_shzA F RNG d s m1 c LA LBL errv).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvo_hnA;
        first [exact LR_FRAMEc | exact GS_FRAME | exact AOKs | exact MO | exact MU1 | exact WM1 | exact MI1 | lia]. }
    assert (PR01 : presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.hnWinA F (ac_s1 F + 504)) m m1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.presFA_hnA;
        first [exact AOKs | exact HP | exact MU1 | exact WM1 | lia]. }
    pose proof MO1 as (V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & SPC1 & MI1'
                       & STK1 & AUX1 & RT1 & SZS1 & SW1 & SZV1 & GS1 & VH1 & PEN1).
    destruct (A13.stk_room_subA m1 (ac_sp F) ARM_STACK_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.WD_STACK_A
                ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.WD_STACK_A, KILL_STACK_A in *; lia)
                ltac:(clear - LOS ALO AL; unfold ARM_STACK_A; lia) ltac:(clear - S1T47 ES1; lia) SZS1 SW1) as (SZWD & SWWD).
    (* the hn word's shadow at m1: SCR4's first shadow byte, which the store kept *)
    assert (SH1 : m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + 504)))
                  = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + 504)))).
    { apply MU1. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned
        by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold SHB; clear - S1T47 ALO LOS AL ES1; Z.div_mod_to_equations; lia).
      cbn [outside]. split; [| exact I].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold SHB; clear - S1T47 ALO LOS AL ES1; Z.div_mod_to_equations; lia. }
    assert (SHZ1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m1 (ac_s1 F + 504) 8).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in Z4. rewrite N32 in Z4. rewrite N8.
      change (repeat (Z_to_bv 8 0) 4) with ([Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 3) in Z4.
      pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app _ _ _ _ _) Z4)) as Z40.
      eapply A13.bytes_at_keepA; [| exact Z40]. intros i Hi. cbn [length repeat] in Hi. assert (I0 : i = 0%nat) by lia. subst i.
      change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact SH1. }
    (* ==== want_def(V, &hn) (ED.3) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (WSITE F RNG d s m1 c LA LBL errv (ac_s1 F + 504));
        first [ exact AOKs | exact FP | exact MO1 | exact DI | exact SMF0 | exact SMF3x | exact PRG | exact ROOM0 | exact ARS
              | exact ES1 | exact SZWD | exact SWWD | exact FRM
              | (apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity])
              | exact (A13.d2w_free_inA _ ATR)
              | (right; split; [reflexivity| split; [eexists; exact C504'| split; [exact SHZ1| split; lia]]])
              | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
    cbv beta. intros [w d2] st2 RNG2 ms2 (FPLE2 & PO2).
    cbv beta iota in PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2
                     & PR2 & DI2 & MF2 & WVW & HNC & HNSH & WRES).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    (* ---- the frame from m to m2 (V and the hn word written) ---- *)
    assert (PR02 : presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.hnWinA F (ac_s1 F + 504)) m m2)
      by (eapply L21.presFA_trans; [exact PR01| exact PR2]).
    assert (NW480 : forall a, ac_s1 F <= a < ac_s1 F + 480 ->
                      ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.hnWinA F (ac_s1 F + 504) a)
      by (intros a Ha [HV|[_ HH]]; [unfold winVA in HV; lia| lia]).
    assert (NW504 : forall a, ac_s1 F <= a < ac_s1 F + 504 ->
                      ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.hnWinA F (ac_s1 F + 504) a)
      by (intros a Ha [HV|[_ HH]]; [unfold winVA in HV; lia| lia]).
    assert (NW536 : forall a, ac_s1 F + 512 <= a < ac_s1 F + 536 ->
                      ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.hnWinA F (ac_s1 F + 504) a)
      by (intros a Ha [HV|[_ HH]]; [unfold winVA in HV; lia| lia]).
    assert (NWf : forall a, ac_fr F + 32 <= a < ac_fr F + 480 ->
                    ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.hnWinA F (ac_s1 F + 504) a).
    { intros a Ha [HV|[_ HH]]; [unfold winVA, V_A, A_V_OFF in HV; lia| lia]. }
    assert (PRA2 : presFA AI F (winArmA F) m m2).
    { eapply L21.presFA_widen; [| exact PR02].
      intros x [X|[_ X]]; [left; exact X| right; right; right; right; left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia]. }
    assert (HN0 : ac_s1 F + 504 <> 0) by lia.
    destruct (HNC HN0) as (hw2 & HC2 & HW2).
    destruct (HNSH HN0) as (SH12 & SW12).
    assert (PSL2 : pslotsA F m2)
      by exact (A13.pslotsA_presFA_hn AI F _ m m2 ES1 S1T47 NW480 PR02 PSL).
    assert (PSC2 : pscratchA F m2).
    { eapply (A13.pscratchA_presFA_hn AI F _ m m2 AOK ES1 S1T47 NW504 NW536 NWf PR02 PSC); [exists hw2; exact HC2| |].
      - change (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) with (ac_s1 F + 504). rewrite SH12. exact SH1.
      - change (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) with (ac_s1 F + 504). intros X. apply SW12. apply WM1. exact X. }
    assert (FP2 : fpA F RNG2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG2 RNG _ _ m AOKs HP FPLE2 FP).
    pose proof FP2 as (FSTK2 & FSTKS2 & FIMG2 & FIMGS2 & FFK2 & FV2 & FVS2 & FFR2 & FFRS2).
    (* ==== target_run+0xac8: s2 := s ; dsl_u32(V) (the placed site dsl_u32_specA_r2_proof) ==== *)
    cbv beta. cbn [fst snd].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_prog _ _ _ MF2) as EPG2.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG2 d2 st2 m2 c2) MC2)
      as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & SPC2 & MI2
                       & STK2 & AUX2 & RT2 & SZS2 & SW2 & SZV2 & GS2 & VH2 & PEN2).
    fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA2 LBL2) in HP2.
    assert (PLP2 : 0 < zlength (d_prog d2)) by (rewrite EPG2; exact PRG).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG2 d2 st2 m2 c2 AOKs MC2 PLP2)
      as (WFC2 & PRE2 & PB2 & SHB02 & SZV02 & SZP02 & RV02 & RP02 & VIM02 & PL02).
    pose proof REL2 as (E21 & E22 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA2 LBL2 m2 (ac_buf F) HP2
                  (in_or_app _ _ _ (or_introl INB))) as (BK2 & BS2 & BT2).
    destruct (ac_buf F) as [[pbf Abf] nbf] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK2, BS2, BT2, IB12, IB32. cbn [fst snd] in BK2, BS2, BT2, IB12, IB32.
    assert (INBL : In (ABase.mkABlock (ABase.ABHeap pbf) Abf nbf) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA2 LBL2)).
    { change (ABase.mkABlock (ABase.ABHeap pbf) Abf nbf) with (to_ablock (pbf, Abf, nbf)).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pbf Abf nbf (mv_prog c2) (mv_prog_len c2) HP2 INBL)
      as RPG2.
    rewrite E21, E22 in RPG2. unfold zlength in *.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 KM.u32f);
      [intros st0; apply KM.dsl_u32_eval|].
    pose proof (KM.u32_simA hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (UV3 & _ & _ & K3 & PS3 & UR3).
    pose proof (vw_cur _ WF2) as (CU1 & PCFE2 & CU3).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_dinv d2 _ PS3 PCFE2 DI2) as DI3.
    pose proof (KM.u32f_range d2 (vw_prog _ WF2) ltac:(lia)) as (_ & _ & ES3).
    assert (EH3 : d_h (snd (KM.u32f d2)) = d_h d2) by (rewrite ES3; reflexivity).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans _ _ _ _ _ (A13.mf_of_mfA _ _ _ MF2)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_mf d2 _ PS3 PCFE2) ltac:(lia) ltac:(lia)) as MF3.
    assert (AF3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d (snd (KM.u32f d2))).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame; [exact MF3|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia. }
    assert (SEPL : shadow_of (ac_fr F) + 4096 <= ac_lo F) by (rewrite SHF; clear - FRB ALO LOS AL; Z.div_mod_to_equations; lia).
    assert (SHS1 : shadow_of (ac_s1 F) + 4096 <= ac_lo F).
    { rewrite A_minvA.shadow_of_div. unfold SHB. clear - S1T47 ALO LOS AL ES1. Z.div_mod_to_equations. lia. }
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (au11_u1 FR2 fc2 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG2 m2 pv).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u32_specA_r2_proof.dsl_u32_specA_r2_proof
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof)
                RNG2 (ac_sp F) (V_A F) c2 (to_bytes (d_prog d2)) (ac_lo F) m2 FR2 fc2);
        [ exact V2 | exact PB2 | exact MI2 | exact PRE2 | exact STK2 | clear - LOS; lia | clear - ALO; lia
        | right; first [clear - VT ALO LOS; unfold VSIZE, A_V_SIZE in *; lia| unfold VSIZE, A_V_SIZE in *; lia]
        | rewrite E21, E22; first [clear - IB32 BT2 ALO; unfold zlength in *; lia| unfold zlength in *; lia]
        | exact PL02 | exact SHB02 | exact SZV02 | exact SZP02
        | exact RV02 | exact RP02 | exact VIM02
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| clear - LOS; lia| clear - STOP; lia]
        | exact FIMG2 | exact FV2 | exact FVS2
        | rewrite E21, E22; apply RPG2; first [clear - IB12 IB22 IB32; unfold zlength in *; lia| lia]
        | rewrite E21, E22; apply RPG2; first [clear - IB12 IB22 IB32; unfold zlength in *; lia| lia] ]. }
    intros ms3 (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & ST3 & SHB3 & SZV3 & SZP3).
    destruct (u32_closeA11 F RNG2 d2 st2 m2 m3 c2 MC2 AOK V3 MI3 ST3 MU3 WM3) as (MC3 & PR23).
    rewrite <- UV3.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    set (u := fst (KM.u32f d2)) in *. set (d3 := snd (KM.u32f d2)) in *.
    set (c3 := set_pc c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_pc c2 (to_bytes (d_prog d2)))) in *.
    cbv beta zeta.
    replace (Z.land u 1048575) with (u mod 2^20) by (change 1048575 with (Z.ones 20); rewrite Z.land_ones by lia; reflexivity).
    (* ---- the frame at m3: the slots, the scratch (its runs and the two bands, cut at the two locals) ---- *)
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a) by (intros a Ha HV; unfold winVA in HV; lia).
    assert (NWfk : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a)
      by (intros a Ha HV; unfold winVA, V_A, A_V_OFF in HV; lia).
    assert (PRA3 : presFA AI F (winArmA F) m m3)
      by (eapply L21.presFA_trans; [exact PRA2| eapply L21.presFA_widen; [exact (L21.winVA_arm F)| exact PR23]]).
    pose proof (L21.pslotsA_presFA AI F (winVA F) m2 m3 ES1 S1T47 NWs PR23 PSL2) as PSL3.
    pose proof (L21.pscratchA_presFA AI F (winVA F) m2 m3 AOK ES1 S1T47 NWs NWfk PR23 PSC2) as PSC3.
    pose proof (A02.scrkA_of_pscratchA F m3 PSC3) as SK3.
    destruct (slots11A F m3 PSL3) as (S96 & S224).
    pose proof PSC3 as (_ & _ & _ & _ & (jb & BAND3) & SHBD3 & _).
    unfold ASpFrame.A_TR_LOCALS in BAND3.
    destruct (band_split11 m3 (ac_fr F) jb BAND3) as (j0 & x1 & j1 & x2 & j2 & BP0 & BW1 & BP1 & BW2 & BP2).
    destruct (shband_split11 m3 (shadow_of (ac_fr F)) SHBD3) as (SS0 & SB26 & SS1 & SB28 & SS2).
    assert (BK3 : bandK11 F m3 j0 j1 j2) by (split; [exact BP0| split; [exact BP1| split; [exact BP2| split; [exact SS0| split; [exact SS1| exact SS2]]]]]).
    (* ==== target_run+0xad4: unpoison pend / bits (shadow := 4), zero them ; s == NULL -> +0x2588 | deflatePending ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (au11_s3 FR2 fc2 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG2 m3 pv u (Z_to_bv 8 248) (Z_to_bv 8 248) x1 x2);
      [ exact AMF | exact FR8 | exact AMS | left; clear - FRB ALO LOS AL ES1; lia | exact PVR | exact UR3 | exact MI3 | exact S96 | exact S224
      | exact SB26 | exact SB28 | exact BW1 | exact BW2
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| clear - LOS ES1; lia| clear - S1T ES1; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| clear - LOS ES1; lia| clear - S1T ES1; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS2| clear - FR8; unfold shadow_of; lia| clear - FR8; unfold shadow_of; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR2| clear - FR8; lia| clear - FR8; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR2| clear - FR8; lia| clear - FR8; lia]
      | | ].
    - (* ===== want_def gave NULL: pend / bits unpoisoned and zeroed, s4 := 2, both poisoned again; the tail with rc 2 ===== *)
      intros m4 PV0 MU4 WM4 MI4 C26 C28 CP4 CB4.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; lia|].
      change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in *.
      assert (BW4 : BA.bandA F [(shadow_of (ac_fr F) + 26, shadow_of (ac_fr F) + 27); (ac_fr F + 208, ac_fr F + 212);
                                (shadow_of (ac_fr F) + 28, shadow_of (ac_fr F) + 29); (ac_fr F + 224, ac_fr F + 228)]).
      { unfold BA.bandA. constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; lia|].
        constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; lia| constructor]. }
      destruct (band_step11 F RNG2 d3 st2 c3 m3 m4 _ AOK ES1 S1T47 MC3 PSL3 SK3 MU4 WM4 BW4 MI4) as (MC4 & PSL4 & SK4 & PRA34).
      assert (BK4 : bandK11 F m4 j0 j1 j2)
        by (eapply bandK_munch11; [exact MU4| exact WM4| | | | | | | exact BK3]; cbn [disjoint_from]; clear - SEPB; lia).
      (* ==== +0x2588: s4 := 2 ; +0x258c: pend / bits poisoned again ; j +0x35e4 ==== *)
      eapply (au11_skip FR2 fc2 (ac_sp F) (ac_s1 F) (V_A F) _ RNG2 m4).
      eapply (au11_x FR2 fc2 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG2 m4 (Z_to_bv 8 4) (Z_to_bv 8 4));
        [ exact AMF | exact FR8 | exact MI4 | exact C26 | exact C28
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS2| unfold shadow_of in *; lia| unfold shadow_of in *; lia]
        | ].
      intros m5 MU5 WM5 MI5 C26' C28'.
      change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in *.
      assert (BW5 : BA.bandA F [(shadow_of (ac_fr F) + 26, shadow_of (ac_fr F) + 27); (shadow_of (ac_fr F) + 28, shadow_of (ac_fr F) + 29)]).
      { unfold BA.bandA. constructor; [right; cbn [fst snd]; lia|]. constructor; [right; cbn [fst snd]; lia| constructor]. }
      destruct (band_step11 F RNG2 d3 st2 c3 m4 m5 _ AOK ES1 S1T47 MC4 PSL4 SK4 MU5 WM5 BW5 MI5) as (MC5 & PSL5 & SK5 & PRA45).
      assert (BK5 : bandK11 F m5 j0 j1 j2)
        by (eapply bandK_munch11; [exact MU5| exact WM5| | | | | | | exact BK4]; cbn [disjoint_from]; clear - SEPB; lia).
      assert (CP5 : Step.rw_cells psegs m5 (ac_fr F + 208) [C4 (wz 0)])
        by (eapply rw_cells_transport; [exact CP4| exact MU5| exact WM5|]; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPB; lia).
      assert (CB5 : Step.rw_cells psegs m5 (ac_fr F + 224) [C4 (wz 0)])
        by (eapply rw_cells_transport; [exact CB4| exact MU5| exact WM5|]; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPB; lia).
      assert (PSC5 : pscratchA F m5).
      { destruct BK5 as (P0 & P1 & P2 & S0 & S1 & S2).
        apply pscratchA_of11; [exact SK5| |].
        - eapply band_join11; [exact P0| apply rw_cells_C4_CB11; exact CP5| exact P1| apply rw_cells_C4_CB11; exact CB5| exact P2].
        - rewrite bv8_m8_f8_11 in C26', C28'. exact (shband_join11 m5 (shadow_of (ac_fr F)) S0 C26' S1 C28' S2). }
      assert (PRA5 : presFA AI F (winArmA F) m m5)
        by (eapply L21.presFA_trans; [exact PRA3| eapply L21.presFA_trans; [exact PRA34| exact PRA45]]).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      change DSL_SKIP with 2.
      change (wz AU_ACCT11) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP).
      eapply (acct_exitA11 F RNG RNG2 d d3 m m5 st2 c3 2 2); [lia| reflexivity| exact FPLE2|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
      refine (conj AOK (conj ES1 (conj S1T (conj FP2 (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC5 (conj PSL5 (conj PSC5
                (conj PRA5 (conj DI3 (conj AF3 FRM2))))))))))))))); lia.
    - (* ===== the stream at pv: deflatePending, deflateBound, compressBound, the note, the tail ===== *)
      intros m4 PNZ MU4 WM4 MI4 C26 C28 CP4 CB4.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2). cbv beta iota in HW2. subst hw2.
      subst pv. set (pv := nthN slot (pws c2) 0) in *.
      cbv beta iota.
      change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in *.
      assert (BW4 : BA.bandA F [(shadow_of (ac_fr F) + 26, shadow_of (ac_fr F) + 27); (ac_fr F + 208, ac_fr F + 212);
                                (shadow_of (ac_fr F) + 28, shadow_of (ac_fr F) + 29); (ac_fr F + 224, ac_fr F + 228)]).
      { unfold BA.bandA. constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; lia|].
        constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; lia| constructor]. }
      destruct (band_step11 F RNG2 d3 st2 c3 m3 m4 _ AOK ES1 S1T47 MC3 PSL3 SK3 MU4 WM4 BW4 MI4) as (MC4 & PSL4 & SK4 & PRA34).
      assert (BK4 : bandK11 F m4 j0 j1 j2)
        by (eapply bandK_munch11; [exact MU4| exact WM4| | | | | | | exact BK3]; cbn [disjoint_from]; clear - SEPB; lia).
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
        by (rewrite EH3; exact NTH2).
      (* the hn word at m4 (want_def's cell: V's window at the dsl_u32 call, the band at the stores) *)
      assert (HC4 : Step.rw_cells psegs m4 (ac_s1 F + 504) [C8 (wz hnv)]).
      { eapply rw_cells_transport; [| exact MU4| exact WM4| cbn [disjoint_from cells_size csize Nat.add]; clear - SEPB SEPS FRB AL ALO LOS ES1; lia].
        eapply (L21.rw_cells_presFA AI); [exact PR23| |exact HC2]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
        apply (L21.aclient_stk AI); [lia| intros HV; unfold winVA in HV; lia]. }
      (* the two out-cells addressable for deflatePending: their shadow bytes are 4 *)
      assert (SH208 : shadow_of (ac_fr F + 208) = shadow_of (ac_fr F) + 26)
        by (rewrite !A_minvA.shadow_of_div; clear - FR8 FRB; Z.div_mod_to_equations; lia).
      assert (SH224 : shadow_of (ac_fr F + 224) = shadow_of (ac_fr F) + 28)
        by (rewrite !A_minvA.shadow_of_div; clear - FR8 FRB; Z.div_mod_to_equations; lia).
      rewrite <- SH208 in C26. rewrite <- SH224 in C28.
      assert (SHP : shz psegs m4 (ac_fr F + 208) 4) by (apply shz4_of11; [lia| clear - FR8; Z.div_mod_to_equations; lia| exact C26]).
      assert (SHBt : shz psegs m4 (ac_fr F + 224) 4) by (apply shz4_of11; [lia| clear - FR8; Z.div_mod_to_equations; lia| exact C28]).
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG2 d3 st2 m4 c3) MC4)
        as (LA4 & LBL4 & errv4 & MO4).
      pose proof MO4 as (_ & _ & _ & _ & _ & HP4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZS4 & SW4 & _).
      fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA4 LBL4) in HP4.
      (* ED.2: the locals band's shadow writable at the call memory (deflatePending ED.3's premise;         's kit, FKSHW) *)
      pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fkbandA.fkband_actxA AI FKSHW F RNG2 _ LA4 LBL4 m4
                           AOKs HP4)) as SHW4.
      destruct (A13.stk_room_subA m4 (ac_sp F) ARM_STACK_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.PEND_STACK_A
                  ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.PEND_STACK_A; lia)
                  ltac:(clear - LOS ALO AL; unfold ARM_STACK_A; lia) ltac:(clear - S1T47 ES1; lia) SZS4 SW4) as (SZP4 & _).
      (* ==== target_run+0xb10: deflatePending(s, &pend, &bits) (my AU site; the out-cells pp = F + 208, pb = F + 224) ==== *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
      { eapply (DPEND F RNG2 d3 st2 m4 c3 slot z ds hnv (ac_fr F + 208) (ac_fr F + 224) (wz 0) (wz 0));
          first [ exact AOKs | exact FP2 | exact MC4 | exact SLT | exact NTH3 | exact CP4 | exact CB4 | exact SHP | exact SHBt
                | exact SHW4 | exact SZP4 | exact FRM2 | (clear - FR32; lia) | (clear - FR32; Z.div_mod_to_equations; lia)
                | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
      intros ms5 PO5. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.dpd_postA_r2 in PO5.
      destruct (DeflateApi2.deflatePending14_m ds) as [[rcv pend] pbits] eqn:EPD.
      cbv beta iota zeta in PO5.
      destruct PO5 as (u0 & u1 & u2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & u3 & u4 & u5 & u6 & fc5 & m5 & -> & FRM5 & RCR & PDR & PBR
                       & MC5 & CP5 & CB5 & PR45 & MU5 & WM5).
      pose proof (pend_cells11A ds rcv pend pbits EPD) as [PCe BCe]. rewrite PCe in CP5. rewrite BCe in CB5.
      (* ---- the frame from m4 to m5 ---- *)
      assert (NWpb : forall a, ac_s1 F <= a < ac_s1 F + 536 ->
                       ~ (ac_fr F + 208 <= a < ac_fr F + 208 + 4 \/ ac_fr F + 224 <= a < ac_fr F + 224 + 4))
        by (intros a Ha [X|X]; clear - Ha X FRB ALO LOS AL ES1; lia).
      pose proof (L21.pslotsA_presFA AI F _ m4 m5 ES1 S1T47 NWpb PR45 PSL4) as PSL5.
      pose proof (scrk_presF11 F _ m4 m5 AOK ES1 S1T47 NWpb PR45 SK4) as SK5.
      assert (BK5 : bandK11 F m5 j0 j1 j2)
        by (eapply (bandK_presF11 AI F _ m4 m5 cf j0 j1 j2 INF FSZ F8 FRB); [| | | exact PR45| exact BK4]; intros a Ha [X|X]; clear - Ha X; lia).
      assert (C26_5 : Step.rw_cells psegs m5 (shadow_of (ac_fr F + 208)) [C1 (Z_to_bv 8 4)]).
      { eapply (shbyte_presF11 AI F _ m4 m5 cf (ac_fr F + 208)); [exact INF| exact FSZ| exact F8| exact FRB
          | replace (ac_fr F + 208 - ac_fr F) with 208 by (clear - FR8; lia); reflexivity| clear - FR8; lia| clear - FR8; lia| | exact PR45| exact C26].
        intros a Ha [X|X]; clear - Ha X; lia. }
      assert (C28_5 : Step.rw_cells psegs m5 (shadow_of (ac_fr F + 224)) [C1 (Z_to_bv 8 4)]).
      { eapply (shbyte_presF11 AI F _ m4 m5 cf (ac_fr F + 224)); [exact INF| exact FSZ| exact F8| exact FRB
          | replace (ac_fr F + 224 - ac_fr F) with 224 by (clear - FR8; lia); reflexivity| clear - FR8; lia| clear - FR8; lia| | exact PR45| exact C28].
        intros a Ha [X|X]; clear - Ha X; lia. }
      assert (HC5 : Step.rw_cells psegs m5 (ac_s1 F + 504) [C8 (wz hnv)])
        by (eapply rw_cells_transport; [exact HC4| exact MU5| exact WM5|]; cbn [disjoint_from cells_size csize Nat.add];
            clear - FRB AL ALO LOS ES1; lia).
      assert (PRA45' : presFA AI F (winArmA F) m4 m5).
      { eapply L21.presFA_widen; [| exact PR45].
        intros x [X|X]; right; right; right; right; right; unfold ASpFrame.A_TR_LOCALS; lia. }
      (* ==== target_run+0xb14: s4 := rc ; s5 := (hn & 255) - 64 ; deflateBound(s, slen) (my AU site) ==== *)
      assert (SLR : 0 <= u mod 2^20 < 2^20) by (apply Z.mod_pos_bound; lia).
      eapply (au11_s4 FR2 fc5 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG2 m5 pv hnv (u mod 2^20) (wz rcv));
        [ clear - ALO LOS AL ES1; lia | exact S1T47 | exact HNR | apply rw_cells_C8_CB11A; exact HC5
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| clear - LOS ES1; lia| clear - S1T ES1; lia] | ].
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG2 d3 st2 m5 c3) MC5)
        as (LA5 & LBL5 & errv5 & MO5).
      pose proof MO5 as (_ & _ & _ & _ & _ & _ & LR5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZS5 & SW5 & _).
      destruct (A13.stk_room_subA m5 (ac_sp F) ARM_STACK_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateBound_siteO_r2.BOUND_STACK_A
                  ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateBound_siteO_r2.BOUND_STACK_A; lia)
                  ltac:(clear - LOS ALO AL; unfold ARM_STACK_A; lia) ltac:(clear - S1T47 ES1; lia) SZS5 SW5) as (SZB5 & _).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
      { eapply (DBOUND F RNG2 d3 st2 m5 c3 slot z ds hnv (u mod 2^20));
          first [ exact AOKs | exact FP2 | exact MC5 | exact SLT | exact NTH3 | exact SZB5 | exact FRM5
                | exact (gznul_of11 m5 d3 (pws c3) LA5 LBL5 slot z ds hnv LR5 SLT NTH3)
                | lia
                | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
      intros ms6 PO6. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateBound_siteO_r2.dbd_postA_r2 in PO6.
      destruct PO6 as (v0 & v1 & v2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & v3 & v4 & v5 & v6 & fc6 & m6 & -> & FRM6 & BDR & MC6 & PR56).
      set (bnd := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateBound_siteO_r2.dbd_valA d3 ds (u mod 2^20)) in *.
      (* ---- the frame from m5 to m6 (deflateBound writes nothing client-visible) ---- *)
      assert (NWF : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ (fun _ : Z => False) a) by (intros a _ X; exact X).
      pose proof (L21.pslotsA_presFA AI F _ m5 m6 ES1 S1T47 NWF PR56 PSL5) as PSL6.
      pose proof (scrk_presF11 F _ m5 m6 AOK ES1 S1T47 NWF PR56 SK5) as SK6.
      assert (BK6 : bandK11 F m6 j0 j1 j2)
        by (eapply (bandK_presF11 AI F _ m5 m6 cf j0 j1 j2 INF FSZ F8 FRB); [| | | exact PR56| exact BK5]; intros a Ha X; exact X).
      assert (CP6 : Step.rw_cells psegs m6 (ac_fr F + 208) [C4 (wz pend)])
        by (eapply (word_presF11 AI F _ m5 m6 cf); [exact INF| exact FSZ| clear - FR8; lia| clear - FR8; lia| intros a Ha X; exact X| exact PR56| exact CP5]).
      assert (CB6 : Step.rw_cells psegs m6 (ac_fr F + 224) [C4 (wz pbits)])
        by (eapply (word_presF11 AI F _ m5 m6 cf); [exact INF| exact FSZ| clear - FR8; lia| clear - FR8; lia| intros a Ha X; exact X| exact PR56| exact CB5]).
      assert (C26_6 : Step.rw_cells psegs m6 (shadow_of (ac_fr F + 208)) [C1 (Z_to_bv 8 4)]).
      { eapply (shbyte_presF11 AI F _ m5 m6 cf (ac_fr F + 208)); [exact INF| exact FSZ| exact F8| exact FRB
          | replace (ac_fr F + 208 - ac_fr F) with 208 by (clear - FR8; lia); reflexivity| clear - FR8; lia| clear - FR8; lia| intros a Ha X; exact X| exact PR56| exact C26_5]. }
      assert (C28_6 : Step.rw_cells psegs m6 (shadow_of (ac_fr F + 224)) [C1 (Z_to_bv 8 4)]).
      { eapply (shbyte_presF11 AI F _ m5 m6 cf (ac_fr F + 224)); [exact INF| exact FSZ| exact F8| exact FRB
          | replace (ac_fr F + 224 - ac_fr F) with 224 by (clear - FR8; lia); reflexivity| clear - FR8; lia| clear - FR8; lia| intros a Ha X; exact X| exact PR56| exact C28_5]. }
      assert (PRA56 : presFA AI F (winArmA F) m5 m6) by (eapply L21.presFA_widen; [| exact PR56]; intros x X; destruct X).
      (* ==== target_run+0xb2c: s2 := bound ; compressBound(slen) (its body, a leaf) ==== *)
      pose proof (compressBound_small11A (u mod 2^20) SLR) as [_ CBR].
      eapply (au11_s5 FR2 fc6 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG2 m6 (u mod 2^20) (wz bnd)).
      eapply (cboundAU FR2 fc6 _ RNG2 m6 (u mod 2^20) (wz AU11_RET_CB)); [exact SLR|].
      intros y11' y12' y13'.
      (* ==== target_run+0xb38: the note's arguments ; sp -= 16 ; rc on the stack ; s5 := slot s1+368 ; dsl_note ==== *)
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG2 d3 st2 m6 c3) MC6)
        as (LA6 & LBL6 & errv6 & MO6).
      pose proof MO6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI6 & STK6 & _).
      destruct (stk_carve psegs m6 (ac_lo F) (ac_sp F) 8 STK6 ltac:(lia)) as (STK6' & _).
      destruct (stk_carve psegs m6 (ac_lo F) (ac_sp F - Z.of_nat 8) 8 STK6' ltac:(lia)) as (_ & (j16 & J16)).
      replace (ac_sp F - Z.of_nat 8 - Z.of_nat 8) with (ac_sp F - 16) in J16 by lia.
      pose proof (A13.f160_slotA F m6 PSL6) as C368.
      eapply (au11_s6 FR2 fc6 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG2 m6 pend pbits (ac_fr F + 160)
                (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m (u mod 2^20))) (wz bnd) (wz (u mod 2^20)) (wz rcv)
                (wz (hnv mod 256 - 64)) (wz (Z.of_N 11)) j16);
        [ exact AMF | clear - ALO LOS AL ES1; lia | exact S1T47 | clear - ALO LOS AL; lia | clear - ES1; lia
        | exact PDR | exact PBR | exact MI6 | exact CP6 | exact CB6 | exact J16 | exact C368
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR2| clear - FR8; lia| clear - FR8; lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR2| clear - FR8; lia| clear - FR8; lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| clear - LOS; lia| clear - STOP; lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| clear - LOS ES1; lia| clear - S1T ES1; lia]
        | ].
      intros m7 MU7 WM7 MI7 C16.
      replace (ac_sp F - 8) with (ac_sp F - 16 + 8) in MU7 by lia.
      destruct (stk_closeA11 F RNG2 d3 st2 m6 m7 c3 (ac_sp F - 16) (wz rcv) MC6 AOK MU7 WM7 MI7 C16 ltac:(lia) ltac:(lia)) as (MC7 & PR67).
      (* ---- the frame from m6 to m7 (the stack below sp) ---- *)
      assert (BK7 : bandK11 F m7 j0 j1 j2)
        by (eapply bandK_munch11; [exact MU7| exact WM7| | | | | | | exact BK6]; cbn [disjoint_from]; clear - SEPB SEPL FRB AL ALO LOS; lia).
      assert (CP7 : Step.rw_cells psegs m7 (ac_fr F + 208) [C4 (wz pend)])
        by (eapply rw_cells_transport; [exact CP6| exact MU7| exact WM7|]; cbn [disjoint_from cells_size csize Nat.add]; clear - FRB AL ALO LOS; lia).
      assert (CB7 : Step.rw_cells psegs m7 (ac_fr F + 224) [C4 (wz pbits)])
        by (eapply rw_cells_transport; [exact CB6| exact MU7| exact WM7|]; cbn [disjoint_from cells_size csize Nat.add]; clear - FRB AL ALO LOS; lia).
      assert (C26_7 : Step.rw_cells psegs m7 (shadow_of (ac_fr F + 208)) [C1 (Z_to_bv 8 4)])
        by (eapply rw_cells_transport; [exact C26_6| exact MU7| exact WM7|]; rewrite SH208; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPL FRB AL ALO LOS; lia).
      assert (C28_7 : Step.rw_cells psegs m7 (shadow_of (ac_fr F + 224)) [C1 (Z_to_bv 8 4)])
        by (eapply rw_cells_transport; [exact C28_6| exact MU7| exact WM7|]; rewrite SH224; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPL FRB AL ALO LOS; lia).
      assert (DJ7 : disjoint_from [(ac_sp F - 16, ac_sp F - 16 + 8)] (ac_s1 F) 536) by (cbn [disjoint_from]; lia).
      pose proof (A02.pslotsA_munchA F m6 m7 _ PSL6 MU7 WM7 DJ7) as PSL7.
      assert (SK7 : A02.scrkA F m7).
      { eapply A02.scrkA_munchA; [exact SK6| exact MU7| exact WM7| lia| rewrite ES1; clear - A32; Z.div_mod_to_equations; lia| exact DJ7|].
        cbn [disjoint_from]. clear - SHS1 ALO LOS ES1. lia. }
      assert (PRA67 : presFA AI F (winArmA F) m6 m7) by (eapply L21.presFA_widen; [exact (L21.winVA_arm F)| exact PR67]).
      (* ---- the model: gzh <- hd_get ; the note ---- *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      cbv beta iota zeta.
      apply implMDA_hd_get11.
      rewrite (wb_of_mod11A hnv) by lia.
      change (DeflateApi2.deflateBound_gm (hd_lookup (zt_heads (d_t d3)) (ds_gzhead ds)) ds (u mod 2^20)) with bnd.
      assert (OB3 : d_out_bytes d3 + 239 < 2^63).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_out_bytes _ _ _ MF3).
        pose proof ROOM0 as (RM1 & RM2 & RM3).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3.
        lia. }
      assert (ARGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA
                       ([wz (hnv mod 256 - 64); wz (u mod 2^20); wz bnd; wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m (u mod 2^20));
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz pend); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz pbits)] ++ [wz rcv])
                       [PA_i (hnv mod 256 - 64); PA_lu (u mod 2^20); PA_lu bnd; PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m (u mod 2^20));
                        PA_u pend; PA_i pbits; PA_i rcv]).
      { cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA app].
        rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
        pose proof (Z.mod_pos_bound hnv 256 ltac:(lia)).
        split; [split; [lia| apply A13.mod64_mod32SD]|].
        split; [split; [lia| apply Z.mod_small; lia]|].
        split; [split; [lia| apply Z.mod_small; lia]|].
        split; [split; [lia| apply Z.mod_small; lia]|].
        split; [split; [lia| apply sx32_u32_low11A; lia]|].
        split; [split; [lia| apply sx32_i32_low11A; lia]|].
        split; [split; [lia| apply A13.mod64_mod32SD]| exact I]. }
      pose proof (Z.mod_pos_bound hnv 256 ltac:(lia)) as HM256.
      assert (BST : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m7 (ac_sp F - 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s [wz rcv])).
      { pose proof (SysStep.rw_cells_bytes_at _ _ _ _ C16) as B. cbn [cells_bytes cbytes] in B.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. exact B. }
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NSITE F RNG2 d3 st2 m7 c3 ZF_def_query_wb
                  (query_line11A (hnv mod 256 - 64) (u mod 2^20) bnd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m (u mod 2^20)) pend pbits rcv)
                  [PA_i (hnv mod 256 - 64); PA_lu (u mod 2^20); PA_lu bnd; PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m (u mod 2^20));
                   PA_u pend; PA_i pbits; PA_i rcv]
                  AU_FMT_def_query (ac_sp F - 16) [wz rcv]);
          [ exact AOKs | exact FP2 | exact MC7
          | first [exact SMF0 | exact SMF3x | exact SMF32] | first [exact SMF3x | exact SMF0 | exact SMF32]
          | clear - A32; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A; lia
          | clear - A32; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
          | clear - A32; Z.div_mod_to_equations; lia
          | exact BST
          | exact fmt_static_dq11A
          | exact ARGS
          | apply zline_def_query11A; clear - HM256 SLR BDR CBR PDR PBR RCR; lia
          | apply fp_calls_dq11A
          | apply query_line11A_len | apply query_line11A_bytes | exact OB3 | exact FRM6 ]. }
      cbv beta. intros [[] d8n] st8 RNG8 ms8 (FPLE8 & PO8).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO8.
      destruct PO8 as (w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & w8 & w9 & w10 & w11 & w12 & w13 & w14 & FRn & fc8 & m8 & -> & FRM8
                       & Ed8 & MC8 & PR78 & MU8 & WM8 & KP8).
      cbn [snd] in Ed8. subst d8n. cbn [fst snd]. cbv beta.
      set (l1 := query_line11A (hnv mod 256 - 64) (u mod 2^20) bnd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m (u mod 2^20)) pend pbits rcv) in *.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l1 d3)
        with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d3) in *.
      match type of MC8 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc _ _ _ _ _ _ _ _ _ ?c =>
        set (c8 := c) in * end.
      assert (LL1 : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l1 <= 239) by (subst l1; apply query_line11A_len).
      assert (PC3 : d_pc d3 <= d_fe d3) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF3).
      assert (DI8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d3))
        by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv; [lia| lia| exact DI3]).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans _ _ _ _ _ MF3
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf true l1 d3 ltac:(lia) PC3) ltac:(lia) ltac:(lia)) as MF8.
      assert (AF8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d3)).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame; [exact MF8|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia. }
      assert (FP8 : fpA F RNG8)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG2 RNG8 RNG8 _ st8 m8 _
                    AOKs MC8 FPLE8 FP2).
      pose proof FP8 as (_ & _ & _ & _ & _ & _ & _ & _ & FFRS8).
      assert (FPK8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE2| exact FPLE8]).
      (* ---- the frame from m7 to m8 (the note keeps every client address outside V) ---- *)
      pose proof (L21.pslotsA_presFA AI F (winVA F) m7 m8 ES1 S1T47 NWs PR78 PSL7) as PSL8.
      pose proof (scrk_presF11 F (winVA F) m7 m8 AOK ES1 S1T47 NWs PR78 SK7) as SK8.
      assert (BK8 : bandK11 F m8 j0 j1 j2)
        by (eapply (bandK_presF11 AI F (winVA F) m7 m8 cf j0 j1 j2 INF FSZ F8 FRB); [| | | exact PR78| exact BK7]; intros a Ha; apply NWfk; clear - Ha; lia).
      assert (CP8 : Step.rw_cells psegs m8 (ac_fr F + 208) [C4 (wz pend)])
        by (eapply (word_presF11 AI F (winVA F) m7 m8 cf); [exact INF| exact FSZ| clear - FR8; lia| clear - FR8; lia| intros a Ha; apply NWfk; clear - Ha; lia| exact PR78| exact CP7]).
      assert (CB8 : Step.rw_cells psegs m8 (ac_fr F + 224) [C4 (wz pbits)])
        by (eapply (word_presF11 AI F (winVA F) m7 m8 cf); [exact INF| exact FSZ| clear - FR8; lia| clear - FR8; lia| intros a Ha; apply NWfk; clear - Ha; lia| exact PR78| exact CB7]).
      assert (C26_8 : Step.rw_cells psegs m8 (shadow_of (ac_fr F + 208)) [C1 (Z_to_bv 8 4)]).
      { eapply (shbyte_presF11 AI F (winVA F) m7 m8 cf (ac_fr F + 208)); [exact INF| exact FSZ| exact F8| exact FRB
          | replace (ac_fr F + 208 - ac_fr F) with 208 by (clear - FR8; lia); reflexivity| clear - FR8; lia| clear - FR8; lia| intros a Ha; apply NWfk; clear - Ha; lia| exact PR78| exact C26_7]. }
      assert (C28_8 : Step.rw_cells psegs m8 (shadow_of (ac_fr F + 224)) [C1 (Z_to_bv 8 4)]).
      { eapply (shbyte_presF11 AI F (winVA F) m7 m8 cf (ac_fr F + 224)); [exact INF| exact FSZ| exact F8| exact FRB
          | replace (ac_fr F + 224 - ac_fr F) with 224 by (clear - FR8; lia); reflexivity| clear - FR8; lia| clear - FR8; lia| intros a Ha; apply NWfk; clear - Ha; lia| exact PR78| exact C28_7]. }
      assert (PRA78 : presFA AI F (winArmA F) m7 m8) by (eapply L21.presFA_widen; [exact (L21.winVA_arm F)| exact PR78]).
      rewrite SH208 in C26_8. rewrite SH224 in C28_8.
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG8
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d3) st8 m8 c8) MC8)
        as (LA8 & LBL8 & errv8 & MO8).
      pose proof MO8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI8 & _).
      (* ==== ret (rc_okZ rc) ; target_run+0xb70: sp += 16 ; s4 := (rc != 0) ; +0x258c: pend / bits poisoned again ; the tail ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      eapply (au11_s7 FRn fc8 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG8 m8 (wz rcv)).
      eapply (au11_x FRn fc8 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG8 m8 (Z_to_bv 8 4) (Z_to_bv 8 4));
        [ exact AMF | exact FR8 | exact MI8 | exact C26_8 | exact C28_8
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS8| unfold shadow_of in *; lia| unfold shadow_of in *; lia]
        | ].
      intros m9 MU9 WM9 MI9 C26' C28'.
      change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in *.
      assert (BW9 : BA.bandA F [(shadow_of (ac_fr F) + 26, shadow_of (ac_fr F) + 27); (shadow_of (ac_fr F) + 28, shadow_of (ac_fr F) + 29)]).
      { unfold BA.bandA. constructor; [right; cbn [fst snd]; lia|]. constructor; [right; cbn [fst snd]; lia| constructor]. }
      destruct (band_step11 F RNG8 _ st8 c8 m8 m9 _ AOK ES1 S1T47 MC8 PSL8 SK8 MU9 WM9 BW9 MI9) as (MC9 & PSL9 & SK9 & PRA89).
      assert (BK9 : bandK11 F m9 j0 j1 j2)
        by (eapply bandK_munch11; [exact MU9| exact WM9| | | | | | | exact BK8]; cbn [disjoint_from]; clear - SEPB; lia).
      assert (CP9 : Step.rw_cells psegs m9 (ac_fr F + 208) [C4 (wz pend)])
        by (eapply rw_cells_transport; [exact CP8| exact MU9| exact WM9|]; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPB; lia).
      assert (CB9 : Step.rw_cells psegs m9 (ac_fr F + 224) [C4 (wz pbits)])
        by (eapply rw_cells_transport; [exact CB8| exact MU9| exact WM9|]; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPB; lia).
      assert (PSC9 : pscratchA F m9).
      { destruct BK9 as (P0 & P1 & P2 & S0 & S1 & S2).
        apply pscratchA_of11; [exact SK9| |].
        - eapply band_join11; [exact P0| apply rw_cells_C4_CB11; exact CP9| exact P1| apply rw_cells_C4_CB11; exact CB9| exact P2].
        - rewrite bv8_m8_f8_11 in C26', C28'. exact (shband_join11 m9 (shadow_of (ac_fr F)) S0 C26' S1 C28' S2). }
      assert (PRA9 : presFA AI F (winArmA F) m m9).
      { eapply L21.presFA_trans; [exact PRA3|]. eapply L21.presFA_trans; [exact PRA34|].
        eapply L21.presFA_trans; [exact PRA45'|]. eapply L21.presFA_trans; [exact PRA56|].
        eapply L21.presFA_trans; [exact PRA67|]. eapply L21.presFA_trans; [exact PRA78| exact PRA89]. }
      replace (Z.b2z (0 <? bv_unsigned (Z_to_bv 64 rcv))) with (if rcv mod 2^64 =? 0 then 0 else 1)
        by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64);
            symmetry; apply A13.snez_u64A; apply Z.mod_pos_bound; lia).
      change (wz AU_ACCT11) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP).
      eapply (acct_exitA11 F RNG RNG8 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d3) m m9 st8 c8
                (if rcv mod 2^64 =? 0 then 0 else 1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rcv));
        [ destruct (rcv mod 2^64 =? 0); lia
        | rewrite (A13.rc_okZ_modA rcv RCR), A13.rc_okZ_casesSD; destruct (rcv =? 0); reflexivity
        | exact FPK8 | ].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
      refine (conj AOK (conj ES1 (conj S1T (conj FP8 (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC9 (conj PSL9 (conj PSC9
                (conj PRA9 (conj DI8 (conj AF8 FRM8))))))))))))))).
      + rewrite A13.rc_okZ_casesSD; destruct (rcv =? 0); lia.
      + lia.
  Qed.
End Arm11A.

(* ===================================================================== *)
(** ** THE ROW (RA-1 edition 2): AU_A11_stmt at the instance LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA
       ZtRepA.tfpA / LibRepA.hpA. dquery_A_r2 above stays at the free srep_* / hp; here the sites and laws are the same texts
       at the instance, and the B form comes by ArmBudA.arm_stmtAxB_of0 with the two model laws BK11 / BKK11 of op 11 as
       Section hypotheses (RULING    , as          's AU_A07_proof and            's AU_A15_proof) *)
(* ===================================================================== *)
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section Arm11AI.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  Hypothesis Z11 : zstepD 11%N = ZArmsGen.op_def_query (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis LR_FRAMEc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIBA.
  Hypothesis LR_VM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIBA.
  Hypothesis GS_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACI_FILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACI_BUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis WSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt3 RESV LIBA HPA AI glob_shzA.
  Hypothesis DPEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.deflatePending_siteO_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis DBOUND : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateBound_siteO_r2.deflateBound_siteO_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis NSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis ACCT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_clamp_r2A_stmt LIBA HPA AI glob_shzA.
  Hypothesis BK11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 11%N.
  Hypothesis BKK11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 11%N.
  (** ED.2:          's FKSHW (Sp/A1_callA), word for word; at the AU top it closes by Sp/A_fkshwI.fkshw_I *)
  Hypothesis FKSHW : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ).

  Theorem AU_A11_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A11.AU_A11_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
                           AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A11.AU_A11_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BK11| exact BKK11|].
    eapply dquery_A_r2; eassumption.
  Qed.
End Arm11AI.
