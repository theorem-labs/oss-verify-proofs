(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* the both twin of                   (template md5                                 ): a RE-WALK of dsl_cstr on the both image (ASan + UBSan), seat B (            ),           ; Requires and qualified names of ASan-bound texts moved under Both. by                                   , the walk by hand *)
(* reloc14 2ed2c7e959267629ed0ce0a10ed30bff *)
(* mmap-port (ASan arm 8's dsl_cstr site, r0           ): the walk of dsl_cstr (       ) on the dsl both image in the
   footprint form (listing                                           l.92153-     ), the twin of              
   (       ) with A_keepWA's (         ) __asan_memcpy call. dsl_cstr is not instrumented (no shadow check, no UBSan
   check); it is U's code with __asan_memcpy for memcpy and, on the both image, WITH U's `len = 0` store
   (`sd zero,8(sp)` at +0x18: the one instruction the ASan code does not have; the two return points move by 4).
   A 48-byte frame: ra at 40, s0 at 32, s1 at 24, s2 at 16, the length cell at 8, bytes 0 .. 8 never written.
   [csA_enter]: the prologue, at dsl_take(V, 128, &len)'s entry;
   [csA_mid]:   back from dsl_take (a0 = p): s1 = len ; len >> 16 = 0 ; s2 = p ; at dsl_zalloc(V, len + 1)'s entry;
   [csA_null]:  dsl_zalloc refused (a0 = 0): s0 = 0 ; the epilogue ; ret 0;
   [csA_copy]:  a0 = q <> 0: s0 = q ; len <> 0 -> __asan_memcpy(q, p, len) (CalleeF6a.asan_memcpy_run6aF) ; the
                epilogue ; ret q. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require PropExec InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_keepWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_CSTRW : Z := AddrAU.f_dsl_cstr.
Definition A_CS_RET_TAKE : Z := (addr! (AddrAU.f_dsl_cstr + 0x28)).     (** ra of cstr's [jal dsl_take] (       ) *)
Definition A_CS_RET_ZALLOC : Z := (addr! (AddrAU.f_dsl_cstr + 0x44)).   (** ra of cstr's [jal dsl_zalloc] (       ) *)
Definition A_CS_TAKE' : Z := AddrAU.f_dsl_take.
Definition A_CS_ZALLOC' : Z := AddrAU.f_dsl_zalloc.

(** eight junk bytes as one word cell (DP/Sp/P_stage's rw_cells_CB8_C8, on this image, by LibA/Shadow's le8_of_bytes) *)
Lemma rw_cells_CB8_C8A : forall m A bs, rw_cells psegs m A [CB 8 bs] -> rw_cells psegs m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.le8_of_bytes. exact HL.
Qed.

Section CStrA.
  Context {rc : runConstT}.
  Variables (RNG : footprint)
            (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^64.
  Hypothesis FSTK : rng RNG lo (sp - lo).

  (** dsl_cstr's frame as cells at sp - 48 *)
  Definition csA_frame (m : word -> option byte) (j : list byte) (len : word) : Prop :=
    rw_cells psegs m (sp + -48) [CB 8 j; C8 len; C8 x18; C8 x9; C8 x8; C8 x1].

  (** [csA_enter]: prologue ; s0 = V ; dsl_take(V, 128, &len) *)
  Lemma csA_enter : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    stk psegs m lo sp -> mem_inv psegs m ->
    (forall (m' : word -> option byte) (j : list byte) (jl : word),
       munch [(sp - 48, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp + -48) ->
       csA_frame m' j jl ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_CS_RET_TAKE) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9
                  (Z_to_bv 64 vA) (Z_to_bv 64 128) (Z_to_bv 64 (sp + -40)) x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 A_CS_TAKE') fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_CSTRW) fc None m (seg_rom psegs)).
  Proof.
    intros Q m x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 ST MI K. unfold zu64 in HvA.
    unfold A_CSTRW, A_CS_RET_TAKE, A_CS_TAKE', csA_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 48%nat ST.
    eapply (rw_cells_split_CB psegs _ _ [] 48 junk [] [8;8;8;8;8;8]%nat) in FR; [| reflexivity].
    cbn [mk_CB_cells app] in FR.
    (* sd ra / s0 / s1 / s2 ; mv s0,a0 ; sd zero,8(sp) (the both code's `len = 0`) ; li a1,128 ; addi a2,sp,8 ;
       jal dsl_take *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* the length cell is a word cell already (the store of zero wrote it): the frame is in csA_frame's form; if the
       kit left it as eight junk bytes, the template's recast (rw_cells_CB8_C8A) is tried instead *)
    first
      [ eapply K; try eassumption; exact FR
      | lazymatch type of FR with rw_cells _ ?mm _ (?c0 :: CB 8 ?jl :: ?rest) =>
          apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs mm (sp + -48) [c0] (CB 8 jl :: rest))) in FR;
          destruct FR as [FR0 FR1]; cbn [cells_size csize] in FR1;
          apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs mm _ [CB 8 jl] rest)) in FR1;
          destruct FR1 as [FRL FRR]; cbn [cells_size csize] in FRR;
          apply rw_cells_CB8_C8A in FRL
        end;
        eapply K; try eassumption;
        lazymatch type of FRL with rw_cells _ _ ?a _ => replace a with (sp + -40) in FRL by lia end;
        lazymatch type of FRR with rw_cells _ _ ?a _ => replace a with (sp + -32) in FRR by lia end;
        apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs _ (sp + -48) [CB 8 _] _)); split; [exact FR0|]; cbn [cells_size csize];
        replace (sp + -48 + Z.of_nat 8) with (sp + -40) by lia;
        apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs _ (sp + -40) [C8 _] _)); split; [exact FRL|]; cbn [cells_size csize];
        replace (sp + -40 + Z.of_nat 8) with (sp + -32) by lia; exact FRR ].
  Qed.

  (** [csA_mid]: back from dsl_take (a0 = p): s1 = len ; len >> 16 = 0 (len <= 128) ; s2 = p ; a1 = len + 1 ; a0 = V ;
      jal dsl_zalloc *)
  Lemma csA_mid : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte) (len : Z) (pw : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    0 <= len < 65536 -> csA_frame m j (Z_to_bv 64 len) ->
    evtF psegs RNG Q
      (MS (mkR (Z_to_bv 64 A_CS_RET_ZALLOC) (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 vA) (Z_to_bv 64 len)
               (Z_to_bv 64 vA) (Z_to_bv 64 (len + 1)) y12 y13 y14 y15 y16 y17
               pw x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_CS_ZALLOC') fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 vA) x9 pw y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 A_CS_RET_TAKE)) fc None m (seg_rom psegs)).
  Proof.
    intros Q m j len pw y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 LR FR K. unfold zu64 in HvA.
    unfold A_CS_RET_TAKE, A_CS_RET_ZALLOC, A_CS_ZALLOC', csA_frame in *.
    rewrite (ret_pc_even (addr! (AddrAU.f_dsl_cstr + 0x28))) by (cbn; lia).
    (* ld s1,8(sp) ; srli a1,s1,16 ; bnez a1 *)
    zstep. zstep. zstep.
    brF_f_by B0 ltac:(rewrite Z.shiftr_div_pow2 in B0 by lia; rewrite Z.div_small in B0 by lia; lia). try clear B0.
    (* mv s2,a0 ; addi a1,s1,1 ; mv a0,s0 ; jal dsl_zalloc *)
    zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [csA_null]: back from dsl_zalloc, a0 = 0: s0 = 0 ; a0 = s0 ; the epilogue ; ret *)
  Lemma csA_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte) (len : Z) (pw : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -48) -> csA_frame m j (Z_to_bv 64 len) -> mem_inv psegs m ->
    (forall (m' : word -> option byte), m' = m -> stk psegs m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
              F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 vA) (Z_to_bv 64 len) (Z_to_bv 64 0)
               y11 y12 y13 y14 y15 y16 y17 pw x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_CS_RET_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros Q m j len pw y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ST FR MI K. unfold zu64 in HvA.
    unfold A_CS_RET_ZALLOC, csA_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* beqz a0 ; li s0,0 ; mv a0,s0 ; ld ra / s0 / s1 / s2 ; addi sp,48 ; ret *)
    zstep. brF_t B0. try clear B0.
    zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
    apply evtF_done. eapply K; [reflexivity| exact ST].
  Qed.

  (** [csA_copy]: dsl_zalloc gave q <> 0: s0 = q ; len <> 0 -> __asan_memcpy(q, p, len) at sp - 48 (the footprint
      contract CalleeF6a.asan_memcpy_run6aF) ; a0 = s0 ; the epilogue ; ret *)
  Lemma csA_copy : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (len p q : Z) (bs : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF ->
    0 < q -> q + len < 2 ^ 64 -> 0 <= len < 65536 ->
    stk psegs m lo (sp + -48) -> csA_frame m j (Z_to_bv 64 len) -> mem_inv psegs m ->
    (* the empty string: no copy *)
    (len = 0 -> forall (m' : word -> option byte), m' = m -> stk psegs m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 q) y11 y12 y13 y14 y15 y16 y17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
              F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    (* __asan_memcpy's premises, when there is something to copy *)
    (0 < len ->
       rdn psegs m (Z_to_bv 64 p) (Z.to_nat len) = Some bs /\ 0 <= p /\ p + len < 2 ^ 64
       /\ (q + len <= p \/ p + len <= q)
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m q len
       /\ shz psegs m p len /\ shz psegs m q len
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m p len
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m q len
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m
       /\ HIGHMEM_LO + 48 + 4096 <= sp /\ sp <= 2 ^ 47 /\ lo + 48 + 4096 <= sp
       /\ stk_shz0 psegs m (sp + -48) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK
       /\ (q + len <= sp + -48 - 4096 \/ sp <= q) /\ (p + len <= sp + -48 - 4096 \/ sp + -48 <= p)
       /\ rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG p len /\ rng RNG q len
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG p len
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG q len) ->
    (0 < len -> forall (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out
         (stk_out (sp + -48) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (Z_to_bv 64 q) bs) m' ->
       stk_shz0 psegs m' (sp + -48) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
       (forall x, m x <> None -> m' x <> None) -> mem_inv psegs m' -> stk psegs m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 q) a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
              F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 vA) (Z_to_bv 64 len) (Z_to_bv 64 q)
               y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_CS_RET_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros Q m j y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 len p q bs AMC Q0 QH LR ST FR MI K0 PRE K1.
    unfold zu64 in HvA. unfold A_CS_RET_ZALLOC, csA_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK = 4096) by reflexivity.
    (* beqz a0 (not taken) ; mv s0,a0 ; beqz s1 *)
    zstep. brF_f B0. try clear B0.
    zstep. zstep. destruct (Z.eq_dec len 0) as [L0|L1].
    - (* len = 0: no copy ; mv a0,s0 ; ld ra / s0 / s1 / s2 ; addi sp,48 ; ret *)
      subst len. brF_t B1. try clear B1.
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      apply evtF_done. eapply (K0 eq_refl); [reflexivity| exact ST].
    - brF_f B1. try clear B1.
      destruct (PRE ltac:(lia)) as (RD & P0 & PH & QP & MAPQ & SHP & SHQ & AWP & AWQ & RTC & HM & SP47 & LOW & SZ0
                                    & QS & PS & RIMG & RP & RQ & WP & WQ).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.rdn_length _ _ _ _ _ RD) as BL.
      apply (f_equal Z.of_nat) in BL. rewrite Z2Nat.id in BL by lia.
      assert (HI : AddrAU.img_hi <= sp + -48 - 4096) by (unfold HIGHMEM_LO in HM; lia).
      assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (sp + -48 - 4096) 4096).
      { destruct (stk_split _ _ _ (sp + -48 - 4096) _ ST ltac:(lia)) as [_ ST2].
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_keepWA.stk_mappedK m _ _ ST2 HI) as MP.
        replace (sp + -48 - (sp + -48 - 4096)) with 4096 in MP by lia. exact MP. }
      (* mv a0,s0 ; mv a1,s2 ; mv a2,s1 ; jal __asan_memcpy *)
      zstep. zstep. zstep. zstep.
      eapply evtF_cut.
      { eapply (AMC RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m q p (Z.to_nat len) bs);
          rewrite ?unsigned_lit, ?Z2Nat.id by lia; rewrite ?AM;
          change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
        all: first [ assumption | reflexivity | lia
                   | (intros _; exact (conj SHP (conj SHQ (conj AWP AWQ))))
                   | (intros _; exact (conj WP WQ))
                   | (eapply rng_sub; [exact FSTK| lia| lia]) ]. }
      intros ms' POST.
      destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & AO3 & SZ3 & GR3 & MI3).
      subst ms'.
      change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in MI3, SZ3.
      rewrite ?unsigned_lit in AO3, SZ3 by lia.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      (* the frame survives the call: it lies above the window and apart from q's bytes *)
      assert (FR3 : rw_cells psegs m3 (sp + -48) [CB 8 j; C8 (Z_to_bv 64 len); C8 x18; C8 x9; C8 x8; C8 x1]).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_keepWA.rw_cells_agreeK; [exact FR|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_keepWA.keep_win_shK sp HM SP47) as WS.
        rewrite AO3.
        - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.wbytes_inside; [lia| rewrite BL; lia|].
          rewrite Mem.wa_unsigned by lia. rewrite BL. lia.
        - rewrite Mem.wa_unsigned by lia. unfold stk_out. rewrite AM. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges].
          lia. }
      assert (ST3 : stk psegs m3 lo (sp + -48))
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_keepWA.stk_growK; [exact ST| exact GR3]).
      clear FR ST.
      (* j ; mv a0,s0 ; ld ra / s0 / s1 / s2 ; addi sp,48 ; ret *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR3 ST3 sp. zstep.
      apply evtF_done. eapply K1; [lia| exact AO3| exact SZ3| exact GR3| exact MI3| exact ST3].
  Qed.
End CStrA.
