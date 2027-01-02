(*           (               ),             the r2 MACHINE WALK of ARM 24 (OP_INF_BACK) inlined in target_run on the r2
   PLAIN pin (           , api r2         , lps         ), ported step for step from the 11-15
   D17b/DP/Sp/P_ibackO_head.v (ib_s1 .. ib_s8). Compiled against the r2 vocabulary in                    (AddrP, DPImg,
   Tr2/PSpFrame, F_memset). Symbol plus offset only.
   r2 changes against 11-15 (read off the r2 listing, dis/target_run.dis, reach from target_run+0x8f4 to target_run+0x3b2c,
   145 instructions):
     - entry target_run+0x8f4 (= Tr2/PSpFrame.P_ARM_ENTRY 24); V at sp + 520 (11-15: 536); the z_stream at sp + 280
       (11-15: 296); the ib_ctx at sp + 1168 (11-15: 1184); the flag's reservoir at V + 576 / V + 580 (same V offsets);
     - the statics pointer is s8 (11-15: s6); s9 = the FNV basis (same); s10 = cfg_len and s6 = cfg (the r2 loop file);
     - success path: [mv s6,s10] first (cfg_len parked in s6), [mv s10,s3] (op parked in s10), and at the exit
       [mv s3,s10 ; mv s10,s6 ; ld s6,208(sp)] (RULING R6: s6 is reloaded from SPF+208 = pk_cfg);
     - every exit goes straight to the shared accounting tail target_run+0x3acc (P_ACCT) with s11 = rc: the init-failure
       path is [li s11,1 ; j +0x3acc] after its dsl_note (11-15: the LIBERR stub + tail_generic), the success path
       [snez s11 ; ... ; j +0x3acc] (11-15: + 0x36b0);
     - the version string dsl.c passes is AddrP.a_target_run_23 (r2 ".rodata 1.4"), the three note formats are
       AddrP.a_target_run_27 / _63 / _64.
   The operand helpers u8_val / u8_pc / u8_pre are       's D17b/DP/Tr2/Sp/P_aflag (     , md5         ).
   Every proof is closed with Qed; no assumed statements. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag.                                                       
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** the r2 labels of arm 24                                           *)
(* ===================================================================== *)
Definition P_IB_ENTRY : Z := (addr! (AddrP.f_target_run + 0x8f4)).        (** = P_ARM_ENTRY 24 *)
Definition P_IB_J : Z := (addr! (AddrP.f_target_run + 0x1680)).           (** the join after the two bytes *)
Definition P_IB_RET_STAGE : Z := (addr! (AddrP.f_target_run + 0x16bc)).   (** ra of the jal stage_bytes *)
Definition P_IB_RET_MEMSET : Z := (addr! (AddrP.f_target_run + 0x16d0)).  (** ra of the jal memset *)
Definition P_IB_RET_INIT : Z := (addr! (AddrP.f_target_run + 0x1714)).    (** ra of the jal inflateBackInit_ *)
Definition P_IB_RET_NOTE0 : Z := (addr! (AddrP.f_target_run + 0x1730)).   (** ra of the init failure's jal dsl_note *)
Definition P_IB_OK : Z := (addr! (AddrP.f_target_run + 0x24a8)).          (** inflateBackInit_ returned 0 *)
Definition P_IB_RET_BACK : Z := (addr! (AddrP.f_target_run + 0x2bcc)).    (** ra of the jal inflateBack *)
Definition P_IB_RET_END : Z := (addr! (AddrP.f_target_run + 0x2bd8)).     (** ra of the jal inflateBackEnd *)
Definition P_IB_RET_NOTE1 : Z := (addr! (AddrP.f_target_run + 0x2bfc)).   (** ra of the first jal dsl_note *)
Definition P_IB_RET_NOTE2 : Z := (addr! (AddrP.f_target_run + 0x2c1c)).   (** ra of the second jal dsl_note *)
Definition P_FMT_IB_INIT : Z := AddrP.a_target_run_27.   (** "inf_back init wb=%d rc=%d\n" *)
Definition P_FMT_IB_WB : Z := AddrP.a_target_run_63.     (** "inf_back wb=%d in=%lu pre=%d rc=%d end=%d\n" *)
Definition P_FMT_IB_OUTN : Z := AddrP.a_target_run_64.   (** "  outn=%lu calls=%lu stopped=%d h=%016llx\n" *)
Definition P_IB_VERSION : Z := AddrP.a_target_run_23.    (** the version string dsl.c passes ("1.4") *)
Definition P_IB_FA_READY : Z := (addr! (AddrP.d_dsl_alloc_armed + 4)).   (** the statics' fa_ready byte: 4(s8) *)

Lemma P_IB_ENTRY_arm : P_IB_ENTRY = P_ARM_ENTRY 24.
Proof. vm_compute. reflexivity. Qed.

Lemma P_ACCT_lit : P_ACCT = (addr! (AddrP.f_target_run + 0x3acc)).
Proof. reflexivity. Qed.

(** V's record after ONE model byte step, and after two *)
Definition nx1 (v : vmc) : vmc := set_pc v (u8_pc v).
Definition nx2 (v : vmc) : vmc := nx1 (nx1 v).

Lemma set_pc_set_pc24 : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros v a b. destruct v; reflexivity. Qed.

(** a nonzero int stays nonzero through the stepper's 64-bit mask *)
Lemma ib_land64_nzO : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** the flag's bit *)
Lemma ib_land1_01 : forall b, 0 <= b -> Z.land b 1 = 0 \/ Z.land b 1 = 1.
Proof.
  intros b Hb.
  assert (E : Z.land b 1 = b mod 2) by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; reflexivity).
  rewrite E. pose proof (Z.mod_pos_bound b 2 ltac:(lia)) as R. lia.
Qed.

(** memset (r2, F_memset.memset_spec) at literal arguments (11-15 P_libwrap.memset_specZ, restated) *)
Definition memset_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst c len : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(dst, dst + len)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' dst [CB (Z.to_nat len) (repeat (Z_to_bv 8 (c mod 256)) (Z.to_nat len))].

Lemma memset_specZ : forall (dst c len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (junk : list byte),
  0 <= dst < 2^64 -> 0 <= len < 2^64 -> dst + len <= 2^64 -> 0 <= c < 2^64 ->
  rw_cells psegs m dst [CB (Z.to_nat len) junk] -> mem_inv psegs m ->
  evt psegs (memset_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst c len m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_memset) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 L0 DL C0 DST MI.
  pose proof (F_memset.memset_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact DST| exact MI]|].
  cbv beta. intros ms' PO. unfold F_memset.memset_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in PO by lia. exact PO.
Qed.

(* ===================================================================== *)
(** ** + 0x8f4: the choice byte and the flag's byte, inline              *)
(* ===================================================================== *)
Lemma ib_s1 : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  (forall (m' : word -> option byte) (z10 z11 z12 : word),
     VAT psegs m' (SP + 520) (nx2 v) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (Z.land (u8_val v P) 7 + 8)) x9 z10 z11 z12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 (u8_val (nx1 v) P)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IB_J) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IB_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE PLO K.
  unfold P_IB_ENTRY, P_IB_J in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold nx2, nx1 in K.
  vat_open V.
  (* ld a0,536(sp) ; ld a1,552(sp) ; bgeu a0,a1 *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: { (* ===== no byte at all: wb = 8, the flag's byte 0, the cursor unchanged ===== *)
    br_t B1. clear B1.
    assert (EU0 : u8_val v P = 0)
      by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    assert (EP0 : u8_pc v = mv_pc v)
      by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    rewrite EU0, EP0 in K.
    assert (EU0' : u8_val (set_pc v (mv_pc v)) P = 0)
      by (unfold u8_val; cbn [mv_pc mv_frame_end set_pc];
          replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    assert (EP0' : u8_pc (set_pc v (mv_pc v)) = mv_pc v)
      by (unfold u8_pc; cbn [mv_pc mv_frame_end set_pc];
          replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    rewrite EU0', EP0', set_pc_set_pc24 in K. change (Z.land 0 7 + 8) with 8 in K.
    (* + 0x1664: li s0,8 ; bgeu a0,a1 (taken again) ; + 0x920: li s2,0 ; j + 0x1680 *)
    zstep. zstep. br_t B2. clear B2. zstep. zstep.
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
  (* ===== the choice byte, inline ===== *)
  br_f B1. clear B1.
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
  assert (EU : u8_val v P = bv_unsigned b)
    by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); exact ZB).
  assert (EPC : u8_pc v = mv_pc v + 1)
    by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
  rewrite EU, EPC in K.
  (* ld a2,520(sp) ; add a2,a2,a0 ; add a0,a0,1 ; sd a0,536(sp) *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
  (* lbu a2,0(a2) *)
  zstep. pose proof (bv_unsigned_in_range 8 b) as RB. unfold bv_modulus in RB. cbn in RB.
  (* and a2,a2,7 ; add s0,a2,8 ; bltu a0,a1 *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
  2: { (* ===== no second byte: the flag's byte 0 ===== *)
    br_f B2. clear B2.
    assert (EU1 : u8_val (set_pc v (mv_pc v + 1)) P = 0)
      by (unfold u8_val; cbn [mv_pc mv_frame_end set_pc];
          replace (mv_pc v + 1 <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    assert (EP1 : u8_pc (set_pc v (mv_pc v + 1)) = mv_pc v + 1)
      by (unfold u8_pc; cbn [mv_pc mv_frame_end set_pc];
          replace (mv_pc v + 1 <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    rewrite EU1, EP1, set_pc_set_pc24 in K.
    (* li s2,0 ; j + 0x1680 *)
    zstep. zstep.
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
  (* ===== the flag's byte, inline (+ 0x166c) ===== *)
  br_t B2. clear B2.
  destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  assert (EU1 : u8_val (set_pc v (mv_pc v + 1)) P = bv_unsigned b1)
    by (unfold u8_val; cbn [mv_pc mv_frame_end set_pc];
        replace (mv_pc v + 1 <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); exact ZB1).
  assert (EP1 : u8_pc (set_pc v (mv_pc v + 1)) = mv_pc v + 1 + 1)
    by (unfold u8_pc; cbn [mv_pc mv_frame_end set_pc];
        replace (mv_pc v + 1 <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
  rewrite EU1, EP1, set_pc_set_pc24 in K.
  (* ld a1,520(sp) ; add a2,a0,1 ; sd a2,536(sp) ; add a0,a1,a0 *)
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
  (* lbu s2,0(a0) *)
  zstep.
  replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in K by lia.
  eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** + 0x1680: the flag's reservoir ; the scratch pointers' NULL tests ; stage_bytes(V, sc_in, 8192, K_ZBUF) *)
(* ===================================================================== *)
Lemma ib_s2 : forall (Q : machine_state -> Prop) (SP Din Dwin b1 : Z) (y1 y2 : word) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < Din < 2^64 -> 0 < Dwin < 2^64 -> 0 <= b1 < 256 ->
  VAT psegs m (SP + 520) v -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  rw_cells psegs m AddrP.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SP + 520) (set_bits v (Z.shiftr b1 1) 7) -> mem_inv psegs m' ->
     munch [(SP + 520 + 576, SP + 520 + 584)] m m' -> wmono psegs m m' ->
     rw_cells psegs m' AddrP.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IB_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 Din)
                      (Z_to_bv 64 8192) (Z_to_bv 64 2) x14 x15 x16 x17
                      (Z_to_bv 64 b1) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_stage_bytes) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 b1) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IB_J) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DIN DWIN B1R V MI PRE PLO STC K.
  unfold P_IB_J, P_IB_RET_STAGE, PDSL_STATICS in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (munch_refl [(SP + 520 + 576, SP + 520 + 584)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* li a0,7 ; ld a1,8(s8) ; srl a2,s2,1 ; sw a2,1096(sp) ; sw a0,1100(sp) ; li s11,2 ; bnez a1 (taken) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. br_t B0. try clear B0.
  (* ld a0,32(s8) ; bnez a0 (taken) *)
  zstep. zstep. br_t B1. try clear B1.
  (* add a0,sp,520 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes *)
  zstep. zstep. zstep. zstep.
  eapply K; [vat_close; eassumption| eassumption| exact MU| exact WM| exact STC].
Qed.

(* ===================================================================== *)
(** ** + 0x16bc: back from stage_bytes (a0 = in_n) -> memset(&st, 0, 112) -> zalloc / zfree = the hooks (masked by
       fa_ready) -> inflateBackInit_(&st, wb, sc_win, version, 112)'s entry *)
(* ===================================================================== *)
(** the z_stream after dsl.c's memset and the two hook stores *)
Definition ib_fresh_cells : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook); C8 (Z_to_bv 64 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].

Lemma ib_s3 : forall (Q : machine_state -> Prop) (SP wb inn Din Dwin : Z) (y1 y2 : word) (zj : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= inn < 2^64 -> 0 <= wb < 2^64 ->
  mem_inv psegs m ->
  rw_cells psegs m (SP + 280) [CB 112 zj] ->
  rw_cells psegs m P_IB_FA_READY [CB 1 [Z_to_bv 8 1]] ->
  rw_cells psegs m AddrP.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
  (forall (m' : word -> option byte) (w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 : word),
     mem_inv psegs m' -> munch [(SP + 280, SP + 392)] m m' -> wmono psegs m m' ->
     rw_cells psegs m' (SP + 280) ib_fresh_cells ->
     rw_cells psegs m' P_IB_FA_READY [CB 1 [Z_to_bv 8 1]] ->
     rw_cells psegs m' AddrP.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IB_RET_INIT) (Z_to_bv 64 SP) x3 x4 w5 w6 w7 (Z_to_bv 64 wb) (Z_to_bv 64 inn)
                      (Z_to_bv 64 (SP + 280)) (Z_to_bv 64 wb) (Z_to_bv 64 Dwin) (Z_to_bv 64 P_IB_VERSION) (Z_to_bv 64 112)
                      w15 w16 w17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 w28 w29 w30 w31)
           F (Z_to_bv 64 AddrP.f_inflateBackInit_) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb) x9 (Z_to_bv 64 inn) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IB_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB INR WBR MI ZJ FA STC K.
  unfold P_IB_RET_STAGE, P_IB_RET_INIT, P_IB_VERSION, P_IB_FA_READY in *. unfold PDSL_STATICS in *.
  (* mv s1,a0 ; add a0,sp,280 ; li a2,112 ; li a1,0 ; jal memset *)
  zstep. zstep. zstep. zstep. zstep.
  eapply evt_cut; [eapply (memset_specZ (SP + 280) 0 112) with (F := F) (fc := fc) (m := m) (junk := zj); [lia| lia| lia| lia| exact ZJ| exact MI]|].
  cbv beta. intros ms1 PO1. unfold memset_postZ in PO1.
  destruct PO1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & Z1).
  replace (SP + 280 + 112) with (SP + 392) in MU1 by lia.
  change (0 mod 256) with 0 in Z1. change (Z.to_nat 112) with 112%nat in Z1.
  rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x16d0))) by (cbn; lia).
  assert (FA1 : rw_cells psegs m1 (addr! (AddrP.d_dsl_alloc_armed + 4)) [CB 1 [Z_to_bv 8 1]])
    by (eapply rw_cells_transport; [exact FA| exact MU1| exact WM1| cbn; lia]).
  assert (STC1 : rw_cells psegs m1 AddrP.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)])
    by (eapply rw_cells_transport; [exact STC| exact MU1| exact WM1| cbn; lia]).
  clear FA STC.
  (* the zeroed z_stream as the cells the two hook stores hit *)
  apply (rw_cells_split_CB psegs m1 (SP + 280) [] 112 _ [] [64; 8; 8; 8; 24]%nat) in Z1; [| reflexivity].
  cbn [mk_CB_cells app] in Z1.
  (* auipc ; auipc ; lbu a3,4(s8) ; ld a2,32(s8) ; add a0 ; add a1 ; neg a3 ; and a0 ; and a1 ; sd a0,344(sp) ; sd a1,352(sp) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* auipc a1 ; add a0,sp,280 ; add a3 (version) ; li a4,112 ; mv a1,s0 ; jal inflateBackInit_ *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  assert (ZF : rw_cells psegs m1 (SP + 280) ib_fresh_cells).
  { eapply (Stdio_pure.rw_cells_recast psegs); [exact Z1| cbn; repeat split; reflexivity| vm_compute; reflexivity| reflexivity]. }
  eapply (K m1 t0' t1' t2' a5' a6' a7' t3' t4' t5' t6'); [exact MI1| exact MU1| exact WM1| exact ZF| exact FA1| exact STC1].
Qed.

(* ===================================================================== *)
(** ** + 0x1714: back from inflateBackInit_ (a0 = rc). rc != 0: the init note's call. rc = 0 (+ 0x24a8): s6 := s10, the
       ib_ctx (in = sc_in, in_n, served = pre, the counters 0, h = s9), s10 := s3, next_in / avail_in = (sc_in, in_n) or
       (NULL, 0), and inflateBack(&st, ib_in, &c, ib_out, &c)'s entry *)
(* ===================================================================== *)
Definition ib_ctx0_cells (Din inn pre : Z) (hw : word) : list cell :=
  [C8 (Z_to_bv 64 Din); C4 (Z_to_bv 64 inn); C4 (Z_to_bv 64 pre); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 0); C8 hw].
Definition ib_zst_cells (nin ain : Z) (j1 : list byte) (S : Z) (j2 : list byte) : list cell :=
  [C8 (Z_to_bv 64 nin); C4 (Z_to_bv 64 ain); CB 44 j1; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook);
   C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 j2].

Lemma ib_s4 : forall (Q : machine_state -> Prop) (SP wb inn b1 pre rc Din Dwin S : Z) (y1 y2 : word) (cj j1 j2 : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= inn < 2^32 -> 0 <= b1 < 256 -> Z.land b1 1 = pre -> (pre = 0 \/ pre = 1) ->
  -2^31 <= rc < 2^31 -> 0 <= wb < 2^64 -> 0 <= Din < 2^64 -> length j1 = 56%nat ->
  mem_inv psegs m ->
  rw_cells psegs m AddrP.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
  (* rc != 0: dsl_note(V, "inf_back init wb=%d rc=%d\n", wb, rc) *)
  (rc <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IB_RET_NOTE0) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb) (Z_to_bv 64 inn)
                      (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_FMT_IB_INIT) (Z_to_bv 64 wb) (Z_to_bv 64 rc) x14 x15 x16 x17
                      (Z_to_bv 64 b1) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs))) ->
  (* rc = 0: the ctx and the z_stream's next_in / avail_in, then inflateBack *)
  (rc = 0 -> rw_cells psegs m (SP + 1168) [CB 48 cj]) ->
  (rc = 0 -> rw_cells psegs m (SP + 280) [CB 56 j1; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 AddrP.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrP.f_fa_zfree_hook);
                                          C8 (Z_to_bv 64 0); CB 24 j2]) ->
  (rc = 0 ->
     forall (m' : word -> option byte),
       mem_inv psegs m' -> munch [(SP + 280, SP + 392); (SP + 1168, SP + 1216)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (SP + 1168) (ib_ctx0_cells Din inn pre x25) ->
       rw_cells psegs m' (SP + 280) (ib_zst_cells (if pre =? 1 then Din else 0) (if pre =? 1 then inn else 0) (firstn 44 (skipn 4 (skipn 8 j1))) S j2) ->
       rw_cells psegs m' AddrP.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
       evt psegs Q (MS (mkR (Z_to_bv 64 P_IB_RET_BACK) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb) (Z_to_bv 64 inn)
                        (Z_to_bv 64 (SP + 280)) (Z_to_bv 64 AddrP.f_ib_in) (Z_to_bv 64 (SP + 1168)) (Z_to_bv 64 AddrP.f_ib_out)
                        (Z_to_bv 64 (SP + 1168)) x15 x16 x17
                        (Z_to_bv 64 pre) x19 x20 x21 x26 x23 (Z_to_bv 64 PDSL_STATICS) x25 x19 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrP.f_inflateBack) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 wb) (Z_to_bv 64 inn) (Z_to_bv 64 rc) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 b1) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IB_RET_INIT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB INR B1R EPRE PRE RCR WBR DIN LJ1 MI STC KF CTX0 ZST0 KS.
  unfold P_IB_RET_INIT, P_IB_RET_NOTE0, P_IB_RET_BACK, P_FMT_IB_INIT in *. unfold PDSL_STATICS in *.
  zstep.   (* beqz a0 *)
  destruct (Z.eq_dec rc 0) as [RZ|RNZ].
  - subst rc. br_t B0. clear B0.
    specialize (KS eq_refl). specialize (CTX0 eq_refl). specialize (ZST0 eq_refl).
    pose proof (munch_refl [(SP + 280, SP + 392); (SP + 1168, SP + 1216)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    apply (rw_cells_split_CB psegs m (SP + 1168) [] 48 _ [] [8; 8; 8; 8; 8; 8]%nat) in CTX0; [| reflexivity]. cbn [mk_CB_cells app] in CTX0.
    apply (rw_cells_split_CB psegs m (SP + 280) [] 56 _ _ [8; 4; 44]%nat) in ZST0; [| reflexivity]. cbn [mk_CB_cells app] in ZST0.
    (* mv s6,s10 ; and s2,s2,1 *)
    zstep. zstep. rewrite EPRE.
    (* ld a0,8(s8) ; add a1,sp,1176 ; sd zero,0(a1) ; sd zero,8(a1) ; sd zero,16(a1) ; sd zero,24(a1) ; sd a0,1168(sp) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    name_mem mc.
    lazymatch type of CTX0 with rw_cells _ _ _ [_; _; _; _; _; CB 8 ?c5] =>
      assert (CTX1 : rw_cells psegs mc (SP + 1168) [C8 (Z_to_bv 64 Din); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
                                                    C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 8 c5])
        by (eapply (Stdio_pure.rw_cells_recast psegs); [exact CTX0| | reflexivity| reflexivity];
            pose proof CTX0 as [[CW _] _]; cbn in CW |- *; tauto)
    end.
    clear CTX0.
    (* sw s1,1176(sp) ; sd s9,1208(sp) ; mv s10,s3 ; bnez s2 *)
    zstep. zstep. zstep. zstep.
    destruct PRE as [-> | ->].
    + (* prefeed = 0: next_in = NULL, avail_in = 0 *)
      br_f B1. clear B1.
      zstep. zstep. zstep.   (* li a0,0 ; li a1,0 ; j + 0x2ba4 *)
      zstep. zstep.   (* sd a0,280(sp) ; sw a1,288(sp) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      name_mem mf.
      eapply (KS mf); [exact MI| exact MU| exact WM| exact CTX1| exact ZST0| exact STC].
    + (* prefeed = 1: served = 1, next_in = sc_in, avail_in = in_n *)
      br_t B1. clear B1.
      zstep. zstep. zstep.   (* li a1,1 ; sw a1,1180(sp) ; mv a1,s1 *)
      zstep. zstep.   (* sd a0,280(sp) ; sw a1,288(sp) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      name_mem mf.
      eapply (KS mf); [exact MI| exact MU| exact WM| exact CTX1| exact ZST0| exact STC].
  - lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:B0 end.
    + exfalso. zify_cond B0. apply (ib_land64_nzO rc); [lia| exact RNZ| exact B0].
    + zify_cond B0. clear B0.
      (* mv a3,a0 ; auipc ; add a1 (fmt) ; add a0,sp,520 ; mv a2,s0 ; jal dsl_note *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      apply KF. exact RNZ.
Qed.

(* ===================================================================== *)
(** ** + 0x1730: back from the init failure's note: s11 := 1 (DSL_LIBERR) -> the accounting tail *)
(* ===================================================================== *)
Lemma ib_s4f : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 1) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IB_RET_NOTE0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_IB_RET_NOTE0, P_ACCT in *.
  (* li s11,1 ; j + 0x3acc *)
  zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x2bcc: back from inflateBack (a0 = rc) -> s3 := rc -> inflateBackEnd(&st)'s entry *)
(* ===================================================================== *)
Lemma ib_s5 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IB_RET_END) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                   (Z_to_bv 64 (SP + 280)) x11 x12 x13 x14 x15 x16 x17
                   x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_inflateBackEnd) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IB_RET_BACK) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_IB_RET_BACK, P_IB_RET_END in *.
  (* mv s3,a0 ; add a0,sp,280 ; jal inflateBackEnd *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x2bd8: back from inflateBackEnd (a0 = end) -> dsl_note(V, "inf_back wb=%d in=%lu pre=%d rc=%d end=%d\n", ..) *)
(* ===================================================================== *)
Lemma ib_s6 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IB_RET_NOTE1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                   (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_FMT_IB_WB) x8 x9 x18 x19 x10 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IB_RET_END) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_IB_RET_END, P_IB_RET_NOTE1, P_FMT_IB_WB in *.
  (* mv a6,a0 ; auipc ; add a1 (fmt) ; add a0,sp,520 ; mv a2,s0 ; mv a3,s1 ; mv a4,s2 ; mv a5,s3 ; jal dsl_note *)
  do 9 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x2bfc: back from the first note -> the ctx's total / calls / stopped / h ->
       dsl_note(V, "  outn=%lu calls=%lu stopped=%d h=%016llx\n", ..) *)
(* ===================================================================== *)
Lemma ib_s7 : forall (Q : machine_state -> Prop) (SP c0 c1 c2 tot cal sto h : Z) (pad : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> -2^31 <= sto < 2^31 ->
  rw_cells psegs m (SP + 1168) [C8 (Z_to_bv 64 c0); C4 (Z_to_bv 64 c1); C4 (Z_to_bv 64 c2); C8 (Z_to_bv 64 tot); C8 (Z_to_bv 64 cal);
                                C4 (Z_to_bv 64 sto); C4 pad; C8 (Z_to_bv 64 h)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IB_RET_NOTE2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                   (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_FMT_IB_OUTN) (Z_to_bv 64 tot) (Z_to_bv 64 cal) (Z_to_bv 64 sto) (Z_to_bv 64 h) x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IB_RET_NOTE1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB STO CTX K. unfold P_IB_RET_NOTE1, P_IB_RET_NOTE2, P_FMT_IB_OUTN in *.
  (* ld a2,1184(sp) ; ld a3,1192(sp) ; lw a4,1200(sp) ; ld a5,1208(sp) ; auipc ; add a1 (fmt) ; add a0,sp,520 ; jal dsl_note *)
  do 8 zstep.
  rewrite (sx32_small sto) by exact STO.
  exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x2c1c: back from the second note: s11 := (rc != Z_STREAM_END) ; s3 := s10 (the op) ; s10 := s6 (cfg_len) ;
       s6 := 208(sp) (pk_cfg, RULING R6) -> the accounting tail *)
(* ===================================================================== *)
Lemma ib_s8 : forall (Q : machine_state -> Prop) (SP rc cw : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> -2^31 <= rc < 2^31 ->
  rw_cells psegs m (SP + 208) [C8 (Z_to_bv 64 cw)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x26 x20 x21 (Z_to_bv 64 cw) x23 x24 x25 x22 (Z_to_bv 64 (if rc =? 1 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 rc) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IB_RET_NOTE2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC CW K. unfold P_IB_RET_NOTE2, P_ACCT in *.
  (* add s3,s3,-1 ; snez s11,s3 ; mv s3,s10 ; mv s10,s6 ; ld s6,208(sp) ; j + 0x3acc *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  replace (Z.b2z (0 <? Z.land (rc + -1) 18446744073709551615)) with (if rc =? 1 then 0 else 1); [exact K|].
  destruct (Z.eqb_spec rc 1) as [->|NE]; [reflexivity|].
  assert (P : 0 < Z.land (rc + -1) 18446744073709551615).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    destruct (Z.lt_ge_cases (rc + -1) 0).
    - rewrite <- (Z.mod_add (rc + -1) 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  apply Z.ltb_lt in P. rewrite P. reflexivity.
Qed.
