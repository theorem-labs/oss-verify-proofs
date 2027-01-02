(*                       (api r2         , PLAIN pin            , lps         ): D17b/DP/Tr2/PSpFrame.v = the r2 FRAME of
   target_run. Made from D17b/DP/Sp/PSpFrame.v (the 11-15 frame) by                         the image-constant block, the
   constant band (const_cells / PCONSTS) and the loop register file (plregs) are NEW for r2 (read off the r2 prologue,
   repeat head and spine); every lemma below them is the 11-15 text unchanged.
   r2 frame (1328): scratch [SPF, +80); band A [SPF+80, +264) = 23 words, two spine flags (any_failed @88, rep @216;
   r2 has no status word: it returns any_failed ? 3 : 0); op spill slot @264; FNV prime @272; line buffer @280 (240);
   V @520 (648); locals [SPF+1168, +1224); saves [SPF+1224, +1328).
   r2 loop register file: s4 = SPF+712 (&V.h[0]), s5 = 1, s6 = cfg, s7 = SPF+1096 (&V.h[16]), s8 = statics, s9 = FNV
   basis, s10 = cfg_len, s11 = 255 (lregsP). The 11-15 file had s4 = prime, s5 = SPF+728, s6 = statics, s7 = SPF+1112,
   s8 = 1, s9 = basis, s10 free. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Export USpTac.      (* the image-free branch tactics, shared *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg StdioFiles.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** ** Image constants (r2 plain image, through D17b.DP.AddrP) *)
Definition P_TARGET_RUN : Z := AddrP.f_target_run.
Definition P_TR_FRAME : Z := 1328.
Definition P_BAND_OFF : Z := 80.               (** band A = 23 words [SPF+80, SPF+264) *)
Definition P_HN_OFF : Z := 264.                (** the arms' op spill word *)
Definition P_PRIME_OFF : Z := 272.             (** band B = the FNV prime *)
Definition P_S_OFF : Z := 280.                 (** dsl_ser S / line[240] *)
Definition P_V_OFF : Z := 520.                 (** V = SPF + 520 *)
Definition P_VH_OFF : Z := 712.                (** &V.h[0] = V + 192 (s4) *)
Definition P_VH_END : Z := 1096.               (** &V.h[16] = V + 576 (s7) *)
Definition P_LOCALS_OFF : Z := 1168.           (** 56 bytes of arm locals between V and the saves *)
Definition P_SAVES_OFF : Z := 1224.
Definition P_RNG_XOR_A : Z := AddrP.a_target_run_1.          Definition P_RNG_XOR : Z := 11400714819323198485.
Definition P_FNV_BASIS_A : Z := AddrP.a_target_run_2.        Definition P_FNV_BASIS : Z := 1469598103934665603.
Definition P_FNV_PRIME : Z := 1099511628211.
Definition P_OP_TABLE : Z := AddrP.a_target_run_5.           (** 35 words; index = raw mod 28, so words 0..27 = P_ARM_ENTRY k *)
Definition P_VOP_TABLE : Z := AddrP.a_target_run_12.         (** 7 words: P_VOP_ENTRY 0..6 *)
Definition P_IHDR : Z := AddrP.d_ihdr.                       (** = PDSL_STATICS + 40 *)
(** the arm premise boundary: entry = jump-table target, exit = the [li s11,255] in front of the join *)
Definition P_ARM_ENTRIES : list Z :=
  [(addr! (AddrP.f_target_run + 0x450)); (addr! (AddrP.f_target_run + 0xae0)); (addr! (AddrP.f_target_run + 0x928)); (addr! (AddrP.f_target_run + 0xa0c)); (addr! (AddrP.f_target_run + 0x750)); (addr! (AddrP.f_target_run + 0xc54)); (addr! (AddrP.f_target_run + 0xd50));
   (addr! (AddrP.f_target_run + 0xa74)); (addr! (AddrP.f_target_run + 0xf30)); (addr! (AddrP.f_target_run + 0x87c)); (addr! (AddrP.f_target_run + 0xeb0)); (addr! (AddrP.f_target_run + 0x704)); (addr! (AddrP.f_target_run + 0x7c4)); (addr! (AddrP.f_target_run + 0xcf0));
   (addr! (AddrP.f_target_run + 0x6dc)); (addr! (AddrP.f_target_run + 0x98c)); (addr! (AddrP.f_target_run + 0x65c)); (addr! (AddrP.f_target_run + 0xb2c)); (addr! (AddrP.f_target_run + 0xdcc)); (addr! (AddrP.f_target_run + 0x1054)); (addr! (AddrP.f_target_run + 0xbbc));
   (addr! (AddrP.f_target_run + 0xcac)); (addr! (AddrP.f_target_run + 0xfbc)); (addr! (AddrP.f_target_run + 0x10ac)); (addr! (AddrP.f_target_run + 0x8f4)); (addr! (AddrP.f_target_run + 0x8d0)); (addr! (AddrP.f_target_run + 0x1170)); (addr! (AddrP.f_target_run + 0x638))].
Definition P_ARM_ENTRY (k : N) : Z := nth (N.to_nat k) P_ARM_ENTRIES 0.
Definition P_VOP_ENTRIES : list Z :=
  [(addr! (AddrP.f_target_run + 0x61c)); (addr! (AddrP.f_target_run + 0x1ef8)); (addr! (AddrP.f_target_run + 0x1ec8)); (addr! (AddrP.f_target_run + 0x1ed8));
   (addr! (AddrP.f_target_run + 0x1eb4)); (addr! (AddrP.f_target_run + 0x1f10)); (addr! (AddrP.f_target_run + 0x1f28))].
Definition P_VOP_ENTRY (k : N) : Z := nth (N.to_nat k) P_VOP_ENTRIES 0.
Definition P_ARM_EXIT : Z := (addr! (AddrP.f_target_run + 0x3b2c)).
Definition P_JOIN : Z := (addr! (AddrP.f_target_run + 0x3b30)).
Definition P_LOOP_HEAD : Z := (addr! (AddrP.f_target_run + 0x39c)).
Definition P_UNREACHED : Z := (addr! (AddrP.f_target_run + 0x3c00)).
Definition P_REPEAT_HEAD : Z := (addr! (AddrP.f_target_run + 0x1a0)).
Definition P_ACCT : Z := (addr! (AddrP.f_target_run + 0x3acc)).   (** the shared accounting tail (27 arms) *)
Definition P_DSL_FRAME_HDR : Z := AddrP.f_dsl_frame_hdr.   Definition P_DSL_HCLEAR : Z := AddrP.f_dsl_hclear.   Definition P_DSL_VNOTE : Z := AddrP.f_dsl_vnote.
Definition P_DSL_U64 : Z := AddrP.f_dsl_vop_u64.         Definition P_DSL_SERIALIZE : Z := AddrP.f_dsl_serialize. Definition P_DSL_U16 : Z := AddrP.f_dsl_u16.
(** format / literal strings (rodata) the spine passes to dsl_vnote / snprintf (mapped by content) *)
Definition P_FMT_SHORT : Z := AddrP.a_target_run_4.   Definition P_FMT_SNAP : Z := AddrP.a_target_run_8.   Definition P_FMT_SNAP_SLOT_NONE : Z := AddrP.a_target_run_9.
Definition P_FMT_SNAP_SLOT : Z := AddrP.a_target_run_10. Definition P_FMT_ALLOCS : Z := AddrP.a_target_run_11. Definition P_FMT_UNREACHED : Z := AddrP.a_target_run_92.
Definition P_FMT_SUMMARY : Z := AddrP.a_target_run_93. Definition P_STR_ZLIB : Z := AddrP.a_target_run_94.
(** the cut points of the spine walk (r2 offsets) *)
Definition P_AEF_EXTEND : Z := AddrP.f_tramp_alloc_extend. Definition P_FREE : Z := AddrP.f_free.
Definition P_T1_ENTRY : Z := (addr! (AddrP.f_target_run + 0xa0)).   (** ra of the prologue [jal tramp_alloc_extend] *)
Definition P_Z1 : Z := (addr! (AddrP.f_target_run + 0x210)).
Definition P_Z2 : Z := (addr! (AddrP.f_target_run + 0x270)).
Definition P_Z3 : Z := (addr! (AddrP.f_target_run + 0x2cc)).
Definition P_Z4 : Z := (addr! (AddrP.f_target_run + 0x32c)).
Definition P_LH0 : Z := (addr! (AddrP.f_target_run + 0x384)).
Definition P_CALL_HDR : Z := (addr! (AddrP.f_target_run + 0x3ac)).
Definition P_HDR_RA : Z := (addr! (AddrP.f_target_run + 0x3b4)).    (** ra of the loop head's [jal dsl_frame_hdr] *)
Definition P_VOP_HEAD : Z := (addr! (AddrP.f_target_run + 0x3c8)).
Definition P_DISPATCH : Z := (addr! (AddrP.f_target_run + 0x400)).
Definition P_U0_BODY : Z := (addr! (AddrP.f_target_run + 0x3c0c)).
Definition P_U0_T98 : Z := (addr! (AddrP.f_target_run + 0x3c40)).
Definition P_U0_TAIL : Z := (addr! (AddrP.f_target_run + 0x3c4c)).
Definition P_TD_HEAD : Z := (addr! (AddrP.f_target_run + 0x3c84)).
Definition P_TD_OHEAD : Z := (addr! (AddrP.f_target_run + 0x3c88)).
Definition P_TD_ISTEP : Z := (addr! (AddrP.f_target_run + 0x3c94)).
Definition P_TD_ITAIL : Z := (addr! (AddrP.f_target_run + 0x3ca8)).
Definition P_TD_OTAIL : Z := (addr! (AddrP.f_target_run + 0x3cb4)).
Definition P_TD2_STEP : Z := (addr! (AddrP.f_target_run + 0x3cc0)).
Definition P_TD2_TAIL : Z := (addr! (AddrP.f_target_run + 0x3ccc)).
Definition P_E0a : Z := (addr! (AddrP.f_target_run + 0x3cd4)).
Definition P_E0 : Z := (addr! (AddrP.f_target_run + 0x3cf4)).
Definition P_E0_BODY : Z := (addr! (AddrP.f_target_run + 0x3d04)).
Definition P_E0_TAIL : Z := (addr! (AddrP.f_target_run + 0x3d0c)).
Definition P_S0 : Z := (addr! (AddrP.f_target_run + 0x3d14)).
Definition P_RE : Z := (addr! (AddrP.f_target_run + 0x3d9c)).
Definition P_X : Z := (addr! (AddrP.f_target_run + 0x3dbc)).

(* [comment removed for export] *)
Definition cfg_repeats (c0 : Z) : Z := Z.land c0 3 + 1.
Definition cfg_terse (c0 : Z) : Z := Z.land (Z.shiftr c0 2) 1.
Definition cfg_scale2 (c0 : Z) : Z := Z.land (Z.shiftr c0 2) 6.        (** = 2 * scale *)
Definition cfg_step_max (c0 : Z) : Z := Z.shiftl 1024 (cfg_scale2 c0).

Lemma cfg_repeats_range : forall c0, 0 <= c0 < 256 -> 1 <= cfg_repeats c0 <= 4.
Proof.
  intros c0 H. pose proof (byte_cases (fun c => (1 <=? cfg_repeats c) && (cfg_repeats c <=? 4))%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply andb_prop in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
Qed.
Lemma cfg_terse_range : forall c0, 0 <= c0 < 256 -> cfg_terse c0 = 0 \/ cfg_terse c0 = 1.
Proof.
  intros c0 H. pose proof (byte_cases (fun c => (cfg_terse c =? 0) || (cfg_terse c =? 1))%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Bool.orb_prop in E. destruct E as [E|E]; apply Z.eqb_eq in E; lia.
Qed.
Lemma cfg_scale2_cases : forall c0, 0 <= c0 < 256 -> cfg_scale2 c0 = 0 \/ cfg_scale2 c0 = 2 \/ cfg_scale2 c0 = 4 \/ cfg_scale2 c0 = 6.
Proof.
  intros c0 H. pose proof (byte_cases (fun c => (cfg_scale2 c =? 0) || (cfg_scale2 c =? 2) || (cfg_scale2 c =? 4) || (cfg_scale2 c =? 6))%bool
                ltac:(vm_compute; reflexivity) c0 H) as E.
  repeat (apply Bool.orb_prop in E; destruct E as [E|E]); apply Z.eqb_eq in E; lia.
Qed.
Lemma cfg_step_max_val : forall c0, 0 <= c0 < 256 -> cfg_step_max c0 = 1024 * 2 ^ (cfg_scale2 c0) /\ 1024 <= cfg_step_max c0 <= 65536.
Proof.
  intros c0 H. unfold cfg_step_max. pose proof (cfg_scale2_cases c0 H) as C.
  rewrite Z.shiftl_mul_pow2 by lia. split; [reflexivity|].
  destruct C as [E|[E|[E|E]]]; rewrite E; cbn; lia.
Qed.

(** ** The constant band of r2.  Band A [SPF+80, SPF+264): 23 C8 words; band B: the FNV prime at SPF+272.  [pconst] = the per-run
    inputs it depends on; the two spine-owned flags (any_failed @88, rep @216) are separate arguments because the repeat loop
    writes them.  (r2 has no status word: the 11-15 band's @112 status is gone.) *)
Record pconst : Type := PCONST {
  pk_c0 : Z;        (** config[0] (0 when config_len = 0) *)
  pk_cfg : Z;       (** config pointer (a0) *)
  pk_cfg_len : Z;   (** config_len (a1) *)
  pk_pay : Z;       (** payload pointer (a2) *)
  pk_pay_len : Z;   (** payload_len (a3) *)
  pk_seed : Z }.    (** rng seed = P_RNG_XOR ^ config[1] (config_len >= 2) else P_RNG_XOR *)

(** the inlined dsl_zalloc live-cap constants: [live + ZCAP_sz <u ZCAP_CMP] <=> live + sz + 16 > 4 MiB (sign-extended 32-bit immediates) *)
Definition ZCAP_4010 : Z := 0xffffffffffc0400f.  Definition ZCAP_2010 : Z := 0xffffffffffc0200f.
Definition ZCAP_80 : Z := 0xffffffffffc0007f.    Definition ZCAP_8010 : Z := 0xffffffffffc0800f.  Definition ZCAP_CMP : Z := 0xffffffffffbfffff.

Definition const_cells (k : pconst) (any_failed rep : Z) : list cell :=
  [C8 (Z_to_bv 64 (pk_cfg_len k)); C8 (Z_to_bv 64 any_failed); C8 (Z_to_bv 64 RSTDOUT);
   C8 (Z_to_bv 64 ZCAP_4010); C8 (Z_to_bv 64 ZCAP_2010); C8 (Z_to_bv 64 0x2010); C8 (Z_to_bv 64 0x4010); C8 (Z_to_bv 64 0x8010);
   C8 (Z_to_bv 64 (cfg_step_max (pk_c0 k))); C8 (Z_to_bv 64 (cfg_terse (pk_c0 k))); C8 (Z_to_bv 64 (cfg_repeats (pk_c0 k)));
   C8 (Z_to_bv 64 (pk_pay k)); C8 (Z_to_bv 64 (pk_pay_len k)); C8 (Z_to_bv 64 (pk_seed k)); C8 (Z_to_bv 64 (Z.land (pk_c0 k) 3));
   C8 (Z_to_bv 64 ZCAP_80); C8 (Z_to_bv 64 (pk_cfg k)); C8 (Z_to_bv 64 rep); C8 (Z_to_bv 64 P_IHDR); C8 (Z_to_bv 64 ZCAP_8010);
   C8 (Z_to_bv 64 P_FMT_SHORT); C8 (Z_to_bv 64 ZCAP_CMP); C8 (Z_to_bv 64 PDSL_STATICS)].

Lemma const_cells_size : forall k a r, cells_size (const_cells k a r) = 184%nat. Proof. reflexivity. Qed.

Definition PCONSTS (m : word -> option byte) (SPF : Z) (k : pconst) (any_failed rep : Z) : Prop :=
  rw_cells psegs m (SPF + P_BAND_OFF) (const_cells k any_failed rep)
  /\ rw_cells psegs m (SPF + P_PRIME_OFF) [C8 (Z_to_bv 64 P_FNV_PRIME)].

(** the saved registers [SPF+1224, SPF+1328): s11 s10 .. s0 ra in ascending address order *)
Definition saves_cells (x27 x26 x25 x24 x23 x22 x21 x20 x19 x18 x9 x8 x1 : word) : list cell :=
  [C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** the dsl_ser S struct at the head of the line buffer: h, n, truncated (int), then the rest of line[240] *)
Definition ser_cells (h n t : Z) (rest : list byte) : list cell := [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 n); C4 (Z_to_bv 64 t); CB 220 rest].

(** dsl.c's statics block at PDSL_STATICS (88 bytes): dsl_alloc_armed (byte), pad, fa_ready (byte), pad, sc_in, sc_out, sc_dict, sc_win, ihdr (48 bytes) *)
Definition statics_cells (armed fa_ready : Z) (pad1 pad2 : list byte) (sc_in sc_out sc_dict sc_win : Z) (ihdr : list byte) : list cell :=
  [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 fa_ready); CB 3 pad2;
   C8 (Z_to_bv 64 sc_in); C8 (Z_to_bv 64 sc_out); C8 (Z_to_bv 64 sc_dict); C8 (Z_to_bv 64 sc_win); CB 48 ihdr].

(** ** The loop register file of target_run on r2 P: s4..s10 in place (the seven values every arm receives and hands back), the rest
    parameters.  mkR order: ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 *)
Definition plregs (SPF cfg cfg_len : Z) (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      (Z_to_bv 64 (SPF + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 cfg) (Z_to_bv 64 (SPF + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS)
      (Z_to_bv 64 cfg_len) x27 x28 x29 x30 x31.

(* [comment removed for export]
 *)
Definition acct_digest (d op rc : Z) : Z :=
  (Z.lxor ((Z.lxor d op * P_FNV_PRIME) mod 18446744073709551616) rc * P_FNV_PRIME) mod 18446744073709551616.

Definition acct_vmc (v : vmc) (op rc : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v)
      (if rc =? 0 then mv_n_ok v + 1 else mv_n_ok v)
      (if rc =? 1 then mv_n_liberr v + 1 else mv_n_liberr v)
      (if (rc =? 0) || (rc =? 1) then mv_n_skip v else mv_n_skip v + 1)%bool
      (if rc =? 1 then 1 else mv_saw_liberr v)
      rc (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (acct_digest (mv_digest v) op rc) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

Lemma acct_digest_range : forall d op rc, 0 <= acct_digest d op rc < 2^64.
Proof. intros. unfold acct_digest. change (2^64) with 18446744073709551616. apply Z.mod_pos_bound. lia. Qed.

Lemma acct_wf : forall v op rc, vmc_wf v -> 0 <= rc <= 2 ->
  mv_n_ok v + 1 < 2^64 -> mv_n_liberr v + 1 < 2^64 -> mv_n_skip v + 1 < 2^64 -> vmc_wf (acct_vmc v op rc).
Proof.
  intros v op rc WF RC B1 B2 B3. pose proof (acct_digest_range (mv_digest v) op rc).
  destruct WF; split; cbn; try assumption; unfold zu64, zi31 in *;
    destruct (Z.eqb_spec rc 0); destruct (Z.eqb_spec rc 1); cbn; lia.
Qed.

(** "digest with last_rc/digest already stored, before the counter": what the rc-specialised tails establish on their way *)
Definition set_digest_rc (v : vmc) (dg rc : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) rc (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) dg (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

(* [comment removed for export] *)
Lemma Z_to_le_bytes_to_Z : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R.
  pose proof (bytes_le_to_Z_nonneg bs) as N.
  rewrite lor_shiftl8_add by lia. f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 8) with 256. replace (bv_unsigned b + 256 * bytes_le_to_Z bs) with (bv_unsigned b + bytes_le_to_Z bs * 256) by lia.
    rewrite Z.mod_add, Z.mod_small by lia. reflexivity.
  - rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256.
    replace ((bv_unsigned b + 256 * bytes_le_to_Z bs) / 256) with (bytes_le_to_Z bs) by (Z.div_mod_to_equations; nia). exact IH.
Qed.

Definition zjunk (bs : list byte) : Z := bytes_le_to_Z bs.

Lemma zjunk_range : forall bs, length bs = 8%nat -> 0 <= zjunk bs < 2^64.
Proof.
  intros bs L. unfold zjunk. pose proof (bytes_le_to_Z_nonneg bs) as N.
  rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
  rewrite length_map, L in R. cbn in R. lia.
Qed.

Lemma junk8_C8 : forall bs : list byte, length bs = 8%nat -> cells_bytes [C8 (Z_to_bv 64 (zjunk bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. unfold le8, word_to_le_bytes. rewrite app_nil_r.
  pose proof (zjunk_range bs L) as R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.

Fixpoint zcells (zs : list Z) : list cell := match zs with [] => [] | z :: zs' => C8 (Z_to_bv 64 z) :: zcells zs' end.
Fixpoint zjunks (k : nat) (bs : list byte) : list Z :=
  match k with O => [] | S k' => zjunk (firstn 8 bs) :: zjunks k' (skipn 8 bs) end.

Lemma zjunks_length : forall k bs, length (zjunks k bs) = k.
Proof. induction k; intros bs; cbn; [reflexivity| rewrite IHk; reflexivity]. Qed.
Lemma zcells_size : forall zs, cells_size (zcells zs) = (8 * length zs)%nat.
Proof. induction zs; cbn; [reflexivity| rewrite IHzs; lia]. Qed.
Lemma zcells_bytes_junks : forall k bs, length bs = (8 * k)%nat -> cells_bytes (zcells (zjunks k bs)) = bs.
Proof.
  induction k as [|k IH]; intros bs L.
  - destruct bs; [reflexivity| cbn in L; lia].
  - cbn [zjunks zcells cells_bytes]. pose proof (junk8_C8 (firstn 8 bs) ltac:(rewrite length_firstn; lia)) as E.
    cbn [cells_bytes] in E. rewrite app_nil_r in E. rewrite E, IH by (rewrite length_skipn; lia). apply firstn_skipn.
Qed.
Lemma zcells_wf : forall zs, cells_wf (zcells zs).
Proof. induction zs; cbn; [exact I| split; [exact I| exact IHzs]]. Qed.

Lemma rw_cells_cb_words : forall m A pre k junk post,
  rw_cells psegs m A (pre ++ CB (8 * k) junk :: post) ->
  rw_cells psegs m A (pre ++ zcells (zjunks k junk) ++ post).
Proof.
  intros m A pre k junk post H.
  assert (L : length junk = (8 * k)%nat).
  { destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [_ [W _]]. exact W. }
  eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
    apply cells_wf_app. split; [exact W1|]. apply cells_wf_app. split; [apply zcells_wf| exact W2].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite zcells_bytes_junks by exact L. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. rewrite zcells_size, zjunks_length. lia.
Qed.

(** the 12 scratch words [SPF, SPF+96) *)
Definition scr_cells (zs : list Z) : list cell := zcells zs.

(** ** The memset'ed V region (repeat head: memset(&V.pc, 0, 632) leaves prog/prog_len = 16 junk bytes, everything else zero) *)
Lemma le8_zero : le8 (Z_to_bv 64 0) = repeat (Z_to_bv 8 0) 8. Proof. vm_compute. reflexivity. Qed.
Lemma le4_zero : le4 (Z_to_bv 64 0) = repeat (Z_to_bv 8 0) 4. Proof. vm_compute. reflexivity. Qed.
Lemma repeat_app_head : forall {A} (x : A) n m l, repeat x n ++ (repeat x m ++ l) = repeat x (n + m) ++ l.
Proof. intros. rewrite repeat_app, app_assoc. reflexivity. Qed.

Lemma vzero_bytes : forall p q scr, length scr = 64%nat ->
  cells_bytes (vcells (vzero_tail p q scr)) = le8 (Z_to_bv 64 p) ++ le8 (Z_to_bv 64 q) ++ repeat (Z_to_bv 8 0) 568 ++ scr.
Proof.
  intros p q scr L. unfold vcells, vcells_lo, vcells_hi, vzero_tail, hbytes. cbn [cells_bytes cbytes app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len
    mv_repeats mv_terse mv_step_max mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed
    mv_alloc_base mv_out_bytes mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch].
  rewrite hcells_zero_bytes, !le8_zero, !le4_zero. rewrite !repeat_app_head, app_nil_r. reflexivity.
Qed.

Lemma vzero_recast : forall m A j0,
  rw_cells psegs m A [CB 16 j0; CB 632 (repeat (Z_to_bv 8 0) 632)] ->
  VAT psegs m A (vzero_tail (zjunk (firstn 8 j0)) (zjunk (skipn 8 j0)) (repeat (Z_to_bv 8 0) 64)).
Proof.
  intros m A j0 H.
  assert (L0 : length j0 = 16%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  unfold VAT. eapply rw_cells_recast; [exact H| apply vcells_wf; [reflexivity| apply repeat_length]| | reflexivity].
  rewrite vzero_bytes by apply repeat_length. cbn [cells_bytes cbytes app]. rewrite app_nil_r.
  pose proof (junk8_C8 (firstn 8 j0) ltac:(rewrite length_firstn; lia)) as E1. cbn [cells_bytes cbytes] in E1. rewrite app_nil_r in E1.
  pose proof (junk8_C8 (skipn 8 j0) ltac:(rewrite length_skipn; lia)) as E2. cbn [cells_bytes cbytes] in E2. rewrite app_nil_r in E2.
  rewrite E1, E2. rewrite app_assoc, (firstn_skipn 8 j0). rewrite <- repeat_app. reflexivity.
Qed.
