(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]












 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import F_memset F_memcpy Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_snfile F_vsnprintf F_snprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg Stdio_kit2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* ================================================================= *)
(** ** static (read-only image) format and %s strings *)
(* ================================================================= *)
Definition fmt_static (A : Z) (fmt : list Z) : bool :=
  ro_bytes_b psegs A (zb fmt) && (65536 <=? A) && (A + zlength fmt <=? STATIC_SPLIT)
  && forallb (fun c => (0 <=? c) && (c <? 256)) fmt && pass1_ok fmt.

(** the alignment slack [strnlen]/[memchr] may read past the NUL: up to the next multiple of 8 *)
Definition str_pad (a : Z) (s : list Z) : Z := (- (a + zlength s + 1)) mod 8.

Definition str_static (a : Z) (s : list Z) : bool :=
  match image_bytes psegs (a + zlength s + 1) (Z.to_nat (str_pad a s)) with
  | Some slack => ro_bytes_b psegs a (zb s ++ Z_to_bv 8 0 :: slack)
                && forallb (fun c => (0 <? c) && (c <? 256)) s && (65536 <=? a) && (a + zlength s + 1 + str_pad a s <=? STATIC_SPLIT)
  | None => false
  end.

(** the variadic arguments as the spine supplies them: [slots] = the 8-byte va cells in order *)
Definition arg_static (w : word) (a : parg) : Prop :=
  match a with
  | PA_s s => str_static (bv_unsigned w) s = true
  | PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned w mod 2^32 = i mod 2^32
  | PA_u u => 0 <= u < 2^32 /\ bv_unsigned w mod 2^32 = u
  | PA_li i => -2^63 <= i < 2^63 /\ bv_unsigned w = i mod 2^64
  | PA_lu u => 0 <= u < 2^64 /\ bv_unsigned w = u
  | PA_g _ => False
  end.
Fixpoint args_static (slots : list word) (args : list parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => arg_static w a /\ args_static slots' args'
                  end
  end.

Lemma forallb_range_0 : forall l, forallb (fun c => (0 <=? c) && (c <? 256))%bool l = true -> Forall (fun c => 0 <= c < 256) l.
Proof.
  induction l as [|c l IH]; intros H; [apply Forall_nil|]. cbn [forallb] in H. apply andb_prop in H. destruct H as [H1 H2].
  apply andb_prop in H1. destruct H1 as [Ha Hb]. apply Z.leb_le in Ha. apply Z.ltb_lt in Hb. apply Forall_cons; [lia | apply IH; exact H2].
Qed.
Lemma forallb_range_1 : forall l, forallb (fun c => (0 <? c) && (c <? 256))%bool l = true -> Forall (fun c => 0 < c < 256) l.
Proof.
  induction l as [|c l IH]; intros H; [apply Forall_nil|]. cbn [forallb] in H. apply andb_prop in H. destruct H as [H1 H2].
  apply andb_prop in H1. destruct H1 as [Ha Hb]. apply Z.ltb_lt in Ha. apply Z.ltb_lt in Hb. apply Forall_cons; [lia | apply IH; exact H2].
Qed.

Lemma fmt_static_facts : forall m A fmt, fmt_static A fmt = true -> mem_inv psegs m ->
  bytes_at psegs m A (zb fmt) /\ Forall (fun c => 0 <= c < 256) fmt /\ pass1_ok fmt = true /\ 65536 <= A /\ A + zlength fmt <= STATIC_SPLIT.
Proof.
  intros m A fmt H MI. unfold fmt_static in H.
  apply andb_prop in H. destruct H as [H P1]. apply andb_prop in H. destruct H as [H RG].
  apply andb_prop in H. destruct H as [H HI]. apply andb_prop in H. destruct H as [RB LO].
  apply Z.leb_le in LO. apply Z.leb_le in HI. unfold STATIC_SPLIT in *.
  split; [apply fmt_bytes_at; [exact MI | exact RB | lia | lia]|].
  split; [apply forallb_range_0; exact RG|]. split; [exact P1|]. lia.
Qed.

Lemma str_static_arg : forall D DS m lo sp w s,
  str_static (bv_unsigned w) s = true -> mem_inv psegs m -> GLOBALS_TOP <= lo -> GLOBALS_TOP <= D ->
  arg_ok3 0 0 0 D DS m lo sp 0 w (PA_s s).
Proof.
  intros D DS m lo sp w s H MI GLO GD. unfold str_static in H.
  destruct (image_bytes psegs _ _) as [slack|] eqn:IB; [|discriminate].
  pose proof (image_bytes_length _ _ _ _ IB) as LS.
  apply andb_prop in H. destruct H as [H HI]. apply andb_prop in H. destruct H as [H NZ]. apply andb_prop in H. destruct H as [RB RG].
  apply Z.leb_le in HI. apply Z.leb_le in NZ. unfold STATIC_SPLIT, GLOBALS_TOP, str_pad in *.
  pose proof (zlength_nonneg' s) as L0. pose proof (Z.mod_pos_bound (- (bv_unsigned w + zlength s + 1)) 8 ltac:(lia)) as PB.
  cbn [arg_ok3]. exists slack.
  split. { pose proof (ro_cells_image psegs m (bv_unsigned w) _ MI RB ltac:(lia)) as RC.
           rewrite length_app, zb_length in RC. cbn [length] in RC.
           specialize (RC ltac:(unfold zlength in *; lia)).
           pose proof (ro_cells_bytes_at psegs m _ _ RC) as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
  split; [apply forallb_range_1; exact RG|].
  unfold zlength in *. rewrite LS. rewrite Z2Nat.id by lia.
  repeat (split; [lia|]). lia.
Qed.

Lemma args_static_ok : forall D DS m lo sp slots args,
  args_static slots args -> mem_inv psegs m -> GLOBALS_TOP <= lo -> GLOBALS_TOP <= D ->
  args_ok3 0 0 0 D DS m lo sp 0 slots args.
Proof.
  intros D DS m lo sp slots args. revert slots. induction args as [|a args IH]; intros slots H MI GLO GD; [destruct slots; exact I|].
  cbn [args_static] in H. destruct slots as [|w slots]; [destruct H|]. destruct H as [Ha Hr].
  cbn [args_ok3]. split; [|apply IH; assumption].
  destruct a as [s|i|u|d|i|u]; cbn [arg_static] in Ha; [apply str_static_arg; assumption | exact Ha | exact Ha | destruct Ha | exact Ha | exact Ha].
Qed.

(* ================================================================= *)
(** ** vsnprintf(line, 240, fmt, ap) as dsl_vnote_v issues it *)
(* ================================================================= *)
Definition VSN_N : Z := 240.

Definition vsnprintf_c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    let q := bv_unsigned sp in
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 VSN_N -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells psegs m D [CB (Z.to_nat VSN_N) junk] ->
    fmt_static A fmt = true ->
    va_area m VA slots -> args_static slots args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegs m lo q -> (lo <= q - VSN_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
    (q <= D) -> (D + VSN_N <= 2^47) ->
    (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
    (D + VSN_N <= VA \/ VA + 8 * zlength slots <= D) ->
    evt psegs (vsnprintf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D VSN_N r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 VSNPRINTF) fc None m (seg_rom psegs)).

Theorem vsnprintf_c_proof : vsnprintf_c_stmt.
Proof.
  unfold vsnprintf_c_stmt. intros until canary. cbv zeta.
  intros Ha0 Ha1 Ha2 Ha3 DST FS VAA AS PP FPC ST LO GLO SSP MI FRM HD HDhi HVA VAHI SEPD.
  destruct (fmt_static_facts m A fmt FS MI) as (BY & HF & P1 & HA0 & HA).
  pose proof (rw_cells_bound _ _ _ _ DST) as DB.
  eapply vsnprintf_proof; try eassumption; unfold VSN_N in *; try lia.
  apply args_static_ok; [exact AS | exact MI | exact GLO | unfold VSN_DEPTH in LO; lia].
Qed.

(* ================================================================= *)
(** ** snprintf(line, 240, fmt, a3, a4, a5, a6, a7, stack words ...) as target_run's summary issues it *)
(* ================================================================= *)
Definition snprintf_c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D A : Z) (junk : list byte) (fmt : list Z) (stw : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    let q := bv_unsigned sp in
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 VSN_N -> a2 = Z_to_bv 64 A ->
    rw_cells psegs m D [CB (Z.to_nat VSN_N) junk] ->
    fmt_static A fmt = true ->
    bytes_at psegs m q (u64s stw) ->
    args_static ([a3; a4; a5; a6; a7] ++ stw) args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegs m lo q -> (lo <= q - SNP_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
    (q + 8 * zlength stw <= D) -> (D + VSN_N <= 2^47) ->
    evt psegs (snprintf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D VSN_N r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 SNPRINTF) fc None m (seg_rom psegs)).

Theorem snprintf_c_proof : snprintf_c_stmt.
Proof.
  unfold snprintf_c_stmt. intros until canary. cbv zeta.
  intros Ha0 Ha1 Ha2 DST FS STW AS PP FPC ST LO GLO SSP MI FRM HD HDhi.
  destruct (fmt_static_facts m A fmt FS MI) as (BY & HF & P1 & HA0 & HA).
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. pose proof (bytes_at_bound _ _ _ _ STW) as SB.
  pose proof (zlength_nonneg' stw) as L0.
  eapply snprintf_proof; try eassumption; unfold VSN_N in *; try lia.
  apply args_static_ok; [exact AS | exact MI | exact GLO | unfold SNP_DEPTH in LO; lia].
Qed.
