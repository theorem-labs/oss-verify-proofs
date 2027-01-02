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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import F_memset F_memcpy Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_printf_core F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_snfile F_sn_write F_fwritex_sn F_vfprintf_sn F_vsnprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg Stdio_kit2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(* build-time tuning: cheaper store / call bookkeeping (Lib/StoreFast), local to this file *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= lia3.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Ltac show_pc := lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "PC:" pc | |- ?g => idtac "GOAL-HEAD (not evt/MS)" end.

(** the %s arguments against a lower stack pointer *)
Lemma arg_ok3_lower : forall D DS m lo sp sp' w a,
  arg_ok3 0 0 0 D DS m lo sp 0 w a -> sp' <= sp -> arg_ok3 0 0 0 D DS m lo sp' 0 w a.
Proof.
  intros D DS m lo sp sp' w a H Hsp. destruct a as [s|i|u|d|i|u]; cbn in H |- *; try exact H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D2 & D3 & D4 & D5 & D6). exists slack.
  repeat (split; [first [assumption | lia]|]). exact D6.
Qed.
Lemma args_ok3_lower : forall D DS m lo sp sp' ws args,
  args_ok3 0 0 0 D DS m lo sp 0 ws args -> sp' <= sp -> args_ok3 0 0 0 D DS m lo sp' 0 ws args.
Proof.
  intros D DS m lo sp sp' ws args. revert ws. induction args as [|a args IH]; intros ws H Hsp; [destruct ws; exact I|].
  cbn [args_ok3] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2].
  split; [eapply arg_ok3_lower; eassumption | apply IH; assumption].
Qed.

(* ================================================================= *)
(** ** snprintf *)
(* ================================================================= *)
Definition SNP_FRAME : Z := 80.
Definition SNP_DEPTH : Z := 5936.        (* 80 + DP/Pf/F_vsnprintf.VSN_DEPTH *)

Definition snprintf_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (D n : Z) (r : Z) (o : list Z) (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (junk' : list byte) (m' : mem),
    let k := Z.min (zlength o) (n - 1) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp); (D, D + n)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary
    /\ rw_cells psegs m' D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n - 1 - k)) junk'].

(** snprintf(s, n, fmt, ...), 1 <= n: a0 = s = D, a1 = n, a2 = fmt; the variadic arguments are
    a3..a7 then the caller's stack words [stw] at its sp (8 bytes each, as many as the format
    consumes beyond five; [stw] may be longer or empty); the destination lies above them. *)
Definition snprintf_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A : Z) (junk : list byte) (fmt : list Z) (stw : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    let q := bv_unsigned sp in
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A ->
    rw_cells psegs m D [CB (Z.to_nat n) junk] ->
    bytes_at psegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    bytes_at psegs m q (u64s stw) ->
    args_ok3 0 0 0 D n m lo q 0 ([a3; a4; a5; a6; a7] ++ stw) args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegs m lo q -> (lo <= q - SNP_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
    (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
    (1 <= n) -> (q + 8 * zlength stw <= D) -> (D + n <= 2^47) ->
    evt psegs (snprintf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 SNPRINTF) fc None m (seg_rom psegs)).

Theorem snprintf_proof : snprintf_stmt.
Proof.
  unfold snprintf_stmt. intros until canary. cbv zeta.
  intros -> -> -> DST BY HF P1 STK AOK PP FPC ST LO GLO SSP MI FRM HA0 HA Hn HD HDhi.
  unfold SNP_DEPTH, GLOBALS_TOP, STATIC_SPLIT, SNPRINTF in *.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
  pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_printf_core_common.zb_length fmt) as LZB. rewrite LZB in AB.
  pose proof (bytes_at_bound _ _ _ _ STK) as SKB. pose proof (u64s_length stw) as LU. rewrite LU in SKB. unfold zlength in *.
  destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegs] in SSP1, SSP2. fold psegs in SSP1, SSP2.
  pose proof (munch_refl [(lo, bv_unsigned sp); (D, D + n)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 80%nat ST.
  do 8 zs. do 7 zs.
  apply (proj1 (rw_cells_app psegs _ _ [_;_;_;_;_] _)) in FR. destruct FR as [FR VAC]. cbn [cells_size csize Nat.add app] in VAC.
  replace (bv_unsigned sp + -80 + Z.of_nat 40)%Z with (bv_unsigned sp + -40)%Z in VAC by lia.
  pose proof (rw_cells_bytes_at' _ _ _ _ VAC) as VAA. cbn [cells_bytes cbytes] in VAA.
  lazymatch type of VAA with bytes_at _ ?mm _ _ =>
    assert (VAA2 : bytes_at psegs mm (bv_unsigned sp + -40) (u64s ([a3; a4; a5; a6; a7] ++ stw)))
  end.
  { rewrite u64s_app. apply (proj2 (bytes_at_app psegs _ _ _ _)). split; [cbn [u64s]; exact VAA|].
    rewrite u64s_length. cbn [length Nat.mul Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
    replace (bv_unsigned sp + -40 + Z.of_nat 40)%Z with (bv_unsigned sp) by lia.
    match goal with H : bytes_at _ _ (bv_unsigned sp) (u64s stw) |- _ => exact H end. }
  clear VAA.
  (* vsnprintf(s, n, fmt, ap) *)
  pose proof vsnprintf_proof as VF. unfold vsnprintf_stmt in VF.
  zs. eapply evt_cut.
  { eapply VF with (D := D) (n := n) (A := A) (VA := bv_unsigned sp + -40) (junk := junk) (fmt := fmt) (slots := [a3; a4; a5; a6; a7] ++ stw)
                   (args := args) (ps := ps) (r := r) (lo := lo) (canary := canary);
      clear VF; rewrite ?unsigned_lit by lia; unfold VSN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength; rewrite ?length_app; cbn [length Nat.add].
    all: try reflexivity.
    all: try lia.
    all: first [ exact BY | exact HF | exact P1 | exact VAA2 | exact PP | exact FPC
               | eapply args_ok3_lower; [eapply args_ok3_frame; [exact AOK | exact MU] | lia]
               | match goal with |- stk _ _ _ _ => assumption end
               | match goal with |- rw_cells _ _ _ [CB _ _] => assumption end
               | split; [exact SSP1 | exact SSP2] | exact FRM | assumption
               | match goal with |- ?g => idtac "VF-OPEN:" g end ]. }
  cbv beta. intros ms' P. clear VF.
  unfold vsnprintf_post in P. cbv zeta in P. rewrite !unsigned_lit in P by lia.
  destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & junk' & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SSP3 & DST3).
  clear DST AOK VAA2 BY.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m3 MUc WMc; clear MUc WMc; try clear MI end.
  fix_ret.
  clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegs] in SSP1, SSP2. fold psegs in SSP1, SSP2.
  (* canary check, epilogue *)
  zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
  zs. zs. zs. zs.
  lazymatch goal with FR : rw_cells _ ?mm (bv_unsigned sp + -80)%Z ?hd, VAC : rw_cells _ ?mm (bv_unsigned sp + -40)%Z ?rest |- _ =>
    assert (FALL : rw_cells psegs mm (bv_unsigned sp + -80) (hd ++ rest));
    [ apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [exact FR|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact VAC | lia]
    | clear FR VAC ] end.
  cbn [app] in FALL.
  release_frame FALL ST3 (bv_unsigned sp).
  apply evt_done. unfold snprintf_post. cbv zeta. repeat (lazymatch goal with |- ex _ => eexists end).
  split; [cbv delta [mkR]; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI3|]. split; [exact FRM'|]. split; [exact FOK|].
  split; [exact ST3|]. split; [split; [exact SSP1 | exact SSP2]|]. exact DST3.
Qed.
