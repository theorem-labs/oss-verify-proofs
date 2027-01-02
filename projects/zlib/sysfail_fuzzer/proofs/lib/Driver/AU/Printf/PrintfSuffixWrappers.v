(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Printf Require Import PrintfSuffixPost.


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr SysStep Image FP ITree Nodes Decode ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes PropExec Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kitI. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_syscalls. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import MonadF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import RtCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import ShadowTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_rip.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_pop_arg F_printf_iface F_pop_argL F_printf_iface3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg F_snfileA F_fwritex_sn_gen F_sn_writeA F_fwritex_snA F_vfprintf_snA F_tryinit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_printf_lib I_printf_commonG I_vfprintf_snA F_vsnprintf_snA I_vsnprintf_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_vsnprintf_hA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require I_pcgWalkH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2 Printf_sn2 Printf_ref2s Printf_bytes2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_vsnprintf_hAP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.

Definition fixed_format (fmt : list Z) : Prop :=
  fmt = [37;99] \/ fmt = [37;46;42;115] \/ fmt = [37;48;56;120;58;37;111].

Definition fixed_interceptor_statement : Prop :=
  forall RNG (rstk rpfx RDst : region)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 ->
    pc_str RNG m A fmt -> (A + zlength fmt + 1 <= STATIC_SPLIT) ->
    Printf_model2.pass1_ok2 (fmt ++ [0]) = true -> Printf_model2.printf_pieces2 (fmt ++ [0]) args = Some (ps, r) ->
    ((fixed_format fmt \/ (pass1_ok (fmt ++ [0]) = true /\ printf_pieces (fmt ++ [0]) args = Some (ps, r))) /\ Printf_ref2s.star_args_ok (fmt ++ [0]) args) ->
    fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    va_area m VA slots -> pc_argsH RNG m slots args -> args_ok3 0 0 0 D n RNG m lo (bv_unsigned sp) 0 slots args ->
    stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - ICVSN_DEPTH) -> (KHIGH <= lo) -> bv_unsigned sp < 2^47 ->
    ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
    (GLOBALS_TOP <= D) -> (D + n <= 2^47) -> (D + n <= lo \/ bv_unsigned sp <= D) ->
    (bv_unsigned sp <= VA) -> (VA + 8 * zlength slots <= 2^47) -> (D + n <= VA \/ VA + 8 * zlength slots <= D) ->
    ashenv m ->
    rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk ->
    rclean m rpfx -> inreg rpfx AddrAUS.a_printf_core_3 9 -> rclean m RDst -> inreg RDst D n ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG VA (8 * zlength slots) -> rng RNG D n ->
    rrng RNG rstk -> rrng RNG rpfx -> rrng RNG RDst ->
    evtF asegs RNG (PrintfSuffixPost.vsnA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m junk)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f____interceptor_vsnprintf) fc None m (seg_rom asegs)).

 
Definition fixed_body_statement : Prop :=
  forall RNG (rstk rpfx RDst : region)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 ->
    pc_str RNG m A fmt -> (A + zlength fmt + 1 <= STATIC_SPLIT) ->
    Printf_model2.pass1_ok2 (fmt ++ [0]) = true -> Printf_model2.printf_pieces2 (fmt ++ [0]) args = Some (ps, r) ->
    ((fixed_format fmt \/ (pass1_ok (fmt ++ [0]) = true /\ printf_pieces (fmt ++ [0]) args = Some (ps, r))) /\ Printf_ref2s.star_args_ok (fmt ++ [0]) args) ->
    fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    va_area m VA slots -> pc_argsH RNG m slots args -> args_ok3 0 0 0 D n RNG m lo (bv_unsigned sp) 0 slots args ->
    stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - VSN_DEPTH) -> (KHIGH <= lo) -> bv_unsigned sp < 2^47 ->
    ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
    (GLOBALS_TOP <= D) -> (D + n <= 2^47) -> (D + n <= lo \/ bv_unsigned sp <= D) ->
    (bv_unsigned sp <= VA) -> (VA + 8 * zlength slots <= 2^47) -> (D + n <= VA \/ VA + 8 * zlength slots <= D) ->
    ashenv m ->
    rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk ->
    rclean m rpfx -> inreg rpfx AddrAUS.a_printf_core_3 9 -> rclean m RDst -> inreg RDst D n ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG VA (8 * zlength slots) -> rng RNG D n ->
    rrng RNG rstk -> rrng RNG rpfx -> rrng RNG RDst ->
    evtF asegs RNG (PrintfSuffixPost.vsnA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m junk)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 VSNPRINTF) fc None m (seg_rom asegs)).

Definition inspect_args : Prop :=
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo A VA : Z) (fmt : list Z) (slots : list word)
         (args : list parg) (ps : list (list Z)) (r : Z),
    a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
    pc_str RNG m A fmt -> Printf_model2.pass1_ok2 (fmt ++ [0]) = true -> Printf_model2.printf_pieces2 (fmt ++ [0]) args = Some (ps, r) -> ((fixed_format fmt \/ (pass1_ok (fmt ++ [0]) = true /\ printf_pieces (fmt ++ [0]) args = Some (ps, r))) /\ Printf_ref2s.star_args_ok (fmt ++ [0]) args) ->
    fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    bytes_at asegs m VA (u64s slots) -> pc_argsH RNG m slots args -> I_pcgWalkH.pc_argsH_disj [(lo, bv_unsigned sp)] slots args ->
    (VA + 8 * zlength slots <= lo \/ bv_unsigned sp <= VA) -> 0 <= VA -> VA + 8 * zlength slots <= 2^64 ->
    mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - PCG_STK -> KHIGH <= lo ->
    ashenv m ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG VA (8 * zlength slots) ->
    evtF asegs RNG (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).

Definition print_to_file : Prop :=
  forall RNG (rstk rfmt rpfx RDst : region)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (Fp D n0 bufp A VA : Z) (icf : list cell) (junkD : list byte) (fmt : list Z) (slots : list word) (args : list parg)
         (ps : list (list Z)) (r : Z) (lo : Z) (canary : word),
    a0 = Z_to_bv 64 Fp -> Fp = bv_unsigned sp + IVF_FRAME -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
    rw_cells asegs m Fp (snfile_cells (Z_to_bv 64 0) 0 0 0 bufp 0 (Z_to_bv 64 0) (Fp + 232)) ->
    rw_cells asegs m (Fp + 232) [C8 (Z_to_bv 64 D); C8 (Z_to_bv 64 n0)] ->
    rw_cells asegs m D [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat n0) junkD] ->
    rw_cells asegs m (bv_unsigned sp) icf -> Z.of_nat (cells_size icf) = IVF_FRAME ->
    bytes_at asegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> Printf_model2.pass1_ok2 fmt = true ->
    va_area m VA slots ->
    args_ok3 Fp (Fp - SNB_OFF) SNSPAN D (n0 + 1) RNG m lo (bv_unsigned sp) (bv_unsigned sp - VF_FRAME) slots args ->
    Printf_model2.printf_pieces2 fmt args = Some (ps, r) -> Printf_ref2s.star_args_ok fmt args -> fp_calls (length fmt) fmt args = [] ->
    stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - VF_DEPTH) -> (KHIGH <= lo) ->
    ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
    (AddrAUS.img_lo <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
    (0 <= n0) -> (0 < bufp < 2^64) ->
    (GLOBALS_TOP <= D) -> (D + n0 + 1 <= 2^47) -> (D + n0 + 1 <= lo \/ Fp + 248 <= D) ->
    (Fp + 248 <= VA) -> (VA + 8 * zlength slots <= 2^47) -> (D + n0 + 1 <= VA \/ VA + 8 * zlength slots <= D) ->
    ashenv m ->
    rclean m rstk -> r_lo rstk <= lo -> Fp + 248 <= r_hi rstk ->
    rclean m rfmt -> inreg rfmt A (zlength fmt) -> rclean m rpfx -> inreg rpfx AddrAUS.a_printf_core_3 9 ->
    rclean m RDst -> inreg RDst D (n0 + 1) ->
    rng RNG lo (Fp + 248 - lo) -> rng_aimg RNG -> rng RNG VA (8 * zlength slots) -> rng RNG D (n0 + 1) ->
    rrng RNG rstk -> rrng RNG rfmt -> rrng RNG rpfx -> rrng RNG RDst ->
    evtF asegs RNG (PrintfSuffixPost.vfprintf_snA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F Fp D n0 bufp icf r (concat ps) lo canary m junkD)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 VFPRINTF) fc None m (seg_rom asegs)).

 
Definition through_vfprintf : Prop :=
  forall RNG (rstk rpfx RDst : region)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (Fp D n0 bufp A VA : Z) (junkD : list byte) (fmt : list Z) (slots : list word) (args : list parg)
         (ps : list (list Z)) (r : Z) (lo : Z) (canary : word),
    Fp = bv_unsigned sp -> a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
    rw_cells asegs m Fp (snfile_cells (Z_to_bv 64 0) 0 0 0 bufp 0 (Z_to_bv 64 0) (Fp + 232)) ->
    rw_cells asegs m (Fp + 232) [C8 (Z_to_bv 64 D); C8 (Z_to_bv 64 n0)] ->
    rw_cells asegs m D [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat n0) junkD] ->
    pc_str RNG m A fmt -> (A + zlength fmt + 1 <= STATIC_SPLIT) ->
    Printf_model2.pass1_ok2 (fmt ++ [0]) = true -> Printf_model2.printf_pieces2 (fmt ++ [0]) args = Some (ps, r) -> ((fixed_format fmt \/ (pass1_ok (fmt ++ [0]) = true /\ printf_pieces (fmt ++ [0]) args = Some (ps, r))) /\ Printf_ref2s.star_args_ok (fmt ++ [0]) args) ->
    fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    va_area m VA slots -> pc_argsH RNG m slots args ->
    args_ok3 Fp (Fp - SNB_OFF) SNSPAN D (n0 + 1) RNG m lo Fp (Fp - IVF_FRAME - VF_FRAME) slots args ->
    stk asegs m lo (bv_unsigned sp) -> (lo <= Fp - IVF_FRAME - VF_DEPTH) -> (KHIGH <= lo) ->
    ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
    (0 <= n0) -> (0 < bufp < 2^64) ->
    (GLOBALS_TOP <= D) -> (D + n0 + 1 <= 2^47) -> (D + n0 + 1 <= lo \/ Fp + 248 <= D) ->
    (Fp + 248 <= VA) -> (VA + 8 * zlength slots <= 2^47) -> (D + n0 + 1 <= VA \/ VA + 8 * zlength slots <= D) ->
    ashenv m ->
    rclean m rstk -> r_lo rstk <= lo -> Fp + 248 <= r_hi rstk ->
    rclean m rpfx -> inreg rpfx AddrAUS.a_printf_core_3 9 -> rclean m RDst -> inreg RDst D (n0 + 1) ->
    rng RNG lo (Fp + 248 - lo) -> rng_aimg RNG -> rng RNG VA (8 * zlength slots) -> rng RNG D (n0 + 1) ->
    rrng RNG rstk -> rrng RNG rpfx -> rrng RNG RDst ->
    evtF asegs RNG (PrintfSuffixPost.icvf_snA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n0 bufp r (concat ps) lo canary m junkD)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f___interceptor_trampoline_vfprintf) fc None m (seg_rom asegs)).

Section ICVFH.
  Hypothesis PCGH : inspect_args.
  Hypothesis LIBC : print_to_file.

  Theorem vfprintf_interceptor : through_vfprintf.
  Proof.
    unfold through_vfprintf. intros until canary.
    intros EFp -> -> -> FC CKC DST PSTR HSS P1 PP STAR FPC VAA PCA AOK ST LO KH SSP MI FRM Hn0 Hbufp HD HDhi SEPD0 HVA VAHI SEPDV
      ENV RCS RSlo RShi RCP RPF RCD RDI RGstk RGimg RGva RGD RRS RRP RRD.
    subst Fp. unfold IVF_FRAME, VF_FRAME, VF_DEPTH, SNB_OFF, SNSPAN, STATIC_SPLIT, GLOBALS_TOP in *.
    assert (GLO : AddrAUS.img_hi <= lo) by (unfold KHIGH in KH; lia).
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.

    pose proof (rclean_shclean _ _ RCD) as SHDc. pose proof (shclean_app_blk _ _ _ _ _ SHDc) as ABD. clear SHDc.
    assert (AW : appW [(lo, bv_unsigned sp + 248); (D, D + n0 + 1)]%Z).
    { apply appW_cons; [right; exact KH|]. apply appW_cons; [|apply appW_nil].
      clear - ABD RDI. unfold app_blk, inreg in *. cbn [fst snd]. lia. }
    assert (AS : ashsafe [(lo, bv_unsigned sp + 248); (D, D + n0 + 1)]%Z).
    { apply ashsafe_cons_high; [lia|]. apply ashsafe_cons_high; [lia|]. apply ashsafe_nil. }
    assert (HW : Forall (fun iv => GLOBALS_TOP <= fst iv) [(lo, bv_unsigned sp + 248); (D, D + n0 + 1)]%Z).
    { unfold GLOBALS_TOP. repeat constructor; cbn [fst]; lia. }
    assert (PDW : I_pcgWalkH.pc_argsH_disj [(lo, bv_unsigned sp + 248); (D, D + n0 + 1)]%Z slots args).
    { eapply args_ok3_disjH; [exact AOK|]. intros x L X0 L1 XH S1 S2 S3 S4 S5. cbn [disjoint_from]. repeat split; lia. }
    assert (AW1 : appW [(lo, bv_unsigned sp); (bv_unsigned sp, bv_unsigned sp + 232)]%Z).
    { apply appW_cons; [right; exact KH|]. apply appW_cons; [right; unfold KHIGH in *; lia | apply appW_nil]. }
    clear ABD.

    pose proof PSTR as PSTR0. destruct PSTR0 as (FBY & FHF & FA0 & FAH & FRLO & FRHI & FSH & FRR).
    set (rfmt := mkRegion A (A + zlength fmt + 1) FRLO FRHI).
    assert (RCF : rclean m rfmt) by (split; [exact FSH | unfold rfmt; cbn; unfold zlength; lia]).
    assert (RFM : inreg rfmt A (zlength (fmt ++ [0]))) by (unfold inreg, rfmt, zlength; cbn; rewrite length_app; cbn [length]; lia).
    assert (RRF : rrng RNG rfmt) by (unfold rrng, rfmt; cbn; exact FRR).
    clearbody rfmt. clear FBY FHF FSH FRR.

    pose proof ENV as ENVc. destruct ENVc as (GOT & RIC & SHB & INI & LAYc & RMEM & RPV & WCS & RRDc & C1 & C2 & C3 & CKP & C5).
    clear RIC SHB LAYc RMEM WCS RRDc C1 C2 C3 C5.

    change (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)
      with (addr! (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)) in CKP.
    recell CKP 0%nat 1%nat [C4 (Z_to_bv 64 0); C1 (Z_to_bv 8 1); CB 3 (repeat (Z_to_bv 8 0) 3)].
    unfold va_area in VAA. destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

    match type of SEPDV with ?T => change T with (hideO T) in SEPDV end.
    pose proof (munch_refl [(lo, bv_unsigned sp + 248); (D, D + n0 + 1)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (bv_unsigned sp, bv_unsigned sp + 232)]%Z m) as MU1.

    zs.
    carve_frame 48%nat ST.
    zs. zs. zs. zs. zs.
    zs. zs. zs. zs. zs.

    call_sp tryinit_spec.
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact KH | exact RGimg | (eapply rng_sub'; [exact RGstk | lia]) | lia
               | match goal with |- ?g => idtac "TRY-OPEN:" g; fail 1 end ].
    zs. if_lit.

    zs. zs. zs. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.I_printf_lib.unsigned_lit8 by lia. zs. zs. if_lit.
    zs. zs. zs. zs. zs.

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV1;
      pose proof (pc_str_munch _ _ _ _ _ _ PSTR MU WM AW HW) as PSTR1;
      pose proof (pc_argsH_munch _ _ _ _ _ _ PCA MU WM AW PDW) as PCA1
    end.
    call_sp PCGH.
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end)
               | (lazymatch goal with |- I_pcgWalkH.pc_argsH_disj _ _ _ => idtac end)
               | reflexivity | exact PSTR1 | exact PCA1 | exact P1 | exact PP | exact STAR | exact (proj2 STAR) | exact FPC | exact ENV1 | exact KH | exact RGimg | exact RGva
               | eassumption | (right; lia) | (eapply rng_sub'; [exact RGstk | lia]) | (unfold PCG_STK; lia) | lia
               | match goal with |- ?g => idtac "PCG-OPEN:" g; fail 1 end ].
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end)
               | (eapply args_ok3_disjH; [exact AOK | intros; cbn [disjoint_from]; repeat split; rewrite ?unsigned_lit by lia; lia])
               | match goal with |- ?g => idtac "PCG-OPEN2:" g; fail 1 end ].
    clear ENV1 PSTR1 PCA1.

    zs. zs. zs. zs. zs. zs.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV2;
      pose proof (pc_str_munch _ _ _ _ _ _ PSTR MU WM AW HW) as PSTR2;
      pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2; pose proof (rclean_transport _ _ _ _ RCF MU WM AW) as RCF2;
      pose proof (rclean_transport _ _ _ _ RCP MU WM AW) as RCP2; pose proof (rclean_transport _ _ _ _ RCD MU WM AW) as RCD2;
      assert (AOK2 : args_ok3 (bv_unsigned sp) (bv_unsigned sp - 400) 648 D (n0 + 1) RNG mm lo (bv_unsigned sp - 48)
                       (bv_unsigned sp - 48 - 368) slots args)
        by (eapply args_ok3_vfA; [exact AOK | lia | exact MU1 | exact WM | exact AW1])
    end.
    destruct PSTR2 as (FBY2 & FHF2 & _).
    pose proof LIBC as VFP. unfold print_to_file in VFP.
    eapply evtF_cut.
    { eapply (VFP RNG rstk rfmt rpfx RDst) with (Fp := bv_unsigned sp) (D := D) (n0 := n0) (bufp := bufp) (A := A) (VA := VA)
        (junkD := junkD) (fmt := fmt ++ [0]) (slots := slots) (args := args) (ps := ps) (r := r) (lo := lo) (canary := canary).
      all: unfold IVF_FRAME, VF_FRAME, VF_DEPTH, SNB_OFF, SNSPAN, STATIC_SPLIT, GLOBALS_TOP, zlength in *; rewrite ?unsigned_lit by lia.
      all: first [ reflexivity | (rewrite ?Z_to_bv_bv_unsigned; reflexivity) | (unfold ssp_cells; split; eassumption) | exact RCS2 | exact RCF2 | exact RCP2 | exact RCD2 | exact RFM | exact RPF | exact RDI | exact RSlo
               | exact KH | exact ENV2 | exact P1 | exact PP | exact STAR | exact (proj2 STAR) | exact FPC | exact RGimg | exact RGva | exact RGD
               | exact RRS | exact RRF | exact RRP | exact RRD
               | (rewrite zb_app; exact FBY2)
               | (apply Forall_app; split; [eapply Forall_impl; [|exact FHF2]; intros c Hc; cbv beta in *; lia | repeat constructor; lia])
               | (match goal with |- args_ok3 _ _ _ _ _ _ _ _ _ _ _ _ => eapply AOK2 end)
               | (cbn [Cells.cells_size cells_size csize Nat.add]; reflexivity)
               | eassumption
               | (unfold hideO in SEPD0; lia) | (unfold hideO in SEPDV; lia)
               | (eapply rng_sub'; [exact RGstk | lia]) | lia
               | (rewrite length_app; cbn [length]; lia)
               | match goal with |- ?g => idtac "VF-OPEN:" g; fail 1 end ]. }
    clear VFP ENV2 RCS2 RCF2 RCP2 RCD2 AOK2 MU1.
    cbv beta. intros ms' P. unfold PrintfSuffixPost.vfprintf_snA_post in P. cbv zeta in P. rewrite ?unsigned_lit in P by lia.
    destruct P as (z5 & z6 & z7 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & z28 & z29 & z30 & z31 & Ft & fc' & modew & m4 & -> &
                   MUc & WMc & MI4 & FRM' & FOK & ST4 & SSP4 & ICF4 & FC4 & CK4 & DST4).
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m4 MUc WMc; clear MUc WMc end.
    fix_ret.

    do 6 zs.
    lazymatch goal with FRc : rw_cells _ _ (bv_unsigned sp + -48)%Z _, STc : stk _ _ lo (bv_unsigned sp + -48)%Z |- _ =>
      release_frame FRc STc (bv_unsigned sp) end.
    try replace (bv_unsigned sp + -48 + 48)%Z with (bv_unsigned sp) by lia. rewrite ?(Z_to_bv_bv_unsigned sp).
    apply evtF_done. unfold PrintfSuffixPost.icvf_snA_post. repeat (lazymatch goal with |- ex _ => eexists end). cbv zeta.
    split; [cbv delta [mkR]; reflexivity|].
    repeat match goal with |- _ /\ _ => split end; try eassumption.
  Qed.
End ICVFH.

Section VSNH.
  Hypothesis PCGH : inspect_args.
  Hypothesis LIBC : print_to_file.

  Theorem vsnprintf_body : fixed_body_statement.
  Proof.
    unfold fixed_body_statement. intros until canary.
    intros -> -> -> -> DST Hn PSTR HSS P1 PP STAR FPC VAA PCA AOK ST LO KH SPHI SSP MI FRM HD HDhi SEPD0 HVA VAHI SEPDV
      ENV RCS RSlo RShi RCP RPF RCD RDI RGstk RGimg RGva RGD RRS RRP RRD.
    unfold VSN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, VSNPRINTF in *.
    assert (GLO : AddrAUS.img_hi <= lo) by (unfold KHIGH in KH; lia).
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (rw_CB_lengthA _ _ _ _ DST) as LJ.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

    pose proof (rclean_shclean _ _ RCD) as SHDc. pose proof (shclean_app_blk _ _ _ _ _ SHDc) as ABD. clear SHDc.
    assert (DAPP : D + n + 8 <= KLOW \/ KHIGH <= D) by (clear - ABD RDI; unfold app_blk, inreg in *; lia).
    assert (AW : appW [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { apply appW_cons; [right; exact KH|]. apply appW_cons; [|apply appW_nil]. cbn [fst snd]. lia. }
    assert (AS : ashsafe [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { apply ashsafe_cons_high; [lia|]. apply ashsafe_cons_high; [lia|]. apply ashsafe_nil. }
    assert (PDW : I_pcgWalkH.pc_argsH_disj [(lo, bv_unsigned sp); (D, D + n)]%Z slots args).
    { eapply args_ok3_disjH; [exact AOK|]. intros x L X0 L1 XH S1 S2 S3 S4 S5. cbn [disjoint_from]. repeat split; lia. }
    clear ABD.
    pose proof (munch_refl [(lo, bv_unsigned sp); (D, D + n)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    carve_frame 304%nat ST.
    zs. zs. zs. zs. zs.
    zs. zs. zs. zs.
    zs. zs. zs. zs. zs.
    if_cases K1; zify_cond K1. { exfalso. rewrite ?unsigned_lit in K1 by lia. clear -K1 Hn. lia. }
    zs. zs. zs. zs. zs.

    replace (n <? n + -1) with false by (symmetry; apply Z.ltb_ge; lia).
    change (Z.land (Z.b2z false + -1) 18446744073709551615)%Z with 18446744073709551615%Z.
    replace (Z.land 18446744073709551615 (n + -1))%Z with (n + -1)%Z
      by (rewrite Z.land_comm; change 18446744073709551615%Z with (Z.ones 64); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
    zs. zs. zs. zs. zs.
    match goal with H : rw_cells _ _ (bv_unsigned sp + -304)%Z (CB 232 ?j :: _) |- _ => rename H into FRv; set (j0 := j) in FRv; clearbody j0 end.
    apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FRv. destruct FRv as [FZ FRv]. cbn [cells_size csize Nat.add app] in FRv.
    replace (bv_unsigned sp + -304 + Z.of_nat 232)%Z with (bv_unsigned sp + -72)%Z in FRv by lia.

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV1;
      pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS1
    end.
    zs. eapply evtF_cut.
    { eapply (memset_callZ RNG (r_lo rstk) (r_hi rstk) (r_rlo rstk) (r_rhi rstk)); rewrite ?unsigned_lit by lia.
      all: first [ (cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add]; exact FZ) | eassumption | exact KH | exact ENV1
                 | exact (rclean_shclean _ _ RCS1) | exact RGimg | exact RRS
                 | (eapply rng_sub'; [exact RGstk | lia]) | lia
                 | match goal with |- ?g => idtac "MEMSET-OPEN:" g; fail 1 end ]. }
    clear ENV1 RCS1.
    cbv beta. intros ms' P. unfold memset_postZ in P. rewrite ?unsigned_lit in P by lia.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m2 & -> & MUc & WMc & MI2 & ST2 & FZ').
    clear FZ.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m2 MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.

    pose proof (rw_cells_recast3 _ _ _
      [C4 z64; C4 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64;
       C8 z64; C8 z64; C4 z64; C4 z64; C8 z64; C4 z64; C4 z64; C4 z64; C4 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]
      FZ' ltac:(cbn [cells_wf cell_wf app]; repeat split) ltac:(vm_compute; reflexivity)) as FC. clear FZ'.

    zs. zs. zs. zs. zs.
    zs. zs. zs. zs. zs.
    c4_eqvA FC 20%nat (Z_to_bv 64 4294967295). c4_eqvA FC 21%nat (Z_to_bv 64 4294967295).
    replace (bv_unsigned sp + -72)%Z with (bv_unsigned sp + -304 + 232)%Z in FC by lia.

    pose proof (u8arr_of_rw_cells _ _ _ _ _ DST) as DA. clear DST.
    pose proof (u8arr_store_ok asegs _ _ _ 0%Z (Z_to_bv 64 D) DA ltac:(rewrite LJ; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
    zs. rewrite ?le1_zeroA. replace (Z_to_bv 64 D) with (wa (D + 0)) by (unfold wa; f_equal; lia).
    pose proof (u8arr_write asegs _ _ _ 0%Z (Z_to_bv 8 0) DA ltac:(rewrite LJ; lia)) as DA2. clear DA. store_done.
    pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as DST. rewrite upd_length, LJ in DST. clear DA2.
    assert (DST1 : forall mm, rw_cells asegs mm D [CB (Z.to_nat n) (upd junk (Z.to_nat 0) (Z_to_bv 8 0))] ->
                              rw_cells asegs mm D [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n + -1)) (skipn 1 junk)]).
    { intros mm HH. eapply rw_cells_recast3; [exact HH | cbn [cells_wf cell_wf length]; rewrite length_skipn, LJ; repeat split; lia |].
      cbn [cells_bytes cbytes app]. rewrite upd_firstn_skipn by (rewrite LJ; lia). change (firstn (Z.to_nat 0) junk) with (@nil byte). change (S (Z.to_nat 0)) with 1%nat. cbn [Datatypes.app]. rewrite app_nil_r. reflexivity. }
    apply DST1 in DST. clear DST1.
    zs. zs. zs.

    apply (proj1 (rw_cells_app asegs _ _ [_;_] _)) in FRv. destruct FRv as [CKC FRv]. cbn [cells_size csize Nat.add app] in FRv.
    replace (bv_unsigned sp + -72 + Z.of_nat 16)%Z with (bv_unsigned sp + -56)%Z in FRv by lia.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV2;
      pose proof (pc_str_munch _ _ _ _ _ _ PSTR MU WM AW ltac:(repeat constructor; cbn [fst]; unfold GLOBALS_TOP; lia)) as PSTR2;
      pose proof (pc_argsH_munch _ _ _ _ _ _ PCA MU WM AW PDW) as PCA2;
      pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2;
      pose proof (rclean_transport _ _ _ _ RCP MU WM AW) as RCP2; pose proof (rclean_transport _ _ _ _ RCD MU WM AW) as RCD2;
      pose proof (args_ok3_frameA _ _ _ _ _ _ _ _ _ AOK MU WM AW) as AOK2
    end.
    pose proof (vfprintf_interceptor PCGH LIBC) as ICV. unfold through_vfprintf in ICV.
    zs. eapply evtF_cut.
    { eapply (ICV RNG rstk rpfx RDst) with (Fp := bv_unsigned sp + -304) (D := D) (n0 := n + -1) (bufp := bv_unsigned sp + -49) (A := A) (VA := VA)
                     (junkD := skipn 1 junk) (fmt := fmt) (slots := slots) (args := args) (ps := ps) (r := r) (lo := lo) (canary := canary).
      all: unfold IVF_FRAME, VF_FRAME, VF_DEPTH, SNB_OFF, SNSPAN, STATIC_SPLIT, GLOBALS_TOP, zlength in *; rewrite ?unsigned_lit by lia.
      all: first [ reflexivity | (rewrite ?Z_to_bv_bv_unsigned; reflexivity) | (unfold ssp_cells; split; eassumption)
                 | (unfold snfile_cells; exact FC) | (eapply rwc_eqA; [exact CKC | lia])
                 | exact DST | exact PSTR2 | exact PCA2 | exact P1 | exact PP | exact STAR | exact (proj2 STAR) | exact FPC | exact VAA | exact ENV2
                 | exact RCS2 | exact RCP2 | exact RCD2 | exact RPF | exact KH | exact RSlo | exact RGimg | exact RGva
                 | exact RRS | exact RRP | exact RRD
                 | (replace (n + -1 + 1) with n by lia; first [exact RDI | exact RGD])
                 | (replace (n + -1 + 1) with n by lia; eapply args_ok3_relayoutA; [exact AOK2 | lia | lia | lia | lia | lia | lia | lia])
                 | (eapply rng_sub'; [exact RGstk | lia]) | (replace (n + -1 + 1) with n by lia; exact RGD)
                 | eassumption | lia
                 | match goal with |- ?g => idtac "ICVF-OPEN:" g; fail 1 end ]. }
    clear ICV ENV2 PSTR2 PCA2 RCS2 RCP2 RCD2 AOK2.
    cbv beta. intros ms' P. unfold PrintfSuffixPost.icvf_snA_post in P. cbv zeta in P. rewrite ?unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & modew & m3 & -> &
                   MUc & WMc & MI3 & FRM' & FOK & ST3 & SSP3 & FC3 & CK3 & DST3).
    clear FC CKC DST AOK VAA.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m3 MUc WMc; clear MUc WMc; try clear MI2 end.
    fix_ret.
    clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

    zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    do 7 zs.

    unfold snfile_cells in FC3.
    lazymatch goal with FJ : rw_cells _ ?mm (bv_unsigned sp + -304)%Z ?fcells, CK : rw_cells _ ?mm (bv_unsigned sp + -304 + 232)%Z ?ckcells,
                        FR : rw_cells _ ?mm (bv_unsigned sp + -56)%Z ?rest |- _ =>
      assert (FALL : rw_cells asegs mm (bv_unsigned sp + -304) (fcells ++ ckcells ++ rest));
      [ apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact FJ|];
        apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eqA; [exact CK | lia] |];
        cbn [cells_size csize Nat.add app]; eapply rwc_eqA; [exact FR | lia]
      | clear FJ CK FR ] end.
    cbn [app] in FALL.
    release_frame FALL ST3 (bv_unsigned sp).
    apply evtF_done. unfold PrintfSuffixPost.vsnA_post. cbv zeta. repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI3|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [exact ST3|].
    split; [split; [exact SSP1 | exact SSP2]|].
    replace (n - 1)%Z with (n + -1)%Z by lia. exact DST3.
  Qed.
End VSNH.

End CANSEC1.

Local Ltac acc_hint ::= acc_hint_shadow.

Section CANSEC2. Context {rc : runConstT}.

Section ICVSNH.
  Hypothesis PCGH : inspect_args.
  Hypothesis LIBC : print_to_file.

  Lemma icvsnH_epi : forall (RNG : footprint)
      (rstk rpfx : region)
      (DLO DHI DRLO DRHI : Z)
      (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (D n A VA : Z)
      (junk : list byte)
      (fmt : list Z)
      (slots : list word)
      (args : list parg)
      (ps : list (list Z))
      (r lo : Z)
      (canary : word)
      (m0 x28 : mem)
      (Hn : 1 <= n < 2 ^ 31)
      (PSTR : pc_str RNG m A fmt)
      (HSS : A + zlength fmt + 1 <= AddrAUS.d__ZTVN11__sanitizer17SymbolizerProcessE + 48)
      (P1 : Printf_model2.pass1_ok2 (fmt ++ [0]) = true)
      (PP : Printf_model2.printf_pieces2 (fmt ++ [0]) args = Some (ps, r))
      (FPC : fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [])
      (PCA : pc_argsH RNG m slots args)
      (AOK : args_ok3 0 0 0 D n RNG m lo (bv_unsigned sp) 0 slots args)
      (LO : lo <= bv_unsigned sp - 8064)
      (KH : KHIGH <= lo)
      (SPHI : bv_unsigned sp < 2 ^ 47)
      (m3 : mem)
      (SSP1 : rw_cells asegs m3 (addr! got_ssp) [C8 (Z_to_bv 64 AddrAUS.d___stack_chk_guard)])
      (SSP2 : rw_cells asegs m3 AddrAUS.d___stack_chk_guard [C8 canary])
      (FRM : frm0 fc)
      (HD : AddrAUS.img_hi <= D)
      (HDhi : D + n <= 2 ^ 47)
      (SEPD0 : D + n <= lo \/ bv_unsigned sp <= D)
      (HVA : bv_unsigned sp <= VA)
      (VAHI : VA + 8 * zlength slots <= 2 ^ 47)
      (SEPDV : hideA (D + n <= VA \/ VA + 8 * zlength slots <= D))
      (ENV : ashenv m)
      (RCS : rclean m rstk)
      (RSlo : r_lo rstk <= lo)
      (RShi : bv_unsigned sp <= r_hi rstk)
      (RCP : rclean m rpfx)
      (RPF : inreg rpfx AddrAUS.a_printf_core_3 9)
      (RCD : rclean m {| r_lo := DLO; r_hi := DHI; r_rlo := DRLO; r_rhi := DRHI |})
      (RDI : DLO <= D /\ D + n <= DHI)
      (RGstk : rng RNG lo (bv_unsigned sp - lo))
      (RGimg : rng_aimg RNG)
      (RGva : rng RNG VA (8 * zlength slots))
      (RGD : rng RNG D n)
      (RRS : rrng RNG rstk)
      (RRP : rrng RNG rpfx)
      (RRD : rng RNG (shad DRLO) (shad DRHI - shad DRLO))
      (GLO : AddrAUS.img_hi <= lo)
      (Rq : 0 <= bv_unsigned sp < 2 ^ 64)
      (DB : 0 <= D /\ D + Z.of_nat (Z.to_nat n + 0) <= 2 ^ 64)
      (SHD : shclean m DLO DHI DRLO DRHI)
      (LTD : DLO < DHI)
      (UD : unpoisoned m DLO DHI)
      (HU1 : DRLO <= DLO)
      (HU2 : DHI <= DRHI)
      (HU3 : DRLO mod 64 = 0)
      (HU4 : DRHI mod 64 = 0)
      (HU5 : 0 <= DRLO)
      (HU6 : DRHI <= KEND)
      (WRD : wr_at asegs m3 (shad DRLO) (shad DRHI - shad DRLO))
      (ABD : app_blk DLO DHI)
      (UD1 : unpoisoned m D (D + n))
      (ABD1 : app_blk D (D + n))
      (DAPP : D + n + 8 <= KLOW \/ KHIGH <= D)
      (AW : appW [(lo, bv_unsigned sp); (D, D + n)])
      (AS : ashsafe [(lo, bv_unsigned sp); (D, D + n)])
      (HW : Forall (fun iv : Z * Z => GLOBALS_TOP <= iv.1) [(lo, bv_unsigned sp); (D, D + n)])
      (GOT : rt_got m3)
      (SHB : rw_cells asegs m3 AddrAUS.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)])
      (INI : rt_inited m3)
      (LAY : rw_cells asegs m3 AddrAUS.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 140737488355327); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)])
      (RPV : rt_real_printf m3)
      (CKP : rw_cells asegs m3 (addr! (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)) [C4 (Z_to_bv 64 0); C1 (Z_to_bv 8 1); CB 3 (repeat (Z_to_bv 8 0) 3)])
      (MU : munch [(lo, bv_unsigned sp); (D, D + n)] m m3)
      (WM : wmono asegs m m3)
      (junk0 jlo jhi : list byte)
      (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word)
      (POST : rt_inited m3)
      (x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (MI : mem_inv asegs x28)
      (y5 y6 y7 d1 d2 d3 d4 d5 d6 d7 y28 y29 y30 y31 : word)
      (Ft : bvmap 5 word)
      (fc' : bv 32)
      (MI3 : mem_inv asegs m3)
      (FRM' : frm0 fc')
      (FOK : forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      (ST3 : stk asegs m3 lo (bv_unsigned sp + -2160))
      (SSP3 : ssp_cells m3 canary)
      (DST3 : rw_cells asegs m3 D [CB (Z.to_nat (zlength (concat ps) `min` (n - 1))) (zb (firstn (Z.to_nat (zlength (concat ps) `min` (n - 1))) (concat ps))); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n - 1 - zlength (concat ps) `min` (n - 1))) (skipn (Z.to_nat (Z.min (zlength (concat ps)) (n - 1))) (skipn 1 junk))])
      (LR : r = zlength (concat ps))
      (LR0 : 0 <= r)
      (RMAX : r <= INT_MAX)
      (UD3 : unpoisoned m3 D (D + n))
      (WRD3 : wr_at asegs m3 (shad DRLO) (shad DRHI - shad DRLO))
      (FR : rw_cells asegs m3 (bv_unsigned sp + -2160) [CB 2064 jlo; C8 (Z_to_bv 64 VA); C8 (Z_to_bv 64 VA); CB 8 (skipn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 (firstn 64 (firstn 72 (firstn 80 (firstn 88 jhi)))))))))); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (mc' : mem) (y1 y0 y2 y3 y9 y11 y12 y13 y14 y15 y16 y17 y18 y21 y22 y4 y8 y10 y19 : word), munch [(bv_unsigned sp + -2160 - 80, bv_unsigned sp + -2160)] m3 mc' -> wmono asegs m3 mc' -> mem_inv asegs mc' -> stk asegs mc' lo (bv_unsigned sp + -2160) -> evtF asegs RNG (PrintfSuffixPost.vsnA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m junk) (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp y0 y2 y3 sp y9 (Z_to_bv 64 r) y11 y12 y13 y14 y15 y16 y17 y18 (Z_to_bv 64 n) (Z_to_bv 64 AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE) y21 y22 s7 s8 s9 s10 s11 y4 y8 y10 y19) Ft (Z_to_bv 64 (AddrAUS.f____interceptor_vsnprintf + 252)) fc' None mc' (seg_rom asegs)).
  Proof.
    intros RNG rstk rpfx DLO DHI DRLO DRHI ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m D n A VA junk fmt slots args ps r lo canary m0 x28 Hn PSTR HSS P1 PP FPC PCA AOK LO KH SPHI m3 SSP1 SSP2 FRM HD HDhi SEPD0 HVA VAHI SEPDV ENV RCS RSlo RShi RCP RPF RCD RDI RGstk RGimg RGva RGD RRS RRP RRD GLO Rq DB SHD LTD UD HU1 HU2 HU3 HU4 HU5 HU6 WRD ABD UD1 ABD1 DAPP AW AS HW GOT SHB INI LAY RPV CKP MU WM junk0 jlo jhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 POST x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 MI y5 y6 y7 d1 d2 d3 d4 d5 d6 d7 y28 y29 y30 y31 Ft fc' MI3 FRM' FOK ST3 SSP3 DST3 LR LR0 RMAX UD3 WRD3 FR.
      intros mc' q1 q5 q6 q7 q9 q11 q12 q13 q14 q15 q16 q17 q18 q21 q22 q28 q29 q30 q31 MUw WMw MIw STw.
      lazymatch type of FR with rw_cells _ _ _ ?cs =>
        assert (FRw : rw_cells asegs mc' (bv_unsigned sp + -2160) cs)
          by (eapply rw_cells_transport; [exact FR | exact MUw | exact WMw | cbn [disjoint_from]; lia]) end.
      assert (DSTw : rw_cells asegs mc' D [CB (Z.to_nat (Z.min (zlength (concat ps)) (n - 1))) (zb (firstn (Z.to_nat (Z.min (zlength (concat ps)) (n - 1))) (concat ps)));
                                         CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n - 1 - Z.min (zlength (concat ps)) (n - 1))) (skipn (Z.to_nat (Z.min (zlength (concat ps)) (n - 1))) (skipn 1 junk))])
        by (eapply rw_cells_transport; [exact DST3 | exact MUw | exact WMw | cbn [disjoint_from cells_size csize Nat.add]; lia]).
      assert (SSP1w : rw_cells asegs mc' (addr! got_ssp) [C8 (Z_to_bv 64 AddrAUS.d___stack_chk_guard)])
        by (eapply rw_cells_transport; [exact SSP1 | exact MUw | exact WMw | cbn [disjoint_from cells_size csize Nat.add]; lia]).
      assert (SSP2w : rw_cells asegs mc' AddrAUS.d___stack_chk_guard [C8 canary])
        by (eapply rw_cells_transport; [exact SSP2 | exact MUw | exact WMw | cbn [disjoint_from cells_size csize Nat.add]; lia]).
      do 12 zs.

      lazymatch type of FRw with rw_cells _ _ _ ?cs =>
        assert (CSZ : Z.of_nat (cells_size cs) = 2160) by (vm_compute; reflexivity) end.
      eapply stk_release in FRw; [ | exact STw | lia ]. clear STw. rename FRw into STw.
      rewrite CSZ in STw. clear CSZ.
      replace (bv_unsigned sp + -2160 + 2160)%Z with (bv_unsigned sp) in STw by ring.
      try replace (bv_unsigned sp + -2160 + 128 + 2032)%Z with (bv_unsigned sp) by lia. rewrite ?(Z_to_bv_bv_unsigned sp).
      apply evtF_done. unfold PrintfSuffixPost.vsnA_post. cbv zeta. repeat (lazymatch goal with |- ex _ => eexists end).
      split; [cbv delta [mkR]; reflexivity|].
      split. { eapply munch_trans; [exact MU | eapply munch_weaken; [|exact MUw]]. unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia. }
      split; [eapply wmono_trans; [exact WM | exact WMw]|]. split; [eassumption|]. split; [exact FRM'|]. split; [exact FOK|].
      split; [eassumption|]. split; [split; [exact SSP1w | exact SSP2w]|]. exact DSTw.
  Qed.

  Theorem vsnprintf_interceptor : fixed_interceptor_statement.
  Proof.
    unfold fixed_interceptor_statement. intros until canary.
    intros -> -> -> -> DST Hn PSTR HSS P1 PP STAR FPC VAA PCA AOK ST LO KH SPHI SSP MI FRM HD HDhi SEPD0 HVA VAHI SEPDV
      ENV RCS RSlo RShi RCP RPF RCD RDI RGstk RGimg RGva RGD RRS RRP RRD.
    unfold ICVSN_DEPTH, GLOBALS_TOP, STATIC_SPLIT in *.
    assert (GLO : AddrAUS.img_hi <= lo) by (unfold KHIGH in KH; lia).
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
    unfold va_area in VAA. destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

    pose proof (rclean_shclean _ _ RCD) as SHD. pose proof (rclean_lt _ _ RCD) as LTD.
    destruct RDst as [DLO DHI DRLO DRHI]. unfold inreg, rrng in RDI, RRD. cbn [r_lo r_hi r_rlo r_rhi] in *.
    pose proof SHD as SHD0. destruct SHD0 as (UD & HUD & WRD & ABD).
    pose proof (unpoisoned_sub _ _ _ D (D + n) UD ltac:(lia) ltac:(lia)) as UD1.
    pose proof (app_blk_sub _ _ D (D + n) ABD ltac:(lia) ltac:(lia) ltac:(lia)) as ABD1.
    assert (DAPP : D + n + 8 <= KLOW \/ KHIGH <= D) by (clear - ABD RDI; unfold app_blk in *; lia).
    assert (AW : appW [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { apply appW_cons; [right; exact KH|]. apply appW_cons; [|apply appW_nil]. cbn [fst snd]. lia. }
    assert (AS : ashsafe [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { apply ashsafe_cons_high; [lia|]. apply ashsafe_cons_high; [lia|]. apply ashsafe_nil. }
    assert (HW : Forall (fun iv => GLOBALS_TOP <= fst iv) [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { unfold GLOBALS_TOP. repeat constructor; cbn [fst]; lia. }
    assert (PDW : I_pcgWalkH.pc_argsH_disj [(lo, bv_unsigned sp); (D, D + n)]%Z slots args).
    { eapply args_ok3_disjH; [exact AOK|]. intros x L X0 L1 XH S1 S2 S3 S4 S5. cbn [disjoint_from]. repeat split; lia. }

    pose proof ENV as ENVc. destruct ENVc as (GOT & RIC & SHB & INI & LAY & RMEM & RPV & WCS & RRDc & C1 & C2 & C3 & CKP & C5).
    clear RIC RMEM WCS RRDc C1 C2 C3 C5.

    change (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)
      with (addr! (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)) in CKP.
    recell CKP 0%nat 1%nat [C4 (Z_to_bv 64 0); C1 (Z_to_bv 8 1); CB 3 (repeat (Z_to_bv 8 0) 3)].
    pose proof (munch_refl [(lo, bv_unsigned sp); (D, D + n)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.

    carve_frame 2160%nat ST.

    apply (rw_cells_split_CB asegs _ _ [] 2160%nat _ [] [2064; 96]%nat) in FR; [|reflexivity]. cbn [app mk_CB_cells] in FR.
    apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FR. destruct FR as [FRlo FR].
    match type of FRlo with rw_cells _ _ _ [CB _ ?j] => set (jlo := j) in * end. clearbody jlo.
    match type of FR with rw_cells _ _ _ [CB _ ?j] => set (jhi := j) in FR end. clearbody jhi.
    assert (CSlo : Z.of_nat (cells_size [CB 2064 jlo]) = 2064) by (vm_compute; reflexivity).
    rewrite CSlo in FR. replace (bv_unsigned sp + -2160 + 2064)%Z with (bv_unsigned sp + -96)%Z in FR by lia.
    pose proof (munch_refl [(lo, bv_unsigned sp + -2160); (bv_unsigned sp + -96, bv_unsigned sp); (D, D + n)]%Z m) as MUf.
    pose proof (wmono_refl asegs m) as WMf.
    match type of FRlo with ?T => change T with (hideA T) in FRlo end.

    match type of SEPDV with ?T => change T with (hideA T) in SEPDV end.
    match type of DAPP with ?T => change T with (hideA T) in DAPP end.
    zs. zs. zs. zs. zs. zs.
    zs. zs. zs. zs. zs. zs.
    zs. zs. zs. zs. zs. zs.
    call_sp tryinit_spec.
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact KH | exact RGimg | (eapply rng_sub'; [exact RGstk | lia]) | lia
               | match goal with |- ?g => idtac "TRY-OPEN:" g; fail 1 end ].
    zs. if_lit.
    zs. zs. zs. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.I_printf_lib.unsigned_lit8 by lia. zs. zs. if_lit.
    zs. zs. zs. zs. zs.

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV1;
      pose proof (pc_str_munch _ _ _ _ _ _ PSTR MU WM AW HW) as PSTR1;
      pose proof (pc_argsH_munch _ _ _ _ _ _ PCA MU WM AW PDW) as PCA1
    end.
    call_sp PCGH.
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end)
               | (lazymatch goal with |- I_pcgWalkH.pc_argsH_disj _ _ _ => idtac end)
               | reflexivity | exact PSTR1 | exact PCA1
               | exact P1 | exact PP | exact STAR | exact (proj2 STAR) | exact FPC
               | exact ENV1 | exact KH | exact RGimg | exact RGva
               | eassumption | (right; lia) | (eapply rng_sub'; [exact RGstk | lia]) | (unfold PCG_STK; lia) | lia
               | match goal with |- ?g => idtac "PCG-OPEN:" g; fail 1 end ].
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end)
               | (eapply args_ok3_disjH; [exact AOK | intros; cbn [disjoint_from]; repeat split; rewrite ?unsigned_lit by lia; lia])
               | match goal with |- ?g => idtac "PCG-OPEN2:" g; fail 1 end ].
    clear ENV1 PSTR1 PCA1.

    do 7 zs.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV2;
      pose proof (pc_str_munch _ _ _ _ _ _ PSTR MU WM AW HW) as PSTR2;
      pose proof (pc_argsH_munch _ _ _ _ _ _ PCA MU WM AW PDW) as PCA2;
      pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2;
      pose proof (rclean_transport _ _ _ _ RCP MU WM AW) as RCP2;
      pose proof (rclean_transport _ _ _ _ RCD MU WM AW) as RCD2;
      pose proof (args_ok3_frameA _ _ _ _ _ _ _ _ _ AOK MU WM AW) as AOK2
    end.
    unfold hideA in SEPDV, DAPP.
    pose proof (vsnprintf_body PCGH LIBC) as VSN. unfold fixed_body_statement in VSN.
    eapply evtF_cut.
    { eapply (VSN RNG rstk rpfx (mkRegion DLO DHI DRLO DRHI)) with (D := D) (n := n) (A := A) (VA := VA) (junk := junk) (fmt := fmt)
          (slots := slots) (args := args) (ps := ps) (r := r) (lo := lo) (canary := canary).
      all: unfold VSN_DEPTH, STATIC_SPLIT, GLOBALS_TOP, inreg, rrng in *; cbn [r_lo r_hi r_rlo r_rhi]; rewrite ?unsigned_lit by lia.
      all: first [ reflexivity | (rewrite ?Z_to_bv_bv_unsigned; reflexivity) | (unfold ssp_cells; split; eassumption)
                 | exact PSTR2 | exact PCA2 | exact P1 | exact PP | exact STAR | exact (proj2 STAR) | exact FPC | exact ENV2 | exact RCS2 | exact RCP2 | exact RCD2
                 | exact RPF | exact KH | exact RGimg | exact RGva | exact RGD | exact RRS | exact RRP | exact RRD
                 | (eapply args_ok3_spw; [exact AOK2 | lia])
                 | (eapply rng_sub'; [exact RGstk | lia])
                 | eassumption | lia
                 | match goal with |- ?g => idtac "VSN-OPEN:" g; fail 1 end ]. }
    clear VSN ENV2 PSTR2 PCA2 RCS2 RCP2 RCD2 AOK2.
    cbv beta. intros ms' P. unfold PrintfSuffixPost.vsnA_post in P. cbv zeta in P. rewrite ?unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & m3 & -> &
                   MUc & WMc & MI3 & FRM' & FOK & ST3 & SSP3 & DST3).

    clear VAA DST.
    match type of SEPDV with ?T => change T with (hideA T) in SEPDV end.
    match type of DAPP with ?T => change T with (hideA T) in DAPP end.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m3 MUc WMc; clear MUc WMc end.
    unfold hideA in DAPP.
    fix_ret.
    pose proof (Printf_sn2.printf_pieces2_length _ _ _ _ PP) as LR. pose proof (zlength_nonneg (concat ps)) as LR0. rewrite <- LR in LR0.
    assert (RMAX : r <= 2147483647).
    { pose proof (Printf_bytes2.printf_pieces2_r_max _ _ _ _ PP) as RL. unfold INT_MAX in RL. exact (proj2 RL). }

    pose proof (unpoisoned_munch _ _ _ _ _ UD1 MU ltac:(cbn [disjoint_from]; rewrite !shad_div; unfold ASHOFF; clear - DAPP HD HDhi KH LO GLO Rq; unfold KLOW, KHIGH in *; Z.div_mod_to_equations; lia)) as UD3.
    pose proof WRD as WRD3.
    destruct HUD as (HU1 & HU2 & HU3 & HU4 & HU5 & HU6).

    unfold hideA in FRlo.
    eapply rw_cells_transport in FRlo; [ | exact MUf | exact WMf | rewrite CSlo; cbn [disjoint_from]; lia ].
    clear MUf WMf.
    lazymatch type of FR with rw_cells _ ?mm _ ?cs =>
      assert (FRj : rw_cells asegs mm (bv_unsigned sp + -2160) ([CB 2064 jlo] ++ cs))
        by (apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact FRlo | rewrite CSlo;
            replace (bv_unsigned sp + -2160 + 2064)%Z with (bv_unsigned sp + -96)%Z by lia; exact FR]) end.
    clear FR FRlo CSlo. rename FRj into FR. cbn [app] in FR.

    assert (EPI : forall (mc' : mem) (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y21 y22 y28 y29 y30 y31 : word),
      munch [(bv_unsigned sp + -2160 - 80, bv_unsigned sp + -2160)] m3 mc' -> wmono asegs m3 mc' -> mem_inv asegs mc' ->
      stk asegs mc' lo (bv_unsigned sp + -2160) ->
      evtF asegs RNG (PrintfSuffixPost.vsnA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m junk)
        (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp y5 y6 y7 sp y9 (Z_to_bv 64 r) y11 y12 y13 y14 y15 y16 y17
                 y18 (Z_to_bv 64 n) (Z_to_bv 64 AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE) y21 y22 s7 s8 s9 s10 s11 y28 y29 y30 y31)
            Ft (Z_to_bv 64 (AddrAUS.f____interceptor_vsnprintf + 0xfc)) fc' None mc' (seg_rom asegs))).
    {
      exact (icvsnH_epi RNG rstk rpfx DLO DHI DRLO DRHI ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m D n A VA junk fmt slots args ps r lo canary m0 x28 Hn PSTR HSS P1 PP FPC PCA AOK LO KH SPHI m3 SSP1 SSP2 FRM HD HDhi SEPD0 HVA VAHI SEPDV ENV RCS RSlo RShi RCP RPF RCD RDI RGstk RGimg RGva RGD RRS RRP RRD GLO Rq DB SHD LTD UD HU1 HU2 HU3 HU4 HU5 HU6 WRD ABD UD1 ABD1 DAPP AW AS HW GOT SHB INI LAY RPV CKP MU WM junk0 jlo jhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 POST x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 MI y5 y6 y7 d1 d2 d3 d4 d5 d6 d7 y28 y29 y30 y31 Ft fc' MI3 FRM' FOK ST3 SSP3 DST3 LR LR0 RMAX UD3 WRD3 FR). }

    assert (RDb : DRLO <= D /\ D + n <= DRHI /\ DRLO mod 64 = 0 /\ DRHI mod 64 = 0 /\ 0 <= DRLO /\ DRHI <= KEND) by lia.

    zs. if_cases K0; zify_cond K0. { exfalso. rewrite ?signed_lit_small64 in K0 by lia. lia. }
    zs. zs. zs.
    destruct (Z.lt_ge_cases (r + 1) 2147483648) as [RS | RB].
    - rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.SFW1_lemmas.swrap32_small (r + 1)) by lia.
      if_cases K1; zify_cond K1.
      +
        zs. zs. zs. zs. zs. if_cases K1b; zify_cond K1b; [ | exfalso; rewrite ?zb_lxor_ones in K1b by lia; lia ].
        eapply (wchk RNG gp tp Ft fc' lo (bv_unsigned sp + -2160) D n r DRLO DRHI s8 s9 s10 s11).
        all: first [ exact EPI | exact KH | exact UD3 | exact WRD3 | exact ABD1 | exact RGimg | exact RRD | exact RDb
                   | eassumption | (eapply rng_sub'; [exact RGstk | lia]) | lia
                   | match goal with |- ?g => idtac "W1-OPEN:" g; fail 1 end ].
      +
        zs. zs. zs. zs. if_cases K1b; zify_cond K1b; [ exfalso; rewrite ?zb_lxor_ones in K1b by lia; lia | ].
        eapply (wchk RNG gp tp Ft fc' lo (bv_unsigned sp + -2160) D n r DRLO DRHI s8 s9 s10 s11).
        all: first [ exact EPI | exact KH | exact UD3 | exact WRD3 | exact ABD1 | exact RGimg | exact RRD | exact RDb
                   | eassumption | (eapply rng_sub'; [exact RGstk | lia]) | lia
                   | match goal with |- ?g => idtac "W2-OPEN:" g; fail 1 end ].
    -
      assert (Er : r = 2147483647) by lia. clear LR LR0 RMAX RB. subst r.
      change (bv_swrap 32 (2147483647 + 1)) with (-2147483648).
      if_cases K1; zify_cond K1; [ exfalso; clear - K1 Hn; lia | ].
      zs. zs. zs. zs. if_cases K1b; zify_cond K1b; [ exfalso; rewrite ?zb_lxor_ones in K1b by lia; lia | ].
      eapply (wchk RNG gp tp Ft fc' lo (bv_unsigned sp + -2160) D n 2147483647 DRLO DRHI s8 s9 s10 s11).
      all: first [ exact EPI | exact KH | exact UD3 | exact WRD3 | exact ABD1 | exact RGimg | exact RRD | exact RDb
                 | eassumption | (eapply rng_sub'; [exact RGstk | lia]) | lia
                 | match goal with |- ?g => idtac "W3-OPEN:" g; fail 1 end ].
  Qed.
End ICVSNH.

End CANSEC2.
