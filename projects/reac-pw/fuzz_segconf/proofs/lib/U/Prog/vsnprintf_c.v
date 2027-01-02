(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/cjson/cjson_read_fuzzer/lib/P/F_vsnprintf.v, with its module paths and module names changed; 710 of its 816 lines of code are new or changed and 1295 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/libreac/fuzz_boxreg/lib/CJ/RL/GX/Printf_text.v, with its module paths and module names changed; 57 of its 133 lines of code are new or changed and 740 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/reac-pw/fuzz_link/lib/Prog/printf_facts_c.v; 27 of its 44 lines of code are new or changed and 116 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/reac-pw/fuzz_link/lib/Prog/snprintf_ro_c.v; 11 of its 31 lines of code are new or changed and 24 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/reac-pw/fuzz_link/lib/Prog/snprintf_stk_c.v, with its module paths changed; 13 of its 35 lines of code are new or changed and 9 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/reac-pw/fuzz_segconf/lib/Prog/snprintf_m_c.v, with its module paths changed; 12 of its 37 lines of code are new or changed and 10 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: module names: MemNorm in place of a removed file with the same code. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Lib Require Import PropExec MState Mem Exec Frame Step Cells FP Arr.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.U Require Import Img0.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib Require MemNorm.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.Lib Require ITree.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.Spec Require Prelim.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.GX Require Printf_model G_printf_core_common.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.U.Prog Require Import printf_facts_c snprintf_c printf_model_c.
Import ListNotations.
Open Scope Z_scope.

(** vsnprintf entered with a caller's va_list (musl: vsnprintf(s, n, fmt, ap)), as reac_segconf.c's refuse calls
    it: a0 = dst, a1 = n, a2 = fmt, a3 = ap = the address VA of the caller's saved variadic slots. The output is
    exact: the full model text [o] of [printf_model] over the format and the arguments the slots hold, cut to the
    buffer as [firstn (n - 1) o ++ [0]], and the return value [r] the model gives. *)
Definition VSNPRINTF : Z := 0x1e490.
Definition VSNPRINTF_K : Z := 5856.

Definition vsnprintf_contract : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (canary : word)
         (fmt : list Z) (slots : list word) (args : list Printf_model.parg) (r : Z) (o : list Z) (junk : list byte),
    let S := bv_unsigned sp in let D := bv_unsigned a0 in let n := bv_unsigned a1 in let VA := bv_unsigned a3 in
    bytes_at rsegs m (bv_unsigned a2) (pf_bytes (fmt ++ [0])) ->
    RO_LO <= bv_unsigned a2 -> bv_unsigned a2 + Z.of_nat (length fmt) + 1 <= RO_END ->
    Forall (fun c => 0 <= c < 256) fmt -> Printf_model.pass1_ok (fmt ++ [0]) = true ->
    bytes_at rsegs m VA (u64s slots) -> S <= VA -> VA + 8 * Z.of_nat (length slots) < 2^63 ->
    pm_args_ok m S lo D n slots args ->
    Printf_model.printf_model (St:=list Z) (G_printf_core_common.G_printf_iface.OUT_snf (Prelim.zlength o))
      G_printf_core_common.G_printf_iface.OUTFP_snf (fmt ++ [0]) args []
      = ITree.Ret (ITree.Exc.Ok (r, o)) ->
    rw_cells rsegs m D [CB (Z.to_nat n) junk] ->
    1 <= n < 2^31 ->
    0 < D -> (D + n <= lo \/ VA + 8 * Z.of_nat (length slots) <= D) -> pf_img_free D n ->
    stk rsegs m lo S -> lo <= S - VSNPRINTF_K -> IMG_END <= lo -> S < 2^63 ->
    frm0 fc -> mem_inv rsegs m -> MemNorm.task_mem rsegs m ->
    bytes_at rsegs m GOT_GUARD (le8 (Z_to_bv 64 GUARD)) -> bytes_at rsegs m GUARD (le8 canary) ->
    evt rsegs (printf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo D r
                 (firstn (Z.to_nat (n - 1)) o) m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 VSNPRINTF) fc None m (seg_rom rsegs)).
