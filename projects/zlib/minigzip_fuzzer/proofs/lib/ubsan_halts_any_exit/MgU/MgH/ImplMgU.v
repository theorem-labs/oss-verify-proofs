(** * MgU.MgH.ImplMgU — H-ubsan U6's closed impl in        's IMPL_U_STMT form (       , 2026-11-04;         03:20Z)

    [impl_u_of_prem : U6_PREM -> <IMPL_U_STMT's body>]: the statement is        's MgEqU/MgEqLinkU [IMPL_U_STMT]
    (c19d2e60), its body written out word for word, so E4 is [exact (impl_u_of_prem HU)] there (IMPL_U_STMT unfolds
    to it).  The proof is MgU/MgH/ImplMgClosed's [impl_mg_closed] at the one premise [U6_PREM] (MgU/MgH/MgUPrem; its
    ten callee contracts are [mk_u6_prem]'s arguments, MgU/MgH/MgUPremLaws).  No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Ceiling Image Stage.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgDrvDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require MgUPrem ImplMgClosed.
Open Scope Z_scope.

Local Notation UPC := Tgt_minigzip_fuzzer_ubsan.M.init_pc.
Local Notation UPH := Tgt_minigzip_fuzzer_ubsan.M.phdrs.

Theorem impl_u_of_prem : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgUPrem.U6_PREM ->
  forall (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat) (en : ExecEntry) (inp : ProcInput)
         (mo : Model),
  gfd_ok (gs_init usegs mo) ->
  valid_entry (mkImage usegs UPC UPH) en inp ->
  valid_input inp ->
  impl usegs (at_node usegs)
    (@prog_mg (ceiling_of_sp (bv_unsigned (en_sp en))) _ _
       (@gr_opsMg (ceiling_of_sp (bv_unsigned (en_sp en))) vsnprintf) gfuel gm_strerrorW emit_out_mg
       usegs ustage_mg mo (in_argv inp))
    (epost (fun (_ : unit) (_ : machine_state) => True)) (ms0 usegs UPC UPH en inp).
Proof. intros HU vs gf. exact (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.ImplMgClosed.impl_mg_closed vs gf HU). Qed.
