(*         TRIAL 2026-10-30 (ZI_INFLATE_P converter route): J6S/InflA_Term carried to the dsl plain image by        's pipeline
(* symoff: moved to the 1.4 link (zl14-85kb) *)
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5 11db04b691a4262eab0cf7f64c3616fe *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p InflArmLib6p.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Section ArmTerm.

  (* [comment removed for export] *)
  Lemma arm_dead_sim : forall m, m = SYNC -> arm_stmt m.   (* P2-A (J6U's E12): SYNC only; FLAGS .. HCRC are live *)
  Proof.
    intros m Hm v w R M C Hmode HE HP. exfalso.
    destruct HE as (_ & _ & HX & _). destruct w as [s c r]. open_lx HX. cbn [w_s] in Hmode.
    rewrite Hmode in Xlive. unfold live_mode in Xlive. exact (Xlive Hm).
  Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

  (* [comment removed for export] *)
  Theorem arm_BAD_sim : arm_stmt BAD.
  Proof.
    intros v w R M C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_ref (cv_flush v) BAD) with arm_BAD.
    unfold arm_BAD. rewrite abind_run, ur_eq, aleave_eq.
    destruct HE as (HM & HRC & HX & (HF & HV & G8)).
    exists R, M, pc6p_leave. split; [change (arm6p_pc BAD) with pc6p_leave; apply mst_refl|].
    cbn [arm_post]. split; [reflexivity|]. split; [| apply MFRAME_refl].
    split; [eapply LMEM_regs; [exact HM | reflexivity ..]|].
    split.
    { open_lx HX. unfold LX; cbn [w_s w_c w_r ir_out ir_left ir_in ir_ret irset_ret]. destruct r; cbn in *.
      refine (conj Xwrap (conj Xwbits (conj Xlive (conj Xflags (conj Xin (conj _ (conj Xmsg (conj Xhd (conj _ Xfg))))))))); [unfold Z_DATA_ERROR; lia | bk_side]. }
    split; [apply same_blocks_refl|].
    open_fix HF. open_vars HV. unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_ret irset_ret].
    destruct r; cbn in *. repeat (split; [assumption|]). exact (G8 Hmode).
  Qed.

  (* [comment removed for export] *)
  Theorem arm_DONE_sim : arm_stmt DONE.
  Proof.
    intros v w R M C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_ref (cv_flush v) DONE) with arm_DONE.
    unfold arm_DONE. rewrite abind_run, ur_eq, aleave_eq.
    destruct HE as (HM & HRC & HX & (HF & HV & G8)).
    change (arm6p_pc DONE) with (addr! (AddrP.f_inflate + 0x1d9c)).
    arm_begin C HM HRC HX HF HV HP.
    arm_symex ilS 4%nat (@nil bool) NoReads (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1d9c))) M s6p_rom) R' HR' Hfr Hms.
    all: try arm_side.
    exists R', M, pc6p_leave. split; [by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split; [| apply MFRAME_refl].
    split; [eapply LMEM_regs; [exact HM | reflexivity ..]|].
    split.
    { unfold LX; cbn [w_s w_c w_r ir_out ir_left ir_in ir_ret irset_ret]. destruct r; cbn in *.
      refine (conj Xwrap (conj Xwbits (conj Xlive (conj Xflags (conj Xin (conj _ (conj Xmsg (conj Xhd (conj _ Xfg))))))))); [unfold Z_STREAM_END; lia | bk_side]. }
    split; [apply same_blocks_refl|].
    symex_reg HR' (9%bv : reg) as G8'.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_ret irset_ret].
    destruct r; cbn in *.
    repeat match goal with |- _ /\ _ => split end;
      try (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end).
    exact G8'.
  Qed.

  (* [comment removed for export] *)
  Theorem arm_MEM_sim : arm_stmt MEM.
  Proof.
    intros v w R M C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_ref (cv_flush v) MEM) with arm_MEM.
    unfold arm_MEM, areturn.
    destruct HE as (HM & HRC & HX & (HF & HV & G8)).
    change (arm6p_pc MEM) with (addr! (AddrP.f_inflate + 0x1ca0)).
    assert (Eput : ic_next_out c = ir_put r).   (* P2-A (J6U's RR exits): pinvc's cinv at mode MEM *)
    { pose proof HP as HPx. destruct HPx as (_ & _ & _ & _ & _ & CIx & _). destruct CIx as (_ & _ & CM & _).
      cbn [w_s w_c w_r] in CM. rewrite Hmode in CM. exact (proj1 (CM ltac:(unfold MEM; lia))). }
    arm_begin C HM HRC HX HF HV HP.
    arm_symex ilS 4%nat (@nil bool) NoReads (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1ca0))) M s6p_rom) R' HR' Hfr Hms.
    all: try arm_side.
    exists R', M, pc6p_ret. split; [by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split; [| apply MFRAME_refl].
    split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl|].
    symex_reg HR' (21%bv : reg) as G20'.
    split; [| refine (conj _ (conj _ _)); [unfold Z_MEM_ERROR, Z_OK; lia | unfold Z_MEM_ERROR, Z_OK; lia | exact Eput]].
    unfold LREG_ret, INF_FRAME.
    repeat match goal with |- _ /\ _ => split end;
      try (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end).
    exact G20'.
  Qed.
End ArmTerm.
End FXG.
