(* Segment P05 of fuzz_ctrl LLVMFuzzerTestOneInput (ubsan, libreac v1.9.0): [0x13750, 0x1375c], U13750 -> U13760
   (#33: fragment's -1 = s0; reac_ports_parse(sp+192, 0) = -1, no write). *)
From Stdlib Require Import ZArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.U.Reusable Require Import YK11 YK0o YK0s YK15 YM06 YP09.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib Require Import A.Reusable.YO0i A.Reusable.YO0f U.Reusable.YO0d U.Reusable.YO05
U.Reusable.YO0p U.Reusable.YO0j U.Reusable.YO0m U.Reusable.YO0l U.Reusable.YO0n U.Reusable.YO0k U.Reusable.YO0o U.Reusable.YO09.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.U.Reusable Require Import YL01 YL00 YL0g YI06 YI16 YI14.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.U.Reusable Require Import YM05 YL0i.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.U Require Import Contract Img0 FrameAPI.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.Lib Require Import PropExec MState Mem Exec Frame Step Cells Tac.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.Lib Require Regs6ss RegisterBridge.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.Prog Require Import RcLeaf.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.U.Prog Require Import SlotModel SlotInvCF reac_ports_parse_c.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.U.Prog.SegCF Require Import Tac_slot Tac_u3.
Import ListNotations.
Open Scope Z_scope.

Lemma p05_nok : forall p bs, ports_ok p 0 bs = false.
Proof.
  intros p bs. unfold ports_ok. replace (negb (0 =? 0)) with false by reflexivity.
  rewrite Bool.andb_false_r. reflexivity.
Qed.

Lemma p05_evt : reac_ports_parse_contract ->
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (spv : Z),
    sp = Z_to_bv 64 spv -> a0 = Z_to_bv 64 (-1) -> s0 = Z_to_bv 64 (-1) -> 0 <= spv -> spv + 1936 <= 2 ^ 64 ->
    evt rsegs
      (fun ms' => exists (t0' t1' a1' a2' a3' a4' a5' a6' a7' : word),
         ms' = MS (mkR (Z_to_bv 64 0x13760) sp gp tp t0' t1' t2 s0 s1 (Z_to_bv 64 (-1))
                       a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 0x13760) fc None m (seg_rom rsegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x13750) fc None m (seg_rom rsegs)).
Proof.
  intros PP ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m spv -> -> -> Hlo Hsp.
  step. if_false. do 3 step.
  eapply evt_cut.
  { eapply PP with (p := spv + 192) (q := 0) (bs := repeat (Z_to_bv 8 0) 20).
    all: first [ reflexivity | lia | (intros _ Hq; exfalso; apply Hq; reflexivity) ]. }
  intros ms' (t0' & t1' & a2' & a3' & a4' & a5' & a6' & a7' & m' & E & Hm).
  rewrite p05_nok in E, Hm. subst ms' m'.
  replace (ret_pc (Z_to_bv 64 0x13760)) with (Z_to_bv 64 0x13760) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  apply evt_done. do 9 eexists. reflexivity.
Qed.

Section P05.
Context {fx : FPState} {rc : RunCeil}.
Variable B : malloc_syms.
Variable APIf : forall rc : RunCeil, AllocAPI B.
Context {LS : lib_shape} {SH : sink_head} {SK : sink_syms}.
Variables ra empty : Z.
Hypothesis FF : frame_facts B APIf LS SH SK ra empty.
Hypothesis PP : reac_ports_parse_contract.

Lemma seg_P05 : Hcut B APIf ra (Inv_U13760 B APIf ra empty) -> Hcut B APIf ra (Inv_U13750 B APIf ra empty).
Proof.
  intros H g c (L & A & regs & mem & md & -> & HFR & HP & HP0 & HPZ & H8 & H10).
  destruct (sl_fr_bnd B APIf ra empty FF _ _ _ _ _ _ _ HFR) as (Hsp & H16 & HSK & HS47 & HMI).
  unfold SLOT_K, SLOT_STACK, SL_TOP, fsp, SLOT_FRAME in *.
  eapply (u3_mid B APIf ra empty FF g [] L A regs mem md _ []); [exact HFR | exact HP | | | |].
  - intros x Hx O. refine (u3_fp g _ x _ Hx O). apply Forall_nil.
  - rewrite sl_mkR_of.
    apply (p05_evt PP) with (spv := g_S g - 1936); [exact Hsp | exact H10 | exact H8 | lia | lia].
  - intros ms (? & ? & ? & ? & ? & ? & ? & ? & ? & ->).
    do 3 eexists. split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl|].
    split; [reflexivity|]. split; reflexivity.
  - intros R pc' m0' regs' m' HQ Hx Hrel MU' HFR'.
    destruct HQ as (? & ? & ? & ? & ? & ? & ? & ? & ? & HE).
    injection HE; intros; subst.
    apply H. exists L, A, regs', m', md.
    split; [reflexivity|]. split; [exact HFR'|]. split; [exact HP|]. split; [|split].
    + apply (u3_P0_keep g regs regs' mem m' [] HP0 MU' I).
      * rewrite (sl_getr_eqv _ _ _ Hx). reflexivity.
      * rewrite (sl_getr_eqv _ _ _ Hx). reflexivity.
    + exact (u3_PZ_keep g 0xee mem m' [] HPZ MU' I I).
    + unfold rg. rewrite (sl_getr_eqv _ _ _ Hx). reflexivity.
Qed.

End P05.
