(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_snprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
Open Scope Z_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

 
Definition prologue_at (pc frame : Z) : Prop :=
  option_map decode_any (fetch_word psegsUS (Z_to_bv 64 pc)) = Some (Some (OpImm ALU_ADD 2 2 (Z_to_bv 12 (- frame)), 4%Z)).

 
Definition GZINIT_FRAME_U : Z := 16.
Definition GZCOMP_FRAME_U : Z := 96.
Definition GZZERO_FRAME_U : Z := 48.
Definition GZWRITE_FRAME_U : Z := 64.
Definition GZWRITEF_FRAME_U : Z := 32.      
Definition GZERROR_FRAME_U : Z := 48.
Definition GZCLOSEW_FRAME_U : Z := 32.      
Definition TSWRITE_FRAME_U : Z := 80.       
Definition TSCLOSE_FRAME_U : Z := 16.       

Lemma gz_init_prologue_U : prologue_at AddrUS.f_gz_init GZINIT_FRAME_U.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gz_comp_prologue_U : prologue_at AddrUS.f_gz_comp GZCOMP_FRAME_U.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gz_zero_prologue_U : prologue_at AddrUS.f_gz_zero GZZERO_FRAME_U.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gz_write_prologue_U : prologue_at AddrUS.f_gz_write GZWRITE_FRAME_U.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gzwrite_prologue_U : prologue_at AddrUS.f_gzwrite GZWRITEF_FRAME_U.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gz_error_prologue_U : prologue_at AddrUS.f_gz_error GZERROR_FRAME_U.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gzclose_w_prologue_U : prologue_at AddrUS.f_gzclose_w GZCLOSEW_FRAME_U.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma tramp_sys_write_prologue_U : prologue_at AddrUS.f_tramp_sys_write TSWRITE_FRAME_U.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma tramp_sys_close_prologue_U : prologue_at (AddrUS.f_tramp_sys_close + 0x48) TSCLOSE_FRAME_U.
Proof. unfold prologue_at. vm_refl. Qed.

 
Definition TSWRITE_DEPTH_U : Z := TSWRITE_FRAME_U.
Definition TSCLOSE_DEPTH_U : Z := TSCLOSE_FRAME_U.
 
Definition GZERROR_DEPTH_U : Z :=
  Z.max (GZERROR_FRAME_U + Z.max RMalloc_iface.RFREE_STACK RMalloc_iface.RMALLOC_STACK) F_snprintf.SNP_DEPTH.
 
Definition GZINIT_DEPTH_U : Z :=
  GZINIT_FRAME_U + Z.max RMalloc_iface.RMALLOC_STACK (Z.max GZERROR_DEPTH_U (Z.max ZdStmtDU.ZD_STACK_U RMalloc_iface.RFREE_STACK)).


Definition GZCOMP_NOREC_DEPTH_U : Z :=
  GZCOMP_FRAME_U + Z.max GZINIT_DEPTH_U (Z.max TSWRITE_DEPTH_U (Z.max ZdStmtDU.ZD_STACK_U GZERROR_DEPTH_U)).
 
Definition GZCOMP_DEPTH_U : Z := GZCOMP_FRAME_U + GZCOMP_NOREC_DEPTH_U.
 
Definition GZZERO_DEPTH_U : Z := GZZERO_FRAME_U + Z.max GZINIT_DEPTH_U GZCOMP_DEPTH_U.
 
Definition GZWRITE_DEPTH_U : Z := GZWRITE_FRAME_U + Z.max GZINIT_DEPTH_U (Z.max GZZERO_DEPTH_U GZCOMP_DEPTH_U).
 
Definition GZWRITEF_DEPTH_U : Z := GZWRITEF_FRAME_U + Z.max GZERROR_DEPTH_U GZWRITE_DEPTH_U.
 
Definition GZCLOSEW_DEPTH_U : Z :=
  GZCLOSEW_FRAME_U + Z.max GZZERO_DEPTH_U (Z.max GZCOMP_DEPTH_U (Z.max ZdStmtDU.ZD_STACK_U
    (Z.max RMalloc_iface.RFREE_STACK (Z.max GZERROR_DEPTH_U TSCLOSE_DEPTH_U)))).

 
#[local] Ltac depth_lia := repeat split; apply Z.leb_le; vm_compute; reflexivity.

 
Lemma gz_error_depth_inst_U :
  GZERROR_FRAME_U + RMalloc_iface.RFREE_STACK <= GZERROR_DEPTH_U /\ GZERROR_FRAME_U + RMalloc_iface.RMALLOC_STACK <= GZERROR_DEPTH_U
  /\ GZERROR_FRAME_U + 0 <= GZERROR_DEPTH_U /\ F_snprintf.SNP_DEPTH <= GZERROR_DEPTH_U.
Proof. depth_lia. Qed.
Lemma gz_init_depth_inst_U :
  GZINIT_FRAME_U + RMalloc_iface.RMALLOC_STACK <= GZINIT_DEPTH_U /\ GZINIT_FRAME_U + GZERROR_DEPTH_U <= GZINIT_DEPTH_U
  /\ GZINIT_FRAME_U + ZdStmtDU.ZD_STACK_U <= GZINIT_DEPTH_U /\ GZINIT_FRAME_U + RMalloc_iface.RFREE_STACK <= GZINIT_DEPTH_U.
Proof. depth_lia. Qed.
Lemma tramp_sys_write_depth_inst_U : TSWRITE_FRAME_U + 0 <= TSWRITE_DEPTH_U.
Proof. depth_lia. Qed.
Lemma gz_comp_norec_depth_inst_U :
  GZCOMP_FRAME_U + GZINIT_DEPTH_U <= GZCOMP_NOREC_DEPTH_U /\ GZCOMP_FRAME_U + TSWRITE_DEPTH_U <= GZCOMP_NOREC_DEPTH_U
  /\ GZCOMP_FRAME_U + ZdStmtDU.ZD_STACK_U <= GZCOMP_NOREC_DEPTH_U /\ GZCOMP_FRAME_U + GZERROR_DEPTH_U <= GZCOMP_NOREC_DEPTH_U
  /\ GZCOMP_FRAME_U + 0 <= GZCOMP_NOREC_DEPTH_U.
Proof. depth_lia. Qed.
 
Lemma gz_comp_depth_inst_U :
  GZCOMP_FRAME_U + GZCOMP_NOREC_DEPTH_U <= GZCOMP_DEPTH_U /\ GZCOMP_NOREC_DEPTH_U <= GZCOMP_DEPTH_U.
Proof. depth_lia. Qed.
Lemma gz_zero_depth_inst_U :
  GZZERO_FRAME_U + GZINIT_DEPTH_U <= GZZERO_DEPTH_U /\ GZZERO_FRAME_U + GZCOMP_DEPTH_U <= GZZERO_DEPTH_U
  /\ GZZERO_FRAME_U + 0 <= GZZERO_DEPTH_U.
Proof. depth_lia. Qed.
Lemma gz_write_depth_inst_U :
  GZWRITE_FRAME_U + GZINIT_DEPTH_U <= GZWRITE_DEPTH_U /\ GZWRITE_FRAME_U + GZZERO_DEPTH_U <= GZWRITE_DEPTH_U
  /\ GZWRITE_FRAME_U + GZCOMP_DEPTH_U <= GZWRITE_DEPTH_U /\ GZWRITE_FRAME_U + 0 <= GZWRITE_DEPTH_U.
Proof. depth_lia. Qed.
Lemma gzwrite_depth_inst_U :
  GZWRITEF_FRAME_U + GZERROR_DEPTH_U <= GZWRITEF_DEPTH_U /\ GZWRITEF_FRAME_U + GZWRITE_DEPTH_U <= GZWRITEF_DEPTH_U.
Proof. depth_lia. Qed.
Lemma gzclose_w_depth_inst_U :
  GZCLOSEW_FRAME_U + GZZERO_DEPTH_U <= GZCLOSEW_DEPTH_U /\ GZCLOSEW_FRAME_U + GZCOMP_DEPTH_U <= GZCLOSEW_DEPTH_U
  /\ GZCLOSEW_FRAME_U + ZdStmtDU.ZD_STACK_U <= GZCLOSEW_DEPTH_U /\ GZCLOSEW_FRAME_U + RMalloc_iface.RFREE_STACK <= GZCLOSEW_DEPTH_U
  /\ GZCLOSEW_FRAME_U + GZERROR_DEPTH_U <= GZCLOSEW_DEPTH_U /\ GZCLOSEW_FRAME_U + TSCLOSE_DEPTH_U <= GZCLOSEW_DEPTH_U.
Proof. depth_lia. Qed.
 
Lemma gzclose_w_fits_close_stack_U : GZCLOSEW_DEPTH_U <= GzCloseS.GZCLOSE_STACK_S.
Proof. unfold GzCloseS.GZCLOSE_STACK_S. depth_lia. Qed.
