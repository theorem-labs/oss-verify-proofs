(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg RMalloc_iface GzWriteDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_snprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiEndWalkU.
Open Scope Z_scope.

 
 
 
 
Definition dec_atU (a : Z) : option (instr * Z) :=
  match fetch_word DUSImg.psegsUS (Z_to_bv 64 a) with Some w => decode_any w | None => None end.
 
Definition frame_atU (a fr : Z) : Prop := dec_atU a = Some (OpImm ALU_ADD (Z_to_bv 5 2) (Z_to_bv 5 2) (Z_to_bv 12 (- fr)), 4).
 
Definition tail_atU (a target : Z) : Prop := dec_atU a = Some (Jal (Z_to_bv 5 0) (Z_to_bv 21 (target - a)), 4).

Local Ltac vm_refl := unfold frame_atU, tail_atU, dec_atU;
  lazymatch goal with |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true) end.

 
 
 
Definition OPEN_SYS_DEPTH_U : Z := 96.      
Definition FCNTL_SYS_DEPTH_U : Z := 64.     
Definition CLOSE_SYS_DEPTH_U : Z := 16.     

 
 
 
Definition GZLOAD_FRAME_U : Z := 64.
Definition GZLOAD_DEPTH_U : Z := GZLOAD_FRAME_U + Z.max TrampSysStmt.READ_DEPTH GzWriteDSU.GZERROR_DEPTH_U.
Definition GZAVAIL_FRAME_U : Z := 32.
Definition GZAVAIL_DEPTH_U : Z := GZAVAIL_FRAME_U + GZLOAD_DEPTH_U.    
Definition GZLOOK_FRAME_U : Z := 32.
Definition GZLOOK_DEPTH_U : Z := GZLOOK_FRAME_U +
  Z.max GZAVAIL_DEPTH_U (Z.max RMalloc_iface.RMALLOC_STACK (Z.max ZiStmtDU.ZI_STACK_U (Z.max RMalloc_iface.RFREE_STACK GzWriteDSU.GZERROR_DEPTH_U))).
Definition GZDECOMP_FRAME_U : Z := 96.
Definition GZDECOMP_DEPTH_U : Z := GZDECOMP_FRAME_U + Z.max GZAVAIL_DEPTH_U (Z.max ZiStmtDU.ZI_STACK_U GzWriteDSU.GZERROR_DEPTH_U).
Definition GZFETCH_FRAME_U : Z := 32.
Definition GZFETCH_DEPTH_U : Z := GZFETCH_FRAME_U +
  Z.max GZDECOMP_DEPTH_U (Z.max GZLOOK_DEPTH_U (Z.max GzWriteDSU.GZERROR_DEPTH_U GZLOAD_DEPTH_U)).
Definition GZSKIP_FRAME_U : Z := 32.
Definition GZSKIP_DEPTH_U : Z := GZSKIP_FRAME_U + Z.max GZFETCH_DEPTH_U GzWriteDSU.GZERROR_DEPTH_U.
Definition GZREAD_FRAME_U : Z := 80.
Definition GZREAD_DEPTH_U : Z := GZREAD_FRAME_U +
  Z.max GZFETCH_DEPTH_U (Z.max GZDECOMP_DEPTH_U (Z.max GzWriteDSU.GZERROR_DEPTH_U (Z.max GZSKIP_DEPTH_U GZLOAD_DEPTH_U))).
Definition GZREADX_FRAME_U : Z := 48.       
Definition GZREADX_DEPTH_U : Z := GZREADX_FRAME_U + Z.max GZREAD_DEPTH_U GzWriteDSU.GZERROR_DEPTH_U.
Definition GZGETC_FRAME_U : Z := 32.
Definition GZGETC_DEPTH_U : Z := GZGETC_FRAME_U + Z.max GZREAD_DEPTH_U GzWriteDSU.GZERROR_DEPTH_U.
Definition GZFREAD_FRAME_U : Z := 48.
Definition GZFREAD_DEPTH_U : Z := GZFREAD_FRAME_U + Z.max GZREAD_DEPTH_U GzWriteDSU.GZERROR_DEPTH_U.
Definition GZUNGETC_FRAME_U : Z := 32.
Definition GZUNGETC_DEPTH_U : Z := GZUNGETC_FRAME_U + Z.max GZLOOK_DEPTH_U (Z.max GzWriteDSU.GZERROR_DEPTH_U GZSKIP_DEPTH_U).

 
 
 
Definition GZOPEN_FRAME_U : Z := 64.
Definition GZOPEN_DEPTH_U : Z := GZOPEN_FRAME_U +
  Z.max RMalloc_iface.RMALLOC_STACK (Z.max F_snprintf.SNP_DEPTH (Z.max FCNTL_SYS_DEPTH_U (Z.max OPEN_SYS_DEPTH_U
    (Z.max TrampSysStmt.LSEEK_DEPTH RMalloc_iface.RFREE_STACK)))).
 
Definition GZDOPEN_FRAME_U : Z := 32.
Definition GZDOPEN_DEPTH_U : Z := GZDOPEN_FRAME_U +
  Z.max RMalloc_iface.RMALLOC_STACK (Z.max F_snprintf.SNP_DEPTH (Z.max GZOPEN_DEPTH_U RMalloc_iface.RFREE_STACK)).

 
 
 
Definition GZCLOSER_FRAME_U : Z := 32.      
Definition GZCLOSER_DEPTH_U : Z := GZCLOSER_FRAME_U +
  Z.max ZiEndWalkU.IE_STACK_U (Z.max RMalloc_iface.RFREE_STACK (Z.max GzWriteDSU.GZERROR_DEPTH_U CLOSE_SYS_DEPTH_U)).
 
Definition GZCLOSE_DEPTH_U : Z := Z.max GZCLOSER_DEPTH_U GzWriteDSU.GZCLOSEW_DEPTH_U.
 
Definition FREE_STACK_INST_U : Z := RMalloc_iface.RFREE_STACK.
Definition IEND_STACK_INST_U : Z := ZiEndWalkU.IE_STACK_U.
Definition GZERROR_STACK_INST_U : Z := GzWriteDSU.GZERROR_DEPTH_U.

 
 
 
Lemma gz_load_depth_instU : frame_atU AddrUS.f_gz_load GZLOAD_FRAME_U
  /\ GZLOAD_FRAME_U + TrampSysStmt.READ_DEPTH <= GZLOAD_DEPTH_U /\ GZLOAD_FRAME_U + GzWriteDSU.GZERROR_DEPTH_U <= GZLOAD_DEPTH_U.
Proof. split; [vm_refl|]. unfold GZLOAD_DEPTH_U. lia. Qed.

Lemma gz_avail_depth_instU : frame_atU AddrUS.f_gz_avail GZAVAIL_FRAME_U /\ GZAVAIL_FRAME_U + GZLOAD_DEPTH_U <= GZAVAIL_DEPTH_U.
Proof. split; [vm_refl|]. unfold GZAVAIL_DEPTH_U. lia. Qed.

Lemma gz_look_depth_instU : frame_atU AddrUS.f_gz_look GZLOOK_FRAME_U
  /\ GZLOOK_FRAME_U + GZAVAIL_DEPTH_U <= GZLOOK_DEPTH_U /\ GZLOOK_FRAME_U + RMalloc_iface.RMALLOC_STACK <= GZLOOK_DEPTH_U
  /\ GZLOOK_FRAME_U + ZiStmtDU.ZI_STACK_U <= GZLOOK_DEPTH_U /\ GZLOOK_FRAME_U + RMalloc_iface.RFREE_STACK <= GZLOOK_DEPTH_U
  /\ GZLOOK_FRAME_U + GzWriteDSU.GZERROR_DEPTH_U <= GZLOOK_DEPTH_U.
Proof. split; [vm_refl|]. unfold GZLOOK_DEPTH_U. lia. Qed.

Lemma gz_decomp_depth_instU : frame_atU AddrUS.f_gz_decomp GZDECOMP_FRAME_U
  /\ GZDECOMP_FRAME_U + GZAVAIL_DEPTH_U <= GZDECOMP_DEPTH_U /\ GZDECOMP_FRAME_U + ZiStmtDU.ZI_STACK_U <= GZDECOMP_DEPTH_U
  /\ GZDECOMP_FRAME_U + GzWriteDSU.GZERROR_DEPTH_U <= GZDECOMP_DEPTH_U.
Proof. split; [vm_refl|]. unfold GZDECOMP_DEPTH_U. lia. Qed.

Lemma gz_fetch_depth_instU : frame_atU AddrUS.f_gz_fetch GZFETCH_FRAME_U
  /\ GZFETCH_FRAME_U + GZDECOMP_DEPTH_U <= GZFETCH_DEPTH_U /\ GZFETCH_FRAME_U + GZLOOK_DEPTH_U <= GZFETCH_DEPTH_U
  /\ GZFETCH_FRAME_U + GzWriteDSU.GZERROR_DEPTH_U <= GZFETCH_DEPTH_U /\ GZFETCH_FRAME_U + GZLOAD_DEPTH_U <= GZFETCH_DEPTH_U.
Proof. split; [vm_refl|]. unfold GZFETCH_DEPTH_U. lia. Qed.

Lemma gz_skip_depth_instU : frame_atU AddrUS.f_gz_skip GZSKIP_FRAME_U
  /\ GZSKIP_FRAME_U + GZFETCH_DEPTH_U <= GZSKIP_DEPTH_U /\ GZSKIP_FRAME_U + GzWriteDSU.GZERROR_DEPTH_U <= GZSKIP_DEPTH_U.
Proof. split; [vm_refl|]. unfold GZSKIP_DEPTH_U. lia. Qed.

Lemma gz_read_depth_instU : frame_atU AddrUS.f_gz_read GZREAD_FRAME_U
  /\ GZREAD_FRAME_U + GZFETCH_DEPTH_U <= GZREAD_DEPTH_U /\ GZREAD_FRAME_U + GZDECOMP_DEPTH_U <= GZREAD_DEPTH_U
  /\ GZREAD_FRAME_U + GzWriteDSU.GZERROR_DEPTH_U <= GZREAD_DEPTH_U /\ GZREAD_FRAME_U + GZSKIP_DEPTH_U <= GZREAD_DEPTH_U
  /\ GZREAD_FRAME_U + GZLOAD_DEPTH_U <= GZREAD_DEPTH_U.
Proof. split; [vm_refl|]. unfold GZREAD_DEPTH_U. lia. Qed.

Lemma gzread_depth_instU : frame_atU AddrUS.f_gzread GZREADX_FRAME_U
  /\ GZREADX_FRAME_U + GZREAD_DEPTH_U <= GZREADX_DEPTH_U /\ GZREADX_FRAME_U + GzWriteDSU.GZERROR_DEPTH_U <= GZREADX_DEPTH_U.
Proof. split; [vm_refl|]. unfold GZREADX_DEPTH_U. lia. Qed.

Lemma gzgetc_depth_instU : frame_atU AddrUS.f_gzgetc GZGETC_FRAME_U
  /\ GZGETC_FRAME_U + GZREAD_DEPTH_U <= GZGETC_DEPTH_U /\ GZGETC_FRAME_U + GzWriteDSU.GZERROR_DEPTH_U <= GZGETC_DEPTH_U.
Proof. split; [vm_refl|]. unfold GZGETC_DEPTH_U. lia. Qed.

Lemma gzfread_depth_instU : frame_atU AddrUS.f_gzfread GZFREAD_FRAME_U
  /\ GZFREAD_FRAME_U + GZREAD_DEPTH_U <= GZFREAD_DEPTH_U /\ GZFREAD_FRAME_U + GzWriteDSU.GZERROR_DEPTH_U <= GZFREAD_DEPTH_U.
Proof. split; [vm_refl|]. unfold GZFREAD_DEPTH_U. lia. Qed.

Lemma gzungetc_depth_instU : frame_atU AddrUS.f_gzungetc GZUNGETC_FRAME_U
  /\ GZUNGETC_FRAME_U + GZLOOK_DEPTH_U <= GZUNGETC_DEPTH_U /\ GZUNGETC_FRAME_U + GzWriteDSU.GZERROR_DEPTH_U <= GZUNGETC_DEPTH_U
  /\ GZUNGETC_FRAME_U + GZSKIP_DEPTH_U <= GZUNGETC_DEPTH_U.
Proof. split; [vm_refl|]. unfold GZUNGETC_DEPTH_U. lia. Qed.

Lemma gz_open_depth_instU : frame_atU AddrUS.f_gz_open GZOPEN_FRAME_U
  /\ GZOPEN_FRAME_U + RMalloc_iface.RMALLOC_STACK <= GZOPEN_DEPTH_U /\ GZOPEN_FRAME_U + F_snprintf.SNP_DEPTH <= GZOPEN_DEPTH_U
  /\ GZOPEN_FRAME_U + FCNTL_SYS_DEPTH_U <= GZOPEN_DEPTH_U /\ GZOPEN_FRAME_U + OPEN_SYS_DEPTH_U <= GZOPEN_DEPTH_U
  /\ GZOPEN_FRAME_U + TrampSysStmt.LSEEK_DEPTH <= GZOPEN_DEPTH_U /\ GZOPEN_FRAME_U + RMalloc_iface.RFREE_STACK <= GZOPEN_DEPTH_U.
Proof. split; [vm_refl|]. unfold GZOPEN_DEPTH_U. lia. Qed.

 
Lemma gzopen_depth_instU :
  dec_atU AddrUS.f_gzopen = Some (OpImm ALU_ADD (Z_to_bv 5 12) (Z_to_bv 5 11) (Z_to_bv 12 0), 4)
  /\ dec_atU (addr! (AddrUS.f_gzopen + 0x4)) = Some (OpImm ALU_ADD (Z_to_bv 5 11) (Z_to_bv 5 0) (Z_to_bv 12 (-1)), 4)
  /\ tail_atU (addr! (AddrUS.f_gzopen + 0x8)) AddrUS.f_gz_open.
Proof. split; [vm_refl|]. split; vm_refl. Qed.

Lemma gzdopen_depth_instU : frame_atU AddrUS.f_gzdopen GZDOPEN_FRAME_U
  /\ GZDOPEN_FRAME_U + RMalloc_iface.RMALLOC_STACK <= GZDOPEN_DEPTH_U /\ GZDOPEN_FRAME_U + F_snprintf.SNP_DEPTH <= GZDOPEN_DEPTH_U
  /\ GZDOPEN_FRAME_U + GZOPEN_DEPTH_U <= GZDOPEN_DEPTH_U /\ GZDOPEN_FRAME_U + RMalloc_iface.RFREE_STACK <= GZDOPEN_DEPTH_U.
Proof. split; [vm_refl|]. unfold GZDOPEN_DEPTH_U. lia. Qed.

Lemma gzclose_r_depth_instU : frame_atU (addr! (AddrUS.f_gzclose_r + 0x20)) GZCLOSER_FRAME_U
  /\ GZCLOSER_FRAME_U + ZiEndWalkU.IE_STACK_U <= GZCLOSER_DEPTH_U /\ GZCLOSER_FRAME_U + RMalloc_iface.RFREE_STACK <= GZCLOSER_DEPTH_U
  /\ GZCLOSER_FRAME_U + GzWriteDSU.GZERROR_DEPTH_U <= GZCLOSER_DEPTH_U /\ GZCLOSER_FRAME_U + CLOSE_SYS_DEPTH_U <= GZCLOSER_DEPTH_U
   
  /\ 0 <= FREE_STACK_INST_U /\ FREE_STACK_INST_U + GZCLOSER_FRAME_U <= GzCloseS.GZCLOSE_STACK_S
  /\ 0 <= IEND_STACK_INST_U /\ IEND_STACK_INST_U + GZCLOSER_FRAME_U <= GzCloseS.GZCLOSE_STACK_S
  /\ 0 <= GZERROR_STACK_INST_U /\ GZERROR_STACK_INST_U + GZCLOSER_FRAME_U <= GzCloseS.GZCLOSE_STACK_S
  /\ GZCLOSER_DEPTH_U <= GzCloseS.GZCLOSE_STACK_S.
Proof. split; [vm_refl|]. repeat split; unfold Z.le; vm_compute; discriminate. Qed.



Lemma gzclose_depth_instU :
  dec_atU AddrUS.f_gzclose = Some (Branch BC_EQ (Z_to_bv 5 10) (Z_to_bv 5 0) (Z_to_bv 13 32), 4)
  /\ dec_atU (addr! (AddrUS.f_gzclose + 0x4)) = Some (OpImm ALU_AND (Z_to_bv 5 11) (Z_to_bv 5 10) (Z_to_bv 12 7), 4)
  /\ dec_atU (addr! (AddrUS.f_gzclose + 0x8)) = Some (Branch BC_NE (Z_to_bv 5 11) (Z_to_bv 5 0) (Z_to_bv 13 36), 4)
  /\ dec_atU (addr! (AddrUS.f_gzclose + 0xc)) = Some (Load SZ4 true (Z_to_bv 5 11) (Z_to_bv 5 10) (Z_to_bv 12 24), 4)
  /\ dec_atU (addr! (AddrUS.f_gzclose + 0x10)) = Some (Lui (Z_to_bv 5 12) (Z_to_bv 20 2), 4)
  /\ dec_atU (addr! (AddrUS.f_gzclose + 0x14)) = Some (OpImm32 (Z_to_bv 5 12) (Z_to_bv 5 12) (Z_to_bv 12 (-945)), 4)
  /\ dec_atU (addr! (AddrUS.f_gzclose + 0x18)) = Some (Branch BC_NE (Z_to_bv 5 11) (Z_to_bv 5 12) (Z_to_bv 13 16), 4)
  /\ tail_atU (addr! (AddrUS.f_gzclose + 0x1c)) AddrUS.f_gzclose_r
  /\ dec_atU (addr! (AddrUS.f_gzclose + 0x20)) = Some (OpImm ALU_ADD (Z_to_bv 5 10) (Z_to_bv 5 0) (Z_to_bv 12 (-2)), 4)
  /\ dec_atU (addr! (AddrUS.f_gzclose + 0x24)) = Some (Jalr (Z_to_bv 5 0) (Z_to_bv 5 1) (Z_to_bv 12 0), 4)
  /\ tail_atU (addr! (AddrUS.f_gzclose + 0x28)) AddrUS.f_gzclose_w
  /\ dec_atU (addr! (AddrUS.f_gzclose + 0x2c)) = Some (Csr CSR_RW (Z_to_bv 5 0) (Z_to_bv 5 0) (Z_to_bv 12 3072), 4)
  /\ GZCLOSER_DEPTH_U <= GZCLOSE_DEPTH_U /\ GzWriteDSU.GZCLOSEW_DEPTH_U <= GZCLOSE_DEPTH_U
  /\ GZCLOSE_DEPTH_U <= GzCloseS.GZCLOSE_STACK_S.
Proof. do 12 (split; [vm_refl|]). repeat split; unfold Z.le; vm_compute; discriminate. Qed.
