(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg TrampSysStmt RMalloc_iface GzCloseS GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_snprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiEndWalkP.
Open Scope Z_scope.

 
 
 
 
Definition dec_atP (a : Z) : option (instr * Z) :=
  match fetch_word DPSImg.psegsS (Z_to_bv 64 a) with Some w => decode_any w | None => None end.
 
Definition frame_atP (a fr : Z) : Prop := dec_atP a = Some (OpImm ALU_ADD (Z_to_bv 5 2) (Z_to_bv 5 2) (Z_to_bv 12 (- fr)), 4).
 
Definition tail_atP (a target : Z) : Prop := dec_atP a = Some (Jal (Z_to_bv 5 0) (Z_to_bv 21 (target - a)), 4).

Local Ltac vm_refl := unfold frame_atP, tail_atP, dec_atP;
  lazymatch goal with |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true) end.

 
 
 
Definition OPEN_SYS_DEPTH_P : Z := 96.      
Definition FCNTL_SYS_DEPTH_P : Z := 64.     
Definition CLOSE_SYS_DEPTH_P : Z := 16.     

 
 
 
Definition GZAVAIL_FRAME_P : Z := 48.
Definition GZAVAIL_DEPTH_P : Z := GZAVAIL_FRAME_P + Z.max TrampSysStmt.READ_DEPTH GzWriteDS.GZERROR_DEPTH_P.
Definition GZLOOK_FRAME_P : Z := 32.
Definition GZLOOK_DEPTH_P : Z := GZLOOK_FRAME_P +
  Z.max GZAVAIL_DEPTH_P (Z.max RMalloc_iface.RMALLOC_STACK (Z.max ZiStmtDP.ZI_STACK_P (Z.max RMalloc_iface.RFREE_STACK GzWriteDS.GZERROR_DEPTH_P))).
Definition GZDECOMP_FRAME_P : Z := 96.
Definition GZDECOMP_DEPTH_P : Z := GZDECOMP_FRAME_P + Z.max GZAVAIL_DEPTH_P (Z.max ZiStmtDP.ZI_STACK_P GzWriteDS.GZERROR_DEPTH_P).
Definition GZFETCH_FRAME_P : Z := 48.
Definition GZFETCH_DEPTH_P : Z := GZFETCH_FRAME_P +
  Z.max GZDECOMP_DEPTH_P (Z.max GZLOOK_DEPTH_P (Z.max GzWriteDS.GZERROR_DEPTH_P TrampSysStmt.READ_DEPTH)).
Definition GZREAD_FRAME_P : Z := 112.
Definition GZREAD_DEPTH_P : Z := GZREAD_FRAME_P +
  Z.max GZFETCH_DEPTH_P (Z.max GZDECOMP_DEPTH_P (Z.max GzWriteDS.GZERROR_DEPTH_P TrampSysStmt.READ_DEPTH)).
Definition GZREADX_FRAME_P : Z := 48.       
Definition GZREADX_DEPTH_P : Z := GZREADX_FRAME_P + Z.max GZREAD_DEPTH_P GzWriteDS.GZERROR_DEPTH_P.
Definition GZGETC_FRAME_P : Z := 32.        
Definition GZGETC_DEPTH_P : Z := GZGETC_FRAME_P + Z.max GZREAD_DEPTH_P GzWriteDS.GZERROR_DEPTH_P.
Definition GZFREAD_FRAME_P : Z := 48.       
Definition GZFREAD_DEPTH_P : Z := GZFREAD_FRAME_P + Z.max GZREAD_DEPTH_P GzWriteDS.GZERROR_DEPTH_P.
Definition GZUNGETC_FRAME_P : Z := 32.
Definition GZUNGETC_DEPTH_P : Z := GZUNGETC_FRAME_P + Z.max GZLOOK_DEPTH_P (Z.max GzWriteDS.GZERROR_DEPTH_P GZFETCH_DEPTH_P).

 
 
 
Definition GZOPEN_FRAME_P : Z := 80.
Definition GZOPEN_DEPTH_P : Z := GZOPEN_FRAME_P +
  Z.max RMalloc_iface.RMALLOC_STACK (Z.max F_snprintf.SNP_DEPTH (Z.max FCNTL_SYS_DEPTH_P (Z.max OPEN_SYS_DEPTH_P
    (Z.max TrampSysStmt.LSEEK_DEPTH RMalloc_iface.RFREE_STACK)))).
 
Definition GZDOPEN_FRAME_P : Z := 32.
Definition GZDOPEN_DEPTH_P : Z := GZDOPEN_FRAME_P +
  Z.max RMalloc_iface.RMALLOC_STACK (Z.max F_snprintf.SNP_DEPTH (Z.max GZOPEN_DEPTH_P RMalloc_iface.RFREE_STACK)).

 
 
 
Definition GZCLOSER_FRAME_P : Z := 32.      
Definition GZCLOSER_DEPTH_P : Z := GZCLOSER_FRAME_P +
  Z.max ZiEndWalkP.IE_STACK_P (Z.max RMalloc_iface.RFREE_STACK (Z.max GzWriteDS.GZERROR_DEPTH_P CLOSE_SYS_DEPTH_P)).
 
Definition GZCLOSE_DEPTH_P : Z := Z.max GZCLOSER_DEPTH_P GzWriteDS.GZCLOSEW_DEPTH_P.
 
Definition FREE_STACK_INST_P : Z := RMalloc_iface.RFREE_STACK.
Definition IEND_STACK_INST_P : Z := ZiEndWalkP.IE_STACK_P.
Definition GZERROR_STACK_INST_P : Z := GzWriteDS.GZERROR_DEPTH_P.

 
 
 
Lemma gz_avail_depth_instP : frame_atP AddrPS.f_gz_avail GZAVAIL_FRAME_P
  /\ GZAVAIL_FRAME_P + TrampSysStmt.READ_DEPTH <= GZAVAIL_DEPTH_P /\ GZAVAIL_FRAME_P + GzWriteDS.GZERROR_DEPTH_P <= GZAVAIL_DEPTH_P.
Proof. split; [vm_refl|]. unfold GZAVAIL_DEPTH_P. lia. Qed.

Lemma gz_look_depth_instP : frame_atP AddrPS.f_gz_look GZLOOK_FRAME_P
  /\ GZLOOK_FRAME_P + GZAVAIL_DEPTH_P <= GZLOOK_DEPTH_P /\ GZLOOK_FRAME_P + RMalloc_iface.RMALLOC_STACK <= GZLOOK_DEPTH_P
  /\ GZLOOK_FRAME_P + ZiStmtDP.ZI_STACK_P <= GZLOOK_DEPTH_P /\ GZLOOK_FRAME_P + RMalloc_iface.RFREE_STACK <= GZLOOK_DEPTH_P
  /\ GZLOOK_FRAME_P + GzWriteDS.GZERROR_DEPTH_P <= GZLOOK_DEPTH_P.
Proof. split; [vm_refl|]. unfold GZLOOK_DEPTH_P. lia. Qed.

Lemma gz_decomp_depth_instP : frame_atP AddrPS.f_gz_decomp GZDECOMP_FRAME_P
  /\ GZDECOMP_FRAME_P + GZAVAIL_DEPTH_P <= GZDECOMP_DEPTH_P /\ GZDECOMP_FRAME_P + ZiStmtDP.ZI_STACK_P <= GZDECOMP_DEPTH_P
  /\ GZDECOMP_FRAME_P + GzWriteDS.GZERROR_DEPTH_P <= GZDECOMP_DEPTH_P.
Proof. split; [vm_refl|]. unfold GZDECOMP_DEPTH_P. lia. Qed.

Lemma gz_fetch_depth_instP : frame_atP AddrPS.f_gz_fetch GZFETCH_FRAME_P
  /\ GZFETCH_FRAME_P + GZDECOMP_DEPTH_P <= GZFETCH_DEPTH_P /\ GZFETCH_FRAME_P + GZLOOK_DEPTH_P <= GZFETCH_DEPTH_P
  /\ GZFETCH_FRAME_P + GzWriteDS.GZERROR_DEPTH_P <= GZFETCH_DEPTH_P /\ GZFETCH_FRAME_P + TrampSysStmt.READ_DEPTH <= GZFETCH_DEPTH_P.
Proof. split; [vm_refl|]. unfold GZFETCH_DEPTH_P. lia. Qed.

Lemma gz_read_depth_instP : frame_atP AddrPS.f_gz_read GZREAD_FRAME_P
  /\ GZREAD_FRAME_P + GZFETCH_DEPTH_P <= GZREAD_DEPTH_P /\ GZREAD_FRAME_P + GZDECOMP_DEPTH_P <= GZREAD_DEPTH_P
  /\ GZREAD_FRAME_P + GzWriteDS.GZERROR_DEPTH_P <= GZREAD_DEPTH_P /\ GZREAD_FRAME_P + TrampSysStmt.READ_DEPTH <= GZREAD_DEPTH_P.
Proof. split; [vm_refl|]. unfold GZREAD_DEPTH_P. lia. Qed.

Lemma gzread_depth_instP : frame_atP AddrPS.f_gzread GZREADX_FRAME_P
  /\ GZREADX_FRAME_P + GZREAD_DEPTH_P <= GZREADX_DEPTH_P /\ GZREADX_FRAME_P + GzWriteDS.GZERROR_DEPTH_P <= GZREADX_DEPTH_P.
Proof. split; [vm_refl|]. unfold GZREADX_DEPTH_P. lia. Qed.

Lemma gzgetc_depth_instP : frame_atP (addr! (AddrPS.f_gzgetc + 0x38)) GZGETC_FRAME_P
  /\ GZGETC_FRAME_P + GZREAD_DEPTH_P <= GZGETC_DEPTH_P /\ GZGETC_FRAME_P + GzWriteDS.GZERROR_DEPTH_P <= GZGETC_DEPTH_P.
Proof. split; [vm_refl|]. unfold GZGETC_DEPTH_P. lia. Qed.

Lemma gzfread_depth_instP : frame_atP (addr! (AddrPS.f_gzfread + 0x34)) GZFREAD_FRAME_P
  /\ GZFREAD_FRAME_P + GZREAD_DEPTH_P <= GZFREAD_DEPTH_P /\ GZFREAD_FRAME_P + GzWriteDS.GZERROR_DEPTH_P <= GZFREAD_DEPTH_P.
Proof. split; [vm_refl|]. unfold GZFREAD_DEPTH_P. lia. Qed.

Lemma gzungetc_depth_instP : frame_atP AddrPS.f_gzungetc GZUNGETC_FRAME_P
  /\ GZUNGETC_FRAME_P + GZLOOK_DEPTH_P <= GZUNGETC_DEPTH_P /\ GZUNGETC_FRAME_P + GzWriteDS.GZERROR_DEPTH_P <= GZUNGETC_DEPTH_P
  /\ GZUNGETC_FRAME_P + GZFETCH_DEPTH_P <= GZUNGETC_DEPTH_P.
Proof. split; [vm_refl|]. unfold GZUNGETC_DEPTH_P. lia. Qed.

Lemma gz_open_depth_instP : frame_atP AddrPS.f_gz_open GZOPEN_FRAME_P
  /\ GZOPEN_FRAME_P + RMalloc_iface.RMALLOC_STACK <= GZOPEN_DEPTH_P /\ GZOPEN_FRAME_P + F_snprintf.SNP_DEPTH <= GZOPEN_DEPTH_P
  /\ GZOPEN_FRAME_P + FCNTL_SYS_DEPTH_P <= GZOPEN_DEPTH_P /\ GZOPEN_FRAME_P + OPEN_SYS_DEPTH_P <= GZOPEN_DEPTH_P
  /\ GZOPEN_FRAME_P + TrampSysStmt.LSEEK_DEPTH <= GZOPEN_DEPTH_P /\ GZOPEN_FRAME_P + RMalloc_iface.RFREE_STACK <= GZOPEN_DEPTH_P.
Proof. split; [vm_refl|]. unfold GZOPEN_DEPTH_P. lia. Qed.

 
Lemma gzopen_depth_instP :
  dec_atP AddrPS.f_gzopen = Some (OpImm ALU_ADD (Z_to_bv 5 12) (Z_to_bv 5 11) (Z_to_bv 12 0), 4)
  /\ dec_atP (addr! (AddrPS.f_gzopen + 0x4)) = Some (OpImm ALU_ADD (Z_to_bv 5 11) (Z_to_bv 5 0) (Z_to_bv 12 (-1)), 4)
  /\ tail_atP (addr! (AddrPS.f_gzopen + 0x8)) AddrPS.f_gz_open.
Proof. split; [vm_refl|]. split; vm_refl. Qed.

Lemma gzdopen_depth_instP : frame_atP AddrPS.f_gzdopen GZDOPEN_FRAME_P
  /\ GZDOPEN_FRAME_P + RMalloc_iface.RMALLOC_STACK <= GZDOPEN_DEPTH_P /\ GZDOPEN_FRAME_P + F_snprintf.SNP_DEPTH <= GZDOPEN_DEPTH_P
  /\ GZDOPEN_FRAME_P + GZOPEN_DEPTH_P <= GZDOPEN_DEPTH_P /\ GZDOPEN_FRAME_P + RMalloc_iface.RFREE_STACK <= GZDOPEN_DEPTH_P.
Proof. split; [vm_refl|]. unfold GZDOPEN_DEPTH_P. lia. Qed.

Lemma gzclose_r_depth_instP : frame_atP (addr! (AddrPS.f_gzclose_r + 0x18)) GZCLOSER_FRAME_P
  /\ GZCLOSER_FRAME_P + ZiEndWalkP.IE_STACK_P <= GZCLOSER_DEPTH_P /\ GZCLOSER_FRAME_P + RMalloc_iface.RFREE_STACK <= GZCLOSER_DEPTH_P
  /\ GZCLOSER_FRAME_P + GzWriteDS.GZERROR_DEPTH_P <= GZCLOSER_DEPTH_P /\ GZCLOSER_FRAME_P + CLOSE_SYS_DEPTH_P <= GZCLOSER_DEPTH_P
   
  /\ 0 <= FREE_STACK_INST_P /\ FREE_STACK_INST_P + GZCLOSER_FRAME_P <= GzCloseS.GZCLOSE_STACK_S
  /\ 0 <= IEND_STACK_INST_P /\ IEND_STACK_INST_P + GZCLOSER_FRAME_P <= GzCloseS.GZCLOSE_STACK_S
  /\ 0 <= GZERROR_STACK_INST_P /\ GZERROR_STACK_INST_P + GZCLOSER_FRAME_P <= GzCloseS.GZCLOSE_STACK_S
  /\ GZCLOSER_DEPTH_P <= GzCloseS.GZCLOSE_STACK_S.
Proof. split; [vm_refl|]. repeat split; unfold Z.le; vm_compute; discriminate. Qed.



Lemma gzclose_depth_instP :
  dec_atP AddrPS.f_gzclose = Some (Branch BC_EQ (Z_to_bv 5 10) (Z_to_bv 5 0) (Z_to_bv 13 24), 4)
  /\ dec_atP (addr! (AddrPS.f_gzclose + 0x4)) = Some (Load SZ4 true (Z_to_bv 5 11) (Z_to_bv 5 10) (Z_to_bv 12 24), 4)
  /\ dec_atP (addr! (AddrPS.f_gzclose + 0x8)) = Some (Lui (Z_to_bv 5 12) (Z_to_bv 20 2), 4)
  /\ dec_atP (addr! (AddrPS.f_gzclose + 0xc)) = Some (OpImm32 (Z_to_bv 5 12) (Z_to_bv 5 12) (Z_to_bv 12 (-945)), 4)
  /\ dec_atP (addr! (AddrPS.f_gzclose + 0x10)) = Some (Branch BC_NE (Z_to_bv 5 11) (Z_to_bv 5 12) (Z_to_bv 13 16), 4)
  /\ tail_atP (addr! (AddrPS.f_gzclose + 0x14)) AddrPS.f_gzclose_r
  /\ dec_atP (addr! (AddrPS.f_gzclose + 0x18)) = Some (OpImm ALU_ADD (Z_to_bv 5 10) (Z_to_bv 5 0) (Z_to_bv 12 (-2)), 4)
  /\ dec_atP (addr! (AddrPS.f_gzclose + 0x1c)) = Some (Jalr (Z_to_bv 5 0) (Z_to_bv 5 1) (Z_to_bv 12 0), 4)
  /\ tail_atP (addr! (AddrPS.f_gzclose + 0x20)) AddrPS.f_gzclose_w
  /\ GZCLOSER_DEPTH_P <= GZCLOSE_DEPTH_P /\ GzWriteDS.GZCLOSEW_DEPTH_P <= GZCLOSE_DEPTH_P
  /\ GZCLOSE_DEPTH_P <= GzCloseS.GZCLOSE_STACK_S.
Proof. do 9 (split; [vm_refl|]). repeat split; unfold Z.le; vm_compute; discriminate. Qed.
