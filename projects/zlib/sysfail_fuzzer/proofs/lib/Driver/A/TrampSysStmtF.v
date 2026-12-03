(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
Import ListNotations.
Open Scope bv_scope.

Section SysImageF.
Variable segs : list Segment.
Variable SYS_B : Z.             
Variables IMG_LO IMG_HI : Z.    

Local Notation sys_cells := (TrampSysStmt.sys_cells segs SYS_B).
Local Notation sys_pre := (TrampSysStmt.sys_pre segs SYS_B).
Local Notation errno_pre := (TrampSysStmt.errno_pre segs SYS_B).
Local Notation buf_apart := (TrampSysStmt.buf_apart SYS_B).
Local Notation sys_post := (TrampSysStmt.sys_post segs SYS_B).
Local Notation entry_ms := (TrampSysStmt.entry_ms segs).
Local Notation PLAN_TAB := (TrampSysStmt.PLAN_TAB SYS_B).
Local Notation SYS_END := (TrampSysStmt.SYS_END SYS_B).
Local Notation LSEEK_DEPTH := TrampSysStmt.LSEEK_DEPTH.
Local Notation errno_ivl := TrampSysStmt.errno_ivl.
Local Notation int_of := TrampSysStmt.int_of.
Local Notation sx32z := TrampSysStmt.sx32z.

Variable f_lseek : Z.       

 
Definition tramp_sys_lseek_stmtF : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (s : SysState.sysS) (errv : word) (fd off whence : Z) (lo : Z),
  sys_cells m s ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  stk segs m lo (bv_unsigned sp) ->
  (lo <= bv_unsigned sp - LSEEK_DEPTH)%Z ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a1 = Z_to_bv 64 off -> (- 2 ^ 63 <= off < 2 ^ 63)%Z ->
  a2 = Z_to_bv 64 whence -> (- 2 ^ 31 <= whence < 2 ^ 31)%Z ->
  mem_inv segs m ->
  (errno_addr tp + 4 <= bv_unsigned sp - LSEEK_DEPTH \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END <= bv_unsigned sp - LSEEK_DEPTH \/ bv_unsigned sp <= PLAN_TAB)%Z ->
  (SYS_END <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  rng RNG IMG_LO (IMG_HI - IMG_LO) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', s') := SysState.sys_lseek s (bv_unsigned errv) fd off whence in
  evtF segs RNG (TrampSysStmt.tramp_sys_lseek_post segs SYS_B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r e' s')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 f_lseek) fc None m (seg_rom segs)).

Variables f_close f_fcntl f_calls f_file_size f_file_present f_file_digest f_sysm_close f_nfds f_fd_info : Z.

 
Definition tramp_sys_close_stmtF : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (errv : word) (fd lo : Z),
  sys_pre 16 m s sp tp lo -> errno_pre 16 m sp tp errv ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  rng RNG IMG_LO (IMG_HI - IMG_LO) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', s') := SysState.sys_close s (bv_unsigned errv) fd in
  evtF segs RNG (sys_post 16 [errno_ivl tp]
              (fun m' => sys_cells m' s' /\ rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms f_close ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).



Definition tramp_sys_fcntl_stmtF : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (errv : word) (fd cmd lo : Z),
  sys_pre 64 m s sp tp lo -> errno_pre 64 m sp tp errv ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a1 = Z_to_bv 64 cmd -> (- 2 ^ 31 <= cmd < 2 ^ 31)%Z ->
  rng RNG IMG_LO (IMG_HI - IMG_LO) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', s') := SysState.sys_fcntl s (bv_unsigned errv) fd cmd (int_of a2) in
  evtF segs RNG (sys_post 64 [errno_ivl tp]
              (fun m' => sys_cells m' s' /\ rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms f_fcntl ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

 
Definition sysm_getter_stmtF (f : Z) (val : SysState.sysS -> Z) : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (lo : Z),
  sys_pre 0 m s sp tp lo ->
  rng RNG IMG_LO (IMG_HI - IMG_LO) ->
  evtF segs RNG (sys_post 0 [] (fun m' => sys_cells m' s) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m (val s))
      (entry_ms f ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Definition tramp_sysm_file_size_stmtF : Prop := sysm_getter_stmtF f_file_size SysState.sysm_file_size.
Definition tramp_sysm_file_present_stmtF : Prop := sysm_getter_stmtF f_file_present SysState.sysm_file_present.
Definition tramp_sysm_file_digest_stmtF : Prop := sysm_getter_stmtF f_file_digest SysState.sysm_file_digest.
Definition tramp_sysm_nfds_stmtF : Prop := sysm_getter_stmtF f_nfds SysState.sysm_nfds.

 
Definition tramp_sysm_calls_stmtF : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (kind lo : Z),
  sys_pre 0 m s sp tp lo ->
  a0 = Z_to_bv 64 kind -> (0 <= kind < 2 ^ 31)%Z ->
  rng RNG IMG_LO (IMG_HI - IMG_LO) ->
  evtF segs RNG (sys_post 0 [] (fun m' => sys_cells m' s) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m
              (sx32z (SysState.sysm_calls s kind)))
      (entry_ms f_calls ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

 
Definition tramp_sysm_close_stmtF : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (errv : word) (fd lo : Z),
  sys_pre 16 m s sp tp lo -> errno_pre 16 m sp tp errv ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  rng RNG IMG_LO (IMG_HI - IMG_LO) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', s') := SysState.sysm_close s (bv_unsigned errv) fd in
  evtF segs RNG (sys_post 16 [errno_ivl tp]
              (fun m' => sys_cells m' s' /\ rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms f_sysm_close ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

 
Definition tramp_sysm_fd_info_stmtF : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (fd lo : Z) (j1 j2 j3 : word),
  sys_pre 0 m s sp tp lo ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  (bv_unsigned a1 <> 0%Z -> rw_cells segs m (bv_unsigned a1) [C8 j1] /\ buf_apart 0 (bv_unsigned a1) 8 sp tp) ->
  (bv_unsigned a2 <> 0%Z -> rw_cells segs m (bv_unsigned a2) [C4 j2] /\ buf_apart 0 (bv_unsigned a2) 4 sp tp) ->
  (bv_unsigned a3 <> 0%Z -> rw_cells segs m (bv_unsigned a3) [C4 j3] /\ buf_apart 0 (bv_unsigned a3) 4 sp tp) ->
   
  (bv_unsigned a1 + 8 <= bv_unsigned a2 \/ bv_unsigned a2 + 4 <= bv_unsigned a1 \/ bv_unsigned a1 = 0 \/ bv_unsigned a2 = 0)%Z ->
  (bv_unsigned a1 + 8 <= bv_unsigned a3 \/ bv_unsigned a3 + 4 <= bv_unsigned a1 \/ bv_unsigned a1 = 0 \/ bv_unsigned a3 = 0)%Z ->
  (bv_unsigned a2 + 4 <= bv_unsigned a3 \/ bv_unsigned a3 + 4 <= bv_unsigned a2 \/ bv_unsigned a2 = 0 \/ bv_unsigned a3 = 0)%Z ->
  rng RNG IMG_LO (IMG_HI - IMG_LO) ->
  (bv_unsigned a1 <> 0%Z -> rng RNG (bv_unsigned a1) 8) ->
  (bv_unsigned a2 <> 0%Z -> rng RNG (bv_unsigned a2) 4) ->
  (bv_unsigned a3 <> 0%Z -> rng RNG (bv_unsigned a3) 4) ->
  let '(r, info) := SysState.sysm_fd_info s fd in
  evtF segs RNG (sys_post 0 [(bv_unsigned a1, bv_unsigned a1 + 8); (bv_unsigned a2, bv_unsigned a2 + 4);
                        (bv_unsigned a3, bv_unsigned a3 + 4)]%Z
              (fun m' => sys_cells m' s /\
                 match info with
                 | None => True
                 | Some (off, fl, cx) =>
                     (bv_unsigned a1 <> 0%Z -> rw_cells segs m' (bv_unsigned a1) [C8 (Z_to_bv 64 off)]) /\
                     (bv_unsigned a2 <> 0%Z -> rw_cells segs m' (bv_unsigned a2) [C4 (Z_to_bv 64 fl)]) /\
                     (bv_unsigned a3 <> 0%Z -> rw_cells segs m' (bv_unsigned a3) [C4 (Z_to_bv 64 cx)])
                 end)
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms f_fd_info ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

End SysImageF.
