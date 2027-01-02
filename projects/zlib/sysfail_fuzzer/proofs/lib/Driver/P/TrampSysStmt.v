(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
Import ListNotations.
Open Scope bv_scope.

Section SysImage.
Variable segs : list Segment.
Variable SYS_B : Z.         
Variable f_write : Z.       
Definition PLAN_TAB : Z := SYS_B - 1054208.       
Definition FBYTES : Z := SYS_B - 1052672.         
Definition SINK : Z := SYS_B - 4096.              
Definition SYS_END : Z := SYS_B + 1624.           

 
Definition desc_cells (d : SysState.desc) : list cell :=
  [C4 (Z_to_bv 64 (SysState.d_used d)); C4 (Z_to_bv 64 (SysState.d_acc d)); C4 (Z_to_bv 64 (SysState.d_status d));
   C4 (Z_to_bv 64 (SysState.d_cloexec d)); C8 (Z_to_bv 64 (SysState.d_off d))].

 
Definition sys_cells (m : word -> option byte) (s : SysState.sysS) : Prop :=
  rw_cells segs m SYS_B [C1 (Z_to_bv 8 (SysState.b2z (SysState.s_absent s)))] /\
  rw_cells segs m (SYS_B + 8)
    ([C8 (Z_to_bv 64 (SysState.s_size s))] ++ map (fun v => C4 (Z_to_bv 64 v)) (SysState.s_len s)
     ++ map (fun v => C4 (Z_to_bv 64 v)) (SysState.s_pos s) ++ map (fun v => C4 (Z_to_bv 64 v)) (SysState.s_calls s)
     ++ concat (map desc_cells (SysState.s_fds s))) /\
  rw_cells segs m PLAN_TAB [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab s)))] /\
  rw_cells segs m FBYTES [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes s))] /\
  (exists junk, rw_cells segs m SINK [CB 4096 junk]) /\
  SysState.sys_wf s.

Definition WRITE_DEPTH : Z := 80.    

 
Definition write_src_len (n : Z) : Z :=
  if (n >? SysState.SSIZE_MAX)%Z then 0 else SysState.zmin n SysState.MAX_RW_COUNT.

Definition tramp_sys_write_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (lo : Z) (m : word -> option byte) (r e' : Z) (s' : SysState.sysS) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - WRITE_DEPTH, bv_unsigned sp); (PLAN_TAB, SYS_END); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ sys_cells m' s'
    /\ rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 e')].



Definition tramp_sys_write_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (s : SysState.sysS) (errv : word) (fd n : Z) (src : list byte) (lo : Z),
  sys_cells m s ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  stk segs m lo (bv_unsigned sp) ->
  (lo <= bv_unsigned sp - WRITE_DEPTH)%Z ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a2 = Z_to_bv 64 n -> (0 <= n < 2 ^ 64)%Z ->
   
  (bv_unsigned a1 <> 0%Z -> bytes_at segs m (bv_unsigned a1) src /\ length src = Z.to_nat (write_src_len n)) ->
  mem_inv segs m ->
   
  (errno_addr tp + 4 <= bv_unsigned sp - WRITE_DEPTH \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END <= bv_unsigned sp - WRITE_DEPTH \/ bv_unsigned sp <= PLAN_TAB)%Z ->
  (SYS_END <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB)%Z ->
  (bv_unsigned a1 <> 0%Z ->
     (bv_unsigned a1 + write_src_len n <= PLAN_TAB \/ SYS_END <= bv_unsigned a1)%Z /\
     (bv_unsigned a1 + write_src_len n <= bv_unsigned sp - WRITE_DEPTH \/ bv_unsigned sp <= bv_unsigned a1)%Z /\
     (bv_unsigned a1 + write_src_len n <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a1)%Z) ->
  (164 <= bv_unsigned tp)%Z ->
  let '(r, e', s') := SysState.sys_write s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned a1 =? 0)%Z in
  evt segs (tramp_sys_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r e' s')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 f_write) fc None m (seg_rom segs)).

Variable f_read : Z.        
Definition READ_DEPTH : Z := 48.     

 
Definition read_dst_len (n : Z) : Z :=
  if (n >? SysState.SSIZE_MAX)%Z then 0 else SysState.zmin n SysState.MAX_RW_COUNT.

 
Definition tramp_sys_read_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (lo B L : Z) (junk : list byte) (m : word -> option byte) (r e' : Z) (bs : list Z)
    (s' : SysState.sysS) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - READ_DEPTH, bv_unsigned sp); (PLAN_TAB, SYS_END); (B, B + L);
              (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ sys_cells m' s'
    /\ rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 e')]
    /\ (B <> 0%Z -> rw_cells segs m' B [CB (length bs) (map (Z_to_bv 8) bs);
                                        CB (Z.to_nat L - length bs) (skipn (length bs) junk)]).

 
Definition tramp_sys_read_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (s : SysState.sysS) (errv : word) (fd n : Z) (junk : list byte) (lo : Z),
  sys_cells m s ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  stk segs m lo (bv_unsigned sp) ->
  (lo <= bv_unsigned sp - READ_DEPTH)%Z ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a2 = Z_to_bv 64 n -> (0 <= n < 2 ^ 64)%Z ->
   
  (bv_unsigned a1 <> 0%Z -> rw_cells segs m (bv_unsigned a1) [CB (Z.to_nat (read_dst_len n)) junk]) ->
  mem_inv segs m ->
  (errno_addr tp + 4 <= bv_unsigned sp - READ_DEPTH \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END <= bv_unsigned sp - READ_DEPTH \/ bv_unsigned sp <= PLAN_TAB)%Z ->
  (SYS_END <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB)%Z ->
  (bv_unsigned a1 <> 0%Z ->
     (bv_unsigned a1 + read_dst_len n <= PLAN_TAB \/ SYS_END <= bv_unsigned a1)%Z /\
     (bv_unsigned a1 + read_dst_len n <= bv_unsigned sp - READ_DEPTH \/ bv_unsigned sp <= bv_unsigned a1)%Z /\
     (bv_unsigned a1 + read_dst_len n <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a1)%Z) ->
  (164 <= bv_unsigned tp)%Z ->
  let '(r, e', bs, s') := SysState.sys_read s (bv_unsigned errv) fd n (bv_unsigned a1 =? 0)%Z in
  evt segs (tramp_sys_read_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo (bv_unsigned a1)
                                (read_dst_len n) junk m r e' bs s')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 f_read) fc None m (seg_rom segs)).

Variable f_lseek : Z.       
Definition LSEEK_DEPTH : Z := 16.    

Definition tramp_sys_lseek_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (lo : Z) (m : word -> option byte) (r e' : Z) (s' : SysState.sysS) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - LSEEK_DEPTH, bv_unsigned sp); (PLAN_TAB, SYS_END); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ sys_cells m' s'
    /\ rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 e')].



Definition tramp_sys_lseek_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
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
  let '(r, e', s') := SysState.sys_lseek s (bv_unsigned errv) fd off whence in
  evt segs (tramp_sys_lseek_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r e' s')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 f_lseek) fc None m (seg_rom segs)).

 



 
Definition sys_pre (D : Z) (m : word -> option byte) (s : SysState.sysS) (sp tp : word) (lo : Z) : Prop :=
  sys_cells m s /\ stk segs m lo (bv_unsigned sp) /\ (lo <= bv_unsigned sp - D)%Z /\ mem_inv segs m /\
  (SYS_END <= bv_unsigned sp - D \/ bv_unsigned sp <= PLAN_TAB)%Z /\ (164 <= bv_unsigned tp)%Z.

 
Definition errno_pre (D : Z) (m : word -> option byte) (sp tp errv : word) : Prop :=
  rw_cells segs m (errno_addr tp) [C4 errv] /\
  (errno_addr tp + 4 <= bv_unsigned sp - D \/ bv_unsigned sp <= errno_addr tp)%Z /\
  (SYS_END <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB)%Z.

 
Definition buf_apart (D B L : Z) (sp tp : word) : Prop :=
  (L = 0 \/ ((B + L <= PLAN_TAB \/ SYS_END <= B) /\ (B + L <= bv_unsigned sp - D \/ bv_unsigned sp <= B) /\
             (B + L <= errno_addr tp \/ errno_addr tp + 4 <= B)))%Z.



Definition sys_post (D : Z) (W : list (Z * Z)) (Q : (word -> option byte) -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (lo : Z)
    (m : word -> option byte) (r : Z) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch ([(bv_unsigned sp - D, bv_unsigned sp); (PLAN_TAB, SYS_END)] ++ W)%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp) /\ Q m'.

Definition errno_ivl (tp : word) : Z * Z := (errno_addr tp, errno_addr tp + 4)%Z.

 
Definition int_of (w : word) : Z := let x := (bv_unsigned w mod 2 ^ 32)%Z in if (x <? 2 ^ 31)%Z then x else (x - 2 ^ 32)%Z.

Variables f_open f_close f_fcntl f_reset f_plan f_calls f_file_set f_file_get f_file_size f_file_present
          f_file_digest f_unlink f_sysm_open f_sysm_close f_nfds f_fd_info : Z.

Definition entry_ms (f : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) : machine_state :=
  MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     F (Z_to_bv 64 f) fc None m (seg_rom segs).

 
Definition tramp_sys_open_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (errv : word) (flags lo : Z),
  sys_pre 96 m s sp tp lo -> errno_pre 96 m sp tp errv ->
  a1 = Z_to_bv 64 flags -> (- 2 ^ 31 <= flags < 2 ^ 31)%Z ->
  let '(r, e', s') := SysState.sys_open s (bv_unsigned errv) flags in
  evt segs (sys_post 96 [errno_ivl tp]
              (fun m' => sys_cells m' s' /\ rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms f_open ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

 
Definition tramp_sys_close_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (errv : word) (fd lo : Z),
  sys_pre 16 m s sp tp lo -> errno_pre 16 m sp tp errv ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  let '(r, e', s') := SysState.sys_close s (bv_unsigned errv) fd in
  evt segs (sys_post 16 [errno_ivl tp]
              (fun m' => sys_cells m' s' /\ rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms f_close ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).



Definition tramp_sys_fcntl_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (errv : word) (fd cmd lo : Z),
  sys_pre 64 m s sp tp lo -> errno_pre 64 m sp tp errv ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a1 = Z_to_bv 64 cmd -> (- 2 ^ 31 <= cmd < 2 ^ 31)%Z ->
  let '(r, e', s') := SysState.sys_fcntl s (bv_unsigned errv) fd cmd (int_of a2) in
  evt segs (sys_post 64 [errno_ivl tp]
              (fun m' => sys_cells m' s' /\ rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms f_fcntl ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

 

 
Definition tramp_sysm_reset_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (lo : Z),
  sys_pre 16 m s sp tp lo ->
  evt segs (fun ms' => exists r, sys_post 16 [] (fun m' => sys_cells m' (SysState.sysm_reset s))
                                   ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r ms')
      (entry_ms f_reset ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

 
Definition tramp_sysm_plan_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (kind n lo : Z) (ents : list byte),
  sys_pre 32 m s sp tp lo ->
  a0 = Z_to_bv 64 kind -> (0 <= kind < 2 ^ 31)%Z ->
  a2 = Z_to_bv 64 n -> (0 <= n < 2 ^ 64)%Z ->
  (bv_unsigned a1 <> 0%Z -> bytes_at segs m (bv_unsigned a1) ents /\
                            length ents = Z.to_nat (SysState.zmin n SysState.PLAN_MAX) /\
                            buf_apart 32 (bv_unsigned a1) (SysState.zmin n SysState.PLAN_MAX) sp tp) ->
  evt segs (fun ms' => exists r, sys_post 32 []
              (fun m' => sys_cells m' (SysState.sysm_plan s kind (map bv_unsigned ents) n (bv_unsigned a1 =? 0)%Z))
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r ms')
      (entry_ms f_plan ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

 
Definition sysm_getter_stmt (f : Z) (val : SysState.sysS -> Z) : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (lo : Z),
  sys_pre 0 m s sp tp lo ->
  evt segs (sys_post 0 [] (fun m' => sys_cells m' s) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m (val s))
      (entry_ms f ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Definition tramp_sysm_file_size_stmt : Prop := sysm_getter_stmt f_file_size SysState.sysm_file_size.
Definition tramp_sysm_file_present_stmt : Prop := sysm_getter_stmt f_file_present SysState.sysm_file_present.
Definition tramp_sysm_file_digest_stmt : Prop := sysm_getter_stmt f_file_digest SysState.sysm_file_digest.
Definition tramp_sysm_nfds_stmt : Prop := sysm_getter_stmt f_nfds SysState.sysm_nfds.

 
Definition sx32z (x : Z) : Z := let y := (x mod 2 ^ 32)%Z in if (y <? 2 ^ 31)%Z then y else (y - 2 ^ 32)%Z.

 
Definition tramp_sysm_calls_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (kind lo : Z),
  sys_pre 0 m s sp tp lo ->
  a0 = Z_to_bv 64 kind -> (0 <= kind < 2 ^ 31)%Z ->
  evt segs (sys_post 0 [] (fun m' => sys_cells m' s) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m
              (sx32z (SysState.sysm_calls s kind)))
      (entry_ms f_calls ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

 
Definition tramp_sysm_file_set_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (n lo : Z) (src : list byte),
  sys_pre 32 m s sp tp lo ->
  a1 = Z_to_bv 64 n -> (0 <= n < 2 ^ 64)%Z ->
  (bv_unsigned a0 <> 0%Z -> (n <= SysState.FILE_MAX)%Z ->
     bytes_at segs m (bv_unsigned a0) src /\ length src = Z.to_nat n /\ buf_apart 32 (bv_unsigned a0) n sp tp) ->
  let '(r, s') := SysState.sysm_file_set s (map bv_unsigned src) n (bv_unsigned a0 =? 0)%Z in
  evt segs (sys_post 32 [] (fun m' => sys_cells m' s') ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms f_file_set ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

 
Definition tramp_sysm_file_get_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (cap lo : Z) (junk : list byte),
  sys_pre 48 m s sp tp lo ->
  a1 = Z_to_bv 64 cap -> (0 <= cap < 2 ^ 64)%Z ->
  let L := SysState.zmin (SysState.sysm_file_size s) cap in
  (bv_unsigned a0 <> 0%Z -> rw_cells segs m (bv_unsigned a0) [CB (Z.to_nat L) junk] /\ buf_apart 48 (bv_unsigned a0) L sp tp) ->
  let '(r, bs) := SysState.sysm_file_get s cap (bv_unsigned a0 =? 0)%Z in
  evt segs (sys_post 48 [(bv_unsigned a0, bv_unsigned a0 + L)%Z]
              (fun m' => sys_cells m' s /\
                         (bv_unsigned a0 <> 0%Z -> rw_cells segs m' (bv_unsigned a0) [CB (Z.to_nat L) (map (Z_to_bv 8) bs)]))
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms f_file_get ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

 
Definition tramp_sysm_unlink_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (lo : Z),
  sys_pre 16 m s sp tp lo ->
  let '(r, s') := SysState.sysm_unlink s in
  evt segs (sys_post 16 [] (fun m' => sys_cells m' s') ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms f_unlink ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

 
Definition tramp_sysm_open_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (errv : word) (flags lo : Z),
  sys_pre 32 m s sp tp lo -> errno_pre 32 m sp tp errv ->
  a0 = Z_to_bv 64 flags -> (- 2 ^ 31 <= flags < 2 ^ 31)%Z ->
  let '(r, e', s') := SysState.sysm_open s (bv_unsigned errv) flags in
  evt segs (sys_post 32 [errno_ivl tp]
              (fun m' => sys_cells m' s' /\ rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms f_sysm_open ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

 
Definition tramp_sysm_close_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (errv : word) (fd lo : Z),
  sys_pre 16 m s sp tp lo -> errno_pre 16 m sp tp errv ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  let '(r, e', s') := SysState.sysm_close s (bv_unsigned errv) fd in
  evt segs (sys_post 16 [errno_ivl tp]
              (fun m' => sys_cells m' s' /\ rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms f_sysm_close ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

 
Definition tramp_sysm_fd_info_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (fd lo : Z) (j1 j2 j3 : word),
  sys_pre 0 m s sp tp lo ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  (bv_unsigned a1 <> 0%Z -> rw_cells segs m (bv_unsigned a1) [C8 j1] /\ buf_apart 0 (bv_unsigned a1) 8 sp tp) ->
  (bv_unsigned a2 <> 0%Z -> rw_cells segs m (bv_unsigned a2) [C4 j2] /\ buf_apart 0 (bv_unsigned a2) 4 sp tp) ->
  (bv_unsigned a3 <> 0%Z -> rw_cells segs m (bv_unsigned a3) [C4 j3] /\ buf_apart 0 (bv_unsigned a3) 4 sp tp) ->
   
  (bv_unsigned a1 + 8 <= bv_unsigned a2 \/ bv_unsigned a2 + 4 <= bv_unsigned a1 \/ bv_unsigned a1 = 0 \/ bv_unsigned a2 = 0)%Z ->
  (bv_unsigned a1 + 8 <= bv_unsigned a3 \/ bv_unsigned a3 + 4 <= bv_unsigned a1 \/ bv_unsigned a1 = 0 \/ bv_unsigned a3 = 0)%Z ->
  (bv_unsigned a2 + 4 <= bv_unsigned a3 \/ bv_unsigned a3 + 4 <= bv_unsigned a2 \/ bv_unsigned a2 = 0 \/ bv_unsigned a3 = 0)%Z ->
  let '(r, info) := SysState.sysm_fd_info s fd in
  evt segs (sys_post 0 [(bv_unsigned a1, bv_unsigned a1 + 8); (bv_unsigned a2, bv_unsigned a2 + 4);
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

End SysImage.
