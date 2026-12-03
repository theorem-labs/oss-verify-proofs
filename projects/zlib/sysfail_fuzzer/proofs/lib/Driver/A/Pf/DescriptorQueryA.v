(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerS.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DescriptorInfoA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_fd_raw_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZSerS.
Definition info_cells f info m := match info with
  | Some (off,fl,cx) => rw_cells psegsAS m (f+112) [C8 (wz off)] /\
    rw_cells psegsAS m (f+144) [C4 (wz fl)] /\ rw_cells psegsAS m (f+160) [C4 (wz cx)]
  | None => True end.
Section Query.
Context {rc:runConstT}.
Variables (R:footprint) (s:SysState.sysS) (n f sp lo:Z) (m:mem).
Let fd := ZSerS.zsers_i32 n.
Let changed := [(f+112,f+120);(f+144,f+148);(f+160,f+164)].
Variables (ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
  (F:bvmap 5 word) (fc:bv 32).
Lemma query r info : SysState.sysm_fd_info s fd=(r,info) -> TrampSysStmtSA.sys_cells m s ->
  stk psegsAS m lo sp -> mem_inv psegsAS m -> lo<=sp -> sp<2^64 ->
  AddrAS.img_hi<=f -> f+192<=2^47 -> AddrAS.img_hi<=lo -> (f+192<=lo \/ sp<=f) ->
  rw_cells psegsAS m (f+112) [C8 (wz 0)] -> rw_cells psegsAS m (f+144) [C4 (wz 0)] ->
  rw_cells psegsAS m (f+160) [C4 (wz 0)] -> rng R f 192 ->
  rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  evtF psegsAS R (fun ms => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms = MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAS) /\ munch changed m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ info_cells f info m')
    (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz fd) (wz (f+112)) (wz (f+144)) (wz (f+160)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAS.f_tramp_sysm_fd_info) fc None m (seg_rom psegsAS)).
Proof.
  intros MODEL SY ST MI LSP SP64 FLO F47 LI FHI C8 C4 CX RF RI.
  assert (IMG : 0<AddrAS.img_hi /\ TrampSysStmt.SYS_END AddrAS.d_fabsent<=AddrAS.img_hi /\
    164<=bv_unsigned (wz RATP_A) /\ errno_addr (wz RATP_A)+4<=AddrAS.img_hi) by (vm_compute;repeat split;congruence).
  pose proof (DescriptorInfoA.info R ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz fd) (wz (f+112)) (wz (f+144)) (wz (f+160)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s fd lo (wz 0) (wz 0) (wz 0)) as C.
  rewrite MODEL in C. unfold TrampSysStmt.sys_pre,TrampSysStmt.buf_apart in C.
  assert (RT0 : 0<=RATP_A<2^64 /\ 164<=RATP_A) by (vm_compute;repeat split;congruence).
  rewrite !unsigned_lit in C by lia. change AddrAS.d_fabsent with 7685376 in IMG. lazymatch type of C with ?PP -> _ => assert (PRE:PP) by (split;[exact SY|];split;[exact ST|];split;[lia|];split;[exact MI|];split;[left;lia|lia]) end.
  specialize (C PRE eq_refl (ser_fd_raw_SU.zsers_i32_range n)).
  assert (BUF : forall a z, f<=a -> 0<=z -> a+z<=f+192 -> z=0 \/
   ((a+z<=TrampSysStmt.PLAN_TAB AddrAS.d_fabsent \/ TrampSysStmt.SYS_END AddrAS.d_fabsent<=a) /\
    (a+z<=sp-0 \/ sp<=a) /\ (a+z<=errno_addr (wz RATP_A) \/ errno_addr (wz RATP_A)+4<=a))) by (intros;lia).
  specialize (C (fun _ => conj C8 (BUF (f+112) 8 ltac:(lia) ltac:(lia) ltac:(lia)))
      (fun _ => conj C4 (BUF (f+144) 4 ltac:(lia) ltac:(lia) ltac:(lia)))
      (fun _ => conj CX (BUF (f+160) 4 ltac:(lia) ltac:(lia) ltac:(lia))) ltac:(lia) ltac:(lia) ltac:(lia) RI
      ltac:(intros _;eapply rng_sub;[exact RF|lia|lia]) ltac:(intros _;eapply rng_sub;[exact RF|lia|lia])
      ltac:(intros _;eapply rng_sub;[exact RF|lia|lia]) ltac:(lia) ltac:(lia) ltac:(lia)).
  eapply evtF_cut; [exact C|]. intros ms (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & m' & -> & _ & WM & MI' & _ & MU & _ & OUT).
  apply evtF_done. exists v0,v1,v2,w1,w2,w3,w4,w5,w6,w7,v3,v4,v5,v6,m'.
  split;[reflexivity|]. split.
  - unfold changed. replace (f+120) with (f+112+8) by lia. replace (f+148) with (f+144+4) by lia. replace (f+164) with (f+160+4) by lia. exact MU.
  - split; [exact WM|]. split;[exact MI'|]. destruct info as [[[off fl] cx]|]; [|exact I].
    destruct OUT as (O & FL & CL). split;[apply O;lia|]. split;[apply FL;lia|apply CL;lia].
Qed.
End Query.
