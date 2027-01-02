(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ser_gz_kind_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerS.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DescriptorInfoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_fd_raw_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZSerS.
Definition info_cells f info m := match info with
  | Some (off,fl,cx) => rw_cells psegsAUS m (f+208) [C8 (wz off)] /\
    rw_cells psegsAUS m (f+240) [C4 (wz fl)] /\ rw_cells psegsAUS m (f+256) [C4 (wz cx)]
  | None => True end.
Section Query.
Context {rc:runConstT}.
Variables (R:footprint) (s:SysState.sysS) (n f sp lo:Z) (m:mem).
Let fd := ZSerS.zsers_i32 n.
Let changed := [(f+208,f+216);(f+240,f+244);(f+256,f+260)].
Variables (ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
  (F:bvmap 5 word) (fc:bv 32).
Lemma query r info : SysState.sysm_fd_info s fd=(r,info) -> TrampSysStmtSAU.sys_cells m s ->
  stk psegsAUS m lo sp -> mem_inv psegsAUS m -> lo<=sp -> sp<2^64 ->
  AddrAUS.img_hi<=f -> f+512<=lo ->
  rw_cells psegsAUS m (f+208) [C8 (wz 0)] -> rw_cells psegsAUS m (f+240) [C4 (wz 0)] ->
  rw_cells psegsAUS m (f+256) [C4 (wz 0)] -> rng R f 512 ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  evtF psegsAUS R (fun ms => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms = MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS) /\ munch changed m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ info_cells f info m')
    (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz fd) (wz (f+208)) (wz (f+240)) (wz (f+256)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAUS.f_tramp_sysm_fd_info) fc None m (seg_rom psegsAUS)).
Proof.
  intros MODEL SY ST MI LSP SP64 FLO FHI C8 C4 CX RF RI.
  assert (IMG : 0<AddrAUS.img_hi /\ TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\
    164<=bv_unsigned (wz RATP_A) /\ errno_addr (wz RATP_A)+4<=AddrAUS.img_hi) by (vm_compute;repeat split;congruence).
  pose proof (DescriptorInfoAU.info R ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz fd) (wz (f+208)) (wz (f+240)) (wz (f+256)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s fd lo (wz 0) (wz 0) (wz 0)) as C.
  rewrite MODEL in C. unfold TrampSysStmt.sys_pre,TrampSysStmt.buf_apart in C.
  assert (RT0 : 0<=RATP_A<2^64 /\ 164<=RATP_A) by (vm_compute;repeat split;congruence).
  rewrite !unsigned_lit in C by lia. change AddrAUS.d_fabsent with 7686208 in IMG. lazymatch type of C with ?PP -> _ => assert (PRE:PP) by (split;[exact SY|];split;[exact ST|];split;[lia|];split;[exact MI|];split;[left;lia|lia]) end.
  specialize (C PRE eq_refl (ser_fd_raw_SU.zsers_i32_range n)).
  assert (BUF : forall a z, f<=a -> 0<=z -> a+z<=f+512 -> z=0 \/
   ((a+z<=TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent \/ TrampSysStmt.SYS_END AddrAUS.d_fabsent<=a) /\
    (a+z<=sp-0 \/ sp<=a) /\ (a+z<=errno_addr (wz RATP_A) \/ errno_addr (wz RATP_A)+4<=a))) by (intros;lia).
  specialize (C (fun _ => conj C8 (BUF (f+208) 8 ltac:(lia) ltac:(lia) ltac:(lia)))
      (fun _ => conj C4 (BUF (f+240) 4 ltac:(lia) ltac:(lia) ltac:(lia)))
      (fun _ => conj CX (BUF (f+256) 4 ltac:(lia) ltac:(lia) ltac:(lia))) ltac:(lia) ltac:(lia) ltac:(lia) RI
      ltac:(intros _;eapply rng_sub;[exact RF|lia|lia]) ltac:(intros _;eapply rng_sub;[exact RF|lia|lia])
      ltac:(intros _;eapply rng_sub;[exact RF|lia|lia]) ltac:(lia) ltac:(lia) ltac:(lia)).
  eapply evtF_cut; [exact C|]. intros ms (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & m' & -> & _ & WM & MI' & _ & MU & _ & OUT).
  apply evtF_done. exists v0,v1,v2,w1,w2,w3,w4,w5,w6,w7,v3,v4,v5,v6,m'.
  split;[reflexivity|]. split.
  - unfold changed. replace (f+216) with (f+208+8) by lia. replace (f+244) with (f+240+4) by lia. replace (f+260) with (f+256+4) by lia. exact MU.
  - split; [exact WM|]. split;[exact MI'|]. destruct info as [[[off fl] cx]|]; [|exact I].
    destruct OUT as (O & FL & CL). split;[apply O;lia|]. split;[apply FL;lia|apply CL;lia].
Qed.
End Query.
